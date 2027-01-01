# sml-rederiv

[![CI](https://github.com/sjqtentacles/sml-rederiv/actions/workflows/ci.yml/badge.svg)](https://github.com/sjqtentacles/sml-rederiv/actions/workflows/ci.yml)

A regular-expression engine for Standard ML built on **Brzozowski derivatives**.

The derivative of a regular expression `r` with respect to a character `c` is a
regular expression matching exactly the strings `w` such that `cw` matches `r`.
To match a whole string you just take one derivative per character and ask
whether the final expression is *nullable* (matches the empty string). No NFA/DFA
construction, no backtracking, no catastrophic blowup.

## Why derivatives

- **Simple.** Matching is `nullable (foldl derivative r input)`.
- **No backtracking blowup.** Patterns like `a*a*a*...a*b` that make naive
  backtracking engines explode exponentially are matched in linear time here.
- **Smart constructors** normalise expressions using the ACI laws of union
  (associativity, commutativity, idempotence) plus the obvious identities
  (`eps·r = r`, `{}·r = {}`, `r** = r*`, ...). This keeps the set of reachable
  derivatives finite and small — the key to staying linear.

## Supported syntax (`compile` / `matchStr`)

```
literals            a b c ...
.                   any single character
*  +  ?             zero-or-more, one-or-more, optional
{m} {m,} {m,n}      bounded repetition (exactly m / at least m / m to n)
|                   alternation
( )                 grouping
[abc]  [a-z]        character classes and ranges
[^...]              negated character class
\\c                 escape a metacharacter (e.g. \\* matches a literal *)
```

Bounded quantifiers desugar to the core combinators, so the same
normalisation applies: `r{m}` is `m` concatenated copies of `r`, `r{m,}` is
`m` copies followed by `r*`, and `r{m,n}` is `m` copies followed by `n-m`
copies of `r?`. A range with `m > n` (e.g. `a{2,1}`) or a count above 1000000 raises
`Syntax`.

A `{` that is **not** a well-formed quantifier (for example `{`, `{}`,
`{,}`, `{x,y}`) is treated as a **literal** `{` character — `compile "a{b"`
matches the string `"a{b"`.

> **Capture groups are intentionally not supported.** `( )` is grouping only.
> Capturing sub-matches is awkward to express under pure Brzozowski
> derivatives (the derivative throws away the positional information a capture
> would need), so the engine deliberately omits them.

## Search and replace

`matches` / `matchStr` are anchored (whole-string). For unanchored,
**leftmost-longest** searching and substitution there are:

```sml
val re = Rederiv.compile "a+"

(* find: leftmost match; among matches at the earliest start, the longest *)
Rederiv.find re "baaab"        (* SOME {start = 1, len = 3} *)
Rederiv.find re "bbbb"         (* NONE                      *)

(* findAll: non-overlapping leftmost-longest matches, left to right.
   A zero-length match advances by one so the scan always terminates. *)
Rederiv.findAll re "aabbaaa"   (* [{start=0,len=2}, {start=4,len=3}] *)

(* replace: substitute the FIRST match; the function gets the matched text *)
Rederiv.replace re (fn _ => "X") "aa b aa"          (* "X b aa" *)

(* replaceAll: substitute all non-overlapping matches (zero-length safe) *)
Rederiv.replaceAll (Rederiv.compile "[0-9]+")
                   (fn m => "<" ^ m ^ ">") "a12b345" (* "a<12>b<345>" *)

(* replaceStr: convenience for a fixed literal replacement *)
Rederiv.replaceStr re "X" "aa b aa"                  (* "X b X" *)
```

## Cost, and what to use when

Matching one string is linear in its length for a fixed pattern, but four
things are not free, and the first release of this README did not say so:

- **`find`, `findAll` and the `replace` family restart the match at every
  index**, so a pattern that reads far before failing is quadratic: `find`
  with `a*b` over a run of `a` with no `b`. `findFrom` (below) reads the
  string once and returns the same answer.
- **`compile` builds `r{m,n}` as `n - m` copies of `r?` side by side**, and
  the derivatives of that form grow quadratically in `n - m`; it also builds
  a long literal or a long alternation by repeated appends. `compileResult`
  (below) accepts the same syntax and builds the nested form `(r(r(r)?)?)?`
  in one pass. That helps when `r` is a character or a class; it does not
  help with the next point.
- **Counted repeats inside counted repeats are expensive to match, whichever
  function compiled them.** The derivatives of `(a{0,m}){0,m}` grow to about
  `m^4` nodes, so this 15-character pattern with `m = 20` does not finish on
  60 letters `a` in any reasonable time. `matches`, `find`, `findAll`,
  `findFrom` and everything built on them have no work limit. For a pattern
  from someone you do not trust use `compileResult`, which limits the size of
  the expression, and then `RederivLang.matchesWithin` or `RederivDfa.build`,
  which limit the work.
- **The number of distinct derivatives can be exponential in the pattern.**
  `(a|b)*a(a|b){k}` has about `2^(k+1)` of them. Matching visits only the
  ones the input leads to; `RederivDfa.build` and the language queries of
  `RederivLang` visit all of them, and take limits for that reason. A very
  long alternation is also slow to match, because each derivative re-sorts it.

Measured with MLton on one machine (`a*b` against 8000 `a`): `find` 1.3 s,
`findFrom` 1 ms. `a{0,60}` against 60 `a`: 194 ms through `compile`, under
1 ms through `compileResult`. An 8000-character literal: 172 ms to `compile`,
under 1 ms with `compileResult`.

`.` and a negated class `[^...]` match **every** character, newline included.
In `compile` a backslash makes the next character literal whatever it is, so
`\n` there is the letter `n`; the extended syntax below is where `\n` means a
newline. An empty alternative or group is legal and matches the empty string
(`a|`, `()`).

When a match can be empty, `findAll`, `replaceAll`, `findAllFrom`, `count` and
`split` all follow one rule: after a match the scan resumes at its end, or one
character further if the match was empty. So an empty match may directly
follow a non-empty one:

```sml
Rederiv.findAll (Rederiv.compile "a*") "bab"
  (* [{start=0,len=0}, {start=1,len=1}, {start=2,len=0}, {start=3,len=0}] *)
Rederiv.replaceStr (Rederiv.compile "a*") "-" "bab"     (* "-b--b-" *)
Rederiv.split (Rederiv.compile "a*") "bab"              (* ["", "b", "", "b", ""] *)
```

## Errors as values and a size limit: `compileResult`

```sml
datatype 'a compiled = Ok of 'a | Bad of {pos : int, msg : string}

Rederiv.compileResult "(ab"      (* Bad {pos = 3, msg = "missing )"} *)
Rederiv.compileResult "a{3,2}"   (* Bad {pos = 1, msg = "quantifier range {m,n} has m > n"} *)
Rederiv.compileResult "a|b"      (* Ok ... *)
Rederiv.compileResult "a{1000000}{1000000}"   (* Bad {pos = 10, msg = "pattern too large"} *)
Rederiv.compileWithin {maxNodes = 1000, extended = false} "a{600}"   (* Bad: too large *)
```

Stacked quantifiers multiply, so a 20-character pattern can ask for 10^12
nodes. `compileResult` builds at most 5,000,000 (`a{1000000}` takes about
2,000,000) and reports `"pattern too large"` before building more;
`compileWithin` takes another limit. Apart from that, `compileResult s` is
`Bad {msg, ...}` exactly when `compile s` raises `Syntax msg`, and otherwise
`Ok` of an expression that matches the same strings. `pos` is the index in
the pattern. `compile` itself has no size limit.

## Extended syntax: `compileExt` / `compileExtResult`

The extended syntax is the one above with these changes. `compile` is
untouched, so existing patterns keep their meaning.

```
\d \w \s            digits, [A-Za-z0-9_], and space \t \n \v \f \r
\D \W \S            their complements
\n \t \r \f \v \0   control characters
\xHH                the character with that two-digit hexadecimal code
\c                  c itself when c is not a letter or digit; any other
                    backslash-letter or backslash-digit is an error
[...]               POSIX bracket expression: the escapes above work inside,
                    a ] placed first is a member, [:alpha:] [:digit:] [:alnum:]
                    [:upper:] [:lower:] [:space:] [:blank:] [:punct:] [:print:]
                    [:graph:] [:cntrl:] [:xdigit:] name the ASCII sets, and a
                    reversed range such as [z-a] is an error
^ $                 errors unless escaped (reserved for anchors)
& ~                 errors unless escaped (operators in RederivLang, below)
```

```sml
Rederiv.matches (Rederiv.compileExt "[[:alpha:]_]\\w*") "x_1"   (* true *)
Rederiv.compileExtResult "[z-a]" (* Bad {pos = 1, msg = "reversed range"} *)
```

Anchors are not implemented: `^` and `$` are literal characters in `compile`
and errors in `compileExt`.

## Character sets and inspection

```sml
Rederiv.charRange (#"a", #"f")          (* [a-f]; empty when reversed      *)
Rederiv.charList "aeiou"                (* any of these                    *)
Rederiv.notChars (Rederiv.charList "aeiou")   (* SOME of the other 251     *)
Rederiv.classChars (Rederiv.compile "[fa-c]") (* SOME "abcf": the members  *)
Rederiv.caseFold r                      (* ASCII letters in either case    *)
Rederiv.reverse r                       (* the reversed strings            *)
Rederiv.classes r                       (* derivative classes, see below   *)
```

`classes r` partitions the 256 characters into sets on which `derivative`
gives the same result, which is what makes it possible to take one derivative
per class instead of 256 per state.

`isEmpty r` is the syntactic test (`r` is the expression `empty`);
`RederivLang.isEmptyLang` gives the exact answer. `compare` is a total order
(`EQUAL` implies the same language, not the reverse) and `nodeCount` counts
nodes.

## Intersection, complement and language queries: `RederivLang`

`RederivLang.lang` is a second type of expression that also has intersection
and complement. It is separate so that `re` and its matching functions do not
pay for them; `ofRe` converts.

```sml
structure L = RederivLang

(* an identifier that is not a keyword: & is intersection (tighter than |,
   looser than concatenation), ~ the complement of the repetition after it *)
val Rederiv.Ok ident = L.compile "[[:alpha:]_]\\w*&~(if|then|else)"
L.matches ident "iffy"     (* true  *)
L.matches ident "then"     (* false *)

val r1 = L.ofRe (Rederiv.compile "(a|b)*")
val r2 = L.ofRe (Rederiv.compile "(a*b*)*")
val r3 = L.ofRe (Rederiv.compile "(ab)*")

L.equiv L.standard (r1, r2)                     (* Answer true *)
L.subset L.standard (r3, r1)                    (* Answer true *)
L.isEmptyLang L.standard (L.inter (r3, L.ofRe (Rederiv.compile "a+")))   (* Answer true *)
L.witness L.standard (L.inter (r1, L.compl r3)) (* Answer (SOME "a"): a shortest
                                                   string, least in character order *)
L.enumerate L.standard r3 6                     (* Answer ["", "ab", "abab", "ababab"] *)
```

The queries explore every distinct derivative of their arguments, which can be
exponentially many, so each takes a limit `{maxWork}` and returns
`Answer x` or `LimitReached`. Work is counted in steps (one node or list
member visited), so a limit bounds both time and memory and gives the same
outcome on every compiler. `L.standard` is `{maxWork = 10000000}`.

`matchesWithin` is whole-string matching under the same kind of limit:

```sml
val r = L.ofRe (Rederiv.compile "(a{0,20}){0,20}")
L.matchesWithin L.standard r (String.implode (List.tabulate (60, fn _ => #"a")))
                                                (* LimitReached *)
```

`alt`, `cat`, `star`, `inter`, `compl`, `reverse`, `caseFold`, `derivative`,
`nullable`, `findFrom`, `findAllFrom`, `compare`, `nodeCount` and `toString`
work on `lang` as their namesakes do on `re`.

## More searching

```sml
val sep = Rederiv.compileExt "\\s*,\\s*"
val s = "alpha, beta ,gamma,,delta"

Rederiv.findFrom sep (s, 7)       (* SOME {start = 11, len = 2}: first match at index 7 or later *)
Rederiv.findAllFrom sep (s, 7)    (* every match from there on *)
Rederiv.count sep s               (* 4 *)
Rederiv.split sep s               (* ["alpha", "beta", "gamma", "", "delta"] *)
Rederiv.matchPrefix (Rederiv.compile "[a-z]+") s   (* SOME 5 *)
```

`findFrom r (s, 0)` equals `find r s` and `findAllFrom r (s, 0)` equals
`findAll r s`. `findFrom` makes one pass over the string, keeping one state
per candidate start and dropping candidates whose states coincide.
`findAllFrom` calls it once per match, so it is still quadratic for a pattern
that has to read far past each match to know where it ends (`a|a*b` against a
run of `a`). `String.concatWith sep (split r s)` equals `replaceStr r sep s`.

## Printing

```sml
Rederiv.toString (Rederiv.compileExt "[[:xdigit:]]+|\\n")   (* "\\n|[0-9A-Fa-f][0-9A-Fa-f]*" *)
Rederiv.escape "1.5*(x)"                                      (* "1\\.5\\*\\(x\\)" *)
```

`toString` writes the extended syntax in printable ASCII, and
`compileExt (toString r)` matches exactly what `r` matches. `escape s` quotes
every character that is special in any of the syntaxes, so `matchStr (escape s) s`
holds for every `s`.

## Automata: `RederivDfa`

```sml
structure D = RederivDfa

val d = D.minimize (D.build D.standard (Rederiv.compile "(a|b)*abb"))
D.numStates d                      (* 5 *)
D.numClasses d                     (* 3: a, b, everything else *)
D.matches d "babb"                 (* true *)
D.longestPrefix d ("xabbabb", 1)   (* SOME 6 *)
D.find d "xabb"                    (* SOME {start = 1, len = 3} *)
D.equal (d, D.minimize (D.build D.standard (Rederiv.compile "(b|a)*a(bb)")))  (* true *)
print (D.toDot d)                  (* Graphviz source *)
```

`build {maxStates, maxWork}` raises `TooBig` when the automaton needs more
than `maxStates` states or more than `maxWork` steps to compute; both matter,
since a few hundred states can each be an enormous expression. `D.standard` is
`{maxStates = 100000, maxWork = 10000000}`. `buildLang` takes a
`RederivLang.lang`. `minimize` (Hopcroft's partition refinement) returns the
smallest automaton in a canonical numbering, so two minimised automata are
`equal` exactly when their languages are. Matching is one table lookup per
character.

## Portability

Pure Standard ML using only the Basis library. Verified on:

- **MLton**
- **Poly/ML**

## Building and testing

```sh
make test        # build + run the suite under MLton (default)
make test-poly   # run the suite under Poly/ML
make all-tests   # run under both, and compare their output byte for byte
make example     # build + run examples/demo.sml
make clean
```

## Installing with smlpkg

`sml-rederiv` follows the conventions of the
[`smlpkg`](https://github.com/diku-dk/smlpkg) package manager:

```sh
smlpkg add github.com/sjqtentacles/sml-rederiv
smlpkg sync
```

This downloads the library into `lib/github.com/sjqtentacles/sml-rederiv/`.
Reference it from your own `.mlb` with a relative path to `rederiv.mlb`:

```
lib/github.com/sjqtentacles/sml-rederiv/rederiv.mlb
```

For Poly/ML, `use` the sources in order:

```sml
use "lib/github.com/sjqtentacles/sml-rederiv/rederiv.sig";
use "lib/github.com/sjqtentacles/sml-rederiv/rederiv.sml";
```

## Usage

Compile a pattern and match strings:

```sml
val isInt = Rederiv.compile "[+-]?[0-9]+"
val () = print (Bool.toString (Rederiv.matches isInt "-2026") ^ "\n")  (* true  *)
val () = print (Bool.toString (Rederiv.matches isInt "12a")   ^ "\n")  (* false *)

(* one-shot: compile + match *)
Rederiv.matchStr "(a|b)*abb" "babbabb"   (* true  *)
Rederiv.matchStr "[a-zA-Z_][a-zA-Z0-9_]*" "foo_bar1"   (* true *)
```

Build expressions directly from the algebra (smart constructors), bypassing the
surface syntax:

```sml
open Rederiv
val r = cat (star (alt (chr #"a", chr #"b")),       (* (a|b)*  *)
             cat (chr #"a", cat (chr #"b", chr #"b"))) (* abb     *)
val () = print (Bool.toString (matches r "aabb") ^ "\n")   (* true *)
```

Use the derivative machinery directly:

```sml
val r  = Rederiv.star (Rederiv.chr #"a")     (* a*           *)
val r' = Rederiv.derivative (#"a", r)        (* d_a(a*) = a* *)
val ok = Rederiv.nullable r'                 (* true         *)
```

## Example

`make example` builds and runs [`examples/demo.sml`](examples/demo.sml), which
walks the derivative algebra directly, compiles a surface-syntax pattern, and
exercises anchored matching plus unanchored search/replace, then the extended
syntax, the language queries and an automaton (output is byte-identical under
MLton and Poly/ML):

```
Brzozowski-derivative regex engine (sml-rederiv)

  nullable(a(b|c)*d)             = false
  nullable after derivatives "ad" = true

Compiled pattern: a[bc]*d
  matches "ad"        = true
  matches "abccbd"    = true
  matches "abx"       = false
  matches "abcd"      = true
  matchStr "a[bc]*d" "acbd"       = true

Search in "xxadyyabcdzz":
  find: start=2 len=2 -> "ad"
  findAll: 2 match(es) at [(2,2),(6,4)]
  replaceStr a[bc]*d -> "#": xx#yy#zz

Extended pattern: [[:alpha:]_]\w*&~(if|then|else)
  matches "iffy" = true
  matches "then" = false
  matches "_x1" = true
  matches "9lives" = false
  toString           = [A-Z_a-z][0-9A-Z_a-z]*&~(if|else|then)
  shortest match     = ["A"]
  compileExtResult "[z-a]" = Bad at 1: reversed range
  compileExtResult "(ab" = Bad at 3: missing )
  compileExtResult "\d+" = Ok
  compileExtResult "a{1000000}{1000000}" = Bad at 10: pattern too large

Language queries:
  equiv ((a|b)*, (a*b*)*)  = true
  subset ((ab)*, (a|b)*)   = true
  in (a|b)* but not (ab)*  = ["a","b","aa","ba","bb"] (up to length 2)
  enumerate (ab)* to 6     = ["","ab","abab","ababab"]
  (a{0,20}){0,20} on 60 a  = limit reached
  reverse of a[bc]*d on "dcba" = true
  caseFold of a[bc]*d on "ABcD" = true

Searching "alpha, beta ,gamma,,delta":
  findFrom (s, 7)   : start=11 len=2
  count separators  : 4
  split             : ["alpha","beta","gamma","","delta"]
  matchPrefix [a-z]+: 5

Automaton for (a|b)*abb:
  states = 5, character classes = 3
  same language as another spelling = true
  matches "babb" = true
  too big for 3 states = true
digraph dfa {
  rankdir=LR;
  node [shape=circle];
  start [shape=point];
  start -> 0;
  0 -> 2 [label="a"];
  0 -> 0 [label="b"];
  2 -> 2 [label="a"];
  2 -> 3 [label="b"];
  3 -> 2 [label="a"];
  3 -> 4 [label="b"];
  4 [shape=doublecircle];
  4 -> 2 [label="a"];
  4 -> 0 [label="b"];
}
```

## Project layout

```
sml.pkg                                          smlpkg manifest
Makefile                                         build + test
lib/github.com/sjqtentacles/sml-rederiv/
  rederiv.sig                                    signatures REDERIV, REDERIV_LANG, REDERIV_DFA
  rederiv.sml                                    structures Rederiv, RederivLang, RederivDfa
  rederiv.mlb                                    MLB for consumers
test/
  sources.mlb                                    test basis (MLton)
  test.sml                                       assertion suite
  more.sml                                       tests for the later additions,
                                                 with a reference matcher
examples/
  demo.sml                                       the example above
.github/workflows/ci.yml                         CI (MLton + Poly/ML)
```

## License

MIT. See [LICENSE](LICENSE).
