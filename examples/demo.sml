(* demo.sml - a regex engine built on Brzozowski derivatives: exercises the
   core algebra (smart constructors + derivative/nullable), string matching,
   and the derived search/replace operations. Deterministic: identical
   output on every run and both compilers. *)

structure R = Rederiv

val () = print "Brzozowski-derivative regex engine (sml-rederiv)\n\n"

(* Core algebra: build a(b|c)*d directly from combinators, then walk the
   derivative along the word "ad" to show acceptance without ever calling
   `matches`. *)
val abc = R.cat (R.chr #"a", R.cat (R.star (R.alt (R.chr #"b", R.chr #"c")), R.chr #"d"))
val () = print ("  nullable(a(b|c)*d)             = " ^ Bool.toString (R.nullable abc) ^ "\n")
val afterA = R.derivative (#"a", abc)
val afterAD = R.derivative (#"d", afterA)
val () = print ("  nullable after derivatives \"ad\" = " ^ Bool.toString (R.nullable afterAD) ^ "\n")

(* Surface syntax via compile/matches. *)
val re = R.compile "a[bc]*d"
val () = print "\nCompiled pattern: a[bc]*d\n"
val () = List.app
  (fn s => print ("  matches \"" ^ s ^ "\"" ^ String.implode (List.tabulate (10 - String.size s, fn _ => #" "))
                  ^ "= " ^ Bool.toString (R.matches re s) ^ "\n"))
  ["ad", "abccbd", "abx", "abcd"]
val () = print ("  matchStr \"a[bc]*d\" \"acbd\"       = " ^ Bool.toString (R.matchStr "a[bc]*d" "acbd") ^ "\n")

(* Unanchored search over a haystack. *)
val hay = "xxadyyabcdzz"
val () = print ("\nSearch in \"" ^ hay ^ "\":\n")
val () =
  case R.find re hay of
    NONE => print "  find: no match\n"
  | SOME {start, len} =>
      print ("  find: start=" ^ Int.toString start ^ " len=" ^ Int.toString len
            ^ " -> \"" ^ String.substring (hay, start, len) ^ "\"\n")
val all = R.findAll re hay
val () = print ("  findAll: " ^ Int.toString (List.length all) ^ " match(es) at ["
              ^ String.concatWith ","
                  (List.map (fn {start, len} => "(" ^ Int.toString start ^ "," ^ Int.toString len ^ ")") all)
              ^ "]\n")

val () = print ("  replaceStr a[bc]*d -> \"#\": " ^ R.replaceStr re "#" hay ^ "\n")

(* ---- character sets, boolean operators, language queries, automata ---- *)

structure L = RederivLang
structure D = RederivDfa

(* Every question about a whole language takes a limit on its work. *)
fun answer f (L.Answer x) = f x
  | answer _ L.LimitReached = "limit reached"

fun spanText NONE = "none"
  | spanText (SOME {start, len}) = "start=" ^ Int.toString start ^ " len=" ^ Int.toString len
fun quoted ss = "[" ^ String.concatWith "," (List.map (fn s => "\"" ^ s ^ "\"") ss) ^ "]"

(* RederivLang has intersection (&) and complement (~) on top of the extended
   syntax with its escapes and POSIX classes: an identifier that is not a
   keyword. *)
val identText = "[[:alpha:]_]\\w*&~(if|then|else)"
val ident = case L.compile identText of R.Ok l => l | R.Bad {msg, ...} => raise Fail msg
val () = print ("\nExtended pattern: " ^ identText ^ "\n")
val () = List.app
  (fn s => print ("  matches \"" ^ s ^ "\" = " ^ Bool.toString (L.matches ident s) ^ "\n"))
  ["iffy", "then", "_x1", "9lives"]
val () = print ("  toString           = " ^ L.toString ident ^ "\n")
val () = print ("  shortest match     = " ^ answer (fn w => quoted (Option.getOpt (Option.map (fn w => [w]) w, []))) (L.witness L.standard ident) ^ "\n")

(* Errors as values, with the position in the pattern. *)
val () =
  List.app
    (fn p => print ("  compileExtResult \"" ^ p ^ "\" = "
                    ^ (case R.compileExtResult p of
                           R.Ok _ => "Ok"
                         | R.Bad {pos, msg} => "Bad at " ^ Int.toString pos ^ ": " ^ msg) ^ "\n"))
    ["[z-a]", "(ab", "\\d+", "a{1000000}{1000000}"]

(* Language queries. *)
val r1 = L.ofRe (R.compile "(a|b)*")
val r2 = L.ofRe (R.compile "(a*b*)*")
val r3 = L.ofRe (R.compile "(ab)*")
val () = print "\nLanguage queries:\n"
val () = print ("  equiv ((a|b)*, (a*b*)*)  = " ^ answer Bool.toString (L.equiv L.standard (r1, r2)) ^ "\n")
val () = print ("  subset ((ab)*, (a|b)*)   = " ^ answer Bool.toString (L.subset L.standard (r3, r1)) ^ "\n")
val () = print ("  in (a|b)* but not (ab)*  = "
                ^ answer quoted (L.enumerate L.standard (L.inter (r1, L.compl r3)) 2) ^ " (up to length 2)\n")
val () = print ("  enumerate (ab)* to 6     = " ^ answer quoted (L.enumerate L.standard r3 6) ^ "\n")
val () = print ("  (a{0,20}){0,20} on 60 a  = "
                ^ answer Bool.toString
                    (L.matchesWithin L.standard (L.ofRe (R.compile "(a{0,20}){0,20}"))
                                     (CharVector.tabulate (60, fn _ => #"a"))) ^ "\n")
val () = print ("  reverse of a[bc]*d on \"dcba\" = "
                ^ Bool.toString (R.matches (R.reverse re) "dcba") ^ "\n")
val () = print ("  caseFold of a[bc]*d on \"ABcD\" = "
                ^ Bool.toString (R.matches (R.caseFold re) "ABcD") ^ "\n")

(* More searching: one pass, from an index; split and count. *)
val csv = "alpha, beta ,gamma,,delta"
val sep = R.compileExt "\\s*,\\s*"
val () = print ("\nSearching \"" ^ csv ^ "\":\n")
val () = print ("  findFrom (s, 7)   : " ^ spanText (R.findFrom sep (csv, 7)) ^ "\n")
val () = print ("  count separators  : " ^ Int.toString (R.count sep csv) ^ "\n")
val () = print ("  split             : " ^ quoted (R.split sep csv) ^ "\n")
val () = print ("  matchPrefix [a-z]+: "
                ^ Int.toString (Option.getOpt (R.matchPrefix (R.compile "[a-z]+") csv, ~1)) ^ "\n")

(* An explicit automaton: build, minimise, compare, draw. *)
val big = D.build D.standard (R.compile "(a|b)*abb|(a|b)*abb")
val small = D.minimize (D.build D.standard (R.compile "(b|a)*a(bb)"))
val () = print "\nAutomaton for (a|b)*abb:\n"
val () = print ("  states = " ^ Int.toString (D.numStates small)
                ^ ", character classes = " ^ Int.toString (D.numClasses small) ^ "\n")
val () = print ("  same language as another spelling = "
                ^ Bool.toString (D.equal (D.minimize big, small)) ^ "\n")
val () = print ("  matches \"babb\" = " ^ Bool.toString (D.matches small "babb") ^ "\n")
val () = print ("  too big for 3 states = "
                ^ Bool.toString ((ignore (D.build {maxStates = 3, maxWork = 10000} (R.compile "(a|b)*abb")); false)
                                 handle D.TooBig => true) ^ "\n")
val () = print (D.toDot small)
