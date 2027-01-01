(* Tests for the functions added after the first release: character sets,
   boolean operators, language queries, the second parser and the extended
   syntax, printing, one-pass search, RederivLang, RederivDfa and the limits. The random parts compare
   the engine with a small matcher written here that shares no code with it. *)

structure MoreTests =
struct
  open Harness

  structure R = Rederiv
  structure L = RederivLang
  structure D = RederivDfa

  (* Language queries with a limit none of the ordinary cases comes near. *)
  exception Limited
  val lim = {maxWork = 100000000}
  fun ans (L.Answer x) = x
    | ans L.LimitReached = raise Limited
  fun outcomeStr f (L.Answer x) = f x
    | outcomeStr _ L.LimitReached = "limit"
  val equivL = ans o L.equiv lim
  val subsetL = ans o L.subset lim
  val isEmptyLangL = ans o L.isEmptyLang lim
  val witnessL = ans o L.witness lim
  fun enumerateL l n = ans (L.enumerate lim l n)
  fun equivR (r, s) = equivL (L.ofRe r, L.ofRe s)
  fun subsetR (r, s) = subsetL (L.ofRe r, L.ofRe s)
  val witnessR = witnessL o L.ofRe
  fun enumerateR r n = enumerateL (L.ofRe r) n
  fun lang p =
      case L.compile p of
          R.Ok l => l
        | R.Bad {msg, ...} => raise R.Syntax msg

  fun spans l =
      String.concat (List.map (fn {start, len} =>
        "(" ^ Int.toString start ^ "," ^ Int.toString len ^ ")") l)

  fun spanOpt NONE = "none"
    | spanOpt (SOME sp) = spans [sp]

  fun intOpt NONE = "none"
    | intOpt (SOME k) = Int.toString k

  fun strOpt NONE = "none"
    | strOpt (SOME s) = "<" ^ String.toString s ^ ">"

  fun compiledStr (R.Ok _) = "ok"
    | compiledStr (R.Bad {pos, msg}) = Int.toString pos ^ ": " ^ msg

  fun syntaxOf pat = (ignore (R.compile pat); "no error") handle R.Syntax m => m
  fun syntaxExt pat = (ignore (R.compileExt pat); "no error") handle R.Syntax m => m

  fun rep (n, s) = String.concat (List.tabulate (n, fn _ => s))

  (* ---- fixed-seed generator (a 32-bit linear congruential sequence) ---- *)
  val seed = ref (0wx2545F491 : Word32.word)
  fun rnd n =
      (seed := !seed * 0w1103515245 + 0w12345;
       Word32.toInt (Word32.mod (Word32.>> (!seed, 0w8), Word32.fromInt n)))

  (* ---- the reference matcher ---- *)
  datatype pat =
      PEmpty
    | PEps
    | PChr of char
    | PAny
    | PIn of string
    | PNotIn of string
    | PAlt of pat * pat
    | PCat of pat * pat
    | PStar of pat
    | PRep of pat * int * int
    | PAnd of pat * pat
    | PNot of pat

  (* ends (p, s, i): for each e, whether s[i..e) is in the language of p *)
  fun ends (p, s, i) =
      let
        val n = String.size s
        fun none () = Array.array (n + 1, false)
        fun single e = let val a = none () in Array.update (a, e, true); a end
        fun orInto (dst, src) =
            Array.appi (fn (e, b) => if b then Array.update (dst, e, true) else ()) src
        fun leaf (f, i) =
            if i < n andalso f (String.sub (s, i)) then single (i + 1) else none ()
        fun has (set, c) = CharVector.exists (fn x => x = c) set
        fun go (p, i) =
            case p of
                PEmpty => none ()
              | PEps => single i
              | PChr c => leaf (fn x => x = c, i)
              | PAny => leaf (fn _ => true, i)
              | PIn set => leaf (fn x => has (set, x), i)
              | PNotIn set => leaf (fn x => not (has (set, x)), i)
              | PAlt (a, b) => let val x = go (a, i) in orInto (x, go (b, i)); x end
              | PAnd (a, b) =>
                  let val x = go (a, i) val y = go (b, i)
                  in Array.tabulate (n + 1, fn e => Array.sub (x, e) andalso Array.sub (y, e)) end
              | PNot a =>
                  let val x = go (a, i)
                  in Array.tabulate (n + 1, fn e => e >= i andalso not (Array.sub (x, e))) end
              | PCat (a, b) => after (go (a, i), b)
              | PStar a =>
                  let val out = single i
                      fun loop e =
                          if e > n then ()
                          else (if Array.sub (out, e) then orInto (out, go (a, e)) else ();
                                loop (e + 1))
                  in loop i; out end
              | PRep (a, lo, hi) =>
                  let val out = none ()
                      fun loop (k, cur) =
                          if k > hi then ()
                          else (if k >= lo then orInto (out, cur) else ();
                                loop (k + 1, after (cur, a)))
                  in loop (0, single i); out end
        and after (set, b) =
            let val out = none ()
            in Array.appi (fn (e, isIn) => if isIn then orInto (out, go (b, e)) else ()) set;
               out
            end
      in go (p, i) end

  fun refMatches p s = Array.sub (ends (p, s, 0), String.size s)

  fun refLongest (p, s, i) =
      let val x = ends (p, s, i)
          fun loop (e, best) =
              if e > String.size s then best
              else loop (e + 1, if Array.sub (x, e) then SOME (e - i) else best)
      in loop (i, NONE) end

  fun refFindFrom (p, s, i0) =
      let fun scan i =
              if i > String.size s then NONE
              else case refLongest (p, s, i) of
                       SOME len => SOME {start = i, len = len}
                     | NONE => scan (i + 1)
      in scan i0 end

  fun refFindAll (p, s) =
      let fun scan (i, acc) =
              case refFindFrom (p, s, i) of
                  NONE => List.rev acc
                | SOME (sp as {start, len}) =>
                    scan (if len = 0 then start + 1 else start + len, sp :: acc)
      in scan (0, []) end

  fun toRe p =
      case p of
          PEmpty => R.empty
        | PEps => R.eps
        | PChr c => R.chr c
        | PAny => R.anychar
        | PIn set => R.charList set
        | PNotIn set => valOf (R.notChars (R.charList set))
        | PAlt (a, b) => R.alt (toRe a, toRe b)
        | PCat (a, b) => R.cat (toRe a, toRe b)
        | PStar a => R.star (toRe a)
        | PRep (a, lo, hi) =>
            let val r = toRe a
                fun copies (0, tail) = tail
                  | copies (k, tail) = copies (k - 1, R.cat (r, tail))
                fun opts (0, tail) = tail
                  | opts (k, tail) = opts (k - 1, R.cat (R.opt r, tail))
            in copies (lo, opts (hi - lo, R.eps)) end
        | PAnd _ => raise Fail "toRe: intersection"
        | PNot _ => raise Fail "toRe: complement"

  (* built with the operators of RederivLang all the way down *)
  fun toLang p =
      case p of
          PAlt (a, b) => L.alt (toLang a, toLang b)
        | PCat (a, b) => L.cat (toLang a, toLang b)
        | PStar a => L.star (toLang a)
        | PRep (a, lo, hi) =>
            let val r = toLang a
                fun copies (0, tail) = tail
                  | copies (k, tail) = copies (k - 1, L.cat (r, tail))
                fun opts (0, tail) = tail
                  | opts (k, tail) = opts (k - 1, L.alt (L.eps, L.cat (r, tail)))
            in copies (lo, opts (hi - lo, L.eps)) end
        | PAnd (a, b) => L.inter (toLang a, toLang b)
        | PNot a => L.compl (toLang a)
        | leaf => L.ofRe (toRe leaf)

  (* pattern text; every composite is parenthesised *)
  fun text ext p =
      case p of
          PEmpty => if ext then "[^\\x00-\\xff]" else "[]"
        | PEps => "()"
        | PChr c => String.str c
        | PAny => "."
        | PIn set => "[" ^ set ^ "]"
        | PNotIn set => "[^" ^ set ^ "]"
        | PAlt (a, b) => "(" ^ text ext a ^ "|" ^ text ext b ^ ")"
        | PCat (a, b) => "(" ^ text ext a ^ text ext b ^ ")"
        | PStar a => "(" ^ text ext a ^ "*)"
        | PRep (a, lo, hi) =>
            "(" ^ text ext a ^ "{" ^ Int.toString lo ^ "," ^ Int.toString hi ^ "})"
        | PAnd (a, b) => "(" ^ text ext a ^ "&" ^ text ext b ^ ")"
        | PNot a => "(~" ^ text ext a ^ ")"

  fun hasBool p =
      case p of
          PAnd _ => true
        | PNot _ => true
        | PAlt (a, b) => hasBool a orelse hasBool b
        | PCat (a, b) => hasBool a orelse hasBool b
        | PStar a => hasBool a
        | PRep (a, _, _) => hasBool a
        | _ => false

  val subsets = Vector.fromList ["a", "b", "c", "ab", "ac", "bc", "abc"]
  fun letter () = String.sub ("abc", rnd 3)

  fun genLeaf () =
      case rnd 12 of
          0 => PEps
        | 1 => PEmpty
        | 2 => PAny
        | 3 => PIn (Vector.sub (subsets, rnd 7))
        | 4 => PNotIn (Vector.sub (subsets, rnd 7))
        | _ => PChr (letter ())

  fun gen (d, bools) =
      if d = 0 then genLeaf ()
      else
        case rnd (if bools then 13 else 10) of
            0 => genLeaf ()
          | 1 => genLeaf ()
          | 2 => PAlt (gen (d - 1, bools), gen (d - 1, bools))
          | 3 => PAlt (gen (d - 1, bools), gen (d - 1, bools))
          | 4 => PCat (gen (d - 1, bools), gen (d - 1, bools))
          | 5 => PCat (gen (d - 1, bools), gen (d - 1, bools))
          | 6 => PCat (gen (d - 1, bools), gen (d - 1, bools))
          | 7 => PStar (gen (d - 1, bools))
          | 8 => let val lo = rnd 3 in PRep (gen (d - 1, bools), lo, lo + rnd 3) end
          | 9 => PRep (gen (d - 1, bools), 0, 1)
          | 10 => PAnd (gen (d - 1, bools), gen (d - 1, bools))
          | 11 => PNot (gen (d - 1, bools))
          | _ => PAnd (gen (d - 1, bools), PNot (gen (d - 1, bools)))

  fun genSubject () =
      CharVector.tabulate (rnd 8, fn _ => if rnd 15 = 0 then #"z" else letter ())

  (* every string over the four letters, by length then character order *)
  val nul = Char.chr 0
  fun allStrings (letters, maxLen) =
      let fun level 0 = [""]
            | level k =
                List.concat (List.map (fn c => List.map (fn w => String.str c ^ w) (level (k - 1)))
                                      letters)
      in List.concat (List.tabulate (maxLen + 1, level)) end
  val small4 = allStrings ([nul, #"a", #"b", #"c"], 4)
  val small3 = allStrings ([#"a", #"b", #"c"], 4)

  (* count the cases where the check fails, and remember the first *)
  val failures = ref 0
  val firstFailure = ref ""
  fun resetFailures () = (failures := 0; firstFailure := "")
  fun expect (what, ok) =
      if ok then ()
      else (if !failures = 0 then firstFailure := what else ();
            failures := !failures + 1)
  fun report name =
      (checkString name ("0 failures", Int.toString (!failures) ^ " failures"
                                       ^ (if !failures = 0 then "" else ", first: " ^ !firstFailure));
       resetFailures ())

  val big = {maxStates = 100000, maxWork = 100000000}

  fun run () =
    let
      (* ================= backfill for the original functions ============= *)
      val () = section "original API, direct cases"
      val digit = R.charSet Char.isDigit
      val () = checkBool "charSet isDigit matches 7" (true, R.matches digit "7")
      val () = checkBool "charSet isDigit rejects a" (false, R.matches digit "a")
      val () = checkBool "charSet isDigit rejects 77" (false, R.matches digit "77")
      val () = checkBool "charSet isDigit rejects empty" (false, R.matches digit "")
      val () = checkBool "charSet of nothing matches nothing"
                 (false, List.exists (fn c => R.matches (R.charSet (fn _ => false)) (String.str c))
                                     (List.tabulate (256, Char.chr)))
      val () = checkBool "anychar matches one char" (true, R.matches R.anychar "\n")
      val () = checkBool "anychar rejects empty" (false, R.matches R.anychar "")
      val () = checkBool "anychar rejects two" (false, R.matches R.anychar "ab")
      val () = checkBool "plus needs one" (false, R.matches (R.plus (R.chr #"a")) "")
      val () = checkBool "plus takes many" (true, R.matches (R.plus (R.chr #"a")) "aaa")
      val () = checkBool "opt takes none" (true, R.matches (R.opt (R.chr #"a")) "")
      val () = checkBool "opt takes one" (true, R.matches (R.opt (R.chr #"a")) "a")
      val () = checkBool "opt rejects two" (false, R.matches (R.opt (R.chr #"a")) "aa")
      val () = checkString "findAll a* in bab" ("(0,0)(1,1)(2,0)(3,0)", spans (R.findAll (R.compile "a*") "bab"))
      val () = checkString "replaceAll a* in bab" ("-b--b-", R.replaceAll (R.compile "a*") (fn _ => "-") "bab")
      val () = checkString "replace on an empty match" ("-abc", R.replace (R.compile "x*") (fn _ => "-") "abc")
      val () = checkString "Syntax: missing )" ("missing )", syntaxOf "(ab")
      val () = checkString "Syntax: trailing backslash" ("trailing backslash", syntaxOf "ab\\")
      val () = checkString "Syntax: unterminated class" ("unterminated character class", syntaxOf "[ab")
      val () = checkString "Syntax: trailing input" ("unexpected trailing input at 1", syntaxOf "a)b")
      val () = checkString "Syntax: m > n" ("quantifier range {m,n} has m > n", syntaxOf "a{3,2}")
      val () = checkString "Syntax: nothing to repeat" ("nothing to repeat", syntaxOf "a|+")
      val () = checkBool "[a-] has a" (true, R.matchStr "[a-]" "a")
      val () = checkBool "[a-] has -" (true, R.matchStr "[a-]" "-")
      val () = checkBool "[a-] lacks b" (false, R.matchStr "[a-]" "b")
      val () = checkBool "[-a] has -" (true, R.matchStr "[-a]" "-")
      val () = checkBool "[^a-c] has d" (true, R.matchStr "[^a-c]" "d")
      val () = checkBool "[^a-c] lacks b" (false, R.matchStr "[^a-c]" "b")
      val () = checkBool "[] matches nothing" (false, R.matchStr "[]" "" orelse R.matchStr "[]" "a")
      val () = checkBool "[]a] is an empty class, then a]" (false, R.matchStr "[]a]" "a]" orelse R.matchStr "[]a]" "]")
      val () = checkBool "a{0} is empty" (true, R.matchStr "a{0}" "" andalso not (R.matchStr "a{0}" "a"))
      val () = checkBool "a{2}{3} is six" (true, R.matchStr "a{2}{3}" "aaaaaa" andalso not (R.matchStr "a{2}{3}" "aaaaa"))
      val () = checkBool "a{02} is two" (true, R.matchStr "a{02}" "aa" andalso not (R.matchStr "a{02}" "a"))
      val () = checkBool "a{2 is literal" (true, R.matchStr "a{2" "a{2")
      val () = checkBool "empty alternative and group" (true, R.matchStr "a|" "" andalso R.matchStr "()" "" andalso R.matchStr "a()b" "ab")

      (* ================= character sets ================================ *)
      val () = section "character sets"
      val () = checkString "charRange members" ("SOME cdef", "SOME " ^ valOf (R.classChars (R.charRange (#"c", #"f"))))
      val () = checkBool "charRange reversed is empty" (true, R.isEmpty (R.charRange (#"f", #"c")))
      val () = checkBool "charRange of one equals chr" (true, R.compare (R.charRange (#"q", #"q"), R.chr #"q") = EQUAL)
      val () = checkBool "charRange equals the same charSet"
                 (true, R.compare (R.charRange (#"0", #"9"), digit) = EQUAL)
      val () = checkString "charList sorts and dedupes" ("<abz>", strOpt (R.classChars (R.charList "zabba")))
      val () = checkBool "charList of nothing is empty" (true, R.isEmpty (R.charList ""))
      val () = checkBool "charList matches only members"
                 (true, R.matches (R.charList "xyz") "y" andalso not (R.matches (R.charList "xyz") "a"))
      val () = checkInt "notChars digit has 246 members"
                 (246, String.size (valOf (R.classChars (valOf (R.notChars digit)))))
      val () = checkBool "notChars twice is the class" (true,
                 R.compare (valOf (R.notChars (valOf (R.notChars digit))), digit) = EQUAL)
      val () = checkBool "notChars anychar is empty" (true, R.isEmpty (valOf (R.notChars R.anychar)))
      val () = checkBool "notChars empty is anychar" (true,
                 R.compare (valOf (R.notChars R.empty), R.anychar) = EQUAL)
      val () = checkBool "notChars of a non-class" (false, isSome (R.notChars (R.compile "ab")))
      val () = checkBool "classChars of a non-class" (false, isSome (R.classChars (R.star (R.chr #"a"))))
      val () = checkString "classChars of empty" ("<>", strOpt (R.classChars R.empty))
      val () = checkInt "classChars anychar" (256, String.size (valOf (R.classChars R.anychar)))
      fun classList r = String.concatWith " " (List.map (fn c =>
                          let val m = valOf (R.classChars c)
                          in if String.size m > 6 then Int.toString (String.size m) else m end)
                          (R.classes r))
      val () = checkString "classes of [a-c]x|b" ("253 ac b", classList (R.compile "[a-c]x|b"))
      val () = checkString "classes look only at what comes next" ("255 a", classList (R.compile "a[0-9]"))
      val () = checkString "classes look past a nullable head" ("245 10 a", classList (R.compile "a*[0-9]"))
      val () = checkString "classes of eps" ("256", classList R.eps)
      val () = checkInt "classes can be all 256"
                 (256, List.length (R.classes (List.foldl (fn (c, r) => R.alt (R.cat (R.chr c, R.charRange (nul, c)), r))
                                                          R.empty (List.tabulate (256, Char.chr)))))

      (* ================= boolean operators ============================= *)
      val () = section "intersection and complement"
      val a = R.chr #"a" and b = R.chr #"b"
      val ab = R.compile "(a|b)*"
      val evenLen = R.compile "(..)*"
      val la = L.ofRe a and lb = L.ofRe b and lab = L.ofRe ab and lev = L.ofRe evenLen
      val () = checkBool "inter keeps common strings" (true,
                 L.matches (L.inter (lab, lev)) "abba" andalso not (L.matches (L.inter (lab, lev)) "aba")
                 andalso not (L.matches (L.inter (lab, lev)) "abca"))
      val () = checkBool "compl flips" (true,
                 L.matches (L.compl la) "" andalso L.matches (L.compl la) "b"
                 andalso L.matches (L.compl la) "aa" andalso not (L.matches (L.compl la) "a"))
      val () = checkBool "double complement is the same expression" (true, L.compare (L.compl (L.compl lab), lab) = EQUAL)
      val () = checkBool "inter is idempotent" (true, L.compare (L.inter (lab, lab), lab) = EQUAL)
      val () = checkBool "inter is commutative" (true, L.compare (L.inter (lab, lev), L.inter (lev, lab)) = EQUAL)
      val () = checkBool "inter is associative" (true,
                 L.compare (L.inter (la, L.inter (lab, lev)), L.inter (L.inter (la, lab), lev)) = EQUAL)
      val () = checkBool "inter with empty is empty" (true, L.isEmpty (L.inter (lab, L.empty)) andalso L.isEmpty (L.inter (L.empty, lab)))
      val () = checkBool "inter with everything is the other" (true,
                 L.compare (L.inter (lab, L.compl L.empty), lab) = EQUAL
                 andalso L.compare (L.inter (L.ofRe (R.star R.anychar), lab), lab) = EQUAL)
      val () = checkBool "compl of everything is empty, and back" (true,
                 L.compare (L.compl L.empty, L.all) = EQUAL andalso
                 L.isEmpty (L.compl (L.compl L.empty)) andalso L.isEmpty (L.compl (L.ofRe (R.star R.anychar))))
      val () = checkBool "compl empty matches anything" (true,
                 L.matches (L.compl L.empty) "" andalso L.matches (L.compl L.empty) "xyz")
      val () = checkBool "alt with everything is everything" (true,
                 L.compare (L.alt (lab, L.all), L.all) = EQUAL)
      val () = checkBool "a and b is empty only semantically" (true,
                 not (L.isEmpty (L.inter (la, lb))) andalso isEmptyLangL (L.inter (la, lb)))
      val () = checkBool "nullable of compl and inter" (true,
                 L.nullable (L.compl la) andalso not (L.nullable (L.compl L.eps))
                 andalso L.nullable (L.inter (lab, lev)) andalso not (L.nullable (L.inter (lab, la))))
      val () = checkBool "find with a complement" (true,
                 spanOpt (L.findFrom (L.inter (L.ofRe (R.compile "[a-z]+"), L.compl (L.ofRe (R.compile "if|do")))) ("if do iffy", 0)) = "(0,1)")

      (* ================= inspection ==================================== *)
      val () = section "inspection"
      val () = checkBool "isEmpty empty" (true, R.isEmpty R.empty)
      val () = checkBool "isEmpty eps" (false, R.isEmpty R.eps)
      val () = checkBool "isEmpty after a dead derivative" (true, R.isEmpty (R.derivative (#"x", R.compile "abc")))
      val () = checkBool "compare is reflexive on a pattern" (true, R.compare (R.compile "a(b|c)*", R.compile "a(c|b)*") = EQUAL)
      val () = checkBool "compare is antisymmetric" (true,
                 (R.compare (a, b) = LESS andalso R.compare (b, a) = GREATER)
                 orelse (R.compare (a, b) = GREATER andalso R.compare (b, a) = LESS))
      val () = checkInt "size of empty" (1, R.nodeCount R.empty)
      val () = checkInt "size of abc" (5, R.nodeCount (R.compile "abc"))
      val () = checkInt "size of (a|b)*" (4, R.nodeCount ab)
      val () = checkInt "size of a 100000-character literal" (199999, R.nodeCount (case R.compileResult (rep (100000, "a")) of R.Ok r => r | _ => R.empty))

      (* ================= language queries ============================== *)
      val () = section "language queries"
      val () = checkBool "equiv (a|b)* and (a*b*)*" (true, equivR (ab, R.compile "(a*b*)*"))
      val () = checkBool "equiv tells a* from a+" (false, equivR (R.compile "a*", R.compile "a+"))
      val () = checkBool "equiv by De Morgan" (true,
                 equivL (L.compl (L.alt (la, lev)), L.inter (L.compl la, L.compl lev)))
      val () = checkBool "equiv of two spellings of empty" (true, equivL (L.inter (la, lb), L.empty))
      val () = checkBool "subset a+ in a*" (true, subsetR (R.compile "a+", R.compile "a*"))
      val () = checkBool "subset a* not in a+" (false, subsetR (R.compile "a*", R.compile "a+"))
      val () = checkBool "subset of everything" (true, subsetL (lab, L.all))
      val () = checkBool "empty is a subset" (true, subsetR (R.empty, R.empty))
      val () = checkBool "isEmptyLang empty" (true, isEmptyLangL L.empty)
      val () = checkBool "isEmptyLang eps" (false, isEmptyLangL L.eps)
      val () = checkBool "isEmptyLang of a class of nothing" (true, isEmptyLangL (L.ofRe (R.cat (a, R.charSet (fn _ => false)))))
      val () = checkBool "isEmptyLang of r and not r" (true, isEmptyLangL (L.inter (lab, L.compl lab)))
      val () = checkString "witness of empty" ("none", strOpt (witnessR R.empty))
      val () = checkString "witness of eps" ("<>", strOpt (witnessR R.eps))
      val () = checkString "witness prefers short, then early letters" ("<ax>", strOpt (witnessR (R.compile "b[xy]z|a[x-z]|cc")))
      val () = checkString "witness of a difference" ("<ab>",
                 strOpt (witnessL (L.inter (L.ofRe (R.compile "a(b|c)*"), L.compl (L.ofRe (R.compile "a(cb*)*"))))))
      val () = checkString "witness uses the smallest member" ("<\\^@>", strOpt (witnessL (L.compl L.eps)))
      val () = checkString "witness of a 300-step count" (rep (300, "a"),
                 valOf (witnessR (case R.compileResult "a{300,400}" of R.Ok r => r | _ => R.empty)))
      val () = checkStringList "enumerate (a|b)c? to 2" (["a", "b", "ac", "bc"], enumerateR (R.compile "(a|b)c?") 2)
      val () = checkStringList "enumerate a* to 3" (["", "a", "aa", "aaa"], enumerateR (R.compile "a*") 3)
      val () = checkStringList "enumerate to 0" ([""], enumerateR (R.compile "a*") 0)
      val () = checkStringList "enumerate below 0" ([], enumerateR (R.compile "a*") ~1)
      val () = checkStringList "enumerate empty" ([], enumerateR R.empty 5)
      val () = checkInt "enumerate . gives 256" (256, List.length (enumerateR R.anychar 3))
      val () = checkStringList "enumerate with a complement" (["", "b", "ab", "ba", "bb"],
                 enumerateL (L.inter (lab, L.compl (L.ofRe (R.compile "a+")))) 2)
      val hugeBound = ref (valOf Int.maxInt)
      val () = checkStringList "enumerate a finite language with a huge bound" (["ab", "abc"],
                 enumerateR (R.compile "abc?") (!hugeBound))
      val () = checkBool "reverse abc" (true,
                 R.matches (R.reverse (R.compile "abc")) "cba" andalso not (R.matches (R.reverse (R.compile "abc")) "abc"))
      val () = checkBool "reverse twice is equivalent" (true,
                 equivR (R.reverse (R.reverse (R.compile "a(b|cd)*e")), R.compile "a(b|cd)*e"))
      val () = checkBool "reverse of a 100000-character literal" (true,
                 let val s = CharVector.tabulate (100000, fn i => Char.chr (97 + i mod 26))
                     val r = case R.compileResult s of R.Ok r => r | _ => R.empty
                 in R.matches (R.reverse r) (String.implode (List.rev (String.explode s))) end)
      val () = checkBool "caseFold letters" (true,
                 let val r = R.caseFold (R.compile "ab[c-e]1")
                 in R.matches r "ABD1" andalso R.matches r "aBe1" andalso not (R.matches r "abf1") end)
      val () = checkBool "caseFold leaves other characters alone" (true,
                 let val r = R.caseFold (R.compile "[@\\[]")
                 in R.matches r "@" andalso R.matches r "[" andalso not (R.matches r "`") andalso not (R.matches r "{") end)
      val () = checkString "caseFold of a class" ("<ABCXYZabcxyz>", strOpt (R.classChars (R.caseFold (R.compile "[a-cX-Z]"))))
      val () = checkInt "caseFold of a negated class" (256, String.size (valOf (R.classChars (R.caseFold (R.compile "[^a]")))))
      val () = checkBool "caseFold under complement" (true,
                 let val r = L.caseFold (L.compl (L.ofRe (R.compile "a")))
                 in not (L.matches r "A") andalso not (L.matches r "a") andalso L.matches r "b" end)

      (* ================= searching ===================================== *)
      val () = section "one-pass search"
      val aplus = R.compile "a+"
      val () = checkString "findFrom 0" ("(1,3)", spanOpt (R.findFrom aplus ("baaab", 0)))
      val () = checkString "findFrom inside a match" ("(2,2)", spanOpt (R.findFrom aplus ("baaab", 2)))
      val () = checkString "findFrom past the last match" ("none", spanOpt (R.findFrom aplus ("baaab", 4)))
      val () = checkString "findFrom at the end, empty match" ("(3,0)", spanOpt (R.findFrom (R.compile "a*") ("bbb", 3)))
      val () = checkString "findFrom beyond the end" ("none", spanOpt (R.findFrom (R.compile "a*") ("bbb", 4)))
      val () = checkString "findFrom negative index" ("none", spanOpt (R.findFrom (R.compile "a*") ("bbb", ~1)))
      val () = checkString "findFrom prefers the leftmost start over an earlier end" ("(0,4)",
                 spanOpt (R.findFrom (R.compile "abcd|c") ("abcd", 0)))
      val () = checkString "findFrom falls back to the later start" ("(2,1)",
                 spanOpt (R.findFrom (R.compile "abcd|c") ("abce", 0)))
      val () = checkString "findFrom longest among the leftmost" ("(0,2)", spanOpt (R.findFrom (R.compile "a|aa") ("aaa", 0)))
      val () = checkString "findFrom of empty" ("none", spanOpt (R.findFrom R.empty ("abc", 0)))
      val () = checkString "findAllFrom from 0" ("(0,0)(1,1)(2,0)(3,0)", spans (R.findAllFrom (R.compile "a*") ("bab", 0)))
      val () = checkString "findAllFrom from 2" ("(2,0)(3,0)", spans (R.findAllFrom (R.compile "a*") ("bab", 2)))
      val () = checkString "findAllFrom out of range" ("", spans (R.findAllFrom (R.compile "a*") ("bab", 9)))
      val () = checkString "matchPrefix longest" ("some 3", "some " ^ intOpt (R.matchPrefix (R.compile "a|aab|aa") "aabb"))
      val () = checkString "matchPrefix none" ("none", intOpt (R.matchPrefix aplus "baa"))
      val () = checkString "matchPrefix empty" ("0", intOpt (R.matchPrefix (R.compile "a*") "baa"))
      val () = checkInt "count" (3, R.count (R.compile "[0-9]+") "a1b22c333")
      val () = checkInt "count with empty matches" (4, R.count (R.compile "a*") "bab")
      val () = checkInt "count none" (0, R.count aplus "bbb")
      val () = checkStringList "split on commas" (["a", "b", "", "c"], R.split (R.compile ",") "a,b,,c")
      val () = checkStringList "split with no match" (["abc"], R.split (R.compile ",") "abc")
      val () = checkStringList "split the empty string" ([""], R.split (R.compile ",") "")
      val () = checkStringList "split at the edges" (["", "a", ""], R.split (R.compile ",") ",a,")
      val () = checkStringList "split on empty matches" (["", "b", "", "b", ""], R.split (R.compile "a*") "bab")
      val () = checkStringList "split on runs" (["x", "y", "z"], R.split (R.compile "[ ,]+") "x, y ,z")

      val () = section "large inputs"
      val as100k = rep (100000, "a")
      val () = checkString "findFrom a*b in 100000 a" ("none", spanOpt (R.findFrom (R.compile "a*b") (as100k, 0)))
      val () = checkString "findFrom a*b at the end of 100000 a" ("(0,100001)",
                 spanOpt (R.findFrom (R.compile "a*b") (as100k ^ "b", 0)))
      val () = checkString "findFrom (a|b)*c skips nothing" ("(0,100001)",
                 spanOpt (R.findFrom (R.compile "(a|b)*c") (as100k ^ "c", 0)))
      val text100k = CharVector.tabulate (100000, fn i => if i mod 5 = 4 then #" " else Char.chr (48 + i mod 10))
      val () = checkInt "count words in 100000 characters" (20000, R.count (R.compile "[0-9]+") text100k)
      val () = checkInt "split 100000 characters" (20001, List.length (R.split (R.compile " ") text100k))
      val () = checkInt "findAllFrom the middle" (10000, List.length (R.findAllFrom (R.compile "[0-9]+") (text100k, 50000)))
      val () = checkString "matchPrefix of 100000" ("100000", intOpt (R.matchPrefix (R.compile "a*") as100k))
      val () = checkInt "escape 100000 characters" (200000, String.size (R.escape (rep (100000, "."))))
      val () = checkInt "charList of 100000 characters" (1, String.size (valOf (R.classChars (R.charList as100k))))
      val lit = case R.compileResult as100k of R.Ok r => r | _ => R.empty
      val () = checkBool "compileResult of a 100000-character literal" (true, R.matches lit as100k andalso not (R.matches lit (as100k ^ "a")))
      val () = checkInt "toString of a 100000-character literal" (100000, String.size (R.toString lit))
      val manyAlts = String.concatWith "|" (List.tabulate (2000, fn i => "w" ^ Int.toString i))
      val alts = case R.compileResult manyAlts of R.Ok r => r | _ => R.empty
      val () = checkBool "compileResult of 2000 alternatives" (true,
                 R.matches alts "w1999" andalso R.matches alts "w0" andalso not (R.matches alts "w2000"))
      val deep = rep (50000, "(") ^ "a" ^ rep (50000, ")")
      val () = checkString "compileResult of 50000 nested groups" ("ok", compiledStr (R.compileResult deep))
      val () = checkString "compileResult of 50000 unclosed groups" ("50000: missing )", compiledStr (R.compileResult (rep (50000, "("))))
      val () = checkString "RederivLang.compile of 50000 tildes" ("ok", compiledStr (L.compile (rep (50000, "~") ^ "a")))
      val counted = case R.compileResult "x{1,255}" of R.Ok r => r | _ => R.empty
      val () = checkBool "x{1,255} from compileResult" (true,
                 R.matches counted (rep (255, "x")) andalso R.matches counted "x"
                 andalso not (R.matches counted "") andalso not (R.matches counted (rep (256, "x"))))
      val label = case R.compileResult "[a-z0-9]{1,63}" of R.Ok r => r | _ => R.empty
      val () = checkBool "[a-z0-9]{1,63} from compileResult" (true,
                 R.matches label (rep (63, "q")) andalso not (R.matches label (rep (64, "q"))))
      val lit3000 = rep (3000, "ab")
      val dfaLit = D.build big (case R.compileResult lit3000 of R.Ok r => r | _ => R.empty)
      val () = checkInt "DFA of a 6000-character literal" (6002, D.numStates dfaLit)
      val () = checkBool "DFA matches it" (true, D.matches dfaLit lit3000 andalso not (D.matches dfaLit (lit3000 ^ "a")))
      val () = checkInt "minimize keeps a chain" (6002, D.numStates (D.minimize dfaLit))
      val dfaStar = D.build big (R.compile "(a|b)*c")
      val () = checkString "DFA longestPrefix over 100000" ("100001", intOpt (D.longestPrefix dfaStar (as100k ^ "c", 0)))
      val () = checkBool "DFA matches over 100000" (true, D.matches dfaStar (as100k ^ "c") andalso not (D.matches dfaStar as100k))
      val () = checkInt "DFA findAll over 100000" (20000, List.length (D.findAll (D.build big (R.compile "[0-9]+")) text100k))

      (* ================= compileResult ================================= *)
      val () = section "compileResult"
      val () = checkString "position: missing )" ("3: missing )", compiledStr (R.compileResult "(ab"))
      val () = checkString "position: trailing backslash" ("2: trailing backslash", compiledStr (R.compileResult "ab\\"))
      val () = checkString "position: unterminated class" ("1: unterminated character class", compiledStr (R.compileResult "a[bc"))
      val () = checkString "position: trailing input" ("1: unexpected trailing input at 1", compiledStr (R.compileResult "a)b"))
      val () = checkString "position: m > n" ("1: quantifier range {m,n} has m > n", compiledStr (R.compileResult "a{3,2}"))
      val () = checkString "position: nothing to repeat" ("2: nothing to repeat", compiledStr (R.compileResult "a|+"))
      val () = checkString "position: count too large" ("2: quantifier count too large", compiledStr (R.compileResult "ab{1000001}"))
      val () = checkString "position: second count too large" ("1: quantifier count too large", compiledStr (R.compileResult "a{1,99999999999999999999}"))
      val () = checkString "a large count in a literal brace is fine" ("ok", compiledStr (R.compileResult "a{99999999999999999999x"))
      val () = checkString "the empty pattern" ("ok", compiledStr (R.compileResult ""))
      (* random text over the characters that matter to the parser: both
         parsers must agree on the message, or on the language *)
      val alphabet = "ab(|)*+?[]^-{},0123\\."
      fun randomPattern () = CharVector.tabulate (rnd 9, fn _ => String.sub (alphabet, rnd (String.size alphabet)))
      val probes = ["", "a", "b", "ab", "ba", "aab", "abab", "a{", "{2}", "-", "^", "0", "a,", "]", "\\", "aaaa", "bbb", "a1", "(", "."]
      val rejected = ref 0
      val () =
          let fun loop 0 = ()
                | loop k =
                    let val p = randomPattern ()
                        val old = (SOME (R.compile p), "") handle R.Syntax m => (NONE, m)
                    in (case (old, R.compileResult p) of
                            ((NONE, m), R.Bad {msg, pos}) =>
                              (rejected := !rejected + 1;
                               expect ("message for " ^ p, m = msg andalso pos >= 0 andalso pos <= String.size p))
                          | ((SOME r, _), R.Ok r') =>
                              expect ("language of " ^ p,
                                      equivR (r, r')
                                      andalso List.all (fn s => R.matches r s = R.matches r' s) probes)
                          | _ => expect ("verdict for " ^ p, false));
                       loop (k - 1)
                    end
          in loop 4000 end
      val () = report "compile and compileResult agree on 4000 random patterns"
      (* the same comparison on the corners of the class and quantifier rules *)
      val corners = ["[a-]", "[-a]", "[a-c-]", "[^a-]", "[]", "[^]", "[]a]", "[a-", "[z-a]", "[a-b-c]", "[--0]", "[a\\]",
                     "[\\]]", "[[]", "[a^]", "[^^]", "a{2}{3}", "a{,2}", "a{2,}", "a{2,3", "a{0,0}", "a{1,2}{2}", "(a|)", "(|)",
                     "a||b", "()*", "a**", "a+?", ".{2}", "\\{2}", "\\", "\\a{2}", "a{1000001,}", "a{2,1000001}", "a{3,2}{1000001}"]
      val cornerProbes = probes @ ["]", "a]", "-", "a-", "\\", "\\\\", "^", "[", "c", "aaaaaa", "a{,2}", "a{2,3", "b-", "0", "."]
      val () = List.app (fn p =>
                 case ((SOME (R.compile p), "") handle R.Syntax m => (NONE, m), R.compileResult p) of
                     ((NONE, m), R.Bad {msg, ...}) => expect ("message for " ^ p, m = msg)
                   | ((SOME r, _), R.Ok r') =>
                       expect ("language of " ^ p,
                               equivR (r, r') andalso List.all (fn s => R.matches r s = R.matches r' s) cornerProbes)
                   | _ => expect ("verdict for " ^ p, false)) corners
      val () = report "compile and compileResult agree on the corner cases"
      val () = checkBool "a good share of those were rejected, and accepted" (true, !rejected > 500 andalso !rejected < 3500)

      (* ================= extended syntax =============================== *)
      val () = section "extended syntax"
      fun ext p = R.compileExt p
      fun mx p s = R.matches (ext p) s
      fun ml p s = L.matches (lang p) s
      fun setOf p = strOpt (R.classChars (ext p))
      val () = checkString "\\d" ("<0123456789>", setOf "\\d")
      val () = checkString "\\w" ("<0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ_abcdefghijklmnopqrstuvwxyz>", setOf "\\w")
      val () = checkString "\\s" ("<\\t\\n\\v\\f\\r >", setOf "\\s")
      val () = checkInt "\\D" (246, String.size (valOf (R.classChars (ext "\\D"))))
      val () = checkInt "\\W" (193, String.size (valOf (R.classChars (ext "\\W"))))
      val () = checkInt "\\S" (250, String.size (valOf (R.classChars (ext "\\S"))))
      val () = checkBool "\\n \\t \\r \\f \\v \\0" (true, mx "\\n\\t\\r\\f\\v\\0" "\n\t\r\f\v\000")
      val () = checkBool "\\x41 and \\xfF" (true, mx "\\x41\\xfF" ("A" ^ String.str (Char.chr 255)))
      val () = checkString "\\x with one digit" ("\\x needs two hexadecimal digits", syntaxExt "a\\x4")
      val () = checkString "\\x with a bad digit" ("1: \\x needs two hexadecimal digits", compiledStr (R.compileExtResult "a\\x4g"))
      val () = checkString "unknown escape" ("0: unknown escape", compiledStr (R.compileExtResult "\\q"))
      val () = checkString "a backslash-digit is reserved" ("0: unknown escape", compiledStr (R.compileExtResult "\\1"))
      val () = checkBool "backslash-punctuation is literal" (true, mx "\\.\\*\\\\\\&\\~\\^\\$\\-" ".*\\&~^$-")
      val () = checkString "trailing backslash" ("1: trailing backslash", compiledStr (R.compileExtResult "a\\"))
      val () = checkString "escapes in a class" ("<\\t\\n0123456789]>", setOf "[\\d\\n\\t\\]]")
      val () = checkString "a complement escape in a class" ("<0123456789_>", setOf "[^\\W\\x41-\\x5aa-z]")
      val () = checkString "] first is a member" ("<]a>", setOf "[]a]")
      val () = checkString "] first in a negated class" ("254", Int.toString (String.size (valOf (R.classChars (ext "[^]a]")))))
      val () = checkString "] first as a range start" ("<]^_>", setOf "[]-_]")
      val () = checkString "- first and last" ("<-a>", setOf "[-a]" ^ "")
      val () = checkString "- last" ("<-a>", setOf "[a-]")
      val () = checkString "a range of escapes" ("<ABC>", setOf "[\\x41-\\x43]")
      val () = checkString "[:alpha:]" ("<ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz>", setOf "[[:alpha:]]")
      val () = checkString "[:digit:] with more" ("<0123456789_x>", setOf "[_[:digit:]x]")
      val () = checkString "[:upper:][:lower:] sizes" ("26 26",
                 Int.toString (String.size (valOf (R.classChars (ext "[[:upper:]]")))) ^ " "
                 ^ Int.toString (String.size (valOf (R.classChars (ext "[[:lower:]]")))))
      val () = checkString "[:xdigit:]" ("<0123456789ABCDEFabcdef>", setOf "[[:xdigit:]]")
      val () = checkString "[:blank:]" ("<\\t >", setOf "[[:blank:]]")
      val () = checkString "[:space:]" ("<\\t\\n\\v\\f\\r >", setOf "[[:space:]]")
      val () = checkString "[:punct:]" ("<!\\\"#$%&'()*+,-./:;<=>?@[\\\\]^_`{|}~>", setOf "[[:punct:]]")
      fun sizeOf p = String.size (valOf (R.classChars (ext p)))
      val () = checkIntList "sizes of alnum print graph cntrl" ([62, 95, 94, 33],
                 [sizeOf "[[:alnum:]]", sizeOf "[[:print:]]", sizeOf "[[:graph:]]", sizeOf "[[:cntrl:]]"])
      val () = checkBool "print is graph plus space; cntrl is the rest of ASCII" (true,
                 equivR (ext "[[:print:]]", ext "[[:graph:] ]")
                 andalso equivR (ext "[[:cntrl:][:print:]]", ext "[\\x00-\\x7f]")
                 andalso equivR (ext "[[:alnum:][:punct:]]", ext "[[:graph:]]"))
      val () = checkString "negated POSIX class" ("246", Int.toString (sizeOf "[^[:digit:]]"))
      val () = checkString "unknown POSIX class" ("1: unknown POSIX class", compiledStr (R.compileExtResult "[[:word:]]"))
      val () = checkString "malformed POSIX class" ("1: malformed POSIX class", compiledStr (R.compileExtResult "[[:alpha]]"))
      val () = checkString "unfinished POSIX class" ("1: malformed POSIX class", compiledStr (R.compileExtResult "[[:alpha"))
      val () = checkString "collating element" ("1: collating elements are not supported", compiledStr (R.compileExtResult "[[.a.]]"))
      val () = checkString "equivalence class" ("2: collating elements are not supported", compiledStr (R.compileExtResult "[a[=a=]]"))
      val () = checkString "a lone [ in a class" ("<[a>", setOf "[a[]")
      val () = checkString "reversed range" ("1: reversed range", compiledStr (R.compileExtResult "[z-a]"))
      val () = checkString "reversed range after ]" ("1: reversed range", compiledStr (R.compileExtResult "[]-A]"))
      val () = checkString "a set as a range start" ("3: a class cannot be a range endpoint", compiledStr (R.compileExtResult "[\\d-z]"))
      val () = checkString "a set as a range end" ("3: a class cannot be a range endpoint", compiledStr (R.compileExtResult "[a-\\d]"))
      val () = checkString "a POSIX class as a range end" ("3: a class cannot be a range endpoint", compiledStr (R.compileExtResult "[a-[:digit:]]"))
      val () = checkString "unterminated class" ("2: unterminated character class", compiledStr (R.compileExtResult "ab[]a"))
      val () = checkString "unterminated class after an escape" ("0: unterminated character class", compiledStr (R.compileExtResult "[\\d"))
      val () = checkString "a class ending in a backslash" ("2: trailing backslash", compiledStr (R.compileExtResult "[a\\"))
      val () = checkString "the empty class is gone" ("0: unterminated character class", compiledStr (R.compileExtResult "[]"))
      val () = checkBool "the class of nothing" (true, R.isEmpty (ext "[^\\x00-\\xff]"))
      val () = checkBool ". and a negated class take newline" (true, mx ".[^a]" "\n\n")
      val () = checkString "^ is reserved" ("0: anchors are not supported; write \\^ or \\$", compiledStr (R.compileExtResult "^a"))
      val () = checkString "$ is reserved" ("1: anchors are not supported; write \\^ or \\$", compiledStr (R.compileExtResult "a$"))
      val () = checkBool "^ in a class is fine" (true, mx "[a^]" "^")
      val () = checkBool "& intersects" (true, ml "[a-c]+&.*b.*" "abc" andalso not (ml "[a-c]+&.*b.*" "aca"))
      val () = checkBool "& binds tighter than |" (true, ml "a&b|c" "c" andalso not (ml "a&b|c" "a"))
      val () = checkBool "& binds looser than concatenation" (true, ml "ab&a." "ab" andalso not (ml "ab&a." "a"))
      val () = checkBool "~ takes one repetition" (true,
                 ml "~a*b" "bb" andalso ml "~a*b" "abab" andalso not (ml "~a*b" "aab") andalso not (ml "~a*b" "b"))
      val () = checkBool "~ of a group" (true, ml "~(ab)" "a" andalso ml "~(ab)" "" andalso not (ml "~(ab)" "ab"))
      val () = checkBool "~~ cancels" (true, L.compare (lang "~~(ab)", lang "ab") = EQUAL andalso L.compare (lang "~~~(ab)", lang "~(ab)") = EQUAL)
      val () = checkString "~ with nothing after it" ("1: nothing to complement", compiledStr (L.compile "a~"))
      val () = checkString "~ before |" ("0: nothing to complement", compiledStr (L.compile "~|a"))
      val () = checkString "~ before a quantifier" ("1: nothing to repeat", compiledStr (L.compile "~*"))
      val () = checkBool "& with an empty side" (true, ml "a*&" "" andalso not (ml "a*&" "a"))
      val () = checkString "& is reserved in compileExt" ("1: & and ~ need RederivLang; write \\& or \\~", compiledStr (R.compileExtResult "a&b"))
      val () = checkString "~ is reserved in compileExt" ("0: & and ~ need RederivLang; write \\& or \\~", compiledStr (R.compileExtResult "~a"))
      val () = checkBool "& and ~ in a class or escaped are fine in both" (true,
                 mx "[&~]\\&\\~" "~&~" andalso ml "[&~]\\&\\~" "~&~")
      val () = checkBool "& and ~ are plain in compile" (true, R.matchStr "a&~b" "a&~b")
      val () = checkBool "\\d is the letter d in compile" (true, R.matchStr "\\d" "d" andalso not (R.matchStr "\\d" "5"))
      val () = checkBool "quantifiers still work" (true, mx "\\d{2,3}" "123" andalso not (mx "\\d{2,3}" "1") andalso mx "a{x" "a{x")
      val () = checkString "compileExt raises the message" ("reversed range", syntaxExt "[z-a]")
      val () = checkString "compileExt trailing input" ("unexpected trailing input at 1", syntaxExt "a)")
      val () = checkBool "a keyword filter" (true,
                 let val ident = lang "[[:alpha:]_]\\w*&~(if|then|else)"
                 in L.matches ident "iffy" andalso L.matches ident "_x1" andalso not (L.matches ident "then")
                    andalso not (L.matches ident "1x") end)
      (* no exception escapes the result functions, whatever the bytes *)
      val () =
          let val chars = "ab[]:^-\\dxX0f(|)&~*+?{},.=$" ^ String.str (Char.chr 200)
              fun loop 0 = ()
                | loop k =
                    let val p = CharVector.tabulate (rnd 10, fn _ => String.sub (chars, rnd (String.size chars)))
                        val ok = (case R.compileExtResult p of
                                      R.Ok r => equivR (R.compileExt (R.toString r), r)
                                    | R.Bad {pos, ...} => pos >= 0 andalso pos <= String.size p)
                                 handle _ => false
                        val okL = (case (L.compile p, R.compileExtResult p) of
                                       (R.Ok l, R.Ok r) => equivL (l, L.ofRe r)
                                                           andalso equivL (lang (L.toString l), l)
                                     | (R.Ok l, R.Bad {msg, ...}) =>
                                         String.isPrefix "& and ~" msg
                                         andalso equivL (lang (L.toString l), l)
                                     | (R.Bad {pos, ...}, R.Bad _) => pos >= 0 andalso pos <= String.size p
                                     | (R.Bad _, R.Ok _) => false)
                                  handle _ => false
                    in expect (String.toString p, ok);
                       expect ("lang " ^ String.toString p, okL); loop (k - 1) end
          in loop 6000 end
      val () = report "both extended parsers on 6000 random strings: no exception, printable round trip"

      (* ================= printing ====================================== *)
      val () = section "printing"
      fun show p = R.toString (ext p)
      val () = checkString "toString literal" ("abc", show "abc")
      val () = checkString "toString of the empty language" ("[^\\x00-\\xff]", R.toString R.empty)
      val () = checkString "toString of eps" ("()", R.toString R.eps)
      val () = checkString "toString anychar" (".", R.toString R.anychar)
      val () = checkString "toString star of a group" ("(ab)*", show "(ab)*")
      val () = checkString "toString optional" ("ab?", show "ab?")
      val () = checkString "toString optional group" ("(c|ab)?", show "(c|ab|)")
      val () = checkString "toString class" ("[0-9A-Fa-f]", show "[[:xdigit:]]")
      val () = checkString "toString picks the shorter negation" ("[^0-9]", show "\\D")
      val () = checkString "toString escapes in a class" ("[\\-\\[-\\^]", show "[]\\[\\\\^-]")
      val () = checkString "toString metacharacters" ("\\(\\)\\[\\]\\{\\}\\.\\*\\+\\?\\|\\\\\\&\\~\\^\\$",
                 R.toString (List.foldr (fn (c, r) => R.cat (R.chr c, r)) R.eps (String.explode "()[]{}.*+?|\\&~^$")))
      val () = checkString "toString control characters" ("\\n\\t\\r\\x00\\x7f\\xff", show "\\n\\t\\r\\0\\x7f\\xFF")
      val () = checkString "toString intersection and complement" ("a*&~(ab)", L.toString (lang "~(ab)&a*"))
      val () = checkString "toString alternation inside concatenation" ("a(b|c)d", show "a(b|c)d")
      val () = checkString "toString complement inside concatenation" ("~ab", L.toString (lang "(~a)b"))
      val () = checkString "toString of a class of nothing" ("a[^\\x00-\\xff]", R.toString (R.cat (R.chr #"a", R.charSet (fn _ => false))))
      val () = checkString "escape" ("a\\.b\\*\\(c\\)\\[d\\]\\{e\\}\\|\\\\\\+\\?\\&\\~\\^\\$ -", R.escape "a.b*(c)[d]{e}|\\+?&~^$ -")
      val () = checkString "escape of nothing" ("", R.escape "")
      val () =
          let fun loop c =
                  if c > 255 then ()
                  else
                    let val s = String.implode [Char.chr c, #"x", Char.chr c]
                    in expect ("compile, char " ^ Int.toString c, R.matchStr (R.escape s) s);
                       expect ("compileExt, char " ^ Int.toString c, R.matches (ext (R.escape s)) s);
                       expect ("nothing else, char " ^ Int.toString c,
                               equivR (ext (R.escape s), R.cat (R.chr (Char.chr c), R.cat (R.chr #"x", R.chr (Char.chr c)))));
                       loop (c + 1)
                    end
          in loop 0 end
      val () = report "escape makes every character literal in both syntaxes"
      val () =
          let fun loop c =
                  if c > 255 then ()
                  else
                    let val one = R.chr (Char.chr c)
                        val upTo = R.charRange (nul, Char.chr c)
                        val without = valOf (R.notChars one)
                        fun back r = R.compare (ext (R.toString r), r) = EQUAL
                    in expect ("chr " ^ Int.toString c, back one);
                       expect ("range to " ^ Int.toString c, back upTo);
                       expect ("all but " ^ Int.toString c, back without);
                       loop (c + 1)
                    end
          in loop 0 end
      val () = report "toString round trip for every character, prefix range and co-singleton"

      (* ================= RederivDfa ==================================== *)
      val () = section "RederivDfa"
      val d1 = D.build big (R.compile "ab*")
      val () = checkInt "states of ab*" (3, D.numStates d1)
      val () = checkInt "classes of ab*" (3, D.numClasses d1)
      val () = checkBool "matches ab*" (true, D.matches d1 "abbb" andalso D.matches d1 "a" andalso not (D.matches d1 "") andalso not (D.matches d1 "aba"))
      val () = checkString "toDot of ab*"
                 ("digraph dfa {\n  rankdir=LR;\n  node [shape=circle];\n  start [shape=point];\n  start -> 0;\n"
                  ^ "  0 -> 2 [label=\"a\"];\n  2 [shape=doublecircle];\n  2 -> 2 [label=\"b\"];\n}\n", D.toDot d1)
      val () = checkString "toDot quotes labels"
                 ("digraph dfa {\n  rankdir=LR;\n  node [shape=circle];\n  start [shape=point];\n  start -> 0;\n"
                  ^ "  0 -> 2 [label=\"[\\\"\\\\\\\\]\"];\n  2 [shape=doublecircle];\n}\n",
                  D.toDot (D.build big (R.compile "[\"\\]")))
      val () = checkString "toDot of the empty language"
                 ("digraph dfa {\n  rankdir=LR;\n  node [shape=circle];\n  start [shape=point];\n  start -> 0;\n}\n",
                  D.toDot (D.build big R.empty))
      val () = checkString "toDot merges classes on one edge"
                 ("digraph dfa {\n  rankdir=LR;\n  node [shape=circle];\n  start [shape=point];\n  start -> 0;\n"
                  ^ "  0 [shape=doublecircle];\n  0 -> 0 [label=\"[0-9a-f]\"];\n}\n",
                  D.toDot (D.minimize (D.build big (R.compile "([0-9]|[a-c]|[d-f])*"))))
      val () = checkString "longestPrefix" ("3", intOpt (D.longestPrefix d1 ("xabbc", 1)))
      val () = checkString "longestPrefix none" ("none", intOpt (D.longestPrefix d1 ("xabbc", 0)))
      val () = checkString "longestPrefix at the end" ("none", intOpt (D.longestPrefix d1 ("xabbc", 5)))
      val () = checkString "longestPrefix out of range" ("none none",
                 intOpt (D.longestPrefix d1 ("xabbc", 6)) ^ " " ^ intOpt (D.longestPrefix d1 ("xabbc", ~1)))
      val () = checkString "longestPrefix empty match at the end" ("0", intOpt (D.longestPrefix (D.build big (R.compile "a*")) ("b", 1)))
      val () = checkString "DFA find" ("(1,3)", spanOpt (D.find d1 "xabbc"))
      val () = checkString "DFA findAll" ("(0,0)(1,1)(2,0)(3,0)", spans (D.findAll (D.build big (R.compile "a*")) "bab"))
      val () = checkBool "TooBig at the bound" (true,
                 ((ignore (D.build {maxStates = 2, maxWork = 1000000} (R.compile "ab*")); false) handle D.TooBig => true))
      val () = checkInt "exactly the bound is fine" (3, D.numStates (D.build {maxStates = 3, maxWork = 1000000} (R.compile "ab*")))
      val () = checkBool "TooBig for a bound of 0 or less" (true,
                 ((ignore (D.build {maxStates = 0, maxWork = 1000000} R.empty); false) handle D.TooBig => true)
                 andalso ((ignore (D.build {maxStates = ~5, maxWork = 1000000} R.empty); false) handle D.TooBig => true))
      (* (a|b)*a(a|b){k} needs 2^(k+1) states (plus a dead one) *)
      val () = checkInt "the k-th-from-last pattern, k = 8, minimal states" (513,
                 D.numStates (D.minimize (D.build big (case R.compileResult "(a|b)*a(a|b){8}" of R.Ok r => r | _ => R.empty))))
      val () = checkBool "the same pattern with k = 40 is TooBig" (true,
                 ((ignore (D.build {maxStates = 5000, maxWork = 100000000} (case R.compileResult "(a|b)*a(a|b){40}" of R.Ok r => r | _ => R.empty)); false)
                  handle D.TooBig => true))
      val m1 = D.minimize (D.build big (R.compile "(a|b)*abb"))
      val () = checkInt "minimal (a|b)*abb" (5, D.numStates m1)
      val () = checkInt "minimal (a|b)*abb classes" (3, D.numClasses m1)
      val () = checkInt "minimize merges states" (2,
                 D.numStates (D.minimize (D.build big (R.compile "a|aa|aaa|a*"))))
      val () = checkInt "minimize merges classes" (2,
                 D.numClasses (D.minimize (D.build big (R.compile "[a-c]|[b-d]|[a-d]"))))
      val () = checkBool "minimize keeps the language" (true,
                 D.matches m1 "babb" andalso not (D.matches m1 "bab") andalso D.matches m1 "abb")
      val () = checkBool "minimize is idempotent" (true, D.equal (D.minimize m1, m1))
      val () = checkBool "equal on two spellings" (true,
                 D.equal (m1, D.minimize (D.build big (R.compile "(b|a)*a(bb)|(a*b*)*abb"))))
      val () = checkBool "equal tells languages apart" (false,
                 D.equal (m1, D.minimize (D.build big (R.compile "(a|b)*ab"))))
      val () = checkBool "equal sees a one-character difference in a class" (false,
                 D.equal (D.minimize (D.build big (R.compile "[a-y]")), D.minimize (D.build big (R.compile "[a-z]"))))
      val () = checkInt "minimal DFA of the empty language" (1, D.numStates (D.minimize (D.buildLang big (L.inter (la, lb)))))
      val () = checkInt "minimal DFA of everything" (1, D.numStates (D.minimize (D.buildLang big L.all)))
      val () = checkInt "DFA of a 2000-step count, minimised" (2002,
                 D.numStates (D.minimize (D.build big (case R.compileResult "a{2000}" of R.Ok r => r | _ => R.empty))))

      (* ================= differential against the reference matcher ==== *)
      val () = section "random patterns against the reference matcher"
      fun residuals l =
          (* derivatives of l over the four letters, up to `equiv` *)
          let fun known (x, xs) = List.exists (fn y => equivL (x, y)) xs
              fun loop ([], seen) = List.length seen
                | loop (x :: rest, seen) =
                    let val next = List.map (fn c => L.derivative (c, x)) [nul, #"a", #"b", #"c"]
                        fun add ([], rest, seen) = (rest, seen)
                          | add (y :: ys, rest, seen) =
                              if known (y, seen) then add (ys, rest, seen)
                              else add (ys, y :: rest, y :: seen)
                        val (rest, seen) = add (next, rest, seen)
                    in loop (rest, seen) end
          in loop ([l], [l]) end
      fun oneCase (depth, bools, k) =
          let
            val p = gen (depth, bools)
            val l = toLang p
            val name = text true p
            val viaLang = lang name
            val viaPrint = lang (L.toString l)
            val dfa = D.buildLang big l
            val dmin = D.minimize dfa
            (* the same pattern without & and ~, as an `re` *)
            val plain = if hasBool p then NONE else SOME (toRe p)
            val others =
                case plain of
                    NONE => []
                  | SOME r =>
                      [r, R.compileExt name, R.compileExt (R.toString r), R.compile (text false p),
                       (case R.compileResult (text false p) of R.Ok x => x | _ => R.empty)]
            fun subject () =
                let val s = genSubject ()
                    val want = refMatches p s
                    val wantFind = refFindFrom (p, s, 0)
                    val wantAll = refFindAll (p, s)
                    val from = rnd (String.size s + 1)
                    val back = String.implode (List.rev (String.explode s))
                    fun onRe r =
                        (expect ("reverse " ^ name ^ " on " ^ s, R.matches (R.reverse r) back = want);
                         expect ("find " ^ name ^ " on " ^ s, R.find r s = wantFind);
                         expect ("findFrom " ^ name ^ " on " ^ s, R.findFrom r (s, 0) = wantFind);
                         expect ("findFrom i " ^ name ^ " on " ^ s, R.findFrom r (s, from) = refFindFrom (p, s, from));
                         expect ("findAll " ^ name ^ " on " ^ s, R.findAll r s = wantAll);
                         expect ("findAllFrom " ^ name ^ " on " ^ s, R.findAllFrom r (s, 0) = wantAll);
                         expect ("count " ^ name ^ " on " ^ s, R.count r s = List.length wantAll);
                         expect ("matchPrefix " ^ name ^ " on " ^ s, R.matchPrefix r s = refLongest (p, s, 0));
                         expect ("split " ^ name ^ " on " ^ s,
                                 String.concatWith "#" (R.split r s) = R.replaceStr r "#" s
                                 andalso List.length (R.split r s) = List.length wantAll + 1))
                in expect ("matches " ^ name ^ " on " ^ s, L.matches l s = want);
                   expect ("matchesWithin " ^ name ^ " on " ^ s, L.matchesWithin lim l s = L.Answer want);
                   expect ("L.compile " ^ name ^ " on " ^ s, L.matches viaLang s = want);
                   expect ("L.toString " ^ name ^ " on " ^ s, L.matches viaPrint s = want);
                   expect ("re forms " ^ name ^ " on " ^ s, List.all (fn x => R.matches x s = want) others);
                   expect ("Dfa.matches " ^ name ^ " on " ^ s, D.matches dfa s = want);
                   expect ("minimize " ^ name ^ " on " ^ s, D.matches dmin s = want);
                   expect ("L.reverse " ^ name ^ " on " ^ s, L.matches (L.reverse l) back = want);
                   expect ("L.findFrom " ^ name ^ " on " ^ s, L.findFrom l (s, from) = refFindFrom (p, s, from));
                   expect ("L.findAllFrom " ^ name ^ " on " ^ s, L.findAllFrom l (s, 0) = wantAll);
                   expect ("Dfa.find " ^ name ^ " on " ^ s, D.find dmin s = wantFind);
                   expect ("Dfa.findAll " ^ name ^ " on " ^ s, D.findAll dfa s = wantAll);
                   expect ("longestPrefix " ^ name ^ " on " ^ s, D.longestPrefix dfa (s, from) = refLongest (p, s, from));
                   Option.app onRe plain
                end
            val () = List.app subject (List.tabulate (6, fn _ => ()))
            (* whole-language checks against brute force over short strings *)
            val accepted = List.filter (refMatches p) small4
            val () = expect ("witness " ^ name,
                             case (witnessL l, accepted) of
                                 (NONE, []) => true
                               | (SOME w, []) => String.size w > 4 andalso refMatches p w
                               | (SOME w, first :: _) => w = first
                               | (NONE, _ :: _) => false)
            val () = expect ("isEmptyLang " ^ name,
                             isEmptyLangL l = not (isSome (witnessL l))
                             andalso (not (isEmptyLangL l) orelse null accepted))
            val () = expect ("enumerate " ^ name,
                             enumerateL (L.inter (l, L.ofRe (R.star (R.charList "abc")))) 4
                             = List.filter (refMatches p) small3)
            val () = Option.app (fn r => expect ("classes " ^ name,
                             let val cs = List.map (fn c => valOf (R.classChars c)) (R.classes r)
                                 fun alike m =
                                     let val d0 = R.derivative (String.sub (m, 0), r)
                                     in CharVector.all (fn c => R.compare (R.derivative (c, r), d0) = EQUAL) m end
                             in String.size (String.concat cs) = 256
                                andalso List.all alike cs
                                andalso ListPair.all (fn (x, y) => String.sub (x, 0) < String.sub (y, 0))
                                                     (cs, case cs of [] => [] | _ :: t => t)
                             end)) plain
            val () = Option.app (fn r =>
                       (expect ("ofRe " ^ name, equivL (L.ofRe r, l));
                        expect ("build " ^ name, D.equal (D.minimize (D.build big r), dmin)))) plain
            val () = if k mod 4 = 0
                     then expect ("minimal size " ^ name, D.numStates dmin = residuals l)
                     else ()
          in (p, l, dmin) end
      fun pairCase (depth, bools) =
          let
            val (p, r, dr) = oneCase (depth, bools, 1)
            val (q, s, ds) = oneCase (depth, bools, 1)
            val name = text true p ^ " vs " ^ text true q
            val eq = equivL (r, s)
            val sub = subsetL (r, s)
            val differ = witnessL (L.alt (L.inter (r, L.compl s), L.inter (L.compl r, s)))
            val extra = witnessL (L.inter (r, L.compl s))
          in
            expect ("equiv " ^ name,
                    case differ of
                        NONE => eq andalso List.all (fn w => refMatches p w = refMatches q w) small4
                      | SOME w => not eq andalso refMatches p w <> refMatches q w);
            expect ("subset " ^ name,
                    case extra of
                        NONE => sub andalso List.all (fn w => not (refMatches p w) orelse refMatches q w) small4
                      | SOME w => not sub andalso refMatches p w andalso not (refMatches q w));
            expect ("Dfa.equal " ^ name, D.equal (dr, ds) = eq);
            expect ("inter " ^ name,
                    List.all (fn w => L.matches (L.inter (r, s)) w = (refMatches p w andalso refMatches q w))
                             (List.take (small4, 85)));
            expect ("alt laws " ^ name,
                    L.compare (L.alt (r, s), L.alt (s, r)) = EQUAL
                    andalso L.compare (L.alt (r, r), r) = EQUAL orelse equivL (L.alt (r, r), r))
          end
      fun times (0, _) = ()
        | times (k, f) = (f k; times (k - 1, f))
      val () = times (250, fn k => ignore (oneCase (3, false, k)))
      val () = report "250 plain patterns, depth 3"
      val () = times (250, fn k => ignore (oneCase (3, true, k)))
      val () = report "250 patterns with & and ~, depth 3"
      val () = times (60, fn k => ignore (oneCase (4, true, k)))
      val () = report "60 patterns with & and ~, depth 4"
      val () = times (120, fn _ => pairCase (2, true))
      val () = report "120 pairs: equiv, subset, Dfa.equal, inter"
      (* smart-constructor laws, on random expressions *)
      val () = times (150, fn _ =>
                 let val x = toLang (gen (2, true)) and y = toLang (gen (2, true)) and z = toLang (gen (2, true))
                 in expect ("alt associative", L.compare (L.alt (x, L.alt (y, z)), L.alt (L.alt (x, y), z)) = EQUAL);
                    expect ("alt commutative", L.compare (L.alt (x, y), L.alt (y, x)) = EQUAL);
                    expect ("alt idempotent", equivL (L.alt (x, x), x));
                    expect ("inter associative", L.compare (L.inter (x, L.inter (y, z)), L.inter (L.inter (x, y), z)) = EQUAL);
                    expect ("inter commutative", L.compare (L.inter (x, y), L.inter (y, x)) = EQUAL);
                    expect ("star star", L.compare (L.star (L.star x), L.star x) = EQUAL);
                    expect ("double complement", L.compare (L.compl (L.compl x), x) = EQUAL);
                    expect ("De Morgan", equivL (L.compl (L.alt (x, y)), L.inter (L.compl x, L.compl y)));
                    expect ("distribution", equivL (L.inter (x, L.alt (y, z)), L.alt (L.inter (x, y), L.inter (x, z))));
                    expect ("reverse of cat", equivL (L.reverse (L.cat (x, y)), L.cat (L.reverse y, L.reverse x)));
                    expect ("size positive", L.nodeCount x >= 1)
                 end)
      val () = report "150 triples: laws of the constructors"

      (* ================= limits ======================================== *)
      (* Each input here once used all memory or ran without end. The counts
         do not depend on the compiler or the machine. *)
      val () = section "limits"
      fun nodes (R.Ok r) = "ok " ^ Int.toString (R.nodeCount r)
        | nodes (R.Bad {pos, msg}) = Int.toString pos ^ ": " ^ msg
      val () = checkString "stacked counts are too large" ("10: pattern too large", nodes (R.compileResult "a{1000000}{1000000}"))
      val () = checkString "three stacked counts" ("13: pattern too large", nodes (R.compileResult "a{1000}{1000}{10}"))
      val () = checkString "stacked ranges" ("12: pattern too large", nodes (R.compileResult "a{0,1000000}{0,1000000}"))
      val () = checkString "stacked open counts" ("11: pattern too large", nodes (R.compileResult "a{1000000,}{1000000,}"))
      val () = checkString "stacked counts, extended syntax" ("11: pattern too large", nodes (R.compileExtResult "\\d{1000000}{1000000}"))
      val () = checkString "stacked counts under a complement" ("12: pattern too large", compiledStr (L.compile "~(a{1000000}{1000000})"))
      val () = checkString "forty plus signs" ("20: pattern too large", nodes (R.compileResult ("a" ^ rep (40, "+"))))
      val () = checkString "a count of 1000000 is within the limit" ("ok 1999999", nodes (R.compileResult "a{1000000}"))
      val () = checkString "so is a{1000}{1000}" ("ok 1999999", nodes (R.compileResult "a{1000}{1000}"))
      val () = checkString "work thrown away counts too" ("bad",
                 case R.compileResult (rep (20, "(a{1000000}){0}")) of R.Ok _ => "ok" | R.Bad _ => "bad")
      fun within k p = nodes (R.compileWithin {maxNodes = k, extended = false} p)
      val () = checkString "compileWithin: just too small" ("1: pattern too large", within 20 "a{10}")
      val () = checkString "compileWithin: just enough" ("ok 19", within 22 "a{10}")
      val () = checkString "compileWithin: one character" ("ok 1", within 1 "a")
      val () = checkString "compileWithin: a limit of 0 or less" ("0: pattern too large 0: pattern too large", within 0 "a" ^ " " ^ within ~3 "a")
      val () = checkString "compileWithin: text alone can exceed it" ("bad",
                 case R.compileWithin {maxNodes = 1000, extended = true} (rep (2000, "a")) of R.Ok _ => "ok" | R.Bad _ => "bad")
      val hugeNodes = ref (valOf Int.maxInt)
      val () = checkString "compileWithin: the largest int as limit" ("10: pattern too large", within (!hugeNodes) "a{1000000}{1000000}")
      val () = checkString "a syntax error is still reported" ("1: quantifier range {m,n} has m > n", nodes (R.compileResult "a{1000000,2}"))
      (* the bound kept while parsing is never below the real size *)
      val () =
          let fun loop 0 = ()
                | loop k =
                    let val p = text false (gen (3, false))
                    in case R.compileResult p of
                           R.Ok r => expect (p, String.isPrefix "ok" (within (20 * R.nodeCount r + 20 * String.size p) p)
                                                andalso (R.nodeCount r = 1
                                                         orelse not (String.isPrefix "ok" (within (R.nodeCount r - 1) p))))
                         | R.Bad _ => expect (p, false);
                       loop (k - 1)
                    end
          in loop 500 end
      val () = report "compileWithin counts at least the nodes of the result, and not many more"

      val std = L.standard
      fun made p = case R.compileResult p of R.Ok r => r | R.Bad {msg, ...} => raise Fail msg
      fun within' p s = outcomeStr Bool.toString (L.matchesWithin std (L.ofRe (made p)) s)
      val () = checkString "matchesWithin: (a{0,20}){0,20}" ("limit", within' "(a{0,20}){0,20}" (rep (60, "a")))
      val () = checkString "matchesWithin: three nested ranges" ("limit", within' "((a{0,30}){0,30}){0,30}" (rep (60, "a")))
      val () = checkString "matchesWithin: (a{0,8}){0,8} is answered" ("true", within' "(a{0,8}){0,8}" (rep (30, "a")))
      val () = checkString "matchesWithin: 100000 characters" ("true", within' "(a|b)*" as100k)
      fun tooBig limits p = (Int.toString (D.numStates (D.build limits (made p)))) handle D.TooBig => "too big"
      val few = {maxStates = 1000, maxWork = #maxWork (D.standard)}
      val () = checkString "build: a{100000} with 1000 states" ("too big", tooBig few "a{100000}")
      val () = checkString "build: few states, but large ones" ("too big", tooBig few "(a{0,20}){0,20}")
      val () = checkString "build: a{1000000}" ("too big", tooBig D.standard "a{1000000}")
      val () = checkString "build: k-th from last, k = 40" ("too big", tooBig D.standard "(a|b)*a(a|b){40}")
      val () = checkString "build: a{20000} is within the standard limits" ("20002", tooBig D.standard "a{20000}")
      val () = checkString "build: maxWork of 0 or less" ("too big too big",
                 tooBig {maxStates = 10, maxWork = 0} "a" ^ " " ^ tooBig {maxStates = 10, maxWork = ~1} "a")
      fun conj n = lang (String.concatWith "&" (List.tabulate (n, fn i => "(.*" ^ String.str (Char.chr (97 + i)) ^ ".*)")))
      fun queries l =
          let val l' = L.cat (l, L.alt (L.eps, L.all))      (* the same language *)
          in String.concatWith " "
               [outcomeStr Bool.toString (L.isEmptyLang std l),
                outcomeStr strOpt (L.witness std l),
                outcomeStr Bool.toString (L.equiv std (l, l')),
                outcomeStr Bool.toString (L.subset std (l, l')),
                outcomeStr (Int.toString o List.length) (L.enumerate std l 20)]
          end
      val () = checkString "queries on 16 intersected searches" ("limit limit limit limit limit", queries (conj 16))
      val () = checkString "queries on 8 of them" ("false <abcdefgh> true true limit", queries (conj 8))
      val () = checkString "enumerate: an unbounded list of strings" ("limit",
                 outcomeStr (Int.toString o List.length) (L.enumerate std (L.ofRe (R.compile "a*")) (!hugeBound)))
      val () = checkString "enumerate: too many strings" ("limit",
                 outcomeStr (Int.toString o List.length) (L.enumerate std L.all 3))
      fun zero k = [outcomeStr Bool.toString (L.isEmptyLang {maxWork = k} lab),
                    outcomeStr strOpt (L.witness {maxWork = k} (L.compl (L.star lab))),
                    outcomeStr Bool.toString (L.equiv {maxWork = k} (lab, lev)),
                    outcomeStr Bool.toString (L.subset {maxWork = k} (lab, lev)),
                    outcomeStr (Int.toString o List.length) (L.enumerate {maxWork = k} lab 2),
                    outcomeStr Bool.toString (L.matchesWithin {maxWork = k} lab "a")]
      val () = checkStringList "a limit of 0" (List.tabulate (6, fn _ => "limit"), zero 0)
      val () = checkStringList "a limit below 0" (List.tabulate (6, fn _ => "limit"), zero ~7)
      (* an answer never depends on the limit: raising it step by step gives
         LimitReached, then the full answer from some point on *)
      val () =
          times (60, fn _ =>
            let val p = gen (3, true) and q = gen (3, true)
                val x = toLang p and y = toLang q
                val name = text true p ^ " and " ^ text true q
                fun steps (what, full, f) =
                    let fun go (k, seen) =
                            if k > 2000000 then expect (what ^ " ends: " ^ name, seen)
                            else case f {maxWork = k} of
                                     L.LimitReached => (expect (what ^ " monotone: " ^ name, not seen); go (2 * k, seen))
                                   | L.Answer b => (expect (what ^ " same: " ^ name, b = full); go (2 * k, true))
                    in go (1, false) end
            in steps ("equiv", equivL (x, y), fn k => L.equiv k (x, y));
               steps ("subset", subsetL (x, y), fn k => L.subset k (x, y));
               steps ("empty", isEmptyLangL x, fn k => L.isEmptyLang k x);
               steps ("matches", L.matches x "abcab", fn k => L.matchesWithin k x "abcab")
            end)
      val () = report "60 pairs: a limit changes an answer only to LimitReached"
    in
      ()
    end
end
