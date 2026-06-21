(* Dependency-free test runner for the Rederiv structure.
 * Prints one line per assertion and exits non-zero if any assertion fails. *)

structure R = Rederiv

val passed = ref 0
val failed = ref 0

fun check (name : string) (cond : bool) : unit =
    if cond
    then (passed := !passed + 1; print ("ok   - " ^ name ^ "\n"))
    else (failed := !failed + 1; print ("FAIL - " ^ name ^ "\n"))

fun run () =
  let
    (* ---- nullable units ---- *)
    val () = check "nullable empty = false" (not (R.nullable R.empty))
    val () = check "nullable eps = true" (R.nullable R.eps)
    val () = check "nullable chr = false" (not (R.nullable (R.chr #"a")))
    val () = check "nullable star = true" (R.nullable (R.star (R.chr #"a")))
    val () = check "nullable (cat eps eps) = true"
                   (R.nullable (R.cat (R.eps, R.eps)))
    val () = check "nullable (alt empty eps) = true"
                   (R.nullable (R.alt (R.empty, R.eps)))

    (* ---- derivative units ---- *)
    (* d_a(a) = eps,  d_b(a) = empty *)
    val () = check "d_a(a) is nullable" (R.nullable (R.derivative (#"a", R.chr #"a")))
    val () = check "d_b(a) matches nothing"
                   (not (R.matches (R.derivative (#"b", R.chr #"a")) ""))
    (* derivative of a-star by 'a' still matches more a's *)
    val () = check "d_a(a-star) still matches a"
                   (R.matches (R.derivative (#"a", R.star (R.chr #"a"))) "aaa")

    (* ---- matching with built constructors ---- *)
    val ab = R.cat (R.chr #"a", R.chr #"b")
    val () = check "ab matches ab" (R.matches ab "ab")
    val () = check "ab rejects a" (not (R.matches ab "a"))
    val () = check "ab rejects abc" (not (R.matches ab "abc"))

    val astar = R.star (R.chr #"a")
    val () = check "a* matches empty" (R.matches astar "")
    val () = check "a* matches aaaa" (R.matches astar "aaaa")
    val () = check "a* rejects b" (not (R.matches astar "b"))

    (* ---- compiled patterns ---- *)
    (* the classic (a|b)*abb *)
    val () = check "(a|b)*abb matches aabb" (R.matchStr "(a|b)*abb" "aabb")
    val () = check "(a|b)*abb matches babbabb" (R.matchStr "(a|b)*abb" "babbabb")
    val () = check "(a|b)*abb matches abb" (R.matchStr "(a|b)*abb" "abb")
    val () = check "(a|b)*abb rejects abab" (not (R.matchStr "(a|b)*abb" "abab"))
    val () = check "(a|b)*abb rejects empty" (not (R.matchStr "(a|b)*abb" ""))
    val () = check "(a|b)*abb rejects abc" (not (R.matchStr "(a|b)*abb" "abc"))

    (* alternation and grouping *)
    val () = check "cat|dog matches cat" (R.matchStr "cat|dog" "cat")
    val () = check "cat|dog matches dog" (R.matchStr "cat|dog" "dog")
    val () = check "cat|dog rejects cot" (not (R.matchStr "cat|dog" "cot"))

    (* + and ? *)
    val () = check "a+ matches a" (R.matchStr "a+" "a")
    val () = check "a+ matches aaa" (R.matchStr "a+" "aaa")
    val () = check "a+ rejects empty" (not (R.matchStr "a+" ""))
    val () = check "ab?c matches ac" (R.matchStr "ab?c" "ac")
    val () = check "ab?c matches abc" (R.matchStr "ab?c" "abc")
    val () = check "ab?c rejects abbc" (not (R.matchStr "ab?c" "abbc"))

    (* '.' any char *)
    val () = check "a.c matches axc" (R.matchStr "a.c" "axc")
    val () = check "a.c rejects ac" (not (R.matchStr "a.c" "ac"))

    (* character classes *)
    val () = check "[abc]+ matches bca" (R.matchStr "[abc]+" "bca")
    val () = check "[abc]+ rejects d" (not (R.matchStr "[abc]+" "d"))
    val () = check "[a-z]+ matches hello" (R.matchStr "[a-z]+" "hello")
    val () = check "[a-z]+ rejects Hello" (not (R.matchStr "[a-z]+" "Hello"))
    val () = check "[0-9]+ matches 2026" (R.matchStr "[0-9]+" "2026")
    val () = check "[^0-9]+ matches abc" (R.matchStr "[^0-9]+" "abc")
    val () = check "[^0-9]+ rejects ab1" (not (R.matchStr "[^0-9]+" "ab1"))

    (* an identifier-like pattern *)
    val ident = "[a-zA-Z_][a-zA-Z0-9_]*"
    val () = check "ident matches foo_bar1" (R.matchStr ident "foo_bar1")
    val () = check "ident rejects 1abc" (not (R.matchStr ident "1abc"))

    (* escaping a metacharacter *)
    val () = check "a\\*b matches a*b" (R.matchStr "a\\*b" "a*b")
    val () = check "a\\*b rejects ab" (not (R.matchStr "a\\*b" "ab"))

    (* syntax errors *)
    val () = check "unbalanced paren raises Syntax"
                   ((ignore (R.compile "(ab"); false) handle R.Syntax _ => true)
    val () = check "nothing-to-repeat raises Syntax"
                   ((ignore (R.compile "*a"); false) handle R.Syntax _ => true)

    (* PATHOLOGICAL CASE: a sequence of many a-star followed by a literal that
       fails. Naive backtracking regex engines are exponential here; the
       derivative engine with ACI-normalised smart constructors stays linear.
       We build a-star repeated k times then 'b', and match against a string of
       a's with NO trailing b -- it must reject, and crucially it must finish
       (an exponential engine would not). *)
    val k = 12
    val pat = String.concat (List.tabulate (k, fn _ => "a*")) ^ "b"
    val longAs = String.implode (List.tabulate (300, fn _ => #"a"))
    val () = check "pathological a-star..a-star b rejects long a-string (no blowup)"
                   (not (R.matchStr pat longAs))
    val () = check "pathological a-star..a-star b accepts a-string + b"
                   (R.matchStr pat (longAs ^ "b"))

    (* linearity sanity: doubling the input at most roughly doubles the work.
       We just assert both sizes complete (a blowup would hang). *)
    val () = check "pathological completes at 2x input"
                   (not (R.matchStr pat (String.implode (List.tabulate (600, fn _ => #"a")))))

    (* a very long match to confirm linear behavior on accepting input too *)
    val () = check ".* matches a 100k string"
                   (R.matchStr ".*" (String.implode (List.tabulate (100000, fn _ => #"z"))))
  in
    print ("\n" ^ Int.toString (!passed) ^ " passed, "
           ^ Int.toString (!failed) ^ " failed\n");
    OS.Process.exit (if !failed = 0 then OS.Process.success else OS.Process.failure)
  end

val () = run ()
