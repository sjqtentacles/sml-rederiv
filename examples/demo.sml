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
