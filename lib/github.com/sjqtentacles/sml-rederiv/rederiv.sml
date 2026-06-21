(* rederiv.sml

   Implementation of the REDERIV signature.

   Representation. The `re` datatype has the usual constructors plus a `Pred`
   leaf for character classes (a predicate over chars). `Empty` is the empty
   language and `Eps` the empty string.

   Smart constructors. `alt`, `cat`, and `star` apply algebraic identities so
   that, e.g., `cat (Eps, r) = r`, `alt (Empty, r) = r`, `star (star r) =
   star r`, and `alt` keeps its arguments in a canonical (sorted, duplicate-free)
   order. These keep the set of reachable derivatives finite and small, which is
   what makes matching linear in the input length for a fixed pattern. *)

structure Rederiv :> REDERIV =
struct
  datatype re =
      Empty                       (* {} : matches nothing *)
    | Eps                         (* {""} : matches the empty string *)
    | Pred of string * (char -> bool)  (* a labelled char predicate *)
    | Alt of re * re
    | Cat of re * re
    | Star of re

  exception Syntax of string

  (* A total order on re, used to canonicalise Alt. Predicates are ordered by
     their label so structurally-identical classes collapse. *)
  fun tag Empty = 0 | tag Eps = 1 | tag (Pred _) = 2
    | tag (Alt _) = 3 | tag (Cat _) = 4 | tag (Star _) = 5

  fun cmp (a, b) =
      case (a, b) of
          (Empty, Empty) => EQUAL
        | (Eps, Eps) => EQUAL
        | (Pred (s1, _), Pred (s2, _)) => String.compare (s1, s2)
        | (Alt (a1, a2), Alt (b1, b2)) =>
            (case cmp (a1, b1) of EQUAL => cmp (a2, b2) | o_ => o_)
        | (Cat (a1, a2), Cat (b1, b2)) =>
            (case cmp (a1, b1) of EQUAL => cmp (a2, b2) | o_ => o_)
        | (Star a1, Star b1) => cmp (a1, b1)
        | _ => Int.compare (tag a, tag b)

  (* ---- smart constructors ---- *)

  val empty = Empty
  val eps = Eps
  fun chr c = Pred (String.str c, fn x => x = c)
  val anychar = Pred (".", fn _ => true)
  fun charSet pred = Pred ("[set]", pred)

  (* alt: keep alternations as a flattened, sorted, duplicate-free right-leaning
     chain. This realises the ACI laws (associativity, commutativity,
     idempotence) of union, which is exactly what bounds the number of distinct
     derivatives (Brzozowski's finiteness result holds only modulo ACI). *)
  fun toAlts Empty = []
    | toAlts (Alt (a, b)) = toAlts a @ toAlts b
    | toAlts r = [r]

  fun insertSorted (x, []) = [x]
    | insertSorted (x, (y :: ys)) =
        (case cmp (x, y) of
             LESS => x :: y :: ys
           | EQUAL => y :: ys                 (* idempotence: drop duplicate *)
           | GREATER => y :: insertSorted (x, ys))

  fun alt (r, s) =
      let val parts = List.foldr insertSorted [] (toAlts r @ toAlts s)
      in case parts of
             [] => Empty
           | _ => foldr1Alt parts
      end
  and foldr1Alt [x] = x
    | foldr1Alt (x :: xs) = Alt (x, foldr1Alt xs)
    | foldr1Alt [] = Empty

  (* cat: identities  {}·r={},  r·{}={},  eps·r=r,  r·eps=r,  right-assoc *)
  fun cat (Empty, _) = Empty
    | cat (_, Empty) = Empty
    | cat (Eps, r) = r
    | cat (r, Eps) = r
    | cat (Cat (a, b), c) = cat (a, cat (b, c))   (* re-associate right *)
    | cat (r, s) = Cat (r, s)

  (* star: identities  empty-star = eps,  eps-star = eps,  (r-star)-star = r-star *)
  fun star Empty = Eps
    | star Eps = Eps
    | star (Star r) = Star r
    | star r = Star r

  fun plus r = cat (r, star r)
  fun opt r = alt (Eps, r)

  (* ---- nullable & derivative ---- *)

  fun nullable Empty = false
    | nullable Eps = true
    | nullable (Pred _) = false
    | nullable (Alt (a, b)) = nullable a orelse nullable b
    | nullable (Cat (a, b)) = nullable a andalso nullable b
    | nullable (Star _) = true

  fun derivative (c, r) =
      case r of
          Empty => Empty
        | Eps => Empty
        | Pred (_, p) => if p c then Eps else Empty
        | Alt (a, b) => alt (derivative (c, a), derivative (c, b))
        | Cat (a, b) =>
            let val da = cat (derivative (c, a), b)
            in if nullable a then alt (da, derivative (c, b)) else da end
        | Star a => cat (derivative (c, a), Star a)

  fun matches r s =
      let val n = String.size s
          fun loop (i, cur) =
              if i >= n then nullable cur
              else if cmp (cur, Empty) = EQUAL then false   (* stuck: prune early *)
              else loop (i + 1, derivative (String.sub (s, i), cur))
      in loop (0, r) end

  (* ---- surface-syntax compiler ----

     Recursive descent over a char list with a position index.
       regex   := alt
       alt     := cat ('|' cat)*
       cat     := rep+
       rep     := atom ('*' | '+' | '?')*
       atom    := '(' regex ')' | '[' class ']' | '.' | '\\' c | literal *)

  fun compile input =
      let
        val s = input
        val n = String.size s

        fun peek i = if i < n then SOME (String.sub (s, i)) else NONE

        fun parseRegex i = parseAlt i

        and parseAlt i =
            let val (left, i1) = parseCat i
                fun more (acc, j) =
                    case peek j of
                        SOME #"|" => let val (r, k) = parseCat (j + 1)
                                     in more (alt (acc, r), k) end
                      | _ => (acc, j)
            in more (left, i1) end

        and parseCat i =
            let fun more (acc, j) =
                    case peek j of
                        NONE => (acc, j)
                      | SOME #"|" => (acc, j)
                      | SOME #")" => (acc, j)
                      | SOME _ => let val (r, k) = parseRep j
                                  in more (cat (acc, r), k) end
            in case peek i of
                   NONE => (Eps, i)
                 | SOME #"|" => (Eps, i)
                 | SOME #")" => (Eps, i)
                 | SOME _ => let val (r, k) = parseRep i in more (r, k) end
            end

        and parseRep i =
            let val (atom, i1) = parseAtom i
                fun more (acc, j) =
                    case peek j of
                        SOME #"*" => more (star acc, j + 1)
                      | SOME #"+" => more (plus acc, j + 1)
                      | SOME #"?" => more (opt acc, j + 1)
                      | _ => (acc, j)
            in more (atom, i1) end

        and parseAtom i =
            case peek i of
                NONE => raise Syntax "unexpected end of pattern"
              | SOME #"(" =>
                  let val (r, j) = parseRegex (i + 1)
                  in case peek j of
                         SOME #")" => (r, j + 1)
                       | _ => raise Syntax "missing )"
                  end
              | SOME #"[" => parseClass (i + 1)
              | SOME #"." => (anychar, i + 1)
              | SOME #"\\" =>
                  (case peek (i + 1) of
                       SOME c => (chr c, i + 2)
                     | NONE => raise Syntax "trailing backslash")
              | SOME #")" => raise Syntax "unexpected )"
              | SOME #"*" => raise Syntax "nothing to repeat"
              | SOME #"+" => raise Syntax "nothing to repeat"
              | SOME #"?" => raise Syntax "nothing to repeat"
              | SOME #"|" => raise Syntax "empty alternative"
              | SOME c => (chr c, i + 1)

        and parseClass i =
            let
              val (neg, i0) = case peek i of SOME #"^" => (true, i + 1)
                                           | _ => (false, i)
              (* collect (lo, hi) ranges until ']' *)
              fun collect (ranges, j) =
                  case peek j of
                      NONE => raise Syntax "unterminated character class"
                    | SOME #"]" => (List.rev ranges, j + 1)
                    | SOME c =>
                        (* range a-b ? *)
                        (case (peek (j + 1), peek (j + 2)) of
                             (SOME #"-", SOME c2) =>
                               if c2 = #"]"
                               then collect ((c, c) :: ranges, j + 1)  (* literal '-' next loop *)
                               else collect ((c, c2) :: ranges, j + 3)
                           | _ => collect ((c, c) :: ranges, j + 1))
              val (ranges, j) = collect ([], i0)
              val label = (if neg then "[^" else "[")
                          ^ String.concat (List.map (fn (a, b) =>
                                String.str a ^ "-" ^ String.str b) ranges) ^ "]"
              fun inClass ch = List.exists (fn (a, b) => a <= ch andalso ch <= b) ranges
              val pred = if neg then (fn ch => not (inClass ch)) else inClass
            in (Pred (label, pred), j) end

        val (r, j) = parseRegex 0
      in
        if j = n then r
        else raise Syntax ("unexpected trailing input at " ^ Int.toString j)
      end

  fun matchStr pat = matches (compile pat)
end
