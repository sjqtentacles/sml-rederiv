(* rederiv.sig

   A regular-expression engine for Standard ML built on Brzozowski derivatives.

   The derivative of a regular expression r with respect to a character c,
   written d_c(r), is a regular expression matching exactly the strings w such
   that c·w is matched by r. Matching a string is then just: take successive
   derivatives, one per character, and check whether the final expression is
   "nullable" (matches the empty string).

   Smart constructors keep expressions in a normal form (collapsing identities
   like r·epsilon = r, r|empty = r, etc.), which bounds the number of distinct
   derivatives and keeps matching linear in the input length for a fixed
   pattern -- including patterns like a*a*...a*x that would blow up naively. *)

signature REDERIV =
sig
  type re

  (* ---- core regular-expression algebra (via smart constructors) ---- *)

  val empty   : re                 (* matches nothing (the empty language) *)
  val eps     : re                 (* matches only the empty string         *)
  val chr     : char -> re         (* matches exactly that character        *)
  val anychar : re                 (* matches any single character          *)
  val charSet : (char -> bool) -> re  (* matches any char passing the test  *)
  val alt     : re * re -> re      (* union, the | operator             *)
  val cat     : re * re -> re      (* concatenation                     *)
  val star    : re -> re           (* Kleene star                       *)
  val plus    : re -> re           (* one-or-more                       *)
  val opt     : re -> re           (* optional                          *)

  (* ---- the derivative machinery ---- *)

  val nullable   : re -> bool          (* does r match the empty string?    *)
  val derivative : char * re -> re     (* d_c(r)                            *)

  (* Match an entire string against r (anchored at both ends). *)
  val matches : re -> string -> bool

  (* ---- surface syntax ---- *)

  (* Compile a textual regex into an `re`. Supported syntax:
       literals, '.' (any char), '*', '+', '?', '|', '(' ')',
       character classes '[abc]' and '[a-z]' and negation '[^...]',
       and '\\' to escape a metacharacter.
     Raises `Syntax` on malformed input. *)
  val compile : string -> re

  exception Syntax of string

  (* Convenience: compile then match. *)
  val matchStr : string -> string -> bool
end
