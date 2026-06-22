(* demo.sml - solve a few small relational puzzles end-to-end.

   Everything runs as a *relation*, so the same `appendo` answers "what is the
   concatenation?" forwards and "what are all the splits?" backwards. We also
   show `membero`, a disequality (`=/=`) filter, and a tiny constraint puzzle
   ("a drink that is a symbol and is not tea"). *)

open MiniKanren
infix 4 == =/=

(* (appendo l s out): out is l followed by s. *)
fun appendo (l, s, out) = fn st =>
  conde [
    [ l == Nil, s == out ],
    [ fresh (fn a => fresh (fn d => fresh (fn res =>
        conj [ Pair (a, d)   == l,
               Pair (a, res) == out,
               appendo (d, s, res) ]))) ]
  ] st

(* (membero x l): x occurs in the list l. *)
fun membero (x, l) = fn st =>
  fresh (fn a => fresh (fn d =>
    conj [ Pair (a, d) == l,
           disj [ a == x, membero (x, d) ] ])) st

fun num i = Num i
fun sym s = Sym s
val show = MiniKanren.toString

fun line label terms =
  print (label ^ ": [" ^ String.concatWith ", " (List.map show terms) ^ "]\n")

val abc = fromList [num 1, num 2, num 3]

(* forwards: concatenate (1 2) and (3) *)
val fwd = runStar (fn q => appendo (fromList [num 1, num 2], fromList [num 3], q))

(* backwards: every (prefix . suffix) pair whose append is (1 2 3) *)
val splits =
  runStar (fn q =>
    fresh (fn a => fresh (fn b =>
      conj [ q == fromList [a, b], appendo (a, b, abc) ])))

(* membership *)
val members = runStar (fn q => membero (q, abc))

(* a drink that is a symbol and is NOT tea *)
val drinks =
  runStar (fn q =>
    conj [ symbolo q,
           q =/= sym "tea",
           membero (q, fromList [sym "tea", sym "coffee", sym "cocoa"]) ])

val () =
  ( print "sml-minikanren demo\n"
  ; print "===================\n"
  ; line "appendo (1 2) (3) forwards     " fwd
  ; print "appendo splits of (1 2 3):\n"
  ; List.app (fn t => print ("  " ^ show t ^ "\n")) splits
  ; line "membero of (1 2 3)             " members
  ; line "symbol drinks that are not tea " drinks
  )
