(* test.sml

   miniKanren behaviour checked against canonical results from The Reasoned
   Schemer / standard miniKanren: unification, fresh, conde interleaving order,
   relational `appendo`/`membero` enumerations, disequality (`=/=`) pruning,
   occurs-check, the `symbolo`/`numbero`/`absento` constraints, and reification
   of fresh variables as `_.0`, `_.1`, ... *)

structure Tests =
struct
  open MiniKanren
  infix 4 == =/=

  (* ---- term builders used by the tests ---- *)
  fun lst xs = fromList xs
  fun n i = Num i
  fun s x = Sym x

  (* ---- canonical relations ---- *)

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
             disj [ a == x,
                    membero (x, d) ] ])) st

  (* ---- helpers ---- *)
  fun termList xs = "[" ^ String.concatWith ", " (List.map toString xs) ^ "]"
  fun checkTerms name (expected, actual) =
    Harness.check (name ^ " => " ^ termList actual) (expected = actual)

  fun run () =
    let
      (* ----------------------------------------------------------------- *)
      val () = Harness.section "unification & occurs-check"
      val () = Harness.check "unify var/num extends"
                 (unify (Var 0) (Num 5) emptySubst = SOME [(0, Num 5)])
      val () = Harness.check "unify same var is identity"
                 (unify (Var 0) (Var 0) emptySubst = SOME [])
      val () = Harness.check "unify atom mismatch fails"
                 (unify (Atom "a") (Atom "b") emptySubst = NONE)
      val () = Harness.check "unify pairs structurally"
                 (unify (Pair (Var 0, Num 2)) (Pair (Num 1, Var 1)) emptySubst
                    = SOME [(1, Num 2), (0, Num 1)])
      val () = Harness.check "occurs-check rejects x = (x . y)"
                 (unify (Var 0) (Pair (Var 0, Var 1)) emptySubst = NONE)
      val () = Harness.check "walk follows the chain"
                 (walk (Var 0) [(0, Var 1), (1, Num 9)] = Num 9)
      val () = Harness.check "walkStar resolves deeply"
                 (walkStar (Pair (Var 0, Var 1)) [(0, Num 1), (1, Nil)]
                    = Pair (Num 1, Nil))

      (* ----------------------------------------------------------------- *)
      val () = Harness.section "basic run / fresh / reification"
      val () = checkTerms "run* (q == 5)"
                 ([n 5], runStar (fn q => q == n 5))
      val () = checkTerms "run* succeed reifies fresh as _.0"
                 ([s "_.0"], runStar (fn _ => succeed))
      val () = checkTerms "run* contradiction yields nothing"
                 ([], runStar (fn q => conj [ q == n 5, q == n 6 ]))
      val () = checkTerms "run* (q == (a . b)) reifies _.0 _.1"
                 ([Pair (s "_.0", s "_.1")],
                  runStar (fn q => fresh (fn a => fresh (fn b => q == Pair (a, b)))))
      val () = checkTerms "fail yields nothing"
                 ([], runStar (fn _ => fail))

      (* ----------------------------------------------------------------- *)
      val () = Harness.section "conde interleaving order"
      val () = checkTerms "conde of three singletons keeps order"
                 ([n 1, n 2, n 3],
                  runStar (fn q => conde [ [q == n 1], [q == n 2], [q == n 3] ]))
      val () = checkTerms "disj of two singletons"
                 ([n 7, n 8],
                  runStar (fn q => disj [ q == n 7, q == n 8 ]))

      (* ----------------------------------------------------------------- *)
      val () = Harness.section "relational appendo"
      (* All ways to split (1 2 3) into a prefix and suffix. *)
      val () = checkTerms "appendo splits (1 2 3)"
                 ([ Pair (Nil,                lst [n 1, n 2, n 3]),
                    Pair (lst [n 1],          lst [n 2, n 3]),
                    Pair (lst [n 1, n 2],     lst [n 3]),
                    Pair (lst [n 1, n 2, n 3], Nil) ],
                  runStar (fn q =>
                    fresh (fn a => fresh (fn b =>
                      conj [ q == Pair (a, b),
                             appendo (a, b, lst [n 1, n 2, n 3]) ]))))
      (* Forward direction: concatenation is deterministic. *)
      val () = checkTerms "appendo (1 2) (3) = (1 2 3)"
                 ([ lst [n 1, n 2, n 3] ],
                  runStar (fn q => appendo (lst [n 1, n 2], lst [n 3], q)))
      (* Productive over an infinite answer stream: take the first 3. *)
      val () = Harness.checkInt "appendo all-fresh is productive (run 3)"
                 (3, List.length (MiniKanren.run 3 (fn q =>
                       fresh (fn a => fresh (fn b => fresh (fn c =>
                         conj [ q == Pair (a, Pair (b, c)),
                                appendo (a, b, c) ]))))))

      (* ----------------------------------------------------------------- *)
      val () = Harness.section "fairness between branches"
      (* Recursion under fresh only, with no answer: it never ends by itself.
         [turn] stops a search that never leaves such a branch, so that a
         failure is reported instead of a hang. *)
      exception Starved
      fun guarded name (expected, query) =
        let
          val steps = ref 0
          fun turn g = fn st => (steps := !steps + 1;
                                 if !steps > 10000 then raise Starved else g st)
        in
          checkTerms name (expected, query turn handle Starved => [s "starved"])
        end
      fun loopo turn x = turn (fn st => fresh (fn y => loopo turn y) st)
      (* q is (tag), (tag tag), ...: answers for ever *)
      fun tagso turn (tag, q) = turn (fn st =>
        disj [ q == lst [tag],
               fresh (fn d => conj [ q == Pair (tag, d), tagso turn (tag, d) ]) ] st)
      val () = guarded "a looping first branch does not hide the second"
                 ([n 1], fn turn => MiniKanren.run 1 (fn q =>
                    disj [ loopo turn q, q == n 1 ]))
      val () = guarded "a looping last branch does not hide the first"
                 ([n 1], fn turn => MiniKanren.run 1 (fn q =>
                    disj [ q == n 1, loopo turn q ]))
      val () = guarded "a looping middle branch in conde"
                 ([n 1, n 2], fn turn => MiniKanren.run 2 (fn q =>
                    conde [ [q == n 1], [loopo turn q], [q == n 2] ]))
      val () =
        let
          val answers = MiniKanren.run 20 (fn q =>
            disj [ tagso (fn g => g) (n 1, q), tagso (fn g => g) (n 2, q) ])
          fun tagged t = List.length (List.filter
                           (fn Pair (h, _) => h = n t | _ => false) answers)
        in
          Harness.check "two infinite branches both answer"
            (tagged 1 >= 5 andalso tagged 2 >= 5 andalso tagged 1 + tagged 2 = 20)
        end

      (* ----------------------------------------------------------------- *)
      val () = Harness.section "relational membero"
      val () = checkTerms "membero over (1 2 3)"
                 ([n 1, n 2, n 3],
                  runStar (fn q => membero (q, lst [n 1, n 2, n 3])))
      val () = checkTerms "run 2 of membero stops early"
                 ([n 1, n 2],
                  MiniKanren.run 2 (fn q => membero (q, lst [n 1, n 2, n 3])))

      (* ----------------------------------------------------------------- *)
      val () = Harness.section "disequality (=/=)"
      val () = checkTerms "=/= prunes one conde branch"
                 ([n 6],
                  runStar (fn q => conj [ conde [ [q == n 5], [q == n 6] ],
                                          q =/= n 5 ]))
      val () = checkTerms "=/= then == contradiction"
                 ([], runStar (fn q => conj [ q =/= n 5, q == n 5 ]))
      val () = checkTerms "== then =/= contradiction"
                 ([], runStar (fn q => conj [ q == n 5, q =/= n 5 ]))
      val () = checkTerms "=/= against unrelated value succeeds"
                 ([n 6], runStar (fn q => conj [ q == n 6, q =/= n 5 ]))
      val () = checkTerms "free =/= leaves the variable (reified _.0)"
                 ([s "_.0"], runStar (fn q => q =/= n 5))

      (* ----------------------------------------------------------------- *)
      val () = Harness.section "type constraints: symbolo / numbero"
      val () = checkTerms "symbolo admits a symbol"
                 ([s "x"], runStar (fn q => conj [ symbolo q, q == s "x" ]))
      val () = checkTerms "symbolo rejects a number"
                 ([], runStar (fn q => conj [ symbolo q, q == n 5 ]))
      val () = checkTerms "numbero admits a number"
                 ([n 7], runStar (fn q => conj [ numbero q, q == n 7 ]))
      val () = checkTerms "numbero rejects a symbol"
                 ([], runStar (fn q => conj [ numbero q, q == s "x" ]))
      val () = checkTerms "numbero and symbolo conflict is empty"
                 ([], runStar (fn q => conj [ numbero q, symbolo q ]))
      val () = checkTerms "free numbero leaves the variable"
                 ([s "_.0"], runStar (fn q => numbero q))

      (* ----------------------------------------------------------------- *)
      val () = Harness.section "absento"
      val () = checkTerms "absento forbids equality"
                 ([], runStar (fn q => conj [ absento (s "tea", q), q == s "tea" ]))
      val () = checkTerms "absento allows a different symbol"
                 ([s "cup"], runStar (fn q => conj [ absento (s "tea", q), q == s "cup" ]))
      val () = checkTerms "absento forbids nested occurrence"
                 ([], runStar (fn q => conj [ absento (s "tea", q),
                                              q == lst [s "cup", s "tea"] ]))
      val () = checkTerms "absento allows nested non-occurrence"
                 ([ lst [s "cup", s "milk"] ],
                  runStar (fn q => conj [ absento (s "tea", q),
                                          q == lst [s "cup", s "milk"] ]))
    in
      Harness.run ()
    end
end
