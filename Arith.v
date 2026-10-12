Require Import Types.

Section Arith.

Inductive arith : Type :=
| Cst : nat -> arith
| Var : Vars -> arith
| Sum : arith -> arith -> arith.

(*
    The interpretation function of arithmetic expressions
*)

Fixpoint arith_interp a (s : Sigma) : nat :=
    match a with
    | Cst n => n
    | Var x => match NatMap.find x s with None => 0 | Some e => e end
    | Sum a_1 a_2 => arith_interp a_1 s + arith_interp a_2 s
    end.

End Arith.