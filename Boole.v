Require Import Types.
Require Import Arith.
From Stdlib Require Import Init.Nat.

Section Boole.

Inductive boole : Type :=
| BTrue : boole
| BNeg  : boole -> boole
| BAnd  : boole -> boole -> boole
| BEq   : arith -> arith -> boole
| BLt   : arith -> arith -> boole.

Notation "! x" := (BNeg x) (at level 16, no associativity).
Notation "x == y" := (BEq x y) (at level 16, no associativity).
Notation "x & y" := (BAnd x y) (at level 16, right associativity).

Inductive BSem (s : Sigma) : boole -> Prop :=
| bs_true       : BSem s BTrue
| bs_and a b    : BSem s a -> BSem s b -> BSem s (BAnd a b)
| bs_eq a b     : arith_interp a s = arith_interp b s -> BSem s (BEq a b)
| bs_lt a b     : arith_interp a s < arith_interp b s -> BSem s (BLt a b).

(*
    The interpretation function of boolean expressions
*)

Fixpoint boole_interp b (s : Sigma) : bool :=
    match b with
    | BTrue => true
    | BNeg b => negb (boole_interp b s)
    | BAnd b_1 b_2 => andb (boole_interp b_1 s) (boole_interp b_2 s)
    | BEq a_1 a_2 => Nat.eqb (arith_interp a_1 s) (arith_interp a_2 s)
    | BLt a_1 a_2 => ltb (arith_interp a_1 s) (arith_interp a_2 s)
    end.

End Boole.