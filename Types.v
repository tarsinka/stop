Require Import Queue.
From Stdlib Require Import FSets.FMapList.
From Stdlib Require Import FSets.FMapFacts.
From Stdlib Require Import Structures.OrderedTypeEx.

Module NatMap := FMapList.Make(Nat_as_OT).
Module NatMapFacts   := FMapFacts.WFacts(NatMap).

Section Types.

Definition Vars     : Type := nat.
Definition Events   : Type := nat.
Definition States   : Type := nat.

Definition Sigma : Type := NatMap.t nat.

Record Gamma : Type := Ga
{
    sig : Sigma ;
    que : queue Events ;
}.

Record YContext : Type := Yc
{
    ygam : Gamma ;
    cur : list States ; (* la liste des états courants  *)
}.

Fact find_add : forall k (v : nat) s, NatMap.find k (NatMap.add k v s) = Some v.
Proof.
    intros k v s.
    apply NatMap.find_1.
    now apply NatMap.add_1.
    Qed.

End Types.