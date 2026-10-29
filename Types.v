Require Import Queue.
From Stdlib Require Import FSets.FMapInterface FSets.FMapList.
From Stdlib Require Import FSets.FMapFacts.
From Stdlib Require Import Structures.OrderedTypeEx.
From Stdlib Require Import Logic.ProofIrrelevance.

Module NatMap := FMapList.Make(Nat_as_OT).
Module NatMapFacts := FMapFacts.WFacts(NatMap).
Module NatMapProps := WProperties_fun Nat_as_OT NatMap.

Lemma fmap_ext : 
    forall (m m' : NatMap.t nat), NatMap.this m = NatMap.this m' -> m = m'.
Proof.
    intros [l p] [l' p'] H.
    simpl in H.
    subst l.
    now rewrite (proof_irrelevance _ p p').
Qed.

Lemma fmap_equal_eq :
    forall (m m' : NatMap.t nat), NatMap.Equal m m' -> m = m'.
Proof.
    intros.
    apply (fmap_ext m m').
    unfold NatMap.Equal in H.
    destruct m ; destruct m'. cbn in *.
    Admitted.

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