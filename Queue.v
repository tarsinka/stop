From Stdlib Require Import List.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Nat.
Import ListNotations.

Section Queue.

Set Implicit Arguments.

Record queue (A : Type) : Type := Que 
{
    popl : list A ;
    pshl : list A
}.

Definition queue_nil {A : Type} : queue A := Que [] [].

Definition queue_len {A : Type} (q : queue A) :=
    match q with Que popl pshl => length popl + length pshl end.

Definition queue_empty {A : Type} (q : queue A) := queue_len q =? 0.

Definition queue_roll {A : Type} (q : queue A) := Que (List.rev (pshl q)) [].

Definition enqueue {A : Type} (x : A) (q : queue A) :=
    match q with Que popl pshl => Que popl (x :: pshl) end.

Definition dequeue {A : Type} (q : queue A) :=
    if queue_empty q
    then q 
    else 
        let q := queue_roll q in
        match (popl q) with 
        | [] => q 
        | _ :: l => Que l (pshl q) 
        end.

Definition queue_head_opt {A : Type} q : option A :=
    match (popl q) with
    | [] => hd_error (rev (pshl q))
    | x :: _ => Some x
    end.

Definition queue_head {A : Type} (q : queue A) (default : A) : A :=
    match (queue_head_opt q) with
    | None => default
    | Some h => h
    end.

Definition is_head_of {A : Type} (e : A) q : Prop := queue_len q <> 0 /\ queue_head_opt q = Some e.

Notation "e ∙ q" := (is_head_of e q) (at level 16, no associativity).

Lemma iho_nil_false :
    forall {A : Type} (e : A), is_head_of e queue_nil -> False.
Proof.
    intros.
    destruct H as [_ H].
    cbn in H. discriminate H.
    Qed.

Lemma iho_len : 
    forall {A : Type} (e : A) q, 
    is_head_of e q -> queue_len q > 0.
Proof.
    intros.
    destruct q.
    destruct popl0 ; destruct pshl0 ; simpl.
    - exfalso. apply (iho_nil_false H).
    - apply PeanoNat.Nat.lt_0_succ.
    - apply PeanoNat.Nat.lt_0_succ.
    - apply PeanoNat.Nat.lt_0_succ.
    Qed.

Lemma enqueue_inject : 
    forall {A : Type} (e1 e2 : A) q1 q2,
    enqueue e1 q1 = enqueue e2 q2 -> q1 = q2.
Proof.
    intros.
    unfold enqueue in H.
    destruct q1 ; destruct q2.
    injection H. intros. 
    now rewrite H0, H2.
    Qed.

Lemma enqueue_inject_el : 
    forall {A : Type} (e1 e2 : A) q1 q2,
    enqueue e1 q1 = enqueue e2 q2 -> e1 = e2.
Proof.
    intros.
    unfold enqueue in H.
    destruct q1 ; destruct q2.
    injection H. intros.
    assumption.
    Qed.

Lemma hd_enqueue :
    forall {A : Type} (e e' : A) q,
    queue_head_opt q = Some e' -> 
    queue_head_opt (enqueue e q) = Some e'.
Proof.
    intros.
    destruct q as [pop psh].
    induction pop ; induction psh.
    all: cbn in *.
    - discriminate H.
    - destruct (rev psh). 
      all: simpl in * ; assumption.
    - assumption.
    - assumption.
    Qed.

Lemma que_empty_none : 
    forall {A : Type} (q : queue A), queue_len q = 0 <-> queue_head_opt q = None.
Proof.
    intros.
    split.
    + intros. destruct q.
      simpl in *.
      destruct popl0 ; destruct pshl0.
      all: cbn in *.
      - reflexivity.
      - discriminate H.
      - discriminate H.
      - discriminate H.
    + intros. destruct q.
      destruct popl0 ; destruct pshl0.
      all: simpl in *.
      - reflexivity.
      - cbn in H. exfalso.
        assert (H_not_nil : rev pshl0 ++ [a] <> []).
        {
            intro Hnil.
            apply app_eq_nil in Hnil as [_ Hnil].
            discriminate Hnil.
        }
        destruct (rev pshl0 ++ [a]).
        now apply H_not_nil.
        cbn in H. discriminate H.
      - discriminate H.
      - discriminate H.
    Qed.

Lemma enque_deque :
    forall {A : Type} q (e : A),
    queue_len q > 0 -> dequeue (enqueue e q) = enqueue e (dequeue q).
Proof.
    intros.
    destruct q.
    destruct popl0 ; destruct pshl0 ; simpl.
    - exfalso. simpl in H. apply (PeanoNat.Nat.lt_irrefl 0 H). 
    - cbn. destruct (rev pshl0) ; simpl.
      + admit.
      + admit.
    Admitted.

Lemma enqueue_some_eq :
    forall {A : Type} q (e f : A),
    queue_head_opt q = Some f ->
    queue_head_opt (enqueue e q) = Some f.
Proof.
    intros.
    rewrite <- H.
    unfold enqueue, queue_head_opt.
    destruct q.
    destruct popl0 ; destruct pshl0 ; simpl in *.
    - exfalso. unfold queue_head_opt in H.
      simpl in H. discriminate H.
    - induction (rev pshl0) ; simpl ; reflexivity.
    - reflexivity.
    - reflexivity.
    Qed.

Lemma enqueue_some :
    forall {A : Type} (e : A) q,
    queue_head_opt (enqueue e q) <> None.
Proof.
    intros.
    destruct q.
    destruct popl0 ; destruct pshl0 ; cbn.
    - intro. discriminate H.
    - induction (rev pshl0) ; simpl.
      + intros hN. discriminate hN.
      + intros hN. discriminate hN.
    - intro. discriminate H.
    - intro. discriminate H.
    Qed.

End Queue.