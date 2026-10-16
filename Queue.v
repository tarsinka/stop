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

Definition queue_empty {A : Type} (q : queue A) := Nat.eqb (queue_len q) 0.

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

Lemma enqueue_dequeue_comm :
    forall {A : Type} (e f : A) q,
    queue_head_opt q = Some f ->
    dequeue (enqueue e q) = enqueue e (dequeue q).
Proof.
    intros.
    unfold enqueue. unfold dequeue.
    destruct q. simpl.
    unfold queue_empty.
    Admitted.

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
    forall {A : Type} (q : queue A), queue_len q = 0 -> queue_head_opt q = None.
Proof.
    intros.
    destruct q.
    simpl in *.
    destruct popl0 ; destruct pshl0.
    all: cbn in *.
    - reflexivity.
    - discriminate H.
    - discriminate H.
    - discriminate H.
    Qed.

Lemma que_not_empty_some :
    forall {A : Type} (q : queue A),
    queue_len q <> 0 -> exists e, queue_head_opt q = Some e.
Proof.
    intros.
    destruct q.
    simpl in *.
    destruct popl0 ; destruct pshl0.
    all: cbn in *.
    - exfalso. now apply H.
    - admit.
    - admit.
    - admit.
    Admitted.

End Queue.