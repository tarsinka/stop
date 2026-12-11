Require Import Queue.
Require Import Arith.
Require Import Boole.
Require Import Types.
From Stdlib Require Import List.
Import ListNotations.

Inductive promela : Type :=
| PSkp      : promela
| PAssign   : Vars -> arith -> promela
| PGuard    : boole -> promela
| PEnqueue  : Events -> promela
| PDequeue  : Vars -> promela
| PSeq      : promela -> promela -> promela
| PIf       : promela -> promela -> promela
| PDo       : promela -> promela -> promela
| PBreak    : promela.
(* | PElse     : promela. *)

(* Notation "s ;; t" := (PSeq s t) (at level 16, right associativity). *)

Definition CurrentEventVar := Var 0.
Definition CurrentStateVar a := Var (1 + a).

Definition p0 : promela := PSeq (PAssign 0 (Cst 3)) (PEnqueue 2).
Definition p1 : promela := PSeq (PAssign 0 (Cst 3)) (PSeq (PEnqueue 2) (PDequeue 0)).

Record PValue := Pv
{
    pgam : Gamma ;
    alp : list promela ;
}.

Inductive PotentialExec (c : PValue) : promela -> Prop :=
| pe_skp : PotentialExec c PSkp
| pe_ass : forall v a, PotentialExec c (PAssign v a)
| pe_grd : forall b, boole_interp b (sig (pgam c)) = true -> PotentialExec c (PGuard b)
| pe_enq : forall e, PotentialExec c (PEnqueue e)
| pe_deq : forall (q : queue Events) v, queue_len (que (pgam c)) <> 0 -> PotentialExec c (PDequeue v)
| pe_seq : forall p1 p2, PotentialExec c p1 -> PotentialExec c (PSeq p1 p2)
| pe_ite : forall p1 p2, PotentialExec c (PIf p1 p2)
| pe_doo : forall p1 p2, PotentialExec c (PDo p1 p2)
| pe_brk : PotentialExec c PBreak.
(* | pe_els : PotentialExec c PElse. *)

Definition s0 : Sigma := NatMap.empty nat.
Definition s0': Sigma := NatMap.add 0 3 s0.
Definition s1 : Sigma := NatMap.add 0 2 s0'.
Definition q0 : queue Events := queue_nil.
Definition α0 : list promela := [].

Definition c0 : PValue := Pv (Ga s0 q0) α0.
Definition c1 : PValue := Pv (Ga s1 q0) α0.

Definition example : PotentialExec c0 p0.
Proof.
    unfold p0.
    apply pe_seq.
    apply pe_ass.
    Qed.

(*
    Le prédicat BlockedExec renvoie vrai lorsque:
    - une garde booléenne est fausse
    - le défilement se fait sur une queue vide
    - BlockedExec p1 est vrai pour p1 ; p2
*)

Inductive BlockedExec (c : PValue) : promela -> Prop :=
| be_grd : forall b, boole_interp b (sig (pgam c)) = false -> BlockedExec c (PGuard b)
| be_deq : forall e, queue_len (que (pgam c)) = 0 -> BlockedExec c (PDequeue e)
| be_seq : forall p1 p2, BlockedExec c p1 -> BlockedExec c (PSeq p1 p2).

(*
    Ensemble des règles pour la sémantique à grands pas
    de P-.
*)

Inductive PromelaSemantics : nat -> option PValue -> promela -> option PValue -> Prop :=
| ps_ass :
    forall fl v a x c,
    arith_interp a (sig (pgam c)) = x ->
    PromelaSemantics fl (Some c) (PAssign v a) 
    (Some (Pv (Ga (NatMap.add v x (sig (pgam c))) (que (pgam c))) (alp c)))
| ps_grd_true :
    forall fl b org,
    boole_interp b (sig (pgam org)) = true ->
    PromelaSemantics fl (Some org) (PGuard b) (Some org)
| ps_grd_false :
    forall fl b org,
    boole_interp b (sig (pgam org)) = false ->
    PromelaSemantics fl (Some org) (PGuard b) None
| ps_enq :
    forall fl x s q α,
    PromelaSemantics fl
    (Some (Pv (Ga s q) α))
    (PEnqueue x)
    (Some (Pv (Ga s (enqueue x q)) α))
| ps_deq :
    forall fl v e s q α,
    is_head_of e q ->
    PromelaSemantics fl
    (Some (Pv (Ga s q) α))
    (PDequeue v)
    (Some (Pv (Ga (NatMap.add v e s) (dequeue q)) α))
| ps_ite_a :
    forall fl p1 p2 org fnl,
    PotentialExec org p1 ->
    PromelaSemantics fl (Some org) p1 fnl ->
    PromelaSemantics fl (Some org) (PIf p1 p2) fnl
| ps_ite_b :
    forall fl p1 p2 org fnl,
    BlockedExec org p1 ->
    PromelaSemantics fl (Some org) p2 fnl ->
    PromelaSemantics fl (Some org) (PIf p1 p2) fnl
| ps_ite_seq_a :
    forall fl p p1 p2 org fnl,
    PotentialExec org p1 ->
    PromelaSemantics fl (Some org) (PSeq p1 p) fnl ->
    PromelaSemantics fl (Some org) (PSeq (PIf p1 p2) p) fnl
| ps_ite_seq_b :
    forall fl p p1 p2 org fnl,
    BlockedExec org p1 ->
    PromelaSemantics fl (Some org) (PSeq p2 p) fnl ->
    PromelaSemantics fl (Some org) (PSeq (PIf p1 p2) p) fnl
| ps_break :
    forall fl p copt,
    PromelaSemantics fl copt (PSeq PBreak p) copt
| ps_do :
    forall fl c c' p1 p2,
    PromelaSemantics fl (Some c) (PSeq (PIf p1 p2) (PDo p1 p2)) (Some c') ->
    PromelaSemantics (S fl) (Some c) (PDo p1 p2) (Some c')
| ps_do_stop :
    forall c c' p1 p2,
    c = c' ->
    PromelaSemantics 0 (Some c) (PDo p1 p2) (Some c')
| ps_skp : forall fl c, PromelaSemantics fl (Some c) PSkp (Some c)
| ps_seq :
    forall fl p1 p2 org org' org'',
    PromelaSemantics fl org p1 org' ->
    PromelaSemantics fl org' p2 org'' ->
    PromelaSemantics fl org (PSeq p1 p2) org''
| ps_none : forall fl p, PromelaSemantics fl None p None.

Notation "k @ c ⊢ₓ p ⇓ c'" := (PromelaSemantics k c p c') (at level 17).