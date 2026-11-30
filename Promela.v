Require Import Queue.
Require Import Arith.
Require Import Boole.
Require Import Types.
From Stdlib Require Import List.
Import ListNotations.

Section Syntax.

Inductive promela : Type :=
| PSkp      : promela
| PAssign   : Vars -> arith -> promela
| PGuard    : boole -> promela
| PEnqueue  : Events -> promela
| PDequeue  : Vars -> promela
| PSeq      : promela -> promela -> promela
| PIf       : promela -> promela -> promela
| PDo       : promela -> promela -> promela
| PBreak    : promela
| PElse     : promela.

Notation "s ;; t" := (PSeq s t) (at level 16, right associativity).

Definition CurrentEventVar := Var 0.
Definition CurrentStateVar a := Var (1 + a).

Definition p0 : promela := PSeq (PAssign 0 (Cst 3)) (PEnqueue 2).
Definition p1 : promela := PAssign 0 (Cst 3) ;; PEnqueue 2 ;; PDequeue 0.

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
| pe_brk : PotentialExec c PBreak
| pe_els : PotentialExec c PElse.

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
    Le prédicat Select choisi le programme p tel
    que PotentialExec p est vrai.
*)

(* Inductive Select : PValue -> promela -> list promela -> Type :=
| SSome : forall c p ps ps', ps = p :: ps' \/ Select c p ps' -> Select c p ps. *)

(*
    Ensemble des règles pour la sémantique à grands pas
    de P-.
*)

Inductive PromelaSemantics : option PValue -> promela -> option PValue -> Prop :=
| ps_ass :
    forall v a x c,
    arith_interp a (sig (pgam c)) = x ->
    PromelaSemantics (Some c) (PAssign v a) 
    (Some (Pv (Ga (NatMap.add v x (sig (pgam c))) (que (pgam c))) (alp c)))
| ps_grd_true :
    forall b org,
    boole_interp b (sig (pgam org)) = true ->
    PromelaSemantics (Some org) (PGuard b) (Some org)
| ps_grd_false :
    forall b org,
    boole_interp b (sig (pgam org)) = false ->
    PromelaSemantics (Some org) (PGuard b) None
| ps_enq :
    forall x s q α,
    PromelaSemantics
    (Some (Pv (Ga s q) α))
    (PEnqueue x)
    (Some (Pv (Ga s (enqueue x q)) α))
| ps_deq :
    forall v e s q α,
    is_head_of e q ->
    PromelaSemantics
    (Some (Pv (Ga s q) α))
    (PDequeue v)
    (Some (Pv (Ga (NatMap.add v e s) (dequeue q)) α))
| ps_ite_a :
    forall p1 p2 org fnl,
    PotentialExec org p1 ->
    PromelaSemantics (Some org) p1 (Some fnl) ->
    PromelaSemantics (Some org) (PIf p1 p2) (Some fnl)
| ps_ite_b :
    forall p1 p2 org fnl,
    BlockedExec org p1 ->
    PromelaSemantics (Some org) p2 (Some fnl) ->
    PromelaSemantics (Some org) (PIf p1 p2) (Some fnl)
| ps_brk :
    forall p s q α s' q' α',
    let fnl := Pv (Ga s' q') α' in
    PromelaSemantics (Some (Pv (Ga s q) α)) p (Some fnl) ->
    PromelaSemantics (Some (Pv (Ga s q) (p :: α))) PBreak (Some fnl)
| ps_els : forall c, PromelaSemantics (Some c) PElse (Some c)
| ps_skp : forall c, PromelaSemantics (Some c) PSkp (Some c)
| ps_do_a :
    forall c c' c'' p1 p2,
    PotentialExec c p1 ->
    PromelaSemantics (Some c) p1 (Some c') ->
    PromelaSemantics (Some c') (PDo p1 p2) (Some c'') ->
    PromelaSemantics (Some c) (PDo p1 p2) (Some c'')
| ps_do_b :
    forall c c' c'' p1 p2,
    BlockedExec c p1 ->
    PromelaSemantics (Some c) p2 (Some c') ->
    (c <> c' -> PromelaSemantics (Some c') (PDo p1 p2) (Some c'')) ->
    PromelaSemantics (Some c) (PDo p1 p2) (Some c'')
| ps_seq :
    forall p1 p2 org org' org'',
    PromelaSemantics org p1 org' ->
    PromelaSemantics org' p2 org'' ->
    PromelaSemantics org (PSeq p1 p2) org''
| ps_none : forall p, PromelaSemantics None p None.

Notation "c ⊢ p ⇓ c'" := (PromelaSemantics c p c') (at level 17).

(*
    [ps_seq_trans] énonce que pour tous programmes Promela
    p, q et r, on a (p ;; q) ;; r qui s'évalue de la même
    manière que p ;; (q ;; r).
*)

Theorem ps_seq_trans :
    forall copt copt' p q r, 
    PromelaSemantics copt (PSeq (PSeq p q) r) copt' <-> PromelaSemantics copt (PSeq p (PSeq q r)) copt'.
Proof.
    intros.
    split ; intros.
    - inversion H ; subst.
      + inversion H3 ; subst.
        * eapply ps_seq. apply H4.
          eapply ps_seq. apply H7.
          apply H5.
        * apply ps_seq with (org' := None).
          apply ps_none.
          apply ps_seq with (org' := None).
          apply ps_none.
          assumption.
      + apply ps_none.
    - inversion H ; subst.
      + inversion H5 ; subst.
        * eapply ps_seq.
          eapply ps_seq. apply H3.
          apply H4. apply H7.
        * eapply ps_seq.
          eapply ps_seq.
          apply H3. apply ps_none. 
          apply ps_none.
      + apply ps_none.
    Qed.      
    
End Syntax.