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
Definition CurrentStateVar a := Var (a + 1).

Definition p0 : promela := PSeq (PAssign 0 (Cst 3)) (PEnqueue 2).
Definition p1 : promela := PAssign 0 (Cst 3) ;; PEnqueue 2 ;; PDequeue 0.

(*
    Le type PState est l'état manipulé par la
    sémantique. Il est composé de:
    - [pro] le programme Promela,
    - [sig] la fonction d'assignation,
    - [que] la queue des événements,
    - [alp] la pile de continuation.
*)

Record PValue := Pv
{
    pgam : Gamma ;
    alp : list promela ;
}.

Record PState := Ps
{
    pro : promela ;
    val : PValue ;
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

Inductive Select : PValue -> promela -> list promela -> Type :=
| SSome : forall c p ps ps', ps = p :: ps' \/ Select c p ps' -> Select c p ps.

(*
    Ensemble des règles pour la sémantique à grands pas
    de P-.
*)

Inductive PromelaSemantics : PValue -> promela -> PValue -> Prop :=
| ps_ass :
    forall v a x c,
    arith_interp a (sig (pgam c)) = x ->
    PromelaSemantics c (PAssign v a) 
    (Pv (Ga (NatMap.add v x (sig (pgam c))) (que (pgam c))) (alp c))
| ps_grd_true :
    forall b p org fnl,
    boole_interp b (sig (pgam org)) = true ->
    PromelaSemantics org p fnl ->
    PromelaSemantics org (PGuard b ;; p) fnl
| ps_grd_false :
    forall b p org,
    boole_interp b (sig (pgam org)) = false ->
    (* PromelaSemantics org p fnl -> *)
    PromelaSemantics org (PGuard b ;; p) org
| ps_enq :
    forall x s q α,
    PromelaSemantics
    (Pv (Ga s q) α)
    (PEnqueue x)
    (Pv (Ga s (enqueue x q)) α)
| ps_deq :
    forall v e s q α,
    is_head_of e q ->
    PromelaSemantics
    (Pv (Ga s q) α)
    (PDequeue v)
    (Pv (Ga (NatMap.add v e s) (dequeue q)) α)
| ps_ite_a :
    forall p1 p2 org fnl,
    PotentialExec org p1 ->
    PromelaSemantics org p1 fnl ->
    PromelaSemantics org (PIf p1 p2) fnl
| ps_ite_b :
    forall p1 p2 org fnl,
    BlockedExec org p1 ->
    PromelaSemantics org p2 fnl ->
    PromelaSemantics org (PIf p1 p2) fnl
| ps_brk :
    forall p s q α s' q' α',
    let fnl := Pv (Ga s' q') α' in
    PromelaSemantics (Pv (Ga s q) α) p fnl ->
    PromelaSemantics (Pv (Ga s q) (p :: α)) PBreak fnl
| ps_els : forall c, PromelaSemantics c PElse c
| ps_skp : forall c, PromelaSemantics c PSkp c
| ps_do_a : 
    forall c c' c'' p1 p2,
    PotentialExec c p1 ->
    PromelaSemantics c p1 c' ->
    PromelaSemantics c' (PDo p1 p2) c'' ->
    PromelaSemantics c (PDo p1 p2) c''
| ps_do_b :
    forall c c' c'' p1 p2,
    BlockedExec c p1 ->
    PromelaSemantics c p2 c' ->
    (c <> c' -> PromelaSemantics c' (PDo p1 p2) c'') ->
    PromelaSemantics c (PDo p1 p2) c''
| ps_seq :
    forall p1 p2 org org' org'',
    PromelaSemantics org p1 org' ->
    PromelaSemantics org' p2 org'' ->
    PromelaSemantics org (PSeq p1 p2) org''.

Notation "c ⊢ p ⇓ c'" := (PromelaSemantics c p c') (at level 17).

(* Definition sem_example : c0 ⊢ p1 ⇓ c1.
Proof.
    unfold p1.
    remember (Pv (NatMap.add 0 3 (sig c0)) (que c0) (alp c0)) as org'.
    apply ps_seq with org'.
    - apply pe_ass.
    - rewrite Heqorg'. apply ps_ass. now cbn.
    - apply ps_seq with (org' := Pv (sig org') (enqueue 2 (que org')) (alp org')).
      + apply pe_enq.
      + rewrite Heqorg'. cbn. unfold q0. unfold queue_nil. 
        apply (ps_enq (Cst 2)).
        now cbn.
      + rewrite Heqorg'. cbn. unfold c1. 
        assert (hP : q0 = dequeue (enqueue 2 q0)). now cbn.
        rewrite hP.
        unfold s1.
        apply ps_deq.
        unfold is_head_of. 
        split. all: now cbn.
    Qed. *)

End Syntax.