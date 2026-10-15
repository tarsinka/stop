Require Import Promela.
Require Import Yakindu.
Require Import Arith.
Require Import Boole.
Require Import Queue.
Require Import Types.
From Stdlib Require Import List.
Import ListNotations.

Section Translation.

Definition context_trans (yc : YContext) (pg : Gamma) : Prop :=
  let yg := ygam yc in
  (*
    Assure l'égalité des queues
  *)
  match queue_head_opt (que yg) with
    | None => que yg = que pg
    | Some e => que yg = enqueue e (que pg) /\ NatMap.find 0 (sig pg) = Some e
  end /\
  (*
    Transpose [cur] aux variables Promela
  *)
  (forall i, nth_error (cur yc) i = NatMap.find (i + 1) (sig pg)) /\
  (*
    Transpose l'assignation des variables Yakindu vers celle des variables Promela
  *)
  forall k, NatMap.find k (sig yg) = NatMap.find (k + S (length (cur yc))) (sig pg).

(*
  Construit un contexte Promela à partir d'un contexte Yakindu.
*)

Definition translate_context (yc : YContext) : Gamma :=
  let ygam := ygam yc in
  let psig := NatMap.add 0 (queue_head (que ygam) 0) (NatMap.empty nat) in
  let (_, psig) := 
    fold_right 
    (fun s acc => let 'pair i sig := acc in (S i, NatMap.add i s sig)) 
    (pair 1 psig) (cur yc) in
  let psig :=
    fold_right
    (fun el sig => 
      let 'pair k v := el in
      NatMap.add (k + S (length (cur yc))) v sig)
    psig (NatMap.elements (sig ygam)) in
  let pque := dequeue (que ygam) in
  Ga psig pque.

Theorem correctness_context :
  forall c, context_trans c (translate_context c).
Proof.
  intros c.
  unfold context_trans. split.
  - destruct queue_head_opt.
    split.
    unfold translate_context. 
  Admitted.

Corollary context_exists :
  forall c, exists g, context_trans c g.
Proof.
  intros c. exists (translate_context c). apply correctness_context.
  Qed.

Lemma context_eq :
  forall c c' g g',
  c = c' ->
  context_trans c g ->
  context_trans c' g' ->
  g = g'.
Proof.
  intros.
  destruct H0 as [hQ [hC hS]].
  destruct H1 as [hQ' [hC' hS']].
  destruct g. destruct g'.
  rewrite H in *.
  simpl in *.
  assert (hQEq : que = que0).
  {
    destruct queue_head_opt.
    destruct hQ as [hQ _].
    destruct hQ' as [hQ' _].
    rewrite hQ' in hQ.
    symmetry.
    apply (enqueue_inject e que0 que hQ).
    now rewrite <- hQ, hQ'.
  }
  assert (hSEq : sig = sig0).
  {
    clear hQ hQ'.
    admit.
  }
  now rewrite hQEq, hSEq.
  Admitted.

Fixpoint translate_arith offset (a : arith) : arith :=
  match a with
  | Cst _ => a
  | Var v => Var (v + offset)
  | Sum a1 a2 => Sum (translate_arith offset a1) (translate_arith offset a2)
  end.

Lemma correctness_arith : 
  forall a c pg,
  context_trans c pg ->
  arith_interp a (sig (ygam c)) = arith_interp (translate_arith (1 + length (cur c)) a) (sig pg).
Proof.
  intros.
  destruct H as [hH1 [hH2 hH3]].
  induction a.
  - reflexivity.
  - cbn. rewrite (hH3 v). reflexivity.
  - cbn. rewrite IHa1, IHa2. reflexivity.
  Qed.

Fixpoint translate_boole offset (b : boole) : boole :=
  match b with
  | BTrue => b
  | BNeg b => BNeg (translate_boole offset b)
  | BAnd b1 b2 => BAnd (translate_boole offset b1) (translate_boole offset b2)
  | BEq a1 a2 => BEq (translate_arith offset a1) (translate_arith offset a2)
  | BLt a1 a2 => BLt (translate_arith offset a1) (translate_arith offset a2)
  end.

Lemma correctness_boole :
  forall b c pg,
  context_trans c pg ->
  boole_interp b (sig (ygam c)) = boole_interp (translate_boole (1 + length (cur c)) b) (sig pg).
Proof.
  intros.
  induction b.
  - reflexivity.
  - cbn. now rewrite IHb.
  - cbn. now rewrite IHb1, IHb2.
  - cbn. 
    rewrite (correctness_arith a0 c pg H).
    rewrite (correctness_arith a c pg H). 
    reflexivity.
  - cbn.
    rewrite (correctness_arith a0 c pg H). simpl.
    rewrite (correctness_arith a c pg  H).
    reflexivity.
  Qed.

Fixpoint translate_reaction offset (r : YakinduReaction) : promela :=
    match r with
    | YAssign v a => PAssign v (translate_arith offset a)
    | YIfte b r1 r2 => 
        PIf 
        (PSeq (PGuard (translate_boole offset b)) (translate_reaction offset r1)) 
        (PSeq PElse (translate_reaction offset r2))
    | YRaise e => PEnqueue e
    | YSkp => PSkp
    | YSeq r1 r2 => 
        PSeq 
        (translate_reaction offset r1) 
        (translate_reaction offset r2)
    end.

Theorem correctness_trans_reaction :
    forall r c c' g g' alp,
    context_trans c g ->
    context_trans c' g' ->
    cur c = cur c' ->
    YakinduReactionSem (ygam c) r (ygam c') ->
    exists alp',
    PromelaSemantics (Pv g alp) (translate_reaction (1 + length (cur c)) r) (Pv g' alp').
Proof.
  intros r c c' g g' alp hC hC' curEq hRed.
  remember (ygam c) as gc.
  remember hC as hCRem.
  unfold context_trans in hC, hC'.
  clear HeqhCRem.
  induction hRed. all: simpl in *.
  - destruct g0 as [sig0 que0].
    destruct g as  [sig que].
    destruct g' as [sig' que']. 
    simpl in *. eexists.
    assert (sigRel : sig' = NatMap.add v x sig).
    {
     admit. 
    }
    assert (queRel : que' = que).
    {
      rewrite <- Heqgc in hC.
      destruct hC as [hCq _]. 
      destruct hC' as [hCq' _].
      simpl in *.
      destruct queue_head_opt.
      + destruct hCq as [hCq _]; destruct hCq' as [hCq' _].
        rewrite hCq' in hCq.
        apply (enqueue_inject e que' que hCq).
      + now rewrite <- hCq, <- hCq'.
    }
    rewrite sigRel, queRel.
    eapply ps_ass. cbn.
    specialize (correctness_arith a c (Ga sig que) hCRem) as hX.
    simpl in hX. rewrite <- hX, <- H, <- Heqgc. 
    now simpl.
  - specialize (IHhRed hC' Heqgc).
    destruct IHhRed as [alp' IH].
    exists alp'. clear hC hC'.
    apply ps_ite_a.
    + apply pe_seq. apply pe_grd. simpl.
      rewrite <- H, Heqgc. symmetry.
      apply (correctness_boole b c g hCRem).
    + apply ps_grd_true. rewrite <- H, Heqgc. simpl. symmetry.
      apply (correctness_boole b c g hCRem).
      assumption.
  - specialize (IHhRed hC' Heqgc).
    destruct IHhRed as [alp' IH].
    exists alp'. clear hC hC'.
    apply ps_ite_b.
    + apply be_seq. apply be_grd. rewrite <- H, Heqgc. symmetry.
      apply (correctness_boole b c g hCRem).
    + eapply ps_seq. apply ps_els.
      assumption.
  - exists alp.
    rewrite Heqgc in *.
    destruct g as [sig que]; destruct g' as [sig' que'].
    simpl in *.
    destruct hC as [hC _].
    destruct hC' as [hC' _].
    assert (hS : sig = sig'). admit.
    assert (hQ : que' = enqueue e que).
    {
      specialize (Queue.hd_enqueue e) as hE.
      admit.
    }
    rewrite <- hS, hQ. apply ps_enq.
  - exists alp.
    assert (hG : g = g'). admit.
    rewrite hG. apply ps_skp.
  Admitted.

(* Theorem correctness_trans_reaction :
    forall r g g' alp,
    YakinduReactionSem g r g' ->
    exists alp',
    PromelaSemantics (Pv g alp) (translate_reaction r) (Pv g' alp').
Proof.
    intros r g g' alp X.
    revert alp.
    induction X. all: cbn ; intro.
    - exists alp.
      apply ps_ass. now cbn.
    - destruct (IHX alp) as [alp' H1]. 
      exists alp'.
      apply ps_ite_a.
      apply pe_seq. apply pe_grd. now cbn.
      apply ps_grd_true. auto.
      assumption.
    - destruct (IHX alp) as [alp' H1].
      exists alp'.
      apply ps_ite_b.
      apply be_seq. apply be_grd. now cbn.
      eapply ps_seq.
      apply ps_els.
      assumption.
    - exists alp.
      destruct g. cbn. 
      apply ps_enq.
    - exists alp. now apply ps_skp.
    - destruct (IHX1 alp) as [alp' H1].
      destruct (IHX2 alp') as [alp'' H2].
      exists alp''.
      apply ps_seq with (org' := Pv g' alp').
      all: assumption.
    Qed. *)

Definition translate_transition offset (t : YakinduTrans) : promela :=
  PSeq 
  (PGuard (BAnd (BEq CurrentEventVar (Cst (evt t))) (translate_boole offset (grd t))))
  (PSeq (PAssign ((aut t) + 1) (Cst (dst t))) (translate_reaction offset (stm t))).

Theorem correctness_trans_trs :
  forall t c c' g g' alp,
  length (cur c) = length (cur c') ->
  context_trans c g ->
  context_trans c' g' ->
  TransitionSemantics c t c' -> 
  exists alp',
  PromelaSemantics 
  (Pv g alp) 
  (translate_transition (1 + length (cur c)) t) 
  (Pv g' alp').
Proof.
  intros.
  unfold translate_transition.
  destruct H2 as [hQ [hQ2 [hG [hR hC]]]].
  pose (c0 := Yc (ygam c) (cur c')).
  pose (g0 := Ga (NatMap.add (aut t + 1) (dst t) (sig g)) (que g)).
  assert (hEq : context_trans c0 g0).
  {
    split.
    - unfold c0. simpl.
      destruct H0 as [H0 _]. rewrite hQ in *. 
      destruct H0 as [H0 H0'].
      split. 
      + assumption.
      + rewrite <- H0'. 
        apply NatMapFacts.add_neq_o.
        destruct (aut t). all: intro ; discriminate H2.
    - split.
      + intros. destruct H1 as [_ [H1 _]].
        specialize (H1 i). admit.
      + intros. destruct H0 as [_ [_ H0]].
        specialize (H0 k). admit.
  }
  specialize (correctness_trans_reaction (stm t) c0 c' g0 g' alp hEq H1 hR) as hX.
  destruct hX as [alp' hX].
  eexists.
  apply ps_grd_true.
  - destruct t. cbn in *.
    rewrite (correctness_boole grd c g H0) in hG. 
    simpl in hG. 
    rewrite hG.
    unfold context_trans in H0. 
    rewrite hQ in H0. 
    destruct H0 as [[_ H0] _].
    rewrite H0. 
    rewrite PeanoNat.Nat.eqb_refl.
    reflexivity.
  - eapply ps_seq.
    + apply ps_ass with (x := dst t). 
      reflexivity.
    + destruct hC as [hC1 hC2].
      cbn.
      unfold g0 in hX. simpl in hX.
      rewrite H. eapply hX.
  Admitted.

Definition translate_transition_list offset trs : promela :=
  fold_right 
  (fun t pp => PIf (translate_transition offset t) (PSeq PElse pp)) 
  PSkp 
  trs.

Theorem correctness_trans_trs_list :
  forall trs c c' g g' alp,
  context_trans c g -> 
  context_trans c' g' ->
  TransitionSem c trs c' -> 
  exists alp',
  PromelaSemantics (Pv g alp) (translate_transition_list (1 + length (cur c)) trs) (Pv g' alp').
Proof.
  intros.
  induction trs.
  all: cbn.
  - exists alp. inversion H1.
    specialize (context_eq c c' g g' H2 H H0) as hEq.
    rewrite hEq.
    apply ps_skp.
  - inversion H1.
    destruct H5.
    + specialize (correctness_trans_trs a c c' g g' alp H H0 H5).
      destruct H5 as [hQ [hQ2 [hG [hR hC]]]].
      intros hX. destruct hX as [alp' hX].
      eexists.
      apply ps_ite_a.
      * unfold translate_transition.
        apply pe_seq. apply pe_grd. cbn.
        rewrite (correctness_boole (grd a) c g H) in hG. 
        simpl in hG. rewrite hG. 
        destruct H as [Hq _].
        rewrite hQ in Hq. destruct Hq as [Hq1 Hq2].
        rewrite Hq2.
        rewrite PeanoNat.Nat.eqb_refl.
        reflexivity. 
      * apply hX.
    + destruct H5.
      specialize (IHtrs H6).
      destruct IHtrs as [alp' IHtrs].
      exists alp'.
      apply ps_ite_b.
      * unfold translate_transition.
        apply be_seq. apply be_grd. cbn.
        rewrite (correctness_boole (grd a) c g H) in H5.
        simpl in H5. rewrite H5.
        rewrite Bool.andb_comm. now cbn.
      * unfold translate_transition_list in IHtrs.
        eapply ps_seq. apply ps_els.
        assumption.
  Qed.

Fixpoint translate_automata offset (a : YakinduAutomata) {struct a} : promela :=
  match a with
  | Automata n sts =>
    fold_right 
    (fun s pp => 
      match s with
      | State sid _ _ =>
      PIf 
        (PSeq (PGuard (BEq (CurrentStateVar n) (Cst sid))) (translate_state offset s)) 
        (PSeq PElse pp) 
      end) 
      PSkp 
      sts 
  end
with translate_state offset (s : YakinduState) {struct s} : promela :=
  match s with
  | State _ ats trs =>
    (*
      Traduction de l'ensemble des sous-automates de l'état
    *)
    fold_right 
    (fun a pp => PSeq (translate_automata offset a) pp) 
    (translate_transition_list offset trs) 
    ats 
  end.

Theorem correctness_state :
  forall s c c' g g' alp,
  context_trans c g ->
  context_trans c' g' ->
  YakinduSSem c s c' ->
  exists alp',
  PromelaSemantics (Pv g alp) (translate_state (1 + length (cur c)) s) (Pv g' alp')
with correctness_automata :
  forall a c c' g g' alp,
  context_trans c g ->
  context_trans c' g' ->
  YakinduASem c a c' ->
  exists alp',
  PromelaSemantics (Pv g alp) (translate_automata (1 + length (cur c)) a) (Pv g' alp').
Proof.
  all: intros.
  - induction H1.
    revert H1. revert H. revert c. revert g. revert alp.
    induction dms. all: cbn.
    + intros. inversion H1. rewrite H3 in *.
      specialize (correctness_trans_trs_list trs c' c'' g g' alp H H0 H2).
      intros hZ. destruct hZ as [alp' hZ].
      exists alp'.
      apply hZ.
    + intros. inversion H1.
      specialize (context_exists c0) as hOrg.
      destruct hOrg as [g0 Hg0].
      specialize (correctness_automata a c c0 g g0 alp H Hg0 H6).
      destruct correctness_automata as [alp1' correctness_automata].
      specialize (IHdms alp1' g0 c0 Hg0 H8).
      destruct IHdms as [alp0' IHdms].
      exists alp0'. cbn. 
      eapply ps_seq.
      apply correctness_automata.  
      simpl in IHdms. rewrite H5. apply IHdms.
  - destruct a as [n sts]. 
    induction sts.
    all: simpl ; inversion H1.
    + eexists.
      specialize (context_eq c c' g g' H3 H H0) as hEq.
      rewrite hEq. apply ps_skp.
    + destruct H6 as [[hI [hC hS]] | H6].
      * rewrite H4 in hS.
        specialize (correctness_state a c c' g g' alp H H0 hS).
        destruct correctness_state as [alp' correctness_state].
        eexists. destruct a.
        apply ps_ite_a.
        apply pe_seq. apply pe_grd. simpl.
        unfold current in hC.
        destruct H as [_ [H _]].
        rewrite <- (H n). rewrite hI. 
        apply PeanoNat.Nat.eqb_refl.
        apply ps_grd_true. cbn. 
        destruct H as [_ [H _]].
        rewrite <- (H n). rewrite hI. 
        apply PeanoNat.Nat.eqb_refl.
        simpl in correctness_state. 
        rewrite H4. simpl. apply correctness_state.
      * destruct H6 as [e [hCurS [hNotSid H6]]]. 
        specialize (IHsts H6).
        destruct IHsts as [alp' IHsts].
        eexists. destruct a.
        apply ps_ite_b.
        apply be_seq. apply be_grd. simpl. 
        destruct H as [_ [H _]].
        rewrite <- (H n). rewrite hCurS. 
        now apply PeanoNat.Nat.eqb_neq.
        eapply ps_seq. apply ps_els.
        apply IHsts.
  Admitted.

(*
  Le cycle d'exécution se traduit par une boucle
  qui prend le premier événement de la queue et
  qui exécute l'automate avec cet événement.
*)

Definition translate_rtcs offset a : promela :=
  PDo
  (PSeq (PDequeue 0) (translate_automata offset a))
  (PSeq PElse PSkp).

Theorem correctness_rtcs :
  forall a c c' g g' alp,
  context_trans c g ->
  context_trans c' g' ->
  YakinduRtcsSem c a c' ->
  exists alp',
  PromelaSemantics 
  (Pv g alp) 
  (translate_rtcs (1 + length (cur c)) a) 
  (Pv g' alp').
Proof.
  intros.
  revert alp.
  induction H1.
  - intros alp.
    unfold translate_rtcs.
    exists alp.
    eapply ps_do_b.
    apply be_seq. apply be_deq. simpl.
    destruct H as [H _].
    specialize (que_empty_none (que (ygam c)) H2) as hNo.
    rewrite hNo in H. now rewrite <- H.
    eapply ps_seq. apply ps_els. apply ps_skp.
    intros nFix. exfalso. now apply nFix.
  - intros alp.
    unfold translate_rtcs.
    eexists.
    eapply ps_do_a.
    + apply pe_seq. apply pe_deq. apply (que (ygam c)).
      cbn. destruct H1 as [qLn _].
      admit.
    + pose (gam' := Ga (NatMap.add 0 e (sig g)) (Queue.dequeue (que g))).
      apply ps_seq with (org' := Pv gam' alp). 
      * destruct c. destruct ygam. cbn in *. 
        unfold gam'. destruct g. simpl. apply ps_deq.
        destruct H as [H _]. cbn in *.
        destruct H1 as [_ H1].  
        rewrite H1 in H. admit.
      (* * specialize (correctness_automata d (Yc gam' (cur c)) c' alp). *)
      (* intros. *)
  Admitted.

End Translation.