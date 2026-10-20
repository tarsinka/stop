Require Import Promela.
Require Import Yakindu.
Require Import Arith.
Require Import Boole.
Require Import Queue.
Require Import Types.
From Stdlib Require Import List.
Import ListNotations.

Section Translation.

Definition sig_equiv (yc : YContext) (s : Sigma) : Prop :=
  let yg := ygam yc in
  (forall i, nth_error (cur yc) i = NatMap.find (i + 1) s) /\
  (*
    Transpose l'assignation des variables Yakindu vers celle des variables Promela
  *)
  forall k, NatMap.find k (sig yg) = NatMap.find (k + S (length (cur yc))) s.

(* Definition translate_sig (yc : YContext) : Sigma :=
  let (_, psig) := 
    fold_right 
    (fun s acc => let 'pair i sig := acc in (S i, NatMap.add i s sig)) 
    (pair 1 (NatMap.empty nat)) (cur yc) in
  fold_right
  (fun el sig => 
    let 'pair k v := el in
    NatMap.add (k + S (length (cur yc))) v sig)
  psig (NatMap.elements (sig (ygam yc))).

Lemma correctness_sig :
  forall c, sig_equiv c (translate_sig c).
Proof.
  Admitted. *)

Definition context_trans (yc : YContext) (pg : Gamma) : Prop :=
  let yg := ygam yc in
  (*
    Assure l'égalité des queues
  *)
  match queue_head_opt (que yg) with
  | Some e => que pg = dequeue (que yg) /\ NatMap.find 0 (sig pg) = Some e
  | None => False (* La queue ne peut pas être vide dans un RTCS *)
    (* que yg = que pg /\ NatMap.find 0 (sig pg) = None *)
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
  Ga
  (let psig := NatMap.add 0 (queue_head (que ygam) 0) (NatMap.empty nat) in
  let (_, psig) := 
    fold_right 
    (fun s acc => let 'pair i sig := acc in (S i, NatMap.add i s sig)) 
    (pair 1 psig) (cur yc) in
    fold_right
    (fun el sig => 
      let 'pair k v := el in
      NatMap.add (k + S (length (cur yc))) v sig)
    psig (NatMap.elements (sig ygam)))
  (dequeue (que ygam)).

Theorem correctness_context :
  forall c, context_trans c (translate_context c).
Proof.
  intros c.
  unfold context_trans. 
  unfold translate_context.
  simpl.
  split.
  - destruct queue_head_opt.
    + split.
      now simpl.
      simpl. admit.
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
    now rewrite <- hQ' in hQ.
    now exfalso.
    (* destruct hQ as [hQ _].
    destruct hQ' as [hQ' _].
    now rewrite <- hQ, hQ'. *)
  }
  assert (hSEq : sig = sig0).
  {
    apply fmap_equal_eq.
    intros k.
    destruct k.
    + destruct queue_head_opt.
      * destruct hQ as [_ hQ].
        destruct hQ' as [_ hQ'].
        now rewrite hQ, hQ'.
      * now exfalso. 
        (* destruct hQ as [_ hQ].
        destruct hQ' as [_ hQ'].
        now rewrite hQ, hQ'. *)
    + clear hQ hQ'.
      specialize (hC k). rewrite PeanoNat.Nat.add_1_r in hC.
      rewrite <- hC.
      specialize (hC' k). rewrite PeanoNat.Nat.add_1_r in hC'.
      now rewrite <- hC'.
  }
  now rewrite hQEq, <- hSEq.
  Qed.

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
  induction a. all: simpl.
  - reflexivity.
  - rewrite (hH3 v). reflexivity.
  - rewrite IHa1, IHa2. reflexivity.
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
  all: simpl.
  - reflexivity.
  - now rewrite IHb.
  - now rewrite IHb1, IHb2.
  - rewrite (correctness_arith a0 c pg H).
    rewrite (correctness_arith a c pg H). 
    reflexivity.
  - rewrite (correctness_arith a0 c pg H). simpl.
    rewrite (correctness_arith a c pg  H).
    reflexivity.
  Qed.

Fixpoint translate_reaction offset (r : YakinduReaction) : promela :=
    match r with
    | YAssign v a => PAssign (v + offset) (translate_arith offset a)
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
  destruct c ; destruct c'. simpl in *.
  generalize g g' alp hC hC'.
  clear hC hC' g g' alp.
  induction hRed. all: simpl in *.
  - intros. 
    destruct g0 as [sig que].
    destruct g  as [sig0 que0].
    destruct g' as [sig' que']. 
    simpl in *. eexists.
    assert (sigRel : sig' = NatMap.add (v + S (length cur)) x sig).
    {
      apply fmap_equal_eq.
      unfold NatMap.Equal.
      intros k.
      destruct hC as [hC1 [hC2 hC3]].
      destruct hC' as [hC1' [hC2' hC3']].
      simpl in *.
      assert (hDecomp : forall b, b <= k -> exists j, k = b + j).
      {
        intros b bLeq.
        induction k.
        * specialize (PeanoNat.Nat.le_0_r b) as hS.
          destruct hS as [hS _]. specialize (hS bLeq).
          rewrite hS.
          exists 0. now simpl.
        * destruct (Compare_dec.le_lt_eq_dec b (S k) bLeq) as [hLeq1 | hLeq2].
          specialize (PeanoNat.lt_n_Sm_le b k hLeq1) as hP.
          specialize (IHk hP).
          destruct IHk as [j IHk].
          rewrite IHk.
          rewrite PeanoNat.Nat.add_comm.
          rewrite <- PeanoNat.Nat.add_succ_l.
          rewrite PeanoNat.Nat.add_comm. 
          now exists (S j).
          rewrite hLeq2.
          now exists 0.
      }
      destruct (PeanoNat.Nat.eq_dec k 0) as [hEqZ | hNeqZ].
      + clear hC2 hC2' hC3 hC3'.
        rewrite hEqZ in *.
        destruct queue_head_opt.
        - destruct hC1 as [_ hC1] ; destruct hC1' as [_ hC1'].
          symmetry. rewrite hC1', <- hC1.
          apply NatMapFacts.add_neq_o.
          intro. rewrite PeanoNat.Nat.add_comm in H0.
          discriminate H0.
        - now exfalso.
      + clear hC1 hC1'.
        destruct (PeanoNat.Nat.lt_ge_cases k (length cur + 1)) as [hLt | hNlt].
        - clear hC3 hC3'.
          specialize (hDecomp 1).
          specialize (PeanoNat.Nat.neq_0_le_1 k) as hS.
          destruct hS as [hS _].
          specialize (hS hNeqZ).
          specialize (hDecomp hS).
          destruct hDecomp as [j hDecomp].
          rewrite PeanoNat.Nat.add_comm in hDecomp.
          specialize (hC2 j).
          specialize (hC2' j).
          rewrite hDecomp.
          rewrite curEq in *.
          rewrite NatMapFacts.add_neq_o.
          now rewrite <- hC2, <- hC2'.
          symmetry.
          apply PeanoNat.Nat.lt_neq.
          rewrite <- hDecomp.
          apply PeanoNat.Nat.lt_lt_add_l.
          now rewrite PeanoNat.Nat.add_1_r in hLt.
        - clear hC2 hC2'.
          specialize (hDecomp (S (length cur))).
          rewrite PeanoNat.Nat.add_1_r in hNlt.
          specialize (hDecomp hNlt).
          destruct hDecomp as [j hDecomp].
          rewrite PeanoNat.Nat.add_comm in hDecomp.
          specialize (hC3 j).
          specialize (hC3' j).
          rewrite hDecomp.
          rewrite curEq in *.
          destruct (PeanoNat.Nat.eq_dec j v) as [eqV | neqV].
          * rewrite NatMapFacts.add_eq_o in *.
            now rewrite hC3'.
            now symmetry.
            now rewrite eqV.
          * rewrite NatMapFacts.add_neq_o in *.
            now rewrite <- hC3, <- hC3'.
            now symmetry.
            intro. apply neqV.
            specialize (PeanoNat.Nat.add_cancel_r v j (S (length cur0))) as hS.
            destruct hS as [hS _]. 
            symmetry. now apply hS.
    }
    assert (queRel : que' = que).
    {
      unfold context_trans in hC, hC'.
      destruct hC as [hCq _]. 
      destruct hC' as [hCq' _].
      simpl in *.
      destruct queue_head_opt.
      + destruct hCq as [hCq _]; destruct hCq' as [hCq' _]. 
        now subst.
      + now exfalso.
    }
    rewrite sigRel, queRel.
    eapply ps_ass. simpl.
    pose (g := Ga sig que).
    pose (g0 := Ga sig0 que0).
    specialize (correctness_arith a (Yc g0 cur) g hC) as hX.
    simpl in hX. rewrite <- hX, <- H. 
    now simpl.
  - intros. specialize (IHhRed g0 g'0 alp hC hC').
    intros.
    destruct IHhRed as [alp' IH].
    exists alp'.
    pose (c := Yc g cur).
    apply ps_ite_a.
    + apply pe_seq. apply pe_grd. simpl.
      rewrite <- H. symmetry.
      apply (correctness_boole b c g0 hC).
    + apply ps_grd_true. rewrite <- H. simpl. symmetry.
      apply (correctness_boole b c g0 hC).
      assumption.
  - intros. specialize (IHhRed g0 g'0 alp hC hC').
    intros.
    destruct IHhRed as [alp' IH].
    exists alp'.
    pose (c := Yc g cur).
    apply ps_ite_b.
    + apply be_seq. apply be_grd. rewrite <- H. symmetry.
      apply (correctness_boole b c g0 hC).
    + eapply ps_seq. apply ps_els.
      assumption.
  - intros. exists alp.
    destruct g0 as [sig que]; destruct g' as [sig' que'].
    simpl in *.
    destruct hC as [hC [hC2 hC3]].
    destruct hC' as [hC' [hC2' hC3']].
    assert (hS : sig = sig').
    {
      apply fmap_equal_eq.
      unfold NatMap.Equal.
      intros.
      destruct g.
      simpl in *.
      destruct y.
      + clear hC2 hC3 hC2' hC3'.
        specialize (enqueue_some_eq que0 e) as hZ. 
        destruct queue_head_opt.
        specialize (hZ e0 eq_refl).
        rewrite hZ in hC'.
        destruct hC as [_ hC].
        destruct hC' as [_ hC'].
        now rewrite hC, hC'.
        (* Cas impossible dans la sémantique car (que <> None) dans le RTCS *)
        now exfalso.
        (* -- *)
      + clear hC hC'.
        rewrite curEq in *.
        specialize (hC2 y).
        specialize (hC2' y).
        rewrite PeanoNat.Nat.add_1_r in *.
        now rewrite <- hC2, <- hC2'. 
    }
    clear hC2 hC2' hC3 hC3'.
    assert (hQ : que' = enqueue e que).
    {
      destruct g. simpl in *.
      specialize (enque_deque e que0) as hX.
      destruct queue_head_opt as [f|].
      + destruct hC as [hC _].
        specialize (enqueue_some e que0) as hZ.
        destruct queue_head_opt.
        destruct hC' as [hC' _].
        now subst.
        exfalso. now apply hZ.
      + now exfalso.
    }
    rewrite <- hS, hQ. simpl in *. apply ps_enq.
  - intros. exists alp.
    assert (hG : g0 = g').
    {
      rewrite <- curEq in hC'.
      pose (c := Yc g cur).
      apply (context_eq c c g0 g' eq_refl hC hC').
    }
    rewrite hG. apply ps_skp.
  - intros. 
    pose (c'  := Yc g' cur0).
    pose (g0' := translate_context c').
    specialize (correctness_context c') as hX.
    specialize (IHhRed1 g0 g0' alp hC hX).
    destruct IHhRed1 as [alp' IH1].
    rewrite curEq in *.
    specialize (IHhRed2 g0' g'0 alp' hX hC').
    destruct IHhRed2 as [alp'' IH2].
    exists alp''.
    eapply ps_seq.
    + apply IH1.
    + apply IH2.
  Qed.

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
      + intros. simpl. 
        destruct H1 as [_ [H1 _]].
        destruct H0 as [_ [H0 _]].
        specialize (H0 i). specialize (H1 i).
        destruct hC as [[hC1 hC2] _].
        specialize (hC2 i). 
        destruct (PeanoNat.Nat.eq_dec i (aut t)) as [hEq | hNeq].
        * rewrite hEq.
          specialize (NatMapFacts.add_eq_o (sig g)) as hZ.
          rewrite hZ. assumption. reflexivity.
        * specialize (NatMapFacts.add_neq_o (sig g)) as hZ.
          rewrite hZ. rewrite (hC2 hNeq).
          now rewrite H0. symmetry.
          intro. apply hNeq. 
          repeat rewrite PeanoNat.Nat.add_1_r in H2. 
          now apply (eq_add_S).
      + intros. simpl. 
        destruct H0 as [_ [_ H0]].
        destruct H1 as [_ [_ H1]].
        destruct hC as [[hC1 _] hC].
        specialize (H0 k). 
        specialize (H1 k).
        rewrite <- H.
        specialize (NatMapFacts.add_neq_o (sig g)) as hZ.
        rewrite hZ. assumption.
        clear hZ.
        rewrite PeanoNat.Nat.add_1_r.
        intro. 
        destruct k. all: simpl.
        * specialize (eq_add_S (aut t) (length (cur c)) H2) as hZ.
          rewrite hZ in hC.
          eapply PeanoNat.Nat.lt_irrefl.
          apply hC.
        * specialize (eq_add_S (aut t) (k + S (length (cur c))) H2) as hZ.
          clear H2. rewrite hZ in hC.
          assert (hZLtK : 0 <= k). apply PeanoNat.Nat.le_0_l.
          specialize (PeanoNat.Nat.le_lt_add_lt) as hX.
          specialize (hX 0 k (S (length (cur c))) (length (cur c)) hZLtK).
          rewrite PeanoNat.Nat.add_comm in hX.
          rewrite PeanoNat.Nat.add_0_r in hX.
          specialize (hX hC).
          now apply (PeanoNat.Nat.nlt_succ_diag_l (length (cur c))).
  }
  assert (hCurEq : cur c0 = cur c'). now cbn.
  specialize (correctness_trans_reaction (stm t) c0 c' g0 g' alp hEq H1 hCurEq hR) as hX.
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
  Qed.

Definition translate_transition_list offset trs : promela :=
  fold_right 
  (fun t pp => PIf (translate_transition offset t) (PSeq PElse pp)) 
  PSkp 
  trs.

Theorem correctness_trans_trs_list :
  forall trs c c' g g' alp,
  length (cur c) = length (cur c') ->
  context_trans c g -> 
  context_trans c' g' ->
  TransitionSem c trs c' -> 
  exists alp',
  PromelaSemantics (Pv g alp) (translate_transition_list (1 + length (cur c)) trs) (Pv g' alp').
Proof.
  intros trs c c' g g' alp hCurEq hC hC' hTSem.
  induction trs.
  all: cbn.
  - exists alp. inversion hTSem.
    specialize (context_eq c c' g g' H hC hC') as hEq.
    rewrite hEq.
    apply ps_skp.
  - inversion hTSem.
    destruct H2.
    + specialize (correctness_trans_trs a c c' g g' alp hCurEq hC hC' H2).
      destruct H2 as [hQ [hQ2 [hG [hR hCC]]]].
      intros hX. destruct hX as [alp' hX].
      eexists.
      apply ps_ite_a.
      * unfold translate_transition.
        apply pe_seq. apply pe_grd. cbn.
        rewrite (correctness_boole (grd a) c g hC) in hG. 
        simpl in hG. rewrite hG. 
        destruct hC as [Hq _].
        rewrite hQ in Hq. destruct Hq as [Hq1 Hq2].
        rewrite Hq2.
        rewrite PeanoNat.Nat.eqb_refl.
        reflexivity. 
      * apply hX.
    + destruct H2.
      specialize (IHtrs H3).
      destruct IHtrs as [alp' IHtrs].
      exists alp'.
      apply ps_ite_b.
      * unfold translate_transition.
        apply be_seq. apply be_grd. cbn.
        rewrite (correctness_boole (grd a) c g hC) in H2.
        simpl in H2. rewrite H2.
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
  length (cur c) = length (cur c') ->
  context_trans c g ->
  context_trans c' g' ->
  YakinduSSem c s c' ->
  exists alp',
  PromelaSemantics (Pv g alp) (translate_state (1 + length (cur c)) s) (Pv g' alp')
with correctness_automata :
  forall a c c' g g' alp,
  length (cur c) = length (cur c') ->
  context_trans c g ->
  context_trans c' g' ->
  YakinduASem c a c' ->
  exists alp',
  PromelaSemantics (Pv g alp) (translate_automata (1 + length (cur c)) a) (Pv g' alp').
Proof.
  - intros s c c' g g' alp hLen hC hC' hSem.
    induction hSem.
    revert hC. 
    revert H. 
    revert hLen. 
    revert c. 
    revert g. 
    revert alp.
    induction dms. all: cbn.
    + intros. inversion H. rewrite H1 in *.
      specialize (correctness_trans_trs_list trs c' c'' g g' alp hLen hC hC' H0).
      intros hZ. destruct hZ as [alp' hZ].
      exists alp'.
      apply hZ.
    + intros. inversion H.
      specialize (context_exists c0) as hOrg.
      destruct hOrg as [g0 Hg0].
      specialize (correctness_automata a c c0 g g0 alp H3 hC Hg0 H4).
      destruct correctness_automata as [alp1' correctness_automata].
      rewrite H3 in hLen.
      specialize (IHdms alp1' g0 c0 hLen H6 Hg0).
      destruct IHdms as [alp0' IHdms].
      exists alp0'. cbn. 
      eapply ps_seq.
      apply correctness_automata.  
      simpl in IHdms. rewrite H3. apply IHdms.
  - intros a c c' g g' alp hLen hC hC' hSem.
    destruct a as [n sts]. 
    induction sts.
    all: simpl ; inversion hSem.
    + eexists.
      specialize (context_eq c c' g g' H0 hC hC') as hEq.
      rewrite hEq. apply ps_skp.
    + destruct H3 as [[hI [hCC hS]] | H3].
      * rewrite H1 in hS.
        specialize (correctness_state a c c' g g' alp hLen hC hC' hS).
        destruct correctness_state as [alp' correctness_state].
        eexists. destruct a.
        apply ps_ite_a.
        apply pe_seq. apply pe_grd. simpl.
        unfold current in hCC.
        destruct hC as [_ [hC _]].
        rewrite <- (hC n). rewrite hI.
        apply PeanoNat.Nat.eqb_refl.
        apply ps_grd_true. cbn.
        destruct hC as [_ [hC _]].
        rewrite <- (hC n). rewrite hI. 
        apply PeanoNat.Nat.eqb_refl.
        simpl in correctness_state. 
        rewrite H1. simpl. apply correctness_state.
      * destruct H3 as [e [hCurS [hNotSid H3]]]. 
        specialize (IHsts H3).
        destruct IHsts as [alp' IHsts].
        eexists. destruct a.
        apply ps_ite_b.
        apply be_seq. apply be_grd. simpl. 
        destruct hC as [_ [hC _]].
        rewrite <- (hC n). rewrite hCurS. 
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
  length (cur c) = length (cur c') ->
  que (ygam c) = que g ->
  sig_equiv c (sig g) ->
  YakinduRtcsSem c a c' ->
  exists alp',
  PromelaSemantics 
  (Pv g alp) 
  (translate_rtcs (1 + length (cur c)) a) 
  (Pv g' alp').
Proof.
  intros a c c' g g' alp hLen hQEq hSig hSem.
  revert hQEq hLen hSig.
  revert g g' alp.
  induction hSem as [| c e d c' c'' hHd hLen' hASem gamc' c0' hLen0].
  - intros g g' alp hQEq hLen _.
    unfold translate_rtcs.
    exists alp.
    eapply ps_do_b.
    apply be_seq. apply be_deq. simpl.
    now rewrite <- hQEq.
    eapply ps_seq.
    apply ps_els.
    apply ps_skp.
    intro hN. exfalso. 
    apply hN. reflexivity.
  - intros g g' alp hQEq hLen hSig.
    unfold translate_rtcs.
    (* Pour le premier cas *)
    pose (gam' := Ga (NatMap.add 0 e (sig g)) (Queue.dequeue (que g))).
    assert (hC : context_trans c gam').
    {
      split. destruct hHd as [_ hHd].
      rewrite hHd. simpl. split.
      now rewrite hQEq.
      apply find_add.
      split.
      intros. simpl.
      destruct hSig as [hSig _].
      specialize (hSig i).
      rewrite NatMapFacts.add_neq_o. assumption.
      intro. rewrite PeanoNat.Nat.add_comm in H. cbn in H. discriminate H.
      destruct hSig as [_ hSig].
      intros.
      specialize (hSig k).
      simpl.
      rewrite NatMapFacts.add_neq_o. assumption.
      intro. rewrite PeanoNat.Nat.add_comm in H. simpl in H. discriminate H.
    }
    pose (g0 := translate_context c').
    assert (hC' : context_trans c' g0). apply correctness_context.
    specialize (correctness_automata d c c' gam' g0 alp hLen' hC hC' hASem) as hA.
    destruct hA as [alp' hA].
    (* Pour le second cas *)
    (* pose (sig0' := translate_sig c0').
    assert (hX : sig_equiv c0' sig0'). apply correctness_sig. *)
    (* pose (g0' := Ga sig0' (que (ygam c0'))). *)
    specialize (IHhSem g0 g' alp').
    simpl in IHhSem.
    assert (hZ : dequeue (que gamc') = que g0).
    {
      unfold g0. unfold translate_context. simpl.
      reflexivity.
    }
    assert (hS : sig_equiv c0' (sig g0)).
    {
      unfold c0'.
      unfold sig_equiv. split.
      intros.
      destruct hC' as [_ [hC' _]].
      specialize (hC' i). assumption.
      intros.
      destruct hC' as [_ [_ hC']].
      specialize (hC' k). assumption.
    }
    rewrite hLen' in hLen.
    specialize (IHhSem hZ hLen hS).
    destruct IHhSem as [alp2' IHhSem].
    (* -- *)
    eexists.
    eapply ps_do_a.
    + apply pe_seq.
      apply pe_deq. 
      apply (que (ygam c)). simpl.
      destruct hHd as [qLn _].
      now rewrite <- hQEq.
    + apply ps_seq with (org' := Pv gam' alp). 
      * destruct c. destruct ygam. cbn in *.
        unfold gam'. destruct g. simpl. apply ps_deq.
        cbn in *. 
        now rewrite <- hQEq.
      * apply hA.
    + unfold translate_rtcs in IHhSem.
      rewrite hLen'. cbn.
      apply IHhSem.
  Qed.

End Translation.