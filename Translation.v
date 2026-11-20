Require Import Promela.
Require Import Yakindu.
Require Import Arith.
Require Import Boole.
Require Import Queue.
Require Import Types.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.

Section Translation.

(*
  Equivalence des contextes
*)

Definition context_queue_equiv (yc : YContext) (pg : Gamma) : Prop :=
  let yg := ygam yc in
  match queue_head_opt (que yg) with
  | Some e => que pg = dequeue (que yg) /\ 
              NatMap.find 0 (sig pg) = Some e
  | None => queue_len (que yg) = 0
  end.

Definition context_cur_equiv (yc : YContext) (psig : Sigma) : Prop :=
  forall i, i < length (cur yc) -> nth_error (cur yc) i = NatMap.find (S i) psig.

Definition context_sig_equiv (yc : YContext) (psig : Sigma) : Prop :=
  let yg := ygam yc in
  forall k, 
  NatMap.find k (sig yg) = NatMap.find (S (length (cur yc)) + k) psig.

Definition context_equiv (yc : YContext) (pg : Gamma) : Prop :=
  context_queue_equiv yc pg /\
  context_cur_equiv yc (sig pg) /\
  context_sig_equiv yc (sig pg).

(*
  Construit un contexte Promela à partir d'un contexte Yakindu.
*)

Definition translate_context_queue (yc : YContext) : Gamma :=
  let yg := ygam yc in
  Ga (match queue_head_opt (que yg) with
  | None => NatMap.empty nat
  | Some e => NatMap.add 0 e (NatMap.empty nat)
  end) (dequeue (que yg)).

Fixpoint translate_shift_list base cl : Sigma :=
  match cl with
  | [] => NatMap.empty nat
  | s :: cl =>
    NatMap.add base s (translate_shift_list (S base) cl)
  end.

Definition translate_context_cur (yc : YContext) : Sigma :=
  translate_shift_list 1 (cur yc).

Fixpoint translate_shift_map base el : Sigma :=
  match el with
  | [] => NatMap.empty nat
  | (k, v) :: el =>
    NatMap.add (base + k) v (translate_shift_map base el)  
  end.

Definition translate_context_sig (yc : YContext) : Sigma :=
  translate_shift_map (S (length (cur yc))) (NatMap.elements (sig (ygam yc))).

Definition translate_context (yc : YContext) : Gamma :=
  let g := translate_context_queue yc in
  let sc := translate_context_cur yc in
  let ss := translate_context_sig yc in
  let su := NatMapProps.update ss (NatMapProps.update sc (sig g)) in 
  Ga su (que g).

(*
  Correction de la construction depuis la queue
*)

Lemma context_queue_correctness :
  forall c, context_queue_equiv c (translate_context_queue c).
Proof.
  intros.
  unfold context_queue_equiv, translate_context_queue.
  specialize (que_empty_none (que (ygam c))) as hN.
  destruct queue_head_opt.
  - split ; simpl.
    + reflexivity.
    + rewrite NatMapFacts.add_eq_o ; reflexivity.
  - now apply hN.
  Qed.

(*
  Correction de la construction depuis l'état de l'automate
*)

Lemma translate_shift_corr :
  forall l base n,
  nth_error l n = NatMap.find (base + n) (translate_shift_list base l).
Proof.
  intros l.
  induction l.
  - intros. simpl.
    rewrite nth_error_nil.
    now rewrite NatMapFacts.empty_o.
  - intros.
    destruct n ; simpl.
    + rewrite NatMapFacts.add_eq_o ; [reflexivity | lia].
    + rewrite NatMapFacts.add_neq_o ; [| lia].
      replace (base + S n) with (S base + n).
      apply IHl.
      lia.
  Qed. 

Lemma context_cur_correctness :
  forall c, context_cur_equiv c (translate_context_cur c).
Proof.
  intros c i _.
  unfold context_cur_equiv, translate_context_cur.
  apply translate_shift_corr with (l := cur c) (base := 1).
  Qed.

(*
  Correction de la construction depuis l'assignation de l'automate
*)

Lemma translate_shift_map_corr :
  forall m base n,
  NatMap.find n m = NatMap.find (base + n) (translate_shift_map base (NatMap.elements m)).
Proof.
  intros.
  rewrite NatMapFacts.elements_o.
  revert base n.
  induction (NatMap.elements m) ; intros.
  - simpl.
    now rewrite NatMapFacts.empty_o.
  - destruct a as [key val]. 
    destruct n ; simpl.
    + destruct key ; simpl.
      -- rewrite NatMapFacts.add_eq_o ; reflexivity.
      -- rewrite NatMapFacts.add_neq_o ; [apply IHl | lia].
    + cbv [NatMapFacts.eqb]. 
      destruct (NatMapFacts.eq_dec (S n) key) as [hK | hnK].
      rewrite <- hK. 
      rewrite NatMapFacts.add_eq_o ; reflexivity.
      rewrite NatMapFacts.add_neq_o ; [apply IHl | lia].
  Qed.

Lemma context_sig_correctness :
  forall c, context_sig_equiv c (translate_context_sig c).
Proof.
  unfold context_sig_equiv, translate_context_sig.
  intros.
  apply translate_shift_map_corr with 
  (m := sig (ygam c)) 
  (base := S (length (cur c)))
  (n := k).
  Qed.

(*
  Le lemme [out_of_range_shift_list] énonce 
  que, pour toute liste l, une clef supérieure 
  à [base] + length [l] ne peut pas exister dans
  l'assignation construite par [translate_shift_list].
*)

Lemma out_of_range_shift_list :
  forall l base k,
  NatMap.In (base + length l + k) (translate_shift_list base l) -> False.
Proof.
  intros l.
  induction l ; simpl.
  - intros. now apply (NatMapFacts.empty_in_iff nat (base + 0 + k)).
  - intros. 
    specialize (IHl (S base) k).
    apply NatMapFacts.add_in_iff in H.
    destruct H ; [lia|].
    apply IHl.
    replace (base + S (length l) + k) with (S base + length l + k) in H.
    assumption. lia.
  Qed.

(*
  Le lemme [out_of_range_cur] est le cas particulier
  de [out_of_range_shift_list] où [l] est cur [c] et
  base est 1.
*)

Lemma out_of_range_cur :
  forall c k,
  NatMap.In (S (length (cur c)) + k) (translate_context_cur c) -> False.
Proof.
  intros c k.
  apply (out_of_range_shift_list (cur c) 1 k).
  Qed.

Lemma nnone_in_range :
  forall l base k,
  k < length l -> 
  NatMap.find (base + k) (translate_shift_list base l) = None -> 
  False.
Proof.
  intros l.
  induction l ; simpl.
  - intros base k H.
    exfalso. now apply (PeanoNat.Nat.nlt_0_r k).
  - destruct k ; simpl.
    + intros H.
      rewrite NatMapFacts.add_eq_o ; [|lia]. 
      intro. discriminate H0.
    + intros H.
      apply PeanoNat.lt_S_n in H.
      specialize (IHl (S base) k H).
      replace (base + S k) with (S base + k) ; [|lia].
      rewrite NatMapFacts.add_neq_o ; [assumption|lia].
  Qed.

(*
  Correction de la construction du contexte Promela depuis 
  le contexte Yakindu
*)

Lemma correctness_context :
  forall c, context_equiv c (translate_context c).
Proof.
  intros.
  unfold context_equiv.
  split.
  - unfold translate_context, translate_context_queue, context_queue_equiv.
    simpl.
    specialize (que_empty_none (que (ygam c))) as hN.
    destruct queue_head_opt.
    split ; [reflexivity |].
    + apply NatMapFacts.find_mapsto_iff.
      do 2 (apply NatMapProps.update_mapsto_iff ; left).
      now apply NatMap.add_1.
    + now apply hN.
  - split.
    + unfold context_cur_equiv, translate_context.
      simpl. intros i Hlt. 
      rewrite context_cur_correctness.
      remember (NatMap.find (S i) (translate_context_cur c)) as o.
      destruct o as [v|].
      -- symmetry. apply NatMapFacts.find_mapsto_iff.
         apply NatMapProps.update_mapsto_iff. left.
         apply NatMapProps.update_mapsto_iff. right.
         split.
         apply NatMapFacts.find_mapsto_iff.
         now symmetry.
         intros Hne.
         destruct queue_head_opt.
         apply NatMapFacts.add_in_iff in Hne as [Hne | Hne].
         lia.
         now apply (NatMapFacts.empty_in_iff nat (S i)).
         now apply (NatMapFacts.empty_in_iff nat (S i)).
      -- exfalso.
         now apply (nnone_in_range (cur c) 1 i).
      -- assumption.
    + unfold context_sig_equiv, translate_context.
      intros k. simpl.
      rewrite context_sig_correctness.
      remember (NatMap.find (S (length (cur c)) + k) (translate_context_sig c)) as Ho.
      destruct Ho as [v|].
      -- symmetry. apply NatMapFacts.find_mapsto_iff.
         apply NatMapProps.update_mapsto_iff. right.
         split.
         apply NatMapFacts.find_mapsto_iff.
         now symmetry.
         intros Hn.
         apply NatMapProps.update_in_iff in Hn as [Hn1|Hn2].
         now apply (out_of_range_cur c k). 
         destruct queue_head_opt.
         apply NatMapFacts.add_in_iff in Hn2 as [Hn2|Hn2'].
         lia.
         now apply (NatMapFacts.empty_in_iff nat (S (length (cur c) + k))).
         now apply (NatMapFacts.empty_in_iff nat (S (length (cur c) + k))).
      -- symmetry.
         symmetry in HeqHo.
         apply NatMapFacts.not_find_in_iff.
         intros Hn.
         apply NatMapProps.update_in_iff in Hn as [Hn1|Hn2].
         * apply NatMapFacts.not_find_in_iff in HeqHo.
           now apply HeqHo.
         * destruct queue_head_opt.
           apply NatMapProps.update_in_iff in Hn2 as [Hn2|Hn2'].
           now apply (out_of_range_cur c k).
           apply NatMapFacts.add_in_iff in Hn2' as [H|J] ; [lia | now apply (NatMapFacts.empty_in_iff nat (S (length (cur c) + k)))].
           apply NatMapProps.update_in_iff in Hn2 as [Hn2|Hn2'].
           now apply (out_of_range_cur c k).
           now apply (NatMapFacts.empty_in_iff nat (S (length (cur c) + k))).
  Qed.

Corollary context_exists :
  forall c, exists g, context_equiv c g.
Proof.
  intros c. exists (translate_context c). apply correctness_context.
  Qed.

Lemma context_eq_sig :
  forall c c' g g',
  c = c' ->
  queue_len (que (ygam c)) > 0 ->
  context_equiv c g ->
  context_equiv c' g' ->
  sig g = sig g'.
Proof.
  intros c c' g g' cEq qLt [hQ [hC hS]] [hQ' [hC' hS']].
  rewrite cEq in *.
  apply fmap_equal_eq.
  intros k.
  destruct (PeanoNat.Nat.eq_dec k 0) as [eqZ|neqZ].
  (*
    Cas où k = 0.
  *)
  + unfold context_queue_equiv in *. 
    destruct queue_head_opt.
    * destruct hQ as [_ hQ].
      destruct hQ' as [_ hQ'].
      simpl in *. 
      rewrite eqZ.
      now rewrite hQ, hQ'.
    * exfalso.
      rewrite hQ in qLt. lia.
  + clear hQ hQ'.
    destruct (PeanoNat.Nat.lt_ge_cases k (S (length (cur c')))) as [kLt|kGe].
    * (*
        Cas où k < length (cur c') + 1.
      *)
      destruct k ; [congruence|].
      clear neqZ.
      apply PeanoNat.lt_S_n in kLt.
      specialize (hC k kLt).
      specialize (hC' k kLt).
      now rewrite <- hC, <- hC'.
    * (*
        Cas restant.
      *)
      clear neqZ.
      assert (hEx : exists k', k = S (length (cur c')) + k').
      {
        induction kGe.
        - exists 0. lia.
        - destruct IHkGe.
          exists (S x). simpl. lia.
      }
      destruct hEx as [k' hEx].
      specialize (hS k').
      specialize (hS' k').
      now rewrite hEx, <- hS, <- hS'.
  Qed.

Lemma context_eq :
  forall c c' g g',
  c = c' ->
  queue_len (que (ygam c)) > 0 ->
  context_equiv c g ->
  context_equiv c' g' ->
  g = g'.
Proof.
  intros c c' g g' cEq qLt cEquiv cEquiv'.
  specialize (context_eq_sig c c' g g' cEq qLt cEquiv cEquiv') as hSEq.
  destruct cEquiv as [hQ [hC hS]].
  destruct cEquiv' as [hQ' [hC' hS']].
  destruct g. destruct g'.
  rewrite cEq in *.
  simpl in *.
  assert (hQEq : que = que0).
  {
    unfold context_queue_equiv in *.
    destruct queue_head_opt.
    destruct hQ as [hQ _].
    destruct hQ' as [hQ' _].
    now rewrite <- hQ' in hQ.
    exfalso. rewrite hQ in qLt. lia.
  }
  now rewrite hQEq, <- hSEq.
  Qed.

Fixpoint translate_arith offset (a : arith) : arith :=
  match a with
  | Cst _ => a
  | Var v => Var (offset + v)
  | Sum a1 a2 => Sum (translate_arith offset a1) (translate_arith offset a2)
  end.

Lemma correctness_arith : 
  forall a c pg,
  context_equiv c pg ->
  arith_interp a (sig (ygam c)) = arith_interp (translate_arith (S (length (cur c))) a) (sig pg).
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
  context_equiv c pg ->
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
    | YAssign v a => PAssign (offset + v) (translate_arith offset a)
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
    queue_len (que (ygam c)) > 0 ->
    queue_len (que (ygam c')) > 0 ->
    context_equiv c g ->
    context_equiv c' g' ->
    cur c = cur c' ->
    YakinduReactionSem (ygam c) r (ygam c') ->
    exists alp',
    PromelaSemantics (Pv g alp) (translate_reaction (S (length (cur c))) r) (Pv g' alp').
Proof.
  intros r c c' g g' alp qLt qLt' hC hC' curEq hRed.
  destruct c ; destruct c'. simpl in *.
  generalize g g' alp hC hC'.
  clear hC hC' g g' alp.
  induction hRed. all: simpl in *.
  - intros. 
    destruct g0 as [sig que].
    destruct g  as [sig0 que0].
    destruct g' as [sig' que']. 
    simpl in *. eexists.
    assert (sigRel : sig' = NatMap.add (S (length cur) + v) x sig).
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
        unfold context_queue_equiv in *.
        destruct queue_head_opt ; simpl in *.
        - destruct hC1 as [_ hC1] ; destruct hC1' as [_ hC1'].
          symmetry. rewrite hC1', <- hC1.
          apply NatMapFacts.add_neq_o.
          intro. rewrite PeanoNat.Nat.add_comm in H0.
          discriminate H0.
        - exfalso. rewrite hC1 in qLt. lia.
      + clear hC1 hC1'.
        destruct (PeanoNat.Nat.lt_ge_cases k (S (length cur))) as [hLt | hNlt].
        - clear hC3 hC3'.
          specialize (hDecomp 1).
          specialize (PeanoNat.Nat.neq_0_le_1 k) as hS.
          destruct hS as [hS _].
          specialize (hS hNeqZ).
          specialize (hDecomp hS).
          destruct hDecomp as [j hDecomp].
          (* rewrite PeanoNat.Nat.add_comm in hDecomp. *)
          unfold context_cur_equiv in hC2, hC2'.
          simpl in *.
          rewrite hDecomp in hLt.
          apply PeanoNat.lt_S_n in hLt.
          rewrite hDecomp.
          rewrite curEq in *.
          specialize (hC2 j hLt).
          specialize (hC2' j hLt).          
          rewrite NatMapFacts.add_neq_o.
          simpl in *.
          now rewrite <- hC2, <- hC2'.
          symmetry.
          apply PeanoNat.Nat.lt_neq.
          rewrite <- hDecomp.
          rewrite <- PeanoNat.Nat.add_succ_l. lia.
        - clear hC2 hC2'.
          specialize (hDecomp (S (length cur))).
          specialize (hDecomp hNlt).
          destruct hDecomp as [j hDecomp].
          specialize (hC3 j).
          specialize (hC3' j).
          rewrite hDecomp.
          rewrite curEq in *.
          destruct (PeanoNat.Nat.eq_dec j v) as [eqV | neqV].
          * subst. 
            rewrite NatMapFacts.add_eq_o in *.
            simpl in *.
            rewrite <- hC3'. 
            rewrite NatMapFacts.add_eq_o ; reflexivity. 
            now symmetry.
            (* now rewrite eqV. *)
          * rewrite NatMapFacts.add_neq_o in *.
            simpl in *.
            rewrite <- hC3, <- hC3'.
            rewrite NatMapFacts.add_neq_o ; [reflexivity | now symmetry].
            (* now symmetry. *)
            intro. apply neqV.
            specialize (PeanoNat.Nat.add_cancel_l v j (S (length cur0))) as hS.
            destruct hS as [hS _]. 
            symmetry. now apply hS.
    }
    assert (queRel : que' = que).
    {
      unfold context_equiv in hC, hC'.
      destruct hC as [hCq _]. 
      destruct hC' as [hCq' _].
      unfold context_queue_equiv in *.
      simpl in *.
      destruct queue_head_opt.
      + destruct hCq as [hCq _]; destruct hCq' as [hCq' _]. 
        now subst.
      + exfalso. rewrite hCq in qLt. lia.
    }
    rewrite sigRel, queRel.
    eapply ps_ass. simpl.
    pose (g := Ga sig que).
    pose (g0 := Ga sig0 que0).
    specialize (correctness_arith a (Yc g0 cur) g hC) as hX.
    simpl in hX. rewrite <- hX, <- H. 
    now simpl.
  - intros. specialize (IHhRed qLt qLt' g0 g'0 alp hC hC').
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
  - intros. specialize (IHhRed qLt qLt' g0 g'0 alp hC hC').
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
    (*
    TODO : Factoriser cette assertion (déjà présente plus haut).    
    *)
    assert (hS : sig = sig').
    {
      apply fmap_equal_eq.
      unfold NatMap.Equal.
      intros k. destruct g. simpl in *.
      destruct (PeanoNat.Nat.eq_dec k 0) as [eqZ|neqZ].
      + clear hC2 hC3 hC2' hC3'.
        rewrite eqZ.
        specialize (enqueue_some_eq que0 e) as hZ. 
        unfold context_queue_equiv in *.
        simpl in *.
        destruct queue_head_opt.
        specialize (hZ e0 eq_refl).
        rewrite hZ in hC'.
        destruct hC as [_ hC].
        destruct hC' as [_ hC'].
        now rewrite hC, hC'.
        (* Cas impossible dans la sémantique car (que <> None) dans le RTCS *)
        exfalso. rewrite hC in qLt. lia.
        (* -- *)
      + clear hC hC'.
        destruct (PeanoNat.Nat.lt_ge_cases k (S (length cur))) as [kLt|kGe].
        * rewrite <- curEq in *.
          destruct k ; [congruence|].
          apply PeanoNat.lt_S_n in kLt.
          specialize (hC2 k kLt).
          specialize (hC2' k kLt).
          now rewrite <- hC2, <- hC2'.
        * clear neqZ.
          assert (hEx : exists k', k = S (length cur) + k').
          {
            induction kGe.
            - exists 0. lia.
            - destruct IHkGe.
              exists (S x). simpl. lia.
          }
          destruct hEx as [k' hEx].
          specialize (hC3 k').
          specialize (hC3' k').
          rewrite curEq in *.
          simpl in *.
          now rewrite hEx, <- hC3, <- hC3'.
    }
    clear hC2 hC2' hC3 hC3'.
    assert (hQ : que' = enqueue e que).
    {
      destruct g. simpl in *.
      specialize (enque_deque e que0) as hX.
      unfold context_queue_equiv in *.
      simpl in *.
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
      apply (context_eq c c g0 g' eq_refl qLt hC hC').
    }
    rewrite hG. apply ps_skp.
  - intros. 
    pose (c'  := Yc g' cur0).
    pose (g0' := translate_context c').
    specialize (correctness_context c') as hX.
    assert (qLt'' : queue_len (que g') > 0).
    {
      clear IHhRed1 IHhRed2 hRed2 hC hC' c' g0' hX.
      induction hRed1 ; simpl.
      - assumption.
      - apply (IHhRed1 qLt).
      - apply (IHhRed1 qLt).
      - destruct (que g).
        simpl. lia.
      - assumption.
      - apply (IHhRed1_2 (IHhRed1_1 qLt)). 
    }
    specialize (IHhRed1 qLt qLt'' g0 g0' alp hC hX).
    destruct IHhRed1 as [alp' IH1].
    rewrite curEq in *.
    specialize (IHhRed2 qLt'' qLt' g0' g'0 alp' hX hC').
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
  queue_len (que (ygam c)) > 0 ->
  queue_len (que (ygam c')) > 0 ->
  context_equiv c g ->
  context_equiv c' g' ->
  TransitionSemantics c t c' -> 
  exists alp',
  PromelaSemantics 
  (Pv g alp) 
  (translate_transition (1 + length (cur c)) t) 
  (Pv g' alp').
Proof.
  intros t c c' g g' alp hLen qLt qLt' cEq cEq' hTs.
  unfold translate_transition.
  destruct hTs as [hQ [hQ2 [hG [hR hC]]]].
  pose (c0 := Yc (ygam c) (cur c')).
  pose (g0 := Ga (NatMap.add (aut t + 1) (dst t) (sig g)) (que g)).
  assert (hEq : context_equiv c0 g0).
  {
    split.
    - unfold c0, context_queue_equiv. simpl.
      destruct cEq as [hQue _].
      unfold context_queue_equiv in *. 
      rewrite hQ in *.
      destruct hQue as [hQue hQue'].
      split. 
      + assumption.
      + rewrite <- hQue'.
        apply NatMapFacts.add_neq_o.
        destruct (aut t). all: intro ; lia.
    - split.
      + simpl. 
        destruct cEq as [_ [hCur _]].
        destruct cEq' as [_ [hCur' _]].
        unfold context_cur_equiv in *.
        intros i hLt. cbn in hLt.
        specialize (hCur' i hLt).
        rewrite <- hLen in hLt.
        specialize (hCur i hLt).
        destruct hC as [[hC1 hC2] _].
        specialize (hC2 i). 
        destruct (PeanoNat.Nat.eq_dec i (aut t)) as [hEq | hNeq].
        * rewrite hEq.
          specialize (NatMapFacts.add_eq_o (sig g)) as hZ.
          rewrite hZ. assumption. lia.
        * specialize (NatMapFacts.add_neq_o (sig g)) as hZ.
          rewrite hZ. simpl. rewrite (hC2 hNeq).
          assumption. lia.
      + unfold context_sig_equiv in *.
        intros. simpl. 
        destruct cEq as [_ [_ hSig]].
        destruct cEq' as [_ [_ hSig']].
        destruct hC as [[hC1 _] hC].
        specialize (hSig k). 
        specialize (hSig' k).
        rewrite <- hLen.
        specialize (NatMapFacts.add_neq_o (sig g)) as hZ.
        rewrite hZ. assumption.
        clear hZ. lia.
  }
  assert (hCurEq : cur c0 = cur c'). now cbn.
  specialize (correctness_trans_reaction (stm t) c0 c' g0 g' alp qLt qLt' hEq cEq' hCurEq hR) as hX.
  destruct hX as [alp' hX].
  eexists.
  apply ps_grd_true.
  - destruct t. cbn in *.
    rewrite (correctness_boole grd c g cEq) in hG. 
    simpl in hG. 
    rewrite hG.
    unfold context_equiv, context_queue_equiv in cEq. 
    rewrite hQ in cEq. 
    destruct cEq as [[_ hCur] _].
    rewrite hCur. 
    rewrite PeanoNat.Nat.eqb_refl.
    reflexivity.
  - eapply ps_seq.
    + apply ps_ass with (x := dst t). 
      reflexivity.
    + destruct hC as [hC1 hC2].
      cbn.
      unfold g0 in hX. simpl in hX.
      rewrite hLen. eapply hX.
  Qed.

Definition translate_transition_list offset trs : promela :=
  fold_right 
  (fun t pp => PIf (translate_transition offset t) (PSeq PElse pp)) 
  PSkp 
  trs.

Theorem correctness_trans_trs_list :
  forall trs c c' g g' alp,
  length (cur c) = length (cur c') ->
  queue_len (que (ygam c)) > 0 ->
  queue_len (que (ygam c')) > 0 ->
  context_equiv c g -> 
  context_equiv c' g' ->
  TransitionSem c trs c' -> 
  exists alp',
  PromelaSemantics (Pv g alp) (translate_transition_list (1 + length (cur c)) trs) (Pv g' alp').
Proof.
  intros trs c c' g g' alp hCurEq qLt qLt' hC hC' hTSem.
  induction trs.
  all: cbn.
  - exists alp. inversion hTSem.
    specialize (context_eq c c' g g' H qLt hC hC') as hEq.
    rewrite hEq.
    apply ps_skp.
  - inversion hTSem.
    (* destruct H2. *)
    remember (boole_interp (grd a) (sig (ygam c))) as hGuard.
    destruct hGuard ; subst.
    + clear H3.
      specialize (H1 eq_refl).
      specialize (correctness_trans_trs a c c' g g' alp hCurEq qLt qLt' hC hC' H1).
      destruct H1 as [hQ [hQ2 [hG [hR hCC]]]].
      intros hX. destruct hX as [alp' hX].
      eexists.
      apply ps_ite_a.
      * unfold translate_transition.
        apply pe_seq. apply pe_grd. cbn.
        rewrite (correctness_boole (grd a) c g hC) in hG. 
        simpl in hG. rewrite hG. 
        destruct hC as [Hq _].
        unfold context_queue_equiv in *.
        rewrite hQ in Hq. destruct Hq as [Hq1 Hq2].
        rewrite Hq2.
        rewrite PeanoNat.Nat.eqb_refl.
        reflexivity. 
      * apply hX.
    + clear H1. 
      specialize (H3 eq_refl).
      (* destruct H3. *)
      specialize (IHtrs H3).
      destruct IHtrs as [alp' IHtrs].
      exists alp'.
      apply ps_ite_b.
      * unfold translate_transition.
        apply be_seq. apply be_grd. cbn.
        rewrite (correctness_boole (grd a) c g hC) in HeqhGuard.
        simpl in HeqhGuard. rewrite <- HeqhGuard.
        rewrite Bool.andb_comm. now cbn.
      * unfold translate_transition_list in IHtrs.
        eapply ps_seq. apply ps_els.
        assumption.
  Qed.

Fixpoint translate_automata offset (a : YakinduAutomata) {struct a} : promela :=
  let 'Automata n sts := a in
  let fix translate_states_rec sts :=
    match sts with
    | [] => PSkp
    | s :: sts =>
        let 'State sid _ _ := s in
        PIf 
          (PSeq (PGuard (BEq (CurrentStateVar n) (Cst sid))) (translate_state offset s))
          (PSeq PElse (translate_states_rec sts))
    end in translate_states_rec sts
with translate_state offset (s : YakinduState) {struct s} : promela :=
  let 'State _ ats trs := s in
  (*
    Traduction de l'ensemble des sous-automates de l'état
  *)
  let fix translate_ats_rec ats :=
    match ats with
    | [] => PSkp
    | a :: ats =>
      PSeq (translate_automata offset a) (translate_ats_rec ats)
    end in 
    PSeq (translate_ats_rec ats) (translate_transition_list offset trs).

(**
  Les lemmes suivants énoncent que l'application
  de la sémantique Yakindu ne diminue jamais la taille
  de la queue des événements.
*)

Lemma yak_que_len_react :
  forall g g' s,
  YakinduReactionSem g s g' ->
  queue_len (que g') >= queue_len (que g).
Proof.
  intros.
  induction H ; simpl.
  - lia.
  - assumption.
  - assumption.
  - unfold enqueue.
    destruct g.
    destruct que.
    destruct popl ; destruct pshl ; simpl ; lia.
  - lia.
  - lia.
  Qed.

Lemma yak_que_len_trans :
  forall c c' t,
  TransitionSemantics c t c' ->
  queue_len (que (ygam c')) >= queue_len (que (ygam c)).
Proof.
  intros.
  induction H ; simpl.
  destruct H0 as [_ [_ [hStm _]]].
  apply (yak_que_len_react (ygam c) (ygam c') (stm t) hStm).
  Qed.

Lemma yak_que_len_trs :
  forall c c' trs,
  TransitionSem c trs c' ->
  queue_len (que (ygam c')) >= queue_len (que (ygam c)).
Proof.
  intros.
  induction H ; simpl.
  - subst. lia.
  - destruct boole_interp.
    + clear H0 H1. 
      specialize (H eq_refl).
      apply (yak_que_len_trans c c' t H).
    + clear H H0.
      now specialize (H1 eq_refl).
  Qed.

Lemma test :
  forall (sts : list YakinduState) sid s, nth_error sts sid = Some s.
Proof. Admitted.

Theorem yak_que_len_alist :
  forall c c' ams,
  YakinduAListSem c ams c' ->
  queue_len (que (ygam c')) >= queue_len (que (ygam c))
with yak_que_len_auto :
  forall c c' a,
  YakinduASem c a c' -> 
  queue_len (que (ygam c')) >= queue_len (que (ygam c))
with yak_que_len_state :
  forall c c' s,
  YakinduSSem c s c' ->
  queue_len (que (ygam c')) >= queue_len (que (ygam c)).
Proof.
  - intros.
    induction H.
    + subst. lia.
    + specialize (yak_que_len_auto c c0 a H0).
      lia.
  - intros.
    induction H ; simpl.
    + subst. lia.
    + destruct nth_error.
      destruct (PeanoNat.Nat.eq_dec s0 sid) ; subst.
      * clear H1 H2.
        assert (Hcurs : nth_error sts sid = Some s).
        { apply test. }
        specialize (H0 eq_refl Hcurs).
        apply (yak_que_len_state c c' s H0).
      * clear H0 H1.
        assert (hSome : Some s0 <> Some sid).
        {
          injection. intros. now apply n0.
        }
        now specialize (H2 hSome).
      * clear H0 H1.
        apply H2. intros hF. discriminate hF.
  - intros.
    destruct H ; simpl.
    specialize (yak_que_len_alist c c' dms H).
    specialize (yak_que_len_trs c' c'' trs H0) as hTrs.
    lia.
  Qed.

Lemma nth_error_lt :
  forall {A : Type} l n (v : A),
  nth_error l n = Some v -> n < length l.
Proof.
  intros A l.
  induction l.
  - destruct n ; discriminate.
  - intros n v H. 
    destruct n.
    + apply PeanoNat.Nat.lt_0_succ.
    + simpl in H. simpl.
      apply (PeanoNat.Nat.succ_lt_mono n).
      now apply (IHl n v).
  Qed.

Theorem correctness_state :
  forall s c c' g g' alp,
  length (cur c) = length (cur c') ->
  queue_len (que (ygam c)) > 0 ->
  queue_len (que (ygam c')) > 0 ->
  context_equiv c g ->
  context_equiv c' g' ->
  YakinduSSem c s c' ->
  exists alp',
  PromelaSemantics (Pv g alp) (translate_state (S (length (cur c))) s) (Pv g' alp')
with correctness_automata :
  forall a c c' g g' alp,
  length (cur c) = length (cur c') ->
  queue_len (que (ygam c)) > 0 ->
  queue_len (que (ygam c')) > 0 ->
  context_equiv c g ->
  context_equiv c' g' ->
  YakinduASem c a c' ->
  exists alp',
  PromelaSemantics (Pv g alp) (translate_automata (S (length (cur c))) a) (Pv g' alp').
Proof.
  - intros s c c' g g' alp hLen qLt qLt' hC hC' hSem.
    destruct hSem. cbn.
    revert hC.
    revert alp.
    revert g.
    induction H ; simpl.
    + intros. subst.
      specialize (correctness_trans_trs_list trs c' c'' g g' alp hLen qLt qLt' hC hC' H0) as hTrs.
      destruct hTrs as [alp' hTrs].
      eexists.
      eapply ps_seq.
      -- apply ps_skp.
      -- apply hTrs.
    + intros.
      assert (qLt0 : queue_len (que (ygam c0)) > 0).
      {
        specialize (yak_que_len_auto c c0 a H1) as hA.
        lia.
      }
      pose (g0 := translate_context c0).
      assert (hEq0 : context_equiv c0 g0). apply correctness_context.
      specialize (correctness_automata a c c0 g g0 alp H qLt qLt0 hC hEq0 H1).
      destruct correctness_automata as [alp0 correctness_automata].
      rewrite H in hLen.
      specialize (IHYakinduAListSem hLen qLt0 H0 g0 alp0 hEq0).
      destruct IHYakinduAListSem as [alp' IHYakinduAListSem].
      eexists.
      apply ps_seq_trans.
      eapply ps_seq.
      -- apply correctness_automata.
      -- rewrite H.
         apply IHYakinduAListSem.
  - intros a c c' g g' alp hLen qLt qLt' hC hC' hSem.
    destruct a as [aid sts].
    induction hSem.
    + exists alp.
      rewrite <- (context_eq c c' g g' H qLt hC hC').
      apply ps_skp.
    + specialize (nth_error_Some (cur c) n) as [_ hSome].
      specialize (hSome H). simpl.
      remember (nth_error (cur c) n) as statesList.
      destruct statesList.
      -- destruct (PeanoNat.Nat.eq_dec s0 sid). subst.
         * elim hC. intros _ [hCur _].
           specialize (hCur n H).
           assert (hstsSome : nth_error sts0 sid = Some s).
           {
            apply test.
           }
           specialize (H0 eq_refl hstsSome).
           specialize (correctness_state s c c' g g' alp hLen qLt qLt' hC hC' H0).
           destruct correctness_state as [alp' correctness_state].
           exists alp'.
           apply ps_ite_a. 
           apply pe_seq. apply pe_grd. cbn.
           rewrite <- hCur, <- HeqstatesList.
           apply PeanoNat.Nat.eqb_refl.
           apply ps_grd_true. cbn.
           rewrite <- hCur, <- HeqstatesList. apply PeanoNat.Nat.eqb_refl.
           apply correctness_state.
          * elim hC. intros _ [hCur _].
            specialize (hCur n H).
            clear H0.
            assert (hSo : Some s0 <> Some sid). 
            { injection. intros. now apply n0. }
            specialize (H1 hSo).
            specialize (H2 hSo hLen qLt qLt' hC hC').
            destruct H2 as [alp' H2].
            eexists.
            apply ps_ite_b.
            apply be_seq. apply be_grd. cbn.
            rewrite <- hCur, <- HeqstatesList.
            now apply PeanoNat.Nat.eqb_neq.
            eapply ps_seq.
            apply ps_els.
            apply H2.
      -- exfalso. now apply hSome.
Qed.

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
  queue_len (que (ygam c)) > 0 ->
  context_cur_equiv c (sig g) ->
  context_sig_equiv c (sig g) ->
  YakinduRtcsSem c a c' ->
  exists alp',
  PromelaSemantics 
  (Pv g alp) 
  (translate_rtcs (S (length (cur c))) a) 
  (Pv g' alp').
Proof.
  intros a c c' g g' alp hLen hQEq qLt hCur hSig hSem.
  revert hQEq hLen hCur hSig qLt.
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
  - intros g g' alp hQEq hLen hCur hSig qLt.
    unfold translate_rtcs.
    (* Pour le premier cas *)
    pose (gam' := Ga (NatMap.add 0 e (sig g)) (Queue.dequeue (que g))).
    assert (hC : context_equiv c gam').
    {
      split. destruct hHd as [_ hHd].
      unfold context_queue_equiv.
      rewrite hHd. simpl. split.
      now rewrite hQEq.
      apply find_add.
      split.
      unfold context_cur_equiv.
      intros. simpl.
      specialize (hCur i).
      rewrite NatMapFacts.add_neq_o. apply (hCur H).
      lia. 
      (* intro. rewrite PeanoNat.Nat.add_comm in H. cbn in H. discriminate H. *)
      (* destruct hSig as [_ hSig]. *)
      unfold context_sig_equiv.
      intros.
      specialize (hSig k).
      simpl.
      rewrite NatMapFacts.add_neq_o. assumption.
      lia.
      (* intro. rewrite PeanoNat.Nat.add_comm in H. simpl in H. discriminate H. *)
    }
    pose (g0 := translate_context c').
    assert (hC' : context_equiv c' g0). apply correctness_context.
    assert (qLt' : queue_len (que (ygam c')) > 0).
    {
      specialize (yak_que_len_auto c c' d hASem). lia.
    }
    specialize (correctness_automata d c c' gam' g0 alp hLen' qLt qLt' hC hC' hASem) as hA.
    destruct hA as [alp' hA].
    (* Pour le second cas *)
    (* pose (sig0' := translate_sig c0').
    assert (hX : sig_equiv c0' sig0'). apply correctness_sig. *)
    (* pose (g0' := Ga sig0' (que (ygam c0'))). *)
    simpl in IHhSem.
    assert (hZ : dequeue (que gamc') = que g0).
    {
      unfold g0. unfold translate_context. simpl.
      reflexivity.
    }
    assert (hCur0 : context_cur_equiv c0' (sig g0)).
    {
      unfold c0'.
      unfold context_cur_equiv, context_equiv in *.
      simpl in *.
      intros.
      destruct hC' as [_ [hC' _]].
      unfold context_cur_equiv in hC'.
      specialize (hC' i). simpl. apply (hC' H).
    }
    assert (hS : context_sig_equiv c0' (sig g0)).
    {
      unfold c0'.
      unfold context_sig_equiv, context_equiv in *. 
      simpl in *.
      intros.
      destruct hC' as [_ [_ hC']].
      unfold context_sig_equiv in hC'.
      specialize (hC' k). simpl. assumption.
    }
    rewrite hLen' in hLen.
    cbn in hS.
    specialize (IHhSem g0 g' alp' hZ hLen hCur0 hS).
    destruct IHhSem as [alp2' IHhSem] ; [admit|].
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
Admitted.

End Translation.