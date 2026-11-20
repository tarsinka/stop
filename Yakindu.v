Require Import Types.
Require Import Arith.
Require Import Boole.
Require Import Queue.
From Stdlib Require Import List.
From Stdlib Require Import Lists.ListSet.
Import ListNotations.

(*
    The syntax of a diagram is the following :
    diagram C (state C do d+ unless t+)+ end

    For instance :

    diagram Charging
        state ChargingPumps do ()
        unless
        | pump = false -> Unavailable 
        | pump = true  -> final;

        state Unavailable do ()
        unless
        | true when e -> final with UA = true;

        state Test do 
            diagram RegionA
                ...
            end;

            diagram RegionB
                ...
            end;
        unless
        | x < 7 when e1 -> final;
    end
*)

Inductive YakinduReaction : Type :=
| YAssign   : Vars -> arith -> YakinduReaction
| YIfte     : boole -> YakinduReaction -> YakinduReaction -> YakinduReaction
| YRaise    : Events -> YakinduReaction
| YSkp      : YakinduReaction
| YSeq      : YakinduReaction -> YakinduReaction -> YakinduReaction.

Record YakinduTrans : Type := Tr
{
    aut : nat ;                 (* identifiant de l'automate auquel appartient la transition *)
    evt : Events ;              (* événement de garde *)
    grd : boole  ;              (* garde booléenne *)
    stm : YakinduReaction ;     (* expression de la réaction *)
    dst : States ;              (* identifiant de l'état de destination *)
}.

Inductive YakinduAutomata : Type :=
| Automata :
    nat ->                  (* l'identifiant du diagramme *) 
    list YakinduState ->    (* la liste des états *)
    YakinduAutomata
with YakinduState : Type :=
| State : 
    nat ->                  (* l'identifiant de l'état *)
    list YakinduAutomata ->  (* la liste ordonnée des régions (diagrammes) *)
    list YakinduTrans ->    (* la liste des transitions sortantes *)
    YakinduState.

Record Diagram : Type := Dm
{
    root : YakinduAutomata ;
}.

(*
    Sémantique Yakindu
*)

Inductive YakinduReactionSem (g : Gamma) : YakinduReaction -> Gamma -> Prop :=
| yrs_ass : 
    forall v a x,
    arith_interp a (sig g) = x ->
    YakinduReactionSem 
    g
    (YAssign v a) 
    (Ga (NatMap.add v x (sig g)) (que g))
| yrs_ite_true :
    forall b r1 r2 g',
    boole_interp b (sig g) = true ->
    YakinduReactionSem g r1 g' ->
    YakinduReactionSem g (YIfte b r1 r2) g'
| yrs_ite_false :
    forall b r1 r2 g',
    boole_interp b (sig g) = false ->
    YakinduReactionSem g r2 g' ->
    YakinduReactionSem g (YIfte b r1 r2) g'
| yrs_rse :
    forall e,
    YakinduReactionSem g (YRaise e) (Ga (sig g) (enqueue e (que g)))
| yrs_skp : YakinduReactionSem g YSkp g
| yrs_seq :
    forall g' g'' r1 r2,
    YakinduReactionSem g r1 g' ->
    YakinduReactionSem g' r2 g'' ->
    YakinduReactionSem g (YSeq r1 r2) g''.

Notation "g ⊢ r ⇓ᵣ g'" := (YakinduReactionSem g r g') (at level 16).

Definition d0 : YakinduAutomata := Automata O [].

(*
    Retourne l'état courant du diagramme [d].
*)

Definition current d c : States := nth_default O (cur c) d.

Fixpoint firstof c trs : option YakinduTrans :=
    match trs with
    | [] => None
    | t :: trs => 
        if boole_interp (grd t) (sig (ygam c)) 
        then Some t 
        else firstof c trs
    end.

(*
    l = m with k -> x
    La liste [l] est égale à la liste [m] à l'exception de
    l'élément d'index [k], qui est égal à [x].
*)

Definition Lists_eq_with {A : Type} (l m : list A) k x : Prop :=
    nth_error l k = Some x /\
    forall i, 
    i <> k -> nth_error l i = nth_error m i.

(* 
Fixpoint Lists_eq_with {A : Type} (l m : list A) k x : Prop :=
    match (l, m) with
    | ([], []) => True
    | (v :: l', w :: m') => 
        match k with
        | O => v = x /\ l' = m'
        | S k' => v = w /\ Lists_eq_with l' m' k' x
        end
    | _ => False
    end. *)

Definition TransitionSemantics c t c' : Prop :=
    queue_head_opt (que (ygam c)) = Some (evt t)    /\ (* la tête de la queue est celle requise par [t] *)
    NatMap.find 0 (sig (ygam c)) = Some (evt t)     /\
    boole_interp (grd t) (sig (ygam c)) = true      /\ (* la garde de [t] tient sous le contexte [c] *)
    YakinduReactionSem (ygam c) (stm t) (ygam c')   /\ (* appel à la sémantique de la réaction de [t] *)
    Lists_eq_with (cur c') (cur c) (aut t) (dst t)  /\ (* appel au changement d'état *)
    aut t < length (cur c).

Inductive TransitionSem (c : YContext) : list YakinduTrans -> YContext -> Prop :=
| ts_nil  : forall c', c = c' -> TransitionSem c [] c'
| ts_fire : 
    forall t trs c',
    (boole_interp (grd t) (sig (ygam c)) = true -> TransitionSemantics c t c') ->
    (boole_interp (grd t) (sig (ygam c)) = false -> TransitionSem c trs c') ->
    TransitionSem c (t :: trs) c'.

Inductive YakinduASem (c : YContext) : YakinduAutomata -> YContext -> Prop :=
| yas_nil : forall n c', c = c' -> YakinduASem c (Automata n []) c'
| yas_atn : 
    forall n sts sid la lt c',
    n < length (cur c) ->
    let s := State sid la lt in
    (nth_error (cur c) n = Some sid -> nth_error sts sid = Some s -> YakinduSSem c s c') -> 
    (nth_error (cur c) n <> Some sid -> YakinduASem c (Automata n sts) c') ->
    YakinduASem c (Automata n (s :: sts)) c'
with YakinduAListSem (c : YContext) : list YakinduAutomata -> YContext -> Prop :=
| ys_nil  : forall c', c = c' -> YakinduAListSem c [] c'
| ys_cons : 
    forall a ats c0 c',
    length (cur c) = length (cur c0) ->
    YakinduASem c a c0 ->
    YakinduAListSem c0 ats c' -> 
    YakinduAListSem c (a :: ats) c'
with YakinduSSem (c : YContext) : YakinduState -> YContext -> Prop :=
| ys_ste :
    forall n dms trs c' c'', 
    YakinduAListSem c dms c' -> (* Exécution des sous-automates de l'état *)
    TransitionSem c' trs c'' -> (* Exécution d'une possible transition de l'état *)
    YakinduSSem c (State n dms trs) c''.

Notation "c ⊢ d ⇓ᵢ c'" := (YakinduASem c d c') (at level 16).

Scheme      YakinduASem_mut     := Induction for YakinduASem Sort Prop
    with    YakinduAListSem_mut := Induction for YakinduAListSem Sort Prop
    with    YakinduSSem_mut     := Induction for YakinduSSem Sort Prop.

Inductive YakinduRtcsSem (c : YContext) : YakinduAutomata -> YContext -> Prop := 
| ys_rtcs_empty : (* lorsque la queue des événements est vide, il n'y a rien à faire *)
    forall a c',
    c = c' ->
    queue_len (que (ygam c)) = 0 -> 
    YakinduRtcsSem c a c'
| ys_rtcs : (* sinon, on utilise l'événement de tête pour tenter de faire l'automate *)
    forall e d c' c'',
    is_head_of e (que (ygam c)) ->
    length (cur c) = length (cur c') ->
    YakinduASem c d c' ->
    (*
        On ôte l'événement de tête une fois le tour terminé.
    *)
    let gamc' := ygam c' in
    let c0' := Yc (Ga (sig gamc') (dequeue (que gamc'))) (cur c') in
    length (cur c0') = length (cur c'') ->
    YakinduRtcsSem c0' d c'' ->
    YakinduRtcsSem c d c''.

(*
    Exemple de diagramme
*)

Definition x : arith := Var 0.

Definition a : YakinduAutomata := 
    Automata 0
    [
        State 0 [] [Tr 0 0 BTrue YSkp 1] ;
        State 1 [] 
                [
                Tr 0 0 (BLt (Cst 0) x) YSkp 2 ; 
                Tr 0 0 (BEq x (Cst 0)) YSkp 0
                ] ;
        State 2 [] []
    ].