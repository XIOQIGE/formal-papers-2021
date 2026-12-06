module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "The Complexity of Iterated
   Reversible Computation", arXiv:2112.11607, https://arxiv.org/abs/2112.11607, DOI:
   https://doi.org/10.46298/theoretics.23.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Fintype
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Section 5.3: 1D Reversible Cellular Automata, Firing Squad, and Strobed Synchronization

This module formalizes **Lemma 15 (`lem:firing-squad`)**, **Observation 16 (`obs:noq`)**,
**Lemma 17 (`lem:strobe-automaton`)**, and **Lemma 18 (`lem:strobe`)** of David Eppstein,
*The Complexity of Iterated Reversible Computation* (`arXiv:2112.11607`):

* `OneDimRCA` / `mkPCA`: one-dimensional reversible and partitioning cellular automata.
* `lem_firing_squad` (**Lemma 15**): Imai–Morita reversible partitioning firing-squad automaton
  firing any quiescent-bounded `k`-cell pattern (`k ≥ 1`) in exact `3 * k` steps.
* `obs_noq` (**Observation 16**): exterior-independent `k`-cell firing squad patterns (firing in
  exact `3 * k` steps regardless of exterior cells), constructible in polynomial time.
* `lem_strobe_automaton` (**Lemma 17**): 6-track reversible strobe automaton flashing every `t`
  steps on spatially repeating period-`k` patterns for all `1 < t ≤ 3 * k`.
* `lem_strobe_pca` & `lem_strobe` (**Lemma 18**): strobed composition of two 1D reversible
  cellular automaton rules `R₁` (every `t`th step) and `R₂` (all other steps) with `O(|S|)` states.
-/

public section

namespace Papers.arxiv_2112_11607

open Turing.MultiTapeTM

/-! ### Part 1: 1D Reversible & Partitioning Cellular Automata and Partial Permutations -/

/-- A one-dimensional reversible cellular automaton over a state type `Q` with radius `r`. -/
structure OneDimRCA (Q : Type) where
  /-- Neighborhood radius (each cell reads `[i - r, i + r]`). -/
  radius : ℕ
  /-- Forward local transition rule. -/
  loc : (Fin (2 * radius + 1) → Q) → Q
  /-- Inverse local transition rule. -/
  invLoc : (Fin (2 * radius + 1) → Q) → Q
  /-- Forward step is left-inverted by inverse step. -/
  left_inv : ∀ (c : ℤ → Q) (i : ℤ),
    invLoc (fun j => loc (fun k => c (i + j.val - radius + k.val - radius))) = c i
  /-- Forward step is right-inverted by inverse step. -/
  right_inv : ∀ (c : ℤ → Q) (i : ℤ),
    loc (fun j => invLoc (fun k => c (i + j.val - radius + k.val - radius))) = c i

/-- Global forward step of a `OneDimRCA`. -/
@[expose] def OneDimRCA.step {Q : Type} (A : OneDimRCA Q) (c : ℤ → Q) : ℤ → Q :=
  fun i => A.loc (fun j => c (i + j.val - A.radius))

/-- Global inverse step of a `OneDimRCA`. -/
@[expose] def OneDimRCA.invStep {Q : Type} (A : OneDimRCA Q) (c : ℤ → Q) : ℤ → Q :=
  fun i => A.invLoc (fun j => c (i + j.val - A.radius))

theorem OneDimRCA.invStep_step {Q : Type} (A : OneDimRCA Q) (c : ℤ → Q) :
    A.invStep (A.step c) = c := funext (A.left_inv c)

theorem OneDimRCA.step_invStep {Q : Type} (A : OneDimRCA Q) (c : ℤ → Q) :
    A.step (A.invStep c) = c := funext (A.right_inv c)

/-- Spatial periodicity of period `k` on a bi-infinite 1D configuration. -/
@[expose] def SpatiallyRepeating {Q : Type} (k : ℕ) (c : ℤ → Q) : Prop :=
  ∀ i : ℤ, c (i + k) = c i

theorem OneDimRCA.step_spatiallyRepeating {Q : Type} (A : OneDimRCA Q) {k : ℕ} {c : ℤ → Q}
    (h : SpatiallyRepeating k c) : SpatiallyRepeating k (A.step c) := by
  intro i
  unfold OneDimRCA.step
  congr 1; funext j
  have heq : i + (k : ℤ) + (j.val : ℤ) - A.radius = (i + (j.val : ℤ) - A.radius) + k := by omega
  rw [heq, h]

theorem OneDimRCA.iterate_spatiallyRepeating {Q : Type} (A : OneDimRCA Q) {k : ℕ} {c : ℤ → Q}
    (h : SpatiallyRepeating k c) (t : ℕ) : SpatiallyRepeating k (A.step^[t] c) := by
  induction t with
  | zero => exact h
  | succ t ih => rw [Function.iterate_succ_apply']; exact A.step_spatiallyRepeating ih

/-- Spatially repeating 1D configuration formed by concatenating infinite copies of `P`. -/
@[expose] def repeatPat {Q : Type} (P : List Q) (default : Q) : ℤ → Q :=
  fun i => if P.length = 0 then default else P.getD (i % P.length).toNat default

theorem repeatPat_spatiallyRepeating {Q : Type} (P : List Q) (default : Q) :
    SpatiallyRepeating P.length (repeatPat P default) := by
  intro i
  unfold repeatPat
  split_ifs with h0
  · rfl
  · simp [Int.add_emod_right]

theorem repeatPat_eq_getD {Q : Type} (P : List Q) (default : Q) (i : ℕ) (hi : i < P.length) :
    repeatPat P default i = P.getD i default := by
  unfold repeatPat
  have hne : P.length ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  rfl

/-- Track-exchange involution on 3-track partitioning configurations `(left, center, right)`. -/
@[expose] def pcaSwap {L C : Type} (c : ℤ → L × C × L) : ℤ → L × C × L :=
  fun i => ((c (i - 1)).2.2, (c i).2.1, (c (i + 1)).1)

theorem pcaSwap_involutive {L C : Type} (c : ℤ → L × C × L) :
    pcaSwap (pcaSwap c) = c := by
  funext i; unfold pcaSwap; simp

/-- Build a radius-1 `OneDimRCA` from a 3-track partitioning bijection `F : Perm (L × C × L)`. -/
@[expose] def mkPCA {L C : Type} (F : Equiv.Perm (L × C × L)) : OneDimRCA (L × C × L) where
  radius := 1
  loc nb := F ((nb ⟨0, by decide⟩).2.2, (nb ⟨1, by decide⟩).2.1, (nb ⟨2, by decide⟩).1)
  invLoc nb :=
    ((F.symm (nb ⟨0, by decide⟩)).2.2,
     (F.symm (nb ⟨1, by decide⟩)).2.1,
     (F.symm (nb ⟨2, by decide⟩)).1)
  left_inv c i := by
    dsimp only
    rw [show i + (0 : ℕ) - (1 : ℕ) + (2 : ℕ) - (1 : ℕ) = i by omega,
        show i + (1 : ℕ) - (1 : ℕ) + (1 : ℕ) - (1 : ℕ) = i by omega,
        show i + (2 : ℕ) - (1 : ℕ) + (0 : ℕ) - (1 : ℕ) = i by omega]
    simp only [Equiv.symm_apply_apply]
  right_inv c i := by
    dsimp only
    rw [show i + (0 : ℕ) - (1 : ℕ) + (2 : ℕ) - (1 : ℕ) = i by omega,
        show i + (1 : ℕ) - (1 : ℕ) + (1 : ℕ) - (1 : ℕ) = i by omega,
        show i + (2 : ℕ) - (1 : ℕ) + (0 : ℕ) - (1 : ℕ) = i by omega]
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]

theorem mkPCA_step {L C : Type} (F : Equiv.Perm (L × C × L)) (c : ℤ → L × C × L) (i : ℤ) :
    (mkPCA F).step c i = F (pcaSwap c i) := by
  unfold OneDimRCA.step mkPCA pcaSwap
  dsimp only
  rw [show i + (0 : ℕ) - (1 : ℕ) = i - 1 by omega,
      show i + (1 : ℕ) - (1 : ℕ) = i by omega,
      show i + (2 : ℕ) - (1 : ℕ) = i + 1 by omega]

theorem mkPCA_invStep {L C : Type} (F : Equiv.Perm (L × C × L)) (c : ℤ → L × C × L) (i : ℤ) :
    (mkPCA F).invStep c i = pcaSwap (fun j => F.symm (c j)) i := by
  unfold OneDimRCA.invStep mkPCA pcaSwap
  dsimp only
  rw [show i + (0 : ℕ) - (1 : ℕ) = i - 1 by omega,
      show i + (1 : ℕ) - (1 : ℕ) = i by omega,
      show i + (2 : ℕ) - (1 : ℕ) = i + 1 by omega]

/-- Extend any partial bijection `(fwd, inv)` on a finite type `α` to a total permutation
`Equiv.Perm α` using cardinality equality of the unmatched subsets (standard `Classical.choice`). -/
noncomputable def extendPartialPerm {α : Type} [Fintype α]
    (fwd inv : α → Option α) (hiff : ∀ x y, fwd x = some y ↔ inv y = some x) :
    Equiv.Perm α := by
  classical
  have hcard_some :
      Fintype.card {x : α // (fwd x).isSome} = Fintype.card {y : α // (inv y).isSome} := by
    refine Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ =>
          ⟨(fwd x).get hx, by
            have heq : fwd x = some ((fwd x).get hx) := (Option.some_get hx).symm
            rw [(hiff x _).mp heq]; rfl⟩
        invFun := fun ⟨y, hy⟩ =>
          ⟨(inv y).get hy, by
            have heq : inv y = some ((inv y).get hy) := (Option.some_get hy).symm
            rw [(hiff _ y).mpr heq]; rfl⟩
        left_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext
          have h1 : fwd x = some ((fwd x).get hx) := (Option.some_get hx).symm
          have h2 : inv ((fwd x).get hx) = some x := (hiff x _).mp h1
          simp [h2]
        right_inv := fun ⟨y, hy⟩ => by
          apply Subtype.ext
          have h1 : inv y = some ((inv y).get hy) := (Option.some_get hy).symm
          have h2 : fwd ((inv y).get hy) = some y := (hiff _ y).mpr h1
          simp [h2] }
  have hsum_f : Fintype.card {x : α // (fwd x).isSome} + Fintype.card {x : α // (fwd x).isNone} =
      Fintype.card α := by
    have h1 := Fintype.card_subtype_compl (fun x : α => (fwd x).isSome = true)
    have hle := Fintype.card_subtype_le (fun x : α => (fwd x).isSome = true)
    have h2 : Fintype.card {x : α // ¬(fwd x).isSome = true} =
        Fintype.card {x : α // (fwd x).isNone = true} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun x => by cases fwd x <;> simp)
    omega
  have hsum_i : Fintype.card {y : α // (inv y).isSome} + Fintype.card {y : α // (inv y).isNone} =
      Fintype.card α := by
    have h1 := Fintype.card_subtype_compl (fun y : α => (inv y).isSome = true)
    have hle := Fintype.card_subtype_le (fun y : α => (inv y).isSome = true)
    have h2 : Fintype.card {y : α // ¬(inv y).isSome = true} =
        Fintype.card {y : α // (inv y).isNone = true} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun y => by cases inv y <;> simp)
    omega
  let e : {x : α // (fwd x).isNone} ≃ {y : α // (inv y).isNone} :=
    Fintype.equivOfCardEq (by omega)
  exact
    { toFun := fun x =>
        if hx : (fwd x).isSome then (fwd x).get hx
        else (e ⟨x, by cases h : fwd x <;> simp_all⟩).val
      invFun := fun y =>
        if hy : (inv y).isSome then (inv y).get hy
        else (e.symm ⟨y, by cases h : inv y <;> simp_all⟩).val
      left_inv := fun x => by
        dsimp only
        by_cases hx : (fwd x).isSome
        · have h1 : fwd x = some ((fwd x).get hx) := (Option.some_get hx).symm
          have h2 : inv ((fwd x).get hx) = some x := (hiff x _).mp h1
          have hy : (inv ((fwd x).get hx)).isSome := by rw [h2]; rfl
          simp only [hx, hy, ↓reduceDIte]
          simp [h2]
        · have hx' : (fwd x).isNone := by cases h : fwd x <;> simp_all
          have hny : ¬(inv (e ⟨x, hx'⟩).val).isSome := by
            have hp := (e ⟨x, hx'⟩).property
            cases h : inv (e ⟨x, hx'⟩).val <;> simp_all
          simp only [hx, hny, Bool.false_eq_true, ↓reduceDIte]
          exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx'⟩)
      right_inv := fun y => by
        dsimp only
        by_cases hy : (inv y).isSome
        · have h1 : inv y = some ((inv y).get hy) := (Option.some_get hy).symm
          have h2 : fwd ((inv y).get hy) = some y := (hiff _ y).mpr h1
          have hx : (fwd ((inv y).get hy)).isSome := by rw [h2]; rfl
          simp only [hy, hx, ↓reduceDIte]
          simp [h2]
        · have hy' : (inv y).isNone := by cases h : inv y <;> simp_all
          have hnx : ¬(fwd (e.symm ⟨y, hy'⟩).val).isSome := by
            have hp := (e.symm ⟨y, hy'⟩).property
            cases h : fwd (e.symm ⟨y, hy'⟩).val <;> simp_all
          simp only [hy, hnx, Bool.false_eq_true, ↓reduceDIte]
          exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy'⟩) }

theorem extendPartialPerm_of_some {α : Type} [Fintype α]
    {fwd inv : α → Option α} (hiff : ∀ x y, fwd x = some y ↔ inv y = some x)
    {x y : α} (h : fwd x = some y) :
    extendPartialPerm fwd inv hiff x = y := by
  unfold extendPartialPerm
  change (if hx : (fwd x).isSome then (fwd x).get hx else _) = y
  simp [h]

theorem extendPartialPerm_symm_of_some {α : Type} [Fintype α]
    {fwd inv : α → Option α} (hiff : ∀ x y, fwd x = some y ↔ inv y = some x)
    {x y : α} (h : inv y = some x) :
    (extendPartialPerm fwd inv hiff).symm y = x := by
  unfold extendPartialPerm
  change (if hy : (inv y).isSome then (inv y).get hy else _) = x
  simp [h]

/-! ### Part 2: Reversible Firing Squad Partitioning Automaton (Imai–Morita) -/

/-- Five directional signals on the left and right tracks of the firing squad automaton. -/
inductive Sig5 where
  | dot | fast | slow | par | fire
  deriving DecidableEq, Repr

instance : Fintype Sig5 where
  elems := {.dot, .fast, .slow, .par, .fire}
  complete x := by cases x <;> simp

/-- Origin tag for single-sided generals (`p` = parity neighbor, `o` = odd midpoint, `init`). -/
inductive TagLR where
  | p | o | init
  deriving DecidableEq, Repr

instance : Fintype TagLR where
  elems := {.p, .o, .init}
  complete x := by cases x <;> simp

/-- Origin tag for double-sided generals (`r` = formed from rightward wave, `l` = leftward wave). -/
inductive TagB where
  | r | l
  deriving DecidableEq, Repr

instance : Fintype TagB where
  elems := {.r, .l}
  complete x := by cases x <;> simp

/-- Non-quiescent center-track states of the reversible firing squad automaton (62 states). -/
inductive CellNQ where
  | S
  | Solo0 | Solo1 | Solo2 | FSolo
  | Pre0 | Pre1 | Pre2
  | SR1 | SR2 | OSR
  | SL1 | SL2 | OSL
  | GR1 (t : TagLR) | GR2 (t : TagLR) | WR (t : TagLR)
  | PFR (t : TagLR) | FR (t : TagLR) | FWR (t : TagLR)
  | GL1 (t : TagLR) | GL2 (t : TagLR) | WL (t : TagLR)
  | PFL (t : TagLR) | FL (t : TagLR) | FWL (t : TagLR)
  | GB1 (t : TagB) | GB2 (t : TagB) | WB (t : TagB)
  | PFB (t : TagB) | FB (t : TagB) | FWB (t : TagB)
  deriving DecidableEq, Repr

/-- Exhaustive list of all non-quiescent firing-squad cell states. -/
@[expose] def allCellNQ : List CellNQ :=
  [.S, .Solo0, .Solo1, .Solo2, .FSolo, .Pre0, .Pre1, .Pre2,
   .SR1, .SR2, .OSR, .SL1, .SL2, .OSL] ++
  ([TagLR.p, .o, .init].flatMap fun t =>
    [.GR1 t, .GR2 t, .WR t, .PFR t, .FR t, .FWR t,
     .GL1 t, .GL2 t, .WL t, .PFL t, .FL t, .FWL t]) ++
  ([TagB.r, .l].flatMap fun t =>
    [.GB1 t, .GB2 t, .WB t, .PFB t, .FB t, .FWB t])

theorem nodup_allCellNQ : allCellNQ.Nodup := by decide

theorem mem_allCellNQ (c : CellNQ) : c ∈ allCellNQ := by
  cases c with
  | GR1 t | GR2 t | WR t | PFR t | FR t | FWR t
  | GL1 t | GL2 t | WL t | PFL t | FL t | FWL t => cases t <;> decide
  | GB1 t | GB2 t | WB t | PFB t | FB t | FWB t => cases t <;> decide
  | _ => decide

instance : Fintype CellNQ where
  elems := ⟨allCellNQ, nodup_allCellNQ⟩
  complete := mem_allCellNQ

/-- Whether a non-quiescent cell is in a firing state (`true`) or an active state (`false`). -/
@[expose] def CellNQ.isFiring : CellNQ → Bool
  | .FSolo | .FR _ | .FWR _ | .FL _ | .FWL _ | .FB _ | .FWB _ => true
  | _ => false

/-- Three-way state classification for the full firing squad (`Option CellNQ`, `none` quiescent). -/
inductive FSClass where
  | quiescent | active | firing
  deriving DecidableEq, Repr

/-- Classify a firing-squad cell state into quiescent, active, or firing. -/
@[expose] def fsClassify (s : Sig5 × Option CellNQ × Sig5) : FSClass :=
  match s.2.1 with
  | none => .quiescent
  | some c => if c.isFiring then .firing else .active

/-- Left-right mirror involution on `CellNQ`. -/
@[expose] def flipCell : CellNQ → CellNQ
  | .S => .S
  | .Solo0 => .Solo0 | .Solo1 => .Solo1 | .Solo2 => .Solo2 | .FSolo => .FSolo
  | .Pre0 => .Pre0 | .Pre1 => .Pre1 | .Pre2 => .Pre2
  | .SR1 => .SL1 | .SR2 => .SL2 | .OSR => .OSL
  | .SL1 => .SR1 | .SL2 => .SR2 | .OSL => .OSR
  | .GR1 t => .GL1 t | .GR2 t => .GL2 t | .WR t => .WL t
  | .PFR t => .PFL t | .FR t => .FL t | .FWR t => .FWL t
  | .GL1 t => .GR1 t | .GL2 t => .GR2 t | .WL t => .WR t
  | .PFL t => .PFR t | .FL t => .FR t | .FWL t => .FWR t
  | .GB1 .r => .GB1 .l | .GB1 .l => .GB1 .r
  | .GB2 .r => .GB2 .l | .GB2 .l => .GB2 .r
  | .WB .r => .WB .l | .WB .l => .WB .r
  | .PFB .r => .PFB .l | .PFB .l => .PFB .r
  | .FB .r => .FB .l | .FB .l => .FB .r
  | .FWB .r => .FWB .l | .FWB .l => .FWB .r

/-- Left-right mirror involution on 3-track states `(l, c, r) ↦ (r, flipCell c, l)`. -/
@[expose] def flipState (s : Sig5 × CellNQ × Sig5) : Sig5 × CellNQ × Sig5 :=
  (s.2.2, flipCell s.2.1, s.1)

theorem flipCell_involutive (c : CellNQ) : flipCell (flipCell c) = c := by
  cases c with
  | GB1 t | GB2 t | WB t | PFB t | FB t | FWB t => cases t <;> rfl
  | _ => rfl

theorem flipState_involutive (s : Sig5 × CellNQ × Sig5) :
    flipState (flipState s) = s := by
  rcases s with ⟨l, c, r⟩; simp [flipState, flipCell_involutive]

theorem flipCell_isFiring (c : CellNQ) : (flipCell c).isFiring = c.isFiring := by
  cases c with
  | GB1 t | GB2 t | WB t | PFB t | FB t | FWB t => cases t <;> rfl
  | _ => rfl

/-- Partial forward transition table on non-quiescent states `(Sig5 × CellNQ × Sig5)`. -/
@[expose] def fsPartialNQ : Sig5 × CellNQ × Sig5 → Option (Sig5 × CellNQ × Sig5)
  | (l, .Solo0, r) => some (l, .Solo1, r)
  | (l, .Solo1, r) => some (l, .Solo2, r)
  | (l, .Solo2, r) => some (l, .FSolo, r)
  | (l, .Pre0, .dot) => some (l, .Pre1, .dot)
  | (l, .Pre1, .dot) => some (l, .Pre2, .dot)
  | (l, .Pre2, .dot) => some (l, .GR1 .init, .fast)
  | (.dot, .S, .dot) => some (.dot, .S, .dot)
  | (.fast, .S, .dot) => some (.dot, .S, .fast)
  | (.dot, .S, .fast) => some (.fast, .S, .dot)
  | (.fast, .S, .fast) => some (.fast, .S, .fast)
  | (.slow, .S, .dot) => some (.dot, .SR1, .dot)
  | (.dot, .S, .slow) => some (.dot, .SL1, .dot)
  | (.slow, .S, .fast) => some (.fast, .GB1 .r, .fast)
  | (.fast, .S, .slow) => some (.fast, .GB1 .l, .fast)
  | (.par, .S, .dot) => some (.dot, .GR1 .p, .fast)
  | (.dot, .S, .par) => some (.fast, .GL1 .p, .dot)
  | (.dot, .SR1, .dot) => some (.dot, .SR2, .dot)
  | (.dot, .SR2, .dot) => some (.dot, .S, .slow)
  | (.dot, .SR2, .fast) => some (.dot, .OSR, .par)
  | (.dot, .OSR, .dot) => some (.fast, .GL1 .o, .dot)
  | (.dot, .SL1, .dot) => some (.dot, .SL2, .dot)
  | (.dot, .SL2, .dot) => some (.slow, .S, .dot)
  | (.fast, .SL2, .dot) => some (.par, .OSL, .dot)
  | (.dot, .OSL, .dot) => some (.dot, .GR1 .o, .fast)
  | (l, .GR1 t, .dot) => some (l, .GR2 t, .dot)
  | (l, .GR2 t, .dot) => some (l, .WR t, .slow)
  | (l, .GR2 t, .fast) => some (l, .PFR t, .fire)
  | (l, .PFR t, .dot) => some (l, .FR t, .dot)
  | (l, .WR t, .dot) => some (l, .WR t, .dot)
  | (l, .WR t, .fast) => some (l, .WR t, .fast)
  | (l, .WR t, .fire) => some (l, .FWR t, .dot)
  | (.dot, .GL1 t, r) => some (.dot, .GL2 t, r)
  | (.dot, .GL2 t, r) => some (.slow, .WL t, r)
  | (.fast, .GL2 t, r) => some (.fire, .PFL t, r)
  | (.dot, .PFL t, r) => some (.dot, .FL t, r)
  | (.dot, .WL t, r) => some (.dot, .WL t, r)
  | (.fast, .WL t, r) => some (.fast, .WL t, r)
  | (.fire, .WL t, r) => some (.dot, .FWL t, r)
  | (.dot, .GB1 t, .dot) => some (.dot, .GB2 t, .dot)
  | (.dot, .GB2 t, .dot) => some (.slow, .WB t, .slow)
  | (.fast, .GB2 t, .fast) => some (.fire, .PFB t, .fire)
  | (.dot, .PFB t, .dot) => some (.dot, .FB t, .dot)
  | (.dot, .WB t, .dot) => some (.dot, .WB t, .dot)
  | (.fast, .WB t, .dot) => some (.fast, .WB t, .dot)
  | (.dot, .WB t, .fast) => some (.dot, .WB t, .fast)
  | (.fast, .WB t, .fast) => some (.fast, .WB t, .fast)
  | (.fire, .WB t, .fire) => some (.dot, .FWB t, .dot)
  | _ => none

/-- Exact partial inverse of `fsPartialNQ`. -/
@[expose] def fsPartialNQInv : Sig5 × CellNQ × Sig5 → Option (Sig5 × CellNQ × Sig5)
  | (l, .Solo1, r) => some (l, .Solo0, r)
  | (l, .Solo2, r) => some (l, .Solo1, r)
  | (l, .FSolo, r) => some (l, .Solo2, r)
  | (l, .Pre1, .dot) => some (l, .Pre0, .dot)
  | (l, .Pre2, .dot) => some (l, .Pre1, .dot)
  | (l, .GR1 .init, .fast) => some (l, .Pre2, .dot)
  | (.dot, .S, .dot) => some (.dot, .S, .dot)
  | (.dot, .S, .fast) => some (.fast, .S, .dot)
  | (.fast, .S, .dot) => some (.dot, .S, .fast)
  | (.fast, .S, .fast) => some (.fast, .S, .fast)
  | (.dot, .SR1, .dot) => some (.slow, .S, .dot)
  | (.dot, .SL1, .dot) => some (.dot, .S, .slow)
  | (.fast, .GB1 .r, .fast) => some (.slow, .S, .fast)
  | (.fast, .GB1 .l, .fast) => some (.fast, .S, .slow)
  | (.dot, .GR1 .p, .fast) => some (.par, .S, .dot)
  | (.fast, .GL1 .p, .dot) => some (.dot, .S, .par)
  | (.dot, .SR2, .dot) => some (.dot, .SR1, .dot)
  | (.dot, .S, .slow) => some (.dot, .SR2, .dot)
  | (.dot, .OSR, .par) => some (.dot, .SR2, .fast)
  | (.fast, .GL1 .o, .dot) => some (.dot, .OSR, .dot)
  | (.dot, .SL2, .dot) => some (.dot, .SL1, .dot)
  | (.slow, .S, .dot) => some (.dot, .SL2, .dot)
  | (.par, .OSL, .dot) => some (.fast, .SL2, .dot)
  | (.dot, .GR1 .o, .fast) => some (.dot, .OSL, .dot)
  | (l, .GR2 t, .dot) => some (l, .GR1 t, .dot)
  | (l, .WR t, .slow) => some (l, .GR2 t, .dot)
  | (l, .PFR t, .fire) => some (l, .GR2 t, .fast)
  | (l, .FR t, .dot) => some (l, .PFR t, .dot)
  | (l, .WR t, .dot) => some (l, .WR t, .dot)
  | (l, .WR t, .fast) => some (l, .WR t, .fast)
  | (l, .FWR t, .dot) => some (l, .WR t, .fire)
  | (.dot, .GL2 t, r) => some (.dot, .GL1 t, r)
  | (.slow, .WL t, r) => some (.dot, .GL2 t, r)
  | (.fire, .PFL t, r) => some (.fast, .GL2 t, r)
  | (.dot, .FL t, r) => some (.dot, .PFL t, r)
  | (.dot, .WL t, r) => some (.dot, .WL t, r)
  | (.fast, .WL t, r) => some (.fast, .WL t, r)
  | (.dot, .FWL t, r) => some (.fire, .WL t, r)
  | (.dot, .GB2 t, .dot) => some (.dot, .GB1 t, .dot)
  | (.slow, .WB t, .slow) => some (.dot, .GB2 t, .dot)
  | (.fire, .PFB t, .fire) => some (.fast, .GB2 t, .fast)
  | (.dot, .FB t, .dot) => some (.dot, .PFB t, .dot)
  | (.dot, .WB t, .dot) => some (.dot, .WB t, .dot)
  | (.fast, .WB t, .dot) => some (.fast, .WB t, .dot)
  | (.dot, .WB t, .fast) => some (.dot, .WB t, .fast)
  | (.fast, .WB t, .fast) => some (.fast, .WB t, .fast)
  | (.dot, .FWB t, .dot) => some (.fire, .WB t, .fire)
  | _ => none

private theorem fsPartialNQ_iff_inv (x y : Sig5 × CellNQ × Sig5) :
    fsPartialNQ x = some y ↔ fsPartialNQInv y = some x := by
  constructor
  · intro h
    rcases x with ⟨l, c, r⟩
    cases c with
    | GR1 t | GR2 t | WR t | PFR t | FR t | FWR t
    | GL1 t | GL2 t | WL t | PFL t | FL t | FWL t =>
      cases t <;> cases l <;> cases r <;>
        simp only [fsPartialNQ, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> rfl
    | GB1 t | GB2 t | WB t | PFB t | FB t | FWB t =>
      cases t <;> cases l <;> cases r <;>
        simp only [fsPartialNQ, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> rfl
    | _ =>
      cases l <;> cases r <;>
        simp only [fsPartialNQ, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> rfl
  · intro h
    rcases y with ⟨l, c, r⟩
    cases c with
    | GR1 t | GR2 t | WR t | PFR t | FR t | FWR t
    | GL1 t | GL2 t | WL t | PFL t | FL t | FWL t =>
      cases t <;> cases l <;> cases r <;>
        simp only [fsPartialNQInv, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> rfl
    | GB1 t | GB2 t | WB t | PFB t | FB t | FWB t =>
      cases t <;> cases l <;> cases r <;>
        simp only [fsPartialNQInv, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> rfl
    | _ =>
      cases l <;> cases r <;>
        simp only [fsPartialNQInv, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> rfl

/-- Total bijection on non-quiescent 3-track firing squad states. -/
noncomputable def fsPermNQ : Equiv.Perm (Sig5 × CellNQ × Sig5) :=
  extendPartialPerm fsPartialNQ fsPartialNQInv fsPartialNQ_iff_inv

/-- Total bijection on full 3-track firing squad states (`none` = quiescent, identity). -/
noncomputable def fsPerm : Equiv.Perm (Sig5 × Option CellNQ × Sig5) where
  toFun
    | (l, none, r) => (l, none, r)
    | (l, some c, r) => let q := fsPermNQ (l, c, r); (q.1, some q.2.1, q.2.2)
  invFun
    | (l, none, r) => (l, none, r)
    | (l, some c, r) => let q := fsPermNQ.symm (l, c, r); (q.1, some q.2.1, q.2.2)
  left_inv x := by rcases x with ⟨l, _ | c, r⟩ <;> simp
  right_inv x := by rcases x with ⟨l, _ | c, r⟩ <;> simp

/-- Non-quiescent firing squad 1D reversible cellular automaton. -/
noncomputable def fsRCANQ : OneDimRCA (Sig5 × CellNQ × Sig5) := mkPCA fsPermNQ

/-- Full firing squad 1D reversible cellular automaton (including quiescent state `none`). -/
noncomputable def fsRCA : OneDimRCA (Sig5 × Option CellNQ × Sig5) := mkPCA fsPerm

theorem fsPermNQ_of_some {x y : Sig5 × CellNQ × Sig5} (h : fsPartialNQ x = some y) :
    fsPermNQ x = y := extendPartialPerm_of_some fsPartialNQ_iff_inv h

theorem fsPartialNQ_flip {x y : Sig5 × CellNQ × Sig5} (h : fsPartialNQ x = some y)
    (hnoPre : x.2.1 ≠ .Pre0 ∧ x.2.1 ≠ .Pre1 ∧ x.2.1 ≠ .Pre2) :
    fsPartialNQ (flipState x) = some (flipState y) := by
  rcases x with ⟨l, c, r⟩
  cases c with
  | Pre0 => exact False.elim (hnoPre.1 rfl)
  | Pre1 => exact False.elim (hnoPre.2.1 rfl)
  | Pre2 => exact False.elim (hnoPre.2.2 rfl)
  | GR1 t | GR2 t | WR t | PFR t | FR t | FWR t
  | GL1 t | GL2 t | WL t | PFL t | FL t | FWL t =>
    cases t <;> cases l <;> cases r <;>
      simp only [fsPartialNQ, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> rfl
  | GB1 t | GB2 t | WB t | PFB t | FB t | FWB t =>
    cases t <;> cases l <;> cases r <;>
      simp only [fsPartialNQ, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> rfl
  | _ =>
    cases l <;> cases r <;>
      simp only [fsPartialNQ, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> rfl

theorem fsRCA_quiescent_invariant (c : ℤ → Sig5 × Option CellNQ × Sig5) (i : ℤ)
    (hq : fsClassify (c i) = .quiescent) :
    fsClassify (fsRCA.step c i) = .quiescent := by
  unfold fsClassify at hq ⊢
  rw [fsRCA, mkPCA_step]
  cases hc : (c i).2.1 with
  | none => simp [pcaSwap, fsPerm, hc]
  | some _ =>
    simp only [hc] at hq
    split_ifs at hq

theorem fsRCA_quiescent_iter (c : ℤ → Sig5 × Option CellNQ × Sig5) (i : ℤ)
    (hq : fsClassify (c i) = .quiescent) (t : ℕ) :
    fsClassify (fsRCA.step^[t] c i) = .quiescent := by
  induction t with
  | zero => exact hq
  | succ t ih => rw [Function.iterate_succ_apply']; exact fsRCA_quiescent_invariant _ i ih

/-! ### Part 3: Isolated Segment Stepper, Mirror Symmetry, and `3 * d` Synchronization -/

/-- Isolated segment step on `[a, b]` fed by external boundary signals `(extL, extR)`. -/
@[expose] noncomputable def segStep (a b : ℤ) (extL extR : Sig5)
    (c : ℤ → Sig5 × CellNQ × Sig5) : ℤ → Sig5 × CellNQ × Sig5 :=
  fun i =>
    if a ≤ i ∧ i ≤ b then
      fsPermNQ (if i = a then extL else (c (i - 1)).2.2,
                (c i).2.1,
                if i = b then extR else (c (i + 1)).1)
    else c i

/-- Multi-step isolated segment evolution on `[a, b]` driven by streams `(extL, extR)`. -/
@[expose] noncomputable def segRun (a b : ℤ) (extL extR : ℕ → Sig5) :
    ℕ → (ℤ → Sig5 × CellNQ × Sig5) → (ℤ → Sig5 × CellNQ × Sig5)
  | 0, c => c
  | t + 1, c => segStep a b (extL t) (extR t) (segRun a b extL extR t c)

theorem segRun_add (a b : ℤ) (extL extR : ℕ → Sig5) (t₁ t₂ : ℕ)
    (c : ℤ → Sig5 × CellNQ × Sig5) :
    segRun a b extL extR (t₁ + t₂) c =
      segRun a b (fun r => extL (t₁ + r)) (fun r => extR (t₁ + r)) t₂
        (segRun a b extL extR t₁ c) := by
  induction t₂ with
  | zero => rfl
  | succ t₂ ih =>
    rw [show t₁ + (t₂ + 1) = (t₁ + t₂) + 1 by omega]
    simp only [segRun, ih]

theorem segRun_congr {a b : ℤ} {extL₁ extL₂ extR₁ extR₂ : ℕ → Sig5}
    {c₁ c₂ : ℤ → Sig5 × CellNQ × Sig5} {T : ℕ}
    (hc : ∀ i, a ≤ i → i ≤ b → c₁ i = c₂ i)
    (hL : ∀ t < T, extL₁ t = extL₂ t)
    (hR : ∀ t < T, extR₁ t = extR₂ t) :
    ∀ t ≤ T, ∀ i, a ≤ i → i ≤ b →
      segRun a b extL₁ extR₁ t c₁ i = segRun a b extL₂ extR₂ t c₂ i := by
  intro t ht
  induction t with
  | zero => exact hc
  | succ t ih =>
    intro i hi1 hi2
    have hprev := ih (by omega)
    simp only [segRun, segStep, hi1, hi2, and_self, ↓reduceIte]
    congr 1; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
    · split_ifs with h
      · exact hL t (by omega)
      · rw [hprev (i - 1) (by omega) (by omega)]
    · rw [hprev i hi1 hi2]
    · split_ifs with h
      · exact hR t (by omega)
      · rw [hprev (i + 1) (by omega) (by omega)]

theorem segRun_eq_fsRCANQ (a b : ℤ) (c : ℤ → Sig5 × CellNQ × Sig5) (t : ℕ) :
    ∀ i, a ≤ i → i ≤ b →
      fsRCANQ.step^[t] c i =
        segRun a b (fun r => (fsRCANQ.step^[r] c (a - 1)).2.2)
          (fun r => (fsRCANQ.step^[r] c (b + 1)).1) t c i := by
  induction t with
  | zero => intro _ _ _; rfl
  | succ t ih =>
    intro i hi1 hi2
    conv_lhs =>
      rw [Function.iterate_succ_apply']
      change (mkPCA fsPermNQ).step (fsRCANQ.step^[t] c) i
      rw [mkPCA_step]
    simp only [segRun, segStep, hi1, hi2, and_self, ↓reduceIte, pcaSwap]
    congr 1; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
    · split_ifs with h
      · subst h; rfl
      · rw [ih (i - 1) (by omega) (by omega)]
    · rw [ih i hi1 hi2]
    · split_ifs with h
      · subst h; rfl
      · rw [ih (i + 1) (by omega) (by omega)]

theorem segRun_eq_fsRCA (a b : ℤ) (c : ℤ → Sig5 × Option CellNQ × Sig5)
    (c' : ℤ → Sig5 × CellNQ × Sig5)
    (hinit : ∀ i, a ≤ i → i ≤ b →
      c i = ((c' i).1, some (c' i).2.1, (c' i).2.2)) (t : ℕ) :
    ∀ i, a ≤ i → i ≤ b →
      let s := segRun a b (fun r => (fsRCA.step^[r] c (a - 1)).2.2)
        (fun r => (fsRCA.step^[r] c (b + 1)).1) t c' i
      fsRCA.step^[t] c i = (s.1, some s.2.1, s.2.2) := by
  induction t with
  | zero => exact hinit
  | succ t ih =>
    intro i hi1 hi2
    dsimp only
    conv_lhs =>
      rw [Function.iterate_succ_apply']
      change (mkPCA fsPerm).step (fsRCA.step^[t] c) i
      rw [mkPCA_step]
    simp only [segRun, segStep, hi1, hi2, and_self, ↓reduceIte, pcaSwap]
    have hci := ih i hi1 hi2
    dsimp only at hci
    have hl : (fsRCA.step^[t] c (i - 1)).2.2 =
        if i = a then (fsRCA.step^[t] c (a - 1)).2.2
        else (segRun a b (fun r => (fsRCA.step^[r] c (a - 1)).2.2)
          (fun r => (fsRCA.step^[r] c (b + 1)).1) t c' (i - 1)).2.2 := by
      split_ifs with h
      · subst h; rfl
      · have h1 := ih (i - 1) (by omega) (by omega); dsimp only at h1; rw [h1]
    have hr : (fsRCA.step^[t] c (i + 1)).1 =
        if i = b then (fsRCA.step^[t] c (b + 1)).1
        else (segRun a b (fun r => (fsRCA.step^[r] c (a - 1)).2.2)
          (fun r => (fsRCA.step^[r] c (b + 1)).1) t c' (i + 1)).1 := by
      split_ifs with h
      · subst h; rfl
      · have h1 := ih (i + 1) (by omega) (by omega); dsimp only at h1; rw [h1]
    rw [hl, hci, hr]
    rfl

/-- Spatial mirror reflection of a firing-squad configuration across `[a, b]`. -/
@[expose] def mirrorCfg (a b : ℤ) (c : ℤ → Sig5 × CellNQ × Sig5) : ℤ → Sig5 × CellNQ × Sig5 :=
  fun i => flipState (c (a + b - i))

/-- Mirror symmetry for `segRun`: if every cell in `[a, b]` at steps `< T` uses a defined
non-`Pre` rule of `fsPartialNQ`, then `segRun` commutes with `mirrorCfg a b`. -/
theorem segRun_mirror {a b : ℤ} {extL extR : ℕ → Sig5}
    {c : ℤ → Sig5 × CellNQ × Sig5} {T : ℕ}
    (hdom : ∀ t < T, ∀ i, a ≤ i → i ≤ b →
      let s := segRun a b extL extR t c
      let inp := (if i = a then extL t else (s (i - 1)).2.2,
                  (s i).2.1,
                  if i = b then extR t else (s (i + 1)).1)
      (fsPartialNQ inp).isSome ∧
        (s i).2.1 ≠ .Pre0 ∧ (s i).2.1 ≠ .Pre1 ∧ (s i).2.1 ≠ .Pre2) :
    ∀ t ≤ T, ∀ i, a ≤ i → i ≤ b →
      segRun a b extR extL t (mirrorCfg a b c) i =
        flipState (segRun a b extL extR t c (a + b - i)) := by
  intro t ht
  induction t with
  | zero => intro i _ _; rfl
  | succ t ih =>
    intro i hi1 hi2
    have hprev := ih (by omega)
    set j := a + b - i
    have hj1 : a ≤ j := by omega
    have hj2 : j ≤ b := by omega
    have hdj := hdom t (by omega) j hj1 hj2
    dsimp only at hdj
    set s := segRun a b extL extR t c
    set inp := (if j = a then extL t else (s (j - 1)).2.2,
                (s j).2.1,
                if j = b then extR t else (s (j + 1)).1)
    obtain ⟨y, hy⟩ : ∃ y, fsPartialNQ inp = some y := Option.isSome_iff_exists.mp hdj.1
    have hflip := fsPartialNQ_flip hy hdj.2
    have hinp_eq : (if i =
      a then extR t else (segRun a b extR extL t (mirrorCfg a b c) (i - 1)).2.2,
        (segRun a b extR extL t (mirrorCfg a b c) i).2.1,
        if i = b then extL t else (segRun a b extR extL t (mirrorCfg a b c) (i + 1)).1) =
        flipState inp := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · dsimp only [flipState, inp]
        by_cases hia : i = a
        · have hjb : j = b := by omega
          simp [hia, hjb]
        · have hjb : j ≠ b := by omega
          simp only [hia, hjb, ↓reduceIte, hprev (i - 1) (by omega) (by omega), flipState]
          have hidx : a + b - (i - 1) = j + 1 := by omega
          rw [hidx]
      · dsimp only [flipState, inp]
        rw [hprev i hi1 hi2]; rfl
      · dsimp only [flipState, inp]
        by_cases hib : i = b
        · have hja : j = a := by omega
          simp [hib, hja]
        · have hja : j ≠ a := by omega
          simp only [hib, hja, ↓reduceIte, hprev (i + 1) (by omega) (by omega), flipState]
          have hidx : a + b - (i + 1) = j - 1 := by omega
          rw [hidx]
    simp only [segRun, segStep, hi1, hi2, hj1, hj2, and_self, ↓reduceIte]
    rw [hinp_eq, fsPermNQ_of_some hflip, fsPermNQ_of_some hy]

/-- Incoming signal arriving at the passive wall end `b` of a length-`d` wave at step `t`
(`0 ≤ t < 3 * d`). -/
@[expose] def wallIn : ℕ → ℕ → Sig5
  | 0, _ => .dot
  | 1, t => if t = 0 then .fast else if t = 2 then .fire else .dot
  | d + 2, t =>
    let n := d + 2
    let q := n / 2
    if t = n - 1 then .fast
    else if n % 2 = 0 then
      if 3 * q ≤ t then wallIn q (t - 3 * q) else .dot
    else
      if 3 * q + 3 ≤ t then wallIn q (t - (3 * q + 3)) else .dot
termination_by d _ => d

/-- Incoming signal arriving at the initiating general end `a` of a length-`d` wave at step `t`
(`0 ≤ t < 3 * d`). -/
@[expose] def genIn : ℕ → ℕ → Sig5
  | 0, _ => .dot
  | 1, t => if t = 1 then .fast else .dot
  | d + 2, t =>
    let n := d + 2
    let q := n / 2
    if n % 2 = 0 then
      if 3 * q ≤ t then wallIn q (t - 3 * q) else .dot
    else
      if 3 * q + 3 ≤ t then wallIn q (t - (3 * q + 3)) else .dot

/-- Endpoint type of a wave segment: single-sided general/wall or double-sided general/wall. -/
inductive EndKind where
  | singleL (t : TagLR)
  | doubleB (t : TagB)
  deriving DecidableEq

/-- Return `true` iff the firing-squad endpoint kind is a double-boundary endpoint. -/
@[expose] def EndKind.isDouble : EndKind → Bool
  | .singleL _ => false
  | .doubleB _ => true

/-- Flip the left/right orientation of a firing-squad endpoint kind. -/
@[expose] def EndKind.flip : EndKind → EndKind
  | .singleL t => .singleL t
  | .doubleB .r => .doubleB .l
  | .doubleB .l => .doubleB .r

/-- Initial configuration of a right-going wave on `[a, a + d]` (`d ≥ 1`). -/
@[expose] def WaveRInit (a : ℤ) (d : ℕ) (lk rk : EndKind)
    (c : ℤ → Sig5 × CellNQ × Sig5) : Prop :=
  (match lk with
   | .singleL t => (c a).2.1 = .GR1 t ∧ (c a).2.2 = .fast
   | .doubleB t => c a = (.fast, .GB1 t, .fast)) ∧
  (∀ i : ℤ, a < i → i < a + d → c i = (.dot, .S, .dot)) ∧
  (match rk with
   | .singleL t => (c (a + d)).1 = .dot ∧ (c (a + d)).2.1 = .WL t
   | .doubleB t => c (a + d) = (.dot, .WB t, .dot))

/-- Initial configuration of a left-going wave on `[a, a + d]` (`d ≥ 1`). -/
@[expose] def WaveLInit (a : ℤ) (d : ℕ) (lk rk : EndKind)
    (c : ℤ → Sig5 × CellNQ × Sig5) : Prop :=
  (match lk with
   | .singleL t => (c a).2.1 = .WR t ∧ (c a).2.2 = .dot
   | .doubleB t => c a = (.dot, .WB t, .dot)) ∧
  (∀ i : ℤ, a < i → i < a + d → c i = (.dot, .S, .dot)) ∧
  (match rk with
   | .singleL t => (c (a + d)).1 = .fast ∧ (c (a + d)).2.1 = .GL1 t
   | .doubleB t => c (a + d) = (.fast, .GB1 t, .fast))

theorem waveRInit_mirror_of_waveLInit {a : ℤ} {d : ℕ} {lk rk : EndKind}
    {c : ℤ → Sig5 × CellNQ × Sig5} (h : WaveLInit a d lk rk c) :
    WaveRInit a d rk.flip lk.flip (mirrorCfg a (a + d) c) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold mirrorCfg flipState
    have heq : a + (a + (d : ℤ)) - a = a + d := by omega
    rw [heq]
    rcases rk with u | u
    · simp only [EndKind.flip, h.2.2.1, h.2.2.2, flipCell, and_self]
    · cases u <;> simp [EndKind.flip, h.2.2, flipCell]
  · intro i hi1 hi2
    unfold mirrorCfg flipState
    rw [h.2.1 (a + (a + d) - i) (by omega) (by omega)]; rfl
  · unfold mirrorCfg flipState
    have heq : a + (a + (d : ℤ)) - (a + d) = a := by omega
    rw [heq]
    rcases lk with u | u
    · simp only [EndKind.flip, h.1.1, h.1.2, flipCell, and_self]
    · cases u <;> simp [EndKind.flip, h.1, flipCell]
theorem OneDimRCA.step_def {Q : Type} (A : OneDimRCA Q) (c : ℤ → Q) :
    A.step c = fun i => A.loc (fun j => c (i + j.val - A.radius)) := rfl

theorem OneDimRCA.invStep_def {Q : Type} (A : OneDimRCA Q) (c : ℤ → Q) :
    A.invStep c = fun i => A.invLoc (fun j => c (i + j.val - A.radius)) := rfl

theorem repeatPat_def {Q : Type} (P : List Q) (default : Q) :
    repeatPat P default = fun i : ℤ =>
      if P.length = 0 then default else P.getD (i % P.length).toNat default := rfl

theorem pcaSwap_def {L C : Type} (c : ℤ → L × C × L) :
    pcaSwap c = fun i => ((c (i - 1)).2.2, (c i).2.1, (c (i + 1)).1) := rfl

theorem CellNQ.isFiring_FSolo : CellNQ.FSolo.isFiring = true := rfl

theorem CellNQ.isFiring_S : CellNQ.S.isFiring = false := rfl

theorem fsClassify_def (s : Sig5 × Option CellNQ × Sig5) :
    fsClassify s = match s.2.1 with
      | none => .quiescent
      | some c => if c.isFiring then .firing else .active := rfl

theorem flipState_def (s : Sig5 × CellNQ × Sig5) :
    flipState s = (s.2.2, flipCell s.2.1, s.1) := rfl

theorem fsPartialNQ_dot_S_dot : fsPartialNQ (.dot, .S, .dot) = some (.dot, .S, .dot) := rfl

theorem fsPartialNQ_fast_S_dot : fsPartialNQ (.fast, .S, .dot) = some (.dot, .S, .fast) := rfl

theorem fsPartialNQ_dot_S_fast : fsPartialNQ (.dot, .S, .fast) = some (.fast, .S, .dot) := rfl

theorem fsPartialNQ_slow_S_dot : fsPartialNQ (.slow, .S, .dot) = some (.dot, .SR1, .dot) := rfl

theorem fsPartialNQ_slow_S_fast :
    fsPartialNQ (.slow, .S, .fast) = some (.fast, .GB1 .r, .fast) := rfl

theorem fsPartialNQ_par_S_dot :
    fsPartialNQ (.par, .S, .dot) = some (.dot, .GR1 .p, .fast) := rfl

theorem fsPartialNQ_dot_SR1_dot : fsPartialNQ (.dot, .SR1, .dot) = some (.dot, .SR2, .dot) := rfl

theorem fsPartialNQ_dot_SR2_dot : fsPartialNQ (.dot, .SR2, .dot) = some (.dot, .S, .slow) := rfl

theorem fsPartialNQ_dot_SR2_fast :
    fsPartialNQ (.dot, .SR2, .fast) = some (.dot, .OSR, .par) := rfl

theorem fsPartialNQ_dot_OSR_dot :
    fsPartialNQ (.dot, .OSR, .dot) = some (.fast, .GL1 .o, .dot) := rfl

theorem segStep_def (a b : ℤ) (extL extR : Sig5) (c : ℤ → Sig5 × CellNQ × Sig5) :
    segStep a b extL extR c = fun i =>
      if a ≤ i ∧ i ≤ b then
        fsPermNQ (if i = a then extL else (c (i - 1)).2.2,
                  (c i).2.1,
                  if i = b then extR else (c (i + 1)).1)
      else c i := rfl

theorem segRun_zero (a b : ℤ) (extL extR : ℕ → Sig5) (c : ℤ → Sig5 × CellNQ × Sig5) :
    segRun a b extL extR 0 c = c := rfl

theorem segRun_succ (a b : ℤ) (extL extR : ℕ → Sig5) (t : ℕ) (c : ℤ → Sig5 × CellNQ × Sig5) :
    segRun a b extL extR (t + 1) c =
      segStep a b (extL t) (extR t) (segRun a b extL extR t c) := rfl

theorem mirrorCfg_def (a b : ℤ) (c : ℤ → Sig5 × CellNQ × Sig5) :
    mirrorCfg a b c = fun i => flipState (c (a + b - i)) := rfl

theorem wallIn_zero (t : ℕ) : wallIn 0 t = .dot := by rw [wallIn]

theorem wallIn_one (t : ℕ) :
    wallIn 1 t = (if t = 0 then .fast else if t = 2 then .fire else .dot) := by rw [wallIn]

theorem wallIn_add_two (d t : ℕ) :
    wallIn (d + 2) t =
      let n := d + 2
      let q := n / 2
      if t = n - 1 then .fast
      else if n % 2 = 0 then
        if 3 * q ≤ t then wallIn q (t - 3 * q) else .dot
      else
        if 3 * q + 3 ≤ t then wallIn q (t - (3 * q + 3)) else .dot := by
  rw [wallIn]

theorem wallIn_add_two_zero (d : ℕ) : wallIn (d + 2) 0 = .dot := by
  rw [wallIn_add_two]
  dsimp only
  split_ifs <;> first | rfl | omega

theorem genIn_zero (t : ℕ) : genIn 0 t = .dot := rfl

theorem genIn_one (t : ℕ) : genIn 1 t = (if t = 1 then .fast else .dot) := rfl

theorem genIn_add_two (d t : ℕ) :
    genIn (d + 2) t =
      let n := d + 2
      let q := n / 2
      if n % 2 = 0 then
        if 3 * q ≤ t then wallIn q (t - 3 * q) else .dot
      else
        if 3 * q + 3 ≤ t then wallIn q (t - (3 * q + 3)) else .dot := rfl

theorem EndKind.isDouble_singleL (t : TagLR) : (EndKind.singleL t).isDouble = false := rfl

theorem EndKind.isDouble_doubleB (t : TagB) : (EndKind.doubleB t).isDouble = true := rfl

theorem EndKind.flip_singleL (t : TagLR) : (EndKind.singleL t).flip = .singleL t := rfl

theorem EndKind.flip_doubleB_r : (EndKind.doubleB .r).flip = .doubleB .l := rfl

theorem EndKind.flip_doubleB_l : (EndKind.doubleB .l).flip = .doubleB .r := rfl

theorem EndKind.isDouble_flip (k : EndKind) : k.flip.isDouble = k.isDouble := by
  cases k with
  | singleL _ => rfl
  | doubleB t => cases t <;> rfl

end Papers.arxiv_2112_11607
