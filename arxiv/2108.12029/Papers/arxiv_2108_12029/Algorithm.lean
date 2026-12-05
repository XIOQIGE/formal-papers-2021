module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Renegar, Song Zhou, "A Different
   Perspective On The Stochastic Convex Feasibility Problem", arXiv:2108.12029,
   https://arxiv.org/abs/2108.12029. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.PolyakStepsize
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Function.AEMeasurableSequence

/-!
# Stochastic Convex Feasibility Problem and Polyak Feasibility Algorithms

This module formalizes the stochastic convex feasibility problem setup and the minibatch Polyak
feasibility algorithms `PolyakFM` and `confidentPFM` from Renegar and Zhou ("A Different
Perspective On The Stochastic Convex Feasibility Problem", `arXiv:2108.12029`), under standard
Lean axioms.

Given a family of constraint functions `f : Ω → E → ℝ` indexed by a sample space `(Ω, P)`, the
feasible region is `feasibleSet f = { x | ∀ ω, f ω x ≤ 0 }`, and for `x : E` and `ε : ℝ`, the
`ε`-sublevel event is `sublevelSet f x ε = { ω | f ω x ≤ ε }`. At each iteration, given a
minibatch `w : Fin L → Ω` (`1 ≤ L`), a canonical measurable index `batchMaxIdx f hL w x` attains
the sample maximum `batchMaxVal f hL w x`, and `polyakFMStep` takes a unit-relaxation Polyak
subgradient step toward target `0` whenever `0 < batchMaxVal f hL w x`.

## Main declarations

* `Papers.arxiv_2108_12029.feasibleSet`, `Papers.arxiv_2108_12029.convex_feasibleSet`,
  `Papers.arxiv_2108_12029.isClosed_feasibleSet`: feasible region and its convexity and
  closedness properties.
* `Papers.arxiv_2108_12029.sublevelSet`, `Papers.arxiv_2108_12029.sublevelSet_mono`,
  `Papers.arxiv_2108_12029.measurableSet_sublevelSet`: `ε`-sublevel sample events.
* `Papers.arxiv_2108_12029.batchMaxIdx`, `Papers.arxiv_2108_12029.batchMaxVal`,
  `Papers.arxiv_2108_12029.le_batchMaxVal`, `Papers.arxiv_2108_12029.batchMaxVal_le_iff`,
  `Papers.arxiv_2108_12029.lt_batchMaxVal_iff`,
  `Papers.arxiv_2108_12029.measurable_batchMaxIdx`,
  `Papers.arxiv_2108_12029.measurable_batchMaxVal`,
  `Papers.arxiv_2108_12029.measurable_batchMaxVal_prod`,
  `Papers.arxiv_2108_12029.prob_batchMaxVal_le`: canonical measurable minibatch argmax,
  sample-maximum value, joint measurability, and i.i.d. product-measure identity.
* `Papers.arxiv_2108_12029.polyakFMStep`, `Papers.arxiv_2108_12029.polyakFMStep_of_nonpos`,
  `Papers.arxiv_2108_12029.polyakFMStep_of_pos`,
  `Papers.arxiv_2108_12029.measurable_polyakFMStep`: single-step minibatch Polyak update.
* `Papers.arxiv_2108_12029.generalPolyakFMIter`,
  `Papers.arxiv_2108_12029.generalPolyakFMEps`,
  `Papers.arxiv_2108_12029.generalPolyakFMIter_eq_of_eq_lt`,
  `Papers.arxiv_2108_12029.measurable_generalPolyakFMIter`,
  `Papers.arxiv_2108_12029.measurable_generalPolyakFMEps`: general variable-batch trajectories.
* `Papers.arxiv_2108_12029.polyakFMIter`, `Papers.arxiv_2108_12029.polyakFMEps`,
  `Papers.arxiv_2108_12029.polyakFMMeasure`,
  `Papers.arxiv_2108_12029.confidentBatchSize`,
  `Papers.arxiv_2108_12029.confidentBatchSize_pos`,
  `Papers.arxiv_2108_12029.confidentPFMIter`, `Papers.arxiv_2108_12029.confidentPFMEps`,
  `Papers.arxiv_2108_12029.confidentPFMMeasure`: specializations for `PolyakFM` and
  `confidentPFM` together with their infinite product probability measures.

## Source correspondence

Read against `stochastic_convex_feasibility.tex`:

* Section 2 (``): `feasibleSet`, `sublevelSet`, `batchMaxIdx`, `batchMaxVal`,
  `polyakFMStep`, `polyakFMIter`, `polyakFMEps`, `polyakFMMeasure`.
* Section 4 (``): `confidentBatchSize`, `confidentBatchSize_pos`,
  `confidentPFMIter`, `confidentPFMEps`, `confidentPFMMeasure`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2108_12029

/-! ### Feasible set and sublevel sample events -/

section Sets

variable {Ω E : Type*}

/-- The feasible set `{ x | ∀ ω, f ω x ≤ 0 }` of a stochastic convex feasibility problem. -/
def feasibleSet (f : Ω → E → ℝ) : Set E :=
  { x | ∀ ω, f ω x ≤ 0 }

/-- Defining formula for `feasibleSet`. -/
theorem feasibleSet_def (f : Ω → E → ℝ) :
    feasibleSet f = { x | ∀ ω, f ω x ≤ 0 } := rfl

/-- Membership characterization for `feasibleSet`. -/
@[simp, grind =] theorem mem_feasibleSet_iff (f : Ω → E → ℝ) (x : E) :
    x ∈ feasibleSet f ↔ ∀ ω, f ω x ≤ 0 := Iff.rfl

/-- The feasible set is convex whenever every constraint function `f ω` is convex on `Set.univ`. -/
theorem convex_feasibleSet [AddCommMonoid E] [Module ℝ E] {f : Ω → E → ℝ}
    (hf : ∀ ω, ConvexOn ℝ Set.univ (f ω)) : Convex ℝ (feasibleSet f) := by
  have hEq : feasibleSet f = ⋂ ω : Ω, { x ∈ (Set.univ : Set E) | f ω x ≤ 0 } := by
    ext x
    simp
  rw [hEq]
  exact convex_iInter fun ω ↦ (hf ω).convex_le 0

/-- The feasible set is closed whenever every constraint function `f ω` is continuous. -/
theorem isClosed_feasibleSet [TopologicalSpace E] {f : Ω → E → ℝ}
    (hf : ∀ ω, Continuous (f ω)) : IsClosed (feasibleSet f) := by
  have hEq : feasibleSet f = ⋂ ω : Ω, (f ω) ⁻¹' Set.Iic 0 := by
    ext x
    simp
  rw [hEq]
  exact isClosed_iInter fun ω ↦ isClosed_Iic.preimage (hf ω)

/-- The `ε`-sublevel sample event `{ ω | f ω x ≤ ε }` at query point `x`. -/
def sublevelSet (f : Ω → E → ℝ) (x : E) (ε : ℝ) : Set Ω :=
  { ω | f ω x ≤ ε }

/-- Defining formula for `sublevelSet`. -/
theorem sublevelSet_def (f : Ω → E → ℝ) (x : E) (ε : ℝ) :
    sublevelSet f x ε = { ω | f ω x ≤ ε } := rfl

/-- Membership characterization for `sublevelSet`. -/
@[simp, grind =] theorem mem_sublevelSet_iff (f : Ω → E → ℝ) (x : E) (ε : ℝ) (ω : Ω) :
    ω ∈ sublevelSet f x ε ↔ f ω x ≤ ε := Iff.rfl

/-- Monotonicity of `sublevelSet f x` in the level parameter `ε`. -/
theorem sublevelSet_mono (f : Ω → E → ℝ) (x : E) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    sublevelSet f x ε₁ ⊆ sublevelSet f x ε₂ :=
  fun _ hω ↦ hω.trans hε

/-- Measurability of `sublevelSet f x ε` when `ω ↦ f ω x` is measurable. -/
theorem measurableSet_sublevelSet [MeasurableSpace Ω] {f : Ω → E → ℝ} {x : E}
    (hf : Measurable (fun ω ↦ f ω x)) (ε : ℝ) :
    MeasurableSet (sublevelSet f x ε) :=
  measurableSet_le hf measurable_const

end Sets

/-! ### Canonical measurable minibatch argmax and sample maximum -/

section BatchMax

variable {Ω E : Type*}

/-- Canonical deterministic index in `Fin L` attaining the maximum of `ℓ ↦ f (w ℓ) x` over a
nonempty minibatch (`1 ≤ L`), defined by structural recursion on `L`. -/
def batchMaxIdx (f : Ω → E → ℝ) :
    {L : ℕ} → 1 ≤ L → (Fin L → Ω) → E → Fin L
  | 0, hL, _, _ => absurd hL (by omega)
  | 1, _, _, _ => 0
  | n + 2, _, w, x => by
    classical
    exact if f (w (batchMaxIdx f (Nat.succ_pos n)
        (fun i : Fin (n + 1) ↦ w i.castSucc) x).castSucc) x <
        f (w (Fin.last (n + 1))) x then
      Fin.last (n + 1)
    else
      (batchMaxIdx f (Nat.succ_pos n)
        (fun i : Fin (n + 1) ↦ w i.castSucc) x).castSucc

/-- Defining formula for `batchMaxIdx`. -/
theorem batchMaxIdx_def (f : Ω → E → ℝ) :
    ∀ {L : ℕ} (hL : 1 ≤ L) (w : Fin L → Ω) (x : E),
      batchMaxIdx f hL w x =
        match L, hL, w with
        | 0, hL, _ => absurd hL (by omega)
        | 1, _, _ => 0
        | n + 2, _, w => by
          classical
          exact if f (w (batchMaxIdx f (Nat.succ_pos n)
              (fun i : Fin (n + 1) ↦ w i.castSucc) x).castSucc) x <
              f (w (Fin.last (n + 1))) x then
            Fin.last (n + 1)
          else
            (batchMaxIdx f (Nat.succ_pos n)
              (fun i : Fin (n + 1) ↦ w i.castSucc) x).castSucc
  | 0, hL, _, _ => absurd hL (by omega)
  | 1, _, _, _ => rfl
  | n + 2, _, w, x => by
    classical
    rfl

/-- Simplification of `batchMaxIdx` on a singleton minibatch (`L = 1`). -/
@[simp, grind =] theorem batchMaxIdx_one (f : Ω → E → ℝ) (hL : 1 ≤ 1)
    (w : Fin 1 → Ω) (x : E) :
    batchMaxIdx f hL w x = 0 := rfl

private lemma batchMaxIdx_add_two (f : Ω → E → ℝ) {n : ℕ} (hL : 1 ≤ n + 2)
    (w : Fin (n + 2) → Ω) (x : E) :
    batchMaxIdx f hL w x = by
      classical
      exact if f (w (batchMaxIdx f (Nat.succ_pos n)
          (fun i : Fin (n + 1) ↦ w i.castSucc) x).castSucc) x <
          f (w (Fin.last (n + 1))) x then
        Fin.last (n + 1)
      else
        (batchMaxIdx f (Nat.succ_pos n)
          (fun i : Fin (n + 1) ↦ w i.castSucc) x).castSucc := by
  classical
  rfl

/-- Sample maximum `f (w (batchMaxIdx f hL w x)) x` across a minibatch `w : Fin L → Ω`. -/
def batchMaxVal (f : Ω → E → ℝ) {L : ℕ} (hL : 1 ≤ L) (w : Fin L → Ω) (x : E) : ℝ :=
  f (w (batchMaxIdx f hL w x)) x

/-- Defining formula for `batchMaxVal`. -/
theorem batchMaxVal_def (f : Ω → E → ℝ) {L : ℕ} (hL : 1 ≤ L) (w : Fin L → Ω) (x : E) :
    batchMaxVal f hL w x = f (w (batchMaxIdx f hL w x)) x := rfl

/-- Every sample value `f (w ℓ) x` in the minibatch is bounded above by `batchMaxVal f hL w x`. -/
theorem le_batchMaxVal (f : Ω → E → ℝ) {L : ℕ} (hL : 1 ≤ L) (w : Fin L → Ω) (x : E)
    (ℓ : Fin L) : f (w ℓ) x ≤ batchMaxVal f hL w x := by
  induction L with
  | zero => exact absurd hL (by omega)
  | succ n ih =>
    cases n with
    | zero =>
      have h0 : ℓ = 0 := Fin.eq_zero ℓ
      subst h0
      simp [batchMaxVal_def]
    | succ m =>
      classical
      rw [batchMaxVal_def, batchMaxIdx_add_two]
      rcases Fin.eq_castSucc_or_eq_last ℓ with ⟨i, rfl⟩ | rfl
      · have hih : f (w i.castSucc) x ≤
            f (w (batchMaxIdx f (Nat.succ_pos m)
              (fun j : Fin (m + 1) ↦ w j.castSucc) x).castSucc) x :=
          ih (Nat.succ_pos m) (fun j : Fin (m + 1) ↦ w j.castSucc) i
        split_ifs with hlt
        · exact hih.trans hlt.le
        · exact hih
      · split_ifs with hlt
        · exact le_rfl
        · exact not_lt.1 hlt

/-- Universal characterization of `batchMaxVal f hL w x ≤ c`. -/
@[simp, grind =] theorem batchMaxVal_le_iff (f : Ω → E → ℝ) {L : ℕ} (hL : 1 ≤ L)
    (w : Fin L → Ω) (x : E) (c : ℝ) :
    batchMaxVal f hL w x ≤ c ↔ ∀ ℓ : Fin L, f (w ℓ) x ≤ c :=
  ⟨fun h ℓ ↦ (le_batchMaxVal f hL w x ℓ).trans h, fun h ↦ h (batchMaxIdx f hL w x)⟩

/-- Existential characterization of `c < batchMaxVal f hL w x`. -/
@[simp, grind =] theorem lt_batchMaxVal_iff (f : Ω → E → ℝ) {L : ℕ} (hL : 1 ≤ L)
    (w : Fin L → Ω) (x : E) (c : ℝ) :
    c < batchMaxVal f hL w x ↔ ∃ ℓ : Fin L, c < f (w ℓ) x :=
  ⟨fun h ↦ ⟨batchMaxIdx f hL w x, h⟩, fun ⟨ℓ, hℓ⟩ ↦ hℓ.trans_le (le_batchMaxVal f hL w x ℓ)⟩

private lemma measurable_batchMaxIdx_and_val {α : Type*} [MeasurableSpace α]
    (f : Ω → E → ℝ) {L : ℕ} (hL : 1 ≤ L) (w : α → Fin L → Ω) (x : α → E)
    (hwx : ∀ ℓ : Fin L, Measurable (fun a ↦ f (w a ℓ) (x a))) :
    Measurable (fun a ↦ batchMaxIdx f hL (w a) (x a)) ∧
      Measurable (fun a ↦ batchMaxVal f hL (w a) (x a)) := by
  induction L with
  | zero => exact absurd hL (by omega)
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨measurable_const, ?_⟩
      simpa [batchMaxVal_def] using hwx 0
    | succ m =>
      classical
      obtain ⟨hprev_idx, hprev_val⟩ := ih (Nat.succ_pos m)
        (fun a i ↦ w a i.castSucc) (fun ℓ ↦ hwx ℓ.castSucc)
      have hlast : Measurable (fun a ↦ f (w a (Fin.last (m + 1))) (x a)) :=
        hwx (Fin.last (m + 1))
      have hprev_val' : Measurable (fun a ↦
          f (w a (batchMaxIdx f (Nat.succ_pos m)
            (fun i : Fin (m + 1) ↦ w a i.castSucc) (x a)).castSucc) (x a)) :=
        hprev_val
      have hcond : MeasurableSet { a |
          f (w a (batchMaxIdx f (Nat.succ_pos m)
            (fun i : Fin (m + 1) ↦ w a i.castSucc) (x a)).castSucc) (x a) <
          f (w a (Fin.last (m + 1))) (x a) } :=
        measurableSet_lt hprev_val' hlast
      have hidx : Measurable (fun a ↦ batchMaxIdx f hL (w a) (x a)) := by
        simp_rw [batchMaxIdx_add_two]
        exact Measurable.ite hcond measurable_const (measurable_from_top.comp hprev_idx)
      refine ⟨hidx, ?_⟩
      have hval_eq : (fun a ↦ batchMaxVal f hL (w a) (x a)) = fun a ↦
          if f (w a (batchMaxIdx f (Nat.succ_pos m)
              (fun i : Fin (m + 1) ↦ w a i.castSucc) (x a)).castSucc) (x a) <
              f (w a (Fin.last (m + 1))) (x a) then
            f (w a (Fin.last (m + 1))) (x a)
          else
            f (w a (batchMaxIdx f (Nat.succ_pos m)
              (fun i : Fin (m + 1) ↦ w a i.castSucc) (x a)).castSucc) (x a) := by
        ext a
        rw [batchMaxVal_def, batchMaxIdx_add_two]
        split_ifs <;> rfl
      rw [hval_eq]
      exact Measurable.ite hcond hlast hprev_val'

private lemma measurable_eval_idx {α β : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace β] {L : ℕ}
    {h : Ω → E → β} (hh : Measurable (Function.uncurry h))
    {w : α → Fin L → Ω} (hw : Measurable w)
    {idx : α → Fin L} (hidx : Measurable idx)
    {x : α → E} (hx : Measurable x) :
    Measurable (fun a ↦ h (w a (idx a)) (x a)) := by
  have hw_idx : Measurable (fun a ↦ w a (idx a)) := by
    intro s hs
    have hpre : (fun a ↦ w a (idx a)) ⁻¹' s =
        ⋃ ℓ : Fin L, (idx ⁻¹' {ℓ}) ∩ ((fun a ↦ w a ℓ) ⁻¹' s) := by
      ext a
      simp
    rw [hpre]
    exact MeasurableSet.iUnion fun ℓ ↦
      (hidx (measurableSet_singleton ℓ)).inter (((measurable_pi_apply ℓ).comp hw) hs)
  exact hh.comp (hw_idx.prodMk hx)

/-- Joint measurability of `(w, x) ↦ batchMaxIdx f hL w x` when `Function.uncurry f` is
measurable. -/
theorem measurable_batchMaxIdx [MeasurableSpace Ω] [MeasurableSpace E]
    {f : Ω → E → ℝ} {L : ℕ} (hL : 1 ≤ L) (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : (Fin L → Ω) × E ↦ batchMaxIdx f hL p.1 p.2) :=
  (measurable_batchMaxIdx_and_val f hL Prod.fst Prod.snd fun ℓ ↦
    hf.comp (f := fun p : (Fin L → Ω) × E ↦ (p.1 ℓ, p.2))
      (((measurable_pi_apply ℓ).comp measurable_fst).prodMk measurable_snd)).1

/-- Measurability of `x ↦ batchMaxIdx f hL w x` for fixed `w` when each `f ω` is measurable. -/
theorem measurable_batchMaxIdx_right [MeasurableSpace E]
    {f : Ω → E → ℝ} {L : ℕ} (hL : 1 ≤ L) (w : Fin L → Ω)
    (hf : ∀ ω, Measurable (fun y ↦ f ω y)) :
    Measurable (fun x ↦ batchMaxIdx f hL w x) :=
  (measurable_batchMaxIdx_and_val f hL (fun _ ↦ w) id fun ℓ ↦ hf (w ℓ)).1

/-- Measurability of `w ↦ batchMaxIdx f hL w x` for fixed `x` when `ω ↦ f ω x` is measurable. -/
theorem measurable_batchMaxIdx_left [MeasurableSpace Ω]
    {f : Ω → E → ℝ} {L : ℕ} (hL : 1 ≤ L) (x : E)
    (hf : Measurable (fun ω ↦ f ω x)) :
    Measurable (fun w ↦ batchMaxIdx f hL w x) :=
  (measurable_batchMaxIdx_and_val f hL id (fun _ ↦ x) fun ℓ ↦
    hf.comp (measurable_pi_apply ℓ)).1

/-- Measurability of `w ↦ batchMaxVal f hL w x` for fixed `x` when `ω ↦ f ω x` is measurable. -/
theorem measurable_batchMaxVal [MeasurableSpace Ω]
    {f : Ω → E → ℝ} {L : ℕ} (hL : 1 ≤ L) (x : E)
    (hf : Measurable (fun ω ↦ f ω x)) :
    Measurable (fun w ↦ batchMaxVal f hL w x) :=
  (measurable_batchMaxIdx_and_val f hL id (fun _ ↦ x) fun ℓ ↦
    hf.comp (measurable_pi_apply ℓ)).2

/-- Joint measurability of `(w, x) ↦ batchMaxVal f hL w x` when `Function.uncurry f` is
measurable. -/
theorem measurable_batchMaxVal_prod [MeasurableSpace Ω] [MeasurableSpace E]
    {f : Ω → E → ℝ} {L : ℕ} (hL : 1 ≤ L) (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : (Fin L → Ω) × E ↦ batchMaxVal f hL p.1 p.2) :=
  (measurable_batchMaxIdx_and_val f hL Prod.fst Prod.snd fun ℓ ↦
    hf.comp (f := fun p : (Fin L → Ω) × E ↦ (p.1 ℓ, p.2))
      (((measurable_pi_apply ℓ).comp measurable_fst).prodMk measurable_snd)).2

/-- Measurability of `x ↦ batchMaxVal f hL w x` for fixed `w` when each `f ω` is measurable. -/
theorem measurable_batchMaxVal_right [MeasurableSpace E]
    {f : Ω → E → ℝ} {L : ℕ} (hL : 1 ≤ L) (w : Fin L → Ω)
    (hf : ∀ ω, Measurable (fun y ↦ f ω y)) :
    Measurable (fun x ↦ batchMaxVal f hL w x) :=
  (measurable_batchMaxIdx_and_val f hL (fun _ ↦ w) id fun ℓ ↦ hf (w ℓ)).2

/-- Measurability of `{ w | batchMaxVal f hL w x ≤ c }` under the product `σ`-algebra on
`Fin L → Ω`. -/
theorem measurableSet_batchMaxVal_le [MeasurableSpace Ω]
    {f : Ω → E → ℝ} {L : ℕ} (hL : 1 ≤ L) (x : E) (c : ℝ)
    (hf : Measurable (fun ω ↦ f ω x)) :
    MeasurableSet { w : Fin L → Ω | batchMaxVal f hL w x ≤ c } :=
  measurableSet_le (measurable_batchMaxVal hL x hf) measurable_const

/-- Under the i.i.d. product probability measure on `Fin L → Ω`, the event
`batchMaxVal f hL w x ≤ c` has probability `(P.real (sublevelSet f x c)) ^ L`. -/
theorem prob_batchMaxVal_le [MeasurableSpace Ω] (f : Ω → E → ℝ)
    {L : ℕ} (hL : 1 ≤ L) (P : Measure Ω) [IsProbabilityMeasure P] (x : E) (c : ℝ) :
    (Measure.pi (fun _ : Fin L ↦ P)).real { w | batchMaxVal f hL w x ≤ c } =
      (P.real (sublevelSet f x c)) ^ L := by
  have hset : { w : Fin L → Ω | batchMaxVal f hL w x ≤ c } =
      Set.pi Set.univ (fun _ : Fin L ↦ sublevelSet f x c) := by
    ext w
    simp [batchMaxVal_le_iff, sublevelSet_def]
  rw [hset, measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.toReal_pow, measureReal_def]

/-- Under the i.i.d. product probability measure on `Fin L → Ω`, the event
`c < batchMaxVal f hL w x` has probability `1 - (P.real (sublevelSet f x c)) ^ L`. -/
theorem prob_lt_batchMaxVal [MeasurableSpace Ω] {f : Ω → E → ℝ}
    {L : ℕ} (hL : 1 ≤ L) (P : Measure Ω) [IsProbabilityMeasure P] (x : E) (c : ℝ)
    (hf : Measurable (fun ω ↦ f ω x)) :
    (Measure.pi (fun _ : Fin L ↦ P)).real { w | c < batchMaxVal f hL w x } =
      1 - (P.real (sublevelSet f x c)) ^ L := by
  have hcompl : { w : Fin L → Ω | c < batchMaxVal f hL w x } =
      { w : Fin L → Ω | batchMaxVal f hL w x ≤ c }ᶜ := by
    ext w
    simp [not_le]
  have huniv : (Measure.pi (fun _ : Fin L ↦ P)).real Set.univ = 1 := by
    simp [measureReal_def]
  rw [hcompl, measureReal_compl (measurableSet_batchMaxVal_le hL x c hf), huniv,
    prob_batchMaxVal_le]

end BatchMax

/-! ### Single-step Polyak feasibility update -/

section PolyakFMStep

variable {Ω E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Single-step minibatch Polyak feasibility update: leaves `x` unchanged when
`batchMaxVal f hL w x ≤ 0`, and otherwise applies `TauCeti.polyakStep 1 0` along the selected
maximizing constraint `w (batchMaxIdx f hL w x)`. -/
def polyakFMStep (f : Ω → E → ℝ) (g : Ω → E → E) {L : ℕ} (hL : 1 ≤ L)
    (w : Fin L → Ω) (x : E) : E := by
  classical
  exact if batchMaxVal f hL w x ≤ 0 then x
    else TauCeti.polyakStep 1 0 (f (w (batchMaxIdx f hL w x)))
      (g (w (batchMaxIdx f hL w x)) x) x

/-- Defining formula for `polyakFMStep`. -/
theorem polyakFMStep_def (f : Ω → E → ℝ) (g : Ω → E → E) {L : ℕ} (hL : 1 ≤ L)
    (w : Fin L → Ω) (x : E) [Decidable (batchMaxVal f hL w x ≤ 0)] :
    polyakFMStep f g hL w x =
      if batchMaxVal f hL w x ≤ 0 then x
      else TauCeti.polyakStep 1 0 (f (w (batchMaxIdx f hL w x)))
        (g (w (batchMaxIdx f hL w x)) x) x := by
  unfold polyakFMStep
  congr

/-- When `batchMaxVal f hL w x ≤ 0`, `polyakFMStep` leaves `x` fixed. -/
@[simp, grind =] theorem polyakFMStep_of_nonpos (f : Ω → E → ℝ) (g : Ω → E → E) {L : ℕ}
    (hL : 1 ≤ L) (w : Fin L → Ω) (x : E) (h : batchMaxVal f hL w x ≤ 0) :
    polyakFMStep f g hL w x = x := by
  classical
  simp [polyakFMStep_def, h]

/-- When `0 < batchMaxVal f hL w x`, `polyakFMStep` performs a `TauCeti.polyakStep 1 0` update. -/
theorem polyakFMStep_of_pos (f : Ω → E → ℝ) (g : Ω → E → E) {L : ℕ}
    (hL : 1 ≤ L) (w : Fin L → Ω) (x : E) (h : 0 < batchMaxVal f hL w x) :
    polyakFMStep f g hL w x =
      TauCeti.polyakStep 1 0 (f (w (batchMaxIdx f hL w x)))
        (g (w (batchMaxIdx f hL w x)) x) x := by
  classical
  have hnot : ¬ batchMaxVal f hL w x ≤ 0 := not_le.2 h
  simp [polyakFMStep_def, hnot]

end PolyakFMStep

section PolyakFMStepMeasurable

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Joint measurability of `(w, x) ↦ polyakFMStep f g hL w x` on `(Fin L → Ω) × E` when
`Function.uncurry f` and `Function.uncurry g` are measurable. -/
theorem measurable_polyakFMStep {f : Ω → E → ℝ} {g : Ω → E → E} {L : ℕ} (hL : 1 ≤ L)
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun p : (Fin L → Ω) × E ↦ polyakFMStep f g hL p.1 p.2) := by
  classical
  have hidx : Measurable (fun p : (Fin L → Ω) × E ↦ batchMaxIdx f hL p.1 p.2) :=
    measurable_batchMaxIdx hL hf
  have hval : Measurable (fun p : (Fin L → Ω) × E ↦ batchMaxVal f hL p.1 p.2) :=
    measurable_batchMaxVal_prod hL hf
  have hgrad : Measurable (fun p : (Fin L → Ω) × E ↦
      g (p.1 (batchMaxIdx f hL p.1 p.2)) p.2) :=
    measurable_eval_idx hg measurable_fst hidx measurable_snd
  have hstep : Measurable (fun p : (Fin L → Ω) × E ↦
      TauCeti.polyakStep 1 0 (f (p.1 (batchMaxIdx f hL p.1 p.2)))
        (g (p.1 (batchMaxIdx f hL p.1 p.2)) p.2) p.2) := by
    have hstep_eq : (fun p : (Fin L → Ω) × E ↦
        TauCeti.polyakStep 1 0 (f (p.1 (batchMaxIdx f hL p.1 p.2)))
          (g (p.1 (batchMaxIdx f hL p.1 p.2)) p.2) p.2) = fun p ↦
        p.2 - (1 * (batchMaxVal f hL p.1 p.2 - 0) /
          ‖g (p.1 (batchMaxIdx f hL p.1 p.2)) p.2‖ ^ 2) •
          g (p.1 (batchMaxIdx f hL p.1 p.2)) p.2 := by
      ext p
      rfl
    rw [hstep_eq]
    exact measurable_snd.sub
      (((measurable_const.mul (hval.sub measurable_const)).div
        (hgrad.norm.pow_const 2)).smul hgrad)
  have hite_eq : (fun p : (Fin L → Ω) × E ↦ polyakFMStep f g hL p.1 p.2) = fun p ↦
      if batchMaxVal f hL p.1 p.2 ≤ 0 then p.2
      else TauCeti.polyakStep 1 0 (f (p.1 (batchMaxIdx f hL p.1 p.2)))
        (g (p.1 (batchMaxIdx f hL p.1 p.2)) p.2) p.2 := by
    ext p
    exact polyakFMStep_def f g hL p.1 p.2
  rw [hite_eq]
  exact Measurable.ite (measurableSet_le hval measurable_const) measurable_snd hstep

end PolyakFMStepMeasurable

/-! ### General variable-batch trajectory -/

section GeneralTrajectory

variable {Ω E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Variable-batch Polyak feasibility iterate sequence `x_m` driven by a sequence of batch
sizes `L : ℕ → ℕ` (`1 ≤ L m`) and sample minibatches `ωSeq m : Fin (L m) → Ω`. -/
def generalPolyakFMIter (f : Ω → E → ℝ) (g : Ω → E → E) (L : ℕ → ℕ) (hL : ∀ m, 1 ≤ L m)
    (x₀ : E) (ωSeq : (m : ℕ) → Fin (L m) → Ω) (m : ℕ) : E :=
  Nat.rec x₀ (fun k x ↦ polyakFMStep f g (hL k) (ωSeq k) x) m

/-- Defining formula for `generalPolyakFMIter`. -/
theorem generalPolyakFMIter_def (f : Ω → E → ℝ) (g : Ω → E → E) (L : ℕ → ℕ)
    (hL : ∀ m, 1 ≤ L m) (x₀ : E) (ωSeq : (m : ℕ) → Fin (L m) → Ω) (m : ℕ) :
    generalPolyakFMIter f g L hL x₀ ωSeq m =
      Nat.rec x₀ (fun k x ↦ polyakFMStep f g (hL k) (ωSeq k) x) m := rfl

/-- Initial iterate `generalPolyakFMIter ... 0 = x₀`. -/
@[simp, grind =] theorem generalPolyakFMIter_zero (f : Ω → E → ℝ) (g : Ω → E → E)
    (L : ℕ → ℕ) (hL : ∀ m, 1 ≤ L m) (x₀ : E) (ωSeq : (m : ℕ) → Fin (L m) → Ω) :
    generalPolyakFMIter f g L hL x₀ ωSeq 0 = x₀ := rfl

/-- One-step recurrence for `generalPolyakFMIter`. -/
@[simp, grind =] theorem generalPolyakFMIter_succ (f : Ω → E → ℝ) (g : Ω → E → E)
    (L : ℕ → ℕ) (hL : ∀ m, 1 ≤ L m) (x₀ : E) (ωSeq : (m : ℕ) → Fin (L m) → Ω) (m : ℕ) :
    generalPolyakFMIter f g L hL x₀ ωSeq (m + 1) =
      polyakFMStep f g (hL m) (ωSeq m) (generalPolyakFMIter f g L hL x₀ ωSeq m) := rfl

/-- Observed minibatch maximum `ε_m` at step `m` along `generalPolyakFMIter`. -/
def generalPolyakFMEps (f : Ω → E → ℝ) (g : Ω → E → E) (L : ℕ → ℕ) (hL : ∀ m, 1 ≤ L m)
    (x₀ : E) (ωSeq : (m : ℕ) → Fin (L m) → Ω) (m : ℕ) : ℝ :=
  batchMaxVal f (hL m) (ωSeq m) (generalPolyakFMIter f g L hL x₀ ωSeq m)

/-- Defining formula for `generalPolyakFMEps`. -/
theorem generalPolyakFMEps_def (f : Ω → E → ℝ) (g : Ω → E → E) (L : ℕ → ℕ)
    (hL : ∀ m, 1 ≤ L m) (x₀ : E) (ωSeq : (m : ℕ) → Fin (L m) → Ω) (m : ℕ) :
    generalPolyakFMEps f g L hL x₀ ωSeq m =
      batchMaxVal f (hL m) (ωSeq m) (generalPolyakFMIter f g L hL x₀ ωSeq m) := rfl

/-- Prefix dependence of `generalPolyakFMIter`: the `m`-th iterate depends only on minibatches
`ωSeq j` for `j < m`. -/
theorem generalPolyakFMIter_eq_of_eq_lt (f : Ω → E → ℝ) (g : Ω → E → E) (L : ℕ → ℕ)
    (hL : ∀ m, 1 ≤ L m) (x₀ : E) {ωSeq₁ ωSeq₂ : (m : ℕ) → Fin (L m) → Ω} {m : ℕ}
    (h : ∀ j < m, ωSeq₁ j = ωSeq₂ j) :
    generalPolyakFMIter f g L hL x₀ ωSeq₁ m = generalPolyakFMIter f g L hL x₀ ωSeq₂ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [generalPolyakFMIter_succ, generalPolyakFMIter_succ,
      h m (Nat.lt_succ_self m), ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj))]

/-- Prefix dependence of `generalPolyakFMEps`: `ε_m` depends only on minibatches
`ωSeq j` for `j ≤ m`. -/
theorem generalPolyakFMEps_eq_of_eq_le (f : Ω → E → ℝ) (g : Ω → E → E) (L : ℕ → ℕ)
    (hL : ∀ m, 1 ≤ L m) (x₀ : E) {ωSeq₁ ωSeq₂ : (m : ℕ) → Fin (L m) → Ω} {m : ℕ}
    (h : ∀ j ≤ m, ωSeq₁ j = ωSeq₂ j) :
    generalPolyakFMEps f g L hL x₀ ωSeq₁ m = generalPolyakFMEps f g L hL x₀ ωSeq₂ m := by
  rw [generalPolyakFMEps_def, generalPolyakFMEps_def, h m le_rfl,
    generalPolyakFMIter_eq_of_eq_lt f g L hL x₀ (fun j hj ↦ h j hj.le)]

end GeneralTrajectory

section GeneralTrajectoryMeasurable

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Measurability of `ωSeq ↦ generalPolyakFMIter f g L hL x₀ ωSeq m` on `Π m, Fin (L m) → Ω`. -/
theorem measurable_generalPolyakFMIter
    {f : Ω → E → ℝ} {g : Ω → E → E} (L : ℕ → ℕ) (hL : ∀ m, 1 ≤ L m)
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (x₀ : E) (m : ℕ) :
    Measurable (fun ωSeq : (k : ℕ) → Fin (L k) → Ω ↦
      generalPolyakFMIter f g L hL x₀ ωSeq m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    exact (measurable_polyakFMStep (hL m) hf hg).comp ((measurable_pi_apply m).prodMk ih)

/-- Measurability of `ωSeq ↦ generalPolyakFMEps f g L hL x₀ ωSeq m` on `Π m, Fin (L m) → Ω`. -/
theorem measurable_generalPolyakFMEps
    {f : Ω → E → ℝ} {g : Ω → E → E} (L : ℕ → ℕ) (hL : ∀ m, 1 ≤ L m)
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (x₀ : E) (m : ℕ) :
    Measurable (fun ωSeq : (k : ℕ) → Fin (L k) → Ω ↦
      generalPolyakFMEps f g L hL x₀ ωSeq m) :=
  (measurable_batchMaxVal_prod (hL m) hf).comp
    ((measurable_pi_apply m).prodMk (measurable_generalPolyakFMIter L hL hf hg x₀ m))

end GeneralTrajectoryMeasurable

/-! ### Specializations for `PolyakFM` and `confidentPFM` -/

section PolyakFMSpec

variable {Ω E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterate sequence of `PolyakFM` with constant minibatch size `L ≥ 1`. -/
def polyakFMIter (f : Ω → E → ℝ) (g : Ω → E → E) {L : ℕ} (hL : 1 ≤ L)
    (x₀ : E) (ωSeq : ℕ → Fin L → Ω) (m : ℕ) : E :=
  generalPolyakFMIter f g (fun _ ↦ L) (fun _ ↦ hL) x₀ ωSeq m

/-- Defining formula for `polyakFMIter`. -/
theorem polyakFMIter_def (f : Ω → E → ℝ) (g : Ω → E → E) {L : ℕ} (hL : 1 ≤ L)
    (x₀ : E) (ωSeq : ℕ → Fin L → Ω) (m : ℕ) :
    polyakFMIter f g hL x₀ ωSeq m =
      generalPolyakFMIter f g (fun _ ↦ L) (fun _ ↦ hL) x₀ ωSeq m := rfl

/-- Initial iterate `polyakFMIter ... 0 = x₀`. -/
@[simp, grind =] theorem polyakFMIter_zero (f : Ω → E → ℝ) (g : Ω → E → E) {L : ℕ}
    (hL : 1 ≤ L) (x₀ : E) (ωSeq : ℕ → Fin L → Ω) :
    polyakFMIter f g hL x₀ ωSeq 0 = x₀ := rfl

/-- One-step recurrence for `polyakFMIter`. -/
@[simp, grind =] theorem polyakFMIter_succ (f : Ω → E → ℝ) (g : Ω → E → E) {L : ℕ}
    (hL : 1 ≤ L) (x₀ : E) (ωSeq : ℕ → Fin L → Ω) (m : ℕ) :
    polyakFMIter f g hL x₀ ωSeq (m + 1) =
      polyakFMStep f g hL (ωSeq m) (polyakFMIter f g hL x₀ ωSeq m) := rfl

/-- Prefix dependence of `polyakFMIter`: the `m`-th iterate depends only on minibatches
`ωSeq j` for `j < m`. -/
theorem polyakFMIter_eq_of_eq_lt (f : Ω → E → ℝ) (g : Ω → E → E) {L : ℕ} (hL : 1 ≤ L)
    (x₀ : E) {ωSeq₁ ωSeq₂ : ℕ → Fin L → Ω} {m : ℕ} (h : ∀ j < m, ωSeq₁ j = ωSeq₂ j) :
    polyakFMIter f g hL x₀ ωSeq₁ m = polyakFMIter f g hL x₀ ωSeq₂ m :=
  generalPolyakFMIter_eq_of_eq_lt f g (fun _ ↦ L) (fun _ ↦ hL) x₀ h

/-- Observed minibatch maximum `ε_m` along `PolyakFM`. -/
def polyakFMEps (f : Ω → E → ℝ) (g : Ω → E → E) {L : ℕ} (hL : 1 ≤ L)
    (x₀ : E) (ωSeq : ℕ → Fin L → Ω) (m : ℕ) : ℝ :=
  generalPolyakFMEps f g (fun _ ↦ L) (fun _ ↦ hL) x₀ ωSeq m

/-- Defining formula for `polyakFMEps`. -/
theorem polyakFMEps_def (f : Ω → E → ℝ) (g : Ω → E → E) {L : ℕ} (hL : 1 ≤ L)
    (x₀ : E) (ωSeq : ℕ → Fin L → Ω) (m : ℕ) :
    polyakFMEps f g hL x₀ ωSeq m =
      batchMaxVal f hL (ωSeq m) (polyakFMIter f g hL x₀ ωSeq m) := rfl

/-- Infinite product probability measure on `ℕ → Fin L → Ω` for `PolyakFM`. -/
def polyakFMMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (L : ℕ) :
    Measure (ℕ → Fin L → Ω) :=
  Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin L ↦ P

/-- Defining formula for `polyakFMMeasure`. -/
theorem polyakFMMeasure_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (L : ℕ) :
    polyakFMMeasure P L =
      Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin L ↦ P := rfl

/-- `polyakFMMeasure P L` is a probability measure whenever `P` is a probability measure. -/
instance instIsProbabilityMeasurePolyakFMMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (L : ℕ) :
    IsProbabilityMeasure (polyakFMMeasure P L) := by
  rw [polyakFMMeasure_def]
  infer_instance

end PolyakFMSpec

section PolyakFMMeasurable

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Measurability of `ωSeq ↦ polyakFMIter f g hL x₀ ωSeq m` on `ℕ → Fin L → Ω`. -/
theorem measurable_polyakFMIter
    {f : Ω → E → ℝ} {g : Ω → E → E} {L : ℕ} (hL : 1 ≤ L)
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (x₀ : E) (m : ℕ) :
    Measurable (fun ωSeq : ℕ → Fin L → Ω ↦ polyakFMIter f g hL x₀ ωSeq m) :=
  measurable_generalPolyakFMIter (fun _ ↦ L) (fun _ ↦ hL) hf hg x₀ m

/-- Measurability of `ωSeq ↦ polyakFMEps f g hL x₀ ωSeq m` on `ℕ → Fin L → Ω`. -/
theorem measurable_polyakFMEps
    {f : Ω → E → ℝ} {g : Ω → E → E} {L : ℕ} (hL : 1 ≤ L)
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (x₀ : E) (m : ℕ) :
    Measurable (fun ωSeq : ℕ → Fin L → Ω ↦ polyakFMEps f g hL x₀ ωSeq m) :=
  measurable_generalPolyakFMEps (fun _ ↦ L) (fun _ ↦ hL) hf hg x₀ m

end PolyakFMMeasurable

section ConfidentPFMSpec

variable {Ω E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Dynamic minibatch size `⌈(1 / Γ) * log (2 * (m + 1)^2 / α)⌉` at step `m` (`k = m + 1`)
for `confidentPFM`. -/
def confidentBatchSize (Γ α : ℝ) (m : ℕ) : ℕ :=
  Nat.ceil ((1 / Γ) * Real.log (2 * ((m + 1 : ℕ) : ℝ) ^ 2 / α))

/-- Defining formula for `confidentBatchSize`. -/
theorem confidentBatchSize_def (Γ α : ℝ) (m : ℕ) :
    confidentBatchSize Γ α m =
      Nat.ceil ((1 / Γ) * Real.log (2 * ((m + 1 : ℕ) : ℝ) ^ 2 / α)) := rfl

/-- Positivity `1 ≤ confidentBatchSize Γ α m` for `0 < Γ < 1` and `0 < α < 1`. -/
theorem confidentBatchSize_pos {Γ α : ℝ} (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1)
    (hα₀ : 0 < α) (hα₁ : α < 1) (m : ℕ) :
    1 ≤ confidentBatchSize Γ α m := by
  have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.one_le_cast.2 (Nat.succ_pos m)
  have hm2 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ hm
  have h2α : 2 * α ≤ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  have h2_le : 2 ≤ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / α := (le_div_iff₀ hα₀).2 h2α
  have hlog_le : Real.log 2 ≤ Real.log (2 * ((m + 1 : ℕ) : ℝ) ^ 2 / α) :=
    Real.log_le_log zero_lt_two h2_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hinv_gt : 1 < 1 / Γ := one_lt_one_div hΓ₀ hΓ₁
  have hmul_pos : 0 < (1 / Γ) * Real.log (2 * ((m + 1 : ℕ) : ℝ) ^ 2 / α) := by
    have h1 : Real.log 2 < (1 / Γ) * Real.log 2 := lt_mul_of_one_lt_left hlog2_pos hinv_gt
    have h2 : (1 / Γ) * Real.log 2 ≤ (1 / Γ) * Real.log (2 * ((m + 1 : ℕ) : ℝ) ^ 2 / α) :=
      mul_le_mul_of_nonneg_left hlog_le (one_div_pos.2 hΓ₀).le
    exact hlog2_pos.trans (h1.trans_le h2)
  exact Nat.succ_le_of_lt (Nat.ceil_pos.2 hmul_pos)

/-- Iterate sequence of `confidentPFM` with confidence parameters `0 < Γ < 1` and `0 < α < 1`. -/
def confidentPFMIter (f : Ω → E → ℝ) (g : Ω → E → E) {Γ α : ℝ}
    (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1) (hα₀ : 0 < α) (hα₁ : α < 1)
    (x₀ : E) (ωSeq : (m : ℕ) → Fin (confidentBatchSize Γ α m) → Ω) (m : ℕ) : E :=
  generalPolyakFMIter f g (confidentBatchSize Γ α)
    (confidentBatchSize_pos hΓ₀ hΓ₁ hα₀ hα₁) x₀ ωSeq m

/-- Defining formula for `confidentPFMIter`. -/
theorem confidentPFMIter_def (f : Ω → E → ℝ) (g : Ω → E → E) {Γ α : ℝ}
    (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1) (hα₀ : 0 < α) (hα₁ : α < 1)
    (x₀ : E) (ωSeq : (m : ℕ) → Fin (confidentBatchSize Γ α m) → Ω) (m : ℕ) :
    confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m =
      generalPolyakFMIter f g (confidentBatchSize Γ α)
        (confidentBatchSize_pos hΓ₀ hΓ₁ hα₀ hα₁) x₀ ωSeq m := rfl

/-- Initial iterate `confidentPFMIter ... 0 = x₀`. -/
@[simp, grind =] theorem confidentPFMIter_zero (f : Ω → E → ℝ) (g : Ω → E → E) {Γ α : ℝ}
    (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1) (hα₀ : 0 < α) (hα₁ : α < 1)
    (x₀ : E) (ωSeq : (m : ℕ) → Fin (confidentBatchSize Γ α m) → Ω) :
    confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq 0 = x₀ := rfl

/-- One-step recurrence for `confidentPFMIter`. -/
@[simp, grind =] theorem confidentPFMIter_succ (f : Ω → E → ℝ) (g : Ω → E → E) {Γ α : ℝ}
    (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1) (hα₀ : 0 < α) (hα₁ : α < 1)
    (x₀ : E) (ωSeq : (m : ℕ) → Fin (confidentBatchSize Γ α m) → Ω) (m : ℕ) :
    confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (m + 1) =
      polyakFMStep f g (confidentBatchSize_pos hΓ₀ hΓ₁ hα₀ hα₁ m) (ωSeq m)
        (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m) := rfl

/-- Prefix dependence of `confidentPFMIter`: the `m`-th iterate depends only on minibatches
`ωSeq j` for `j < m`. -/
theorem confidentPFMIter_eq_of_eq_lt (f : Ω → E → ℝ) (g : Ω → E → E) {Γ α : ℝ}
    (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1) (hα₀ : 0 < α) (hα₁ : α < 1) (x₀ : E)
    {ωSeq₁ ωSeq₂ : (m : ℕ) → Fin (confidentBatchSize Γ α m) → Ω} {m : ℕ}
    (h : ∀ j < m, ωSeq₁ j = ωSeq₂ j) :
    confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq₁ m =
      confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq₂ m :=
  generalPolyakFMIter_eq_of_eq_lt f g (confidentBatchSize Γ α)
    (confidentBatchSize_pos hΓ₀ hΓ₁ hα₀ hα₁) x₀ h

/-- Observed minibatch maximum `ε_m` along `confidentPFM`. -/
def confidentPFMEps (f : Ω → E → ℝ) (g : Ω → E → E) {Γ α : ℝ}
    (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1) (hα₀ : 0 < α) (hα₁ : α < 1)
    (x₀ : E) (ωSeq : (m : ℕ) → Fin (confidentBatchSize Γ α m) → Ω) (m : ℕ) : ℝ :=
  generalPolyakFMEps f g (confidentBatchSize Γ α)
    (confidentBatchSize_pos hΓ₀ hΓ₁ hα₀ hα₁) x₀ ωSeq m

/-- Defining formula for `confidentPFMEps`. -/
theorem confidentPFMEps_def (f : Ω → E → ℝ) (g : Ω → E → E) {Γ α : ℝ}
    (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1) (hα₀ : 0 < α) (hα₁ : α < 1)
    (x₀ : E) (ωSeq : (m : ℕ) → Fin (confidentBatchSize Γ α m) → Ω) (m : ℕ) :
    confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m =
      batchMaxVal f (confidentBatchSize_pos hΓ₀ hΓ₁ hα₀ hα₁ m) (ωSeq m)
        (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m) := rfl

/-- Infinite product probability measure on `(m : ℕ) → Fin (confidentBatchSize Γ α m) → Ω`
for `confidentPFM`. -/
def confidentPFMMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Γ α : ℝ) : Measure ((m : ℕ) → Fin (confidentBatchSize Γ α m) → Ω) :=
  Measure.infinitePi fun m ↦ Measure.pi fun _ : Fin (confidentBatchSize Γ α m) ↦ P

/-- Defining formula for `confidentPFMMeasure`. -/
theorem confidentPFMMeasure_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Γ α : ℝ) :
    confidentPFMMeasure P Γ α =
      Measure.infinitePi fun m ↦ Measure.pi fun _ : Fin (confidentBatchSize Γ α m) ↦ P := rfl

/-- `confidentPFMMeasure P Γ α` is a probability measure whenever `P` is a probability
measure. -/
instance instIsProbabilityMeasureConfidentPFMMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Γ α : ℝ) :
    IsProbabilityMeasure (confidentPFMMeasure P Γ α) := by
  rw [confidentPFMMeasure_def]
  infer_instance

end ConfidentPFMSpec

section ConfidentPFMMeasurable

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Measurability of `ωSeq ↦ confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m`. -/
theorem measurable_confidentPFMIter
    {f : Ω → E → ℝ} {g : Ω → E → E} {Γ α : ℝ}
    (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (x₀ : E) (m : ℕ) :
    Measurable (fun ωSeq : (k : ℕ) → Fin (confidentBatchSize Γ α k) → Ω ↦
      confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m) :=
  measurable_generalPolyakFMIter (confidentBatchSize Γ α)
    (confidentBatchSize_pos hΓ₀ hΓ₁ hα₀ hα₁) hf hg x₀ m

/-- Measurability of `ωSeq ↦ confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m`. -/
theorem measurable_confidentPFMEps
    {f : Ω → E → ℝ} {g : Ω → E → E} {Γ α : ℝ}
    (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (x₀ : E) (m : ℕ) :
    Measurable (fun ωSeq : (k : ℕ) → Fin (confidentBatchSize Γ α k) → Ω ↦
      confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m) :=
  measurable_generalPolyakFMEps (confidentBatchSize Γ α)
    (confidentBatchSize_pos hΓ₀ hΓ₁ hα₀ hα₁) hf hg x₀ m

end ConfidentPFMMeasurable

end Papers.arxiv_2108_12029
