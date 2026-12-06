module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changxiang He, Jiayuan Zeng, Shuting Liu,
   Guang Zhang, Xiaofei Qin, Xuedian Zhang, Lele Liu, "Generalized Opinion Dynamics Model for
   Social Trust Networks in Opinion Maximization", arXiv:2103.05835 (v1),
   https://arxiv.org/abs/2103.05835. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ADMM.Basic
public import PaperLib.Optimization.AugmentedLagrangian.SlackFormulation
public import PaperLib.Optimization.FirstOrder.ProximalSplitting.Operators
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2103_05835.Model

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ADMM Splitting, Closed-Form Updates, and Threshold Duality for Opinion Maximization

Formalization of Section 4 of Changxiang He et al., *Generalized Opinion Dynamics Model for
Social Trust Networks in Opinion Maximization* (`arXiv:2103.05835v1`,
`icme2021template.tex`, lines 386–477):

1. **Translated box constraints and ADMM objective splitting**: lower bound
   `opinionBoxLower s i = -1 - s i`, corrected upper bound `opinionBoxUpper s i = 1 - s i`,
   equivalence `mem_opinionBox_iff` with `-1 ≤ s_i + Δs_i ≤ 1`, constant-term elimination from
   `overallOpinion`, extended-real box-constrained linear cost `boxLinearObj`, and `ℓ₁` penalty
   `l1RegObj`, together with properness, epigraphical convexity, continuity, and lower
   semicontinuity.
2. **Threshold duality equivalence with Section 3**: global optimality of any threshold-compatible
   allocation `WithLp.toLp 2 xStar` for `boxLinearObj g s x + (l1RegObj τ x : EReal)`
   (`isMinOn_boxLinearObj_add_l1RegObj_of_threshold`) and reverse complementary-slackness optimality
   for the budget-constrained internal opinion problem
   (`dotProduct_le_of_isMinOn_boxLinearObj_add_l1RegObj`,
   `overallOpinion_le_of_isMinOn_boxLinearObj_add_l1RegObj`).
3. **Closed-form ADMM updates and Douglas–Rachford shadow step**: scaled ADMM update maps
   `admmXStep` (coordinatewise box clamping), `admmZStep` (coordinatewise soft thresholding), and
   `admmUStep` (dual residual update), subproblem optimality equivalences
   `isAdmmZMin_boxLinearObj_iff_eq_admmXStep` and `isAdmmXMin_l1RegObj_iff_eq_admmZStep`, repaired
   piecewise coordinate formulas, Hilbert proximal operator identities
   `proximalMap_l1RegObj_eq_admmZStep` and `proximalMap_boxLinearObj_eq_admmXStep`, and the exact
   Douglas–Rachford shadow recurrence `admmShadow_succ_eq_drsStep`.
4. **Discrepancies 2 & 3 counterexamples**: `discrepancy2_printed_upper_bound_witness` and
   `discrepancy3_printed_z_update_impossible_witness`.

## Main declarations

- `Papers.«arxiv-2103.05835».opinionBoxLower`, `Papers.«arxiv-2103.05835».opinionBoxUpper`,
  `Papers.«arxiv-2103.05835».mem_opinionBox_iff`
- `Papers.«arxiv-2103.05835».boxLinearObj`, `Papers.«arxiv-2103.05835».l1RegObj`,
  `Papers.«arxiv-2103.05835».isProper_boxLinearObj`,
  `Papers.«arxiv-2103.05835».convex_epigraph_boxLinearObj`,
  `Papers.«arxiv-2103.05835».lowerSemicontinuous_boxLinearObj`,
  `Papers.«arxiv-2103.05835».continuous_l1RegObj`,
  `Papers.«arxiv-2103.05835».convexOn_l1RegObj`
- `Papers.«arxiv-2103.05835».isMinOn_boxLinearObj_add_l1RegObj_of_threshold`,
  `Papers.«arxiv-2103.05835».dotProduct_le_of_isMinOn_boxLinearObj_add_l1RegObj`,
  `Papers.«arxiv-2103.05835».overallOpinion_le_of_isMinOn_boxLinearObj_add_l1RegObj`
- `Papers.«arxiv-2103.05835».admmXStep`, `Papers.«arxiv-2103.05835».admmZStep`,
  `Papers.«arxiv-2103.05835».admmUStep`,
  `Papers.«arxiv-2103.05835».isAdmmZMin_boxLinearObj_iff_eq_admmXStep`,
  `Papers.«arxiv-2103.05835».isAdmmXMin_l1RegObj_iff_eq_admmZStep`
- `Papers.«arxiv-2103.05835».proximalMap_l1RegObj_eq_admmZStep`,
  `Papers.«arxiv-2103.05835».proximalMap_boxLinearObj_eq_admmXStep`,
  `Papers.«arxiv-2103.05835».admmShadow_succ_eq_drsStep`
- `Papers.«arxiv-2103.05835».discrepancy2_printed_upper_bound_witness`,
  `Papers.«arxiv-2103.05835».discrepancy3_printed_z_update_impossible_witness`

## Source correspondence

- `icme2021template.tex:400-418`: general two-block ADMM augmented Lagrangian and subproblem
  iterations (`ADMM.admmAugLagrangian`, `ADMM.IsAdmmXMin`, `ADMM.IsAdmmZMin`,
  `ADMM.admmDualUpdate`).
- `icme2021template.tex:420-453`: constant-term removal, translated box bounds
  `opinionBoxLower` / `opinionBoxUpper`, `ℓ₁`-penalized objective `boxLinearObj + l1RegObj`, and
  threshold duality equivalence with Section 3.
- `icme2021template.tex:454-476`: scaled ADMM updates `admmXStep`, `admmZStep`, `admmUStep`,
  piecewise coordinate formulas, and Douglas–Rachford splitting shadow dynamics.

## Formalization notes

- `icme2021template.tex:409, 415`: writes `\|Ax + By - c\|_2^2` (using dual `y` in place of `z`),
  omits iteration indices `x^{k+1}, z^{k+1}` in the dual step, and calls `c` (rather than `y`) a
  dual variable.
- `icme2021template.tex:444` (Discrepancy 2): defines `b_i = -1 + s_i` after line 435 correctly
  derived `-1 - s_i ≤ Δs_i ≤ 1 - s_i`, and writes `l(x) = -1ᵀ (Λ + (I - Λ)L)^{-1} Λ` omitting
  the right-hand factor `x`; for any `s_i < 0` the printed interval `[a_i, b_i]` is empty
  (`discrepancy2_printed_upper_bound_witness`). `opinionBoxUpper` uses `1 - s_i` and
  `boxLinearObj` uses `-g ⬝ᵥ x.ofLp`.
- `icme2021template.tex:465`: omits the lower guard `a_i ≤ ...` in the middle clamping branch.
- `icme2021template.tex:468-473` (Discrepancy 3): replaces `x_i^{k+1} + u_i^k` from line 457's
  `S_{λ/ρ}(x^{k+1} + u^k)` by `z_i^{k+1} - u_i^k`, producing a self-referential equation with no
  solution on the active branch (`discrepancy3_printed_z_update_impossible_witness`).
-/

public section

namespace Papers.arxiv_2103_05835

open Filter Set Topology PaperLib
open scoped NNReal InnerProductSpace RealInnerProductSpace

/-! ### Opinion Box Translation and Extended-Real Splitting Objectives -/

section OpinionBoxAndObjectives

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [heq]
    exact continuous_add.comp (hfa.prodMk hfs)

/-- Translated lower box bound `a_i = -1 - s_i` for internal opinion modifications `Δs_i`. -/
def opinionBoxLower {V : Type*} (s : V → ℝ) (i : V) : ℝ :=
  -1 - s i

/-- Definitional unfolding of `opinionBoxLower`. -/
theorem opinionBoxLower_def {V : Type*} (s : V → ℝ) :
    opinionBoxLower s = fun i ↦ -1 - s i := (rfl)

/-- Coordinatewise evaluation of `opinionBoxLower`. -/
@[simp, grind =]
theorem opinionBoxLower_apply {V : Type*} (s : V → ℝ) (i : V) :
    opinionBoxLower s i = -1 - s i := (rfl)

/-- Translated upper box bound `b_i = 1 - s_i` for internal opinion modifications `Δs_i`. -/
def opinionBoxUpper {V : Type*} (s : V → ℝ) (i : V) : ℝ :=
  1 - s i

/-- Definitional unfolding of `opinionBoxUpper`. -/
theorem opinionBoxUpper_def {V : Type*} (s : V → ℝ) :
    opinionBoxUpper s = fun i ↦ 1 - s i := (rfl)

/-- Coordinatewise evaluation of `opinionBoxUpper`. -/
@[simp, grind =]
theorem opinionBoxUpper_apply {V : Type*} (s : V → ℝ) (i : V) :
    opinionBoxUpper s i = 1 - s i := (rfl)

/-- Pointwise ordering `opinionBoxLower s ≤ opinionBoxUpper s` holds for every vector `s`. -/
theorem opinionBoxLower_le_opinionBoxUpper {V : Type*} (s : V → ℝ) :
    opinionBoxLower s ≤ opinionBoxUpper s := fun i ↦ by
  simp only [opinionBoxLower_apply, opinionBoxUpper_apply]
  linarith

/-- Equivalence between translated box membership `Δs ∈ [opinionBoxLower s, opinionBoxUpper s]` and
perturbed opinion bounds `-1 ≤ s_i + Δs_i ≤ 1`. -/
theorem mem_opinionBox_iff {V : Type*} {s Δs : V → ℝ} :
    Δs ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s) ↔
      ∀ i : V, s i + Δs i ∈ Set.Icc (-1 : ℝ) 1 := by
  simp only [Set.mem_Icc, Pi.le_def, opinionBoxLower_apply, opinionBoxUpper_apply]
  refine ⟨fun h i ↦ ⟨by linarith [h.1 i], by linarith [h.2 i]⟩,
    fun h ↦ ⟨fun i ↦ by linarith [(h i).1], fun i ↦ by linarith [(h i).2]⟩⟩

/-- Zero modification lies in `[opinionBoxLower s, opinionBoxUpper s]` iff `s_i ∈ [-1, 1]` for
all `i`. -/
theorem zero_mem_opinionBox_iff {V : Type*} {s : V → ℝ} :
    (0 : V → ℝ) ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s) ↔
      ∀ i : V, s i ∈ Set.Icc (-1 : ℝ) 1 := by
  simpa using (mem_opinionBox_iff (s := s) (Δs := 0))

/-- Rewriting `IsInternalOpinionFeasible` via `opinionBoxLower` and `opinionBoxUpper`. -/
theorem isInternalOpinionFeasible_iff_mem_opinionBox {V : Type*} [Fintype V]
    {s Δs : V → ℝ} {μ : ℝ} :
    IsInternalOpinionFeasible s Δs μ ↔
      Δs ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s) ∧ ∑ i : V, |Δs i| ≤ μ := by
  rw [isInternalOpinionFeasible_iff, mem_opinionBox_iff]

/-- Extended-real box-constrained linear objective
`l(x) + δ_{[a, b]}(x) = -g ⬝ᵥ x + δ_{[opinionBoxLower s, opinionBoxUpper s]}(x)` on
`EuclideanSpace ℝ V`. -/
noncomputable def boxLinearObj {V : Type*} [Fintype V] (g s : V → ℝ)
    (x : EuclideanSpace ℝ V) : EReal :=
  ((-g ⬝ᵥ x.ofLp : ℝ) : EReal) +
    VariationalAnalysis.charIndicator
      (Set.Icc (WithLp.toLp 2 (opinionBoxLower s)) (WithLp.toLp 2 (opinionBoxUpper s))) x

/-- Definitional unfolding of `boxLinearObj`. -/
theorem boxLinearObj_def {V : Type*} [Fintype V] (g s : V → ℝ) (x : EuclideanSpace ℝ V) :
    boxLinearObj g s x =
      ((-g ⬝ᵥ x.ofLp : ℝ) : EReal) +
        VariationalAnalysis.charIndicator
          (Set.Icc (WithLp.toLp 2 (opinionBoxLower s)) (WithLp.toLp 2 (opinionBoxUpper s))) x :=
  (rfl)

private theorem mem_euclidOpinionBox_iff {V : Type*} {s : V → ℝ} {x : EuclideanSpace ℝ V} :
    x ∈ Set.Icc (WithLp.toLp 2 (opinionBoxLower s)) (WithLp.toLp 2 (opinionBoxUpper s)) ↔
      x.ofLp ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s) :=
  Iff.rfl

/-- Evaluation of `boxLinearObj` on a feasible vector
`x.ofLp ∈ [opinionBoxLower s, opinionBoxUpper s]`. -/
theorem boxLinearObj_of_mem {V : Type*} [Fintype V] (g : V → ℝ) {s : V → ℝ}
    {x : EuclideanSpace ℝ V} (hx : x.ofLp ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s)) :
    boxLinearObj g s x = ((-g ⬝ᵥ x.ofLp : ℝ) : EReal) := by
  rw [boxLinearObj_def,
    VariationalAnalysis.charIndicator_of_mem (mem_euclidOpinionBox_iff.mpr hx), add_zero]

/-- Outside the opinion box, `boxLinearObj` takes the value `⊤`. -/
theorem boxLinearObj_of_notMem {V : Type*} [Fintype V] (g : V → ℝ) {s : V → ℝ}
    {x : EuclideanSpace ℝ V} (hx : x.ofLp ∉ Set.Icc (opinionBoxLower s) (opinionBoxUpper s)) :
    boxLinearObj g s x = ⊤ := by
  rw [boxLinearObj_def,
    VariationalAnalysis.charIndicator_of_notMem (hx ∘ mem_euclidOpinionBox_iff.mp),
    EReal.coe_add_top]

/-- `boxLinearObj` never takes the value `⊥`. -/
@[simp]
theorem boxLinearObj_ne_bot {V : Type*} [Fintype V] (g s : V → ℝ) (x : EuclideanSpace ℝ V) :
    boxLinearObj g s x ≠ ⊥ := by
  rw [boxLinearObj_def, EReal.add_ne_bot_iff]
  exact ⟨EReal.coe_ne_bot _, VariationalAnalysis.charIndicator_ne_bot _ x⟩

/-- Characterization of the `⊤`-locus of `boxLinearObj`. -/
theorem boxLinearObj_eq_top_iff {V : Type*} [Fintype V] {g s : V → ℝ}
    {x : EuclideanSpace ℝ V} :
    boxLinearObj g s x = ⊤ ↔ x.ofLp ∉ Set.Icc (opinionBoxLower s) (opinionBoxUpper s) := by
  by_cases hx : x.ofLp ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s)
  · simp [boxLinearObj_of_mem g hx, hx]
  · simp [boxLinearObj_of_notMem g hx, hx]

/-- At `x = 0`, `boxLinearObj g s 0 = 0` whenever `s_i ∈ [-1, 1]` for all `i`. -/
theorem boxLinearObj_zero_of_mem_Icc {V : Type*} [Fintype V] (g : V → ℝ) {s : V → ℝ}
    (hs : ∀ i : V, s i ∈ Set.Icc (-1 : ℝ) 1) :
    boxLinearObj g s 0 = 0 := by
  have h0 : (0 : EuclideanSpace ℝ V).ofLp ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s) :=
    zero_mem_opinionBox_iff.mpr hs
  simp [boxLinearObj_of_mem g h0]

/-- `boxLinearObj g s` is a proper extended-real functional for all `g, s : V → ℝ`. -/
theorem isProper_boxLinearObj {V : Type*} [Fintype V] (g s : V → ℝ) :
    TauCeti.IsProper (boxLinearObj g s) := by
  refine TauCeti.isProper_iff.mpr ⟨boxLinearObj_ne_bot g s, ?_⟩
  refine ⟨WithLp.toLp 2 (opinionBoxLower s), ?_⟩
  rw [ne_eq, boxLinearObj_eq_top_iff, not_not]
  exact ⟨le_rfl, opinionBoxLower_le_opinionBoxUpper s⟩

/-- Epigraphical convexity of `boxLinearObj g s` on `EuclideanSpace ℝ V`. -/
theorem convex_epigraph_boxLinearObj {V : Type*} [Fintype V] (g s : V → ℝ) :
    Convex ℝ {p : EuclideanSpace ℝ V × ℝ | boxLinearObj g s p.1 ≤ (p.2 : EReal)} := by
  have hbox_conv : Convex ℝ
      (Set.Icc (WithLp.toLp 2 (opinionBoxLower s)) (WithLp.toLp 2 (opinionBoxUpper s))) :=
    (convex_Icc (opinionBoxLower s) (opinionBoxUpper s)).linear_preimage
      (WithLp.linearEquiv 2 ℝ (V → ℝ)).toLinearMap
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hp hq ⊢
  have hp_mem : p.1.ofLp ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s) := by
    by_contra hnot
    rw [boxLinearObj_of_notMem g hnot, top_le_iff] at hp
    exact EReal.coe_ne_top p.2 hp
  have hq_mem : q.1.ofLp ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s) := by
    by_contra hnot
    rw [boxLinearObj_of_notMem g hnot, top_le_iff] at hq
    exact EReal.coe_ne_top q.2 hq
  have hp_le : -g ⬝ᵥ p.1.ofLp ≤ p.2 :=
    EReal.coe_le_coe_iff.mp (by rwa [boxLinearObj_of_mem g hp_mem] at hp)
  have hq_le : -g ⬝ᵥ q.1.ofLp ≤ q.2 :=
    EReal.coe_le_coe_iff.mp (by rwa [boxLinearObj_of_mem g hq_mem] at hq)
  have hcomb_mem : (a • p.1 + b • q.1).ofLp ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s) :=
    hbox_conv hp_mem hq_mem ha hb hab
  simp only [Prod.fst_add, Prod.smul_fst, boxLinearObj_of_mem g hcomb_mem, Prod.snd_add,
    Prod.smul_snd, smul_eq_mul, EReal.coe_le_coe_iff, WithLp.ofLp_add, WithLp.ofLp_smul,
    dotProduct_add, dotProduct_smul]
  nlinarith

/-- Lower semicontinuity of `boxLinearObj g s` on `EuclideanSpace ℝ V`. -/
theorem lowerSemicontinuous_boxLinearObj {V : Type*} [Fintype V] (g s : V → ℝ) :
    LowerSemicontinuous (boxLinearObj g s) := by
  have hbox_closed : IsClosed
      (Set.Icc (WithLp.toLp 2 (opinionBoxLower s)) (WithLp.toLp 2 (opinionBoxUpper s))) :=
    isClosed_Icc.preimage (PiLp.continuous_ofLp 2 (fun _ : V ↦ ℝ))
  have hlin_cont : Continuous (fun x : EuclideanSpace ℝ V ↦ -g ⬝ᵥ x.ofLp) := by
    simp only [dotProduct]
    refine continuous_sum_finset Finset.univ fun i _ ↦ continuous_const.mul ?_
    exact (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : V ↦ ℝ))
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  induction y with
  | bot =>
    convert isClosed_empty using 1
    ext x
    simp
  | top =>
    convert isClosed_univ using 1
    ext x
    simp
  | coe r =>
    have hset : boxLinearObj g s ⁻¹' Set.Iic (r : EReal) =
        Set.Icc (WithLp.toLp 2 (opinionBoxLower s)) (WithLp.toLp 2 (opinionBoxUpper s)) ∩
          {x : EuclideanSpace ℝ V | -g ⬝ᵥ x.ofLp ≤ r} := by
      ext x
      by_cases hx : x.ofLp ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s)
      · rw [Set.mem_preimage, Set.mem_Iic, boxLinearObj_of_mem g hx, EReal.coe_le_coe_iff]
        exact ⟨fun h ↦ ⟨mem_euclidOpinionBox_iff.mpr hx, h⟩, fun h ↦ h.2⟩
      · rw [Set.mem_preimage, Set.mem_Iic, boxLinearObj_of_notMem g hx]
        exact ⟨fun h ↦ absurd (top_le_iff.mp h) (EReal.coe_ne_top r),
          fun h ↦ absurd (mem_euclidOpinionBox_iff.mp h.1) hx⟩
    rw [hset]
    exact hbox_closed.inter (isClosed_le hlin_cont continuous_const)

/-- Weighted `ℓ₁` regularization objective `lam * ∑_i |z_i|` on `EuclideanSpace ℝ V`. -/
def l1RegObj {V : Type*} [Fintype V] (lam : ℝ) (z : EuclideanSpace ℝ V) : ℝ :=
  lam * ∑ i : V, |z i|

/-- Definitional unfolding of `l1RegObj`. -/
theorem l1RegObj_def {V : Type*} [Fintype V] (lam : ℝ) (z : EuclideanSpace ℝ V) :
    l1RegObj lam z = lam * ∑ i : V, |z i| := (rfl)

/-- Vanishing of `l1RegObj` at regularization weight zero. -/
@[simp, grind =]
theorem l1RegObj_zero_left {V : Type*} [Fintype V] (z : EuclideanSpace ℝ V) :
    l1RegObj 0 z = 0 := by
  simp [l1RegObj_def]

/-- Vanishing of `l1RegObj` at the zero vector. -/
@[simp, grind =]
theorem l1RegObj_zero_right {V : Type*} [Fintype V] (lam : ℝ) :
    l1RegObj lam (0 : EuclideanSpace ℝ V) = 0 := by
  simp [l1RegObj_def]

/-- Symmetry of `l1RegObj` under negation. -/
@[simp, grind =]
theorem l1RegObj_neg {V : Type*} [Fintype V] (lam : ℝ) (z : EuclideanSpace ℝ V) :
    l1RegObj lam (-z) = l1RegObj lam z := by
  simp [l1RegObj_def]

/-- Nonnegativity of `l1RegObj lam z` when `0 ≤ lam`. -/
theorem l1RegObj_nonneg {V : Type*} [Fintype V] {lam : ℝ} (hlam : 0 ≤ lam)
    (z : EuclideanSpace ℝ V) : 0 ≤ l1RegObj lam z :=
  mul_nonneg hlam (Finset.sum_nonneg fun i _ ↦ abs_nonneg (z i))

/-- Continuity of `l1RegObj lam` on `EuclideanSpace ℝ V`. -/
@[continuity, fun_prop]
theorem continuous_l1RegObj {V : Type*} [Fintype V] (lam : ℝ) :
    Continuous (l1RegObj lam : EuclideanSpace ℝ V → ℝ) := by
  have hfun : (l1RegObj lam : EuclideanSpace ℝ V → ℝ) = fun z ↦ lam * ∑ i : V, |z i| := by
    ext z
    exact l1RegObj_def lam z
  rw [hfun]
  refine continuous_const.mul (continuous_sum_finset Finset.univ fun i _ ↦ ?_)
  exact continuous_abs.comp ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : V ↦ ℝ)))

/-- Convexity of `l1RegObj lam` on `Set.univ` for `0 ≤ lam`. -/
theorem convexOn_l1RegObj {V : Type*} [Fintype V] {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (l1RegObj lam : EuclideanSpace ℝ V → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [l1RegObj_def, smul_eq_mul]
  have hsum : ∑ i : V, |(a • x + b • y) i| ≤ a * (∑ i : V, |x i|) + b * (∑ i : V, |y i|) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc |(a • x + b • y) i|
        = |a * x i + b * y i| := rfl
      _ ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  calc lam * ∑ i : V, |(a • x + b • y) i|
      ≤ lam * (a * (∑ i : V, |x i|) + b * (∑ i : V, |y i|)) :=
        mul_le_mul_of_nonneg_left hsum hlam
    _ = a * (lam * ∑ i : V, |x i|) + b * (lam * ∑ i : V, |y i|) := by ring

/-- Extended-real coercion of `l1RegObj lam` is proper. -/
theorem isProper_coe_l1RegObj {V : Type*} [Fintype V] (lam : ℝ) :
    TauCeti.IsProper (fun z : EuclideanSpace ℝ V ↦ (l1RegObj lam z : EReal)) :=
  TauCeti.isProper_coe (l1RegObj lam)

/-- Epigraphical convexity of `(l1RegObj lam · : EReal)` for `0 ≤ lam`. -/
theorem convex_epigraph_coe_l1RegObj {V : Type*} [Fintype V] {lam : ℝ} (hlam : 0 ≤ lam) :
    Convex ℝ {p : EuclideanSpace ℝ V × ℝ | (l1RegObj lam p.1 : EReal) ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp hq ⊢
  exact ((convexOn_l1RegObj hlam).2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab).trans
    (add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb))

/-- Lower semicontinuity of `(l1RegObj lam · : EReal)`. -/
theorem lowerSemicontinuous_coe_l1RegObj {V : Type*} [Fintype V] (lam : ℝ) :
    LowerSemicontinuous (fun z : EuclideanSpace ℝ V ↦ (l1RegObj lam z : EReal)) :=
  (continuous_coe_real_ereal.comp (continuous_l1RegObj lam)).lowerSemicontinuous

end OpinionBoxAndObjectives

/-! ### Threshold Duality Between Budgeted and Penalized Formulations -/

section ThresholdDuality

private lemma mem_Icc_of_sign_mul_eq_abs {s g x : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hcap : |x| ≤ 1 - Real.sign g * s) (hsign : Real.sign g * x = |x|) :
    s + x ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨hs1, hs2⟩ := hs
  obtain hg | rfl | hg := lt_trichotomy g 0
  · rw [Real.sign_of_neg hg] at hcap hsign
    have hx_nonpos : x ≤ 0 := by linarith [abs_nonneg x]
    have hx_abs : |x| = -x := by linarith
    exact ⟨by linarith, by linarith⟩
  · rw [Real.sign_zero, zero_mul] at hsign
    have hx0 : x = 0 := abs_eq_zero.mp hsign.symm
    subst hx0
    exact ⟨by linarith, by linarith⟩
  · rw [Real.sign_of_pos hg, one_mul] at hcap hsign
    have hx_nonneg : 0 ≤ x := by linarith [abs_nonneg x]
    exact ⟨by linarith, by linarith⟩

private lemma coord_penalized_le_of_threshold {s g xStar x τ : ℝ}
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) (hx : s + x ∈ Set.Icc (-1 : ℝ) 1) (hτ : 0 ≤ τ)
    (habove : τ < |g| → xStar = Real.sign g * (1 - Real.sign g * s))
    (hbelow : |g| < τ → xStar = 0)
    (hsign : Real.sign g * xStar = |xStar|) :
    -g * xStar + τ * |xStar| ≤ -g * x + τ * |x| := by
  obtain ⟨hs1, hs2⟩ := hs
  obtain ⟨hx1, hx2⟩ := hx
  have hg_mul : g * xStar = |g| * |xStar| := by
    obtain hg | rfl | hg := lt_trichotomy g 0
    · rw [Real.sign_of_neg hg] at hsign
      rw [abs_of_neg hg, ← hsign]
      ring
    · simp
    · rw [Real.sign_of_pos hg, one_mul] at hsign
      rw [abs_of_pos hg, ← hsign]
  have hlhs : -g * xStar + τ * |xStar| = (τ - |g|) * |xStar| := by linarith
  rw [hlhs]
  have hgx_le : g * x ≤ |g| * |x| := by
    calc g * x ≤ |g * x| := le_abs_self (g * x)
      _ = |g| * |x| := abs_mul g x
  obtain hlt | heq | hgt := lt_trichotomy |g| τ
  · rw [hbelow hlt, abs_zero, mul_zero]
    have hmul : |g| * |x| ≤ τ * |x| := mul_le_mul_of_nonneg_right hlt.le (abs_nonneg x)
    linarith
  · rw [heq, sub_self, zero_mul]
    rw [heq] at hgx_le
    linarith
  · have hxStar_eq := habove hgt
    obtain hg | rfl | hg := lt_trichotomy g 0
    · rw [Real.sign_of_neg hg] at hxStar_eq
      have hu_nonneg : 0 ≤ 1 + s := by linarith
      have hxStar_abs : |xStar| = 1 + s := by
        rw [hxStar_eq, show (-1 : ℝ) * (1 - -1 * s) = -(1 + s) by ring, abs_neg,
          abs_of_nonneg hu_nonneg]
      rw [hxStar_abs]
      rw [abs_of_neg hg] at hgt ⊢
      have hx_bound : -x ≤ 1 + s := by linarith
      have h1 : (-g - τ) * (-x) ≤ (-g - τ) * (1 + s) :=
        mul_le_mul_of_nonneg_left hx_bound (by linarith)
      have h2 : τ * (-x) ≤ τ * |x| := mul_le_mul_of_nonneg_left (neg_le_abs x) hτ
      have hid1 : (-g - τ) * (-x) = g * x + τ * x := by ring
      have hid2 : (-g - τ) * (1 + s) = -((τ - -g) * (1 + s)) := by ring
      linarith
    · simp only [abs_zero] at hgt
      linarith
    · rw [Real.sign_of_pos hg, one_mul, one_mul] at hxStar_eq
      have hu_nonneg : 0 ≤ 1 - s := by linarith
      have hxStar_abs : |xStar| = 1 - s := by
        rw [hxStar_eq, abs_of_nonneg hu_nonneg]
      rw [hxStar_abs]
      rw [abs_of_pos hg] at hgt ⊢
      have hx_bound : x ≤ 1 - s := by linarith
      have h1 : (g - τ) * x ≤ (g - τ) * (1 - s) :=
        mul_le_mul_of_nonneg_left hx_bound (by linarith)
      have h2 : τ * x ≤ τ * |x| := mul_le_mul_of_nonneg_left (le_abs_self x) hτ
      have hid1 : (g - τ) * x = g * x - τ * x := by ring
      have hid2 : (g - τ) * (1 - s) = -((τ - g) * (1 - s)) := by ring
      linarith

/-- Forward threshold duality bridge: when `s_i ∈ [-1, 1]` and `xStar` satisfies the threshold
optimality conditions at threshold `τ ≥ 0` with directional capacities `u_i = 1 - sign(g_i) s_i`,
`WithLp.toLp 2 xStar` lies in the opinion box and globally minimizes
`boxLinearObj g s x + (l1RegObj τ x : EReal)` on `EuclideanSpace ℝ V`. -/
theorem isMinOn_boxLinearObj_add_l1RegObj_of_threshold {V : Type*} [Fintype V]
    {g s xStar : V → ℝ} (hs : ∀ i : V, s i ∈ Set.Icc (-1 : ℝ) 1) {τ : ℝ} (hτ : 0 ≤ τ)
    (hcap : ∀ i : V, |xStar i| ≤ 1 - Real.sign (g i) * s i)
    (habove : ∀ i : V, τ < |g i| → xStar i = Real.sign (g i) * (1 - Real.sign (g i) * s i))
    (hbelow : ∀ i : V, |g i| < τ → xStar i = 0)
    (hsign : ∀ i : V, Real.sign (g i) * xStar i = |xStar i|) :
    IsMinOn (fun x : EuclideanSpace ℝ V ↦ boxLinearObj g s x + (l1RegObj τ x : EReal))
      Set.univ (WithLp.toLp 2 xStar) := by
  have hxStar_box : xStar ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s) :=
    mem_opinionBox_iff.mpr fun i ↦ mem_Icc_of_sign_mul_eq_abs (hs i) (hcap i) (hsign i)
  refine isMinOn_univ_iff.mpr fun x ↦ ?_
  by_cases hx : x.ofLp ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s)
  · rw [boxLinearObj_of_mem g hxStar_box, boxLinearObj_of_mem g hx, l1RegObj_def, l1RegObj_def,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hsplit : ∀ y : V → ℝ,
        (-g ⬝ᵥ y) + τ * (∑ i : V, |y i|) = ∑ i : V, (-g i * y i + τ * |y i|) := fun y ↦ by
      simp only [dotProduct, Pi.neg_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [hsplit xStar, hsplit x.ofLp]
    have hx_icc := mem_opinionBox_iff.mp hx
    exact Finset.sum_le_sum fun i _ ↦
      coord_penalized_le_of_threshold (hs i) (hx_icc i) hτ (habove i) (hbelow i) (hsign i)
  · rw [boxLinearObj_of_notMem g hx, EReal.top_add_coe]
    exact le_top

/-- Reverse threshold duality bridge: if `y : EuclideanSpace ℝ V` globally minimizes
`boxLinearObj g s x + (l1RegObj τ x : EReal)` for `τ ≥ 0`, satisfies the budget bound
`∑_i |y_i| ≤ μ`, and satisfies complementary slackness `τ * (μ - ∑_i |y_i|) = 0` (with
`s_i ∈ [-1, 1]`), then `y.ofLp` is feasible for the budget-constrained internal opinion problem and
maximizes `g ⬝ᵥ Δs` over all feasible modifications `Δs`. -/
theorem dotProduct_le_of_isMinOn_boxLinearObj_add_l1RegObj {V : Type*} [Fintype V]
    {g s : V → ℝ} (hs : ∀ i : V, s i ∈ Set.Icc (-1 : ℝ) 1) {μ τ : ℝ} (hτ : 0 ≤ τ)
    {y : EuclideanSpace ℝ V}
    (hmin : IsMinOn (fun x : EuclideanSpace ℝ V ↦ boxLinearObj g s x + (l1RegObj τ x : EReal))
      Set.univ y)
    (hbud : ∑ i : V, |y i| ≤ μ) (hslack : τ * (μ - ∑ i : V, |y i|) = 0) :
    IsInternalOpinionFeasible s y.ofLp μ ∧
      ∀ Δs : V → ℝ, IsInternalOpinionFeasible s Δs μ → g ⬝ᵥ Δs ≤ g ⬝ᵥ y.ofLp := by
  have hy_box : y.ofLp ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s) := by
    by_contra hnot
    have h0 := isMinOn_univ_iff.mp hmin 0
    rw [boxLinearObj_of_notMem g hnot, boxLinearObj_zero_of_mem_Icc g hs, l1RegObj_zero_right,
      EReal.coe_zero, add_zero, EReal.top_add_coe, top_le_iff] at h0
    exact EReal.coe_ne_top 0 h0
  refine ⟨isInternalOpinionFeasible_iff_mem_opinionBox.mpr ⟨hy_box, hbud⟩, fun Δs hΔs ↦ ?_⟩
  obtain ⟨hΔs_box, hΔs_bud⟩ := isInternalOpinionFeasible_iff_mem_opinionBox.mp hΔs
  have hle := isMinOn_univ_iff.mp hmin (WithLp.toLp 2 Δs)
  rw [boxLinearObj_of_mem g hy_box, boxLinearObj_of_mem g hΔs_box, l1RegObj_def, l1RegObj_def,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  have hneg_y : (-g) ⬝ᵥ y.ofLp = -(g ⬝ᵥ y.ofLp) := neg_dotProduct g y.ofLp
  have hneg_d : (-g) ⬝ᵥ Δs = -(g ⬝ᵥ Δs) := neg_dotProduct g Δs
  change (-g) ⬝ᵥ y.ofLp + τ * ∑ i : V, |y i| ≤
    (-g) ⬝ᵥ Δs + τ * ∑ i : V, |Δs i| at hle
  rw [hneg_y, hneg_d] at hle
  have hτ_bud : τ * ∑ i : V, |Δs i| ≤ τ * μ := mul_le_mul_of_nonneg_left hΔs_bud hτ
  linarith

/-- Overall-opinion corollary of `dotProduct_le_of_isMinOn_boxLinearObj_add_l1RegObj`: at
`g = contribIndex A α`, any complementary-slackness minimizer `y` of the `ℓ₁`-penalized box
problem globally maximizes `overallOpinion A α (s + Δs)` over all feasible `Δs`. -/
theorem overallOpinion_le_of_isMinOn_boxLinearObj_add_l1RegObj {V : Type*} [Fintype V]
    [DecidableEq V] (A : Matrix V V ℝ) (α : V → ℝ) {s : V → ℝ}
    (hs : ∀ i : V, s i ∈ Set.Icc (-1 : ℝ) 1) {μ τ : ℝ} (hτ : 0 ≤ τ)
    {y : EuclideanSpace ℝ V}
    (hmin : IsMinOn (fun x : EuclideanSpace ℝ V ↦
      boxLinearObj (contribIndex A α) s x + (l1RegObj τ x : EReal)) Set.univ y)
    (hbud : ∑ i : V, |y i| ≤ μ) (hslack : τ * (μ - ∑ i : V, |y i|) = 0)
    {Δs : V → ℝ} (hΔs : IsInternalOpinionFeasible s Δs μ) :
    overallOpinion A α (s + Δs) ≤ overallOpinion A α (s + y.ofLp) := by
  have hdot :=
    (dotProduct_le_of_isMinOn_boxLinearObj_add_l1RegObj hs hτ hmin hbud hslack).2 Δs hΔs
  rw [overallOpinion_add_eq_add_dotProduct, overallOpinion_add_eq_add_dotProduct]
  linarith

end ThresholdDuality

/-! ### Closed-Form ADMM Updates and Douglas–Rachford Shadow Equivalence -/

section ADMMUpdatesAndDRS

/-- Closed-form ADMM `x`-update clamping the unconstrained minimizer `z - u + ρ⁻¹ • g`
coordinatewise onto `[opinionBoxLower s, opinionBoxUpper s]`. -/
noncomputable def admmXStep {V : Type*} (g s : V → ℝ) (ρ : ℝ)
    (z u : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  WithLp.toLp 2
    (AugmentedLagrangian.clampBox (opinionBoxLower s) (opinionBoxUpper s)
      (z.ofLp - u.ofLp + ρ⁻¹ • g))

/-- Definitional unfolding of `admmXStep`. -/
theorem admmXStep_def {V : Type*} (g s : V → ℝ) (ρ : ℝ) (z u : EuclideanSpace ℝ V) :
    admmXStep g s ρ z u =
      WithLp.toLp 2
        (AugmentedLagrangian.clampBox (opinionBoxLower s) (opinionBoxUpper s)
          (z.ofLp - u.ofLp + ρ⁻¹ • g)) :=
  (rfl)

/-- Coordinatewise evaluation of `admmXStep`. -/
@[simp, grind =]
theorem admmXStep_apply {V : Type*} (g s : V → ℝ) (ρ : ℝ)
    (z u : EuclideanSpace ℝ V) (i : V) :
    (admmXStep g s ρ z u) i =
      AugmentedLagrangian.clampBox (opinionBoxLower s) (opinionBoxUpper s)
        (z.ofLp - u.ofLp + ρ⁻¹ • g) i :=
  (rfl)

/-- Every `admmXStep` iterate lies in the translated opinion box. -/
theorem admmXStep_mem_opinionBox {V : Type*} (g s : V → ℝ) (ρ : ℝ)
    (z u : EuclideanSpace ℝ V) :
    (admmXStep g s ρ z u).ofLp ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s) :=
  AugmentedLagrangian.clampBox_mem_Icc (opinionBoxLower_le_opinionBoxUpper s) _

/-- Closed-form three-branch coordinate characterization of `admmXStep`. -/
theorem admmXStep_piecewise {V : Type*} (g s : V → ℝ) (ρ : ℝ)
    (z u : EuclideanSpace ℝ V) (i : V) :
    let w := z i - u i + ρ⁻¹ * g i
    (w ≤ opinionBoxLower s i → (admmXStep g s ρ z u) i = opinionBoxLower s i) ∧
      (opinionBoxLower s i ≤ w → w ≤ opinionBoxUpper s i → (admmXStep g s ρ z u) i = w) ∧
      (opinionBoxUpper s i ≤ w → (admmXStep g s ρ z u) i = opinionBoxUpper s i) := by
  have hlb : opinionBoxLower s i ≤ opinionBoxUpper s i := opinionBoxLower_le_opinionBoxUpper s i
  dsimp only
  refine ⟨fun hlow ↦ ?_, fun hlow hhigh ↦ ?_, fun hhigh ↦ ?_⟩
  · rw [admmXStep_apply, AugmentedLagrangian.clampBox_apply]
    change max (opinionBoxLower s i) (min (opinionBoxUpper s i) (z i - u i + ρ⁻¹ * g i)) = _
    rw [min_eq_right (hlow.trans hlb), max_eq_left hlow]
  · rw [admmXStep_apply, AugmentedLagrangian.clampBox_apply]
    change max (opinionBoxLower s i) (min (opinionBoxUpper s i) (z i - u i + ρ⁻¹ * g i)) = _
    rw [min_eq_right hhigh, max_eq_right hlow]
  · rw [admmXStep_apply, AugmentedLagrangian.clampBox_apply]
    change max (opinionBoxLower s i) (min (opinionBoxUpper s i) (z i - u i + ρ⁻¹ * g i)) = _
    rw [min_eq_left hhigh, max_eq_right hlb]

/-- Closed-form ADMM `z`-update applying soft thresholding with threshold `lam / ρ` to `x + u`. -/
noncomputable def admmZStep {V : Type*} (lam ρ : ℝ)
    (x u : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  EuclideanSpace.softThreshold (lam / ρ) (x + u)

/-- Definitional unfolding of `admmZStep`. -/
theorem admmZStep_def {V : Type*} (lam ρ : ℝ) (x u : EuclideanSpace ℝ V) :
    admmZStep lam ρ x u = EuclideanSpace.softThreshold (lam / ρ) (x + u) :=
  (rfl)

/-- Coordinatewise evaluation of `admmZStep`. -/
@[simp, grind =]
theorem admmZStep_apply {V : Type*} (lam ρ : ℝ) (x u : EuclideanSpace ℝ V) (i : V) :
    (admmZStep lam ρ x u) i = Real.softThreshold (lam / ρ) (x i + u i) :=
  (rfl)

/-- Three-branch coordinatewise shrinkage formula for `admmZStep` when `0 ≤ lam` and `0 < ρ`. -/
theorem admmZStep_piecewise {V : Type*} {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 < ρ)
    (x u : EuclideanSpace ℝ V) (i : V) :
    (lam / ρ ≤ x i + u i → (admmZStep lam ρ x u) i = x i + u i - lam / ρ) ∧
      (|x i + u i| ≤ lam / ρ → (admmZStep lam ρ x u) i = 0) ∧
      (x i + u i ≤ -(lam / ρ) → (admmZStep lam ρ x u) i = x i + u i + lam / ρ) := by
  have hdiv : 0 ≤ lam / ρ := div_nonneg hlam hρ.le
  refine ⟨fun hge ↦ ?_, fun habs ↦ ?_, fun hle ↦ ?_⟩
  · rw [admmZStep_apply, Real.softThreshold_of_ge hdiv hge]
  · rw [admmZStep_apply, Real.softThreshold_of_abs_le habs]
  · rw [admmZStep_apply, Real.softThreshold_of_le_neg hdiv hle]

/-- Scaled ADMM dual residual update `u + x - z`. -/
def admmUStep {V : Type*} (x z u : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  u + x - z

/-- Definitional unfolding of `admmUStep`. -/
theorem admmUStep_def {V : Type*} (x z u : EuclideanSpace ℝ V) :
    admmUStep x z u = u + x - z := (rfl)

/-- Coordinatewise evaluation of `admmUStep`. -/
@[simp, grind =]
theorem admmUStep_apply {V : Type*} (x z u : EuclideanSpace ℝ V) (i : V) :
    (admmUStep x z u) i = u i + x i - z i := (rfl)

/-- Unscaled-to-scaled dual update bridge: under `A = -id`, `B = id`, `c = 0`, and unscaled dual
multiplier `ρ • u`, `ADMM.admmDualUpdate` produces `ρ • admmUStep x z u`. -/
theorem admmDualUpdate_eq_smul_admmUStep {V : Type*} [Fintype V] (ρ : ℝ)
    (x z u : EuclideanSpace ℝ V) :
    ADMM.admmDualUpdate (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V)) 0 ρ z x (ρ • u) =
      ρ • admmUStep x z u := by
  ext i
  rw [ADMM.admmDualUpdate_def, admmUStep_def]
  simp only [neg_apply, ContinuousLinearMap.id_apply, sub_zero, WithLp.ofLp_add, WithLp.ofLp_smul,
    WithLp.ofLp_sub, WithLp.ofLp_neg, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply,
    smul_eq_mul]
  ring

private lemma boxLinear_complete_square {V : Type*} [Fintype V] (g : V → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (z u w : EuclideanSpace ℝ V) :
    (-g ⬝ᵥ w.ofLp) + (⟪ρ • u, w⟫_ℝ + (ρ / 2) * ‖-z + w‖ ^ 2) =
      (ρ / 2) * ((w.ofLp - (z.ofLp - u.ofLp + ρ⁻¹ • g)) ⬝ᵥ
        (w.ofLp - (z.ofLp - u.ofLp + ρ⁻¹ • g))) +
        (ρ * (z.ofLp ⬝ᵥ u.ofLp) - z.ofLp ⬝ᵥ g -
          (ρ / 2) * ((u.ofLp - ρ⁻¹ • g) ⬝ᵥ (u.ofLp - ρ⁻¹ • g))) := by
  have hnorm : ‖-z + w‖ ^ 2 = ∑ i : V, (w i - z i) ^ 2 := by
    rw [show -z + w = w - z by abel, EuclideanSpace.real_norm_sq_eq]
    rfl
  have hinner : ⟪ρ • u, w⟫_ℝ = ∑ i : V, w i * (ρ * u i) := by
    rw [PiLp.inner_apply]
    rfl
  rw [hnorm, hinner]
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hρ.ne']
  ring

/-- **Exact `x`-subproblem characterization**: for `0 < ρ` (and any `s : V → ℝ`, in particular when
`s_i ∈ [-1, 1]`), `x` solves `ADMM.IsAdmmZMin` for `boxLinearObj g s` under the consensus
splitting `-z + x = 0` at unscaled multiplier `ρ • u` if and only if
`x = admmXStep g s ρ z u`. -/
theorem isAdmmZMin_boxLinearObj_iff_eq_admmXStep {V : Type*} [Fintype V]
    {g s : V → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (z u x : EuclideanSpace ℝ V) :
    ADMM.IsAdmmZMin (boxLinearObj g s) (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V)) 0 ρ z (ρ • u) x ↔
      x = admmXStep g s ρ z u := by
  have hlb : opinionBoxLower s ≤ opinionBoxUpper s := opinionBoxLower_le_opinionBoxUpper s
  set v : V → ℝ := z.ofLp - u.ofLp + ρ⁻¹ • g
  rw [ADMM.isAdmmZMin_iff]
  simp only [neg_apply, ContinuousLinearMap.id_apply, sub_zero]
  constructor
  · intro hmin
    have hx_box : x.ofLp ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s) := by
      by_contra hnot
      have hle := hmin (WithLp.toLp 2 (opinionBoxLower s))
      have hlow_mem : opinionBoxLower s ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s) :=
        ⟨le_rfl, hlb⟩
      rw [boxLinearObj_of_notMem g hnot, boxLinearObj_of_mem g hlow_mem, EReal.top_add_coe,
        ← EReal.coe_add, top_le_iff] at hle
      exact EReal.coe_ne_top _ hle
    have hclamp : x.ofLp = AugmentedLagrangian.clampBox (opinionBoxLower s) (opinionBoxUpper s) v :=
      (AugmentedLagrangian.isMinOn_dotProduct_sub_sq_iff hlb v x.ofLp).mp ⟨hx_box, fun q hq ↦ ?_⟩
    · rw [admmXStep_def]
      exact (WithLp.ofLp_injective 2) hclamp
    · have hle := hmin (WithLp.toLp 2 q)
      rw [boxLinearObj_of_mem g hx_box, boxLinearObj_of_mem g hq, ← EReal.coe_add,
        ← EReal.coe_add, EReal.coe_le_coe_iff,
        boxLinear_complete_square g hρ z u x,
        boxLinear_complete_square g hρ z u (WithLp.toLp 2 q)] at hle
      change (x.ofLp - v) ⬝ᵥ (x.ofLp - v) ≤ (q - v) ⬝ᵥ (q - v)
      have hdiff : (ρ / 2) * ((x.ofLp - v) ⬝ᵥ (x.ofLp - v)) ≤
          (ρ / 2) * ((q - v) ⬝ᵥ (q - v)) := by linarith
      exact le_of_mul_le_mul_left hdiff (by positivity)
  · rintro rfl w
    have hx_box : (admmXStep g s ρ z u).ofLp ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s) :=
      admmXStep_mem_opinionBox g s ρ z u
    by_cases hw : w.ofLp ∈ Set.Icc (opinionBoxLower s) (opinionBoxUpper s)
    · rw [boxLinearObj_of_mem g hx_box, boxLinearObj_of_mem g hw, ← EReal.coe_add,
        ← EReal.coe_add, EReal.coe_le_coe_iff,
        boxLinear_complete_square g hρ z u (admmXStep g s ρ z u),
        boxLinear_complete_square g hρ z u w]
      have hmin_sq : ((admmXStep g s ρ z u).ofLp - v) ⬝ᵥ ((admmXStep g s ρ z u).ofLp - v) ≤
          (w.ofLp - v) ⬝ᵥ (w.ofLp - v) :=
        ((AugmentedLagrangian.isMinOn_dotProduct_sub_sq_iff hlb v
          (admmXStep g s ρ z u).ofLp).mpr rfl).2 hw
      have hmul := mul_le_mul_of_nonneg_left hmin_sq (by positivity : 0 ≤ ρ / 2)
      linarith
    · rw [boxLinearObj_of_notMem g hw, EReal.top_add_coe]
      exact le_top

/-- **Exact `z`-subproblem characterization**: for `0 < ρ` and `0 ≤ lam`, `z` solves
`ADMM.IsAdmmXMin` for `l1RegObj lam` under `-z + x = 0` at unscaled multiplier `ρ • u` if and only
if `z = admmZStep lam ρ x u`. -/
theorem isAdmmXMin_l1RegObj_iff_eq_admmZStep {V : Type*} [Fintype V]
    {lam ρ : ℝ} (hρ : 0 < ρ) (hlam : 0 ≤ lam) (x u z : EuclideanSpace ℝ V) :
    ADMM.IsAdmmXMin (l1RegObj lam) (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V)) 0 ρ x (ρ • u) z ↔
      z = admmZStep lam ρ x u := by
  have hsq : ∀ y : EuclideanSpace ℝ V,
      l1RegObj lam y + ⟪ρ • u, -y⟫_ℝ + (ρ / 2) * ‖-y + x‖ ^ 2 =
        ρ * ((1 / 2) * ‖(x + u) - y‖ ^ 2 + (lam / ρ) * ∑ i : V, |y i|) -
          (ρ * ⟪x, u⟫_ℝ + (ρ / 2) * ‖u‖ ^ 2) := fun y ↦ by
    rw [l1RegObj_def, inner_neg_right, real_inner_smul_left,
      show -y + x = x - y by abel,
      show (x + u) - y = (x - y) + u by abel,
      norm_add_sq_real, inner_sub_left, real_inner_comm y u]
    have hdiv : ρ * (lam / ρ * ∑ i : V, |y i|) = lam * ∑ i : V, |y i| := by
      field_simp [hρ.ne']
    linarith
  rw [ADMM.isAdmmXMin_iff, admmZStep_def,
    ← EuclideanSpace.proximal_le_forall_iff_eq_softThreshold (div_nonneg hlam hρ.le) (x + u) z]
  simp only [neg_apply, ContinuousLinearMap.id_apply, sub_zero, hsq]
  refine forall_congr' fun y ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul : ρ * ((1 / 2) * ‖(x + u) - z‖ ^ 2 + (lam / ρ) * ∑ i : V, |z i|) ≤
        ρ * ((1 / 2) * ‖(x + u) - y‖ ^ 2 + (lam / ρ) * ∑ i : V, |y i|) := by linarith
    exact le_of_mul_le_mul_left hmul hρ
  · have hmul := mul_le_mul_of_nonneg_left h hρ.le
    linarith

/-- Hilbert proximal operator of `(l1RegObj lam · : EReal)` with step `ρ⁻¹` at any point `ζ` is
`EuclideanSpace.softThreshold (lam / ρ) ζ`. -/
theorem proximalMap_l1RegObj {V : Type*} [Fintype V] {lam ρ : ℝ}
    (hlam : 0 ≤ lam) (hρ : 0 < ρ) (ζ : EuclideanSpace ℝ V) :
    TauCeti.proximalMap (fun w : EuclideanSpace ℝ V ↦ (l1RegObj lam w : EReal))
        ⟨ρ⁻¹, inv_nonneg.mpr hρ.le⟩ ζ =
      EuclideanSpace.softThreshold (lam / ρ) ζ := by
  let t : ℝ≥0 := ⟨ρ⁻¹, inv_nonneg.mpr hρ.le⟩
  have ht : 0 < t := Subtype.mk_lt_mk.mpr (inv_pos.mpr hρ)
  change TauCeti.proximalMap (fun w : EuclideanSpace ℝ V ↦ (l1RegObj lam w : EReal)) t ζ =
    EuclideanSpace.softThreshold (lam / ρ) ζ
  have hpen : ∀ u : EuclideanSpace ℝ V, ‖ζ - u‖ ^ 2 / (2 * (t : ℝ)) = (ρ / 2) * ‖-u + ζ‖ ^ 2 :=
    fun u ↦ by
      change ‖ζ - u‖ ^ 2 / (2 * ρ⁻¹) = (ρ / 2) * ‖-u + ζ‖ ^ 2
      rw [show -u + ζ = ζ - u by abel]
      field_simp [hρ.ne']
  have hres_iff : ∀ q : EuclideanSpace ℝ V,
      q ∈ TauCeti.moreauYosidaResolvent (fun w ↦ (l1RegObj lam w : EReal)) t ζ ↔
        q = EuclideanSpace.softThreshold (lam / ρ) ζ := fun q ↦ by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff,
      ← show admmZStep lam ρ ζ 0 = EuclideanSpace.softThreshold (lam / ρ) ζ by
        rw [admmZStep_def, add_zero],
      ← isAdmmXMin_l1RegObj_iff_eq_admmZStep hρ hlam ζ 0 q, ADMM.isAdmmXMin_iff]
    refine forall_congr' fun w ↦ ?_
    simp only [neg_apply, ContinuousLinearMap.id_apply, smul_zero, inner_zero_left,
      add_zero, sub_zero]
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div ht,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div ht, dist_eq_norm, dist_eq_norm,
      hpen q, hpen w, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hp : EuclideanSpace.softThreshold (lam / ρ) ζ ∈
      TauCeti.moreauYosidaResolvent (fun w ↦ (l1RegObj lam w : EReal)) t ζ :=
    (hres_iff _).mpr rfl
  exact (hres_iff _).mp (TauCeti.proximalMap_mem_of_nonempty ⟨_, hp⟩)

/-- Hilbert proximal operator of `(l1RegObj lam · : EReal)` with step `ρ⁻¹` at `x + u` equals
`admmZStep lam ρ x u`. -/
theorem proximalMap_l1RegObj_eq_admmZStep {V : Type*} [Fintype V] {lam ρ : ℝ}
    (hlam : 0 ≤ lam) (hρ : 0 < ρ) (x u : EuclideanSpace ℝ V) :
    TauCeti.proximalMap (fun w : EuclideanSpace ℝ V ↦ (l1RegObj lam w : EReal))
        ⟨ρ⁻¹, inv_nonneg.mpr hρ.le⟩ (x + u) =
      admmZStep lam ρ x u := by
  rw [proximalMap_l1RegObj hlam hρ (x + u), admmZStep_def]

/-- Hilbert proximal operator of `boxLinearObj g s` with step `ρ⁻¹` at `ζ` equals
`admmXStep g s ρ ζ 0`. -/
theorem proximalMap_boxLinearObj {V : Type*} [Fintype V] (g s : V → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (ζ : EuclideanSpace ℝ V) :
    TauCeti.proximalMap (boxLinearObj g s) ⟨ρ⁻¹, inv_nonneg.mpr hρ.le⟩ ζ =
      admmXStep g s ρ ζ 0 := by
  let t : ℝ≥0 := ⟨ρ⁻¹, inv_nonneg.mpr hρ.le⟩
  have ht : 0 < t := Subtype.mk_lt_mk.mpr (inv_pos.mpr hρ)
  change TauCeti.proximalMap (boxLinearObj g s) t ζ = admmXStep g s ρ ζ 0
  have hpen : ∀ u : EuclideanSpace ℝ V, ‖ζ - u‖ ^ 2 / (2 * (t : ℝ)) = (ρ / 2) * ‖-ζ + u‖ ^ 2 :=
    fun u ↦ by
      change ‖ζ - u‖ ^ 2 / (2 * ρ⁻¹) = (ρ / 2) * ‖-ζ + u‖ ^ 2
      rw [show -ζ + u = -(ζ - u) by abel, norm_neg]
      field_simp [hρ.ne']
  have hres_iff : ∀ q : EuclideanSpace ℝ V,
      q ∈ TauCeti.moreauYosidaResolvent (boxLinearObj g s) t ζ ↔
        q = admmXStep g s ρ ζ 0 := fun q ↦ by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff,
      ← isAdmmZMin_boxLinearObj_iff_eq_admmXStep hρ ζ 0 q, ADMM.isAdmmZMin_iff]
    refine forall_congr' fun w ↦ ?_
    simp only [neg_apply, ContinuousLinearMap.id_apply, smul_zero, inner_zero_left,
      zero_add, sub_zero]
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div ht,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div ht, dist_eq_norm, dist_eq_norm,
      hpen q, hpen w]
  have hp : admmXStep g s ρ ζ 0 ∈ TauCeti.moreauYosidaResolvent (boxLinearObj g s) t ζ :=
    (hres_iff _).mpr rfl
  exact (hres_iff _).mp (TauCeti.proximalMap_mem_of_nonempty ⟨_, hp⟩)

/-- Hilbert proximal operator of `boxLinearObj g s` with step `ρ⁻¹` at `z - u` equals
`admmXStep g s ρ z u`. -/
theorem proximalMap_boxLinearObj_eq_admmXStep {V : Type*} [Fintype V]
    (g s : V → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (z u : EuclideanSpace ℝ V) :
    TauCeti.proximalMap (boxLinearObj g s) ⟨ρ⁻¹, inv_nonneg.mpr hρ.le⟩ (z - u) =
      admmXStep g s ρ z u := by
  rw [proximalMap_boxLinearObj g s hρ (z - u), admmXStep_def, admmXStep_def, WithLp.ofLp_sub,
    WithLp.ofLp_zero, sub_zero]

/-- **ADMM shadow sequence as exact Douglas–Rachford splitting**: along any ADMM trajectory
`x (k + 1) = admmXStep g s ρ (z k) (u k)`, `z (k + 1) = admmZStep lam ρ (x (k + 1)) (u k)`,
`u (k + 1) = admmUStep (x (k + 1)) (z (k + 1)) (u k)` (`0 ≤ lam`, `0 < ρ`), the shadow sequence
`ζ k := x (k + 1) + u k` satisfies
`ζ (k + 1) = Optimization.drsStep (fun w ↦ (l1RegObj lam w : EReal)) (boxLinearObj g s)
  ⟨ρ⁻¹, inv_nonneg.mpr hρ.le⟩ (ζ k)`. -/
theorem admmShadow_succ_eq_drsStep {V : Type*} [Fintype V] (g s : V → ℝ) {lam ρ : ℝ}
    (hlam : 0 ≤ lam) (hρ : 0 < ρ) {x z u : ℕ → EuclideanSpace ℝ V}
    (hx : ∀ k, x (k + 1) = admmXStep g s ρ (z k) (u k))
    (hz : ∀ k, z (k + 1) = admmZStep lam ρ (x (k + 1)) (u k))
    (hu : ∀ k, u (k + 1) = admmUStep (x (k + 1)) (z (k + 1)) (u k)) (k : ℕ) :
    x (k + 2) + u (k + 1) =
      Optimization.drsStep (fun w : EuclideanSpace ℝ V ↦ (l1RegObj lam w : EReal))
        (boxLinearObj g s) ⟨ρ⁻¹, inv_nonneg.mpr hρ.le⟩ (x (k + 1) + u k) := by
  let t : ℝ≥0 := ⟨ρ⁻¹, inv_nonneg.mpr hρ.le⟩
  change x (k + 2) + u (k + 1) =
    Optimization.drsStep (fun w : EuclideanSpace ℝ V ↦ (l1RegObj lam w : EReal))
      (boxLinearObj g s) t (x (k + 1) + u k)
  rw [Optimization.drsStep_def]
  have hp : TauCeti.proximalMap (fun w : EuclideanSpace ℝ V ↦ (l1RegObj lam w : EReal)) t
      (x (k + 1) + u k) = z (k + 1) := by
    rw [hz k]
    exact proximalMap_l1RegObj_eq_admmZStep hlam hρ (x (k + 1)) (u k)
  rw [hp]
  have hrefl : (2 : ℝ) • z (k + 1) - (x (k + 1) + u k) = z (k + 1) - u (k + 1) := by
    rw [hu k, admmUStep_def, two_smul]
    abel
  rw [hrefl]
  have hq : TauCeti.proximalMap (boxLinearObj g s) t (z (k + 1) - u (k + 1)) = x (k + 2) := by
    rw [hx (k + 1)]
    exact proximalMap_boxLinearObj_eq_admmXStep g s hρ (z (k + 1)) (u (k + 1))
  rw [hq, hu k, admmUStep_def]
  abel

end ADMMUpdatesAndDRS

/-! ### Box-Bound and Shrinkage Counterexamples -/

section DiscrepancyCounterexamples

/-- At `s 0 = -1 / 2 ∈ [-1, 1]`, the sign-flipped upper bound `bPrinted 0 = -1 + s 0 = -3 / 2`
satisfies `bPrinted 0 < opinionBoxLower s 0 = -1 / 2`, making `Set.Icc (a 0) (bPrinted 0)` empty,
whereas `opinionBoxUpper s 0 = 1 - s 0 = 3 / 2` yields the nonempty interval `[-1 / 2, 3 / 2]`. -/
theorem discrepancy2_printed_upper_bound_witness :
    let s : Fin 1 → ℝ := fun _ ↦ -1 / 2
    let a : Fin 1 → ℝ := opinionBoxLower s
    let bPrinted : Fin 1 → ℝ := fun i ↦ -1 + s i
    (∀ i : Fin 1, s i ∈ Set.Icc (-1 : ℝ) 1) ∧
      a 0 = -1 / 2 ∧
      bPrinted 0 = -3 / 2 ∧
      bPrinted 0 < a 0 ∧
      Set.Icc (a 0) (bPrinted 0) = ∅ ∧
      opinionBoxUpper s 0 = 3 / 2 ∧
      Set.Icc (a 0) (opinionBoxUpper s 0) = Set.Icc (-1 / 2 : ℝ) (3 / 2) := by
  intro s a bPrinted
  have ha : a 0 = -1 / 2 := by simp [a, s]; ring
  have hb : bPrinted 0 = -3 / 2 := by simp [bPrinted, s]; ring
  have hu : opinionBoxUpper s 0 = 3 / 2 := by simp [s]; ring
  refine ⟨fun _ ↦ ⟨by norm_num [s], by norm_num [s]⟩, ha, hb, ?_, ?_, hu, ?_⟩
  · rw [ha, hb]
    norm_num
  · rw [Set.Icc_eq_empty_iff, ha, hb]
    norm_num
  · rw [ha, hu]

/-- For `lam > 0` and `ρ > 0`, the self-referential equation `z' = z' - lam / ρ` has no solution
`z' : ℝ`, whereas soft thresholding evaluates `Real.softThreshold (lam / ρ) (2 * (lam / ρ))` to
`lam / ρ`. -/
theorem discrepancy3_printed_z_update_impossible_witness {lam ρ : ℝ}
    (hlam : 0 < lam) (hρ : 0 < ρ) :
    (¬ ∃ z' : ℝ, lam / ρ < z' ∧ z' = z' - lam / ρ) ∧
      (∀ z' : ℝ, z' ≠ z' - (0 : ℝ) - lam / ρ) ∧
      Real.softThreshold (lam / ρ) (2 * (lam / ρ)) = lam / ρ := by
  have hdiv : 0 < lam / ρ := div_pos hlam hρ
  refine ⟨?_, fun z' heq ↦ by linarith, ?_⟩
  · rintro ⟨z', _, heq⟩
    linarith
  · rw [Real.softThreshold_of_ge hdiv.le (by linarith)]
    ring

end DiscrepancyCounterexamples

end Papers.arxiv_2103_05835
