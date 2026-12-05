module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Philip Trautmann and Daniel Walter,
"A fast Primal-Dual-Active-Jump method for minimization in $\mathrm{BV}((0,T);\mathbb{R}^d)$",
arXiv:2106.00633 (arXiv:2106.00633v1), https://arxiv.org/abs/2106.00633.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2106_00633.Optimality

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Primal-Dual-Active-Jump (PDAJ) Algorithm and Subproblem Optimality

Formalizes Section 4 of Trautmann–Walter:

- Active sets of normalized Dirac jumps `Papers.arxiv_2106_00633.ActiveJump` and
  `Papers.arxiv_2106_00633.ActiveSet` together with piecewise-constant iterates
  `ActiveSet.iterate` formed via `VectorIntervalBV.operatorB`.
- The finite-dimensional convex subproblems `Papers.arxiv_2106_00633.subproblemObj` and
  `Papers.arxiv_2106_00633.IsSubproblemMin`, existence of subproblem minimizers
  `Papers.arxiv_2106_00633.exists_isSubproblemMin` under radial unboundedness, and their KKT
  characterization `Papers.arxiv_2106_00633.isSubproblemMin_iff_kkt`.
- Pruning of zero-weight atoms `Papers.arxiv_2106_00633.pruneActiveSet`, attainment of global
  dual-curve extrema `Papers.arxiv_2106_00633.exists_isMaxOn_norm_C0`, and the PDAJ iteration
  specification `Papers.arxiv_2106_00633.IsPDAJSequence` with existence
  `Papers.arxiv_2106_00633.exists_isPDAJSequence`.
- Subproblem dual-curve optimality, termination, and monotone objective decrease
  (`Papers.arxiv_2106_00633.dualCurve_T_eq_zero_of_isPDAJSequence`,
  `Papers.arxiv_2106_00633.inner_dualCurve_dir_eq_beta`,
  `Papers.arxiv_2106_00633.toC0Dual_derivMeasure_eq`,
  `Papers.arxiv_2106_00633.beta_le_norm_dualCurve_of_nonempty`,
  `Papers.arxiv_2106_00633.isBVMinimizer_of_norm_dualCurve_le`,
  `Papers.arxiv_2106_00633.isBVMinimizer_of_cand_mem`,
  `Papers.arxiv_2106_00633.auxObjective_antitone`).

## Main declarations

- `Papers.arxiv_2106_00633.ActiveJump`, `Papers.arxiv_2106_00633.ActiveSet`,
  `Papers.arxiv_2106_00633.ActiveSet.measure`,
  `Papers.arxiv_2106_00633.ActiveSet.totalWeight`,
  `Papers.arxiv_2106_00633.ActiveSet.iterate`.
- `Papers.arxiv_2106_00633.subproblemObj`, `Papers.arxiv_2106_00633.IsSubproblemMin`,
  `Papers.arxiv_2106_00633.exists_isSubproblemMin`,
  `Papers.arxiv_2106_00633.isSubproblemMin_iff_kkt`.
- `Papers.arxiv_2106_00633.pruneActiveSet`,
  `Papers.arxiv_2106_00633.exists_isMaxOn_norm_C0`,
  `Papers.arxiv_2106_00633.IsPDAJSequence`, `Papers.arxiv_2106_00633.isPDAJSequence_iff`,
  `Papers.arxiv_2106_00633.exists_isPDAJSequence`.
- `Papers.arxiv_2106_00633.dualCurve_T_eq_zero_of_isPDAJSequence`,
  `Papers.arxiv_2106_00633.inner_dualCurve_dir_eq_beta`,
  `Papers.arxiv_2106_00633.toC0Dual_derivMeasure_eq`,
  `Papers.arxiv_2106_00633.norm_dualCurveC0_eq_tHat`,
  `Papers.arxiv_2106_00633.step_subproblemMin_of_beta_lt`,
  `Papers.arxiv_2106_00633.step_eq_of_norm_le`,
  `Papers.arxiv_2106_00633.beta_le_norm_dualCurve_of_nonempty`,
  `Papers.arxiv_2106_00633.isBVMinimizer_of_norm_dualCurve_le`,
  `Papers.arxiv_2106_00633.isBVMinimizer_of_cand_mem`,
  `Papers.arxiv_2106_00633.auxObjective_antitone`.

## Source correspondence

Reference: `arXiv:2106.00633v1` (`SuperfastBV.tex`, Section 4):

- Eq. (4.1) — `ActiveJump`, `ActiveSet`, `ActiveSet.measure`,
  `ActiveSet.totalWeight`, `ActiveSet.iterate`.
- Problem $(\mathcal{P}_{\mathcal{A}_k})$ — `subproblemObj`, `IsSubproblemMin`,
  `exists_isSubproblemMin`, `isSubproblemMin_iff_kkt`.
- Algorithm 1 — `pruneActiveSet`, `exists_isMaxOn_norm_C0`, `IsPDAJSequence`,
  `exists_isPDAJSequence`.
- Proposition 7, eq. (4.2) —
  `dualCurve_T_eq_zero_of_isPDAJSequence`, `inner_dualCurve_dir_eq_beta`,
  `toC0Dual_derivMeasure_eq`, `beta_le_norm_dualCurve_of_nonempty`,
  `isBVMinimizer_of_norm_dualCurve_le`, `isBVMinimizer_of_cand_mem`, `auxObjective_antitone`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace ZeroAtInfty MeasureTheory.VectorIntervalBV

namespace Papers.arxiv_2106_00633

/-! ### 1. Normalized atomic jumps and active sets -/

section ActiveSets

/-- A normalized atomic jump `dir • δ_pos` supported at `pos ∈ (0, T)` with unit Euclidean
direction `‖dir‖ = 1`. -/
@[ext]
structure ActiveJump (T : ℝ) (d : ℕ) where
  /-- Jump location in the open interval `(0, T)`. -/
  pos : Ioo (0 : ℝ) T
  /-- Unit jump direction in `ℝ^d`. -/
  dir : EuclideanSpace ℝ (Fin d)
  /-- Normalization `‖dir‖ = 1`. -/
  dir_norm : ‖dir‖ = 1

/-- Vector Dirac measure `VectorMeasure.bvDirac v.pos v.dir` represented by an `ActiveJump`. -/
def ActiveJump.toMeasure {T : ℝ} {d : ℕ} (v : ActiveJump T d) : BVMeas T d :=
  VectorMeasure.bvDirac v.pos v.dir

theorem ActiveJump.toMeasure_def {T : ℝ} {d : ℕ} (v : ActiveJump T d) :
    v.toMeasure = VectorMeasure.bvDirac v.pos v.dir := by rfl

@[simp]
theorem ActiveJump.norm_toMeasure {T : ℝ} {d : ℕ} (v : ActiveJump T d) :
    ‖v.toMeasure‖ = 1 := by
  rw [ActiveJump.toMeasure_def, VectorMeasure.norm_bvDirac, v.dir_norm]

@[simp]
theorem ActiveJump.toC0Dual_toMeasure {T : ℝ} {d : ℕ} (v : ActiveJump T d)
    (φ : C₀(Ioo (0 : ℝ) T, EuclideanSpace ℝ (Fin d))) :
    VectorMeasure.toC0Dual v.toMeasure φ = ⟪φ v.pos, v.dir⟫_ℝ := by
  rw [ActiveJump.toMeasure_def, VectorMeasure.toC0Dual_bvDirac_apply]

/-- Finite active set `{(weight i, jump i)}` with strictly positive jump magnitudes
`0 < weight i`. -/
@[ext]
structure ActiveSet (T : ℝ) (d : ℕ) where
  /-- Cardinality of the active set. -/
  size : ℕ
  /-- Positive jump magnitudes. -/
  weight : Fin size → ℝ
  /-- Normalized atomic jumps. -/
  jump : Fin size → ActiveJump T d
  /-- Strict positivity of every active jump magnitude. -/
  weight_pos : ∀ i, 0 < weight i

/-- Empty active set (`size = 0`). -/
def ActiveSet.empty (T : ℝ) (d : ℕ) : ActiveSet T d where
  size := 0
  weight := Fin.elim0
  jump := Fin.elim0
  weight_pos i := i.elim0

@[simp]
theorem ActiveSet.size_empty (T : ℝ) (d : ℕ) : (ActiveSet.empty T d).size = 0 := by rfl

/-- Distributional derivative measure `∑ i, A.weight i • (A.jump i).toMeasure` of an
`ActiveSet`. -/
def ActiveSet.measure {T : ℝ} {d : ℕ} (A : ActiveSet T d) : BVMeas T d :=
  ∑ i, A.weight i • (A.jump i).toMeasure

theorem ActiveSet.measure_def {T : ℝ} {d : ℕ} (A : ActiveSet T d) :
    A.measure = ∑ i, A.weight i • (A.jump i).toMeasure := by rfl

/-- Sum of positive active jump weights `∑ i, A.weight i`. -/
def ActiveSet.totalWeight {T : ℝ} {d : ℕ} (A : ActiveSet T d) : ℝ :=
  ∑ i, A.weight i

theorem ActiveSet.totalWeight_def {T : ℝ} {d : ℕ} (A : ActiveSet T d) :
    A.totalWeight = ∑ i, A.weight i := by rfl

theorem ActiveSet.totalWeight_nonneg {T : ℝ} {d : ℕ} (A : ActiveSet T d) :
    0 ≤ A.totalWeight :=
  Finset.sum_nonneg fun i _ ↦ (A.weight_pos i).le

/-- Total variation bound `‖A.measure‖ ≤ A.totalWeight`. -/
theorem ActiveSet.norm_measure_le {T : ℝ} {d : ℕ} (A : ActiveSet T d) :
    ‖A.measure‖ ≤ A.totalWeight := by
  rw [ActiveSet.measure_def, ActiveSet.totalWeight_def]
  calc ‖∑ i, A.weight i • (A.jump i).toMeasure‖
      ≤ ∑ i, ‖A.weight i • (A.jump i).toMeasure‖ := norm_sum_le _ _
    _ = ∑ i, A.weight i := Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (A.weight_pos i).le, ActiveJump.norm_toMeasure, mul_one]

/-- BV iterate `B(A.measure, c)` determined by an active set `A` and offset `c`. -/
def ActiveSet.iterate {T : ℝ} {d : ℕ} (hT : 0 < T) (A : ActiveSet T d)
    (c : EuclideanSpace ℝ (Fin d)) : BVSpace T d :=
  VectorIntervalBV.operatorB hT (A.measure, c)

theorem ActiveSet.iterate_def {T : ℝ} {d : ℕ} (hT : 0 < T) (A : ActiveSet T d)
    (c : EuclideanSpace ℝ (Fin d)) :
    A.iterate hT c = VectorIntervalBV.operatorB hT (A.measure, c) := by rfl

@[simp]
theorem ActiveSet.derivMeasure_iterate {T : ℝ} {d : ℕ} (hT : 0 < T) (A : ActiveSet T d)
    (c : EuclideanSpace ℝ (Fin d)) :
    (A.iterate hT c).derivMeasure = A.measure := by
  rw [ActiveSet.iterate_def, VectorIntervalBV.derivMeasure_operatorB]

@[simp]
theorem ActiveSet.meanValue_iterate {T : ℝ} {d : ℕ} (hT : 0 < T) (A : ActiveSet T d)
    (c : EuclideanSpace ℝ (Fin d)) :
    (A.iterate hT c).meanValue = c := by
  rw [ActiveSet.iterate_def, VectorIntervalBV.meanValue_operatorB]

/-- Concrete non-degenerate `ActiveSet` witness on `(0, 1) × ℝ²` with one jump at `1 / 2`. -/
example : ActiveSet 1 2 :=
  { size := 1
    weight := fun _ ↦ 1
    jump := fun _ ↦
      { pos := ⟨1 / 2, by norm_num, by norm_num⟩
        dir := EuclideanSpace.single 0 1
        dir_norm := by simp }
    weight_pos := fun _ ↦ zero_lt_one }

end ActiveSets

/-! ### 2. Finite-dimensional subproblem: existence and KKT conditions -/

section Subproblem

variable {T : ℝ} {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Linear combination `∑ i, μ i • (v i).toMeasure` of normalized Dirac jumps. -/
def activeCombo {m : ℕ} (v : Fin m → ActiveJump T d) (μ : Fin m → ℝ) : BVMeas T d :=
  ∑ i, μ i • (v i).toMeasure

theorem activeCombo_def {m : ℕ} (v : Fin m → ActiveJump T d) (μ : Fin m → ℝ) :
    activeCombo v μ = ∑ i, μ i • (v i).toMeasure := by rfl

theorem norm_activeCombo_le {m : ℕ} (v : Fin m → ActiveJump T d) {μ : Fin m → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) :
    ‖activeCombo v μ‖ ≤ ∑ i, μ i := by
  rw [activeCombo_def]
  calc ‖∑ i, μ i • (v i).toMeasure‖
      ≤ ∑ i, ‖μ i • (v i).toMeasure‖ := norm_sum_le _ _
    _ = ∑ i, μ i := Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hμ i), ActiveJump.norm_toMeasure, mul_one]

/-- Finite-dimensional subproblem objective
`(μ, c) ↦ F(calK hT K (∑ i, μ i • (v i).toMeasure, c)) + β * ∑ i, μ i`. -/
def subproblemObj (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) {m : ℕ} (v : Fin m → ActiveJump T d)
    (μ : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin d)) : ℝ :=
  F (calK hT K (activeCombo v μ, c)) + β * ∑ i, μ i

theorem subproblemObj_def (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) {m : ℕ} (v : Fin m → ActiveJump T d)
    (μ : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    subproblemObj hT K F β v μ c = F (calK hT K (activeCombo v μ, c)) + β * ∑ i, μ i := by rfl

/-- Optimality predicate for the finite-dimensional subproblem over `ℝ^m_+ × ℝ^d`. -/
def IsSubproblemMin (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) {m : ℕ} (v : Fin m → ActiveJump T d)
    (μ : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, 0 ≤ μ i) ∧
    ∀ (μ' : Fin m → ℝ) (c' : EuclideanSpace ℝ (Fin d)),
      (∀ i, 0 ≤ μ' i) → subproblemObj hT K F β v μ c ≤ subproblemObj hT K F β v μ' c'

theorem isSubproblemMin_def (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) {m : ℕ} (v : Fin m → ActiveJump T d)
    (μ : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    IsSubproblemMin hT K F β v μ c =
      ((∀ i, 0 ≤ μ i) ∧
        ∀ (μ' : Fin m → ℝ) (c' : EuclideanSpace ℝ (Fin d)),
          (∀ i, 0 ≤ μ' i) → subproblemObj hT K F β v μ c ≤ subproblemObj hT K F β v μ' c') := by
  rfl

@[simp, grind =]
theorem isSubproblemMin_iff (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) {m : ℕ} (v : Fin m → ActiveJump T d)
    (μ : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    IsSubproblemMin hT K F β v μ c ↔
      (∀ i, 0 ≤ μ i) ∧
        ∀ (μ' : Fin m → ℝ) (c' : EuclideanSpace ℝ (Fin d)),
          (∀ i, 0 ≤ μ' i) → subproblemObj hT K F β v μ c ≤ subproblemObj hT K F β v μ' c' := by
  rfl

private lemma continuous_activeCombo {m : ℕ} (v : Fin m → ActiveJump T d) :
    Continuous (activeCombo v) := by
  have heq : activeCombo v = fun μ ↦ ∑ i, μ i • (v i).toMeasure := funext (activeCombo_def v)
  rw [heq]
  fun_prop

private lemma norm_operatorB_le_sublevel {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} {C₀ R_bv : ℝ}
    (hR_bv : ∀ x : BVSpace T d, bvObjective hT K F β x ≤ C₀ → ‖x‖ ≤ R_bv)
    {m : ℕ} {v : Fin m → ActiveJump T d} {μ : Fin m → ℝ} {c : EuclideanSpace ℝ (Fin d)}
    (hμ : ∀ i, 0 ≤ μ i) (hle : subproblemObj hT K F β v μ c ≤ C₀) :
    ‖VectorIntervalBV.operatorB hT (activeCombo v μ, c)‖ ≤ R_bv := by
  refine hR_bv _ ?_
  calc bvObjective hT K F β (VectorIntervalBV.operatorB hT (activeCombo v μ, c))
      = F (calK hT K (activeCombo v μ, c)) + β * ‖activeCombo v μ‖ := by
          rw [bvObjective_operatorB, sparseObjective_def]
    _ ≤ subproblemObj hT K F β v μ c := by
          rw [subproblemObj_def]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_activeCombo_le v hμ) hβ.le)
    _ ≤ C₀ := hle

private lemma norm_activeCombo_and_offset_le_sublevel {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} {C₀ R_bv : ℝ}
    (hR_bv : ∀ x : BVSpace T d, bvObjective hT K F β x ≤ C₀ → ‖x‖ ≤ R_bv)
    {m : ℕ} {v : Fin m → ActiveJump T d} {μ : Fin m → ℝ} {c : EuclideanSpace ℝ (Fin d)}
    (hμ : ∀ i, 0 ≤ μ i) (hle : subproblemObj hT K F β v μ c ≤ C₀) :
    ‖activeCombo v μ‖ ≤ max R_bv 0 ∧ ‖c‖ ≤ max 1 T⁻¹ * max R_bv 0 := by
  have hp_bv := norm_operatorB_le_sublevel hβ hR_bv hμ hle
  have hp_poinc := VectorIntervalBV.norm_derivMeasure_add_norm_meanValue_le hT
    (VectorIntervalBV.operatorB hT (activeCombo v μ, c))
  rw [VectorIntervalBV.derivMeasure_operatorB, VectorIntervalBV.meanValue_operatorB,
    sub_zero] at hp_poinc
  have h1 : ‖activeCombo v μ‖ ≤ max R_bv 0 := by
    have hdm := VectorIntervalBV.norm_derivMeasure_le
      (VectorIntervalBV.operatorB hT (activeCombo v μ, c))
    rw [VectorIntervalBV.derivMeasure_operatorB] at hdm
    exact hdm.trans (hp_bv.trans (le_max_left R_bv 0))
  have h2 : ‖c‖ ≤ max 1 T⁻¹ * max R_bv 0 := by
    calc ‖c‖ ≤ ‖activeCombo v μ‖ + ‖c‖ := le_add_of_nonneg_left (norm_nonneg _)
      _ ≤ max 1 T⁻¹ * ‖VectorIntervalBV.operatorB hT (activeCombo v μ, c)‖ := hp_poinc
      _ ≤ max 1 T⁻¹ * max R_bv 0 :=
          mul_le_mul_of_nonneg_left (hp_bv.trans (le_max_left _ _)) (by positivity)
  exact ⟨h1, h2⟩

/-- Existence of a global minimizer for the finite-dimensional subproblem `subproblemObj` over
`ℝ^m_+ × ℝ^d`. -/
theorem exists_isSubproblemMin (hT : 0 < T) {β : ℝ} (hβ : 0 < β)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β))
    {m : ℕ} (v : Fin m → ActiveJump T d) :
    ∃ (μ : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin d)),
      IsSubproblemMin hT K F β v μ c := by
  let obj : (Fin m → ℝ) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ subproblemObj hT K F β v p.1 p.2
  have hobj_cont : Continuous obj := by
    have h_map : Continuous (fun p : (Fin m → ℝ) × EuclideanSpace ℝ (Fin d) ↦
        (activeCombo v p.1, p.2)) :=
      ((continuous_activeCombo v).comp continuous_fst).prodMk continuous_snd
    have h_sum : Continuous (fun p : (Fin m → ℝ) × EuclideanSpace ℝ (Fin d) ↦
        β * ∑ i, p.1 i) := by
      have h_fin : ∀ s : Finset (Fin m),
          Continuous (fun p : (Fin m → ℝ) × EuclideanSpace ℝ (Fin d) ↦ ∑ i ∈ s, p.1 i) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp only [Finset.sum_empty]; exact continuous_const
        | cons a s ha ih =>
          simp only [Finset.sum_cons]
          exact ((continuous_apply a).comp continuous_fst).add ih
      exact continuous_const.mul (h_fin Finset.univ)
    exact (hF_diff.continuous.comp ((calK hT K).continuous.comp h_map)).add h_sum
  let C₀ : ℝ := obj (0, 0)
  let S : Set ((Fin m → ℝ) × EuclideanSpace ℝ (Fin d)) :=
    { p | (∀ i, 0 ≤ p.1 i) ∧ obj p ≤ C₀ }
  have hS_ne : S.Nonempty := ⟨(0, 0), fun _ ↦ le_rfl, le_rfl⟩
  have hS_closed : IsClosed S := by
    have h_nonneg : IsClosed { p : (Fin m → ℝ) × EuclideanSpace ℝ (Fin d) | ∀ i, 0 ≤ p.1 i } := by
      have : { p : (Fin m → ℝ) × EuclideanSpace ℝ (Fin d) | ∀ i, 0 ≤ p.1 i } =
          ⋂ i : Fin m, { p : (Fin m → ℝ) × EuclideanSpace ℝ (Fin d) | 0 ≤ p.1 i } := by
        ext p; simp
      rw [this]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const ((continuous_apply i).comp
        continuous_fst)
    exact h_nonneg.inter (isClosed_le hobj_cont continuous_const)
  obtain ⟨R_bv, hR_bv⟩ := exists_norm_le_of_le_of_isRadiallyUnbounded h_unbdd C₀
  have hS_bdd : Bornology.IsBounded S := by
    let C_mean : ℝ := max 1 T⁻¹ * max R_bv 0
    let R_q : ℝ := max R_bv 0
    have hF_low : ∀ p ∈ S, F 0 - ‖fderiv ℝ F 0‖ * (‖calK hT K‖ * max R_q C_mean) ≤
        F (calK hT K (activeCombo v p.1, p.2)) := by
      intro p hp
      obtain ⟨h1, h2⟩ := norm_activeCombo_and_offset_le_sublevel hβ hR_bv hp.1 hp.2
      have h_norm_p : ‖(activeCombo v p.1, p.2)‖ ≤ max R_q C_mean := by
        change max ‖activeCombo v p.1‖ ‖p.2‖ ≤ max R_q C_mean
        exact max_le (h1.trans (le_max_left _ _)) (h2.trans (le_max_right _ _))
      have h_lin : F 0 - ‖fderiv ℝ F 0‖ * (‖calK hT K‖ * max R_q C_mean) ≤
          F 0 - ‖fderiv ℝ F 0‖ * ‖calK hT K (activeCombo v p.1, p.2)‖ := by
        gcongr
        exact ((calK hT K).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left h_norm_p (norm_nonneg _))
      have h_aff : F 0 - ‖fderiv ℝ F 0‖ * ‖calK hT K (activeCombo v p.1, p.2)‖ ≤
          F (calK hT K (activeCombo v p.1, p.2)) := by
        let y := calK hT K (activeCombo v p.1, p.2)
        let φ : ℝ → ℝ := fun t ↦ F (t • y)
        have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) φ := ⟨convex_Icc 0 1, fun s _ t _ a b ha hb hab ↦ by
          change F ((a * s + b * t) • y) ≤ a • F (s • y) + b • F (t • y)
          have hpt : (a * s + b * t) • y = a • (s • y) + b • (t • y) := by module
          rw [hpt]
          exact hF_conv.2 (mem_univ _) (mem_univ _) ha hb hab⟩
        have hγ : HasDerivAt (fun t : ℝ ↦ t • y) y 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const y
        have hF1 := (contDiff_one_iff_fderiv.mp hF_diff).1 0
        have hf0 : HasFDerivAt F (fderiv ℝ F 0) ((0 : ℝ) • y) := by simpa using hF1.hasFDerivAt
        have hderiv : HasDerivAt φ (fderiv ℝ F 0 y) 0 := hf0.comp_hasDerivAt 0 hγ
        have hslope := ConvexOn.le_slope_of_hasDerivAt hconv (left_mem_Icc.mpr zero_le_one)
          (right_mem_Icc.mpr zero_le_one) zero_lt_one hderiv
        rw [slope_def_field, sub_zero, div_one] at hslope
        have hφ0 : φ 0 = F 0 := by simp [φ]
        have hφ1 : φ 1 = F y := by simp [φ]
        have hop : -(‖fderiv ℝ F 0‖ * ‖y‖) ≤ fderiv ℝ F 0 y := by
          have := (fderiv ℝ F 0).le_opNorm y
          rw [Real.norm_eq_abs, abs_le] at this
          exact this.1
        linarith
      exact h_lin.trans h_aff
    let F_min : ℝ := F 0 - ‖fderiv ℝ F 0‖ * (‖calK hT K‖ * max R_q C_mean)
    let R_μ : ℝ := max ((C₀ - F_min) / β) 0
    have h_bound : ∀ p ∈ S, ‖p‖ ≤ max R_μ C_mean := fun p hp ↦ by
      have hp2 : ‖p.2‖ ≤ C_mean :=
        (norm_activeCombo_and_offset_le_sublevel hβ hR_bv hp.1 hp.2).2
      have hp1 : ‖p.1‖ ≤ R_μ := by
        have hsum_le : β * ∑ i, p.1 i ≤ C₀ - F_min := by
          have hFl := hF_low p hp
          have hC₀ := hp.2
          dsimp only [obj, subproblemObj] at hC₀
          linarith
        have hsum_le' : ∑ i, p.1 i ≤ R_μ := by
          rw [← le_div_iff₀' hβ] at hsum_le
          exact hsum_le.trans (le_max_left _ _)
        refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).mpr fun i ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (hp.1 i)]
        exact (Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ i)).trans hsum_le'
      change max ‖p.1‖ ‖p.2‖ ≤ max R_μ C_mean
      exact max_le (hp1.trans (le_max_left _ _)) (hp2.trans (le_max_right _ _))
    exact isBounded_iff_forall_norm_le.mpr ⟨max R_μ C_mean, h_bound⟩
  have hS_comp : IsCompact S := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, hS_bdd⟩
  obtain ⟨⟨μ, c⟩, hmc_mem, hmc_min⟩ := hS_comp.exists_isMinOn hS_ne hobj_cont.continuousOn
  refine ⟨μ, c, hmc_mem.1, fun μ' c' hμ' ↦ ?_⟩
  rcases le_or_gt (obj (μ', c')) C₀ with hle | hgt
  · exact hmc_min ⟨hμ', hle⟩
  · exact hmc_mem.2.trans hgt.le

end Subproblem

section KKT

variable {T : ℝ} {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [CompleteSpace Y]

private lemma isSubproblemMin_iff_variational (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (β : ℝ) {m : ℕ} (v : Fin m → ActiveJump T d)
    (μ : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    IsSubproblemMin hT K F β v μ c ↔
      (∀ i, 0 ≤ μ i) ∧
      ∀ (μ' : Fin m → ℝ) (c' : EuclideanSpace ℝ (Fin d)), (∀ i, 0 ≤ μ' i) →
        0 ≤ ⟪gradF F (obsOp hT K (VectorIntervalBV.operatorB hT (activeCombo v μ, c))),
            calK hT K (activeCombo v (μ' - μ), c' - c)⟫_ℝ +
          β * ∑ i, (μ' i - μ i) := by
  let u := VectorIntervalBV.operatorB hT (activeCombo v μ, c)
  let q := activeCombo v μ
  have hF1 : Differentiable ℝ F := (contDiff_one_iff_fderiv.mp hF_diff).1
  rw [isSubproblemMin_iff]
  refine and_congr_right fun hμ ↦ ⟨fun hmin μ' c' hμ' ↦ ?_, fun hvar μ' c' hμ' ↦ ?_⟩
  · let δq := activeCombo v (μ' - μ)
    let δc := c' - c
    let z := calK hT K (δq, δc)
    let y₀ := obsOp hT K u
    have hy₀ : calK hT K (q, c) = y₀ := by rw [calK_apply]
    let φ : ℝ → ℝ := fun t ↦ F (y₀ + t • z)
    have hγ : HasDerivAt (fun t : ℝ ↦ y₀ + t • z) z 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add y₀
    have hf0 : HasFDerivAt F (fderiv ℝ F y₀) (y₀ + (0 : ℝ) • z) := by
      simpa using (hF1 y₀).hasFDerivAt
    have hφ_deriv : HasDerivAt φ ⟪gradF F y₀, z⟫_ℝ 0 := by
      rw [inner_gradF_eq_fderiv]; exact hf0.comp_hasDerivAt 0 hγ
    have hslope_lim : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 ⟪gradF F y₀, z⟫_ℝ) :=
      (hasDerivAt_iff_tendsto_slope.mp hφ_deriv).mono_left
        (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
    have h_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), -(β * ∑ i, (μ' i - μ i)) ≤ slope φ 0 t := by
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      let μt : Fin m → ℝ := fun i ↦ (1 - t) * μ i + t * μ' i
      let ct : EuclideanSpace ℝ (Fin d) := c + t • (c' - c)
      have hμt : ∀ i, 0 ≤ μt i := fun i ↦
        add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hμ i)) (mul_nonneg ht.1.le (hμ' i))
      have hmin_t := hmin μt ct hμt
      rw [subproblemObj_def, subproblemObj_def, hy₀] at hmin_t
      have hcombo : activeCombo v μt = q + t • δq := by
        have hadd : (fun i ↦ μt i • (v i).toMeasure) =
            fun i ↦ μ i • (v i).toMeasure + t • ((μ' i - μ i) • (v i).toMeasure) := by
          funext i
          dsimp only [μt]
          rw [← smul_assoc, ← add_smul, smul_eq_mul]
          exact congrArg (· • (v i).toMeasure) (by ring)
        simp only [activeCombo_def, q, δq, Pi.sub_apply, hadd, Finset.sum_add_distrib,
          Finset.smul_sum]
      have h_calK : calK hT K (activeCombo v μt, ct) = y₀ + t • z := by
        have hp : (activeCombo v μt, ct) = (q, c) + t • (δq, δc) := by
          ext <;> simp [hcombo, ct, δc]
        rw [hp, map_add, map_smul, hy₀]
      have h_sum_t : ∑ i, μt i = (∑ i, μ i) + t * ∑ i, (μ' i - μ i) := by
        simp only [μt]
        calc ∑ i, ((1 - t) * μ i + t * μ' i)
            = ∑ i, (μ i + t * (μ' i - μ i)) := Finset.sum_congr rfl fun i _ ↦ by ring
          _ = (∑ i, μ i) + t * ∑ i, (μ' i - μ i) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h_calK, h_sum_t] at hmin_t
      have h_diff : t * (-(β * ∑ i, (μ' i - μ i))) ≤ φ t - φ 0 := by
        have hφ0 : φ 0 = F y₀ := by simp [φ]
        have hφt : φ t = F (y₀ + t • z) := rfl
        linarith
      rw [slope_def_field, sub_zero, le_div_iff₀ ht.1]
      linarith
    have h_le := ge_of_tendsto hslope_lim h_ev
    linarith
  · rw [subproblemObj_def, subproblemObj_def]
    have hy : calK hT K (activeCombo v μ, c) = obsOp hT K u := by rw [calK_apply]
    have hdiff : calK hT K (activeCombo v μ', c') - calK hT K (activeCombo v μ, c) =
        calK hT K (activeCombo v (μ' - μ), c' - c) := by
      rw [← map_sub]
      refine congrArg (calK hT K) (Prod.ext ?_ rfl)
      change activeCombo v μ' - activeCombo v μ = activeCombo v (μ' - μ)
      simp only [activeCombo_def, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    have hconv := gradF_sub_le hF_conv hF1 (obsOp hT K u) (calK hT K (activeCombo v μ', c'))
    rw [← hy, hdiff, hy] at hconv
    have hv := hvar μ' c' hμ'
    have hsum : ∑ i, (μ' i - μ i) = (∑ i, μ' i) - ∑ i, μ i := by rw [Finset.sum_sub_distrib]
    rw [hsum] at hv
    rw [hy]
    linarith

/-- First-order KKT optimality conditions for the finite-dimensional subproblem
`IsSubproblemMin`. -/
theorem isSubproblemMin_iff_kkt (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (β : ℝ) {m : ℕ} (v : Fin m → ActiveJump T d)
    (μ : Fin m → ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    IsSubproblemMin hT K F β v μ c ↔
      (∀ i, 0 ≤ μ i) ∧
        dualCurve hT K F (VectorIntervalBV.operatorB hT (activeCombo v μ, c)) T = 0 ∧
        (∀ i, ⟪dualCurve hT K F (VectorIntervalBV.operatorB hT (activeCombo v μ, c))
            ((v i).pos : ℝ), (v i).dir⟫_ℝ ≤ β) ∧
        (∀ i, 0 < μ i →
          ⟪dualCurve hT K F (VectorIntervalBV.operatorB hT (activeCombo v μ, c))
            ((v i).pos : ℝ), (v i).dir⟫_ℝ = β) := by
  let u := VectorIntervalBV.operatorB hT (activeCombo v μ, c)
  rw [isSubproblemMin_iff_variational hT K hF_conv hF_diff β v μ c]
  refine and_congr_right fun hμ ↦ ⟨fun hvar ↦ ?_, fun ⟨hT0, hle, heq⟩ μ' c' hμ' ↦ ?_⟩
  · have hc_zero : ∀ δc : EuclideanSpace ℝ (Fin d),
        0 ≤ ⟪gradF F (obsOp hT K u), calK hT K (0, δc)⟫_ℝ := fun δc ↦ by
      have h1 := hvar μ (c + δc) hμ
      have hsub : activeCombo v (μ - μ) = 0 := by simp [activeCombo_def]
      rw [hsub, add_sub_cancel_left] at h1
      simpa using h1
    have hT0 : dualCurve hT K F u T = 0 := by
      have hc_eq : ∀ δc : EuclideanSpace ℝ (Fin d), ⟪δc, dualCurve hT K F u T⟫_ℝ = 0 := fun δc ↦ by
        have hpos : 0 ≤ ⟪δc, dualCurve hT K F u T⟫_ℝ := by
          simpa only [inner_gradF_calK_zero_left] using hc_zero δc
        have hneg : 0 ≤ -⟪δc, dualCurve hT K F u T⟫_ℝ := by
          simpa only [inner_gradF_calK_zero_left, inner_neg_left] using hc_zero (-δc)
        linarith
      have hsq : ‖dualCurve hT K F u T‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq]; exact hc_eq _
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    let p := dualCurveC0 hT K F u hT0
    have h_inner_combo : ∀ (w : Fin m → ℝ),
        ⟪gradF F (obsOp hT K u), calK hT K (activeCombo v w, 0)⟫_ℝ =
          -∑ i, w i * ⟪p (v i).pos, (v i).dir⟫_ℝ := fun w ↦ by
      rw [inner_gradF_calK_zero_eq_neg_toC0Dual hT K F u hT0]
      simp only [activeCombo_def, VectorMeasure.toC0Dual_sum, VectorMeasure.toC0Dual_smul,
        sum_apply, smul_apply, smul_eq_mul, ActiveJump.toC0Dual_toMeasure]
      rfl
    have hle : ∀ i, ⟪dualCurve hT K F u ((v i).pos : ℝ), (v i).dir⟫_ℝ ≤ β := fun i ↦ by
      let μ' : Fin m → ℝ := fun j ↦ μ j + if j = i then 1 else 0
      have hμ' : ∀ j, 0 ≤ μ' j := fun j ↦ by dsimp [μ']; split_ifs <;> linarith [hμ j]
      have h1 := hvar μ' c hμ'
      have hdiff : μ' - μ = fun j ↦ if j = i then (1 : ℝ) else 0 := by
        ext j; simp [μ']
      have hsum_eq : ∑ j, (μ' j - μ j) = 1 := by
        have : (fun j ↦ μ' j - μ j) = fun j ↦ if j = i then (1 : ℝ) else 0 := hdiff
        simp [this]
      rw [sub_self, hdiff, h_inner_combo, hsum_eq] at h1
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
      rw [← dualCurveC0_apply hT K F u hT0 (v i).pos]
      linarith
    have heq : ∀ i, 0 < μ i →
        ⟪dualCurve hT K F u ((v i).pos : ℝ), (v i).dir⟫_ℝ = β := fun i hi ↦ by
      let μ' : Fin m → ℝ := fun j ↦ if j = i then 0 else μ j
      have hμ' : ∀ j, 0 ≤ μ' j := fun j ↦ by dsimp [μ']; split_ifs <;> [exact le_rfl; exact hμ j]
      have h1 := hvar μ' c hμ'
      have hdiff : μ' - μ = fun j ↦ if j = i then -μ i else 0 := by
        ext j; dsimp [μ']; split_ifs with h <;> simp [h]
      have hsum_eq : ∑ j, (μ' j - μ j) = -μ i := by
        have : (fun j ↦ μ' j - μ j) = fun j ↦ if j = i then -μ i else 0 := hdiff
        simp [this]
      rw [sub_self, hdiff, h_inner_combo, hsum_eq] at h1
      simp only [ite_mul, neg_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
      have hge : β * μ i ≤ ⟪p (v i).pos, (v i).dir⟫_ℝ * μ i := by linarith
      have hge' : β ≤ ⟪p (v i).pos, (v i).dir⟫_ℝ := (mul_le_mul_iff_left₀ hi).mp hge
      rw [dualCurveC0_apply] at hge'
      exact le_antisymm (hle i) hge'
    exact ⟨hT0, hle, heq⟩
  · have hsplit : calK hT K (activeCombo v (μ' - μ), c' - c) =
        calK hT K (activeCombo v (μ' - μ), 0) + calK hT K (0, c' - c) := by
      have hp : (activeCombo v (μ' - μ), c' - c) =
          (activeCombo v (μ' - μ), (0 : EuclideanSpace ℝ (Fin d))) + (0, c' - c) := by
        ext <;> simp
      rw [hp, map_add]
    rw [hsplit, inner_add_right, inner_gradF_calK_zero_left, hT0, inner_zero_right, add_zero,
      inner_gradF_calK_zero_eq_neg_toC0Dual hT K F u hT0]
    simp only [activeCombo_def, Pi.sub_apply, VectorMeasure.toC0Dual_sum,
      VectorMeasure.toC0Dual_smul, sum_apply, smul_apply,
      smul_eq_mul, ActiveJump.toC0Dual_toMeasure, dualCurveC0_apply]
    have hterm : ∀ i, 0 ≤ (μ' i - μ i) *
        (β - ⟪dualCurve hT K F u ((v i).pos : ℝ), (v i).dir⟫_ℝ) := fun i ↦ by
      rcases eq_or_lt_of_le (hμ i) with h0 | hpos
      · have h1 : 0 ≤ μ' i - μ i := by linarith [hμ' i]
        have h2 : 0 ≤ β - ⟪dualCurve hT K F u ((v i).pos : ℝ), (v i).dir⟫_ℝ :=
          sub_nonneg.mpr (hle i)
        exact mul_nonneg h1 h2
      · rw [heq i hpos, sub_self, mul_zero]
    have hsum_nn : 0 ≤ ∑ i, (μ' i - μ i) *
        (β - ⟪dualCurve hT K F u ((v i).pos : ℝ), (v i).dir⟫_ℝ) :=
      Finset.sum_nonneg fun i _ ↦ hterm i
    have h_alg : ∑ i, (μ' i - μ i) *
          (β - ⟪dualCurve hT K F u ((v i).pos : ℝ), (v i).dir⟫_ℝ) =
        (-∑ i, (μ' i - μ i) * ⟪dualCurve hT K F u ((v i).pos : ℝ), (v i).dir⟫_ℝ) +
          β * ∑ i, (μ' i - μ i) := by
      calc ∑ i, (μ' i - μ i) * (β - ⟪dualCurve hT K F u ((v i).pos : ℝ), (v i).dir⟫_ℝ)
          = ∑ i, ((μ' i - μ i) * β -
              (μ' i - μ i) * ⟪dualCurve hT K F u ((v i).pos : ℝ), (v i).dir⟫_ℝ) :=
            Finset.sum_congr rfl fun i _ ↦ mul_sub _ _ _
        _ = (∑ i, (μ' i - μ i) * β) -
              ∑ i, (μ' i - μ i) * ⟪dualCurve hT K F u ((v i).pos : ℝ), (v i).dir⟫_ℝ :=
            Finset.sum_sub_distrib _ _
        _ = (-∑ i, (μ' i - μ i) * ⟪dualCurve hT K F u ((v i).pos : ℝ), (v i).dir⟫_ℝ) +
              β * ∑ i, (μ' i - μ i) := by
            rw [← Finset.sum_mul, mul_comm _ β, sub_eq_neg_add]
    linarith

end KKT

/-! ### 3. Active-set pruning and global extrema of `C₀` curves -/

section PruningAndMax

/-- Prune zero-weight entries from `(v, μ)` to obtain a strictly positive `ActiveSet`. -/
def pruneActiveSet {T : ℝ} {d m : ℕ} (v : Fin m → ActiveJump T d) (μ : Fin m → ℝ) :
    ActiveSet T d :=
  let s : Finset (Fin m) := Finset.univ.filter (fun i ↦ 0 < μ i)
  let e : Fin s.card ≃o s := s.orderIsoOfFin rfl
  { size := s.card
    weight := fun j ↦ μ (e j).1
    jump := fun j ↦ v (e j).1
    weight_pos := fun j ↦ (Finset.mem_filter.mp (e j).2).2 }

/-- Pruning preserves the measure when all weights are nonnegative. -/
theorem measure_pruneActiveSet {T : ℝ} {d m : ℕ} (v : Fin m → ActiveJump T d) {μ : Fin m → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) :
    (pruneActiveSet v μ).measure = activeCombo v μ := by
  let s : Finset (Fin m) := Finset.univ.filter (fun i ↦ 0 < μ i)
  let e : Fin s.card ≃o s := s.orderIsoOfFin rfl
  rw [ActiveSet.measure_def, activeCombo_def]
  change (∑ j : Fin s.card, μ (e j).1 • (v (e j).1).toMeasure) = ∑ i : Fin m, μ i • (v i).toMeasure
  have h1 : (∑ j : Fin s.card, μ (e j).1 • (v (e j).1).toMeasure) =
      ∑ x : s, μ x.1 • (v x.1).toMeasure :=
    Fintype.sum_equiv e.toEquiv _ _ fun _ ↦ rfl
  have h2 : (∑ x : s, μ x.1 • (v x.1).toMeasure) = ∑ i ∈ s, μ i • (v i).toMeasure :=
    Finset.sum_coe_sort s (fun i ↦ μ i • (v i).toMeasure)
  rw [h1, h2]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
  have hi_le : μ i ≤ 0 := by simpa [s] using hi
  rw [le_antisymm hi_le (hμ i), zero_smul]

/-- Pruning preserves the weight sum when all weights are nonnegative. -/
theorem totalWeight_pruneActiveSet {T : ℝ} {d m : ℕ} (v : Fin m → ActiveJump T d)
    {μ : Fin m → ℝ} (hμ : ∀ i, 0 ≤ μ i) :
    (pruneActiveSet v μ).totalWeight = ∑ i, μ i := by
  let s : Finset (Fin m) := Finset.univ.filter (fun i ↦ 0 < μ i)
  let e : Fin s.card ≃o s := s.orderIsoOfFin rfl
  rw [ActiveSet.totalWeight_def]
  change (∑ j : Fin s.card, μ (e j).1) = ∑ i : Fin m, μ i
  have h1 : (∑ j : Fin s.card, μ (e j).1) = ∑ x : s, μ x.1 :=
    Fintype.sum_equiv e.toEquiv _ _ fun _ ↦ rfl
  have h2 : (∑ x : s, μ x.1) = ∑ i ∈ s, μ i := Finset.sum_coe_sort s μ
  rw [h1, h2]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
  have hi_le : μ i ≤ 0 := by simpa [s] using hi
  exact le_antisymm hi_le (hμ i)

/-- Every pruned entry `(w, u)` equals `(μ i, v i)` for some `i` with `0 < μ i`. -/
theorem exists_mem_of_pruneActiveSet {T : ℝ} {d m : ℕ} (v : Fin m → ActiveJump T d)
    (μ : Fin m → ℝ) (j : Fin (pruneActiveSet v μ).size) :
    ∃ i : Fin m, 0 < μ i ∧ (pruneActiveSet v μ).weight j = μ i ∧
      (pruneActiveSet v μ).jump j = v i := by
  let s : Finset (Fin m) := Finset.univ.filter (fun i ↦ 0 < μ i)
  let e : Fin s.card ≃o s := s.orderIsoOfFin rfl
  exact ⟨(e j).1, (Finset.mem_filter.mp (e j).2).2, rfl, rfl⟩

/-- Conversely, every index `i` with `0 < μ i` appears in `pruneActiveSet v μ`. -/
theorem exists_index_pruneActiveSet_of_pos {T : ℝ} {d m : ℕ} (v : Fin m → ActiveJump T d)
    (μ : Fin m → ℝ) {i : Fin m} (hi : 0 < μ i) :
    ∃ j : Fin (pruneActiveSet v μ).size,
      (pruneActiveSet v μ).weight j = μ i ∧ (pruneActiveSet v μ).jump j = v i := by
  let s : Finset (Fin m) := Finset.univ.filter (fun k ↦ 0 < μ k)
  let e : Fin s.card ≃o s := s.orderIsoOfFin rfl
  have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  refine ⟨e.symm ⟨i, his⟩, ?_, ?_⟩
  · change μ (e (e.symm ⟨i, his⟩)).1 = μ i
    rw [e.apply_symm_apply]
  · change v (e (e.symm ⟨i, his⟩)).1 = v i
    rw [e.apply_symm_apply]

/-- Every `p ∈ C₀((0, T); E)` attains its supremum norm `‖p‖` at some interior point
`tHat ∈ (0, T)`. -/
theorem exists_isMaxOn_norm_C0 {T : ℝ} {E : Type*} [NormedAddCommGroup E] (hT : 0 < T)
    (p : C₀(Ioo (0 : ℝ) T, E)) :
    ∃ tHat : Ioo (0 : ℝ) T, ‖p tHat‖ = ‖p‖ ∧ ∀ t : Ioo (0 : ℝ) T, ‖p t‖ ≤ ‖p tHat‖ := by
  by_cases hp : p = 0
  · refine ⟨⟨T / 2, by positivity, by linarith⟩, ?_, fun t ↦ ?_⟩
    · simp [hp]
    · simp [hp]
  · have hpos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have h_ev : ∀ᶠ t in cocompact (Ioo (0 : ℝ) T), dist (p t) 0 < ‖p‖ / 2 :=
      Metric.tendsto_nhds.mp (ZeroAtInftyContinuousMap.zero_at_infty' p) (‖p‖ / 2) (half_pos hpos)
    obtain ⟨K, hK_comp, hK_out⟩ := mem_cocompact.mp h_ev
    have hK_ne : K.Nonempty := by
      by_contra h_emp
      rw [Set.not_nonempty_iff_eq_empty] at h_emp
      have h_le : ‖p‖ ≤ ‖p‖ / 2 := (ZeroAtInftyContinuousMap.norm_le (by positivity)).mpr fun t ↦ by
        have ht : t ∈ Kᶜ := by simp [h_emp]
        have hlt : dist (p t) 0 < ‖p‖ / 2 := hK_out ht
        rw [dist_zero_right] at hlt
        exact hlt.le
      linarith
    obtain ⟨tHat, _, htHat_max⟩ := hK_comp.exists_isMaxOn hK_ne (map_continuous p).norm.continuousOn
    have h_all : ∀ t : Ioo (0 : ℝ) T, ‖p t‖ ≤ ‖p tHat‖ := fun t ↦ by
      by_cases htK : t ∈ K
      · exact htHat_max htK
      · have hlt : ‖p t‖ < ‖p‖ / 2 := by simpa [dist_zero_right] using hK_out htK
        by_contra hgt
        push Not at hgt
        have h_all_lt : ∀ s : Ioo (0 : ℝ) T, ‖p s‖ ≤ ‖p‖ / 2 := fun s ↦ by
          by_cases hsK : s ∈ K
          · exact (htHat_max hsK).trans_lt (hgt.trans hlt) |>.le
          · exact (by simpa [dist_zero_right] using hK_out hsK : ‖p s‖ < ‖p‖ / 2).le
        have h_norm_le : ‖p‖ ≤ ‖p‖ / 2 :=
          (ZeroAtInftyContinuousMap.norm_le (by positivity)).mpr h_all_lt
        linarith
    have h_eq : ‖p tHat‖ = ‖p‖ :=
      le_antisymm (p.norm_coe_le_norm tHat)
        ((ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).mpr h_all)
    exact ⟨tHat, h_eq, h_all⟩

end PruningAndMax

/-! ### 4. PDAJ sequence specification, existence, and subproblem optimality -/

section Algorithm1

variable {T : ℝ} {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [CompleteSpace Y]

/-- Specification of a Primal-Dual-Active-Jump (PDAJ) trajectory `(A, c, tHat)` starting from
initial active set `A₀`. For `k ≥ 1`, `A k` and `c k` are obtained by solving the convex
subproblem `IsSubproblemMin` and pruning zero weights; at step `k ≥ 1`, `tHat k` maximizes
`‖dualCurve hT K F (u k) t‖` over `Ioo 0 T`, and the iteration either freezes (`‖p_k‖ ≤ β`)
or appends the candidate jump `vHat_k` and resolves the subproblem. -/
def IsPDAJSequence (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) (A₀ : ActiveSet T d)
    (A : ℕ → ActiveSet T d) (c : ℕ → EuclideanSpace ℝ (Fin d))
    (tHat : ℕ → Ioo (0 : ℝ) T) : Prop :=
  A 0 = A₀ ∧
  (∃ μ₁ : Fin A₀.size → ℝ,
    IsSubproblemMin hT K F β A₀.jump μ₁ (c 1) ∧
    A 1 = pruneActiveSet A₀.jump μ₁) ∧
  ∀ k ≥ 1,
    let u_k := (A k).iterate hT (c k)
    let p_k := dualCurve hT K F u_k
    (∀ t : Ioo (0 : ℝ) T, ‖p_k (t : ℝ)‖ ≤ ‖p_k (tHat k : ℝ)‖) ∧
    (‖p_k (tHat k : ℝ)‖ ≤ β → A (k + 1) = A k ∧ c (k + 1) = c k) ∧
    (β < ‖p_k (tHat k : ℝ)‖ →
      ∃ (hpos : 0 < ‖p_k (tHat k : ℝ)‖) (μ_next : Fin ((A k).size + 1) → ℝ),
        let vHat : ActiveJump T d :=
          ⟨tHat k, ‖p_k (tHat k : ℝ)‖⁻¹ • p_k (tHat k : ℝ), by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
              inv_mul_cancel₀ hpos.ne']⟩
        IsSubproblemMin hT K F β (Fin.snoc (A k).jump vHat) μ_next (c (k + 1)) ∧
        A (k + 1) = pruneActiveSet (Fin.snoc (A k).jump vHat) μ_next)

theorem isPDAJSequence_def (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) (A₀ : ActiveSet T d)
    (A : ℕ → ActiveSet T d) (c : ℕ → EuclideanSpace ℝ (Fin d))
    (tHat : ℕ → Ioo (0 : ℝ) T) :
    IsPDAJSequence hT K F β A₀ A c tHat =
      (A 0 = A₀ ∧
      (∃ μ₁ : Fin A₀.size → ℝ,
        IsSubproblemMin hT K F β A₀.jump μ₁ (c 1) ∧
        A 1 = pruneActiveSet A₀.jump μ₁) ∧
      ∀ k ≥ 1,
        let u_k := (A k).iterate hT (c k)
        let p_k := dualCurve hT K F u_k
        (∀ t : Ioo (0 : ℝ) T, ‖p_k (t : ℝ)‖ ≤ ‖p_k (tHat k : ℝ)‖) ∧
        (‖p_k (tHat k : ℝ)‖ ≤ β → A (k + 1) = A k ∧ c (k + 1) = c k) ∧
        (β < ‖p_k (tHat k : ℝ)‖ →
          ∃ (hpos : 0 < ‖p_k (tHat k : ℝ)‖) (μ_next : Fin ((A k).size + 1) → ℝ),
            let vHat : ActiveJump T d :=
              ⟨tHat k, ‖p_k (tHat k : ℝ)‖⁻¹ • p_k (tHat k : ℝ), by
                rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
                  inv_mul_cancel₀ hpos.ne']⟩
            IsSubproblemMin hT K F β (Fin.snoc (A k).jump vHat) μ_next (c (k + 1)) ∧
            A (k + 1) = pruneActiveSet (Fin.snoc (A k).jump vHat) μ_next)) := by rfl

@[simp, grind =]
theorem isPDAJSequence_iff (hT : 0 < T)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    (F : Y → ℝ) (β : ℝ) (A₀ : ActiveSet T d)
    (A : ℕ → ActiveSet T d) (c : ℕ → EuclideanSpace ℝ (Fin d))
    (tHat : ℕ → Ioo (0 : ℝ) T) :
    IsPDAJSequence hT K F β A₀ A c tHat ↔
      A 0 = A₀ ∧
      (∃ μ₁ : Fin A₀.size → ℝ,
        IsSubproblemMin hT K F β A₀.jump μ₁ (c 1) ∧
        A 1 = pruneActiveSet A₀.jump μ₁) ∧
      ∀ k ≥ 1,
        let u_k := (A k).iterate hT (c k)
        let p_k := dualCurve hT K F u_k
        (∀ t : Ioo (0 : ℝ) T, ‖p_k (t : ℝ)‖ ≤ ‖p_k (tHat k : ℝ)‖) ∧
        (‖p_k (tHat k : ℝ)‖ ≤ β → A (k + 1) = A k ∧ c (k + 1) = c k) ∧
        (β < ‖p_k (tHat k : ℝ)‖ →
          ∃ (hpos : 0 < ‖p_k (tHat k : ℝ)‖) (μ_next : Fin ((A k).size + 1) → ℝ),
            let vHat : ActiveJump T d :=
              ⟨tHat k, ‖p_k (tHat k : ℝ)‖⁻¹ • p_k (tHat k : ℝ), by
                rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
                  inv_mul_cancel₀ hpos.ne']⟩
            IsSubproblemMin hT K F β (Fin.snoc (A k).jump vHat) μ_next (c (k + 1)) ∧
            A (k + 1) = pruneActiveSet (Fin.snoc (A k).jump vHat) μ_next) := by rfl

/-- Existence of a valid PDAJ trajectory starting from any initial active set `A₀`. -/
theorem exists_isPDAJSequence (hT : 0 < T) {β : ℝ} (hβ : 0 < β)
    (K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y)
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    (h_unbdd : IsRadiallyUnbounded (bvObjective hT K F β))
    (A₀ : ActiveSet T d) :
    ∃ (A : ℕ → ActiveSet T d) (c : ℕ → EuclideanSpace ℝ (Fin d))
      (tHat : ℕ → Ioo (0 : ℝ) T), IsPDAJSequence hT K F β A₀ A c tHat := by
  have hstep1 : ∃ (μ₁ : Fin A₀.size → ℝ) (c₁ : EuclideanSpace ℝ (Fin d)),
      IsSubproblemMin hT K F β A₀.jump μ₁ c₁ :=
    exists_isSubproblemMin hT hβ K hF_conv hF_diff h_unbdd A₀.jump
  let μ₁ := hstep1.choose
  let c₁ := hstep1.choose_spec.choose
  have hμ₁_min : IsSubproblemMin hT K F β A₀.jump μ₁ c₁ := hstep1.choose_spec.choose_spec
  let A₁ := pruneActiveSet A₀.jump μ₁
  let t₀ : Ioo (0 : ℝ) T := ⟨T / 2, by positivity, by linarith⟩
  let State := { st : ActiveSet T d × EuclideanSpace ℝ (Fin d) //
    dualCurve hT K F (st.1.iterate hT st.2) T = 0 }
  have hst1_T : dualCurve hT K F (A₁.iterate hT c₁) T = 0 := by
    have hkkt := (isSubproblemMin_iff_kkt hT K hF_conv hF_diff β A₀.jump μ₁ c₁).mp hμ₁_min
    have hu1 : A₁.iterate hT c₁ = VectorIntervalBV.operatorB hT (activeCombo A₀.jump μ₁, c₁) := by
      rw [ActiveSet.iterate_def, measure_pruneActiveSet A₀.jump hkkt.1]
    rw [hu1]
    exact hkkt.2.1
  let st₁ : State := ⟨(A₁, c₁), hst1_T⟩
  have h_next : ∀ st : State,
      ∃ (tH : Ioo (0 : ℝ) T) (st' : State),
        let u := st.1.1.iterate hT st.1.2
        let p := dualCurve hT K F u
        (∀ t : Ioo (0 : ℝ) T, ‖p (t : ℝ)‖ ≤ ‖p (tH : ℝ)‖) ∧
        (‖p (tH : ℝ)‖ ≤ β → st'.1 = st.1) ∧
        (β < ‖p (tH : ℝ)‖ →
          ∃ (hpos : 0 < ‖p (tH : ℝ)‖) (μ' : Fin (st.1.1.size + 1) → ℝ),
            let vHat : ActiveJump T d :=
              ⟨tH, ‖p (tH : ℝ)‖⁻¹ • p (tH : ℝ), by
                rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
                  inv_mul_cancel₀ hpos.ne']⟩
            IsSubproblemMin hT K F β (Fin.snoc st.1.1.jump vHat) μ' st'.1.2 ∧
            st'.1.1 = pruneActiveSet (Fin.snoc st.1.1.jump vHat) μ') := fun st ↦ by
    let u := st.1.1.iterate hT st.1.2
    let p := dualCurve hT K F u
    have hpT : p T = 0 := st.2
    obtain ⟨tH, _, htH_max⟩ := exists_isMaxOn_norm_C0 hT (dualCurveC0 hT K F u hpT)
    have htH_max' : ∀ t : Ioo (0 : ℝ) T, ‖p (t : ℝ)‖ ≤ ‖p (tH : ℝ)‖ := fun t ↦ by
      simpa only [dualCurveC0_apply] using htH_max t
    by_cases hle : ‖p (tH : ℝ)‖ ≤ β
    · exact ⟨tH, st, htH_max', fun _ ↦ rfl, fun hlt ↦ absurd hlt (not_lt.mpr hle)⟩
    · have hgt : β < ‖p (tH : ℝ)‖ := lt_of_not_ge hle
      have hpos : 0 < ‖p (tH : ℝ)‖ := hβ.trans hgt
      let vHat : ActiveJump T d :=
        ⟨tH, ‖p (tH : ℝ)‖⁻¹ • p (tH : ℝ), by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
            inv_mul_cancel₀ hpos.ne']⟩
      obtain ⟨μ', c', hmin⟩ :=
        exists_isSubproblemMin hT hβ K hF_conv hF_diff h_unbdd (Fin.snoc st.1.1.jump vHat)
      have hkkt :=
        (isSubproblemMin_iff_kkt hT K hF_conv hF_diff β (Fin.snoc st.1.1.jump vHat) μ' c').mp hmin
      let A' := pruneActiveSet (Fin.snoc st.1.1.jump vHat) μ'
      have hT' : dualCurve hT K F (A'.iterate hT c') T = 0 := by
        have hu' : A'.iterate hT c' =
            VectorIntervalBV.operatorB hT (activeCombo (Fin.snoc st.1.1.jump vHat) μ', c') := by
          rw [ActiveSet.iterate_def, measure_pruneActiveSet _ hkkt.1]
        rw [hu']
        exact hkkt.2.1
      exact ⟨tH, ⟨(A', c'), hT'⟩, htH_max', fun h ↦ absurd h (not_le.mpr hgt),
        fun _ ↦ ⟨hpos, μ', hmin, rfl⟩⟩
  let recSeq : ℕ → State := Nat.rec st₁ (fun _ st ↦ (h_next st).choose_spec.choose)
  let A : ℕ → ActiveSet T d
    | 0 => A₀
    | k + 1 => (recSeq k).1.1
  let c : ℕ → EuclideanSpace ℝ (Fin d)
    | 0 => 0
    | k + 1 => (recSeq k).1.2
  let tHat : ℕ → Ioo (0 : ℝ) T
    | 0 => t₀
    | k + 1 => (h_next (recSeq k)).choose
  refine ⟨A, c, tHat, rfl, ⟨μ₁, hμ₁_min, rfl⟩, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hspec := (h_next (recSeq m)).choose_spec.choose_spec
  refine ⟨hspec.1, fun hle ↦ ?_, fun hgt ↦ ?_⟩
  · have hEq := hspec.2.1 hle
    exact ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
  · exact hspec.2.2 hgt

/-! ### 5. Subproblem optimality, termination, and monotone decrease (`prop:optimalitysub`) -/

section OptimalitySub

private lemma jump_of_activeSet_eq {A₁ A₂ : ActiveSet T d} (h : A₁ = A₂)
    (P : ActiveJump T d → Prop) (hP : ∀ i : Fin A₂.size, P (A₂.jump i))
    (i : Fin A₁.size) : P (A₁.jump i) := by
  subst h
  exact hP i

private lemma subproblem_kkt_of_isPDAJSequence {hT : 0 < T}
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    {β : ℝ} {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) :
    ∀ k ≥ 1,
      dualCurve hT K F ((A k).iterate hT (c k)) T = 0 ∧
      (∀ i : Fin (A k).size,
        ⟪dualCurve hT K F ((A k).iterate hT (c k)) (((A k).jump i).pos : ℝ),
          ((A k).jump i).dir⟫_ℝ = β) := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    obtain ⟨μ₁, hμ₁_min, hA₁⟩ := hseq.2.1
    have hkkt := (isSubproblemMin_iff_kkt hT K hF_conv hF_diff β A₀.jump μ₁ (c 1)).mp hμ₁_min
    have hu1 : (A (0 + 1)).iterate hT (c (0 + 1)) =
        VectorIntervalBV.operatorB hT (activeCombo A₀.jump μ₁, c 1) := by
      rw [zero_add, hA₁, ActiveSet.iterate_def, measure_pruneActiveSet A₀.jump hkkt.1]
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [hu1]; exact hkkt.2.1
    · rw [hu1]
      have hmem : ∃ j : Fin A₀.size, 0 < μ₁ j ∧ (A (0 + 1)).jump i = A₀.jump j := by
        refine jump_of_activeSet_eq hA₁ (fun v ↦ ∃ j : Fin A₀.size, 0 < μ₁ j ∧ v = A₀.jump j)
          (fun j' ↦ ?_) i
        obtain ⟨j, hj, _, hjj⟩ := exists_mem_of_pruneActiveSet A₀.jump μ₁ j'
        exact ⟨j, hj, hjj⟩
      obtain ⟨j, hj_pos, hj_jump⟩ := hmem
      rw [hj_jump]
      exact hkkt.2.2.2 j hj_pos
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    have ih' := ih hm1
    have hstep := hseq.2.2 (m + 1) hm1
    dsimp only at hstep
    by_cases hle : ‖dualCurve hT K F ((A (m + 1)).iterate hT (c (m + 1)))
        (tHat (m + 1) : ℝ)‖ ≤ β
    · obtain ⟨hA_eq, hc_eq⟩ := hstep.2.1 hle
      have hu_eq : (A (m + 1 + 1)).iterate hT (c (m + 1 + 1)) =
          (A (m + 1)).iterate hT (c (m + 1)) := by rw [hA_eq, hc_eq]
      refine ⟨?_, fun i ↦ ?_⟩
      · rw [hu_eq]; exact ih'.1
      · rw [hu_eq]
        exact jump_of_activeSet_eq hA_eq
          (fun v ↦ ⟪dualCurve hT K F ((A (m + 1)).iterate hT (c (m + 1))) (v.pos : ℝ),
            v.dir⟫_ℝ = β)
          ih'.2 i
    · have hgt : β < ‖dualCurve hT K F ((A (m + 1)).iterate hT (c (m + 1)))
          (tHat (m + 1) : ℝ)‖ := lt_of_not_ge hle
      obtain ⟨hpos, μ_next, hmin, hA_eq⟩ := hstep.2.2 hgt
      let vHat : ActiveJump T d :=
        ⟨tHat (m + 1), ‖dualCurve hT K F ((A (m + 1)).iterate hT (c (m + 1)))
            (tHat (m + 1) : ℝ)‖⁻¹ •
            dualCurve hT K F ((A (m + 1)).iterate hT (c (m + 1))) (tHat (m + 1) : ℝ),
          by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
            inv_mul_cancel₀ hpos.ne']⟩
      have hkkt := (isSubproblemMin_iff_kkt hT K hF_conv hF_diff β
        (Fin.snoc (A (m + 1)).jump vHat) μ_next (c (m + 1 + 1))).mp hmin
      have hu_next : (A (m + 1 + 1)).iterate hT (c (m + 1 + 1)) =
          VectorIntervalBV.operatorB hT
            (activeCombo (Fin.snoc (A (m + 1)).jump vHat) μ_next, c (m + 1 + 1)) := by
        rw [hA_eq, ActiveSet.iterate_def, measure_pruneActiveSet _ hkkt.1]
      refine ⟨?_, fun i ↦ ?_⟩
      · rw [hu_next]; exact hkkt.2.1
      · rw [hu_next]
        let jumps : Fin ((A (m + 1)).size + 1) → ActiveJump T d :=
          Fin.snoc (α := fun _ ↦ ActiveJump T d) (A (m + 1)).jump vHat
        have hmem : ∃ j : Fin ((A (m + 1)).size + 1), 0 < μ_next j ∧
            (A (m + 1 + 1)).jump i = jumps j := by
          refine jump_of_activeSet_eq hA_eq
            (fun (v : ActiveJump T d) ↦ ∃ j : Fin ((A (m + 1)).size + 1), 0 < μ_next j ∧
              v = jumps j)
            (fun j' ↦ ?_) i
          obtain ⟨j, hj, _, hjj⟩ := exists_mem_of_pruneActiveSet jumps μ_next j'
          exact ⟨j, hj, hjj⟩
        obtain ⟨j, hj_pos, hj_jump⟩ := hmem
        rw [hj_jump]
        exact hkkt.2.2.2 j hj_pos

/-- For every `k ≥ 1` in a PDAJ sequence, `dualCurve hT K F ((A k).iterate hT (c k)) T = 0`,
so the dual curve belongs to `C₀((0, T); ℝ^d)`. -/
theorem dualCurve_T_eq_zero_of_isPDAJSequence {hT : 0 < T}
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    {β : ℝ} {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) {k : ℕ} (hk : 1 ≤ k) :
    dualCurve hT K F ((A k).iterate hT (c k)) T = 0 :=
  (subproblem_kkt_of_isPDAJSequence hF_conv hF_diff hseq k hk).1

/-- For every `k ≥ 1` and active jump `i` in `A k`, `⟪p_k t^k_i, v^k_i⟫ = β`. -/
theorem inner_dualCurve_dir_eq_beta {hT : 0 < T}
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    {β : ℝ} {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) {k : ℕ} (hk : 1 ≤ k)
    (i : Fin (A k).size) :
    ⟪dualCurve hT K F ((A k).iterate hT (c k)) (((A k).jump i).pos : ℝ),
      ((A k).jump i).dir⟫_ℝ = β :=
  (subproblem_kkt_of_isPDAJSequence hF_conv hF_diff hseq k hk).2 i

/-- Pairing identity `⟨p_k, u'_k⟩ = β * ∑ i, μ^k_i` for every `k ≥ 1`. -/
theorem toC0Dual_derivMeasure_eq {hT : 0 < T}
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    {β : ℝ} {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) {k : ℕ} (hk : 1 ≤ k) :
    let hT0 := dualCurve_T_eq_zero_of_isPDAJSequence hF_conv hF_diff hseq hk
    let p_k := dualCurveC0 hT K F ((A k).iterate hT (c k)) hT0
    VectorMeasure.toC0Dual ((A k).iterate hT (c k)).derivMeasure p_k = β * (A k).totalWeight := by
  intro hT0 p_k
  rw [ActiveSet.derivMeasure_iterate, ActiveSet.measure_def, ActiveSet.totalWeight_def,
    VectorMeasure.toC0Dual_sum]
  simp only [VectorMeasure.toC0Dual_smul, sum_apply,
    smul_apply, smul_eq_mul, ActiveJump.toC0Dual_toMeasure]
  have h_each : ∀ i : Fin (A k).size,
      (A k).weight i * ⟪p_k ((A k).jump i).pos, ((A k).jump i).dir⟫_ℝ =
        (A k).weight i * β := fun i ↦ by
    rw [dualCurveC0_apply, inner_dualCurve_dir_eq_beta hF_conv hF_diff hseq hk i]
  rw [Finset.sum_congr rfl fun i _ ↦ h_each i, ← Finset.sum_mul, mul_comm]

/-- If the active set `A k` is nonempty (`0 < (A k).size`), then `β ≤ ‖p_k‖`. -/
theorem beta_le_norm_dualCurve_of_nonempty {hT : 0 < T}
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    {β : ℝ} {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) {k : ℕ} (hk : 1 ≤ k)
    (hne : 0 < (A k).size) :
    let hT0 := dualCurve_T_eq_zero_of_isPDAJSequence hF_conv hF_diff hseq hk
    let p_k := dualCurveC0 hT K F ((A k).iterate hT (c k)) hT0
    β ≤ ‖p_k‖ := by
  intro hT0 p_k
  let i₀ : Fin (A k).size := ⟨0, hne⟩
  have heq := inner_dualCurve_dir_eq_beta hF_conv hF_diff hseq hk i₀
  have h1 : β ≤ ‖p_k ((A k).jump i₀).pos‖ * ‖((A k).jump i₀).dir‖ := by
    rw [← heq, ← dualCurveC0_apply hT K F ((A k).iterate hT (c k)) hT0]
    exact real_inner_le_norm _ _
  rw [((A k).jump i₀).dir_norm, mul_one] at h1
  exact h1.trans (p_k.norm_coe_le_norm _)

/-- Along a PDAJ sequence, the `C₀` norm of `dualCurveC0` equals `‖dualCurve ... (tHat k)‖`. -/
theorem norm_dualCurveC0_eq_tHat {hT : 0 < T}
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    {β : ℝ} {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) {k : ℕ} (hk : 1 ≤ k) :
    let hT0 := dualCurve_T_eq_zero_of_isPDAJSequence hF_conv hF_diff hseq hk
    ‖dualCurveC0 hT K F ((A k).iterate hT (c k)) hT0‖ =
      ‖dualCurve hT K F ((A k).iterate hT (c k)) (tHat k : ℝ)‖ := by
  intro hT0
  let u_k := (A k).iterate hT (c k)
  let p_k := dualCurveC0 hT K F u_k hT0
  have hmax := ((isPDAJSequence_iff hT K F β A₀ A c tHat).mp hseq).2.2 k hk
  refine le_antisymm ?_ ?_
  · refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).mpr fun t ↦ ?_
    rw [dualCurveC0_apply]; exact hmax.1 t
  · rw [← dualCurveC0_apply hT K F u_k hT0]; exact p_k.norm_coe_le_norm (tHat k)

/-- Step update characterization along a PDAJ sequence when `β < ‖p_k‖`:
gives `0 < ‖p_k (tHat k)‖`, `μ_next`, `IsSubproblemMin`, and `A (k + 1) = pruneActiveSet ...`. -/
theorem step_subproblemMin_of_beta_lt {hT : 0 < T}
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    {β : ℝ} {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) {k : ℕ} (hk : 1 ≤ k)
    (hgt : β < ‖dualCurveC0 hT K F ((A k).iterate hT (c k))
      (dualCurve_T_eq_zero_of_isPDAJSequence hF_conv hF_diff hseq hk)‖) :
    let u_k := (A k).iterate hT (c k)
    ∃ (hpos : 0 < ‖dualCurve hT K F u_k (tHat k : ℝ)‖)
      (μ_next : Fin ((A k).size + 1) → ℝ),
      let vHat : ActiveJump T d :=
        ⟨tHat k, ‖dualCurve hT K F u_k (tHat k : ℝ)‖⁻¹ • dualCurve hT K F u_k (tHat k : ℝ), by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']⟩
      IsSubproblemMin hT K F β (Fin.snoc (A k).jump vHat) μ_next (c (k + 1)) ∧
        A (k + 1) = pruneActiveSet (Fin.snoc (A k).jump vHat) μ_next := by
  have heq := norm_dualCurveC0_eq_tHat hF_conv hF_diff hseq hk
  dsimp only at heq
  rw [heq] at hgt
  exact ((isPDAJSequence_iff hT K F β A₀ A c tHat).mp hseq).2.2 k hk |>.2.2 hgt

/-- Termination step characterization along a PDAJ sequence when `‖p_k‖ ≤ β`. -/
theorem step_eq_of_norm_le {hT : 0 < T}
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    {β : ℝ} {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) {k : ℕ} (hk : 1 ≤ k)
    (hle : ‖dualCurveC0 hT K F ((A k).iterate hT (c k))
      (dualCurve_T_eq_zero_of_isPDAJSequence hF_conv hF_diff hseq hk)‖ ≤ β) :
    A (k + 1) = A k ∧ c (k + 1) = c k := by
  have heq := norm_dualCurveC0_eq_tHat hF_conv hF_diff hseq hk
  dsimp only at heq
  rw [heq] at hle
  exact ((isPDAJSequence_iff hT K F β A₀ A c tHat).mp hseq).2.2 k hk |>.2.1 hle

/-- Sufficient termination criterion: if `‖p_k‖ ≤ β` for `k ≥ 1`, then `u_k` is a global
minimizer of `bvObjective hT K F β`. -/
theorem isBVMinimizer_of_norm_dualCurve_le {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) {k : ℕ} (hk : 1 ≤ k)
    (hle : ‖dualCurveC0 hT K F ((A k).iterate hT (c k))
      (dualCurve_T_eq_zero_of_isPDAJSequence hF_conv hF_diff hseq hk)‖ ≤ β) :
    IsBVMinimizer hT K F β ((A k).iterate hT (c k)) := by
  classical
  let u_k := (A k).iterate hT (c k)
  have hT0 := dualCurve_T_eq_zero_of_isPDAJSequence hF_conv hF_diff hseq hk
  let p_k := dualCurveC0 hT K F u_k hT0
  have h_pair := toC0Dual_derivMeasure_eq hF_conv hF_diff hseq hk
  dsimp only at h_pair
  have h_norm_le : ‖u_k.derivMeasure‖ ≤ (A k).totalWeight := by
    rw [ActiveSet.derivMeasure_iterate]; exact (A k).norm_measure_le
  have h_dual_le : VectorMeasure.toC0Dual u_k.derivMeasure p_k ≤ ‖u_k.derivMeasure‖ * ‖p_k‖ :=
    (le_abs_self _).trans ((VectorMeasure.toC0Dual u_k.derivMeasure).le_opNorm p_k |>.trans_eq
      (by rw [VectorMeasure.norm_toC0Dual]))
  have h_chain : β * (A k).totalWeight ≤ β * ‖u_k.derivMeasure‖ := by
    calc β * (A k).totalWeight = VectorMeasure.toC0Dual u_k.derivMeasure p_k := h_pair.symm
      _ ≤ ‖u_k.derivMeasure‖ * ‖p_k‖ := h_dual_le
      _ ≤ ‖u_k.derivMeasure‖ * β := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ = β * ‖u_k.derivMeasure‖ := mul_comm _ _
  have h_w_eq : ‖u_k.derivMeasure‖ = (A k).totalWeight :=
    le_antisymm h_norm_le (le_of_mul_le_mul_left h_chain hβ)
  have h_pair_eq : VectorMeasure.toC0Dual u_k.derivMeasure p_k = β * ‖u_k.derivMeasure‖ := by
    rw [h_pair, h_w_eq]
  rw [isBVMinimizer_iff_firstOrder hT hβ K hF_conv hF_diff u_k]
  refine ⟨hT0, ?_, h_pair_eq⟩
  by_cases hu0 : u_k.derivMeasure = 0
  · simp only [hu0, ne_eq, not_true_eq_false, ↓reduceIte, mem_Icc]
    exact ⟨norm_nonneg _, hle⟩
  · simp only [ne_eq, hu0, not_false_eq_true, ↓reduceIte, mem_singleton_iff]
    have hpos : 0 < ‖u_k.derivMeasure‖ := norm_pos_iff.mpr hu0
    have hge : ‖u_k.derivMeasure‖ * β ≤ ‖u_k.derivMeasure‖ * ‖p_k‖ := by
      calc ‖u_k.derivMeasure‖ * β = β * ‖u_k.derivMeasure‖ := mul_comm _ _
        _ = VectorMeasure.toC0Dual u_k.derivMeasure p_k := h_pair_eq.symm
        _ ≤ ‖u_k.derivMeasure‖ * ‖p_k‖ := h_dual_le
    exact le_antisymm hle (le_of_mul_le_mul_left hge hpos)

/-- If the candidate jump at `(tHat k, ‖p_k‖⁻¹ • p_k (tHat k))` is already active in `A k`, then
`‖p_k‖ = β` and `u_k` is a minimizer of `bvObjective hT K F β`. -/
theorem isBVMinimizer_of_cand_mem {hT : 0 < T} {β : ℝ} (hβ : 0 < β)
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : ContDiff ℝ 1 F)
    {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) {k : ℕ} (hk : 1 ≤ k)
    (hpos : 0 < ‖dualCurve hT K F ((A k).iterate hT (c k)) (tHat k : ℝ)‖)
    {i : Fin (A k).size}
    (hi : (A k).jump i = ⟨tHat k,
      ‖dualCurve hT K F ((A k).iterate hT (c k)) (tHat k : ℝ)‖⁻¹ •
        dualCurve hT K F ((A k).iterate hT (c k)) (tHat k : ℝ), by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
            inv_mul_cancel₀ hpos.ne']⟩) :
    let hT0 := dualCurve_T_eq_zero_of_isPDAJSequence hF_conv hF_diff hseq hk
    let p_k := dualCurveC0 hT K F ((A k).iterate hT (c k)) hT0
    ‖p_k‖ = β ∧ IsBVMinimizer hT K F β ((A k).iterate hT (c k)) := by
  intro hT0 p_k
  have heq := inner_dualCurve_dir_eq_beta hF_conv hF_diff hseq hk i
  rw [hi] at heq
  change ⟪dualCurve hT K F ((A k).iterate hT (c k)) (tHat k : ℝ),
      ‖dualCurve hT K F ((A k).iterate hT (c k)) (tHat k : ℝ)‖⁻¹ •
        dualCurve hT K F ((A k).iterate hT (c k)) (tHat k : ℝ)⟫_ℝ = β at heq
  rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
    inv_mul_cancel₀ hpos.ne', one_mul] at heq
  have hp_norm_eq : ‖p_k‖ = ‖dualCurve hT K F ((A k).iterate hT (c k)) (tHat k : ℝ)‖ :=
    norm_dualCurveC0_eq_tHat hF_conv hF_diff hseq hk
  have hp_eq_beta : ‖p_k‖ = β := hp_norm_eq.trans heq
  exact ⟨hp_eq_beta, isBVMinimizer_of_norm_dualCurve_le hβ hF_conv hF_diff hseq hk hp_eq_beta.le⟩

/-- Monotone decrease of the upper-bound subproblem objective
`F(K u_k) + β * (A k).totalWeight` for all `k ≥ 1`. -/
theorem auxObjective_antitone {hT : 0 < T}
    {K : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Y}
    {F : Y → ℝ} {β : ℝ} {A₀ : ActiveSet T d} {A : ℕ → ActiveSet T d}
    {c : ℕ → EuclideanSpace ℝ (Fin d)} {tHat : ℕ → Ioo (0 : ℝ) T}
    (hseq : IsPDAJSequence hT K F β A₀ A c tHat) {k : ℕ} (hk : 1 ≤ k) :
    F (obsOp hT K ((A (k + 1)).iterate hT (c (k + 1)))) + β * (A (k + 1)).totalWeight ≤
      F (obsOp hT K ((A k).iterate hT (c k))) + β * (A k).totalWeight := by
  have hstep := hseq.2.2 k hk
  dsimp only at hstep
  by_cases hle : ‖dualCurve hT K F ((A k).iterate hT (c k)) (tHat k : ℝ)‖ ≤ β
  · obtain ⟨hA, hc⟩ := hstep.2.1 hle
    rw [hA, hc]
  · have hgt : β < ‖dualCurve hT K F ((A k).iterate hT (c k)) (tHat k : ℝ)‖ := lt_of_not_ge hle
    obtain ⟨hpos, μ_next, hmin, hA_eq⟩ := hstep.2.2 hgt
    let vHat : ActiveJump T d :=
      ⟨tHat k, ‖dualCurve hT K F ((A k).iterate hT (c k)) (tHat k : ℝ)‖⁻¹ •
          dualCurve hT K F ((A k).iterate hT (c k)) (tHat k : ℝ),
        by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']⟩
    let μ_feas : Fin ((A k).size + 1) → ℝ := Fin.snoc (A k).weight 0
    have hμ_feas : ∀ i, 0 ≤ μ_feas i := fun i ↦ by
      refine Fin.lastCases (by simp [μ_feas]) (fun j ↦ ?_) i
      simp [μ_feas, ((A k).weight_pos j).le]
    have hle_sub := hmin.2 μ_feas (c k) hμ_feas
    have h_lhs : subproblemObj hT K F β (Fin.snoc (A k).jump vHat) μ_next (c (k + 1)) =
        F (obsOp hT K ((A (k + 1)).iterate hT (c (k + 1)))) + β * (A (k + 1)).totalWeight := by
      rw [subproblemObj_def, hA_eq, totalWeight_pruneActiveSet _ hmin.1, ActiveSet.iterate_def,
        measure_pruneActiveSet _ hmin.1, calK_apply]
    have h_rhs : subproblemObj hT K F β (Fin.snoc (A k).jump vHat) μ_feas (c k) =
        F (obsOp hT K ((A k).iterate hT (c k))) + β * (A k).totalWeight := by
      rw [subproblemObj_def, calK_apply, ActiveSet.iterate_def, ActiveSet.measure_def,
        ActiveSet.totalWeight_def]
      have h_combo : activeCombo (Fin.snoc (A k).jump vHat) μ_feas =
          ∑ i, (A k).weight i • ((A k).jump i).toMeasure := by
        rw [activeCombo_def, Fin.sum_univ_castSucc]
        simp [μ_feas, Fin.snoc_castSucc, Fin.snoc_last]
      have h_sum : ∑ i, μ_feas i = ∑ i, (A k).weight i := by
        rw [Fin.sum_univ_castSucc]
        simp [μ_feas, Fin.snoc_castSucc, Fin.snoc_last]
      rw [h_combo, h_sum]
    linarith

end OptimalitySub

end Algorithm1

end Papers.arxiv_2106_00633

end

