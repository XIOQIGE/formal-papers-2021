module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar J. Faqir, Eric C. Kerrigan,
   "Inaccuracy matters: accounting for solution accuracy in event-triggered nonlinear model
   predictive control", arXiv:2105.13799 (v1), https://arxiv.org/abs/2105.13799. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.EventTriggered
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weighted $\ell^p$ Vector Norms, Collocation Meshes, and Quadrature Error Metrics

Paper-specific finite-dimensional weighted $\ell^p$ norm machinery on `Fin n → ℝ`, partition-mesh
wrappers built on `Order.IsStrictIntervalSubdivision`, and coordinatewise direct-collocation ODE
residual and relative error definitions for Omar J. Faqir and Eric C. Kerrigan, *"Inaccuracy
matters: accounting for solution accuracy in event-triggered nonlinear model predictive control"*
(`arXiv:2105.13799v1`), under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2105_13799

open MeasureTheory Set
open scoped ENNReal

/-! ### 1. Weighted $\ell^p$ norms on `Fin n → ℝ` -/

section WeightedLpNorm

/-- Weighted $\ell^p$ norm on `Fin n → ℝ` with coordinate weights `w : Fin n → ℝ`:
`weightedLpNorm p w x = (∑ i : Fin n, w i * |x i| ^ p) ^ (1 / p)`. -/
noncomputable def weightedLpNorm {n : ℕ} (p : ℝ) (w : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, w i * |x i| ^ p) ^ (1 / p)

/-- Definitional formula for `weightedLpNorm`. -/
theorem weightedLpNorm_def {n : ℕ} (p : ℝ) (w : Fin n → ℝ) (x : Fin n → ℝ) :
    weightedLpNorm p w x = (∑ i : Fin n, w i * |x i| ^ p) ^ (1 / p) :=
  rfl

private lemma weighted_abs_rpow_eq {p : ℝ} (hp : 0 < p) {wi : ℝ} (hwi : 0 ≤ wi) (xi : ℝ) :
    |wi ^ (1 / p) * xi| ^ p = wi * |xi| ^ p := by
  have hw_nonneg : 0 ≤ wi ^ (1 / p) := Real.rpow_nonneg hwi (1 / p)
  rw [abs_mul, abs_of_nonneg hw_nonneg, Real.mul_rpow hw_nonneg (abs_nonneg xi),
    ← Real.rpow_mul hwi, one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Evaluating `weightedLpNorm p w` at `0` yields `0` for `0 < p`. -/
@[simp]
theorem weightedLpNorm_zero {n : ℕ} {p : ℝ} (hp : 0 < p) (w : Fin n → ℝ) :
    weightedLpNorm p w 0 = 0 := by
  simp [weightedLpNorm, Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

/-- Negating the vector preserves `weightedLpNorm p w`. -/
@[simp, grind =]
theorem weightedLpNorm_neg {n : ℕ} (p : ℝ) (w x : Fin n → ℝ) :
    weightedLpNorm p w (-x) = weightedLpNorm p w x := by
  simp [weightedLpNorm]

/-- Nonnegativity of `weightedLpNorm p w x` under nonnegative weights `∀ i, 0 ≤ w i`. -/
theorem weightedLpNorm_nonneg {n : ℕ} (p : ℝ) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x : Fin n → ℝ) : 0 ≤ weightedLpNorm p w x :=
  Real.rpow_nonneg
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (Real.rpow_nonneg (abs_nonneg _) _)) _

/-- Definiteness of `weightedLpNorm p w x` for `0 < p` and strictly positive weights
`∀ i, 0 < w i`. -/
theorem weightedLpNorm_eq_zero_iff {n : ℕ} {p : ℝ} (hp : 0 < p) {w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (x : Fin n → ℝ) :
    weightedLpNorm p w x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hsum_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w i * |x i| ^ p :=
      fun i _ ↦ mul_nonneg (hw i).le (Real.rpow_nonneg (abs_nonneg _) _)
    rw [weightedLpNorm_def,
      Real.rpow_eq_zero (Finset.sum_nonneg hsum_nonneg) (one_div_ne_zero hp.ne'),
      Finset.sum_eq_zero_iff_of_nonneg hsum_nonneg] at h
    ext i
    have hi := (mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_left (hw i).ne'
    rwa [Real.rpow_eq_zero (abs_nonneg _) hp.ne', abs_eq_zero] at hi
  · rintro rfl
    exact weightedLpNorm_zero hp w

/-- Scalar homogeneity of `weightedLpNorm p w` for `0 < p` and nonnegative weights. -/
theorem weightedLpNorm_smul {n : ℕ} {p : ℝ} (hp : 0 < p) {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (c : ℝ) (x : Fin n → ℝ) :
    weightedLpNorm p w (c • x) = |c| * weightedLpNorm p w x := by
  rw [weightedLpNorm_def, weightedLpNorm_def]
  have hsum : ∑ i : Fin n, w i * |(c • x) i| ^ p =
      |c| ^ p * ∑ i : Fin n, w i * |x i| ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (x i))]
    ring
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (Real.rpow_nonneg (abs_nonneg _) _)),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Coordinatewise absolute-value monotonicity of `weightedLpNorm p w` for `0 ≤ p` and
nonnegative weights. -/
theorem weightedLpNorm_mono_abs {n : ℕ} {p : ℝ} (hp : 0 ≤ p) {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) {x y : Fin n → ℝ} (hxy : ∀ i, |x i| ≤ |y i|) :
    weightedLpNorm p w x ≤ weightedLpNorm p w y := by
  rw [weightedLpNorm_def, weightedLpNorm_def]
  refine Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (Real.rpow_nonneg (abs_nonneg _) _))
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) (hxy i) hp) (hw i))
    (one_div_nonneg.mpr hp)

/-- Weighted Minkowski triangle inequality for `1 ≤ p` and nonnegative weights. -/
theorem weightedLpNorm_add_le {n : ℕ} {p : ℝ} (hp : 1 ≤ p) {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (x y : Fin n → ℝ) :
    weightedLpNorm p w (x + y) ≤ weightedLpNorm p w x + weightedLpNorm p w y := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let u : Fin n → ℝ := fun i ↦ w i ^ (1 / p) * x i
  let v : Fin n → ℝ := fun i ↦ w i ^ (1 / p) * y i
  have hrew : ∀ z : Fin n → ℝ,
      weightedLpNorm p w z = (∑ i : Fin n, |w i ^ (1 / p) * z i| ^ p) ^ (1 / p) := by
    intro z
    rw [weightedLpNorm_def]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (weighted_abs_rpow_eq hp_pos (hw i) (z i)).symm
  have huv : ∀ i : Fin n, w i ^ (1 / p) * (x + y) i = (u + v) i := fun i ↦ by
    simp [u, v, mul_add]
  rw [hrew (x + y), hrew x, hrew y]
  simp_rw [huv]
  exact Real.Lp_add_le Finset.univ u v hp

/-- Minkowski's integral inequality for `weightedLpNorm`. -/
theorem weightedLpNorm_integral_le {n : ℕ} {p : ℝ} (hp : 1 ≤ p) {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) {a b : ℝ} (hab : a ≤ b) {f : ℝ → Fin n → ℝ}
    (hf : ∀ i, IntervalIntegrable (fun t ↦ f t i) volume a b) :
    weightedLpNorm p w (fun i ↦ ∫ t in a..b, f t i) ≤
      ∫ t in a..b, weightedLpNorm p w (f t) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq_one : Fact (1 ≤ q) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hq_toReal : q.toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hq_pos : 0 < q.toReal := hq_toReal.symm ▸ hp_pos
  let e : Fin n → PiLp q (fun _ : Fin n ↦ ℝ) := fun i ↦ WithLp.toLp q (Pi.single i (1 : ℝ))
  let g : ℝ → PiLp q (fun _ : Fin n ↦ ℝ) :=
    fun t ↦ ∑ i : Fin n, (w i ^ (1 / p) * f t i) • e i
  have hg_int : IntervalIntegrable g volume a b := by
    have hsum_int : IntervalIntegrable
        (∑ i ∈ Finset.univ, fun t ↦ (w i ^ (1 / p) * f t i) • e i) volume a b :=
      IntervalIntegrable.sum Finset.univ fun i _ ↦
        ((hf i).const_mul (w i ^ (1 / p))).smul_continuousOn continuousOn_const
    refine hsum_int.congr fun t _ ↦ ?_
    simp [g]
  have hg_apply : ∀ (t : ℝ) (j : Fin n), g t j = w j ^ (1 / p) * f t j := fun t j ↦ by
    simp [g, e, Pi.single_apply]
  have hnorm_g : ∀ t : ℝ, ‖g t‖ = weightedLpNorm p w (f t) := fun t ↦ by
    rw [PiLp.norm_eq_sum hq_pos, hq_toReal, weightedLpNorm_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, hg_apply t i]
    exact weighted_abs_rpow_eq hp_pos (hw i) (f t i)
  let P : PiLp q (fun _ : Fin n ↦ ℝ) →L[ℝ] (Fin n → ℝ) :=
    (PiLp.continuousLinearEquiv q ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap
  have hcoord : ∀ i : Fin n, (∫ t in a..b, g t) i = w i ^ (1 / p) * ∫ t in a..b, f t i := by
    intro i
    let proj_i : PiLp q (fun _ : Fin n ↦ ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp P
    have hproj := proj_i.intervalIntegral_comp_comm hg_int
    have hproj_lhs : (∫ t in a..b, proj_i (g t)) = ∫ t in a..b, w i ^ (1 / p) * f t i :=
      intervalIntegral.integral_congr fun t _ ↦ hg_apply t i
    have hproj_rhs : proj_i (∫ t in a..b, g t) = (∫ t in a..b, g t) i := rfl
    rw [← hproj_rhs, ← hproj, hproj_lhs, intervalIntegral.integral_const_mul]
  have hnorm_int : ‖∫ t in a..b, g t‖ = weightedLpNorm p w (fun i ↦ ∫ t in a..b, f t i) := by
    rw [PiLp.norm_eq_sum hq_pos, hq_toReal, weightedLpNorm_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, hcoord i]
    exact weighted_abs_rpow_eq hp_pos (hw i) (∫ t in a..b, f t i)
  have hineq := intervalIntegral.norm_integral_le_integral_norm hab (f := g) (μ := volume)
  rw [hnorm_int] at hineq
  simpa only [hnorm_g] using hineq

/-- Monotonicity of `weightedLpNorm p w` in the coordinate weights `w` for `0 ≤ p`. -/
theorem weightedLpNorm_mono_weights {n : ℕ} {p : ℝ} (hp : 0 ≤ p) {w₁ w₂ : Fin n → ℝ}
    (hw₁ : ∀ i, 0 ≤ w₁ i) (hw : ∀ i, w₁ i ≤ w₂ i) (x : Fin n → ℝ) :
    weightedLpNorm p w₁ x ≤ weightedLpNorm p w₂ x := by
  rw [weightedLpNorm_def, weightedLpNorm_def]
  refine Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw₁ i) (Real.rpow_nonneg (abs_nonneg _) _))
    (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hw i) (Real.rpow_nonneg (abs_nonneg _) _))
    (one_div_nonneg.mpr hp)

/-- Constant-weight scaling of `weightedLpNorm`. -/
theorem weightedLpNorm_const_weights {n : ℕ} (p : ℝ) {c : ℝ} (hc : 0 ≤ c) (x : Fin n → ℝ) :
    weightedLpNorm p (fun _ ↦ c) x = c ^ (1 / p) * weightedLpNorm p 1 x := by
  rw [weightedLpNorm_def, weightedLpNorm_def]
  have hsum_unw : 0 ≤ ∑ i : Fin n, (1 : Fin n → ℝ) i * |x i| ^ p :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg _) _)
  rw [← Real.mul_rpow hc hsum_unw, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Upper comparison between `weightedLpNorm p w` and `weightedLpNorm p 1` when `0 ≤ w i ≤ M`. -/
theorem weightedLpNorm_le_mul_lpNorm {n : ℕ} {p : ℝ} (hp : 0 < p) {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) {M : ℝ} (hM : ∀ i, w i ≤ M) (x : Fin n → ℝ) :
    weightedLpNorm p w x ≤ M ^ (1 / p) * weightedLpNorm p 1 x := by
  cases n with
  | zero => simp [weightedLpNorm_def, Real.zero_rpow (inv_ne_zero hp.ne')]
  | succ m =>
    exact (weightedLpNorm_mono_weights hp.le hw hM x).trans_eq
      (weightedLpNorm_const_weights p ((hw 0).trans (hM 0)) x)

/-- Lower comparison between `weightedLpNorm p w` and `weightedLpNorm p 1` when `m ≤ w i`. -/
theorem mul_lpNorm_le_weightedLpNorm {n : ℕ} {p : ℝ} (hp : 0 < p) {w : Fin n → ℝ}
    {m : ℝ} (hm₀ : 0 ≤ m) (hm : ∀ i, m ≤ w i) (x : Fin n → ℝ) :
    m ^ (1 / p) * weightedLpNorm p 1 x ≤ weightedLpNorm p w x :=
  (weightedLpNorm_const_weights p hm₀ x).symm.trans_le
    (weightedLpNorm_mono_weights hp.le (fun _ ↦ hm₀) hm x)

/-- When `∀ i, 1 ≤ w i`, `weightedLpNorm p 1 x ≤ weightedLpNorm p w x`. -/
theorem lpNorm_le_weightedLpNorm_of_one_le {n : ℕ} {p : ℝ} (hp : 0 < p) {w : Fin n → ℝ}
    (hw : ∀ i, 1 ≤ w i) (x : Fin n → ℝ) :
    weightedLpNorm p 1 x ≤ weightedLpNorm p w x := by
  simpa using mul_lpNorm_le_weightedLpNorm hp zero_le_one hw x

/-- Counterexample showing that `weightedLpNorm p M x` scales with `(max_i M_i) ^ (1 / p)`
rather than `max_i M_i` (refuting literal `main.tex:452,472,478` when `p > 1` and `M_i < 1`). -/
theorem exists_weightedLpNorm_gt_diagMax_mul_lpNorm :
    weightedLpNorm 2 (![0.01] : Fin 1 → ℝ) ![1] >
      0.01 * weightedLpNorm 2 (![1] : Fin 1 → ℝ) ![1] := by
  have hunw : weightedLpNorm 2 (![1] : Fin 1 → ℝ) ![1] = 1 := by
    simp [weightedLpNorm_def]
  have hw_eq : weightedLpNorm 2 (![0.01] : Fin 1 → ℝ) ![1] = (0.01 : ℝ) ^ (1 / 2 : ℝ) := by
    simp [weightedLpNorm_def]
  rw [hunw, hw_eq, mul_one, gt_iff_lt]
  have hsq : (0.01 : ℝ) ^ (2 : ℝ) < ((0.01 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
    rw [← Real.rpow_mul (by norm_num)]
    norm_num
  exact (Real.rpow_lt_rpow_iff (by norm_num) (Real.rpow_nonneg (by norm_num) _)
    (by norm_num : (0 : ℝ) < 2)).mp hsq

end WeightedLpNorm

/-! ### 2. Partition meshes wrapping `Order.IsStrictIntervalSubdivision` -/

section PartitionMesh

/-- Partition mesh of `[t₀, t_f]` into `K` subintervals wrapping
`Order.IsStrictIntervalSubdivision nodes t₀ t_f`. -/
@[ext]
structure Mesh (K : ℕ) (t₀ t_f : ℝ) where
  /-- Strictly increasing nodal timestamps `t₀ = nodes 0 < nodes 1 < ⋯ < nodes K = t_f`. -/
  nodes : Fin (K + 1) → ℝ
  /-- Canonical strict interval subdivision witness from `PaperLib`. -/
  subdiv : Order.IsStrictIntervalSubdivision nodes t₀ t_f

namespace Mesh

variable {K : ℕ} {t₀ t_f : ℝ} (m : Mesh K t₀ t_f)

/-- Strict monotonicity of `m.nodes`. -/
lemma strictMono : StrictMono m.nodes := m.subdiv.strictMono

/-- Left endpoint condition `m.nodes 0 = t₀`. -/
@[simp]
lemma left_eq : m.nodes 0 = t₀ := m.subdiv.isIntervalSubdivision.apply_zero

/-- Right endpoint condition `m.nodes ⟨K, _⟩ = t_f`. -/
@[simp]
lemma right_eq : m.nodes ⟨K, Nat.lt_succ_self K⟩ = t_f :=
  m.subdiv.isIntervalSubdivision.apply_last

/-- Canonical uniform partition mesh on `[t₀, t_f]` (`t₀ < t_f`, `0 < K`). -/
noncomputable def uniform (K : ℕ) (hK : 0 < K) (t₀ t_f : ℝ) (ht : t₀ < t_f) : Mesh K t₀ t_f where
  nodes := Order.uniformGrid K t₀ t_f
  subdiv := Order.isStrictIntervalSubdivision_uniformGrid hK ht

/-- Nodal formula for `Mesh.uniform`. -/
@[simp, grind =]
lemma uniform_nodes (K : ℕ) (hK : 0 < K) (t₀ t_f : ℝ) (ht : t₀ < t_f) (j : Fin (K + 1)) :
    (uniform K hK t₀ t_f ht).nodes j = t₀ + (j : ℝ) * ((t_f - t₀) / K) :=
  Order.uniformGrid_apply K t₀ t_f j

/-- Endpoint inequality `t₀ ≤ t_f`. -/
theorem left_le_right (m : Mesh K t₀ t_f) : t₀ ≤ t_f :=
  Order.IsIntervalSubdivision.le m.subdiv.isIntervalSubdivision

/-- Strict endpoint inequality `t₀ < t_f` when `0 < K`. -/
theorem left_lt_right (m : Mesh K t₀ t_f) (hK : 0 < K) : t₀ < t_f :=
  Order.IsStrictIntervalSubdivision.lt_of_pos m.subdiv hK

/-- Every mesh node lies in `[t₀, t_f]`. -/
theorem nodes_mem_Icc (j : Fin (K + 1)) : m.nodes j ∈ Icc t₀ t_f :=
  m.subdiv.isIntervalSubdivision.mem_Icc j

/-- Left endpoint `nodes k.castSucc` of mesh segment `k : Fin K`. -/
def leftNode (k : Fin K) : ℝ := m.nodes k.castSucc

/-- Pointwise evaluation of `Mesh.leftNode`. -/
@[simp, grind =]
lemma leftNode_apply (k : Fin K) : m.leftNode k = m.nodes k.castSucc := rfl

/-- Right endpoint `nodes k.succ` of mesh segment `k : Fin K`. -/
def rightNode (k : Fin K) : ℝ := m.nodes k.succ

/-- Pointwise evaluation of `Mesh.rightNode`. -/
@[simp, grind =]
lemma rightNode_apply (k : Fin K) : m.rightNode k = m.nodes k.succ := rfl

/-- Length `m.rightNode k - m.leftNode k` of mesh segment `k : Fin K`. -/
def segLen (k : Fin K) : ℝ := Order.subdivSegLen m.nodes k

/-- Pointwise evaluation of `Mesh.segLen`. -/
@[simp, grind =]
lemma segLen_apply (k : Fin K) : m.segLen k = m.rightNode k - m.leftNode k :=
  Order.subdivSegLen_apply m.nodes k

/-- Strict order `m.leftNode k < m.rightNode k`. -/
theorem leftNode_lt_rightNode (k : Fin K) : m.leftNode k < m.rightNode k :=
  m.subdiv.apply_castSucc_lt_succ k

/-- Non-strict order `m.leftNode k ≤ m.rightNode k`. -/
theorem leftNode_le_rightNode (k : Fin K) : m.leftNode k ≤ m.rightNode k :=
  (m.leftNode_lt_rightNode k).le

/-- Strict positivity of `m.segLen k`. -/
theorem segLen_pos (k : Fin K) : 0 < m.segLen k := m.subdiv.segLen_pos k

/-- Nonnegativity of `m.segLen k`. -/
theorem segLen_nonneg (k : Fin K) : 0 ≤ m.segLen k := m.subdiv.segLen_nonneg k

/-- Lower bound `t₀ ≤ m.leftNode k`. -/
theorem left_le_leftNode (k : Fin K) : t₀ ≤ m.leftNode k := (m.nodes_mem_Icc k.castSucc).1

/-- Upper bound `m.rightNode k ≤ t_f`. -/
theorem rightNode_le_right (k : Fin K) : m.rightNode k ≤ t_f := (m.nodes_mem_Icc k.succ).2

/-- Closed segment `[m.leftNode k, m.rightNode k]` lies in `[t₀, t_f]`. -/
theorem Icc_seg_subset_Icc (k : Fin K) : Icc (m.leftNode k) (m.rightNode k) ⊆ Icc t₀ t_f :=
  Icc_subset_Icc (m.left_le_leftNode k) (m.rightNode_le_right k)

/-- Telescoping sum of segment lengths: `∑ k : Fin K, m.segLen k = t_f - t₀`. -/
theorem sum_segLen_eq : ∑ k : Fin K, m.segLen k = t_f - t₀ := m.subdiv.sum_segLen_eq

/-- Left node of `Mesh.uniform`. -/
lemma uniform_leftNode (K : ℕ) (hK : 0 < K) (t₀ t_f : ℝ) (ht : t₀ < t_f) (k : Fin K) :
    (uniform K hK t₀ t_f ht).leftNode k = t₀ + (k : ℝ) * ((t_f - t₀) / K) := by
  simp [uniform, leftNode]

/-- Right node of `Mesh.uniform`. -/
lemma uniform_rightNode (K : ℕ) (hK : 0 < K) (t₀ t_f : ℝ) (ht : t₀ < t_f) (k : Fin K) :
    (uniform K hK t₀ t_f ht).rightNode k = t₀ + ((k : ℝ) + 1) * ((t_f - t₀) / K) := by
  simp [uniform, rightNode, Fin.val_succ, Nat.cast_add, Nat.cast_one]

/-- Constant segment length `(t_f - t₀) / K` of `Mesh.uniform`. -/
lemma uniform_segLen (K : ℕ) (hK : 0 < K) (t₀ t_f : ℝ) (ht : t₀ < t_f) (k : Fin K) :
    (uniform K hK t₀ t_f ht).segLen k = (t_f - t₀) / K :=
  Order.uniformGrid_subdivSegLen K t₀ t_f k

/-- Quasi-uniformity of a mesh: `0 < σ ∧ 0 < h ∧ ∀ k, σ * h ≤ m.segLen k ≤ h`. -/
def IsQuasiUniform (m : Mesh K t₀ t_f) (σ h : ℝ) : Prop :=
  Order.IsQuasiUniformSubdivision m.nodes σ h

/-- Unfolding equivalence for `Mesh.IsQuasiUniform`. -/
@[simp, grind =]
lemma isQuasiUniform_iff {σ h : ℝ} :
    m.IsQuasiUniform σ h ↔
      0 < σ ∧ 0 < h ∧ (∀ k, m.segLen k ≤ h) ∧ (∀ k, σ * h ≤ m.segLen k) :=
  Order.isQuasiUniformSubdivision_iff

/-- Every uniform mesh is `(1, (t_f - t₀) / K)`-quasi-uniform. -/
theorem isQuasiUniform_uniform (K : ℕ) (hK : 0 < K) (t₀ t_f : ℝ) (ht : t₀ < t_f) :
    (uniform K hK t₀ t_f ht).IsQuasiUniform 1 ((t_f - t₀) / K) :=
  Order.isQuasiUniformSubdivision_uniformGrid hK ht

/-- Active segments `{k : Fin K | m.leftNode k < t}`. -/
noncomputable def activeSegs (t : ℝ) : Finset (Fin K) := Order.activeSegs m.nodes t

/-- Membership characterization for `Mesh.activeSegs`. -/
@[simp, grind =]
lemma mem_activeSegs_iff {t : ℝ} {k : Fin K} : k ∈ m.activeSegs t ↔ m.leftNode k < t :=
  Order.mem_activeSegs_iff

/-- Monotonicity of `Mesh.activeSegs`. -/
theorem activeSegs_mono {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) : m.activeSegs t₁ ⊆ m.activeSegs t₂ :=
  Order.activeSegs_mono m.nodes ht

/-- Empty active segments for `t ≤ t₀`. -/
theorem activeSegs_eq_empty_of_le {t : ℝ} (ht : t ≤ t₀) : m.activeSegs t = ∅ :=
  m.subdiv.activeSegs_eq_empty_of_le ht

/-- Empty active segments at `t₀`. -/
@[simp]
lemma activeSegs_left : m.activeSegs t₀ = ∅ := m.subdiv.activeSegs_left

/-- All segments are active for `t_f ≤ t`. -/
theorem activeSegs_eq_univ_of_le {t : ℝ} (ht : t_f ≤ t) : m.activeSegs t = Finset.univ :=
  m.subdiv.activeSegs_eq_univ_of_le ht

/-- Quasi-uniform strict active-segment cardinality bound. -/
theorem IsQuasiUniform.activeSegs_card_lt {m : Mesh K t₀ t_f} {σ h t : ℝ}
    (hm : m.IsQuasiUniform σ h) (ht : t₀ < t) :
    ((m.activeSegs t).card : ℝ) < (t - t₀) / (σ * h) + 1 :=
  let hm' := m.isQuasiUniform_iff.mp hm
  m.subdiv.activeSegs_card_lt ht (mul_pos hm'.1 hm'.2.1) hm'.2.2.2

/-- Quasi-uniform non-strict active-segment cardinality bound. -/
theorem IsQuasiUniform.activeSegs_card_le {m : Mesh K t₀ t_f} {σ h t : ℝ}
    (hm : m.IsQuasiUniform σ h) (ht : t₀ ≤ t) :
    ((m.activeSegs t).card : ℝ) ≤ (t - t₀) / (σ * h) + 1 :=
  let hm' := m.isQuasiUniform_iff.mp hm
  m.subdiv.activeSegs_card_le ht (mul_pos hm'.1 hm'.2.1) hm'.2.2.2

/-- Interval-integral decomposition across `Mesh`. -/
theorem integral_eq_sum_seg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E}
    (hg : IntervalIntegrable g volume t₀ t_f) :
    ∫ τ in t₀..t_f, g τ = ∑ k : Fin K, ∫ τ in m.leftNode k..m.rightNode k, g τ :=
  m.subdiv.integral_eq_sum_seg hg

/-- Prefix integral bound by active segments of `Mesh`. -/
theorem integral_prefix_le_sum_activeSegs {g : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Icc t₀ t_f) (hg_nonneg : ∀ τ ∈ Icc t₀ t_f, 0 ≤ g τ)
    (hg_int : IntervalIntegrable g volume t₀ t_f) :
    ∫ τ in t₀..t, g τ ≤ ∑ k ∈ m.activeSegs t, ∫ τ in m.leftNode k..m.rightNode k, g τ :=
  m.subdiv.integral_prefix_le_sum_activeSegs ht hg_nonneg hg_int

/-- Finite set of all nodal timestamps `{m.nodes j | j : Fin (K + 1)}`. -/
noncomputable def nodeFinset : Finset ℝ := Finset.univ.image m.nodes

/-- Membership characterization for `Mesh.nodeFinset`. -/
@[simp, grind =]
lemma mem_nodeFinset_iff {t : ℝ} : t ∈ m.nodeFinset ↔ ∃ j : Fin (K + 1), m.nodes j = t := by
  simp [nodeFinset]

end Mesh

end PartitionMesh

/-! ### 3. Coordinatewise direct-collocation ODE residuals and local error metrics -/

section CollocationResiduals

/-- Pointwise coordinatewise ODE defect `deriv (fun s ↦ xTilde s i) t - f t (xTilde t) (u t) i`.
-/
noncomputable def odeResidual {n m : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (xTilde : ℝ → (Fin n → ℝ)) (u : ℝ → (Fin m → ℝ)) (t : ℝ) (i : Fin n) : ℝ :=
  deriv (fun s ↦ xTilde s i) t - f t (xTilde t) (u t) i

/-- Pointwise evaluation of `odeResidual`. -/
@[simp, grind =]
lemma odeResidual_apply {n m : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (xTilde : ℝ → (Fin n → ℝ)) (u : ℝ → (Fin m → ℝ)) (t : ℝ) (i : Fin n) :
    odeResidual f xTilde u t i = deriv (fun s ↦ xTilde s i) t - f t (xTilde t) (u t) i := rfl

/-- Segment $L^1$ quadrature error `∫ τ in mesh.leftNode k..mesh.rightNode k, |odeResidual ...|`.
-/
noncomputable def segQuadratureError {K n m : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (xTilde : ℝ → (Fin n → ℝ))
    (u : ℝ → (Fin m → ℝ)) (k : Fin K) (i : Fin n) : ℝ :=
  ∫ τ in mesh.leftNode k..mesh.rightNode k, |odeResidual f xTilde u τ i|

/-- Pointwise evaluation of `segQuadratureError`. -/
@[simp, grind =]
lemma segQuadratureError_apply {K n m : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (xTilde : ℝ → (Fin n → ℝ))
    (u : ℝ → (Fin m → ℝ)) (k : Fin K) (i : Fin n) :
    segQuadratureError mesh f xTilde u k i =
      ∫ τ in mesh.leftNode k..mesh.rightNode k, |odeResidual f xTilde u τ i| := rfl

/-- Nonnegativity of `segQuadratureError`. -/
theorem segQuadratureError_nonneg {K n m : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (xTilde : ℝ → (Fin n → ℝ))
    (u : ℝ → (Fin m → ℝ)) (k : Fin K) (i : Fin n) :
    0 ≤ segQuadratureError mesh f xTilde u k i :=
  intervalIntegral.integral_nonneg (mesh.leftNode_le_rightNode k) fun _ _ ↦ abs_nonneg _

/-- Segment $L^1$ quadrature error bound under a uniform pointwise defect bound `M`. -/
theorem segQuadratureError_le_segLen_mul {K n m : ℕ} {t₀ t_f : ℝ} {mesh : Mesh K t₀ t_f}
    {f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {xTilde : ℝ → (Fin n → ℝ)}
    {u : ℝ → (Fin m → ℝ)} {k : Fin K} {i : Fin n} {M : ℝ}
    (hM : ∀ τ ∈ Icc (mesh.leftNode k) (mesh.rightNode k), |odeResidual f xTilde u τ i| ≤ M)
    (hint : IntervalIntegrable (fun τ ↦ |odeResidual f xTilde u τ i|) volume (mesh.leftNode k)
      (mesh.rightNode k)) :
    segQuadratureError mesh f xTilde u k i ≤ M * mesh.segLen k := by
  rw [segQuadratureError_apply, mesh.segLen_apply]
  have hmono := intervalIntegral.integral_mono_on (mesh.leftNode_le_rightNode k) hint
    (intervalIntegrable_const (c := M)) hM
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hmono
  exact hmono

/-- Nodal scaling weight `w_i = max_j max(|dx̃_i(t_j)|, |x̃_i(t_j)|)` for coordinate `i`. -/
noncomputable def relErrorScale {K n : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (xTilde : ℝ → (Fin n → ℝ)) (i : Fin n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j : Fin (K + 1) ↦
    max |deriv (fun s ↦ xTilde s i) (mesh.nodes j)| |xTilde (mesh.nodes j) i|

/-- Pointwise evaluation of `relErrorScale`. -/
@[simp, grind =]
lemma relErrorScale_apply {K n : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (xTilde : ℝ → (Fin n → ℝ)) (i : Fin n) :
    relErrorScale mesh xTilde i = Finset.univ.sup' Finset.univ_nonempty fun j : Fin (K + 1) ↦
      max |deriv (fun s ↦ xTilde s i) (mesh.nodes j)| |xTilde (mesh.nodes j) i| := rfl

/-- Bounding `|deriv (fun s ↦ xTilde s i) (mesh.nodes j)|` by `relErrorScale`. -/
theorem abs_deriv_node_le_relErrorScale {K n : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (xTilde : ℝ → (Fin n → ℝ)) (i : Fin n) (j : Fin (K + 1)) :
    |deriv (fun s ↦ xTilde s i) (mesh.nodes j)| ≤ relErrorScale mesh xTilde i :=
  (le_max_left _ _).trans (Finset.le_sup' (fun j : Fin (K + 1) ↦
    max |deriv (fun s ↦ xTilde s i) (mesh.nodes j)| |xTilde (mesh.nodes j) i|) (Finset.mem_univ j))

/-- Bounding `|xTilde (mesh.nodes j) i|` by `relErrorScale`. -/
theorem abs_node_le_relErrorScale {K n : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (xTilde : ℝ → (Fin n → ℝ)) (i : Fin n) (j : Fin (K + 1)) :
    |xTilde (mesh.nodes j) i| ≤ relErrorScale mesh xTilde i :=
  (le_max_right _ _).trans (Finset.le_sup' (fun j : Fin (K + 1) ↦
    max |deriv (fun s ↦ xTilde s i) (mesh.nodes j)| |xTilde (mesh.nodes j) i|) (Finset.mem_univ j))

/-- Nonnegativity of `relErrorScale`. -/
theorem relErrorScale_nonneg {K n : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (xTilde : ℝ → (Fin n → ℝ)) (i : Fin n) : 0 ≤ relErrorScale mesh xTilde i :=
  (abs_nonneg _).trans (abs_node_le_relErrorScale mesh xTilde i 0)

/-- Strict positivity of `relErrorScale mesh xTilde i + 1`. -/
theorem relErrorScale_add_one_pos {K n : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (xTilde : ℝ → (Fin n → ℝ)) (i : Fin n) : 0 < relErrorScale mesh xTilde i + 1 := by
  linarith [relErrorScale_nonneg mesh xTilde i]

/-- Segment relative local error `segQuadratureError / (relErrorScale + 1)`. -/
noncomputable def segRelLocalError {K n m : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (xTilde : ℝ → (Fin n → ℝ))
    (u : ℝ → (Fin m → ℝ)) (k : Fin K) (i : Fin n) : ℝ :=
  segQuadratureError mesh f xTilde u k i / (relErrorScale mesh xTilde i + 1)

/-- Pointwise evaluation of `segRelLocalError`. -/
@[simp, grind =]
lemma segRelLocalError_apply {K n m : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (xTilde : ℝ → (Fin n → ℝ))
    (u : ℝ → (Fin m → ℝ)) (k : Fin K) (i : Fin n) :
    segRelLocalError mesh f xTilde u k i =
      segQuadratureError mesh f xTilde u k i / (relErrorScale mesh xTilde i + 1) := rfl

/-- Nonnegativity of `segRelLocalError`. -/
theorem segRelLocalError_nonneg {K n m : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (xTilde : ℝ → (Fin n → ℝ))
    (u : ℝ → (Fin m → ℝ)) (k : Fin K) (i : Fin n) :
    0 ≤ segRelLocalError mesh f xTilde u k i :=
  div_nonneg (segQuadratureError_nonneg mesh f xTilde u k i)
    (relErrorScale_add_one_pos mesh xTilde i).le

/-- Exact identity `segQuadratureError = segRelLocalError * (relErrorScale + 1)`. -/
theorem segQuadratureError_eq_segRelLocalError_mul {K n m : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (xTilde : ℝ → (Fin n → ℝ))
    (u : ℝ → (Fin m → ℝ)) (k : Fin K) (i : Fin n) :
    segQuadratureError mesh f xTilde u k i =
      segRelLocalError mesh f xTilde u k i * (relErrorScale mesh xTilde i + 1) := by
  rw [segRelLocalError_apply, div_mul_cancel₀ _ (relErrorScale_add_one_pos mesh xTilde i).ne']

end CollocationResiduals

end Papers.arxiv_2105_13799
