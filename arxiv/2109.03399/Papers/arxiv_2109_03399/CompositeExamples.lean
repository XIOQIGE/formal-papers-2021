module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Huy Chieu, Nguyen Thi Quynh Trang,
   Ha Anh Tuan, "Quadratic Growth and Strong Metric Subregularity of the Subdifferential for a
   Class of Non-prox-regular Functions", arXiv:2109.03399, https://arxiv.org/abs/2109.03399.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ExtendedTwiceDiff
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.ParabolicSubderivative
public import PaperLib.Optimization.VariationalAnalysis.ProxRegularity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2109_03399.CompositeFirstOrder
public import Papers.arxiv_2109_03399.CompositeQuadraticGrowth
public import Papers.arxiv_2109_03399.CompositeSecondOrderDefs
public import Papers.arxiv_2109_03399.Examples
public import Papers.arxiv_2109_03399.SubregularGrowth

import PaperLib.Optimization.VariationalAnalysis.GraphicalDerivative
import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
import PaperLib.Optimization.VariationalAnalysis.TwiceEpiDifferentiability

/-!
# Composite Optimization Example (Example 4.1)

This module formalizes Example 4.1 (eq. `(53)`) of Chieu, Trang, and Tuan
(arXiv:2109.03399):
`min_{x ∈ ℝ} φ(x) + ψ(x)`, where `φ(x) = 2x + example1Fun x` (extended twice differentiable at
`0` with gradient `2` and Hessian `0`, yet not prox-regular at `(0, 2)`) and
`ψ = δ_{ℝ²_-} ∘ F` with `F(x) = (-x, -x^3)`. We verify the composite representation, MSQC `(H1)`,
the basic second-order assumptions `(H1)`–`(H3)`, prox-regularity of `ψ` at `(0, -2)`, strong
local minimality (`SatisfiesQGC`) of `φ + ψ` at `0`, and deduce assertions `(ii)`–`(vi)` and
the quadratic growth modulus formula via `corollary_4_1`.

All proofs use standard Lean axioms only.
-/

public section
noncomputable section

namespace Papers.arxiv_2109_03399

open Filter MeasureTheory Set Topology VariationalAnalysis
open scoped InnerProductSpace NNReal

/-! ### Definitions for Example 4.1 -/

/-- The objective term `φ(x) = 2x + example1Fun x` from Example 4.1 (eq. `(53)`). -/
def example4Phi (x : ℝ) : EReal :=
  ((2 * x + example1Fun x : ℝ) : EReal)

/-- Definitional unfolding of `example4Phi`. -/
theorem example4Phi_def :
    example4Phi = fun x : ℝ ↦ ((2 * x + example1Fun x : ℝ) : EReal) := by rfl

/-- Pointwise evaluation of `example4Phi`. -/
@[simp]
theorem example4Phi_apply (x : ℝ) :
    example4Phi x = ((2 * x + example1Fun x : ℝ) : EReal) := by rfl

/-- `example4Phi` vanishes at `0`. -/
theorem example4Phi_zero : example4Phi 0 = 0 := by
  simp [example4Phi, example1Fun_zero]

/-- The smooth constraint map `F : ℝ → ℝ²`, `F(x) = (-x, -x^3)`, from Example 4.1. -/
def example4F (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-x, -x ^ 3]

/-- Definitional unfolding of `example4F`. -/
theorem example4F_def :
    example4F = fun x : ℝ ↦ WithLp.toLp 2 ![-x, -x ^ 3] := by rfl

/-- Coordinate 0 of `example4F`. -/
@[simp]
theorem example4F_apply_zero (x : ℝ) : example4F x 0 = -x := by rfl

/-- Coordinate 1 of `example4F`. -/
@[simp]
theorem example4F_apply_one (x : ℝ) : example4F x 1 = -x ^ 3 := by rfl

/-- `example4F` vanishes at `0`. -/
@[simp]
theorem example4F_zero : example4F 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- The outer indicator `g = δ_{ℝ²_-}` on `ℝ²` from Example 4.1. -/
def example4G : EuclideanSpace ℝ (Fin 2) → EReal :=
  charIndicator {y : EuclideanSpace ℝ (Fin 2) | ∀ i, y i ≤ 0}

/-- Definitional unfolding of `example4G`. -/
theorem example4G_def :
    example4G = charIndicator {y : EuclideanSpace ℝ (Fin 2) | ∀ i, y i ≤ 0} := by rfl

/-- `example4G` vanishes at `0`. -/
@[simp]
theorem example4G_zero : example4G 0 = 0 := by
  rw [example4G, charIndicator_of_mem (fun _ ↦ le_rfl)]

/-- The composite constraint term `ψ = δ_{ℝ²_-} ∘ F` from Example 4.1. -/
def example4Psi (x : ℝ) : EReal :=
  example4G (example4F x)

/-- Definitional unfolding of `example4Psi`. -/
theorem example4Psi_def :
    example4Psi = fun x ↦ example4G (example4F x) := by rfl

/-- Pointwise evaluation of `example4Psi`. -/
@[simp]
theorem example4Psi_apply (x : ℝ) :
    example4Psi x = example4G (example4F x) := by rfl

/-- The Jacobian `DF(0) : ℝ →L[ℝ] ℝ²` given by `w ↦ (-w, 0)`. -/
def example4DF : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 ![-w, 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun r u ↦ by ext i; fin_cases i <;> simp }

/-- Coordinate 0 of `example4DF`. -/
@[simp]
theorem example4DF_apply_zero (w : ℝ) : example4DF w 0 = -w := by rfl

/-- Coordinate 1 of `example4DF`. -/
@[simp]
theorem example4DF_apply_one (w : ℝ) : example4DF w 1 = 0 := by rfl

/-! ### Helper Lemmas for Example 4.1 -/

private lemma isExtendedTwiceDiffAt_two_mul (xBar : ℝ) :
    VariationalAnalysis.IsExtendedTwiceDiffAt
      (fun x : ℝ ↦ ((2 * x : ℝ) : EReal)) xBar 2 (0 : ℝ →L[ℝ] ℝ) := by
  have h := VariationalAnalysis.IsExtendedTwiceDiffAt.of_contDiffAt_two
    ((contDiff_id.const_smul (2 : ℝ)).contDiffAt (x := xBar))
  have hg : gradient (fun x : ℝ ↦ (2 * x : ℝ)) xBar = 2 := by
    have hd : HasDerivAt (fun x : ℝ ↦ (2 * x : ℝ)) 2 xBar := by
      simpa using (hasDerivAt_id xBar).const_mul 2
    rw [gradient_eq_deriv]; exact hd.deriv
  have hH : fderiv ℝ (gradient (fun x : ℝ ↦ (2 * x : ℝ))) xBar = (0 : ℝ →L[ℝ] ℝ) := by
    have hgrad_eq : gradient (fun x : ℝ ↦ (2 * x : ℝ)) = fun _ ↦ (2 : ℝ) := by
      ext x
      have hd : HasDerivAt (fun t : ℝ ↦ (2 * t : ℝ)) 2 x := by
        simpa using (hasDerivAt_id x).const_mul 2
      rw [gradient_eq_deriv]; exact hd.deriv
    rw [hgrad_eq]; exact fderiv_const_apply (2 : ℝ)
  simpa [hg, hH] using h

private lemma mem_innerFrechetSubdiff_example4Phi_iff (x v : ℝ) :
    v ∈ VariationalAnalysis.innerFrechetSubdiff
        (fun z : ℝ ↦ (example1Fun z : EReal)) x ↔
      v + 2 ∈ VariationalAnalysis.innerFrechetSubdiff example4Phi x := by
  simp only [mem_innerFrechetSubdiff_iff_exists_pos, EReal.coe_ne_bot, ne_eq, EReal.coe_ne_top,
    not_false_eq_true, true_and, example4Phi_apply, EReal.toReal_coe,
    RCLike.inner_apply, conj_trivial, EReal.coe_le_coe_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hb⟩ := h ε hε
    exact ⟨δ, hδ, fun y hy ↦ by have := hb y hy; linarith⟩
  · obtain ⟨δ, hδ, hb⟩ := h ε hε
    exact ⟨δ, hδ, fun y hy ↦ by have := hb y hy; linarith⟩

private lemma mem_innerLimitingSubdiff_example4Phi_iff (x v : ℝ) :
    v ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun z : ℝ ↦ (example1Fun z : EReal)) x ↔
      v + 2 ∈ VariationalAnalysis.innerLimitingSubdiff example4Phi x := by
  simp only [mem_innerLimitingSubdiff_iff_exists_seq, EReal.coe_ne_bot, ne_eq, EReal.coe_ne_top,
    not_false_eq_true, true_and, example4Phi_apply, EReal.toReal_coe]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, d, hd, hu, hval, hd_tend⟩
    refine ⟨u, fun n ↦ d n + 2, fun n ↦ (mem_innerFrechetSubdiff_example4Phi_iff (u n) (d n)).mp
      (hd n), hu, ?_, hd_tend.add tendsto_const_nhds⟩
    exact ((tendsto_const_nhds.mul hu).add hval)
  · rintro ⟨u, d, hd, hu, hval, hd_tend⟩
    refine ⟨u, fun n ↦ d n - 2, fun n ↦ ?_, hu, ?_, ?_⟩
    · have h1 := (mem_innerFrechetSubdiff_example4Phi_iff (u n) (d n - 2)).mpr
      rw [sub_add_cancel] at h1
      exact h1 (hd n)
    · have hsub : (fun n : ℕ ↦ example1Fun (u n)) =
          fun n : ℕ ↦ (2 * u n + example1Fun (u n)) - 2 * u n := by
        ext n; ring
      rw [hsub, show example1Fun x = (2 * x + example1Fun x) - 2 * x by ring]
      exact hval.sub (tendsto_const_nhds.mul hu)
    · simpa [add_sub_cancel_right] using hd_tend.sub (tendsto_const_nhds (x := (2 : ℝ)))

/-- `example4Phi` is twice differentiable at `0` in the extended sense with gradient `2` and
Hessian `0`. -/
theorem isExtendedTwiceDiffAt_example4Phi :
    VariationalAnalysis.IsExtendedTwiceDiffAt example4Phi 0 2 (0 : ℝ →L[ℝ] ℝ) := by
  have hsum := (isExtendedTwiceDiffAt_two_mul 0).add example_3_1_claim1.1
  convert hsum using 1
  · ext x; simp [example4Phi, EReal.coe_add]
  · simp
  · simp

/-- `example4Phi` is not prox-regular at `0` for `2`. -/
theorem not_isProxRegularAtFor_example4Phi :
    ¬ VariationalAnalysis.IsProxRegularAtFor example4Phi 0 2 := by
  intro hprox
  apply example_3_1_claim2
  have hcont_phi : ContinuousAt example4Phi 0 := by
    have h1 : ContinuousAt example1Fun 0 :=
      example_3_1_claim1.1.hasGradientAt.continuousAt
    exact continuous_coe_real_ereal.continuousAt.comp
      ((continuous_const.mul continuous_id).continuousAt.add h1)
  have hsc_phi : VariationalAnalysis.IsSubdifferentiallyContinuousAtFor example4Phi 0 2 :=
    isSubdifferentiallyContinuousAtFor_of_continuousAt (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
      hcont_phi
  obtain ⟨ε, hε, r, hr, hprox'⟩ := hprox.without_value_bound hsc_phi
  have h0_mem : (0 : ℝ) ∈ innerLimitingSubdiff (fun x : ℝ ↦ (example1Fun x : EReal)) 0 := by
    rw [example_3_1_claim1.1.innerLimitingSubdiff_eq_singleton]; rfl
  refine isProxRegularAtFor_iff.mpr
    ⟨example_3_1_claim1.1.isLocallyLowerSemicontinuousAt, h0_mem, ε, hε, r, hr, ?_⟩
  intro x₁ hx₁ x₂ hx₂ _ v₁ hv₁_mem
  have hv₁_phi : v₁ + 2 ∈ innerLimitingSubdiff example4Phi x₁ :=
    (mem_innerLimitingSubdiff_example4Phi_iff x₁ v₁).mp hv₁_mem.1
  have hv₁_ball2 : v₁ + 2 ∈ Metric.closedBall (2 : ℝ) ε := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hv₁_mem.2
  have hq := hprox' x₁ hx₁ x₂ hx₂ (v₁ + 2) ⟨hv₁_phi, hv₁_ball2⟩
  simp only [example4Phi_apply, RCLike.inner_apply, conj_trivial, EReal.toReal_coe,
    EReal.coe_le_coe_iff] at hq ⊢
  linarith

/-! ### Domain, MSQC, Composite Representation, and Second-Order Verification -/

/-- The effective domain of `example4Psi` is `[0, ∞)`. -/
theorem dom_example4Psi_eq :
    {x : ℝ | example4Psi x ≠ ⊤} = Set.Ici (0 : ℝ) := by
  ext x
  simp only [Set.mem_ofPred_eq, example4Psi_apply, example4G, charIndicator_def,
    Set.mem_Ici, Fin.forall_fin_two, example4F_apply_zero, example4F_apply_one,
    neg_nonpos]
  split_ifs with h
  · constructor
    · intro _; exact h.1
    · intro _; exact EReal.zero_ne_top
  · constructor
    · intro hne; exact (hne rfl).elim
    · intro hx; exfalso; exact h ⟨hx, pow_nonneg hx 3⟩

/-- `example4Psi x` is `0` for `x ≥ 0` and `⊤` for `x < 0`. -/
theorem example4Psi_of_nonneg {x : ℝ} (hx : 0 ≤ x) : example4Psi x = 0 := by
  have hmem : x ∈ {z : ℝ | example4Psi z ≠ ⊤} := by rw [dom_example4Psi_eq]; exact hx
  simpa [example4Psi, example4G, charIndicator_def] using hmem

/-- `example4Psi x = ⊤` for `x < 0`. -/
theorem example4Psi_of_neg {x : ℝ} (hx : x < 0) : example4Psi x = ⊤ := by
  by_contra hne
  have hmem : x ∈ {z : ℝ | example4Psi z ≠ ⊤} := hne
  rw [dom_example4Psi_eq] at hmem
  exact hx.not_ge hmem

/-- `example4Psi` equals `charIndicator (Set.Ici 0)` everywhere on `ℝ`. -/
theorem example4Psi_eq_charIndicator :
    example4Psi = charIndicator (Set.Ici (0 : ℝ)) := by
  ext x
  by_cases hx : 0 ≤ x
  · rw [example4Psi_of_nonneg hx, charIndicator_of_mem hx]
  · push Not at hx
    rw [example4Psi_of_neg hx, charIndicator_of_notMem (not_le.mpr hx)]

/-- The distance from `x : ℝ` to `dom example4Psi = [0, ∞)` is `0` for `x ≥ 0` and `-x` for
`x < 0`. -/
theorem infDist_dom_example4Psi (x : ℝ) :
    Metric.infDist x {z : ℝ | example4Psi z ≠ ⊤} = if 0 ≤ x then 0 else -x := by
  rw [dom_example4Psi_eq]
  split_ifs with hx
  · exact Metric.infDist_zero_of_mem hx
  · push Not at hx
    refine le_antisymm ?_ ?_
    · refine (Metric.infDist_le_dist_of_mem (x := x) (y := 0) le_rfl).trans ?_
      rw [Real.dist_eq, sub_zero, abs_of_neg hx]
    · have hne : (Set.Ici (0 : ℝ)).Nonempty := ⟨0, le_rfl⟩
      refine (Metric.le_infDist hne).2 fun y hy ↦ ?_
      rw [Real.dist_eq, abs_of_neg (by linarith [Set.mem_Ici.mp hy])]
      linarith [Set.mem_Ici.mp hy]

/-- The distance from `F(x) = (-x, -x^3)` to `dom example4G = ℝ²_-` is `0` for `x ≥ 0` and
`√(x^2 + x^6)` for `x < 0`. -/
theorem infDist_example4F_dom_example4G (x : ℝ) :
    Metric.infDist (example4F x) {y : EuclideanSpace ℝ (Fin 2) | example4G y ≠ ⊤} =
      if 0 ≤ x then 0 else Real.sqrt (x ^ 2 + x ^ 6) := by
  have hdom : {y : EuclideanSpace ℝ (Fin 2) | example4G y ≠ ⊤} =
      {y : EuclideanSpace ℝ (Fin 2) | ∀ i, y i ≤ 0} := by
    ext y
    simp only [Set.mem_ofPred_eq, example4G, charIndicator_def]
    split_ifs with h <;> simp [h]
  rw [hdom]
  split_ifs with hx
  · exact Metric.infDist_zero_of_mem fun i ↦ by
      fin_cases i
      · simp [hx]
      · simp [pow_nonneg hx 3]
  · push Not at hx
    refine le_antisymm ?_ ?_
    · have hmem0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
          {y : EuclideanSpace ℝ (Fin 2) | ∀ i, y i ≤ 0} := fun _ ↦ le_rfl
      refine (Metric.infDist_le_dist_of_mem hmem0).trans ?_
      rw [EuclideanSpace.dist_eq]
      simp only [PiLp.zero_apply, Fin.sum_univ_two, example4F_apply_zero,
        example4F_apply_one]
      rw [Real.dist_eq, sub_zero, abs_of_pos (neg_pos.mpr hx),
        Real.dist_eq, sub_zero, abs_of_pos (neg_pos.mpr (Odd.pow_neg (by decide) hx)),
        show (-x) ^ 2 + (-x ^ 3) ^ 2 = x ^ 2 + x ^ 6 by ring]
    · have hne : ({y : EuclideanSpace ℝ (Fin 2) | ∀ i, y i ≤ 0}).Nonempty := ⟨0, fun _ ↦ le_rfl⟩
      refine (Metric.le_infDist hne).2 fun y hy ↦ ?_
      rw [EuclideanSpace.dist_eq]
      simp only [Fin.sum_univ_two, example4F_apply_zero, example4F_apply_one, Real.dist_eq, sq_abs]
      have hy0 : y 0 ≤ 0 := hy 0
      have hy1 : y 1 ≤ 0 := hy 1
      have hx_neg : 0 < -x := neg_pos.mpr hx
      have hx3_neg : 0 < -x ^ 3 := neg_pos.mpr (Odd.pow_neg (by decide) hx)
      have hsq0 : x ^ 2 ≤ (-x - y 0) ^ 2 := by nlinarith
      have hsq1 : x ^ 6 ≤ (-x ^ 3 - y 1) ^ 2 := by
        have h : (-x ^ 3) ^ 2 ≤ (-x ^ 3 - y 1) ^ 2 := by nlinarith
        linarith [show (-x ^ 3) ^ 2 = x ^ 6 by ring]
      exact Real.sqrt_le_sqrt (by linarith)

/-- **MSQC in Example 4.1**: `dist(x, dom ψ) ≤ dist(F(x), dom g)` for all `x ∈ ℝ`, so MSQC holds
at `0` with modulus `κ = 1`. -/
theorem example4_satisfiesMSQCWith :
    SatisfiesMSQCWith example4Psi example4G example4F 0 1 := by
  refine satisfiesMSQCWith_iff.mpr ⟨zero_le_one, by simp, by simp, Set.univ, Filter.univ_mem,
    fun x _ ↦ ?_⟩
  rw [one_mul, infDist_dom_example4Psi, infDist_example4F_dom_example4G]
  split_ifs with hx
  · exact le_rfl
  · push Not at hx
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (x ^ 3)])

private lemma adjoint_example4DF_apply (y : EuclideanSpace ℝ (Fin 2)) :
    example4DF.adjoint y = -(y 0) := by
  have h := ContinuousLinearMap.adjoint_inner_right example4DF (1 : ℝ) y
  simp only [RCLike.inner_apply, conj_trivial, mul_one] at h
  rw [h, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, example4DF_apply_zero,
    example4DF_apply_one]
  ring

/-- **Composite representation in Example 4.1**: `example4Psi = example4G ∘ example4F`, where
`example4F` is `C^2` at `0` with `DF(0) = example4DF` and `D²F(0) = 0`, and `example4G` is
proper, lower semicontinuous, convex, and relatively Lipschitz with constant `0`. -/
theorem example4_isCompositeRep :
    IsCompositeRep example4Psi example4G example4F 0 example4DF 0 0 := by
  have hF_ext : VariationalAnalysis.IsExtendedTwiceDiffAtVec example4F 0 example4DF 0 := by
    rw [isExtendedTwiceDiffAtVec_euclideanSpace_iff]
    intro i
    have hadj0 : example4DF.adjoint (EuclideanSpace.single 0 (1 : ℝ)) = -1 := by
      rw [adjoint_example4DF_apply]; simp
    have hadj1 : example4DF.adjoint (EuclideanSpace.single 1 (1 : ℝ)) = 0 := by
      rw [adjoint_example4DF_apply]; simp
    fin_cases i
    · have h0 : ContDiffAt ℝ 2 (fun x : ℝ ↦ (-x : ℝ)) 0 :=
        contDiff_id.neg.contDiffAt (x := (0 : ℝ))
      have h := VariationalAnalysis.IsExtendedTwiceDiffAt.of_contDiffAt_two h0
      have hg : gradient (fun x : ℝ ↦ (-x : ℝ)) 0 = -1 := by
        have hd : HasDerivAt (fun x : ℝ ↦ (-x : ℝ)) (-1) 0 :=
          (hasDerivAt_id (0 : ℝ)).neg
        rw [gradient_eq_deriv]; exact hd.deriv
      have hH : fderiv ℝ (gradient (fun x : ℝ ↦ (-x : ℝ))) 0 = 0 := by
        have hgrad_eq : gradient (fun x : ℝ ↦ (-x : ℝ)) = fun _ ↦ (-1 : ℝ) := by
          ext x
          have hd : HasDerivAt (fun t : ℝ ↦ (-t : ℝ)) (-1) x :=
            (hasDerivAt_id x).neg
          rw [gradient_eq_deriv]; exact hd.deriv
        rw [hgrad_eq]; exact fderiv_const_apply (-1 : ℝ)
      rw [hg, hH] at h
      have h' := h.congr_nhds (f₂ := fun x : ℝ ↦ ((example4F x 0 : ℝ) : EReal))
        (Eventually.of_forall fun x ↦ by simp)
      simpa [hessianComp_zero, hadj0] using h'
    · have h1 : ContDiffAt ℝ 2 (fun x : ℝ ↦ (-x ^ 3 : ℝ)) 0 :=
        (contDiff_id.pow 3).neg.contDiffAt (x := (0 : ℝ))
      have h := VariationalAnalysis.IsExtendedTwiceDiffAt.of_contDiffAt_two h1
      have hgrad_eq : gradient (fun x : ℝ ↦ (-x ^ 3 : ℝ)) = fun x : ℝ ↦ -(3 * x ^ 2) := by
        ext x
        have hd : HasDerivAt (fun t : ℝ ↦ (-t ^ 3 : ℝ)) (-(3 * x ^ 2)) x :=
          (hasDerivAt_pow 3 x).neg
        rw [gradient_eq_deriv]; exact hd.deriv
      have hg : gradient (fun x : ℝ ↦ (-x ^ 3 : ℝ)) 0 = 0 := by
        rw [hgrad_eq]; norm_num
      have hH : fderiv ℝ (gradient (fun x : ℝ ↦ (-x ^ 3 : ℝ))) 0 = 0 := by
        rw [hgrad_eq]
        have hd : HasDerivAt (fun x : ℝ ↦ -(3 * x ^ 2)) 0 0 := by
          have hp : HasDerivAt (fun x : ℝ ↦ -(3 * x ^ 2))
              (-(3 * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)))) 0 :=
            ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 3).neg
          simpa using hp
        simpa using hd.hasFDerivAt.fderiv
      rw [hg, hH] at h
      have h' := h.congr_nhds (f₂ := fun x : ℝ ↦ ((example4F x 1 : ℝ) : EReal))
        (Eventually.of_forall fun x ↦ by simp)
      simpa [hessianComp_zero, hadj1] using h'
  have hC_closed : IsClosed {y : EuclideanSpace ℝ (Fin 2) | ∀ i, y i ≤ 0} := by
    have heq : {y : EuclideanSpace ℝ (Fin 2) | ∀ i, y i ≤ 0} =
        ⋂ i : Fin 2, {y : EuclideanSpace ℝ (Fin 2) | y i ≤ 0} := by
      ext y; simp
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_le (EuclideanSpace.proj i).continuous continuous_const
  have hC_conv : Convex ℝ {y : EuclideanSpace ℝ (Fin 2) | ∀ i, y i ≤ 0} := by
    intro x hx y hy a b ha hb _ i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx i))
      (mul_nonpos_of_nonneg_of_nonpos hb (hy i))
  have hg_lsc : LowerSemicontinuous example4G :=
    isClosed_lowerSemicontinuous_charIndicator hC_closed
  have hg_conv : Convex ℝ (epigraph example4G) := by
    intro ⟨x, r⟩ hxr ⟨y, sy⟩ hys a b ha hb hab
    rw [epigraph_def] at hxr hys ⊢
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hxr hys ⊢
    by_cases hx : x ∈ {z : EuclideanSpace ℝ (Fin 2) | ∀ i, z i ≤ 0} <;>
      by_cases hy : y ∈ {z : EuclideanSpace ℝ (Fin 2) | ∀ i, z i ≤ 0}
    · rw [example4G, charIndicator_of_mem hx] at hxr
      rw [example4G, charIndicator_of_mem hy] at hys
      rw [example4G, charIndicator_of_mem (hC_conv hx hy ha hb hab),
        show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff]
      rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff] at hxr hys
      nlinarith
    · rw [example4G, charIndicator_of_notMem hy] at hys
      exact ((EReal.coe_lt_top sy).not_ge hys).elim
    · rw [example4G, charIndicator_of_notMem hx] at hxr
      exact ((EReal.coe_lt_top r).not_ge hxr).elim
    · rw [example4G, charIndicator_of_notMem hx] at hxr
      exact ((EReal.coe_lt_top r).not_ge hxr).elim
  have hg_relLip : IsRelativelyLipschitzAt example4G (example4F 0) 0 := by
    refine isRelativelyLipschitzAt_iff.mpr ⟨le_rfl, Set.univ, Filter.univ_mem,
      fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    have hm₁ : y₁ ∈ {y : EuclideanSpace ℝ (Fin 2) | ∀ i, y i ≤ 0} := by
      by_contra hnot; exact hy₁.1 (charIndicator_of_notMem hnot)
    have hm₂ : y₂ ∈ {y : EuclideanSpace ℝ (Fin 2) | ∀ i, y i ≤ 0} := by
      by_contra hnot; exact hy₂.1 (charIndicator_of_notMem hnot)
    rw [example4G, charIndicator_of_mem hm₁, charIndicator_of_mem hm₂]
    simp
  exact isCompositeRep_iff.mpr
    ⟨by simp, by simp, ⟨Set.univ, Filter.univ_mem, fun _ _ ↦ rfl⟩,
      hF_ext, fun y ↦ charIndicator_ne_bot _ y,
      ⟨0, by rw [example4G, charIndicator_of_mem (fun _ ↦ le_rfl)]; exact EReal.zero_ne_top⟩,
      hg_lsc, hg_conv, hg_relLip⟩

/-- The Lagrange multiplier set `Λ(0, -2)` in Example 4.1 consists of `(2, y₁)` with `y₁ ≥ 0`. -/
theorem mem_lagrangeMultipliers_example4_iff (y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ lagrangeMultipliers example4G example4F 0 example4DF (-2 : ℝ) ↔
      y 0 = 2 ∧ 0 ≤ y 1 := by
  rw [mem_lagrangeMultipliers_iff, example4F_zero]
  simp only [example4G]
  rw [mem_innerLimitingSubdiff_charIndicator_nonposOrthant_iff, adjoint_example4DF_apply]
  constructor
  · rintro ⟨hy, heq⟩
    exact ⟨by linarith, hy 1⟩
  · rintro ⟨hy0, hy1⟩
    refine ⟨fun i ↦ ?_, by linarith⟩
    fin_cases i
    · simp [hy0]
    · exact hy1

/-- Stationary point condition `-2 ∈ ∂ψ(0)` in Example 4.1. -/
theorem neg_two_mem_innerLimitingSubdiff_example4Psi :
    (-2 : ℝ) ∈ VariationalAnalysis.innerLimitingSubdiff example4Psi 0 := by
  have hmsqc : SatisfiesMSQC example4Psi example4G example4F 0 :=
    satisfiesMSQC_iff.mpr ⟨1, example4_satisfiesMSQCWith⟩
  rw [(proposition_3_1_subdiff example4_isCompositeRep hmsqc).2]
  let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 0]
  refine ⟨y₀, ?_, ?_⟩
  · simp only [example4G, example4F_zero]
    rw [mem_innerLimitingSubdiff_charIndicator_nonposOrthant_iff]
    intro i; fin_cases i <;> simp [y₀]
  · rw [adjoint_example4DF_apply]
    simp [y₀]

/-- Basic assumptions (H1)–(H3) hold for Example 4.1 at `(0, -2)` with `κ = 1`. -/
theorem example4_satisfiesBasicAssumptions :
    SatisfiesBasicAssumptions example4Psi example4G example4F 0 example4DF (-2 : ℝ) 1 := by
  refine satisfiesBasicAssumptions_iff.mpr ⟨example4_satisfiesMSQCWith, ?_, ?_⟩
  · intro y hy u hu
    rw [mem_lagrangeMultipliers_example4_iff] at hy
    rw [example4F_zero] at hu ⊢
    have hsub : VariationalAnalysis.subderiv example4G 0 u = (⟪y, u⟫_ℝ : EReal) :=
      mem_criticalCone_iff.mp hu
    rw [example4G, subderiv_charIndicator (fun _ ↦ le_rfl) u] at hsub
    have hu_tan : u ∈ posTangentConeAt {z : EuclideanSpace ℝ (Fin 2) | ∀ i, z i ≤ 0} 0 := by
      by_contra hnot
      rw [charIndicator_of_notMem hnot] at hsub
      exact EReal.coe_ne_top _ hsub.symm
    let L : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj i
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ {z | ∀ i, L i z ≤ 0} := fun _ ↦ le_rfl
    have hu_nonpos : ∀ i, u i ≤ 0 := by
      have hp := (posTangentConeAt_polyhedron_eq L (fun _ ↦ 0) h0_mem) ▸ hu_tan
      exact fun i ↦ hp i rfl
    exact isParabolicallyEpiDiffAtFor_charIndicator_nonposOrthant hu_nonpos
  · intro y hy
    rw [mem_lagrangeMultipliers_example4_iff] at hy
    rw [example4F_zero]
    exact isParabolicallyRegularAtFor_charIndicator_nonposOrthant fun i ↦ by
      fin_cases i
      · simp [hy.1]
      · exact hy.2

/-- `example4Psi` is prox-regular at `0` for `-2`. -/
theorem example4Psi_isProxRegularAtFor :
    VariationalAnalysis.IsProxRegularAtFor example4Psi 0 (-2 : ℝ) := by
  have hS_closed : IsClosed (Set.Ici (0 : ℝ)) := isClosed_Ici
  have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
  rw [example4Psi_eq_charIndicator, isProxRegularAtFor_iff]
  refine ⟨isLocallyLowerSemicontinuousAt_charIndicator h0_mem ⟨1, zero_lt_one,
    hS_closed.inter Metric.isClosed_closedBall⟩, ?_, 1, zero_lt_one, 0, le_rfl, ?_⟩
  · have hneg2 : (-2 : ℝ) ∈ VariationalAnalysis.innerLimitingSubdiff
        (charIndicator (Set.Ici (0 : ℝ))) 0 := by
      simpa [example4Psi_eq_charIndicator] using neg_two_mem_innerLimitingSubdiff_example4Psi
    exact hneg2
  · intro x hx x' hx' _ v hv_sub
    have hx_mem : x ∈ Set.Ici (0 : ℝ) := by
      by_contra hnot
      rcases mem_innerLimitingSubdiff_iff_exists_seq.mp hv_sub.1 with ⟨hbot, htop, _⟩
      exact htop (charIndicator_of_notMem hnot)
    by_cases hx'_mem : x' ∈ Set.Ici (0 : ℝ)
    · rw [charIndicator_of_mem hx_mem, charIndicator_of_mem hx'_mem]
      simp only [zero_div, zero_mul, sub_zero,
        show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff]
      rcases mem_innerLimitingSubdiff_iff_exists_seq.mp hv_sub.1 with
        ⟨_, _, u, d, hd, hu_tend, _, hd_tend⟩
      have hk_le : ∀ k : ℕ, ⟪d k, x' - u k⟫_ℝ ≤ 0 := by
        intro k
        rcases mem_innerFrechetSubdiff_iff_exists_pos.mp (hd k) with ⟨_, htop_k, hbound_k⟩
        have huk_mem : u k ∈ Set.Ici (0 : ℝ) := by
          by_contra hnot; exact htop_k (charIndicator_of_notMem hnot)
        by_contra hpos; push Not at hpos
        have hnorm_pos : 0 < ‖x' - u k‖ := by
          by_contra h0
          rw [not_lt, norm_le_zero_iff] at h0
          simp [h0] at hpos
        obtain ⟨δ, hδ, hbound⟩ :=
          hbound_k (⟪d k, x' - u k⟫_ℝ / (2 * ‖x' - u k‖)) (by positivity)
        let t : ℝ := min (1 / 2) (δ / (2 * ‖x' - u k‖))
        have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
        have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have hconv_pt : u k + t • (x' - u k) ∈ Set.Ici (0 : ℝ) := by
          have h1 : 0 ≤ (1 - t) * u k := mul_nonneg (by linarith) huk_mem
          have h2 : 0 ≤ t * x' := mul_nonneg ht_pos.le hx'_mem
          rw [Set.mem_Ici, smul_eq_mul]
          linarith
        have hdiff_norm : ‖(u k + t • (x' - u k)) - u k‖ = t * ‖x' - u k‖ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
        have hlt_δ : ‖(u k + t • (x' - u k)) - u k‖ < δ := by
          rw [hdiff_norm]
          have ht_le : t ≤ δ / (2 * ‖x' - u k‖) := min_le_right _ _
          calc t * ‖x' - u k‖ ≤ (δ / (2 * ‖x' - u k‖)) * ‖x' - u k‖ := by gcongr
            _ = δ / 2 := by field_simp [hnorm_pos.ne']
            _ < δ := half_lt_self hδ
        have hq := hbound (u k + t • (x' - u k)) hlt_δ
        rw [charIndicator_of_mem huk_mem, charIndicator_of_mem hconv_pt,
          EReal.toReal_zero, zero_add, add_sub_cancel_left, real_inner_smul_right,
          show ‖t • (x' - u k)‖ = t * ‖x' - u k‖ from
            by rw [norm_smul, Real.norm_of_nonneg ht_pos.le],
          show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff] at hq
        have hcalc : t * ⟪d k, x' - u k⟫_ℝ -
            ⟪d k, x' - u k⟫_ℝ / (2 * ‖x' - u k‖) * (t * ‖x' - u k‖) =
            (t / 2) * ⟪d k, x' - u k⟫_ℝ := by
          field_simp [hnorm_pos.ne']; ring
        rw [hcalc] at hq
        nlinarith
      have hlim : Tendsto (fun k : ℕ ↦ ⟪d k, x' - u k⟫_ℝ) atTop (𝓝 ⟪v, x' - x⟫_ℝ) :=
        hd_tend.inner (tendsto_const_nhds.sub hu_tend)
      rw [show ((0 : ℝ) : EReal).toReal = 0 from rfl, zero_add]
      exact le_of_tendsto hlim (Eventually.of_forall hk_le)
    · rw [charIndicator_of_notMem hx'_mem]
      exact le_top

/-! ### Strong Local Minimality and Corollary 4.1 Consequences in Example 4.1 -/

/-- On `[0, 1]`, `φ(x) - φ(0) ≥ x ≥ x^2` in Example 4.1 (unnumbered display in Example 4.1 of the
paper). -/
theorem example4Phi_sub_zero_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (x : EReal) ≤ example4Phi x - example4Phi 0 ∧
      ((x ^ 2 : ℝ) : EReal) ≤ example4Phi x - example4Phi 0 := by
  rw [example4Phi_zero, sub_zero, example4Phi_apply, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
  have hge := example1Fun_ge_neg_rpow_add_pow_four hx0 hx1
  have hcos : -1 ≤ Real.cos (1 / x) := Real.neg_one_le_cos _
  have hrpow_nonneg : 0 ≤ x ^ ((10 : ℝ) / 3) := Real.rpow_nonneg hx0 _
  have hneg_rpow : -(x ^ ((10 : ℝ) / 3)) ≤ x ^ ((10 : ℝ) / 3) * Real.cos (1 / x) := by
    nlinarith
  have hrpow_le_x : x ^ ((10 : ℝ) / 3) ≤ x := by
    rcases eq_or_lt_of_le hx0 with rfl | hx_pos
    · rw [Real.zero_rpow (by norm_num)]
    · simpa using Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 (by norm_num : (1 : ℝ) ≤ 10 / 3)
  have hx4 : 0 ≤ x ^ 4 := pow_nonneg hx0 4
  have hx_ge_sq : x ^ 2 ≤ x := by nlinarith
  have h1 : x ≤ 2 * x + example1Fun x := by linarith
  exact ⟨h1, le_trans hx_ge_sq h1⟩

/-- `xBar = 0` is a strong local minimizer of `example4Phi + example4Psi` with modulus `κ = 2`. -/
theorem isStrongLocalMinWith_example4 :
    IsStrongLocalMinWith (fun x ↦ example4Phi x + example4Psi x) 0 2 := by
  have hbot0 : example4Phi 0 + example4Psi 0 ≠ ⊥ := by simp
  have htop0 : example4Phi 0 + example4Psi 0 ≠ ⊤ := by simp [EReal.zero_ne_top]
  refine isStrongLocalMinWith_iff.mpr ⟨hbot0, htop0, by norm_num, 1, zero_lt_one,
    fun x hx ↦ ?_⟩
  rw [example4Phi_zero, example4Psi_of_nonneg le_rfl, zero_add, EReal.toReal_zero, zero_add,
    sub_zero, Real.norm_eq_abs, sq_abs]
  have hx_abs : |x| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hx
  by_cases hx0 : 0 ≤ x
  · have hle : ((2 / 2 * x ^ 2 : ℝ) : EReal) ≤ example4Phi x - example4Phi 0 := by
      simpa using (example4Phi_sub_zero_ge hx0 (abs_le.mp hx_abs).2).2
    rw [example4Phi_zero, sub_zero] at hle
    have hpsi0 : example4Psi x = 0 := example4Psi_of_nonneg hx0
    rw [hpsi0, add_zero]
    exact hle
  · push Not at hx0
    have hpsitop : example4Psi x = ⊤ := example4Psi_of_neg hx0
    rw [hpsitop, example4Phi_apply, EReal.coe_add_top]
    exact le_top

/-- Consequently, `example4Phi + example4Psi` satisfies the quadratic growth condition `(i)` at
`0`. -/
theorem satisfiesQGC_example4 :
    SatisfiesQGC (fun x ↦ example4Phi x + example4Psi x) 0 :=
  satisfiesQGC_iff.mpr ⟨2, isStrongLocalMinWith_example4⟩

/-- **Example 4.1** (eq. `(53)`): for `f = example4Phi + example4Psi` at `xBar = 0`, all
second-order conditions `(ii)`–`(vi)` of Corollary 4.1 and the exact quadratic growth modulus
identity hold, while `example4Phi` fails prox-regularity at `(0, 2)`. -/
theorem example_4_1 :
    ¬ VariationalAnalysis.IsProxRegularAtFor example4Phi 0 2 ∧
      SatisfiesQGC (fun x ↦ example4Phi x + example4Psi x) 0 ∧
      (VariationalAnalysis.IsStronglyMetricallySubregularAt
          (VariationalAnalysis.innerLimitingSubdiff (fun x ↦ example4Phi x + example4Psi x)) 0 0 ∧
        ∀ w ∈ VariationalAnalysis.criticalCone example4Psi 0 (-2 : ℝ), (0 : EReal) ≤
          ⨆ y ∈ lagrangeMultipliers example4G example4F 0 example4DF (-2 : ℝ),
            ((⟪lagrangianXXHessian (0 : ℝ →L[ℝ] ℝ) 0 y w, w⟫_ℝ : ℝ) : EReal) +
              VariationalAnalysis.secondSubderiv example4G (example4F 0) y (example4DF w)) ∧
      (VariationalAnalysis.IsStronglyMetricallySubregularAt
          (VariationalAnalysis.innerLimitingSubdiff (fun x ↦ example4Phi x + example4Psi x)) 0 0 ∧
        IsLocalMin (fun x ↦ example4Phi x + example4Psi x) 0) ∧
      (∀ w ≠ (0 : ℝ), ∀ z ∈ VariationalAnalysis.graphicalDeriv
          (VariationalAnalysis.innerLimitingSubdiff example4Psi) 0 (-2 : ℝ) w,
        0 < ⟪(0 : ℝ →L[ℝ] ℝ) w, w⟫_ℝ + ⟪z, w⟫_ℝ) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ w : ℝ, ∀ z ∈ VariationalAnalysis.graphicalDeriv
          (VariationalAnalysis.innerLimitingSubdiff example4Psi) 0 (-2 : ℝ) w,
        c * ‖w‖ ^ 2 ≤ ⟪(0 : ℝ →L[ℝ] ℝ) w, w⟫_ℝ + ⟪z, w⟫_ℝ) ∧
      (∀ w ∈ VariationalAnalysis.criticalCone example4Psi 0 (-2 : ℝ), w ≠ 0 → (0 : EReal) <
        ⨆ y ∈ lagrangeMultipliers example4G example4F 0 example4DF (-2 : ℝ),
          ((⟪lagrangianXXHessian (0 : ℝ →L[ℝ] ℝ) 0 y w, w⟫_ℝ : ℝ) : EReal) +
            VariationalAnalysis.secondSubderiv example4G (example4F 0) y (example4DF w)) ∧
      quadraticGrowthModulus (fun x ↦ example4Phi x + example4Psi x) 0 =
        theorem41ModulusInf example4Psi 0 2 (0 : ℝ →L[ℝ] ℝ) := by
  have h1 : SatisfiesQGC (fun x ↦ example4Phi x + example4Psi x) 0 := satisfiesQGC_example4
  refine ⟨not_isProxRegularAtFor_example4Phi, h1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (corollary_4_1_i_iff_ii (fun x ↦ EReal.coe_ne_bot _) (fun x ↦ charIndicator_ne_bot _ _)
      isExtendedTwiceDiffAt_example4Phi example4_isCompositeRep
      neg_two_mem_innerLimitingSubdiff_example4Psi example4_satisfiesBasicAssumptions
      example4Psi_isProxRegularAtFor).mp h1
  · exact (corollary_4_1_i_iff_iii (fun x ↦ EReal.coe_ne_bot _) (fun x ↦ charIndicator_ne_bot _ _)
      isExtendedTwiceDiffAt_example4Phi example4_isCompositeRep
      neg_two_mem_innerLimitingSubdiff_example4Psi example4_satisfiesBasicAssumptions
      example4Psi_isProxRegularAtFor).mp h1
  · exact (corollary_4_1_i_iff_iv (fun x ↦ EReal.coe_ne_bot _) (fun x ↦ charIndicator_ne_bot _ _)
      isExtendedTwiceDiffAt_example4Phi example4_isCompositeRep
      neg_two_mem_innerLimitingSubdiff_example4Psi example4_satisfiesBasicAssumptions
      example4Psi_isProxRegularAtFor).mp h1
  · exact (corollary_4_1_i_iff_v (fun x ↦ EReal.coe_ne_bot _) (fun x ↦ charIndicator_ne_bot _ _)
      isExtendedTwiceDiffAt_example4Phi example4_isCompositeRep
      neg_two_mem_innerLimitingSubdiff_example4Psi example4_satisfiesBasicAssumptions
      example4Psi_isProxRegularAtFor).mp h1
  · exact (corollary_4_1_i_iff_vi (fun x ↦ EReal.coe_ne_bot _) (fun x ↦ charIndicator_ne_bot _ _)
      isExtendedTwiceDiffAt_example4Phi example4_isCompositeRep
      neg_two_mem_innerLimitingSubdiff_example4Psi example4_satisfiesBasicAssumptions
      example4Psi_isProxRegularAtFor).mp h1
  · exact corollary_4_1_modulus (fun x ↦ EReal.coe_ne_bot _) (fun x ↦ charIndicator_ne_bot _ _)
      isExtendedTwiceDiffAt_example4Phi example4_isCompositeRep
      neg_two_mem_innerLimitingSubdiff_example4Psi example4_satisfiesBasicAssumptions
      example4Psi_isProxRegularAtFor h1

end Papers.arxiv_2109_03399

end
