module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Reza Moradi, Shigeru Furuichi,
   Mohammad Sababheh, "Some Operator Inequalities via Convexity", arXiv:2104.12931,
   https://arxiv.org/abs/2104.12931. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2104_12931.AccretiveHarmonic
public import Papers.arxiv_2104_12931.ConvexityAndMeans
public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Section 2.1: Accretive Matrix Means, Corollary 2.1, and Theorems 2.1, 2.2, 2.4, 2.5

This module formalizes the integral representation of accretive matrix means and normalized
operator-monotone / matrix-concave functions, together with the accretive convexity and
Hermite–Hadamard inequalities of *Some operator inequalities via convexity* by Hamid Reza Moradi,
Shigeru Furuichi, and Mohammad Sababheh (`arXiv:2104.12931v1`):

* **Integral representations** (`accretiveMatrixMean`, `accretiveMatrixFun`,
  `scalarMatrixMonotoneFun`): agreement on positive definite matrices with the continuous
  functional calculus (`accretiveMatrixFun_posDef_eq_cfc`, `accretiveMatrixMean_posDef_eq_conjSqrt`)
  and with `kuboAndoMean` (`accretiveMatrixMean_posDef_eq_kuboAndoMean`), concavity on positive
  definite matrices (`accretiveMatrixFun_concave_posDef`), and agreement on strictly accretive
  matrices with the Dunford holomorphic functional calculus
  (`accretiveMatrixFun_eq_holomorphicCalculusOn`).
* **Bedrani–Kittaneh–Sababheh inequalities**: `accretiveMatrixMean_cartesianRe_le_cartesianRe`,
  `cartesianRe_accretiveMatrixMean_le_sec_sq`, `accretiveMatrixFun_cartesianRe_le_cartesianRe`,
  and `cartesianRe_accretiveMatrixFun_le_sec_sq`.
* **Accretive interpolational paths**: `IsAccretiveInterpolationalPath`, convexity of the vector
  state along positive definite endpoints (`convexOn_re_inner_accretiveMatrixMean_posDef`),
  **Theorem 2.1** (`theorem_2_1`), **Theorem 2.2** (`theorem_2_2`), **Remark 2.1** (`remark_2_1`),
  and the non-affine harmonic interpolational path (`isAccretiveInterpolationalPath_harmonic`).
* **Corollary 2.1** (`corollary_2_1`), **Theorem 2.4** (`theorem_2_4`), **Theorem 2.5**
  (`theorem_2_5`, Hermite–Hadamard inequality for accretive matrices), and a concrete non-commuting
  non-Hermitian `2 × 2` sectorial non-vacuity witness.

All proofs proceed under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter InnerProductSpace Matrix MeasureTheory Ring Set Topology
open scoped MatrixOrder ComplexOrder unitInterval Matrix.Norms.L2Operator Interval

namespace Papers.arxiv_2104_12931

/-! ### Section 1: Matrix Bochner Integral Helpers and Integral Representations -/

section MatrixIntegralHelpers

variable {n : Type*}

private lemma real_smul_eq_complex_smul (a : ℝ) (C : Matrix n n ℂ) : a • C = (a : ℂ) • C := by
  ext i j; simp [Complex.real_smul]

private lemma conjTranspose_real_smul (a : ℝ) (C : Matrix n n ℂ) : (a • C)ᴴ = a • Cᴴ := by
  ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul]

private lemma cartesianRe_real_smul (a : ℝ) (C : Matrix n n ℂ) :
    (a • C).cartesianRe = a • C.cartesianRe := by
  rw [Matrix.cartesianRe_def, Matrix.cartesianRe_def, conjTranspose_real_smul, ← smul_add,
    smul_comm]

private lemma cartesianRe_weightedArithmeticMean (t : ℝ) (A B : Matrix n n ℂ) :
    (weightedArithmeticMean t A B).cartesianRe =
      weightedArithmeticMean t A.cartesianRe B.cartesianRe := by
  rw [weightedArithmeticMean_def, weightedArithmeticMean_def, Matrix.cartesianRe_add,
    cartesianRe_real_smul, cartesianRe_real_smul]

private lemma cartesianRe_arithmeticMean (A B : Matrix n n ℂ) :
    (arithmeticMean A B).cartesianRe = arithmeticMean A.cartesianRe B.cartesianRe := by
  rw [arithmeticMean_def, arithmeticMean_def, cartesianRe_real_smul, Matrix.cartesianRe_add]

private lemma weightedArithmeticMean_add_symm (t : ℝ) (X Y : Matrix n n ℂ) :
    weightedArithmeticMean t X Y + weightedArithmeticMean (1 - t) X Y = X + Y := by
  rw [weightedArithmeticMean_def, weightedArithmeticMean_def, sub_sub_cancel]
  calc (1 - t) • X + t • Y + (t • X + (1 - t) • Y)
      = (1 - t + t) • X + (t + (1 - t)) • Y := by rw [add_smul, add_smul]; abel
    _ = X + Y := by simp

private lemma isHermitian_real_smul {A : Matrix n n ℂ} (hA : A.IsHermitian) (a : ℝ) :
    (a • A).IsHermitian := by rw [Matrix.IsHermitian, conjTranspose_real_smul, hA.eq]

private lemma cartesianRe_eq_self_of_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A.cartesianRe = A := by
  rw [Matrix.cartesianRe_def, hA.eq, ← two_smul ℂ, smul_smul,
    show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]

private lemma smul_le_smul_real {A B : Matrix n n ℂ} {c : ℝ} (hc : 0 ≤ c) (hAB : A ≤ B) :
    c • A ≤ c • B := by rw [Matrix.le_iff] at hAB ⊢; rw [← smul_sub]; exact hAB.smul hc

private lemma posDef_convex_comb {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ((1 - t) • A + t • B).PosDef := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simpa using hA
  · rcases eq_or_lt_of_le (sub_nonneg.mpr ht.2) with h1t0 | h1t_pos
    · obtain rfl : t = 1 := by linarith
      simpa using hB
    · exact (hA.smul h1t_pos).add (hB.smul ht_pos)

variable [Fintype n] [DecidableEq n]

private lemma isStrictlyAccretive_of_posDef {A : Matrix n n ℂ} (hA : A.PosDef) :
    A.IsStrictlyAccretive := by
  rwa [← Matrix.posDef_cartesianRe_iff_isStrictlyAccretive,
    cartesianRe_eq_self_of_isHermitian hA.isHermitian]

private lemma isStrictlyAccretive_one : (1 : Matrix n n ℂ).IsStrictlyAccretive :=
  isStrictlyAccretive_of_posDef Matrix.PosDef.one

private lemma le_of_re_inner_le {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ x : EuclideanSpace ℂ n,
      RCLike.re ⟪x, A.toEuclideanLin x⟫_ℂ ≤ RCLike.re ⟪x, B.toEuclideanLin x⟫_ℂ) : A ≤ B := by
  rw [Matrix.le_iff, ← cartesianRe_eq_self_of_isHermitian (hB.sub hA),
    Matrix.posSemidef_cartesianRe_iff_isAccretive, Matrix.isAccretive_iff]
  intro x; rw [map_sub, LinearMap.sub_apply, inner_sub_right, map_sub]; exact sub_nonneg.mpr (h x)

private lemma re_inner_le_of_le {A B : Matrix n n ℂ} (hAB : A ≤ B) (x : EuclideanSpace ℂ n) :
    RCLike.re ⟪x, A.toEuclideanLin x⟫_ℂ ≤ RCLike.re ⟪x, B.toEuclideanLin x⟫_ℂ := by
  have hpsd : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  rw [← cartesianRe_eq_self_of_isHermitian hpsd.isHermitian,
    Matrix.posSemidef_cartesianRe_iff_isAccretive, Matrix.isAccretive_iff] at hpsd
  have hx := hpsd x; rw [map_sub, LinearMap.sub_apply, inner_sub_right, map_sub] at hx; linarith

private def cartesianReCLM : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap ⟨⟨Matrix.cartesianRe, Matrix.cartesianRe_add⟩,
    fun r X ↦ by simpa using cartesianRe_real_smul r X⟩

private def reInnerCLM (x : EuclideanSpace ℂ n) : Matrix n n ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun M ↦ RCLike.re ⟪x, M.toEuclideanLin x⟫_ℂ,
    fun _ _ ↦ by rw [map_add, LinearMap.add_apply, inner_add_right, map_add]⟩,
    fun _ _ ↦ by dsimp only; rw [real_smul_eq_complex_smul, map_smul, LinearMap.smul_apply,
      inner_smul_right]; simp⟩

private def mulLeftRightCLM (C D : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun M ↦ C * M * D,
    fun _ _ ↦ by rw [Matrix.mul_add, Matrix.add_mul]⟩,
    fun _ _ ↦ by dsimp only; rw [Matrix.mul_smul, Matrix.smul_mul]; rfl⟩

private def evalToEuclideanLinCLM (x : EuclideanSpace ℂ n) :
    Matrix n n ℂ →L[ℝ] EuclideanSpace ℂ n :=
  LinearMap.toContinuousLinearMap ⟨⟨fun M ↦ M.toEuclideanLin x,
    fun _ _ ↦ by rw [map_add, LinearMap.add_apply]⟩,
    fun _ _ ↦ by dsimp only; rw [real_smul_eq_complex_smul, map_smul, LinearMap.smul_apply,
      Complex.coe_smul]; rfl⟩

/-- The Cartesian real part commutes with the Bochner integral of an integrable matrix-valued
function. -/
theorem cartesianRe_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → Matrix n n ℂ} (hF : Integrable F μ) :
    (∫ t, F t ∂μ).cartesianRe = ∫ t, (F t).cartesianRe ∂μ :=
  ((cartesianReCLM (n := n)).integral_comp_comm hF).symm

/-- The Bochner integral of an integrable family of Hermitian matrices is Hermitian. -/
theorem isHermitian_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → Matrix n n ℂ} (hF : Integrable F μ) (hH : ∀ t, (F t).IsHermitian) :
    (∫ t, F t ∂μ).IsHermitian := by
  have heq : (∫ t, F t ∂μ).cartesianRe = ∫ t, F t ∂μ := by
    rw [cartesianRe_integral hF]
    exact MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun t ↦ cartesianRe_eq_self_of_isHermitian (hH t))
  rw [← heq]; exact Matrix.isHermitian_cartesianRe _

/-- Monotonicity of the Bochner integral in the Loewner order on Hermitian matrices. -/
theorem integral_le_integral_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F G : α → Matrix n n ℂ} (hF : Integrable F μ) (hG : Integrable G μ)
    (hHF : ∀ t, (F t).IsHermitian) (hHG : ∀ t, (G t).IsHermitian)
    (hle : ∀ t, F t ≤ G t) :
    ∫ t, F t ∂μ ≤ ∫ t, G t ∂μ := by
  refine le_of_re_inner_le (isHermitian_integral hF hHF) (isHermitian_integral hG hHG) fun x ↦ ?_
  change reInnerCLM x (∫ t, F t ∂μ) ≤ reInnerCLM x (∫ t, G t ∂μ)
  rw [← (reInnerCLM x).integral_comp_comm hF, ← (reInnerCLM x).integral_comp_comm hG]
  exact MeasureTheory.integral_mono ((reInnerCLM x).integrable_comp hF)
    ((reInnerCLM x).integrable_comp hG) fun t ↦ re_inner_le_of_le (hle t) x

private lemma integrable_of_continuous_unitInterval {E : Type*} [NormedAddCommGroup E]
    {ν : Measure unitInterval} [IsProbabilityMeasure ν]
    {f : unitInterval → E} (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma continuous_weightedHarmonicMean_unitInterval {A B : Matrix n n ℂ}
    (hA : A.IsStrictlyAccretive) (hB : B.IsStrictlyAccretive) :
    Continuous (fun t : unitInterval ↦ Matrix.weightedHarmonicMean (t : ℝ) A B) :=
  (continuousOn_weightedHarmonicMean hA hB).comp_continuous continuous_subtype_val fun t ↦ t.2

private lemma integrable_weightedHarmonicMean_unitInterval (ν : Measure unitInterval)
    [IsProbabilityMeasure ν] {A B : Matrix n n ℂ}
    (hA : A.IsStrictlyAccretive) (hB : B.IsStrictlyAccretive) :
    Integrable (fun t : unitInterval ↦ Matrix.weightedHarmonicMean (t : ℝ) A B) ν :=
  integrable_of_continuous_unitInterval (continuous_weightedHarmonicMean_unitInterval hA hB)

end MatrixIntegralHelpers

section IntegralRepresentations

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Integral representation of an accretive matrix mean** (`main.tex` equation `(1.3)`):
$$A \sigma_\nu B = \int_0^1 (A \,!_t\, B)\, d\nu(t)$$
for a probability measure $\nu$ on $[0, 1]$ and matrices $A, B \in \mathcal{M}_n$. -/
def accretiveMatrixMean (ν : Measure unitInterval) (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  ∫ t : unitInterval, Matrix.weightedHarmonicMean (t : ℝ) A B ∂ν

/-- Definitional expansion of `accretiveMatrixMean`. -/
theorem accretiveMatrixMean_def (ν : Measure unitInterval) (A B : Matrix n n ℂ) :
    accretiveMatrixMean ν A B =
      ∫ t : unitInterval, Matrix.weightedHarmonicMean (t : ℝ) A B ∂ν := by rfl

/-- **Integral representation of a normalized operator-monotone / matrix-concave function**
(`main.tex` equation `(1.2)`): $f_\nu(X) = \int_0^1 (I \,!_t\, X)\, d\nu(t)$. -/
def accretiveMatrixFun (ν : Measure unitInterval) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  accretiveMatrixMean ν 1 X

/-- Definitional expansion of `accretiveMatrixFun`. -/
theorem accretiveMatrixFun_def (ν : Measure unitInterval) (X : Matrix n n ℂ) :
    accretiveMatrixFun ν X = accretiveMatrixMean ν 1 X := by rfl

/-- Scalar representing function associated with a probability measure $\nu$ on $[0, 1]$:
$$f_\nu(x) = \int_0^1 ((1 - t) + t x^{-1})^{-1}\, d\nu(t).$$ -/
def scalarMatrixMonotoneFun (ν : Measure unitInterval) (x : ℝ) : ℝ :=
  ∫ t : unitInterval, ((1 - (t : ℝ)) + (t : ℝ) * x⁻¹)⁻¹ ∂ν

/-- Definitional expansion of `scalarMatrixMonotoneFun`. -/
theorem scalarMatrixMonotoneFun_def (ν : Measure unitInterval) (x : ℝ) :
    scalarMatrixMonotoneFun ν x =
      ∫ t : unitInterval, ((1 - (t : ℝ)) + (t : ℝ) * x⁻¹)⁻¹ ∂ν := by rfl

private lemma scalarKernel_pos (t : unitInterval) {x : ℝ} (hx : 0 < x) :
    0 < (1 - (t : ℝ)) + (t : ℝ) * x⁻¹ := by
  rcases eq_or_lt_of_le t.2.1 with ht0 | ht_pos
  · rw [← ht0]; norm_num
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.2.2) (mul_pos ht_pos (inv_pos.mpr hx))

private lemma continuous_scalarKernel (x : ℝ) (hx : 0 < x) :
    Continuous (fun t : unitInterval ↦ ((1 - (t : ℝ)) + (t : ℝ) * x⁻¹)⁻¹) :=
  ((continuous_const.sub continuous_subtype_val).add
    (continuous_subtype_val.mul continuous_const)).inv₀ fun t ↦ (scalarKernel_pos t hx).ne'

/-- Normalization $f_\nu(1) = 1$ for every probability measure $\nu$ on $[0, 1]$. -/
theorem scalarMatrixMonotoneFun_one (ν : Measure unitInterval) [IsProbabilityMeasure ν] :
    scalarMatrixMonotoneFun ν 1 = 1 := by
  rw [scalarMatrixMonotoneFun_def,
    show (fun t : unitInterval ↦ ((1 - (t : ℝ)) + (t : ℝ) * (1 : ℝ)⁻¹)⁻¹) = fun _ ↦ (1 : ℝ) from
      funext fun _ ↦ by norm_num, MeasureTheory.integral_const, probReal_univ, one_smul]

/-- Positivity $f_\nu(x) > 0$ for all $x > 0$ and every probability measure $\nu$ on $[0, 1]$. -/
theorem scalarMatrixMonotoneFun_pos (ν : Measure unitInterval) [IsProbabilityMeasure ν]
    {x : ℝ} (hx : 0 < x) : 0 < scalarMatrixMonotoneFun ν x := by
  rw [scalarMatrixMonotoneFun_def]
  set c : ℝ := min 1 x
  have hc_pos : 0 < c := lt_min zero_lt_one hx
  have hbound : ∀ t : unitInterval, c ≤ ((1 - (t : ℝ)) + (t : ℝ) * x⁻¹)⁻¹ := fun t ↦ by
    rw [le_inv_comm₀ hc_pos (scalarKernel_pos t hx)]
    nlinarith [t.2.1, sub_nonneg.mpr t.2.2, (one_le_inv₀ hc_pos).mpr (min_le_left 1 x),
      (inv_le_inv₀ hx hc_pos).mpr (min_le_right 1 x)]
  refine lt_of_lt_of_le hc_pos ?_
  have hc_int : ∫ _ : unitInterval, c ∂ν = c := by
    rw [MeasureTheory.integral_const, probReal_univ, one_smul]
  rw [← hc_int]
  exact MeasureTheory.integral_mono (integrable_const c)
    (integrable_of_continuous_unitInterval (continuous_scalarKernel x hx)) hbound

/-- Continuity of `scalarMatrixMonotoneFun ν` on $(0, \infty)$. -/
theorem continuousOn_scalarMatrixMonotoneFun (ν : Measure unitInterval) [IsProbabilityMeasure ν] :
    ContinuousOn (scalarMatrixMonotoneFun ν) (Ioi 0) := by
  intro x₀ hx₀
  have hx₀_pos : 0 < x₀ := hx₀
  set s : Set ℝ := Ioo (x₀ / 2) (2 * x₀)
  have hcont_s : ContinuousOn (scalarMatrixMonotoneFun ν) s := by
    refine MeasureTheory.continuousOn_of_dominated (bound := fun _ : unitInterval ↦ max 1 (2 * x₀))
      (fun x hx ↦ (continuous_scalarKernel x (by linarith [hx.1])).aestronglyMeasurable)
      (fun x hx ↦ Filter.Eventually.of_forall fun t ↦ ?_)
      (integrable_const _) (Filter.Eventually.of_forall fun t ↦ ?_)
    · have hx_pos : 0 < x := by linarith [hx.1]
      have hden_pos := scalarKernel_pos t hx_pos
      have hM_pos : 0 < max 1 (2 * x₀) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le), inv_le_comm₀ hden_pos hM_pos]
      nlinarith [t.2.1, sub_nonneg.mpr t.2.2, (inv_le_one₀ hM_pos).mpr (le_max_left 1 (2 * x₀)),
        (inv_le_inv₀ hM_pos hx_pos).mpr (le_trans hx.2.le (le_max_right _ _))]
    · refine ((continuousOn_const (c := 1 - (t : ℝ))).add ((continuousOn_const (c := (t : ℝ))).mul
        ((continuousOn_id (s := s)).inv₀ fun x hx ↦ by change x ≠ 0; linarith [hx.1]))).inv₀
        fun x hx ↦ (scalarKernel_pos t (by change 0 < x; linarith [hx.1])).ne'
  exact (hcont_s.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))).continuousWithinAt

/-- Concavity of `scalarMatrixMonotoneFun ν` on $(0, \infty)$. -/
theorem concaveOn_scalarMatrixMonotoneFun (ν : Measure unitInterval) [IsProbabilityMeasure ν] :
    ConcaveOn ℝ (Ioi 0) (scalarMatrixMonotoneFun ν) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy_pos : 0 < a * x + b * y := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [show b = 1 by linarith]; simpa using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb hy.le)
  have hpt : ∀ t : unitInterval,
      a * ((1 - (t : ℝ)) + (t : ℝ) * x⁻¹)⁻¹ + b * ((1 - (t : ℝ)) + (t : ℝ) * y⁻¹)⁻¹ ≤
        ((1 - (t : ℝ)) + (t : ℝ) * (a * x + b * y)⁻¹)⁻¹ := fun t ↦ by
    have ht1 : 0 ≤ (t : ℝ) := t.2.1
    have h1t : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    have hdx := scalarKernel_pos t hx; have hdy := scalarKernel_pos t hy
    have hdxy := scalarKernel_pos t hxy_pos
    have hx' : 0 < (1 - (t : ℝ)) * x + (t : ℝ) := by
      have : (1 - (t : ℝ)) * x + (t : ℝ) = x * ((1 - (t : ℝ)) + (t : ℝ) * x⁻¹) := by
        field_simp [hx.ne']
      rw [this]; exact mul_pos hx hdx
    have hy' : 0 < (1 - (t : ℝ)) * y + (t : ℝ) := by
      have : (1 - (t : ℝ)) * y + (t : ℝ) = y * ((1 - (t : ℝ)) + (t : ℝ) * y⁻¹) := by
        field_simp [hy.ne']
      rw [this]; exact mul_pos hy hdy
    have hdiff : 1 - ((1 - (t : ℝ)) + (t : ℝ) * (a * x + b * y)⁻¹) *
        (a * ((1 - (t : ℝ)) + (t : ℝ) * x⁻¹)⁻¹ + b * ((1 - (t : ℝ)) + (t : ℝ) * y⁻¹)⁻¹) =
        a * b * (1 - (t : ℝ)) * (t : ℝ) * (x - y) ^ 2 /
          ((a * x + b * y) * ((1 - (t : ℝ)) * x + (t : ℝ)) * ((1 - (t : ℝ)) * y + (t : ℝ))) := by
      obtain rfl : b = 1 - a := by linarith
      field_simp [hx.ne', hy.ne', hxy_pos.ne', hdx.ne', hdy.ne', hx'.ne', hy'.ne']; ring
    have hnn : 0 ≤ a * b * (1 - (t : ℝ)) * (t : ℝ) * (x - y) ^ 2 /
        ((a * x + b * y) * ((1 - (t : ℝ)) * x + (t : ℝ)) * ((1 - (t : ℝ)) * y + (t : ℝ))) :=
      div_nonneg (by positivity) (mul_pos (mul_pos hxy_pos hx') hy').le
    rw [← inv_mul_cancel_left₀ hdxy.ne' (a * _ + b * _)]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hdxy.le))
      (mul_one _).le
  have hint_x := integrable_of_continuous_unitInterval (ν := ν) (continuous_scalarKernel x hx)
  have hint_y := integrable_of_continuous_unitInterval (ν := ν) (continuous_scalarKernel y hy)
  simp only [smul_eq_mul]
  rw [scalarMatrixMonotoneFun_def, scalarMatrixMonotoneFun_def, scalarMatrixMonotoneFun_def,
    ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_add (hint_x.const_mul a) (hint_y.const_mul b)]
  exact MeasureTheory.integral_mono ((hint_x.const_mul a).add (hint_y.const_mul b))
    (integrable_of_continuous_unitInterval (continuous_scalarKernel _ hxy_pos)) hpt

/-- Agreement of `accretiveMatrixFun` with the continuous functional calculus on positive definite
matrices (`main.tex` equation `(1.2)` on $X > 0$). -/
theorem accretiveMatrixFun_posDef_eq_cfc (ν : Measure unitInterval) [IsProbabilityMeasure ν]
    {X : Matrix n n ℂ} (hX : X.PosDef) :
    accretiveMatrixFun ν X = cfc (scalarMatrixMonotoneFun ν) X := by
  have hint := integrable_weightedHarmonicMean_unitInterval ν isStrictlyAccretive_one
    (isStrictlyAccretive_of_posDef hX)
  apply Matrix.toEuclideanLin.injective
  apply hX.isHermitian.eigenvectorBasis.toBasis.ext
  intro i
  simp only [OrthonormalBasis.coe_toBasis]
  set v : EuclideanSpace ℂ n := hX.isHermitian.eigenvectorBasis i
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, X.toEuclideanLin v = (μ : ℂ) • v :=
    ⟨hX.isHermitian.eigenvalues i, by
      ext j; rw [← Matrix.toEuclideanCLM_apply]
      simpa [Matrix.ofLp_toEuclideanCLM, Complex.real_smul] using
        congr_fun (hX.isHermitian.mulVec_eigenvectorBasis i) j⟩
  have hcomm : (accretiveMatrixFun ν X).toEuclideanLin v =
      ∫ t : unitInterval, (Matrix.weightedHarmonicMean (t : ℝ) 1 X).toEuclideanLin v ∂ν :=
    ((evalToEuclideanLinCLM v).integral_comp_comm hint).symm
  rw [hcomm, hX.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul
    (scalarMatrixMonotoneFun ν) hμ]
  have hpt : (fun t : unitInterval ↦ (Matrix.weightedHarmonicMean (t : ℝ) 1 X).toEuclideanLin v) =
      fun t : unitInterval ↦ (((1 - (t : ℝ)) + (t : ℝ) * μ⁻¹)⁻¹ : ℝ) • v := by
    funext t
    rw [hX.weightedHarmonicMean_one_cfc t.2,
      hX.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul _ hμ]
    exact (Complex.coe_smul _ _).symm
  rw [hpt, integral_smul_const, scalarMatrixMonotoneFun_def]; exact (Complex.coe_smul _ _).symm

private lemma vecMul_injective_of_isUnit {C : Matrix n n ℂ} (hC : IsUnit C) :
    Function.Injective C.vecMul := fun x y hxy ↦ by
  have h1 := congr_arg (fun v ↦ v ᵥ* C⁻¹) hxy
  simpa [Matrix.vecMul_vecMul,
    Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det C).mp hC)] using h1

omit [DecidableEq n] in
private lemma posDef_conj_posDef {S B : Matrix n n ℂ} (hS : S.PosDef) (hB : B.PosDef) :
    (S * B * S).PosDef := by
  classical
  have h1 : S * B * Sᴴ = S * B * S := by rw [hS.isHermitian.eq]
  rw [← h1]; exact hB.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit hS.isUnit)

/-- Agreement of `accretiveMatrixMean` on positive definite matrices with the Kubo–Ando formula
$A^{1/2} f_\nu(A^{-1/2} B A^{-1/2}) A^{1/2}$ (`main.tex` equation `(1.1)`). -/
theorem accretiveMatrixMean_posDef_eq_conjSqrt (ν : Measure unitInterval) [IsProbabilityMeasure ν]
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    accretiveMatrixMean ν A B =
      A ^ ((1 : ℝ) / 2) *
        cfc (scalarMatrixMonotoneFun ν) (A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)) *
        A ^ ((1 : ℝ) / 2) := by
  set S : Matrix n n ℂ := A ^ ((1 : ℝ) / 2)
  set Sinv : Matrix n n ℂ := A ^ (-(1 : ℝ) / 2)
  have hS_pd : S.PosDef := hA.rpow_posDef ((1 : ℝ) / 2)
  have hS_mul_S : S * S = A := by
    rw [← CFC.rpow_add hA.isUnit, show (1 : ℝ) / 2 + (1 : ℝ) / 2 = 1 by norm_num,
      CFC.rpow_one A hA.posSemidef.nonneg]
  have hS_mul_Sinv : S * Sinv = 1 := by
    rw [← CFC.rpow_add hA.isUnit, show (1 : ℝ) / 2 + (-(1 : ℝ) / 2) = 0 by norm_num,
      CFC.rpow_zero A hA.posSemidef.nonneg]
  have hSinv_mul_S : Sinv * S = 1 := by
    rw [← CFC.rpow_add hA.isUnit, show -(1 : ℝ) / 2 + (1 : ℝ) / 2 = 0 by norm_num,
      CFC.rpow_zero A hA.posSemidef.nonneg]
  set X : Matrix n n ℂ := Sinv * B * Sinv
  have hX_pd : X.PosDef := posDef_conj_posDef (hA.rpow_posDef (-(1 : ℝ) / 2)) hB
  have hint := integrable_weightedHarmonicMean_unitInterval ν isStrictlyAccretive_one
    (isStrictlyAccretive_of_posDef hX_pd)
  have hpt : ∀ t : unitInterval,
      Matrix.weightedHarmonicMean (t : ℝ) A B =
        S * Matrix.weightedHarmonicMean (t : ℝ) 1 X * S := fun t ↦ by
    have hcong := Matrix.weightedHarmonicMean_congruence hS_pd.isUnit (t : ℝ) 1 X
    rw [hS_pd.isHermitian.eq, Matrix.mul_one, hS_mul_S] at hcong
    have hSXS : S * X * S = B := by
      simp only [X, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc S Sinv, hS_mul_Sinv, Matrix.one_mul, hSinv_mul_S, Matrix.mul_one]
    rw [hSXS] at hcong; exact hcong.symm
  rw [accretiveMatrixMean_def, MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)]
  change ∫ t : unitInterval, mulLeftRightCLM S S (Matrix.weightedHarmonicMean (t : ℝ) 1 X) ∂ν = _
  rw [(mulLeftRightCLM S S).integral_comp_comm hint]
  change S * accretiveMatrixFun ν X * S = _
  rw [accretiveMatrixFun_posDef_eq_cfc ν hX_pd]

private lemma ringInverse_eq_inv_of_isUnit {A : Matrix n n ℂ} (hA : IsUnit A) :
    Ring.inverse A = A⁻¹ := by
  have h1 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  calc Ring.inverse A = Ring.inverse A * (A * A⁻¹) := by rw [h1, Matrix.mul_one]
    _ = (Ring.inverse A * A) * A⁻¹ := by rw [Matrix.mul_assoc]
    _ = A⁻¹ := by rw [Ring.inverse_mul_cancel A hA, Matrix.one_mul]

private lemma toEuclideanCLM_isStrictlyPositive_iff {A : Matrix n n ℂ} :
    IsStrictlyPositive (Matrix.toEuclideanCLM (𝕜 := ℂ) A) ↔ A.PosDef := by
  set φ := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
  rw [← Matrix.isStrictlyPositive_iff_posDef]
  constructor
  · intro h
    obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
    have h0 : 0 ≤ A := by
      rw [← φ.symm_apply_apply A, hb, map_mul, map_star]; exact star_mul_self_nonneg (φ.symm b)
    have hu : IsUnit A := by rw [← φ.symm_apply_apply A]; exact h.isUnit.map φ.symm
    exact hu.isStrictlyPositive h0
  · intro h
    obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
    exact (h.isUnit.map φ).isStrictlyPositive
      (by rw [hb, map_mul, map_star]; exact star_mul_self_nonneg (φ b))

/-- Agreement of `accretiveMatrixMean` on positive definite matrices with `kuboAndoMean` from
Section 1 via `Matrix.toEuclideanCLM`. -/
theorem accretiveMatrixMean_posDef_eq_kuboAndoMean (ν : Measure unitInterval)
    [IsProbabilityMeasure ν] {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (accretiveMatrixMean ν A B) =
      kuboAndoMean (scalarMatrixMonotoneFun ν)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) A) (Matrix.toEuclideanCLM (𝕜 := ℂ) B) := by
  set φ := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
  have hφ_cont : Continuous φ := Matrix.continuous_toEuclideanCLM
  have hinv_sqrt : A ^ (-(1 : ℝ) / 2) = CFC.sqrt (Ring.inverse A) := by
    rw [show A ^ (-(1 : ℝ) / 2) = A⁻¹ ^ ((1 : ℝ) / 2) by simpa [neg_div] using hA.rpow_neg (1 / 2),
      CFC.sqrt_eq_rpow, ringInverse_eq_inv_of_isUnit hA.isUnit]
  have hmap_sqrt : ∀ {M : Matrix n n ℂ}, M.PosDef → φ (CFC.sqrt M) = CFC.sqrt (φ M) :=
    fun {M} hM ↦ by
      rw [CFC.sqrt_eq_real_sqrt (a := M) hM.posSemidef.nonneg,
        CFC.sqrt_eq_real_sqrt (a := φ M) (toEuclideanCLM_isStrictlyPositive_iff.mpr hM).nonneg]
      exact NonUnitalStarAlgHomClass.map_cfcₙ φ Real.sqrt M Real.continuous_sqrt.continuousOn
        Real.sqrt_zero hφ_cont
  have hX_pd := posDef_conj_posDef (hA.rpow_posDef (-(1 : ℝ) / 2)) hB
  have hX_cont : ContinuousOn (scalarMatrixMonotoneFun ν)
      (spectrum ℝ (A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2))) :=
    (continuousOn_scalarMatrixMonotoneFun ν).mono fun _ hr ↦
      hX_pd.isStrictlyPositive.spectrum_pos hr
  have hAinv_pd : (Ring.inverse A).PosDef := by
    rw [ringInverse_eq_inv_of_isUnit hA.isUnit]; exact hA.inv
  rw [accretiveMatrixMean_posDef_eq_conjSqrt ν hA hB, kuboAndoMean_def, CFC.conjSqrt_apply,
    CFC.conjSqrt_apply, map_mul, map_mul,
    StarAlgHomClass.map_cfc φ (scalarMatrixMonotoneFun ν) _ hX_cont hφ_cont,
    map_mul, map_mul, ← CFC.sqrt_eq_rpow, hinv_sqrt, hmap_sqrt hA, hmap_sqrt hAinv_pd,
    map_ringInverse φ A]

/-- The accretive matrix mean of two positive definite matrices is positive definite. -/
theorem accretiveMatrixMean_posDef (ν : Measure unitInterval) [IsProbabilityMeasure ν]
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    (accretiveMatrixMean ν A B).PosDef := by
  set X : Matrix n n ℂ := A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)
  have hX_pd : X.PosDef := posDef_conj_posDef (hA.rpow_posDef (-(1 : ℝ) / 2)) hB
  have hcfc_pd : (cfc (scalarMatrixMonotoneFun ν) X).PosDef := by
    rw [← Matrix.isStrictlyPositive_iff_posDef,
      CStarAlgebra.isStrictlyPositive_iff_isSelfAdjoint_and_spectrum_pos]
    have hcont : ContinuousOn (scalarMatrixMonotoneFun ν) (spectrum ℝ X) :=
      (continuousOn_scalarMatrixMonotoneFun ν).mono fun _ hr ↦
        hX_pd.isStrictlyPositive.spectrum_pos hr
    refine ⟨cfc_predicate (scalarMatrixMonotoneFun ν) X, fun r hr ↦ ?_⟩
    rw [cfc_map_spectrum (scalarMatrixMonotoneFun ν) X hX_pd.isHermitian.isSelfAdjoint hcont] at hr
    rcases hr with ⟨y, hy, rfl⟩
    exact scalarMatrixMonotoneFun_pos ν (hX_pd.isStrictlyPositive.spectrum_pos hy)
  rw [accretiveMatrixMean_posDef_eq_conjSqrt ν hA hB]
  exact posDef_conj_posDef (hA.rpow_posDef ((1 : ℝ) / 2)) hcfc_pd

private lemma weightedHarmonicMean_one_concave_posDef {P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (s : unitInterval) :
    (1 - t) • Matrix.weightedHarmonicMean (s : ℝ) 1 P +
        t • Matrix.weightedHarmonicMean (s : ℝ) 1 Q ≤
      Matrix.weightedHarmonicMean (s : ℝ) 1 ((1 - t) • P + t • Q) := by
  have hPQ : ((1 - t) • P + t • Q).PosDef := posDef_convex_comb hP hQ ht
  rcases eq_or_lt_of_le s.2.1 with hs0 | hs_pos
  · rw [← hs0, Matrix.PosDef.one.weightedHarmonicMean_zero,
      Matrix.PosDef.one.weightedHarmonicMean_zero, Matrix.PosDef.one.weightedHarmonicMean_zero,
      ← add_smul, sub_add_cancel, one_smul]
  · rcases eq_or_lt_of_le s.2.2 with hs1 | hs_lt
    · rw [hs1, hP.weightedHarmonicMean_one, hQ.weightedHarmonicMean_one,
        hPQ.weightedHarmonicMean_one]
    · have h1s_pos : 0 < 1 - (s : ℝ) := sub_pos.mpr hs_lt
      have hA_pd := Matrix.PosDef.one (n := n) (R := ℂ) |>.smul (inv_pos.mpr h1s_pos)
      have hinv_smul : ∀ {c : ℝ} {M : Matrix n n ℂ}, 0 < c → M.PosDef →
          (c⁻¹ • M)⁻¹ = c • M⁻¹ := fun {c M} hc hM ↦ Matrix.inv_eq_right_inv (by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc.ne', one_smul,
          Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)])
      have hpar : ∀ {M : Matrix n n ℂ}, M.PosDef →
          Matrix.weightedHarmonicMean (s : ℝ) 1 M =
            Matrix.parallelSum (((1 - (s : ℝ))⁻¹) • (1 : Matrix n n ℂ)) (((s : ℝ)⁻¹) • M) :=
        fun {M} hM ↦ by
          rw [hA_pd.parallelSum_eq_inv_add_inv (hM.smul (inv_pos.mpr hs_pos)),
            Matrix.weightedHarmonicMean_def, hinv_smul h1s_pos Matrix.PosDef.one,
            hinv_smul hs_pos hM]
      rw [hpar hP, hpar hQ, hpar hPQ]
      have hstep := (Matrix.concaveOn_parallelSum (n := n) (𝕜 := ℂ)).2
        (x := (((1 - (s : ℝ))⁻¹) • (1 : Matrix n n ℂ), ((s : ℝ)⁻¹) • P))
        (y := (((1 - (s : ℝ))⁻¹) • (1 : Matrix n n ℂ), ((s : ℝ)⁻¹) • Q))
        ⟨hA_pd, hP.smul (inv_pos.mpr hs_pos)⟩ ⟨hA_pd, hQ.smul (inv_pos.mpr hs_pos)⟩
        (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      have h1 : (1 - t) • (((1 - (s : ℝ))⁻¹) • (1 : Matrix n n ℂ)) +
          t • (((1 - (s : ℝ))⁻¹) • (1 : Matrix n n ℂ)) =
          ((1 - (s : ℝ))⁻¹) • (1 : Matrix n n ℂ) := by rw [← add_smul, sub_add_cancel, one_smul]
      have h2 : (1 - t) • (((s : ℝ)⁻¹) • P) + t • (((s : ℝ)⁻¹) • Q) =
          ((s : ℝ)⁻¹) • ((1 - t) • P + t • Q) := by
        rw [smul_add, smul_comm, smul_comm ((s : ℝ)⁻¹) t]
      simpa only [Prod.smul_mk, Prod.mk_add_mk, h1, h2] using hstep

/-- Operator concavity of `accretiveMatrixFun ν` on positive definite matrices (`main.tex`
lines 281–297). -/
theorem accretiveMatrixFun_concave_posDef (ν : Measure unitInterval) [IsProbabilityMeasure ν]
    {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • accretiveMatrixFun ν P + t • accretiveMatrixFun ν Q ≤
      accretiveMatrixFun ν ((1 - t) • P + t • Q) := by
  have hPQ : ((1 - t) • P + t • Q).PosDef := posDef_convex_comb hP hQ ht
  have hintP : Integrable
      (fun s : unitInterval ↦ (1 - t) • Matrix.weightedHarmonicMean (s : ℝ) 1 P) ν :=
    (integrable_weightedHarmonicMean_unitInterval ν isStrictlyAccretive_one
      (isStrictlyAccretive_of_posDef hP)).smul (1 - t)
  have hintQ : Integrable
      (fun s : unitInterval ↦ t • Matrix.weightedHarmonicMean (s : ℝ) 1 Q) ν :=
    (integrable_weightedHarmonicMean_unitInterval ν isStrictlyAccretive_one
      (isStrictlyAccretive_of_posDef hQ)).smul t
  rw [accretiveMatrixFun_def, accretiveMatrixFun_def, accretiveMatrixFun_def,
    accretiveMatrixMean_def, accretiveMatrixMean_def, accretiveMatrixMean_def,
    ← MeasureTheory.integral_smul, ← MeasureTheory.integral_smul,
    ← MeasureTheory.integral_add hintP hintQ]
  exact integral_le_integral_of_le (hintP.add hintQ)
    (integrable_weightedHarmonicMean_unitInterval ν isStrictlyAccretive_one
      (isStrictlyAccretive_of_posDef hPQ))
    (fun s ↦ (isHermitian_real_smul (Matrix.PosDef.one.isHermitian_weightedHarmonicMean hP (s : ℝ))
      (1 - t)).add (isHermitian_real_smul
        (Matrix.PosDef.one.isHermitian_weightedHarmonicMean hQ (s : ℝ)) t))
    (fun s ↦ Matrix.PosDef.one.isHermitian_weightedHarmonicMean hPQ (s : ℝ))
    (fun s ↦ weightedHarmonicMean_one_concave_posDef hP hQ ht s)

/-- The open right half-plane $\{z \in \mathbb{C} : \Re(z) > 0\}$. -/
def rightHalfPlane : TopologicalSpace.Opens ℂ :=
  ⟨{z : ℂ | 0 < z.re}, isOpen_lt continuous_const Complex.continuous_re⟩

/-- Complex analytic extension of `scalarMatrixMonotoneFun ν` to the open right half-plane
(`main.tex` equation `(1.2)`). -/
def complexMatrixMonotoneFun (ν : Measure unitInterval) (z : ℂ) : ℂ :=
  ∫ t : unitInterval, ((1 - (t : ℝ) : ℂ) + (t : ℝ) * z⁻¹)⁻¹ ∂ν

/-- Definitional expansion of `complexMatrixMonotoneFun`. -/
theorem complexMatrixMonotoneFun_def (ν : Measure unitInterval) (z : ℂ) :
    complexMatrixMonotoneFun ν z =
      ∫ t : unitInterval, ((1 - (t : ℝ) : ℂ) + (t : ℝ) * z⁻¹)⁻¹ ∂ν := by rfl

/-- The spectrum of any strictly accretive matrix lies in the open right half-plane. -/
theorem spectrum_subset_rightHalfPlane {X : Matrix n n ℂ} (hX : X.IsStrictlyAccretive) :
    spectrum ℂ X ⊆ (rightHalfPlane : Set ℂ) := by
  intro μ hμ
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
  obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hμ
  have hXv : X *ᵥ v = μ • v := by
    have hsub : (algebraMap ℂ (Matrix n n ℂ) μ - X) *ᵥ v = μ • v - X *ᵥ v := by
      rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact (sub_eq_zero.mp (hsub.symm.trans hv)).symm
  set x : EuclideanSpace ℂ n := WithLp.toLp 2 v
  have hx_ne : x ≠ 0 := fun h ↦ hv_ne (by simpa [x] using congr_arg WithLp.ofLp h)
  have hXx : X.toEuclideanLin x = μ • x := by
    ext i; rw [← Matrix.toEuclideanCLM_apply]; simpa [x, Matrix.ofLp_toEuclideanCLM] using
      congr_fun hXv i
  have hpos := (Matrix.isStrictlyAccretive_iff.mp hX) x hx_ne
  rw [hXx, inner_smul_right, inner_self_eq_norm_sq_to_K] at hpos
  have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
  simp only [RCLike.re_to_complex, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hpos
  change 0 < μ.re; nlinarith

private lemma complexDenom_re_pos (t : unitInterval) {z : ℂ} (hz : 0 < z.re) :
    0 < ((1 - (t : ℝ) : ℂ) * z + (t : ℝ)).re := by
  have hre : ((1 - (t : ℝ) : ℂ) * z + (t : ℝ)).re = (1 - (t : ℝ)) * z.re + (t : ℝ) := by
    simp [Complex.mul_re]
  rw [hre]
  rcases eq_or_lt_of_le t.2.1 with ht0 | ht_pos
  · rw [← ht0]; linarith
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.2.2) hz.le) ht_pos

private lemma complexKernel_eq (t : unitInterval) {z : ℂ} (hz : 0 < z.re) :
    ((1 - (t : ℝ) : ℂ) + (t : ℝ) * z⁻¹)⁻¹ = z * ((1 - (t : ℝ) : ℂ) * z + (t : ℝ))⁻¹ := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have h1 : (1 - (t : ℝ) : ℂ) + (t : ℝ) * z⁻¹ = ((1 - (t : ℝ) : ℂ) * z + (t : ℝ)) * z⁻¹ := by
    field_simp [hz0]
  rw [h1, mul_inv, inv_inv, mul_comm]

private lemma hasDerivAt_complexKernel (t : unitInterval) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun w : ℂ ↦ ((1 - (t : ℝ) : ℂ) + (t : ℝ) * w⁻¹)⁻¹)
      ((t : ℂ) * (((1 - (t : ℝ) : ℂ) * z + (t : ℝ)) ^ 2)⁻¹) z := by
  have hd0 : (1 - (t : ℝ) : ℂ) * z + (t : ℝ) ≠ 0 :=
    fun h ↦ by have := complexDenom_re_pos t hz; simp [h] at this
  have hden : HasDerivAt (fun w : ℂ ↦ (1 - (t : ℝ) : ℂ) * w + (t : ℝ)) (1 - (t : ℝ) : ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul (1 - (t : ℝ) : ℂ)).add_const ((t : ℝ) : ℂ)
  have hmul : HasDerivAt (fun w : ℂ ↦ w * ((1 - (t : ℝ) : ℂ) * w + (t : ℝ))⁻¹)
      (1 * ((1 - (t : ℝ) : ℂ) * z + (t : ℝ))⁻¹ +
        z * (-(1 - (t : ℝ) : ℂ) / ((1 - (t : ℝ) : ℂ) * z + (t : ℝ)) ^ 2)) z :=
    (hasDerivAt_id z).mul (hden.inv hd0)
  have hval : 1 * ((1 - (t : ℝ) : ℂ) * z + (t : ℝ))⁻¹ +
      z * (-(1 - (t : ℝ) : ℂ) / ((1 - (t : ℝ) : ℂ) * z + (t : ℝ)) ^ 2) =
      (t : ℂ) * (((1 - (t : ℝ) : ℂ) * z + (t : ℝ)) ^ 2)⁻¹ := by
    field_simp [hd0]; ring
  rw [hval] at hmul
  refine hmul.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
  exact complexKernel_eq t hw

/-- Holomorphicity of `complexMatrixMonotoneFun ν` on the open right half-plane. -/
theorem differentiableOn_complexMatrixMonotoneFun (ν : Measure unitInterval)
    [IsProbabilityMeasure ν] :
    DifferentiableOn ℂ (complexMatrixMonotoneFun ν) rightHalfPlane := by
  intro z₀ hz₀
  have hz₀_pos : 0 < z₀.re := hz₀
  set r : ℝ := z₀.re / 2 with hr_def
  have hr_pos : 0 < r := half_pos hz₀_pos
  set δ : ℝ := min r 1
  have hδ_pos : 0 < δ := lt_min hr_pos zero_lt_one
  have hre_ball : ∀ z ∈ Metric.ball z₀ r, r < z.re := fun z hz ↦ by
    have h1 : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
    have h2 : ‖z - z₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
    linarith [(abs_lt.mp (lt_of_le_of_lt h1 h2)).1, hr_def]
  have hcont_t : ∀ z : ℂ, 0 < z.re →
      Continuous (fun t : unitInterval ↦ ((1 - (t : ℝ) : ℂ) + (t : ℝ) * z⁻¹)⁻¹) := fun z hz ↦ by
    rw [show (fun t : unitInterval ↦ ((1 - (t : ℝ) : ℂ) + (t : ℝ) * z⁻¹)⁻¹) =
        fun t : unitInterval ↦ z * ((1 - (t : ℝ) : ℂ) * z + (t : ℝ))⁻¹ from
      funext fun t ↦ complexKernel_eq t hz]
    refine continuous_const.mul (Continuous.inv₀ ?_ fun t h ↦ by
      have := complexDenom_re_pos t hz; simp [h] at this)
    exact ((continuous_const.sub (Complex.continuous_ofReal.comp continuous_subtype_val)).mul
      continuous_const).add (Complex.continuous_ofReal.comp continuous_subtype_val)
  have hF' : Continuous (fun t : unitInterval ↦
      (t : ℂ) * (((1 - (t : ℝ) : ℂ) * z₀ + (t : ℝ)) ^ 2)⁻¹) := by
    refine (Complex.continuous_ofReal.comp continuous_subtype_val).mul (Continuous.inv₀ ?_
      fun t ↦ pow_ne_zero 2 fun h ↦ by have := complexDenom_re_pos t hz₀_pos; simp [h] at this)
    exact (((continuous_const.sub (Complex.continuous_ofReal.comp continuous_subtype_val)).mul
      continuous_const).add (Complex.continuous_ofReal.comp continuous_subtype_val)).pow 2
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z (t : unitInterval) ↦ ((1 - (t : ℝ) : ℂ) + (t : ℝ) * z⁻¹)⁻¹)
    (F' := fun z (t : unitInterval) ↦ (t : ℂ) * (((1 - (t : ℝ) : ℂ) * z + (t : ℝ)) ^ 2)⁻¹)
    (bound := fun _ : unitInterval ↦ (δ ^ 2)⁻¹) (Metric.ball_mem_nhds z₀ hr_pos)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hr_pos) fun z hz ↦
      (hcont_t z (lt_trans hr_pos (hre_ball z hz))).aestronglyMeasurable)
    (integrable_of_continuous_unitInterval (hcont_t z₀ hz₀_pos)) hF'.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t z hz ↦ by
      have hz_re : r < z.re := hre_ball z hz
      have hden_norm : δ ≤ ‖(1 - (t : ℝ) : ℂ) * z + (t : ℝ)‖ := by
        refine le_trans ?_ (Complex.re_le_norm _)
        have h1 : ((1 - (t : ℝ) : ℂ) * z + (t : ℝ)).re = (1 - (t : ℝ)) * z.re + (t : ℝ) := by
          simp [Complex.mul_re]
        rw [h1]; nlinarith [t.2.1, sub_nonneg.mpr t.2.2, min_le_left r 1, min_le_right r 1]
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg t.2.1]
      exact (mul_le_mul t.2.2
        ((inv_le_inv₀ (sq_pos_of_pos (lt_of_lt_of_le hδ_pos hden_norm))
          (sq_pos_of_pos hδ_pos)).mpr (pow_le_pow_left₀ hδ_pos.le hden_norm 2))
        (inv_nonneg.mpr (sq_nonneg _)) zero_le_one).trans (one_mul _).le)
    (integrable_const (μ := ν) _)
    (Filter.Eventually.of_forall fun t z hz ↦
      hasDerivAt_complexKernel t (lt_trans hr_pos (hre_ball z hz)))
  exact (funext (complexMatrixMonotoneFun_def ν) ▸ hderiv.2).differentiableAt.differentiableWithinAt

/-- **Agreement of `accretiveMatrixFun` with the Dunford holomorphic functional calculus**
(`main.tex` equation `(1.2)`): for every strictly accretive matrix $X \in \mathcal{M}_n$ and
probability measure $\nu$ on $[0, 1]$,
$$\int_0^1 (I \,!_t\, X)\, d\nu(t)
  = \frac{1}{2\pi i} \int_\Gamma f_\nu(z)\, (z I - X)^{-1}\, dz.$$ -/
theorem accretiveMatrixFun_eq_holomorphicCalculusOn (ν : Measure unitInterval)
    [IsProbabilityMeasure ν] {X : Matrix n n ℂ} (hX : X.IsStrictlyAccretive) :
    accretiveMatrixFun ν X =
      TauCeti.holomorphicCalculusOn X rightHalfPlane (spectrum_subset_rightHalfPlane hX)
        (TauCeti.HolomorphicFunctions.of rightHalfPlane (complexMatrixMonotoneFun ν)
          (differentiableOn_complexMatrixMonotoneFun ν)) := by
  classical
  set U := rightHalfPlane
  have hspec : spectrum ℂ X ⊆ (U : Set ℂ) := spectrum_subset_rightHalfPlane hX
  set Φ := TauCeti.holomorphicCalculusOn X U hspec
  have hg_diff : ∀ t : unitInterval,
      DifferentiableOn ℂ (fun z : ℂ ↦ ((1 - (t : ℝ) : ℂ) + (t : ℝ) * z⁻¹)⁻¹) U := fun t _ hz ↦
    (hasDerivAt_complexKernel t hz).differentiableAt.differentiableWithinAt
  have hPhi_t : ∀ t : unitInterval,
      Φ (TauCeti.HolomorphicFunctions.of U
          (fun z : ℂ ↦ ((1 - (t : ℝ) : ℂ) + (t : ℝ) * z⁻¹)⁻¹) (hg_diff t)) =
        Matrix.weightedHarmonicMean (t : ℝ) 1 X := fun t ↦ by
    set gt := TauCeti.HolomorphicFunctions.of U
      (fun z : ℂ ↦ ((1 - (t : ℝ) : ℂ) + (t : ℝ) * z⁻¹)⁻¹) (hg_diff t)
    set idU := TauCeti.HolomorphicFunctions.of U id differentiableOn_id
    have hmul_eq : (((1 - (t : ℝ) : ℂ) • idU) +
        ((t : ℝ) : ℂ) • (1 : TauCeti.holomorphicFunctions U)) * gt = idU := by
      ext z
      have hd0 : (1 - (t : ℝ) : ℂ) * (z : ℂ) + (t : ℝ) ≠ 0 :=
        fun h ↦ by have := complexDenom_re_pos t z.2; simp [h] at this
      simp only [Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_smul, OneMemClass.coe_one,
        ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        ContinuousMap.one_apply, smul_eq_mul, gt, idU, TauCeti.HolomorphicFunctions.of_apply,
        id_eq]
      rw [complexKernel_eq t z.2, mul_one, ← mul_assoc, mul_comm _ (z : ℂ), mul_assoc,
        mul_inv_cancel₀ hd0, mul_one]
    have hPhi_mul := congr_arg Φ hmul_eq
    rw [map_mul, map_add, map_smul, map_smul, map_one,
      TauCeti.holomorphicCalculusOn_id] at hPhi_mul
    have hinv_mul : X⁻¹ * X = 1 :=
      Matrix.nonsing_inv_mul X ((Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit)
    have hXinv := congr_arg (X⁻¹ * ·) hPhi_mul
    have hleft : X⁻¹ * ((1 - (t : ℝ) : ℂ) • X + ((t : ℝ) : ℂ) • (1 : Matrix n n ℂ)) =
        (1 - (t : ℝ)) • (1 : Matrix n n ℂ)⁻¹ + (t : ℝ) • X⁻¹ := by
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hinv_mul, Matrix.mul_one,
        Matrix.inv_eq_right_inv (Matrix.mul_one 1), real_smul_eq_complex_smul,
        real_smul_eq_complex_smul]
      push_cast; rfl
    rw [← Matrix.mul_assoc, hleft, hinv_mul] at hXinv
    have hS_unit : IsUnit ((1 - (t : ℝ)) • (1 : Matrix n n ℂ)⁻¹ + (t : ℝ) • X⁻¹) :=
      (isStrictlyAccretive_convex_comb isStrictlyAccretive_one.inv hX.inv t.2).isUnit
    have hmul_inv := congr_arg (Matrix.weightedHarmonicMean (t : ℝ) 1 X * ·) hXinv
    rw [Matrix.mul_one, ← Matrix.mul_assoc, Matrix.weightedHarmonicMean_def,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hS_unit),
      Matrix.one_mul, ← Matrix.weightedHarmonicMean_def] at hmul_inv
    exact hmul_inv
  obtain ⟨Γ, hΓ, hn, hw⟩ := (spectrum.isCompact X).exists_cycle_windingNumber_eq_one U.isOpen hspec
  have hres_cont : ContinuousOn (resolvent X) (TauCeti.Contour.Cycle.trace Γ) :=
    TauCeti.Contour.Cycle.continuousOn_resolvent (TauCeti.Contour.Cycle.isIn_iff.mpr fun _ hz ↦
      spectrum.notMem_iff.mp (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hz).2)
  obtain ⟨R, hR⟩ :=
    (TauCeti.Contour.Cycle.isCompact_trace Γ).exists_bound_of_continuousOn hres_cont
  have : CompactSpace (TauCeti.Contour.Cycle.trace Γ) :=
    isCompact_iff_compactSpace.mp (TauCeti.Contour.Cycle.isCompact_trace Γ)
  let extFn : C(TauCeti.Contour.Cycle.trace Γ, ℂ) → ℂ → ℂ := fun h z ↦
    if hz : z ∈ TauCeti.Contour.Cycle.trace Γ then h ⟨z, hz⟩ else 0
  have hext_eq : ∀ (h : C(TauCeti.Contour.Cycle.trace Γ, ℂ)) (z : ℂ)
      (hz : z ∈ TauCeti.Contour.Cycle.trace Γ), extFn h z = h ⟨z, hz⟩ := fun _ _ hz ↦ by
    dsimp only [extFn]; split_ifs; rfl
  have hext_cont : ∀ h : C(TauCeti.Contour.Cycle.trace Γ, ℂ),
      ContinuousOn (fun z ↦ extFn h z • resolvent X z) (TauCeti.Contour.Cycle.trace Γ) := fun h ↦ by
    have hh : ContinuousOn (extFn h) (TauCeti.Contour.Cycle.trace Γ) :=
      continuousOn_iff_continuous_domRestrict.mpr
        (h.continuous.congr fun ⟨z, hz⟩ ↦ (hext_eq h z hz).symm)
    exact hh.smul hres_cont
  set L : ℝ := ∑ γ ∈ FreeAbelianGroup.support Γ,
    |(FreeAbelianGroup.coeff γ Γ : ℝ)| * ∫ s in Ι γ.a γ.b, ‖deriv γ s‖
  set C : ℝ := ‖(2 * Real.pi * Complex.I)⁻¹‖ * (L * max R 0)
  let Ψ : C(TauCeti.Contour.Cycle.trace Γ, ℂ) →L[ℝ] Matrix n n ℂ :=
    LinearMap.mkContinuous
      { toFun := fun h ↦ (2 * Real.pi * Complex.I)⁻¹ •
          TauCeti.Contour.Cycle.integral (fun z ↦ extFn h z • resolvent X z) Γ
        map_add' := fun h₁ h₂ ↦ by
          rw [TauCeti.Contour.Cycle.integral_congr (f := fun z ↦ extFn (h₁ + h₂) z • resolvent X z)
              (g := fun z ↦ extFn h₁ z • resolvent X z + extFn h₂ z • resolvent X z)
              (fun z hz ↦ by
                dsimp only; rw [hext_eq (h₁ + h₂) z hz, hext_eq h₁ z hz, hext_eq h₂ z hz]
                exact add_smul _ _ _),
            TauCeti.Contour.Cycle.integral_add (hext_cont h₁) (hext_cont h₂), smul_add]
        map_smul' := fun r h ↦ by
          rw [TauCeti.Contour.Cycle.integral_congr (f := fun z ↦ extFn (r • h) z • resolvent X z)
              (g := fun z ↦ r • (extFn h z • resolvent X z)) (fun z hz ↦ by
                dsimp only; rw [hext_eq (r • h) z hz, hext_eq h z hz, ContinuousMap.smul_apply]
                exact smul_assoc _ _ _),
            TauCeti.Contour.Cycle.integral_smul, smul_comm]; rfl }
      C fun h ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [norm_smul]
        have hbd := TauCeti.Contour.Cycle.norm_integral_le_of_norm_le_const (C := Γ)
          (f := fun z ↦ extFn h z • resolvent X z) (M := ‖h‖ * max R 0) fun z hz ↦ by
            rw [norm_smul, hext_eq h z hz]
            exact mul_le_mul (ContinuousMap.norm_coe_le_norm h ⟨z, hz⟩)
              (le_trans (hR z hz) (le_max_left R 0)) (norm_nonneg _) (norm_nonneg _)
        exact (mul_le_mul_of_nonneg_left hbd (norm_nonneg _)).trans (by simp only [C]; linarith)
  have hPsi_hol : ∀ (f : TauCeti.holomorphicFunctions U) (h : C(TauCeti.Contour.Cycle.trace Γ, ℂ)),
      (∀ z : TauCeti.Contour.Cycle.trace Γ,
        h z = f.val ⟨z.1, (TauCeti.Contour.Cycle.isIn_iff.mp hΓ z.2).1⟩) →
      Ψ h = Φ f := fun f h hEq ↦ by
    dsimp only [Ψ, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [TauCeti.holomorphicCalculusOn_eq_integral X U hspec f Γ hΓ hn hw]
    congr 1
    exact TauCeti.Contour.Cycle.integral_congr fun z hz ↦ by
      have hzU : z ∈ U := (TauCeti.Contour.Cycle.isIn_iff.mp hΓ hz).1
      have hext : TauCeti.HolomorphicFunctions.extend f z = f.val ⟨z, hzU⟩ :=
        TauCeti.HolomorphicFunctions.extend_apply f ⟨z, hzU⟩
      rw [hext_eq h z hz, hEq ⟨z, hz⟩, hext]
  let G : unitInterval → C(TauCeti.Contour.Cycle.trace Γ, ℂ) := fun t ↦
    ⟨fun z ↦ ((1 - (t : ℝ) : ℂ) + (t : ℝ) * (z.1)⁻¹)⁻¹, by
      rw [show (fun z : TauCeti.Contour.Cycle.trace Γ ↦
            ((1 - (t : ℝ) : ℂ) + (t : ℝ) * (z.1)⁻¹)⁻¹) =
          fun z : TauCeti.Contour.Cycle.trace Γ ↦ z.1 * ((1 - (t : ℝ) : ℂ) * z.1 + (t : ℝ))⁻¹ from
        funext fun z ↦ complexKernel_eq t (TauCeti.Contour.Cycle.isIn_iff.mp hΓ z.2).1]
      exact continuous_subtype_val.mul (Continuous.inv₀
        ((continuous_const.mul continuous_subtype_val).add continuous_const) fun z h ↦ by
          have := complexDenom_re_pos t (TauCeti.Contour.Cycle.isIn_iff.mp hΓ z.2).1
          simp [h] at this)⟩
  have hG_cont : Continuous G := by
    refine ContinuousMap.continuous_of_continuous_uncurry G ?_
    rw [show Function.uncurry (fun t z ↦ G t z) =
        fun p : unitInterval × TauCeti.Contour.Cycle.trace Γ ↦
          p.2.1 * ((1 - (p.1 : ℝ) : ℂ) * p.2.1 + (p.1 : ℝ))⁻¹ from
      funext fun ⟨t, z⟩ ↦ complexKernel_eq t (TauCeti.Contour.Cycle.isIn_iff.mp hΓ z.2).1]
    refine (continuous_subtype_val.comp continuous_snd).mul (Continuous.inv₀ ?_ fun p h ↦ by
      have := complexDenom_re_pos p.1 (TauCeti.Contour.Cycle.isIn_iff.mp hΓ p.2.2).1
      simp [h] at this)
    exact ((continuous_const.sub (Complex.continuous_ofReal.comp
        (continuous_subtype_val.comp continuous_fst))).mul
      (continuous_subtype_val.comp continuous_snd)).add
      (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst))
  have hG_int : Integrable G ν := integrable_of_continuous_unitInterval hG_cont
  have hlhs : ∫ t : unitInterval, Ψ (G t) ∂ν = accretiveMatrixFun ν X := by
    rw [accretiveMatrixFun_def, accretiveMatrixMean_def]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [hPsi_hol (TauCeti.HolomorphicFunctions.of U _ (hg_diff t)) (G t)
      (fun z ↦ by
        rw [TauCeti.HolomorphicFunctions.of_apply]; rfl), hPhi_t t]
  have hrhs : Ψ (∫ t : unitInterval, G t ∂ν) =
      Φ (TauCeti.HolomorphicFunctions.of U (complexMatrixMonotoneFun ν)
        (differentiableOn_complexMatrixMonotoneFun ν)) :=
    hPsi_hol _ _ fun z ↦ by
      rw [TauCeti.HolomorphicFunctions.of_apply]
      simpa [G, complexMatrixMonotoneFun_def] using
        ((ContinuousMap.evalCLM ℝ z).integral_comp_comm hG_int).symm
  rw [← hlhs, Ψ.integral_comp_comm hG_int, hrhs]

end IntegralRepresentations

/-! ### Section 2: Bedrani–Kittaneh–Sababheh Inequalities -/

section BedraniKittanehSababheh

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma isSectorialIn_one {α : ℝ} (hα₀ : 0 ≤ α) (hα : α < Real.pi / 2) :
    (1 : Matrix n n ℂ).IsSectorialIn α := by
  rw [Matrix.isSectorialIn_iff]
  intro z hz
  obtain ⟨x, hx_norm, rfl⟩ := Matrix.mem_numericalRange_iff.mp hz
  rw [Complex.mem_rightClosedSector_iff,
    show ⟪x, (1 : Matrix n n ℂ).toEuclideanLin x⟫_ℂ = 1 by
      have hlin : (1 : Matrix n n ℂ).toEuclideanLin x = x := by
        rw [← Matrix.toEuclideanCLM_apply, map_one]; rfl
      rw [hlin, inner_self_eq_norm_sq_to_K, hx_norm]; norm_num]
  simp [Real.tan_nonneg_of_nonneg_of_le_pi_div_two hα₀ hα.le]

/-- **Bedrani–Kittaneh–Sababheh inequality** (`main.tex` equation `(1.4)` / Proposition 5.1):
for strictly accretive matrices $A, B \in \mathcal{M}_n$ and any probability measure $\nu$ on
$[0, 1]$, $(\Re A) \sigma_\nu (\Re B) \le \Re(A \sigma_\nu B)$. -/
theorem accretiveMatrixMean_cartesianRe_le_cartesianRe (ν : Measure unitInterval)
    [IsProbabilityMeasure ν] {A B : Matrix n n ℂ}
    (hA : A.IsStrictlyAccretive) (hB : B.IsStrictlyAccretive) :
    accretiveMatrixMean ν A.cartesianRe B.cartesianRe ≤
      (accretiveMatrixMean ν A B).cartesianRe := by
  have hAre := Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mpr hA
  have hBre := Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mpr hB
  have hint_AB := integrable_weightedHarmonicMean_unitInterval ν hA hB
  rw [accretiveMatrixMean_def, accretiveMatrixMean_def, cartesianRe_integral hint_AB]
  exact integral_le_integral_of_le
    (integrable_weightedHarmonicMean_unitInterval ν (isStrictlyAccretive_of_posDef hAre)
      (isStrictlyAccretive_of_posDef hBre))
    ((cartesianReCLM (n := n)).integrable_comp hint_AB)
    (fun t ↦ hAre.isHermitian_weightedHarmonicMean hBre (t : ℝ))
    (fun _ ↦ Matrix.isHermitian_cartesianRe _)
    (fun t ↦ weightedHarmonicMean_cartesianRe_le_cartesianRe hA hB t.2)

/-- **Bedrani–Kittaneh–Sababheh reverse inequality** (`main.tex` equation `(1.5)` /
Proposition 5.2): for sectorial matrices $A, B \in \mathcal{M}_n$ of half-angle
$\alpha \in [0, \pi / 2)$,
$\Re(A \sigma_\nu B) \le \sec^2(\alpha)\, ((\Re A) \sigma_\nu (\Re B))$. -/
theorem cartesianRe_accretiveMatrixMean_le_sec_sq (ν : Measure unitInterval)
    [IsProbabilityMeasure ν] {α : ℝ} (hα₀ : 0 ≤ α) (hα : α < Real.pi / 2)
    {A B : Matrix n n ℂ} (hA : A.IsSectorialIn α) (hB : B.IsSectorialIn α) :
    (accretiveMatrixMean ν A B).cartesianRe ≤
      ((Real.cos α) ^ 2)⁻¹ • accretiveMatrixMean ν A.cartesianRe B.cartesianRe := by
  have hAre := hA.posDef_cartesianRe; have hBre := hB.posDef_cartesianRe
  have hint_AB := integrable_weightedHarmonicMean_unitInterval ν
    (Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mp hAre)
    (Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mp hBre)
  have hint_re' : Integrable (fun t : unitInterval ↦ ((Real.cos α) ^ 2)⁻¹ •
      Matrix.weightedHarmonicMean (t : ℝ) A.cartesianRe B.cartesianRe) ν :=
    (integrable_weightedHarmonicMean_unitInterval ν (isStrictlyAccretive_of_posDef hAre)
      (isStrictlyAccretive_of_posDef hBre)).smul (((Real.cos α) ^ 2)⁻¹)
  rw [accretiveMatrixMean_def, accretiveMatrixMean_def, cartesianRe_integral hint_AB,
    ← MeasureTheory.integral_smul]
  exact integral_le_integral_of_le ((cartesianReCLM (n := n)).integrable_comp hint_AB)
    hint_re' (fun _ ↦ Matrix.isHermitian_cartesianRe _)
    (fun t ↦ isHermitian_real_smul (hAre.isHermitian_weightedHarmonicMean hBre (t : ℝ)) _)
    (fun t ↦ cartesianRe_weightedHarmonicMean_le_sec_sq hα₀ hα hA hB t.2)

/-- **Bedrani–Kittaneh–Sababheh inequality for operator-monotone functions** (`main.tex`
line 288, Proposition 7.1): $f_\nu(\Re A) \le \Re f_\nu(A)$ for strictly accretive $A$. -/
theorem accretiveMatrixFun_cartesianRe_le_cartesianRe (ν : Measure unitInterval)
    [IsProbabilityMeasure ν] {A : Matrix n n ℂ} (hA : A.IsStrictlyAccretive) :
    accretiveMatrixFun ν A.cartesianRe ≤ (accretiveMatrixFun ν A).cartesianRe := by
  simpa [accretiveMatrixFun_def, Matrix.cartesianRe_one] using
    accretiveMatrixMean_cartesianRe_le_cartesianRe ν (isStrictlyAccretive_one (n := n)) hA

/-- **Bedrani–Kittaneh–Sababheh reverse inequality for operator-monotone functions** (`main.tex`
line 290, Proposition 7.2): $\Re f_\nu(A) \le \sec^2(\alpha)\, f_\nu(\Re A)$ for sectorial $A$ of
half-angle $\alpha \in [0, \pi / 2)$. -/
theorem cartesianRe_accretiveMatrixFun_le_sec_sq (ν : Measure unitInterval)
    [IsProbabilityMeasure ν] {α : ℝ} (hα₀ : 0 ≤ α) (hα : α < Real.pi / 2)
    {A : Matrix n n ℂ} (hA : A.IsSectorialIn α) :
    (accretiveMatrixFun ν A).cartesianRe ≤
      ((Real.cos α) ^ 2)⁻¹ • accretiveMatrixFun ν A.cartesianRe := by
  simpa [accretiveMatrixFun_def, Matrix.cartesianRe_one] using
    cartesianRe_accretiveMatrixMean_le_sec_sq ν hα₀ hα (isSectorialIn_one hα₀ hα) hA

end BedraniKittanehSababheh

/-! ### Section 3: Accretive Interpolational Paths, Theorems 2.1, 2.2, and Remark 2.1 -/

section AccretiveInterpolationalPaths

/-- **Accretive interpolational path** (`main.tex` lines 130–135 and 176): a family of probability
measures $\nu_t$ ($t \in [0, 1]$) on $[0, 1]$ whose induced accretive matrix means
$A \sigma_t B = \int_0^1 (A \,!_s\, B)\, d\nu_t(s)$ form an Uhlmann interpolational path for the
symmetric mean $\sigma = \sigma_{1/2}$ on positive definite matrices. -/
structure IsAccretiveInterpolationalPath (n : Type*) [Fintype n] [DecidableEq n]
    (ν_path : ℝ → Measure unitInterval) : Prop where
  isProb : ∀ t ∈ Icc (0 : ℝ) 1, IsProbabilityMeasure (ν_path t)
  symm_half : ∀ u > 0,
    u * scalarMatrixMonotoneFun (ν_path (1 / 2)) u⁻¹ =
      scalarMatrixMonotoneFun (ν_path (1 / 2)) u
  at_zero : ∀ {A B : Matrix n n ℂ}, A.PosDef → B.PosDef →
    accretiveMatrixMean (ν_path 0) A B = A
  at_one : ∀ {A B : Matrix n n ℂ}, A.PosDef → B.PosDef →
    accretiveMatrixMean (ν_path 1) A B = B
  midpoint_mean : ∀ {A B : Matrix n n ℂ}, A.PosDef → B.PosDef →
    ∀ α ∈ Icc (0 : ℝ) 1, ∀ β ∈ Icc (0 : ℝ) 1,
      accretiveMatrixMean (ν_path (1 / 2)) (accretiveMatrixMean (ν_path α) A B)
        (accretiveMatrixMean (ν_path β) A B) =
        accretiveMatrixMean (ν_path ((α + β) / 2)) A B
  continuousOn_path : ∀ {A B : Matrix n n ℂ}, A.PosDef → B.PosDef →
    ContinuousOn (fun α ↦ accretiveMatrixMean (ν_path α) A B) (Icc 0 1)

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma isInterpolationalPath_of_accretive {ν_path : ℝ → Measure unitInterval}
    (hpath : IsAccretiveInterpolationalPath n ν_path) :
    IsInterpolationalPath (E := EuclideanSpace ℂ n)
      (scalarMatrixMonotoneFun (ν_path (1 / 2)))
      (fun t T S ↦ Matrix.toEuclideanCLM (𝕜 := ℂ)
        (accretiveMatrixMean (ν_path t)
          ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm T)
          ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm S))) := by
  have : IsProbabilityMeasure (ν_path (1 / 2)) := hpath.isProb (1 / 2) ⟨by norm_num, by norm_num⟩
  set φ := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
  have hp : ∀ {T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n},
      IsStrictlyPositive T → (φ.symm T).PosDef := fun hT ↦
    toEuclideanCLM_isStrictlyPositive_iff.mp (by simpa [φ] using hT)
  exact
    { continuousOn_f := continuousOn_scalarMatrixMonotoneFun (ν_path (1 / 2))
      concaveOn_f := concaveOn_scalarMatrixMonotoneFun (ν_path (1 / 2))
      f_one := scalarMatrixMonotoneFun_one (ν_path (1 / 2))
      f_pos := fun _ hu ↦ scalarMatrixMonotoneFun_pos (ν_path (1 / 2)) hu
      f_symm := hpath.symm_half
      strictlyPositive := fun hT hS t ht ↦ by
        have := hpath.isProb t ht
        exact toEuclideanCLM_isStrictlyPositive_iff.mpr
          (accretiveMatrixMean_posDef (ν_path t) (hp hT) (hp hS))
      at_zero := fun {T _} hT hS ↦ by rw [hpath.at_zero (hp hT) (hp hS)]; exact φ.apply_symm_apply T
      at_one := fun {_ S} hT hS ↦ by rw [hpath.at_one (hp hT) (hp hS)]; exact φ.apply_symm_apply S
      at_half := fun hT hS ↦ by
        simpa [φ] using accretiveMatrixMean_posDef_eq_kuboAndoMean (ν_path (1 / 2)) (hp hT) (hp hS)
      midpoint_mean := fun hT hS α hα β hβ ↦ by
        have := hpath.isProb α hα; have := hpath.isProb β hβ
        rw [← accretiveMatrixMean_posDef_eq_kuboAndoMean (ν_path (1 / 2))
            (accretiveMatrixMean_posDef (ν_path α) (hp hT) (hp hS))
            (accretiveMatrixMean_posDef (ν_path β) (hp hT) (hp hS)),
          hpath.midpoint_mean (hp hT) (hp hS) α hα β hβ]
      continuousOn_path := fun hT hS ↦ Matrix.continuous_toEuclideanCLM.comp_continuousOn
        (hpath.continuousOn_path (hp hT) (hp hS)) }

/-- Convexity of $t \mapsto \mathrm{Re}\langle x, (A \sigma_t B) x \rangle$ on $[0, 1]$ for
positive definite $A, B$ along an accretive interpolational path (via `proposition_1_1_convex`). -/
theorem convexOn_re_inner_accretiveMatrixMean_posDef {ν_path : ℝ → Measure unitInterval}
    (hpath : IsAccretiveInterpolationalPath n ν_path) {A B : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (x : EuclideanSpace ℂ n) :
    ConvexOn ℝ (Icc (0 : ℝ) 1)
      (fun t ↦ RCLike.re ⟪x, (accretiveMatrixMean (ν_path t) A B).toEuclideanLin x⟫_ℂ) := by
  have hconv := proposition_1_1_convex (isInterpolationalPath_of_accretive hpath)
    (toEuclideanCLM_isStrictlyPositive_iff.mpr hA) (toEuclideanCLM_isStrictlyPositive_iff.mpr hB) x
  set φ := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
  have hfun : (fun t ↦ RCLike.re ⟪x, (accretiveMatrixMean (ν_path t) A B).toEuclideanLin x⟫_ℂ) =
      fun t ↦ RCLike.re ⟪(φ (accretiveMatrixMean (ν_path t)
        (φ.symm (φ A)) (φ.symm (φ B)))) x, x⟫_ℂ := by
    ext t; simp only [φ, StarAlgEquiv.symm_apply_apply, Matrix.toEuclideanCLM_apply]
    exact inner_re_symm _ _
  rwa [hfun]

/-- **Remark 2.1** (`main.tex` lines 217–221): for positive definite matrices
$A, B \in \mathcal{M}_n$ and $t \in [0, 1]$ with $r = \min\{t, 1 - t\}$ and
$R = \max\{t, 1 - t\}$,
$$2 r (A \nabla B - A \sigma B) \le A \nabla_t B - A \sigma_t B
  \le 2 R (A \nabla B - A \sigma B).$$ -/
theorem remark_2_1 {ν_path : ℝ → Measure unitInterval}
    (hpath : IsAccretiveInterpolationalPath n ν_path) {A B : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (2 * min t (1 - t)) • (arithmeticMean A B - accretiveMatrixMean (ν_path (1 / 2)) A B) ≤
        weightedArithmeticMean t A B - accretiveMatrixMean (ν_path t) A B ∧
      weightedArithmeticMean t A B - accretiveMatrixMean (ν_path t) A B ≤
        (2 * max t (1 - t)) • (arithmeticMean A B - accretiveMatrixMean (ν_path (1 / 2)) A B) := by
  have := hpath.isProb t ht; have := hpath.isProb (1 / 2) ⟨by norm_num, by norm_num⟩
  have hdiff_herm :
      (weightedArithmeticMean t A B - accretiveMatrixMean (ν_path t) A B).IsHermitian := by
    rw [weightedArithmeticMean_def]
    exact ((isHermitian_real_smul hA.isHermitian _).add
      (isHermitian_real_smul hB.isHermitian _)).sub
      (accretiveMatrixMean_posDef (ν_path t) hA hB).isHermitian
  have hmid_herm :
      (arithmeticMean A B - accretiveMatrixMean (ν_path (1 / 2)) A B).IsHermitian := by
    rw [arithmeticMean_def]
    exact (isHermitian_real_smul (hA.isHermitian.add hB.isHermitian) _).sub
      (accretiveMatrixMean_posDef (ν_path (1 / 2)) hA hB).isHermitian
  have h01 : ((0 : ℝ) ∈ Icc 0 1) ∧ ((1 : ℝ) ∈ Icc 0 1) :=
    ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩
  have heval : ∀ (x : EuclideanSpace ℂ n) (c : ℝ),
      (reInnerCLM x (c • (arithmeticMean A B - accretiveMatrixMean (ν_path (1 / 2)) A B)) =
        c * ((reInnerCLM x A + reInnerCLM x B) / 2 -
          reInnerCLM x (accretiveMatrixMean (ν_path (1 / 2)) A B))) ∧
      (reInnerCLM x (weightedArithmeticMean t A B - accretiveMatrixMean (ν_path t) A B) =
        (1 - t) * reInnerCLM x A + t * reInnerCLM x B -
          reInnerCLM x (accretiveMatrixMean (ν_path t) A B)) := fun x c ↦ by
    rw [weightedArithmeticMean_def, arithmeticMean_def]
    simp only [map_sub, map_add, map_smul, smul_eq_mul]; exact ⟨by ring, trivial⟩
  refine ⟨le_of_re_inner_le (isHermitian_real_smul hmid_herm _) hdiff_herm fun x ↦ ?_,
    le_of_re_inner_le hdiff_herm (isHermitian_real_smul hmid_herm _) fun x ↦ ?_⟩
  · have hstep := lemma_1_1_lower (convexOn_re_inner_accretiveMatrixMean_posDef hpath hA hB x)
      h01.1 h01.2 ht
    rw [show (1 - t) * 0 + t * 1 = t by ring, show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num,
      hpath.at_zero hA hB, hpath.at_one hA hB] at hstep
    change reInnerCLM x _ + _ * ((reInnerCLM x _ + reInnerCLM x _) / 2 - reInnerCLM x _) ≤
      _ * reInnerCLM x _ + _ * reInnerCLM x _ at hstep
    have h := heval x (2 * min t (1 - t))
    change reInnerCLM x _ ≤ reInnerCLM x _; rw [h.1, h.2]; linarith
  · have hstep := lemma_1_1_upper (convexOn_re_inner_accretiveMatrixMean_posDef hpath hA hB x)
      h01.1 h01.2 ht
    rw [show (1 - t) * 0 + t * 1 = t by ring, show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num,
      hpath.at_zero hA hB, hpath.at_one hA hB] at hstep
    change _ * reInnerCLM x _ + _ * reInnerCLM x _ ≤
      reInnerCLM x _ + _ * ((reInnerCLM x _ + reInnerCLM x _) / 2 - reInnerCLM x _) at hstep
    have h := heval x (2 * max t (1 - t))
    change reInnerCLM x _ ≤ reInnerCLM x _; rw [h.1, h.2]; linarith

/-- **Theorem 2.1** (`main.tex` Theorem 2.1, ``, lines 177–196): for strictly accretive
matrices $A, B \in \mathcal{M}_n$, an accretive interpolational path $\sigma_t$ for $\sigma$, and
$t \in [0, 1]$ with $R = \max\{t, 1 - t\}$,
$$\Re(A \nabla_t B) \le \Re(A \sigma_t B) + 2 R (\Re(A \nabla B) - (\Re A) \sigma (\Re B)).$$ -/
theorem theorem_2_1 {ν_path : ℝ → Measure unitInterval}
    (hpath : IsAccretiveInterpolationalPath n ν_path) {A B : Matrix n n ℂ}
    (hA : A.IsStrictlyAccretive) (hB : B.IsStrictlyAccretive) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (weightedArithmeticMean t A B).cartesianRe ≤
      (accretiveMatrixMean (ν_path t) A B).cartesianRe +
        (2 * max t (1 - t)) •
          ((arithmeticMean A B).cartesianRe -
            accretiveMatrixMean (ν_path (1 / 2)) A.cartesianRe B.cartesianRe) := by
  have := hpath.isProb t ht
  have hrem := (remark_2_1 hpath (Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mpr hA)
    (Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mpr hB) ht).2
  rw [cartesianRe_weightedArithmeticMean, cartesianRe_arithmeticMean]
  exact le_trans (by simpa [sub_add_cancel, add_comm] using
      add_le_add_right hrem (accretiveMatrixMean (ν_path t) A.cartesianRe B.cartesianRe))
    (add_le_add_left (accretiveMatrixMean_cartesianRe_le_cartesianRe (ν_path t) hA hB) _)

/-- **Theorem 2.2** (`main.tex` Theorem 2.2, ``, lines 199–213): for sectorial matrices
$A, B \in \mathcal{M}_n$ with $W(A), W(B) \subseteq S_\alpha$ ($0 \le \alpha < \pi / 2$), an
accretive interpolational path $\sigma_t$ for $\sigma$, and $t \in [0, 1]$ with
$r = \min\{t, 1 - t\}$,
$$\Re(A \sigma_t B) \le \sec^2(\alpha)
  (\Re(A \nabla_t B) - 2 r (\Re(A \nabla B) - (\Re A) \sigma (\Re B))).$$ -/
theorem theorem_2_2 {ν_path : ℝ → Measure unitInterval}
    (hpath : IsAccretiveInterpolationalPath n ν_path) {α : ℝ} (hα₀ : 0 ≤ α)
    (hα : α < Real.pi / 2) {A B : Matrix n n ℂ}
    (hA : A.IsSectorialIn α) (hB : B.IsSectorialIn α) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (accretiveMatrixMean (ν_path t) A B).cartesianRe ≤
      ((Real.cos α) ^ 2)⁻¹ •
        ((weightedArithmeticMean t A B).cartesianRe -
          (2 * min t (1 - t)) •
            ((arithmeticMean A B).cartesianRe -
              accretiveMatrixMean (ν_path (1 / 2)) A.cartesianRe B.cartesianRe)) := by
  have := hpath.isProb t ht
  have hrem := (remark_2_1 hpath hA.posDef_cartesianRe hB.posDef_cartesianRe ht).1
  rw [cartesianRe_weightedArithmeticMean, cartesianRe_arithmeticMean]
  exact le_trans (cartesianRe_accretiveMatrixMean_le_sec_sq (ν_path t) hα₀ hα hA hB)
    (smul_le_smul_real (inv_nonneg.mpr (sq_nonneg _))
      (by rw [Matrix.le_iff] at hrem ⊢; convert hrem using 1; abel))

/-- The Dirac probability measure family $\delta_{\mathrm{proj}_{[0, 1]}(t)}$ inducing the weighted
harmonic mean path $A \,!_t\, B$. -/
def harmonicPathMeasure (t : ℝ) : Measure unitInterval :=
  Measure.dirac (Set.projIcc (0 : ℝ) 1 zero_le_one t)

/-- Definitional expansion of `harmonicPathMeasure`. -/
theorem harmonicPathMeasure_def (t : ℝ) :
    harmonicPathMeasure t = Measure.dirac (Set.projIcc (0 : ℝ) 1 zero_le_one t) := by rfl

/-- Evaluation of `accretiveMatrixMean` along `harmonicPathMeasure` equals `weightedHarmonicMean`
for $t \in [0, 1]$. -/
theorem accretiveMatrixMean_harmonicPathMeasure {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (A B : Matrix n n ℂ) :
    accretiveMatrixMean (harmonicPathMeasure t) A B = Matrix.weightedHarmonicMean t A B := by
  rw [accretiveMatrixMean_def, harmonicPathMeasure_def, MeasureTheory.integral_dirac]
  simp [Set.projIcc_of_mem zero_le_one ht]

/-- Concrete non-affine instantiation of `IsAccretiveInterpolationalPath` by the weighted harmonic
mean path $A \,!_t\, B$. -/
theorem isAccretiveInterpolationalPath_harmonic :
    IsAccretiveInterpolationalPath n harmonicPathMeasure :=
  { isProb := fun _ _ ↦ by rw [harmonicPathMeasure_def]; exact Measure.dirac.isProbabilityMeasure
    symm_half := fun u hu ↦ by
      rw [scalarMatrixMonotoneFun_def, scalarMatrixMonotoneFun_def, harmonicPathMeasure_def,
        MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
      have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      simp only [Set.projIcc_of_mem zero_le_one hhalf, inv_inv]; field_simp [hu.ne']; ring
    at_zero := fun hA _ ↦ by
      rw [accretiveMatrixMean_harmonicPathMeasure ⟨le_rfl, zero_le_one⟩]
      exact hA.weightedHarmonicMean_zero _
    at_one := fun _ hB ↦ by
      rw [accretiveMatrixMean_harmonicPathMeasure ⟨zero_le_one, le_rfl⟩]
      exact hB.weightedHarmonicMean_one _
    midpoint_mean := fun {A B} hA hB α hα β hβ ↦ by
      have hmid : (α + β) / 2 ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [hα.1, hβ.1], by linarith [hα.2, hβ.2]⟩
      rw [accretiveMatrixMean_harmonicPathMeasure hα, accretiveMatrixMean_harmonicPathMeasure hβ,
        accretiveMatrixMean_harmonicPathMeasure ⟨by norm_num, by norm_num⟩,
        accretiveMatrixMean_harmonicPathMeasure hmid,
        Matrix.weightedHarmonicMean_def, Matrix.weightedHarmonicMean_def,
        Matrix.weightedHarmonicMean_def, Matrix.weightedHarmonicMean_def,
        Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
          (posDef_convex_comb hA.inv hB.inv hα).isUnit),
        Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
          (posDef_convex_comb hA.inv hB.inv hβ).isUnit)]
      congr 1; simp only [smul_add, smul_smul]
      calc ((1 - 1 / 2) * (1 - α)) • A⁻¹ + ((1 - 1 / 2) * α) • B⁻¹ +
            (((1 / 2) * (1 - β)) • A⁻¹ + ((1 / 2) * β) • B⁻¹)
          = ((1 - 1 / 2) * (1 - α) + (1 / 2) * (1 - β)) • A⁻¹ +
              ((1 - 1 / 2) * α + (1 / 2) * β) • B⁻¹ := by rw [add_smul, add_smul]; abel
        _ = (1 - (α + β) / 2) • A⁻¹ + ((α + β) / 2) • B⁻¹ := by congr 2 <;> ring
    continuousOn_path := fun {A B} hA hB ↦
      (continuousOn_weightedHarmonicMean (isStrictlyAccretive_of_posDef hA)
        (isStrictlyAccretive_of_posDef hB)).congr fun _ ht ↦
          accretiveMatrixMean_harmonicPathMeasure ht A B }

end AccretiveInterpolationalPaths

/-! ### Section 4: Corollary 2.1, Theorem 2.4, Theorem 2.5, and Non-Vacuity Witness -/

section Corollary21AndTheorems24_25

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Corollary 2.1** (`main.tex` Corollary 2.1, lines 269–278): integrating Theorem 2.3 against
the representing probability measure $\nu$ yields the two-sided refinement of `(1.4)`:
$$(\Re A) \sigma_\nu (\Re B) \le \int_0^1 (M(t))^{-1}\, d\nu(t) \le \Re(A \sigma_\nu B).$$ -/
theorem corollary_2_1 (ν : Measure unitInterval) [IsProbabilityMeasure ν]
    {A B : Matrix n n ℂ} (hA : A.IsStrictlyAccretive) (hB : B.IsStrictlyAccretive) :
    accretiveMatrixMean ν A.cartesianRe B.cartesianRe ≤
        ∫ t : unitInterval, (theorem_2_3_mid (t : ℝ) A B)⁻¹ ∂ν ∧
      ∫ t : unitInterval, (theorem_2_3_mid (t : ℝ) A B)⁻¹ ∂ν ≤
        (accretiveMatrixMean ν A B).cartesianRe := by
  have hAre := Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mpr hA
  have hBre := Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mpr hB
  have hint_AB := integrable_weightedHarmonicMean_unitInterval ν hA hB
  have hint_mid : Integrable (fun t : unitInterval ↦ (theorem_2_3_mid (t : ℝ) A B)⁻¹) ν :=
    integrable_of_continuous_unitInterval
      ((theorem_2_3_mid_continuousOn hA hB).comp_continuous continuous_subtype_val fun t ↦ t.2)
  rw [accretiveMatrixMean_def, accretiveMatrixMean_def, cartesianRe_integral hint_AB]
  exact ⟨integral_le_integral_of_le
      (integrable_weightedHarmonicMean_unitInterval ν (isStrictlyAccretive_of_posDef hAre)
        (isStrictlyAccretive_of_posDef hBre)) hint_mid
      (fun t ↦ hAre.isHermitian_weightedHarmonicMean hBre (t : ℝ))
      (fun t ↦ (theorem_2_3_mid_posDef hA hB t.2).inv.isHermitian)
      (fun t ↦ (theorem_2_3 hA hB t.2).1),
    integral_le_integral_of_le hint_mid ((cartesianReCLM (n := n)).integrable_comp hint_AB)
      (fun t ↦ (theorem_2_3_mid_posDef hA hB t.2).inv.isHermitian)
      (fun _ ↦ Matrix.isHermitian_cartesianRe _)
      (fun t ↦ (theorem_2_3 hA hB t.2).2)⟩

private lemma theorem_2_4_of_le_half (ν : Measure unitInterval) [IsProbabilityMeasure ν]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα : α < Real.pi / 2)
    {A B : Matrix n n ℂ} (hA : A.IsSectorialIn α) (hB : B.IsSectorialIn α)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1 / 2) :
    (weightedArithmeticMean t (accretiveMatrixFun ν A) (accretiveMatrixFun ν B)).cartesianRe +
        (2 * t * ((Real.cos α) ^ 2)⁻¹) •
          (accretiveMatrixFun ν (arithmeticMean A B).cartesianRe -
            arithmeticMean (accretiveMatrixFun ν A.cartesianRe)
              (accretiveMatrixFun ν B.cartesianRe)) ≤
      ((Real.cos α) ^ 2)⁻¹ • (accretiveMatrixFun ν (weightedArithmeticMean t A B)).cartesianRe := by
  have hcos_sq_pos : 0 < (Real.cos α) ^ 2 :=
    sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα⟩)
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨ht₀, by linarith⟩
  have hAre := hA.posDef_cartesianRe; have hBre := hB.posDef_cartesianRe
  have hAB_t_acc : (weightedArithmeticMean t A B).IsStrictlyAccretive := by
    rw [weightedArithmeticMean_def]
    exact isStrictlyAccretive_convex_comb
      (Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mp hAre)
      (Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mp hBre) ht
  have hM_pd : (arithmeticMean A B).cartesianRe.PosDef := by
    rw [cartesianRe_arithmeticMean, arithmeticMean_def]
    exact (hAre.add hBre).smul (by norm_num : (0 : ℝ) < 1 / 2)
  have hcomb : (weightedArithmeticMean t A B).cartesianRe =
      (1 - 2 * t) • A.cartesianRe + (2 * t) • (arithmeticMean A B).cartesianRe := by
    rw [cartesianRe_weightedArithmeticMean, weightedArithmeticMean_def,
      cartesianRe_arithmeticMean, arithmeticMean_def, smul_smul,
      show 2 * t * (1 / 2) = t by ring, smul_add, ← add_assoc, ← add_smul,
      show 1 - 2 * t + t = 1 - t by ring]
  have hstep2 : (1 - 2 * t) • accretiveMatrixFun ν A.cartesianRe +
        (2 * t) • accretiveMatrixFun ν (arithmeticMean A B).cartesianRe ≤
      accretiveMatrixFun ν (weightedArithmeticMean t A B).cartesianRe := by
    rw [hcomb]; exact accretiveMatrixFun_concave_posDef ν hAre hM_pd ⟨by linarith, by linarith⟩
  have halg : (1 - 2 * t) • accretiveMatrixFun ν A.cartesianRe +
        (2 * t) • accretiveMatrixFun ν (arithmeticMean A B).cartesianRe =
      ((1 - t) • accretiveMatrixFun ν A.cartesianRe + t • accretiveMatrixFun ν B.cartesianRe) +
        (2 * t) • (accretiveMatrixFun ν (arithmeticMean A B).cartesianRe -
          arithmeticMean (accretiveMatrixFun ν A.cartesianRe)
            (accretiveMatrixFun ν B.cartesianRe)) := by
    rw [smul_sub, arithmeticMean_def (accretiveMatrixFun ν A.cartesianRe), smul_smul,
      show 2 * t * (1 / 2) = t by ring, smul_add,
      show (1 - t) • accretiveMatrixFun ν A.cartesianRe =
        (1 - 2 * t) • accretiveMatrixFun ν A.cartesianRe +
          t • accretiveMatrixFun ν A.cartesianRe by rw [← add_smul]; congr 1; ring]
    abel
  have hsec : ∀ {C : Matrix n n ℂ}, C.IsSectorialIn α →
      (Real.cos α) ^ 2 • (accretiveMatrixFun ν C).cartesianRe ≤
        accretiveMatrixFun ν C.cartesianRe := fun hC ↦ by
    have h := smul_le_smul_real hcos_sq_pos.le
      (cartesianRe_accretiveMatrixFun_le_sec_sq ν hα₀ hα hC)
    rwa [smul_smul, mul_inv_cancel₀ hcos_sq_pos.ne', one_smul] at h
  have hstep3 : (Real.cos α) ^ 2 •
        (weightedArithmeticMean t (accretiveMatrixFun ν A) (accretiveMatrixFun ν B)).cartesianRe ≤
      (1 - t) • accretiveMatrixFun ν A.cartesianRe + t • accretiveMatrixFun ν B.cartesianRe := by
    rw [cartesianRe_weightedArithmeticMean, weightedArithmeticMean_def, smul_add,
      smul_comm ((Real.cos α) ^ 2) (1 - t), smul_comm ((Real.cos α) ^ 2) t]
    exact add_le_add (smul_le_smul_real (sub_nonneg.mpr ht.2) (hsec hA))
      (smul_le_smul_real ht.1 (hsec hB))
  have hcomb_le : (Real.cos α) ^ 2 •
        (weightedArithmeticMean t (accretiveMatrixFun ν A) (accretiveMatrixFun ν B)).cartesianRe +
        (2 * t) • (accretiveMatrixFun ν (arithmeticMean A B).cartesianRe -
          arithmeticMean (accretiveMatrixFun ν A.cartesianRe)
            (accretiveMatrixFun ν B.cartesianRe)) ≤
      (accretiveMatrixFun ν (weightedArithmeticMean t A B)).cartesianRe := by
    refine le_trans (add_le_add_left hstep3 _) ?_
    rw [← halg]; exact le_trans hstep2 (accretiveMatrixFun_cartesianRe_le_cartesianRe ν hAB_t_acc)
  have hmul := smul_le_smul_real (inv_nonneg.mpr hcos_sq_pos.le) hcomb_le
  rwa [smul_add, smul_smul, inv_mul_cancel₀ hcos_sq_pos.ne', one_smul, smul_smul,
    mul_comm (((Real.cos α) ^ 2)⁻¹) (2 * t)] at hmul

/-- **Theorem 2.4** (`main.tex` lines 281–305): accretive refinement of concavity for a normalized
matrix-concave function $f_\nu$ and sectorial matrices $A, B \in \mathcal{M}_n$ with
$W(A), W(B) \subseteq S_\alpha$ ($0 \le \alpha < \pi / 2$) and $t \in [0, 1]$,
$r = \min\{t, 1 - t\}$:
$$\Re(f_\nu(A) \nabla_t f_\nu(B)) + 2 r \sec^2(\alpha)
  (f_\nu(\Re(A \nabla B)) - f_\nu(\Re A) \nabla f_\nu(\Re B))
  \le \sec^2(\alpha)\, \Re f_\nu(A \nabla_t B).$$ -/
theorem theorem_2_4 (ν : Measure unitInterval) [IsProbabilityMeasure ν]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα : α < Real.pi / 2)
    {A B : Matrix n n ℂ} (hA : A.IsSectorialIn α) (hB : B.IsSectorialIn α)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (weightedArithmeticMean t (accretiveMatrixFun ν A) (accretiveMatrixFun ν B)).cartesianRe +
        (2 * min t (1 - t) * ((Real.cos α) ^ 2)⁻¹) •
          (accretiveMatrixFun ν (arithmeticMean A B).cartesianRe -
            arithmeticMean (accretiveMatrixFun ν A.cartesianRe)
              (accretiveMatrixFun ν B.cartesianRe)) ≤
      ((Real.cos α) ^ 2)⁻¹ • (accretiveMatrixFun ν (weightedArithmeticMean t A B)).cartesianRe := by
  rcases le_total t (1 / 2 : ℝ) with hle | hge
  · rw [min_eq_left (by linarith)]; exact theorem_2_4_of_le_half ν hα₀ hα hA hB ht.1 hle
  · rw [min_eq_right (by linarith)]
    have h1 := theorem_2_4_of_le_half ν hα₀ hα hB hA (t := 1 - t) (by linarith [ht.2])
      (by linarith)
    have hwa : ∀ (X Y : Matrix n n ℂ),
        weightedArithmeticMean (1 - t) Y X = weightedArithmeticMean t X Y := fun _ _ ↦ by
      rw [weightedArithmeticMean_def, weightedArithmeticMean_def, sub_sub_cancel, add_comm]
    have ha : ∀ (X Y : Matrix n n ℂ), arithmeticMean Y X = arithmeticMean X Y := fun _ _ ↦ by
      rw [arithmeticMean_def, arithmeticMean_def, add_comm]
    rwa [hwa, hwa, ha A B, ha (accretiveMatrixFun ν A.cartesianRe)] at h1

private lemma cartesianRe_weightedArithmeticMean_accretiveMatrixFun_le (ν : Measure unitInterval)
    [IsProbabilityMeasure ν] {α : ℝ} (hα₀ : 0 ≤ α) (hα : α < Real.pi / 2)
    {X Y : Matrix n n ℂ} (hX : X.IsSectorialIn α) (hY : Y.IsSectorialIn α)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (weightedArithmeticMean s (accretiveMatrixFun ν X) (accretiveMatrixFun ν Y)).cartesianRe ≤
      ((Real.cos α) ^ 2)⁻¹ •
        (accretiveMatrixFun ν (weightedArithmeticMean s X Y)).cartesianRe := by
  have hXre := hX.posDef_cartesianRe; have hYre := hY.posDef_cartesianRe
  have hXY : (weightedArithmeticMean s X Y).IsStrictlyAccretive := by
    rw [weightedArithmeticMean_def]
    exact isStrictlyAccretive_convex_comb
      (Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mp hXre)
      (Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mp hYre) hs
  have h1 : (weightedArithmeticMean s (accretiveMatrixFun ν X)
        (accretiveMatrixFun ν Y)).cartesianRe ≤ ((Real.cos α) ^ 2)⁻¹ •
      ((1 - s) • accretiveMatrixFun ν X.cartesianRe + s • accretiveMatrixFun ν Y.cartesianRe) := by
    rw [cartesianRe_weightedArithmeticMean, weightedArithmeticMean_def, smul_add,
      smul_comm (((Real.cos α) ^ 2)⁻¹) (1 - s), smul_comm (((Real.cos α) ^ 2)⁻¹) s]
    exact add_le_add (smul_le_smul_real (sub_nonneg.mpr hs.2)
        (cartesianRe_accretiveMatrixFun_le_sec_sq ν hα₀ hα hX))
      (smul_le_smul_real hs.1 (cartesianRe_accretiveMatrixFun_le_sec_sq ν hα₀ hα hY))
  have h3 := smul_le_smul_real (inv_nonneg.mpr (sq_nonneg (Real.cos α)))
    (accretiveMatrixFun_cartesianRe_le_cartesianRe ν hXY)
  rw [cartesianRe_weightedArithmeticMean, weightedArithmeticMean_def] at h3
  exact le_trans h1 (le_trans (smul_le_smul_real (inv_nonneg.mpr (sq_nonneg (Real.cos α)))
    (accretiveMatrixFun_concave_posDef ν hXre hYre hs)) h3)

private lemma continuousOn_accretiveMatrixFun_segment (ν : Measure unitInterval)
    [IsProbabilityMeasure ν] {A B : Matrix n n ℂ}
    (hA : A.IsStrictlyAccretive) (hB : B.IsStrictlyAccretive) :
    ContinuousOn (fun t : ℝ ↦ (accretiveMatrixFun ν (weightedArithmeticMean t A B)).cartesianRe)
      (Icc 0 1) := by
  have hinv_cont : ∀ {G : ℝ × unitInterval → Matrix n n ℂ},
      ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Set.univ) →
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set unitInterval), IsUnit (G p)) →
      ContinuousOn (fun p ↦ (G p)⁻¹) (Icc (0 : ℝ) 1 ×ˢ Set.univ) := fun hG hu ↦
    ((((continuous_id.matrix_det (n := n) (R := ℂ)).comp_continuousOn hG).inv₀
        fun p hp ↦ ((Matrix.isUnit_iff_isUnit_det _).mp (hu p hp)).ne_zero).smul
      ((continuous_id.matrix_adjugate (n := n) (R := ℂ)).comp_continuousOn hG)).congr
      fun _ _ ↦ by simp [Matrix.inv_def, Ring.inverse_eq_inv']
  have hW_acc : ∀ t ∈ Icc (0 : ℝ) 1, (weightedArithmeticMean t A B).IsStrictlyAccretive :=
    fun _ ht ↦ by rw [weightedArithmeticMean_def]; exact isStrictlyAccretive_convex_comb hA hB ht
  have hcont_joint : ContinuousOn
      (fun p : ℝ × unitInterval ↦
        Matrix.weightedHarmonicMean (p.2 : ℝ) 1 (weightedArithmeticMean p.1 A B))
      (Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
    have hW_inv := hinv_cont
      ((((continuousOn_const.sub continuousOn_fst).smul continuousOn_const).add
        (continuousOn_fst.smul continuousOn_const)).congr fun p _ ↦
          weightedArithmeticMean_def p.1 A B) (fun p hp ↦ (hW_acc p.1 hp.1).isUnit)
    have hs : ContinuousOn (fun p : ℝ × unitInterval ↦ (p.2 : ℝ))
        (Icc (0 : ℝ) 1 ×ˢ Set.univ) := (continuous_subtype_val.comp continuous_snd).continuousOn
    exact (hinv_cont (((continuousOn_const.sub hs).smul continuousOn_const).add (hs.smul hW_inv))
      fun p hp ↦ (isStrictlyAccretive_convex_comb (isStrictlyAccretive_one (n := n)).inv
        (hW_acc p.1 hp.1).inv p.2.2).isUnit).congr fun p _ ↦
          Matrix.weightedHarmonicMean_def (p.2 : ℝ) 1 _
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hcont_joint
  exact (cartesianReCLM (n := n)).continuous.comp_continuousOn
    (MeasureTheory.continuousOn_of_dominated (bound := fun _ : unitInterval ↦ C)
      (fun t ht ↦ (continuous_weightedHarmonicMean_unitInterval isStrictlyAccretive_one
        (hW_acc t ht)).aestronglyMeasurable)
      (fun t ht ↦ Filter.Eventually.of_forall fun s ↦ hC (t, s) ⟨ht, trivial⟩)
      (integrable_const C) (Filter.Eventually.of_forall fun _ ↦
        hcont_joint.comp (continuousOn_id.prodMk continuousOn_const) fun _ ht ↦ ⟨ht, trivial⟩))

/-- **Theorem 2.5 (Hermite–Hadamard inequality for accretive matrices)** (`main.tex` lines 309–327):
for a normalized matrix-concave function $f_\nu$ and sectorial matrices $A, B \in \mathcal{M}_n$
with $W(A), W(B) \subseteq S_\alpha$ ($0 \le \alpha < \pi / 2$),
$$\Re\left(\frac{f_\nu(A) + f_\nu(B)}{2}\right)
  \le \sec^2(\alpha) \int_0^1 \Re f_\nu((1 - t) A + t B)\, dt
  \le \sec^4(\alpha)\, \Re f_\nu\left(\frac{A + B}{2}\right).$$ -/
theorem theorem_2_5 (ν : Measure unitInterval) [IsProbabilityMeasure ν]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα : α < Real.pi / 2)
    {A B : Matrix n n ℂ} (hA : A.IsSectorialIn α) (hB : B.IsSectorialIn α) :
    (arithmeticMean (accretiveMatrixFun ν A) (accretiveMatrixFun ν B)).cartesianRe ≤
        ((Real.cos α) ^ 2)⁻¹ •
          ∫ t in (0 : ℝ)..1,
            (accretiveMatrixFun ν (weightedArithmeticMean t A B)).cartesianRe ∧
      ((Real.cos α) ^ 2)⁻¹ •
          ∫ t in (0 : ℝ)..1,
            (accretiveMatrixFun ν (weightedArithmeticMean t A B)).cartesianRe ≤
        ((Real.cos α) ^ 4)⁻¹ • (accretiveMatrixFun ν (arithmeticMean A B)).cartesianRe := by
  set g : ℝ → Matrix n n ℂ :=
    fun t ↦ (accretiveMatrixFun ν (weightedArithmeticMean t A B)).cartesianRe
  set sec2 : ℝ := ((Real.cos α) ^ 2)⁻¹
  set m : ℝ → Matrix n n ℂ := fun t ↦ sec2 • ((1 / 2 : ℝ) • (g t + g (1 - t)))
  have hg_cont : ContinuousOn g (Icc 0 1) := continuousOn_accretiveMatrixFun_segment ν
    (Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mp hA.posDef_cartesianRe)
    (Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mp hB.posDef_cartesianRe)
  have hg_rev_cont : ContinuousOn (fun t ↦ g (1 - t)) (Icc 0 1) :=
    hg_cont.comp (continuousOn_const.sub continuousOn_id) fun _ ht ↦
      ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      (arithmeticMean (accretiveMatrixFun ν A) (accretiveMatrixFun ν B)).cartesianRe ≤ m t ∧
        m t ≤ ((Real.cos α) ^ 4)⁻¹ • (accretiveMatrixFun ν (arithmeticMean A B)).cartesianRe := by
    intro t ht
    have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
    have hCt : (weightedArithmeticMean t A B).IsSectorialIn α := by
      rw [weightedArithmeticMean_def]; exact isSectorialIn_convex_comb hA hB ht
    have hDt : (weightedArithmeticMean (1 - t) A B).IsSectorialIn α := by
      rw [weightedArithmeticMean_def]; exact isSectorialIn_convex_comb hA hB h1t
    refine ⟨?_, ?_⟩
    · have havg := smul_le_smul_real (c := (1 / 2 : ℝ)) (by norm_num)
        (add_le_add (cartesianRe_weightedArithmeticMean_accretiveMatrixFun_le ν hα₀ hα hA hB ht)
          (cartesianRe_weightedArithmeticMean_accretiveMatrixFun_le ν hα₀ hα hA hB h1t))
      rwa [← Matrix.cartesianRe_add, weightedArithmeticMean_add_symm, ← cartesianRe_real_smul,
        ← arithmeticMean_def, ← smul_add, smul_comm] at havg
    · have hmid := cartesianRe_weightedArithmeticMean_accretiveMatrixFun_le ν hα₀ hα
        hCt hDt (s := 1 / 2) ⟨by norm_num, by norm_num⟩
      have hmid_eq : arithmeticMean (weightedArithmeticMean t A B)
          (weightedArithmeticMean (1 - t) A B) = arithmeticMean A B := by
        rw [arithmeticMean_def, weightedArithmeticMean_add_symm, ← arithmeticMean_def]
      rw [weightedArithmeticMean_half, weightedArithmeticMean_half, hmid_eq,
        cartesianRe_arithmeticMean, arithmeticMean_def] at hmid
      have hmul := smul_le_smul_real (inv_nonneg.mpr (sq_nonneg (Real.cos α))) hmid
      rwa [show sec2 • sec2 • (accretiveMatrixFun ν (arithmeticMean A B)).cartesianRe =
          ((Real.cos α) ^ 4)⁻¹ • (accretiveMatrixFun ν (arithmeticMean A B)).cartesianRe by
        rw [smul_smul, ← mul_inv]; congr 2; ring] at hmul
  have havg_int : ∫ t in (0 : ℝ)..1, m t = sec2 • ∫ t in (0 : ℝ)..1, g t := by
    have hsymm : ∫ t in (0 : ℝ)..1, g (1 - t) = ∫ t in (0 : ℝ)..1, g t := by
      rw [intervalIntegral.integral_comp_sub_left g 1]; norm_num
    rw [show m = fun t ↦ sec2 • ((1 / 2 : ℝ) • (g t + g (1 - t))) from rfl,
      intervalIntegral.integral_smul, intervalIntegral.integral_smul,
      intervalIntegral.integral_add (hg_cont.intervalIntegrable_of_Icc zero_le_one)
        (hg_rev_cont.intervalIntegrable_of_Icc zero_le_one),
      hsymm, ← two_smul ℝ, smul_smul, smul_smul, show sec2 * (1 / 2 : ℝ) * 2 = sec2 by ring]
  have hμ_mid : IntegrableOn m (Ioc 0 1) volume :=
    ((((hg_cont.integrableOn_Icc).mono_set Ioc_subset_Icc_self).add
      ((hg_rev_cont.integrableOn_Icc).mono_set Ioc_subset_Icc_self)).smul (1 / 2 : ℝ)).smul sec2
  have hle_Ioc : ∀ {F G : ℝ → Matrix n n ℂ},
      IntegrableOn F (Ioc 0 1) volume → IntegrableOn G (Ioc 0 1) volume →
      (∀ t ∈ Ioc (0 : ℝ) 1, (F t).IsHermitian) → (∀ t ∈ Ioc (0 : ℝ) 1, (G t).IsHermitian) →
      (∀ t ∈ Ioc (0 : ℝ) 1, F t ≤ G t) → ∫ t in (0 : ℝ)..1, F t ≤ ∫ t in (0 : ℝ)..1, G t :=
    fun {F G} hF hG hHF hHG hle ↦ by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun _ ht ↦
          (Set.indicator_of_mem ht F).symm,
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun _ ht ↦
          (Set.indicator_of_mem ht G).symm]
      exact integral_le_integral_of_le
        (hF.congr_fun (fun _ ht ↦ (Set.indicator_of_mem ht F).symm) measurableSet_Ioc)
        (hG.congr_fun (fun _ ht ↦ (Set.indicator_of_mem ht G).symm) measurableSet_Ioc)
        (fun t ↦ by by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [ht, hHF])
        (fun t ↦ by by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [ht, hHG])
        (fun t ↦ by by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [ht, hle])
  have hHmid : ∀ t ∈ Ioc (0 : ℝ) 1, (m t).IsHermitian := fun _ _ ↦
    isHermitian_real_smul (isHermitian_real_smul
      ((Matrix.isHermitian_cartesianRe _).add (Matrix.isHermitian_cartesianRe _)) _) _
  have hconst_int : ∀ M : Matrix n n ℂ, ∫ _ in (0 : ℝ)..1, M = M := fun _ ↦ by
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
  refine ⟨?_, ?_⟩
  · rw [← hconst_int
        (arithmeticMean (accretiveMatrixFun ν A) (accretiveMatrixFun ν B)).cartesianRe,
      ← havg_int]
    exact hle_Ioc (integrableOn_const (by simp)) hμ_mid
      (fun _ _ ↦ Matrix.isHermitian_cartesianRe _) hHmid
      (fun t ht ↦ (hpt t (Ioc_subset_Icc_self ht)).1)
  · rw [← havg_int, ← hconst_int
        (((Real.cos α) ^ 4)⁻¹ • (accretiveMatrixFun ν (arithmeticMean A B)).cartesianRe)]
    exact hle_Ioc hμ_mid (integrableOn_const (by simp)) hHmid
      (fun _ _ ↦ isHermitian_real_smul (Matrix.isHermitian_cartesianRe _) _)
      (fun t ht ↦ (hpt t (Ioc_subset_Icc_self ht)).2)

/-- Concrete non-vacuity witness: there exist non-Hermitian, non-commuting `2 × 2` sectorial
matrices $A, B$ of half-angle $\pi / 4$ together with a non-affine accretive interpolational path
$\nu_t$ (`harmonicPathMeasure`) and probability measure $\nu$ (`harmonicPathMeasure (1 / 2)`)
jointly satisfying all hypotheses of Theorems 2.1, 2.2, 2.4, 2.5, and Corollary 2.1. -/
theorem exists_accretive_means_and_concavity_witness_fin_two :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℂ) (ν_path : ℝ → Measure unitInterval)
      (ν : Measure unitInterval),
      ¬ A.IsHermitian ∧ ¬ B.IsHermitian ∧ A * B ≠ B * A ∧
        IsAccretiveInterpolationalPath (Fin 2) ν_path ∧
        IsProbabilityMeasure ν ∧
        A.IsSectorialIn (Real.pi / 4) ∧ B.IsSectorialIn (Real.pi / 4) ∧
        A.IsStrictlyAccretive ∧ B.IsStrictlyAccretive ∧
        (0 : ℝ) ≤ Real.pi / 4 ∧ Real.pi / 4 < Real.pi / 2 := by
  obtain ⟨A, B, hAnH, hBnH, hne, hAs, hBs, hAa, hBa⟩ :=
    exists_noncommuting_sectorial_witness_fin_two
  exact ⟨A, B, harmonicPathMeasure, harmonicPathMeasure (1 / 2),
    hAnH, hBnH, hne, isAccretiveInterpolationalPath_harmonic,
    by rw [harmonicPathMeasure_def]; exact Measure.dirac.isProbabilityMeasure,
    hAs, hBs, hAa, hBa, by positivity, by linarith [Real.pi_pos]⟩

end Corollary21AndTheorems24_25

end Papers.arxiv_2104_12931
