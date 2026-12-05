module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail T. Huseynov, Nazim I. Mahmudov,
   "Perturbation theory and linear partial differential equations with delay", arXiv:2110.12515,
   https://arxiv.org/abs/2110.12515. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12515.Defs
public import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Characterization
public import TauCeti.Analysis.Semigroups.Resolvent.Complex
public import Mathlib.Analysis.Calculus.Deriv.Basic

import TauCeti.Analysis.Semigroups.Resolvent.PowerBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Resolvent Perturbation, Semigroup Convolution Leibniz Rule, and Resolvent Power Identities

This module formalizes three analytical foundations of Huseynov and Mahmudov (`arXiv:2110.12515`)
under standard Lean axioms:
- **Lemma 3 & Remark 4**: bounded exponential-delay perturbation of the resolvent of a closed
  operator on a complex Banach space (`lemma3_resolvent_perturbation`,
  `lemma3_resolvent_perturbation_tsum`, `remark4_resolvent_perturbation_symm`,
  `remark4_resolvent_perturbation_symm_tsum`).
- **Lemma 14**: continuity, Leibniz differentiation rule, generator-domain membership, and
  abstract Cauchy identity for the semigroup convolution
  $g(t) = \int_0^t \mathcal{T}(t - s) f(s)\,\mathrm{d}s$ on $[0, \infty)$ and $[0, b]$
  (`semigroupConv`, `semigroupConv_eq_reverse`, `continuousOn_semigroupConv`,
  `lemma14_semigroupConv_deriv_leibniz`, `lemma14_semigroupConv_deriv_Icc`).
- **Resolvent power Laplace identities**: the complex resolvent power formula
  $\mathcal{R}(\lambda_0; A_0)^{n+1} x = \int_0^\infty e^{-\lambda_0 t}\frac{t^n}{n!}
  \mathcal{T}(t) x\,\mathrm{d}t$ and its delayed shift
  (`resolvent_complexGenerator_pow_succ_apply`,
  `resolvent_complexGenerator_pow_succ_shift_apply`).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal

namespace Papers.arxiv_2110_12515

/-! ## Section 1: Resolvent Perturbation (Lemma 3 & Remark 4) -/

section ResolventPerturbation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Bounded perturbation preserves closedness of a partial linear operator. -/
private theorem isClosed_vadd_of_isClosed {A₀ : X →ₗ.[ℂ] X} (hA₀ : A₀.IsClosed)
    (B : X →L[ℂ] X) : ((B : X →ₗ[ℂ] X) +ᵥ A₀).IsClosed := by
  have hcont : Continuous (fun p : X × X => (p.1, p.2 - B p.1)) :=
    continuous_fst.prodMk (continuous_snd.sub (B.continuous.comp continuous_fst))
  have hpre : (((B : X →ₗ[ℂ] X) +ᵥ A₀).graph : Set (X × X)) =
      (fun p : X × X => (p.1, p.2 - B p.1)) ⁻¹' (A₀.graph : Set (X × X)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, SetLike.mem_coe, LinearPMap.mem_graph_iff]
    constructor <;> rintro ⟨⟨x', hx'⟩, rfl, hy⟩
    · refine ⟨⟨x', hx'⟩, rfl, ?_⟩
      rw [LinearPMap.vadd_apply] at hy
      simp only [ContinuousLinearMap.coe_coe] at hy
      rw [← hy]; abel
    · refine ⟨⟨x', hx'⟩, rfl, ?_⟩
      rw [LinearPMap.vadd_apply]
      simp only [ContinuousLinearMap.coe_coe]
      rw [hy]; abel
  change IsClosed ((((B : X →ₗ[ℂ] X) +ᵥ A₀).graph : Set (X × X)))
  rw [hpre]
  exact hA₀.preimage hcont

/-- Scalar simplification for the `n`-th term of the right-factored Neumann series. -/
private theorem mul_smul_pow_eq (R A₁ : X →L[ℂ] X) (lam₀ : ℂ) (τ : ℝ) (n : ℕ) :
    R * ((Complex.exp (-(lam₀ * (τ : ℂ))) • A₁) * R) ^ n =
      Complex.exp (-((n : ℂ) * lam₀ * (τ : ℂ))) • (R * (A₁ * R) ^ n) := by
  rw [smul_mul_assoc, smul_pow, mul_smul_comm, ← Complex.exp_nat_mul]
  congr 2; ring

/-- Scalar simplification for the `n`-th term of the left-factored Neumann series. -/
private theorem smul_pow_mul_eq (R A₁ : X →L[ℂ] X) (lam₀ : ℂ) (τ : ℝ) (n : ℕ) :
    (R * (Complex.exp (-(lam₀ * (τ : ℂ))) • A₁)) ^ n * R =
      Complex.exp (-((n : ℂ) * lam₀ * (τ : ℂ))) • ((R * A₁) ^ n * R) := by
  rw [mul_smul_comm, smul_pow, smul_mul_assoc, ← Complex.exp_nat_mul]
  congr 2; ring

variable [CompleteSpace X]

/-- Bounded exponential-delay perturbation of a closed operator's resolvent under `‖A₁Hat *
R(λ₀; A₀)‖ < 1`, yielding closedness, domain preservation, resolvent existence, and the Neumann
series. -/
theorem lemma3_resolvent_perturbation
    {A₀ : X →ₗ.[ℂ] X} (hA₀ : A₀.IsClosed) (A₁ : X →L[ℂ] X) (τ : ℝ) {lam₀ : ℂ}
    (hlam₀ : lam₀ ∈ A₀.resolventSet)
    (hnorm : ‖(Complex.exp (-(lam₀ * (τ : ℂ))) • A₁) * A₀.resolvent lam₀‖ < 1) :
    let A₁Hat : X →L[ℂ] X := Complex.exp (-(lam₀ * (τ : ℂ))) • A₁
    let A : X →ₗ.[ℂ] X := (A₁Hat : X →ₗ[ℂ] X) +ᵥ A₀
    A.IsClosed ∧
    A.domain = A₀.domain ∧
    lam₀ ∈ A.resolventSet ∧
    HasSum (fun n : ℕ =>
      Complex.exp (-((n : ℂ) * lam₀ * (τ : ℂ))) •
        (A₀.resolvent lam₀ * (A₁ * A₀.resolvent lam₀) ^ n))
      (A.resolvent lam₀) := by
  intro A₁Hat A
  have hclosed : A.IsClosed := isClosed_vadd_of_isClosed hA₀ A₁Hat
  have hdom : A.domain = A₀.domain := LinearPMap.vadd_domain _ _
  have hisRes : LinearPMap.IsResolventAt A lam₀
      (A₀.resolvent lam₀ * Ring.inverse (1 - A₁Hat * A₀.resolvent lam₀)) :=
    ContinuousLinearMap.isResolventAt_vadd_of_norm_mul_resolvent_lt_one A₁Hat hlam₀ hnorm
  have hmem : lam₀ ∈ A.resolventSet := hisRes.mem_resolventSet
  have hresEq : A.resolvent lam₀ =
      A₀.resolvent lam₀ * Ring.inverse (1 - A₁Hat * A₀.resolvent lam₀) :=
    LinearPMap.resolvent_eq_of_isResolventAt hisRes
  have hgeom : HasSum (fun n : ℕ => (A₁Hat * A₀.resolvent lam₀) ^ n)
      (Ring.inverse (1 - A₁Hat * A₀.resolvent lam₀)) :=
    hasSum_geom_series_inverse (A₁Hat * A₀.resolvent lam₀) hnorm
  refine ⟨hclosed, hdom, hmem, ?_⟩
  rw [hresEq]
  exact (hgeom.mul_left (A₀.resolvent lam₀)).congr_fun
    fun n => (mul_smul_pow_eq (A₀.resolvent lam₀) A₁ lam₀ τ n).symm

/-- `tsum` form of the perturbed resolvent equals the sum of the right-factored Neumann series. -/
theorem lemma3_resolvent_perturbation_tsum
    {A₀ : X →ₗ.[ℂ] X} (hA₀ : A₀.IsClosed) (A₁ : X →L[ℂ] X) (τ : ℝ) {lam₀ : ℂ}
    (hlam₀ : lam₀ ∈ A₀.resolventSet)
    (hnorm : ‖(Complex.exp (-(lam₀ * (τ : ℂ))) • A₁) * A₀.resolvent lam₀‖ < 1) :
    (((Complex.exp (-(lam₀ * (τ : ℂ))) • A₁ : X →L[ℂ] X) : X →ₗ[ℂ] X) +ᵥ A₀).resolvent lam₀ =
      ∑' n : ℕ, Complex.exp (-((n : ℂ) * lam₀ * (τ : ℂ))) •
        (A₀.resolvent lam₀ * (A₁ * A₀.resolvent lam₀) ^ n) :=
  ((lemma3_resolvent_perturbation hA₀ A₁ τ hlam₀ hnorm).2.2.2.tsum_eq).symm

/-- Symmetric resolvent perturbation identity under `‖R(λ₀; A₀) * A₁Hat‖ < 1`. -/
theorem remark4_resolvent_perturbation_symm
    {A₀ : X →ₗ.[ℂ] X} (A₁ : X →L[ℂ] X) (τ : ℝ) {lam₀ : ℂ}
    (hlam₀ : lam₀ ∈ A₀.resolventSet)
    (hnorm : ‖A₀.resolvent lam₀ * (Complex.exp (-(lam₀ * (τ : ℂ))) • A₁)‖ < 1) :
    let A₁Hat : X →L[ℂ] X := Complex.exp (-(lam₀ * (τ : ℂ))) • A₁
    let A : X →ₗ.[ℂ] X := (A₁Hat : X →ₗ[ℂ] X) +ᵥ A₀
    lam₀ ∈ A.resolventSet ∧
    HasSum (fun n : ℕ =>
      Complex.exp (-((n : ℂ) * lam₀ * (τ : ℂ))) •
        ((A₀.resolvent lam₀ * A₁) ^ n * A₀.resolvent lam₀))
      (A.resolvent lam₀) := by
  intro A₁Hat A
  set R : X →L[ℂ] X := A₀.resolvent lam₀
  have hunitR : IsUnit (1 - R * A₁Hat) := isUnit_one_sub_of_norm_lt_one hnorm
  set V : X →L[ℂ] X := Ring.inverse (1 - R * A₁Hat)
  have hV_right : (1 - R * A₁Hat) * V = 1 := Ring.mul_inverse_cancel _ hunitR
  have hV_left : V * (1 - R * A₁Hat) = 1 := Ring.inverse_mul_cancel _ hunitR
  have hV_eq_add : V = 1 + R * A₁Hat * V :=
    eq_add_of_sub_eq (by simpa [sub_mul, one_mul, mul_assoc] using hV_right)
  set U : X →L[ℂ] X := 1 + A₁Hat * V * R
  have hU_right : (1 - A₁Hat * R) * U = 1 := by
    have h1 : (1 - A₁Hat * R) * (1 + A₁Hat * V * R) =
        1 + A₁Hat * ((1 - R * A₁Hat) * V - 1) * R := by noncomm_ring
    rw [h1, hV_right, sub_self, mul_zero, zero_mul, add_zero]
  have hU_left : U * (1 - A₁Hat * R) = 1 := by
    have h1 : (1 + A₁Hat * V * R) * (1 - A₁Hat * R) =
        1 + A₁Hat * (V * (1 - R * A₁Hat) - 1) * R := by noncomm_ring
    rw [h1, hV_left, sub_self, mul_zero, zero_mul, add_zero]
  let uL : (X →L[ℂ] X)ˣ := ⟨1 - A₁Hat * R, U, hU_right, hU_left⟩
  have hunitL : IsUnit (1 - A₁Hat * R) := ⟨uL, rfl⟩
  have hinvL : Ring.inverse (1 - A₁Hat * R) = U := Ring.inverse_unit uL
  have hRU : R * U = V * R := by
    calc R * (1 + A₁Hat * V * R) = (1 + R * A₁Hat * V) * R := by noncomm_ring
      _ = V * R := by rw [← hV_eq_add]
  have hisRes : LinearPMap.IsResolventAt A lam₀ (V * R) := by
    have h0 := ContinuousLinearMap.isResolventAt_vadd_of_isUnit_one_sub_mul_resolvent
      A₁Hat hlam₀ hunitL
    rwa [hinvL, hRU] at h0
  refine ⟨hisRes.mem_resolventSet, ?_⟩
  rw [LinearPMap.resolvent_eq_of_isResolventAt hisRes]
  exact ((hasSum_geom_series_inverse (R * A₁Hat) hnorm).mul_right R).congr_fun
    fun n => (smul_pow_mul_eq R A₁ lam₀ τ n).symm

/-- `tsum` form of the perturbed resolvent equals the sum of the left-factored Neumann series. -/
theorem remark4_resolvent_perturbation_symm_tsum
    {A₀ : X →ₗ.[ℂ] X} (A₁ : X →L[ℂ] X) (τ : ℝ) {lam₀ : ℂ}
    (hlam₀ : lam₀ ∈ A₀.resolventSet)
    (hnorm : ‖A₀.resolvent lam₀ * (Complex.exp (-(lam₀ * (τ : ℂ))) • A₁)‖ < 1) :
    (((Complex.exp (-(lam₀ * (τ : ℂ))) • A₁ : X →L[ℂ] X) : X →ₗ[ℂ] X) +ᵥ A₀).resolvent lam₀ =
      ∑' n : ℕ, Complex.exp (-((n : ℂ) * lam₀ * (τ : ℂ))) •
        ((A₀.resolvent lam₀ * A₁) ^ n * A₀.resolvent lam₀) :=
  ((remark4_resolvent_perturbation_symm A₁ τ hlam₀ hnorm).2.tsum_eq).symm

end ResolventPerturbation

/-! ## Section 2: Semigroup Convolution and Leibniz Rule (Lemma 14) -/

section SemigroupConvolution

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The semigroup convolution $g(t) = \int_0^t \mathcal{T}(t - s) f(s)\,\mathrm{d}s$. -/
def semigroupConv (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (f : ℝ → X) (t : ℝ) : X :=
  ∫ s in (0 : ℝ)..t, T.realOperator (t - s) (f s)

/-- Unfolding lemma for `semigroupConv`. -/
theorem semigroupConv_def (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (f : ℝ → X) (t : ℝ) :
    semigroupConv T f t = ∫ s in (0 : ℝ)..t, T.realOperator (t - s) (f s) := by rfl

/-- `semigroupConv T f 0 = 0`. -/
@[simp]
theorem semigroupConv_zero (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (f : ℝ → X) : semigroupConv T f 0 = 0 := by
  rw [semigroupConv_def, intervalIntegral.integral_same]

/-- Change-of-variables symmetry of the semigroup convolution: $\int_0^t \mathcal{T}(t - s)
f(s)\,\mathrm{d}s = \int_0^t \mathcal{T}(s) f(t - s)\,\mathrm{d}s$. -/
theorem semigroupConv_eq_reverse (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (f : ℝ → X) (t : ℝ) :
    semigroupConv T f t = ∫ s in (0 : ℝ)..t, T.realOperator s (f (t - s)) := by
  rw [semigroupConv_def]
  have h := intervalIntegral.integral_comp_sub_left
    (f := fun s => T.realOperator s (f (t - s))) (a := (0 : ℝ)) (b := t) t
  simp only [sub_self, sub_zero, sub_sub_cancel] at h
  exact h

variable [CompleteSpace X]

/-- Uniform operator-norm bound for `T.realOperator r` on `(-∞, R]` for `0 ≤ R`. -/
private theorem exists_norm_realOperator_bound
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M_T : ℝ, 0 < M_T ∧ ∀ r : ℝ, r ≤ R → ‖T.realOperator r‖ ≤ M_T := by
  obtain ⟨ω, M, hb⟩ := T.existsGrowthBound
  refine ⟨M * Real.exp (max ω 0 * R),
    mul_pos (lt_of_lt_of_le zero_lt_one hb.one_le) (Real.exp_pos _), fun r hr => ?_⟩
  by_cases hr0 : 0 ≤ r
  · exact hb.norm_le_mul_exp_max_zero_mul_of_le hr0 hr
  · push Not at hr0
    rw [T.realOperator_of_nonpos hr0.le]
    calc ‖ContinuousLinearMap.id ℝ X‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      _ ≤ M := hb.one_le
      _ = M * Real.exp 0 := by rw [Real.exp_zero, mul_one]
      _ ≤ M * Real.exp (max ω 0 * R) := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_nonneg (le_max_right ω 0) hR)) (le_trans zero_le_one hb.one_le)

/-- Continuity of `semigroupConv T f` on `[0, ∞)` when `f` is continuous on `[0, ∞)`. -/
theorem continuousOn_semigroupConv
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) {f : ℝ → X}
    (hf : ContinuousOn f (Set.Ici 0)) :
    ContinuousOn (semigroupConv T f) (Set.Ici 0) := by
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set R := t₀ + 1
  have hR0 : 0 ≤ R := by linarith [ht₀.out]
  have hf_Icc : ContinuousOn f (Set.Icc 0 R) := hf.mono (fun _ hs => hs.1)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_Icc
  set K' := max K 0
  obtain ⟨M_T, hM_T_pos, hM_T⟩ := exists_norm_realOperator_bound T hR0
  have hjoint : ContinuousOn (fun p : ℝ × ℝ => T.realOperator (p.1 - p.2) (f p.2))
      (Set.Icc 0 R ×ˢ Set.Icc 0 R) :=
    T.continuousOn_realOperator_apply (continuousOn_fst.sub continuousOn_snd)
      (hf_Icc.comp continuousOn_snd fun _ hp => hp.2)
  have hunif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hjoint
  rw [Metric.uniformContinuousOn_iff] at hunif
  set L := max t₀ 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hunif (ε / (2 * L)) (div_pos hε (by positivity))
  set δ₂ := ε / (2 * (M_T * K' + 1))
  have hδ₂_pos : 0 < δ₂ := div_pos hε (by positivity)
  refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁_pos hδ₂_pos) zero_lt_one,
    fun t ht hdist => ?_⟩
  have ht_le_R : t ≤ R := by
    have : |t - t₀| < 1 := lt_of_lt_of_le hdist (min_le_right _ _)
    linarith [(abs_lt.mp this).2]
  have ht₀_le_R : t₀ ≤ R := by linarith
  have hdist1 : |t - t₀| < δ₁ :=
    lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_left _ _))
  have hdist2 : |t - t₀| < δ₂ :=
    lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_right _ _))
  rw [dist_eq_norm, semigroupConv_def, semigroupConv_def]
  set F := fun r s => T.realOperator (r - s) (f s)
  have hFt_0t₀ : IntervalIntegrable (F t) volume 0 t₀ :=
    (T.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
      (hf_Icc.mono (Set.Icc_subset_Icc_right ht₀_le_R))).intervalIntegrable_of_Icc ht₀
  have hFt₀_0t₀ : IntervalIntegrable (F t₀) volume 0 t₀ :=
    (T.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
      (hf_Icc.mono (Set.Icc_subset_Icc_right ht₀_le_R))).intervalIntegrable_of_Icc ht₀
  have hsub_t₀t : Set.uIcc t₀ t ⊆ Set.Icc 0 R := fun _ hs =>
    ⟨le_trans (le_min ht₀ ht) hs.1, le_trans hs.2 (max_le ht₀_le_R ht_le_R)⟩
  have hFt_t₀t : IntervalIntegrable (F t) volume t₀ t :=
    (T.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
      (hf_Icc.mono hsub_t₀t)).intervalIntegrable
  have hsplit : (∫ s in (0 : ℝ)..t, F t s) - (∫ s in (0 : ℝ)..t₀, F t₀ s) =
      (∫ s in (0 : ℝ)..t₀, (F t s - F t₀ s)) + (∫ s in t₀..t, F t s) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hFt_0t₀ hFt_t₀t,
      intervalIntegral.integral_sub hFt_0t₀ hFt₀_0t₀]; abel
  rw [hsplit]
  have h1 : ‖∫ s in (0 : ℝ)..t₀, (F t s - F t₀ s)‖ ≤ ε / 2 := by
    have hbd : ∀ s ∈ Set.uIoc (0 : ℝ) t₀, ‖F t s - F t₀ s‖ ≤ ε / (2 * L) := by
      intro s hs
      rw [Set.uIoc_of_le ht₀] at hs
      have hdp : dist (t, s) (t₀, s) < δ₁ := by
        rwa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
      rw [← dist_eq_norm]
      exact (hδ₁ (t, s) ⟨⟨ht, ht_le_R⟩, ⟨hs.1.le, le_trans hs.2 ht₀_le_R⟩⟩
        (t₀, s) ⟨⟨ht₀, ht₀_le_R⟩, ⟨hs.1.le, le_trans hs.2 ht₀_le_R⟩⟩ hdp).le
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [sub_zero, abs_of_nonneg ht₀] at hle
    calc ‖∫ s in (0 : ℝ)..t₀, (F t s - F t₀ s)‖ ≤ (ε / (2 * L)) * t₀ := hle
      _ ≤ (ε / (2 * L)) * L := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      _ = ε / 2 := by field_simp [hL_pos.ne']
  have h2 : ‖∫ s in t₀..t, F t s‖ < ε / 2 := by
    have hbd : ∀ s ∈ Set.uIoc t₀ t, ‖F t s‖ ≤ M_T * K' := by
      intro s hs
      have hs_mem : s ∈ Set.Icc 0 R := hsub_t₀t (Set.uIoc_subset_uIcc hs)
      calc ‖F t s‖ ≤ ‖T.realOperator (t - s)‖ * ‖f s‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M_T * K' := mul_le_mul (hM_T (t - s) (by linarith [hs_mem.1]))
            ((hK s hs_mem).trans (le_max_left _ _)) (norm_nonneg _) hM_T_pos.le
    have hle : ‖∫ s in t₀..t, F t s‖ ≤ (M_T * K') * |t - t₀| := by
      simpa [abs_sub_comm] using intervalIntegral.norm_integral_le_of_norm_le_const hbd
    calc ‖∫ s in t₀..t, F t s‖ ≤ (M_T * K') * |t - t₀| := hle
      _ ≤ (M_T * K' + 1) * |t - t₀| := by gcongr; linarith
      _ < (M_T * K' + 1) * δ₂ := mul_lt_mul_of_pos_left hdist2 (by positivity)
      _ = ε / 2 := by
          simp only [δ₂]
          have hpos : (M_T * K' + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hpos]
  exact ((norm_add_le _ _).trans_lt (add_lt_add_of_le_of_lt h1 h2)).trans_eq (add_halves ε)

/-- Helper: FTC difference bound for a `C¹` function on `[0, ∞)` over `[a, c] ⊆ [0, ∞)`. -/
private theorem norm_slope_sub_deriv_le {f f' : ℝ → X}
    (hf : ∀ t ≥ 0, HasDerivWithinAt f (f' t) (Set.Ici 0) t)
    (hf' : ContinuousOn f' (Set.Ici 0)) {a c u₀ η : ℝ}
    (ha : 0 ≤ a) (hac : a < c)
    (hbd : ∀ u ∈ Set.Icc a c, ‖f' u - f' u₀‖ ≤ η) :
    ‖(c - a)⁻¹ • (f c - f a) - f' u₀‖ ≤ η := by
  have hsub : Set.Icc a c ⊆ Set.Ici 0 := fun _ hu => le_trans ha hu.1
  have hf_cont : ContinuousOn f (Set.Icc a c) := fun u hu =>
    ((hf u (hsub hu)).continuousWithinAt).mono hsub
  have hf'_int : IntervalIntegrable f' volume a c :=
    (hf'.mono hsub).intervalIntegrable_of_Icc hac.le
  have hftc : ∫ u in a..c, f' u = f c - f a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hac.le hf_cont ?_ hf'_int
    intro u hu
    exact (hf u (le_trans ha hu.1.le)).hasDerivAt (Ici_mem_nhds (lt_of_le_of_lt ha hu.1))
  have hpos : 0 < c - a := sub_pos.mpr hac
  have hdiff : (c - a)⁻¹ • (f c - f a) - f' u₀ =
      (c - a)⁻¹ • ∫ u in a..c, (f' u - f' u₀) := by
    rw [intervalIntegral.integral_sub hf'_int intervalIntegrable_const, hftc,
      intervalIntegral.integral_const]
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  have hint : ‖∫ u in a..c, (f' u - f' u₀)‖ ≤ η * (c - a) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := c) (C := η)
      (f := fun u => f' u - f' u₀) fun u hu => by
        rw [Set.uIoc_of_le hac.le] at hu
        exact hbd u ⟨hu.1.le, hu.2⟩
    rwa [abs_of_pos hpos] at h1
  calc (c - a)⁻¹ * ‖∫ u in a..c, (f' u - f' u₀)‖
      ≤ (c - a)⁻¹ * (η * (c - a)) := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hpos.le)
    _ = η := by field_simp [hpos.ne']

/-- Helper: Leibniz differentiation of `semigroupConv T f` on `[0, ∞)`. -/
private theorem hasDerivWithinAt_semigroupConv
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) {f f' : ℝ → X}
    (hf : ∀ t ≥ 0, HasDerivWithinAt f (f' t) (Set.Ici 0) t)
    (hf' : ContinuousOn f' (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (semigroupConv T f)
      (T.realOperator t (f 0) + ∫ s in (0 : ℝ)..t, T.realOperator (t - s) (f' s))
      (Set.Ici 0) t := by
  have hf_cont : ContinuousOn f (Set.Ici 0) := fun u hu => (hf u hu).continuousWithinAt
  rw [← semigroupConv_def T f' t, semigroupConv_eq_reverse T f' t,
    hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set R := t + 1
  have hR0 : 0 ≤ R := by linarith
  have hsubR : Set.Icc 0 R ⊆ Set.Ici 0 := fun _ hs => hs.1
  have hf'_Icc : ContinuousOn f' (Set.Icc 0 R) := hf'.mono hsubR
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'_Icc
  set K' := max K 0
  obtain ⟨M_T, hM_T_pos, hM_T⟩ := exists_norm_realOperator_bound T hR0
  set L := max R 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hunif_f' := isCompact_Icc.uniformContinuousOn_of_continuous hf'_Icc
  rw [Metric.uniformContinuousOn_iff] at hunif_f'
  set η := ε / (4 * M_T * L)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hunif_f' η (div_pos hε (by positivity))
  set δ₂ := ε / (4 * (M_T * K' + 1))
  have hδ₂_pos : 0 < δ₂ := div_pos hε (by positivity)
  have hjoint : ContinuousOn (fun p : ℝ × ℝ => T.realOperator p.1 (f p.2))
      (Set.Icc 0 R ×ˢ Set.Icc 0 R) :=
    T.continuousOn_realOperator_apply continuousOn_fst
      ((hf_cont.mono hsubR).comp continuousOn_snd fun _ hp => hp.2)
  have hjoint_at := hjoint (t, 0) ⟨⟨ht, by linarith⟩, ⟨le_rfl, hR0⟩⟩
  rw [Metric.continuousWithinAt_iff] at hjoint_at
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := hjoint_at (ε / 4) (by positivity)
  refine ⟨min (min (min δ₁ δ₂) δ₃) 1,
    lt_min (lt_min (lt_min hδ₁_pos hδ₂_pos) hδ₃_pos) zero_lt_one, fun r hr hdist => ?_⟩
  have hr0 : 0 ≤ r := hr.1
  have hne : r ≠ t := hr.2
  have hr_le_R : r ≤ R := by
    have : |r - t| < 1 := lt_of_lt_of_le hdist (min_le_right _ _)
    linarith [(abs_lt.mp this).2]
  have hdist1 : |r - t| < δ₁ := lt_of_lt_of_le hdist
    (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hdist2 : |r - t| < δ₂ := lt_of_lt_of_le hdist
    (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hdist3 : |r - t| < δ₃ :=
    lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_right _ _))
  set m := min r t
  set M' := max r t
  have hm0 : 0 ≤ m := le_min hr0 ht
  have hm_lt : m < M' := by
    rcases lt_or_gt_of_ne hne with h | h
    · simpa [m, M', min_eq_left h.le, max_eq_right h.le] using h
    · simpa [m, M', min_eq_right h.le, max_eq_left h.le] using h
  have hM'_le : M' ≤ R := max_le hr_le_R (by linarith)
  have hMm_eq : M' - m = |r - t| := by
    rcases lt_or_gt_of_ne hne with h | h
    · simp only [m, M', min_eq_left h.le, max_eq_right h.le, abs_of_neg (sub_neg.mpr h), neg_sub]
    · simp only [m, M', min_eq_right h.le, max_eq_left h.le, abs_of_pos (sub_pos.mpr h)]
  have hMm_pos : 0 < M' - m := sub_pos.mpr hm_lt
  have hslope_eq : slope (semigroupConv T f) t r =
      (M' - m)⁻¹ • (semigroupConv T f M' - semigroupConv T f m) := by
    rw [slope_def_module]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [show m = r from min_eq_left h.le, show M' = t from max_eq_right h.le,
        ← neg_sub t r, inv_neg, ← neg_sub (semigroupConv T f t) (semigroupConv T f r),
        neg_smul, smul_neg, neg_neg]
    · rw [show m = t from min_eq_right h.le, show M' = r from max_eq_left h.le]
  have hint_M'_0m : IntervalIntegrable (fun s => T.realOperator s (f (M' - s))) volume 0 m :=
    (T.continuousOn_realOperator_apply continuousOn_id
      (hf_cont.comp (continuousOn_const.sub continuousOn_id)
        fun _ hs => show 0 ≤ _ by dsimp; linarith [hs.2, hm_lt])).intervalIntegrable_of_Icc hm0
  have hint_M'_mM : IntervalIntegrable (fun s => T.realOperator s (f (M' - s))) volume m M' :=
    (T.continuousOn_realOperator_apply continuousOn_id
      (hf_cont.comp (continuousOn_const.sub continuousOn_id)
        fun _ hs => show 0 ≤ _ by dsimp; linarith [hs.2])).intervalIntegrable_of_Icc hm_lt.le
  have hint_m_0m : IntervalIntegrable (fun s => T.realOperator s (f (m - s))) volume 0 m :=
    (T.continuousOn_realOperator_apply continuousOn_id
      (hf_cont.comp (continuousOn_const.sub continuousOn_id)
        fun _ hs => show 0 ≤ _ by dsimp; linarith [hs.2])).intervalIntegrable_of_Icc hm0
  have hint_f'_0m : IntervalIntegrable (fun s => T.realOperator s (f' (t - s))) volume 0 m :=
    (T.continuousOn_realOperator_apply continuousOn_id
      (hf'.comp (continuousOn_const.sub continuousOn_id)
        fun _ hs => show 0 ≤ _ by
          dsimp; linarith [hs.2, min_le_right r t])).intervalIntegrable_of_Icc hm0
  have hint_f'_mt : IntervalIntegrable (fun s => T.realOperator s (f' (t - s))) volume m t :=
    (T.continuousOn_realOperator_apply continuousOn_id
      (hf'.comp (continuousOn_const.sub continuousOn_id)
        fun _ hs => show 0 ≤ _ by dsimp; linarith [hs.2])).intervalIntegrable_of_Icc
          (min_le_right r t)
  have hdecomp : slope (semigroupConv T f) t r -
      (T.realOperator t (f 0) + ∫ s in (0 : ℝ)..t, T.realOperator s (f' (t - s))) =
      (∫ s in (0 : ℝ)..m,
        T.realOperator s ((M' - m)⁻¹ • (f (M' - s) - f (m - s)) - f' (t - s))) -
      (∫ s in m..t, T.realOperator s (f' (t - s))) +
      (M' - m)⁻¹ • ∫ s in m..M', (T.realOperator s (f (M' - s)) - T.realOperator t (f 0)) := by
    have h1 : ∫ s in (0 : ℝ)..m,
          T.realOperator s ((M' - m)⁻¹ • (f (M' - s) - f (m - s)) - f' (t - s)) =
        (M' - m)⁻¹ • ((∫ s in (0 : ℝ)..m, T.realOperator s (f (M' - s))) -
          (∫ s in (0 : ℝ)..m, T.realOperator s (f (m - s)))) -
          ∫ s in (0 : ℝ)..m, T.realOperator s (f' (t - s)) := by
      have hcongr : ∀ s, T.realOperator s ((M' - m)⁻¹ • (f (M' - s) - f (m - s)) - f' (t - s)) =
          (M' - m)⁻¹ • (T.realOperator s (f (M' - s)) - T.realOperator s (f (m - s))) -
            T.realOperator s (f' (t - s)) := fun s => by rw [map_sub, map_smul, map_sub]
      simp_rw [hcongr]
      have hsmul_int : IntervalIntegrable
          (fun s => (M' - m)⁻¹ • (T.realOperator s (f (M' - s)) - T.realOperator s (f (m - s))))
          volume 0 m := (hint_M'_0m.sub hint_m_0m).smul _
      rw [intervalIntegral.integral_sub hsmul_int hint_f'_0m,
        intervalIntegral.integral_smul, intervalIntegral.integral_sub hint_M'_0m hint_m_0m]
    have h3 : (M' - m)⁻¹ • ∫ s in m..M',
          (T.realOperator s (f (M' - s)) - T.realOperator t (f 0)) =
        (M' - m)⁻¹ • (∫ s in m..M', T.realOperator s (f (M' - s))) - T.realOperator t (f 0) := by
      rw [intervalIntegral.integral_sub hint_M'_mM intervalIntegrable_const,
        intervalIntegral.integral_const, smul_sub, smul_smul, inv_mul_cancel₀ hMm_pos.ne', one_smul]
    rw [hslope_eq, semigroupConv_eq_reverse T f M', semigroupConv_eq_reverse T f m,
      ← intervalIntegral.integral_add_adjacent_intervals hint_M'_0m hint_M'_mM,
      ← intervalIntegral.integral_add_adjacent_intervals hint_f'_0m hint_f'_mt,
      h1, h3, smul_sub, smul_add, smul_sub]
    abel
  rw [dist_eq_norm, hdecomp]
  have hP1 : ‖∫ s in (0 : ℝ)..m,
      T.realOperator s ((M' - m)⁻¹ • (f (M' - s) - f (m - s)) - f' (t - s))‖ ≤ ε / 4 := by
    have hbd : ∀ s ∈ Set.uIoc (0 : ℝ) m,
        ‖T.realOperator s ((M' - m)⁻¹ • (f (M' - s) - f (m - s)) - f' (t - s))‖ ≤ M_T * η := by
      intro s hs
      rw [Set.uIoc_of_le hm0] at hs
      have hslope_bd : ‖(M' - m)⁻¹ • (f (M' - s) - f (m - s)) - f' (t - s)‖ ≤ η := by
        rw [show M' - m = (M' - s) - (m - s) by ring]
        refine norm_slope_sub_deriv_le hf hf' (by linarith [hs.2]) (by linarith [hm_lt])
          fun u hu => ?_
        have hdu : dist u (t - s) < δ₁ := by
          rw [Real.dist_eq, abs_lt]
          have h1 : m ≤ t := min_le_right r t
          have h2 : t ≤ M' := le_max_right r t
          constructor <;> linarith [hu.1, hu.2, hMm_eq, hdist1]
        rw [← dist_eq_norm]
        exact (hδ₁ u ⟨by linarith [hu.1, hs.2], by linarith [hu.2, hs.1, hM'_le]⟩
          (t - s) ⟨by linarith [hs.2, min_le_right r t], by linarith [hs.1]⟩ hdu).le
      calc ‖T.realOperator s ((M' - m)⁻¹ • (f (M' - s) - f (m - s)) - f' (t - s))‖
          ≤ ‖T.realOperator s‖ * ‖(M' - m)⁻¹ • (f (M' - s) - f (m - s)) - f' (t - s)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M_T * η := mul_le_mul (hM_T s (by linarith [hs.2, hm_lt, hM'_le]))
            hslope_bd (norm_nonneg _) hM_T_pos.le
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [sub_zero, abs_of_nonneg hm0] at h1
    calc ‖∫ s in (0 : ℝ)..m,
            T.realOperator s ((M' - m)⁻¹ • (f (M' - s) - f (m - s)) - f' (t - s))‖
        ≤ (M_T * η) * m := h1
      _ ≤ (M_T * η) * L := mul_le_mul_of_nonneg_left
            (le_trans (le_trans hm_lt.le hM'_le) (le_max_left R 1)) (by positivity)
      _ = ε / 4 := by simp only [η]; field_simp [hM_T_pos.ne', hL_pos.ne']
  have hP2 : ‖∫ s in m..t, T.realOperator s (f' (t - s))‖ < ε / 4 := by
    have hbd : ∀ s ∈ Set.uIoc m t, ‖T.realOperator s (f' (t - s))‖ ≤ M_T * K' := by
      intro s hs
      rw [Set.uIoc_of_le (min_le_right r t)] at hs
      calc ‖T.realOperator s (f' (t - s))‖
          ≤ ‖T.realOperator s‖ * ‖f' (t - s)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M_T * K' := mul_le_mul (hM_T s (by linarith [hs.2]))
            ((hK (t - s) ⟨by linarith [hs.2], by linarith [hs.1, hm0]⟩).trans (le_max_left _ _))
            (norm_nonneg _) hM_T_pos.le
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [abs_of_nonneg (sub_nonneg.mpr (min_le_right r t))] at h1
    have htm_le : t - m ≤ |r - t| := by rw [← hMm_eq]; linarith [le_max_right r t]
    calc ‖∫ s in m..t, T.realOperator s (f' (t - s))‖ ≤ (M_T * K') * (t - m) := h1
      _ ≤ (M_T * K' + 1) * |r - t| :=
          mul_le_mul (by linarith) htm_le (sub_nonneg.mpr (min_le_right r t)) (by positivity)
      _ < (M_T * K' + 1) * δ₂ := mul_lt_mul_of_pos_left hdist2 (by positivity)
      _ = ε / 4 := by
          simp only [δ₂]
          have hpos : (M_T * K' + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hpos]
  have hP3 : ‖(M' - m)⁻¹ •
      ∫ s in m..M', (T.realOperator s (f (M' - s)) - T.realOperator t (f 0))‖ ≤ ε / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hMm_pos)]
    have hbd : ∀ s ∈ Set.uIoc m M',
        ‖T.realOperator s (f (M' - s)) - T.realOperator t (f 0)‖ ≤ ε / 4 := by
      intro s hs
      rw [Set.uIoc_of_le hm_lt.le] at hs
      have hdp : dist (s, M' - s) (t, 0) < δ₃ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
        have h1 : m ≤ t := min_le_right r t
        have h2 : t ≤ M' := le_max_right r t
        refine ⟨?_, ?_⟩
        · rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, hMm_eq, hdist3]
        · rw [abs_of_nonneg (by linarith [hs.2])]; linarith [hs.1, hMm_eq, hdist3]
      rw [← dist_eq_norm]
      exact (hδ₃ ⟨⟨by linarith [hs.1, hm0], by linarith [hs.2, hM'_le]⟩,
        ⟨by linarith [hs.2], by linarith [hs.1, hm0, hM'_le]⟩⟩ hdp).le
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [abs_of_pos hMm_pos] at h1
    calc (M' - m)⁻¹ * ‖∫ s in m..M', (T.realOperator s (f (M' - s)) - T.realOperator t (f 0))‖
        ≤ (M' - m)⁻¹ * ((ε / 4) * (M' - m)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hMm_pos.le)
      _ = ε / 4 := by field_simp [hMm_pos.ne']
  have htri := (norm_add_le
    ((∫ s in (0 : ℝ)..m, T.realOperator s ((M' - m)⁻¹ • (f (M' - s) - f (m - s)) - f' (t - s))) -
      ∫ s in m..t, T.realOperator s (f' (t - s)))
    ((M' - m)⁻¹ • ∫ s in m..M', (T.realOperator s (f (M' - s)) - T.realOperator t (f 0)))).trans
    (add_le_add (norm_sub_le _ _) le_rfl)
  linarith

/-- Helper: right-tail average `(1 / h) • ∫_t^{t+h} T(t + h - s) f(s) ds → f t` as `h → 0⁺`. -/
private theorem tendsto_average_tail_semigroupConv
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) {f : ℝ → X}
    (hf : ContinuousOn f (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun h : ℝ => (1 / h) • ∫ s in t..(t + h), T.realOperator (t + h - s) (f s))
      (𝓝[>] 0) (𝓝 (f t)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hjoint := (T.continuousOn_realOperator_apply continuousOn_fst
    (hf.comp continuousOn_snd fun _ (hp : _ ∈ Set.univ ×ˢ Set.Ici 0) => hp.2)) (0, t) ⟨trivial, ht⟩
  rw [Metric.continuousWithinAt_iff] at hjoint
  obtain ⟨δ, hδ_pos, hδ⟩ := hjoint (ε / 2) (by positivity)
  refine ⟨δ, hδ_pos, fun h hh hdist => ?_⟩
  have hh_pos : 0 < h := hh
  have hh_lt : h < δ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hh_pos] at hdist
  have hint : IntervalIntegrable (fun s => T.realOperator (t + h - s) (f s)) volume t (t + h) :=
    (T.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
      (hf.mono fun _ (hs : _ ∈ Set.Icc t (t + h)) => le_trans ht hs.1)).intervalIntegrable_of_Icc
        (by linarith)
  have hdiff : (1 / h) • (∫ s in t..(t + h), T.realOperator (t + h - s) (f s)) - f t =
      (1 / h) • ∫ s in t..(t + h), (T.realOperator (t + h - s) (f s) - f t) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, add_sub_cancel_left]
    simp only [smul_sub, smul_smul, one_div, inv_mul_cancel₀ hh_pos.ne', one_smul]
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, one_div,
    abs_of_pos (inv_pos.mpr hh_pos)]
  have hbd : ∀ s ∈ Set.uIoc t (t + h), ‖T.realOperator (t + h - s) (f s) - f t‖ ≤ ε / 2 := by
    intro s hs
    rw [Set.uIoc_of_le (by linarith)] at hs
    have hdp : dist (t + h - s, s) (0, t) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, max_lt_iff,
        abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg (by linarith [hs.1])]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simpa [T.realOperator_zero_apply, dist_eq_norm] using
      (hδ ⟨trivial, le_trans ht hs.1.le⟩ hdp).le
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [add_sub_cancel_left, abs_of_pos hh_pos] at h1
  calc h⁻¹ * ‖∫ s in t..(t + h), (T.realOperator (t + h - s) (f s) - f t)‖
      ≤ h⁻¹ * ((ε / 2) * h) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hh_pos.le)
    _ = ε / 2 := by field_simp [hh_pos.ne']
    _ < ε := by linarith

/-- For `C¹` forcing `f` on `[0, ∞)`, the semigroup convolution $g(t) = \int_0^t \mathcal{T}(t -
s) f(s)\,\mathrm{d}s$ is continuously differentiable on `[0, ∞)`, maps `[0, ∞)` into `T.domain`,
and satisfies both Leibniz representations of its derivative. -/
theorem lemma14_semigroupConv_deriv_leibniz
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) {f f' : ℝ → X}
    (hf : ∀ t ≥ 0, HasDerivWithinAt f (f' t) (Set.Ici 0) t)
    (hf' : ContinuousOn f' (Set.Ici 0)) :
    (∀ t ≥ 0, HasDerivWithinAt (semigroupConv T f)
      (T.realOperator t (f 0) + ∫ s in (0 : ℝ)..t, T.realOperator (t - s) (f' s))
      (Set.Ici 0) t) ∧
    (∀ t ≥ 0, semigroupConv T f t ∈ T.domain) ∧
    (∀ t ≥ 0, ∀ (hmem : semigroupConv T f t ∈ T.domain),
      T.realOperator t (f 0) + ∫ s in (0 : ℝ)..t, T.realOperator (t - s) (f' s) =
        f t + T.generator ⟨semigroupConv T f t, by rw [T.generator_domain]; exact hmem⟩) ∧
    ContinuousOn (fun t => derivWithin (semigroupConv T f) (Set.Ici 0) t) (Set.Ici 0) := by
  have hf_cont : ContinuousOn f (Set.Ici 0) := fun u hu => (hf u hu).continuousWithinAt
  have hderiv : ∀ t ≥ 0, HasDerivWithinAt (semigroupConv T f)
      (T.realOperator t (f 0) + ∫ s in (0 : ℝ)..t, T.realOperator (t - s) (f' s))
      (Set.Ici 0) t := fun t ht => hasDerivWithinAt_semigroupConv T hf hf' ht
  have htendsto_gen : ∀ t ≥ 0,
      Tendsto (fun h : ℝ => (1 / h) • (T.realOperator h (semigroupConv T f t) -
          semigroupConv T f t))
        (𝓝[>] 0)
        (𝓝 ((T.realOperator t (f 0) + ∫ s in (0 : ℝ)..t, T.realOperator (t - s) (f' s)) -
          f t)) := by
    intro t ht
    set D := T.realOperator t (f 0) + ∫ s in (0 : ℝ)..t, T.realOperator (t - s) (f' s)
    have hslope_right : Tendsto (fun h : ℝ => (1 / h) •
        (semigroupConv T f (t + h) - semigroupConv T f t)) (𝓝[>] 0) (𝓝 D) := by
      have hd_ioi := (hderiv t ht).mono (fun _ (hu : _ ∈ Set.Ioi t) => le_trans ht hu.le)
      rw [hasDerivWithinAt_iff_tendsto_slope] at hd_ioi
      have hmap : Tendsto (fun h : ℝ => t + h) (𝓝[>] 0) (𝓝[>] t) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : ContinuousAt (fun h : ℝ => t + h) 0 :=
            (continuous_const.add continuous_id).continuousAt
          simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        · filter_upwards [self_mem_nhdsWithin] with h hh using lt_add_of_pos_right t hh
      refine (hd_ioi.comp
        (hmap.mono_right (nhdsWithin_mono t fun _ hu => ⟨hu, ne_of_gt hu⟩))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h _
      simp [Function.comp_apply, slope_def_module, one_div]
    refine (hslope_right.sub (tendsto_average_tail_semigroupConv T hf_cont ht)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh_pos : 0 < h := hh
    have hsub0t : Set.Icc (0 : ℝ) t ⊆ Set.Ici 0 := fun _ hs => hs.1
    have hsubtth : Set.Icc t (t + h) ⊆ Set.Ici 0 := fun _ hs => le_trans ht hs.1
    have hint_0t : IntervalIntegrable (fun s => T.realOperator (t - s) (f s)) volume 0 t :=
      (T.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
        (hf_cont.mono hsub0t)).intervalIntegrable_of_Icc ht
    have hint_0t_h : IntervalIntegrable (fun s => T.realOperator (t + h - s) (f s))
        volume 0 t :=
      (T.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
        (hf_cont.mono hsub0t)).intervalIntegrable_of_Icc ht
    have hint_t_th : IntervalIntegrable (fun s => T.realOperator (t + h - s) (f s))
        volume t (t + h) :=
      (T.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
        (hf_cont.mono hsubtth)).intervalIntegrable_of_Icc (by linarith)
    have hTh : T.realOperator h (semigroupConv T f t) =
        semigroupConv T f (t + h) - ∫ s in t..(t + h), T.realOperator (t + h - s) (f s) := by
      rw [semigroupConv_def, semigroupConv_def,
        ← ContinuousLinearMap.intervalIntegral_comp_comm (T.realOperator h) hint_0t]
      have hcongr : ∫ s in (0 : ℝ)..t, T.realOperator h (T.realOperator (t - s) (f s)) =
          ∫ s in (0 : ℝ)..t, T.realOperator (t + h - s) (f s) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le ht] at hs
        rw [← T.realOperator_add_apply h (t - s) hh_pos.le (sub_nonneg.mpr hs.2)]
        congr 2; ring
      rw [hcongr, ← intervalIntegral.integral_add_adjacent_intervals hint_0t_h hint_t_th]; abel
    rw [hTh, sub_right_comm]
    simp only [smul_sub]
  refine ⟨hderiv, fun t ht => (T.mem_domain_iff_tendsto _).mpr ⟨_, htendsto_gen t ht⟩,
    fun t ht hdom => by rw [T.generator_eq_of_tendsto hdom (htendsto_gen t ht)]; abel, ?_⟩
  refine ((T.realOperator_continuousOn_Ici (f 0)).add (continuousOn_semigroupConv T hf')).congr
    fun t ht => ?_
  simp only [(hderiv t ht).derivWithin (uniqueDiffOn_Ici 0 t ht), Pi.add_apply, semigroupConv_def]

/-- Compact-interval Leibniz differentiation of `semigroupConv` on `[0, b]` (`0 < b`): proved by
extending `f` beyond `b` via its tangent line at `b` and applying
`lemma14_semigroupConv_deriv_leibniz`. -/
theorem lemma14_semigroupConv_deriv_Icc
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) {b : ℝ} (hb : 0 < b)
    {f f' : ℝ → X}
    (hf : ∀ t ∈ Set.Icc 0 b, HasDerivWithinAt f (f' t) (Set.Icc 0 b) t)
    (hf' : ContinuousOn f' (Set.Icc 0 b)) :
    (∀ t ∈ Set.Icc 0 b, semigroupConv T f t ∈ T.domain) ∧
    (∀ t ∈ Set.Icc 0 b, ∀ (hmem : semigroupConv T f t ∈ T.domain),
      HasDerivWithinAt (semigroupConv T f)
        (f t + T.generator ⟨semigroupConv T f t, by rw [T.generator_domain]; exact hmem⟩)
        (Set.Icc 0 b) t) ∧
    (∀ t ∈ Set.Icc 0 b, ∀ (hmem : semigroupConv T f t ∈ T.domain),
      f t + T.generator ⟨semigroupConv T f t, by rw [T.generator_domain]; exact hmem⟩ =
        T.realOperator t (f 0) + ∫ s in (0 : ℝ)..t, T.realOperator (t - s) (f' s)) := by
  let fExt : ℝ → X := fun s => if s ≤ b then f s else f b + (s - b) • f' b
  let fExt' : ℝ → X := fun s => if s ≤ b then f' s else f' b
  have hunion : Set.Icc (0 : ℝ) b ∪ Set.Ici b = Set.Ici 0 := by
    ext s; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
    exact ⟨fun h => h.elim And.left (fun h1 => le_trans hb.le h1),
      fun h0 => (le_total s b).elim (fun h1 => Or.inl ⟨h0, h1⟩) Or.inr⟩
  have hlin_deriv : ∀ u : ℝ, HasDerivAt (fun s : ℝ => f b + (s - b) • f' b) (f' b) u := fun u => by
    simpa only [one_smul] using (((hasDerivAt_id' u).sub_const b).smul_const (f' b)).const_add (f b)
  have hfExt_deriv : ∀ t ≥ 0, HasDerivWithinAt fExt (fExt' t) (Set.Ici 0) t := by
    intro t ht
    rcases lt_trichotomy t b with hlt | hEq | hgt
    · rw [show fExt' t = f' t by simp [fExt', hlt.le]]
      refine (((hf t ⟨ht, hlt.le⟩).mono Set.Ico_subset_Icc_self).congr
        (fun s hs => by simp [fExt, hs.2.le]) (by simp [fExt, hlt.le])).mono_of_mem_nhdsWithin ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt), self_mem_nhdsWithin] with s hs1 hs0
      exact ⟨hs0, hs1⟩
    · subst hEq
      rw [show fExt' t = f' t by simp [fExt'], ← hunion]
      have hleft : HasDerivWithinAt fExt (f' t) (Set.Icc 0 t) t :=
        (hf t ⟨hb.le, le_rfl⟩).congr
          (fun s hs => by simp only [fExt, hs.2, ↓reduceIte])
          (by simp only [fExt, le_rfl, ↓reduceIte])
      refine hleft.union ((hlin_deriv t).hasDerivWithinAt.congr (fun s hs => ?_) (by simp [fExt]))
      rcases eq_or_lt_of_le hs with rfl | hlt
      · simp [fExt]
      · simp [fExt, not_le.mpr hlt]
    · rw [show fExt' t = f' b by simp [fExt', not_le.mpr hgt]]
      exact ((hlin_deriv t).hasDerivWithinAt.congr (fun s hs => by simp [fExt, not_le.mpr hs])
        (by simp [fExt, not_le.mpr hgt])).mono_of_mem_nhdsWithin
          (nhdsWithin_le_nhds (Ioi_mem_nhds hgt))
  have hfExt'_cont : ContinuousOn fExt' (Set.Ici 0) := by
    rw [← hunion]
    refine (hf'.congr fun s hs => by simp [fExt', hs.2]).union_of_isClosed
      ((continuousOn_const (c := f' b)).congr fun s hs => ?_) isClosed_Icc isClosed_Ici
    rcases eq_or_lt_of_le hs with rfl | hlt
    · simp [fExt']
    · simp [fExt', not_le.mpr hlt]
  obtain ⟨hderivExt, hmemExt, heqExt, _⟩ :=
    lemma14_semigroupConv_deriv_leibniz T hfExt_deriv hfExt'_cont
  have hconv_eq : ∀ t ∈ Set.Icc 0 b, semigroupConv T fExt t = semigroupConv T f t := fun t ht => by
    rw [semigroupConv_def, semigroupConv_def]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht.1] at hs; simp [fExt, le_trans hs.2 ht.2]
  have hconv'_eq : ∀ t ∈ Set.Icc 0 b,
      ∫ s in (0 : ℝ)..t, T.realOperator (t - s) (fExt' s) =
        ∫ s in (0 : ℝ)..t, T.realOperator (t - s) (f' s) := fun t ht => by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht.1] at hs; simp [fExt', le_trans hs.2 ht.2]
  have heq : ∀ t ∈ Set.Icc 0 b, ∀ (hdom : semigroupConv T f t ∈ T.domain),
      f t + T.generator ⟨semigroupConv T f t, by rw [T.generator_domain]; exact hdom⟩ =
        T.realOperator t (f 0) + ∫ s in (0 : ℝ)..t, T.realOperator (t - s) (f' s) := by
    intro t ht hdom
    have h0 := heqExt t ht.1 (hmemExt t ht.1)
    have hgen :
        T.generator ⟨semigroupConv T fExt t, by rw [T.generator_domain]; exact hmemExt t ht.1⟩ =
        T.generator ⟨semigroupConv T f t, by rw [T.generator_domain]; exact hdom⟩ := by
      congr 1; exact Subtype.ext (hconv_eq t ht)
    rw [show fExt 0 = f 0 by simp [fExt, hb.le], show fExt t = f t by simp [fExt, ht.2],
      hconv'_eq t ht, hgen] at h0
    exact h0.symm
  refine ⟨fun t ht => by rw [← hconv_eq t ht]; exact hmemExt t ht.1, fun t ht hdom => ?_, heq⟩
  rw [heq t ht hdom]
  have h0 := (hderivExt t ht.1).mono (fun _ (hs : _ ∈ Set.Icc 0 b) => hs.1)
  rw [show fExt 0 = f 0 by simp [fExt, hb.le], hconv'_eq t ht] at h0
  exact h0.congr (fun s hs => (hconv_eq s hs).symm) (hconv_eq t ht).symm

end SemigroupConvolution

/-! ## Section 3: Resolvent Power Laplace Identities (`\eqref{2}`, `\eqref{3}`) -/

section ResolventPowerLaplace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Complex resolvent power Laplace identity: for `Re(λ₀) > ω`, `R(λ₀; A₀)^{n+1} x = ∫₀^∞
exp(-λ₀ t) (t^n / n!) T(t) x dt`. -/
theorem resolvent_complexGenerator_pow_succ_apply
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (hT : T.IsComplexLinear)
    {ω M : ℝ} (hb : T.HasGrowthBound ω M) {lam₀ : ℂ} (hlam : ω < lam₀.re) (n : ℕ) (x : X) :
    (LinearPMap.resolvent (T.complexGenerator hT) lam₀ ^ (n + 1)) x =
      ∫ t in Set.Ioi (0 : ℝ),
        (Complex.exp (-(lam₀ * (t : ℂ))) * ((t : ℂ) ^ n / (n.factorial : ℂ))) •
          T.realOperator t x := by
  have hpow : (LinearPMap.resolvent (T.complexGenerator hT) lam₀ ^ (n + 1)).restrictScalars ℝ =
      (LinearPMap.resolvent (T.complexGenerator hT) lam₀).restrictScalars ℝ ^ (n + 1) :=
    ContinuousLinearMap.ext fun y => by
      simp only [ContinuousLinearMap.coe_restrictScalars', FunLike.coe_pow_eq_iterate]
  have hrestrict := congrArg (fun R : X →L[ℝ] X => R x)
    (hpow.trans (congrArg (· ^ (n + 1)) (T.restrictScalars_resolvent_complexGenerator hT hb hlam)))
  simp only [ContinuousLinearMap.coe_restrictScalars'] at hrestrict
  rw [hrestrict,
    (T.phaseShift hT lam₀.im).resolvent_pow_succ_apply (hb.phaseShift hT lam₀.im) n hlam x,
    ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [T.phaseShift_realOperator_apply_of_nonneg hT lam₀.im t (le_of_lt ht),
    smul_smul, ← algebraMap_smul ℂ ((1 / (n.factorial : ℝ)) * (t ^ n * Real.exp (-(lam₀.re * t)))),
    Complex.coe_algebraMap, smul_smul]
  congr 1
  push_cast
  have hexp : Complex.exp (-(lam₀ * (t : ℂ))) =
      Complex.exp (-((lam₀.re : ℂ) * (t : ℂ))) *
        Complex.exp (-((lam₀.im : ℂ) * (t : ℂ)) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    conv_lhs => rw [← Complex.re_add_im lam₀]
    ring
  rw [hexp]; ring

/-- Shifted complex resolvent power Laplace identity: for `0 < τ` and `Re(λ₀) > ω`, `exp(-n λ₀
τ) R(λ₀; A₀)^{n+1} x = ∫₀^∞ exp(-λ₀ t) ((t - nτ)^n / n!) 1_{t ≥ nτ} T(t - nτ) x dt`. -/
theorem resolvent_complexGenerator_pow_succ_shift_apply
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (hT : T.IsComplexLinear)
    {ω M τ : ℝ} (hτ : 0 < τ) (hb : T.HasGrowthBound ω M) {lam₀ : ℂ} (hlam : ω < lam₀.re)
    (n : ℕ) (x : X) :
    Complex.exp (-((n : ℂ) * lam₀ * (τ : ℂ))) •
        (LinearPMap.resolvent (T.complexGenerator hT) lam₀ ^ (n + 1)) x =
      ∫ t in Set.Ioi (0 : ℝ),
        (Complex.exp (-(lam₀ * (t : ℂ))) *
          ((((t - (n : ℝ) * τ) ^ n / (n.factorial : ℝ)) * delayIndicator τ n t : ℝ) : ℂ)) •
          T.realOperator (t - (n : ℝ) * τ) x := by
  set c : ℝ := (n : ℝ) * τ
  have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg n) hτ.le
  rw [resolvent_complexGenerator_pow_succ_apply T hT hb hlam n x, ← integral_smul]
  set G : ℝ → X := fun t =>
    (Complex.exp (-(lam₀ * (t : ℂ))) *
      ((((t - c) ^ n / (n.factorial : ℝ)) * delayIndicator τ n t : ℝ) : ℂ)) •
      T.realOperator (t - c) x
  have h1 : ∫ u in Set.Ioi (0 : ℝ),
        Complex.exp (-((n : ℂ) * lam₀ * (τ : ℂ))) •
          ((Complex.exp (-(lam₀ * (u : ℂ))) * ((u : ℂ) ^ n / (n.factorial : ℂ))) •
            T.realOperator u x) =
      ∫ u in Set.Ioi (0 : ℝ), G (u + c) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hle : (n : ℝ) * τ ≤ u + c := by linarith [hu.out]
    simp only [G, add_sub_cancel_right, delayIndicator_of_le hle, mul_one, smul_smul]
    congr 1
    push_cast [c]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; ring
  rw [h1, ← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_indicator measurableSet_Ioi]
  have hshift : ∫ u : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun u => G (u + c)) u =
      ∫ t : ℝ, (Set.Ioi c).indicator G t := by
    rw [← MeasureTheory.integral_add_right_eq_self ((Set.Ioi c).indicator G) c]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    by_cases hu : 0 < u
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hu),
        Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith : c < u + c))]
    · rw [Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) from hu),
        Set.indicator_of_notMem (show u + c ∉ Set.Ioi c by simpa [Set.mem_Ioi] using hu)]
  rw [hshift]
  refine MeasureTheory.integral_congr_ae ?_
  have hne : ∀ᵐ t ∂volume, t ≠ c := by rw [ae_iff]; simp
  filter_upwards [hne] with t htc
  by_cases h1 : c < t
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr h1),
      Set.indicator_of_mem (Set.mem_Ioi.mpr (lt_of_le_of_lt hc h1))]
  · have hlt : t < (n : ℝ) * τ := lt_of_le_of_ne (not_lt.mp h1) htc
    rw [Set.indicator_of_notMem (show t ∉ Set.Ioi c from h1)]
    by_cases h0 : 0 < t
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr h0)]
      simp [delayIndicator_of_lt hlt]
    · rw [Set.indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from h0)]

end ResolventPowerLaplace

end Papers.arxiv_2110_12515

end
