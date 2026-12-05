/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaime Angulo Pava, Ramón G. Plaza,
   "Instability theory of kink and anti-kink profiles for the sine-Gordon equation on Josephson
   tricrystal boundaries", arXiv:2104.09911, https://arxiv.org/abs/2104.09911. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09911.Defs

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness

/-!
# Linear Instability Criterion (Theorem `\ref{crit}`) and Nonlinearity Estimates

Formalization of Section 2 (`\label{seccriterium}`) and core sine-Gordon nonlinearity bounds from
Angulo Pava & Plaza (`arXiv:2104.09911`):

1. **Spectral extraction on real Hilbert spaces**: `exists_eigenvector_of_morseIndex_one`
   extracts from a self-adjoint operator `L` of Morse index `1` with `σ(L) ⊆ {λ₀} ∪ [r₀, ∞)`
   (`λ₀ < 0 < r₀`) a unit real eigenvector `L ψ₀ = λ₀ ψ₀` together with the coercive lower bound
   `r₀ ‖x‖² ≤ ⟪x, L x⟫` on `ψ₀^⊥ ∩ D(L)`.
2. **Linear instability criterion (`Theorem \ref{crit}`) and eigenvalue symmetry remark**:
   `hamiltonianGenerator_eigenpair_neg`, `complex_mem_spectrum_of_eigenvector`,
   `exists_hamiltonianEigenpair_of_embedding` (reusable on closed subspaces such as `R`), and
   `linear_instability_criterion` proving `J E Ψ_± = (±μ) Ψ_±` with `μ = √(-λ₀) > 0`, semigroup
   orbits `S(t) Ψ_± = e^{±μ t} Ψ_±`, and `IsSpectrallyUnstable (hamiltonianGenerator L)`.
3. **Sine-Gordon nonlinearity Lipschitz and quadratic Taylor estimates**:
   `perturbedSineGordonNonlinearity_lipschitz`, `sineGordonNonlinearity_lipschitz`, and
   `perturbedSineGordonNonlinearity_taylor_sq` (`‖F₁(z) - Z(z)‖ ≤ (1/2) ‖z‖²`).
-/

public section

noncomputable section

open Complex ContinuousLinearMap MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap Topology

namespace Papers.arxiv_2104_09911

open TauCeti (Complexification W1p)
open TauCeti.Semigroups (IsClassicalSolution StronglyContinuousSemigroup)
open TauCeti.W1p (abs_halfLineEval_le_norm halfLineEval halfLineOpens value_ae_eq_halfLineEval)

/-! ### 1. Real Eigenvector & Spectral Gap from Morse Index One -/

private lemma diag_proj_set {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P : TauCeti.ProjValMeasure ℝ H) {B : Set ℝ} (hB : MeasurableSet B)
    (x : H) : P.diag (P.proj B hB x) = (P.diag x).restrict B := by
  refine Measure.ext fun S hS ↦ ?_
  have hC : (((P.diag (P.proj B hB x)) S).toReal : ℂ) =
      ((((P.diag x).restrict B) S).toReal : ℂ) := by
    rw [← P.inner_proj S hS (P.proj B hB x), Measure.restrict_apply hS,
      ← P.inner_proj (S ∩ B) (hS.inter hB) x, ← P.proj_inter S B hS hB, mul_apply_eq_comp]
    calc ⟪P.proj B hB x, P.proj S hS (P.proj B hB x)⟫_ℂ
        = ⟪x, P.proj B hB (P.proj S hS (P.proj B hB x))⟫_ℂ :=
          (P.isSelfAdjoint_proj B hB).isSymmetric _ _
      _ = ⟪x, ((P.proj B hB * P.proj S hS) * P.proj B hB) x⟫_ℂ := by
          simp only [mul_apply_eq_comp]
      _ = ⟪x, (P.proj S hS * P.proj B hB) x⟫_ℂ := by
          rw [P.proj_mul_comm B S hB hS, mul_assoc, P.proj_idem]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (by exact_mod_cast hC)

private lemma proj_singleton_mem_domain_and_eig {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (r : ℝ) (ξ : H) :
    ∃ hdom : (B.realSpectralPVM hB).proj {r} (MeasurableSet.singleton r) ξ ∈ B.domain,
      B ⟨(B.realSpectralPVM hB).proj {r} (MeasurableSet.singleton r) ξ, hdom⟩ =
        (r : ℂ) • (B.realSpectralPVM hB).proj {r} (MeasurableSet.singleton r) ξ := by
  set P := B.realSpectralPVM hB
  set u := P.proj {r} (MeasurableSet.singleton r) ξ
  have hu_diag : P.diag u = (P.diag ξ).restrict {r} :=
    diag_proj_set P (MeasurableSet.singleton r) ξ
  have hsupp : (P.diag u) ({r}ᶜ) = 0 := by
    rw [hu_diag, Measure.restrict_apply (MeasurableSet.singleton r).compl]; simp
  have hu_dom : u ∈ B.domain := by
    rw [LinearPMap.mem_domain_iff_integrable_sq_realSpectralPVM hB, hu_diag]
    exact IntegrableOn.integrable (IntegrableOn.of_bound (measure_lt_top _ _) (by fun_prop)
      (r ^ 2) ((ae_restrict_mem (MeasurableSet.singleton r)).mono fun t ht ↦ by
        rw [mem_singleton_iff.mp ht, Real.norm_of_nonneg (sq_nonneg _)]))
  refine ⟨hu_dom, ?_⟩
  have hsub : ‖B ⟨u, hu_dom⟩ - (r : ℂ) • u‖ ^ 2 = 0 := by
    have hBsq := LinearPMap.norm_sq_apply_eq_integral_realSpectralPVM hB ⟨u, hu_dom⟩
    have hBint := LinearPMap.inner_self_apply_eq_integral_realSpectralPVM hB ⟨u, hu_dom⟩
    have hint_const : ∀ (f : ℝ → ℝ), Continuous f →
        ∫ t : ℝ, f t ∂(P.diag u) = f r * ‖u‖ ^ 2 := fun f _ ↦ by
      have hae : f =ᵐ[P.diag u] fun _ ↦ f r := by
        rw [Filter.EventuallyEq, ae_iff]
        exact measure_mono_null (fun t (ht : ¬f t = f r) ↦
          show t ∈ ({r} : Set ℝ)ᶜ from fun hm ↦ ht (congrArg f (mem_singleton_iff.mp hm))) hsupp
      rw [integral_congr_ae hae, integral_const, smul_eq_mul, P.diag_real_univ, mul_comm]
    have hBsq_val : ‖B ⟨u, hu_dom⟩‖ ^ 2 = r ^ 2 * ‖u‖ ^ 2 := by
      rw [hBsq]; exact hint_const (fun t ↦ t ^ 2) (by fun_prop)
    have hBint_val : ⟪u, B ⟨u, hu_dom⟩⟫_ℂ = (r : ℂ) * (‖u‖ ^ 2 : ℂ) := by
      rw [hBint]
      have hae : (fun t : ℝ ↦ (t : ℂ)) =ᵐ[P.diag u] fun _ ↦ (r : ℂ) := by
        rw [Filter.EventuallyEq, ae_iff]
        exact measure_mono_null (fun t (ht : ¬(t : ℂ) = (r : ℂ)) ↦
          show t ∈ ({r} : Set ℝ)ᶜ from
            fun hm ↦ ht (congrArg Complex.ofReal (mem_singleton_iff.mp hm))) hsupp
      rw [integral_congr_ae hae, integral_const, Complex.real_smul, P.diag_real_univ,
        Complex.ofReal_pow, mul_comm]
    have hre_term : RCLike.re ⟪B ⟨u, hu_dom⟩, (r : ℂ) • u⟫_ℂ = r ^ 2 * ‖u‖ ^ 2 := by
      have hval : ⟪B ⟨u, hu_dom⟩, (r : ℂ) • u⟫_ℂ = ((r * (r * ‖u‖ ^ 2) : ℝ) : ℂ) := by
        rw [inner_smul_right, ← inner_conj_symm, hBint_val]
        simp only [map_mul, map_pow, Complex.conj_ofReal]
        push_cast; ring
      rw [hval]
      change ((r * (r * ‖u‖ ^ 2) : ℝ) : ℂ).re = r ^ 2 * ‖u‖ ^ 2
      rw [Complex.ofReal_re]; ring
    rw [@norm_sub_sq ℂ, hBsq_val, hre_term, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub))

private lemma proj_singleton_eq_self_of_eig {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    {r : ℝ} {ψ : H} (hψ_dom : ψ ∈ B.domain) (hψ_eig : B ⟨ψ, hψ_dom⟩ = (r : ℂ) • ψ) :
    (B.realSpectralPVM hB).proj {r} (MeasurableSet.singleton r) ψ = ψ := by
  set P := B.realSpectralPVM hB
  have hsq : ∫ t : ℝ, (t - r) ^ 2 ∂(P.diag ψ) = 0 := by
    have h2 := LinearPMap.norm_sq_apply_eq_integral_realSpectralPVM hB ⟨ψ, hψ_dom⟩
    have h1 := LinearPMap.inner_self_apply_eq_integral_realSpectralPVM hB ⟨ψ, hψ_dom⟩
    have hint2 : Integrable (fun t : ℝ ↦ t ^ 2) (P.diag ψ) :=
      (LinearPMap.mem_domain_iff_integrable_sq_realSpectralPVM hB ψ).mp hψ_dom
    have hint1 : Integrable (fun t : ℝ ↦ t) (P.diag ψ) := by
      refine (hint2.add (integrable_const (1 : ℝ))).mono' (by fun_prop)
        (Filter.Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs]
      change |t| ≤ t ^ 2 + 1
      nlinarith [sq_nonneg (|t| - 1), sq_abs t]
    have hint_re : ∫ t : ℝ, t ∂(P.diag ψ) = r * ‖ψ‖ ^ 2 := by
      have hre : (∫ t : ℝ, (t : ℂ) ∂(P.diag ψ)).re = ∫ t : ℝ, t ∂(P.diag ψ) := by
        simpa using (Complex.reCLM.integral_comp_comm hint1.ofReal).symm
      rw [← hre, ← h1, hψ_eig, inner_smul_right, inner_self_eq_norm_sq_to_K]
      change ((r : ℂ) * ((‖ψ‖ : ℝ) : ℂ) ^ 2).re = r * ‖ψ‖ ^ 2
      norm_cast
    have hint2_val : ∫ t : ℝ, t ^ 2 ∂(P.diag ψ) = r ^ 2 * ‖ψ‖ ^ 2 := by
      rw [← h2, hψ_eig, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have heq : (fun t : ℝ ↦ (t - r) ^ 2) = fun t ↦ (t ^ 2 - (2 * r) * t) + r ^ 2 := by
      ext t; ring
    have hint_sub : Integrable (fun t : ℝ ↦ t ^ 2 - (2 * r) * t) (P.diag ψ) :=
      hint2.sub (hint1.const_mul (2 * r))
    rw [heq, integral_add hint_sub (integrable_const (r ^ 2)),
      integral_sub hint2 (hint1.const_mul (2 * r)), integral_const_mul, integral_const,
      smul_eq_mul, P.diag_real_univ, hint2_val, hint_re]
    ring
  have hzero_ae : (fun t : ℝ ↦ (t - r) ^ 2) =ᵐ[P.diag ψ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun t ↦ sq_nonneg (t - r))
      (by
        have hint2 := (LinearPMap.mem_domain_iff_integrable_sq_realSpectralPVM hB ψ).mp hψ_dom
        have hint1 : Integrable (fun t : ℝ ↦ t) (P.diag ψ) := by
          refine (hint2.add (integrable_const (1 : ℝ))).mono' (by fun_prop)
            (Filter.Eventually.of_forall fun t ↦ ?_)
          rw [Real.norm_eq_abs]
          change |t| ≤ t ^ 2 + 1
          nlinarith [sq_nonneg (|t| - 1), sq_abs t]
        have heq : (fun t : ℝ ↦ (t - r) ^ 2) = fun t ↦ (t ^ 2 - (2 * r) * t) + r ^ 2 := by
          ext t; ring
        rw [heq]
        exact (hint2.sub (hint1.const_mul (2 * r))).add (integrable_const (r ^ 2)))).mp hsq
  have hcompl : (P.diag ψ) ({r}ᶜ) = 0 := by
    refine measure_mono_null (fun t (ht : t ∈ ({r}ᶜ : Set ℝ)) ↦ ?_) (ae_iff.mp hzero_ae)
    change ¬(t - r) ^ 2 = 0
    exact pow_ne_zero 2 (sub_ne_zero.mpr (by simpa using ht))
  have hPc : P.proj ({r}ᶜ) (MeasurableSet.singleton r).compl ψ = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, P.norm_sq_proj_apply, hcompl, ENNReal.toReal_zero]
  rw [P.proj_compl {r} (MeasurableSet.singleton r), sub_apply,
    ContinuousLinearMap.id_apply, sub_eq_zero] at hPc
  exact hPc.symm

/-- From a self-adjoint real operator `L` of Morse index `1` with `σ(L) ⊆ {λ₀} ∪ [r₀, ∞)`
(`λ₀ < 0 < r₀` and `λ₀ ∈ σ(L)`), extract a unit real eigenvector `ψ₀ ∈ D(L)` for `λ₀` and prove
the coercive lower bound `r₀ ‖x‖² ≤ ⟪x, L x⟫` on `ψ₀^⊥ ∩ D(L)`. -/
theorem exists_eigenvector_of_morseIndex_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L : H →ₗ.[ℝ] H}
    (hsa : IsSelfAdjoint L.complexifyL2) (hmorse : HasMorseIndex L.complexifyL2 hsa 1)
    {lam₀ r₀ : ℝ} (hlam : lam₀ < 0) (hr₀ : 0 < r₀)
    (hmem : (lam₀ : ℂ) ∈ L.complexifyL2.spectrum)
    (hsub : L.complexifyL2.spectrum ⊆ {(lam₀ : ℂ)} ∪ Complex.ofReal '' Ici r₀) :
    ∃ (ψ₀ : H) (hψ₀ : ψ₀ ∈ L.domain),
      ‖ψ₀‖ = 1 ∧ L ⟨ψ₀, hψ₀⟩ = lam₀ • ψ₀ ∧
        ∀ x : L.domain, ⟪(x : H), ψ₀⟫_ℝ = 0 → r₀ * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), L x⟫_ℝ := by
  set P := L.complexifyL2.realSpectralPVM hsa
  have hdisj_r₀ : Disjoint (Iio r₀ \ {lam₀}) (Complex.ofReal ⁻¹' L.complexifyL2.spectrum) := by
    rw [disjoint_left]
    rintro t ⟨ht_lt, ht_ne⟩ ht_spec
    rcases hsub ht_spec with heq | ⟨s, hs, hst⟩
    · exact ht_ne (Complex.ofReal_injective heq)
    · have : s = t := Complex.ofReal_injective hst
      linarith [mem_Ici.mp hs, mem_Iio.mp ht_lt]
  have hdisj_zero : Disjoint (Iio (0 : ℝ) \ {lam₀}) (Complex.ofReal ⁻¹' L.complexifyL2.spectrum) :=
    hdisj_r₀.mono_left (sdiff_subset_sdiff_left (Iio_subset_Iio hr₀.le))
  have hproj_r₀ : P.proj (Iio r₀) measurableSet_Iio =
      P.proj {lam₀} (MeasurableSet.singleton lam₀) := by
    have hun : Iio r₀ = {lam₀} ∪ (Iio r₀ \ {lam₀}) :=
      (union_sdiff_cancel (singleton_subset_iff.mpr (mem_Iio.mpr (hlam.trans hr₀)))).symm
    have hms : MeasurableSet (Iio r₀ \ {lam₀}) :=
      measurableSet_Iio.diff (MeasurableSet.singleton lam₀)
    have hP2 : P.proj (Iio r₀ \ {lam₀}) hms = 0 :=
      LinearPMap.realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hsa _ hdisj_r₀
    rw [P.proj_congr hun measurableSet_Iio ((MeasurableSet.singleton lam₀).union hms),
      P.proj_union (MeasurableSet.singleton lam₀) hms disjoint_sdiff_self_right, hP2, add_zero]
  have hproj_zero : P.proj (Iio (0 : ℝ)) measurableSet_Iio =
      P.proj {lam₀} (MeasurableSet.singleton lam₀) := by
    have hun : Iio (0 : ℝ) = {lam₀} ∪ (Iio (0 : ℝ) \ {lam₀}) :=
      (union_sdiff_cancel (singleton_subset_iff.mpr (mem_Iio.mpr hlam))).symm
    have hms : MeasurableSet (Iio (0 : ℝ) \ {lam₀}) :=
      measurableSet_Iio.diff (MeasurableSet.singleton lam₀)
    have hP2 : P.proj (Iio (0 : ℝ) \ {lam₀}) hms = 0 :=
      LinearPMap.realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hsa _ hdisj_zero
    rw [P.proj_congr hun measurableSet_Iio ((MeasurableSet.singleton lam₀).union hms),
      P.proj_union (MeasurableSet.singleton lam₀) hms disjoint_sdiff_self_right, hP2, add_zero]
  have hP_ne0 : P.proj {lam₀} (MeasurableSet.singleton lam₀) ≠ 0 := by
    rw [← hproj_zero]
    exact LinearPMap.realSpectralPVM_proj_ne_zero_of_isOpen hsa isOpen_Iio ⟨lam₀, hlam, hmem⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ, P.proj {lam₀} (MeasurableSet.singleton lam₀) ξ ≠ 0 :=
    by_contra fun h ↦ hP_ne0 (ContinuousLinearMap.ext fun y ↦ not_not.mp (not_exists.mp h y))
  set w := P.proj {lam₀} (MeasurableSet.singleton lam₀) ξ
  obtain ⟨hw_dom, hw_eig⟩ := proj_singleton_mem_domain_and_eig hsa lam₀ ξ
  have hw_dom_re : w.ofLp.re ∈ L.domain := ((L.mem_complexifyL2_domain _).mp hw_dom).1
  have hw_dom_im : w.ofLp.im ∈ L.domain := ((L.mem_complexifyL2_domain _).mp hw_dom).2
  have hw_re_eig : L ⟨w.ofLp.re, hw_dom_re⟩ = lam₀ • w.ofLp.re := by
    have hre := congrArg (fun z : WithLp 2 (Complexification H) ↦ z.ofLp.re) hw_eig
    dsimp only [w]
    simpa only [LinearPMap.complexifyL2_apply_re, WithLp.ofLp_smul, Complexification.smul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero] using hre
  have hw_im_eig : L ⟨w.ofLp.im, hw_dom_im⟩ = lam₀ • w.ofLp.im := by
    have him := congrArg (fun z : WithLp 2 (Complexification H) ↦ z.ofLp.im) hw_eig
    dsimp only [w]
    simpa only [LinearPMap.complexifyL2_apply_im, WithLp.ofLp_smul, Complexification.smul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_smul, zero_add] using him
  have hex_real : ∃ (v₀ : H) (hv₀ : v₀ ∈ L.domain), v₀ ≠ 0 ∧ L ⟨v₀, hv₀⟩ = lam₀ • v₀ := by
    by_cases hre0 : w.ofLp.re = 0
    · refine ⟨w.ofLp.im, hw_dom_im, fun him0 ↦ hξ ?_, hw_im_eig⟩
      apply WithLp.ofLp_injective 2
      exact Complexification.ext hre0 him0
    · exact ⟨w.ofLp.re, hw_dom_re, hre0, hw_re_eig⟩
  obtain ⟨v₀, hv₀, hv₀_ne, hv₀_eig⟩ := hex_real
  set ψ₀ : H := ‖v₀‖⁻¹ • v₀
  have hψ₀_dom : ψ₀ ∈ L.domain := L.domain.smul_mem ‖v₀‖⁻¹ hv₀
  have hψ₀_norm : ‖ψ₀‖ = 1 := norm_smul_inv_norm hv₀_ne
  have hψ₀_eig : L ⟨ψ₀, hψ₀_dom⟩ = lam₀ • ψ₀ := by
    have hsub_eq : (⟨ψ₀, hψ₀_dom⟩ : L.domain) = ‖v₀‖⁻¹ • ⟨v₀, hv₀⟩ := rfl
    rw [hsub_eq, L.map_smul, hv₀_eig, smul_comm]
  refine ⟨ψ₀, hψ₀_dom, hψ₀_norm, hψ₀_eig, fun x hx_orth ↦ ?_⟩
  let xℂ : WithLp 2 (Complexification H) := WithLp.toLp 2 (Complexification.ofReal (x : H))
  let ψℂ : WithLp 2 (Complexification H) := WithLp.toLp 2 (Complexification.ofReal ψ₀)
  have hxℂ_dom : xℂ ∈ L.complexifyL2.domain := (L.mem_complexifyL2_domain _).mpr <| by
    simpa only [xℂ, WithLp.ofLp_toLp, Complexification.ofReal_re,
      Complexification.ofReal_im] using ⟨x.property, L.domain.zero_mem⟩
  have hψℂ_dom : ψℂ ∈ L.complexifyL2.domain := (L.mem_complexifyL2_domain _).mpr <| by
    simpa only [ψℂ, WithLp.ofLp_toLp, Complexification.ofReal_re,
      Complexification.ofReal_im] using ⟨hψ₀_dom, L.domain.zero_mem⟩
  have hψℂ_eig : L.complexifyL2 ⟨ψℂ, hψℂ_dom⟩ = (lam₀ : ℂ) • ψℂ := by
    rw [LinearPMap.complexifyL2_ofReal L ⟨ψ₀, hψ₀_dom⟩, hψ₀_eig]
    apply WithLp.ofLp_injective 2
    ext <;> simp [ψℂ, WithLp.ofLp_smul]
  have hP_ψℂ : P.proj {lam₀} (MeasurableSet.singleton lam₀) ψℂ = ψℂ :=
    proj_singleton_eq_self_of_eig hsa hψℂ_dom hψℂ_eig
  have hP_xℂ_eq_zero : P.proj {lam₀} (MeasurableSet.singleton lam₀) xℂ = 0 := by
    have hψℂ_rng : ψℂ ∈ (P.proj (Iio (0 : ℝ)) measurableSet_Iio).range := by
      rw [hproj_zero]; exact ⟨ψℂ, hP_ψℂ⟩
    have hPx_rng : P.proj {lam₀} (MeasurableSet.singleton lam₀) xℂ ∈
        (P.proj (Iio (0 : ℝ)) measurableSet_Iio).range := by
      rw [hproj_zero]; exact ⟨xℂ, rfl⟩
    have hfd := (hasMorseIndex_iff_finiteDimensional_finrank L.complexifyL2 hsa 1).mp hmorse
    have : FiniteDimensional ℂ ((P.proj (Iio (0 : ℝ)) measurableSet_Iio).range) := hfd.1
    have hspan : Submodule.span ℂ {(⟨ψℂ, hψℂ_rng⟩ :
        (P.proj (Iio (0 : ℝ)) measurableSet_Iio).range)} = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      have hψℂ_ne : (⟨ψℂ, hψℂ_rng⟩ : (P.proj (Iio (0 : ℝ)) measurableSet_Iio).range) ≠ 0 := by
        intro h0
        have hn := congrArg
          (fun z : (P.proj (Iio (0 : ℝ)) measurableSet_Iio).range ↦
            ‖(z : WithLp 2 (Complexification H))‖) h0
        change ‖ψℂ‖ = ‖(0 : WithLp 2 (Complexification H))‖ at hn
        rw [norm_zero, WithLp.complexification_norm_toLp_ofReal, hψ₀_norm] at hn
        exact one_ne_zero hn
      rw [finrank_span_singleton hψℂ_ne, hfd.2]
    have hmem_span : (⟨P.proj {lam₀} (MeasurableSet.singleton lam₀) xℂ, hPx_rng⟩ :
        (P.proj (Iio (0 : ℝ)) measurableSet_Iio).range) ∈
        Submodule.span ℂ {(⟨ψℂ, hψℂ_rng⟩ :
          (P.proj (Iio (0 : ℝ)) measurableSet_Iio).range)} :=
      hspan ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem_span
    have hc_val : P.proj {lam₀} (MeasurableSet.singleton lam₀) xℂ = c • ψℂ :=
      congrArg Subtype.val hc.symm
    have hinner0 : ⟪P.proj {lam₀} (MeasurableSet.singleton lam₀) xℂ, ψℂ⟫_ℂ = 0 := by
      have hsymm : ⟪P.proj {lam₀} (MeasurableSet.singleton lam₀) xℂ, ψℂ⟫_ℂ = ⟪xℂ, ψℂ⟫_ℂ :=
        calc ⟪P.proj {lam₀} (MeasurableSet.singleton lam₀) xℂ, ψℂ⟫_ℂ
            = ⟪xℂ, P.proj {lam₀} (MeasurableSet.singleton lam₀) ψℂ⟫_ℂ :=
              (P.isSelfAdjoint_proj {lam₀} (MeasurableSet.singleton lam₀)).isSymmetric _ _
          _ = ⟪xℂ, ψℂ⟫_ℂ := by rw [hP_ψℂ]
      rw [hsymm]
      apply Complex.ext <;> simp [xℂ, ψℂ, WithLp.complexification_re_inner,
        WithLp.complexification_im_inner, hx_orth]
    have hψ_self : ⟪ψℂ, ψℂ⟫_ℂ = ((‖ψℂ‖ : ℂ) ^ 2) := inner_self_eq_norm_sq_to_K ψℂ
    rw [hc_val, inner_smul_left, hψ_self, WithLp.complexification_norm_toLp_ofReal, hψ₀_norm,
      Complex.ofReal_one, one_pow, mul_one, starRingEnd_apply, star_eq_zero] at hinner0
    rw [hc_val, hinner0, zero_smul]
  have hdiag_Iio : (P.diag xℂ) (Iio r₀) = 0 := by
    have hP0 : P.proj (Iio r₀) measurableSet_Iio xℂ = 0 := by
      rw [hproj_r₀, hP_xℂ_eq_zero]
    have hsq := congrArg (fun z ↦ ‖z‖ ^ 2) hP0
    rw [P.norm_sq_proj_apply, norm_zero, zero_pow two_ne_zero, ENNReal.toReal_eq_zero_iff] at hsq
    exact hsq.resolve_right (measure_ne_top _ _)
  have hae_r₀ : ∀ᵐ t ∂(P.diag xℂ), r₀ ≤ t := by
    rw [ae_iff]
    exact measure_mono_null (fun t (ht : ¬r₀ ≤ t) ↦ not_le.mp ht) hdiag_Iio
  have hint2 : Integrable (fun t : ℝ ↦ t ^ 2) (P.diag xℂ) :=
    (LinearPMap.mem_domain_iff_integrable_sq_realSpectralPVM hsa xℂ).mp hxℂ_dom
  have hint1 : Integrable (fun t : ℝ ↦ t) (P.diag xℂ) := by
    refine (hint2.add (integrable_const (1 : ℝ))).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs]
    change |t| ≤ t ^ 2 + 1
    nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  have hinner_eq : ⟪(x : H), L x⟫_ℝ = ∫ t : ℝ, t ∂(P.diag xℂ) := by
    have hre : (∫ t : ℝ, (t : ℂ) ∂(P.diag xℂ)).re = ∫ t : ℝ, t ∂(P.diag xℂ) := by
      simpa using (Complex.reCLM.integral_comp_comm hint1.ofReal).symm
    rw [← hre, ← LinearPMap.inner_self_apply_eq_integral_realSpectralPVM hsa ⟨xℂ, hxℂ_dom⟩,
      LinearPMap.complexifyL2_ofReal]
    simp [xℂ, WithLp.complexification_re_inner]
  have hint_le : r₀ * ‖xℂ‖ ^ 2 ≤ ∫ t : ℝ, t ∂(P.diag xℂ) := by
    have h0 := integral_mono_ae (integrable_const r₀) hint1 hae_r₀
    rwa [integral_const, smul_eq_mul, P.diag_real_univ, mul_comm] at h0
  rw [WithLp.complexification_norm_toLp_ofReal] at hint_le
  linarith [hinner_eq]

/-! ### 2. Spectrum Criterion, Eigenvalue Symmetry Remark, and Theorem `\ref{crit}` -/

/-- A nonzero real eigenvector `A w = μ • w` produces `(μ : ℂ) ∈ A.complexify.spectrum`. -/
theorem complex_mem_spectrum_of_eigenvector {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : X →ₗ.[ℝ] X} {w : A.domain} (hw_ne : (w : X) ≠ 0) {μ : ℝ} (hAw : A w = μ • (w : X)) :
    (μ : ℂ) ∈ A.complexify.spectrum := by
  rw [LinearPMap.mem_spectrum_iff, LinearPMap.ofReal_mem_resolventSet_complexify_iff,
    LinearPMap.mem_resolventSet_iff]
  rintro ⟨R, hR⟩
  rw [LinearPMap.isResolventAt_iff_forall_mem_graph] at hR
  have h0 := hR.2 ((w : X), A w) (A.mem_graph w)
  rw [hAw, sub_self, map_zero] at h0
  exact hw_ne h0.symm

/-- **Eigenvalue symmetry remark** (Section 2, Remark after Def. 2.1): if `(u, v)` is an
eigenvector of `J E` with real eigenvalue `μ`, then `(u, -v)` is an eigenvector with eigenvalue
`-μ`. -/
theorem hamiltonianGenerator_eigenpair_neg (L : TricrystalL2 →ₗ.[ℝ] TricrystalL2)
    {u v : TricrystalH1} {μ : ℝ}
    (hw : WithLp.toLp 2 (u, tricrystalH1ToL2CLM v) ∈ (hamiltonianGenerator L).domain)
    (heig : hamiltonianGenerator L ⟨WithLp.toLp 2 (u, tricrystalH1ToL2CLM v), hw⟩ =
      μ • WithLp.toLp 2 (u, tricrystalH1ToL2CLM v)) :
    ∃ hw' : WithLp.toLp 2 (u, tricrystalH1ToL2CLM (-v)) ∈ (hamiltonianGenerator L).domain,
      hamiltonianGenerator L ⟨WithLp.toLp 2 (u, tricrystalH1ToL2CLM (-v)), hw'⟩ =
        (-μ) • WithLp.toLp 2 (u, tricrystalH1ToL2CLM (-v)) := by
  have hu : tricrystalH1ToL2CLM u ∈ L.domain :=
    ((mem_energyOpDomain_iff L.domain _).mp ((hamiltonianGenerator_domain L) ▸ hw)).1
  have hw' : WithLp.toLp 2 (u, tricrystalH1ToL2CLM (-v)) ∈ (hamiltonianGenerator L).domain := by
    rw [hamiltonianGenerator_domain, mem_energyOpDomain_iff]
    exact ⟨hu, ⟨-v, rfl⟩⟩
  refine ⟨hw', ?_⟩
  rw [hamiltonianGenerator_apply hu hw] at heig
  rw [hamiltonianGenerator_apply hu hw']
  have hfst := congrArg (fun z : TricrystalEnergySpace ↦ z.ofLp.1) heig
  have hsnd := congrArg (fun z : TricrystalEnergySpace ↦ z.ofLp.2) heig
  change v = μ • u at hfst
  change -L ⟨tricrystalH1ToL2CLM u, hu⟩ = μ • tricrystalH1ToL2CLM v at hsnd
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_
  · change -v = (-μ) • u
    rw [hfst, neg_smul]
  · change -L ⟨tricrystalH1ToL2CLM u, hu⟩ = (-μ) • tricrystalH1ToL2CLM (-v)
    rw [hsnd, map_neg, neg_smul, smul_neg, neg_neg]

/-- **Theorem `\ref{crit}` (Linear instability criterion)**: under `(S₁)–(S₃)`, the linearized
operator `J E` (`hamiltonianGenerator L`) admits a real positive eigenvalue `μ = √(-λ₀) > 0` and a
real negative eigenvalue `-μ < 0`, whose eigenvectors generate exponentially growing/decaying
semigroup orbits and witness `IsSpectrallyUnstable (hamiltonianGenerator L)`. -/
theorem linear_instability_criterion (L : TricrystalL2 →ₗ.[ℝ] TricrystalL2)
    (hdom : L.domain ≤ LinearMap.range tricrystalH1ToL2CLM.toLinearMap)
    (S : StronglyContinuousSemigroup TricrystalEnergySpace)
    (hS₁ : S.generator = hamiltonianGenerator L)
    (hS₂ : IsSelfAdjoint L.complexifyL2) (hS₃_morse : HasMorseIndex L.complexifyL2 hS₂ 1)
    {lam₀ r₀ : ℝ} (hlam : lam₀ < 0) (hr₀ : 0 < r₀)
    (hspec_mem : (lam₀ : ℂ) ∈ L.complexifyL2.spectrum)
    (hspec_sub : L.complexifyL2.spectrum ⊆ {(lam₀ : ℂ)} ∪ Complex.ofReal '' Ici r₀) :
    let μ := Real.sqrt (-lam₀)
    0 < μ ∧
      ∃ (Ψpos Ψneg : TricrystalEnergySpace)
        (hPos : Ψpos ∈ (hamiltonianGenerator L).domain)
        (hNeg : Ψneg ∈ (hamiltonianGenerator L).domain),
        Ψpos ≠ 0 ∧ Ψneg ≠ 0 ∧
        hamiltonianGenerator L ⟨Ψpos, hPos⟩ = μ • Ψpos ∧
        hamiltonianGenerator L ⟨Ψneg, hNeg⟩ = (-μ) • Ψneg ∧
        (∀ t : ℝ, 0 ≤ t → S.realOperator t Ψpos = Real.exp (μ * t) • Ψpos) ∧
        (∀ t : ℝ, 0 ≤ t → S.realOperator t Ψneg = Real.exp (-μ * t) • Ψneg) ∧
        IsSpectrallyUnstable (hamiltonianGenerator L) := by
  obtain ⟨ψ₀, hψ₀, hψ₀_norm, hLψ₀, _⟩ :=
    exists_eigenvector_of_morseIndex_one hS₂ hS₃_morse hlam hr₀ hspec_mem hspec_sub
  obtain ⟨u₀, hu₀⟩ := hdom hψ₀
  rw [ContinuousLinearMap.coe_coe] at hu₀
  have hu₀_dom : tricrystalH1ToL2CLM u₀ ∈ L.domain := hu₀ ▸ hψ₀
  set μ : ℝ := Real.sqrt (-lam₀)
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr (neg_pos.mpr hlam)
  have hμ_sq : μ * μ = -lam₀ := Real.mul_self_sqrt (neg_pos.mpr hlam).le
  set Ψpos : TricrystalEnergySpace := WithLp.toLp 2 (u₀, tricrystalH1ToL2CLM (μ • u₀))
  have hPos : Ψpos ∈ (hamiltonianGenerator L).domain := by
    rw [hamiltonianGenerator_domain, mem_energyOpDomain_iff]
    exact ⟨hu₀_dom, ⟨μ • u₀, rfl⟩⟩
  have hL_eq : L ⟨tricrystalH1ToL2CLM u₀, hu₀_dom⟩ = lam₀ • tricrystalH1ToL2CLM u₀ := by
    have hs : (⟨tricrystalH1ToL2CLM u₀, hu₀_dom⟩ : L.domain) = ⟨ψ₀, hψ₀⟩ := Subtype.ext hu₀
    rw [hs, hLψ₀, hu₀]
  have heigPos : hamiltonianGenerator L ⟨Ψpos, hPos⟩ = μ • Ψpos := by
    rw [hamiltonianGenerator_apply hu₀_dom hPos, hL_eq]
    apply WithLp.ofLp_injective 2
    refine Prod.ext rfl ?_
    change -(lam₀ • tricrystalH1ToL2CLM u₀) = μ • tricrystalH1ToL2CLM (μ • u₀)
    rw [map_smul, smul_smul, hμ_sq, neg_smul]
  obtain ⟨hNeg, heigNeg⟩ := hamiltonianGenerator_eigenpair_neg L hPos heigPos
  set Ψneg : TricrystalEnergySpace := WithLp.toLp 2 (u₀, tricrystalH1ToL2CLM (-(μ • u₀)))
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hu₀
    have hn : ‖ψ₀‖ = 0 := hu₀ ▸ norm_zero
    linarith
  have hΨpos_ne : Ψpos ≠ 0 := fun h0 ↦ hu₀_ne <| by
    have := congrArg (fun z : TricrystalEnergySpace ↦ z.ofLp.1) h0
    simpa [Ψpos] using this
  have hΨneg_ne : Ψneg ≠ 0 := fun h0 ↦ hu₀_ne <| by
    have := congrArg (fun z : TricrystalEnergySpace ↦ z.ofLp.1) h0
    simpa [Ψneg] using this
  have horb : ∀ (a : ℝ) (Ψ : TricrystalEnergySpace) (hΨ : Ψ ∈ (hamiltonianGenerator L).domain),
      hamiltonianGenerator L ⟨Ψ, hΨ⟩ = a • Ψ →
      ∀ t : ℝ, 0 ≤ t → S.realOperator t Ψ = Real.exp (a * t) • Ψ := fun a Ψ hΨ heig t ht ↦ by
    let φ : ℝ → TricrystalEnergySpace := fun s ↦ Real.exp (a * s) • Ψ
    have hcl : IsClassicalSolution S.generator Ψ φ := by
      rw [TauCeti.Semigroups.isClassicalSolution_iff]
      refine ⟨by simp [φ], fun s ↦ (a * Real.exp (a * s)) • Ψ, ?_, fun s _ ↦ ?_⟩
      · exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
          a).smul continuous_const).continuousOn
      · have hs_dom : φ s ∈ S.generator.domain :=
          hS₁ ▸ (hamiltonianGenerator L).domain.smul_mem _ hΨ
        have hderiv : HasDerivAt φ ((a * Real.exp (a * s)) • Ψ) s := by
          have hd : HasDerivAt (fun r : ℝ ↦ Real.exp (a * r)) (a * Real.exp (a * s)) s := by
            have := ((hasDerivAt_id s).const_mul a).exp
            exact this.congr_deriv (by simp [mul_comm])
          exact hd.smul_const Ψ
        refine ⟨hs_dom, hderiv.hasDerivWithinAt, ?_⟩
        have hs_dom' : φ s ∈ (hamiltonianGenerator L).domain :=
          (hamiltonianGenerator L).domain.smul_mem _ hΨ
        have hgen_eq : S.generator ⟨φ s, hs_dom⟩ = hamiltonianGenerator L ⟨φ s, hs_dom'⟩ := by
          have aux : ∀ {A B : TricrystalEnergySpace →ₗ.[ℝ] TricrystalEnergySpace}
              (h : A = B) {x} (hxA : x ∈ A.domain) (hxB : x ∈ B.domain),
              A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := fun h _ _ _ ↦ by subst h; rfl
          exact aux hS₁ hs_dom hs_dom'
        have hsub : (⟨φ s, hs_dom'⟩ : (hamiltonianGenerator L).domain) =
            Real.exp (a * s) • ⟨Ψ, hΨ⟩ := rfl
        rw [hgen_eq, hsub, (hamiltonianGenerator L).map_smul, heig, smul_smul]
        dsimp only
        rw [mul_comm]
    exact (hcl.eq_realOperator ht).symm
  have hspec_instab : IsSpectrallyUnstable (hamiltonianGenerator L) := by
    intro hstab
    have hmem_spec : (μ : ℂ) ∈ (hamiltonianGenerator L).complexify.spectrum :=
      complex_mem_spectrum_of_eigenvector hΨpos_ne heigPos
    have hre0 := hstab (μ : ℂ) hmem_spec
    rw [Complex.ofReal_re] at hre0
    linarith
  refine ⟨hμ_pos, Ψpos, Ψneg, hPos, hNeg, hΨpos_ne, hΨneg_ne, heigPos, heigNeg,
    horb μ Ψpos hPos heigPos, horb (-μ) Ψneg hNeg heigNeg, hspec_instab⟩

/-- **Subspace eigenvalue & orbit lift**: given a closed spatial subspace `V ≤ L²(Y)`, an energy
subspace `U ≤ H¹(Y)`, and a self-adjoint restriction `L_sub : V →ₗ.[ℝ] V` of `L` with Morse
index `1` and isolated negative eigenvalue `λ₀ < 0` whose domain embeds into `U`, `J E`
(`hamiltonianGenerator L`) admits nonzero eigenvectors `Ψ_±` with first component in `U`,
second component in `tricrystalH1ToL2CLM '' U`, and eigenvalues `±μ = ±√(-λ₀)`. -/
theorem exists_hamiltonianEigenpair_of_embedding {V : Submodule ℝ TricrystalL2}
    [CompleteSpace V] (U : Submodule ℝ TricrystalH1)
    (L : TricrystalL2 →ₗ.[ℝ] TricrystalL2) (L_sub : V →ₗ.[ℝ] V)
    (hdom_sub : ∀ ψ : L_sub.domain, ∃ u : U,
      tricrystalH1ToL2CLM (u : TricrystalH1) = ((ψ : V) : TricrystalL2))
    (hres : ∀ ψ : L_sub.domain, ∃ hL : ((ψ : V) : TricrystalL2) ∈ L.domain,
      L ⟨((ψ : V) : TricrystalL2), hL⟩ = ((L_sub ψ : V) : TricrystalL2))
    (hS₂ : IsSelfAdjoint L_sub.complexifyL2) (hS₃_morse : HasMorseIndex L_sub.complexifyL2 hS₂ 1)
    {lam₀ r₀ : ℝ} (hlam : lam₀ < 0) (hr₀ : 0 < r₀)
    (hspec_mem : (lam₀ : ℂ) ∈ L_sub.complexifyL2.spectrum)
    (hspec_sub : L_sub.complexifyL2.spectrum ⊆ {(lam₀ : ℂ)} ∪ Complex.ofReal '' Ici r₀) :
    let μ := Real.sqrt (-lam₀)
    0 < μ ∧
      ∃ (u₀ : U) (hPos : WithLp.toLp 2 ((u₀ : TricrystalH1),
          tricrystalH1ToL2CLM (μ • (u₀ : TricrystalH1))) ∈ (hamiltonianGenerator L).domain)
        (hNeg : WithLp.toLp 2 ((u₀ : TricrystalH1),
          tricrystalH1ToL2CLM (-(μ • (u₀ : TricrystalH1)))) ∈ (hamiltonianGenerator L).domain),
        (u₀ : TricrystalH1) ≠ 0 ∧
        hamiltonianGenerator L ⟨WithLp.toLp 2 ((u₀ : TricrystalH1),
          tricrystalH1ToL2CLM (μ • (u₀ : TricrystalH1))), hPos⟩ =
          μ • WithLp.toLp 2 ((u₀ : TricrystalH1), tricrystalH1ToL2CLM (μ • (u₀ : TricrystalH1))) ∧
        hamiltonianGenerator L ⟨WithLp.toLp 2 ((u₀ : TricrystalH1),
          tricrystalH1ToL2CLM (-(μ • (u₀ : TricrystalH1)))), hNeg⟩ =
          (-μ) • WithLp.toLp 2 ((u₀ : TricrystalH1),
            tricrystalH1ToL2CLM (-(μ • (u₀ : TricrystalH1)))) := by
  obtain ⟨ψ₀, hψ₀, hψ₀_norm, hLψ₀, _⟩ :=
    exists_eigenvector_of_morseIndex_one hS₂ hS₃_morse hlam hr₀ hspec_mem hspec_sub
  obtain ⟨u₀, hu₀⟩ := hdom_sub ⟨ψ₀, hψ₀⟩
  obtain ⟨hu₀_dom, hLu₀⟩ := hres ⟨ψ₀, hψ₀⟩
  have hu₀_dom' : tricrystalH1ToL2CLM (u₀ : TricrystalH1) ∈ L.domain := hu₀ ▸ hu₀_dom
  set μ : ℝ := Real.sqrt (-lam₀)
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr (neg_pos.mpr hlam)
  have hμ_sq : μ * μ = -lam₀ := Real.mul_self_sqrt (neg_pos.mpr hlam).le
  set Ψpos : TricrystalEnergySpace :=
    WithLp.toLp 2 ((u₀ : TricrystalH1), tricrystalH1ToL2CLM (μ • (u₀ : TricrystalH1)))
  have hPos : Ψpos ∈ (hamiltonianGenerator L).domain := by
    rw [hamiltonianGenerator_domain, mem_energyOpDomain_iff]
    exact ⟨hu₀_dom', ⟨μ • (u₀ : TricrystalH1), rfl⟩⟩
  have hL_eq : L ⟨tricrystalH1ToL2CLM (u₀ : TricrystalH1), hu₀_dom'⟩ =
      lam₀ • tricrystalH1ToL2CLM (u₀ : TricrystalH1) := by
    have hs : (⟨tricrystalH1ToL2CLM (u₀ : TricrystalH1), hu₀_dom'⟩ : L.domain) =
        ⟨(ψ₀ : TricrystalL2), hu₀_dom⟩ := Subtype.ext hu₀
    rw [hs, hLu₀, hLψ₀, Submodule.coe_smul_of_tower, hu₀]
  have heigPos : hamiltonianGenerator L ⟨Ψpos, hPos⟩ = μ • Ψpos := by
    rw [hamiltonianGenerator_apply hu₀_dom' hPos, hL_eq]
    apply WithLp.ofLp_injective 2
    refine Prod.ext rfl ?_
    change -(lam₀ • tricrystalH1ToL2CLM (u₀ : TricrystalH1)) =
      μ • tricrystalH1ToL2CLM (μ • (u₀ : TricrystalH1))
    rw [map_smul, smul_smul, hμ_sq, neg_smul]
  obtain ⟨hNeg, heigNeg⟩ := hamiltonianGenerator_eigenpair_neg L hPos heigPos
  have hu₀_ne : (u₀ : TricrystalH1) ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hu₀
    have hn : ‖ψ₀‖ = 0 := by
      change ‖(ψ₀ : TricrystalL2)‖ = 0
      rw [← hu₀, norm_zero]
    linarith
  exact ⟨hμ_pos, u₀, hPos, hNeg, hu₀_ne, heigPos, heigNeg⟩

/-! ### 3. Sine-Gordon Nonlinearity Lipschitz and Quadratic Taylor Bounds -/

private lemma norm_sin_sub_sin_le (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := univ) (f := Real.sin)
    (fun x _ ↦ (Real.hasDerivAt_sin x).differentiableAt) (fun x _ ↦ by
      rw [Real.deriv_sin, Real.norm_eq_abs]; exact Real.abs_cos_le_one x)
    convex_univ (mem_univ b) (mem_univ a)
  simpa only [Real.norm_eq_abs, one_mul] using h

private lemma norm_cos_sub_cos_le (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := univ) (f := Real.cos)
    (fun x _ ↦ (Real.hasDerivAt_cos x).differentiableAt) (fun x _ ↦ by
      rw [Real.deriv_cos, Real.norm_eq_abs, abs_neg]; exact Real.abs_sin_le_one x)
    convex_univ (mem_univ b) (mem_univ a)
  simpa only [Real.norm_eq_abs, one_mul] using h

private lemma sin_add_sub_sin_sub_cos_mul_abs_le (a h : ℝ) :
    |Real.sin (a + h) - Real.sin a - Real.cos a * h| ≤ (1 / 2) * h ^ 2 := by
  let fp : ℝ → ℝ := fun t ↦
    Real.sin (a + t) - Real.sin a - Real.cos a * t - (1 / 2) * t ^ 2
  let fm : ℝ → ℝ := fun t ↦
    Real.sin (a + t) - Real.sin a - Real.cos a * t + (1 / 2) * t ^ 2
  have hfp_deriv : ∀ t : ℝ, HasDerivAt fp (Real.cos (a + t) - Real.cos a - t) t := fun t ↦ by
    have hs : HasDerivAt (fun r : ℝ ↦ Real.sin (a + r)) (Real.cos (a + t)) t :=
      (((hasDerivAt_id t).const_add a).sin).congr_deriv (by simp)
    have hlin : HasDerivAt (fun r : ℝ ↦ Real.cos a * r) (Real.cos a) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.cos a)
    have hsq : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) t t := by
      have hd := ((hasDerivAt_id t).pow 2).const_mul (1 / 2 : ℝ)
      exact hd.congr_deriv (by simp)
    exact ((hs.sub_const _).sub hlin).sub hsq
  have hfm_deriv : ∀ t : ℝ, HasDerivAt fm (Real.cos (a + t) - Real.cos a + t) t := fun t ↦ by
    have hs : HasDerivAt (fun r : ℝ ↦ Real.sin (a + r)) (Real.cos (a + t)) t :=
      (((hasDerivAt_id t).const_add a).sin).congr_deriv (by simp)
    have hlin : HasDerivAt (fun r : ℝ ↦ Real.cos a * r) (Real.cos a) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.cos a)
    have hsq : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) t t := by
      have hd := ((hasDerivAt_id t).pow 2).const_mul (1 / 2 : ℝ)
      exact hd.congr_deriv (by simp)
    exact ((hs.sub_const _).sub hlin).add hsq
  have hcos : ∀ t : ℝ, |Real.cos (a + t) - Real.cos a| ≤ |t| := fun t ↦ by
    simpa [add_sub_cancel_left] using norm_cos_sub_cos_le (a + t) a
  have h0p : fp 0 = 0 := by simp [fp]
  have h0m : fm 0 = 0 := by simp [fm]
  rw [abs_le]
  rcases le_total 0 h with hh | hh
  · have hp_anti : AntitoneOn fp (Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun t _ ↦ (hfp_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hfp_deriv t).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          rw [(hfp_deriv t).deriv]
          have hct := (abs_le.mp (hcos t)).2
          rw [abs_of_nonneg (interior_subset ht)] at hct
          linarith
    have hm_mono : MonotoneOn fm (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ ↦ (hfm_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hfm_deriv t).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          rw [(hfm_deriv t).deriv]
          have hct := (abs_le.mp (hcos t)).1
          rw [abs_of_nonneg (interior_subset ht)] at hct
          linarith
    have hfp_le : fp h ≤ 0 := h0p ▸ hp_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hh) hh
    have hfm_ge : 0 ≤ fm h := h0m ▸ hm_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hh) hh
    exact ⟨by dsimp only [fm] at hfm_ge; linarith, by dsimp only [fp] at hfp_le; linarith⟩
  · have hp_mono : MonotoneOn fp (Iic 0) :=
      monotoneOn_of_deriv_nonneg (convex_Iic 0)
        (fun t _ ↦ (hfp_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hfp_deriv t).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          rw [(hfp_deriv t).deriv]
          have hct := (abs_le.mp (hcos t)).1
          rw [abs_of_nonpos (interior_subset ht)] at hct
          linarith
    have hm_anti : AntitoneOn fm (Iic 0) :=
      antitoneOn_of_deriv_nonpos (convex_Iic 0)
        (fun t _ ↦ (hfm_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hfm_deriv t).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          rw [(hfm_deriv t).deriv]
          have hct := (abs_le.mp (hcos t)).2
          rw [abs_of_nonpos (interior_subset ht)] at hct
          linarith
    have hfp_le : fp h ≤ 0 := h0p ▸ hp_mono (mem_Iic.mpr hh) (mem_Iic.mpr le_rfl) hh
    have hfm_ge : 0 ≤ fm h := h0m ▸ hm_anti (mem_Iic.mpr hh) (mem_Iic.mpr le_rfl) hh
    exact ⟨by dsimp only [fm] at hfm_ge; linarith, by dsimp only [fp] at hfp_le; linarith⟩

private theorem l2_norm_sq_eq_integral_sq_halfLine (g : HalfLineL2) :
    ‖g‖ ^ 2 = ∫ x in Ioi (0 : ℝ), (g x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial, ← sq]
  exact congrArg (fun S : Set ℝ ↦ ∫ x in S, (g x) ^ 2) TauCeti.W1p.coe_halfLineOpens

private lemma norm_fst_le_energy (w : TricrystalEnergySpace) : ‖w.ofLp.1‖ ≤ ‖w‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma integrable_sq_halfLineEval (u : HalfLineH1) :
    Integrable (fun x : ℝ ↦ (halfLineEval u x) ^ 2) (volume.restrict (Ioi 0)) := by
  have hm : MemLp (W1p.value u : ℝ → ℝ) 2 (volume.restrict (Ioi 0)) := by
    rw [← TauCeti.W1p.coe_halfLineOpens]; exact Lp.memLp (W1p.value u)
  have hm' : MemLp (halfLineEval u) 2 (volume.restrict (Ioi 0)) :=
    hm.ae_eq (value_ae_eq_halfLineEval u)
  exact (memLp_two_iff_integrable_sq hm'.aestronglyMeasurable).mp hm'

private lemma integral_sq_halfLineEval_eq_norm_value_sq (u : HalfLineH1) :
    ∫ x in Ioi (0 : ℝ), (halfLineEval u x) ^ 2 = ‖W1p.value u‖ ^ 2 := by
  rw [l2_norm_sq_eq_integral_sq_halfLine]
  refine integral_congr_ae ?_
  filter_upwards [value_ae_eq_halfLineEval u] with x hx
  rw [hx]

/-- Global `1`-Lipschitz continuity of `sineGordonNonlinearity` on `H¹(Y) × L²(Y)`. -/
theorem sineGordonNonlinearity_lipschitz (w₁ w₂ : TricrystalEnergySpace) :
    ‖sineGordonNonlinearity w₁ - sineGordonNonlinearity w₂‖ ≤ 1 * ‖w₁ - w₂‖ := by
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]
  have hfst : WithLp.fst (sineGordonNonlinearity w₁ - sineGordonNonlinearity w₂) = 0 := by
    change (sineGordonNonlinearity w₁ - sineGordonNonlinearity w₂).ofLp.1 = 0
    rw [WithLp.ofLp_sub, Prod.fst_sub, sineGordonNonlinearity_fst, sineGordonNonlinearity_fst,
      sub_self]
  have hsnd : WithLp.snd (sineGordonNonlinearity w₁ - sineGordonNonlinearity w₂) =
      (sineGordonNonlinearity w₁).ofLp.2 - (sineGordonNonlinearity w₂).ofLp.2 := by
    change (sineGordonNonlinearity w₁ - sineGordonNonlinearity w₂).ofLp.2 = _
    rw [WithLp.ofLp_sub, Prod.snd_sub]
  rw [hfst, hsnd, norm_zero, zero_pow two_ne_zero, zero_add, PiLp.norm_sq_eq_of_L2]
  have hterm : ∀ j : Fin 3,
      ‖((sineGordonNonlinearity w₁).ofLp.2 - (sineGordonNonlinearity w₂).ofLp.2) j‖ ^ 2 ≤
        ‖W1p.value ((w₁.ofLp.1 - w₂.ofLp.1) j)‖ ^ 2 := fun j ↦ by
    rw [PiLp.sub_apply, l2_norm_sq_eq_integral_sq_halfLine,
      ← integral_sq_halfLineEval_eq_norm_value_sq]
    have hint_l : Integrable
        (fun x : ℝ ↦ (((sineGordonNonlinearity w₁).ofLp.2 j -
          (sineGordonNonlinearity w₂).ofLp.2 j : HalfLineL2) x) ^ 2)
        (volume.restrict (Ioi 0)) := by
      have hm : MemLp (((sineGordonNonlinearity w₁).ofLp.2 j -
          (sineGordonNonlinearity w₂).ofLp.2 j : HalfLineL2) : ℝ → ℝ) 2
          (volume.restrict (Ioi 0)) := by
        rw [← TauCeti.W1p.coe_halfLineOpens]; exact Lp.memLp _
      exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
    refine integral_mono_ae hint_l (integrable_sq_halfLineEval _) ?_
    have hsub_coe : (((sineGordonNonlinearity w₁).ofLp.2 j -
          (sineGordonNonlinearity w₂).ofLp.2 j : HalfLineL2) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioi 0)]
          fun x ↦ ((sineGordonNonlinearity w₁).ofLp.2 j : ℝ → ℝ) x -
            ((sineGordonNonlinearity w₂).ofLp.2 j : ℝ → ℝ) x := by
      rw [← TauCeti.W1p.coe_halfLineOpens]
      exact Lp.coeFn_sub _ _
    filter_upwards [hsub_coe, sineGordonNonlinearity_snd_ae w₁ j,
      sineGordonNonlinearity_snd_ae w₂ j] with x hsub hs₁ hs₂
    rw [hsub, hs₁, hs₂, PiLp.sub_apply, W1p.halfLineEval_sub,
      show -Real.sin (halfLineEval (w₁.ofLp.1 j) x) - -Real.sin (halfLineEval (w₂.ofLp.1 j) x) =
        Real.sin (halfLineEval (w₂.ofLp.1 j) x) - Real.sin (halfLineEval (w₁.ofLp.1 j) x) by ring,
      ← sq_abs, ← sq_abs (halfLineEval (w₁.ofLp.1 j) x - _), abs_sub_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_sin_sub_sin_le _ _) 2
  calc ∑ j : Fin 3,
        ‖((sineGordonNonlinearity w₁).ofLp.2 - (sineGordonNonlinearity w₂).ofLp.2) j‖ ^ 2
      ≤ ∑ j : Fin 3, ‖W1p.value ((w₁.ofLp.1 - w₂.ofLp.1) j)‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = ‖tricrystalH1ToL2CLM (w₁.ofLp.1 - w₂.ofLp.1)‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [tricrystalH1ToL2CLM_apply]
    _ ≤ ‖w₁.ofLp.1 - w₂.ofLp.1‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_tricrystalH1ToL2CLM_le _) 2
    _ ≤ ‖w₁ - w₂‖ ^ 2 := by
        have h := norm_fst_le_energy (w₁ - w₂)
        rw [WithLp.ofLp_sub, Prod.fst_sub] at h
        exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- Global `1`-Lipschitz continuity of `perturbedSineGordonNonlinearity` on `H¹(Y) × L²(Y)`. -/
theorem perturbedSineGordonNonlinearity_lipschitz (φ : Fin 3 → ℝ → ℝ)
    (hφ : ∀ j : Fin 3, AEStronglyMeasurable (φ j) (volume.restrict (Ioi 0)))
    (w₁ w₂ : TricrystalEnergySpace) :
    ‖perturbedSineGordonNonlinearity φ hφ w₁ - perturbedSineGordonNonlinearity φ hφ w₂‖ ≤
      1 * ‖w₁ - w₂‖ := by
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]
  have hfst : WithLp.fst (perturbedSineGordonNonlinearity φ hφ w₁ -
      perturbedSineGordonNonlinearity φ hφ w₂) = 0 := by
    change (perturbedSineGordonNonlinearity φ hφ w₁ -
      perturbedSineGordonNonlinearity φ hφ w₂).ofLp.1 = 0
    rw [WithLp.ofLp_sub, Prod.fst_sub, perturbedSineGordonNonlinearity_fst,
      perturbedSineGordonNonlinearity_fst, sub_self]
  have hsnd : WithLp.snd (perturbedSineGordonNonlinearity φ hφ w₁ -
      perturbedSineGordonNonlinearity φ hφ w₂) =
      (perturbedSineGordonNonlinearity φ hφ w₁).ofLp.2 -
        (perturbedSineGordonNonlinearity φ hφ w₂).ofLp.2 := by
    change (perturbedSineGordonNonlinearity φ hφ w₁ -
      perturbedSineGordonNonlinearity φ hφ w₂).ofLp.2 = _
    rw [WithLp.ofLp_sub, Prod.snd_sub]
  rw [hfst, hsnd, norm_zero, zero_pow two_ne_zero, zero_add, PiLp.norm_sq_eq_of_L2]
  have hterm : ∀ j : Fin 3,
      ‖((perturbedSineGordonNonlinearity φ hφ w₁).ofLp.2 -
        (perturbedSineGordonNonlinearity φ hφ w₂).ofLp.2) j‖ ^ 2 ≤
        ‖W1p.value ((w₁.ofLp.1 - w₂.ofLp.1) j)‖ ^ 2 := fun j ↦ by
    rw [PiLp.sub_apply, l2_norm_sq_eq_integral_sq_halfLine,
      ← integral_sq_halfLineEval_eq_norm_value_sq]
    have hint_l : Integrable
        (fun x : ℝ ↦ (((perturbedSineGordonNonlinearity φ hφ w₁).ofLp.2 j -
          (perturbedSineGordonNonlinearity φ hφ w₂).ofLp.2 j : HalfLineL2) x) ^ 2)
        (volume.restrict (Ioi 0)) := by
      have hm : MemLp (((perturbedSineGordonNonlinearity φ hφ w₁).ofLp.2 j -
          (perturbedSineGordonNonlinearity φ hφ w₂).ofLp.2 j : HalfLineL2) : ℝ → ℝ) 2
          (volume.restrict (Ioi 0)) := by
        rw [← TauCeti.W1p.coe_halfLineOpens]; exact Lp.memLp _
      exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
    refine integral_mono_ae hint_l (integrable_sq_halfLineEval _) ?_
    have hsub_coe : (((perturbedSineGordonNonlinearity φ hφ w₁).ofLp.2 j -
          (perturbedSineGordonNonlinearity φ hφ w₂).ofLp.2 j : HalfLineL2) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioi 0)]
          fun x ↦ ((perturbedSineGordonNonlinearity φ hφ w₁).ofLp.2 j : ℝ → ℝ) x -
            ((perturbedSineGordonNonlinearity φ hφ w₂).ofLp.2 j : ℝ → ℝ) x := by
      rw [← TauCeti.W1p.coe_halfLineOpens]
      exact Lp.coeFn_sub _ _
    filter_upwards [hsub_coe, perturbedSineGordonNonlinearity_snd_ae φ hφ w₁ j,
      perturbedSineGordonNonlinearity_snd_ae φ hφ w₂ j] with x hsub hs₁ hs₂
    rw [hsub, hs₁, hs₂, PiLp.sub_apply, W1p.halfLineEval_sub,
      show (Real.sin (φ j x) - Real.sin (halfLineEval (w₁.ofLp.1 j) x + φ j x)) -
          (Real.sin (φ j x) - Real.sin (halfLineEval (w₂.ofLp.1 j) x + φ j x)) =
        Real.sin (halfLineEval (w₂.ofLp.1 j) x + φ j x) -
          Real.sin (halfLineEval (w₁.ofLp.1 j) x + φ j x) by ring,
      ← sq_abs, ← sq_abs (halfLineEval (w₁.ofLp.1 j) x - _)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    calc |Real.sin (halfLineEval (w₂.ofLp.1 j) x + φ j x) -
            Real.sin (halfLineEval (w₁.ofLp.1 j) x + φ j x)|
        ≤ |(halfLineEval (w₂.ofLp.1 j) x + φ j x) -
            (halfLineEval (w₁.ofLp.1 j) x + φ j x)| := norm_sin_sub_sin_le _ _
      _ = |halfLineEval (w₁.ofLp.1 j) x - halfLineEval (w₂.ofLp.1 j) x| := by
            rw [add_sub_add_right_eq_sub, abs_sub_comm]
  calc ∑ j : Fin 3,
        ‖((perturbedSineGordonNonlinearity φ hφ w₁).ofLp.2 -
          (perturbedSineGordonNonlinearity φ hφ w₂).ofLp.2) j‖ ^ 2
      ≤ ∑ j : Fin 3, ‖W1p.value ((w₁.ofLp.1 - w₂.ofLp.1) j)‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = ‖tricrystalH1ToL2CLM (w₁.ofLp.1 - w₂.ofLp.1)‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [tricrystalH1ToL2CLM_apply]
    _ ≤ ‖w₁.ofLp.1 - w₂.ofLp.1‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_tricrystalH1ToL2CLM_le _) 2
    _ ≤ ‖w₁ - w₂‖ ^ 2 := by
        have h := norm_fst_le_energy (w₁ - w₂)
        rw [WithLp.ofLp_sub, Prod.fst_sub] at h
        exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- Quadratic Taylor bound `‖F₁(z) - Z(z)‖ ≤ (1 / 2) * ‖z‖²` in `H¹(Y) × L²(Y)` for the
perturbed sine-Gordon nonlinearity around any measurable profile `φ` (`Z` given by
`hamiltonianPotentialCLM (fun j x ↦ Real.cos (φ j x))`). -/
theorem perturbedSineGordonNonlinearity_taylor_sq (φ : Fin 3 → ℝ → ℝ)
    (hφ : ∀ j : Fin 3, AEStronglyMeasurable (φ j) (volume.restrict (Ioi 0)))
    (hcos_m : ∀ j : Fin 3,
      AEStronglyMeasurable (fun x ↦ Real.cos (φ j x)) (volume.restrict (Ioi 0)))
    (hcos_b : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |Real.cos (φ j x)| ≤ C)
    (z : TricrystalEnergySpace) :
    ‖perturbedSineGordonNonlinearity φ hφ z -
        hamiltonianPotentialCLM (fun j x ↦ Real.cos (φ j x)) hcos_m hcos_b z‖ ≤
      (1 / 2) * ‖z‖ ^ 2 := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]
  have hfst : WithLp.fst (perturbedSineGordonNonlinearity φ hφ z -
      hamiltonianPotentialCLM (fun j x ↦ Real.cos (φ j x)) hcos_m hcos_b z) = 0 := by
    change (perturbedSineGordonNonlinearity φ hφ z -
      hamiltonianPotentialCLM (fun j x ↦ Real.cos (φ j x)) hcos_m hcos_b z).ofLp.1 = 0
    rw [WithLp.ofLp_sub, Prod.fst_sub, perturbedSineGordonNonlinearity_fst,
      hamiltonianPotentialCLM_apply, WithLp.ofLp_toLp, sub_self]
  have hsnd : WithLp.snd (perturbedSineGordonNonlinearity φ hφ z -
      hamiltonianPotentialCLM (fun j x ↦ Real.cos (φ j x)) hcos_m hcos_b z) =
      (perturbedSineGordonNonlinearity φ hφ z).ofLp.2 -
        (hamiltonianPotentialCLM (fun j x ↦ Real.cos (φ j x)) hcos_m hcos_b z).ofLp.2 := by
    change (perturbedSineGordonNonlinearity φ hφ z -
      hamiltonianPotentialCLM (fun j x ↦ Real.cos (φ j x)) hcos_m hcos_b z).ofLp.2 = _
    rw [WithLp.ofLp_sub, Prod.snd_sub]
  rw [hfst, hsnd, norm_zero, zero_pow two_ne_zero, zero_add, PiLp.norm_sq_eq_of_L2]
  have hterm : ∀ j : Fin 3,
      ‖((perturbedSineGordonNonlinearity φ hφ z).ofLp.2 -
        (hamiltonianPotentialCLM (fun j x ↦ Real.cos (φ j x)) hcos_m hcos_b z).ofLp.2) j‖ ^ 2 ≤
        (1 / 4) * ‖z.ofLp.1 j‖ ^ 4 := fun j ↦ by
    rw [PiLp.sub_apply, l2_norm_sq_eq_integral_sq_halfLine]
    have hint_l : Integrable
        (fun x : ℝ ↦ (((perturbedSineGordonNonlinearity φ hφ z).ofLp.2 j -
          (hamiltonianPotentialCLM (fun j x ↦ Real.cos (φ j x)) hcos_m hcos_b z).ofLp.2 j :
            HalfLineL2) x) ^ 2)
        (volume.restrict (Ioi 0)) := by
      have hm : MemLp (((perturbedSineGordonNonlinearity φ hφ z).ofLp.2 j -
          (hamiltonianPotentialCLM (fun j x ↦ Real.cos (φ j x)) hcos_m hcos_b z).ofLp.2 j :
            HalfLineL2) : ℝ → ℝ) 2 (volume.restrict (Ioi 0)) := by
        rw [← TauCeti.W1p.coe_halfLineOpens]; exact Lp.memLp _
      exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
    have hint_r : Integrable
        (fun x : ℝ ↦ ((1 / 4) * ‖z.ofLp.1 j‖ ^ 2) * (halfLineEval (z.ofLp.1 j) x) ^ 2)
        (volume.restrict (Ioi 0)) :=
      (integrable_sq_halfLineEval (z.ofLp.1 j)).const_mul _
    have hsub_coe : (((perturbedSineGordonNonlinearity φ hφ z).ofLp.2 j -
          (hamiltonianPotentialCLM (fun j x ↦ Real.cos (φ j x)) hcos_m hcos_b z).ofLp.2 j :
            HalfLineL2) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioi 0)]
          fun x ↦ ((perturbedSineGordonNonlinearity φ hφ z).ofLp.2 j : ℝ → ℝ) x -
            ((hamiltonianPotentialCLM (fun j x ↦ Real.cos (φ j x)) hcos_m hcos_b z).ofLp.2 j :
              ℝ → ℝ) x := by
      rw [← TauCeti.W1p.coe_halfLineOpens]
      exact Lp.coeFn_sub _ _
    have hZ_ae : ((hamiltonianPotentialCLM (fun j x ↦ Real.cos (φ j x)) hcos_m hcos_b z).ofLp.2 j :
          ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
        fun x ↦ -(Real.cos (φ j x) * halfLineEval (z.ofLp.1 j) x) := by
      rw [hamiltonianPotentialCLM_apply, WithLp.ofLp_toLp, PiLp.neg_apply]
      have hneg : ((-(potentialCLM (fun j x ↦ Real.cos (φ j x)) hcos_m hcos_b
            (tricrystalH1ToL2CLM z.ofLp.1) j) : HalfLineL2) : ℝ → ℝ)
          =ᵐ[volume.restrict (Ioi 0)]
            fun x ↦ -((potentialCLM (fun j x ↦ Real.cos (φ j x)) hcos_m hcos_b
              (tricrystalH1ToL2CLM z.ofLp.1) j : HalfLineL2) x) := by
        rw [← TauCeti.W1p.coe_halfLineOpens]; exact Lp.coeFn_neg _
      have hu_ae : ((tricrystalH1ToL2CLM z.ofLp.1 j : HalfLineL2) : ℝ → ℝ)
          =ᵐ[volume.restrict (Ioi 0)] halfLineEval (z.ofLp.1 j) := by
        rw [tricrystalH1ToL2CLM_apply]; exact value_ae_eq_halfLineEval (z.ofLp.1 j)
      filter_upwards [hneg, potentialCLM_apply_ae (fun j x ↦ Real.cos (φ j x)) hcos_m hcos_b
        (tricrystalH1ToL2CLM z.ofLp.1) j, hu_ae] with x hn hp hu
      rw [hn, hp, hu]
    have hpt : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
        (((perturbedSineGordonNonlinearity φ hφ z).ofLp.2 j -
          (hamiltonianPotentialCLM (fun j x ↦ Real.cos (φ j x)) hcos_m hcos_b z).ofLp.2 j :
            HalfLineL2) x) ^ 2 ≤
          ((1 / 4) * ‖z.ofLp.1 j‖ ^ 2) * (halfLineEval (z.ofLp.1 j) x) ^ 2 := by
      filter_upwards [hsub_coe, perturbedSineGordonNonlinearity_snd_ae φ hφ z j, hZ_ae,
        ae_restrict_mem measurableSet_Ioi] with x hsub hs hZ hx
      rw [hsub, hs, hZ]
      have hid : Real.sin (φ j x) - Real.sin (halfLineEval (z.ofLp.1 j) x + φ j x) -
            -(Real.cos (φ j x) * halfLineEval (z.ofLp.1 j) x) =
          -(Real.sin (φ j x + halfLineEval (z.ofLp.1 j) x) - Real.sin (φ j x) -
            Real.cos (φ j x) * halfLineEval (z.ofLp.1 j) x) := by
        rw [add_comm (halfLineEval (z.ofLp.1 j) x) (φ j x)]; ring
      rw [hid, neg_sq, ← sq_abs]
      have htay := sin_add_sub_sin_sub_cos_mul_abs_le (φ j x) (halfLineEval (z.ofLp.1 j) x)
      have hsup : |halfLineEval (z.ofLp.1 j) x| ≤ ‖z.ofLp.1 j‖ :=
        abs_halfLineEval_le_norm (z.ofLp.1 j) (mem_Ioi.mp hx).le
      have hsup2 : (halfLineEval (z.ofLp.1 j) x) ^ 2 ≤ ‖z.ofLp.1 j‖ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsup 2
      calc |Real.sin (φ j x + halfLineEval (z.ofLp.1 j) x) - Real.sin (φ j x) -
              Real.cos (φ j x) * halfLineEval (z.ofLp.1 j) x| ^ 2
          ≤ ((1 / 2) * (halfLineEval (z.ofLp.1 j) x) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) htay 2
        _ = (1 / 4) * (halfLineEval (z.ofLp.1 j) x) ^ 2 *
              (halfLineEval (z.ofLp.1 j) x) ^ 2 := by ring
        _ ≤ (1 / 4) * ‖z.ofLp.1 j‖ ^ 2 * (halfLineEval (z.ofLp.1 j) x) ^ 2 := by gcongr
    have hint_le := integral_mono_ae hint_l hint_r hpt
    rw [integral_const_mul, integral_sq_halfLineEval_eq_norm_value_sq] at hint_le
    have hval_le : ‖W1p.value (z.ofLp.1 j)‖ ^ 2 ≤ ‖z.ofLp.1 j‖ ^ 2 := by
      rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
      linarith [sq_nonneg ‖W1p.gradient (z.ofLp.1 j)‖]
    calc ∫ x in Ioi (0 : ℝ), _ ≤ ((1 / 4) * ‖z.ofLp.1 j‖ ^ 2) * ‖W1p.value (z.ofLp.1 j)‖ ^ 2 :=
          hint_le
      _ ≤ ((1 / 4) * ‖z.ofLp.1 j‖ ^ 2) * ‖z.ofLp.1 j‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hval_le (by positivity)
      _ = (1 / 4) * ‖z.ofLp.1 j‖ ^ 4 := by ring
  have hsum4 : ∑ j : Fin 3, ‖z.ofLp.1 j‖ ^ 4 ≤ (∑ j : Fin 3, ‖z.ofLp.1 j‖ ^ 2) ^ 2 := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    nlinarith [sq_nonneg (‖z.ofLp.1 0‖ ^ 2), sq_nonneg (‖z.ofLp.1 1‖ ^ 2),
      sq_nonneg (‖z.ofLp.1 2‖ ^ 2),
      mul_nonneg (sq_nonneg ‖z.ofLp.1 0‖) (sq_nonneg ‖z.ofLp.1 1‖),
      mul_nonneg (sq_nonneg ‖z.ofLp.1 1‖) (sq_nonneg ‖z.ofLp.1 2‖),
      mul_nonneg (sq_nonneg ‖z.ofLp.1 0‖) (sq_nonneg ‖z.ofLp.1 2‖)]
  calc ∑ j : Fin 3,
        ‖((perturbedSineGordonNonlinearity φ hφ z).ofLp.2 -
          (hamiltonianPotentialCLM (fun j x ↦ Real.cos (φ j x)) hcos_m hcos_b z).ofLp.2) j‖ ^ 2
      ≤ ∑ j : Fin 3, (1 / 4) * ‖z.ofLp.1 j‖ ^ 4 := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (1 / 4) * ∑ j : Fin 3, ‖z.ofLp.1 j‖ ^ 4 := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / 4) * (∑ j : Fin 3, ‖z.ofLp.1 j‖ ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum4 (by positivity)
    _ = (1 / 4) * (‖z.ofLp.1‖ ^ 2) ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
    _ ≤ (1 / 4) * (‖z‖ ^ 2) ^ 2 := by
        gcongr
        exact norm_fst_le_energy z
    _ = ((1 / 2) * ‖z‖ ^ 2) ^ 2 := by ring

end Papers.arxiv_2104_09911

end

