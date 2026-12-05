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

public import Papers.arxiv_2104_09911.AntiKinkProfiles
public import Papers.arxiv_2104_09911.LinearCriterion
public import Papers.arxiv_2104_09911.TricrystalLaplacian

import PaperLib.Analysis.UnboundedOperator.FormPerturbation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Reducing
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.Normed.Operator.Resolvent.Spectrum
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

/-!
# Anti-Kink/Kink Operator `L_λ`, Essential Spectrum, and Half-Line Jacobi Identity

Formalization of Subsections 3.2.2–3.2.3 (Propositions `\ref{antimain}`, `\ref{anti5main}`,
`\ref{Appanti}`, Remark `\ref{antifora}`, and Erratum #3 on Proposition `\ref{antimain4}`) from
Angulo Pava & Plaza (`arXiv:2104.09911`):

1. **Operator definition & self-adjointness**: `antiKinkPotential`, `antiKinkSchrodingerOp`,
   `antiKinkSymSchrodingerOp`, self-adjointness on `L²(Y)` and `L²(Y; ℂ)`, lower semiboundedness,
   and deficiency index bound `n_+(T̃_ℂ) ≤ 1`.
2. **Essential spectrum (`Proposition \ref{antimain}`)**:
   `nonDiscreteSpectrum_antiKinkSchrodingerOp` establishing `σ_ess((L_λ)_ℂ) = [1, ∞)` via Weyl's
   theorem against `(T_λ)_ℂ + I` and exponential decay compactness on `H¹(0, ∞) → L²(0, ∞)`.
3. **Kernel (`Proposition \ref{antimain}`)**: `antiKinkSchrodinger_ker_eq_bot` for
   `λ ≠ -(π/2)(c₁ + c₂ - c₀)` and `antiKinkSchrodinger_ker_finrank_eq_two` at the threshold
   `λ = -(π/2)(c₁ + c₂ - c₀)`.
4. **Morse index `1` on `[-(π/2) c₀, 0)` & Erratum #3 (`Proposition \ref{anti5main}`,
   `Remark \ref{antifora}`, `Proposition \ref{antimain4}`)**: half-line Jacobi identity,
   nonnegativity of `T̃` for `λ ≥ -(π/2)(c₁ + c₂ - c₀)`, negative witness in `D(L_λ) ∩ C₁` for
   `λ < 0`, Morse index `1` and spectral gap on `[-(π/2) c₀, 0)`, and Erratum #3 proving `L_λ ≥ 0`,
   `0 ∉ σ((L_λ)_ℂ)`, a positive spectral lower bound, and `n(L_λ) = 0 ≠ 1` for all `λ ≥ 0`.
5. **Symmetric subspace `C₁` (`Proposition \ref{Appanti}`)**: self-adjoint reducing restriction
   `antiKinkSchrodingerC1Op` for `c₀ = c₁ = c₂ > 0`, trivial kernel for all `λ ∈ ℝ`, essential
   spectrum bound `⊆ [1, ∞)`, Morse index `1`, and isolated spectral gap for all `λ < 0`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Interval LinearPMap NNReal Topology

namespace Papers.arxiv_2104_09911

open TauCeti (Complexification W1p Wkp)
open TauCeti.W1p (halfLineOpens halfLineEval halfLineEvalCLM)
open TauCeti.Wkp (halfLineH2Deriv halfLineH2DerivL halfLineH2SecondDeriv halfLineH2SecondDerivL
  halfLineH2ToH1L halfLineH2Val halfLineH2ValueL continuousOn_halfLineH2Deriv
  continuousOn_halfLineH2Val eq_zero_of_ae_secondDeriv_eq_mul_halfLine
  gradient_ae_eq_halfLineH2Deriv hasDerivAt_halfLineH2Val integral_halfLine_sturm_green
  tendsto_halfLineH2Val_atTop)

/-! ### 0. Shared Measure, Sobolev Exponential, and Spectral Helpers -/

lemma ae_hl {P : ℝ → Prop} :
    (∀ᵐ x ∂volume.restrict (halfLineOpens : Set ℝ), P x) ↔
      (∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), P x) := by
  rw [TauCeti.W1p.coe_halfLineOpens]

lemma setInt_hl (f : ℝ → ℝ) :
    ∫ x in (halfLineOpens : Set ℝ), f x = ∫ x in Ioi (0 : ℝ), f x := by
  rw [TauCeti.W1p.coe_halfLineOpens]

lemma pmap_apply_eq_of_eq {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    {A B : E →ₗ.[R] E} (h : A = B) {v : E} (hvA : v ∈ A.domain) (hvB : v ∈ B.domain) :
    A ⟨v, hvA⟩ = B ⟨v, hvB⟩ := by
  subst h; rfl

lemma mem_complexifyL2_domain_ofReal {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : H →ₗ.[ℝ] H) {v : H} (hv : v ∈ A.domain) :
    WithLp.toLp 2 (Complexification.ofReal v) ∈ A.complexifyL2.domain := by
  rw [LinearPMap.mem_complexifyL2_domain, WithLp.ofLp_toLp, Complexification.ofReal_re,
    Complexification.ofReal_im]
  exact ⟨hv, A.domain.zero_mem⟩

lemma injective_halfLineH2ValueL : Function.Injective halfLineH2ValueL := fun u v h ↦ by
  apply Wkp.ext 2
  rw [← Wkp.value_lowerOrder_one u, ← Wkp.value_lowerOrder_one v,
    ← TauCeti.Wkp.halfLineH2ToH1L_eq_lowerOrder, ← TauCeti.Wkp.halfLineH2ToH1L_eq_lowerOrder]
  rw [TauCeti.Wkp.halfLineH2ValueL_apply, TauCeti.Wkp.halfLineH2ValueL_apply] at h
  exact congrArg W1p.value (W1p.ext_value h)

private lemma integrableOn_exp_neg_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-a * x)) (Ioi 0) volume :=
  integrableOn_exp_mul_Ioi (by linarith) 0

private lemma integral_exp_neg_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-a * x) = a⁻¹ := by
  have hd : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(a⁻¹) * Real.exp (-a * t)) (Real.exp (-a * x)) x := fun x _ ↦
    (((hasDerivAt_id' x).const_mul (-a)).exp.const_mul (-(a⁻¹))).congr_deriv
      (by field_simp [ha.ne'])
  have ht : Tendsto (fun t : ℝ ↦ -(a⁻¹) * Real.exp (-a * t)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ ↦ -a * t) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ha)).congr
        fun t ↦ (neg_mul a t).symm
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul (-(a⁻¹))
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hd (integrableOn_exp_neg_Ioi ha) ht

private lemma memLp_exp_neg (k : ℝ) (hk : 0 < k) :
    MemLp (fun x : ℝ ↦ Real.exp (-k * x)) 2 (volume.restrict (Ioi 0)) :=
  memLp_two_Ioi_of_le_const_mul_exp (C := 1) (a := k) (by fun_prop) hk zero_le_one
    fun x ↦ by rw [one_mul, abs_of_pos (Real.exp_pos _)]

private def expDecayH2 (k : ℝ) (hk : 0 < k) : HalfLineH2 :=
  mkHalfLineH2 (f := fun x ↦ Real.exp (-k * x)) (f' := fun x ↦ -k * Real.exp (-k * x))
    (f'' := fun x ↦ k ^ 2 * Real.exp (-k * x)) (by fun_prop) (by fun_prop) (by fun_prop)
    (memLp_exp_neg k hk) ((memLp_exp_neg k hk).const_mul (-k))
    ((memLp_exp_neg k hk).const_mul (k ^ 2))
    (fun x ↦ by convert ((hasDerivAt_id' x).const_mul (-k)).exp using 1; simp [mul_comm])
    (fun x ↦ by
      convert (((hasDerivAt_id' x).const_mul (-k)).exp).const_mul (-k) using 1; ring)

private lemma expDecayH2_val {k : ℝ} (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) :
    halfLineH2Val (expDecayH2 k hk) x = Real.exp (-k * x) :=
  halfLineH2Val_mkHalfLineH2 _ _ _ _ _ _ _ _ hx

private lemma expDecayH2_deriv {k : ℝ} (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) :
    halfLineH2Deriv (expDecayH2 k hk) x = -k * Real.exp (-k * x) :=
  halfLineH2Deriv_mkHalfLineH2 _ _ _ _ _ _ _ _ hx

lemma re_inner_ge_of_proj_Iio_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    {m : ℝ} (u : T.domain)
    (hP0 : (T.realSpectralPVM hT).proj (Iio m) measurableSet_Iio (u : H) = 0) :
    m * ‖(u : H)‖ ^ 2 ≤ RCLike.re ⟪(u : H), T u⟫_ℂ := by
  set P := T.realSpectralPVM hT
  have hdiag0 : (P.diag (u : H)) (Iio m) = 0 := by
    have hsq := congrArg (fun z : H ↦ ‖z‖ ^ 2) hP0
    rw [P.norm_sq_proj_apply, norm_zero, zero_pow two_ne_zero, ENNReal.toReal_eq_zero_iff] at hsq
    exact hsq.resolve_right (measure_ne_top _ _)
  have hae : ∀ᵐ t ∂(P.diag (u : H)), m ≤ t := by
    rw [ae_iff]; exact measure_mono_null (fun t (ht : ¬m ≤ t) ↦ not_le.mp ht) hdiag0
  have hint2 : Integrable (fun t : ℝ ↦ t ^ 2) (P.diag (u : H)) :=
    (LinearPMap.mem_domain_iff_integrable_sq_realSpectralPVM hT (u : H)).mp u.2
  have hint1 : Integrable (fun t : ℝ ↦ t) (P.diag (u : H)) :=
    (hint2.add (integrable_const (1 : ℝ))).mono' (by fun_prop) (Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs]; change |t| ≤ t ^ 2 + 1; nlinarith [sq_nonneg (|t| - 1), sq_abs t])
  have hre : (∫ t : ℝ, (t : ℂ) ∂(P.diag (u : H))).re = ∫ t : ℝ, t ∂(P.diag (u : H)) := by
    simpa using (Complex.reCLM.integral_comp_comm hint1.ofReal).symm
  rw [RCLike.re_to_complex, LinearPMap.inner_self_apply_eq_integral_realSpectralPVM hT u, hre]
  have hle := integral_mono_ae (integrable_const m) hint1 hae
  rwa [integral_const, smul_eq_mul, P.diag_real_univ, mul_comm] at hle

lemma hasLowerBound_of_forall_realSpectrum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {m : ℝ}
    (hspec : ∀ r : ℝ, (r : ℂ) ∈ T.spectrum → m ≤ r) : T.HasLowerBound m := fun u ↦
  re_inner_ge_of_proj_Iio_eq_zero hT u <| by
    rw [LinearPMap.realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hT measurableSet_Iio
      (disjoint_left.mpr fun r hlt hr ↦ not_lt.mpr (hspec r hr) hlt), zero_apply]

lemma exists_pos_lowerBound_of_isNonnegative_of_zero_mem_resolventSet
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {L : H →ₗ.[ℝ] H} (hSA : IsSelfAdjoint L.complexifyL2) (hnn : L.IsNonnegative)
    (hz0 : (0 : ℂ) ∈ L.complexifyL2.resolventSet) : ∃ r₀ > 0, L.HasLowerBound r₀ := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp L.complexifyL2.isOpen_resolventSet 0 hz0
  have hC_nn := complexifyL2_hasLowerBound hnn
  have hC_lb : L.complexifyL2.HasLowerBound r₀ := hasLowerBound_of_forall_realSpectrum hSA
    fun r hr ↦ by
      have hr0 := hSA.hasLowerBound_imp_bddBelow_realSpectrum hC_nn r hr
      by_contra! hlt
      have hmem : (r : ℂ) ∈ Metric.ball (0 : ℂ) r₀ := by
        simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hr0] using hlt
      exact (L.complexifyL2.mem_spectrum_iff (r : ℂ)).mp hr (hball hmem)
  refine ⟨r₀, hr₀, fun x ↦ ?_⟩
  have hxC := hC_lb ⟨WithLp.toLp 2 (Complexification.ofReal (x : H)),
    mem_complexifyL2_domain_ofReal L x.2⟩
  simpa [LinearPMap.complexifyL2_ofReal, WithLp.complexification_re_inner,
    WithLp.complexification_norm_sq_eq, real_inner_comm] using hxC

lemma hasMorseIndex_zero_of_isNonnegative {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L : H →ₗ.[ℝ] H}
    (hSA : IsSelfAdjoint L.complexifyL2) (hnn : L.IsNonnegative) :
    HasMorseIndex L.complexifyL2 hSA 0 := by
  have hC_nn : L.complexifyL2.HasLowerBound 0 := complexifyL2_hasLowerBound hnn
  have hP0 : (L.complexifyL2.realSpectralPVM hSA).proj (Iio 0) measurableSet_Iio = 0 :=
    LinearPMap.realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hSA measurableSet_Iio
      (disjoint_left.mpr fun r hr hspec ↦ (L.complexifyL2.mem_spectrum_iff (r : ℂ)).mp hspec
        (hC_nn.ofReal_mem_resolventSet hSA hr))
  have hbot : ((L.complexifyL2.realSpectralPVM hSA).proj (Iio 0) measurableSet_Iio).range = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun _ ⟨z, hz⟩ ↦ by rw [← hz, hP0]; rfl
  exact (hasMorseIndex_iff_finiteDimensional_finrank _ hSA 0).mpr
    ⟨by rw [hbot]; infer_instance, by rw [hbot, finrank_bot]⟩

lemma hasMorseIndex_one_of_neg_witness
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A B : H →ₗ.[ℝ] H} (hd : Dense (A.complexifyL2.domain : Set (WithLp 2 (Complexification H))))
    (hsym : A.IsFormalAdjoint A) (hnn : A.HasLowerBound 0)
    (hdef : A.complexifyL2.deficiencyIndexPlus ≤ (1 : Cardinal)) (hle : A ≤ B)
    (hB : IsSelfAdjoint B.complexifyL2) (hwit : ∃ w : B.domain, ⟪(w : H), B w⟫_ℝ < 0) :
    HasMorseIndex B.complexifyL2 hB 1 ∧
      ∃ lam₀ : ℝ, lam₀ < 0 ∧ (lam₀ : ℂ) ∈ B.complexifyL2.spectrum ∧
        ∀ r : ℝ, r < 0 → (r : ℂ) ∈ B.complexifyL2.spectrum → r = lam₀ := by
  have hsemi := semibounded_morse_index_le hd hsym.complexifyL2 (complexifyL2_hasLowerBound hnn)
    hdef (le_complexifyL2 hle) hB
  set P := B.complexifyL2.realSpectralPVM hB
  have : FiniteDimensional ℂ (P.proj (Iio 0) measurableSet_Iio).range := hsemi.2.1.1
  have hrk_pos : 0 < Module.finrank ℂ (P.proj (Iio 0) measurableSet_Iio).range := by
    by_contra h0
    have hbot : (P.proj (Iio 0) measurableSet_Iio).range = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
    have hP0 : ∀ z, P.proj (Iio 0) measurableSet_Iio z = 0 :=
      fun z ↦ (Submodule.eq_bot_iff _).mp hbot _ ⟨z, rfl⟩
    obtain ⟨w, hw⟩ := hwit
    have hge := re_inner_ge_of_proj_Iio_eq_zero hB
      ⟨WithLp.toLp 2 (Complexification.ofReal (w : H)), mem_complexifyL2_domain_ofReal B w.2⟩
      (hP0 _)
    have hge' : 0 ≤ ⟪(w : H), B w⟫_ℝ := by
      simpa [LinearPMap.complexifyL2_ofReal, WithLp.complexification_re_inner, real_inner_comm]
        using hge
    linarith
  have hmorse : HasMorseIndex B.complexifyL2 hB 1 :=
    (hasMorseIndex_iff_finiteDimensional_finrank _ hB 1).mpr
      ⟨hsemi.2.1.1, le_antisymm hsemi.2.1.2 hrk_pos⟩
  have hP_ne0 : P.proj (Iio 0) measurableSet_Iio ≠ 0 := fun h0 ↦ by
    have hbot : (P.proj (Iio 0) measurableSet_Iio).range = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun _ ⟨z, hz⟩ ↦ by rw [← hz, h0]; rfl
    rw [hbot, finrank_bot] at hrk_pos; exact hrk_pos.false
  have hex_lam : ∃ lam₀ : ℝ, lam₀ < 0 ∧ (lam₀ : ℂ) ∈ B.complexifyL2.spectrum := by
    by_contra hnone; push Not at hnone
    exact hP_ne0 (LinearPMap.realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hB measurableSet_Iio
      (disjoint_left.mpr hnone))
  obtain ⟨lam₀, hlam₀, hlam₀_spec⟩ := hex_lam
  have hfin := LinearPMap.finite_spectrum_inter_Iio_of_hasLowerBound hd hsym.complexifyL2
    (complexifyL2_hasLowerBound hnn) hdef (le_complexifyL2 hle) hB
  have hr_pt : ∀ r : ℝ, r < 0 → (r : ℂ) ∈ B.complexifyL2.spectrum →
      1 ≤ Module.finrank ℂ (LinearMap.ker (B.complexifyL2.smulSub (r : ℂ))) := by
    intro r hr_lt hr_spec
    have hnot_nd : (r : ℂ) ∉ B.complexifyL2.nonDiscreteSpectrum := fun hnd ↦
      Set.notMem_empty r (hsemi.1 ▸ ⟨hnd, hr_lt⟩)
    have hr_disc : (r : ℂ) ∈ B.complexifyL2.discreteSpectrum :=
      (B.complexifyL2.discreteSpectrum_union_nonDiscreteSpectrum ▸ hr_spec).resolve_right hnot_nd
    obtain ⟨v, hv0, hBv⟩ := hr_disc.2.2.1
    have : FiniteDimensional ℂ (LinearMap.ker (B.complexifyL2.smulSub (r : ℂ))) :=
      hsemi.2.2.1 r hr_lt
    have hv_mem : v ∈ LinearMap.ker (B.complexifyL2.smulSub (r : ℂ)) := by
      rw [LinearMap.mem_ker, LinearPMap.smulSub_apply, hBv, sub_self]
    have hv_ne : v ≠ 0 := fun h ↦ hv0 (congrArg Subtype.val h)
    calc (1 : ℕ) = Module.finrank ℂ (Submodule.span ℂ {v}) := (finrank_span_singleton hv_ne).symm
      _ ≤ _ := Submodule.finrank_mono (Submodule.span_le.mpr (singleton_subset_iff.mpr hv_mem))
  have hcard : hfin.1.toFinset.card ≤ 1 := calc
    hfin.1.toFinset.card = ∑ _r ∈ hfin.1.toFinset, 1 := by simp
    _ ≤ ∑ r ∈ hfin.1.toFinset, Module.finrank ℂ (LinearMap.ker (B.complexifyL2.smulSub (r : ℂ))) :=
        Finset.sum_le_sum fun r hr ↦ hr_pt r (hfin.1.mem_toFinset.mp hr).2
          (hfin.1.mem_toFinset.mp hr).1
    _ ≤ 1 := hsemi.2.2.2
  refine ⟨hmorse, lam₀, hlam₀, hlam₀_spec, fun r hr_lt hr_spec ↦ ?_⟩
  obtain ⟨a, ha⟩ := Finset.card_le_one_iff_subset_singleton.mp hcard
  exact (Finset.mem_singleton.mp (ha (hfin.1.mem_toFinset.mpr ⟨hr_spec, hr_lt⟩))).trans
    (Finset.mem_singleton.mp (ha (hfin.1.mem_toFinset.mpr ⟨hlam₀_spec, hlam₀⟩))).symm

lemma spectral_gap_of_morseIndex_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    {lam₀ : ℝ} (huniq : ∀ r : ℝ, r < 0 → (r : ℂ) ∈ T.spectrum → r = lam₀)
    (hnd0 : (0 : ℂ) ∉ T.nonDiscreteSpectrum) (hpt0 : (0 : ℂ) ∉ T.pointSpectrum) :
    ∃ r₀ > 0, T.spectrum ⊆ {(lam₀ : ℂ)} ∪ Complex.ofReal '' Ici r₀ := by
  have hz0 : (0 : ℂ) ∈ T.resolventSet := by
    by_contra h0; rw [← T.mem_spectrum_iff] at h0
    exact hpt0 (T.discreteSpectrum_subset_pointSpectrum
      ((T.discreteSpectrum_union_nonDiscreteSpectrum ▸ h0).resolve_right hnd0))
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp T.isOpen_resolventSet 0 hz0
  refine ⟨r₀, hr₀, fun z hz ↦ ?_⟩
  have hzeq : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (hT.spectrum_subset_im_eq_zero hz).symm
  rcases lt_or_ge z.re 0 with hlt | hge
  · exact Or.inl (mem_singleton_iff.mpr (by rw [← hzeq, huniq z.re hlt (hzeq ▸ hz)]))
  · refine Or.inr ⟨z.re, ?_, hzeq⟩
    rw [mem_Ici]; by_contra hlt; rw [not_le] at hlt
    exact (T.mem_spectrum_iff z).mp hz (hball (by
      rw [← hzeq, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hge]; exact hlt))

/-! ### 1. Potential, Operator `L_λ`, Self-Adjointness, and Deficiency Bound -/

/-- Linearized sine-Gordon potential `cos(φ_j(x))` around `tricrystalAntiKinkProfile c hc lam`. -/
@[expose] def antiKinkPotential (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ)
    (j : Fin 3) (x : ℝ) : ℝ :=
  Real.cos (tricrystalAntiKinkProfile c hc lam j x)

theorem antiKinkPotential_def (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ)
    (j : Fin 3) (x : ℝ) :
    antiKinkPotential c hc lam j x = Real.cos (tricrystalAntiKinkProfile c hc lam j x) := rfl

theorem antiKinkPotential_eq_cos_kinkComponent (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ)
    (j : Fin 3) (x : ℝ) :
    antiKinkPotential c hc lam j x =
      Real.cos (kinkComponent (c j) (antiKinkShiftA c hc lam j) x) := by
  rw [antiKinkPotential]
  fin_cases j <;> simp [antiKinkFirst_eq_two_pi_sub_kinkComponent,
    antiKinkOther_eq_neg_kinkComponent, Real.cos_two_pi_sub, Real.cos_neg]

theorem continuous_antiKinkPotential (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ)
    (j : Fin 3) : Continuous (antiKinkPotential c hc lam j) := by
  have heq : antiKinkPotential c hc lam j =
      fun x ↦ Real.cos (kinkComponent (c j) (antiKinkShiftA c hc lam j) x) :=
    funext (antiKinkPotential_eq_cos_kinkComponent c hc lam j)
  rw [heq]; exact Real.continuous_cos.comp (continuous_kinkComponent _ _)

theorem aestronglyMeasurable_antiKinkPotential (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ)
    (j : Fin 3) : AEStronglyMeasurable (antiKinkPotential c hc lam j) (volume.restrict (Ioi 0)) :=
  (continuous_antiKinkPotential c hc lam j).aestronglyMeasurable

theorem abs_antiKinkPotential_le_one (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ)
    (j : Fin 3) (x : ℝ) : |antiKinkPotential c hc lam j x| ≤ 1 := by
  rw [antiKinkPotential]; exact Real.abs_cos_le_one _

theorem antiKinkPotential_bound (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ) (j : Fin 3) :
    ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |antiKinkPotential c hc lam j x| ≤ C :=
  ⟨1, Eventually.of_forall (abs_antiKinkPotential_le_one c hc lam j)⟩

lemma tricrystalSchrodingerOp_eq_vadd (c : Fin 3 → ℝ) (lam : ℝ) (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C) :
    tricrystalSchrodingerOp c lam V hVm hVb =
      (potentialCLM V hVm hVb).toLinearMap +ᵥ tricrystalLaplacianExt c lam := by
  refine LinearPMap.ext ?_ fun x hx₁ _ ↦ ?_
  · rw [tricrystalSchrodingerOp_domain, LinearPMap.vadd_domain, tricrystalLaplacianExt_domain]
  · obtain ⟨u, _, rfl⟩ := (mem_tricrystalDeltaPrimeDom_iff c lam _).mp
      (tricrystalSchrodingerOp_domain c lam V hVm hVb ▸ hx₁)
    have hx_ext : tricrystalH2ToL2CLM u ∈ (tricrystalLaplacianExt c lam).domain :=
      (tricrystalLaplacianExt_domain c lam).symm ▸
        (tricrystalSchrodingerOp_domain c lam V hVm hVb ▸ hx₁)
    rw [tricrystalSchrodingerOp_apply hx₁, LinearPMap.vadd_apply, coe_coe,
      show (⟨tricrystalH2ToL2CLM u, _⟩ : (tricrystalLaplacianExt c lam).domain) =
        ⟨tricrystalH2ToL2CLM u, hx_ext⟩ from rfl,
      tricrystalLaplacianExt_apply hx_ext]

/-- Linearized anti-kink/kink Schrödinger operator `L_λ = T_λ + cos(Φ_λ)` on `D(T_λ)`. -/
def antiKinkSchrodingerOp (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ) :
    TricrystalL2 →ₗ.[ℝ] TricrystalL2 :=
  tricrystalSchrodingerOp c lam (antiKinkPotential c hc lam)
    (aestronglyMeasurable_antiKinkPotential c hc lam) (antiKinkPotential_bound c hc lam)

theorem antiKinkSchrodingerOp_def (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ) :
    antiKinkSchrodingerOp c hc lam =
      tricrystalSchrodingerOp c lam (antiKinkPotential c hc lam)
        (aestronglyMeasurable_antiKinkPotential c hc lam) (antiKinkPotential_bound c hc lam) := by
  rw [antiKinkSchrodingerOp]

theorem antiKinkSchrodingerOp_domain (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ) :
    (antiKinkSchrodingerOp c hc lam).domain = tricrystalDeltaPrimeDom c lam :=
  tricrystalSchrodingerOp_domain _ _ _ _ _

theorem antiKinkSchrodingerOp_domain_le_range_H1 (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ) :
    (antiKinkSchrodingerOp c hc lam).domain ≤ LinearMap.range tricrystalH1ToL2CLM.toLinearMap := by
  intro x hx
  rw [antiKinkSchrodingerOp_domain, mem_tricrystalDeltaPrimeDom_iff] at hx
  obtain ⟨u, _, rfl⟩ := hx
  refine ⟨tricrystalH2ToH1CLM u, ?_⟩
  ext j : 1
  rw [coe_coe, tricrystalH1ToL2CLM_apply, tricrystalH2ToH1CLM_apply, tricrystalH2ToL2CLM_apply,
    TauCeti.Wkp.halfLineH2ValueL_apply]

theorem antiKinkSchrodingerOp_apply {c : Fin 3 → ℝ} {hc : ∀ j, 0 < c j} {lam : ℝ}
    {u : TricrystalH2}
    (hx : tricrystalH2ToL2CLM u ∈ (antiKinkSchrodingerOp c hc lam).domain) :
    antiKinkSchrodingerOp c hc lam ⟨tricrystalH2ToL2CLM u, hx⟩ =
      potentialCLM (antiKinkPotential c hc lam) (aestronglyMeasurable_antiKinkPotential c hc lam)
        (antiKinkPotential_bound c hc lam) (tricrystalH2ToL2CLM u) +
        tricrystalSecondDerivCLM c u :=
  tricrystalSchrodingerOp_apply hx

/-- Minimal symmetric Schrödinger operator `T̃_λ = T + cos(Φ_λ)` on `D(T)`. -/
def antiKinkSymSchrodingerOp (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ) :
    TricrystalL2 →ₗ.[ℝ] TricrystalL2 :=
  tricrystalSymSchrodingerOp c (antiKinkPotential c hc lam)
    (aestronglyMeasurable_antiKinkPotential c hc lam) (antiKinkPotential_bound c hc lam)

theorem antiKinkSymSchrodingerOp_domain (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ) :
    (antiKinkSymSchrodingerOp c hc lam).domain = tricrystalSymDom c :=
  tricrystalSymSchrodingerOp_domain _ _ _ _

theorem antiKinkSymSchrodingerOp_apply {c : Fin 3 → ℝ} {hc : ∀ j, 0 < c j} {lam : ℝ}
    {u : TricrystalH2}
    (hx : tricrystalH2ToL2CLM u ∈ (antiKinkSymSchrodingerOp c hc lam).domain) :
    antiKinkSymSchrodingerOp c hc lam ⟨tricrystalH2ToL2CLM u, hx⟩ =
      potentialCLM (antiKinkPotential c hc lam) (aestronglyMeasurable_antiKinkPotential c hc lam)
        (antiKinkPotential_bound c hc lam) (tricrystalH2ToL2CLM u) +
        tricrystalSecondDerivCLM c u :=
  tricrystalSymSchrodingerOp_apply hx

theorem antiKinkSymSchrodingerOp_le (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ) :
    antiKinkSymSchrodingerOp c hc lam ≤ antiKinkSchrodingerOp c hc lam :=
  tricrystalSymSchrodingerOp_le_schrodingerOp c lam _ _ _

lemma isSelfAdjoint_potentialCLM (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C) :
    IsSelfAdjoint (potentialCLM V hVm hVb) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  exact ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, inner_potentialCLM]

theorem isSelfAdjoint_antiKinkSchrodingerOp (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ) :
    IsSelfAdjoint (antiKinkSchrodingerOp c hc lam) := by
  rw [antiKinkSchrodingerOp_def, tricrystalSchrodingerOp_eq_vadd]
  exact LinearPMap.isSelfAdjoint_perturb_bounded
    (isSelfAdjoint_tricrystalLaplacianExt c (fun j ↦ (hc j).ne') lam)
    (isSelfAdjoint_potentialCLM _ _ _)

theorem isSelfAdjoint_antiKinkSchrodingerOp_complexifyL2 (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j)
    (lam : ℝ) : IsSelfAdjoint (antiKinkSchrodingerOp c hc lam).complexifyL2 :=
  (LinearPMap.isSelfAdjoint_complexifyL2_iff _).mpr
    (isSelfAdjoint_antiKinkSchrodingerOp c hc lam)

theorem isFormalAdjoint_antiKinkSymSchrodingerOp (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ) :
    (antiKinkSymSchrodingerOp c hc lam).IsFormalAdjoint (antiKinkSymSchrodingerOp c hc lam) := by
  intro x y; have hle := antiKinkSymSchrodingerOp_le c hc lam
  let x' : (antiKinkSchrodingerOp c hc lam).domain := ⟨(x : TricrystalL2), hle.1 x.2⟩
  let y' : (antiKinkSchrodingerOp c hc lam).domain := ⟨(y : TricrystalL2), hle.1 y.2⟩
  rw [hle.2 (x := x) (y := x') rfl, hle.2 (x := y) (y := y') rfl]
  exact (isSelfAdjoint_antiKinkSchrodingerOp c hc lam).isFormalAdjoint x' y'

theorem dense_antiKinkSymSchrodingerOp_complexifyL2 (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j)
    (lam : ℝ) :
    Dense ((antiKinkSymSchrodingerOp c hc lam).complexifyL2.domain : Set TricrystalL2C) := by
  rw [LinearPMap.dense_domain_complexifyL2_iff, antiKinkSymSchrodingerOp_domain]
  exact dense_tricrystalSymDom c

lemma inner_potentialCLM_norm_le (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C)
    (hV1 : ∀ j x, |V j x| ≤ 1) (u : TricrystalL2) :
    |⟪u, potentialCLM V hVm hVb u⟫_ℝ| ≤ ‖u‖ ^ 2 := by
  rw [tricrystalL2_inner_eq, PiLp.norm_sq_eq_of_L2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [L2.inner_def, setInt_hl, ← real_inner_self_eq_norm_sq, L2.inner_def, setInt_hl]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae ?_ ?_ ?_)
  · rw [← TauCeti.W1p.coe_halfLineOpens]
    simpa only [RCLike.inner_apply, conj_trivial, Pi.mul_apply, mul_comm] using
      ((Lp.memLp (u j)).integrable_mul (Lp.memLp (potentialCLM V hVm hVb u j))).abs
  · rw [← TauCeti.W1p.coe_halfLineOpens]
    simpa only [RCLike.inner_apply, conj_trivial, ← Pi.mul_def] using
      (Lp.memLp (u j)).integrable_mul (Lp.memLp (u j))
  · filter_upwards [potentialCLM_apply_ae V hVm hVb u j] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx]
    rw [show (V j x * (u j : ℝ → ℝ) x) * (u j : ℝ → ℝ) x = V j x * ((u j : ℝ → ℝ) x) ^ 2 by ring,
      abs_mul, abs_of_nonneg (sq_nonneg ((u j : ℝ → ℝ) x)), ← sq]
    exact mul_le_of_le_one_left (sq_nonneg _) (hV1 j x)

theorem antiKinkSchrodingerOp_hasLowerBound (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ) :
    ∃ γ : ℝ, (antiKinkSchrodingerOp c hc lam).HasLowerBound γ := by
  have hT_lb : ∃ γ₀ : ℝ, (tricrystalLaplacianExt c lam).HasLowerBound γ₀ := by
    rcases le_or_gt 0 lam with hge | hlt
    · exact ⟨0, isNonnegative_tricrystalLaplacianExt_of_nonneg c hge⟩
    · obtain ⟨hr₀, _, hspec, _, _⟩ :=
        pointSpectrum_and_morseIndex_tricrystalLaplacianExt_of_neg c (fun j ↦ (hc j).ne') hlt
      let r₀ : ℝ := -((∑ j : Fin 3, |c j|) / lam) ^ 2
      have hC_lb : (tricrystalLaplacianExt c lam).complexifyL2.HasLowerBound r₀ := by
        refine hasLowerBound_of_forall_realSpectrum
          (isSelfAdjoint_tricrystalLaplacianExt_complexifyL2 c (fun j ↦ (hc j).ne') lam)
          fun r hr ↦ ?_
        rcases hspec ▸ hr with heq | ⟨s, hs, hsr⟩
        · exact (Complex.ofReal_injective heq).ge
        · rw [← Complex.ofReal_injective hsr]; exact hr₀.le.trans hs
      refine ⟨r₀, fun x ↦ ?_⟩
      have hxC := hC_lb ⟨WithLp.toLp 2 (Complexification.ofReal (x : TricrystalL2)),
        ofReal_mem_complexifyL2_domain x.2⟩
      simpa [LinearPMap.complexifyL2_ofReal, WithLp.complexification_re_inner,
        WithLp.complexification_norm_sq_eq, real_inner_comm] using hxC
  obtain ⟨γ₀, hγ₀⟩ := hT_lb
  refine ⟨γ₀ - 1, fun x ↦ ?_⟩
  have hx_ext : (x : TricrystalL2) ∈ (tricrystalLaplacianExt c lam).domain := by
    rw [tricrystalLaplacianExt_domain, ← antiKinkSchrodingerOp_domain c hc lam]; exact x.2
  have hT := hγ₀ ⟨(x : TricrystalL2), hx_ext⟩
  have hV := (abs_le.mp (inner_potentialCLM_norm_le (antiKinkPotential c hc lam)
    (aestronglyMeasurable_antiKinkPotential c hc lam) (antiKinkPotential_bound c hc lam)
    (abs_antiKinkPotential_le_one c hc lam) (x : TricrystalL2))).1
  have hvadd : antiKinkSchrodingerOp c hc lam =
      (potentialCLM (antiKinkPotential c hc lam) (aestronglyMeasurable_antiKinkPotential c hc lam)
        (antiKinkPotential_bound c hc lam)).toLinearMap +ᵥ tricrystalLaplacianExt c lam := by
    rw [antiKinkSchrodingerOp_def, tricrystalSchrodingerOp_eq_vadd]
  have hx_vadd : (x : TricrystalL2) ∈ ((potentialCLM (antiKinkPotential c hc lam)
      (aestronglyMeasurable_antiKinkPotential c hc lam)
      (antiKinkPotential_bound c hc lam)).toLinearMap +ᵥ
      tricrystalLaplacianExt c lam).domain :=
    (LinearPMap.vadd_domain (potentialCLM (antiKinkPotential c hc lam)
      (aestronglyMeasurable_antiKinkPotential c hc lam)
      (antiKinkPotential_bound c hc lam)).toLinearMap (tricrystalLaplacianExt c lam)).symm ▸
      hx_ext
  have hx_eq : antiKinkSchrodingerOp c hc lam x =
      potentialCLM (antiKinkPotential c hc lam) (aestronglyMeasurable_antiKinkPotential c hc lam)
        (antiKinkPotential_bound c hc lam) (x : TricrystalL2) +
        tricrystalLaplacianExt c lam ⟨(x : TricrystalL2), hx_ext⟩ := by
    rw [pmap_apply_eq_of_eq hvadd x.2 hx_vadd, LinearPMap.vadd_apply]; rfl
  rw [hx_eq, inner_add_right]
  rw [RCLike.re_to_real] at hT ⊢
  change (γ₀ - 1) * ‖(x : TricrystalL2)‖ ^ 2 ≤ _
  change γ₀ * ‖(x : TricrystalL2)‖ ^ 2 ≤ _ at hT
  linarith

lemma deficiencyIndexPlus_le_one_of_codim_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B : H →ₗ.[ℂ] H} (hd : Dense (A.domain : Set H)) (hle : A ≤ B) (hB : IsSelfAdjoint B)
    (a : B.domain)
    (hdecomp : ∀ x : B.domain, ∃ (x₀ : A.domain) (μ : ℂ), (x : H) = (x₀ : H) + μ • (a : H)) :
    A.deficiencyIndexPlus ≤ (1 : ℕ) := by
  let v : H := (-Complex.I) • (a : H) - B a
  let φ : (A.smulSub (-Complex.I)).rangeᗮ →ₗ[ℂ] ℂ :=
    { toFun := fun p ↦ ⟪v, (p : H)⟫_ℂ
      map_add' := fun _ _ ↦ inner_add_right _ _ _
      map_smul' := fun _ _ ↦ by simp }
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro p hp; rw [LinearMap.mem_ker] at hp; change ⟪v, (p : H)⟫_ℂ = 0 at hp
    have hres := hB.mem_resolventSet_of_im_ne_zero (z := -Complex.I) (by simp)
    obtain ⟨x, hx⟩ := (LinearPMap.smul_sub_bijective hres).surjective (p : H)
    dsimp only at hx; obtain ⟨x₀, μ, hx_eq⟩ := hdecomp x
    have hBx : B x = A x₀ + μ • B a := by
      let x₀' : B.domain := ⟨(x₀ : H), hle.1 x₀.2⟩
      rw [show x = x₀' + μ • a from Subtype.ext hx_eq, LinearPMap.map_add,
        LinearPMap.map_smul, hle.2 (x := x₀) (y := x₀') rfl]
    have hp_eq : (p : H) = ((-Complex.I) • (x₀ : H) - A x₀) + μ • v := by
      rw [← hx, hx_eq, hBx, smul_add, smul_sub, smul_comm (-Complex.I) μ (a : H)]; abel
    have hpp : ⟪(p : H), (p : H)⟫_ℂ = 0 := by
      nth_rw 1 [hp_eq]; rw [inner_add_left, inner_smul_left]
      have h1 : ⟪(-Complex.I) • (x₀ : H) - A x₀, (p : H)⟫_ℂ = 0 := by
        rw [← inner_conj_symm, (Submodule.mem_orthogonal' _ _).mp p.2 _
          (LinearMap.mem_range.mpr ⟨x₀, A.smulSub_apply (-Complex.I) x₀⟩), _root_.map_zero]
      rw [h1, hp, mul_zero, add_zero]
    exact Subtype.ext ((inner_self_eq_zero (𝕜 := ℂ)).mp hpp)
  rw [LinearPMap.deficiencyIndexPlus_def, LinearPMap.deficiencyPlus_eq_range_orthogonal hd]
  have : FiniteDimensional ℂ (A.smulSub (-Complex.I)).rangeᗮ :=
    Module.Finite.of_injective φ hφ_inj
  rw [← Module.finrank_eq_rank, Nat.cast_le]
  exact (LinearMap.finrank_le_finrank_of_injective hφ_inj).trans (by simp)

/-- Explicit `H²(0, ∞)` boundary-extension vector with prescribed `(c₀ v'(0+), c₀ v(0+))`. -/
def boundaryExt1D (c₀ lam : ℝ) : HalfLineH2 :=
  let g₁ := expDecayH2 1 zero_lt_one
  let g₂ := expDecayH2 2 two_pos
  c₀⁻¹ • ((lam / 3) • (g₁ + g₁ - g₂) + (g₁ - g₂))

lemma boundaryExt1D_zero {c₀ : ℝ} (hc₀ : c₀ ≠ 0) (lam : ℝ) :
    c₀ * halfLineH2Deriv (boundaryExt1D c₀ lam) 0 = 1 ∧
      c₀ * halfLineH2Val (boundaryExt1D c₀ lam) 0 = lam / 3 := by
  dsimp only [boundaryExt1D]
  rw [TauCeti.Wkp.halfLineH2Deriv_smul, TauCeti.Wkp.halfLineH2Deriv_add,
    TauCeti.Wkp.halfLineH2Deriv_smul, TauCeti.Wkp.halfLineH2Deriv_sub,
    TauCeti.Wkp.halfLineH2Deriv_sub, TauCeti.Wkp.halfLineH2Deriv_add,
    expDecayH2_deriv zero_lt_one le_rfl, expDecayH2_deriv two_pos le_rfl,
    TauCeti.Wkp.halfLineH2Val_smul, TauCeti.Wkp.halfLineH2Val_add,
    TauCeti.Wkp.halfLineH2Val_smul, TauCeti.Wkp.halfLineH2Val_sub,
    TauCeti.Wkp.halfLineH2Val_sub, TauCeti.Wkp.halfLineH2Val_add,
    expDecayH2_val zero_lt_one le_rfl, expDecayH2_val two_pos le_rfl]
  simp only [mul_zero, Real.exp_zero, mul_one]
  exact ⟨by field_simp [hc₀]; ring, by field_simp [hc₀]; ring⟩

theorem deficiencyIndexPlus_antiKinkSymSchrodingerOp_le_one (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j)
    (lam : ℝ) : (antiKinkSymSchrodingerOp c hc lam).complexifyL2.deficiencyIndexPlus ≤ (1 : ℕ) := by
  let w : TricrystalH2 := WithLp.toLp 2 fun j ↦ boundaryExt1D (c j) lam
  have hw_deriv : ∀ j, c j * halfLineH2Deriv (w j) 0 = 1 :=
    fun j ↦ (boundaryExt1D_zero (hc j).ne' lam).1
  have hw_val : ∀ j, c j * halfLineH2Val (w j) 0 = lam / 3 :=
    fun j ↦ (boundaryExt1D_zero (hc j).ne' lam).2
  have hw_dom : InTricrystalDeltaPrimeDom c lam w :=
    ⟨(hw_deriv 0).trans (hw_deriv 1).symm, (hw_deriv 1).trans (hw_deriv 2).symm, by
      simp only [Fin.sum_univ_three, hw_val, hw_deriv 0]; ring⟩
  let aL2 := tricrystalH2ToL2CLM w
  let aC : TricrystalL2C := WithLp.toLp 2 (Complexification.ofReal aL2)
  have haC_dom : aC ∈ (antiKinkSchrodingerOp c hc lam).complexifyL2.domain :=
    ofReal_mem_complexifyL2_domain ((antiKinkSchrodingerOp_domain c hc lam).symm ▸
      (mem_tricrystalDeltaPrimeDom_iff c lam _).mpr ⟨w, hw_dom, rfl⟩)
  have hreal_decomp : ∀ v ∈ tricrystalDeltaPrimeDom c lam,
      ∃ (v₀ : TricrystalL2) (t : ℝ), v₀ ∈ tricrystalSymDom c ∧ v = v₀ + t • aL2 := fun v hv ↦ by
    obtain ⟨u, hu, rfl⟩ := (mem_tricrystalDeltaPrimeDom_iff c lam v).mp hv
    let t := c 0 * halfLineH2Deriv (u 0) 0
    have hderiv_all : ∀ j : Fin 3, c j * halfLineH2Deriv (u j) 0 = t := fun j ↦ by
      fin_cases j; exacts [rfl, hu.1.symm, (hu.1.trans hu.2.1).symm]
    have hu₀_sym : InTricrystalSymDom c (u - t • w) := ⟨fun j ↦ by
      rw [PiLp.sub_apply, PiLp.smul_apply, TauCeti.Wkp.halfLineH2Deriv_sub,
        TauCeti.Wkp.halfLineH2Deriv_smul, mul_sub, hderiv_all j, mul_left_comm, hw_deriv j,
        mul_one, sub_self], by
      have hterm : ∀ j : Fin 3, c j * halfLineH2Val ((u - t • w) j) 0 =
          c j * halfLineH2Val (u j) 0 - t * (lam / 3) := fun j ↦ by
        rw [PiLp.sub_apply, PiLp.smul_apply, TauCeti.Wkp.halfLineH2Val_sub,
          TauCeti.Wkp.halfLineH2Val_smul, mul_sub, mul_left_comm, hw_val j]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        hu.2.2]
      dsimp only [t]; ring⟩
    exact ⟨tricrystalH2ToL2CLM (u - t • w), t, (mem_tricrystalSymDom_iff c _).mpr
      ⟨u - t • w, hu₀_sym, rfl⟩, by dsimp only [aL2]; rw [map_sub, map_smul, sub_add_cancel]⟩
  refine deficiencyIndexPlus_le_one_of_codim_one
    (dense_antiKinkSymSchrodingerOp_complexifyL2 c hc lam)
    (le_complexifyL2 (antiKinkSymSchrodingerOp_le c hc lam))
    (isSelfAdjoint_antiKinkSchrodingerOp_complexifyL2 c hc lam) ⟨aC, haC_dom⟩ fun x ↦ ?_
  have hx_mem := ((antiKinkSchrodingerOp c hc lam).mem_complexifyL2_domain _).mp x.2
  obtain ⟨vr, tr, hvr, hre_eq⟩ := hreal_decomp _ (antiKinkSchrodingerOp_domain c hc lam ▸ hx_mem.1)
  obtain ⟨vi, ti, hvi, him_eq⟩ := hreal_decomp _ (antiKinkSchrodingerOp_domain c hc lam ▸ hx_mem.2)
  have hx₀_mem : WithLp.toLp 2 (⟨vr, vi⟩ : Complexification TricrystalL2) ∈
      (antiKinkSymSchrodingerOp c hc lam).complexifyL2.domain :=
    (LinearPMap.mem_complexifyL2_domain _ _).mpr
      ⟨antiKinkSymSchrodingerOp_domain c hc lam ▸ hvr,
        antiKinkSymSchrodingerOp_domain c hc lam ▸ hvi⟩
  refine ⟨⟨WithLp.toLp 2 ⟨vr, vi⟩, hx₀_mem⟩, ⟨tr, ti⟩, ?_⟩
  apply WithLp.ofLp_injective 2; apply Complexification.ext <;> simpa [aC]

/-! ### 2. Essential Spectrum `σ_ess((L_λ)_ℂ) = [1, ∞)` (`Proposition \ref{antimain}`) -/

lemma memLp_potential1D (w : ℝ → ℝ)
    (hwm : AEStronglyMeasurable w (volume.restrict (Ioi 0)))
    (Cw : ℝ) (hwb : ∀ᵐ x ∂volume.restrict (Ioi 0), |w x| ≤ Cw) (g : HalfLineL2) :
    MemLp (fun x ↦ w x * (g : ℝ → ℝ) x) 2 (volume.restrict (halfLineOpens : Set ℝ)) :=
  MemLp.of_le ((Lp.memLp g).const_mul (max 0 Cw)) (hwm.mul (Lp.aestronglyMeasurable g))
    (by filter_upwards [hwb] with x hx
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (le_max_left (0 : ℝ) _)]
        exact mul_le_mul_of_nonneg_right (hx.trans (le_max_right _ _)) (abs_nonneg _))

/-- Bounded multiplication operator `g ↦ w g` on `L²(0, ∞)` for `w ∈ L^∞(0, ∞)`. -/
def potential1DCLM (w : ℝ → ℝ) (hwm : AEStronglyMeasurable w (volume.restrict (Ioi 0)))
    (Cw : ℝ) (hCw : 0 ≤ Cw) (hwb : ∀ᵐ x ∂volume.restrict (Ioi 0), |w x| ≤ Cw) :
    HalfLineL2 →L[ℝ] HalfLineL2 :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_potential1D w hwm Cw hwb g).toLp (fun x ↦ w x * (g : ℝ → ℝ) x)
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp (memLp_potential1D w hwm Cw hwb (f + g)),
          MemLp.coeFn_toLp (memLp_potential1D w hwm Cw hwb f),
          MemLp.coeFn_toLp (memLp_potential1D w hwm Cw hwb g), Lp.coeFn_add f g,
          Lp.coeFn_add ((memLp_potential1D w hwm Cw hwb f).toLp _)
            ((memLp_potential1D w hwm Cw hwb g).toLp _)] with x hfg hf hg hadd hadd2
        rw [hfg, hadd2, Pi.add_apply, hf, hg, hadd, Pi.add_apply, mul_add]
      map_smul' := fun r f ↦ Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp (memLp_potential1D w hwm Cw hwb (r • f)),
          MemLp.coeFn_toLp (memLp_potential1D w hwm Cw hwb f), Lp.coeFn_smul r f,
          Lp.coeFn_smul r ((memLp_potential1D w hwm Cw hwb f).toLp _)] with x hrf hf hsm hsm2
        rw [hrf, RingHom.id_apply, hsm2, Pi.smul_apply, hf, hsm, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]; ring }
    Cw fun g ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hCw (norm_nonneg _))).mp ?_
      rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def,
        L2.inner_def, setInt_hl, setInt_hl, ← MeasureTheory.integral_const_mul]
      refine integral_mono_ae ((Lp.memLp _).integrable_mul (Lp.memLp _))
        (((Lp.memLp g).integrable_mul (Lp.memLp g)).const_mul _) ?_
      filter_upwards [ae_hl.mp (MemLp.coeFn_toLp (memLp_potential1D w hwm Cw hwb g)), hwb] with
        x hx hwx
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      simp only [RCLike.inner_apply, conj_trivial]
      rw [hx, show (w x * (g : ℝ → ℝ) x) * (w x * (g : ℝ → ℝ) x) =
        w x ^ 2 * ((g : ℝ → ℝ) x * (g : ℝ → ℝ) x) by ring, ← sq_abs (w x)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hwx 2) (mul_self_nonneg _)

lemma potential1DCLM_apply_ae (w : ℝ → ℝ)
    (hwm : AEStronglyMeasurable w (volume.restrict (Ioi 0))) (Cw : ℝ) (hCw : 0 ≤ Cw)
    (hwb : ∀ᵐ x ∂volume.restrict (Ioi 0), |w x| ≤ Cw) (g : HalfLineL2) :
    (potential1DCLM w hwm Cw hCw hwb g : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ w x * (g : ℝ → ℝ) x := by
  rw [potential1DCLM, LinearMap.mkContinuous_apply]
  exact ae_hl.mp (MemLp.coeFn_toLp (memLp_potential1D w hwm Cw hwb g))

lemma isCompactOperator_decayMul_halfLineH1ToL2 (w : ℝ → ℝ)
    (hwm : AEStronglyMeasurable w (volume.restrict (Ioi 0)))
    (Cw : ℝ) (hCw : 0 ≤ Cw) (hwb : ∀ᵐ x ∂volume.restrict (Ioi 0), |w x| ≤ Cw)
    {C a : ℝ} (hC : 0 ≤ C) (ha : 0 < a)
    (hdec : ∀ᵐ x ∂volume.restrict (Ioi 0), |w x| ≤ C * Real.exp (-a * x)) :
    IsCompactOperator ((potential1DCLM w hwm Cw hCw hwb).comp W1p.valueL) := by
  let R : ℕ → ℝ := fun N ↦ ((N + 2 : ℕ) : ℝ)
  let V : ℕ → TopologicalSpace.Opens ℝ := fun N ↦ ⟨Ioo (R N)⁻¹ (R N), isOpen_Ioo⟩
  have hR_pos : ∀ N, 0 < R N := fun _ ↦ by positivity
  have hV_cl : ∀ N, closure (V N : Set ℝ) ⊆ (halfLineOpens : Set ℝ) := fun N x hx ↦ by
    have hsub : closure (V N : Set ℝ) ⊆ Icc (R N)⁻¹ (R N) :=
      closure_minimal Ioo_subset_Icc_self isClosed_Icc
    exact lt_of_lt_of_le (inv_pos.mpr (hR_pos N)) (hsub hx).1
  have hV_c : ∀ N, IsCompact (closure (V N : Set ℝ)) := fun N ↦
    isCompact_Icc.of_isClosed_subset isClosed_closure
      (closure_minimal Ioo_subset_Icc_self isClosed_Icc)
  have hV_le : ∀ N, V N ≤ halfLineOpens := fun N ↦ subset_closure.trans (hV_cl N)
  let ι : (N : ℕ) → Lp ℝ 2 (volume.restrict (V N : Set ℝ)) →L[ℝ] HalfLineL2 := fun N ↦
    (TauCeti.extendByZeroLpₗᵢ ℝ volume measurableSet_Ioo.nullMeasurableSet
      (hV_le N)).toContinuousLinearMap
  let M_w := (potential1DCLM w hwm Cw hCw hwb).comp W1p.valueL
  let K_of : ℕ → HalfLineH1 →L[ℝ] HalfLineL2 := fun N ↦
    ((potential1DCLM w hwm Cw hCw hwb).comp (ι N)).comp
      ((W1p.valueL (mu := volume) (Omega := V N) (p := 2)).comp (W1p.restrictL (hV_le N)))
  have hK_cpt : ∀ N, IsCompactOperator (K_of N) := fun N ↦
    (TauCeti.W1p.isCompactOperator_valueL_restrictL (hV_c N) (hV_cl N)).clm_comp
      ((potential1DCLM w hwm Cw hCw hwb).comp (ι N))
  have hbound : ∀ N, ‖M_w - K_of N‖ ≤
      Real.sqrt (Cw ^ 2 / R N + (C * Real.exp (-a * R N)) ^ 2) := fun N ↦ by
    refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    let fN := W1p.value (W1p.restrictL (hV_le N) u)
    have hfN_ae : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), x ∈ (V N : Set ℝ) →
        (fN : ℝ → ℝ) x = (W1p.value u : ℝ → ℝ) x := by
      have hres : (volume.restrict (Ioi (0 : ℝ))).restrict (V N : Set ℝ) =
          volume.restrict (V N : Set ℝ) := by
        rw [Measure.restrict_restrict (V N).isOpen.measurableSet,
          ← TauCeti.W1p.coe_halfLineOpens, inter_eq_left.mpr fun _ hx ↦ hV_le N hx]
      rw [← ae_restrict_iff' (V N).isOpen.measurableSet, hres]
      exact W1p.value_restrictL_ae (hV_le N) u
    have hiota_mem : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), x ∈ (V N : Set ℝ) →
        (ι N fN : ℝ → ℝ) x = (fN : ℝ → ℝ) x :=
      ae_hl.mp (TauCeti.ae_extendByZeroLpₗᵢ_eq_of_mem ℝ measurableSet_Ioo.nullMeasurableSet
        (hV_le N) fN)
    have hiota_nmem : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), x ∉ (V N : Set ℝ) →
        (ι N fN : ℝ → ℝ) x = 0 :=
      ae_hl.mp (TauCeti.ae_extendByZeroLpₗᵢ_eq_zero_of_notMem ℝ measurableSet_Ioo.nullMeasurableSet
        (hV_le N) fN)
    have hdiff_ae : (((M_w - K_of N) u : HalfLineL2) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
        fun x ↦ w x * (halfLineEval u x - (ι N fN : ℝ → ℝ) x) := by
      have hdv : (M_w - K_of N) u =
          potential1DCLM w hwm Cw hCw hwb (W1p.value u - ι N fN) := by
        simp only [M_w, K_of, sub_apply, comp_apply, map_sub, W1p.valueL_apply, fN]
      rw [hdv]
      filter_upwards [potential1DCLM_apply_ae w hwm Cw hCw hwb (W1p.value u - ι N fN),
        ae_hl.mp (Lp.coeFn_sub (W1p.value u) (ι N fN)), W1p.value_ae_eq_halfLineEval u] with
          x hw hs hu
      rw [hw, hs, Pi.sub_apply, hu]
    have hnorm_sq : ‖(M_w - K_of N) u‖ ^ 2 =
        ∫ x in Ioi (0 : ℝ), (((M_w - K_of N) u : HalfLineL2) x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, setInt_hl]
      simp only [RCLike.inner_apply, conj_trivial, ← sq]
    have hlhs_int : IntegrableOn (fun x ↦ (((M_w - K_of N) u : HalfLineL2) x) ^ 2)
        (Ioi 0) volume := by
      rw [IntegrableOn, ← TauCeti.W1p.coe_halfLineOpens]
      exact (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
    let g1 : ℝ → ℝ := (Ioc 0 (R N)⁻¹).indicator fun _ ↦ Cw ^ 2 * ‖u‖ ^ 2
    let g2 : ℝ → ℝ := fun x ↦ (C * Real.exp (-a * R N)) ^ 2 * (halfLineEval u x) ^ 2
    have hg1_int : IntegrableOn g1 (Ioi 0) volume :=
      ((integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const (μ := volume) (C := Cw ^ 2 * ‖u‖ ^ 2)
          (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))).integrableOn
    have hu2 : IntegrableOn (fun x ↦ (halfLineEval u x) ^ 2) (Ioi 0) volume :=
      (memLp_two_iff_integrable_sq ((Lp.memLp (W1p.value u)).ae_eq
        (W1p.value_ae_eq_halfLineEval u)).aestronglyMeasurable).mp
        ((Lp.memLp (W1p.value u)).ae_eq (W1p.value_ae_eq_halfLineEval u))
    have hg2_int : IntegrableOn g2 (Ioi 0) volume := hu2.const_mul _
    have hpt : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
        (((M_w - K_of N) u : HalfLineL2) x) ^ 2 ≤ g1 x + g2 x := by
      filter_upwards [hdiff_ae, W1p.value_ae_eq_halfLineEval u, hfN_ae, hiota_mem, hiota_nmem,
        hwb, hdec, ae_restrict_mem measurableSet_Ioi] with
          x hd hv hfN hm1 hm2 hwx hdx hx0
      rw [hd]
      by_cases hxV : x ∈ (V N : Set ℝ)
      · rw [hm1 hxV, hfN hxV, hv, sub_self, mul_zero, zero_pow two_ne_zero]
        exact add_nonneg (indicator_nonneg (fun _ _ ↦ by positivity) _) (by positivity)
      · rw [hm2 hxV, sub_zero, mul_pow]
        have hx_split : x ∈ Ioc 0 (R N)⁻¹ ∨ R N ≤ x := by
          by_contra hnot; push Not at hnot
          exact hxV ⟨lt_of_not_ge fun hle ↦ hnot.1 ⟨mem_Ioi.mp hx0, hle⟩, hnot.2⟩
        rcases hx_split with hx_lo | hx_hi
        · have hub : (halfLineEval u x) ^ 2 ≤ ‖u‖ ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (W1p.abs_halfLineEval_le_norm u (mem_Ioi.mp hx0).le) 2
          have hw2 : w x ^ 2 ≤ Cw ^ 2 := by
            rw [← sq_abs (w x)]; exact pow_le_pow_left₀ (abs_nonneg _) hwx 2
          have hle1 : w x ^ 2 * (halfLineEval u x) ^ 2 ≤ g1 x := by
            dsimp only [g1]; rw [indicator_of_mem hx_lo]
            exact mul_le_mul hw2 hub (sq_nonneg _) (sq_nonneg _)
          exact hle1.trans (le_add_of_nonneg_right (by positivity))
        · have hdec2 : w x ^ 2 ≤ (C * Real.exp (-a * R N)) ^ 2 := by
            rw [← sq_abs (w x)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hdx.trans (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by nlinarith)) hC)) 2
          have hle2 : w x ^ 2 * (halfLineEval u x) ^ 2 ≤ g2 x :=
            mul_le_mul_of_nonneg_right hdec2 (sq_nonneg _)
          exact hle2.trans (le_add_of_nonneg_left (indicator_nonneg (fun _ _ ↦ by positivity) _))
    have hle_int := (integral_mono_ae hlhs_int (hg1_int.add hg2_int) hpt).trans_eq
      (integral_add hg1_int hg2_int)
    have hg1_val : ∫ x in Ioi (0 : ℝ), g1 x = (Cw ^ 2 / R N) * ‖u‖ ^ 2 := by
      dsimp only [g1]
      rw [setIntegral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
        show Ioi (0 : ℝ) ∩ Ioc 0 (R N)⁻¹ = Ioc 0 (R N)⁻¹ from
          inter_eq_right.mpr Ioc_subset_Ioi_self,
        Real.volume_real_Ioc, sub_zero, max_eq_left (inv_nonneg.mpr (hR_pos N).le)]
      ring
    have hg2_val : ∫ x in Ioi (0 : ℝ), g2 x ≤ (C * Real.exp (-a * R N)) ^ 2 * ‖u‖ ^ 2 := by
      dsimp only [g2]; rw [MeasureTheory.integral_const_mul]
      have hnorm_val : ∫ x in Ioi (0 : ℝ), (halfLineEval u x) ^ 2 = ‖W1p.value u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, setInt_hl]
        exact integral_congr_ae ((W1p.value_ae_eq_halfLineEval u).mono fun x hx ↦ by
          dsimp only; rw [RCLike.inner_apply, conj_trivial, hx, sq])
      have hv_le : ‖W1p.value u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
        linarith [sq_nonneg ‖W1p.gradient u‖]
      rw [hnorm_val]; exact mul_le_mul_of_nonneg_left hv_le (sq_nonneg _)
    rw [hnorm_sq]; linarith
  have htend : Tendsto K_of atTop (𝓝 M_w) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ (norm_sub_rev _ _).trans_le (hbound N)) ?_
    have h1 : Tendsto (fun N : ℕ ↦ Cw ^ 2 / R N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2))
    have h2 : Tendsto (fun N : ℕ ↦ (C * Real.exp (-a * R N)) ^ 2) atTop (𝓝 0) := by
      have harg : Tendsto (fun N : ℕ ↦ -a * R N) atTop atBot := by
        refine (Filter.tendsto_neg_atTop_atBot.comp
          (((tendsto_natCast_atTop_atTop (R := ℝ)).comp
            (tendsto_add_atTop_nat 2)).const_mul_atTop ha)).congr fun N ↦ ?_
        dsimp only [Function.comp_apply, R]; ring
      simpa using (((Real.tendsto_exp_atBot.comp harg).const_mul C).pow 2)
    simpa only [add_zero, Real.sqrt_zero] using (h1.add h2).sqrt
  exact isCompactOperator_of_tendsto htend (Eventually.of_forall hK_cpt)

lemma abs_cos_kinkComponent_sub_one_le (a x : ℝ) {c : ℝ} :
    |Real.cos (kinkComponent c a x) - 1| ≤ 4 * Real.exp (a / c) * Real.exp (-(1 / c) * x) := by
  let E := Real.exp (-(x - a) / c)
  have hE : 0 < E := Real.exp_pos _
  rw [kinkComponent_def, cos_four_arctan,
    show (1 - 8 * E ^ 2 / (1 + E ^ 2) ^ 2) - 1 = -(8 * E ^ 2 / (1 + E ^ 2) ^ 2) by ring,
    abs_neg, abs_of_nonneg (by positivity)]
  have h1 : 2 * E ≤ 1 + E ^ 2 := by nlinarith [sq_nonneg (E - 1)]
  have hE_eq : E = Real.exp (a / c) * Real.exp (-(1 / c) * x) := by
    dsimp only [E]; rw [← Real.exp_add]; congr 1; ring
  calc 8 * E ^ 2 / (1 + E ^ 2) ^ 2
      = 4 * ((2 * E) / (1 + E ^ 2)) * (E / (1 + E ^ 2)) := by field_simp; ring
    _ ≤ 4 * 1 * E := by
        gcongr
        · exact (div_le_one (by positivity)).mpr h1
        · exact div_le_self hE.le (by linarith [sq_nonneg E])
    _ = 4 * Real.exp (a / c) * Real.exp (-(1 / c) * x) := by rw [hE_eq]; ring

/-- Isometric embedding of the `j`-th half-line `L²(0, ∞)` copy into `TricrystalL2`. -/
@[expose] def coordInclL2 (j : Fin 3) : HalfLineL2 →L[ℝ] TricrystalL2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ WithLp.toLp 2 fun k ↦ if k = j then f else 0
      map_add' := fun f g ↦ by
        ext k : 1; change (if k = j then f + g else 0) = (if k = j then f else 0) +
          (if k = j then g else 0)
        split_ifs <;> simp
      map_smul' := fun r f ↦ by
        ext k : 1; change (if k = j then r • f else 0) = r • (if k = j then f else 0)
        split_ifs <;> simp }
    1 fun f ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))).mp ?_
      rw [one_mul, PiLp.norm_sq_eq_of_L2]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
      have hterm : ∀ k : Fin 3, ‖if k = j then f else 0‖ ^ 2 = if k = j then ‖f‖ ^ 2 else 0 :=
        fun k ↦ by split_ifs <;> simp
      simp [hterm]

lemma coordInclL2_apply (j k : Fin 3) (f : HalfLineL2) :
    coordInclL2 j f k = if k = j then f else 0 := rfl

private lemma isCompactOperator_antiKinkPotentialSubOne_tricrystalH1ToL2 (c : Fin 3 → ℝ)
    (hc : ∀ j, 0 < c j) (lam : ℝ) :
    IsCompactOperator ((potentialCLM (fun j x ↦ antiKinkPotential c hc lam j x - 1)
      (fun j ↦ (aestronglyMeasurable_antiKinkPotential c hc lam j).sub aestronglyMeasurable_const)
      (fun j ↦ ⟨2, Eventually.of_forall fun x ↦ by
        linarith [abs_sub (antiKinkPotential c hc lam j x) 1,
          abs_antiKinkPotential_le_one c hc lam j x, abs_one (α := ℝ)]⟩)).comp
      tricrystalH1ToL2CLM) := by
  let w : Fin 3 → ℝ → ℝ := fun j x ↦ antiKinkPotential c hc lam j x - 1
  have hwm : ∀ j, AEStronglyMeasurable (w j) (volume.restrict (Ioi 0)) :=
    fun j ↦ (aestronglyMeasurable_antiKinkPotential c hc lam j).sub aestronglyMeasurable_const
  have hwb : ∀ j, ∀ᵐ x ∂volume.restrict (Ioi 0), |w j x| ≤ 2 :=
      fun j ↦ Eventually.of_forall fun x ↦ by
    dsimp only [w]; linarith [abs_sub (antiKinkPotential c hc lam j x) 1,
      abs_antiKinkPotential_le_one c hc lam j x, abs_one (α := ℝ)]
  let W := potentialCLM w hwm fun j ↦ ⟨2, hwb j⟩
  let comp : Fin 3 → TricrystalH1 →L[ℝ] TricrystalL2 := fun j ↦
    (coordInclL2 j).comp (((potential1DCLM (w j) (hwm j) 2 zero_le_two (hwb j)).comp
      W1p.valueL).comp (PiLp.proj 2 (fun _ : Fin 3 ↦ HalfLineH1) j))
  have hsum : W.comp tricrystalH1ToL2CLM = ∑ j : Fin 3, comp j := by
    ext1 u; ext j : 1; apply Lp.ext
    have hcomp_val : ∀ k : Fin 3, (comp k u j : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
        fun x ↦ if j = k then w j x * ((tricrystalH1ToL2CLM u j : HalfLineL2) : ℝ → ℝ) x else 0 :=
      fun k ↦ by
        simp only [comp, comp_apply, coordInclL2_apply]
        split_ifs with hjk
        · subst hjk
          let pj : TricrystalH1 →L[ℝ] HalfLineH1 := PiLp.proj 2 (fun _ : Fin 3 ↦ HalfLineH1) j
          filter_upwards [potential1DCLM_apply_ae (w j) (hwm j) 2 zero_le_two (hwb j)
            (W1p.valueL (pj u))] with x hx
          simpa only [W1p.valueL_apply, pj, PiLp.proj_apply, tricrystalH1ToL2CLM_apply] using hx
        · filter_upwards [ae_hl.mp (Lp.coeFn_zero ℝ 2 (volume.restrict (halfLineOpens : Set ℝ)))]
            with x hx
          rw [hx, Pi.zero_apply]
    have hsum_apply : ((∑ k : Fin 3, comp k) u j : HalfLineL2) =
        comp 0 u j + comp 1 u j + comp 2 u j := by simp [Fin.sum_univ_three, add_assoc]
    rw [comp_apply, hsum_apply]
    filter_upwards [ae_hl.mpr (potentialCLM_apply_ae w hwm _ (tricrystalH1ToL2CLM u) j),
      ae_hl.mp (Lp.coeFn_add (comp 0 u j + comp 1 u j) (comp 2 u j)),
      ae_hl.mp (Lp.coeFn_add (comp 0 u j) (comp 1 u j)),
      ae_hl.mpr (hcomp_val 0), ae_hl.mpr (hcomp_val 1), ae_hl.mpr (hcomp_val 2)] with
        x hxW ha1 ha2 hc0 hc1 hc2
    rw [hxW, ha1, Pi.add_apply, ha2, Pi.add_apply, hc0, hc1, hc2]
    fin_cases j <;> simp
  rw [hsum, Fin.sum_univ_three]
  have hcomp_cpt : ∀ j : Fin 3, IsCompactOperator (comp j) := fun j ↦ by
    have h1 := isCompactOperator_decayMul_halfLineH1ToL2 (w j) (hwm j) 2 zero_le_two (hwb j)
      (C := 4 * Real.exp (antiKinkShiftA c hc lam j / c j)) (a := 1 / c j)
      (by positivity) (div_pos one_pos (hc j)) <| Eventually.of_forall fun x ↦ by
        dsimp only [w]; rw [antiKinkPotential_eq_cos_kinkComponent]
        exact abs_cos_kinkComponent_sub_one_le (antiKinkShiftA c hc lam j) x
    exact (h1.comp_clm (PiLp.proj 2 (fun _ : Fin 3 ↦ HalfLineH1) j)).clm_comp (coordInclL2 j)
  exact ((hcomp_cpt 0).add (hcomp_cpt 1)).add (hcomp_cpt 2)

lemma isCompactOperator_complexifyL2_self {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {K : H →L[ℝ] H} (hK : IsCompactOperator K) :
    IsCompactOperator K.complexifyL2 := by
  let e := (WithLp.complexificationEquivProd H).toContinuousLinearEquiv
  let q := WithLp.prodContinuousLinearEquiv 2 ℝ H H
  let p₁ : WithLp 2 (H × H) →L[ℝ] H := ContinuousLinearMap.fst ℝ H H ∘L q.toContinuousLinearMap
  let p₂ : WithLp 2 (H × H) →L[ℝ] H := ContinuousLinearMap.snd ℝ H H ∘L q.toContinuousLinearMap
  let i₁ : H →L[ℝ] WithLp 2 (H × H) := q.symm.toContinuousLinearMap ∘L inl ℝ H H
  let i₂ : H →L[ℝ] WithLp 2 (H × H) := q.symm.toContinuousLinearMap ∘L inr ℝ H H
  let T := e.symm.toContinuousLinearMap ∘L (i₁ ∘L K ∘L p₁ + i₂ ∘L K ∘L p₂) ∘L
    e.toContinuousLinearMap
  have hT_eq : (K.complexifyL2.restrictScalars ℝ) = T := by
    ext1 z; apply WithLp.ofLp_injective 2; ext <;> simp [T, e, q, p₁, p₂, i₁, i₂]
  have hT_cpt : IsCompactOperator T :=
    ((((hK.comp_clm p₁).clm_comp i₁).add ((hK.comp_clm p₂).clm_comp i₂)).comp_clm
      e.toContinuousLinearMap).clm_comp e.symm.toContinuousLinearMap
  rw [← hT_eq] at hT_cpt; exact hT_cpt

lemma nonDiscreteSpectrum_subScalar_neg_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) :
    (A.subScalar (-1 : ℂ)).nonDiscreteSpectrum = (· + (1 : ℂ)) '' A.nonDiscreteSpectrum := by
  have hS : IsSelfAdjoint (A.subScalar (-1 : ℂ)) := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_one] using
      LinearPMap.isSelfAdjoint_subScalar_ofReal hA (-1)
  have hz1 : -Complex.I ∈ (A.subScalar (-1 : ℂ)).resolventSet :=
    hS.mem_resolventSet_of_im_ne_zero (by simp)
  have hz2 : (-Complex.I + (-1 : ℂ)) ∈ A.resolventSet :=
    hA.mem_resolventSet_of_im_ne_zero (by simp)
  have hres_eq : (A.subScalar (-1 : ℂ)).resolvent (-Complex.I) =
      A.resolvent (-Complex.I + (-1 : ℂ)) := TauCeti.LinearPMap.resolvent_subScalar hz2
  ext μ; rw [hS.mem_nonDiscreteSpectrum_iff_mem_essentialSpectrum_resolvent hz1 μ, mem_image]
  constructor
  · rintro ⟨hne, hess⟩
    refine ⟨μ - 1, (hA.mem_nonDiscreteSpectrum_iff_mem_essentialSpectrum_resolvent hz2
      (μ - 1)).mpr ⟨fun h0 ↦ hne (by linear_combination h0), ?_⟩, by ring⟩
    rwa [show (-Complex.I + (-1 : ℂ) - (μ - 1))⁻¹ = (-Complex.I - μ)⁻¹ by congr 1; ring,
      ← hres_eq]
  · rintro ⟨ν, hν, rfl⟩
    obtain ⟨hne, hess⟩ :=
      (hA.mem_nonDiscreteSpectrum_iff_mem_essentialSpectrum_resolvent hz2 ν).mp hν
    refine ⟨fun h0 ↦ hne (by linear_combination h0), ?_⟩
    rwa [hres_eq, show (-Complex.I - (ν + 1))⁻¹ = (-Complex.I + (-1 : ℂ) - ν)⁻¹ by congr 1; ring]

private lemma exists_common_resolvent_compact_diff (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j)
    (lam : ℝ) :
    ∃ (z : ℂ),
      let L_C := (antiKinkSchrodingerOp c hc lam).complexifyL2
      let T_shift := (tricrystalLaplacianExt c lam).complexifyL2.subScalar (-1 : ℂ)
      z ∈ L_C.resolventSet ∧ z ∈ T_shift.resolventSet ∧
        IsCompactOperator (L_C.resolvent z - T_shift.resolvent z) := by
  obtain ⟨γ, hγ⟩ := antiKinkSchrodingerOp_hasLowerBound c hc lam
  let α : ℝ := max 2 (max (Real.sqrt (max 0 (2 - γ))) (|lam|⁻¹ * (∑ j : Fin 3, |c j|) + 2))
  have hα_pos : 0 < α := by positivity
  have hden : lam * α + ∑ j : Fin 3, |c j| ≠ 0 := by
    by_cases hlam0 : lam = 0
    · rw [hlam0, zero_mul, zero_add]
      exact (Finset.sum_pos (fun j _ ↦ abs_pos.mpr (hc j).ne') Finset.univ_nonempty).ne'
    · have hα_ge : |lam|⁻¹ * (∑ j : Fin 3, |c j|) + 2 ≤ α :=
        (le_max_right _ _).trans (le_max_right _ _)
      have hpos : 0 < |lam| := abs_pos.mpr hlam0
      have hmul : ∑ j : Fin 3, |c j| + 2 * |lam| ≤ |lam| * α := by
        calc ∑ j : Fin 3, |c j| + 2 * |lam|
            = |lam| * (|lam|⁻¹ * (∑ j : Fin 3, |c j|) + 2) := by field_simp [hpos.ne']
          _ ≤ |lam| * α := mul_le_mul_of_nonneg_left hα_ge hpos.le
      intro h0
      have h2 := congrArg abs (eq_neg_of_add_eq_zero_left h0)
      rw [abs_mul, abs_of_pos hα_pos, abs_neg,
        abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ abs_nonneg (c j))] at h2
      linarith
  let z : ℂ := ((1 - α ^ 2 : ℝ) : ℂ)
  let L_C := (antiKinkSchrodingerOp c hc lam).complexifyL2
  let T_C := (tricrystalLaplacianExt c lam).complexifyL2
  let T_shift := T_C.subScalar (-1 : ℂ)
  have hα_sq_ge : 2 - γ ≤ α ^ 2 := by
    have h1 : Real.sqrt (max 0 (2 - γ)) ≤ α := (le_max_left _ _).trans (le_max_right _ _)
    calc 2 - γ ≤ max 0 (2 - γ) := le_max_right _ _
      _ = (Real.sqrt (max 0 (2 - γ))) ^ 2 := (Real.sq_sqrt (le_max_left _ _)).symm
      _ ≤ α ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hz_lt : 1 - α ^ 2 < γ := by linarith [hα_sq_ge]
  have hz_L : z ∈ L_C.resolventSet :=
    LinearPMap.HasLowerBound.ofReal_mem_resolventSet (complexifyL2_hasLowerBound hγ)
      (isSelfAdjoint_antiKinkSchrodingerOp_complexifyL2 c hc lam) hz_lt
  have hR_ext := isResolventAt_tricrystalLaplacianExt c (fun j ↦ (hc j).ne') lam α hα_pos hden
  have hz_eq : z + (-1 : ℂ) = ((-(α ^ 2) : ℝ) : ℂ) := by dsimp only [z]; push_cast; ring
  have hz_T : z + (-1 : ℂ) ∈ T_C.resolventSet :=
    hz_eq ▸ (isResolventAt_complexifyL2_ofReal hR_ext).mem_resolventSet
  have hz_S : z ∈ T_shift.resolventSet :=
    (TauCeti.LinearPMap.mem_resolventSet_subScalar_iff (A := T_C) (omega := (-1 : ℂ))).mpr hz_T
  let W : TricrystalL2 →L[ℝ] TricrystalL2 := potentialCLM
    (fun j x ↦ antiKinkPotential c hc lam j x - 1)
    (fun j ↦ (aestronglyMeasurable_antiKinkPotential c hc lam j).sub aestronglyMeasurable_const)
    (fun j ↦ ⟨2, Eventually.of_forall fun x ↦ by
      linarith [abs_sub (antiKinkPotential c hc lam j x) 1,
        abs_antiKinkPotential_le_one c hc lam j x, abs_one (α := ℝ)]⟩)
  have hS_res : T_shift.resolvent z =
      (-tricrystalExtResolventCLM c (fun j ↦ (hc j).ne') lam α hα_pos).complexifyL2 := by
    rw [TauCeti.LinearPMap.resolvent_subScalar hz_T, hz_eq]
    exact LinearPMap.resolvent_eq_of_isResolventAt (isResolventAt_complexifyL2_ofReal hR_ext)
  have hdiff : L_C.resolvent z - T_shift.resolvent z =
      L_C.resolvent z ∘L (W ∘L (-tricrystalExtResolventCLM c (fun j ↦ (hc j).ne') lam α
        hα_pos)).complexifyL2 := by
    have hV_eq : potentialCLM (antiKinkPotential c hc lam)
          (aestronglyMeasurable_antiKinkPotential c hc lam) (antiKinkPotential_bound c hc lam) =
        W + ContinuousLinearMap.id ℝ TricrystalL2 := by
      ext1 g; ext j : 1; apply Lp.ext
      filter_upwards [potentialCLM_apply_ae (antiKinkPotential c hc lam) _ _ g j,
        ae_hl.mp (Lp.coeFn_add (W g j) (g j)),
        potentialCLM_apply_ae (fun j x ↦ antiKinkPotential c hc lam j x - 1) _ _ g j]
          with x hx1 hadd hx2
      rw [hx1, add_apply, id_apply, PiLp.add_apply, hadd, Pi.add_apply, hx2]; ring
    have hLc : L_C = (W.complexifyL2 + ContinuousLinearMap.id ℂ TricrystalL2C).toLinearMap +ᵥ
        T_C := by
      have hL_real : antiKinkSchrodingerOp c hc lam =
          (W + ContinuousLinearMap.id ℝ TricrystalL2).toLinearMap +ᵥ
            tricrystalLaplacianExt c lam := by
        rw [antiKinkSchrodingerOp_def, tricrystalSchrodingerOp_eq_vadd, hV_eq]
      dsimp only [L_C, T_C]
      rw [hL_real, complexifyL2_vadd, ContinuousLinearMap.complexifyL2_add,
        ContinuousLinearMap.complexifyL2_id]
    ext1 y; rw [sub_apply, comp_apply, complexifyL2_comp, comp_apply, ← hS_res]
    let u := T_shift.resolvent z y
    have hu_S : u ∈ T_shift.domain := LinearPMap.resolvent_mem_domain hz_S y
    have hu_T : u ∈ T_C.domain := by rwa [LinearPMap.subScalar_domain] at hu_S
    have hu_L : u ∈ L_C.domain := by rw [hLc, LinearPMap.vadd_domain]; exact hu_T
    have hu_vadd : u ∈ ((W.complexifyL2 + ContinuousLinearMap.id ℂ TricrystalL2C).toLinearMap +ᵥ
        T_C).domain := by rw [LinearPMap.vadd_domain]; exact hu_T
    have hL_eq : L_C ⟨u, hu_L⟩ = T_shift ⟨u, hu_S⟩ + W.complexifyL2 u := by
      have hL' : L_C ⟨u, hu_L⟩ = W.complexifyL2 u + u + T_C ⟨u, hu_T⟩ := by
        rw [pmap_apply_eq_of_eq hLc hu_L hu_vadd, LinearPMap.vadd_apply, coe_coe, add_apply,
          id_apply]
      have hS' : T_shift ⟨u, hu_S⟩ = u + T_C ⟨u, hu_T⟩ := by
        rw [LinearPMap.subScalar_apply, neg_one_smul, sub_neg_eq_add, add_comm]
      rw [hL', hS']; abel
    have hsmul_u : z • u - T_shift ⟨u, hu_S⟩ = y := LinearPMap.smul_sub_apply_resolvent hz_S y
    have hres_u : L_C.resolvent z (z • u - L_C ⟨u, hu_L⟩) = u :=
      LinearPMap.resolvent_smul_sub_apply hz_L ⟨u, hu_L⟩
    rw [show z • u - L_C ⟨u, hu_L⟩ = y - W.complexifyL2 u by rw [hL_eq, ← sub_sub, hsmul_u],
      map_sub] at hres_u
    change L_C.resolvent z y - L_C.resolvent z (W.complexifyL2 u) = u at hres_u
    dsimp only [u] at hres_u ⊢
    rw [sub_eq_iff_eq_add]
    rw [sub_eq_iff_eq_add] at hres_u
    rw [hres_u, add_comm]
  let ψL2 := tricrystalH2ToL2CLM (tricrystalExtHomogH2 c (fun j ↦ (hc j).ne') α hα_pos)
  let denom := α * (lam * α + ∑ j : Fin 3, |c j|)
  let R_neu := tricrystalNeumannResolventCLM c (fun j ↦ (hc j).ne') α hα_pos
  let R_rk1 : TricrystalL2 →L[ℝ] TricrystalL2 := ((-denom⁻¹) • innerSL ℝ ψL2).smulRight ψL2
  have hK_real : IsCompactOperator (W ∘L (-tricrystalExtResolventCLM c (fun j ↦ (hc j).ne') lam α
      hα_pos)) := by
    have hdecomp : (-tricrystalExtResolventCLM c (fun j ↦ (hc j).ne') lam α hα_pos) =
        (-R_neu) + (-R_rk1) := by
      dsimp only [R_neu, R_rk1, ψL2, denom]; rw [tricrystalExtResolventCLM_eq, neg_add]
    have hneu_cpt : IsCompactOperator (W ∘L (-R_neu)) := by
      have hfac : W ∘L (-R_neu) = (W ∘L tricrystalH1ToL2CLM) ∘L
          (-(tricrystalH2ToH1CLM ∘L tricrystalNeumannResolventH2CLM c (fun j ↦ (hc j).ne') α
            hα_pos)) := by
        ext1 x; simp only [comp_apply, neg_apply, map_neg]
        congr 1; exact congrArg W (by
          have h12 : ∀ u : TricrystalH2, tricrystalH1ToL2CLM (tricrystalH2ToH1CLM u) =
              tricrystalH2ToL2CLM u := fun u ↦ by
            ext j : 1; rw [tricrystalH1ToL2CLM_apply, tricrystalH2ToH1CLM_apply,
              tricrystalH2ToL2CLM_apply, TauCeti.Wkp.halfLineH2ValueL_apply]
          rw [h12]
          exact tricrystalNeumannResolventCLM_apply _ _ _ _ x)
      rw [hfac]
      exact (isCompactOperator_antiKinkPotentialSubOne_tricrystalH1ToL2 c hc lam).comp_clm _
    have hrk1_cpt : IsCompactOperator (W ∘L (-R_rk1)) := by
      have hrange : LinearMap.range ((W ∘L (-R_rk1) : TricrystalL2 →L[ℝ] TricrystalL2) :
          TricrystalL2 →ₗ[ℝ] TricrystalL2) ≤ Submodule.span ℝ {W ψL2} := by
        rintro _ ⟨x, rfl⟩
        refine Submodule.mem_span_singleton.mpr ⟨denom⁻¹ * ⟪ψL2, x⟫_ℝ, ?_⟩
        simp only [coe_coe, comp_apply, neg_apply, R_rk1, smulRight_apply, smul_apply,
          innerSL_apply_apply, map_smul, neg_smul, neg_neg, smul_eq_mul]
      have : FiniteDimensional ℝ (Submodule.span ℝ {W ψL2}) :=
        FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _)
      have : FiniteDimensional ℝ (LinearMap.range ((W ∘L (-R_rk1) :
          TricrystalL2 →L[ℝ] TricrystalL2) : TricrystalL2 →ₗ[ℝ] TricrystalL2)) :=
        Submodule.finiteDimensional_of_le hrange
      exact (LinearMap.hasFiniteRange_iff_range.mpr
        (Module.Finite.iff_fg.mp inferInstance)).isCompactOperator
    rw [hdecomp, comp_add]; exact hneu_cpt.add hrk1_cpt
  exact ⟨z, hz_L, hz_S, hdiff ▸ (isCompactOperator_complexifyL2_self hK_real).clm_comp _⟩

/-- **Proposition `\ref{antimain}` (essential spectrum of `L_λ`)**: for every `λ : ℝ`,
`σ_ess((L_λ)_ℂ) = [1, ∞)`. -/
theorem nonDiscreteSpectrum_antiKinkSchrodingerOp (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j)
    (lam : ℝ) :
    (antiKinkSchrodingerOp c hc lam).complexifyL2.nonDiscreteSpectrum =
      Complex.ofReal '' Ici (1 : ℝ) := by
  obtain ⟨z, hz_L, hz_S, hK_C⟩ := exists_common_resolvent_compact_diff c hc lam
  have hL_SA := isSelfAdjoint_antiKinkSchrodingerOp_complexifyL2 c hc lam
  have hT_SA := isSelfAdjoint_tricrystalLaplacianExt_complexifyL2 c (fun j ↦ (hc j).ne') lam
  have hS_SA : IsSelfAdjoint ((tricrystalLaplacianExt c lam).complexifyL2.subScalar (-1 : ℂ)) := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_one] using
      LinearPMap.isSelfAdjoint_subScalar_ofReal hT_SA (-1)
  rw [hL_SA.nonDiscreteSpectrum_eq_of_isCompactOperator_resolvent_sub hS_SA hz_L hz_S hK_C,
    nonDiscreteSpectrum_subScalar_neg_one hT_SA,
    nonDiscreteSpectrum_tricrystalLaplacianExt c (fun j ↦ (hc j).ne') lam]
  ext μ; simp only [mem_image, mem_Ici]
  exact ⟨fun ⟨_, ⟨r, hr, rfl⟩, hμ⟩ ↦ ⟨r + 1, by linarith, by rw [← hμ]; push_cast; ring⟩,
    fun ⟨r, hr, hμ⟩ ↦ ⟨((r - 1 : ℝ) : ℂ), ⟨r - 1, by linarith, rfl⟩,
      by rw [← hμ]; push_cast; ring⟩⟩


/-! ### 3. Half-Line Jacobi Identity -/

theorem halfLine_jacobi_identity {c : ℝ} (hc : 0 < c) (a : ℝ) (u : HalfLineH2) :
    c ^ 2 * (kinkComponentSecondDeriv c a 0 / antiKinkDeriv c a 0) * (halfLineH2Val u 0) ^ 2 ≤
      c ^ 2 * (∫ x in Ioi (0 : ℝ), (halfLineH2Deriv u x) ^ 2) +
        ∫ x in Ioi (0 : ℝ), Real.cos (kinkComponent c a x) * (halfLineH2Val u x) ^ 2 := by
  let ψ : ℝ → ℝ := antiKinkDeriv c a
  let ψ' : ℝ → ℝ := fun x ↦ -kinkComponentSecondDeriv c a x
  let r : ℝ → ℝ := fun x ↦ ψ' x / ψ x
  have hψ_pos : ∀ x, 0 < ψ x := fun x ↦ antiKinkDeriv_pos hc a x
  have hψ_cont : Continuous ψ := (continuous_kinkComponentDeriv c a).neg
  have hψ'_cont : Continuous ψ' := (continuous_kinkComponentSecondDeriv c a).neg
  have hr_cont : Continuous r := hψ'_cont.div hψ_cont fun x ↦ (hψ_pos x).ne'
  have hr_deriv : ∀ x : ℝ,
      HasDerivAt r (Real.cos (kinkComponent c a x) / c ^ 2 - (r x) ^ 2) x := fun x ↦ by
    have h1 : HasDerivAt ψ' (Real.cos (kinkComponent c a x) * ψ x / c ^ 2) x := by
      have hk := (hasDerivAt_kinkComponentSecondDeriv hc.ne' a x).neg
      refine hk.congr_deriv ?_; dsimp only [ψ]; rw [antiKinkDeriv_def]; ring
    have h2 : HasDerivAt ψ (ψ' x) x := hasDerivAt_antiKinkDeriv hc.ne' a x
    refine (h1.div h2 (hψ_pos x).ne').congr_deriv ?_
    dsimp only [r]; field_simp [(hψ_pos x).ne', hc.ne']
  let F : ℝ → ℝ := fun x ↦ c ^ 2 * r x * (halfLineH2Val u x) ^ 2
  let f' : ℝ → ℝ := fun x ↦
    Real.cos (kinkComponent c a x) * (halfLineH2Val u x) ^ 2 -
      c ^ 2 * (r x) ^ 2 * (halfLineH2Val u x) ^ 2 +
      2 * c ^ 2 * r x * halfLineH2Val u x * halfLineH2Deriv u x
  have hF_deriv : ∀ x : ℝ, 0 < x → HasDerivAt F (f' x) x := fun x hx ↦ by
    have h1 : HasDerivAt (fun t ↦ c ^ 2 * r t)
        (c ^ 2 * (Real.cos (kinkComponent c a x) / c ^ 2 - (r x) ^ 2)) x :=
      (hr_deriv x).const_mul (c ^ 2)
    have h2 : HasDerivAt (fun t ↦ (halfLineH2Val u t) ^ 2)
        (2 * halfLineH2Val u x * halfLineH2Deriv u x) x := by
      convert (hasDerivAt_halfLineH2Val u hx).pow 2 using 1; ring
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [f']; field_simp [hc.ne']
  have hr_bd : ∀ x : ℝ, |r x| ≤ c⁻¹ := fun x ↦ by
    let E := Real.exp (-(x - a) / c)
    have hE : 0 < E := Real.exp_pos _
    have hr_eq : r x = -(1 - E ^ 2) / (c * (1 + E ^ 2)) := by
      dsimp only [r, ψ', ψ]
      rw [antiKinkDeriv_def, kinkComponentDeriv_def, kinkComponentSecondDeriv_eq]
      dsimp only [E]
      have hden : 1 + (Real.exp (-(x - a) / c)) ^ 2 ≠ 0 := by positivity
      field_simp [hc.ne', hE.ne', hden]
    rw [hr_eq, abs_div, abs_neg, abs_of_pos (by positivity : 0 < c * (1 + E ^ 2)), div_le_iff₀
      (by positivity : 0 < c * (1 + E ^ 2))]
    have h1mE : |1 - E ^ 2| ≤ 1 + E ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg E]
    calc |1 - E ^ 2| ≤ 1 + E ^ 2 := h1mE
      _ = c⁻¹ * (c * (1 + E ^ 2)) := by field_simp [hc.ne']
  have hIcc_le : ∀ b : ℝ, 0 ≤ b →
      F b - F 0 ≤ ∫ x in (0 : ℝ)..b,
        (c ^ 2 * (halfLineH2Deriv u x) ^ 2 +
          Real.cos (kinkComponent c a x) * (halfLineH2Val u x) ^ 2) := fun b hb ↦ by
    have hv : ContinuousOn (halfLineH2Val u) (Icc 0 b) :=
      (continuousOn_halfLineH2Val u).mono fun _ hx ↦ hx.1
    have hd : ContinuousOn (halfLineH2Deriv u) (Icc 0 b) :=
      (continuousOn_halfLineH2Deriv u).mono fun _ hx ↦ hx.1
    have hc1 : ContinuousOn (fun x ↦ Real.cos (kinkComponent c a x)) (Icc 0 b) :=
      (Real.continuous_cos.comp (continuous_kinkComponent c a)).continuousOn
    have hF_cont : ContinuousOn F (Icc 0 b) :=
      (continuous_const.mul hr_cont).continuousOn.mul (hv.pow 2)
    have hf'_cont : ContinuousOn f' (Icc 0 b) :=
      ((hc1.mul (hv.pow 2)).sub
        ((continuous_const.mul (hr_cont.pow 2)).continuousOn.mul (hv.pow 2))).add
        ((((continuous_const (y := 2 * c ^ 2)).mul hr_cont).continuousOn.mul hv).mul hd)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb hF_cont
      (fun x hx ↦ hF_deriv x hx.1) (hf'_cont.intervalIntegrable_of_Icc hb)
    have hg_cont : ContinuousOn (fun x ↦ c ^ 2 * (halfLineH2Deriv u x) ^ 2 +
        Real.cos (kinkComponent c a x) * (halfLineH2Val u x) ^ 2) (Icc 0 b) :=
      (continuous_const.continuousOn.mul (hd.pow 2)).add (hc1.mul (hv.pow 2))
    have hid_int : (∫ x in (0 : ℝ)..b,
        (c ^ 2 * (halfLineH2Deriv u x) ^ 2 +
          Real.cos (kinkComponent c a x) * (halfLineH2Val u x) ^ 2)) - (F b - F 0) =
        ∫ x in (0 : ℝ)..b, c ^ 2 * (halfLineH2Deriv u x - r x * halfLineH2Val u x) ^ 2 := by
      rw [← hftc, ← intervalIntegral.integral_sub (hg_cont.intervalIntegrable_of_Icc hb)
        (hf'_cont.intervalIntegrable_of_Icc hb)]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp only [f']; ring
    have hnn_int : 0 ≤ ∫ x in (0 : ℝ)..b,
        c ^ 2 * (halfLineH2Deriv u x - r x * halfLineH2Val u x) ^ 2 :=
      intervalIntegral.integral_nonneg hb fun x _ ↦ mul_nonneg (sq_nonneg c) (sq_nonneg _)
    linarith
  have hu_val_int : IntegrableOn (fun x ↦ (halfLineH2Val u x) ^ 2) (Ioi 0) volume := by
    have hm : MemLp (halfLineH2Val u) 2 (volume.restrict (Ioi 0)) := by
      have hv := TauCeti.Wkp.value_ae_eq_halfLineH2Val u
      have h1 : MemLp (Wkp.value 2 u : ℝ → ℝ) 2 (volume.restrict (Ioi 0)) := by
        rw [← TauCeti.W1p.coe_halfLineOpens]; exact Lp.memLp (Wkp.value 2 u)
      exact h1.ae_eq hv
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
  have hu_deriv_int : IntegrableOn (fun x ↦ (halfLineH2Deriv u x) ^ 2) (Ioi 0) volume := by
    have hm : MemLp (halfLineH2Deriv u) 2 (volume.restrict (Ioi 0)) := by
      have hg := gradient_ae_eq_halfLineH2Deriv u
      have h1 : MemLp (halfLineH2DerivL u : ℝ → ℝ) 2 (volume.restrict (Ioi 0)) := by
        rw [← TauCeti.W1p.coe_halfLineOpens]; exact Lp.memLp (halfLineH2DerivL u)
      exact h1.ae_eq hg
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
  have hcos_int : IntegrableOn (fun x ↦ Real.cos (kinkComponent c a x) * (halfLineH2Val u x) ^ 2)
      (Ioi 0) volume :=
    hu_val_int.mono'
      ((Real.continuous_cos.comp (continuous_kinkComponent c a)).aestronglyMeasurable.mul
        hu_val_int.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (halfLineH2Val u x))]
        exact mul_le_of_le_one_left (sq_nonneg _) (Real.abs_cos_le_one _))
  have hsum_int : IntegrableOn (fun x ↦ c ^ 2 * (halfLineH2Deriv u x) ^ 2 +
      Real.cos (kinkComponent c a x) * (halfLineH2Val u x) ^ 2) (Ioi 0) volume :=
    (hu_deriv_int.const_mul (c ^ 2)).add hcos_int
  have hF_tend : Tendsto (fun b ↦ F b - F 0) atTop (𝓝 (-F 0)) := by
    have hF0 : Tendsto F atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun b ↦ c * (halfLineH2Val u b) ^ 2)
        (Eventually.of_forall fun b ↦ ?_) ?_
      · dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg c),
          abs_of_nonneg (sq_nonneg (halfLineH2Val u b))]
        calc c ^ 2 * |r b| * (halfLineH2Val u b) ^ 2
            ≤ c ^ 2 * c⁻¹ * (halfLineH2Val u b) ^ 2 := by gcongr; exact hr_bd b
          _ = c * (halfLineH2Val u b) ^ 2 := by field_simp [hc.ne']
      · simpa only [pow_two, mul_zero] using
          ((tendsto_halfLineH2Val_atTop u).pow 2).const_mul c
    simpa only [zero_sub] using hF0.sub tendsto_const_nhds
  have hI_tend : Tendsto (fun b ↦ ∫ x in (0 : ℝ)..b,
      (c ^ 2 * (halfLineH2Deriv u x) ^ 2 +
        Real.cos (kinkComponent c a x) * (halfLineH2Val u x) ^ 2)) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), (c ^ 2 * (halfLineH2Deriv u x) ^ 2 +
        Real.cos (kinkComponent c a x) * (halfLineH2Val u x) ^ 2))) :=
    intervalIntegral_tendsto_integral_Ioi 0 hsum_int tendsto_id
  have hle := le_of_tendsto_of_tendsto hF_tend hI_tend
    (Eventually.mono (eventually_ge_atTop (0 : ℝ)) hIcc_le)
  rw [integral_add (hu_deriv_int.const_mul (c ^ 2)) hcos_int,
    MeasureTheory.integral_const_mul] at hle
  have hF0_eq : -F 0 = c ^ 2 * (kinkComponentSecondDeriv c a 0 / antiKinkDeriv c a 0) *
      (halfLineH2Val u 0) ^ 2 := by
    dsimp only [F, r, ψ', ψ]; ring
  linarith

end Papers.arxiv_2104_09911

end
