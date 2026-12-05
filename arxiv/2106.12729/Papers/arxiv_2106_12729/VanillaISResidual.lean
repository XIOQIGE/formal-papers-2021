module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaiwei Chen, Siva Theja Maguluri, Sanjay
   Shakkottai, Karthikeyan Shanmugam, "Finite-Sample Analysis of Off-Policy TD-Learning via
   Generalized Bellman Operators", arXiv:2106.12729 (v1), https://arxiv.org/abs/2106.12729.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12729.VanillaIS

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Vanilla IS $L^2(\pi_b)$ Residual and Markov Mixing-Bias Bounds

Section 3.1 and Appendix C.1 of `arXiv:2106.12729v1`
(*Finite-Sample Analysis of Off-Policy TD-Learning via Generalized Bellman Operators*), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
* `vanillaIS_resL2`: weighted-$\ell_p$ $L^2$-residual bound for `saUpdateOp` at `xStar` using the
  martingale product identity `𝔼[∏ ρ_t] = 1` (`integral_prod_vanillaISC_eq_one`) and Cauchy–Schwarz
  to keep only `(γ * rmax)^n` (instead of `f(γ rmax)`).
* `vanillaIS_hMix`: Markovian window-chain mixing-bias bound eliminating the exponential prefactor
  from the `Q = 0` term via exact prefix cancellation under `windowChainMatrix^τ - κ_Y`.
-/

public section

namespace Papers.arxiv_2106_12729

open scoped BigOperators Matrix ENNReal
open Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### 1. Integral Cauchy–Schwarz and Finite-Sum Helpers -/

section ResidualHelpers

private lemma abs_integral_mul_le_sqrt_mul_sqrt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Prob : Measure Ω} {f g : Ω → ℝ}
    (hf_int : Integrable (fun ω ↦ f ω ^ 2) Prob) (hg_int : Integrable (fun ω ↦ g ω ^ 2) Prob)
    (hfg_int : Integrable (fun ω ↦ f ω * g ω) Prob) :
    |∫ ω, f ω * g ω ∂Prob| ≤
      Real.sqrt (∫ ω, f ω ^ 2 ∂Prob) * Real.sqrt (∫ ω, g ω ^ 2 ∂Prob) := by
  set A := ∫ ω, f ω ^ 2 ∂Prob; set B := ∫ ω, f ω * g ω ∂Prob; set C := ∫ ω, g ω ^ 2 ∂Prob
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad (t : ℝ) : 0 ≤ A - 2 * t * B + t ^ 2 * C := by
    have hnn : 0 ≤ ∫ ω, (f ω - t * g ω) ^ 2 ∂Prob := integral_nonneg fun _ ↦ sq_nonneg _
    have h1 := integral_add (f := fun ω ↦ f ω ^ 2 - 2 * t * (f ω * g ω))
      (g := fun ω ↦ t ^ 2 * g ω ^ 2) (hf_int.sub (hfg_int.const_mul (2 * t)))
      (hg_int.const_mul (t ^ 2))
    have h2 := integral_sub (f := fun ω ↦ f ω ^ 2) (g := fun ω ↦ 2 * t * (f ω * g ω))
      hf_int (hfg_int.const_mul (2 * t))
    simp only [integral_const_mul] at h1 h2
    rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦
        show (f _ - t * g _) ^ 2 = (f _ ^ 2 - 2 * t * (f _ * g _)) + t ^ 2 * g _ ^ 2 by ring),
      h1, h2] at hnn; linarith
  have hBsq : B ^ 2 ≤ A * C := by
    by_cases hC0 : C = 0
    · have hB0 : B = 0 := by
        by_contra hBne; have := hquad ((A + 1) / (2 * B))
        rw [hC0, mul_zero, add_zero, show 2 * ((A + 1) / (2 * B)) * B = A + 1 by
          field_simp [hBne]] at this; linarith
      rw [hB0, hC0]; norm_num
    · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      have hm := hquad (B / C)
      rw [show A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C by
        field_simp [hCpos.ne']; ring, sub_nonneg, div_le_iff₀ hCpos] at hm; linarith
  exact (Real.sqrt_sq_eq_abs B).symm.trans_le
    ((Real.sqrt_le_sqrt hBsq).trans_eq (Real.sqrt_mul hA C))

/-- Jensen's inequality `∫ f ≤ sqrt (∫ f^2)` on a probability space. -/
lemma vanillaIS_integral_le_sqrt_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Prob : Measure Ω} [IsProbabilityMeasure Prob] {f : Ω → ℝ}
    (hf1 : Integrable f Prob) (hf2 : Integrable (fun ξ ↦ f ξ ^ 2) Prob) :
    ∫ ξ, f ξ ∂Prob ≤ Real.sqrt (∫ ξ, f ξ ^ 2 ∂Prob) := by
  have h := abs_integral_mul_le_sqrt_mul_sqrt (g := fun _ : Ω ↦ (1 : ℝ)) hf2
    (integrable_const _) (by simpa using hf1)
  simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul, Real.sqrt_one] at h
  exact (le_abs_self _).trans h

private lemma integral_const_add_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Prob : Measure Ω} [IsProbabilityMeasure Prob] {C : ℝ} (hC : 0 ≤ C) {f : Ω → ℝ}
    (hf1 : Integrable f Prob) (hf2 : Integrable (fun ξ ↦ f ξ ^ 2) Prob) :
    ∫ ξ, (C + f ξ) ^ 2 ∂Prob ≤ (C + Real.sqrt (∫ ξ, f ξ ^ 2 ∂Prob)) ^ 2 := by
  have h1 := integral_add (f := fun ξ ↦ C ^ 2 + 2 * C * f ξ) (g := fun ξ ↦ f ξ ^ 2)
    ((integrable_const (C ^ 2)).add (hf1.const_mul (2 * C))) hf2
  have h2 := integral_add (f := fun _ : Ω ↦ C ^ 2) (g := fun ξ ↦ 2 * C * f ξ)
    (integrable_const (C ^ 2)) (hf1.const_mul (2 * C))
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at h1 h2
  rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦
      show (C + f _) ^ 2 = (C ^ 2 + 2 * C * f _) + f _ ^ 2 by ring), h1, h2, add_sq,
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  nlinarith [vanillaIS_integral_le_sqrt_integral_sq hf1 hf2]

private lemma integral_finsetSum {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {Prob : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) Prob) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) Prob ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂Prob = ∑ i ∈ s, ∫ ω, f i ω ∂Prob := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      obtain ⟨hi_int, hi_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have ha_int := hf a (Finset.mem_insert_self a t); simp_rw [Finset.sum_insert ha]
      exact ⟨ha_int.add hi_int, (integral_add ha_int hi_int).trans (congrArg _ hi_eq)⟩

private lemma integrable_bounded_meas {Ω : Type*} {mΩ : MeasurableSpace Ω} {Prob : Measure Ω}
    [IsProbabilityMeasure Prob] {f : Ω → ℝ} (hm : Measurable f) {B : ℝ}
    (hb : ∀ ω, |f ω| ≤ B) : Integrable f Prob :=
  Integrable.of_bound hm.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hb ω))

private lemma fSum_sqrt_le_div_one_sub {γ r : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hr : 1 ≤ r)
    (n : ℕ) : fSum n (γ * Real.sqrt r) ≤ (4 / (1 - γ)) * ((γ * r) ^ n + 1) := by
  set x := γ * Real.sqrt r; set y := γ * r
  have hr_nn : 0 ≤ r := zero_le_one.trans hr
  have hx_nn : 0 ≤ x := mul_nonneg hγ.1.le (Real.sqrt_nonneg r)
  have hy_nn : 0 ≤ y := mul_nonneg hγ.1.le hr_nn
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hsγ_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ.1
  have hsγ_lt1 : Real.sqrt γ < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hγ.2)
  have hx_sq : x ^ 2 = γ * y := by dsimp only [x, y]; rw [mul_pow, Real.sq_sqrt hr_nn]; ring
  rcases le_or_gt y (1 / Real.sqrt γ) with hy1 | hy1
  · let u := Real.sqrt (Real.sqrt γ)
    have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
    have hu_lt1 : u < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hsγ_lt1)
    have hx_le_u : x ≤ u := by
      have hsq : x ^ 2 ≤ u ^ 2 := (hx_sq ▸ mul_le_mul_of_nonneg_left hy1 hγ.1.le).trans_eq
        (by rw [mul_one_div, div_eq_iff hsγ_pos.ne', Real.sq_sqrt hsγ_pos.le,
          Real.mul_self_sqrt hγ.1.le])
      nlinarith [sq_nonneg x, sq_nonneg u]
    have hfac : 1 - γ = (1 - u) * ((1 + u) * (1 + Real.sqrt γ)) := by
      have hu4 : u ^ 4 = γ := by
        rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, Real.sq_sqrt hsγ_pos.le, Real.sq_sqrt hγ.1.le]
      nth_rw 1 [← hu4]
      rw [show 1 - u ^ 4 = (1 - u) * ((1 + u) * (1 + u ^ 2)) by ring, Real.sq_sqrt hsγ_pos.le]
    have h1u : 1 / (1 - u) ≤ 4 / (1 - γ) := by
      rw [div_le_div_iff₀ (sub_pos.mpr hu_lt1) h1γ_pos, hfac, one_mul]
      nlinarith [sub_pos.mpr hu_lt1, show (1 + u) * (1 + Real.sqrt γ) ≤ 4 by
        nlinarith [hu_nn, hu_lt1, hsγ_lt1]]
    exact ((((fSum_mono n hx_nn hx_le_u).trans_eq (fSum_eq_div n hu_lt1.ne)).trans
      (div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hu_nn n))
        (sub_pos.mpr hu_lt1).le)).trans h1u).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (pow_nonneg hy_nn n)))
  · rcases le_or_gt y (1 / γ) with hy2 | hy2
    · have hx_le1 : x ≤ 1 := by
        nlinarith [sq_nonneg x,
          (hx_sq ▸ mul_le_mul_of_nonneg_left hy2 hγ.1.le).trans_eq (mul_one_div_cancel hγ.1.ne')]
      have hy_lb : 1 + (1 - γ) / 2 ≤ y := by
        have h1γ_sq : 1 - γ = (1 - Real.sqrt γ) * (1 + Real.sqrt γ) := by
          rw [show (1 - Real.sqrt γ) * (1 + Real.sqrt γ) = 1 - (Real.sqrt γ) ^ 2 by ring,
            Real.sq_sqrt hγ.1.le]
        have h2 : 1 - Real.sqrt γ ≤ 1 / Real.sqrt γ - 1 := by
          rw [le_sub_iff_add_le, le_div_iff₀ hsγ_pos]
          nlinarith [sq_nonneg (1 - Real.sqrt γ), Real.sq_sqrt hγ.1.le]
        linarith [show (1 - γ) / 2 ≤ 1 - Real.sqrt γ by rw [h1γ_sq]; nlinarith [hsγ_lt1]]
      have hbern : 1 + (n : ℝ) * ((1 - γ) / 2) ≤ y ^ n :=
        (one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ (1 - γ) / 2) n).trans
          (pow_le_pow_left₀ (by linarith) hy_lb n)
      have hn_le : (n : ℝ) ≤ (2 / (1 - γ)) * y ^ n := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h1γ_pos]; linarith
      exact ((fSum_mono n hx_nn hx_le1).trans_eq (fSum_one n)).trans (hn_le.trans
        (mul_le_mul (div_le_div_of_nonneg_right (by norm_num) h1γ_pos.le) (by linarith)
          (pow_nonneg hy_nn n) (by positivity)))
    · have hx2_gt : (1 : ℝ) ^ 2 < x ^ 2 := by
        rw [hx_sq]; calc (1 : ℝ) ^ 2 = γ * (1 / γ) := by field_simp [hγ.1.ne']
          _ < γ * y := mul_lt_mul_of_pos_left hy2 hγ.1
      have hx_gt1 : 1 < x := by nlinarith [hx_nn]
      have hf_le : fSum n x ≤ (n : ℝ) * x ^ n := by
        rw [fSum_def]; simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum
          (s := Finset.range n) (f := fun i ↦ x ^ i) (g := fun _ ↦ x ^ n)
          fun i hi ↦ pow_le_pow_right₀ hx_gt1.le (Finset.mem_range.mp hi).le
      have hy_ge : x / γ ≤ y := by
        rw [← (by rw [hx_sq]; field_simp [hγ.1.ne'] : x ^ 2 / γ = y)]
        exact div_le_div_of_nonneg_right (by nlinarith [hx_nn, hx_gt1]) hγ.1.le
      have hbern : (n : ℝ) * (1 - γ) ≤ (1 / γ) ^ n := (by linarith :
        (n : ℝ) * (1 - γ) ≤ 1 + (n : ℝ) * (1 - γ)).trans ((one_add_mul_le_pow (by linarith :
          (-2 : ℝ) ≤ 1 - γ) n).trans (pow_le_pow_left₀ (by linarith)
          (by rw [le_div_iff₀ hγ.1]; nlinarith [hγ.1, hγ.2]) n))
      have hmul : (n : ℝ) * (1 - γ) * x ^ n ≤ y ^ n :=
        ((mul_le_mul_of_nonneg_right hbern (pow_nonneg hx_nn n)).trans_eq
          (by rw [← mul_pow]; ring_nf)).trans (pow_le_pow_left₀ (div_nonneg hx_nn hγ.1.le) hy_ge n)
      exact hf_le.trans (((le_div_iff₀ h1γ_pos).mpr (by linarith [hmul])).trans (by
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right h1γ_pos]
        nlinarith [pow_nonneg hy_nn n]))

end ResidualHelpers

/-! ### 2. $L^2(\pi_b)$ Residual and Markov Mixing-Bias Bounds -/

section ResidualAndMix

private lemma sum_stateActionMatrix_mul_vanillaISC {S A : Type*} [Fintype S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {π πb : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hπb_pos : ∀ s a, 0 < πb s a) (u : S × A) :
    ∑ z : S × A, stateActionMatrix P πb u z * vanillaISC π πb z.1 z.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [stateActionMatrix_apply, vanillaISC_apply, mul_assoc,
    mul_div_cancel₀ _ (hπb_pos _ _).ne', ← Finset.mul_sum, hπ.row_sum, mul_one]
  exact hP.sum_eq_one u.1 u.2

private lemma prod_vanillaISC_measurable_adapted {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ℱ : Filtration ℕ mΩ} {SA : ℕ → Ω → S × A} (hSA : Adapted ℱ SA)
    (π πb : Matrix S A ℝ) (j : ℕ) :
    ∀ k : ℕ, Measurable[ℱ (j + k)] (fun ω ↦
      ∏ t : Fin k, vanillaISC π πb (SA (j + t.1 + 1) ω).1 (SA (j + t.1 + 1) ω).2)
  | 0 => by simp only [Fin.prod_univ_zero]; exact measurable_const
  | k + 1 => by
      have hprod : (fun ω ↦ ∏ t : Fin (k + 1),
          vanillaISC π πb (SA (j + t.1 + 1) ω).1 (SA (j + t.1 + 1) ω).2) = fun ω ↦ (∏ t : Fin k,
            vanillaISC π πb (SA (j + t.1 + 1) ω).1 (SA (j + t.1 + 1) ω).2) *
            vanillaISC π πb (SA (j + k + 1) ω).1 (SA (j + k + 1) ω).2 := by
        ext ω; rw [Fin.prod_univ_castSucc]; rfl
      rw [hprod]; exact ((prod_vanillaISC_measurable_adapted hSA π πb j k).mono (ℱ.mono (by omega))
        le_rfl).mul ((Measurable.of_discrete (f := fun sa : S × A ↦
          vanillaISC π πb sa.1 sa.2)).comp (hSA (j + k + 1)))

private lemma integral_prod_vanillaISC_eq_one {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {π πb : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb) (hπb_pos : ∀ s a, 0 < πb s a)
    {SA : ℕ → Ω → S × A} (hSA : IsMarkovChain ℱ SA (stochasticMatrixKernel (stateActionMatrix P πb)
      (isStochasticMatrix_stateActionMatrix hP hπb).nonneg
      (isStochasticMatrix_stateActionMatrix hP hπb).row_sum) Prob) (j : ℕ) :
    ∀ k : ℕ, ∫ ω, (∏ t : Fin k,
      vanillaISC π πb (SA (j + t.1 + 1) ω).1 (SA (j + t.1 + 1) ω).2) ∂Prob = 1
  | 0 => by simp
  | k + 1 => by
      let Z : Ω → ℝ := fun ω ↦ ∏ t : Fin k,
        vanillaISC π πb (SA (j + t.1 + 1) ω).1 (SA (j + t.1 + 1) ω).2
      let f : Ω → ℝ := fun ω ↦ vanillaISC π πb (SA (j + k + 1) ω).1 (SA (j + k + 1) ω).2
      have hZ_eq : (fun ω ↦ ∏ t : Fin (k + 1),
          vanillaISC π πb (SA (j + t.1 + 1) ω).1 (SA (j + t.1 + 1) ω).2) = Z * f := by
        ext ω; rw [Fin.prod_univ_castSucc, Pi.mul_apply]; rfl
      let rmax := ratioMax (vanillaISC π πb)
      have hρ_nn : ∀ sa : S × A, 0 ≤ vanillaISC π πb sa.1 sa.2 := fun sa ↦ by
        rw [vanillaISC_apply]; exact div_nonneg (hπ.nonneg sa.1 sa.2) (hπb.nonneg sa.1 sa.2)
      have hρ_le : ∀ sa : S × A, vanillaISC π πb sa.1 sa.2 ≤ rmax := fun sa ↦ le_ratioMax _ _ _
      have hZ_meas : Measurable[ℱ (j + k)] Z :=
        prod_vanillaISC_measurable_adapted hSA.adapted π πb j k
      have hf_meas : Measurable f := (Measurable.of_discrete (f := fun sa : S × A ↦
        vanillaISC π πb sa.1 sa.2)).comp ((hSA.adapted (j + k + 1)).mono (ℱ.le _) le_rfl)
      have hf_int : Integrable f Prob := integrable_bounded_meas hf_meas fun ω ↦ by
        rw [abs_of_nonneg (hρ_nn _)]; exact hρ_le _
      have hZf_int : Integrable (Z * f) Prob := integrable_bounded_meas
        ((hZ_meas.mono (ℱ.le _) le_rfl).mul hf_meas) fun ω ↦ by
        rw [Pi.mul_apply, abs_of_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hρ_nn _)
          (hρ_nn _))]
        exact (mul_le_mul ((Finset.prod_le_prod₀ (fun _ _ ↦ hρ_nn _) (fun _ _ ↦ hρ_le _)).trans_eq
          (by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl))
          (hρ_le _) (hρ_nn _) (pow_nonneg (ratioMax_nonneg fun s a ↦ hρ_nn (s, a))
          k)).trans_eq (pow_succ rmax k).symm
      have hpull := condExp_mul_of_stronglyMeasurable_left hZ_meas.stronglyMeasurable hZf_int hf_int
      have hce := hSA.condExp_eq (j + k) (fun sa : S × A ↦ vanillaISC π πb sa.1 sa.2)
        Measurable.of_discrete ⟨rmax, fun sa ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hρ_nn sa)]; exact hρ_le sa⟩
      have hSA_st := isStochasticMatrix_stateActionMatrix hP hπb
      have hkern (u : S × A) : ∫ sa : S × A, vanillaISC π πb sa.1 sa.2 ∂(stochasticMatrixKernel
          (stateActionMatrix P πb) hSA_st.nonneg hSA_st.row_sum u) = 1 := by
        rw [integral_fintype Integrable.of_finite]; simp_rw [smul_eq_mul, Measure.real,
          stochasticMatrixKernel_apply_singleton, ENNReal.toReal_ofReal (hSA_st.nonneg _ _)]
        exact sum_stateActionMatrix_mul_vanillaISC hP hπ hπb_pos u
      rw [hZ_eq, ← integral_condExp (ℱ.le (j + k))]
      calc ∫ ω, (Prob[Z * f | ℱ (j + k)]) ω ∂Prob
          = ∫ ω, Z ω * (Prob[f | ℱ (j + k)]) ω ∂Prob :=
            integral_congr_ae (hpull.mono fun ω hω ↦ by simpa using hω)
        _ = ∫ ω, Z ω ∂Prob := integral_congr_ae (hce.mono fun ω hω ↦ by
            change Z ω * (Prob[fun ω' ↦ vanillaISC π πb (SA (j + k + 1) ω').1
              (SA (j + k + 1) ω').2 | ℱ (j + k)]) ω = Z ω
            rw [hω]; dsimp only; rw [hkern, mul_one])
        _ = 1 := integral_prod_vanillaISC_eq_one hP hπ hπb hπb_pos hSA j k

/-- Weighted-$\ell_p$ $L^2$-residual bound for Vanilla IS along the window process: keeps the
leading term proportional to `(γ * rmax)^n + 1` rather than `f(γ rmax)`. -/
lemma vanillaIS_resL2 {Ω S A : Type*} {mΩ : MeasurableSpace Ω} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S] [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] {ℱ : Filtration ℕ mΩ}
    {Prob : Measure Ω} [IsProbabilityMeasure Prob] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {R : S → A → ℝ} (hR : IsRewardFunction R)
    {π πb : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb)
    (hπb_pos : ∀ s a, 0 < πb s a) {SA : ℕ → Ω → S × A}
    (hSA : IsMarkovChain ℱ SA (stochasticMatrixKernel (stateActionMatrix P πb)
      (isStochasticMatrix_stateActionMatrix hP hπb).nonneg
      (isStochasticMatrix_stateActionMatrix hP hπb).row_sum) Prob)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) {μ : S × A → ℝ} (hμ : IsProbDist μ)
    {μmin : ℝ} (hμmin_pos : 0 < μmin) (hμmin_le : ∀ sa, μmin ≤ μ sa) {p : ℝ} (hp : 1 ≤ p)
    (xStar : S × A → ℝ) (j : ℕ) :
    ∫ ω, (weightedLpNorm μ (saUpdateOp R (vanillaISC π πb) (vanillaISC π πb) γ n xStar
        (windowProcess SA n j ω) - xStar) (ENNReal.ofReal p)) ^ 2 ∂Prob ≤
      ((((γ * ratioMax (vanillaISC π πb)) ^ n + 1) / μmin ^ (1 / p)) *
        (2 * ‖xStar‖ + 4 / (1 - γ))) ^ 2 := by
  classical
  let ρ := vanillaISC π πb; let rmax := ratioMax ρ
  let F := saUpdateOp R ρ ρ γ n; let a₁ := ((γ * rmax) ^ n + 1) / μmin ^ (1 / p)
  have hγ₀ : 0 ≤ γ := hγ.1.le; have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hρ_nn : ∀ s a, 0 ≤ ρ s a := fun s a ↦ by
    dsimp only [ρ]; rw [vanillaISC_apply]; exact div_nonneg (hπ.nonneg s a) (hπb.nonneg s a)
  have hrm_ge1 : 1 ≤ rmax := one_le_ratioMax_vanillaISC hπ hπb hπb_pos
  have hrm₀ : 0 ≤ rmax := zero_le_one.trans hrm_ge1
  have hinv_one : 1 ≤ 1 / μmin ^ (1 / p) := (one_le_div (Real.rpow_pos_of_pos hμmin_pos _)).mpr
    ((Real.rpow_le_rpow hμmin_pos.le ((hμmin_le (Classical.arbitrary _)).trans (hμ.le_one _))
      (by positivity)).trans_eq (Real.one_rpow _))
  let Z : Fin n → Ω → ℝ := fun i ω ↦ γ ^ i.1 *
    ∏ t : Fin i.1, ρ (SA (j + t.1 + 1) ω).1 (SA (j + t.1 + 1) ω).2
  let S_Z : Ω → ℝ := fun ω ↦ ∑ i : Fin n, Z i ω
  have hZ_nn (i : Fin n) (ω : Ω) : 0 ≤ Z i ω :=
    mul_nonneg (pow_nonneg hγ₀ i.1) (Finset.prod_nonneg fun _ _ ↦ hρ_nn _ _)
  have hZ_meas (i : Fin n) : Measurable (Z i) := measurable_const.mul
    ((prod_vanillaISC_measurable_adapted hSA.adapted π πb j i.1).mono (ℱ.le _) le_rfl)
  have hZ_ub (i : Fin n) (ω : Ω) : Z i ω ≤ (γ * rmax) ^ i.1 := (mul_pow γ rmax i.1).symm ▸
    mul_le_mul_of_nonneg_left ((Finset.prod_le_prod₀ (fun _ _ ↦ hρ_nn _ _)
      (fun _ _ ↦ le_ratioMax ρ _ _)).trans_eq
        (by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl))
      (pow_nonneg hγ₀ i.1)
  have hZ_int (i : Fin n) : Integrable (Z i) Prob ∧ Integrable (fun ω ↦ Z i ω ^ 2) Prob :=
    ⟨integrable_bounded_meas (hZ_meas i) fun ω ↦ (abs_of_nonneg (hZ_nn i ω)).symm ▸ hZ_ub i ω,
     integrable_bounded_meas ((hZ_meas i).pow_const 2) fun ω ↦
       (abs_of_nonneg (sq_nonneg (Z i ω))).symm ▸ pow_le_pow_left₀ (hZ_nn i ω) (hZ_ub i ω) 2⟩
  have hZ_prod (i k : Fin n) : Integrable (fun ω ↦ Z i ω * Z k ω) Prob :=
    integrable_bounded_meas ((hZ_meas i).mul (hZ_meas k)) fun ω ↦
      (abs_of_nonneg (mul_nonneg (hZ_nn i ω) (hZ_nn k ω))).symm ▸
        mul_le_mul (hZ_ub i ω) (hZ_ub k ω) (hZ_nn k ω) (by positivity)
  have hS_int := (integral_finsetSum Finset.univ Z fun i _ ↦ (hZ_int i).1).1
  have hS_sq_pair := integral_finsetSum (Finset.univ ×ˢ Finset.univ)
    (fun (q : Fin n × Fin n) ω ↦ Z q.1 ω * Z q.2 ω) fun q _ ↦ hZ_prod q.1 q.2
  have hS_sq_eq (ω : Ω) : S_Z ω ^ 2 = ∑ q ∈ Finset.univ ×ˢ Finset.univ, Z q.1 ω * Z q.2 ω := by
    simp_rw [S_Z, sq, Finset.sum_mul, Finset.mul_sum]; rw [← Finset.sum_product']
  have hS_sq_int : Integrable (fun ω ↦ S_Z ω ^ 2) Prob :=
    hS_sq_pair.1.congr (Filter.Eventually.of_forall fun ω ↦ (hS_sq_eq ω).symm)
  have hSL2 : Real.sqrt (∫ ω, S_Z ω ^ 2 ∂Prob) ≤ (4 / (1 - γ)) * ((γ * rmax) ^ n + 1) := by
    have hterm (i : Fin n) : Real.sqrt (∫ ω, Z i ω ^ 2 ∂Prob) ≤ (γ * Real.sqrt rmax) ^ i.1 := by
      have hpr (ω : Ω) : ∏ t : Fin i.1, ρ (SA (j + t.1 + 1) ω).1 (SA (j + t.1 + 1) ω).2 ≤
          rmax ^ i.1 := (Finset.prod_le_prod₀ (fun _ _ ↦ hρ_nn _ _)
        (fun _ _ ↦ le_ratioMax ρ _ _)).trans_eq
          (by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl)
      have hpr_nn (ω : Ω) : 0 ≤ ∏ t : Fin i.1,
          ρ (SA (j + t.1 + 1) ω).1 (SA (j + t.1 + 1) ω).2 := Finset.prod_nonneg fun _ _ ↦ hρ_nn _ _
      have hint_prod : Integrable (fun ω ↦ (γ ^ (2 * i.1) * rmax ^ i.1) *
          ∏ t : Fin i.1, ρ (SA (j + t.1 + 1) ω).1 (SA (j + t.1 + 1) ω).2) Prob :=
        integrable_bounded_meas (B := γ ^ (2 * i.1) * rmax ^ (2 * i.1))
          (measurable_const.mul ((prod_vanillaISC_measurable_adapted
            hSA.adapted π πb j i.1).mono (ℱ.le _) le_rfl)) fun ω ↦ by
          rw [abs_of_nonneg (mul_nonneg (by positivity) (hpr_nn ω)),
            show (2 : ℕ) * i.1 = i.1 + i.1 by omega, pow_add rmax i.1 i.1, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpr ω) (by positivity))
            (by positivity)
      have hi_le : ∫ ω, Z i ω ^ 2 ∂Prob ≤ (γ * Real.sqrt rmax) ^ (2 * i.1) := by
        refine (integral_mono (hZ_int i).2 hint_prod fun ω ↦
          (by dsimp only [Z]; rw [mul_pow, ← pow_mul, mul_comm i.1 2]; ring :
            Z i ω ^ 2 = (γ ^ (2 * i.1) * ∏ t : Fin i.1, ρ (SA (j + t.1 + 1) ω).1
              (SA (j + t.1 + 1) ω).2) * ∏ t : Fin i.1, ρ (SA (j + t.1 + 1) ω).1
              (SA (j + t.1 + 1) ω).2).symm ▸ mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hpr ω) (pow_nonneg hγ₀ _)) (hpr_nn ω)).trans_eq ?_
        rw [integral_const_mul, integral_prod_vanillaISC_eq_one hP hπ hπb hπb_pos hSA j i.1,
          mul_one, mul_pow, pow_mul (Real.sqrt rmax) 2, Real.sq_sqrt hrm₀]
      exact (Real.sqrt_le_sqrt hi_le).trans_eq (by
        rw [show (γ * Real.sqrt rmax) ^ (2 * i.1) = ((γ * Real.sqrt rmax) ^ i.1) ^ 2 by ring,
          Real.sqrt_sq (by positivity)])
    have hsq_le : ∫ ω, S_Z ω ^ 2 ∂Prob ≤ (∑ i : Fin n, (γ * Real.sqrt rmax) ^ i.1) ^ 2 := by
      calc ∫ ω, S_Z ω ^ 2 ∂Prob
          = ∑ q ∈ Finset.univ ×ˢ Finset.univ, ∫ ω, Z q.1 ω * Z q.2 ω ∂Prob := by
            rw [integral_congr_ae (Filter.Eventually.of_forall hS_sq_eq), hS_sq_pair.2]
        _ ≤ ∑ q ∈ Finset.univ ×ˢ Finset.univ,
              (γ * Real.sqrt rmax) ^ q.1.1 * (γ * Real.sqrt rmax) ^ q.2.1 :=
            Finset.sum_le_sum fun q _ ↦ ((le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt
              (hZ_int q.1).2 (hZ_int q.2).2 (hZ_prod q.1 q.2))).trans
              (mul_le_mul (hterm q.1) (hterm q.2) (Real.sqrt_nonneg _) (by positivity))
        _ = (∑ i : Fin n, (γ * Real.sqrt rmax) ^ i.1) ^ 2 := by
            symm; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
    exact (Real.sqrt_le_iff.mpr ⟨by positivity, hsq_le⟩).trans ((by
      rw [fSum_def, Fin.sum_univ_eq_sum_range (fun m ↦ (γ * Real.sqrt rmax) ^ m)] :
      ∑ i : Fin n, (γ * Real.sqrt rmax) ^ i.1 = fSum n (γ * Real.sqrt rmax)).symm ▸
      fSum_sqrt_le_div_one_sub hγ hrm_ge1 n)
  let C := (a₁ + 1) * weightedLpNorm μ xStar (ENNReal.ofReal p)
  have hC_nn : 0 ≤ C := mul_nonneg (by positivity) (weightedLpNorm_nonneg hμ.nonneg _ _)
  have hpt_norm (ω : Ω) : weightedLpNorm μ (F xStar (windowProcess SA n j ω) - xStar)
      (ENNReal.ofReal p) ≤ C + S_Z ω := by
    let y := windowProcess SA n j ω
    have heq : F xStar y - xStar = (F xStar y - F 0 y) + F 0 y - xStar := by ext sa; simp
    have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
    have h1 := weightedLpNorm_add_le hμ.nonneg ((F xStar y - F 0 y) + F 0 y) (-xStar) hp1
    rw [← sub_eq_add_neg, weightedLpNorm_neg] at h1
    have h2 := weightedLpNorm_add_le hμ.nonneg (F xStar y - F 0 y) (F 0 y) hp1
    have hLip := saUpdateOp_vanillaIS_weightedLp_lipschitz_ratioMax R hπ hπb.nonneg hγ₀ n hμ
      hμmin_pos hμmin_le hp xStar 0 y
    rw [sub_zero] at hLip
    have hF0 : weightedLpNorm μ (F 0 y) (ENNReal.ofReal p) ≤ S_Z ω := by
      refine vanillaIS_weightedLpNorm_indicator_single_le hμ hp (y 0)
        (Finset.sum_nonneg fun i _ ↦ hZ_nn i ω) ?_ (fun sa hsa ↦ by
          dsimp only [F]; rw [saUpdateOp_apply]; split_ifs with hy0 <;> [exact absurd hy0.symm hsa;
            simp])
      dsimp only [F]; rw [saUpdateOp_apply]; split_ifs with hy0
      · simp only [one_mul, Pi.zero_apply, add_zero]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        simp only [tdError_def, Pi.zero_apply, mul_zero, add_zero, sub_zero]
        have hpr_nn : 0 ≤ ∏ t : Fin i.1, ρ (y ⟨t.1 + 1, by omega⟩).1 (y ⟨t.1 + 1, by omega⟩).2 :=
          Finset.prod_nonneg fun _ _ ↦ hρ_nn _ _
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ i.1), abs_of_nonneg hpr_nn,
          abs_of_nonneg (hR.nonneg _ _)]
        exact ((mul_le_mul_of_nonneg_left (hR.le_one _ _) (mul_nonneg (pow_nonneg hγ₀ i.1)
          hpr_nn)).trans_eq (mul_one _)).trans_eq
          (by dsimp only [Z, y]; simp_rw [windowProcess_apply, Nat.add_assoc])
      · exact absurd rfl hy0
    rw [heq]; linarith only [h1, h2, hLip, hF0, show C = (a₁ + 1) * weightedLpNorm μ xStar
      (ENNReal.ofReal p) from rfl]
  have hL2_pt : Integrable (fun ω ↦ (weightedLpNorm μ (F xStar (windowProcess SA n j ω) - xStar)
      (ENNReal.ofReal p)) ^ 2) Prob := by
    let φ : (Fin (n + 1) → S × A) → ℝ :=
      fun y ↦ (weightedLpNorm μ (F xStar y - xStar) (ENNReal.ofReal p)) ^ 2
    exact integrable_bounded_meas ((Measurable.of_discrete (f := φ)).comp
      (((isMarkovChain_windowProcess hP hπb hSA n).adapted j).mono
        ((windowFiltration ℱ n).le j) le_rfl)) fun ω ↦
      (abs_of_nonneg (sq_nonneg _)).trans_le (Finset.single_le_sum (f := φ)
        (fun _ _ ↦ sq_nonneg _) (mem_univ _))
  have hCS_int : Integrable (fun ω ↦ (C + S_Z ω) ^ 2) Prob := by
    rw [show (fun ω ↦ (C + S_Z ω) ^ 2) = fun ω ↦ (C ^ 2 + 2 * C * S_Z ω) + S_Z ω ^ 2 from
      funext fun _ ↦ by ring]
    exact ((integrable_const _).add (hS_int.const_mul (2 * C))).add hS_sq_int
  have hfinal_lin : C + Real.sqrt (∫ ω, S_Z ω ^ 2 ∂Prob) ≤ a₁ * (2 * ‖xStar‖ + 4 / (1 - γ)) := by
    have h2 := vanillaIS_weightedLpNorm_le_pi_norm hμ hp xStar
    have ha₁_ge1 : 1 ≤ a₁ := (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left
      (pow_nonneg (mul_nonneg hγ₀ hrm₀) n)) hinv_one).trans_eq (by dsimp only [a₁]; ring)
    have hC_le : C ≤ a₁ * (2 * ‖xStar‖) := by
      dsimp only [C]; nlinarith [weightedLpNorm_nonneg hμ.nonneg xStar (ENNReal.ofReal p)]
    have hS_le : Real.sqrt (∫ ω, S_Z ω ^ 2 ∂Prob) ≤ a₁ * (4 / (1 - γ)) :=
      hSL2.trans ((le_mul_of_one_le_right (by positivity) hinv_one).trans_eq (by dsimp [a₁]; ring))
    linarith only [hC_le, hS_le, show a₁ * (2 * ‖xStar‖ + 4 / (1 - γ)) =
      a₁ * (2 * ‖xStar‖) + a₁ * (4 / (1 - γ)) by ring]
  exact (integral_mono hL2_pt hCS_int fun ω ↦ pow_le_pow_left₀
    (weightedLpNorm_nonneg hμ.nonneg _ _) (hpt_norm ω) 2).trans
    ((integral_const_add_sq_le hC_nn hS_int hS_sq_int).trans
      (pow_le_pow_left₀ (add_nonneg hC_nn (Real.sqrt_nonneg _)) hfinal_lin 2))

private lemma sum_prefix_prod_stateActionMatrix_mul_vanillaISC {S A : Type*} [Fintype S]
    [DecidableEq S] [Fintype A] [DecidableEq A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π πb : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hπb : IsStochasticMatrix πb) (hπb_pos : ∀ s a, 0 < πb s a) (sa : S × A) :
    ∀ (n k : ℕ) (_ : k ≤ n),
      (∑ y : Fin (n + 1) → S × A, (if y 0 = sa then (1 : ℝ) else 0) *
          (∏ r : Fin n, stateActionMatrix P πb (y r.castSucc) (y r.succ)) *
          ∏ t : Fin k, vanillaISC π πb (y ⟨t.1 + 1, by omega⟩).1 (y ⟨t.1 + 1, by omega⟩).2) = 1
  | 0, k, hk => by
      obtain rfl : k = 0 := Nat.le_zero.mp hk; simp only [Fin.prod_univ_zero, mul_one]
      rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (S × A)) _
        (fun x : S × A ↦ if x = sa then (1 : ℝ) else 0) (fun _ ↦ by simp)]; simp
  | n + 1, k, hk => by
      have hSA := isStochasticMatrix_stateActionMatrix hP hπb
      let pref (m : ℕ) (_ : m ≤ n) (x : Fin (n + 1) → S × A) : ℝ :=
        (if x 0 = sa then (1 : ℝ) else 0) *
        (∏ r : Fin n, stateActionMatrix P πb (x r.castSucc) (x r.succ)) *
        ∏ t : Fin m, vanillaISC π πb (x ⟨t.1 + 1, by omega⟩).1 (x ⟨t.1 + 1, by omega⟩).2
      have hp_sa (y : Fin (n + 2) → S × A) :
          (∏ r : Fin (n + 1), stateActionMatrix P πb (y r.castSucc) (y r.succ)) =
            (∏ r : Fin n, stateActionMatrix P πb (Fin.init y r.castSucc) (Fin.init y r.succ)) *
              stateActionMatrix P πb (Fin.init y (Fin.last n)) (y (Fin.last (n + 1))) := by
        rw [Fin.prod_univ_castSucc]; rfl
      rcases eq_or_lt_of_le hk with rfl | hlt
      · have hp_r (y : Fin (n + 2) → S × A) :
            (∏ t : Fin (n + 1), vanillaISC π πb
                (y ⟨t.1 + 1, by omega⟩).1 (y ⟨t.1 + 1, by omega⟩).2) =
              (∏ t : Fin n, vanillaISC π πb
                (Fin.init y ⟨t.1 + 1, by omega⟩).1 (Fin.init y ⟨t.1 + 1, by omega⟩).2) *
                vanillaISC π πb (y (Fin.last (n + 1))).1 (y (Fin.last (n + 1))).2 := by
          rw [Fin.prod_univ_castSucc]; rfl
        rw [Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 2) ↦ S × A)).symm _
          (fun zx : (S × A) × (Fin (n + 1) → S × A) ↦ pref n le_rfl zx.2 *
            (stateActionMatrix P πb (zx.2 (Fin.last n)) zx.1 * vanillaISC π πb zx.1.1 zx.1.2))
          (fun y ↦ by dsimp only [pref]; simp only [Fin.snocEquiv_symm_apply]; rw [hp_sa y, hp_r y,
            show y 0 = Fin.init y 0 from rfl]; ring), Fintype.sum_prod_type, Finset.sum_comm]
        refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans
          (sum_prefix_prod_stateActionMatrix_mul_vanillaISC hP hπ hπb hπb_pos sa n n le_rfl)
        dsimp only [pref]; rw [← Finset.mul_sum,
          sum_stateActionMatrix_mul_vanillaISC hP hπ hπb_pos, mul_one]
      · have hle : k ≤ n := Nat.lt_succ_iff.mp hlt
        rw [Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 2) ↦ S × A)).symm _
          (fun zx : (S × A) × (Fin (n + 1) → S × A) ↦
            pref k hle zx.2 * stateActionMatrix P πb (zx.2 (Fin.last n)) zx.1)
          (fun y ↦ by
            dsimp only [pref]; simp only [Fin.snocEquiv_symm_apply]
            rw [hp_sa y, show y 0 = Fin.init y 0 from rfl,
              show (∏ t : Fin k, vanillaISC π πb (y ⟨t.1 + 1, by omega⟩).1
                (y ⟨t.1 + 1, by omega⟩).2) = ∏ t : Fin k, vanillaISC π πb
                (Fin.init y ⟨t.1 + 1, by omega⟩).1 (Fin.init y ⟨t.1 + 1, by omega⟩).2 from
                Finset.prod_congr rfl fun _ _ ↦ rfl]
            ring), Fintype.sum_prod_type, Finset.sum_comm]
        refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans
          (sum_prefix_prod_stateActionMatrix_mul_vanillaISC hP hπ hπb hπb_pos sa n k hle)
        dsimp only [pref]; rw [← Finset.mul_sum, hSA.row_sum, mul_one]

/-- Markovian mixing-bias bound for Vanilla IS on `windowChainMatrix`: controls the
weighted-$\ell_p$ mixing error without exponential prefactors on the reward term. -/
lemma vanillaIS_hMix {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [DecidableEq A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {R : S → A → ℝ} (hR : IsRewardFunction R)
    {π πb : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb)
    (hπb_pos : ∀ s a, 0 < πb s a) (hErg : IsBehaviorErgodic P πb)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) {μ : S × A → ℝ} (hμ : IsProbDist μ)
    {μmin : ℝ} (hμmin_pos : 0 < μmin) (hμmin_le : ∀ sa, μmin ≤ μ sa) {p : ℝ} (hp : 1 ≤ p)
    {α : ℝ} (hα : 0 < α) (xStar : S × A → ℝ) (y₀ : Fin (n + 1) → S × A) (x : S × A → ℝ) :
    let ρ := vanillaISC π πb; let F := saUpdateOp R ρ ρ γ n
    let a₁ := ((γ * ratioMax ρ) ^ n + 1) / μmin ^ (1 / p)
    weightedLpNorm μ (∑ y' : Fin (n + 1) → S × A,
      (((windowChainMatrix P πb n) ^ tauMix P πb α n) y₀ y' - windowStationary P πb n y') •
        (F x y' - expectedSAOp (windowStationary P πb n) F x)) (ENNReal.ofReal p) ≤
      α * ((2 * a₁) * weightedLpNorm μ (x - xStar) (ENNReal.ofReal p) +
        2 * (a₁ * (2 * ‖xStar‖ + 4 / (1 - γ)))) := by
  classical
  let ρ := vanillaISC π πb; let F := saUpdateOp R ρ ρ γ n
  let a₁ := ((γ * ratioMax ρ) ^ n + 1) / μmin ^ (1 / p)
  let M := windowChainMatrix P πb n; let κ := windowStationary P πb n
  let τ := tauMix P πb α n; let w : (Fin (n + 1) → S × A) → ℝ := fun y' ↦ (M ^ τ) y₀ y' - κ y'
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hρ_nn : ∀ s a, 0 ≤ ρ s a := fun s a ↦ by
    dsimp only [ρ]; rw [vanillaISC_apply]; exact div_nonneg (hπ.nonneg s a) (hπb.nonneg s a)
  have hrm_nn : 0 ≤ ratioMax ρ := ratioMax_nonneg hρ_nn
  have ha₁_nn : 0 ≤ a₁ := div_nonneg (add_nonneg (pow_nonneg (mul_nonneg hγ.1.le hrm_nn) n)
    zero_le_one) (Real.rpow_pos_of_pos hμmin_pos _).le
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have hsum_w0 : ∑ y', w y' = 0 := by
    have hM := ((isStochasticMatrix_windowChainMatrix hP hπb n).pow τ).row_sum y₀
    have hκ := (isProbDist_windowStationary hP hπb hErg n).sum_eq_one
    dsimp only [w, M, κ]; rw [Finset.sum_sub_distrib, hM, hκ, sub_self]
  have htv_w : ∑ y', |w y'| ≤ 2 * α := by
    have hrow : (M ^ τ) y₀ = (Pi.single y₀ (1 : ℝ)) ᵥ* (M ^ τ) := by
      ext y'; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
    have htv := hrow ▸ (tvDistVec_vecMul_pow_le_maxTvDist M κ τ (isProbDist_pi_single y₀)).trans
      (windowChainMatrix_maxTvDist_tauMix_le hP hπb hErg hα n)
    rw [tvDistVec_apply] at htv; linarith
  have hsplit : ∑ y', w y' • (F x y' - expectedSAOp κ F x) =
      (∑ y', w y' • (F x y' - F xStar y')) + (∑ y', w y' • (F xStar y' - F 0 y')) +
        (∑ y', w y' • F 0 y') := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_w0, zero_smul, sub_zero]
    ext sa; simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdiff_bd (u v : S × A → ℝ) : weightedLpNorm μ (∑ y', w y' • (F u y' - F v y'))
      (ENNReal.ofReal p) ≤ 2 * α * a₁ * weightedLpNorm μ (u - v) (ENNReal.ofReal p) := calc
    _ ≤ ∑ y', weightedLpNorm μ (w y' • (F u y' - F v y')) (ENNReal.ofReal p) :=
        vanillaIS_weightedLpNorm_sum_le Finset.univ hμ.nonneg _ hp1
    _ = ∑ y', |w y'| * weightedLpNorm μ (F u y' - F v y') (ENNReal.ofReal p) :=
        Finset.sum_congr rfl fun _ _ ↦ weightedLpNorm_smul hμ.nonneg _ _ _
    _ ≤ ∑ y', |w y'| * (a₁ * weightedLpNorm μ (u - v) (ENNReal.ofReal p)) :=
        Finset.sum_le_sum fun y' _ ↦ mul_le_mul_of_nonneg_left
          (saUpdateOp_vanillaIS_weightedLp_lipschitz_ratioMax R hπ hπb.nonneg hγ.1.le n hμ
            hμmin_pos hμmin_le hp u v y') (abs_nonneg _)
    _ ≤ (2 * α) * (a₁ * weightedLpNorm μ (u - v) (ENNReal.ofReal p)) := by
        rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right htv_w
          (mul_nonneg ha₁_nn (weightedLpNorm_nonneg hμ.nonneg _ _))
    _ = 2 * α * a₁ * weightedLpNorm μ (u - v) (ENNReal.ofReal p) := by ring
  have hF0_bd : weightedLpNorm μ (∑ y', w y' • F 0 y') (ENNReal.ofReal p) ≤ 2 * α / (1 - γ) := by
    let κS := behaviorStateStationary P πb
    let μ₀ : S → ℝ := fun s ↦ P (y₀ (Fin.last n)).1 (y₀ (Fin.last n)).2 s
    let ν' := μ₀ ᵥ* (mdpPolicyTransitionMatrix P πb) ^ stateMixingTime P πb α
    have htv_S : tvDistVec ν' κS ≤ α := (tvDistVec_vecMul_pow_le_maxTvDist
      (mdpPolicyTransitionMatrix P πb) κS (stateMixingTime P πb α)
      ⟨fun s ↦ hP.nonneg _ _ s, hP.sum_eq_one _ _⟩).trans
      (maxTvDist_stateMixingTime_le hP hπb hErg hα)
    have hw_eq (y' : Fin (n + 1) → S × A) : w y' = (ν' (y' 0).1 - κS (y' 0).1) *
        πb (y' 0).1 (y' 0).2 *
        ∏ r : Fin n, stateActionMatrix P πb (y' r.castSucc) (y' r.succ) := by
      have hpi : (∏ i : Fin n, πb (y' i.castSucc).1 (y' i.castSucc).2) *
          πb (y' (Fin.last n)).1 (y' (Fin.last n)).2 =
          πb (y' 0).1 (y' 0).2 * ∏ i : Fin n, πb (y' i.succ).1 (y' i.succ).2 := by
        rw [← Fin.prod_univ_castSucc (fun k : Fin (n + 1) ↦ πb (y' k).1 (y' k).2),
          Fin.prod_univ_succ (fun k : Fin (n + 1) ↦ πb (y' k).1 (y' k).2)]
      have htail : (∏ i : Fin n, πb (y' i.castSucc).1 (y' i.castSucc).2 *
            P (y' i.castSucc).1 (y' i.castSucc).2 (y' i.succ).1) *
            πb (y' (Fin.last n)).1 (y' (Fin.last n)).2 =
          πb (y' 0).1 (y' 0).2 *
            ∏ i : Fin n, stateActionMatrix P πb (y' i.castSucc) (y' i.succ) := by
        rw [Finset.prod_mul_distrib, mul_right_comm, hpi, mul_assoc, ← Finset.prod_mul_distrib]
        exact congrArg (πb (y' 0).1 (y' 0).2 * ·)
          (Finset.prod_congr rfl fun _ _ ↦ by rw [stateActionMatrix_apply]; ring)
      have hMτ : (M ^ τ) y₀ y' = ν' (y' 0).1 * ((∏ i : Fin n, πb (y' i.castSucc).1
          (y' i.castSucc).2 * P (y' i.castSucc).1 (y' i.castSucc).2 (y' i.succ).1) *
          πb (y' (Fin.last n)).1 (y' (Fin.last n)).2) := by
        dsimp only [M, τ]; rw [tauMix_def, windowChainMatrix_pow_add_add_one]; rfl
      have hκy : κ y' = κS (y' 0).1 * ((∏ i : Fin n, πb (y' i.castSucc).1
          (y' i.castSucc).2 * P (y' i.castSucc).1 (y' i.castSucc).2 (y' i.succ).1) *
          πb (y' (Fin.last n)).1 (y' (Fin.last n)).2) := by
        dsimp only [κ, κS]; rw [windowStationary_apply]; ring
      dsimp only [w]; rw [hMτ, hκy, ← sub_mul, htail, mul_assoc]
    have hpt (sa : S × A) : |(∑ y', w y' • F 0 y') sa| ≤ 2 * α / (1 - γ) := by
      have hterm (y' : Fin (n + 1) → S × A) : w y' * F 0 y' sa = (ν' sa.1 - κS sa.1) *
          πb sa.1 sa.2 * ((if y' 0 = sa then (1 : ℝ) else 0) *
            (∏ r : Fin n, stateActionMatrix P πb (y' r.castSucc) (y' r.succ)) *
            ∑ i : Fin n, γ ^ i.1 * (∏ t : Fin i.1, ρ (y' ⟨t.1 + 1, by omega⟩).1
              (y' ⟨t.1 + 1, by omega⟩).2) * R (y' i.castSucc).1 (y' i.castSucc).2) := by
        by_cases hy0 : y' 0 = sa
        · dsimp only [F]; rw [hw_eq y', saUpdateOp_apply]
          simp only [hy0, ↓reduceIte, one_mul, Pi.zero_apply, add_zero, tdError_def, mul_zero,
            sub_zero]; ring
        · dsimp only [F]; rw [saUpdateOp_apply]; simp [hy0]
      rw [Finset.sum_apply]; simp_rw [Pi.smul_apply, smul_eq_mul, hterm, ← Finset.mul_sum, abs_mul]
      have h1 : |ν' sa.1 - κS sa.1| * |πb sa.1 sa.2| ≤ 2 * α := by
        rw [abs_of_nonneg (hπb.nonneg sa.1 sa.2)]; rw [tvDistVec_apply] at htv_S
        have hπb_le1 : πb sa.1 sa.2 ≤ 1 := (Finset.single_le_sum (fun a' _ ↦ hπb.nonneg sa.1 a')
          (mem_univ sa.2)).trans_eq (hπb.row_sum sa.1)
        linarith [mul_le_of_le_one_right (abs_nonneg (ν' sa.1 - κS sa.1)) hπb_le1,
          Finset.single_le_sum (f := fun s' ↦ |ν' s' - κS s'|) (fun _ _ ↦ abs_nonneg _)
            (mem_univ sa.1)]
      have hSA := isStochasticMatrix_stateActionMatrix hP hπb
      have h2 : |∑ y' : Fin (n + 1) → S × A, (if y' 0 = sa then (1 : ℝ) else 0) *
          (∏ r : Fin n, stateActionMatrix P πb (y' r.castSucc) (y' r.succ)) *
          ∑ i : Fin n, γ ^ i.1 * (∏ t : Fin i.1, ρ (y' ⟨t.1 + 1, by omega⟩).1
            (y' ⟨t.1 + 1, by omega⟩).2) * R (y' i.castSucc).1 (y' i.castSucc).2| ≤
          1 / (1 - γ) := by
        rw [abs_of_nonneg (Finset.sum_nonneg fun y' _ ↦ mul_nonneg (mul_nonneg
          (by split_ifs <;> norm_num) (Finset.prod_nonneg fun _ _ ↦ hSA.nonneg _ _))
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (pow_nonneg hγ.1.le _)
            (Finset.prod_nonneg fun _ _ ↦ hρ_nn _ _)) (hR.nonneg _ _)))]
        calc _ ≤ ∑ y' : Fin (n + 1) → S × A, (if y' 0 = sa then (1 : ℝ) else 0) *
                (∏ r : Fin n, stateActionMatrix P πb (y' r.castSucc) (y' r.succ)) *
                ∑ i : Fin n, γ ^ i.1 * ∏ t : Fin i.1, ρ (y' ⟨t.1 + 1, by omega⟩).1
                  (y' ⟨t.1 + 1, by omega⟩).2 := Finset.sum_le_sum fun y' _ ↦
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ (mul_le_mul_of_nonneg_left
                  (hR.le_one _ _) (mul_nonneg (pow_nonneg hγ.1.le _) (Finset.prod_nonneg
                    fun _ _ ↦ hρ_nn _ _))).trans_eq (mul_one _))
                  (mul_nonneg (by split_ifs <;> norm_num)
                    (Finset.prod_nonneg fun _ _ ↦ hSA.nonneg _ _))
          _ = ∑ i : Fin n, γ ^ i.1 * ∑ y' : Fin (n + 1) → S × A,
                (if y' 0 = sa then (1 : ℝ) else 0) *
                (∏ r : Fin n, stateActionMatrix P πb (y' r.castSucc) (y' r.succ)) *
                ∏ t : Fin i.1, ρ (y' ⟨t.1 + 1, by omega⟩).1 (y' ⟨t.1 + 1, by omega⟩).2 := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = fSum n γ := by rw [Finset.sum_congr rfl fun i _ ↦ by
                rw [sum_prefix_prod_stateActionMatrix_mul_vanillaISC hP hπ hπb hπb_pos sa n i.1
                  (Nat.le_of_lt i.isLt), mul_one], fSum_def, Fin.sum_univ_eq_sum_range (γ ^ ·)]
          _ ≤ 1 / (1 - γ) := (fSum_eq_div n hγ.2.ne).symm ▸ div_le_div_of_nonneg_right
                (sub_le_self 1 (pow_nonneg hγ.1.le n)) h1γ_pos.le
      exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    exact (vanillaIS_weightedLpNorm_le_pi_norm hμ hp _).trans ((pi_norm_le_iff_of_nonneg
      (by positivity)).mpr fun sa ↦ (Real.norm_eq_abs _).symm.trans_le (hpt sa))
  have ha₁_ge1 : 1 ≤ a₁ := (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left
    (pow_nonneg (mul_nonneg hγ.1.le (zero_le_one.trans (one_le_ratioMax_vanillaISC hπ hπb
      hπb_pos))) n)) ((one_le_div (Real.rpow_pos_of_pos hμmin_pos (1 / p))).mpr
      ((Real.rpow_le_rpow hμmin_pos.le ((hμmin_le (Classical.arbitrary _)).trans (hμ.le_one _))
        (by positivity : 0 ≤ 1 / p)).trans_eq (Real.one_rpow (1 / p))))).trans_eq
    (by dsimp only [a₁]; ring)
  have hF0_le : 2 * α / (1 - γ) ≤ 2 * α * a₁ * (4 / (1 - γ)) :=
    (le_mul_of_one_le_right (by positivity) ha₁_ge1).trans ((by ring :
      (2 * α / (1 - γ)) * a₁ = 2 * α * a₁ * (1 / (1 - γ))).symm ▸ mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by norm_num) h1γ_pos.le) (by positivity))
  have hp2_bd : weightedLpNorm μ (∑ y', w y' • (F xStar y' - F 0 y')) (ENNReal.ofReal p) ≤
      2 * α * a₁ * (2 * ‖xStar‖) := (hdiff_bd xStar 0).trans (by
    rw [sub_zero]
    exact (mul_le_mul_of_nonneg_left (vanillaIS_weightedLpNorm_le_pi_norm hμ hp xStar)
      (by positivity)).trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg xStar])
      (by positivity)))
  dsimp only; change weightedLpNorm μ (∑ y', w y' • (F x y' - expectedSAOp κ F x))
    (ENNReal.ofReal p) ≤ _; rw [hsplit]
  exact ((weightedLpNorm_add_le hμ.nonneg _ _ hp1).trans (add_le_add (weightedLpNorm_add_le
    hμ.nonneg _ _ hp1) le_rfl)).trans ((add_le_add (add_le_add (hdiff_bd x xStar) hp2_bd)
    (hF0_bd.trans hF0_le)).trans_eq (by ring))

end ResidualAndMix

end Papers.arxiv_2106_12729

end
