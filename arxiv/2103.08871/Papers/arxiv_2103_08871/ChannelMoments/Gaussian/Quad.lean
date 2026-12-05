module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxin Dai, Yuanyuan Wang, Cunhua Pan,
   Kangda Zhi, Hong Ren, Kezhi Wang, "Reconfigurable Intelligent Surface aided Massive MIMO
   Systems with Low-Resolution DACs", arXiv:2103.08871 (v2), https://arxiv.org/abs/2103.08871.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08871.ChannelMoments.Gaussian.Mixed

/-!
# Coupled Quadratic-Quartic Proper Complex Gaussian Functionals

This module derives the combined quadratic-quartic standard proper complex Gaussian expectations
`integral_norm_sq_add_lin_mul_sum_norm_sq_add_real_std` and `integral_stdVec_two_lin_quad`
(`arXiv:2103.08871v2`, Section III).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08871

open MeasureTheory

private lemma star_ofReal' (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r

private lemma integrable_sq_sum_norm_sq_add_real_std {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℝ) :
    Integrable (fun z : ι → ℂ ↦ (∑ r, ‖(s : ℂ) + z r‖ ^ 2) ^ 2)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) := by
  let e : ι → ι → ℂ := fun r n ↦ if n = r then 1 else 0
  have he_sum (r : ι) (z : ι → ℂ) : ∑ n, e r n * z n = z r := by
    rw [Finset.sum_eq_single r]; · simp [e]
    · intro b _ hb; simp [e, hb]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have heq : (fun z : ι → ℂ ↦ (∑ r, ‖(s : ℂ) + z r‖ ^ 2) ^ 2) =
      fun z ↦ ∑ r₁, ∑ r₂,
        ‖(s : ℂ) + ∑ n, e r₁ n * z n‖ ^ 2 * ‖(s : ℂ) + ∑ n, e r₂ n * z n‖ ^ 2 := by
    ext z; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r₂ _ ↦ by rw [he_sum, he_sum]
  rw [heq]
  exact integrable_finsetSum Finset.univ fun r₁ _ ↦ integrable_finsetSum Finset.univ fun r₂ _ ↦
    integrable_norm_sq_mul_norm_sq_add_lin_std (s : ℂ) (s : ℂ) (e r₁) (e r₂)

private lemma integral_sq_sum_norm_sq_add_real_std {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℝ) :
    ∫ z : ι → ℂ, (∑ r, ‖(s : ℂ) + z r‖ ^ 2) ^ 2
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) =
      (Fintype.card ι : ℝ) ^ 2 * (s ^ 2 + 1) ^ 2 + (Fintype.card ι : ℝ) * (2 * s ^ 2 + 1) := by
  let μ := TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)
  let e : ι → ι → ℂ := fun r n ↦ if n = r then 1 else 0
  have he_sum (r : ι) (z : ι → ℂ) : ∑ n, e r n * z n = z r := by
    rw [Finset.sum_eq_single r]; · simp [e]
    · intro b _ hb; simp [e, hb]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hterm (r₁ r₂ : ι) :
      Integrable (fun z : ι → ℂ ↦
        ‖(s : ℂ) + ∑ n, e r₁ n * z n‖ ^ 2 * ‖(s : ℂ) + ∑ n, e r₂ n * z n‖ ^ 2) μ :=
    integrable_norm_sq_mul_norm_sq_add_lin_std (s : ℂ) (s : ℂ) (e r₁) (e r₂)
  have heq : (fun z : ι → ℂ ↦ (∑ r, ‖(s : ℂ) + z r‖ ^ 2) ^ 2) =
      fun z ↦ ∑ r₁, ∑ r₂,
        ‖(s : ℂ) + ∑ n, e r₁ n * z n‖ ^ 2 * ‖(s : ℂ) + ∑ n, e r₂ n * z n‖ ^ 2 := by
    ext z; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r₂ _ ↦ by rw [he_sum, he_sum]
  rw [heq, integral_finsetSum Finset.univ fun r₁ _ ↦
    integrable_finsetSum Finset.univ fun r₂ _ ↦ hterm r₁ r₂]
  have hinner (r₁ : ι) :
      ∫ z, ∑ r₂,
          ‖(s : ℂ) + ∑ n, e r₁ n * z n‖ ^ 2 * ‖(s : ℂ) + ∑ n, e r₂ n * z n‖ ^ 2 ∂μ =
        (Fintype.card ι : ℝ) * (s ^ 2 + 1) ^ 2 + (2 * s ^ 2 + 1) := by
    rw [integral_finsetSum Finset.univ fun r₂ _ ↦ hterm r₁ r₂]
    have hval (r₂ : ι) :
        ∫ z, ‖(s : ℂ) + ∑ n, e r₁ n * z n‖ ^ 2 * ‖(s : ℂ) + ∑ n, e r₂ n * z n‖ ^ 2 ∂μ =
          (s ^ 2 + 1) ^ 2 + if r₂ = r₁ then 2 * s ^ 2 + 1 else 0 := by
      rw [integral_norm_sq_mul_norm_sq_add_lin_std]
      have hs_sq : ‖(s : ℂ)‖ ^ 2 = s ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hv (r : ι) : ∑ n, ‖e r n‖ ^ 2 = 1 := by
        rw [Finset.sum_eq_single r]; · simp [e]
        · intro b _ hb; simp [e, hb]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      by_cases hr : r₂ = r₁
      · subst hr
        have hdot : ∑ n, e r₂ n * star (e r₂ n) = 1 := by
          rw [Finset.sum_eq_single r₂]; · simp [e]
          · intro b _ hb; simp [e, hb]
          · intro hr; exact absurd (Finset.mem_univ r₂) hr
        have hre : ((s : ℂ) * star (s : ℂ) * (1 : ℂ)).re = s ^ 2 := by
          have hc : (s : ℂ) * star (s : ℂ) * (1 : ℂ) = ((s ^ 2 : ℝ) : ℂ) := by simp [sq]
          rw [hc, Complex.ofReal_re]
        rw [hs_sq, hv, hdot, hre, norm_one]; simp; ring
      · have hdot : ∑ n, e r₂ n * star (e r₁ n) = 0 := by
          refine Finset.sum_eq_zero fun n _ ↦ ?_
          by_cases hn : n = r₁
          · subst hn; simp [e, Ne.symm hr]
          · simp [e, hn]
        rw [hs_sq, hv, hv, hdot]; simp [hr]; ring
    simp_rw [hval]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_eq_single r₁]
    · simp
    · intro r₂ _ hr; simp [hr]
    · intro hr; exact absurd (Finset.mem_univ r₁) hr
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Integrability of squared-norm affine form times shifted radial norm sum. -/
lemma integrable_norm_sq_add_lin_mul_sum_norm_sq_add_real_std
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ℂ) (u : ι → ℂ) (s : ℝ) :
    Integrable (fun z : ι → ℂ ↦ ‖a + ∑ n, u n * z n‖ ^ 2 * (∑ r, ‖(s : ℂ) + z r‖ ^ 2))
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)) := by
  let e : ι → ι → ℂ := fun r n ↦ if n = r then 1 else 0
  have he_sum (r : ι) (z : ι → ℂ) : ∑ n, e r n * z n = z r := by
    rw [Finset.sum_eq_single r]; · simp [e]
    · intro b _ hb; simp [e, hb]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have heq :
      (fun z : ι → ℂ ↦ ‖a + ∑ n, u n * z n‖ ^ 2 * (∑ r, ‖(s : ℂ) + z r‖ ^ 2)) =
        fun z : ι → ℂ ↦ ∑ r : ι,
          ‖a + ∑ n, u n * z n‖ ^ 2 * ‖(s : ℂ) + ∑ n, e r n * z n‖ ^ 2 := by
    ext z; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by rw [he_sum]
  rw [heq]
  exact integrable_finsetSum Finset.univ fun r _ ↦
    integrable_norm_sq_mul_norm_sq_add_lin_std a (s : ℂ) u (e r)

/-- Expectation of squared-norm affine form times shifted radial norm sum. -/
lemma integral_norm_sq_add_lin_mul_sum_norm_sq_add_real_std
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ℂ) (u : ι → ℂ) (s : ℝ) :
    ∫ z : ι → ℂ, ‖a + ∑ n, u n * z n‖ ^ 2 * (∑ r, ‖(s : ℂ) + z r‖ ^ 2)
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) =
      (‖a‖ ^ 2 + ∑ n, ‖u n‖ ^ 2) * ((Fintype.card ι : ℝ) * s ^ 2 + (Fintype.card ι : ℝ)) +
        2 * s * (a * ∑ n, star (u n)).re + ∑ n, ‖u n‖ ^ 2 := by
  let μ := TauCeti.Probability.properComplexGaussianMeasure (0 : ι → ℂ) (1 : Matrix ι ι ℂ)
  let e : ι → ι → ℂ := fun r n ↦ if n = r then 1 else 0
  have he_sum (r : ι) (z : ι → ℂ) : ∑ n, e r n * z n = z r := by
    rw [Finset.sum_eq_single r]; · simp [e]
    · intro b _ hb; simp [e, hb]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have heq :
      (fun z : ι → ℂ ↦ ‖a + ∑ n, u n * z n‖ ^ 2 * (∑ r, ‖(s : ℂ) + z r‖ ^ 2)) =
        fun z : ι → ℂ ↦ ∑ r : ι,
          ‖a + ∑ n, u n * z n‖ ^ 2 * ‖(s : ℂ) + ∑ n, e r n * z n‖ ^ 2 := by
    ext z; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by rw [he_sum]
  rw [heq, integral_finsetSum Finset.univ fun r _ ↦
    integrable_norm_sq_mul_norm_sq_add_lin_std a (s : ℂ) u (e r)]
  have hterm (r : ι) :
      ∫ z : ι → ℂ, ‖a + ∑ n, u n * z n‖ ^ 2 * ‖(s : ℂ) + ∑ n, e r n * z n‖ ^ 2 ∂μ =
        ‖a‖ ^ 2 * s ^ 2 + ‖a‖ ^ 2 + s ^ 2 * (∑ n, ‖u n‖ ^ 2) +
          2 * s * (a * star (u r)).re + (∑ n, ‖u n‖ ^ 2) + ‖u r‖ ^ 2 := by
    rw [integral_norm_sq_mul_norm_sq_add_lin_std]
    have hs_sq : ‖(s : ℂ)‖ ^ 2 = s ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hv_sq : ∑ n, ‖e r n‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single r]; · simp [e]
      · intro b _ hb; simp [e, hb]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have hv_u : ∑ n, e r n * star (u n) = star (u r) := by
      rw [Finset.sum_eq_single r]; · simp [e]
      · intro b _ hb; simp [e, hb]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have hre : (a * star (s : ℂ) * star (u r)).re = s * (a * star (u r)).re := by
      have hc : a * star (s : ℂ) * star (u r) = (s : ℂ) * (a * star (u r)) := by
        rw [star_ofReal']; ring
      rw [hc, Complex.re_ofReal_mul]
    rw [hs_sq, hv_sq, hv_u, hre, norm_star]; ring
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r]
  have hsum_re :
      ∑ r : ι, 2 * s * (a * star (u r)).re = 2 * s * (a * ∑ n, star (u n)).re := by
    rw [← Finset.mul_sum, ← Complex.re_sum, Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_re]
  ring

/-- Integrability of the combined quadratic-quartic standard Gaussian functional. -/
lemma integrable_stdVec_two_lin_quad {N : ℕ} (s : ℝ)
    (c₁ c₂ c₃ c₄ : ℝ) (ψ₁ ψ₂ : ℂ) (u₁ u₂ : Fin N → ℂ) :
    let a₁ : ℂ := (Real.sqrt s : ℂ) * star ψ₁
    let a₂ : ℂ := (Real.sqrt s : ℂ) * star ψ₂
    Integrable (fun z : Fin N → ℂ ↦
        c₁ * (‖a₁ + ∑ n, u₁ n * z n‖ ^ 2 * ‖a₂ + ∑ n, u₂ n * z n‖ ^ 2) +
          c₂ * (‖a₁ + ∑ n, u₁ n * z n‖ ^ 2 * ∑ n, ‖(Real.sqrt s : ℂ) + z n‖ ^ 2) +
          c₃ * (‖a₂ + ∑ n, u₂ n * z n‖ ^ 2 * ∑ n, ‖(Real.sqrt s : ℂ) + z n‖ ^ 2) +
          c₄ * (∑ n, ‖(Real.sqrt s : ℂ) + z n‖ ^ 2) ^ 2)
      (stdVecMeasure N) := by
  intro a₁ a₂; rw [stdVecMeasure_def]
  exact (((integrable_norm_sq_mul_norm_sq_add_lin_std a₁ a₂ u₁ u₂).const_mul c₁).fun_add
    ((integrable_norm_sq_add_lin_mul_sum_norm_sq_add_real_std a₁ u₁ (Real.sqrt s)).const_mul c₂)
    |>.fun_add
    ((integrable_norm_sq_add_lin_mul_sum_norm_sq_add_real_std a₂ u₂ (Real.sqrt s)).const_mul c₃)
    ).fun_add ((integrable_sq_sum_norm_sq_add_real_std (ι := Fin N) (Real.sqrt s)).const_mul c₄)

/-- Exact expectation of the combined quadratic-quartic standard Gaussian functional. -/
lemma integral_stdVec_two_lin_quad {N : ℕ} (s : ℝ) (hs : 0 ≤ s)
    (c₁ c₂ c₃ c₄ : ℝ) (ψ₁ ψ₂ : ℂ) (u₁ u₂ : Fin N → ℂ)
    (hu₁ : ∀ n, ‖u₁ n‖ = 1) (hu₂ : ∀ n, ‖u₂ n‖ = 1)
    (hsum₁ : ∑ n, star (u₁ n) = ψ₁) (hsum₂ : ∑ n, star (u₂ n) = ψ₂) :
    let a₁ : ℂ := (Real.sqrt s : ℂ) * star ψ₁
    let a₂ : ℂ := (Real.sqrt s : ℂ) * star ψ₂
    ∫ z : Fin N → ℂ,
        (c₁ * (‖a₁ + ∑ n, u₁ n * z n‖ ^ 2 * ‖a₂ + ∑ n, u₂ n * z n‖ ^ 2) +
          c₂ * (‖a₁ + ∑ n, u₁ n * z n‖ ^ 2 * ∑ n, ‖(Real.sqrt s : ℂ) + z n‖ ^ 2) +
          c₃ * (‖a₂ + ∑ n, u₂ n * z n‖ ^ 2 * ∑ n, ‖(Real.sqrt s : ℂ) + z n‖ ^ 2) +
          c₄ * (∑ n, ‖(Real.sqrt s : ℂ) + z n‖ ^ 2) ^ 2)
        ∂stdVecMeasure N =
      c₁ * ((s * ‖ψ₁‖ ^ 2 + N) * (s * ‖ψ₂‖ ^ 2 + N) +
        2 * s * (ψ₁ * star ψ₂ * ∑ n, u₁ n * star (u₂ n)).re +
        ‖∑ n, u₁ n * star (u₂ n)‖ ^ 2) +
      c₂ * ((s * ‖ψ₁‖ ^ 2 + N) * (N * s + N) + 2 * s * ‖ψ₁‖ ^ 2 + N) +
      c₃ * ((s * ‖ψ₂‖ ^ 2 + N) * (N * s + N) + 2 * s * ‖ψ₂‖ ^ 2 + N) +
      c₄ * (N ^ 2 * (s + 1) ^ 2 + N * (2 * s + 1)) := by
  intro a₁ a₂; rw [stdVecMeasure_def]
  have hi1 := (integrable_norm_sq_mul_norm_sq_add_lin_std a₁ a₂ u₁ u₂).const_mul c₁
  have hi2 := (integrable_norm_sq_add_lin_mul_sum_norm_sq_add_real_std
    a₁ u₁ (Real.sqrt s)).const_mul c₂
  have hi3 := (integrable_norm_sq_add_lin_mul_sum_norm_sq_add_real_std
    a₂ u₂ (Real.sqrt s)).const_mul c₃
  have hi4 := (integrable_sq_sum_norm_sq_add_real_std (ι := Fin N) (Real.sqrt s)).const_mul c₄
  rw [integral_add ((hi1.fun_add hi2).fun_add hi3) hi4, integral_add (hi1.fun_add hi2) hi3,
    integral_add hi1 hi2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_norm_sq_mul_norm_sq_add_lin_std,
    integral_norm_sq_add_lin_mul_sum_norm_sq_add_real_std (ι := Fin N),
    integral_norm_sq_add_lin_mul_sum_norm_sq_add_real_std (ι := Fin N),
    integral_sq_sum_norm_sq_add_real_std]
  have ha1 : ‖a₁‖ ^ 2 = s * ‖ψ₁‖ ^ 2 := by
    dsimp only [a₁]; rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_star, mul_pow, Real.sq_sqrt hs]
  have ha2 : ‖a₂‖ ^ 2 = s * ‖ψ₂‖ ^ 2 := by
    dsimp only [a₂]; rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_star, mul_pow, Real.sq_sqrt hs]
  have hu1' : ∑ n, ‖u₁ n‖ ^ 2 = N := by simp [hu₁, Finset.sum_const, Finset.card_univ]
  have hu2' : ∑ n, ‖u₂ n‖ ^ 2 = N := by simp [hu₂, Finset.sum_const, Finset.card_univ]
  have hsqrt : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs
  have hre_u (ψ : ℂ) (u : Fin N → ℂ) (a : ℂ) (ha_eq : a = (Real.sqrt s : ℂ) * star ψ)
      (hsum : ∑ n, star (u n) = ψ) :
      2 * Real.sqrt s * (a * ∑ n, star (u n)).re = 2 * s * ‖ψ‖ ^ 2 := by
    rw [ha_eq, hsum]
    have hm : (Real.sqrt s : ℂ) * star ψ * ψ = ((Real.sqrt s * ‖ψ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_assoc, mul_comm (star ψ) ψ, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [hm, Complex.ofReal_re]
    calc 2 * Real.sqrt s * (Real.sqrt s * ‖ψ‖ ^ 2) = 2 * (Real.sqrt s ^ 2) * ‖ψ‖ ^ 2 := by ring
      _ = 2 * s * ‖ψ‖ ^ 2 := by rw [hsqrt]
  have hstar_sum : ∑ n, u₂ n * star (u₁ n) = star (∑ n, u₁ n * star (u₂ n)) := by
    rw [star_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_; simp [mul_comm]
  have hcross :
      (a₁ * star a₂ * ∑ n, u₂ n * star (u₁ n)).re =
        s * (ψ₁ * star ψ₂ * ∑ n, u₁ n * star (u₂ n)).re := by
    rw [hstar_sum]; dsimp only [a₁, a₂]
    have hsq : (Real.sqrt s : ℂ) * (Real.sqrt s : ℂ) = (s : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt hs]
    have hc :
        (Real.sqrt s : ℂ) * star ψ₁ * star ((Real.sqrt s : ℂ) * star ψ₂) *
          star (∑ n, u₁ n * star (u₂ n)) =
          (s : ℂ) * star (ψ₁ * star ψ₂ * ∑ n, u₁ n * star (u₂ n)) := by
      simp only [star_mul', star_star, star_ofReal']
      calc (Real.sqrt s : ℂ) * star ψ₁ * ((Real.sqrt s : ℂ) * ψ₂) *
            star (∑ n, u₁ n * star (u₂ n))
          = ((Real.sqrt s : ℂ) * (Real.sqrt s : ℂ)) *
              (star (∑ n, u₁ n * star (u₂ n)) * (ψ₂ * star ψ₁)) := by ring
        _ = (s : ℂ) * (star ψ₁ * ψ₂ * star (∑ n, u₁ n * star (u₂ n))) := by rw [hsq]; ring
    rw [hc, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_re]
  have hnorm_u : ‖∑ n, u₂ n * star (u₁ n)‖ ^ 2 = ‖∑ n, u₁ n * star (u₂ n)‖ ^ 2 := by
    rw [hstar_sum, norm_star]
  simp only [Fintype.card_fin]
  rw [ha1, ha2, hu1', hu2', hre_u ψ₁ u₁ a₁ rfl hsum₁, hre_u ψ₂ u₂ a₂ rfl hsum₂,
    hcross, hnorm_u, hsqrt]
  ring

end Papers.arxiv_2103_08871
