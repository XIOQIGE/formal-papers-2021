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

public import Papers.arxiv_2103_08871.ChannelMoments.NormalizedEntries

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration

/-!
# Cross-User and Antenna-Summed Quadratic Moments of Cascaded Channels

This module evaluates the exact cross-user entry expectation, the antenna-summed desired-signal
fourth moment, and the multi-user interference squared inner-product expectation for normalized
Rician cascaded channels (`arXiv:2103.08871v2`, Section III).

## Main declarations

* `Papers.arxiv_2103_08871.integral_norm_sq_mul_norm_sq_normCascadedEntry` — cross-user
  fourth-order entry moment for `i ≠ k`.
* `Papers.arxiv_2103_08871.integral_sum_norm_sq_sq_normCascadedEntry` — desired-signal
  antenna-summed fourth moment.
* `Papers.arxiv_2103_08871.integral_norm_sq_dotProduct_normCascadedEntry` — multi-user
  interference squared inner-product moment for `i ≠ k`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08871

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix

section Helpers

private lemma star_ofReal' (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r

private lemma norm_exp_real_mul_I (x : ℝ) : ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

/-- Exact cross-user fourth-order entry moment of `normCascadedEntry` for `i ≠ k`. -/
lemma integral_norm_sq_mul_norm_sq_normCascadedEntry
    {M N K : ℕ} (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (K_G : ℝ) (K_u : Fin K → ℝ) (hKG : 0 ≤ K_G) (hKu : ∀ k, 0 ≤ K_u k)
    {i k : Fin K} (hik : i ≠ k) (m : Fin M) :
    ∫ gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ),
        ‖normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m‖ ^ 2 *
          ‖normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 i m‖ ^ 2
        ∂((stdMatMeasure N M).prod (stdUsersMeasure N K)) =
      (K_G * K_u k * ‖effectiveLoSCoeff N spacingRatio φ_r (φ_u k) θ‖ ^ 2 +
          N * (K_G + K_u k + 1)) *
        (K_G * K_u i * ‖effectiveLoSCoeff N spacingRatio φ_r (φ_u i) θ‖ ^ 2 +
          N * (K_G + K_u i + 1)) +
      2 * K_G * K_u k * K_u i *
        (effectiveLoSCoeff N spacingRatio φ_r (φ_u k) θ *
          star (effectiveLoSCoeff N spacingRatio φ_r (φ_u i) θ) *
          (star (losUserVec N spacingRatio (φ_u k)) ⬝ᵥ
            losUserVec N spacingRatio (φ_u i))).re +
      2 * K_G * K_u k * ‖effectiveLoSCoeff N spacingRatio φ_r (φ_u k) θ‖ ^ 2 +
      2 * K_G * K_u i * ‖effectiveLoSCoeff N spacingRatio φ_r (φ_u i) θ‖ ^ 2 +
      2 * K_G * N +
      K_u k * K_u i *
        ‖star (losUserVec N spacingRatio (φ_u k)) ⬝ᵥ
          losUserVec N spacingRatio (φ_u i)‖ ^ 2 +
      N * (K_u k + K_u i + 1) := by
  let Z := normCascadedEntry (M := M) spacingRatio φ_r φ_t φ_u θ K_G K_u
  let ψ := fun j ↦ effectiveLoSCoeff N spacingRatio φ_r (φ_u j) θ
  let c := fun j (n : Fin N) ↦ loSCouplingUnit N spacingRatio φ_r (φ_u j) θ n
  let γ : ℂ := star (losUserVec N spacingRatio (φ_u k)) ⬝ᵥ losUserVec N spacingRatio (φ_u i)
  let w_g := fun n ↦
    star (ulaSteeringVec N spacingRatio φ_r n) * ulaSteeringVec M spacingRatio φ_t m
  have hcol_law := hasLaw_twistedCol_stdMatMeasure M N spacingRatio φ_r φ_t m
  let ak : ℂ := (Real.sqrt K_G : ℂ) * star (ψ k)
  let ai : ℂ := (Real.sqrt K_G : ℂ) * star (ψ i)
  let F_lin : (Fin N → ℂ) → ℝ := fun z ↦
    K_u k * K_u i * (‖ak + ∑ n, c k n * z n‖ ^ 2 * ‖ai + ∑ n, c i n * z n‖ ^ 2) +
      K_u k * (‖ak + ∑ n, c k n * z n‖ ^ 2 * ∑ n, ‖(Real.sqrt K_G : ℂ) + z n‖ ^ 2) +
      K_u i * (‖ai + ∑ n, c i n * z n‖ ^ 2 * ∑ n, ‖(Real.sqrt K_G : ℂ) + z n‖ ^ 2) +
      1 * (∑ n, ‖(Real.sqrt K_G : ℂ) + z n‖ ^ 2) ^ 2
  have hinner (g : Fin N × Fin M → ℂ) :
      ∫ h : Fin K → Fin N → ℂ, ‖Z g h k m‖ ^ 2 * ‖Z g h i m‖ ^ 2 ∂stdUsersMeasure N K =
        F_lin (fun n ↦ w_g n * g (n, m)) := by
    let fk : (Fin N → ℂ) → ℝ := fun v ↦
      ‖∑ n : Fin N, ((Real.sqrt (K_u k) : ℂ) * star (losUserVec N spacingRatio (φ_u k) n) +
        star (v n)) * Complex.exp (θ n * Complex.I) *
        ((Real.sqrt K_G : ℂ) *
          (ulaSteeringVec N spacingRatio φ_r n * star (ulaSteeringVec M spacingRatio φ_t m)) +
          g (n, m))‖ ^ 2
    let fi : (Fin N → ℂ) → ℝ := fun v ↦
      ‖∑ n : Fin N, ((Real.sqrt (K_u i) : ℂ) * star (losUserVec N spacingRatio (φ_u i) n) +
        star (v n)) * Complex.exp (θ n * Complex.I) *
        ((Real.sqrt K_G : ℂ) *
          (ulaSteeringVec N spacingRatio φ_r n * star (ulaSteeringVec M spacingRatio φ_t m)) +
          g (n, m))‖ ^ 2
    have hind := (indepFun_eval_stdUsersMeasure N K hik).integral_fun_comp_mul_comp
      (hasLaw_eval_stdUsersMeasure N K k).aemeasurable
      (hasLaw_eval_stdUsersMeasure N K i).aemeasurable
      (by fun_prop : Continuous fk).aestronglyMeasurable
      (by fun_prop : Continuous fi).aestronglyMeasurable
    change ∫ h : Fin K → Fin N → ℂ, fk (h k) * fi (h i) ∂stdUsersMeasure N K = _
    rw [hind]
    have hfk : ∫ h : Fin K → Fin N → ℂ, fk (h k) ∂stdUsersMeasure N K =
        ∫ h : Fin K → Fin N → ℂ, ‖Z g h k m‖ ^ 2 ∂stdUsersMeasure N K := rfl
    have hfi : ∫ h : Fin K → Fin N → ℂ, fi (h i) ∂stdUsersMeasure N K =
        ∫ h : Fin K → Fin N → ℂ, ‖Z g h i m‖ ^ 2 ∂stdUsersMeasure N K := rfl
    rw [hfk, hfi,
      integral_h_norm_sq_normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u hKu g k m,
      integral_h_norm_sq_normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u hKu g i m]
    dsimp only [F_lin, ak, ai, ψ, c, w_g]; ring
  rw [integral_prod
      (fun gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦
        ‖Z gh.1 gh.2 k m‖ ^ 2 * ‖Z gh.1 gh.2 i m‖ ^ 2)
      ((memLp_two_norm_sq_normCascadedEntry_prod
        spacingRatio φ_r φ_t φ_u θ K_G K_u k m).integrable_mul
        (memLp_two_norm_sq_normCascadedEntry_prod
          spacingRatio φ_r φ_t φ_u θ K_G K_u i m))]
  simp_rw [hinner]
  refine (hcol_law.integral_comp
    (integrable_stdVec_two_lin_quad K_G (K_u k * K_u i)
      (K_u k) (K_u i) 1 (ψ k) (ψ i) (c k) (c i)).aestronglyMeasurable).trans ?_
  rw [integral_stdVec_two_lin_quad K_G hKG (K_u k * K_u i) (K_u k) (K_u i) 1
      (ψ k) (ψ i) (c k) (c i) (norm_loSCouplingUnit N spacingRatio φ_r (φ_u k) θ)
      (norm_loSCouplingUnit N spacingRatio φ_r (φ_u i) θ)
      (by rw [← star_sum, sum_loSCouplingUnit, star_star])
      (by rw [← star_sum, sum_loSCouplingUnit, star_star]),
    sum_loSCouplingUnit_mul_star spacingRatio φ_r φ_u θ k i]
  dsimp only [ψ, γ]; ring

/-- Exact fourth moment of the user norm `∑ m, ‖normCascadedEntry ... k m‖ ^ 2`. -/
lemma integral_sum_norm_sq_sq_normCascadedEntry
    {M N K : ℕ} (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (K_G : ℝ) (K_u : Fin K → ℝ) (hKG : 0 ≤ K_G) (hKu : ∀ k, 0 ≤ K_u k) (k : Fin K) :
    let ψ_k := effectiveLoSCoeff N spacingRatio φ_r (φ_u k) θ
    ∫ gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ),
        (∑ m : Fin M, ‖normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m‖ ^ 2) ^ 2
        ∂((stdMatMeasure N M).prod (stdUsersMeasure N K)) =
      M * (M * (K_G * K_u k) ^ 2 * ‖ψ_k‖ ^ 4 +
        2 * K_G * K_u k * ‖ψ_k‖ ^ 2 *
          (2 * M * N * K_G + M * N * K_u k + M * N + N * K_u k + N + 2 * M + 2) +
        M * N ^ 2 * (2 * K_G ^ 2 + 2 * K_G * K_u k + (K_u k) ^ 2 + 2 * K_G + 2 * K_u k + 1) +
        N ^ 2 * ((K_u k) ^ 2 + 2 * K_u k + 2 * K_G * K_u k + 2 * K_G + 1) +
        (M + 1) * N * (2 * K_G + 2 * K_u k + 1)) := by
  intro ψ_k
  let Z := normCascadedEntry (M := M) spacingRatio φ_r φ_t φ_u θ K_G K_u
  let c_u : Fin N → ℂ := loSCouplingUnit N spacingRatio φ_r (φ_u k) θ
  let Q := (stdMatMeasure N M).prod (stdUsersMeasure N K)
  have hterm_int (m₁ m₂ : Fin M) :
      Integrable (fun gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦
        ‖Z gh.1 gh.2 k m₁‖ ^ 2 * ‖Z gh.1 gh.2 k m₂‖ ^ 2) Q :=
    (memLp_two_norm_sq_normCascadedEntry_prod
      spacingRatio φ_r φ_t φ_u θ K_G K_u k m₁).integrable_mul
      (memLp_two_norm_sq_normCascadedEntry_prod
        spacingRatio φ_r φ_t φ_u θ K_G K_u k m₂)
  have heq_sq :
      (fun gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦
        (∑ m : Fin M, ‖Z gh.1 gh.2 k m‖ ^ 2) ^ 2) =
      fun gh ↦ ∑ m₁ : Fin M, ∑ m₂ : Fin M, ‖Z gh.1 gh.2 k m₁‖ ^ 2 * ‖Z gh.1 gh.2 k m₂‖ ^ 2 := by
    ext gh; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Finset.mul_sum]
  rw [heq_sq, integral_finsetSum Finset.univ fun m₁ _ ↦
    integrable_finsetSum Finset.univ fun m₂ _ ↦ hterm_int m₁ m₂]
  simp_rw [integral_finsetSum Finset.univ fun m₂ _ ↦ hterm_int _ m₂]
  have hoff (m₁ m₂ : Fin M) (hm : m₁ ≠ m₂) :
      ∫ gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ),
        ‖Z gh.1 gh.2 k m₁‖ ^ 2 * ‖Z gh.1 gh.2 k m₂‖ ^ 2 ∂Q =
      (K_G * K_u k * ‖ψ_k‖ ^ 2) ^ 2 +
        2 * K_G * K_u k * N * ‖ψ_k‖ ^ 2 * (2 * K_G + K_u k + 1) +
        4 * K_G * K_u k * ‖ψ_k‖ ^ 2 +
        N ^ 2 * (2 * K_G ^ 2 + 2 * K_G * K_u k + (K_u k) ^ 2 + 2 * K_G + 2 * K_u k + 1) +
        N * (2 * K_G + 2 * K_u k + 1) := by
    rw [integral_prod_symm _ (hterm_int m₁ m₂)]
    let w_h : Fin N → ℂ := fun n ↦ star (losUserVec N spacingRatio (φ_u k) n)
    have hw_h (n : Fin N) : ‖w_h n‖ = 1 := by
      dsimp only [w_h, losUserVec_apply]; rw [norm_star, norm_ulaSteeringVec_apply]
    have hrow_law :
        HasLaw (fun h : Fin K → Fin N → ℂ ↦ fun n : Fin N ↦ w_h n * h k n)
          (stdVecMeasure N) (stdUsersMeasure N K) :=
      (hasLaw_phaseTwist_stdVecMeasure N w_h hw_h).comp (hasLaw_eval_stdUsersMeasure N K k)
    let a₁ : ℂ := (Real.sqrt (K_u k) : ℂ) * star (star ψ_k)
    let u₁ : Fin N → ℂ := fun n ↦ star (c_u n)
    have hcol_int (h : Fin K → Fin N → ℂ) (m : Fin M) :
        Integrable (fun g : Fin N × Fin M → ℂ ↦ Z g h k m * star (Z g h k m))
          (stdMatMeasure N M) := by
      let v_h : Fin N → ℂ := fun n ↦
        (Real.sqrt (K_u k) : ℂ) * star (losUserVec N spacingRatio (φ_u k) n) + star (h k n)
      let β_h : ℂ :=
        (Real.sqrt K_G : ℂ) *
          ∑ n : Fin N, v_h n * Complex.exp (θ n * Complex.I) * ulaSteeringVec N spacingRatio φ_r n
      let w_g : Fin N → ℂ := fun n ↦ v_h n * Complex.exp (θ n * Complex.I)
      have heq :
          (fun g : Fin N × Fin M → ℂ ↦ Z g h k m * star (Z g h k m)) =
          fun g : Fin N × Fin M → ℂ ↦
            (β_h * star (ulaSteeringVec M spacingRatio φ_t m) + ∑ n, w_g n * g (n, m)) *
              star (β_h * star (ulaSteeringVec M spacingRatio φ_t m) + ∑ n, w_g n * g (n, m)) := by
        ext g; dsimp only [Z]
        rw [normCascadedEntry_eq_add_lin_g spacingRatio φ_r φ_t φ_u θ K_G K_u g h k m]
      rw [heq]
      exact (hasLaw_col_stdMatMeasure N M m).integrable_fun_comp
        (integrable_add_lin_mul_conj_std _ _ w_g w_g)
    have hg_single (h : Fin K → Fin N → ℂ) (m : Fin M) :
        ∫ g : Fin N × Fin M → ℂ, ‖Z g h k m‖ ^ 2 ∂stdMatMeasure N M =
          K_G * ‖a₁ + ∑ n : Fin N, u₁ n * (w_h n * h k n)‖ ^ 2 +
            ∑ n : Fin N, ‖(Real.sqrt (K_u k) : ℂ) + w_h n * h k n‖ ^ 2 := by
      have hre := congrArg Complex.re
        (integral_g_col_mul_conj_normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u h k k m)
      have hre_int :
          (∫ g : Fin N × Fin M → ℂ, Z g h k m * star (Z g h k m) ∂stdMatMeasure N M).re =
          ∫ g : Fin N × Fin M → ℂ, ‖Z g h k m‖ ^ 2 ∂stdMatMeasure N M := by
        rw [← RCLike.re_eq_complex_re, ← integral_re (hcol_int h m)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
        dsimp only
        rw [RCLike.re_eq_complex_re, Complex.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [hre_int, Complex.add_re] at hre
      have h1 :
          (((Real.sqrt K_G : ℂ) * ∑ n : Fin N,
              ((Real.sqrt (K_u k) : ℂ) * star (losUserVec N spacingRatio (φ_u k) n) +
                star (h k n)) * Complex.exp (θ n * Complex.I) *
                ulaSteeringVec N spacingRatio φ_r n) *
            star ((Real.sqrt K_G : ℂ) * ∑ n : Fin N,
              ((Real.sqrt (K_u k) : ℂ) * star (losUserVec N spacingRatio (φ_u k) n) +
                star (h k n)) * Complex.exp (θ n * Complex.I) *
                ulaSteeringVec N spacingRatio φ_r n)).re =
          K_G * ‖a₁ + ∑ n : Fin N, u₁ n * (w_h n * h k n)‖ ^ 2 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt hKG]
        congr 1
        have hconj :
            star (∑ n : Fin N,
              ((Real.sqrt (K_u k) : ℂ) * star (losUserVec N spacingRatio (φ_u k) n) +
                star (h k n)) * Complex.exp (θ n * Complex.I) *
                ulaSteeringVec N spacingRatio φ_r n) =
            a₁ + ∑ n : Fin N, u₁ n * (w_h n * h k n) := by
          have hsum_c : ∑ n : Fin N, star (c_u n) = ψ_k := by
            rw [← star_sum, sum_loSCouplingUnit, star_star]
          dsimp only [a₁, u₁]
          rw [star_star, ← hsum_c, Finset.mul_sum, ← Finset.sum_add_distrib, star_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          have har := mul_star_ulaSteeringVec_apply N spacingRatio (φ_u k) n
          simp only [c_u, w_h, loSCouplingUnit_apply, losUserVec_apply, star_mul', star_add,
            star_star, star_ofReal']
          calc ((Real.sqrt (K_u k) : ℂ) * ulaSteeringVec N spacingRatio (φ_u k) n + h k n) *
                star (Complex.exp (θ n * Complex.I)) * star (ulaSteeringVec N spacingRatio φ_r n)
              = (Real.sqrt (K_u k) : ℂ) *
                  (ulaSteeringVec N spacingRatio (φ_u k) n *
                    star (Complex.exp (θ n * Complex.I)) *
                    star (ulaSteeringVec N spacingRatio φ_r n)) +
                  (ulaSteeringVec N spacingRatio (φ_u k) n *
                    star (ulaSteeringVec N spacingRatio (φ_u k) n)) *
                    h k n * star (Complex.exp (θ n * Complex.I)) *
                    star (ulaSteeringVec N spacingRatio φ_r n) := by rw [har, one_mul]; ring
            _ = (Real.sqrt (K_u k) : ℂ) *
                  (ulaSteeringVec N spacingRatio (φ_u k) n *
                    star (Complex.exp (θ n * Complex.I)) *
                    star (ulaSteeringVec N spacingRatio φ_r n)) +
                  ulaSteeringVec N spacingRatio (φ_u k) n *
                    star (Complex.exp (θ n * Complex.I)) *
                    star (ulaSteeringVec N spacingRatio φ_r n) *
                    (star (ulaSteeringVec N spacingRatio (φ_u k) n) * h k n) := by ring
        rw [← Complex.norm_conj, ← Complex.star_def, hconj]
      have h2 :
          (∑ n : Fin N,
            ((Real.sqrt (K_u k) : ℂ) * star (losUserVec N spacingRatio (φ_u k) n) + star (h k n)) *
              star ((Real.sqrt (K_u k) : ℂ) * star (losUserVec N spacingRatio (φ_u k) n) +
                star (h k n))).re =
          ∑ n : Fin N, ‖(Real.sqrt (K_u k) : ℂ) + w_h n * h k n‖ ^ 2 := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hconj :
            star ((Real.sqrt (K_u k) : ℂ) * star (losUserVec N spacingRatio (φ_u k) n) +
                star (h k n)) =
              ulaSteeringVec N spacingRatio (φ_u k) n *
                ((Real.sqrt (K_u k) : ℂ) + w_h n * h k n) := by
          have har := mul_star_ulaSteeringVec_apply N spacingRatio (φ_u k) n
          dsimp only [w_h, losUserVec_apply]
          simp only [star_add, star_mul', star_star, star_ofReal']
          calc (Real.sqrt (K_u k) : ℂ) * ulaSteeringVec N spacingRatio (φ_u k) n + h k n
              = (Real.sqrt (K_u k) : ℂ) * ulaSteeringVec N spacingRatio (φ_u k) n +
                  (ulaSteeringVec N spacingRatio (φ_u k) n *
                    star (ulaSteeringVec N spacingRatio (φ_u k) n)) * h k n := by rw [har, one_mul]
            _ = ulaSteeringVec N spacingRatio (φ_u k) n *
                  ((Real.sqrt (K_u k) : ℂ) +
                    star (ulaSteeringVec N spacingRatio (φ_u k) n) * h k n) := by ring
        have hmul_sq :
            ((Real.sqrt (K_u k) : ℂ) * star (losUserVec N spacingRatio (φ_u k) n) + star (h k n)) *
              star ((Real.sqrt (K_u k) : ℂ) * star (losUserVec N spacingRatio (φ_u k) n) +
                star (h k n)) =
              ((‖star ((Real.sqrt (K_u k) : ℂ) * star (losUserVec N spacingRatio (φ_u k) n) +
                star (h k n))‖ ^ 2 : ℝ) : ℂ) := by
          rw [norm_star, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_pow]
        rw [hmul_sq, Complex.ofReal_re, hconj, norm_mul, norm_ulaSteeringVec_apply, one_mul]
      rw [hre, h1, h2]
    have hg_prod (h : Fin K → Fin N → ℂ) :
        ∫ g : Fin N × Fin M → ℂ, ‖Z g h k m₁‖ ^ 2 * ‖Z g h k m₂‖ ^ 2 ∂stdMatMeasure N M =
          (K_G ^ 2 * (‖a₁ + ∑ n, u₁ n * (w_h n * h k n)‖ ^ 2 *
              ‖a₁ + ∑ n, u₁ n * (w_h n * h k n)‖ ^ 2) +
            K_G * (‖a₁ + ∑ n, u₁ n * (w_h n * h k n)‖ ^ 2 *
              ∑ n, ‖(Real.sqrt (K_u k) : ℂ) + w_h n * h k n‖ ^ 2) +
            K_G * (‖a₁ + ∑ n, u₁ n * (w_h n * h k n)‖ ^ 2 *
              ∑ n, ‖(Real.sqrt (K_u k) : ℂ) + w_h n * h k n‖ ^ 2) +
            1 * (∑ n, ‖(Real.sqrt (K_u k) : ℂ) + w_h n * h k n‖ ^ 2) ^ 2) := by
      let fm (m : Fin M) : (Fin N → ℂ) → ℝ := fun col ↦
        ‖∑ n : Fin N, ((Real.sqrt (K_u k) : ℂ) * star (losUserVec N spacingRatio (φ_u k) n) +
          star (h k n)) * Complex.exp (θ n * Complex.I) *
          ((Real.sqrt K_G : ℂ) *
            (ulaSteeringVec N spacingRatio φ_r n * star (ulaSteeringVec M spacingRatio φ_t m)) +
            col n)‖ ^ 2
      have hind := (indepFun_col_stdMatMeasure N M hm).integral_fun_comp_mul_comp
        (hasLaw_col_stdMatMeasure N M m₁).aemeasurable
        (hasLaw_col_stdMatMeasure N M m₂).aemeasurable
        (by fun_prop : Continuous (fm m₁)).aestronglyMeasurable
        (by fun_prop : Continuous (fm m₂)).aestronglyMeasurable
      change ∫ g : Fin N × Fin M → ℂ, fm m₁ (fun n ↦ g (n, m₁)) * fm m₂ (fun n ↦ g (n, m₂))
        ∂stdMatMeasure N M = _
      rw [hind]
      have hfm (m : Fin M) :
          ∫ g : Fin N × Fin M → ℂ, fm m (fun n ↦ g (n, m)) ∂stdMatMeasure N M =
          ∫ g : Fin N × Fin M → ℂ, ‖Z g h k m‖ ^ 2 ∂stdMatMeasure N M := rfl
      rw [hfm m₁, hfm m₂, hg_single h m₁, hg_single h m₂]; ring
    simp_rw [hg_prod]
    have hsum_u₁ : ∑ n : Fin N, star (u₁ n) = star ψ_k := by
      dsimp only [u₁]; simp_rw [star_star]; exact sum_loSCouplingUnit N spacingRatio φ_r (φ_u k) θ
    refine (hrow_law.integral_comp
      (integrable_stdVec_two_lin_quad
        (K_u k) (K_G ^ 2) K_G K_G 1 (star ψ_k) (star ψ_k) u₁ u₁).aestronglyMeasurable).trans ?_
    rw [integral_stdVec_two_lin_quad (K_u k) (hKu k) (K_G ^ 2) K_G K_G 1
        (star ψ_k) (star ψ_k) u₁ u₁
        (fun n ↦ by dsimp only [u₁]; rw [norm_star, norm_loSCouplingUnit])
        (fun n ↦ by dsimp only [u₁]; rw [norm_star, norm_loSCouplingUnit])
        hsum_u₁ hsum_u₁]
    have hu_dot : ∑ n : Fin N, u₁ n * star (u₁ n) = (N : ℂ) := by
      have h1 (n : Fin N) : u₁ n * star (u₁ n) = (1 : ℂ) := by
        dsimp only [u₁]; rw [star_star, mul_comm, Complex.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, norm_loSCouplingUnit, one_pow, Complex.ofReal_one]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hre : (star ψ_k * star (star ψ_k) * (N : ℂ)).re = N * ‖ψ_k‖ ^ 2 := by
      have hm : star ψ_k * star (star ψ_k) * (N : ℂ) = ((N * ‖ψ_k‖ ^ 2 : ℝ) : ℂ) := by
        rw [star_star, mul_comm (star ψ_k) ψ_k, Complex.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, mul_comm]; push_cast; ring
      rw [hm, Complex.ofReal_re]
    have hnorm_N : ‖(N : ℂ)‖ ^ 2 = (N : ℝ) ^ 2 := by rw [Complex.norm_natCast]
    rw [hu_dot, hre, hnorm_N, norm_star]; ring
  have hrow_sum (m₁ : Fin M) :
      (∑ m₂ : Fin M, ∫ gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ),
        ‖Z gh.1 gh.2 k m₁‖ ^ 2 * ‖Z gh.1 gh.2 k m₂‖ ^ 2 ∂Q) =
      ((K_G * K_u k * ‖ψ_k‖ ^ 2) ^ 2 +
          4 * K_G * K_u k * N * ‖ψ_k‖ ^ 2 * (K_G + K_u k + 1) +
          8 * K_G * K_u k * ‖ψ_k‖ ^ 2 +
          2 * N ^ 2 * (K_G + K_u k + 1) ^ 2 +
          2 * N * (2 * K_G + 2 * K_u k + 1)) +
        ((M : ℝ) - 1) *
          ((K_G * K_u k * ‖ψ_k‖ ^ 2) ^ 2 +
            2 * K_G * K_u k * N * ‖ψ_k‖ ^ 2 * (2 * K_G + K_u k + 1) +
            4 * K_G * K_u k * ‖ψ_k‖ ^ 2 +
            N ^ 2 * (2 * K_G ^ 2 + 2 * K_G * K_u k + (K_u k) ^ 2 + 2 * K_G + 2 * K_u k + 1) +
            N * (2 * K_G + 2 * K_u k + 1)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₁)]
    congr 1
    · have hsq4 :
          (fun gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦
            ‖Z gh.1 gh.2 k m₁‖ ^ 2 * ‖Z gh.1 gh.2 k m₁‖ ^ 2) =
          fun gh ↦ ‖Z gh.1 gh.2 k m₁‖ ^ 4 := by ext gh; ring
      rw [hsq4]
      exact integral_norm_pow_four_normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u hKG hKu k m₁
    · have hconst :
          ∑ m₂ ∈ Finset.univ.erase m₁,
            ∫ gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ),
              ‖Z gh.1 gh.2 k m₁‖ ^ 2 * ‖Z gh.1 gh.2 k m₂‖ ^ 2 ∂Q =
          ∑ _m₂ ∈ Finset.univ.erase m₁,
            ((K_G * K_u k * ‖ψ_k‖ ^ 2) ^ 2 +
              2 * K_G * K_u k * N * ‖ψ_k‖ ^ 2 * (2 * K_G + K_u k + 1) +
              4 * K_G * K_u k * ‖ψ_k‖ ^ 2 +
              N ^ 2 * (2 * K_G ^ 2 + 2 * K_G * K_u k + (K_u k) ^ 2 + 2 * K_G + 2 * K_u k + 1) +
              N * (2 * K_G + 2 * K_u k + 1)) := by
        refine Finset.sum_congr rfl fun m₂ hm₂ ↦ ?_
        exact hoff m₁ m₂ (Finset.ne_of_mem_erase hm₂).symm
      rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m₁),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub m₁.pos, Nat.cast_one]
  have houter :
      (∑ m₁ : Fin M, ∑ m₂ : Fin M, ∫ gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ),
        ‖Z gh.1 gh.2 k m₁‖ ^ 2 * ‖Z gh.1 gh.2 k m₂‖ ^ 2 ∂Q) =
      ∑ m₁ : Fin M,
        (((K_G * K_u k * ‖ψ_k‖ ^ 2) ^ 2 +
            4 * K_G * K_u k * N * ‖ψ_k‖ ^ 2 * (K_G + K_u k + 1) +
            8 * K_G * K_u k * ‖ψ_k‖ ^ 2 +
            2 * N ^ 2 * (K_G + K_u k + 1) ^ 2 +
            2 * N * (2 * K_G + 2 * K_u k + 1)) +
          ((M : ℝ) - 1) *
            ((K_G * K_u k * ‖ψ_k‖ ^ 2) ^ 2 +
              2 * K_G * K_u k * N * ‖ψ_k‖ ^ 2 * (2 * K_G + K_u k + 1) +
              4 * K_G * K_u k * ‖ψ_k‖ ^ 2 +
              N ^ 2 * (2 * K_G ^ 2 + 2 * K_G * K_u k + (K_u k) ^ 2 + 2 * K_G + 2 * K_u k + 1) +
              N * (2 * K_G + 2 * K_u k + 1))) :=
    Finset.sum_congr rfl fun m₁ _ ↦ hrow_sum m₁
  change (∑ m₁ : Fin M, ∑ m₂ : Fin M, ∫ gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ),
    ‖Z gh.1 gh.2 k m₁‖ ^ 2 * ‖Z gh.1 gh.2 k m₂‖ ^ 2 ∂Q) = _
  rw [houter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Exact multi-user interference moment `‖∑ m, Z_{km} star Z_{im}‖ ^ 2` for `i ≠ k`. -/
lemma integral_norm_sq_dotProduct_normCascadedEntry
    {M N K : ℕ} (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (K_G : ℝ) (K_u : Fin K → ℝ) (hKG : 0 ≤ K_G) (hKu : ∀ k, 0 ≤ K_u k)
    {i k : Fin K} (hik : i ≠ k) :
    let ψ := fun j ↦ effectiveLoSCoeff N spacingRatio φ_r (φ_u j) θ
    let γ : ℂ := star (losUserVec N spacingRatio (φ_u k)) ⬝ᵥ losUserVec N spacingRatio (φ_u i)
    ∫ gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ),
        ‖∑ m : Fin M,
          normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m *
            star (normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 i m)‖ ^ 2
        ∂((stdMatMeasure N M).prod (stdUsersMeasure N K)) =
      M * (M * K_G ^ 2 * K_u k * K_u i * ‖ψ k‖ ^ 2 * ‖ψ i‖ ^ 2 +
        K_G * K_u k * ‖ψ k‖ ^ 2 * (K_G * M * N + N * K_u i + N + 2 * M) +
        K_G * K_u i * ‖ψ i‖ ^ 2 * (K_G * M * N + N * K_u k + N + 2 * M) +
        N ^ 2 * (M * K_G ^ 2 + K_G * (K_u k + K_u i + 2) + (K_u k + 1) * (K_u i + 1)) +
        M * N * (2 * K_G + K_u k + K_u i + 1) +
        M * K_u k * K_u i * ‖γ‖ ^ 2 +
        2 * M * K_G * K_u k * K_u i * (ψ k * star (ψ i) * γ).re) := by
  intro ψ γ
  let Z := normCascadedEntry (M := M) spacingRatio φ_r φ_t φ_u θ K_G K_u
  let c := fun j (n : Fin N) ↦ loSCouplingUnit N spacingRatio φ_r (φ_u j) θ n
  let Q := (stdMatMeasure N M).prod (stdUsersMeasure N K)
  let W : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ) → Fin M → ℂ :=
    fun gh m ↦ Z gh.1 gh.2 k m * star (Z gh.1 gh.2 i m)
  have hW_mem (m : Fin M) : MemLp (fun gh ↦ W gh m) 2 Q := by
    have htriple : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
    exact (memLp_four_normCascadedEntry_prod spacingRatio φ_r φ_t φ_u θ K_G K_u k m).fun_mul
      (memLp_four_normCascadedEntry_prod spacingRatio φ_r φ_t φ_u θ K_G K_u i m).star
  have hterm_int (m₁ m₂ : Fin M) : Integrable (fun gh ↦ (W gh m₁ * star (W gh m₂)).re) Q :=
    ((hW_mem m₁).integrable_mul (hW_mem m₂).star).re
  have heq_norm :
      (fun gh ↦ ‖∑ m : Fin M, W gh m‖ ^ 2) =
      fun gh ↦ ∑ m₁ : Fin M, ∑ m₂ : Fin M, (W gh m₁ * star (W gh m₂)).re := by
    ext gh
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hmul :
        (∑ m₁ : Fin M, W gh m₁) * star (∑ m₂ : Fin M, W gh m₂) =
          ∑ m₁ : Fin M, ∑ m₂ : Fin M, W gh m₁ * star (W gh m₂) := by
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.mul_sum _ _ _
    have hre_sq : (∑ m : Fin M, W gh m).re * (∑ m : Fin M, W gh m).re +
        (∑ m : Fin M, W gh m).im * (∑ m : Fin M, W gh m).im =
        ((∑ m₁ : Fin M, W gh m₁) * star (∑ m₂ : Fin M, W gh m₂)).re := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_apply]
    rw [hre_sq, hmul, Complex.re_sum]
    exact Finset.sum_congr rfl fun m₁ _ ↦ Complex.re_sum _ _
  rw [heq_norm, integral_finsetSum Finset.univ fun m₁ _ ↦
    integrable_finsetSum Finset.univ fun m₂ _ ↦ hterm_int m₁ m₂]
  simp_rw [integral_finsetSum Finset.univ fun m₂ _ ↦ hterm_int _ m₂]
  have hoff (m₁ m₂ : Fin M) (hm : m₁ ≠ m₂) :
      ∫ gh, (W gh m₁ * star (W gh m₂)).re ∂Q =
        K_G ^ 2 * K_u k * K_u i * ‖ψ k‖ ^ 2 * ‖ψ i‖ ^ 2 +
          K_G * K_u k * ‖ψ k‖ ^ 2 * (N * K_G + 2) +
          K_G * K_u i * ‖ψ i‖ ^ 2 * (N * K_G + 2) +
          2 * K_G * K_u k * K_u i * (ψ k * star (ψ i) * γ).re +
          K_u k * K_u i * ‖γ‖ ^ 2 +
          N ^ 2 * K_G ^ 2 +
          N * (2 * K_G + K_u k + K_u i + 1) := by
    rw [integral_prod_symm _ (hterm_int m₁ m₂)]
    have hcol_int (h : Fin K → Fin N → ℂ) (m : Fin M) :
        Integrable (fun g : Fin N × Fin M → ℂ ↦ W (g, h) m) (stdMatMeasure N M) := by
      let v := fun j (n : Fin N) ↦
        (Real.sqrt (K_u j) : ℂ) * star (losUserVec N spacingRatio (φ_u j) n) + star (h j n)
      let β_h := fun j ↦
        (Real.sqrt K_G : ℂ) *
          ∑ n : Fin N, v j n * Complex.exp (θ n * Complex.I) * ulaSteeringVec N spacingRatio φ_r n
      let w_h := fun j (n : Fin N) ↦ v j n * Complex.exp (θ n * Complex.I)
      have heq : (fun g : Fin N × Fin M → ℂ ↦ W (g, h) m) =
          fun g ↦ (β_h k * star (ulaSteeringVec M spacingRatio φ_t m) + ∑ n, w_h k n * g (n, m)) *
            star (β_h i * star (ulaSteeringVec M spacingRatio φ_t m) +
              ∑ n, w_h i n * g (n, m)) := by
        ext g; dsimp only [W, Z]
        rw [normCascadedEntry_eq_add_lin_g spacingRatio φ_r φ_t φ_u θ K_G K_u g h k m,
          normCascadedEntry_eq_add_lin_g spacingRatio φ_r φ_t φ_u θ K_G K_u g h i m]
      rw [heq]
      exact (hasLaw_col_stdMatMeasure N M m).integrable_fun_comp
        (integrable_add_lin_mul_conj_std _ _ (w_h k) (w_h i))
    have hg_off (h : Fin K → Fin N → ℂ) :
        ∫ g : Fin N × Fin M → ℂ, (W (g, h) m₁ * star (W (g, h) m₂)).re ∂stdMatMeasure N M =
          ‖((Real.sqrt K_G : ℂ) * ∑ n : Fin N,
              ((Real.sqrt (K_u k) : ℂ) * star (losUserVec N spacingRatio (φ_u k) n) +
                star (h k n)) * Complex.exp (θ n * Complex.I) *
                ulaSteeringVec N spacingRatio φ_r n) *
            star ((Real.sqrt K_G : ℂ) * ∑ n : Fin N,
              ((Real.sqrt (K_u i) : ℂ) * star (losUserVec N spacingRatio (φ_u i) n) +
                star (h i n)) * Complex.exp (θ n * Complex.I) *
                ulaSteeringVec N spacingRatio φ_r n) +
            ∑ n : Fin N,
              ((Real.sqrt (K_u k) : ℂ) * star (losUserVec N spacingRatio (φ_u k) n) +
                star (h k n)) * star ((Real.sqrt (K_u i) : ℂ) *
                star (losUserVec N spacingRatio (φ_u i) n) + star (h i n))‖ ^ 2 := by
      have hind_col :
          IndepFun (fun g : Fin N × Fin M → ℂ ↦ W (g, h) m₁)
            (fun g : Fin N × Fin M → ℂ ↦ star (W (g, h) m₂)) (stdMatMeasure N M) := by
        let fm (m : Fin M) : (Fin N → ℂ) → ℂ := fun col ↦
          (∑ n : Fin N, ((Real.sqrt (K_u k) : ℂ) * star (losUserVec N spacingRatio (φ_u k) n) +
            star (h k n)) * Complex.exp (θ n * Complex.I) *
            ((Real.sqrt K_G : ℂ) *
              (ulaSteeringVec N spacingRatio φ_r n * star (ulaSteeringVec M spacingRatio φ_t m)) +
              col n)) *
          star (∑ n : Fin N, ((Real.sqrt (K_u i) : ℂ) * star (losUserVec N spacingRatio (φ_u i) n) +
            star (h i n)) * Complex.exp (θ n * Complex.I) *
            ((Real.sqrt K_G : ℂ) *
              (ulaSteeringVec N spacingRatio φ_r n * star (ulaSteeringVec M spacingRatio φ_t m)) +
              col n))
        exact ProbabilityTheory.IndepFun.comp (indepFun_col_stdMatMeasure N M hm)
          (by fun_prop : Continuous (fm m₁)).measurable
          (by fun_prop : Continuous (fun col ↦ star (fm m₂ col))).measurable
      have hcol_star :
          Integrable (fun g : Fin N × Fin M → ℂ ↦ star (W (g, h) m₂)) (stdMatMeasure N M) :=
        memLp_one_iff_integrable.mp (memLp_one_iff_integrable.mpr (hcol_int h m₂)).star
      have hconj_int :
          (∫ g : Fin N × Fin M → ℂ, star (W (g, h) m₂) ∂stdMatMeasure N M) =
            star (∫ g : Fin N × Fin M → ℂ, W (g, h) m₂ ∂stdMatMeasure N M) := by
        simp_rw [Complex.star_def]; exact integral_conj
      have hint_prod :
          ∫ g : Fin N × Fin M → ℂ, W (g, h) m₁ * star (W (g, h) m₂) ∂stdMatMeasure N M =
            (∫ g : Fin N × Fin M → ℂ, W (g, h) m₁ ∂stdMatMeasure N M) *
              star (∫ g : Fin N × Fin M → ℂ, W (g, h) m₂ ∂stdMatMeasure N M) := by
        rw [IndepFun.integral_fun_mul_eq_mul_integral hind_col
          (hcol_int h m₁).aestronglyMeasurable hcol_star.aestronglyMeasurable, hconj_int]
      have hint_mul :
          Integrable (fun g : Fin N × Fin M → ℂ ↦ W (g, h) m₁ * star (W (g, h) m₂))
            (stdMatMeasure N M) :=
        hind_col.integrable_mul (hcol_int h m₁) hcol_star
      rw [← RCLike.re_eq_complex_re, integral_re hint_mul,
        RCLike.re_eq_complex_re, hint_prod,
        integral_g_col_mul_conj_normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u h k i m₁,
        integral_g_col_mul_conj_normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u h k i m₂,
        Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simp_rw [hg_off]
    let e_r : Fin N → ℂ := fun n ↦
      Complex.exp (θ n * Complex.I) * ulaSteeringVec N spacingRatio φ_r n
    have he_r_norm (n : Fin N) : ‖e_r n‖ = 1 := by
      dsimp only [e_r]; rw [norm_mul, norm_exp_real_mul_I, norm_ulaSteeringVec_apply, one_mul]
    have hinner_hk (hi : Fin N → ℂ) :
        let v_i : Fin N → ℂ := fun n ↦
          (Real.sqrt (K_u i) : ℂ) * star (losUserVec N spacingRatio (φ_u i) n) + star (hi n)
        let β_i : ℂ := (Real.sqrt K_G : ℂ) * ∑ n : Fin N, v_i n * e_r n
        let A_ki : ℂ :=
          (Real.sqrt (K_u k) : ℂ) *
            ((Real.sqrt K_G : ℂ) * ψ k * β_i +
              ∑ n : Fin N, losUserVec N spacingRatio (φ_u k) n * v_i n)
        let U_ki : Fin N → ℂ := fun n ↦ (Real.sqrt K_G : ℂ) * β_i * star (e_r n) + v_i n
        ∫ hk : Fin N → ℂ,
          ‖((Real.sqrt K_G : ℂ) * ∑ n : Fin N,
              ((Real.sqrt (K_u k) : ℂ) * star (losUserVec N spacingRatio (φ_u k) n) +
                star (hk n)) * Complex.exp (θ n * Complex.I) *
                ulaSteeringVec N spacingRatio φ_r n) *
            star β_i +
            ∑ n : Fin N,
              ((Real.sqrt (K_u k) : ℂ) * star (losUserVec N spacingRatio (φ_u k) n) +
                star (hk n)) * star (v_i n)‖ ^ 2 ∂stdVecMeasure N =
          ‖A_ki‖ ^ 2 + ∑ n : Fin N, ‖U_ki n‖ ^ 2 := by
      intro v_i β_i A_ki U_ki
      have heq_hk :
          (fun hk : Fin N → ℂ ↦
            ‖((Real.sqrt K_G : ℂ) * ∑ n : Fin N,
                ((Real.sqrt (K_u k) : ℂ) * star (losUserVec N spacingRatio (φ_u k) n) +
                  star (hk n)) * Complex.exp (θ n * Complex.I) *
                  ulaSteeringVec N spacingRatio φ_r n) *
              star β_i +
              ∑ n : Fin N,
                ((Real.sqrt (K_u k) : ℂ) * star (losUserVec N spacingRatio (φ_u k) n) +
                  star (hk n)) * star (v_i n)‖ ^ 2) =
          fun hk : Fin N → ℂ ↦ ‖A_ki + ∑ n : Fin N, U_ki n * hk n‖ ^ 2 := by
        ext hk
        congr 1
        rw [← norm_star]
        congr 1
        have hsum_ck :
            ∑ n : Fin N, losUserVec N spacingRatio (φ_u k) n * star (e_r n) = ψ k := by
          have hs : ∑ n : Fin N, star (c k n) = ψ k := by
            rw [← star_sum, sum_loSCouplingUnit, star_star]
          rw [← hs]; refine Finset.sum_congr rfl fun n _ ↦ ?_
          simp only [c, e_r, loSCouplingUnit_apply, losUserVec_apply, star_mul', star_star]; ring
        simp only [star_add, star_mul', star_sum, star_star, star_ofReal']
        dsimp only [A_ki, U_ki]
        rw [← hsum_ck]
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        dsimp only [e_r]; simp only [star_mul']; ring
      rw [heq_hk]
      rw [stdVecMeasure_def]
      exact integral_norm_sq_add_lin_std A_ki U_ki
    let F_pair : (Fin N → ℂ) × (Fin N → ℂ) → ℝ := fun p ↦
      ‖((Real.sqrt K_G : ℂ) * ∑ n : Fin N,
          ((Real.sqrt (K_u k) : ℂ) * star (losUserVec N spacingRatio (φ_u k) n) +
            star (p.1 n)) * Complex.exp (θ n * Complex.I) * ulaSteeringVec N spacingRatio φ_r n) *
        star ((Real.sqrt K_G : ℂ) * ∑ n : Fin N,
          ((Real.sqrt (K_u i) : ℂ) * star (losUserVec N spacingRatio (φ_u i) n) +
            star (p.2 n)) * Complex.exp (θ n * Complex.I) * ulaSteeringVec N spacingRatio φ_r n) +
        ∑ n : Fin N,
          ((Real.sqrt (K_u k) : ℂ) * star (losUserVec N spacingRatio (φ_u k) n) +
            star (p.1 n)) * star ((Real.sqrt (K_u i) : ℂ) *
            star (losUserVec N spacingRatio (φ_u i) n) + star (p.2 n))‖ ^ 2
    have hpair_eq :
        (fun y : Fin K → Fin N → ℂ ↦
          ‖((Real.sqrt K_G : ℂ) * ∑ n : Fin N,
              ((Real.sqrt (K_u k) : ℂ) * star (losUserVec N spacingRatio (φ_u k) n) +
                star (y k n)) * Complex.exp (θ n * Complex.I) *
                ulaSteeringVec N spacingRatio φ_r n) *
            star ((Real.sqrt K_G : ℂ) * ∑ n : Fin N,
              ((Real.sqrt (K_u i) : ℂ) * star (losUserVec N spacingRatio (φ_u i) n) +
                star (y i n)) * Complex.exp (θ n * Complex.I) *
                ulaSteeringVec N spacingRatio φ_r n) +
            ∑ n : Fin N,
              ((Real.sqrt (K_u k) : ℂ) * star (losUserVec N spacingRatio (φ_u k) n) +
                star (y k n)) * star ((Real.sqrt (K_u i) : ℂ) *
                star (losUserVec N spacingRatio (φ_u i) n) + star (y i n))‖ ^ 2) =
        fun y ↦ F_pair (y k, y i) := rfl
    have hint_pair : Integrable F_pair ((stdVecMeasure N).prod (stdVecMeasure N)) := by
      have hint_h :
          Integrable (fun h : Fin K → Fin N → ℂ ↦
            ∫ g : Fin N × Fin M → ℂ, (W (g, h) m₁ * star (W (g, h) m₂)).re ∂stdMatMeasure N M)
            (stdUsersMeasure N K) :=
        (hterm_int m₁ m₂).integral_prod_right
      simp_rw [hg_off] at hint_h
      rw [← (hasLaw_pair_stdUsersMeasure N K hik).map_eq]
      exact (integrable_map_measure
        (by fun_prop : Continuous F_pair).aestronglyMeasurable
        (hasLaw_pair_stdUsersMeasure N K hik).aemeasurable).mpr hint_h
    rw [hpair_eq]
    refine ((hasLaw_pair_stdUsersMeasure N K hik).integral_comp
      hint_pair.aestronglyMeasurable).trans ?_
    rw [integral_prod_symm _ hint_pair]
    have hF_apply (hk hi : Fin N → ℂ) :
        F_pair (hk, hi) =
          ‖((Real.sqrt K_G : ℂ) * ∑ n : Fin N,
              ((Real.sqrt (K_u k) : ℂ) * star (losUserVec N spacingRatio (φ_u k) n) + star (hk n)) *
                Complex.exp (θ n * Complex.I) * ulaSteeringVec N spacingRatio φ_r n) *
            star ((Real.sqrt K_G : ℂ) * ∑ n : Fin N,
              ((Real.sqrt (K_u i) : ℂ) * star (losUserVec N spacingRatio (φ_u i) n) + star (hi n)) *
                Complex.exp (θ n * Complex.I) * ulaSteeringVec N spacingRatio φ_r n) +
            ∑ n : Fin N,
              ((Real.sqrt (K_u k) : ℂ) * star (losUserVec N spacingRatio (φ_u k) n) + star (hk n)) *
                star ((Real.sqrt (K_u i) : ℂ) * star (losUserVec N spacingRatio (φ_u i) n) +
                  star (hi n))‖ ^ 2 := rfl
    have hinner_hk' (hi : Fin N → ℂ) :
        ∫ hk : Fin N → ℂ, F_pair (hk, hi) ∂stdVecMeasure N =
          (let v_i : Fin N → ℂ := fun n ↦
            (Real.sqrt (K_u i) : ℂ) * star (losUserVec N spacingRatio (φ_u i) n) + star (hi n)
          let β_i : ℂ := (Real.sqrt K_G : ℂ) * ∑ n : Fin N, v_i n * e_r n
          let A_ki : ℂ :=
            (Real.sqrt (K_u k) : ℂ) *
              ((Real.sqrt K_G : ℂ) * ψ k * β_i +
                ∑ n : Fin N, losUserVec N spacingRatio (φ_u k) n * v_i n)
          let U_ki : Fin N → ℂ := fun n ↦ (Real.sqrt K_G : ℂ) * β_i * star (e_r n) + v_i n
          ‖A_ki‖ ^ 2 + ∑ n : Fin N, ‖U_ki n‖ ^ 2) := by
      have h0 := hinner_hk hi
      dsimp only [e_r] at h0 ⊢
      rw [integral_congr_ae (Filter.Eventually.of_forall fun hk ↦ hF_apply hk hi)]
      simp only [mul_assoc] at h0 ⊢
      exact h0
    simp_rw [hinner_hk']
    let w_i : Fin N → ℂ := fun n ↦ star (losUserVec N spacingRatio (φ_u i) n)
    have hw_i (n : Fin N) : ‖w_i n‖ = 1 := by
      dsimp only [w_i, losUserVec_apply]; rw [norm_star, norm_ulaSteeringVec_apply]
    have hzi_law :
        HasLaw (fun hi : Fin N → ℂ ↦ fun n ↦ w_i n * hi n) (stdVecMeasure N) (stdVecMeasure N) :=
      hasLaw_phaseTwist_stdVecMeasure N w_i hw_i
    let a_const : ℂ := (Real.sqrt (K_u i) : ℂ) * ((K_G : ℂ) * star (ψ k) * ψ i + γ)
    let u_lin : Fin N → ℂ := fun n ↦
      (K_G : ℂ) * star (ψ k) * star (c i n) +
        star (losUserVec N spacingRatio (φ_u k) n) * losUserVec N spacingRatio (φ_u i) n
    let a_β : ℂ := (Real.sqrt (K_u i) : ℂ) * ψ i
    let u_β : Fin N → ℂ := fun n ↦ star (c i n)
    have hrewrite (hi : Fin N → ℂ) :
        let v_i : Fin N → ℂ := fun n ↦
          (Real.sqrt (K_u i) : ℂ) * star (losUserVec N spacingRatio (φ_u i) n) + star (hi n)
        let β_i : ℂ := (Real.sqrt K_G : ℂ) * ∑ n : Fin N, v_i n * e_r n
        let A_ki : ℂ :=
          (Real.sqrt (K_u k) : ℂ) *
            ((Real.sqrt K_G : ℂ) * ψ k * β_i +
              ∑ n : Fin N, losUserVec N spacingRatio (φ_u k) n * v_i n)
        let U_ki : Fin N → ℂ := fun n ↦ (Real.sqrt K_G : ℂ) * β_i * star (e_r n) + v_i n
        ‖A_ki‖ ^ 2 + ∑ n : Fin N, ‖U_ki n‖ ^ 2 =
          K_u k * ‖a_const + ∑ n : Fin N, u_lin n * (w_i n * hi n)‖ ^ 2 +
            (N * K_G + 2) * (K_G * ‖a_β + ∑ n : Fin N, u_β n * (w_i n * hi n)‖ ^ 2) +
            ∑ n : Fin N, ‖(Real.sqrt (K_u i) : ℂ) + w_i n * hi n‖ ^ 2 := by
      intro v_i β_i A_ki U_ki
      have hlw (n : Fin N) : losUserVec N spacingRatio (φ_u i) n * w_i n = 1 :=
        mul_star_ulaSteeringVec_apply N spacingRatio (φ_u i) n
      have hcw (n : Fin N) : star (c i n) * w_i n = star (e_r n) := by
        dsimp only [c, e_r, w_i, loSCouplingUnit_apply, losUserVec_apply]
        simp only [star_mul', star_star]
        calc ulaSteeringVec N spacingRatio (φ_u i) n * star (Complex.exp (θ n * Complex.I)) *
              star (ulaSteeringVec N spacingRatio φ_r n) *
              star (ulaSteeringVec N spacingRatio (φ_u i) n)
            = (ulaSteeringVec N spacingRatio (φ_u i) n *
                star (ulaSteeringVec N spacingRatio (φ_u i) n)) *
                (star (Complex.exp (θ n * Complex.I)) *
                  star (ulaSteeringVec N spacingRatio φ_r n)) := by ring
          _ = star (Complex.exp (θ n * Complex.I)) *
                star (ulaSteeringVec N spacingRatio φ_r n) := by
                rw [mul_star_ulaSteeringVec_apply, one_mul]
      have hvi_star (n : Fin N) :
          star (v_i n) =
            losUserVec N spacingRatio (φ_u i) n * ((Real.sqrt (K_u i) : ℂ) + w_i n * hi n) := by
        dsimp only [v_i]
        simp only [star_add, star_mul', star_star, star_ofReal']
        calc (Real.sqrt (K_u i) : ℂ) * losUserVec N spacingRatio (φ_u i) n + hi n
            = (Real.sqrt (K_u i) : ℂ) * losUserVec N spacingRatio (φ_u i) n +
                (losUserVec N spacingRatio (φ_u i) n * w_i n) * hi n := by rw [hlw n, one_mul]
          _ = losUserVec N spacingRatio (φ_u i) n *
                ((Real.sqrt (K_u i) : ℂ) + w_i n * hi n) := by ring
      have hβi_star :
          star β_i = (Real.sqrt K_G : ℂ) * (a_β + ∑ n : Fin N, u_β n * (w_i n * hi n)) := by
        have hsum_ci : ∑ n : Fin N, star (c i n) = ψ i := by
          rw [← star_sum, sum_loSCouplingUnit, star_star]
        dsimp only [β_i, a_β, u_β]
        rw [star_mul', star_ofReal', star_sum]
        congr 1
        rw [← hsum_ci, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [star_mul', hvi_star n, ← mul_assoc (star (c i n)) (w_i n) (hi n), hcw n,
          mul_add, ← mul_assoc (losUserVec _ _ _ n) (w_i n) (hi n), hlw n, one_mul]
        dsimp only [c, e_r, loSCouplingUnit_apply, losUserVec_apply]
        simp only [star_mul', star_star]; ring
      have hβi_norm : ‖β_i‖ ^ 2 = K_G * ‖a_β + ∑ n : Fin N, u_β n * (w_i n * hi n)‖ ^ 2 := by
        rw [← norm_star β_i, hβi_star, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hKG]
      have hvi_norm (n : Fin N) : ‖v_i n‖ ^ 2 = ‖(Real.sqrt (K_u i) : ℂ) + w_i n * hi n‖ ^ 2 := by
        rw [← norm_star (v_i n), hvi_star n, norm_mul, losUserVec_apply,
          norm_ulaSteeringVec_apply, one_mul]
      have hU_sum :
          ∑ n : Fin N, ‖U_ki n‖ ^ 2 = (N * K_G + 2) * ‖β_i‖ ^ 2 + ∑ n : Fin N, ‖v_i n‖ ^ 2 := by
        have hcomplex :
            (∑ n : Fin N, U_ki n * star (U_ki n)) =
              ((N * K_G + 2 : ℝ) : ℂ) * (β_i * star β_i) + ∑ n : Fin N, v_i n * star (v_i n) := by
          have hexp (n : Fin N) :
              U_ki n * star (U_ki n) =
                (K_G : ℂ) * (β_i * star β_i) +
                  β_i * ((Real.sqrt K_G : ℂ) * star (e_r n) * star (v_i n)) +
                  star β_i * ((Real.sqrt K_G : ℂ) * e_r n * v_i n) +
                  v_i n * star (v_i n) := by
            have her : e_r n * star (e_r n) = (1 : ℂ) := by
              rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, he_r_norm n,
                one_pow, Complex.ofReal_one]
            have hsq : (Real.sqrt K_G : ℂ) * (Real.sqrt K_G : ℂ) = (K_G : ℂ) := by
              rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt hKG]
            dsimp only [U_ki]
            simp only [star_add, star_mul', star_star, star_ofReal']
            calc ((Real.sqrt K_G : ℂ) * β_i * star (e_r n) + v_i n) *
                  ((Real.sqrt K_G : ℂ) * star β_i * e_r n + star (v_i n))
                = ((Real.sqrt K_G : ℂ) * (Real.sqrt K_G : ℂ)) * (β_i * star β_i) *
                    (e_r n * star (e_r n)) +
                    β_i * ((Real.sqrt K_G : ℂ) * star (e_r n) * star (v_i n)) +
                    star β_i * ((Real.sqrt K_G : ℂ) * e_r n * v_i n) +
                    v_i n * star (v_i n) := by ring
              _ = (K_G : ℂ) * (β_i * star β_i) +
                    β_i * ((Real.sqrt K_G : ℂ) * star (e_r n) * star (v_i n)) +
                    star β_i * ((Real.sqrt K_G : ℂ) * e_r n * v_i n) +
                    v_i n * star (v_i n) := by rw [hsq, her, mul_one]
          simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          have hs1 : ∑ n : Fin N, (Real.sqrt K_G : ℂ) * star (e_r n) * star (v_i n) = star β_i := by
            dsimp only [β_i, e_r]; rw [star_mul', star_ofReal', star_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ ↦ ?_; simp only [star_mul']; ring
          have hs2 : ∑ n : Fin N, (Real.sqrt K_G : ℂ) * e_r n * v_i n = β_i := by
            dsimp only [β_i]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ ↦ ?_; ring
          rw [hs1, hs2, mul_comm (star β_i) β_i]; push_cast; ring
        have hre := congrArg Complex.re hcomplex
        have hlhs : (∑ n : Fin N, U_ki n * star (U_ki n)).re = ∑ n : Fin N, ‖U_ki n‖ ^ 2 := by
          rw [Complex.re_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        have hrhs :
            (((N * K_G + 2 : ℝ) : ℂ) * (β_i * star β_i) + ∑ n : Fin N, v_i n * star (v_i n)).re =
              (N * K_G + 2) * ‖β_i‖ ^ 2 + ∑ n : Fin N, ‖v_i n‖ ^ 2 := by
          rw [Complex.add_re, Complex.re_ofReal_mul, Complex.star_def, Complex.mul_conj,
            Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.re_sum]
          congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        rwa [hlhs, hrhs] at hre
      have hA_norm :
          ‖A_ki‖ ^ 2 = K_u k * ‖a_const + ∑ n : Fin N, u_lin n * (w_i n * hi n)‖ ^ 2 := by
        have hA_star :
            star A_ki =
              (Real.sqrt (K_u k) : ℂ) * (a_const + ∑ n : Fin N, u_lin n * (w_i n * hi n)) := by
          have hγ :
              ∑ n : Fin N,
                star (losUserVec N spacingRatio (φ_u k) n) *
                  losUserVec N spacingRatio (φ_u i) n = γ := rfl
          have hsum_ci : ∑ n : Fin N, star (c i n) = ψ i := by
            rw [← star_sum, sum_loSCouplingUnit, star_star]
          have ha_β : a_β = (Real.sqrt (K_u i) : ℂ) * ∑ n : Fin N, star (c i n) := by
            dsimp only [a_β]; rw [← hsum_ci]
          have hsq : (Real.sqrt K_G : ℂ) * (Real.sqrt K_G : ℂ) = (K_G : ℂ) := by
            rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt hKG]
          dsimp only [A_ki]; rw [star_mul', star_ofReal']; congr 1
          rw [star_add, star_mul', star_mul', star_ofReal', hβi_star, star_sum]
          dsimp only [a_const, u_lin]
          rw [ha_β, ← hsum_ci, ← hγ, mul_add, mul_add, mul_add]
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [star_mul', hvi_star n]
          calc (Real.sqrt K_G : ℂ) * star (ψ k) *
                  ((Real.sqrt K_G : ℂ) * ((Real.sqrt (K_u i) : ℂ) * star (c i n))) +
                (Real.sqrt K_G : ℂ) * star (ψ k) *
                  ((Real.sqrt K_G : ℂ) * (u_β n * (w_i n * hi n))) +
                star (losUserVec N spacingRatio (φ_u k) n) *
                  (losUserVec N spacingRatio (φ_u i) n *
                    ((Real.sqrt (K_u i) : ℂ) + w_i n * hi n))
              = ((Real.sqrt K_G : ℂ) * (Real.sqrt K_G : ℂ)) * star (ψ k) *
                  ((Real.sqrt (K_u i) : ℂ) * star (c i n)) +
                  ((Real.sqrt K_G : ℂ) * (Real.sqrt K_G : ℂ)) * star (ψ k) *
                    (u_β n * w_i n) * hi n +
                  (Real.sqrt (K_u i) : ℂ) * (star (losUserVec N spacingRatio (φ_u k) n) *
                    losUserVec N spacingRatio (φ_u i) n) +
                  star (losUserVec N spacingRatio (φ_u k) n) *
                    (losUserVec N spacingRatio (φ_u i) n * w_i n) * hi n := by ring
            _ = (K_G : ℂ) * star (ψ k) * ((Real.sqrt (K_u i) : ℂ) * star (c i n)) +
                  (K_G : ℂ) * star (ψ k) * star (e_r n) * hi n +
                  (Real.sqrt (K_u i) : ℂ) * (star (losUserVec N spacingRatio (φ_u k) n) *
                    losUserVec N spacingRatio (φ_u i) n) +
                  star (losUserVec N spacingRatio (φ_u k) n) * hi n := by
                  dsimp only [u_β]; rw [hsq, hcw n, hlw n, mul_one]
            _ = (Real.sqrt (K_u i) : ℂ) *
                  ((K_G : ℂ) * star (ψ k) * star (c i n)) +
                  (Real.sqrt (K_u i) : ℂ) * (star (losUserVec N spacingRatio (φ_u k) n) *
                    losUserVec N spacingRatio (φ_u i) n) +
                  ((K_G : ℂ) * star (ψ k) * (star (c i n) * w_i n) +
                    star (losUserVec N spacingRatio (φ_u k) n) *
                      (losUserVec N spacingRatio (φ_u i) n * w_i n)) * hi n := by
                  rw [hcw n, hlw n, mul_one]; ring
            _ = (Real.sqrt (K_u i) : ℂ) *
                  ((K_G : ℂ) * star (ψ k) * star (c i n)) +
                  (Real.sqrt (K_u i) : ℂ) * (star (losUserVec N spacingRatio (φ_u k) n) *
                    losUserVec N spacingRatio (φ_u i) n) +
                  ((K_G : ℂ) * star (ψ k) * star (c i n) +
                    star (losUserVec N spacingRatio (φ_u k) n) *
                      losUserVec N spacingRatio (φ_u i) n) * (w_i n * hi n) := by ring
        rw [← norm_star A_ki, hA_star, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hKu k)]
      rw [hA_norm, hU_sum, hβi_norm]; simp_rw [hvi_norm]; ring
    simp_rw [hrewrite]
    let e : Fin N → Fin N → ℂ := fun n r ↦ if r = n then 1 else 0
    have he_sum (n : Fin N) (z : Fin N → ℂ) : ∑ r, e n r * z r = z n := by
      rw [Finset.sum_eq_single n]; · simp [e]
      · intro b _ hb; simp [e, hb]
      · intro hn; exact absurd (Finset.mem_univ n) hn
    have hint1 : Integrable (fun z : Fin N → ℂ ↦ K_u k * ‖a_const + ∑ n, u_lin n * z n‖ ^ 2)
        (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) :=
      (integrable_norm_sq_add_lin_std a_const u_lin).const_mul _
    have hint2 :
        Integrable (fun z : Fin N → ℂ ↦ (N * K_G + 2) * (K_G * ‖a_β + ∑ n, u_β n * z n‖ ^ 2))
          (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) :=
      ((integrable_norm_sq_add_lin_std a_β u_β).const_mul _).const_mul _
    have hint3_n (n : Fin N) :
        Integrable (fun z : Fin N → ℂ ↦ ‖(Real.sqrt (K_u i) : ℂ) + z n‖ ^ 2)
          (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) := by
      have heq : (fun z : Fin N → ℂ ↦ ‖(Real.sqrt (K_u i) : ℂ) + z n‖ ^ 2) =
          fun z : Fin N → ℂ ↦ ‖(Real.sqrt (K_u i) : ℂ) + ∑ r, e n r * z r‖ ^ 2 := by
        ext z; rw [he_sum]
      rw [heq]; exact integrable_norm_sq_add_lin_std (Real.sqrt (K_u i) : ℂ) (e n)
    have hint3 : Integrable (fun z : Fin N → ℂ ↦ ∑ n, ‖(Real.sqrt (K_u i) : ℂ) + z n‖ ^ 2)
        (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) :=
      integrable_finsetSum Finset.univ fun n _ ↦ hint3_n n
    refine (hzi_law.integral_comp
      ((hint1.fun_add hint2).fun_add hint3).aestronglyMeasurable).trans ?_
    rw [stdVecMeasure_def]
    rw [integral_add (hint1.fun_add hint2) hint3, integral_add hint1 hint2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_norm_sq_add_lin_std, integral_norm_sq_add_lin_std,
      integral_finsetSum Finset.univ fun n _ ↦ hint3_n n]
    have hsingle (n : Fin N) :
        ∫ z : Fin N → ℂ, ‖(Real.sqrt (K_u i) : ℂ) + z n‖ ^ 2
          ∂TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ) =
        K_u i + 1 := by
      have heq : (fun z : Fin N → ℂ ↦ ‖(Real.sqrt (K_u i) : ℂ) + z n‖ ^ 2) =
          fun z : Fin N → ℂ ↦ ‖(Real.sqrt (K_u i) : ℂ) + ∑ r, e n r * z r‖ ^ 2 := by
        ext z; rw [he_sum]
      rw [heq, integral_norm_sq_add_lin_std]
      have hnorm : ‖(Real.sqrt (K_u i) : ℂ)‖ ^ 2 = K_u i := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hKu i)]
      have he_sq : ∑ r, ‖e n r‖ ^ 2 = 1 := by
        rw [Finset.sum_eq_single n]; · simp [e]
        · intro b _ hb; simp [e, hb]
        · intro hn; exact absurd (Finset.mem_univ n) hn
      rw [hnorm, he_sq]
    simp_rw [hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have ha_const_sq :
        ‖a_const‖ ^ 2 =
          K_u i * (K_G ^ 2 * ‖ψ k‖ ^ 2 * ‖ψ i‖ ^ 2 +
            2 * K_G * (ψ k * star (ψ i) * γ).re + ‖γ‖ ^ 2) := by
      dsimp only [a_const]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (hKu i)]
      congr 1
      have hre_c :
          (((K_G : ℂ) * star (ψ k) * ψ i + γ) * star ((K_G : ℂ) * star (ψ k) * ψ i + γ)).re =
            K_G ^ 2 * ‖ψ k‖ ^ 2 * ‖ψ i‖ ^ 2 + 2 * K_G * (ψ k * star (ψ i) * γ).re + ‖γ‖ ^ 2 := by
        have h1 :
            ((K_G : ℂ) * star (ψ k) * ψ i + γ) * star ((K_G : ℂ) * star (ψ k) * ψ i + γ) =
              ((K_G ^ 2 * ‖ψ k‖ ^ 2 * ‖ψ i‖ ^ 2 + ‖γ‖ ^ 2 : ℝ) : ℂ) +
                (K_G : ℂ) * (ψ k * star (ψ i) * γ + star (ψ k) * ψ i * star γ) := by
          have hk_sq : ψ k * star (ψ k) = ((‖ψ k‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          have hi_sq : ψ i * star (ψ i) = ((‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          have hg_sq : γ * star γ = ((‖γ‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          have hst : star ((K_G : ℂ) * star (ψ k) * ψ i + γ) =
              (K_G : ℂ) * ψ k * star (ψ i) + star γ := by
            simp only [star_add, star_mul', star_star, star_ofReal']
          rw [hst]
          calc ((K_G : ℂ) * star (ψ k) * ψ i + γ) * ((K_G : ℂ) * ψ k * star (ψ i) + star γ)
              = (K_G : ℂ) ^ 2 * (ψ k * star (ψ k)) * (ψ i * star (ψ i)) + γ * star γ +
                  (K_G : ℂ) * (ψ k * star (ψ i) * γ + star (ψ k) * ψ i * star γ) := by ring
            _ = ((K_G ^ 2 * ‖ψ k‖ ^ 2 * ‖ψ i‖ ^ 2 + ‖γ‖ ^ 2 : ℝ) : ℂ) +
                  (K_G : ℂ) * (ψ k * star (ψ i) * γ + star (ψ k) * ψ i * star γ) := by
                  rw [hk_sq, hi_sq, hg_sq]; push_cast; ring
        have hre_st : (star (ψ k) * ψ i * star γ).re = (ψ k * star (ψ i) * γ).re := by
          have hc : star (ψ k * star (ψ i) * γ) = star (ψ k) * ψ i * star γ := by
            simp only [star_mul', star_star]
          rw [← hc, Complex.star_def, Complex.conj_re]
        rw [h1, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.add_re,
          hre_st]; ring
      rw [← hre_c, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hu_lin_sum :
        ∑ n : Fin N, ‖u_lin n‖ ^ 2 = N * K_G ^ 2 * ‖ψ k‖ ^ 2 + 2 * K_G * ‖ψ k‖ ^ 2 + N := by
      have hre_sum : (∑ n : Fin N, u_lin n * star (u_lin n)).re =
          N * K_G ^ 2 * ‖ψ k‖ ^ 2 + 2 * K_G * ‖ψ k‖ ^ 2 + N := by
        have hterm (n : Fin N) :
            u_lin n * star (u_lin n) =
              ((K_G ^ 2 * ‖ψ k‖ ^ 2 + 1 : ℝ) : ℂ) +
                ((K_G : ℂ) * (star (ψ k) * star (c k n)) + (K_G : ℂ) * (ψ k * c k n)) := by
          have hk_sq : ψ k * star (ψ k) = ((‖ψ k‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          have hci_sq : c i n * star (c i n) = (1 : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
              norm_loSCouplingUnit, one_pow, Complex.ofReal_one]
          have hwk_sq :
              losUserVec N spacingRatio (φ_u k) n *
                star (losUserVec N spacingRatio (φ_u k) n) = (1 : ℂ) :=
            mul_star_ulaSteeringVec_apply N spacingRatio (φ_u k) n
          have hwi_sq :
              losUserVec N spacingRatio (φ_u i) n *
                star (losUserVec N spacingRatio (φ_u i) n) = (1 : ℂ) :=
            mul_star_ulaSteeringVec_apply N spacingRatio (φ_u i) n
          have hcross1 :
              star (c i n) * (losUserVec N spacingRatio (φ_u k) n *
                star (losUserVec N spacingRatio (φ_u i) n)) = star (c k n) := by
            have hwi_sq' := mul_star_ulaSteeringVec_apply N spacingRatio (φ_u i) n
            dsimp only [c, loSCouplingUnit_apply, losUserVec_apply]
            simp only [star_mul', star_star]
            calc ulaSteeringVec N spacingRatio (φ_u i) n * star (Complex.exp (θ n * Complex.I)) *
                  star (ulaSteeringVec N spacingRatio φ_r n) *
                  (ulaSteeringVec N spacingRatio (φ_u k) n *
                    star (ulaSteeringVec N spacingRatio (φ_u i) n))
                = (ulaSteeringVec N spacingRatio (φ_u i) n *
                    star (ulaSteeringVec N spacingRatio (φ_u i) n)) *
                    (ulaSteeringVec N spacingRatio (φ_u k) n *
                      star (Complex.exp (θ n * Complex.I)) *
                      star (ulaSteeringVec N spacingRatio φ_r n)) := by ring
              _ = ulaSteeringVec N spacingRatio (φ_u k) n * star (Complex.exp (θ n * Complex.I)) *
                    star (ulaSteeringVec N spacingRatio φ_r n) := by rw [hwi_sq', one_mul]
          have hcross2 :
              c i n * (star (losUserVec N spacingRatio (φ_u k) n) *
                losUserVec N spacingRatio (φ_u i) n) = c k n := by
            have hc := congrArg star hcross1
            simpa only [star_mul', star_star] using hc
          dsimp only [u_lin]
          simp only [star_add, star_mul', star_star, star_ofReal']
          calc ((K_G : ℂ) * star (ψ k) * star (c i n) +
                star (losUserVec N spacingRatio (φ_u k) n) * losUserVec N spacingRatio (φ_u i) n) *
                ((K_G : ℂ) * ψ k * c i n +
                  losUserVec N spacingRatio (φ_u k) n * star (losUserVec N spacingRatio (φ_u i) n))
              = (K_G : ℂ) ^ 2 * (ψ k * star (ψ k)) * (c i n * star (c i n)) +
                  (losUserVec N spacingRatio (φ_u k) n *
                    star (losUserVec N spacingRatio (φ_u k) n)) *
                    (losUserVec N spacingRatio (φ_u i) n *
                      star (losUserVec N spacingRatio (φ_u i) n)) +
                  (K_G : ℂ) * (star (ψ k) * (star (c i n) *
                      (losUserVec N spacingRatio (φ_u k) n *
                        star (losUserVec N spacingRatio (φ_u i) n))) +
                    ψ k * (c i n * (star (losUserVec N spacingRatio (φ_u k) n) *
                      losUserVec N spacingRatio (φ_u i) n))) := by ring
            _ = ((K_G ^ 2 * ‖ψ k‖ ^ 2 + 1 : ℝ) : ℂ) +
                  ((K_G : ℂ) * (star (ψ k) * star (c k n)) + (K_G : ℂ) * (ψ k * c k n)) := by
                  rw [hk_sq, hci_sq, hwk_sq, hwi_sq, hcross1, hcross2]; push_cast; ring
        have hsum_ck : ∑ n : Fin N, c k n = star (ψ k) :=
          sum_loSCouplingUnit N spacingRatio φ_r (φ_u k) θ
        have hsum_ck_star : ∑ n : Fin N, star (c k n) = ψ k := by
          rw [← star_sum, hsum_ck, star_star]
        have hk_sq : ψ k * star (ψ k) = ((‖ψ k‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum_ck_star, hsum_ck]
        rw [mul_comm (star (ψ k)) (ψ k), hk_sq]
        have hcast :
            ((N : ℂ) * ((K_G ^ 2 * ‖ψ k‖ ^ 2 + 1 : ℝ) : ℂ) +
              ((K_G : ℂ) * ((‖ψ k‖ ^ 2 : ℝ) : ℂ) + (K_G : ℂ) * ((‖ψ k‖ ^ 2 : ℝ) : ℂ))).re =
              N * K_G ^ 2 * ‖ψ k‖ ^ 2 + 2 * K_G * ‖ψ k‖ ^ 2 + N := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
            ← Complex.ofReal_add, ← Complex.ofReal_add, Complex.ofReal_re]
          ring
        exact hcast
      rw [← hre_sum, Complex.re_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have ha_β_sq : ‖a_β‖ ^ 2 = K_u i * ‖ψ i‖ ^ 2 := by
      dsimp only [a_β]; rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hKu i)]
    have hu_β_sum : ∑ n : Fin N, ‖u_β n‖ ^ 2 = N := by
      simp [u_β, c, norm_loSCouplingUnit, Finset.sum_const, Finset.card_univ]
    rw [ha_const_sq, hu_lin_sum, ha_β_sq, hu_β_sum]; ring
  have hrow_sum (m₁ : Fin M) :
      (∑ m₂ : Fin M, ∫ gh, (W gh m₁ * star (W gh m₂)).re ∂Q) =
        ((K_G * K_u k * ‖ψ k‖ ^ 2 + N * (K_G + K_u k + 1)) *
            (K_G * K_u i * ‖ψ i‖ ^ 2 + N * (K_G + K_u i + 1)) +
          2 * K_G * K_u k * K_u i * (ψ k * star (ψ i) * γ).re +
          2 * K_G * K_u k * ‖ψ k‖ ^ 2 + 2 * K_G * K_u i * ‖ψ i‖ ^ 2 + 2 * K_G * N +
          K_u k * K_u i * ‖γ‖ ^ 2 + N * (K_u k + K_u i + 1)) +
        ((M : ℝ) - 1) *
          (K_G ^ 2 * K_u k * K_u i * ‖ψ k‖ ^ 2 * ‖ψ i‖ ^ 2 +
            K_G * K_u k * ‖ψ k‖ ^ 2 * (N * K_G + 2) +
            K_G * K_u i * ‖ψ i‖ ^ 2 * (N * K_G + 2) +
            2 * K_G * K_u k * K_u i * (ψ k * star (ψ i) * γ).re +
            K_u k * K_u i * ‖γ‖ ^ 2 + N ^ 2 * K_G ^ 2 +
            N * (2 * K_G + K_u k + K_u i + 1)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₁)]
    congr 1
    · have hdiag : (fun gh ↦ (W gh m₁ * star (W gh m₁)).re) =
          fun gh ↦ ‖Z gh.1 gh.2 k m₁‖ ^ 2 * ‖Z gh.1 gh.2 i m₁‖ ^ 2 := by
        ext gh; dsimp only [W]
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
          norm_mul, Complex.norm_conj, mul_pow]
      rw [hdiag]
      exact integral_norm_sq_mul_norm_sq_normCascadedEntry
        spacingRatio φ_r φ_t φ_u θ K_G K_u hKG hKu hik m₁
    · have hconst :
          ∑ m₂ ∈ Finset.univ.erase m₁, ∫ gh, (W gh m₁ * star (W gh m₂)).re ∂Q =
          ∑ _m₂ ∈ Finset.univ.erase m₁,
            (K_G ^ 2 * K_u k * K_u i * ‖ψ k‖ ^ 2 * ‖ψ i‖ ^ 2 +
              K_G * K_u k * ‖ψ k‖ ^ 2 * (N * K_G + 2) +
              K_G * K_u i * ‖ψ i‖ ^ 2 * (N * K_G + 2) +
              2 * K_G * K_u k * K_u i * (ψ k * star (ψ i) * γ).re +
              K_u k * K_u i * ‖γ‖ ^ 2 + N ^ 2 * K_G ^ 2 +
              N * (2 * K_G + K_u k + K_u i + 1)) := by
        refine Finset.sum_congr rfl fun m₂ hm₂ ↦ ?_
        exact hoff m₁ m₂ (Finset.ne_of_mem_erase hm₂).symm
      rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m₁),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub m₁.pos, Nat.cast_one]
  have houter :
      (∑ m₁ : Fin M, ∑ m₂ : Fin M, ∫ gh, (W gh m₁ * star (W gh m₂)).re ∂Q) =
      ∑ m₁ : Fin M,
        (((K_G * K_u k * ‖ψ k‖ ^ 2 + N * (K_G + K_u k + 1)) *
            (K_G * K_u i * ‖ψ i‖ ^ 2 + N * (K_G + K_u i + 1)) +
          2 * K_G * K_u k * K_u i * (ψ k * star (ψ i) * γ).re +
          2 * K_G * K_u k * ‖ψ k‖ ^ 2 + 2 * K_G * K_u i * ‖ψ i‖ ^ 2 + 2 * K_G * N +
          K_u k * K_u i * ‖γ‖ ^ 2 + N * (K_u k + K_u i + 1)) +
        ((M : ℝ) - 1) *
          (K_G ^ 2 * K_u k * K_u i * ‖ψ k‖ ^ 2 * ‖ψ i‖ ^ 2 +
            K_G * K_u k * ‖ψ k‖ ^ 2 * (N * K_G + 2) +
            K_G * K_u i * ‖ψ i‖ ^ 2 * (N * K_G + 2) +
            2 * K_G * K_u k * K_u i * (ψ k * star (ψ i) * γ).re +
            K_u k * K_u i * ‖γ‖ ^ 2 + N ^ 2 * K_G ^ 2 +
            N * (2 * K_G + K_u k + K_u i + 1))) :=
    Finset.sum_congr rfl fun m₁ _ ↦ hrow_sum m₁
  change (∑ m₁ : Fin M, ∑ m₂ : Fin M, ∫ gh, (W gh m₁ * star (W gh m₂)).re ∂Q) = _
  rw [houter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end Helpers

end Papers.arxiv_2103_08871
