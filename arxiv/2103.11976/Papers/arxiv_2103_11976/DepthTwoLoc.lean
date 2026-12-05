module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Akshay, D. Rabinovich, E. Campos, J.
   Biamonte, "Parameter Concentration in Quantum Approximate Optimization", arXiv:2103.11976,
   https://arxiv.org/abs/2103.11976, DOI: https://doi.org/10.1103/PhysRevA.104.L010401. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11976.DepthTwoPrelim

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Depth $p = 2$ QAOA Global Branch Localization

This module proves global localization (`localize_two_primary`) for every depth-$2$ global
maximizer on $[0, 2\pi)^2 \times [0, \pi)^2$, establishing the leading-order scaling
$n \beta_i \to \pi, \gamma_i \to \pi$ (`\eqref{guess}`, `main.tex:194`) on the primary branch
($\beta_2 \le \pi/2$) and ruling out all secondary lobes for $n \ge 10^{28}$.
-/

public section

namespace Papers.arxiv_2103_11976

open Complex Filter
open scoped Real

private lemma n_big_real {n : ℕ} (hn : (10 : ℕ) ^ 28 ≤ n) :
    (10000000000000000000000000000 : ℝ) ≤ (n : ℝ) := by
  have h : (10000000000000000000000000000 : ℕ) ≤ n := by norm_num at hn ⊢; exact hn
  exact_mod_cast h

private lemma sqrt_big_real {n : ℕ} (hn : (10 : ℕ) ^ 28 ≤ n) :
    (100000000000000 : ℝ) ≤ Real.sqrt (n : ℝ) := by
  have hn_big := n_big_real hn
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100000000000000)]
  apply Real.sqrt_le_sqrt
  linarith

private lemma fourth_big_real {n : ℕ} (hn : (10 : ℕ) ^ 28 ≤ n) :
    (10000000 : ℝ) ≤ Real.sqrt (Real.sqrt (n : ℝ)) := by
  have hs := sqrt_big_real hn
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10000000)]
  apply Real.sqrt_le_sqrt
  linarith

private lemma cos_pow_to_nb_sq {n : ℕ} (hn : 1 ≤ n) {b M : ℝ}
    (hb : |b| ≤ Real.pi / 2) (hM4 : M / (n : ℝ) ≤ 1 / 4)
    (hcb : 1 - M / (n : ℝ) ≤ Real.cos b ^ n) :
    ((n : ℝ) * b) ^ 2 ≤ (2 / 3) * Real.pi ^ 2 * M := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hcu : Real.cos b ^ n ≤ 1 / (1 + (n : ℝ) * (2 / Real.pi ^ 2 * b ^ 2)) := by
    have hcos_le : Real.cos b ≤ 1 - 2 / Real.pi ^ 2 * b ^ 2 :=
      Real.cos_le_one_sub_mul_cos_sq (le_trans hb (by linarith [Real.pi_pos]))
    have hcos_nn : 0 ≤ Real.cos b :=
      Real.cos_nonneg_of_mem_Icc ⟨(abs_le.mp hb).1, (abs_le.mp hb).2⟩
    set a := 2 / Real.pi ^ 2 * b ^ 2
    have ha0 : 0 ≤ a := by positivity
    have ha1 : a ≤ 1 := by
      dsimp [a]; rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      have : b ^ 2 ≤ (Real.pi / 2) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg b, Real.pi_pos]
      nlinarith
    have hpow : Real.cos b ^ n ≤ (1 - a) ^ n := pow_le_pow_left₀ hcos_nn hcos_le n
    have hmul : (1 - a) ^ n * (1 + a) ^ n ≤ 1 := by
      rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
    have hbern : 1 + (n : ℝ) * a ≤ (1 + a) ^ n := one_add_mul_le_pow (by linarith) n
    have hpos : 0 < 1 + (n : ℝ) * a := by positivity
    exact (le_div_iff₀ hpos).mpr
      (le_trans (mul_le_mul hpow hbern hpos.le (pow_nonneg (by linarith) n)) hmul)
  have hle := le_trans hcb hcu
  have hpos : 0 < 1 + (n : ℝ) * (2 / Real.pi ^ 2 * b ^ 2) := by positivity
  have hmul := (le_div_iff₀ hpos).mp hle
  have hlin : (n : ℝ) * (2 / Real.pi ^ 2 * b ^ 2) ≤ (4 / 3) * (M / (n : ℝ)) := by
    have h1 : (1 - M / (n : ℝ)) * ((n : ℝ) * (2 / Real.pi ^ 2 * b ^ 2)) ≤ M / (n : ℝ) := by
      linarith
    have h2 : (3 / 4 : ℝ) * ((n : ℝ) * (2 / Real.pi ^ 2 * b ^ 2)) ≤
        (1 - M / (n : ℝ)) * ((n : ℝ) * (2 / Real.pi ^ 2 * b ^ 2)) := by
      nlinarith [show 0 ≤ (n : ℝ) * (2 / Real.pi ^ 2 * b ^ 2) by positivity]
    linarith
  have hstep : (2 / Real.pi ^ 2) * ((n : ℝ) * b) ^ 2 ≤ (4 / 3) * M := by
    have := mul_le_mul_of_nonneg_left hlin hn_pos.le
    have halg1 : (n : ℝ) * ((n : ℝ) * (2 / Real.pi ^ 2 * b ^ 2)) =
        (2 / Real.pi ^ 2) * ((n : ℝ) * b) ^ 2 := by ring
    have halg2 : (n : ℝ) * ((4 / 3) * (M / (n : ℝ))) = (4 / 3) * M := by field_simp
    linarith
  have hmul2 := mul_le_mul_of_nonneg_left hstep (show 0 ≤ Real.pi ^ 2 / 2 by positivity)
  have hcancel : (Real.pi ^ 2 / 2) * ((2 / Real.pi ^ 2) * ((n : ℝ) * b) ^ 2) =
      ((n : ℝ) * b) ^ 2 := by field_simp
  have hrhs : (Real.pi ^ 2 / 2) * ((4 / 3) * M) = (2 / 3) * Real.pi ^ 2 * M := by ring
  linarith

private lemma gamma_bound_of_sin_ge {n : ℕ} (hn : 1 ≤ n) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ2 : γ < 2 * Real.pi)
    (hsg : 1 - 11 / (2 * (n : ℝ)) ≤ |Real.sin (γ / 2)|) :
    |γ - Real.pi| ≤ 12 / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsin_nn : 0 ≤ Real.sin (γ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [abs_of_nonneg hsin_nn] at hsg
  have hcos_eq : Real.sin (γ / 2) = Real.cos ((γ - Real.pi) / 2) := by
    rw [show (γ - Real.pi) / 2 = γ / 2 - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
  rw [hcos_eq] at hsg
  have habs : |(γ - Real.pi) / 2| ≤ Real.pi := by rw [abs_le]; constructor <;> linarith
  have hcu := Real.cos_le_one_sub_mul_cos_sq habs
  have hsq : ((γ - Real.pi) / 2) ^ 2 ≤ Real.pi ^ 2 / 2 * (11 / (2 * (n : ℝ))) := by
    have hstep : 2 / Real.pi ^ 2 * ((γ - Real.pi) / 2) ^ 2 ≤ 11 / (2 * (n : ℝ)) := by linarith
    have := mul_le_mul_of_nonneg_left hstep (show 0 ≤ Real.pi ^ 2 / 2 by positivity)
    have hcancel : (Real.pi ^ 2 / 2) * (2 / Real.pi ^ 2 * ((γ - Real.pi) / 2) ^ 2) =
        ((γ - Real.pi) / 2) ^ 2 := by field_simp
    linarith
  have hsq2 : (γ - Real.pi) ^ 2 ≤ 144 / (n : ℝ) := by
    have hpi2 : Real.pi ^ 2 ≤ 10 := by have := Real.pi_lt_d2; nlinarith [Real.pi_pos]
    have halg1 : (γ - Real.pi) ^ 2 = 4 * ((γ - Real.pi) / 2) ^ 2 := by ring
    have halg2 : 4 * (Real.pi ^ 2 / 2 * (11 / (2 * (n : ℝ)))) = 11 * Real.pi ^ 2 / (n : ℝ) := by
      ring
    have h1 : (γ - Real.pi) ^ 2 ≤ 11 * Real.pi ^ 2 / (n : ℝ) := by linarith
    calc (γ - Real.pi) ^ 2 ≤ 11 * Real.pi ^ 2 / (n : ℝ) := h1
      _ ≤ 11 * 10 / (n : ℝ) := by gcongr
      _ ≤ 144 / (n : ℝ) := by gcongr; norm_num
  have hsq_rhs : (12 / Real.sqrt (n : ℝ)) ^ 2 = 144 / (n : ℝ) := by
    rw [div_pow, Real.sq_sqrt hn_pos.le]; norm_num
  rw [← sq_abs] at hsq2
  nlinarith only [hsq2, hsq_rhs, abs_nonneg (γ - Real.pi),
    show (0 : ℝ) ≤ 12 / Real.sqrt (n : ℝ) by positivity]

/-- Steps 1–2 of depth-2 localization: modulus, phase-angle, and `n b₁, n β₂` bounds. -/
private lemma localize_two_moduli {n : ℕ} (hn : (10 : ℕ) ^ 28 ≤ n) {t : Fin n → Bool}
    {γ₁ β₁ γ₂ β₂ : ℝ} (hopt : IsOptimalParams t (QAOAParams.ofTwo γ₁ β₁ γ₂ β₂))
    (hβ₂_half : β₂ ≤ Real.pi / 2) :
    let b₁ : ℝ := if β₁ ≤ Real.pi / 2 then β₁ else β₁ - Real.pi
    |b₁| ≤ Real.pi / 2 ∧
      5 - 11 / (n : ℝ) ≤ ‖s2 n γ₁ b₁ γ₂ β₂‖ ∧
      |γ₁ - Real.pi| ≤ 12 / Real.sqrt (n : ℝ) ∧
      |γ₂ - Real.pi| ≤ 12 / Real.sqrt (n : ℝ) ∧
      1 - 11 / (2 * (n : ℝ)) ≤ Real.cos β₂ ^ n ∧
      1 - 100 / (n : ℝ) ≤ Real.cos b₁ ^ n ∧
      (n : ℝ) * β₂ ≤ 6.1 ∧
      |(n : ℝ) * b₁| ≤ 25.9 := by
  intro b₁
  have hn1 : 1 ≤ n := by omega
  have hn10 : 10 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_big := n_big_real hn
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hdomγ₁ := hopt.1.1 0; have hdomγ₂ := hopt.1.1 1
  have hdomβ₁ := hopt.1.2 0; have hdomβ₂ := hopt.1.2 1
  simp only [QAOAParams.ofTwo_gamma_zero, QAOAParams.ofTwo_gamma_one,
    QAOAParams.ofTwo_beta_zero, QAOAParams.ofTwo_beta_one] at hdomγ₁ hdomγ₂ hdomβ₁ hdomβ₂
  have hb₁_abs : |b₁| ≤ Real.pi / 2 := by
    dsimp [b₁]; split_ifs with h
    · rw [abs_of_nonneg hdomβ₁.1]; exact h
    · rw [abs_le]; constructor <;> linarith
  have hb₁_norm : ‖s2 n γ₁ b₁ γ₂ β₂‖ = ‖s2 n γ₁ β₁ γ₂ β₂‖ := by
    dsimp [b₁]; split_ifs with h
    · rfl
    · have hupd := norm_scaledAmplitude_add_pi_beta (n := n)
        (QAOAParams.ofTwo γ₁ β₁ γ₂ β₂) 0 (-1)
      have heq :
          ({ gamma := (QAOAParams.ofTwo γ₁ β₁ γ₂ β₂).gamma
             beta := Function.update (QAOAParams.ofTwo γ₁ β₁ γ₂ β₂).beta 0
               ((QAOAParams.ofTwo γ₁ β₁ γ₂ β₂).beta 0 + (-1 : ℤ) * Real.pi) } : QAOAParams 2) =
            QAOAParams.ofTwo γ₁ (β₁ - Real.pi) γ₂ β₂ := by
        ext k <;> fin_cases k <;> simp; ring
      rw [heq] at hupd
      simpa [s2_eq] using hupd
  have hopt_le := qaoaOverlap_le_of_isOptimalParams hopt
    (QAOAParams.ofTwo Real.pi (Real.pi / (n : ℝ)) Real.pi (Real.pi / (n : ℝ)))
  rw [qaoaOverlap_eq_scaled, qaoaOverlap_eq_scaled, ← s2_eq, ← s2_eq,
    div_le_div_iff_of_pos_right (by positivity)] at hopt_le
  have htest := test_lower_bound_two hn10
  have hs2_lb_sharp : 5 - Real.pi ^ 2 / (n : ℝ) - 800 / (n : ℝ) ^ 2 ≤ ‖s2 n γ₁ b₁ γ₂ β₂‖ := by
    rw [hb₁_norm]
    have hnn : 0 ≤ 5 - Real.pi ^ 2 / (n : ℝ) - 800 / (n : ℝ) ^ 2 := by
      have h1 : Real.pi ^ 2 / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]; nlinarith only [hpi4, Real.pi_pos, hn_big]
      have h2 : 800 / (n : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith only [hn_big]
      linarith only [h1, h2]
    have hsq : (5 - Real.pi ^ 2 / (n : ℝ) - 800 / (n : ℝ) ^ 2) ^ 2 ≤
        ‖s2 n γ₁ β₁ γ₂ β₂‖ ^ 2 :=
      le_trans (by nlinarith only [htest, hnn]) hopt_le
    nlinarith only [hsq, hnn, norm_nonneg (s2 n γ₁ β₁ γ₂ β₂)]
  have hs2_lb : 5 - 11 / (n : ℝ) ≤ ‖s2 n γ₁ b₁ γ₂ β₂‖ := by
    have hpi_ub : Real.pi ^ 2 < 10 := by have := Real.pi_lt_d2; nlinarith only [this, Real.pi_pos]
    have h800 : 800 / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith only [hn_big, hn_pos]
    have h10 : Real.pi ^ 2 / (n : ℝ) ≤ 10 / (n : ℝ) := by gcongr
    have h11 : 10 / (n : ℝ) + 1 / (n : ℝ) = 11 / (n : ℝ) := by ring
    linarith only [hs2_lb_sharp, h800, h10, h11]
  set c₁ := Real.cos b₁ ^ n
  set c₂ := Real.cos β₂ ^ n
  have hcos_b1_nn : 0 ≤ Real.cos b₁ :=
    Real.cos_nonneg_of_mem_Icc ⟨(abs_le.mp hb₁_abs).1, (abs_le.mp hb₁_abs).2⟩
  have hcos_b2_nn : 0 ≤ Real.cos β₂ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hβ₂_half⟩
  have hc1_nn : 0 ≤ c₁ := pow_nonneg hcos_b1_nn n
  have hc1_le1 : c₁ ≤ 1 := pow_le_one₀ hcos_b1_nn (Real.cos_le_one b₁)
  have hc2_nn : 0 ≤ c₂ := pow_nonneg hcos_b2_nn n
  have hc2_le1 : c₂ ≤ 1 := pow_le_one₀ hcos_b2_nn (Real.cos_le_one β₂)
  set w : ℂ := ((Real.cos (b₁ + β₂) : ℂ) ^ n) +
      ((Real.cos b₁ : ℂ) ^ n) * ((Real.cos β₂ : ℂ) ^ n) *
        (Complex.exp (-Complex.I * (γ₂ : ℂ)) - 1)
  have hw_le_cs : ‖w‖ ≤ c₁ * c₂ + Real.sqrt (1 - c₁ ^ 2) * Real.sqrt (1 - c₂ ^ 2) := by
    have h := norm_transition_le n b₁ γ₂ β₂
    rwa [abs_of_nonneg hc1_nn, abs_of_nonneg hc2_nn] at h
  have hw_le1 : ‖w‖ ≤ 1 := by
    have hc := cauchy_le_one (c₁ := c₁) (c₂ := c₂) (by rw [abs_of_nonneg hc1_nn]; exact hc1_le1)
      (by rw [abs_of_nonneg hc2_nn]; exact hc2_le1)
    rw [abs_of_nonneg hc1_nn, abs_of_nonneg hc2_nn] at hc
    exact le_trans hw_le_cs hc
  have hs2_tri : ‖s2 n γ₁ b₁ γ₂ β₂‖ ≤
      1 + 2 * |Real.sin (γ₂ / 2)| * c₂ + 2 * |Real.sin (γ₁ / 2)| * ‖w‖ := by
    rw [s2_eq_three_terms]
    have h1 : ‖Complex.exp (-Complex.I * (n : ℂ) * ((b₁ + β₂ : ℝ) : ℂ))‖ = 1 := by
      rw [show -Complex.I * (n : ℂ) * ((b₁ + β₂ : ℝ) : ℂ) =
        ((-(n : ℝ) * (b₁ + β₂) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have h2 : ‖Complex.exp (-Complex.I * (n : ℂ) * (b₁ : ℂ)) * ((Real.cos β₂ : ℂ) ^ n) *
        (Complex.exp (-Complex.I * (γ₂ : ℂ)) - 1)‖ = 2 * |Real.sin (γ₂ / 2)| * c₂ := by
      rw [norm_mul, norm_mul,
        show -Complex.I * (n : ℂ) * (b₁ : ℂ) = ((-(n : ℝ) * b₁ : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hcos_b2_nn, norm_exp_neg_I_sub_one_eq]; ring
    have h3 : ‖(Complex.exp (-Complex.I * (γ₁ : ℂ)) - 1) * w‖ =
        2 * |Real.sin (γ₁ / 2)| * ‖w‖ := by
      rw [norm_mul, norm_exp_neg_I_sub_one_eq]
    calc ‖_ + _ + _‖ ≤ ‖Complex.exp (-Complex.I * (n : ℂ) * ((b₁ + β₂ : ℝ) : ℂ)) +
            Complex.exp (-Complex.I * (n : ℂ) * (b₁ : ℂ)) * ((Real.cos β₂ : ℂ) ^ n) *
              (Complex.exp (-Complex.I * (γ₂ : ℂ)) - 1)‖ +
            ‖(Complex.exp (-Complex.I * (γ₁ : ℂ)) - 1) * w‖ := norm_add_le _ _
      _ ≤ ‖Complex.exp (-Complex.I * (n : ℂ) * ((b₁ + β₂ : ℝ) : ℂ))‖ +
            ‖Complex.exp (-Complex.I * (n : ℂ) * (b₁ : ℂ)) * ((Real.cos β₂ : ℂ) ^ n) *
              (Complex.exp (-Complex.I * (γ₂ : ℂ)) - 1)‖ +
            ‖(Complex.exp (-Complex.I * (γ₁ : ℂ)) - 1) * w‖ := by
            linarith [norm_add_le (Complex.exp (-Complex.I * (n : ℂ) * ((b₁ + β₂ : ℝ) : ℂ)))
              (Complex.exp (-Complex.I * (n : ℂ) * (b₁ : ℂ)) * ((Real.cos β₂ : ℂ) ^ n) *
                (Complex.exp (-Complex.I * (γ₂ : ℂ)) - 1))]
      _ = 1 + 2 * |Real.sin (γ₂ / 2)| * c₂ + 2 * |Real.sin (γ₁ / 2)| * ‖w‖ := by
            rw [h1, h2, h3]
  have hsin1_le1 : |Real.sin (γ₁ / 2)| ≤ 1 := Real.abs_sin_le_one _
  have hsin2_le1 : |Real.sin (γ₂ / 2)| ≤ 1 := Real.abs_sin_le_one _
  have h2div : 2 * (11 / (2 * (n : ℝ))) = 11 / (n : ℝ) := by ring
  have hc2_ge : 1 - 11 / (2 * (n : ℝ)) ≤ c₂ := by
    have hA : |Real.sin (γ₂ / 2)| * c₂ ≤ c₂ := mul_le_of_le_one_left hc2_nn hsin2_le1
    have hB : |Real.sin (γ₁ / 2)| * ‖w‖ ≤ 1 := by
      nlinarith only [hsin1_le1, hw_le1, norm_nonneg w, abs_nonneg (Real.sin (γ₁ / 2))]
    linarith only [hs2_lb, hs2_tri, hA, hB, h2div]
  have hw_ge : 1 - 11 / (2 * (n : ℝ)) ≤ ‖w‖ := by
    have hA : |Real.sin (γ₂ / 2)| * c₂ ≤ 1 := by
      nlinarith only [hsin2_le1, hc2_nn, hc2_le1, abs_nonneg (Real.sin (γ₂ / 2))]
    have hB : |Real.sin (γ₁ / 2)| * ‖w‖ ≤ ‖w‖ := mul_le_of_le_one_left (norm_nonneg w) hsin1_le1
    linarith only [hs2_lb, hs2_tri, hA, hB, h2div]
  have hsin1_ge : 1 - 11 / (2 * (n : ℝ)) ≤ |Real.sin (γ₁ / 2)| := by
    have hA : |Real.sin (γ₂ / 2)| * c₂ ≤ 1 := by
      nlinarith only [hsin2_le1, hc2_nn, hc2_le1, abs_nonneg (Real.sin (γ₂ / 2))]
    have hB : |Real.sin (γ₁ / 2)| * ‖w‖ ≤ |Real.sin (γ₁ / 2)| :=
      mul_le_of_le_one_right (abs_nonneg _) hw_le1
    linarith only [hs2_lb, hs2_tri, hA, hB, h2div]
  have hsin2_ge : 1 - 11 / (2 * (n : ℝ)) ≤ |Real.sin (γ₂ / 2)| := by
    have hA : |Real.sin (γ₂ / 2)| * c₂ ≤ |Real.sin (γ₂ / 2)| :=
      mul_le_of_le_one_right (abs_nonneg _) hc2_le1
    have hB : |Real.sin (γ₁ / 2)| * ‖w‖ ≤ 1 := by
      nlinarith only [hsin1_le1, hw_le1, norm_nonneg w, abs_nonneg (Real.sin (γ₁ / 2))]
    linarith only [hs2_lb, hs2_tri, hA, hB, h2div]
  have hγ1_bd := gamma_bound_of_sin_ge hn1 hdomγ₁.1 hdomγ₁.2 hsin1_ge
  have hγ2_bd := gamma_bound_of_sin_ge hn1 hdomγ₂.1 hdomγ₂.2 hsin2_ge
  have hnb2_le : (n : ℝ) * β₂ ≤ 6.1 := by
    have hsq := cos_pow_to_nb_sq hn1 (b := β₂) (M := 11 / 2)
      (by rw [abs_of_nonneg hdomβ₂.1]; exact hβ₂_half)
      (by rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 4)]; linarith only [hn_big])
      (by convert hc2_ge using 1; ring)
    have hpi2 : Real.pi ^ 2 < 9.93 := by have := Real.pi_lt_d2; nlinarith only [this, Real.pi_pos]
    have h37 : ((n : ℝ) * β₂) ^ 2 ≤ 6.1 ^ 2 := by nlinarith only [hsq, hpi2]
    nlinarith only [h37, mul_nonneg hn_pos.le hdomβ₂.1]
  have hc1_ge : 1 - 100 / (n : ℝ) ≤ c₁ := by
    set s₁ := Real.sqrt (1 - c₁ ^ 2)
    set s₂ := Real.sqrt (1 - c₂ ^ 2)
    have h1c1 : 0 ≤ 1 - c₁ ^ 2 := by nlinarith only [hc1_nn, hc1_le1]
    have h1c2 : 0 ≤ 1 - c₂ ^ 2 := by nlinarith only [hc2_nn, hc2_le1]
    have hlag : (c₁ * c₂ + s₁ * s₂) ^ 2 + (c₁ * s₂ - c₂ * s₁) ^ 2 = 1 := by
      have hA : c₁ ^ 2 + s₁ ^ 2 = 1 := by rw [Real.sq_sqrt h1c1]; ring
      have hB : c₂ ^ 2 + s₂ ^ 2 = 1 := by rw [Real.sq_sqrt h1c2]; ring
      linear_combination (c₂ ^ 2 + s₂ ^ 2) * hA + hB
    have hw2 : 1 - 11 / (n : ℝ) ≤ (c₁ * c₂ + s₁ * s₂) ^ 2 := by
      have h1 : 1 - 11 / (2 * (n : ℝ)) ≤ c₁ * c₂ + s₁ * s₂ := le_trans hw_ge hw_le_cs
      have hnn : 0 ≤ 1 - 11 / (2 * (n : ℝ)) := by
        have : 11 / (2 * (n : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith only [hn_big]
        linarith only [this]
      nlinarith only [h1, hnn, h2div, sq_nonneg (11 / (2 * (n : ℝ)))]
    have hdiff_sq : (c₁ * s₂ - c₂ * s₁) ^ 2 ≤ 11 / (n : ℝ) := by linarith only [hlag, hw2]
    have hs2_sq : s₂ ^ 2 ≤ 11 / (n : ℝ) := by
      rw [Real.sq_sqrt h1c2]
      have hfac : 1 - c₂ ^ 2 = (1 - c₂) * (1 + c₂) := by ring
      nlinarith only [hfac, hc2_ge, hc2_le1, hc2_nn, h2div]
    have hs1_sq : s₁ ^ 2 ≤ 100 / (n : ℝ) := by
      have hc2_half : 9 / 10 ≤ c₂ := by
        have : 11 / (2 * (n : ℝ)) ≤ 1 / 10 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 10)]
          linarith only [hn_big]
        linarith only [hc2_ge, this]
      have hsq11 : Real.sqrt (11 / (n : ℝ)) ^ 2 = 11 / (n : ℝ) := Real.sq_sqrt (by positivity)
      have h1 : |c₁ * s₂ - c₂ * s₁| ≤ Real.sqrt (11 / (n : ℝ)) := by
        rw [← sq_abs] at hdiff_sq
        nlinarith only [hdiff_sq, hsq11, abs_nonneg (c₁ * s₂ - c₂ * s₁),
          Real.sqrt_nonneg (11 / (n : ℝ))]
      have h2 : c₁ * s₂ ≤ Real.sqrt (11 / (n : ℝ)) := by
        have hs2_le : s₂ ≤ Real.sqrt (11 / (n : ℝ)) := by
          nlinarith only [hs2_sq, hsq11, Real.sqrt_nonneg (1 - c₂ ^ 2),
            Real.sqrt_nonneg (11 / (n : ℝ))]
        exact le_trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) hc1_le1) hs2_le
      have h3 : c₂ * s₁ ≤ 2 * Real.sqrt (11 / (n : ℝ)) := by linarith only [(abs_le.mp h1).1, h2]
      have h4 : (9 / 10 : ℝ) * s₁ ≤ 2 * Real.sqrt (11 / (n : ℝ)) := by
        nlinarith only [h3, hc2_half, Real.sqrt_nonneg (1 - c₁ ^ 2)]
      have h5 : s₁ ≤ (20 / 9) * Real.sqrt (11 / (n : ℝ)) := by linarith only [h4]
      have h6 : s₁ ^ 2 ≤ (400 / 81) * (11 / (n : ℝ)) := by
        nlinarith only [h5, hsq11, Real.sqrt_nonneg (1 - c₁ ^ 2), Real.sqrt_nonneg (11 / (n : ℝ))]
      have h7 : (400 / 81 : ℝ) * (11 / (n : ℝ)) ≤ 100 / (n : ℝ) := by
        have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
        linarith only [this,
          show (400 / 81 : ℝ) * (11 / (n : ℝ)) = (4400 / 81) * (1 / (n : ℝ)) by ring,
          show 100 / (n : ℝ) = 100 * (1 / (n : ℝ)) by ring]
      linarith only [h6, h7]
    have h1c1_le : 1 - c₁ ^ 2 ≤ 100 / (n : ℝ) := by rwa [Real.sq_sqrt h1c1] at hs1_sq
    nlinarith only [h1c1_le, hc1_nn, hc1_le1]
  have hnb1_abs : |(n : ℝ) * b₁| ≤ 25.9 := by
    have hsq := cos_pow_to_nb_sq hn1 (b := b₁) (M := 100) hb₁_abs
      (by rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 4)]; linarith only [hn_big])
      hc1_ge
    have hpi2 : Real.pi ^ 2 < 9.93 := by have := Real.pi_lt_d2; nlinarith only [this, Real.pi_pos]
    have h259 : ((n : ℝ) * b₁) ^ 2 ≤ 25.9 ^ 2 := by nlinarith only [hsq, hpi2]
    rw [← sq_abs] at h259
    nlinarith only [h259, abs_nonneg ((n : ℝ) * b₁)]
  exact ⟨hb₁_abs, hs2_lb, hγ1_bd, hγ2_bd, hc2_ge, hc1_ge, hnb2_le, hnb1_abs⟩

/-- Step 3 of depth-2 localization: complex phase alignment gives odd-multiple `m : ℤ` and
`|n β₂ - π| ≤ 60 / √√n`. -/
private lemma localize_two_phases {n : ℕ} (hn : (10 : ℕ) ^ 28 ≤ n)
    {γ₁ b₁ γ₂ β₂ : ℝ} (hβ₂0 : 0 ≤ β₂)
    (hs2_lb : 5 - 11 / (n : ℝ) ≤ ‖s2 n γ₁ b₁ γ₂ β₂‖)
    (hγ1_bd : |γ₁ - Real.pi| ≤ 12 / Real.sqrt (n : ℝ))
    (hγ2_bd : |γ₂ - Real.pi| ≤ 12 / Real.sqrt (n : ℝ))
    (hc2_ge : 1 - 11 / (2 * (n : ℝ)) ≤ Real.cos β₂ ^ n)
    (hc1_ge : 1 - 100 / (n : ℝ) ≤ Real.cos b₁ ^ n)
    (hnb2_le : (n : ℝ) * β₂ ≤ 6.1) (hnb1_abs : |(n : ℝ) * b₁| ≤ 25.9)
    (hcos_b1_nn : 0 ≤ Real.cos b₁) (hcos_b2_nn : 0 ≤ Real.cos β₂) :
    ∃ m : ℤ,
      |(n : ℝ) * b₁ - (2 * (m : ℝ) + 1) * Real.pi| ≤ 24 / Real.sqrt (Real.sqrt (n : ℝ)) ∧
      |(n : ℝ) * β₂ - Real.pi| ≤ 60 / Real.sqrt (Real.sqrt (n : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_big := n_big_real hn
  have hsqrt_big := sqrt_big_real hn
  have hfourth_big := fourth_big_real hn
  set c₁ := Real.cos b₁ ^ n
  set c₂ := Real.cos β₂ ^ n
  have hc1_nn : 0 ≤ c₁ := pow_nonneg hcos_b1_nn n
  have hc1_le1 : c₁ ≤ 1 := pow_le_one₀ hcos_b1_nn (Real.cos_le_one b₁)
  have hc2_nn : 0 ≤ c₂ := pow_nonneg hcos_b2_nn n
  have hc2_le1 : c₂ ≤ 1 := pow_le_one₀ hcos_b2_nn (Real.cos_le_one β₂)
  have hnb12_abs : |(n : ℝ) * (b₁ + β₂)| ≤ 32 := by
    calc |(n : ℝ) * (b₁ + β₂)| = |(n : ℝ) * b₁ + (n : ℝ) * β₂| := by ring_nf
      _ ≤ |(n : ℝ) * b₁| + |(n : ℝ) * β₂| := abs_add_le _ _
      _ ≤ 25.9 + 6.1 := by
          rw [abs_of_nonneg (mul_nonneg hn_pos.le hβ₂0)]; linarith only [hnb1_abs, hnb2_le]
      _ = 32 := by norm_num
  have hc12_ge : 1 - 512 / (n : ℝ) ≤ Real.cos (b₁ + β₂) ^ n := by
    have h1 := cos_pow_div_lower hn1 (t := (n : ℝ) * (b₁ + β₂))
      (by linarith only [hnb12_abs, hn_big])
    rw [show (n : ℝ) * (b₁ + β₂) / (n : ℝ) = b₁ + β₂ by field_simp] at h1
    have hsq : ((n : ℝ) * (b₁ + β₂)) ^ 2 ≤ 1024 := by
      rw [← sq_abs]; nlinarith only [hnb12_abs, abs_nonneg ((n : ℝ) * (b₁ + β₂))]
    have hdiv : ((n : ℝ) * (b₁ + β₂)) ^ 2 / (2 * (n : ℝ)) ≤ 512 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith only [hsq, hn_pos]
    linarith only [h1, hdiv]
  have hc12_le1 : Real.cos (b₁ + β₂) ^ n ≤ 1 := by
    have habs : |b₁ + β₂| ≤ 1 := by
      have h1 : |b₁ + β₂| ≤ 32 / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]; simpa [abs_mul, abs_of_pos hn_pos, mul_comm] using hnb12_abs
      have h2 : 32 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith only [hn_big]
      linarith only [h1, h2]
    have hnn : 0 ≤ Real.cos (b₁ + β₂) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp habs).1, Real.pi_gt_three],
        by linarith [(abs_le.mp habs).2, Real.pi_gt_three]⟩
    exact pow_le_one₀ hnn (Real.cos_le_one _)
  set a : ℂ := Complex.exp (-Complex.I * (n : ℂ) * ((b₁ + β₂ : ℝ) : ℂ))
  set b : ℂ := -Complex.exp (-Complex.I * (n : ℂ) * (b₁ : ℂ))
  have ha_norm : ‖a‖ = 1 := by
    dsimp [a]
    rw [show -Complex.I * (n : ℂ) * ((b₁ + β₂ : ℝ) : ℂ) =
      ((-(n : ℝ) * (b₁ + β₂) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hb_norm : ‖b‖ = 1 := by
    dsimp [b]
    rw [norm_neg, show -Complex.I * (n : ℂ) * (b₁ : ℂ) =
      ((-(n : ℝ) * b₁ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hE_err : ∀ γ : ℝ, |γ - Real.pi| ≤ 12 / Real.sqrt (n : ℝ) →
      ‖(Complex.exp (-Complex.I * (γ : ℂ)) - 1) - (-2 : ℂ)‖ ≤ 12 / Real.sqrt (n : ℝ) := by
    intro γ hγ
    have hpi_exp : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [show -Complex.I * (Real.pi : ℂ) = -(Real.pi * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    have hrewrite : (Complex.exp (-Complex.I * (γ : ℂ)) - 1) - (-2 : ℂ) =
        Complex.exp (-Complex.I * (γ : ℂ)) - Complex.exp (-Complex.I * (Real.pi : ℂ)) := by
      rw [hpi_exp]; ring
    rw [hrewrite]
    exact le_trans (norm_exp_neg_I_sub_le γ Real.pi) hγ
  have hE1_err := hE_err γ₁ hγ1_bd
  have hE2_err := hE_err γ₂ hγ2_bd
  have hinv_le : 1500 / (n : ℝ) ≤ 1 / Real.sqrt (n : ℝ) := by
    rw [div_le_div_iff₀ hn_pos (Real.sqrt_pos.mpr hn_pos), one_mul]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    nlinarith only [hsqrt_big, hsq, Real.sqrt_nonneg (n : ℝ)]
  have hw_le1 : ‖((Real.cos (b₁ + β₂) : ℂ) ^ n) +
      ((Real.cos b₁ : ℂ) ^ n) * ((Real.cos β₂ : ℂ) ^ n) *
        (Complex.exp (-Complex.I * (γ₂ : ℂ)) - 1)‖ ≤ 1 := by
    have h1 := norm_transition_le n b₁ γ₂ β₂
    have h2 := cauchy_le_one (c₁ := c₁) (c₂ := c₂) (by rw [abs_of_nonneg hc1_nn]; exact hc1_le1)
      (by rw [abs_of_nonneg hc2_nn]; exact hc2_le1)
    exact le_trans h1 h2
  have hdiff_2ab : ‖s2 n γ₁ b₁ γ₂ β₂ - (2 + a + 2 * b)‖ ≤ 50 / Real.sqrt (n : ℝ) := by
    rw [s2_eq_three_terms]
    set E₁ : ℂ := Complex.exp (-Complex.I * (γ₁ : ℂ)) - 1
    set E₂ : ℂ := Complex.exp (-Complex.I * (γ₂ : ℂ)) - 1
    set c12 : ℝ := Real.cos (b₁ + β₂) ^ n
    have hE2_norm : ‖E₂‖ ≤ 2 := by
      dsimp [E₂]; rw [norm_exp_neg_I_sub_one_eq]; linarith [Real.abs_sin_le_one (γ₂ / 2)]
    have hdecomp :
        (a + (-b) * (c₂ : ℂ) * E₂ + E₁ * ((c12 : ℂ) + (c₁ : ℂ) * (c₂ : ℂ) * E₂)) -
          (2 + a + 2 * b) =
        (-b) * ((c₂ : ℂ) - 1) * E₂ + (-b) * (E₂ + 2) +
        (E₁ + 2) * ((c12 : ℂ) + (c₁ : ℂ) * (c₂ : ℂ) * E₂) +
        (-2 : ℂ) * (((c12 : ℂ) - 1) + ((c₁ : ℂ) * (c₂ : ℂ) - 1) * E₂ + (E₂ + 2)) := by
      ring
    have hrew :
        a + Complex.exp (-Complex.I * (n : ℂ) * (b₁ : ℂ)) * ((Real.cos β₂ : ℂ) ^ n) * E₂ +
          E₁ * (((Real.cos (b₁ + β₂) : ℂ) ^ n) +
            ((Real.cos b₁ : ℂ) ^ n) * ((Real.cos β₂ : ℂ) ^ n) * E₂) -
          (2 + a + 2 * b) =
        (a + (-b) * (c₂ : ℂ) * E₂ + E₁ * ((c12 : ℂ) + (c₁ : ℂ) * (c₂ : ℂ) * E₂)) -
          (2 + a + 2 * b) := by
      dsimp [b, c₁, c₂, c12]; push_cast; ring
    rw [hrew, hdecomp]
    have ht1 : ‖(-b) * ((c₂ : ℂ) - 1) * E₂‖ ≤ 11 / (n : ℝ) := by
      rw [norm_mul, norm_mul, norm_neg, hb_norm, one_mul,
        show (c₂ : ℂ) - 1 = ((c₂ - 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith only [hc2_le1])]
      have h1 : (1 - c₂) * ‖E₂‖ ≤ (11 / (2 * (n : ℝ))) * 2 :=
        mul_le_mul (by linarith only [hc2_ge]) hE2_norm (norm_nonneg _) (by positivity)
      linarith only [h1, show (11 / (2 * (n : ℝ))) * 2 = 11 / (n : ℝ) by ring]
    have ht2 : ‖(-b) * (E₂ + 2)‖ ≤ 12 / Real.sqrt (n : ℝ) := by
      rw [norm_mul, norm_neg, hb_norm, one_mul]
      simpa [sub_neg_eq_add] using hE2_err
    have ht3 : ‖(E₁ + 2) * ((c12 : ℂ) + (c₁ : ℂ) * (c₂ : ℂ) * E₂)‖ ≤ 12 / Real.sqrt (n : ℝ) := by
      rw [norm_mul]
      have hw' : ‖(c12 : ℂ) + (c₁ : ℂ) * (c₂ : ℂ) * E₂‖ ≤ 1 := by
        simpa [c₁, c₂, c12] using hw_le1
      calc ‖E₁ + 2‖ * ‖(c12 : ℂ) + (c₁ : ℂ) * (c₂ : ℂ) * E₂‖
          ≤ ‖E₁ + 2‖ * 1 := by gcongr
        _ = ‖E₁ - (-2)‖ := by ring_nf
        _ ≤ 12 / Real.sqrt (n : ℝ) := hE1_err
    have ht4 : ‖(-2 : ℂ) * (((c12 : ℂ) - 1) + ((c₁ : ℂ) * (c₂ : ℂ) - 1) * E₂ + (E₂ + 2))‖ ≤
        1464 / (n : ℝ) + 24 / Real.sqrt (n : ℝ) := by
      rw [norm_mul, norm_neg, Complex.norm_ofNat]
      have ha1 : ‖(c12 : ℂ) - 1‖ ≤ 512 / (n : ℝ) := by
        rw [show (c12 : ℂ) - 1 = ((c12 - 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith only [hc12_le1])]
        linarith only [hc12_ge]
      have ha2 : ‖((c₁ : ℂ) * (c₂ : ℂ) - 1) * E₂‖ ≤ 220 / (n : ℝ) := by
        have hle0 : c₁ * c₂ - 1 ≤ 0 := by nlinarith only [hc1_nn, hc1_le1, hc2_nn, hc2_le1]
        rw [norm_mul, show (c₁ : ℂ) * (c₂ : ℂ) - 1 = ((c₁ * c₂ - 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hle0]
        have hprod : 1 - c₁ * c₂ ≤ 110 / (n : ℝ) := by
          have hsp : 1 - c₁ * c₂ = (1 - c₁) + c₁ * (1 - c₂) := by ring
          have h12 : 11 / (2 * (n : ℝ)) ≤ 10 / (n : ℝ) := by
            have : (0 : ℝ) < 1 / (n : ℝ) := by positivity
            linarith only [this, show 11 / (2 * (n : ℝ)) = (11 / 2) * (1 / (n : ℝ)) by ring,
              show 10 / (n : ℝ) = 10 * (1 / (n : ℝ)) by ring]
          have hsum : 100 / (n : ℝ) + 10 / (n : ℝ) = 110 / (n : ℝ) := by ring
          nlinarith only [hsp, hc1_nn, hc1_le1, hc1_ge, hc2_ge, hc2_le1, h12, hsum]
        have h1 : (1 - c₁ * c₂) * ‖E₂‖ ≤ (110 / (n : ℝ)) * 2 :=
          mul_le_mul hprod hE2_norm (norm_nonneg _) (by positivity)
        linarith only [h1, show (110 / (n : ℝ)) * 2 = 220 / (n : ℝ) by ring]
      have ha3 : ‖E₂ + 2‖ ≤ 12 / Real.sqrt (n : ℝ) := by simpa [sub_neg_eq_add] using hE2_err
      have h1 := norm_add_le (((c12 : ℂ) - 1) + ((c₁ : ℂ) * (c₂ : ℂ) - 1) * E₂) (E₂ + 2)
      have h2 := norm_add_le ((c12 : ℂ) - 1) (((c₁ : ℂ) * (c₂ : ℂ) - 1) * E₂)
      linarith only [h1, h2, ha1, ha2, ha3,
        show 2 * (512 / (n : ℝ) + 220 / (n : ℝ) + 12 / Real.sqrt (n : ℝ)) =
          1464 / (n : ℝ) + 24 / Real.sqrt (n : ℝ) by ring]
    have htri1 := norm_add_le
      ((-b) * ((c₂ : ℂ) - 1) * E₂ + (-b) * (E₂ + 2) +
        (E₁ + 2) * ((c12 : ℂ) + (c₁ : ℂ) * (c₂ : ℂ) * E₂))
      ((-2 : ℂ) * (((c12 : ℂ) - 1) + ((c₁ : ℂ) * (c₂ : ℂ) - 1) * E₂ + (E₂ + 2)))
    have htri2 := norm_add_le ((-b) * ((c₂ : ℂ) - 1) * E₂ + (-b) * (E₂ + 2))
      ((E₁ + 2) * ((c12 : ℂ) + (c₁ : ℂ) * (c₂ : ℂ) * E₂))
    have htri3 := norm_add_le ((-b) * ((c₂ : ℂ) - 1) * E₂) ((-b) * (E₂ + 2))
    have h1475 : 11 / (n : ℝ) + 1464 / (n : ℝ) ≤ 1 / Real.sqrt (n : ℝ) := by
      have h1 : 11 / (n : ℝ) + 1464 / (n : ℝ) = 1475 / (n : ℝ) := by ring
      have h2 : 1475 / (n : ℝ) ≤ 1500 / (n : ℝ) := by gcongr; norm_num
      linarith only [h1, h2, hinv_le]
    have h49 : 12 / Real.sqrt (n : ℝ) + 12 / Real.sqrt (n : ℝ) + 24 / Real.sqrt (n : ℝ) +
        1 / Real.sqrt (n : ℝ) = 49 / Real.sqrt (n : ℝ) := by ring
    have h50 : 49 / Real.sqrt (n : ℝ) + 1 / Real.sqrt (n : ℝ) = 50 / Real.sqrt (n : ℝ) := by ring
    linarith only [htri1, htri2, htri3, ht1, ht2, ht3, ht4, h1475, h49, h50,
      show (0 : ℝ) ≤ 1 / Real.sqrt (n : ℝ) by positivity]
  have h2ab_lb : 5 - 51 / Real.sqrt (n : ℝ) ≤ ‖(2 : ℂ) + a + 2 * b‖ := by
    have htri : ‖s2 n γ₁ b₁ γ₂ β₂‖ ≤
        ‖(2 : ℂ) + a + 2 * b‖ + ‖s2 n γ₁ b₁ γ₂ β₂ - (2 + a + 2 * b)‖ := by
      simpa using norm_add_le ((2 : ℂ) + a + 2 * b) (s2 n γ₁ b₁ γ₂ β₂ - (2 + a + 2 * b))
    have h11 : 11 / (n : ℝ) ≤ 1 / Real.sqrt (n : ℝ) :=
      le_trans (by gcongr; norm_num) hinv_le
    have h51 : 50 / Real.sqrt (n : ℝ) + 1 / Real.sqrt (n : ℝ) = 51 / Real.sqrt (n : ℝ) := by ring
    linarith only [hs2_lb, htri, hdiff_2ab, h11, h51]
  have h2ab_sq : 25 - 510 / Real.sqrt (n : ℝ) ≤ ‖(2 : ℂ) + a + 2 * b‖ ^ 2 := by
    have hnn : 0 ≤ 5 - 51 / Real.sqrt (n : ℝ) := by
      have : 51 / Real.sqrt (n : ℝ) ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr hn_pos)]; linarith only [hsqrt_big]
      linarith only [this]
    have h510 : 10 * (51 / Real.sqrt (n : ℝ)) = 510 / Real.sqrt (n : ℝ) := by ring
    nlinarith only [h2ab_lb, hnn, h510, sq_nonneg (51 / Real.sqrt (n : ℝ))]
  have halign := norm_sq_two_add_unit_le ha_norm hb_norm
  have ha_re : a.re = Real.cos ((n : ℝ) * (b₁ + β₂)) := by
    dsimp [a]
    rw [show -Complex.I * (n : ℂ) * ((b₁ + β₂ : ℝ) : ℂ) =
      ((-(n : ℝ) * (b₁ + β₂) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, show -(n : ℝ) * (b₁ + β₂) = -((n : ℝ) * (b₁ + β₂)) by ring,
      Real.cos_neg]
  have hb_re : b.re = Real.cos ((n : ℝ) * b₁ - Real.pi) := by
    dsimp [b]
    rw [show -Complex.I * (n : ℂ) * (b₁ : ℂ) =
      ((-(n : ℝ) * b₁ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, show -(n : ℝ) * b₁ = -((n : ℝ) * b₁) by ring,
      Real.cos_neg, Real.cos_sub_pi]
  have h1a : 1 - Real.cos ((n : ℝ) * (b₁ + β₂)) ≤ 128 / Real.sqrt (n : ℝ) := by
    have hb1 : b.re ≤ 1 := by rw [hb_re]; exact Real.cos_le_one _
    have h512 : 4 * (128 / Real.sqrt (n : ℝ)) = 512 / Real.sqrt (n : ℝ) := by ring
    have hle512 : 510 / Real.sqrt (n : ℝ) ≤ 512 / Real.sqrt (n : ℝ) := by gcongr; norm_num
    rw [← ha_re]; linarith only [h2ab_sq, halign, hb1, h512, hle512]
  have h1b : 1 - Real.cos ((n : ℝ) * b₁ - Real.pi) ≤ 64 / Real.sqrt (n : ℝ) := by
    have ha1 : a.re ≤ 1 := by rw [ha_re]; exact Real.cos_le_one _
    have h512 : 8 * (64 / Real.sqrt (n : ℝ)) = 512 / Real.sqrt (n : ℝ) := by ring
    have hle512 : 510 / Real.sqrt (n : ℝ) ≤ 512 / Real.sqrt (n : ℝ) := by gcongr; norm_num
    rw [← hb_re]; linarith only [h2ab_sq, halign, ha1, h512, hle512]
  rcases exists_int_two_pi_close_of_one_sub_cos_le (by positivity) h1a with ⟨k, hk⟩
  rcases exists_int_two_pi_close_of_one_sub_cos_le (by positivity) h1b with ⟨m, hm⟩
  have hsq128 : 3 * Real.sqrt (128 / Real.sqrt (n : ℝ)) ≤ 36 / Real.sqrt (Real.sqrt (n : ℝ)) := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 128)]
    have h1 : Real.sqrt 128 ≤ 12 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h2 : 3 * (Real.sqrt 128 / Real.sqrt (Real.sqrt (n : ℝ))) ≤
        3 * (12 / Real.sqrt (Real.sqrt (n : ℝ))) := by gcongr
    linarith only [h2,
      show 3 * (12 / Real.sqrt (Real.sqrt (n : ℝ))) = 36 / Real.sqrt (Real.sqrt (n : ℝ)) by ring]
  have hsq64 : 3 * Real.sqrt (64 / Real.sqrt (n : ℝ)) = 24 / Real.sqrt (Real.sqrt (n : ℝ)) := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 64), show (64 : ℝ) = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
    ring
  have hx1_bd : |(n : ℝ) * b₁ - (2 * (m : ℝ) + 1) * Real.pi| ≤
      24 / Real.sqrt (Real.sqrt (n : ℝ)) := by
    rw [hsq64] at hm
    convert hm using 2; ring
  have hk_bd : |(n : ℝ) * (b₁ + β₂) - (k : ℝ) * (2 * Real.pi)| ≤
      36 / Real.sqrt (Real.sqrt (n : ℝ)) := le_trans hk hsq128
  let ℓ : ℤ := k - m - 1
  have hβ2_odd : |(n : ℝ) * β₂ - (2 * (ℓ : ℝ) + 1) * Real.pi| ≤
      60 / Real.sqrt (Real.sqrt (n : ℝ)) := by
    have heq : (n : ℝ) * β₂ - (2 * (ℓ : ℝ) + 1) * Real.pi =
        ((n : ℝ) * (b₁ + β₂) - (k : ℝ) * (2 * Real.pi)) -
        ((n : ℝ) * b₁ - (2 * (m : ℝ) + 1) * Real.pi) := by
      dsimp [ℓ]; push_cast; ring
    rw [heq]
    calc |_ - _| ≤ _ + _ := abs_sub _ _
      _ ≤ 36 / Real.sqrt (Real.sqrt (n : ℝ)) + 24 / Real.sqrt (Real.sqrt (n : ℝ)) :=
          add_le_add hk_bd hx1_bd
      _ = 60 / Real.sqrt (Real.sqrt (n : ℝ)) := by ring
  have h60_small : 60 / Real.sqrt (Real.sqrt (n : ℝ)) ≤ 1 / 10000 := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos))
      (by norm_num : (0 : ℝ) < 10000)]
    linarith only [hfourth_big]
  have hℓ0 : ℓ = 0 := by
    have h1 := (abs_le.mp (le_trans hβ2_odd h60_small)).1
    have h2 := (abs_le.mp (le_trans hβ2_odd h60_small)).2
    have hpi3 := Real.pi_gt_three
    have hlo : -1 < (ℓ : ℝ) := by
      nlinarith only [h2, hpi3, mul_nonneg hn_pos.le hβ₂0]
    have hhi : (ℓ : ℝ) < 1 := by
      nlinarith only [h1, hpi3, hnb2_le]
    have hlo' : (-1 : ℤ) < ℓ := by exact_mod_cast hlo
    have hhi' : ℓ < (1 : ℤ) := by exact_mod_cast hhi
    omega
  rw [hℓ0, Int.cast_zero, mul_zero, zero_add, one_mul] at hβ2_odd
  exact ⟨m, hx1_bd, hβ2_odd⟩

/-- Step 4 of depth-2 localization: lobe separation rules out all `m ≠ 0`. -/
private lemma localize_two_lobe_zero {n : ℕ} (hn : (10 : ℕ) ^ 28 ≤ n)
    {γ₁ b₁ γ₂ β₂ : ℝ} {m : ℤ} (hβ₂0 : 0 ≤ β₂)
    (hs2_lb : 5 - 11 / (n : ℝ) ≤ ‖s2 n γ₁ b₁ γ₂ β₂‖)
    (hγ1_bd : |γ₁ - Real.pi| ≤ 12 / Real.sqrt (n : ℝ))
    (hγ2_bd : |γ₂ - Real.pi| ≤ 12 / Real.sqrt (n : ℝ))
    (hc2_ge : 1 - 11 / (2 * (n : ℝ)) ≤ Real.cos β₂ ^ n)
    (hc1_ge : 1 - 100 / (n : ℝ) ≤ Real.cos b₁ ^ n)
    (hnb2_le : (n : ℝ) * β₂ ≤ 6.1) (hnb1_abs : |(n : ℝ) * b₁| ≤ 25.9)
    (hcos_b1_nn : 0 ≤ Real.cos b₁) (hcos_b2_nn : 0 ≤ Real.cos β₂)
    (hx1_bd : |(n : ℝ) * b₁ - (2 * (m : ℝ) + 1) * Real.pi| ≤
      24 / Real.sqrt (Real.sqrt (n : ℝ)))
    (hβ2_odd : |(n : ℝ) * β₂ - Real.pi| ≤ 60 / Real.sqrt (Real.sqrt (n : ℝ))) :
    m = 0 := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_big := n_big_real hn
  have hsqrt_big := sqrt_big_real hn
  have hfourth_big := fourth_big_real hn
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have h60_small : 60 / Real.sqrt (Real.sqrt (n : ℝ)) ≤ 1 / 10000 := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos))
      (by norm_num : (0 : ℝ) < 10000)]
    linarith only [hfourth_big]
  have h24_small : 24 / Real.sqrt (Real.sqrt (n : ℝ)) ≤ 1 / 10000 :=
    le_trans (by gcongr; norm_num) h60_small
  set x₁ := (n : ℝ) * b₁ - (2 * (m : ℝ) + 1) * Real.pi
  set x₂ := (n : ℝ) * β₂ - Real.pi
  set y₁ := γ₁ - Real.pi
  set y₂ := γ₂ - Real.pi
  have hx1_small : |x₁| ≤ 1 / 10000 := le_trans hx1_bd h24_small
  have hx2_small : |x₂| ≤ 1 / 10000 := le_trans hβ2_odd h60_small
  have hy1_small : |y₁| ≤ 1 / 10000 := by
    calc |y₁| ≤ 12 / Real.sqrt (n : ℝ) := hγ1_bd
      _ ≤ 1 / 10000 := by
          rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hn_pos) (by norm_num : (0 : ℝ) < 10000)]
          linarith only [hsqrt_big]
  have hy2_small : |y₂| ≤ 1 / 10000 := by
    calc |y₂| ≤ 12 / Real.sqrt (n : ℝ) := hγ2_bd
      _ ≤ 1 / 10000 := by
          rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hn_pos) (by norm_num : (0 : ℝ) < 10000)]
          linarith only [hsqrt_big]
  have hm_abs : |(2 * (m : ℝ) + 1) * Real.pi| ≤ 27 := by
    have : |(2 * (m : ℝ) + 1) * Real.pi| = |(n : ℝ) * b₁ - x₁| := by dsimp [x₁]; ring_nf
    rw [this]
    calc |(n : ℝ) * b₁ - x₁| ≤ |(n : ℝ) * b₁| + |x₁| := abs_sub _ _
      _ ≤ 26 + 1 := by linarith only [hnb1_abs, hx1_small]
      _ = 27 := by norm_num
  by_contra hm_ne
  have hm_sq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
    have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_ne
    have h2 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast h1
    rw [← sq_abs]; nlinarith only [h2]
  have hβ1_eq : b₁ = ((2 * (m : ℝ) + 1) * Real.pi + x₁) / (n : ℝ) := by
    dsimp [x₁]; field_simp; ring
  have hβ2_eq : β₂ = (Real.pi + x₂) / (n : ℝ) := by
    dsimp [x₂]; field_simp; ring
  have hγ1_eq : γ₁ = Real.pi + y₁ := by dsimp [y₁]; ring
  have hγ2_eq : γ₂ = Real.pi + y₂ := by dsimp [y₂]; ring
  have hdecomp := s2_shifted_decomp n hn1 m x₁ x₂ y₁ y₂
  rw [← hβ1_eq, ← hβ2_eq, ← hγ1_eq, ← hγ2_eq] at hdecomp
  set ε₁ := 1 - Real.cos b₁ ^ n
  set ε₂ := 1 - Real.cos β₂ ^ n
  set ε₁₂ := 1 - Real.cos (b₁ + β₂) ^ n
  set E₁ : ℂ := -Complex.exp (-Complex.I * (y₁ : ℂ)) - 1
  set E₂ : ℂ := -Complex.exp (-Complex.I * (y₂ : ℂ)) - 1
  set Δ : ℂ := -(ε₁₂ : ℂ) * E₁ + (ε₂ : ℂ) * Complex.exp (-Complex.I * (x₁ : ℂ)) * E₂ -
    ((ε₁ + ε₂ - ε₁ * ε₂ : ℝ) : ℂ) * E₁ * E₂
  set A : ℝ := 2 * ε₁₂ - 6 * ε₂ - 4 * ε₁
  have hnb12_abs : |(n : ℝ) * (b₁ + β₂)| ≤ 32 := by
    calc |(n : ℝ) * (b₁ + β₂)| = |(n : ℝ) * b₁ + (n : ℝ) * β₂| := by ring_nf
      _ ≤ |(n : ℝ) * b₁| + |(n : ℝ) * β₂| := abs_add_le _ _
      _ ≤ 25.9 + 6.1 := by
          rw [abs_of_nonneg (mul_nonneg hn_pos.le hβ₂0)]; linarith only [hnb1_abs, hnb2_le]
      _ = 32 := by norm_num
  have hε1_nn : 0 ≤ ε₁ := by
    dsimp [ε₁]; linarith only [pow_le_one₀ (n := n) hcos_b1_nn (Real.cos_le_one b₁)]
  have hε2_nn : 0 ≤ ε₂ := by
    dsimp [ε₂]; linarith only [pow_le_one₀ (n := n) hcos_b2_nn (Real.cos_le_one β₂)]
  have hε12_nn : 0 ≤ ε₁₂ := by
    have habs : |b₁ + β₂| ≤ 1 := by
      have h1 : |b₁ + β₂| ≤ 32 / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]; simpa [abs_mul, abs_of_pos hn_pos, mul_comm] using hnb12_abs
      have h2 : 32 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith only [hn_big]
      linarith only [h1, h2]
    have hnn : 0 ≤ Real.cos (b₁ + β₂) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp habs).1, hpi3],
        by linarith [(abs_le.mp habs).2, hpi3]⟩
    dsimp [ε₁₂]; linarith only [pow_le_one₀ (n := n) hnn (Real.cos_le_one _)]
  have hε1_ub : ε₁ ≤ 100 / (n : ℝ) := by dsimp [ε₁]; linarith only [hc1_ge]
  have hε2_ub : ε₂ ≤ 11 / (2 * (n : ℝ)) := by dsimp [ε₂]; linarith only [hc2_ge]
  have hε12_ub : ε₁₂ ≤ 512 / (n : ℝ) := by
    have h1 := cos_pow_div_lower hn1 (t := (n : ℝ) * (b₁ + β₂))
      (by linarith only [hnb12_abs, hn_big])
    rw [show (n : ℝ) * (b₁ + β₂) / (n : ℝ) = b₁ + β₂ by field_simp] at h1
    have hsq : ((n : ℝ) * (b₁ + β₂)) ^ 2 ≤ 1024 := by
      rw [← sq_abs]; nlinarith only [hnb12_abs, abs_nonneg ((n : ℝ) * (b₁ + β₂))]
    have hdiv : ((n : ℝ) * (b₁ + β₂)) ^ 2 / (2 * (n : ℝ)) ≤ 512 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith only [hsq, hn_pos]
    dsimp [ε₁₂]; linarith only [h1, hdiv]
  have hε12_quad : ε₁₂ ≤ ((2 * (m : ℝ) + 2) * Real.pi + (x₁ + x₂)) ^ 2 / (2 * (n : ℝ)) := by
    have harg : b₁ + β₂ = ((2 * (m : ℝ) + 2) * Real.pi + (x₁ + x₂)) / (n : ℝ) := by
      rw [hβ1_eq, hβ2_eq]; ring
    have ht : |(2 * (m : ℝ) + 2) * Real.pi + (x₁ + x₂)| ≤ (n : ℝ) := by
      have h1 : (2 * (m : ℝ) + 2) * Real.pi + (x₁ + x₂) = (n : ℝ) * (b₁ + β₂) := by
        dsimp [x₁, x₂]; ring
      rw [h1]; linarith only [hnb12_abs, hn_big]
    have hl := cos_pow_div_lower hn1 ht
    rw [← harg] at hl; dsimp [ε₁₂]; linarith only [hl]
  have hε1_quad : ((2 * (m : ℝ) + 1) * Real.pi + x₁) ^ 2 / (2 * (n : ℝ)) -
      26 ^ 4 / (4 * (n : ℝ) ^ 2) ≤ ε₁ := by
    have h1 : (2 * (m : ℝ) + 1) * Real.pi + x₁ = (n : ℝ) * b₁ := by dsimp [x₁]; ring
    have hu := cos_pow_div_upper hn1 (t := (2 * (m : ℝ) + 1) * Real.pi + x₁)
      (by rw [h1]; linarith only [hnb1_abs, hn_big])
    rw [← hβ1_eq] at hu
    have h4 : ((2 * (m : ℝ) + 1) * Real.pi + x₁) ^ 4 ≤ 26 ^ 4 := by
      rw [h1]
      have hsq : ((n : ℝ) * b₁) ^ 2 ≤ 26 ^ 2 := by
        rw [← sq_abs]; nlinarith only [hnb1_abs, abs_nonneg ((n : ℝ) * b₁)]
      have hpow4 : ∀ z : ℝ, z ^ 4 = (z ^ 2) ^ 2 := fun z ↦ by ring
      rw [hpow4, hpow4]
      nlinarith only [hsq, sq_nonneg ((n : ℝ) * b₁)]
    dsimp [ε₁]
    have h4d : ((2 * (m : ℝ) + 1) * Real.pi + x₁) ^ 4 / (4 * (n : ℝ) ^ 2) ≤
        26 ^ 4 / (4 * (n : ℝ) ^ 2) := by gcongr
    linarith only [hu, h4d]
  have hε2_quad : (Real.pi + x₂) ^ 2 / (2 * (n : ℝ)) - 7 ^ 4 / (4 * (n : ℝ) ^ 2) ≤ ε₂ := by
    have h1 : Real.pi + x₂ = (n : ℝ) * β₂ := by dsimp [x₂]; ring
    have hu := cos_pow_div_upper hn1 (t := Real.pi + x₂)
      (by rw [h1, abs_of_nonneg (mul_nonneg hn_pos.le hβ₂0)]; linarith only [hnb2_le, hn_big])
    rw [← hβ2_eq] at hu
    have h4 : (Real.pi + x₂) ^ 4 ≤ 7 ^ 4 := by
      rw [h1]; exact pow_le_pow_left₀ (mul_nonneg hn_pos.le hβ₂0) (by linarith only [hnb2_le]) 4
    dsimp [ε₂]
    have h4d : (Real.pi + x₂) ^ 4 / (4 * (n : ℝ) ^ 2) ≤ 7 ^ 4 / (4 * (n : ℝ) ^ 2) := by gcongr
    linarith only [hu, h4d]
  have hA_ub : A ≤ -40 / (n : ℝ) := by
    have hpoly : ((2 * (m : ℝ) + 2) * Real.pi) ^ 2 - 3 * Real.pi ^ 2 -
        2 * ((2 * (m : ℝ) + 1) * Real.pi) ^ 2 = -(4 * (m : ℝ) ^ 2 + 1) * Real.pi ^ 2 := by ring
    have hdiff_poly :
        (((2 * (m : ℝ) + 2) * Real.pi + (x₁ + x₂)) ^ 2 - 3 * (Real.pi + x₂) ^ 2 -
          2 * ((2 * (m : ℝ) + 1) * Real.pi + x₁) ^ 2) -
        (-(4 * (m : ℝ) ^ 2 + 1) * Real.pi ^ 2) =
        (2 * (2 * (m : ℝ) + 2) * Real.pi * (x₁ + x₂) + (x₁ + x₂) ^ 2) -
          (6 * Real.pi * x₂ + 3 * x₂ ^ 2) -
          (4 * (2 * (m : ℝ) + 1) * Real.pi * x₁ + 2 * x₁ ^ 2) := by
      rw [← hpoly]; ring
    have h2m2 : |(2 * (m : ℝ) + 2) * Real.pi| ≤ 32 := by
      have : (2 * (m : ℝ) + 2) * Real.pi = (2 * (m : ℝ) + 1) * Real.pi + Real.pi := by ring
      rw [this]
      calc |_ + _| ≤ |(2 * (m : ℝ) + 1) * Real.pi| + |Real.pi| := abs_add_le _ _
        _ ≤ 27 + 4 := by rw [abs_of_pos Real.pi_pos]; linarith only [hm_abs, hpi4]
        _ ≤ 32 := by norm_num
    have hrem_poly :
        (((2 * (m : ℝ) + 2) * Real.pi + (x₁ + x₂)) ^ 2 - 3 * (Real.pi + x₂) ^ 2 -
          2 * ((2 * (m : ℝ) + 1) * Real.pi + x₁) ^ 2) ≤
        -(4 * (m : ℝ) ^ 2 + 1) * Real.pi ^ 2 + 1 := by
      have h1 : |2 * (2 * (m : ℝ) + 2) * Real.pi * (x₁ + x₂)| ≤ 64 * (2 / 10000) := by
        rw [show 2 * (2 * (m : ℝ) + 2) * Real.pi * (x₁ + x₂) =
          2 * ((2 * (m : ℝ) + 2) * Real.pi) * (x₁ + x₂) by ring, abs_mul, abs_mul,
          abs_of_nonneg zero_le_two]
        have hxx : |x₁ + x₂| ≤ 2 / 10000 := by
          calc |x₁ + x₂| ≤ |x₁| + |x₂| := abs_add_le _ _
            _ ≤ 1 / 10000 + 1 / 10000 := add_le_add hx1_small hx2_small
            _ = 2 / 10000 := by norm_num
        calc 2 * |(2 * (m : ℝ) + 2) * Real.pi| * |x₁ + x₂|
            ≤ (2 * 32) * (2 / 10000) :=
              mul_le_mul (by linarith only [h2m2]) hxx (abs_nonneg _) (by norm_num)
          _ = 64 * (2 / 10000) := by norm_num
      have h2 : |4 * (2 * (m : ℝ) + 1) * Real.pi * x₁| ≤ 108 * (1 / 10000) := by
        rw [show 4 * (2 * (m : ℝ) + 1) * Real.pi * x₁ =
          4 * ((2 * (m : ℝ) + 1) * Real.pi) * x₁ by ring, abs_mul, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
        calc 4 * |(2 * (m : ℝ) + 1) * Real.pi| * |x₁|
            ≤ (4 * 27) * (1 / 10000) :=
              mul_le_mul (by linarith only [hm_abs]) hx1_small (abs_nonneg _) (by norm_num)
          _ = 108 * (1 / 10000) := by norm_num
      have h3 : |6 * Real.pi * x₂| ≤ 24 * (1 / 10000) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), abs_of_pos Real.pi_pos]
        calc 6 * Real.pi * |x₂| ≤ (6 * 4) * (1 / 10000) :=
              mul_le_mul (by linarith only [hpi4]) hx2_small (abs_nonneg _) (by norm_num)
          _ = 24 * (1 / 10000) := by norm_num
      have hx1sq : x₁ ^ 2 ≤ 1 / 10000 := by rw [← sq_abs]; nlinarith only [hx1_small, abs_nonneg x₁]
      have hx2sq : x₂ ^ 2 ≤ 1 / 10000 := by rw [← sq_abs]; nlinarith only [hx2_small, abs_nonneg x₂]
      have hxxsq : (x₁ + x₂) ^ 2 ≤ 1 / 10000 := by
        have hxx : |x₁ + x₂| ≤ 2 / 10000 :=
          le_trans (abs_add_le _ _) (by linarith only [hx1_small, hx2_small])
        rw [← sq_abs]; nlinarith only [hxx, abs_nonneg (x₁ + x₂)]
      linarith only [hdiff_poly, (abs_le.mp h1).2, (abs_le.mp h2).1, (abs_le.mp h3).1,
        hx1sq, hx2sq, hxxsq, sq_nonneg x₁, sq_nonneg x₂]
    have hA_main : A ≤
        (((2 * (m : ℝ) + 2) * Real.pi + (x₁ + x₂)) ^ 2 - 3 * (Real.pi + x₂) ^ 2 -
          2 * ((2 * (m : ℝ) + 1) * Real.pi + x₁) ^ 2) / (n : ℝ) +
        (6 * 7 ^ 4 + 4 * 26 ^ 4) / (4 * (n : ℝ) ^ 2) := by
      dsimp [A]
      have halg :
          2 * (((2 * (m : ℝ) + 2) * Real.pi + (x₁ + x₂)) ^ 2 / (2 * (n : ℝ))) -
            6 * ((Real.pi + x₂) ^ 2 / (2 * (n : ℝ)) - 7 ^ 4 / (4 * (n : ℝ) ^ 2)) -
            4 * (((2 * (m : ℝ) + 1) * Real.pi + x₁) ^ 2 / (2 * (n : ℝ)) -
              26 ^ 4 / (4 * (n : ℝ) ^ 2)) =
          (((2 * (m : ℝ) + 2) * Real.pi + (x₁ + x₂)) ^ 2 - 3 * (Real.pi + x₂) ^ 2 -
            2 * ((2 * (m : ℝ) + 1) * Real.pi + x₁) ^ 2) / (n : ℝ) +
          (6 * 7 ^ 4 + 4 * 26 ^ 4) / (4 * (n : ℝ) ^ 2) := by ring
      linarith only [hε12_quad, hε1_quad, hε2_quad, halg]
    have hneg5 : -(4 * (m : ℝ) ^ 2 + 1) * Real.pi ^ 2 + 1 ≤ -44 := by
      have hpi2 : 9 ≤ Real.pi ^ 2 := by nlinarith only [hpi3]
      nlinarith only [hm_sq, hpi2]
    have h4term : (6 * 7 ^ 4 + 4 * 26 ^ 4) / (4 * (n : ℝ) ^ 2) ≤ 4 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith only [hn_big, hn_pos]
    have hdiv_le :
        (((2 * (m : ℝ) + 2) * Real.pi + (x₁ + x₂)) ^ 2 - 3 * (Real.pi + x₂) ^ 2 -
          2 * ((2 * (m : ℝ) + 1) * Real.pi + x₁) ^ 2) / (n : ℝ) ≤ -44 / (n : ℝ) :=
      div_le_div_of_nonneg_right (le_trans hrem_poly hneg5) hn_pos.le
    have hsum40 : -44 / (n : ℝ) + 4 / (n : ℝ) = -40 / (n : ℝ) := by ring
    linarith only [hA_main, hdiv_le, h4term, hsum40]
  have hs2inf_le5 : ‖s2Inf x₁ x₂ y₁ y₂‖ ≤ 5 := by
    rw [s2Inf_eq]
    have he : ∀ t : ℝ, ‖Complex.exp (-Complex.I * (t : ℂ))‖ = 1 := fun t ↦ by
      rw [show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have h1 := norm_add_le
      (Complex.exp (-Complex.I * ((x₁ + x₂ : ℝ) : ℂ)) +
        Complex.exp (-Complex.I * ((y₁ + y₂ : ℝ) : ℂ)) +
        Complex.exp (-Complex.I * (y₂ : ℂ)) +
        Complex.exp (-Complex.I * ((x₁ + y₂ : ℝ) : ℂ)))
      (Complex.exp (-Complex.I * (x₁ : ℂ)))
    have h2 := norm_add_le
      (Complex.exp (-Complex.I * ((x₁ + x₂ : ℝ) : ℂ)) +
        Complex.exp (-Complex.I * ((y₁ + y₂ : ℝ) : ℂ)) +
        Complex.exp (-Complex.I * (y₂ : ℂ)))
      (Complex.exp (-Complex.I * ((x₁ + y₂ : ℝ) : ℂ)))
    have h3 := norm_add_le
      (Complex.exp (-Complex.I * ((x₁ + x₂ : ℝ) : ℂ)) +
        Complex.exp (-Complex.I * ((y₁ + y₂ : ℝ) : ℂ)))
      (Complex.exp (-Complex.I * (y₂ : ℂ)))
    have h4 := norm_add_le
      (Complex.exp (-Complex.I * ((x₁ + x₂ : ℝ) : ℂ)))
      (Complex.exp (-Complex.I * ((y₁ + y₂ : ℝ) : ℂ)))
    simp only [he] at h1 h2 h3 h4
    linarith only [h1, h2, h3, h4]
  have hs2inf_close : ‖s2Inf x₁ x₂ y₁ y₂ - 5‖ ≤ 1 / 1000 := by
    have he : ∀ t : ℝ, ‖Complex.exp (-Complex.I * (t : ℂ)) - 1‖ ≤ |t| := fun t ↦ by
      simpa [Complex.exp_zero] using norm_exp_neg_I_sub_le t 0
    have hsp : s2Inf x₁ x₂ y₁ y₂ - 5 =
        (Complex.exp (-Complex.I * ((x₁ + x₂ : ℝ) : ℂ)) - 1) +
        (Complex.exp (-Complex.I * ((y₁ + y₂ : ℝ) : ℂ)) - 1) +
        (Complex.exp (-Complex.I * (y₂ : ℂ)) - 1) +
        (Complex.exp (-Complex.I * ((x₁ + y₂ : ℝ) : ℂ)) - 1) +
        (Complex.exp (-Complex.I * (x₁ : ℂ)) - 1) := by rw [s2Inf_eq]; ring
    rw [hsp]
    have h1 := norm_add_le
      ((Complex.exp (-Complex.I * ((x₁ + x₂ : ℝ) : ℂ)) - 1) +
        (Complex.exp (-Complex.I * ((y₁ + y₂ : ℝ) : ℂ)) - 1) +
        (Complex.exp (-Complex.I * (y₂ : ℂ)) - 1) +
        (Complex.exp (-Complex.I * ((x₁ + y₂ : ℝ) : ℂ)) - 1))
      (Complex.exp (-Complex.I * (x₁ : ℂ)) - 1)
    have h2 := norm_add_le
      ((Complex.exp (-Complex.I * ((x₁ + x₂ : ℝ) : ℂ)) - 1) +
        (Complex.exp (-Complex.I * ((y₁ + y₂ : ℝ) : ℂ)) - 1) +
        (Complex.exp (-Complex.I * (y₂ : ℂ)) - 1))
      (Complex.exp (-Complex.I * ((x₁ + y₂ : ℝ) : ℂ)) - 1)
    have h3 := norm_add_le
      ((Complex.exp (-Complex.I * ((x₁ + x₂ : ℝ) : ℂ)) - 1) +
        (Complex.exp (-Complex.I * ((y₁ + y₂ : ℝ) : ℂ)) - 1))
      (Complex.exp (-Complex.I * (y₂ : ℂ)) - 1)
    have h4 := norm_add_le
      (Complex.exp (-Complex.I * ((x₁ + x₂ : ℝ) : ℂ)) - 1)
      (Complex.exp (-Complex.I * ((y₁ + y₂ : ℝ) : ℂ)) - 1)
    have hab1 : |x₁ + x₂| ≤ 2 / 10000 :=
      le_trans (abs_add_le _ _) (by linarith only [hx1_small, hx2_small])
    have hab2 : |y₁ + y₂| ≤ 2 / 10000 :=
      le_trans (abs_add_le _ _) (by linarith only [hy1_small, hy2_small])
    have hab3 : |x₁ + y₂| ≤ 2 / 10000 :=
      le_trans (abs_add_le _ _) (by linarith only [hx1_small, hy2_small])
    linarith only [h1, h2, h3, h4, he (x₁ + x₂), he (y₁ + y₂), he y₂, he (x₁ + y₂), he x₁,
      hab1, hab2, hab3, hy2_small, hx1_small]
  have hΔ_close : ‖Δ - (A : ℂ)‖ ≤ 5 / (n : ℝ) := by
    have hsp : Δ - (A : ℂ) =
        -(ε₁₂ : ℂ) * (E₁ + 2) +
        (ε₂ : ℂ) * (Complex.exp (-Complex.I * (x₁ : ℂ)) * E₂ + 2) -
        ((ε₁ + ε₂ : ℝ) : ℂ) * (E₁ * E₂ - 4) +
        ((ε₁ * ε₂ : ℝ) : ℂ) * E₁ * E₂ := by
      dsimp [Δ, A]; push_cast; ring
    rw [hsp]
    have hE1_2 : ‖E₁ + 2‖ ≤ 1 / 10000 := by
      have : E₁ + 2 = -(Complex.exp (-Complex.I * (y₁ : ℂ)) - 1) := by dsimp [E₁]; ring
      rw [this, norm_neg]
      exact le_trans (by simpa [Complex.exp_zero] using norm_exp_neg_I_sub_le y₁ 0) hy1_small
    have hE2_2 : ‖E₂ + 2‖ ≤ 1 / 10000 := by
      have : E₂ + 2 = -(Complex.exp (-Complex.I * (y₂ : ℂ)) - 1) := by dsimp [E₂]; ring
      rw [this, norm_neg]
      exact le_trans (by simpa [Complex.exp_zero] using norm_exp_neg_I_sub_le y₂ 0) hy2_small
    have hE1_n : ‖E₁‖ ≤ 2 := by
      dsimp [E₁]
      calc ‖-Complex.exp (-Complex.I * (y₁ : ℂ)) - 1‖
          ≤ ‖-Complex.exp (-Complex.I * (y₁ : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by
            rw [norm_neg, show -Complex.I * (y₁ : ℂ) =
              ((-y₁ : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
    have hE2_n : ‖E₂‖ ≤ 2 := by
      dsimp [E₂]
      calc ‖-Complex.exp (-Complex.I * (y₂ : ℂ)) - 1‖
          ≤ ‖-Complex.exp (-Complex.I * (y₂ : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by
            rw [norm_neg, show -Complex.I * (y₂ : ℂ) =
              ((-y₂ : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
    have hxE2 : ‖Complex.exp (-Complex.I * (x₁ : ℂ)) * E₂ + 2‖ ≤ 3 / 10000 := by
      have heq : Complex.exp (-Complex.I * (x₁ : ℂ)) * E₂ + 2 =
          (Complex.exp (-Complex.I * (x₁ : ℂ)) - 1) * E₂ + (E₂ + 2) := by ring
      rw [heq]
      calc ‖_ + _‖ ≤ ‖(Complex.exp (-Complex.I * (x₁ : ℂ)) - 1) * E₂‖ + ‖E₂ + 2‖ :=
            norm_add_le _ _
        _ = ‖Complex.exp (-Complex.I * (x₁ : ℂ)) - 1‖ * ‖E₂‖ + ‖E₂ + 2‖ := by rw [norm_mul]
        _ ≤ (1 / 10000) * 2 + 1 / 10000 := by
            have hx : ‖Complex.exp (-Complex.I * (x₁ : ℂ)) - 1‖ ≤ 1 / 10000 := by
              have h0 := norm_exp_neg_I_sub_le x₁ 0
              rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_zero] at h0
              exact le_trans h0 hx1_small
            nlinarith only [hx, hE2_n, hE2_2, norm_nonneg E₂]
        _ = 3 / 10000 := by norm_num
    have hE1E2 : ‖E₁ * E₂ - 4‖ ≤ 4 / 10000 := by
      have heq : E₁ * E₂ - 4 = (E₁ + 2) * E₂ + (-2 : ℂ) * (E₂ + 2) := by ring
      rw [heq]
      calc ‖_ + _‖ ≤ ‖(E₁ + 2) * E₂‖ + ‖(-2 : ℂ) * (E₂ + 2)‖ := norm_add_le _ _
        _ = ‖E₁ + 2‖ * ‖E₂‖ + 2 * ‖E₂ + 2‖ := by
            rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat]
        _ ≤ (1 / 10000) * 2 + 2 * (1 / 10000) := by
            nlinarith only [hE1_2, hE2_n, hE2_2, norm_nonneg E₂]
        _ = 4 / 10000 := by norm_num
    have ht1 : ‖-(ε₁₂ : ℂ) * (E₁ + 2)‖ ≤ 512 / (10000 * (n : ℝ)) := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε12_nn]
      calc ε₁₂ * ‖E₁ + 2‖ ≤ (512 / (n : ℝ)) * (1 / 10000) :=
            mul_le_mul hε12_ub hE1_2 (norm_nonneg _) (by positivity)
        _ = 512 / (10000 * (n : ℝ)) := by ring
    have ht2 : ‖(ε₂ : ℂ) * (Complex.exp (-Complex.I * (x₁ : ℂ)) * E₂ + 2)‖ ≤
        33 / (20000 * (n : ℝ)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε2_nn]
      calc ε₂ * ‖_‖ ≤ (11 / (2 * (n : ℝ))) * (3 / 10000) :=
            mul_le_mul hε2_ub hxE2 (norm_nonneg _) (by positivity)
        _ = 33 / (20000 * (n : ℝ)) := by ring
    have ht3 : ‖((ε₁ + ε₂ : ℝ) : ℂ) * (E₁ * E₂ - 4)‖ ≤ 440 / (10000 * (n : ℝ)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (add_nonneg hε1_nn hε2_nn)]
      have hsum110 : ε₁ + ε₂ ≤ 110 / (n : ℝ) := by
        have hpos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
        linarith only [hε1_ub, hε2_ub, hpos,
          show 100 / (n : ℝ) = 100 * (1 / (n : ℝ)) by ring,
          show 11 / (2 * (n : ℝ)) = (11 / 2) * (1 / (n : ℝ)) by ring,
          show 110 / (n : ℝ) = 110 * (1 / (n : ℝ)) by ring]
      calc (ε₁ + ε₂) * ‖E₁ * E₂ - 4‖ ≤ (110 / (n : ℝ)) * (4 / 10000) :=
            mul_le_mul hsum110 hE1E2 (norm_nonneg _) (by positivity)
        _ = 440 / (10000 * (n : ℝ)) := by ring
    have ht4 : ‖((ε₁ * ε₂ : ℝ) : ℂ) * E₁ * E₂‖ ≤ 1 / (n : ℝ) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hε1_nn hε2_nn)]
      have hp : ε₁ * ε₂ ≤ (100 / (n : ℝ)) * (11 / (2 * (n : ℝ))) :=
        mul_le_mul hε1_ub hε2_ub hε2_nn (by positivity)
      have h1 : ε₁ * ε₂ * ‖E₁‖ * ‖E₂‖ ≤ 2200 / (n : ℝ) ^ 2 := by
        have h2 : ‖E₁‖ * ‖E₂‖ ≤ 4 :=
          (mul_le_mul hE1_n hE2_n (norm_nonneg _) zero_le_two).trans_eq (by norm_num)
        calc ε₁ * ε₂ * ‖E₁‖ * ‖E₂‖ = (ε₁ * ε₂) * (‖E₁‖ * ‖E₂‖) := by ring
          _ ≤ ((100 / (n : ℝ)) * (11 / (2 * (n : ℝ)))) * 4 :=
              mul_le_mul hp h2 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
          _ = 2200 / (n : ℝ) ^ 2 := by ring
      have h3 : 2200 / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith only [hn_big, hn_pos]
      linarith only [h1, h3]
    have htri1 := norm_add_le
      (-(ε₁₂ : ℂ) * (E₁ + 2) + (ε₂ : ℂ) * (Complex.exp (-Complex.I * (x₁ : ℂ)) * E₂ + 2) -
        ((ε₁ + ε₂ : ℝ) : ℂ) * (E₁ * E₂ - 4))
      (((ε₁ * ε₂ : ℝ) : ℂ) * E₁ * E₂)
    have htri2 := norm_sub_le
      (-(ε₁₂ : ℂ) * (E₁ + 2) + (ε₂ : ℂ) * (Complex.exp (-Complex.I * (x₁ : ℂ)) * E₂ + 2))
      (((ε₁ + ε₂ : ℝ) : ℂ) * (E₁ * E₂ - 4))
    have htri3 := norm_add_le
      (-(ε₁₂ : ℂ) * (E₁ + 2))
      ((ε₂ : ℂ) * (Complex.exp (-Complex.I * (x₁ : ℂ)) * E₂ + 2))
    have hsum : 512 / (10000 * (n : ℝ)) + 33 / (20000 * (n : ℝ)) +
        440 / (10000 * (n : ℝ)) + 1 / (n : ℝ) ≤ 5 / (n : ℝ) := by
      have hpos : 0 < 1 / (n : ℝ) := by positivity
      linarith only [hpos,
        show 512 / (10000 * (n : ℝ)) + 33 / (20000 * (n : ℝ)) +
          440 / (10000 * (n : ℝ)) + 1 / (n : ℝ) = (21937 / 20000) * (1 / (n : ℝ)) by ring,
        show 5 / (n : ℝ) = 5 * (1 / (n : ℝ)) by ring]
    linarith only [htri1, htri2, htri3, ht1, ht2, ht3, ht4, hsum]
  have hA_abs : |A| ≤ 1500 / (n : ℝ) := by
    have hpos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    dsimp [A]; rw [abs_le]
    have h512 : 2 * (512 / (n : ℝ)) = 1024 * (1 / (n : ℝ)) := by ring
    have h66 : 6 * (11 / (2 * (n : ℝ))) = 33 * (1 / (n : ℝ)) := by ring
    have h400 : 4 * (100 / (n : ℝ)) = 400 * (1 / (n : ℝ)) := by ring
    have h1500 : 1500 / (n : ℝ) = 1500 * (1 / (n : ℝ)) := by ring
    constructor <;> linarith only [hε1_nn, hε2_nn, hε12_nn, hε1_ub, hε2_ub, hε12_ub,
      hpos, h512, h66, h400, h1500]
  have hΔ_ub : ‖Δ‖ ≤ 1505 / (n : ℝ) := by
    calc ‖Δ‖ = ‖(A : ℂ) + (Δ - (A : ℂ))‖ := by ring_nf
      _ ≤ ‖(A : ℂ)‖ + ‖Δ - (A : ℂ)‖ := norm_add_le _ _
      _ = |A| + ‖Δ - (A : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1500 / (n : ℝ) + 5 / (n : ℝ) := add_le_add hA_abs hΔ_close
      _ = 1505 / (n : ℝ) := by ring
  have hs2_sq_ub : ‖s2 n γ₁ b₁ γ₂ β₂‖ ^ 2 ≤ 25 - 300 / (n : ℝ) := by
    rw [hdecomp]
    set z := s2Inf x₁ x₂ y₁ y₂
    have hsq_exp : ‖z + Δ‖ ^ 2 = ‖z‖ ^ 2 + 2 * (z.re * Δ.re + z.im * Δ.im) + ‖Δ‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im]; ring
    rw [hsq_exp]
    have hz_sq : ‖z‖ ^ 2 ≤ 25 := by nlinarith only [hs2inf_le5, norm_nonneg z]
    have hre_z : |z.re - 5| ≤ 1 / 1000 := by
      calc |z.re - 5| = |(z - 5).re| := by simp
        _ ≤ ‖z - 5‖ := Complex.abs_re_le_norm _
        _ ≤ 1 / 1000 := hs2inf_close
    have him_z : |z.im| ≤ 1 / 1000 := by
      calc |z.im| = |(z - 5).im| := by simp
        _ ≤ ‖z - 5‖ := Complex.abs_im_le_norm _
        _ ≤ 1 / 1000 := hs2inf_close
    have hre_Δ : |Δ.re - A| ≤ 5 / (n : ℝ) := by
      calc |Δ.re - A| = |(Δ - (A : ℂ)).re| := by simp
        _ ≤ ‖Δ - (A : ℂ)‖ := Complex.abs_re_le_norm _
        _ ≤ 5 / (n : ℝ) := hΔ_close
    have him_Δ : |Δ.im| ≤ 5 / (n : ℝ) := by
      calc |Δ.im| = |(Δ - (A : ℂ)).im| := by simp
        _ ≤ ‖Δ - (A : ℂ)‖ := Complex.abs_im_le_norm _
        _ ≤ 5 / (n : ℝ) := hΔ_close
    have hcross : z.re * Δ.re + z.im * Δ.im ≤ -170 / (n : ℝ) := by
      have h1 : 5 * Δ.re ≤ 5 * A + 25 / (n : ℝ) := by
        linarith only [(abs_le.mp hre_Δ).2, show 5 * (5 / (n : ℝ)) = 25 / (n : ℝ) by ring]
      have h2 : |(z.re - 5) * Δ.re| ≤ 2 / (n : ℝ) := by
        rw [abs_mul]
        have hΔr : |Δ.re| ≤ 1505 / (n : ℝ) := le_trans (Complex.abs_re_le_norm Δ) hΔ_ub
        calc |z.re - 5| * |Δ.re| ≤ (1 / 1000) * (1505 / (n : ℝ)) :=
              mul_le_mul hre_z hΔr (abs_nonneg _) (by norm_num)
          _ ≤ 2 / (n : ℝ) := by
              have hpos : 0 < 1 / (n : ℝ) := by positivity
              linarith only [hpos,
                show (1 / 1000) * (1505 / (n : ℝ)) = (1505 / 1000) * (1 / (n : ℝ)) by ring,
                show 2 / (n : ℝ) = 2 * (1 / (n : ℝ)) by ring]
      have h3 : |z.im * Δ.im| ≤ 1 / (n : ℝ) := by
        rw [abs_mul]
        calc |z.im| * |Δ.im| ≤ (1 / 1000) * (5 / (n : ℝ)) :=
              mul_le_mul him_z him_Δ (abs_nonneg _) (by norm_num)
          _ ≤ 1 / (n : ℝ) := by
              have hpos : 0 < 1 / (n : ℝ) := by positivity
              linarith only [hpos,
                show (1 / 1000) * (5 / (n : ℝ)) = (5 / 1000) * (1 / (n : ℝ)) by ring]
      have hsplit : z.re * Δ.re + z.im * Δ.im = 5 * Δ.re + (z.re - 5) * Δ.re + z.im * Δ.im := by
        ring
      have hpos : 0 < 1 / (n : ℝ) := by positivity
      linarith only [hsplit, h1, hA_ub, (abs_le.mp h2).2, (abs_le.mp h3).2, hpos,
        show 5 * (-40 / (n : ℝ)) + 25 / (n : ℝ) + 2 / (n : ℝ) + 1 / (n : ℝ) =
          -172 * (1 / (n : ℝ)) by ring,
        show -170 / (n : ℝ) = -170 * (1 / (n : ℝ)) by ring]
    have hΔsq : ‖Δ‖ ^ 2 ≤ 1 / (n : ℝ) := by
      have h1 : ‖Δ‖ ^ 2 ≤ (1505 / (n : ℝ)) ^ 2 := by gcongr
      have h2 : (1505 / (n : ℝ)) ^ 2 = 1505 ^ 2 / (n : ℝ) ^ 2 := by ring
      have h3 : 1505 ^ 2 / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith only [hn_big, hn_pos]
      linarith only [h1, h2, h3]
    have hpos : 0 < 1 / (n : ℝ) := by positivity
    linarith only [hz_sq, hcross, hΔsq, hpos,
      show 2 * (-170 / (n : ℝ)) + 1 / (n : ℝ) = -339 * (1 / (n : ℝ)) by ring,
      show 300 / (n : ℝ) = 300 * (1 / (n : ℝ)) by ring]
  have hs2_sq_lb : 25 - 110 / (n : ℝ) ≤ ‖s2 n γ₁ b₁ γ₂ β₂‖ ^ 2 := by
    have hnn : 0 ≤ 5 - 11 / (n : ℝ) := by
      have : 11 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith only [hn_big]
      linarith only [this]
    have h110 : 10 * (11 / (n : ℝ)) = 110 / (n : ℝ) := by ring
    nlinarith only [hs2_lb, hnn, h110, sq_nonneg (11 / (n : ℝ))]
  have hpos : 0 < 1 / (n : ℝ) := by positivity
  linarith only [hs2_sq_ub, hs2_sq_lb, hpos,
    show 110 / (n : ℝ) = 110 * (1 / (n : ℝ)) by ring,
    show 300 / (n : ℝ) = 300 * (1 / (n : ℝ)) by ring]

/-- Global localization for $p = 2$: for all sufficiently large $n$ (`(10 : ℕ) ^ 28 ≤ n`), every
global maximizer `(γ₁, β₁, γ₂, β₂)` on the primary branch (`β₂ ≤ π / 2`) satisfies
`β₁ < π / 2` and `|n β₁ - π|, |n β₂ - π|, |γ₁ - π|, |γ₂ - π| ≤ 1 / 10000`. -/
theorem localize_two_primary {n : ℕ} (hn : (10 : ℕ) ^ 28 ≤ n) {t : Fin n → Bool}
    {γ₁ β₁ γ₂ β₂ : ℝ} (hopt : IsOptimalParams t (QAOAParams.ofTwo γ₁ β₁ γ₂ β₂))
    (hβ₂_half : β₂ ≤ Real.pi / 2) :
    β₁ < Real.pi / 2 ∧
      |(n : ℝ) * β₁ - Real.pi| ≤ 1 / 10000 ∧
      |(n : ℝ) * β₂ - Real.pi| ≤ 1 / 10000 ∧
      |γ₁ - Real.pi| ≤ 1 / 10000 ∧
      |γ₂ - Real.pi| ≤ 1 / 10000 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_big := n_big_real hn
  have hsqrt_big := sqrt_big_real hn
  have hfourth_big := fourth_big_real hn
  have hdomβ₁ := hopt.1.2 0; have hdomβ₂ := hopt.1.2 1
  simp only [QAOAParams.ofTwo_beta_zero, QAOAParams.ofTwo_beta_one] at hdomβ₁ hdomβ₂
  set b₁ : ℝ := if β₁ ≤ Real.pi / 2 then β₁ else β₁ - Real.pi
  obtain ⟨hb₁_abs, hs2_lb, hγ1_bd, hγ2_bd, hc2_ge, hc1_ge, hnb2_le, hnb1_abs⟩ :=
    localize_two_moduli hn hopt hβ₂_half
  have hcos_b1_nn : 0 ≤ Real.cos b₁ :=
    Real.cos_nonneg_of_mem_Icc ⟨(abs_le.mp hb₁_abs).1, (abs_le.mp hb₁_abs).2⟩
  have hcos_b2_nn : 0 ≤ Real.cos β₂ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hβ₂_half⟩
  obtain ⟨m, hx1_bd, hβ2_odd⟩ :=
    localize_two_phases hn hdomβ₂.1 hs2_lb hγ1_bd hγ2_bd hc2_ge hc1_ge hnb2_le hnb1_abs
      hcos_b1_nn hcos_b2_nn
  have hm0 : m = 0 :=
    localize_two_lobe_zero hn hdomβ₂.1 hs2_lb hγ1_bd hγ2_bd hc2_ge hc1_ge hnb2_le hnb1_abs
      hcos_b1_nn hcos_b2_nn hx1_bd hβ2_odd
  rw [hm0, Int.cast_zero, mul_zero, zero_add, one_mul] at hx1_bd
  have h60_small : 60 / Real.sqrt (Real.sqrt (n : ℝ)) ≤ 1 / 10000 := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos))
      (by norm_num : (0 : ℝ) < 10000)]
    linarith only [hfourth_big]
  have hx1_small : |(n : ℝ) * b₁ - Real.pi| ≤ 1 / 10000 :=
    le_trans hx1_bd (le_trans (by gcongr; norm_num) h60_small)
  have hx2_small : |(n : ℝ) * β₂ - Real.pi| ≤ 1 / 10000 := le_trans hβ2_odd h60_small
  have hy1_small : |γ₁ - Real.pi| ≤ 1 / 10000 := by
    calc |γ₁ - Real.pi| ≤ 12 / Real.sqrt (n : ℝ) := hγ1_bd
      _ ≤ 1 / 10000 := by
          rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hn_pos) (by norm_num : (0 : ℝ) < 10000)]
          linarith only [hsqrt_big]
  have hy2_small : |γ₂ - Real.pi| ≤ 1 / 10000 := by
    calc |γ₂ - Real.pi| ≤ 12 / Real.sqrt (n : ℝ) := hγ2_bd
      _ ≤ 1 / 10000 := by
          rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hn_pos) (by norm_num : (0 : ℝ) < 10000)]
          linarith only [hsqrt_big]
  have hb1_pos : 0 < b₁ := by
    have h1 : Real.pi - 1 / 10000 ≤ (n : ℝ) * b₁ := by linarith only [(abs_le.mp hx1_small).1]
    nlinarith only [h1, Real.pi_gt_three, hn_pos]
  have hβ1_le_half : β₁ ≤ Real.pi / 2 := by
    by_contra hgt; push Not at hgt
    have hb1_neg : b₁ < 0 := by
      dsimp [b₁]; simp only [not_le.mpr hgt, ↓reduceIte]; linarith only [hdomβ₁.2]
    linarith only [hb1_pos, hb1_neg]
  have hb1_eq : b₁ = β₁ := by dsimp [b₁]; simp only [hβ1_le_half, ↓reduceIte]
  rw [hb1_eq] at hx1_small
  have hβ1_lt : β₁ < Real.pi / 2 := by
    have h1 : (n : ℝ) * β₁ ≤ Real.pi + 1 / 10000 := by linarith only [(abs_le.mp hx1_small).2]
    nlinarith only [h1, hn_big, Real.pi_gt_three, Real.pi_lt_four]
  exact ⟨hβ1_lt, hx1_small, hx2_small, hy1_small, hy2_small⟩

end Papers.arxiv_2103_11976
