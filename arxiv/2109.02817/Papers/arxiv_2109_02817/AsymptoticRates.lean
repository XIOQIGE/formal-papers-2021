module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ross Maller, Sidney Resnick, Soudabeh Shemehsavar, "Exact and Asymptotic Tests for Sufficient
Followup in Censored Survival Data", arXiv:2109.02817, https://arxiv.org/abs/2109.02817. Original
paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Poisson.Basic
import Papers.arxiv_2109_02817.AsymptoticBounds
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Probability.Distributions.PoissonBinomial.Basic

/-!
# Uniform Binomial–Poisson and Berry–Esseen Binomial–Gaussian Rate Bounds

This module establishes the two uniform distributional rate estimates used in the proofs of
Theorem 5.1 (`\label{thQ2}`) of Ross Maller, Sidney Resnick, and Soudabeh Shemehsavar, *Exact and
Asymptotic Tests for Sufficient Followup in Censored Survival Data* (`arXiv:2109.02817`):

- **Uniform Binomial–Poisson convergence** (Case 1, `\label{q00}`): `poissProb`,
  `uniform_binomial_sub_poissProb_le`, `tendsto_integral_poissProb_exp`, and
  `tendsto_integral_poissProb_exp_top` evaluating $\int_0^\infty \mathrm{Poiss}(3w)\{k\} e^{-w}\,
  \mathrm{d}w = \frac{1}{4}(3/4)^k$.
- **Uniform Berry–Esseen Gaussian bound** (Cases 2 and 3, `\label{q01}`, `\label{q02}`):
  `abs_binomial_real_sub_cdf_gaussianReal_le` and `uniform_binomial_sub_cdf_gaussianReal`, derived
  directly from `ProbabilityTheory.abs_measureReal_sum_le_sub_cdf_gaussianReal_le` and
  `TauCeti.Probability.map_sum_pi_bernoulliMeasure`.

## Source correspondence

- Supports Theorem 5.1 (`\label{thQ2}`), Cases 1 (`\label{q00}`), 2 (`\label{q01}`), and 3
  (`\label{q02}`).

## Formalization notes

None in this helper module.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Finset

namespace Papers.arxiv_2109_02817

/-! ### 1. Uniform Binomial–Poisson Bound & Exponential Integral Limit -/

section PoissonApproximation

/-- Poisson probability mass $e^{-\lambda} \lambda^k / k!$. -/
def poissProb (lam : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)

/-- Definitional unfolding of `poissProb`. -/
theorem poissProb_def (lam : ℝ) (k : ℕ) :
    poissProb lam k = Real.exp (-lam) * lam ^ k / (k.factorial : ℝ) := rfl

/-- Nonnegativity of `poissProb lam k` for `0 ≤ lam`. -/
theorem poissProb_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) : 0 ≤ poissProb lam k := by
  rw [poissProb_def]; positivity

/-- `poissProb lam k ≤ 1` for `0 ≤ lam`. -/
theorem poissProb_le_one {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) : poissProb lam k ≤ 1 := by
  rw [poissProb_def]
  let r : ℝ≥0 := ⟨lam, hlam⟩
  have heq : Real.exp (-lam) * lam ^ k / (k.factorial : ℝ) = (poissonMeasure r).real {k} := by
    rw [poissonMeasure_real_singleton r k]; rfl
  rw [heq]; exact measureReal_le_one

private lemma pow_one_sub_ge_exp_neg {m : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-(m : ℝ) * t - 2 * (m : ℝ) * t ^ 2) ≤ (1 - t) ^ m := by
  have hpoly : 1 ≤ (1 - t) * (1 + t + 2 * t ^ 2) := by
    have : (1 - t) * (1 + t + 2 * t ^ 2) - 1 = t ^ 2 * (1 - 2 * t) := by ring
    nlinarith [sq_nonneg t]
  have hexp : 1 + t + 2 * t ^ 2 ≤ Real.exp (t + 2 * t ^ 2) := by
    linarith [Real.add_one_le_exp (t + 2 * t ^ 2)]
  have h1 : Real.exp (-t - 2 * t ^ 2) ≤ 1 - t := by
    have hpos : 0 < 1 + t + 2 * t ^ 2 := by positivity
    calc Real.exp (-t - 2 * t ^ 2) = (Real.exp (t + 2 * t ^ 2))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
      _ ≤ (1 + t + 2 * t ^ 2)⁻¹ := inv_anti₀ hpos hexp
      _ ≤ 1 - t := by
          rw [inv_le_comm₀ hpos (by linarith), inv_le_iff_one_le_mul₀' (by linarith)]
          linarith
  calc Real.exp (-(m : ℝ) * t - 2 * (m : ℝ) * t ^ 2)
      = (Real.exp (-t - 2 * t ^ 2)) ^ m := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ (1 - t) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le h1 m

private lemma abs_one_sub_pow_sub_exp_neg {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) {q M : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) (hmq : (m : ℝ) * q ≤ M) :
    |(1 - q) ^ (m - k) - Real.exp (-((m : ℝ) * q))| ≤
      2 * M ^ 2 / (m : ℝ) + (k : ℝ) * q := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcast : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub hk
  have hpow_le : (1 - q) ^ (m - k) ≤ Real.exp (-(((m - k : ℕ) : ℝ) * q)) := by
    have h1 := pow_one_sub_le_exp_neg (n := m - k) hq0 (by linarith)
    simpa only [neg_mul] using h1
  have hpow_ge : Real.exp (-((m : ℝ) * q) - 2 * (m : ℝ) * q ^ 2) ≤ (1 - q) ^ (m - k) := by
    have h1 := pow_one_sub_ge_exp_neg (m := m - k) hq0 hq1
    refine le_trans (Real.exp_le_exp.mpr ?_) h1
    rw [hcast]
    have hkq : 0 ≤ (k : ℝ) * q := by positivity
    have hkq2 : 0 ≤ 2 * (k : ℝ) * q ^ 2 := by positivity
    linarith
  have he1 : Real.exp (-(((m - k : ℕ) : ℝ) * q)) - Real.exp (-((m : ℝ) * q)) ≤
      (k : ℝ) * q := by
    have he_le1 : Real.exp (-(((m - k : ℕ) : ℝ) * q)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h1m : 1 - Real.exp (-((k : ℝ) * q)) ≤ (k : ℝ) * q := by
      linarith [Real.add_one_le_exp (-((k : ℝ) * q))]
    have heq2 : Real.exp (-((m : ℝ) * q)) =
        Real.exp (-(((m - k : ℕ) : ℝ) * q)) * Real.exp (-((k : ℝ) * q)) := by
      rw [← Real.exp_add, hcast]; congr 1; ring
    rw [heq2, ← mul_one_sub]
    exact (mul_le_mul_of_nonneg_left h1m (Real.exp_pos _).le).trans
      (mul_le_of_le_one_left (by positivity) he_le1)
  have he2 : Real.exp (-((m : ℝ) * q)) -
      Real.exp (-((m : ℝ) * q) - 2 * (m : ℝ) * q ^ 2) ≤ 2 * M ^ 2 / (m : ℝ) := by
    have he_le1 : Real.exp (-((m : ℝ) * q)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h1m : 1 - Real.exp (-(2 * (m : ℝ) * q ^ 2)) ≤ 2 * (m : ℝ) * q ^ 2 := by
      linarith [Real.add_one_le_exp (-(2 * (m : ℝ) * q ^ 2))]
    have heq2 : Real.exp (-((m : ℝ) * q) - 2 * (m : ℝ) * q ^ 2) =
        Real.exp (-((m : ℝ) * q)) * Real.exp (-(2 * (m : ℝ) * q ^ 2)) := by
      rw [← Real.exp_add]; congr 1
    have hbound : 2 * (m : ℝ) * q ^ 2 ≤ 2 * M ^ 2 / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      have hsq : ((m : ℝ) * q) ^ 2 ≤ M ^ 2 :=
        sq_le_sq' (by linarith [mul_nonneg hm_pos.le hq0, hmq]) hmq
      linarith [show 2 * (m : ℝ) * q ^ 2 * (m : ℝ) = 2 * ((m : ℝ) * q) ^ 2 by ring]
    rw [heq2, ← mul_one_sub]
    exact ((mul_le_mul_of_nonneg_left h1m (Real.exp_pos _).le).trans
      (mul_le_of_le_one_left (by positivity) he_le1)).trans hbound
  rw [abs_sub_le_iff]
  constructor <;> linarith [show 0 ≤ 2 * M ^ 2 / (m : ℝ) by positivity,
    show 0 ≤ (k : ℝ) * q by positivity]

private lemma tendsto_choose_div_pow_factorial (k : ℕ) :
    Tendsto (fun m : ℕ ↦ (m.choose k : ℝ) * (k.factorial : ℝ) / (m : ℝ) ^ k)
      atTop (𝓝 1) := by
  have hprod : Tendsto (fun m : ℕ ↦ ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (m : ℝ)))
      atTop (𝓝 1) := by
    have heq : (1 : ℝ) = ∏ _i ∈ Finset.range k, (1 : ℝ) := by simp
    conv_rhs => rw [heq]
    refine tendsto_finsetProd (Finset.range k) fun i _ ↦ ?_
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine hprod.congr' (eventually_atTop.mpr ⟨max k 1, fun m hm ↦ ?_⟩)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (le_max_right k 1).trans hm; omega)
  dsimp only
  have hdesc_nat : m.choose k * k.factorial = m.descFactorial k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  have hdesc : (m.choose k : ℝ) * (k.factorial : ℝ) = (m.descFactorial k : ℝ) := by
    exact_mod_cast hdesc_nat
  rw [hdesc, ← descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_prod_range,
    show (m : ℝ) ^ k = ∏ _i ∈ Finset.range k, (m : ℝ) by simp, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  field_simp [hm0]

/-- Uniform Binomial–Poisson convergence for a fixed count `k` on bounded rate intervals
`λ ∈ [0, M]`. -/
theorem uniform_binomial_sub_poissProb_le (k : ℕ) {M η : ℝ} (hM : 0 < M) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∃ δ > 0, ∀ m ≥ N₀, ∀ (q : unitInterval) (lam : ℝ),
      lam ∈ Set.Icc (0 : ℝ) M → |(m : ℝ) * (q : ℝ) - lam| ≤ δ →
        |(binomial m q).real {k} - poissProb lam k| ≤ η := by
  let M₁ : ℝ := M + 1
  have hkfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  let C_pow : ℝ := (k : ℝ) * M₁ ^ (k - 1) + 1
  have hC_pos : 0 < C_pow := by positivity
  have hpow_lip : ∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) M₁ → y ∈ Set.Icc (0 : ℝ) M₁ →
      |x ^ k - y ^ k| ≤ C_pow * |x - y| := by
    intro x y hx hy
    rcases k with _ | k'
    · simp only [pow_zero, sub_self, abs_zero]
      exact mul_nonneg hC_pos.le (abs_nonneg _)
    · rw [← geom_sum₂_mul x y (k' + 1), abs_mul]
      simp only [Nat.add_sub_cancel]
      have hsum_le : |∑ i ∈ Finset.range (k' + 1), x ^ i * y ^ (k' - i)| ≤
          ((k' + 1 : ℕ) : ℝ) * M₁ ^ k' := by
        calc |∑ i ∈ Finset.range (k' + 1), x ^ i * y ^ (k' - i)|
            ≤ ∑ i ∈ Finset.range (k' + 1), |x ^ i * y ^ (k' - i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ Finset.range (k' + 1), M₁ ^ k' := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hi' : i ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [abs_of_nonneg (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg hy.1 _))]
              calc x ^ i * y ^ (k' - i) ≤ M₁ ^ i * M₁ ^ (k' - i) :=
                    mul_le_mul (pow_le_pow_left₀ hx.1 hx.2 i) (pow_le_pow_left₀ hy.1 hy.2 _)
                      (pow_nonneg hy.1 _) (pow_nonneg (by linarith) _)
                _ = M₁ ^ (i + (k' - i)) := by rw [← pow_add]
                _ = M₁ ^ k' := by rw [Nat.add_sub_cancel' hi']
          _ = ((k' + 1 : ℕ) : ℝ) * M₁ ^ k' := by simp
      refine (mul_le_mul_of_nonneg_right hsum_le (abs_nonneg _)).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      simp only [C_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      linarith
  let K_fac : ℝ := M₁ ^ k / (k.factorial : ℝ) + 1
  have hK_ge : 1 ≤ K_fac := by
    dsimp only [K_fac]
    linarith [show 0 ≤ M₁ ^ k / (k.factorial : ℝ) by positivity]
  let δ : ℝ := min 1 (min (η / (4 * K_fac)) (η * (k.factorial : ℝ) / (4 * C_pow)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hδ_exp : δ * K_fac ≤ η / 4 := by
    have h1 : δ ≤ η / (4 * K_fac) := (min_le_right _ _).trans (min_le_left _ _)
    calc δ * K_fac ≤ (η / (4 * K_fac)) * K_fac := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = η / 4 := by field_simp
  have hδ_pow : C_pow * δ / (k.factorial : ℝ) ≤ η / 4 := by
    have h1 : δ ≤ η * (k.factorial : ℝ) / (4 * C_pow) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc C_pow * δ / (k.factorial : ℝ)
        ≤ C_pow * (η * (k.factorial : ℝ) / (4 * C_pow)) / (k.factorial : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC_pos.le) hkfact_pos.le
      _ = η / 4 := by field_simp [hC_pos.ne', hkfact_pos.ne']
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp <|
    (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_choose_div_pow_factorial k)).eventually
      (gt_mem_nhds (by positivity : 0 < η / (4 * K_fac)))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * M₁)
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (4 * (2 * M₁ ^ 2 + (k : ℝ) * M₁) * K_fac / η)
  refine ⟨max (max k 1) (max N₁ (max N₂ N₃)), δ, hδ_pos, fun m hm q lam hlam hdiff ↦ ?_⟩
  have hkm : k ≤ m := ((le_max_left k 1).trans (le_max_left _ _)).trans hm
  have hm_pos_nat : 0 < m := by
    have : 1 ≤ m := ((le_max_right k 1).trans (le_max_left _ _)).trans hm
    omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos_nat
  have hmN₁ : N₁ ≤ m := ((le_max_left N₁ _).trans (le_max_right _ _)).trans hm
  have hmN₂ : N₂ ≤ m :=
    (((le_max_left N₂ N₃).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hm
  have hmN₃ : N₃ ≤ m :=
    (((le_max_right N₂ N₃).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hm
  have hmq_nn : 0 ≤ (m : ℝ) * (q : ℝ) := mul_nonneg hm_pos.le q.2.1
  have hmq_le : (m : ℝ) * (q : ℝ) ≤ M₁ := by
    have := (abs_sub_le_iff.mp hdiff).1
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    linarith [hlam.2, hδ_le1]
  have hq_le_half : (q : ℝ) ≤ 1 / 2 := by
    have h2m : 2 * M₁ < (m : ℝ) := hN₂.trans_le (mod_cast hmN₂)
    nlinarith
  have hbin_eq : (binomial m q).real {k} =
      ((m.choose k : ℝ) * (k.factorial : ℝ) / (m : ℝ) ^ k) *
        (((m : ℝ) * (q : ℝ)) ^ k / (k.factorial : ℝ)) * (1 - (q : ℝ)) ^ (m - k) := by
    rw [measureReal_def, binomial_singleton, ENNReal.toReal_ofReal (mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg q.2.1 _))
      (pow_nonneg (sub_nonneg.mpr q.2.2) _))]
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    field_simp [hm_ne, hkfact_pos.ne']
    rw [mul_pow]
    ring
  let r_n : ℝ := (m.choose k : ℝ) * (k.factorial : ℝ) / (m : ℝ) ^ k
  let s_q : ℝ := ((m : ℝ) * (q : ℝ)) ^ k / (k.factorial : ℝ)
  let e_q : ℝ := (1 - (q : ℝ)) ^ (m - k)
  let s_l : ℝ := lam ^ k / (k.factorial : ℝ)
  let e_l : ℝ := Real.exp (-lam)
  have hsq_bound : |s_q| ≤ K_fac := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hmq_nn hmq_le k) hkfact_pos.le).trans
      (by dsimp only [K_fac]; linarith)
  have heq_bound : |e_q| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr q.2.2) _)]
    exact pow_le_one₀ (sub_nonneg.mpr q.2.2) (sub_le_self 1 q.2.1)
  have h1 : |r_n * s_q * e_q - s_q * e_q| ≤ η / 4 := by
    have hr_err : |r_n - 1| ≤ η / (4 * K_fac) := by
      simpa [r_n, Real.norm_eq_abs] using (hN₁ m hmN₁).le
    calc |r_n * s_q * e_q - s_q * e_q| = |r_n - 1| * |s_q| * |e_q| := by
          rw [show r_n * s_q * e_q - s_q * e_q = (r_n - 1) * s_q * e_q by ring, abs_mul, abs_mul]
      _ ≤ (η / (4 * K_fac)) * K_fac * 1 :=
          mul_le_mul (mul_le_mul hr_err hsq_bound (abs_nonneg _) (by positivity))
            heq_bound (abs_nonneg _) (by positivity)
      _ = η / 4 := by field_simp
  have h2 : |s_q * e_q - s_q * Real.exp (-((m : ℝ) * (q : ℝ)))| ≤ η / 4 := by
    have hraw := abs_one_sub_pow_sub_exp_neg hm_pos_nat hkm q.2.1 hq_le_half hmq_le
    have hq_le_m : (k : ℝ) * (q : ℝ) ≤ (k : ℝ) * M₁ / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      calc (k : ℝ) * (q : ℝ) * (m : ℝ) = (k : ℝ) * ((m : ℝ) * (q : ℝ)) := by ring
        _ ≤ (k : ℝ) * M₁ := mul_le_mul_of_nonneg_left hmq_le (Nat.cast_nonneg _)
    have hm_gt : 4 * (2 * M₁ ^ 2 + (k : ℝ) * M₁) * K_fac / η < (m : ℝ) :=
      hN₃.trans_le (mod_cast hmN₃)
    have he_err : |e_q - Real.exp (-((m : ℝ) * (q : ℝ)))| ≤ η / (4 * K_fac) := by
      refine hraw.trans ?_
      calc 2 * M₁ ^ 2 / (m : ℝ) + (k : ℝ) * (q : ℝ)
          ≤ 2 * M₁ ^ 2 / (m : ℝ) + (k : ℝ) * M₁ / (m : ℝ) := add_le_add_right hq_le_m _
        _ = (2 * M₁ ^ 2 + (k : ℝ) * M₁) / (m : ℝ) := (add_div _ _ _).symm
        _ ≤ η / (4 * K_fac) := by
            rw [div_le_div_iff₀ hm_pos (by positivity)]
            have hdiv := ((div_lt_iff₀ hη).mp hm_gt).le
            linarith
    calc |s_q * e_q - s_q * Real.exp (-((m : ℝ) * (q : ℝ)))|
        = |s_q| * |e_q - Real.exp (-((m : ℝ) * (q : ℝ)))| := by rw [← mul_sub, abs_mul]
      _ ≤ K_fac * (η / (4 * K_fac)) :=
          mul_le_mul hsq_bound he_err (abs_nonneg _) (by positivity)
      _ = η / 4 := by field_simp
  have h3_exp : |Real.exp (-((m : ℝ) * (q : ℝ))) - e_l| ≤ δ := by
    dsimp only [e_l]
    rcases le_or_gt ((m : ℝ) * (q : ℝ)) lam with hle | hgt
    · have hdiff1 : Real.exp (-((m : ℝ) * (q : ℝ))) - Real.exp (-lam) ≤
          lam - (m : ℝ) * (q : ℝ) := by
        have h_pos : Real.exp (-((m : ℝ) * (q : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have heq : Real.exp (-lam) =
            Real.exp (-((m : ℝ) * (q : ℝ))) * Real.exp (-(lam - (m : ℝ) * (q : ℝ))) := by
          rw [← Real.exp_add]; congr 1; ring
        have h1m : 1 - Real.exp (-(lam - (m : ℝ) * (q : ℝ))) ≤ lam - (m : ℝ) * (q : ℝ) := by
          linarith [Real.add_one_le_exp (-(lam - (m : ℝ) * (q : ℝ)))]
        rw [heq, ← mul_one_sub]
        exact (mul_le_mul_of_nonneg_left h1m (Real.exp_pos _).le).trans
          (mul_le_of_le_one_left (sub_nonneg.mpr hle) h_pos)
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hle)))]
      exact hdiff1.trans ((le_abs_self _).trans (by rw [abs_sub_comm]; exact hdiff))
    · have hdiff1 : Real.exp (-lam) - Real.exp (-((m : ℝ) * (q : ℝ))) ≤
          (m : ℝ) * (q : ℝ) - lam := by
        have h_pos : Real.exp (-lam) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hlam.1])
        have heq : Real.exp (-((m : ℝ) * (q : ℝ))) =
            Real.exp (-lam) * Real.exp (-((m : ℝ) * (q : ℝ) - lam)) := by
          rw [← Real.exp_add]; congr 1; ring
        have h1m : 1 - Real.exp (-((m : ℝ) * (q : ℝ) - lam)) ≤ (m : ℝ) * (q : ℝ) - lam := by
          linarith [Real.add_one_le_exp (-((m : ℝ) * (q : ℝ) - lam))]
        rw [heq, ← mul_one_sub]
        exact (mul_le_mul_of_nonneg_left h1m (Real.exp_pos _).le).trans
          (mul_le_of_le_one_left (sub_nonneg.mpr hgt.le) h_pos)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hgt.le)))]
      exact hdiff1.trans ((le_abs_self _).trans hdiff)
  have h3 : |s_q * Real.exp (-((m : ℝ) * (q : ℝ))) - s_q * e_l| ≤ η / 4 := by
    calc |s_q * Real.exp (-((m : ℝ) * (q : ℝ))) - s_q * e_l|
        = |s_q| * |Real.exp (-((m : ℝ) * (q : ℝ))) - e_l| := by rw [← mul_sub, abs_mul]
      _ ≤ K_fac * δ := mul_le_mul hsq_bound h3_exp (abs_nonneg _) (by positivity)
      _ ≤ η / 4 := by rw [mul_comm]; exact hδ_exp
  have h4 : |s_q * e_l - s_l * e_l| ≤ η / 4 := by
    have hsq_l : |s_q - s_l| ≤ C_pow * δ / (k.factorial : ℝ) := by
      dsimp only [s_q, s_l]
      rw [← sub_div, abs_div, abs_of_pos hkfact_pos]
      exact div_le_div_of_nonneg_right
        ((hpow_lip _ _ ⟨hmq_nn, hmq_le⟩ ⟨hlam.1, by linarith [hlam.2]⟩).trans
          (mul_le_mul_of_nonneg_left hdiff hC_pos.le)) hkfact_pos.le
    have hel_le : |e_l| ≤ 1 := by
      dsimp only [e_l]
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith [hlam.1])
    calc |s_q * e_l - s_l * e_l| = |s_q - s_l| * |e_l| := by rw [← sub_mul, abs_mul]
      _ ≤ (C_pow * δ / (k.factorial : ℝ)) * 1 :=
          mul_le_mul hsq_l hel_le (abs_nonneg _) (by positivity)
      _ = C_pow * δ / (k.factorial : ℝ) := mul_one _
      _ ≤ η / 4 := hδ_pow
  have hsplit : (binomial m q).real {k} - poissProb lam k =
      (r_n * s_q * e_q - s_q * e_q) + (s_q * e_q - s_q * Real.exp (-((m : ℝ) * (q : ℝ)))) +
        (s_q * Real.exp (-((m : ℝ) * (q : ℝ))) - s_q * e_l) + (s_q * e_l - s_l * e_l) := by
    rw [hbin_eq, poissProb_def]
    dsimp only [r_n, s_q, e_q, s_l, e_l]
    ring
  rw [hsplit]
  calc |((r_n * s_q * e_q - s_q * e_q) + (s_q * e_q - s_q * Real.exp (-((m : ℝ) * (q : ℝ)))) +
          (s_q * Real.exp (-((m : ℝ) * (q : ℝ))) - s_q * e_l)) + (s_q * e_l - s_l * e_l)|
      ≤ |r_n * s_q * e_q - s_q * e_q| + |s_q * e_q - s_q * Real.exp (-((m : ℝ) * (q : ℝ)))| +
          |s_q * Real.exp (-((m : ℝ) * (q : ℝ))) - s_q * e_l| + |s_q * e_l - s_l * e_l| := by
        linarith [abs_add_le
          ((r_n * s_q * e_q - s_q * e_q) + (s_q * e_q - s_q * Real.exp (-((m : ℝ) * (q : ℝ)))) +
            (s_q * Real.exp (-((m : ℝ) * (q : ℝ))) - s_q * e_l)) (s_q * e_l - s_l * e_l),
          abs_add_le
            ((r_n * s_q * e_q - s_q * e_q) + (s_q * e_q - s_q * Real.exp (-((m : ℝ) * (q : ℝ)))))
            (s_q * Real.exp (-((m : ℝ) * (q : ℝ))) - s_q * e_l),
          abs_add_le (r_n * s_q * e_q - s_q * e_q)
            (s_q * e_q - s_q * Real.exp (-((m : ℝ) * (q : ℝ))))]
    _ ≤ η / 4 + η / 4 + η / 4 + η / 4 := by linarith
    _ = η := by ring

/-- Limiting convergence of the Poisson–exponential integral on converging intervals
`w₁ n..w₂ n → a..b`: `∫ w in w₁ n..w₂ n, poissProb (3*w) k * (1 - w/n)^(n-1) →
  ∫ w in a..b, poissProb (3*w) k * exp(-w)`. -/
theorem tendsto_integral_poissProb_exp (k : ℕ) {w₁ w₂ : ℕ → ℝ} {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hw₁_nn : ∀ᶠ n in atTop, 0 ≤ w₁ n) (hw₁₂ : ∀ᶠ n in atTop, w₁ n ≤ w₂ n)
    (hw₁ : Tendsto w₁ atTop (𝓝 a)) (hw₂ : Tendsto w₂ atTop (𝓝 b)) :
    Tendsto (fun n : ℕ ↦
        ∫ w in (w₁ n)..(w₂ n), poissProb (3 * w) k * (1 - w / (n : ℝ)) ^ (n - 1))
      atTop (𝓝 (∫ w in a..b, poissProb (3 * w) k * Real.exp (-w))) := by
  let B : ℝ := b + 1
  have hB_pos : 0 < B := by linarith
  have hcont_p : Continuous (fun w : ℝ ↦ poissProb (3 * w) k) := by
    have heq : (fun w : ℝ ↦ poissProb (3 * w) k) =
        fun w ↦ Real.exp (-(3 * w)) * (3 * w) ^ k / (k.factorial : ℝ) := rfl
    rw [heq]; fun_prop
  have hcont_e : Continuous (fun w : ℝ ↦ poissProb (3 * w) k * Real.exp (-w)) :=
    hcont_p.mul (Real.continuous_exp.comp continuous_neg)
  have hcont_n (n : ℕ) :
      Continuous (fun w : ℝ ↦ poissProb (3 * w) k * (1 - w / (n : ℝ)) ^ (n - 1)) :=
    hcont_p.mul ((continuous_const.sub (continuous_id.div_const _)).pow _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (2 * B) (3 * (2 * B ^ 2 + B) * B / ε))
  have hw₂_le : ∀ᶠ n in atTop, w₂ n ≤ B := hw₂.eventually (ge_mem_nhds (by linarith : b < B))
  have hw₁_close : ∀ᶠ n in atTop, |w₁ n - a| ≤ ε / 4 :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hw₁).eventually (gt_mem_nhds (by positivity : 0 < ε / 4))
      |>.mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h.le
  have hw₂_close : ∀ᶠ n in atTop, |w₂ n - b| ≤ ε / 4 :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hw₂).eventually (gt_mem_nhds (by positivity : 0 < ε / 4))
      |>.mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hw₁_nn.and (hw₁₂.and (hw₂_le.and (hw₁_close.and hw₂_close))))
  refine ⟨max (max N N₀) 2, fun n hn ↦ ?_⟩
  obtain ⟨hw1_nn, hw12_le, hw2_leB, h1_cl, h2_cl⟩ :=
    hN n ((le_max_left N N₀).trans (le_max_left _ 2) |>.trans hn)
  have hn0 : N₀ ≤ n := ((le_max_right N N₀).trans (le_max_left _ 2)).trans hn
  have hn2 : 2 ≤ n := (le_max_right _ 2).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2B_lt : 2 * B < (n : ℝ) := (le_max_left _ _ |>.trans_lt hN₀).trans_le (mod_cast hn0)
  have h3B_lt : 3 * (2 * B ^ 2 + B) * B / ε < (n : ℝ) :=
    (le_max_right _ _ |>.trans_lt hN₀).trans_le (mod_cast hn0)
  have hest (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) B) :
      |poissProb (3 * w) k * (1 - w / (n : ℝ)) ^ (n - 1) -
          poissProb (3 * w) k * Real.exp (-w)| ≤ (2 * B ^ 2 + B) / (n : ℝ) := by
    have hp0 : 0 ≤ poissProb (3 * w) k := poissProb_nonneg (by linarith [hw.1]) k
    have hp1 : poissProb (3 * w) k ≤ 1 := poissProb_le_one (by linarith [hw.1]) k
    have hwn0 : 0 ≤ w / (n : ℝ) := div_nonneg hw.1 hn_pos.le
    have hwn_half : w / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hn_pos two_pos]; nlinarith [hw.2]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hup : (1 - w / (n : ℝ)) ^ (n - 1) ≤ Real.exp (-w + w / (n : ℝ)) := by
      have h1 := pow_one_sub_le_exp_neg (n := n - 1) hwn0 (by linarith)
      refine h1.trans_eq (congrArg Real.exp ?_)
      rw [hcast]; field_simp [hn_pos.ne']; ring
    have hlo : Real.exp (-w - 2 * B ^ 2 / (n : ℝ)) ≤ (1 - w / (n : ℝ)) ^ (n - 1) := by
      have h1 := pow_one_sub_ge_exp_neg (m := n - 1) hwn0 hwn_half
      refine (Real.exp_le_exp.mpr ?_).trans h1
      rw [hcast]
      have hsq : w ^ 2 ≤ B ^ 2 := sq_le_sq' (by linarith [hw.1, hw.2]) hw.2
      have h2B_le : 2 * (((n : ℝ) - 1) * (w / (n : ℝ)) ^ 2) ≤ 2 * B ^ 2 / (n : ℝ) := by
        have h1' : (n : ℝ) - 1 ≤ (n : ℝ) := by linarith
        calc 2 * (((n : ℝ) - 1) * (w / (n : ℝ)) ^ 2)
            ≤ 2 * ((n : ℝ) * (w / (n : ℝ)) ^ 2) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1' (sq_nonneg _))
                zero_le_two
          _ = 2 * w ^ 2 / (n : ℝ) := by field_simp [hn_pos.ne']
          _ ≤ 2 * B ^ 2 / (n : ℝ) := div_le_div_of_nonneg_right (by linarith) hn_pos.le
      have hdiv_eq : ((n : ℝ) - 1) * (w / (n : ℝ)) = w - w / (n : ℝ) := by
        field_simp [hn_pos.ne']
      have hw_nn : 0 ≤ w / (n : ℝ) := hwn0
      linarith
    have hdiff_pow : |(1 - w / (n : ℝ)) ^ (n - 1) - Real.exp (-w)| ≤
        (2 * B ^ 2 + B) / (n : ℝ) := by
      have hle_u : Real.exp (-w + w / (n : ℝ)) - Real.exp (-w) ≤ B / (n : ℝ) := by
        have he1 : Real.exp (-w + w / (n : ℝ)) ≤ 1 := by
          refine Real.exp_le_one_iff.mpr ?_
          have : w / (n : ℝ) ≤ w := div_le_self hw.1 (by linarith : 1 ≤ (n : ℝ))
          linarith
        have heq : Real.exp (-w) = Real.exp (-w + w / (n : ℝ)) * Real.exp (-(w / (n : ℝ))) := by
          rw [← Real.exp_add]; congr 1; ring
        have h1m : 1 - Real.exp (-(w / (n : ℝ))) ≤ w / (n : ℝ) := by
          linarith [Real.add_one_le_exp (-(w / (n : ℝ)))]
        rw [heq, ← mul_one_sub]
        calc Real.exp (-w + w / (n : ℝ)) * (1 - Real.exp (-(w / (n : ℝ))))
            ≤ 1 * (w / (n : ℝ)) := mul_le_mul he1 h1m (sub_nonneg.mpr
              (Real.exp_le_one_iff.mpr (by linarith))) zero_le_one
          _ ≤ B / (n : ℝ) := by rw [one_mul]; exact div_le_div_of_nonneg_right hw.2 hn_pos.le
      have hle_l : Real.exp (-w) - Real.exp (-w - 2 * B ^ 2 / (n : ℝ)) ≤
          2 * B ^ 2 / (n : ℝ) := by
        have he1 : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hw.1])
        have heq : Real.exp (-w - 2 * B ^ 2 / (n : ℝ)) =
            Real.exp (-w) * Real.exp (-(2 * B ^ 2 / (n : ℝ))) := by
          rw [← Real.exp_add]; congr 1
        have h1m : 1 - Real.exp (-(2 * B ^ 2 / (n : ℝ))) ≤ 2 * B ^ 2 / (n : ℝ) := by
          linarith [Real.add_one_le_exp (-(2 * B ^ 2 / (n : ℝ)))]
        rw [heq, ← mul_one_sub]
        exact (mul_le_mul_of_nonneg_left h1m (Real.exp_pos _).le).trans
          (mul_le_of_le_one_left (by positivity) he1)
      rw [abs_sub_le_iff, add_div]
      constructor <;> linarith [show 0 ≤ 2 * B ^ 2 / (n : ℝ) by positivity,
        show 0 ≤ B / (n : ℝ) by positivity]
    calc |poissProb (3 * w) k * (1 - w / (n : ℝ)) ^ (n - 1) -
            poissProb (3 * w) k * Real.exp (-w)|
        = |poissProb (3 * w) k| * |(1 - w / (n : ℝ)) ^ (n - 1) - Real.exp (-w)| := by
          rw [← mul_sub, abs_mul]
      _ ≤ 1 * ((2 * B ^ 2 + B) / (n : ℝ)) :=
          mul_le_mul (by rwa [abs_of_nonneg hp0]) hdiff_pow (abs_nonneg _) zero_le_one
      _ = (2 * B ^ 2 + B) / (n : ℝ) := one_mul _
  let f_n := fun w : ℝ ↦ poissProb (3 * w) k * (1 - w / (n : ℝ)) ^ (n - 1)
  let f_0 := fun w : ℝ ↦ poissProb (3 * w) k * Real.exp (-w)
  have hint_fn (x y : ℝ) : IntervalIntegrable f_n volume x y := (hcont_n n).intervalIntegrable x y
  have hint_f0 (x y : ℝ) : IntervalIntegrable f_0 volume x y := hcont_e.intervalIntegrable x y
  have hpart : (∫ w in w₁ n..w₂ n, f_n w) - (∫ w in a..b, f_0 w) =
      ((∫ w in w₁ n..w₂ n, f_n w) - (∫ w in w₁ n..w₂ n, f_0 w)) +
        ((∫ w in w₁ n..w₂ n, f_0 w) - (∫ w in a..b, f_0 w)) := by ring
  have hd1 : |(∫ w in w₁ n..w₂ n, f_n w) - (∫ w in w₁ n..w₂ n, f_0 w)| ≤ ε / 3 := by
    rw [← intervalIntegral.integral_sub (hint_fn _ _) (hint_f0 _ _)]
    calc |∫ w in w₁ n..w₂ n, (f_n w - f_0 w)|
        ≤ ∫ w in w₁ n..w₂ n, |f_n w - f_0 w| :=
          intervalIntegral.abs_integral_le_integral_abs hw12_le
      _ ≤ ∫ _ in w₁ n..w₂ n, ((2 * B ^ 2 + B) / (n : ℝ)) := by
          refine intervalIntegral.integral_mono_on hw12_le
            (((hcont_n n).sub hcont_e).abs.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) fun w hw ↦ ?_
          exact hest w ⟨hw1_nn.trans hw.1, hw.2.trans hw2_leB⟩
      _ = ((2 * B ^ 2 + B) / (n : ℝ)) * (w₂ n - w₁ n) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      _ ≤ ((2 * B ^ 2 + B) / (n : ℝ)) * B :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ ε / 3 := by
          have hdiv : 3 * (2 * B ^ 2 + B) * B ≤ (n : ℝ) * ε := ((div_lt_iff₀ hε).mp h3B_lt).le
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hn_pos three_pos]
          linarith
  have hd2 : |(∫ w in w₁ n..w₂ n, f_0 w) - (∫ w in a..b, f_0 w)| ≤ ε / 2 := by
    have hsplit_int : (∫ w in w₁ n..w₂ n, f_0 w) - (∫ w in a..b, f_0 w) =
        (∫ w in w₁ n..a, f_0 w) + (∫ w in b..w₂ n, f_0 w) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals (hint_f0 (w₁ n) a) (hint_f0 a b)
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hint_f0 (w₁ n) b)
        (hint_f0 b (w₂ n))
      linarith
    have hf0_bnd : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → |∫ w in u..v, f_0 w| ≤ |v - u| := by
      intro u v hu hv
      wlog huv : u ≤ v generalizing u v
      · rw [intervalIntegral.integral_symm, abs_neg, abs_sub_comm]
        exact this v u hv hu (not_le.mp huv).le
      rw [abs_of_nonneg (sub_nonneg.mpr huv)]
      calc |∫ w in u..v, f_0 w|
          ≤ ∫ w in u..v, |f_0 w| := intervalIntegral.abs_integral_le_integral_abs huv
        _ ≤ ∫ _ in u..v, (1 : ℝ) := by
            refine intervalIntegral.integral_mono_on huv
              (hcont_e.abs.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
              fun w hw ↦ ?_
            have hw0 : 0 ≤ w := hu.trans hw.1
            have hp0 : 0 ≤ poissProb (3 * w) k := poissProb_nonneg (by linarith) k
            have hp1 : poissProb (3 * w) k ≤ 1 := poissProb_le_one (by linarith) k
            have he0 : 0 ≤ Real.exp (-w) := (Real.exp_pos _).le
            have he1 : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            have hmul : poissProb (3 * w) k * Real.exp (-w) ≤ 1 := by
              calc poissProb (3 * w) k * Real.exp (-w)
                  ≤ 1 * 1 := mul_le_mul hp1 he1 he0 zero_le_one
                _ = 1 := mul_one 1
            dsimp only [f_0]
            rw [abs_of_nonneg (mul_nonneg hp0 he0)]
            exact hmul
        _ = v - u := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have hwa := hf0_bnd (w₁ n) a hw1_nn ha0
    have hwb := hf0_bnd b (w₂ n) (ha0.trans hab) (hw1_nn.trans hw12_le)
    rw [abs_sub_comm a (w₁ n)] at hwa
    rw [hsplit_int]
    exact (abs_add_le _ _).trans (by linarith)
  rw [Real.dist_eq, hpart]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Integrability of `w ↦ poissProb (3 * w) k * exp(-w)` on `(0, ∞)`. -/
theorem integrableOn_poissProb_exp_Ioi (k : ℕ) :
    IntegrableOn (fun w : ℝ ↦ poissProb (3 * w) k * Real.exp (-w)) (Set.Ioi 0) := by
  have heq : (fun w : ℝ ↦ poissProb (3 * w) k * Real.exp (-w)) =
      fun w : ℝ ↦ ((3 : ℝ) ^ k / (k.factorial : ℝ)) * (w ^ k * Real.exp (-(4 * w))) := by
    ext w
    rw [poissProb_def, mul_pow]
    have hexp : Real.exp (-(3 * w)) * Real.exp (-w) = Real.exp (-(4 * w)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-(3 * w)) * (3 ^ k * w ^ k) / (k.factorial : ℝ) * Real.exp (-w)
        = ((3 : ℝ) ^ k / (k.factorial : ℝ)) * (w ^ k * (Real.exp (-(3 * w)) * Real.exp (-w))) := by
          ring
      _ = ((3 : ℝ) ^ k / (k.factorial : ℝ)) * (w ^ k * Real.exp (-(4 * w))) := by rw [hexp]
  rw [heq]
  exact (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k (by norm_num : (0 : ℝ) < 4)).const_mul _

/-- Exact Poisson–exponential integral on `(0, ∞)`:
`∫ w in Ioi 0, poissProb (3 * w) k * exp(-w) = (1 / 4) * (3 / 4)^k`. -/
theorem integral_Ioi_poissProb_exp (k : ℕ) :
    ∫ w in Set.Ioi (0 : ℝ), poissProb (3 * w) k * Real.exp (-w) = (1 / 4 : ℝ) * (3 / 4) ^ k := by
  have heq : (fun w : ℝ ↦ poissProb (3 * w) k * Real.exp (-w)) =
      fun w : ℝ ↦ ((3 : ℝ) ^ k / (k.factorial : ℝ)) * (w ^ k * Real.exp (-(4 * w))) := by
    ext w
    rw [poissProb_def, mul_pow]
    have hexp : Real.exp (-(3 * w)) * Real.exp (-w) = Real.exp (-(4 * w)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-(3 * w)) * (3 ^ k * w ^ k) / (k.factorial : ℝ) * Real.exp (-w)
        = ((3 : ℝ) ^ k / (k.factorial : ℝ)) * (w ^ k * (Real.exp (-(3 * w)) * Real.exp (-w))) := by
          ring
      _ = ((3 : ℝ) ^ k / (k.factorial : ℝ)) * (w ^ k * Real.exp (-(4 * w))) := by rw [hexp]
  rw [heq, integral_const_mul,
    TauCeti.integral_pow_mul_exp_neg_mul_Ioi k (by norm_num : (0 : ℝ) < 4)]
  have hk_ne : (k.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'
  rw [pow_succ', div_pow]
  field_simp [hk_ne]

/-- Interval-integral limit `∫ w in 0..W, poissProb (3 * w) k * exp(-w) → (1 / 4) * (3 / 4)^k`
as `W → ∞`. -/
theorem tendsto_integral_poissProb_exp_top (k : ℕ) :
    Tendsto (fun W : ℝ ↦ ∫ w in (0 : ℝ)..W, poissProb (3 * w) k * Real.exp (-w))
      atTop (𝓝 ((1 / 4 : ℝ) * (3 / 4) ^ k)) := by
  rw [← integral_Ioi_poissProb_exp k]
  exact intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_poissProb_exp_Ioi k) tendsto_id

end PoissonApproximation

/-! ### 2. Uniform Berry–Esseen Binomial–Gaussian Bounds -/

section GaussianApproximation

/-- Explicit Berry–Esseen bound for `Bin(m, q)` on `ℝ`: for `0 < m`, `0 < q < 1`, and any `z : ℝ`,
`|(binomial m q).real {k | k ≤ m*q + z*√(m*q*(1-q))} - Φ(z)| ≤ 27 / √(m*q*(1-q))`. -/
theorem abs_binomial_real_sub_cdf_gaussianReal_le {m : ℕ} (hm : 0 < m)
    {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (z : ℝ) :
    |(binomial m q).real
          {k : ℕ | (k : ℝ) ≤ (m : ℝ) * (q : ℝ) + z * √((m : ℝ) * (q : ℝ) * (1 - (q : ℝ)))} -
        cdf (gaussianReal 0 1) z| ≤
      27 / √((m : ℝ) * (q : ℝ) * (1 - (q : ℝ))) := by
  let ι := Finset.range m
  let μ_b : Measure ℕ := bernoulliMeasure (1 : ℕ) 0 q
  let P : Measure (ι → ℕ) := Measure.pi fun _ : ι ↦ μ_b
  have hP_prob : IsProbabilityMeasure P := by
    dsimp only [P]
    infer_instance
  let X : ℕ → (ι → ℕ) → ℝ := fun j ω ↦
    if h : j ∈ Finset.range m then (ω ⟨j, h⟩ : ℝ) - (q : ℝ) else 0
  have hX_meas : ∀ j < m, AEMeasurable (X j) P := fun j hj ↦ by
    have hj' : j ∈ Finset.range m := Finset.mem_range.mpr hj
    have heq : X j = fun ω : ι → ℕ ↦ (ω ⟨j, hj'⟩ : ℝ) - (q : ℝ) :=
      funext fun ω ↦ dite_eq_left hj'
    rw [heq]
    have heval : Measurable fun ω : ι → ℕ ↦ ω (⟨j, hj'⟩ : ι) :=
      measurable_pi_apply (X := fun _ : ι ↦ ℕ) ⟨j, hj'⟩
    exact (((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp heval).sub
      measurable_const).aemeasurable
  have hind : iIndepFun ((Finset.range m).restrict X) P := by
    have heq : ((Finset.range m).restrict X) =
        fun (j : ι) (ω : ι → ℕ) ↦ (ω j : ℝ) - (q : ℝ) := by
      ext j ω
      exact dite_eq_left j.2
    rw [heq]
    exact iIndepFun_pi (X := fun (_ : ι) (k : ℕ) ↦ (k : ℝ) - (q : ℝ))
      fun _ ↦ (Measurable.of_discrete).aemeasurable
  have h_eval (j : ι) (g : ℕ → ℝ) :
      ∫ ω : ι → ℕ, g (ω j) ∂P = ∫ y : ℕ, g y ∂μ_b :=
    integral_comp_eval (μ := fun _ : ι ↦ μ_b) (Measurable.of_discrete).aestronglyMeasurable
  have h_int_eval (j : ι) (g : ℕ → ℝ) : Integrable (fun ω : ι → ℕ ↦ g (ω j)) P :=
    integrable_comp_eval (μ := fun _ : ι ↦ μ_b) (integrable_bernoulliMeasure (1 : ℕ) 0 q g)
  have hint3 : ∀ j < m, Integrable (fun ω ↦ |X j ω| ^ 3) P := fun j hj ↦ by
    have hj' : j ∈ Finset.range m := Finset.mem_range.mpr hj
    have heq : (fun ω ↦ |X j ω| ^ 3) = fun ω ↦ |(ω ⟨j, hj'⟩ : ℝ) - (q : ℝ)| ^ 3 :=
      funext fun ω ↦ by dsimp only [X]; rw [dite_eq_left hj']
    rw [heq]
    exact h_int_eval ⟨j, hj'⟩ fun k : ℕ ↦ |(k : ℝ) - (q : ℝ)| ^ 3
  have hmean : ∀ j < m, ∫ ω, X j ω ∂P = 0 := fun j hj ↦ by
    have hj' : j ∈ Finset.range m := Finset.mem_range.mpr hj
    have heq : X j = fun ω : ι → ℕ ↦ (ω ⟨j, hj'⟩ : ℝ) - (q : ℝ) :=
      funext fun ω ↦ dite_eq_left hj'
    rw [heq, h_eval ⟨j, hj'⟩ fun k : ℕ ↦ (k : ℝ) - (q : ℝ), integral_bernoulliMeasure]
    simp only [Nat.cast_one, Nat.cast_zero, smul_eq_mul]
    ring
  have hvar (j : ℕ) (hj : j ∈ Finset.range m) :
      ∫ ω, X j ω ^ 2 ∂P = (q : ℝ) * (1 - (q : ℝ)) := by
    have heq : (fun ω ↦ X j ω ^ 2) = fun ω ↦ ((ω ⟨j, hj⟩ : ℝ) - (q : ℝ)) ^ 2 :=
      funext fun ω ↦ by dsimp only [X]; rw [dite_eq_left hj]
    rw [heq, h_eval ⟨j, hj⟩ fun k : ℕ ↦ ((k : ℝ) - (q : ℝ)) ^ 2, integral_bernoulliMeasure]
    simp only [Nat.cast_one, Nat.cast_zero, smul_eq_mul]
    ring
  have habs3 (j : ℕ) (hj : j ∈ Finset.range m) :
      ∫ ω, |X j ω| ^ 3 ∂P ≤ (q : ℝ) * (1 - (q : ℝ)) := by
    have heq : (fun ω ↦ |X j ω| ^ 3) = fun ω ↦ |(ω ⟨j, hj⟩ : ℝ) - (q : ℝ)| ^ 3 :=
      funext fun ω ↦ by dsimp only [X]; rw [dite_eq_left hj]
    rw [heq, h_eval ⟨j, hj⟩ fun k : ℕ ↦ |(k : ℝ) - (q : ℝ)| ^ 3, integral_bernoulliMeasure]
    simp only [Nat.cast_one, Nat.cast_zero, zero_sub, abs_neg, smul_eq_mul]
    rw [abs_of_pos hq0, abs_of_pos (sub_pos.mpr hq1)]
    have hpoly : (q : ℝ) * ((1 : ℝ) - (q : ℝ)) ^ 3 + (1 - (q : ℝ)) * (q : ℝ) ^ 3 =
        (q : ℝ) * (1 - (q : ℝ)) * ((1 - (q : ℝ)) ^ 2 + (q : ℝ) ^ 2) := by ring
    have hquad : (1 - (q : ℝ)) ^ 2 + (q : ℝ) ^ 2 ≤ 1 := by
      have : 1 - ((1 - (q : ℝ)) ^ 2 + (q : ℝ) ^ 2) = 2 * (q : ℝ) * (1 - (q : ℝ)) := by ring
      nlinarith [mul_pos hq0 (sub_pos.mpr hq1)]
    rw [hpoly]
    exact mul_le_of_le_one_right (mul_nonneg hq0.le (sub_nonneg.mpr hq1.le)) hquad
  have hB_eq : ∑ j ∈ Finset.range m, ∫ ω, X j ω ^ 2 ∂P =
      (m : ℝ) * (q : ℝ) * (1 - (q : ℝ)) := by
    rw [Finset.sum_congr rfl hvar, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hB_pos : 0 < ∑ j ∈ Finset.range m, ∫ ω, X j ω ^ 2 ∂P := by
    rw [hB_eq]
    exact mul_pos (mul_pos (Nat.cast_pos.mpr hm) hq0) (sub_pos.mpr hq1)
  have hBE := abs_measureReal_sum_le_sub_cdf_gaussianReal_le hX_meas hind hint3 hmean hB_pos z
  have hmap : P.map (fun ω : ι → ℕ ↦ ∑ j : ι, ω j) = binomial m q := by
    have h := TauCeti.Probability.map_sum_pi_bernoulliMeasure (fun _ : ι ↦ q)
    rwa [TauCeti.Probability.poissonBinomialMeasure_const, Fintype.card_coe,
      Finset.card_range] at h
  have hsum_X (ω : ι → ℕ) :
      ∑ j ∈ Finset.range m, X j ω = ((∑ j : ι, ω j : ℕ) : ℝ) - (m : ℝ) * (q : ℝ) := by
    rw [← Finset.sum_attach (Finset.range m) (fun j ↦ X j ω)]
    change (∑ j : ι, X j.1 ω) = ((∑ j : ι, ω j : ℕ) : ℝ) - (m : ℝ) * (q : ℝ)
    have heq : (∑ j : ι, X j.1 ω) = ∑ j : ι, ((ω j : ℝ) - (q : ℝ)) :=
      Finset.sum_congr rfl fun j _ ↦ dite_eq_left j.2
    rw [heq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      Finset.card_range, nsmul_eq_mul, Nat.cast_sum]
  have hprob_eq : P.real {ω | (√(∑ j ∈ Finset.range m, ∫ ω', X j ω' ^ 2 ∂P))⁻¹ *
        ∑ j ∈ Finset.range m, X j ω ≤ z} =
      (binomial m q).real
        {k : ℕ | (k : ℝ) ≤ (m : ℝ) * (q : ℝ) + z * √((m : ℝ) * (q : ℝ) * (1 - (q : ℝ)))} := by
    have hsqrt_pos : 0 < √((m : ℝ) * (q : ℝ) * (1 - (q : ℝ))) :=
      Real.sqrt_pos.mpr (by rw [← hB_eq]; exact hB_pos)
    have hset : {ω : ι → ℕ | (√(∑ j ∈ Finset.range m, ∫ ω', X j ω' ^ 2 ∂P))⁻¹ *
          ∑ j ∈ Finset.range m, X j ω ≤ z} =
        (fun ω : ι → ℕ ↦ ∑ j : ι, ω j) ⁻¹'
          {k : ℕ | (k : ℝ) ≤ (m : ℝ) * (q : ℝ) + z * √((m : ℝ) * (q : ℝ) * (1 - (q : ℝ)))} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hB_eq, hsum_X]
      rw [inv_mul_le_iff₀ hsqrt_pos]
      constructor <;> intro h <;> linarith
    rw [hset, ← map_measureReal_apply (Measurable.of_discrete) (MeasurableSet.of_discrete), hmap]
  have hrhs_le : 27 * (∑ j ∈ Finset.range m, ∫ ω, X j ω ^ 2 ∂P) ^ (-(3 / 2 : ℝ)) *
        ∑ j ∈ Finset.range m, ∫ ω, |X j ω| ^ 3 ∂P ≤
      27 / √((m : ℝ) * (q : ℝ) * (1 - (q : ℝ))) := by
    let B : ℝ := (m : ℝ) * (q : ℝ) * (1 - (q : ℝ))
    have hB : 0 < B := by dsimp only [B]; rw [← hB_eq]; exact hB_pos
    have hsum3_le : ∑ j ∈ Finset.range m, ∫ ω, |X j ω| ^ 3 ∂P ≤ B := by
      calc ∑ j ∈ Finset.range m, ∫ ω, |X j ω| ^ 3 ∂P
          ≤ ∑ _j ∈ Finset.range m, (q : ℝ) * (1 - (q : ℝ)) := Finset.sum_le_sum habs3
        _ = B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp [B]; ring
    rw [hB_eq]
    change 27 * B ^ (-(3 / 2 : ℝ)) * ∑ j ∈ Finset.range m, ∫ ω, |X j ω| ^ 3 ∂P ≤ 27 / √B
    calc 27 * B ^ (-(3 / 2 : ℝ)) * ∑ j ∈ Finset.range m, ∫ ω, |X j ω| ^ 3 ∂P
        ≤ 27 * B ^ (-(3 / 2 : ℝ)) * B :=
          mul_le_mul_of_nonneg_left hsum3_le (by positivity)
      _ = 27 * (B ^ (-(3 / 2 : ℝ)) * B ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = 27 * B ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hB]; norm_num
      _ = 27 / √B := by
          rw [Real.sqrt_eq_rpow, div_eq_mul_inv, Real.rpow_neg hB.le]; congr 2
  rw [← hprob_eq]
  exact hBE.trans hrhs_le

/-- Uniform Berry–Esseen convergence for standardized `Bin(n - 2, q)` CDFs around `ν ∈ (0, 1)`
under `√n * |q - ν| ≤ δ`. -/
theorem uniform_binomial_sub_cdf_gaussianReal {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (z : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∃ δ > 0, ∀ n ≥ N₀, ∀ (q : unitInterval),
      √(n : ℝ) * |(q : ℝ) - ν| ≤ δ →
        |(binomial (n - 2) q).real
              {k : ℕ | (k : ℝ) ≤ (n : ℝ) * ν + z * √((n : ℝ) * ν * (1 - ν))} -
            cdf (gaussianReal 0 1) z| ≤ η := by
  let ε₀ : ℝ := min (ν / 2) ((1 - ν) / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
  have hv_lo : ν / 2 * ((1 - ν) / 2) > 0 := by positivity
  let c_v : ℝ := ν / 2 * ((1 - ν) / 2)
  have hc_v_pos : 0 < c_v := hv_lo
  have hvar_v : 0 < ν * (1 - ν) := mul_pos hν0 (sub_pos.mpr hν1)
  let σ_v : ℝ := √(ν * (1 - ν))
  have hσ_v_pos : 0 < σ_v := Real.sqrt_pos.mpr hvar_v
  have hσ_c_pos : 0 < √c_v := Real.sqrt_pos.mpr hc_v_pos
  have hC_lip : 0 ≤ (√(2 * Real.pi * 1))⁻¹ := by positivity
  let K_lip : ℝ := (√(2 * Real.pi * 1))⁻¹ + 1
  have hK_pos : 0 < K_lip := by positivity
  let δ : ℝ := min 1 (η * √(c_v / 2) / (6 * K_lip))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  let C_sqrt : ℝ := (2 + 3 * |z| / σ_v) / √(c_v / 2)
  have hC_sqrt_nn : 0 ≤ C_sqrt := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((δ / ε₀) ^ 2 + 4)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * (27 * 4 / (η * √c_v)) ^ 2 + 4)
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt ((3 * K_lip * C_sqrt / η) ^ 2 + 4)
  refine ⟨max N₁ (max N₂ N₃), δ, hδ_pos, fun n hn q hdiff ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn3 : N₃ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn_ge4 : 4 ≤ n := by
    have hn1R : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn1
    have hsq_nn : 0 ≤ (δ / ε₀) ^ 2 := sq_nonneg _
    have h4 : (4 : ℝ) < (n : ℝ) := by linarith [hN₁, hn1R, hsq_nn]
    have h4n : 4 < n := by exact_mod_cast h4
    omega
  have h4R : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_ge4
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hm_pos_nat : 0 < n - 2 := by omega
  have hm_ge_half : (n : ℝ) / 2 ≤ ((n - 2 : ℕ) : ℝ) := by
    have : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
    linarith
  have hm_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by linarith
  have hsqrt_n_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_half_c : 0 < √(c_v / 2) := Real.sqrt_pos.mpr (by positivity)
  have hqn_le_eps : |(q : ℝ) - ν| ≤ ε₀ := by
    have hsq : (δ / ε₀) ^ 2 < (n : ℝ) := by
      have hn1R : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn1
      linarith [hN₁, hn1R]
    have hsqrt_gt : δ / ε₀ < √(n : ℝ) := by
      rw [← Real.sqrt_sq (div_nonneg hδ_pos.le hε₀_pos.le)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    calc |(q : ℝ) - ν| = (√(n : ℝ) * |(q : ℝ) - ν|) / √(n : ℝ) := by field_simp [hsqrt_n_pos.ne']
      _ ≤ δ / √(n : ℝ) := div_le_div_of_nonneg_right hdiff hsqrt_n_pos.le
      _ ≤ δ / (δ / ε₀) := div_le_div_of_nonneg_left hδ_pos.le (by positivity) hsqrt_gt.le
      _ = ε₀ := by field_simp [hδ_pos.ne', hε₀_pos.ne']
  have hq0 : ν / 2 ≤ (q : ℝ) := by
    linarith [(abs_sub_le_iff.mp hqn_le_eps).2, min_le_left (ν / 2) ((1 - ν) / 2)]
  have h1q0 : (1 - ν) / 2 ≤ 1 - (q : ℝ) := by
    linarith [(abs_sub_le_iff.mp hqn_le_eps).1, min_le_right (ν / 2) ((1 - ν) / 2)]
  have hq_pos : 0 < (q : ℝ) := by linarith
  have hq_lt1 : (q : ℝ) < 1 := by linarith
  have hqq_ge : c_v ≤ (q : ℝ) * (1 - (q : ℝ)) :=
    mul_le_mul hq0 h1q0 (by positivity) (by positivity)
  have hmq_ge : c_v / 2 * (n : ℝ) ≤ ((n - 2 : ℕ) : ℝ) * (q : ℝ) * (1 - (q : ℝ)) := by
    calc c_v / 2 * (n : ℝ) = ((n : ℝ) / 2) * c_v := by ring
      _ ≤ ((n - 2 : ℕ) : ℝ) * ((q : ℝ) * (1 - (q : ℝ))) :=
          mul_le_mul hm_ge_half hqq_ge hc_v_pos.le hm_pos.le
      _ = ((n - 2 : ℕ) : ℝ) * (q : ℝ) * (1 - (q : ℝ)) := by ring
  have hmq_nn : 0 ≤ ((n - 2 : ℕ) : ℝ) * (q : ℝ) * (1 - (q : ℝ)) :=
    (mul_nonneg (by positivity : 0 ≤ c_v / 2) hn_pos.le).trans hmq_ge
  let σ_m : ℝ := √(((n - 2 : ℕ) : ℝ) * (q : ℝ) * (1 - (q : ℝ)))
  have hσ_m_pos : 0 < σ_m :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le (mul_pos (by positivity : 0 < c_v / 2) hn_pos) hmq_ge)
  have hσ_m_ge : √(c_v / 2) * √(n : ℝ) ≤ σ_m := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hmq_ge
  let z' : ℝ :=
    ((n : ℝ) * ν + z * √((n : ℝ) * ν * (1 - ν)) - ((n - 2 : ℕ) : ℝ) * (q : ℝ)) / σ_m
  have hz'_eq : ((n - 2 : ℕ) : ℝ) * (q : ℝ) + z' * σ_m =
      (n : ℝ) * ν + z * √((n : ℝ) * ν * (1 - ν)) := by
    dsimp only [z']
    rw [div_mul_cancel₀ _ hσ_m_pos.ne']
    ring
  have hBE := abs_binomial_real_sub_cdf_gaussianReal_le hm_pos_nat hq_pos hq_lt1 z'
  rw [hz'_eq] at hBE
  have hBE_le : 27 / σ_m ≤ η / 2 := by
    have hn_gt : (27 * 4 / (η * √c_v)) ^ 2 < (n : ℝ) / 2 := by
      have hn2R : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2
      linarith [hN₂, hn2R]
    have hsqrt_half_gt : 27 * 4 / (η * √c_v) < √((n : ℝ) / 2) := by
      have hsq_eq : √((27 * 4 / (η * √c_v)) ^ 2) = 27 * 4 / (η * √c_v) :=
        Real.sqrt_sq (by positivity)
      rw [← hsq_eq]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hn_gt
    have hσ_m_ge' : √c_v * √((n : ℝ) / 2) ≤ σ_m := by
      rw [← Real.sqrt_mul hc_v_pos.le]
      exact Real.sqrt_le_sqrt (by linarith [hmq_ge])
    have hprod_gt : 27 * 4 / η < σ_m := by
      have h1 : √c_v * (27 * 4 / (η * √c_v)) < √c_v * √((n : ℝ) / 2) :=
        mul_lt_mul_of_pos_left hsqrt_half_gt hσ_c_pos
      have heq : √c_v * (27 * 4 / (η * √c_v)) = 27 * 4 / η := by field_simp [hσ_c_pos.ne']
      linarith [h1, hσ_m_ge', heq]
    rw [div_le_div_iff₀ hσ_m_pos two_pos]
    have := (div_lt_iff₀ hη).mp hprod_gt
    linarith
  have hLip := abs_cdf_gaussianReal_sub_le 0 one_ne_zero z' z
  have hσ_v_eq : √((n : ℝ) * ν * (1 - ν)) = √(n : ℝ) * σ_v := by
    rw [mul_assoc, Real.sqrt_mul hn_pos.le]
  have h_num_eq : z' - z =
      (2 * ν + ((n - 2 : ℕ) : ℝ) * (ν - (q : ℝ)) +
        z * (√(n : ℝ) * σ_v - σ_m)) / σ_m := by
    dsimp only [z']
    rw [hσ_v_eq]
    have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
    field_simp [hσ_m_pos.ne']
    rw [hcast]
    ring
  have hσ_diff : |√(n : ℝ) * σ_v - σ_m| ≤
      (2 + (n : ℝ) * |(q : ℝ) - ν|) / (√(n : ℝ) * σ_v) := by
    have hpos_sum : 0 < √(n : ℝ) * σ_v + σ_m := add_pos (mul_pos hsqrt_n_pos hσ_v_pos) hσ_m_pos
    have hsq_diff : (√(n : ℝ) * σ_v) ^ 2 - σ_m ^ 2 =
        2 * (q : ℝ) * (1 - (q : ℝ)) + (n : ℝ) * (ν * (1 - ν) - (q : ℝ) * (1 - (q : ℝ))) := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt hvar_v.le, Real.sq_sqrt hmq_nn]
      have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
      rw [hcast]; ring
    have hvar_lip : |ν * (1 - ν) - (q : ℝ) * (1 - (q : ℝ))| ≤ |(q : ℝ) - ν| := by
      have hid : ν * (1 - ν) - (q : ℝ) * (1 - (q : ℝ)) =
          ((q : ℝ) - ν) * ((q : ℝ) + ν - 1) := by ring
      have hfac : |(q : ℝ) + ν - 1| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [q.2.1, q.2.2]
      rw [hid, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hfac
    have hqq_le1 : (q : ℝ) * (1 - (q : ℝ)) ≤ 1 := by
      calc (q : ℝ) * (1 - (q : ℝ)) ≤ 1 * 1 :=
            mul_le_mul q.2.2 (sub_le_self 1 q.2.1) (sub_nonneg.mpr q.2.2) zero_le_one
        _ = 1 := mul_one 1
    have habs_sq : |(√(n : ℝ) * σ_v) ^ 2 - σ_m ^ 2| ≤ 2 + (n : ℝ) * |(q : ℝ) - ν| := by
      rw [hsq_diff]
      calc |2 * (q : ℝ) * (1 - (q : ℝ)) + (n : ℝ) * (ν * (1 - ν) - (q : ℝ) * (1 - (q : ℝ)))|
          ≤ |2 * (q : ℝ) * (1 - (q : ℝ))| +
              |(n : ℝ) * (ν * (1 - ν) - (q : ℝ) * (1 - (q : ℝ)))| :=
            abs_add_le _ _
        _ ≤ 2 + (n : ℝ) * |(q : ℝ) - ν| := by
            refine add_le_add ?_ ?_
            · rw [abs_of_nonneg (by positivity), mul_assoc]
              linarith [mul_le_mul_of_nonneg_left hqq_le1 zero_le_two]
            · rw [abs_mul, abs_of_pos hn_pos]
              exact mul_le_mul_of_nonneg_left hvar_lip hn_pos.le
    have hprod_eq : |√(n : ℝ) * σ_v - σ_m| * (√(n : ℝ) * σ_v + σ_m) =
        |(√(n : ℝ) * σ_v) ^ 2 - σ_m ^ 2| := by
      rw [← abs_of_pos hpos_sum, ← abs_mul]
      congr 1; ring
    have hge_v : √(n : ℝ) * σ_v ≤ √(n : ℝ) * σ_v + σ_m := le_add_of_nonneg_right hσ_m_pos.le
    calc |√(n : ℝ) * σ_v - σ_m|
        ≤ |(√(n : ℝ) * σ_v) ^ 2 - σ_m ^ 2| / (√(n : ℝ) * σ_v + σ_m) := by
          rw [← hprod_eq, mul_div_cancel_right₀ _ hpos_sum.ne']
      _ ≤ (2 + (n : ℝ) * |(q : ℝ) - ν|) / (√(n : ℝ) * σ_v) :=
          div_le_div₀ (by positivity) habs_sq (mul_pos hsqrt_n_pos hσ_v_pos) hge_v
  have hσ_diff_le : |√(n : ℝ) * σ_v - σ_m| ≤ 3 / σ_v := by
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by linarith [h4R]
    have h1_le_sqrt : (1 : ℝ) ≤ √(n : ℝ) := by
      simpa using Real.sqrt_le_sqrt hn_ge1
    have h_mul_eq : (n : ℝ) * |(q : ℝ) - ν| = √(n : ℝ) * (√(n : ℝ) * |(q : ℝ) - ν|) := by
      rw [← mul_assoc, Real.mul_self_sqrt hn_pos.le]
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have h_div_le : (2 + (n : ℝ) * |(q : ℝ) - ν|) / (√(n : ℝ) * σ_v) ≤ 3 / σ_v := by
      rw [h_mul_eq, add_div, mul_div_mul_left _ _ hsqrt_n_pos.ne']
      have h_t1 : 2 / (√(n : ℝ) * σ_v) ≤ 2 / σ_v :=
        div_le_div_of_nonneg_left zero_le_two hσ_v_pos
          (le_mul_of_one_le_left hσ_v_pos.le h1_le_sqrt)
      have h_t2 : (√(n : ℝ) * |(q : ℝ) - ν|) / σ_v ≤ 1 / σ_v :=
        div_le_div_of_nonneg_right (hdiff.trans hδ_le1) hσ_v_pos.le
      linarith [show 2 / σ_v + 1 / σ_v = 3 / σ_v by ring]
    exact hσ_diff.trans h_div_le
  have hz'_diff_le : |z' - z| ≤ C_sqrt / √(n : ℝ) + δ / √(c_v / 2) := by
    have hcast_le : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
      have : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
      linarith
    have h_num_le : |2 * ν + ((n - 2 : ℕ) : ℝ) * (ν - (q : ℝ)) +
          z * (√(n : ℝ) * σ_v - σ_m)| ≤
        (2 + 3 * |z| / σ_v) + √(n : ℝ) * δ := by
      calc |2 * ν + ((n - 2 : ℕ) : ℝ) * (ν - (q : ℝ)) + z * (√(n : ℝ) * σ_v - σ_m)|
          ≤ |2 * ν| + |((n - 2 : ℕ) : ℝ) * (ν - (q : ℝ))| + |z * (√(n : ℝ) * σ_v - σ_m)| := by
            linarith [abs_add_le (2 * ν + ((n - 2 : ℕ) : ℝ) * (ν - (q : ℝ)))
              (z * (√(n : ℝ) * σ_v - σ_m)),
              abs_add_le (2 * ν) (((n - 2 : ℕ) : ℝ) * (ν - (q : ℝ)))]
        _ ≤ 2 + √(n : ℝ) * δ + |z| * (3 / σ_v) := by
            refine add_le_add (add_le_add ?_ ?_) ?_
            · rw [abs_of_nonneg (by positivity)]; linarith
            · rw [abs_mul, abs_of_pos hm_pos, abs_sub_comm]
              calc ((n - 2 : ℕ) : ℝ) * |(q : ℝ) - ν|
                  ≤ (n : ℝ) * |(q : ℝ) - ν| :=
                    mul_le_mul_of_nonneg_right hcast_le (abs_nonneg _)
                _ = √(n : ℝ) * (√(n : ℝ) * |(q : ℝ) - ν|) := by
                    rw [← mul_assoc, Real.mul_self_sqrt hn_pos.le]
                _ ≤ √(n : ℝ) * δ := mul_le_mul_of_nonneg_left hdiff hsqrt_n_pos.le
            · rw [abs_mul]
              exact mul_le_mul_of_nonneg_left hσ_diff_le (abs_nonneg _)
        _ = (2 + 3 * |z| / σ_v) + √(n : ℝ) * δ := by ring
    rw [h_num_eq, abs_div, abs_of_pos hσ_m_pos]
    calc |2 * ν + ((n - 2 : ℕ) : ℝ) * (ν - (q : ℝ)) + z * (√(n : ℝ) * σ_v - σ_m)| / σ_m
        ≤ ((2 + 3 * |z| / σ_v) + √(n : ℝ) * δ) / (√(c_v / 2) * √(n : ℝ)) :=
          div_le_div₀ (by positivity) h_num_le (mul_pos hsqrt_half_c hsqrt_n_pos) hσ_m_ge
      _ = C_sqrt / √(n : ℝ) + δ / √(c_v / 2) := by
          dsimp only [C_sqrt]
          field_simp [hsqrt_half_c.ne', hsqrt_n_pos.ne']
  have hLip_le : |cdf (gaussianReal 0 1) z' - cdf (gaussianReal 0 1) z| ≤ η / 2 := by
    have hK_ge : (√(2 * Real.pi * 1))⁻¹ ≤ K_lip := by dsimp [K_lip]; linarith
    have h1 : K_lip * (C_sqrt / √(n : ℝ)) ≤ η / 3 := by
      have hsq : (3 * K_lip * C_sqrt / η) ^ 2 < (n : ℝ) := by
        have hn3R : (N₃ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn3
        linarith [hN₃, hn3R]
      have hsqrt_gt : 3 * K_lip * C_sqrt / η ≤ √(n : ℝ) := by
        have hsq_eq : √((3 * K_lip * C_sqrt / η) ^ 2) = 3 * K_lip * C_sqrt / η :=
          Real.sqrt_sq (by positivity)
        rw [← hsq_eq]
        exact (Real.sqrt_lt_sqrt (sq_nonneg _) hsq).le
      rw [div_le_iff₀ hη] at hsqrt_gt
      have : K_lip * C_sqrt * 3 ≤ η * √(n : ℝ) := by linarith
      rw [← mul_div_assoc, div_le_div_iff₀ hsqrt_n_pos three_pos]
      linarith
    have h2 : K_lip * (δ / √(c_v / 2)) ≤ η / 6 := by
      have hδ_le : δ ≤ η * √(c_v / 2) / (6 * K_lip) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at hδ_le
      rw [← mul_div_assoc, div_le_div_iff₀ hsqrt_half_c (by norm_num : (0 : ℝ) < 6)]
      linarith
    calc |cdf (gaussianReal 0 1) z' - cdf (gaussianReal 0 1) z|
        ≤ (√(2 * Real.pi * (1 : ℝ)))⁻¹ * |z' - z| := by
          simpa using hLip
      _ ≤ K_lip * (C_sqrt / √(n : ℝ) + δ / √(c_v / 2)) :=
          mul_le_mul hK_ge hz'_diff_le (abs_nonneg _) hK_pos.le
      _ = K_lip * (C_sqrt / √(n : ℝ)) + K_lip * (δ / √(c_v / 2)) := by ring
      _ ≤ η / 3 + η / 6 := add_le_add h1 h2
      _ = η / 2 := by ring
  calc |(binomial (n - 2) q).real
          {k : ℕ | (k : ℝ) ≤ (n : ℝ) * ν + z * √((n : ℝ) * ν * (1 - ν))} -
        cdf (gaussianReal 0 1) z|
      ≤ |(binomial (n - 2) q).real
            {k : ℕ | (k : ℝ) ≤ (n : ℝ) * ν + z * √((n : ℝ) * ν * (1 - ν))} -
          cdf (gaussianReal 0 1) z'| +
        |cdf (gaussianReal 0 1) z' - cdf (gaussianReal 0 1) z| := abs_sub_le _ _ _
    _ ≤ 27 / σ_m + η / 2 := add_le_add hBE hLip_le
    _ ≤ η / 2 + η / 2 := by linarith [hBE_le]
    _ = η := by ring

end GaussianApproximation

end Papers.arxiv_2109_02817
