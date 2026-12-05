module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Li, David P. Woodruff,
   "The Product of Gaussian Matrices is Close to Gaussian", arXiv:2108.09887 (v1, 2021),
   https://arxiv.org/abs/2108.09887. Original paper copyright (c) 2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_09887.CoupledRecurrence
public import Papers.arxiv_2108_09887.ExactVariance
public import Papers.arxiv_2108_09887.UpperBound

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Total Variation Lower Bound and Main Theorem

Formalizes Section 4 (`lowerbound.tex`), Section 1 Theorem 1 (`main.tex`), and the asymptotic
erratum witness for `Lemma 1` in Yi Li and David P. Woodruff, *The Product of Gaussian Matrices is
Close to Gaussian* (`arXiv:2108.09887v1`), under standard Lean axioms:

- **Chebyshev distinguishing lemma (`tvDistHalf_ge_two_thirds_of_variance_le`)**:
  when $0 < \Delta = \mathbb{E}_\mu[X] - \mathbb{E}_\nu[X]$ and
  $24 \max(\mathrm{Var}_\mu(X), \mathrm{Var}_\nu(X)) \le \Delta^2$, $d_{TV}(\mu, \nu) \ge 2/3$.
- **Lower bound (`tvDistHalf_normalizedGaussianProduct_single_ge`)**:
  for $r = k + 2 \ge 2$, $1 \le p, q$, $\max(p, q) \le d_i$, and
  $\sum_{i=1}^{r-1} \frac{1}{d_i} \ge \frac{(20 \cdot 279936010)^r}{\max(p, q)^{1/2}
  \min(p, q)^{3/2}}$, $d_{TV}(A_r, A_1) \ge 2/3$ (without requiring $d_1 = d_{r-1}$ or $q \ge p$).
- **Main Theorem (`main_theorem`)**: parts `(a)` and `(b)` of Theorem 1 with explicit constants
  $C_1 = 3$ and $C_2 = 20 \cdot 279936010$.
- **Asymptotic `Lemma 1` denominator erratum (`erratum_lemma1_dr_sq_tendsto_quarter`)**:
  for $d(n) = (n, 2n, n)$, replacing $d_1^2$ by $d_r^2$ in `lowerbound.tex:20` yields a ratio
  tending to $1/4 \ne 1$.
- **Non-vacuity witness (`exists_lowerbound_nonvacuous_witness`)**: concrete $r = 3$ instance
  jointly satisfying every hypothesis of `main_theorem` parts `(a)` and `(b)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real Filter TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2108_09887

/-! ### 1. Chebyshev Total Variation Distinguishing Lemma -/

section ChebyshevTV

/-- **Chebyshev total-variation distinguishing lemma**: if a measurable real statistic `X` lies in
`L²(μ)` and `L²(ν)` with mean gap `Δ = μ[X] - ν[X] > 0` and `24 * Var[X; μ] ≤ Δ²`,
`24 * Var[X; ν] ≤ Δ²`, then `2 / 3 ≤ tvDistHalf μ ν`. -/
theorem tvDistHalf_ge_two_thirds_of_variance_le {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : α → ℝ} (hX_meas : Measurable X) (hX_μ : MemLp X 2 μ) (hX_ν : MemLp X 2 ν)
    (hΔ : 0 < (∫ x, X x ∂μ) - (∫ x, X x ∂ν))
    (hvar_μ : 24 * Var[X; μ] ≤ ((∫ x, X x ∂μ) - (∫ x, X x ∂ν)) ^ 2)
    (hvar_ν : 24 * Var[X; ν] ≤ ((∫ x, X x ∂μ) - (∫ x, X x ∂ν)) ^ 2) :
    (2 / 3 : ℝ) ≤ tvDistHalf μ ν := by
  let mμ : ℝ := μ[X]
  let mν : ℝ := ν[X]
  let Δ : ℝ := mμ - mν
  let c : ℝ := Δ / 2
  have hc_pos : 0 < c := by dsimp [c, Δ]; linarith
  let E : Set α := {x | mν + c ≤ X x}
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const hX_meas
  have hν_sub : E ⊆ {x | c ≤ |X x - mν|} := by
    intro x hx
    change mν + c ≤ X x at hx
    change c ≤ |X x - mν|
    have h1 : c ≤ X x - mν := by linarith
    exact h1.trans (le_abs_self (X x - mν))
  have hμ_sub : Eᶜ ⊆ {x | c ≤ |X x - mμ|} := fun x hx ↦ by
    change ¬(mν + c ≤ X x) at hx
    push Not at hx
    change c ≤ |X x - mμ|
    have h1 : X x < mμ - c := by dsimp [c, Δ] at *; linarith
    have h2 : c ≤ -(X x - mμ) := by linarith
    exact h2.trans (neg_le_abs (X x - mμ))
  have hcsq : c ^ 2 = Δ ^ 2 / 4 := by dsimp [c]; ring
  have hν_div : Var[X; ν] / c ^ 2 ≤ 1 / 6 := by
    rw [hcsq, div_div_eq_mul_div, div_le_iff₀ (pow_pos hΔ 2)]
    linarith [hvar_ν]
  have hμ_div : Var[X; μ] / c ^ 2 ≤ 1 / 6 := by
    rw [hcsq, div_div_eq_mul_div, div_le_iff₀ (pow_pos hΔ 2)]
    linarith [hvar_μ]
  have hν_le : ν E ≤ ENNReal.ofReal (1 / 6) :=
    (measure_mono hν_sub).trans
      ((meas_ge_le_variance_div_sq hX_ν hc_pos).trans (ENNReal.ofReal_le_ofReal hν_div))
  have hμ_compl_le : μ Eᶜ ≤ ENNReal.ofReal (1 / 6) :=
    (measure_mono hμ_sub).trans
      ((meas_ge_le_variance_div_sq hX_μ hc_pos).trans (ENNReal.ofReal_le_ofReal hμ_div))
  have hμ_ge : ENNReal.ofReal (5 / 6) ≤ μ E := by
    have h1 : (1 : ℝ≥0∞) ≤ μ E + ENNReal.ofReal (1 / 6) := by
      calc (1 : ℝ≥0∞) = μ E + μ Eᶜ := ((measure_add_measure_compl hE_meas).trans measure_univ).symm
        _ ≤ μ E + ENNReal.ofReal (1 / 6) := by gcongr
    have h2 : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 6) ≤ μ E := tsub_le_iff_right.mpr h1
    rwa [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num),
      show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num] at h2
  have hdiff : ENNReal.ofReal (2 / 3) ≤ μ E - ν E := by
    calc ENNReal.ofReal (2 / 3)
        = ENNReal.ofReal (5 / 6) - ENNReal.ofReal (1 / 6) := by
          rw [← ENNReal.ofReal_sub _ (by norm_num), show (5 / 6 : ℝ) - 1 / 6 = 2 / 3 by norm_num]
      _ ≤ μ E - ν E := tsub_le_tsub hμ_ge hν_le
  have hetv : 2 * ENNReal.ofReal (2 / 3) ≤ etvDist μ ν := by
    rw [etvDist_eq_two_mul_iSup_sub (by simp)]
    gcongr
    exact hdiff.trans (le_iSup₂ (f := fun (A : Set α) (_ : MeasurableSet A) ↦ μ A - ν A)
      E hE_meas)
  have htoReal : (2 * ENNReal.ofReal (2 / 3)).toReal ≤ (etvDist μ ν).toReal :=
    ENNReal.toReal_mono (etvDist_ne_top μ ν) hetv
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (by norm_num)] at htoReal
  rw [tvDistHalf_def, tvDist]
  linarith

end ChebyshevTV

/-! ### 2. Lower Bound Theorem and Main Theorem -/

section LowerBoundAndMain

private lemma nat_succ_le_two_pow_succ : ∀ k : ℕ, (k + 1 : ℝ) ≤ (2 : ℝ) ^ (k + 1)
  | 0 => by norm_num
  | k + 1 => by
      have ih := nat_succ_le_two_pow_succ k
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      calc ((k + 1 : ℕ) + 1 : ℝ) = (k + 1 : ℝ) + 1 := by push_cast; ring
        _ ≤ (2 : ℝ) ^ (k + 1) + (2 : ℝ) ^ (k + 1) := add_le_add ih h1
        _ = (2 : ℝ) ^ (k + 2) := by ring

private lemma min_ge_two_of_sum_inv_ge {k : ℕ} (d : Fin (k + 3) → ℕ)
    (hp1 : 1 ≤ d 0) (hq1 : 1 ≤ d (Fin.last (k + 2)))
    (hd_ge : ∀ i : Fin (k + 1), max (d 0) (d (Fin.last (k + 2))) ≤ d ⟨i.1 + 1, by omega⟩)
    (hsum_ge : (20 * 279936010 : ℝ) ^ (k + 2) /
        ((max (d 0 : ℝ) (d (Fin.last (k + 2)) : ℝ)) ^ (1 / 2 : ℝ) *
          (min (d 0 : ℝ) (d (Fin.last (k + 2)) : ℝ)) ^ (3 / 2 : ℝ)) ≤
      ∑ j : Fin (k + 1), (1 : ℝ) / d ⟨j.1 + 1, by omega⟩) :
    2 ≤ d 0 ∧ 2 ≤ d (Fin.last (k + 2)) := by
  let M : ℝ := max (d 0 : ℝ) (d (Fin.last (k + 2)) : ℝ)
  let m : ℝ := min (d 0 : ℝ) (d (Fin.last (k + 2)) : ℝ)
  have hp_pos : (0 : ℝ) < d 0 := by exact_mod_cast hp1
  have hq_pos : (0 : ℝ) < d (Fin.last (k + 2)) := by exact_mod_cast hq1
  have hM_pos : 0 < M := lt_max_of_lt_left hp_pos
  have hm_pos : 0 < m := lt_min hp_pos hq_pos
  have hm_le_M : m ≤ M := min_le_max
  have hsum_le : ∑ j : Fin (k + 1), (1 : ℝ) / d ⟨j.1 + 1, by omega⟩ ≤ (k + 1 : ℝ) / M := by
    have hterm (j : Fin (k + 1)) :
        (1 : ℝ) / d ⟨j.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_add_right j.2 1)⟩ ≤ 1 / M := by
      have hMj : M ≤ (d ⟨j.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_add_right j.2 1)⟩ : ℝ) := by
        dsimp only [M]
        rw [← Nat.cast_max]
        exact Nat.cast_le.mpr (hd_ge j)
      exact one_div_le_one_div_of_le hM_pos hMj
    have hcard : (Finset.univ : Finset (Fin (k + 1))).card = k + 1 := Fintype.card_fin (k + 1)
    calc ∑ j : Fin (k + 1), (1 : ℝ) / d ⟨j.1 + 1, by omega⟩
        ≤ ∑ _j : Fin (k + 1), (1 / M) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = ((Finset.univ : Finset (Fin (k + 1))).card : ℝ) * (1 / M) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (k + 1 : ℝ) / M := by
          rw [hcard, Nat.cast_add, Nat.cast_one, mul_one_div]
  have hden_pos : 0 < M ^ (1 / 2 : ℝ) * m ^ (3 / 2 : ℝ) := by positivity
  have hcross : (20 * 279936010 : ℝ) ^ (k + 2) * M ≤
      (k + 1 : ℝ) * (M ^ (1 / 2 : ℝ) * m ^ (3 / 2 : ℝ)) := by
    have h1 := hsum_ge.trans hsum_le
    rw [div_le_div_iff₀ hden_pos hM_pos] at h1
    linarith
  have hM_split : M ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) = M := by
    rw [← Real.rpow_add hM_pos]; norm_num
  have hm_split : m ^ (1 / 2 : ℝ) * m = m ^ (3 / 2 : ℝ) := by
    calc m ^ (1 / 2 : ℝ) * m = m ^ (1 / 2 : ℝ) * m ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = m ^ (1 / 2 + 1 : ℝ) := (Real.rpow_add hm_pos _ _).symm
      _ = m ^ (3 / 2 : ℝ) := by norm_num
  have hMhalf_pos : 0 < M ^ (1 / 2 : ℝ) := by positivity
  have hmhalf_pos : 0 < m ^ (1 / 2 : ℝ) := by positivity
  have hstep1 : (20 * 279936010 : ℝ) ^ (k + 2) * M ^ (1 / 2 : ℝ) ≤
      (k + 1 : ℝ) * (m ^ (1 / 2 : ℝ) * m) := by
    have hcross' : M ^ (1 / 2 : ℝ) * ((20 * 279936010 : ℝ) ^ (k + 2) * M ^ (1 / 2 : ℝ)) ≤
        M ^ (1 / 2 : ℝ) * ((k + 1 : ℝ) * (m ^ (1 / 2 : ℝ) * m)) := by
      calc M ^ (1 / 2 : ℝ) * ((20 * 279936010 : ℝ) ^ (k + 2) * M ^ (1 / 2 : ℝ))
          = (20 * 279936010 : ℝ) ^ (k + 2) * (M ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ)) := by ring
        _ = (20 * 279936010 : ℝ) ^ (k + 2) * M := by rw [hM_split]
        _ ≤ (k + 1 : ℝ) * (M ^ (1 / 2 : ℝ) * m ^ (3 / 2 : ℝ)) := hcross
        _ = M ^ (1 / 2 : ℝ) * ((k + 1 : ℝ) * (m ^ (1 / 2 : ℝ) * m)) := by
            rw [← hm_split]; ring
    exact le_of_mul_le_mul_left hcross' hMhalf_pos
  have hhalf_le : m ^ (1 / 2 : ℝ) ≤ M ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hm_pos.le hm_le_M (by norm_num)
  have hstep2 : (20 * 279936010 : ℝ) ^ (k + 2) * m ^ (1 / 2 : ℝ) ≤
      (k + 1 : ℝ) * m * m ^ (1 / 2 : ℝ) := by
    have h1 : (20 * 279936010 : ℝ) ^ (k + 2) * m ^ (1 / 2 : ℝ) ≤
        (20 * 279936010 : ℝ) ^ (k + 2) * M ^ (1 / 2 : ℝ) := by gcongr
    exact h1.trans (hstep1.trans_eq (by ring))
  have hC_le : (20 * 279936010 : ℝ) ^ (k + 2) ≤ (k + 1 : ℝ) * m :=
    le_of_mul_le_mul_right hstep2 hmhalf_pos
  have h2pow : (2 : ℝ) * (k + 1 : ℝ) ≤ (20 * 279936010 : ℝ) ^ (k + 2) := by
    calc (2 : ℝ) * (k + 1 : ℝ) ≤ 2 * (2 : ℝ) ^ (k + 1) := by
          gcongr; exact nat_succ_le_two_pow_succ k
      _ = (2 : ℝ) ^ (k + 2) := by ring
      _ ≤ (20 * 279936010 : ℝ) ^ (k + 2) := by gcongr; norm_num
  have hm_ge2 : (2 : ℝ) ≤ m := by
    have hmul : (k + 1 : ℝ) * 2 ≤ (k + 1 : ℝ) * m := by linarith [h2pow.trans hC_le]
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hp2 : (2 : ℝ) ≤ d 0 := hm_ge2.trans (min_le_left _ _)
  have hq2 : (2 : ℝ) ≤ d (Fin.last (k + 2)) := hm_ge2.trans (min_le_right _ _)
  exact ⟨by exact_mod_cast hp2, by exact_mod_cast hq2⟩

/-- **Lower bound theorem (`lowerbound.tex:20-35`, `main.tex:146-149`)**:
for $r = k + 2 \ge 2$ normalized Gaussian matrices with $p = d_0 \ge 1$, $q = d_{k+2} \ge 1$,
$\max(p, q) \le d_i$ for all $1 \le i \le k + 1$, and
$$\sum_{i=1}^{k+1} \frac{1}{d_i} \ge
\frac{(20 \cdot 279936010)^{k + 2}}{\max(p, q)^{1/2} \min(p, q)^{3/2}},$$
we have $d_{TV}(A_r, A_1) \ge 2/3$. Note that neither $d_1 = d_{r-1}$ nor $q \ge p$ is required. -/
theorem tvDistHalf_normalizedGaussianProduct_single_ge {k : ℕ} (d : Fin (k + 3) → ℕ)
    (hp1 : 1 ≤ d 0) (hq1 : 1 ≤ d (Fin.last (k + 2)))
    (hd_ge : ∀ i : Fin (k + 1), max (d 0) (d (Fin.last (k + 2))) ≤ d ⟨i.1 + 1, by omega⟩)
    (hsum_ge : (20 * 279936010 : ℝ) ^ (k + 2) /
        ((max (d 0 : ℝ) (d (Fin.last (k + 2)) : ℝ)) ^ (1 / 2 : ℝ) *
          (min (d 0 : ℝ) (d (Fin.last (k + 2)) : ℝ)) ^ (3 / 2 : ℝ)) ≤
      ∑ j : Fin (k + 1), (1 : ℝ) / d ⟨j.1 + 1, by omega⟩) :
    (2 / 3 : ℝ) ≤
      tvDistHalf (normalizedGaussianProductLaw d)
        (singleNormalizedGaussianLaw (d 0) (d (Fin.last (k + 2))) (d 1)) := by
  obtain ⟨hp2, hq2⟩ := min_ge_two_of_sum_inv_ge d hp1 hq1 hd_ge hsum_ge
  have hd2 : ∀ i : Fin (k + 1), 2 ≤ d ⟨i.1 + 1, by omega⟩ := fun i ↦
    (hp2.trans (le_max_left _ _)).trans (hd_ge i)
  let μ := normalizedGaussianProductLaw d
  let ν := singleNormalizedGaussianLaw (d 0) (d (Fin.last (k + 2))) (d 1)
  let p : ℝ := d 0
  let q : ℝ := d (Fin.last (k + 2))
  let M : ℝ := max p q
  let m : ℝ := min p q
  have hp_pos : 0 < p := Nat.cast_pos.mpr (by omega)
  have hq_pos : 0 < q := Nat.cast_pos.mpr (by omega)
  have hM_pos : 0 < M := lt_max_of_lt_left hp_pos
  have hm_pos : 0 < m := lt_min hp_pos hq_pos
  have hd1_ge1 : 1 ≤ d 1 := hp1.trans ((le_max_left _ _).trans (hd_ge ⟨0, by omega⟩))
  have hd1_pos : (0 : ℝ) < d 1 := by exact_mod_cast hd1_ge1
  have hmean_ge := integral_schattenFourPow_normalizedGaussianProduct_sub_single_ge d hp2 hq2 hd2
  have hp_sub : p / 2 ≤ p - 1 := by
    have hp2' : (2 : ℝ) ≤ p := by dsimp [p]; exact_mod_cast hp2
    linarith
  have hq_sub : q / 2 ≤ q - 1 := by
    have hq2' : (2 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast hq2
    linarith
  have hpq_sub : p * q / 4 ≤ (p - 1) * (q - 1) := by
    calc p * q / 4 = (p / 2) * (q / 2) := by ring
      _ ≤ (p - 1) * (q - 1) := mul_le_mul hp_sub hq_sub (by positivity) (by linarith)
  have h2z : (2 : ℝ) ^ (-(k : ℤ)) = ((2 : ℝ) ^ k)⁻¹ := by
    rw [_root_.zpow_neg, zpow_natCast]
  let Δ : ℝ := (∫ A, schattenFourPow A ∂μ) - (∫ A, schattenFourPow A ∂ν)
  have hden_pos : 0 < M ^ (1 / 2 : ℝ) * m ^ (3 / 2 : ℝ) := by positivity
  have hΔ_lb : ((20 * 279936010 : ℝ) / 2) ^ (k + 2) *
      (p ^ 2 * q ^ 2 / ((d 1 : ℝ) ^ 2 * (M ^ (1 / 2 : ℝ) * m ^ (3 / 2 : ℝ)))) ≤ Δ := by
    have h1 : (p ^ 2 * q ^ 2 / (d 1 : ℝ) ^ 2) / (2 : ℝ) ^ (k + 2) *
        ∑ j : Fin (k + 1), (1 : ℝ) / d ⟨j.1 + 1, by omega⟩ ≤ Δ := by
      have haux : (p ^ 2 * q ^ 2 / (d 1 : ℝ) ^ 2) / (2 : ℝ) ^ (k + 2) ≤
          (p * q * (p - 1) * (q - 1) / (d 1 : ℝ) ^ 2) * (2 : ℝ) ^ (-(k : ℤ)) := by
        rw [h2z]
        calc (p ^ 2 * q ^ 2 / (d 1 : ℝ) ^ 2) / (2 : ℝ) ^ (k + 2)
            = (p * q * (p * q / 4) / (d 1 : ℝ) ^ 2) * ((2 : ℝ) ^ k)⁻¹ := by ring
          _ ≤ (p * q * ((p - 1) * (q - 1)) / (d 1 : ℝ) ^ 2) * ((2 : ℝ) ^ k)⁻¹ := by gcongr
          _ = (p * q * (p - 1) * (q - 1) / (d 1 : ℝ) ^ 2) * ((2 : ℝ) ^ k)⁻¹ := by ring
      have hsum_nn : 0 ≤ ∑ j : Fin (k + 1), (1 : ℝ) / d ⟨j.1 + 1, by omega⟩ :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      exact (mul_le_mul_of_nonneg_right haux hsum_nn).trans hmean_ge
    calc ((20 * 279936010 : ℝ) / 2) ^ (k + 2) *
          (p ^ 2 * q ^ 2 / ((d 1 : ℝ) ^ 2 * (M ^ (1 / 2 : ℝ) * m ^ (3 / 2 : ℝ))))
        = (p ^ 2 * q ^ 2 / (d 1 : ℝ) ^ 2) / (2 : ℝ) ^ (k + 2) *
            ((20 * 279936010 : ℝ) ^ (k + 2) / (M ^ (1 / 2 : ℝ) * m ^ (3 / 2 : ℝ))) := by
          rw [div_pow]; ring
      _ ≤ (p ^ 2 * q ^ 2 / (d 1 : ℝ) ^ 2) / (2 : ℝ) ^ (k + 2) *
            ∑ j : Fin (k + 1), (1 : ℝ) / d ⟨j.1 + 1, by omega⟩ := by gcongr
      _ ≤ Δ := h1
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ_lb
  have hrpow_sq : (M ^ (1 / 2 : ℝ) * m ^ (3 / 2 : ℝ)) ^ 2 = M * m ^ 3 := by
    rw [mul_pow, ← Real.rpow_natCast (M ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_natCast (m ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hM_pos.le,
      ← Real.rpow_mul hm_pos.le]; norm_num
  have hpq_sq : (p ^ 2 * q ^ 2) ^ 2 = M ^ 4 * m ^ 4 := by
    have h4 := congrArg (· ^ 4) (min_mul_max p q)
    calc (p ^ 2 * q ^ 2) ^ 2 = (p * q) ^ 4 := by ring
      _ = (m * M) ^ 4 := by rw [h4]
      _ = M ^ 4 * m ^ 4 := by ring
  have hMm_eq : (p ^ 2 * q ^ 2 / ((d 1 : ℝ) ^ 2 * (M ^ (1 / 2 : ℝ) * m ^ (3 / 2 : ℝ)))) ^ 2 =
      M ^ 3 * m / (d 1 : ℝ) ^ 4 := by
    rw [div_pow, hpq_sq, mul_pow ((d 1 : ℝ) ^ 2), hrpow_sq, ← pow_mul]
    field_simp [hM_pos.ne', hm_pos.ne', hd1_pos.ne']
  have hΔ_sq : (10 * 279936010 : ℝ) ^ (2 * (k + 2)) * (M ^ 3 * m / (d 1 : ℝ) ^ 4) ≤ Δ ^ 2 := by
    have h1 : (((20 * 279936010 : ℝ) / 2) ^ (k + 2) *
        (p ^ 2 * q ^ 2 / ((d 1 : ℝ) ^ 2 * (M ^ (1 / 2 : ℝ) * m ^ (3 / 2 : ℝ))))) ^ 2 ≤ Δ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hΔ_lb 2
    rw [mul_pow, hMm_eq, show (20 * 279936010 : ℝ) / 2 = 10 * 279936010 by norm_num,
      ← pow_mul, mul_comm (k + 2) 2] at h1
    exact h1
  have hp3q_le : p ^ 3 * q + p * q ^ 3 ≤ 2 * (M ^ 3 * m) := by
    have h_aux {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 3 * b + a * b ^ 3 ≤ 2 * (b ^ 3 * a) := by
      have h1 : a ^ 3 * b ≤ b ^ 3 * a := by
        have hsq : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
        calc a ^ 3 * b = (a * b) * a ^ 2 := by ring
          _ ≤ (a * b) * b ^ 2 := mul_le_mul_of_nonneg_left hsq (mul_nonneg ha (ha.trans hab))
          _ = b ^ 3 * a := by ring
      have h2 : a * b ^ 3 = b ^ 3 * a := by ring
      linarith
    rcases le_total p q with hpq | hqp
    · have hm_eq : m = p := min_eq_left hpq
      have hM_eq : M = q := max_eq_right hpq
      rw [hm_eq, hM_eq]
      exact h_aux hp_pos.le hpq
    · have hm_eq : m = q := min_eq_right hqp
      have hM_eq : M = p := max_eq_left hqp
      rw [hm_eq, hM_eq]
      linarith [h_aux hq_pos.le hqp]
  have h48_le : 48 * (279936010 : ℝ) ^ (k + 2) ≤ (10 * 279936010 : ℝ) ^ (2 * (k + 2)) := by
    have hC_ge1 : (1 : ℝ) ≤ 279936010 := by norm_num
    have hC_pow : (279936010 : ℝ) ^ (k + 2) ≤ (279936010 : ℝ) ^ (2 * (k + 2)) :=
      pow_le_pow_right₀ hC_ge1 (by omega)
    have h10_pow : (48 : ℝ) ≤ (10 : ℝ) ^ (k + 2) := by
      calc (48 : ℝ) ≤ 10 ^ 2 := by norm_num
        _ ≤ (10 : ℝ) ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h100_pow : (10 : ℝ) ^ (k + 2) ≤ (10 : ℝ) ^ (2 * (k + 2)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [mul_pow]
    exact mul_le_mul (h10_pow.trans h100_pow) hC_pow (by positivity) (by positivity)
  have hvar_μ : 24 * Var[schattenFourPow; μ] ≤ Δ ^ 2 := by
    have h1 := variance_schattenFourPow_normalizedGaussianProduct_le d hp1 hq1 hd_ge
    have h2 : 24 * Var[schattenFourPow; μ] ≤
        48 * (279936010 : ℝ) ^ (k + 2) * (M ^ 3 * m / (d 1 : ℝ) ^ 4) := by
      calc 24 * Var[schattenFourPow; μ]
          ≤ 24 * ((279936010 : ℝ) ^ (k + 2) * (p ^ 3 * q + p * q ^ 3) / (d 1 : ℝ) ^ 4) := by
            gcongr
        _ ≤ 24 * ((279936010 : ℝ) ^ (k + 2) * (2 * (M ^ 3 * m)) / (d 1 : ℝ) ^ 4) := by gcongr
        _ = 48 * (279936010 : ℝ) ^ (k + 2) * (M ^ 3 * m / (d 1 : ℝ) ^ 4) := by ring
    exact h2.trans ((mul_le_mul_of_nonneg_right h48_le (by positivity)).trans hΔ_sq)
  have hvar_ν : 24 * Var[schattenFourPow; ν] ≤ Δ ^ 2 := by
    have h1 := variance_schattenFourPow_singleNormalizedGaussianLaw_le hp1 hq1 hd1_ge1
    have h96_le : (96 : ℝ) ≤ (279936010 : ℝ) ^ (k + 2) := by
      calc (96 : ℝ) ≤ 279936010 := by norm_num
        _ = (279936010 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (279936010 : ℝ) ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : 24 * Var[schattenFourPow; ν] ≤
        48 * (279936010 : ℝ) ^ (k + 2) * (M ^ 3 * m / (d 1 : ℝ) ^ 4) := by
      calc 24 * Var[schattenFourPow; ν]
          ≤ 24 * (96 * (p ^ 3 * q + p * q ^ 3) / (d 1 : ℝ) ^ 4) := by gcongr
        _ ≤ 24 * ((279936010 : ℝ) ^ (k + 2) * (2 * (M ^ 3 * m)) / (d 1 : ℝ) ^ 4) := by
            gcongr
        _ = 48 * (279936010 : ℝ) ^ (k + 2) * (M ^ 3 * m / (d 1 : ℝ) ^ 4) := by ring
    exact h2.trans ((mul_le_mul_of_nonneg_right h48_le (by positivity)).trans hΔ_sq)
  exact tvDistHalf_ge_two_thirds_of_variance_le μ ν continuous_schattenFourPow.measurable
    (memLp_schattenFourPow_normalizedGaussianProductLaw d)
    (memLp_schattenFourPow_singleNormalizedGaussianLaw (d 0) (d (Fin.last (k + 2))) (d 1))
    hΔ_pos hvar_μ hvar_ν

/-- **Main Theorem (`main.tex:140-149`, Theorem 1)**:
let $A_r$ be the normalized product of $r = k + 2 \ge 2$ independent Gaussian matrices of
dimensions $d_0 \times d_1, \dots, d_{r-1} \times d_r$ ($p = d_0 \ge 1$, $q = d_r \ge 1$,
$\max(p, q) \le d_i$ for all $1 \le i \le r - 1$), and $A_1 \sim \frac{1}{\sqrt{d_1}} G'_1$.
Then with explicit constants $C_1 = 3$ and $C_2 = 20 \cdot 279936010$:
- **(a)** If $d_{r-1} = d_1$, then $d_{TV}(A_r, A_1) \le 3 \sum_{i=1}^{r-1} \sqrt{\frac{pq}{d_i}}$.
- **(b)** If $\sum_{i=1}^{r-1} \frac{1}{d_i} \ge
  \frac{C_2^r}{\max(p, q)^{1/2} \min(p, q)^{3/2}}$, then $d_{TV}(A_r, A_1) \ge 2/3$. -/
theorem main_theorem {k : ℕ} (d : Fin (k + 3) → ℕ)
    (hp1 : 1 ≤ d 0) (hq1 : 1 ≤ d (Fin.last (k + 2)))
    (hd_ge : ∀ i : Fin (k + 1), max (d 0) (d (Fin.last (k + 2))) ≤ d ⟨i.1 + 1, by omega⟩) :
    (d ⟨k + 1, by omega⟩ = d 1 →
      tvDistHalf (normalizedGaussianProductLaw d)
          (singleNormalizedGaussianLaw (d 0) (d (Fin.last (k + 2))) (d 1)) ≤
        3 * ∑ i : Fin (k + 1),
          Real.sqrt ((d 0 * d (Fin.last (k + 2)) : ℝ) / d ⟨i.1 + 1, by omega⟩)) ∧
    ((20 * 279936010 : ℝ) ^ (k + 2) /
        ((max (d 0 : ℝ) (d (Fin.last (k + 2)) : ℝ)) ^ (1 / 2 : ℝ) *
          (min (d 0 : ℝ) (d (Fin.last (k + 2)) : ℝ)) ^ (3 / 2 : ℝ)) ≤
      ∑ j : Fin (k + 1), (1 : ℝ) / d ⟨j.1 + 1, by omega⟩ →
      (2 / 3 : ℝ) ≤
        tvDistHalf (normalizedGaussianProductLaw d)
          (singleNormalizedGaussianLaw (d 0) (d (Fin.last (k + 2))) (d 1))) :=
  ⟨fun hd_symm ↦ tvDistHalf_normalizedGaussianProduct_single_le d hp1 hq1 hd_ge hd_symm,
   fun hsum_ge ↦ tvDistHalf_normalizedGaussianProduct_single_ge d hp1 hq1 hd_ge hsum_ge⟩

end LowerBoundAndMain

/-! ### 3. Asymptotic `Lemma 1` Denominator Erratum and Non-Vacuity Witness -/

section AsymptoticErratumAndWitness

/-- **Asymptotic erratum witness for `lowerbound.tex:20` (`d_r^2` vs `d_1^2`)**:
for $r = 2$ and $d(n) = (n, 2n, n)$ ($p = q = d_r = n$, $d_1 = 2n$, all tending to $\infty$),
the ratio of $\mathbb{E}[h(A_2)]$ to the unmodified `lowerbound.tex:20` expression with $d_r^2$
tends to $1/4 \ne 1$. -/
theorem erratum_lemma1_dr_sq_tendsto_quarter :
    let d : ℕ → Fin 3 → ℕ := fun n ↦ ![n, 2 * n, n]
    Tendsto (fun n ↦
        (∫ A, schattenFourPow A ∂(normalizedGaussianProductLaw (d n))) /
          ((d n 0 : ℝ) * (d n 2 : ℝ) * ((d n 0 : ℝ) + (d n 2 : ℝ) + 1) / (d n 2 : ℝ) ^ 2 +
            ((d n 0 : ℝ) * (d n 2 : ℝ) * ((d n 0 : ℝ) - 1) * ((d n 2 : ℝ) - 1) /
              (d n 2 : ℝ) ^ 2) * (1 / (d n 1 : ℝ)))) atTop (𝓝 (1 / 4)) := by
  intro d
  have hformula : ∀ᶠ n : ℕ in atTop,
      (∫ A, schattenFourPow A ∂(normalizedGaussianProductLaw (d n))) /
        ((d n 0 : ℝ) * (d n 2 : ℝ) * ((d n 0 : ℝ) + (d n 2 : ℝ) + 1) / (d n 2 : ℝ) ^ 2 +
          ((d n 0 : ℝ) * (d n 2 : ℝ) * ((d n 0 : ℝ) - 1) * ((d n 2 : ℝ) - 1) /
            (d n 2 : ℝ) ^ 2) * (1 / (d n 1 : ℝ))) =
      (5 + 4 / (n : ℝ) + 3 / (n : ℝ) ^ 2) / (4 * (5 + 1 / (n : ℝ) ^ 2)) := by
    rw [Filter.eventually_atTop]
    refine ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hS3 : gaussianProductS3 2 (d n) = (2 * (n : ℝ)) * (2 * (n : ℝ) + 2) := by
      simp [gaussianProductS3_def, d]
    have hS6 : gaussianProductS6 2 (d n) = 2 * (n : ℝ) := by
      simp [gaussianProductS6_def, d]
    have hd0 : (d n 0 : ℝ) = n := by simp [d]
    have hd1 : (d n 1 : ℝ) = 2 * n := by simp [d]
    have hd2 : (d n (Fin.last 2) : ℝ) = n := by simp [d, Fin.last]
    have hd2' : (d n 2 : ℝ) = n := by simp [d]
    have hprod : (∏ i : Fin 1, (d n ⟨i.1 + 1, by omega⟩ : ℝ) ^ 2) = (2 * (n : ℝ)) ^ 2 := by
      simp [d]
    rw [integral_schattenFourPow_normalizedGaussianProduct (k := 0) (d n), hS3, hS6, hprod,
      hd0, hd1, hd2, hd2']
    field_simp [hn_pos.ne']
    ring
  refine Tendsto.congr' (EventuallyEq.symm hformula) ?_
  have hsq_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hinv1 : Tendsto (fun n : ℕ ↦ (4 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hinv2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsq_atTop
  have hinv3 : Tendsto (fun n : ℕ ↦ (3 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsq_atTop
  have hnum : Tendsto (fun n : ℕ ↦ (5 : ℝ) + 4 / (n : ℝ) + 3 / (n : ℝ) ^ 2) atTop (𝓝 5) := by
    have h := (tendsto_const_nhds (x := (5 : ℝ)).add hinv1).add hinv3
    simpa only [add_zero] using h
  have hden : Tendsto (fun n : ℕ ↦ 4 * ((5 : ℝ) + 1 / (n : ℝ) ^ 2)) atTop (𝓝 20) := by
    have h :=
      tendsto_const_nhds (x := (4 : ℝ)).mul (tendsto_const_nhds (x := (5 : ℝ)).add hinv2)
    rwa [show (4 : ℝ) * (5 + 0) = 20 by norm_num] at h
  have hquot := hnum.div hden (by norm_num)
  rwa [show (5 : ℝ) / 20 = 1 / 4 by norm_num] at hquot

/-- Intended-domain non-vacuity check for `tvDistHalf_normalizedGaussianProduct_single_ge` and
`main_theorem`: for $r = 3$ ($k = 1$), $N = (20 \cdot 279936010)^4$, and $d = (N, 2N, 2N, N)$,
every standing hypothesis of both parts `(a)` and `(b)` of `main_theorem` is simultaneously
satisfied and yields both $d_{TV}(A_3, A_1) \le 3 \sum_{i=1}^2 \sqrt{pq/d_i}$ and
$2/3 \le d_{TV}(A_3, A_1)$. -/
theorem exists_lowerbound_nonvacuous_witness :
    ∃ (k : ℕ) (d : Fin (k + 3) → ℕ),
      1 ≤ k ∧ 2 ≤ d 0 ∧ 2 ≤ d (Fin.last (k + 2)) ∧
      (∀ i : Fin (k + 1), max (d 0) (d (Fin.last (k + 2))) ≤ d ⟨i.1 + 1, by omega⟩) ∧
      d ⟨k + 1, by omega⟩ = d 1 ∧
      ((20 * 279936010 : ℝ) ^ (k + 2) /
          ((max (d 0 : ℝ) (d (Fin.last (k + 2)) : ℝ)) ^ (1 / 2 : ℝ) *
            (min (d 0 : ℝ) (d (Fin.last (k + 2)) : ℝ)) ^ (3 / 2 : ℝ)) ≤
        ∑ j : Fin (k + 1), (1 : ℝ) / d ⟨j.1 + 1, by omega⟩) ∧
      tvDistHalf (normalizedGaussianProductLaw d)
          (singleNormalizedGaussianLaw (d 0) (d (Fin.last (k + 2))) (d 1)) ≤
        3 * ∑ i : Fin (k + 1),
          Real.sqrt ((d 0 * d (Fin.last (k + 2)) : ℝ) / d ⟨i.1 + 1, by omega⟩) ∧
      (2 / 3 : ℝ) ≤
        tvDistHalf (normalizedGaussianProductLaw d)
          (singleNormalizedGaussianLaw (d 0) (d (Fin.last (k + 2))) (d 1)) := by
  set C₂ : ℕ := 20 * 279936010 with hC₂_def
  have hC₂_ge : 2 ≤ C₂ := by
    rw [hC₂_def]
    exact Nat.mul_le_mul (by norm_num : 2 ≤ 20) (by norm_num : 1 ≤ 279936010)
  have hC₂_r : (20 * 279936010 : ℝ) = C₂ := by
    rw [hC₂_def, Nat.cast_mul]; norm_num
  clear_value C₂
  set N : ℕ := C₂ ^ 4 with hN_def
  clear_value N
  have hN_ge : 2 ≤ N := by
    rw [hN_def]
    exact le_trans hC₂_ge (Nat.le_self_pow (by norm_num) C₂)
  have hN_r : (N : ℝ) = (C₂ : ℝ) ^ 4 := by rw [hN_def]; push_cast; rfl
  let d : Fin 4 → ℕ := ![N, 2 * N, 2 * N, N]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hN_ge)
  have hd0_nat : d 0 = N := rfl
  have hd1_nat : d 1 = 2 * N := rfl
  have hd2_nat : d 2 = 2 * N := rfl
  have hd3_nat : d (Fin.last 3) = N := rfl
  have hN_le_two : N ≤ 2 * N := Nat.le_mul_of_pos_left N (by norm_num)
  have hd_ge : ∀ i : Fin 2, max (d 0) (d (Fin.last 3)) ≤ d ⟨i.1 + 1, by omega⟩ := by
    intro i
    rw [hd0_nat, hd3_nat, max_self]
    fin_cases i
    · change N ≤ d 1; rw [hd1_nat]; exact hN_le_two
    · change N ≤ d 2; rw [hd2_nat]; exact hN_le_two
  have hd_symm : d ⟨1 + 1, by omega⟩ = d 1 := rfl
  have hsum_ge : (20 * 279936010 : ℝ) ^ (1 + 2) /
      ((max (d 0 : ℝ) (d (Fin.last (1 + 2)) : ℝ)) ^ (1 / 2 : ℝ) *
        (min (d 0 : ℝ) (d (Fin.last (1 + 2)) : ℝ)) ^ (3 / 2 : ℝ)) ≤
      ∑ j : Fin (1 + 1), (1 : ℝ) / d ⟨j.1 + 1, by omega⟩ := by
    have hd0 : (d 0 : ℝ) = N := by rw [hd0_nat]
    have hdl : (d (Fin.last 3) : ℝ) = N := by rw [hd3_nat]
    have hsum_eq : ∑ j : Fin 2, (1 : ℝ) / d ⟨j.1 + 1, by omega⟩ = 1 / (N : ℝ) := by
      rw [Fin.sum_univ_two]
      have h1 : (d 1 : ℝ) = 2 * (N : ℝ) := by rw [hd1_nat]; push_cast; rfl
      have h2 : (d 2 : ℝ) = 2 * (N : ℝ) := by rw [hd2_nat]; push_cast; rfl
      change (1 : ℝ) / (d 1 : ℝ) + 1 / (d 2 : ℝ) = 1 / (N : ℝ)
      rw [h1, h2]
      field_simp [hN_pos.ne']
      ring
    have hrpow : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ) = (N : ℝ) ^ 2 := by
      rw [← Real.rpow_add hN_pos, show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num, Real.rpow_two]
    rw [hd0, hdl, max_self, min_self, hrpow, hsum_eq, hC₂_r, hN_r]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (C₂ : ℝ) ^ (1 + 2) * (C₂ : ℝ) ^ 4 = (C₂ : ℝ) ^ 7 * 1 := by ring
      _ ≤ (C₂ : ℝ) ^ 7 * (C₂ : ℝ) := by gcongr; exact_mod_cast le_trans (by norm_num) hC₂_ge
      _ = (C₂ : ℝ) ^ 8 := by ring
      _ = 1 * ((C₂ : ℝ) ^ 4) ^ 2 := by ring
  have h1_le_N : 1 ≤ d 0 := by rw [hd0_nat]; exact le_trans (by norm_num) hN_ge
  have h1_le_Nl : 1 ≤ d (Fin.last 3) := by rw [hd3_nat]; exact le_trans (by norm_num) hN_ge
  obtain ⟨ha, hb⟩ := main_theorem d h1_le_N h1_le_Nl hd_ge
  exact ⟨1, d, le_rfl, by rw [hd0_nat]; exact hN_ge, by rw [hd3_nat]; exact hN_ge,
    hd_ge, hd_symm, hsum_ge, ha hd_symm, hb hsum_ge⟩

end AsymptoticErratumAndWitness

end Papers.arxiv_2108_09887

end
