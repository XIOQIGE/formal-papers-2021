module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Bochkov, R. Romanov, "On zeroes and
   poles of Helson zeta functions", arXiv:2106.15949, https://arxiv.org/abs/2106.15949, DOI:
   https://doi.org/10.1016/j.jfa.2022.109398. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaExplicitFormula
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv

/-!
# Von Koch's Theorem and Short-Interval Prime Bounds under the Riemann Hypothesis

This module proves Von Koch's classical $O(\sqrt{x} \log^2 x)$ prime-counting error bounds for the
Chebyshev functions $\psi$ and $\theta$ under `RiemannHypothesis`, and deduces the short-interval
prime log-sum lower bound used in the conditional half-plane branch ($\Re s > 1/2$) of
I. Bochkov and R. Romanov, *On zeroes and poles of Helson zeta functions* (`arXiv:2106.15949`).

The proofs combine the truncated explicit formula for `Chebyshev.psi`
(`RiemannZeta.exists_psi_truncated_explicit_formula`), the Jensen unit-strip zero-count bound
(`RiemannZeta.exists_zetaZeroCount_unit_strip_le`), and Mathlib's prime-power comparison
`Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log`, strictly under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_15949.exists_abs_psi_sub_le_of_riemannHypothesis`
- `Papers.arxiv_2106_15949.exists_abs_theta_sub_le_of_riemannHypothesis`
- `Papers.arxiv_2106_15949.exists_sum_log_primes_Ioc_sqrt_log_sq_of_riemannHypothesis`

## Source correspondence

- `main.tex` (`arXiv:2106.15949`):
  - Lines 94--99 and 123 (RH branch of Lemma 1): conditional short-interval Chebyshev prime-sum
    lower bound under `RiemannHypothesis` (`exists_abs_psi_sub_le_of_riemannHypothesis`,
    `exists_abs_theta_sub_le_of_riemannHypothesis`,
    `exists_sum_log_primes_Ioc_sqrt_log_sq_of_riemannHypothesis`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2106_15949

open RiemannZeta

section ZeroSums

/-- Under `RiemannHypothesis`, every zeta zero in `[0, 1] × [-T, T]` lies on `Re ρ = 1 / 2`. -/
private theorem re_eq_half_of_mem_zetaZerosInBox (hRH : RiemannHypothesis)
    {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ zetaZerosInBox 0 T) : ρ.re = 1 / 2 := by
  have hζ : riemannZeta ρ = 0 := (mem_zetaZerosInBox.mp hρ).1
  obtain ⟨hre0, hre1⟩ := re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
  have hne1 : ρ ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hre1; exact lt_irrefl 1 hre1
  have hnot_triv : ¬∃ n : ℕ, ρ = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    have : ((-2 * ((n : ℂ) + 1) : ℂ)).re = -2 * ((n : ℝ) + 1) := by simp
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact hRH ρ hζ hnot_triv hne1

/-- Elementary bound `1 / (m + 1) ≤ log (m + 1) - log m` for every positive natural `m`. -/
private theorem one_div_succ_le_log_succ_sub_log {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℝ) / ((m : ℝ) + 1) ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hexp : (m : ℝ) / ((m : ℝ) + 1) ≤ Real.exp (-(1 / ((m : ℝ) + 1))) := by
    have h := Real.add_one_le_exp (-(1 / ((m : ℝ) + 1)))
    have heq : -(1 / ((m : ℝ) + 1)) + 1 = (m : ℝ) / ((m : ℝ) + 1) := by field_simp; ring
    linarith
  have hlog : Real.log ((m : ℝ) / ((m : ℝ) + 1)) ≤ -(1 / ((m : ℝ) + 1)) := by
    calc Real.log ((m : ℝ) / ((m : ℝ) + 1))
        ≤ Real.log (Real.exp (-(1 / ((m : ℝ) + 1)))) :=
          Real.log_le_log (div_pos hm_pos hm1_pos) hexp
      _ = -(1 / ((m : ℝ) + 1)) := Real.log_exp _
  rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
  linarith

/-- Harmonic partial-sum upper bound `∑_{k=1}^N 1 / k ≤ 1 + log N` for `1 ≤ N`. -/
private theorem sum_inv_Icc_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    linarith [one_div_succ_le_log_succ_sub_log hm]

/-- Under `RiemannHypothesis`, the zero sum over `|Im ρ| ≤ 1` is at most `2 * zetaZeroCount 0 1`. -/
private theorem sum_zetaZeroOrder_div_norm_box_one_le (hRH : RiemannHypothesis) :
    ∑ ρ ∈ zetaZerosInBox 0 1, (zetaZeroOrder ρ : ℝ) / ‖ρ‖ ≤
      2 * (zetaZeroCount 0 1 : ℝ) := by
  have hcount :
      (∑ ρ ∈ zetaZerosInBox 0 1, (zetaZeroOrder ρ : ℝ)) = (zetaZeroCount 0 1 : ℝ) := by
    have hnat : (∑ ρ ∈ zetaZerosInBox 0 1, zetaZeroOrder ρ) = zetaZeroCount 0 1 := rfl
    rw [← hnat, Nat.cast_sum]
  calc ∑ ρ ∈ zetaZerosInBox 0 1, (zetaZeroOrder ρ : ℝ) / ‖ρ‖
      ≤ ∑ ρ ∈ zetaZerosInBox 0 1, 2 * (zetaZeroOrder ρ : ℝ) := by
        refine Finset.sum_le_sum fun ρ hρ ↦ ?_
        have hnorm : (1 / 2 : ℝ) ≤ ‖ρ‖ := by
          have habs := Complex.abs_re_le_norm ρ
          rwa [re_eq_half_of_mem_zetaZerosInBox hRH hρ,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at habs
        rw [div_le_iff₀ (by linarith)]
        nlinarith [Nat.cast_nonneg (α := ℝ) (zetaZeroOrder ρ)]
    _ = 2 * ∑ ρ ∈ zetaZerosInBox 0 1, (zetaZeroOrder ρ : ℝ) := (Finset.mul_sum ..).symm
    _ = 2 * (zetaZeroCount 0 1 : ℝ) := by rw [hcount]

/-- Monotonicity of critical-strip zero boxes in height `T`. -/
private theorem zetaZerosInBox_subset_of_le {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    zetaZerosInBox 0 T₁ ⊆ zetaZerosInBox 0 T₂ := fun _ hρ ↦ by
  obtain ⟨hζ, hlo, hhi, him⟩ := mem_zetaZerosInBox.mp hρ
  exact mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, him.trans hT⟩

/-- One unit-height step (`k < |Im ρ| ≤ k + 1`, `1 ≤ k`) for `∑ (zetaZeroOrder ρ) / ‖ρ‖`. -/
private theorem sum_zetaZeroOrder_div_norm_box_step {k : ℕ} (hk : 1 ≤ k) :
    ∑ ρ ∈ zetaZerosInBox 0 ((k + 1 : ℕ) : ℝ), (zetaZeroOrder ρ : ℝ) / ‖ρ‖ ≤
      (∑ ρ ∈ zetaZerosInBox 0 (k : ℝ), (zetaZeroOrder ρ : ℝ) / ‖ρ‖) +
        ((zetaZeroCount 0 ((k : ℝ) + 1) - zetaZeroCount 0 (k : ℝ) : ℕ) : ℝ) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hsub : zetaZerosInBox 0 (k : ℝ) ⊆ zetaZerosInBox 0 ((k + 1 : ℕ) : ℝ) :=
    zetaZerosInBox_subset_of_le (by rw [hcast]; linarith)
  rw [← Finset.sum_sdiff hsub]
  have hsdiff_le :
      ∑ ρ ∈ zetaZerosInBox 0 ((k + 1 : ℕ) : ℝ) \ zetaZerosInBox 0 (k : ℝ),
          (zetaZeroOrder ρ : ℝ) / ‖ρ‖ ≤
        (∑ ρ ∈ zetaZerosInBox 0 ((k + 1 : ℕ) : ℝ) \ zetaZerosInBox 0 (k : ℝ),
            (zetaZeroOrder ρ : ℝ)) / (k : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun ρ hρ ↦ ?_
    obtain ⟨hmem_hi, hnot_lo⟩ := Finset.mem_sdiff.mp hρ
    obtain ⟨hζ, hlo, hhi, _⟩ := mem_zetaZerosInBox.mp hmem_hi
    have him_gt : (k : ℝ) < |ρ.im| := by
      by_contra hle; push Not at hle
      exact hnot_lo (mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, hle⟩)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hk_pos
      (lt_of_lt_of_le him_gt (Complex.abs_im_le_norm ρ)).le
  have hdiff_nat :
      ∑ ρ ∈ zetaZerosInBox 0 ((k + 1 : ℕ) : ℝ) \ zetaZerosInBox 0 (k : ℝ), zetaZeroOrder ρ =
        zetaZeroCount 0 ((k : ℝ) + 1) - zetaZeroCount 0 (k : ℝ) := by
    have hadd := Finset.sum_sdiff (f := zetaZeroOrder) hsub
    have hc1 : ∑ ρ ∈ zetaZerosInBox 0 (k : ℝ), zetaZeroOrder ρ = zetaZeroCount 0 (k : ℝ) := rfl
    have hc2 :
        ∑ ρ ∈ zetaZerosInBox 0 ((k + 1 : ℕ) : ℝ), zetaZeroOrder ρ =
          zetaZeroCount 0 ((k : ℝ) + 1) := by rw [hcast]; rfl
    omega
  rw [← Nat.cast_sum, hdiff_nat] at hsdiff_le
  linarith

/-- Inductive bound on `∑_{ρ ∈ zetaZerosInBox 0 N} (zetaZeroOrder ρ) / ‖ρ‖` for `1 ≤ N`. -/
private theorem sum_zetaZeroOrder_div_norm_box_nat_le (hRH : RiemannHypothesis) {C_z : ℝ}
    (hstrip : ∀ T : ℝ, 0 ≤ T →
      ((zetaZeroCount 0 (T + 1) - zetaZeroCount 0 T : ℕ) : ℝ) ≤ C_z * Real.log (T + 2))
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ ρ ∈ zetaZerosInBox 0 (N : ℝ), (zetaZeroOrder ρ : ℝ) / ‖ρ‖ ≤
      2 * (zetaZeroCount 0 1 : ℝ) +
        C_z * ∑ k ∈ Finset.Ico 1 N, Real.log ((k : ℝ) + 2) / (k : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Nat.cast_one, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero]
    exact sum_zetaZeroOrder_div_norm_box_one_le hRH
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hband :
        ((zetaZeroCount 0 ((m : ℝ) + 1) - zetaZeroCount 0 (m : ℝ) : ℕ) : ℝ) / (m : ℝ) ≤
          C_z * (Real.log ((m : ℝ) + 2) / (m : ℝ)) := by
      have h1 := div_le_div_of_nonneg_right (hstrip (m : ℝ) (Nat.cast_nonneg m)) hm_pos.le
      linarith [show C_z * Real.log ((m : ℝ) + 2) / (m : ℝ) =
        C_z * (Real.log ((m : ℝ) + 2) / (m : ℝ)) by ring]
    rw [Finset.sum_Ico_succ_top hm, mul_add]
    linarith [sum_zetaZeroOrder_div_norm_box_step hm]

/-- Under `RiemannHypothesis`, `∑_{ρ ∈ zetaZerosInBox 0 T'} (zetaZeroOrder ρ) / ‖ρ‖` is
`O((log T') ^ 2)` for `T' ≥ 2`. -/
private theorem exists_sum_zetaZeroOrder_div_norm_le (hRH : RiemannHypothesis) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ T' : ℝ, 2 ≤ T' →
      ∑ ρ ∈ zetaZerosInBox 0 T', (zetaZeroOrder ρ : ℝ) / ‖ρ‖ ≤ C₁ * (Real.log T') ^ 2 := by
  obtain ⟨C_z, hC_z, hstrip⟩ := exists_zetaZeroCount_unit_strip_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C₁ : ℝ :=
    2 * (zetaZeroCount 0 1 : ℝ) / (Real.log 2) ^ 2 + C_z * (3 * (1 / Real.log 2 + 3)) + 1
  refine ⟨C₁, by positivity, fun T' hT' ↦ ?_⟩
  set N : ℕ := ⌈T'⌉₊
  have hT'_le_N : T' ≤ (N : ℝ) := Nat.le_ceil T'
  have hN_ge_one : 1 ≤ N := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (N : ℝ))
  have hN_lt : (N : ℝ) < T' + 1 := Nat.ceil_lt_add_one (by linarith)
  have hlogT'_ge : Real.log 2 ≤ Real.log T' := Real.log_le_log (by norm_num) hT'
  have hlogN2 : Real.log ((N : ℝ) + 2) ≤ 3 * Real.log T' := by
    have hsq : 4 ≤ T' ^ 2 := by nlinarith
    have hcube : (N : ℝ) + 2 ≤ T' ^ 3 := by nlinarith
    calc Real.log ((N : ℝ) + 2) ≤ Real.log (T' ^ 3) := Real.log_le_log (by linarith) hcube
      _ = 3 * Real.log T' := by rw [Real.log_pow]; norm_num
  have hlogN : Real.log (N : ℝ) ≤ 3 * Real.log T' :=
    le_trans (Real.log_le_log (by linarith) (by linarith)) hlogN2
  have hlogN2_nn : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hsum_Ico :
      ∑ k ∈ Finset.Ico 1 N, Real.log ((k : ℝ) + 2) / (k : ℝ) ≤
        Real.log ((N : ℝ) + 2) * (1 + Real.log (N : ℝ)) := by
    calc ∑ k ∈ Finset.Ico 1 N, Real.log ((k : ℝ) + 2) / (k : ℝ)
        ≤ ∑ k ∈ Finset.Ico 1 N, Real.log ((N : ℝ) + 2) * ((1 : ℝ) / (k : ℝ)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).2.le
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
          have hlk : Real.log ((k : ℝ) + 2) ≤ Real.log ((N : ℝ) + 2) :=
            Real.log_le_log (by linarith) (by linarith)
          calc Real.log ((k : ℝ) + 2) / (k : ℝ) = Real.log ((k : ℝ) + 2) * (1 / (k : ℝ)) := by ring
            _ ≤ Real.log ((N : ℝ) + 2) * (1 / (k : ℝ)) := by gcongr
      _ = Real.log ((N : ℝ) + 2) * ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / (k : ℝ) :=
            (Finset.mul_sum ..).symm
      _ ≤ Real.log ((N : ℝ) + 2) * (1 + Real.log (N : ℝ)) := by
            gcongr
            exact le_trans
              (Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self fun _ _ _ ↦
                by positivity)
              (sum_inv_Icc_le_one_add_log hN_ge_one)
  have hlogT'_nn : 0 ≤ Real.log T' := le_trans hlog2.le hlogT'_ge
  have hprod_le :
      Real.log ((N : ℝ) + 2) * (1 + Real.log (N : ℝ)) ≤
        3 * (1 / Real.log 2 + 3) * (Real.log T') ^ 2 := by
    have hone : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log T' := by
      rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlogT'_ge
    have hfac2 : 1 + Real.log (N : ℝ) ≤ (1 / Real.log 2 + 3) * Real.log T' := by linarith
    have hfac2_nn : 0 ≤ 1 + Real.log (N : ℝ) := by
      linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ (N : ℝ))]
    nlinarith [mul_le_mul hlogN2 hfac2 hfac2_nn (by positivity)]
  have hzero_term :
      2 * (zetaZeroCount 0 1 : ℝ) ≤
        (2 * (zetaZeroCount 0 1 : ℝ) / (Real.log 2) ^ 2) * (Real.log T') ^ 2 := by
    have hsq : (1 : ℝ) ≤ (Real.log T') ^ 2 / (Real.log 2) ^ 2 :=
      (one_le_div (by positivity)).mpr (pow_le_pow_left₀ hlog2.le hlogT'_ge 2)
    have hmul :=
      mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 * (zetaZeroCount 0 1 : ℝ))
    linarith [show 2 * (zetaZeroCount 0 1 : ℝ) * ((Real.log T') ^ 2 / (Real.log 2) ^ 2) =
      (2 * (zetaZeroCount 0 1 : ℝ) / (Real.log 2) ^ 2) * (Real.log T') ^ 2 by ring]
  calc ∑ ρ ∈ zetaZerosInBox 0 T', (zetaZeroOrder ρ : ℝ) / ‖ρ‖
      ≤ ∑ ρ ∈ zetaZerosInBox 0 (N : ℝ), (zetaZeroOrder ρ : ℝ) / ‖ρ‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (zetaZerosInBox_subset_of_le hT'_le_N)
          fun _ _ _ ↦ by positivity
    _ ≤ 2 * (zetaZeroCount 0 1 : ℝ) +
          C_z * ∑ k ∈ Finset.Ico 1 N, Real.log ((k : ℝ) + 2) / (k : ℝ) :=
        sum_zetaZeroOrder_div_norm_box_nat_le hRH hstrip hN_ge_one
    _ ≤ 2 * (zetaZeroCount 0 1 : ℝ) +
          C_z * (Real.log ((N : ℝ) + 2) * (1 + Real.log (N : ℝ))) := by gcongr
    _ ≤ (2 * (zetaZeroCount 0 1 : ℝ) / (Real.log 2) ^ 2) * (Real.log T') ^ 2 +
          C_z * (3 * (1 / Real.log 2 + 3) * (Real.log T') ^ 2) := by gcongr
    _ ≤ C₁ * (Real.log T') ^ 2 := by dsimp only [C₁]; nlinarith [sq_nonneg (Real.log T')]

/-- Doubling comparison: if `2 ≤ x`, `1 ≤ y`, and `y ≤ 2 * x`, then
`Real.sqrt y * (Real.log y) ^ 2 ≤ 8 * (Real.sqrt x * (Real.log x) ^ 2)`. -/
private theorem sqrt_mul_log_sq_le_eight_mul {x y : ℝ} (hx2 : 2 ≤ x) (hy1 : 1 ≤ y)
    (hy : y ≤ 2 * x) :
    Real.sqrt y * (Real.log y) ^ 2 ≤ 8 * (Real.sqrt x * (Real.log x) ^ 2) := by
  have hsqrt : Real.sqrt y ≤ 2 * Real.sqrt x := by
    calc Real.sqrt y ≤ Real.sqrt (2 ^ 2 * x) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * Real.sqrt x := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hlog : Real.log y ≤ 2 * Real.log x := by
    calc Real.log y ≤ Real.log (x ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
      _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num
  have hsq : (Real.log y) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by
    have := pow_le_pow_left₀ (Real.log_nonneg hy1) hlog 2; linarith
  nlinarith [mul_le_mul hsqrt hsq (sq_nonneg _) (by positivity)]

/-- Elementary growth domination: for `C₀ > 0` and `x ≥ max 2 ((64 * C₀) ^ 4)`, we have
`C₀ * Real.sqrt x * (Real.log x) ^ 2 ≤ x`. -/
private theorem mul_sqrt_mul_log_sq_le_self {C₀ x : ℝ} (hC₀ : 0 < C₀)
    (hx2 : 2 ≤ x) (hx_large : (64 * C₀) ^ 4 ≤ x) :
    C₀ * Real.sqrt x * (Real.log x) ^ 2 ≤ x := by
  have hx_pos : 0 < x := by linarith
  set s : ℝ := Real.sqrt (Real.sqrt (Real.sqrt x))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx_pos))
  have hs4 : s ^ 4 = Real.sqrt x := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = Real.sqrt x := by
            rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hs8 : s ^ 8 = x := by
    calc s ^ 8 = (s ^ 4) ^ 2 := by ring
      _ = x := by rw [hs4, Real.sq_sqrt hx_pos.le]
  have hlog_le : Real.log x ≤ 8 * s := by
    have hlog_s : Real.log s ≤ s := le_trans (Real.log_le_sub_one_of_pos hs_pos) (by linarith)
    rw [← hs8, Real.log_pow]; norm_num; linarith
  have hlog_sq : (Real.log x) ^ 2 ≤ 64 * s ^ 2 := by
    have := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le 2; linarith
  have h64_le : 64 * C₀ ≤ s ^ 2 := by
    have hpow : (64 * C₀) ^ 4 ≤ (s ^ 2) ^ 4 := by
      have : (s ^ 2) ^ 4 = x := by rw [← hs8]; ring
      linarith
    by_contra hlt; push Not at hlt
    linarith [pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 4 ≠ 0)]
  calc C₀ * Real.sqrt x * (Real.log x) ^ 2
      = C₀ * s ^ 4 * (Real.log x) ^ 2 := by rw [hs4]
    _ ≤ C₀ * s ^ 4 * (64 * s ^ 2) := by gcongr
    _ = (64 * C₀) * s ^ 6 := by ring
    _ ≤ s ^ 2 * s ^ 6 := by gcongr
    _ = x := by rw [← hs8]; ring

end ZeroSums

section MainBounds

/-- **Von Koch's theorem for `Chebyshev.psi` under the Riemann Hypothesis**: assuming
`RiemannHypothesis`, there exist `A > 0` and `X₀ ≥ 2` such that
`|Chebyshev.psi x - x| ≤ A * Real.sqrt x * (Real.log x) ^ 2` for all `x ≥ X₀`. -/
theorem exists_abs_psi_sub_le_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x → |Chebyshev.psi x - x| ≤ A * Real.sqrt x * (Real.log x) ^ 2 := by
  obtain ⟨C, hC, hexp⟩ := exists_psi_truncated_explicit_formula
  obtain ⟨C₁, hC₁, hzeros⟩ := exists_sum_zetaZeroOrder_div_norm_le hRH
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set A₀ : ℝ := C * (1 + 1 / Real.log 2) + C₁
  set A : ℝ := 8 * A₀ + 1 / (Real.log 2) ^ 2
  refine ⟨A, by positivity, 16, by norm_num, fun x hx16 ↦ ?_⟩
  set m : ℕ := ⌊x⌋₊
  set x₀ : ℝ := (m : ℝ) + 1 / 2
  have hm16 : 16 ≤ m := Nat.le_floor (by norm_num; linarith)
  have hm_real16 : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm16
  have hm_le_x : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt_m1 : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  have hx₀_pos : 0 < x₀ := by dsimp only [x₀]; linarith
  have hfloor_x₀ : ⌊x₀⌋₊ = m := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> (dsimp only [x₀]; linarith)
  have hpsi_eq : Chebyshev.psi x = Chebyshev.psi x₀ := by
    rw [Chebyshev.psi_eq_psi_coe_floor x, Chebyshev.psi_eq_psi_coe_floor x₀, hfloor_x₀]
  set T : ℝ := Real.sqrt x₀
  have hT2 : 2 ≤ T := by
    have h4 : (4 : ℝ) ≤ Real.sqrt x₀ :=
      (Real.sqrt_sq (by norm_num)).symm.trans_le (Real.sqrt_le_sqrt (by dsimp only [x₀]; linarith))
    dsimp only [T]; linarith
  have hT_add_le_m : T + 1 ≤ (m : ℝ) := by
    have hrt : Real.sqrt x₀ ≤ (m : ℝ) - 1 :=
      (Real.sqrt_le_sqrt (by dsimp only [x₀]; nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
    dsimp only [T]; linarith
  obtain ⟨T', hT'lo, hT'hi, hT'⟩ := hexp T hT2
  have hform := hT' m (by omega) hT_add_le_m
  dsimp only at hform
  set Z : ℂ := ∑ ρ ∈ zetaZerosInBox 0 T', (zetaZeroOrder ρ : ℂ) * (x₀ : ℂ) ^ ρ / ρ
  have hZ_norm : ‖Z‖ ≤ C₁ * Real.sqrt x₀ * (Real.log x₀) ^ 2 := by
    have h1 :
        ‖Z‖ ≤ Real.sqrt x₀ * ∑ ρ ∈ zetaZerosInBox 0 T', (zetaZeroOrder ρ : ℝ) / ‖ρ‖ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun ρ hρ ↦ ?_)
      rw [norm_div, norm_mul, Complex.norm_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hx₀_pos,
        re_eq_half_of_mem_zetaZerosInBox hRH hρ, Real.sqrt_eq_rpow]
      ring
    have hlogT'_sq : (Real.log T') ^ 2 ≤ (Real.log x₀) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith))
        (Real.log_le_log (by linarith) (by dsimp only [x₀]; linarith)) 2
    have hZ1 : ‖Z‖ ≤ Real.sqrt x₀ * (C₁ * (Real.log T') ^ 2) :=
      h1.trans (mul_le_mul_of_nonneg_left (hzeros T' (le_trans hT2 hT'lo)) (Real.sqrt_nonneg _))
    calc ‖Z‖ ≤ Real.sqrt x₀ * (C₁ * (Real.log x₀) ^ 2) :=
            hZ1.trans (by gcongr)
      _ = C₁ * Real.sqrt x₀ * (Real.log x₀) ^ 2 := by ring
  have hlogx₀_ge : Real.log 2 ≤ Real.log x₀ :=
    Real.log_le_log (by norm_num) (by dsimp only [x₀]; linarith)
  have hsqrt_x₀_ge1 : 1 ≤ Real.sqrt x₀ :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by dsimp only [x₀]; linarith))
  have hdiv_T : x₀ * (Real.log x₀) ^ 2 / T = Real.sqrt x₀ * (Real.log x₀) ^ 2 := by
    dsimp only [T]; rw [mul_div_right_comm, Real.div_sqrt]
  have hlogx₀_le : Real.log x₀ ≤ (1 / Real.log 2) * Real.sqrt x₀ * (Real.log x₀) ^ 2 := by
    have hr : (1 : ℝ) ≤ Real.log x₀ / Real.log 2 := (one_le_div hlog2).mpr hlogx₀_ge
    have hlogx₀_nn : 0 ≤ Real.log x₀ := le_trans hlog2.le hlogx₀_ge
    calc Real.log x₀ = Real.log x₀ * 1 * 1 := by ring
      _ ≤ Real.log x₀ * Real.sqrt x₀ * (Real.log x₀ / Real.log 2) := by gcongr
      _ = (1 / Real.log 2) * Real.sqrt x₀ * (Real.log x₀) ^ 2 := by ring
  have hpsi_x₀_err : |Chebyshev.psi x₀ - x₀| ≤ A₀ * Real.sqrt x₀ * (Real.log x₀) ^ 2 := by
    have habs_eq : |Chebyshev.psi x₀ - x₀| = ‖(Chebyshev.psi x₀ : ℂ) - (x₀ : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have htri : ‖(Chebyshev.psi x₀ : ℂ) - (x₀ : ℂ)‖ ≤
        ‖(Chebyshev.psi x₀ : ℂ) - (x₀ : ℂ) + Z‖ + ‖Z‖ := by
      simpa [add_sub_cancel_right] using norm_sub_le ((Chebyshev.psi x₀ : ℂ) - (x₀ : ℂ) + Z) Z
    have hform' : ‖(Chebyshev.psi x₀ : ℂ) - (x₀ : ℂ) + Z‖ ≤
        C * (Real.sqrt x₀ * (Real.log x₀) ^ 2 + Real.log x₀) := by rwa [← hdiv_T]
    rw [habs_eq]; dsimp only [A₀]; nlinarith
  have hscale : Real.sqrt x₀ * (Real.log x₀) ^ 2 ≤ 8 * (Real.sqrt x * (Real.log x) ^ 2) :=
    sqrt_mul_log_sq_le_eight_mul (by linarith) (by dsimp only [x₀]; linarith)
      (by dsimp only [x₀]; linarith)
  have hdiff_x : |x₀ - x| ≤ 1 := by rw [abs_le]; dsimp only [x₀]; constructor <;> linarith
  have hone_le : (1 : ℝ) ≤ (1 / (Real.log 2) ^ 2) * Real.sqrt x * (Real.log x) ^ 2 := by
    have hsq_x : (1 : ℝ) ≤ (Real.log x) ^ 2 / (Real.log 2) ^ 2 :=
      (one_le_div (by positivity)).mpr
        (pow_le_pow_left₀ hlog2.le (Real.log_le_log (by norm_num) (by linarith)) 2)
    have hrt : 1 ≤ Real.sqrt x := Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith))
    have hmul := mul_le_mul hrt hsq_x zero_le_one (by positivity)
    linarith [show Real.sqrt x * ((Real.log x) ^ 2 / (Real.log 2) ^ 2) =
      (1 / (Real.log 2) ^ 2) * Real.sqrt x * (Real.log x) ^ 2 by ring]
  have htri_x : |Chebyshev.psi x - x| ≤ |Chebyshev.psi x₀ - x₀| + |x₀ - x| := by
    rw [hpsi_eq]; simpa [sub_add_sub_cancel] using abs_add_le (Chebyshev.psi x₀ - x₀) (x₀ - x)
  have hA₀_nn : 0 ≤ A₀ := by positivity
  dsimp only [A]; nlinarith

/-- **Von Koch's theorem for `Chebyshev.theta` under the Riemann Hypothesis**: assuming
`RiemannHypothesis`, there exist `A > 0` and `X₀ ≥ 2` such that
`|Chebyshev.theta x - x| ≤ A * Real.sqrt x * (Real.log x) ^ 2` for all `x ≥ X₀`. -/
theorem exists_abs_theta_sub_le_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x → |Chebyshev.theta x - x| ≤ A * Real.sqrt x * (Real.log x) ^ 2 := by
  obtain ⟨A₁, hA₁, X₁, hX₁, hpsi⟩ := exists_abs_psi_sub_le_of_riemannHypothesis hRH
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set A : ℝ := A₁ + 2 / Real.log 2
  refine ⟨A, by positivity, X₁, hX₁, fun x hx ↦ ?_⟩
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (le_trans hX₁ hx)
  have hratio : (1 : ℝ) ≤ Real.log x / Real.log 2 := (one_le_div hlog2).mpr hlogx_ge
  have hprime_pow :
      2 * Real.sqrt x * Real.log x ≤ (2 / Real.log 2) * Real.sqrt x * (Real.log x) ^ 2 := by
    have hlogx_nn : 0 ≤ Real.log x := le_trans hlog2.le hlogx_ge
    have hmul := mul_le_mul_of_nonneg_left hratio
      (by positivity : 0 ≤ 2 * Real.sqrt x * Real.log x)
    linarith [show 2 * Real.sqrt x * Real.log x * (Real.log x / Real.log 2) =
      (2 / Real.log 2) * Real.sqrt x * (Real.log x) ^ 2 by ring]
  have htri : |Chebyshev.theta x - x| ≤
      |Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x| := by
    simpa [sub_sub_sub_cancel_left] using
      abs_sub (Chebyshev.psi x - x) (Chebyshev.psi x - Chebyshev.theta x)
  dsimp only [A]
  linarith [hpsi x hx, Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith : 1 ≤ x)]

/-- **Short-interval prime log-sum lower bound under the Riemann Hypothesis**: assuming
`RiemannHypothesis`, there exist `C₀ > 0`, `c > 0`, and `X₀ ≥ 2` such that for all `x ≥ X₀`,
`∑_{x < p ≤ x + C₀ √x (log x)^2} log p ≥ c · (C₀ √x (log x)^2)`. -/
theorem exists_sum_log_primes_Ioc_sqrt_log_sq_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        c * (C₀ * Real.sqrt x * (Real.log x) ^ 2) ≤
          ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + C₀ * Real.sqrt x * (Real.log x) ^ 2⌋₊).filter Nat.Prime,
            Real.log (p : ℝ) := by
  obtain ⟨A, hA, X₁, hX₁, htheta⟩ := exists_abs_theta_sub_le_of_riemannHypothesis hRH
  set C₀ : ℝ := 18 * A
  have hC₀ : 0 < C₀ := by positivity
  set X₀ : ℝ := max X₁ (max 2 ((64 * C₀) ^ 4))
  refine ⟨C₀, hC₀, 1 / 2, by norm_num, X₀, le_trans hX₁ (le_max_left _ _), fun x hx ↦ ?_⟩
  have hx1 : X₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : 2 ≤ x := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hx)
  have hx_large : (64 * C₀) ^ 4 ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx)
  set Δ : ℝ := C₀ * Real.sqrt x * (Real.log x) ^ 2
  have hΔ_nn : 0 ≤ Δ := by positivity
  have hΔ_le_x : Δ ≤ x := mul_sqrt_mul_log_sq_le_self hC₀ hx2 hx_large
  rw [Nat.sum_log_primes_Ioc_floor_eq_theta_sub x hΔ_nn]
  have h1 := abs_le.mp (htheta x hx1)
  have h2 := abs_le.mp (htheta (x + Δ) (by linarith))
  have hscale :
      Real.sqrt (x + Δ) * (Real.log (x + Δ)) ^ 2 ≤ 8 * (Real.sqrt x * (Real.log x) ^ 2) :=
    sqrt_mul_log_sq_le_eight_mul hx2 (by linarith) (by linarith)
  dsimp only [Δ, C₀] at *
  nlinarith [h1.2, h2.1, hscale]

end MainBounds

end Papers.arxiv_2106_15949
