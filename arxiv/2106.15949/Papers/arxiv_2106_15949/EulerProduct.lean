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

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Papers.arxiv_2106_15949.Defs

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.EulerProduct.ExpLog
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Euler Product and Logarithmic Derivative of Helson Zeta Functions

This module proves the basic half-plane properties of the Helson zeta function
$\zeta_\chi(s) = \sum_{n=1}^\infty \chi(n) n^{-s}$ and its logarithmic-derivative decomposition
from I. Bochkov and R. Romanov, *On zeroes and poles of Helson zeta functions*
(`arXiv:2106.15949`, lines 34–38 and 75–78), proved under standard Lean axioms:

- **Convergence and analyticity**: `IsHelsonCharacter.lSeriesSummable` and
  `IsHelsonCharacter.analyticOnNhd_helsonZeta` on $\Re s > 1$.
- **Euler product and nonvanishing**: `IsHelsonCharacter.helsonZeta_hasProd_euler` and
  `IsHelsonCharacter.helsonZeta_ne_zero` on $\Re s > 1$.
- **Prime-power tail convergence and analyticity**: `IsHelsonCharacter.summable_primeLogSeries` on
  $\Re s > 1$, `IsHelsonCharacter.summable_primePowerTail_inner`,
  `IsHelsonCharacter.summable_primePowerTail`, and
  `IsHelsonCharacter.analyticOnNhd_primePowerTail` on $\Re s > 1/2$.
- **Logarithmic derivative identity**:
  `IsHelsonCharacter.deriv_helsonZeta_div_eq_neg_lSeries_vonMangoldt`
  and `IsHelsonCharacter.deriv_helsonZeta_div_eq` on $\Re s > 1$.

## Main declarations

- `Papers.arxiv_2106_15949.IsHelsonCharacter.lSeriesSummable`
- `Papers.arxiv_2106_15949.IsHelsonCharacter.analyticOnNhd_helsonZeta`
- `Papers.arxiv_2106_15949.IsHelsonCharacter.helsonZeta_hasProd_euler`
- `Papers.arxiv_2106_15949.IsHelsonCharacter.helsonZeta_ne_zero`
- `Papers.arxiv_2106_15949.IsHelsonCharacter.summable_primeLogSeries`
- `Papers.arxiv_2106_15949.IsHelsonCharacter.summable_primePowerTail_inner`
- `Papers.arxiv_2106_15949.IsHelsonCharacter.summable_primePowerTail`
- `Papers.arxiv_2106_15949.IsHelsonCharacter.analyticOnNhd_primePowerTail`
- `Papers.arxiv_2106_15949.IsHelsonCharacter.deriv_helsonZeta_div_eq_neg_lSeries_vonMangoldt`
- `Papers.arxiv_2106_15949.IsHelsonCharacter.deriv_helsonZeta_div_eq`

## Source correspondence

- `main.tex` (`arXiv:2106.15949`), lines 34–38 (eq. (1)) and
  lines 75–78.

## Formalization notes

None.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2106_15949

section HalfPlaneZeta

private noncomputable def negCpowAF {s : ℂ} (hs : s ≠ 0) : ArithmeticFunction ℂ :=
  ⟨fun n ↦ (n : ℂ) ^ (-s), by simp [hs]⟩

private lemma isCompletelyMultiplicative_negCpowAF {s : ℂ} (hs : s ≠ 0) :
    (negCpowAF hs).IsCompletelyMultiplicative := by
  rw [ArithmeticFunction.isCompletelyMultiplicative_iff]
  refine ⟨by simp [negCpowAF], fun m n ↦ ?_⟩
  simp only [negCpowAF, ArithmeticFunction.coe_mk]
  simpa only [Nat.cast_mul, Complex.ofReal_natCast] using
    Complex.mul_cpow_ofReal_nonneg m.cast_nonneg n.cast_nonneg (-s)

private noncomputable def helsonSummandHom (χ : ArithmeticFunction ℂ)
    (hχ : IsHelsonCharacter χ) {s : ℂ} (hs : s ≠ 0) : ℕ →*₀ ℂ :=
  ArithmeticFunction.completelyMultiplicativeEquivMonoidWithZeroHom ℂ
    ⟨χ.pmul (negCpowAF hs),
      (isHelsonCharacter_iff.mp hχ).1.pmul (isCompletelyMultiplicative_negCpowAF hs)⟩

private lemma helsonSummandHom_apply (χ : ArithmeticFunction ℂ) (hχ : IsHelsonCharacter χ)
    {s : ℂ} (hs : s ≠ 0) (n : ℕ) :
    helsonSummandHom χ hχ hs n = χ n * (n : ℂ) ^ (-s) := by
  rw [helsonSummandHom,
    ArithmeticFunction.completelyMultiplicativeEquivMonoidWithZeroHom_apply_apply,
    ArithmeticFunction.pmul_apply]
  rfl

private lemma helsonSummandHom_eq_term (χ : ArithmeticFunction ℂ) (hχ : IsHelsonCharacter χ)
    {s : ℂ} (hs : s ≠ 0) (n : ℕ) :
    helsonSummandHom χ hχ hs n = LSeries.term (fun k ↦ χ k) s n := by
  rw [helsonSummandHom_apply, LSeries.term_def₀ (χ.map_zero)]

private lemma tsum_helsonSummandHom (χ : ArithmeticFunction ℂ) (hχ : IsHelsonCharacter χ)
    {s : ℂ} (hs : s ≠ 0) :
    ∑' n : ℕ, helsonSummandHom χ hχ hs n = helsonZeta χ s := by
  rw [helsonZeta_apply, LSeries]
  exact tsum_congr (helsonSummandHom_eq_term χ hχ hs)

private lemma abscissaOfAbsConv_le_one {χ : ArithmeticFunction ℂ} (hχ : IsHelsonCharacter χ) :
    LSeries.abscissaOfAbsConv (fun n ↦ χ n) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ ↦ hχ.norm_le_one n⟩

private lemma abscissaOfAbsConv_lt_re {χ : ArithmeticFunction ℂ} (hχ : IsHelsonCharacter χ)
    {s : ℂ} (hs : s ∈ rightHalfPlane 1) :
    LSeries.abscissaOfAbsConv (fun n ↦ χ n) < s.re := by
  rw [mem_rightHalfPlane_iff] at hs
  exact (abscissaOfAbsConv_le_one hχ).trans_lt (by exact_mod_cast hs)

/-- For any Helson character `χ`, the Dirichlet series `∑' n, χ n * n ^ (-s)` converges
absolutely at every `s` with `1 < s.re`. -/
theorem IsHelsonCharacter.lSeriesSummable {χ : ArithmeticFunction ℂ} (hχ : IsHelsonCharacter χ)
    {s : ℂ} (hs : s ∈ rightHalfPlane 1) : LSeriesSummable (fun n ↦ χ n) s := by
  rw [mem_rightHalfPlane_iff] at hs
  exact LSeriesSummable_of_bounded_of_one_lt_re (fun n _ ↦ hχ.norm_le_one n) hs

private lemma summable_norm_helsonSummandHom {χ : ArithmeticFunction ℂ}
    (hχ : IsHelsonCharacter χ) {s : ℂ} (hs : s ∈ rightHalfPlane 1) :
    Summable fun n : ℕ ↦
      ‖helsonSummandHom χ hχ
        (Complex.ne_zero_of_one_lt_re (mem_rightHalfPlane_iff.mp hs)) n‖ := by
  have hsre : 1 < s.re := mem_rightHalfPlane_iff.mp hs
  simpa only [helsonSummandHom_eq_term χ hχ (Complex.ne_zero_of_one_lt_re hsre)]
    using (hχ.lSeriesSummable hs).norm

/-- The Helson zeta function `helsonZeta χ` is analytic on the right half-plane `Re s > 1`. -/
theorem IsHelsonCharacter.analyticOnNhd_helsonZeta {χ : ArithmeticFunction ℂ}
    (hχ : IsHelsonCharacter χ) : AnalyticOnNhd ℂ (helsonZeta χ) (rightHalfPlane 1) := by
  intro s hs
  refine (LSeries_analyticOnNhd (fun n ↦ χ n) s (abscissaOfAbsConv_lt_re hχ hs)).congr
    (Eventually.of_forall fun z ↦ ?_)
  rw [helsonZeta_apply]

/-- The Euler product formula `∏' p, (1 - χ p * p ^ (-s))⁻¹ = helsonZeta χ s` holds on the
right half-plane `Re s > 1`. -/
theorem IsHelsonCharacter.helsonZeta_hasProd_euler {χ : ArithmeticFunction ℂ}
    (hχ : IsHelsonCharacter χ) {s : ℂ} (hs : s ∈ rightHalfPlane 1) :
    HasProd (fun p : Nat.Primes ↦ (1 - χ p * ((p : ℕ) : ℂ) ^ (-s))⁻¹) (helsonZeta χ s) := by
  have hs0 : s ≠ 0 := Complex.ne_zero_of_one_lt_re (mem_rightHalfPlane_iff.mp hs)
  have hprod := EulerProduct.eulerProduct_completely_multiplicative_hasProd
    (summable_norm_helsonSummandHom hχ hs)
  rw [tsum_helsonSummandHom χ hχ hs0] at hprod
  refine hprod.congr_fun fun p ↦ ?_
  rw [helsonSummandHom_apply]

/-- The Helson zeta function `helsonZeta χ` does not vanish anywhere on `Re s > 1`. -/
theorem IsHelsonCharacter.helsonZeta_ne_zero {χ : ArithmeticFunction ℂ}
    (hχ : IsHelsonCharacter χ) {s : ℂ} (hs : s ∈ rightHalfPlane 1) :
    helsonZeta χ s ≠ 0 := by
  have hs0 : s ≠ 0 := Complex.ne_zero_of_one_lt_re (mem_rightHalfPlane_iff.mp hs)
  have hexp := EulerProduct.exp_tsum_primes_log_eq_tsum (summable_norm_helsonSummandHom hχ hs)
  rw [tsum_helsonSummandHom χ hχ hs0] at hexp
  rw [← hexp]
  exact Complex.exp_ne_zero _

end HalfPlaneZeta

section PrimeLogAndTail

private lemma norm_natCast_cpow_neg_of_pos {n : ℕ} (hn : 0 < n) (s : ℂ) :
    ‖(n : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-s.re) := by
  rw [Complex.norm_natCast_cpow_of_pos hn (-s), Complex.neg_re]

private lemma summable_real_log_div_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable fun n : ℕ ↦ Real.log (n : ℝ) * (n : ℝ) ^ (-σ) := by
  obtain ⟨ε, hε0, hεσ⟩ : ∃ ε : ℝ, 0 < ε ∧ 1 < σ - ε :=
    ⟨(σ - 1) / 2, by linarith, by linarith⟩
  have hbase : Summable fun n : ℕ ↦ (n : ℝ) ^ (-(σ - ε)) / ε := by
    refine ((Real.summable_one_div_nat_rpow.mpr hεσ).mul_right ε⁻¹).congr fun n ↦ ?_
    rw [one_div, ← Real.rpow_neg n.cast_nonneg, div_eq_mul_inv]
  refine hbase.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
  · exact mul_nonneg (Real.log_natCast_nonneg n) (Real.rpow_nonneg n.cast_nonneg _)
  · rcases eq_or_ne n 0 with rfl | hn
    · simp only [Nat.cast_zero, Real.log_zero, zero_mul]
      exact div_nonneg (Real.rpow_nonneg le_rfl _) hε0.le
    · have hlog : Real.log (n : ℝ) ≤ (n : ℝ) ^ ε / ε := Real.log_natCast_le_rpow_div n hε0
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      calc
        Real.log (n : ℝ) * (n : ℝ) ^ (-σ)
            ≤ ((n : ℝ) ^ ε / ε) * (n : ℝ) ^ (-σ) :=
          mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg n.cast_nonneg _)
        _ = (n : ℝ) ^ ε * (n : ℝ) ^ (-σ) / ε := div_mul_eq_mul_div _ _ _
        _ = (n : ℝ) ^ (-(σ - ε)) / ε := by
          rw [← Real.rpow_add hn0]; congr 2; ring

private lemma summable_prime_log_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable fun p : Nat.Primes ↦ Real.log (p : ℝ) * ((p : ℕ) : ℝ) ^ (-σ) :=
  (summable_real_log_div_rpow hσ).subtype _

/-- For any Helson character `χ`, the prime logarithmic Dirichlet series
`∑' p, χ p * log p * p ^ (-s)` converges absolutely on `Re s > 1`. -/
theorem IsHelsonCharacter.summable_primeLogSeries {χ : ArithmeticFunction ℂ}
    (hχ : IsHelsonCharacter χ) {s : ℂ} (hs : s ∈ rightHalfPlane 1) :
    Summable fun p : Nat.Primes ↦
      χ p * (Real.log (p : ℝ) : ℂ) * ((p : ℕ) : ℂ) ^ (-s) := by
  have hsre : 1 < s.re := mem_rightHalfPlane_iff.mp hs
  refine .of_norm_bounded (summable_prime_log_rpow hsre) fun p ↦ ?_
  have hlog_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
  calc
    ‖χ p * (Real.log (p : ℝ) : ℂ) * ((p : ℕ) : ℂ) ^ (-s)‖
        = ‖χ p‖ * ‖(Real.log (p : ℝ) : ℂ)‖ * ‖((p : ℕ) : ℂ) ^ (-s)‖ := by
      simp only [norm_mul]
    _ ≤ 1 * Real.log (p : ℝ) * ((p : ℕ) : ℝ) ^ (-s.re) := by
      rw [Complex.norm_real, Real.norm_of_nonneg hlog_nonneg,
        norm_natCast_cpow_neg_of_pos p.prop.pos s]
      gcongr
      exact hχ.norm_le_one p
    _ = Real.log (p : ℝ) * ((p : ℕ) : ℝ) ^ (-s.re) := by rw [one_mul]

private lemma norm_primePowerTerm_le {χ : ArithmeticFunction ℂ} (hχ : IsHelsonCharacter χ)
    {s : ℂ} {σ : ℝ} (hσ : σ ≤ s.re) (p : Nat.Primes) (k : ℕ) :
    ‖χ ((p : ℕ) ^ (k + 2)) * (Real.log (p : ℝ) : ℂ) *
        (((p : ℕ) ^ (k + 2) : ℕ) : ℂ) ^ (-s)‖ ≤
      Real.log (p : ℝ) * ((p : ℕ) : ℝ) ^ (-2 * σ) *
        (((p : ℕ) : ℝ) ^ (-σ)) ^ k := by
  have hp_pos : (0 : ℝ) < (p : ℕ) := Nat.cast_pos.mpr p.prop.pos
  have hp_one_le : (1 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.one_lt.le
  have hlog_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
  have hpow_pos : 0 < (p : ℕ) ^ (k + 2) := pow_pos p.prop.pos (k + 2)
  have hcpow_norm :
      ‖(((p : ℕ) ^ (k + 2) : ℕ) : ℂ) ^ (-s)‖ = ((p : ℕ) : ℝ) ^ (-((k + 2 : ℕ) * s.re)) := by
    rw [norm_natCast_cpow_neg_of_pos hpow_pos s, Nat.cast_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul hp_pos.le]
    congr 1; ring
  have hre_le :
      ((p : ℕ) : ℝ) ^ (-((k + 2 : ℕ) * s.re)) ≤ ((p : ℕ) : ℝ) ^ (-((k + 2 : ℕ) * σ)) :=
    Real.rpow_le_rpow_of_exponent_le hp_one_le (by gcongr)
  have hrpow_split :
      ((p : ℕ) : ℝ) ^ (-((k + 2 : ℕ) * σ)) =
        ((p : ℕ) : ℝ) ^ (-2 * σ) * (((p : ℕ) : ℝ) ^ (-σ)) ^ k := by
    rw [← Real.rpow_natCast (((p : ℕ) : ℝ) ^ (-σ)) k, ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_add hp_pos]
    congr 1; push_cast; ring
  calc
    ‖χ ((p : ℕ) ^ (k + 2)) * (Real.log (p : ℝ) : ℂ) *
        (((p : ℕ) ^ (k + 2) : ℕ) : ℂ) ^ (-s)‖
        = ‖χ ((p : ℕ) ^ (k + 2))‖ * ‖(Real.log (p : ℝ) : ℂ)‖ *
            ‖(((p : ℕ) ^ (k + 2) : ℕ) : ℂ) ^ (-s)‖ := by
      simp only [norm_mul]
    _ ≤ 1 * Real.log (p : ℝ) * ((p : ℕ) : ℝ) ^ (-((k + 2 : ℕ) * s.re)) := by
      rw [Complex.norm_real, Real.norm_of_nonneg hlog_nonneg, hcpow_norm]
      gcongr
      exact hχ.norm_le_one _
    _ ≤ Real.log (p : ℝ) * ((p : ℕ) : ℝ) ^ (-((k + 2 : ℕ) * σ)) := by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left hre_le hlog_nonneg
    _ = Real.log (p : ℝ) * ((p : ℕ) : ℝ) ^ (-2 * σ) *
          (((p : ℕ) : ℝ) ^ (-σ)) ^ k := by
      rw [hrpow_split, mul_assoc]

private lemma two_rpow_neg_lt_one {σ : ℝ} (hσ : 0 < σ) : (2 : ℝ) ^ (-σ) < 1 := by
  rw [Real.rpow_neg zero_le_two, inv_lt_one₀ (Real.rpow_pos_of_pos zero_lt_two σ)]
  exact Real.one_lt_rpow one_lt_two hσ

private lemma prime_rpow_neg_le_two_rpow_neg {σ : ℝ} (hσ : 0 < σ) (p : Nat.Primes) :
    ((p : ℕ) : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) := by
  have hp_two : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.two_le
  rw [Real.rpow_neg (by positivity), Real.rpow_neg zero_le_two]
  exact inv_anti₀ (Real.rpow_pos_of_pos zero_lt_two σ)
    (Real.rpow_le_rpow zero_le_two hp_two hσ.le)

private lemma summable_prime_tail_majorant {σ : ℝ} (hσ : 1 / 2 < σ) :
    Summable fun p : Nat.Primes ↦
      Real.log (p : ℝ) * ((p : ℕ) : ℝ) ^ (-2 * σ) * (1 - (2 : ℝ) ^ (-σ))⁻¹ :=
  ((summable_prime_log_rpow (by linarith : 1 < 2 * σ)).congr
    (fun p ↦ by ring_nf)).mul_right _

private lemma summable_primePowerTail_prod_real {σ : ℝ} (hσ : 1 / 2 < σ) :
    Summable fun pk : Nat.Primes × ℕ ↦
      Real.log (pk.1 : ℝ) * ((pk.1 : ℕ) : ℝ) ^ (-2 * σ) *
        (((pk.1 : ℕ) : ℝ) ^ (-σ)) ^ pk.2 := by
  have hσ0 : 0 < σ := by linarith
  have htwo : (2 : ℝ) ^ (-σ) < 1 := two_rpow_neg_lt_one hσ0
  have hle :
      ∀ pk : Nat.Primes × ℕ,
        Real.log (pk.1 : ℝ) * ((pk.1 : ℕ) : ℝ) ^ (-2 * σ) *
            (((pk.1 : ℕ) : ℝ) ^ (-σ)) ^ pk.2 ≤
          Real.log (pk.1 : ℝ) * ((pk.1 : ℕ) : ℝ) ^ (-2 * σ) * ((2 : ℝ) ^ (-σ)) ^ pk.2 := by
    intro ⟨p, k⟩
    have h1 : 0 ≤ Real.log (p : ℝ) * ((p : ℕ) : ℝ) ^ (-2 * σ) :=
      mul_nonneg (Real.log_natCast_nonneg p) (Real.rpow_nonneg p.1.cast_nonneg _)
    have h2 : 0 ≤ ((p : ℕ) : ℝ) ^ (-σ) := Real.rpow_nonneg p.1.cast_nonneg _
    have h3 : ((p : ℕ) : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) := prime_rpow_neg_le_two_rpow_neg hσ0 p
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2 h3 k) h1
  have hmaj_sum :
      Summable fun pk : Nat.Primes × ℕ ↦
        Real.log (pk.1 : ℝ) * ((pk.1 : ℕ) : ℝ) ^ (-2 * σ) * ((2 : ℝ) ^ (-σ)) ^ pk.2 := by
    rw [summable_prod_of_nonneg]
    · refine ⟨fun p ↦ ?_, ?_⟩
      · exact ((summable_geometric_of_lt_one (Real.rpow_nonneg zero_le_two _) htwo).mul_left
          (Real.log (p : ℝ) * ((p : ℕ) : ℝ) ^ (-2 * σ)))
      · have htsum (p : Nat.Primes) :
            (∑' k : ℕ, Real.log (p : ℝ) * ((p : ℕ) : ℝ) ^ (-2 * σ) *
              ((2 : ℝ) ^ (-σ)) ^ k) =
            Real.log (p : ℝ) * ((p : ℕ) : ℝ) ^ (-2 * σ) * (1 - (2 : ℝ) ^ (-σ))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.rpow_nonneg zero_le_two _) htwo]
        simp_rw [htsum]
        exact summable_prime_tail_majorant hσ
    · intro ⟨p, k⟩
      exact mul_nonneg (mul_nonneg (Real.log_natCast_nonneg p)
        (Real.rpow_nonneg p.1.cast_nonneg _)) (pow_nonneg (Real.rpow_nonneg zero_le_two _) k)
  exact hmaj_sum.of_nonneg_of_le (fun ⟨p, k⟩ ↦
    mul_nonneg (mul_nonneg (Real.log_natCast_nonneg p) (Real.rpow_nonneg p.1.cast_nonneg _))
      (pow_nonneg (Real.rpow_nonneg p.1.cast_nonneg _) k)) hle

private lemma IsHelsonCharacter.summable_primePowerTail_prod {χ : ArithmeticFunction ℂ}
    (hχ : IsHelsonCharacter χ) {s : ℂ} (hs : s ∈ rightHalfPlane (1 / 2)) :
    Summable fun pk : Nat.Primes × ℕ ↦
      χ ((pk.1 : ℕ) ^ (pk.2 + 2)) * (Real.log (pk.1 : ℝ) : ℂ) *
        (((pk.1 : ℕ) ^ (pk.2 + 2) : ℕ) : ℂ) ^ (-s) :=
  (summable_primePowerTail_prod_real (mem_rightHalfPlane_iff.mp hs)).of_norm_bounded
    fun ⟨p, k⟩ ↦ norm_primePowerTerm_le hχ le_rfl p k

/-- For any Helson character `χ` and every prime `p`, the inner prime-power series
`∑' k, χ (p ^ (k + 2)) * log p * (p ^ (k + 2)) ^ (-s)` converges absolutely on `Re s > 1/2`. -/
theorem IsHelsonCharacter.summable_primePowerTail_inner {χ : ArithmeticFunction ℂ}
    (hχ : IsHelsonCharacter χ) {s : ℂ} (hs : s ∈ rightHalfPlane (1 / 2)) (p : Nat.Primes) :
    Summable fun k : ℕ ↦
      χ ((p : ℕ) ^ (k + 2)) * (Real.log (p : ℝ) : ℂ) *
        (((p : ℕ) ^ (k + 2) : ℕ) : ℂ) ^ (-s) :=
  (hχ.summable_primePowerTail_prod hs).prod_factor p

/-- For any Helson character `χ`, the outer prime series defining `primePowerTail χ s`
converges absolutely on `Re s > 1/2`. -/
theorem IsHelsonCharacter.summable_primePowerTail {χ : ArithmeticFunction ℂ}
    (hχ : IsHelsonCharacter χ) {s : ℂ} (hs : s ∈ rightHalfPlane (1 / 2)) :
    Summable fun p : Nat.Primes ↦ ∑' k : ℕ,
      χ ((p : ℕ) ^ (k + 2)) * (Real.log (p : ℝ) : ℂ) *
        (((p : ℕ) ^ (k + 2) : ℕ) : ℂ) ^ (-s) :=
  (hχ.summable_primePowerTail_prod hs).prod

private lemma differentiableOn_primePowerTerm (χ : ArithmeticFunction ℂ) (p : Nat.Primes)
    (k : ℕ) (U : Set ℂ) :
    DifferentiableOn ℂ
      (fun w : ℂ ↦
        χ ((p : ℕ) ^ (k + 2)) * (Real.log (p : ℝ) : ℂ) *
          (((p : ℕ) ^ (k + 2) : ℕ) : ℂ) ^ (-w)) U := by
  intro w _
  have hbase : (((p : ℕ) ^ (k + 2) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ p.prop.ne_zero)
  have hpow : DifferentiableAt ℂ (fun z : ℂ ↦ (((p : ℕ) ^ (k + 2) : ℕ) : ℂ) ^ (-z)) w :=
    (differentiableAt_id.neg).const_cpow (Or.inl hbase)
  exact (hpow.const_mul _).differentiableWithinAt

/-- The higher prime-power tail `primePowerTail χ` is analytic on `Re s > 1/2`. -/
theorem IsHelsonCharacter.analyticOnNhd_primePowerTail {χ : ArithmeticFunction ℂ}
    (hχ : IsHelsonCharacter χ) :
    AnalyticOnNhd ℂ (primePowerTail χ) (rightHalfPlane (1 / 2)) := by
  intro s₀ hs₀
  obtain ⟨σ, hσ_half, hσ_re⟩ := exists_between (mem_rightHalfPlane_iff.mp hs₀)
  let U : Set ℂ := rightHalfPlane σ
  have hU_open : IsOpen U := isOpen_rightHalfPlane σ
  have hs₀_U : s₀ ∈ U := mem_rightHalfPlane_iff.mpr hσ_re
  have hprod_eq :
      ∀ w ∈ U,
        primePowerTail χ w =
          ∑' pk : Nat.Primes × ℕ,
            χ ((pk.1 : ℕ) ^ (pk.2 + 2)) * (Real.log (pk.1 : ℝ) : ℂ) *
              (((pk.1 : ℕ) ^ (pk.2 + 2) : ℕ) : ℂ) ^ (-w) := by
    intro w hw
    have hw_half : w ∈ rightHalfPlane (1 / 2) :=
      mem_rightHalfPlane_iff.mpr (hσ_half.trans (mem_rightHalfPlane_iff.mp hw))
    rw [primePowerTail_apply]
    exact (Summable.tsum_prod' (hχ.summable_primePowerTail_prod hw_half)
      (fun p ↦ hχ.summable_primePowerTail_inner hw_half p)).symm
  have hdiff_prod :
      DifferentiableOn ℂ
        (fun w : ℂ ↦
          ∑' pk : Nat.Primes × ℕ,
            χ ((pk.1 : ℕ) ^ (pk.2 + 2)) * (Real.log (pk.1 : ℝ) : ℂ) *
              (((pk.1 : ℕ) ^ (pk.2 + 2) : ℕ) : ℂ) ^ (-w)) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (summable_primePowerTail_prod_real hσ_half)
      (fun ⟨p, k⟩ ↦ differentiableOn_primePowerTerm χ p k U) hU_open ?_
    intro ⟨p, k⟩ w hw
    exact norm_primePowerTerm_le hχ (le_of_lt (mem_rightHalfPlane_iff.mp hw)) p k
  have hdiff_tail : DifferentiableOn ℂ (primePowerTail χ) U :=
    hdiff_prod.congr hprod_eq
  exact (hdiff_tail.analyticOnNhd hU_open) s₀ hs₀_U

end PrimeLogAndTail

section LogarithmicDerivative

private lemma abscissaOfAbsConv_twist_vonMangoldt_le {χ : ArithmeticFunction ℂ}
    (hχ : IsHelsonCharacter χ) :
    LSeries.abscissaOfAbsConv (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) ≤ 1 := by
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦ ?_
  have hΛ : LSeriesSummable (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) (y : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hy)
  refine .of_norm <| hΛ.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ LSeries.norm_term_le y ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hχ.norm_le_one n)

/-- On `Re s > 1`, the logarithmic derivative of `helsonZeta χ` equals the negative L-series of
`n ↦ χ n * Λ n`. -/
theorem IsHelsonCharacter.deriv_helsonZeta_div_eq_neg_lSeries_vonMangoldt
    {χ : ArithmeticFunction ℂ} (hχ : IsHelsonCharacter χ) {s : ℂ} (hs : s ∈ rightHalfPlane 1) :
    deriv (helsonZeta χ) s / helsonZeta χ s =
      -LSeries (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  have habs_χ : LSeries.abscissaOfAbsConv (fun n ↦ χ n) < s.re := abscissaOfAbsConv_lt_re hχ hs
  have hsum_χ : LSeriesSummable (fun n ↦ χ n) s := hχ.lSeriesSummable hs
  have hsum_twist :
      LSeriesSummable (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      ((abscissaOfAbsConv_twist_vonMangoldt_le hχ).trans_lt
        (by exact_mod_cast mem_rightHalfPlane_iff.mp hs))
  let vonM : ArithmeticFunction ℂ :=
    ⟨fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ), by simp⟩
  let logA : ArithmeticFunction ℂ :=
    ⟨fun n ↦ (ArithmeticFunction.log n : ℂ), by simp⟩
  have hconv : χ.pmul vonM * χ = χ.pmul logA := by
    have hvonM_zeta : vonM * (ArithmeticFunction.zeta : ArithmeticFunction ℂ) = logA := by
      ext n
      have hreal := DFunLike.congr_fun ArithmeticFunction.vonMangoldt_mul_zeta n
      rw [ArithmeticFunction.mul_apply] at hreal ⊢
      have hc := congr_arg Complex.ofReal hreal
      push_cast at hc
      simpa only [vonM, logA, ArithmeticFunction.coe_mk, ArithmeticFunction.natCoe_apply,
        Complex.ofReal_natCast] using hc
    have hpmul_zeta : χ.pmul (ArithmeticFunction.zeta : ArithmeticFunction ℂ) = χ := by
      ext n
      rw [ArithmeticFunction.pmul_apply]
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp [hn]
    have hpmul_mul := (isHelsonCharacter_iff.mp hχ).1.pmul_mul vonM
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ)
    rw [hvonM_zeta, hpmul_zeta] at hpmul_mul
    exact hpmul_mul.symm
  have hL_mul :
      LSeries (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s * helsonZeta χ s =
        LSeries (LSeries.logMul (fun n ↦ χ n)) s := by
    have hpmul_eq :
        (fun n ↦ (χ.pmul vonM) n) = fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ) := by
      ext n
      rw [ArithmeticFunction.pmul_apply]
      rfl
    have h1 :
        LSeries (fun n ↦ (χ.pmul vonM) n) s * LSeries (fun n ↦ χ n) s =
          LSeries (fun n ↦ (χ.pmul vonM * χ) n) s :=
      (ArithmeticFunction.LSeries_mul' (hpmul_eq ▸ hsum_twist) hsum_χ).symm
    have h2 :
        LSeries (fun n ↦ (χ.pmul logA) n) s = LSeries (LSeries.logMul (fun n ↦ χ n)) s := by
      refine LSeries_congr (fun {n} _ ↦ ?_) s
      rw [ArithmeticFunction.pmul_apply]
      change χ n * (ArithmeticFunction.log n : ℂ) = Complex.log (n : ℂ) * χ n
      rw [ArithmeticFunction.log_apply, Complex.ofReal_log n.cast_nonneg,
        Complex.ofReal_natCast, mul_comm]
    calc
      LSeries (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s * helsonZeta χ s
          = LSeries (fun n ↦ (χ.pmul vonM) n) s * LSeries (fun n ↦ χ n) s := by
        rw [hpmul_eq, helsonZeta_apply]
      _ = LSeries (fun n ↦ (χ.pmul vonM * χ) n) s := h1
      _ = LSeries (fun n ↦ (χ.pmul logA) n) s := by rw [hconv]
      _ = LSeries (LSeries.logMul (fun n ↦ χ n)) s := h2
  have hderiv : deriv (helsonZeta χ) s = -LSeries (LSeries.logMul (fun n ↦ χ n)) s := by
    rw [helsonZeta_def, LSeries_deriv habs_χ]
  rw [hderiv, ← hL_mul, neg_mul_eq_neg_mul, mul_div_cancel_right₀ _ (hχ.helsonZeta_ne_zero hs)]

private lemma vonMangoldt_term_support_subset_primePow (χ : ArithmeticFunction ℂ) (s : ℂ) :
    Function.support
        (LSeries.term (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s) ⊆
      {n : ℕ | IsPrimePow n} := by
  intro n hn
  rw [Function.mem_support] at hn
  by_contra hnot
  apply hn
  have hvm : ArithmeticFunction.vonMangoldt n = 0 :=
    ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot
  simp [LSeries.term_def, hvm]

private lemma term_vonMangoldt_at_primePow (χ : ArithmeticFunction ℂ) (s : ℂ)
    (p : Nat.Primes) (k : ℕ) :
    LSeries.term (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s
        ((p : ℕ) ^ (k + 1)) =
      χ ((p : ℕ) ^ (k + 1)) * (Real.log (p : ℝ) : ℂ) *
        (((p : ℕ) ^ (k + 1) : ℕ) : ℂ) ^ (-s) := by
  have hvm :
      ArithmeticFunction.vonMangoldt ((p : ℕ) ^ (k + 1)) = Real.log (p : ℝ) := by
    rw [ArithmeticFunction.vonMangoldt_apply_pow k.add_one_ne_zero,
      ArithmeticFunction.vonMangoldt_apply_prime p.prop]
  rw [LSeries.term_def₀ (by simp), hvm]

/-- On `Re s > 1`, the logarithmic derivative of `helsonZeta χ` decomposes as
`-primeLogSeries χ s - primePowerTail χ s`. -/
theorem IsHelsonCharacter.deriv_helsonZeta_div_eq {χ : ArithmeticFunction ℂ}
    (hχ : IsHelsonCharacter χ) {s : ℂ} (hs : s ∈ rightHalfPlane 1) :
    deriv (helsonZeta χ) s / helsonZeta χ s =
      -primeLogSeries χ s - primePowerTail χ s := by
  rw [hχ.deriv_helsonZeta_div_eq_neg_lSeries_vonMangoldt hs]
  have hsum_twist :
      LSeriesSummable (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      ((abscissaOfAbsConv_twist_vonMangoldt_le hχ).trans_lt
        (by exact_mod_cast mem_rightHalfPlane_iff.mp hs))
  have hsplit := tsum_eq_tsum_primes_add_tsum_primes_of_support_subset_prime_powers
    hsum_twist (vonMangoldt_term_support_subset_primePow χ s)
  have hL :
      LSeries (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s =
        primeLogSeries χ s + primePowerTail χ s := by
    calc
      LSeries (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s
          = (∑' p : Nat.Primes,
              LSeries.term (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s p) +
            ∑' (p : Nat.Primes) (k : ℕ),
              LSeries.term (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s
                ((p : ℕ) ^ (k + 2)) := hsplit
      _ = primeLogSeries χ s + primePowerTail χ s := by
        congr 1
        · rw [primeLogSeries_apply]
          refine tsum_congr fun p ↦ ?_
          simpa using term_vonMangoldt_at_primePow χ s p 0
        · rw [primePowerTail_apply]
          refine tsum_congr fun p ↦ tsum_congr fun k ↦ ?_
          simpa using term_vonMangoldt_at_primePow χ s p (k + 1)
  rw [hL]
  ring

end LogarithmicDerivative

end Papers.arxiv_2106_15949
