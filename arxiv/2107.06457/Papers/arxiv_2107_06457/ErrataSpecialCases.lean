module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parth Chavan, Sarth Chavan, Christophe
   Vignat, Tanay Wakhare, "Dirichlet Series Under Standard Convolutions: Variations on
   Ramanujan's Identity for Odd Zeta Values", arXiv:2107.06457,
   https://arxiv.org/abs/2107.06457, DOI: https://doi.org/10.1007/s11139-022-00624-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2107_06457.BesselZeta

import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.PNat.Equiv
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ZetaValues
import Papers.arxiv_2107_06457.Defs
import Papers.arxiv_2107_06457.HurwitzHerglotz
import Papers.arxiv_2107_06457.Multisection
import Papers.arxiv_2107_06457.RamanujanIdentities

/-!
# Formal Counterexamples (Sections 3.1.3–3.5) for `arXiv:2107.06457`

Formalizes genuine-carrier disproofs (without relying on Lean's totalized pole or divergent-sum
values) for the shifted-divisor, Bessel-zeta, multisection, Dixit–Maji, and higher Herglotz
discrepancies in `main.tex` (`Cor 3.6`, `Cor 3.9`, `Cor 3.10`,
`Thm 3.12`, `Rem 3.13`, and `Prop 3.14`), pairing each with its repaired counterpart proved in
the companion modules. All results hold under standard Lean axioms.
-/

open Complex Filter Topology
open scoped ArithmeticFunction.sigma BigOperators Real

public section

namespace Papers.arxiv_2107_06457

private lemma summable_pnat_inv_pow_sc {p : ℕ} (hp : 1 < p) :
    Summable (fun n : ℕ+ ↦ (1 : ℝ) / (n : ℝ) ^ p) :=
  ((Real.summable_nat_pow_inv.mpr hp).comp_injective PNat.coe_injective).congr fun _ ↦
    (one_div _).symm

private lemma pnat_zeta_real_eq_sc {p : ℕ} (hp : 1 < p) :
    (riemannZeta p).re = ∑' n : ℕ+, (1 : ℝ) / (n : ℝ) ^ p := by
  have hz : riemannZeta p = ∑' n : ℕ+, (1 : ℂ) / (n : ℂ) ^ p := by
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ p),
      zeta_eq_tsum_one_div_nat_add_one_cpow (by exact_mod_cast hp : 1 < ((p : ℂ)).re)]
    exact tsum_congr fun _ ↦ by simp [cpow_natCast, Nat.cast_add_one]
  have hsum := summable_pnat_inv_pow_sc hp
  have hsumC : Summable (fun n : ℕ+ ↦ (1 : ℂ) / (n : ℂ) ^ p) :=
    (Complex.ofRealCLM.summable hsum).congr fun _ ↦ by simp [Complex.ofRealCLM_apply]
  rw [hz, Complex.re_tsum hsumC]
  exact tsum_congr fun n ↦ by
    have : ((1 : ℂ) / (n : ℂ) ^ p) = (((1 : ℝ) / (n : ℝ) ^ p : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]

private lemma pnat_zeta_real_gt_one_sc {p : ℕ} (hp : 1 < p) : 1 < (riemannZeta p).re := by
  rw [pnat_zeta_real_eq_sc hp]
  have hle : (1 : ℝ) / ((1 : ℕ+) : ℝ) ^ p + (1 : ℝ) / ((2 : ℕ+) : ℝ) ^ p ≤
      ∑' n : ℕ+, (1 : ℝ) / (n : ℝ) ^ p := by
    have hs := (summable_pnat_inv_pow_sc hp).sum_le_tsum ({(1 : ℕ+), (2 : ℕ+)} : Finset ℕ+)
      (fun _ _ ↦ by positivity)
    rwa [Finset.sum_pair (by decide)] at hs
  rw [show ((1 : ℕ+) : ℝ) = 1 by norm_num, one_pow, div_one,
    show ((2 : ℕ+) : ℝ) = 2 by norm_num] at hle
  linarith [show (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ p by positivity]

private lemma riemannZeta_no_limit_at_one_sc :
    ∀ z : ℂ, ¬ Tendsto riemannZeta (𝓝[≠] 1) (𝓝 z) := by
  intro z hz
  have h0 : Tendsto (fun s : ℂ ↦ (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 ((1 - 1) * z)) :=
    (((continuous_id.sub continuous_const).tendsto' 1 (1 - 1) rfl).mono_left
      nhdsWithin_le_nhds).mul hz
  rw [sub_self, zero_mul] at h0
  exact zero_ne_one (tendsto_nhds_unique h0 riemannZeta_residue_one)

private lemma bernoulli_ten_pos : (0 : ℝ) < (bernoulli 10 : ℝ) := by
  have hz10 := riemannZeta_two_mul_nat (k := 5) (by decide)
  have hre10 := congrArg Complex.re hz10
  have hpos10 : 0 < (riemannZeta 10).re :=
    (pnat_zeta_real_gt_one_sc (p := 10) (by decide)).trans' zero_lt_one
  have hLHS10 : (riemannZeta (2 * (5 : ℕ))).re = (riemannZeta 10).re := by norm_num
  have hRHS10 :
      ((-1 : ℂ) ^ (5 + 1) * (2 : ℂ) ^ (2 * 5 - 1) * (Real.pi : ℂ) ^ (2 * 5) *
          (bernoulli (2 * 5) : ℂ) / ((2 * 5).factorial : ℂ)).re =
        (512 : ℝ) * Real.pi ^ 10 * (bernoulli 10 : ℝ) / ((10 : ℕ).factorial : ℝ) := by
    have hcast :
        (-1 : ℂ) ^ (5 + 1) * (2 : ℂ) ^ (2 * 5 - 1) * (Real.pi : ℂ) ^ (2 * 5) *
            (bernoulli (2 * 5) : ℂ) / ((2 * 5).factorial : ℂ) =
          (((512 : ℝ) * Real.pi ^ 10 * (bernoulli 10 : ℝ) /
            ((10 : ℕ).factorial : ℝ) : ℝ) : ℂ) := by
      rw [show 5 + 1 = 6 by rfl, show 2 * 5 - 1 = 9 by rfl, show 2 * 5 = 10 by rfl]
      push_cast; norm_num
    rw [hcast, Complex.ofReal_re]
  rw [hLHS10, hRHS10] at hre10
  rw [hre10] at hpos10
  have hfac : (0 : ℝ) < (512 : ℝ) * Real.pi ^ 10 / ((10 : ℕ).factorial : ℝ) := by positivity
  exact (mul_pos_iff_of_pos_right hfac).mp (by
    rwa [show (512 : ℝ) * Real.pi ^ 10 * (bernoulli 10 : ℝ) / ((10 : ℕ).factorial : ℝ) =
      (bernoulli 10 : ℝ) *
        ((512 : ℝ) * Real.pi ^ 10 / ((10 : ℕ).factorial : ℝ)) by ring] at hpos10)

/-! ### 1. Corollary 3.6 (`cor:shifted zeta`, `main.tex:730–740`) -/

private lemma sigma_ge_pow (c : ℕ) (n : ℕ+) : (n : ℝ) ^ c ≤ (ArithmeticFunction.sigma c n : ℝ) := by
  exact_mod_cast (by
    rw [ArithmeticFunction.sigma_apply]
    exact Finset.single_le_sum (f := fun d : ℕ ↦ d ^ c) (fun _ _ ↦ Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, n.ne_zero⟩) : (n : ℕ) ^ c ≤ ArithmeticFunction.sigma c n)

/-- Counterexample to Corollary 3.6 (`main.tex:730–740`) for positive integers `c = d = 2`,
negative `α = β = -1`, and `N = 1` (completely free of `ζ(1)` poles, since `ζ(2) * ζ(0) = -π^2/12`):
the right-hand double divisor sum diverges because for every `m : ℕ+`, its `n = m` term already
exceeds `1 / 2` (since `τ_2(m) ≥ m^2`), so the outer sum cannot converge. (Repaired for `c, d ≤ 0`
in `shifted_zeta_divisor_convolution`.) -/
theorem shifted_zeta_positive_cd_erratum :
    let c : ℕ := 2
    let d : ℕ := 2
    let α : ℝ := -1
    let β : ℝ := -1
    let N : ℕ := 1
    0 < c ∧ 0 < d ∧ α < 0 ∧ β < 0 ∧
      ¬ Summable (fun m : ℕ+ ↦ ∑' n : ℕ+,
        ((ArithmeticFunction.sigma c n : ℝ) * (ArithmeticFunction.sigma d m : ℝ) /
          (n : ℝ) ^ (2 * N)) * (β ^ 2 / (α ^ 2 * (m : ℝ) ^ 2 + β ^ 2 * (n : ℝ) ^ 2))) := by
  intro c d α β N
  refine ⟨by decide, by decide, by norm_num, by norm_num, fun hsum ↦ ?_⟩
  have hge : ∀ m : ℕ+, (1 / 2 : ℝ) ≤ ∑' n : ℕ+,
      ((ArithmeticFunction.sigma 2 n : ℝ) * (ArithmeticFunction.sigma 2 m : ℝ) / (n : ℝ) ^ 2) *
        (1 / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := fun m ↦ by
    by_cases hsn : Summable (fun n : ℕ+ ↦
        ((ArithmeticFunction.sigma 2 n : ℝ) * (ArithmeticFunction.sigma 2 m : ℝ) / (n : ℝ) ^ 2) *
          (1 / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)))
    · have hle : ((ArithmeticFunction.sigma 2 m : ℝ) * (ArithmeticFunction.sigma 2 m : ℝ) /
            (m : ℝ) ^ 2) * (1 / ((m : ℝ) ^ 2 + (m : ℝ) ^ 2)) ≤
          ∑' n : ℕ+, ((ArithmeticFunction.sigma 2 n : ℝ) * (ArithmeticFunction.sigma 2 m : ℝ) /
            (n : ℝ) ^ 2) * (1 / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) :=
        hsn.le_tsum m fun _ _ ↦ by positivity
      have hm_sig := sigma_ge_pow 2 m
      have hm_pos : (0 : ℝ) < m := by positivity
      have hterm_ge : (1 / 2 : ℝ) ≤
          ((ArithmeticFunction.sigma 2 m : ℝ) * (ArithmeticFunction.sigma 2 m : ℝ) /
            (m : ℝ) ^ 2) * (1 / ((m : ℝ) ^ 2 + (m : ℝ) ^ 2)) := by
        calc (1 / 2 : ℝ) = ((m : ℝ) ^ 2 * (m : ℝ) ^ 2 / (m : ℝ) ^ 2) *
              (1 / ((m : ℝ) ^ 2 + (m : ℝ) ^ 2)) := by field_simp [hm_pos.ne']; ring
          _ ≤ ((ArithmeticFunction.sigma 2 m : ℝ) * (ArithmeticFunction.sigma 2 m : ℝ) /
                (m : ℝ) ^ 2) * (1 / ((m : ℝ) ^ 2 + (m : ℝ) ^ 2)) := by gcongr
      exact hterm_ge.trans hle
    · exfalso; apply hsn
      have hbd : ∀ n : ℕ+, (ArithmeticFunction.sigma 2 n : ℝ) / (n : ℝ) ^ 2 ≤
          ∑' q : ℕ, (1 : ℝ) / (q : ℝ) ^ 2 := fun n ↦ by
        rw [ArithmeticFunction.sigma_apply, Nat.cast_sum, Finset.sum_div]
        have hinv : ∑ d ∈ (n : ℕ).divisors, (d : ℝ) ^ 2 / (n : ℝ) ^ 2 =
            ∑ q ∈ (n : ℕ).divisors, (1 : ℝ) / (q : ℝ) ^ 2 := by
          refine Finset.sum_bij (fun d _ ↦ (n : ℕ) / d)
            (fun d hd ↦ Nat.mem_divisors.mpr
              ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), n.ne_zero⟩)
            (fun d₁ hd₁ d₂ hd₂ h ↦ by
              have hq1 := Nat.dvd_of_mem_divisors hd₁
              have hq2 := Nat.dvd_of_mem_divisors hd₂
              have hd1p : 0 < d₁ := Nat.pos_of_mem_divisors hd₁
              have hd2p : 0 < d₂ := Nat.pos_of_mem_divisors hd₂
              have hm1 := congrArg (· * d₁) h
              have := congrArg (· * d₂) hm1
              have e1 : (n : ℕ) / d₁ * d₁ = n := Nat.div_mul_cancel hq1
              have e2 : (n : ℕ) / d₂ * d₂ = n := Nat.div_mul_cancel hq2
              nlinarith [show 0 < (n : ℕ) from n.pos])
            (fun q hq ↦ ⟨(n : ℕ) / q,
              Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hq), n.ne_zero⟩,
              Nat.div_div_self (Nat.dvd_of_mem_divisors hq) n.ne_zero⟩)
            (fun d hd ↦ by
              have hdn := Nat.dvd_of_mem_divisors hd
              have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
              have hn_pos : (0 : ℝ) < n := by positivity
              rw [Nat.cast_div hdn hd_pos.ne']
              field_simp [hn_pos.ne', hd_pos.ne'])
        push_cast; rw [hinv]
        have hsum_nat : Summable (fun q : ℕ ↦ (1 : ℝ) / (q : ℝ) ^ 2) :=
          (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).congr fun _ ↦ (one_div _).symm
        exact hsum_nat.sum_le_tsum (n : ℕ).divisors fun _ _ ↦ by positivity
      let C : ℝ := (∑' q : ℕ, (1 : ℝ) / (q : ℝ) ^ 2) * (ArithmeticFunction.sigma 2 m : ℝ)
      have hp2 : Summable (fun n : ℕ+ ↦ C * ((1 : ℝ) / (n : ℝ) ^ 2)) :=
        (summable_pnat_inv_pow_sc (by decide : 1 < 2)).mul_left C
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hp2
      have hden_ge : (n : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by
        linarith [sq_nonneg (m : ℝ)]
      calc ((ArithmeticFunction.sigma 2 n : ℝ) * (ArithmeticFunction.sigma 2 m : ℝ) /
              (n : ℝ) ^ 2) * (1 / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2))
          = ((ArithmeticFunction.sigma 2 n : ℝ) / (n : ℝ) ^ 2 *
              (ArithmeticFunction.sigma 2 m : ℝ)) * (1 / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by ring
        _ ≤ ((∑' q : ℕ, (1 : ℝ) / (q : ℝ) ^ 2) * (ArithmeticFunction.sigma 2 m : ℝ)) *
              (1 / ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
            gcongr; exact hbd n
        _ ≤ C * ((1 : ℝ) / (n : ℝ) ^ 2) := by
            dsimp [C]; gcongr
  have ht_lim : Tendsto (fun k : ℕ ↦ ∑' n : ℕ+,
      ((ArithmeticFunction.sigma 2 n : ℝ) *
          (ArithmeticFunction.sigma 2 (Equiv.pnatEquivNat.symm k) : ℝ) / (n : ℝ) ^ 2) *
        (1 / (((Equiv.pnatEquivNat.symm k : ℕ+) : ℝ) ^ 2 + (n : ℝ) ^ 2))) atTop (𝓝 0) :=
    ((Equiv.pnatEquivNat.symm.summable_iff.mpr hsum).congr fun k ↦ by
      simp [α, β, N, c, d]).tendsto_atTop_zero
  obtain ⟨K, hK⟩ :=
    eventually_atTop.mp (ht_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  linarith [hK K le_rfl, hge (Equiv.pnatEquivNat.symm K)]

/-! ### 2. Bessel zeta `ν = 3/2` Corollary 3.9 (`main.tex:818–833`) -/

/-- Counterexample to the `ν = 3 / 2` corollary (`main.tex:818–833`, carrying opposite LHS sign
`(-1)^(k-1)`, missing `/ 2`, and `z_n^{2N+1}` instead of `z_n^{2N}` in the second series) at
`N = 1, α = 1, β = 1`. (Repaired in `bessel_zeta_three_halves`.) -/
theorem bessel_three_halves_erratum :
    let α : ℝ := 1
    let β : ℝ := 1
    let N : ℕ := 1
    0 < α ∧ 0 < β ∧ 1 ≤ N ∧
      ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ ((k : ℤ) - 1) * (α : ℂ) ^ (N - k + 1) * (β : ℂ) ^ k *
          besselZeta (3 / 2) k * besselZeta (3 / 2) (N + 1 - k) ≠
        -(3 / 2 : ℂ) * besselZeta (3 / 2) (N + 1) *
            ((α : ℂ) ^ (N + 1) + (-(β : ℂ)) ^ (N + 1)) +
          (α : ℂ) ^ N * (β : ℂ) * ∑' n : ℕ+,
            (1 / (Real.besselJOrderZero (3 / 2) (n : ℕ) : ℂ) ^ (2 * N)) *
              (1 / ((Real.sqrt (β / α) * Real.besselJOrderZero (3 / 2) (n : ℕ) *
                Real.coth (Real.sqrt (β / α) * Real.besselJOrderZero (3 / 2) (n : ℕ)) - 1 :
                  ℝ) : ℂ)) +
          (-1 : ℂ) ^ (N + 1) * (β : ℂ) ^ N * (α : ℂ) * ∑' n : ℕ+,
            (1 / (Real.besselJOrderZero (3 / 2) (n : ℕ) : ℂ) ^ (2 * N + 1)) *
              (1 / ((Real.sqrt (α / β) * Real.besselJOrderZero (3 / 2) (n : ℕ) *
                Real.coth (Real.sqrt (α / β) * Real.besselJOrderZero (3 / 2) (n : ℕ)) - 1 :
                  ℝ) : ℂ)) := by
  intro α β N
  refine ⟨zero_lt_one, zero_lt_one, le_rfl, fun h ↦ ?_⟩
  have htrue := bessel_zeta_three_halves (α := 1) (β := 1) zero_lt_one zero_lt_one (N := 1) le_rfl
  simp only [α, β, N, Finset.Icc_self, Finset.sum_singleton, sub_self, one_mul, mul_one,
    zpow_zero, pow_one, Nat.cast_one, ofReal_one, div_one, Real.sqrt_one] at h htrue
  norm_num at h htrue
  set S2 : ℂ := ∑' n : ℕ+, (1 / (Real.besselJOrderZero (3 / 2) (n : ℕ) : ℂ) ^ 2) *
    (1 / ((Real.besselJOrderZero (3 / 2) (n : ℕ) *
      Real.coth (Real.besselJOrderZero (3 / 2) (n : ℕ)) - 1 : ℝ) : ℂ))
  set S3 : ℂ := ∑' n : ℕ+, (1 / (Real.besselJOrderZero (3 / 2) (n : ℕ) : ℂ) ^ 3) *
    (1 / ((Real.besselJOrderZero (3 / 2) (n : ℕ) *
      Real.coth (Real.besselJOrderZero (3 / 2) (n : ℕ)) - 1 : ℝ) : ℂ))
  have htrue' : -(besselZeta (3 / 2) 1 * besselZeta (3 / 2) 1) =
      3 * besselZeta (3 / 2) 2 - S2 := by
    have htr : -(besselZeta (3 / 2) 1 * besselZeta (3 / 2) 1) =
        (3 / 2 : ℂ) * 2 * besselZeta (3 / 2) 2 - (1 / 2 : ℂ) * S2 - (1 / 2 : ℂ) * S2 := by
      simpa [S2] using htrue
    linear_combination htr
  have h' : besselZeta (3 / 2) 1 * besselZeta (3 / 2) 1 =
      -(3 * besselZeta (3 / 2) 2) + S2 + S3 := by
    have hr : besselZeta (3 / 2) 1 * besselZeta (3 / 2) 1 =
        -(3 / 2 : ℂ) * besselZeta (3 / 2) 2 * 2 + S2 + S3 := by
      simpa [S2, S3] using h
    linear_combination hr
  have hS3_zero : S3 = 0 := by linear_combination -(h' + htrue')
  have hz_pos : ∀ n : ℕ+, 0 < Real.besselJOrderZero (3 / 2) (n : ℕ) :=
    fun n ↦ Real.besselJOrderZero_pos (by norm_num) n.pos
  have hden_pos : ∀ n : ℕ+, 0 < Real.besselJOrderZero (3 / 2) (n : ℕ) *
      Real.coth (Real.besselJOrderZero (3 / 2) (n : ℕ)) - 1 := fun n ↦ by
    have hp := (hz_pos n).ne'
    have hgt := Real.one_lt_mulCoth_of_ne_zero hp
    rw [Real.mulCoth_of_ne_zero hp] at hgt; linarith
  let f2 : ℕ+ → ℝ := fun n ↦ (1 / Real.besselJOrderZero (3 / 2) (n : ℕ) ^ 2) *
    (1 / (Real.besselJOrderZero (3 / 2) (n : ℕ) *
      Real.coth (Real.besselJOrderZero (3 / 2) (n : ℕ)) - 1))
  let f3 : ℕ+ → ℝ := fun n ↦ (1 / Real.besselJOrderZero (3 / 2) (n : ℕ) ^ 3) *
    (1 / (Real.besselJOrderZero (3 / 2) (n : ℕ) *
      Real.coth (Real.besselJOrderZero (3 / 2) (n : ℕ)) - 1))
  have hf3_pos : ∀ m : ℕ+, 0 < f3 m := fun m ↦
    mul_pos (one_div_pos.mpr (pow_pos (hz_pos m) 3)) (one_div_pos.mpr (hden_pos m))
  have hsum_f2 : Summable f2 := by
    have hs := summable_besselI_ratio_div_besselJOrderZero (ν := 3 / 2) (by norm_num)
      zero_lt_one (N := 1) le_rfl
    have hsr : Summable (fun q : ℕ+ ↦
        (1 / Real.besselJOrderZero (3 / 2) (q : ℕ) ^ 3) *
          (Real.besselI (3 / 2 - 1) (1 * Real.besselJOrderZero (3 / 2) (q : ℕ)) /
            Real.besselI (3 / 2) (1 * Real.besselJOrderZero (3 / 2) (q : ℕ)))) := by
      refine (Complex.reCLM.summable hs).congr fun q ↦ ?_
      have hcast :
          (1 / (Real.besselJOrderZero (3 / 2) (q : ℕ) : ℂ) ^ (2 * 1 + 1)) *
            ((Real.besselI (3 / 2 - 1) (1 * Real.besselJOrderZero (3 / 2) (q : ℕ)) /
              Real.besselI (3 / 2) (1 * Real.besselJOrderZero (3 / 2) (q : ℕ)) : ℝ) : ℂ) =
            (((1 / Real.besselJOrderZero (3 / 2) (q : ℕ) ^ 3) *
              (Real.besselI (3 / 2 - 1) (1 * Real.besselJOrderZero (3 / 2) (q : ℕ)) /
                Real.besselI (3 / 2) (1 * Real.besselJOrderZero (3 / 2) (q : ℕ))) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [Complex.reCLM_apply, hcast, Complex.ofReal_re]
    refine hsr.congr fun q ↦ ?_
    have hq := hz_pos q
    have hden := (hden_pos q).ne'
    rw [one_mul, show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, besselI_one_half_div_three_halves hq]
    dsimp [f2]; rw [pow_succ]; field_simp [hq.ne', hden]
  have hsum_f3 : Summable f3 := by
    have hj1 : 0 < Real.besselJOrderZero (3 / 2) 1 := hz_pos 1
    refine Summable.of_nonneg_of_le (fun m ↦ (hf3_pos m).le) (fun n ↦ ?_)
      (hsum_f2.mul_left (Real.besselJOrderZero (3 / 2) 1)⁻¹)
    have hmono : Real.besselJOrderZero (3 / 2) 1 ≤ Real.besselJOrderZero (3 / 2) (n : ℕ) :=
      (Real.strictMono_besselJOrderZero (by norm_num)).monotone n.pos
    have hinv : (Real.besselJOrderZero (3 / 2) (n : ℕ))⁻¹ ≤
        (Real.besselJOrderZero (3 / 2) 1)⁻¹ := inv_anti₀ hj1 hmono
    have hn := hz_pos n; have hd := hden_pos n
    dsimp [f3, f2]
    calc (1 / Real.besselJOrderZero (3 / 2) (n : ℕ) ^ 3) *
            (1 / (Real.besselJOrderZero (3 / 2) (n : ℕ) *
              Real.coth (Real.besselJOrderZero (3 / 2) (n : ℕ)) - 1))
        = (Real.besselJOrderZero (3 / 2) (n : ℕ))⁻¹ *
            ((1 / Real.besselJOrderZero (3 / 2) (n : ℕ) ^ 2) *
              (1 / (Real.besselJOrderZero (3 / 2) (n : ℕ) *
                Real.coth (Real.besselJOrderZero (3 / 2) (n : ℕ)) - 1))) := by
          rw [pow_succ']; ring
      _ ≤ (Real.besselJOrderZero (3 / 2) 1)⁻¹ * _ := by gcongr
  have hS3_re : S3.re = ∑' n : ℕ+, f3 n := by
    have hsc : Summable (fun n : ℕ+ ↦ (f3 n : ℂ)) := Complex.ofRealCLM.summable hsum_f3
    have hEq : S3 = ∑' n : ℕ+, (f3 n : ℂ) := by
      dsimp [S3, f3]; refine tsum_congr fun n ↦ ?_; push_cast; rfl
    rw [hEq, Complex.re_tsum hsc]; simp
  have hpos : 0 < S3.re := by
    rw [hS3_re]
    exact hsum_f3.tsum_pos (fun m ↦ (hf3_pos m).le) 1 (hf3_pos 1)
  rw [hS3_zero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-! ### 3. Bessel zeta `ν = -1/2` Corollary 3.10 (`main.tex:835–857`) -/

/-- Counterexample to the `ν = -1 / 2` corollary (`main.tex:835–857`, which omits cancelling the
constant term, leaves a spurious `2^{2N}(α^{N+1}(-β)^{N+1})` term, and doubles the `/ 2` factor)
at `N = 1, α = 1, β = 1`. (Repaired in `bessel_zeta_neg_one_half`.) -/
theorem bessel_neg_one_half_erratum :
    let α : ℝ := 1
    let β : ℝ := 1
    let N : ℕ := 1
    0 < α ∧ 0 < β ∧ 1 ≤ N ∧
      ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k * (α : ℂ) ^ (N - k + 1) * (β : ℂ) ^ k *
          ((2 : ℂ) ^ (2 * k) - 1) * riemannZeta (2 * k) *
          ((2 : ℂ) ^ (2 * N + 2 - 2 * k) - 1) * riemannZeta (2 * N + 2 - 2 * k) ≠
        -(1 / 2 : ℂ) * ((α : ℂ) ^ (N + 1) + (-(β : ℂ)) ^ (N + 1)) *
            ((2 : ℂ) ^ (2 * N + 2) - 1) * riemannZeta (2 * N + 2) -
          ((α : ℂ) ^ (N + 1) / 2) * (Real.pi : ℂ) * (Real.sqrt (β / α) : ℂ) *
            ∑' q : ℕ+, ((2 : ℂ) ^ (2 * N) / (2 * (q : ℂ) - 1) ^ (2 * N + 1)) *
              (Real.tanh (Real.pi / 2 * Real.sqrt (β / α) * (2 * (q : ℝ) - 1)) : ℂ) +
          (2 : ℂ) ^ (2 * N) * ((α : ℂ) ^ (N + 1) * (-(β : ℂ)) ^ (N + 1)) *
            (((2 : ℂ) ^ (2 * N + 2) - 1) / (Real.pi : ℂ) ^ (2 * N + 2)) *
            riemannZeta (2 * N + 2) -
          ((-(β : ℂ)) ^ (N + 1) / 2) * (Real.pi : ℂ) * (Real.sqrt (α / β) : ℂ) *
            ∑' q : ℕ+, ((2 : ℂ) ^ (2 * N) / (2 * (q : ℂ) - 1) ^ (2 * N + 1)) *
              (Real.tanh (Real.pi / 2 * Real.sqrt (α / β) * (2 * (q : ℝ) - 1)) : ℂ) := by
  intro α β N
  refine ⟨zero_lt_one, zero_lt_one, le_rfl, fun h ↦ ?_⟩
  have htrue := bessel_zeta_neg_one_half (α := 1) (β := 1) zero_lt_one zero_lt_one (N := 1) le_rfl
  set T : ℂ := ∑' q : ℕ+,
    ((Real.tanh ((Real.pi / 2) * Real.sqrt (1 / 1) * (2 * (q : ℝ) - 1)) : ℝ) : ℂ) /
      (2 * (q : ℂ) - 1) ^ (2 * 1 + 1)
  have hT_eq : (∑' q : ℕ+, ((2 : ℂ) ^ (2 * 1) / (2 * (q : ℂ) - 1) ^ (2 * 1 + 1)) *
      (Real.tanh (Real.pi / 2 * Real.sqrt (1 / 1) * (2 * (q : ℝ) - 1)) : ℂ)) =
      (2 : ℂ) ^ 2 * T := by
    rw [← tsum_mul_left]; refine tsum_congr fun q ↦ by ring
  simp only [α, β, N] at h htrue
  norm_num [Real.sqrt_one] at h htrue
  have hLHS : (-1 : ℂ) * (2 ^ 2 - 1) * riemannZeta 2 * ((2 ^ 2 - 1) * riemannZeta 2) =
      -((Real.pi : ℂ) ^ 4 / 4) := by
    rw [riemannZeta_two]; ring
  have hT_val : (8 : ℂ) * (Real.pi : ℂ) * T = (Real.pi : ℂ) ^ 4 / 4 := by
    have htr : -((Real.pi : ℂ) ^ 4 / 4) = -((Real.pi : ℂ) * 4 * T) - (Real.pi : ℂ) * 4 * T := by
      have h' : (-1 : ℂ) * 3 * riemannZeta 2 * 3 * riemannZeta 2 =
          -((Real.pi : ℂ) * 4 * T) - (Real.pi : ℂ) * 4 * T := by
        simpa [T, Real.sqrt_one] using htrue
      linear_combination h' - hLHS
    linear_combination htr
  have hts_eq : (∑' q : ℕ+, ((4 : ℂ) / (2 * (q : ℂ) - 1) ^ 3) *
      Complex.tanh ((Real.pi : ℂ) / 2 * (2 * (q : ℂ) - 1))) = 4 * T := by
    dsimp [T]
    rw [← tsum_mul_left]
    refine tsum_congr fun q ↦ ?_
    rw [div_self (one_ne_zero : (1 : ℝ) ≠ 0), Real.sqrt_one, mul_one, Complex.ofReal_tanh]
    push_cast; ring
  rw [hts_eq] at h
  have h4 : (2 : ℂ) ^ 2 * (1 * (-1) ^ 2) * ((2 ^ 4 - 1) / (Real.pi : ℂ) ^ 4) *
      riemannZeta 4 = (2 / 3 : ℂ) := by
    rw [riemannZeta_four]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]; ring
  have h15 : riemannZeta 4 = (Real.pi : ℂ) ^ 4 / 90 := riemannZeta_four
  have hre := congrArg Complex.re (show (Real.pi : ℂ) ^ 4 / 24 = (2 / 3 : ℂ) by
    linear_combination -hLHS + h + h4 - 15 * h15 - (1 / 2 : ℂ) * hT_val)
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_div, ← Complex.ofReal_ofNat,
    Complex.ofReal_re] at hre
  have hpi2 : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hgt : 81 < Real.pi ^ 4 := by nlinarith [sq_nonneg Real.pi]
  linarith

/-! ### 4. Multisection Theorem 3.12 (`Dixit_thm`, `main.tex:920–936`) -/

/-- Counterexample to Theorem 3.12 (`main.tex:920–936`, missing `(-1) ^ ((m + 1) / 2)`) at
`m = 5, N = 1, α = 1, β = 1`: `(-1)^((5+1)/2) = -1` reverses the sign of the nonzero multisection
`coth` series. (Repaired in `dixit_multisection_convolution`.) -/
theorem multisection_thm_erratum :
    let m : ℕ := 5
    let α : ℝ := 1
    let β : ℝ := 1
    let N : ℕ := 1
    Odd m ∧ 0 < α ∧ 0 < β ∧ 1 ≤ N ∧
      ∑ k ∈ Finset.Icc 1 N, (α : ℂ) ^ k * (-(β : ℂ)) ^ (N + 1 - k) *
          riemannZeta (2 * (k : ℂ)) * riemannZeta (2 * (m : ℂ) * ((N : ℂ) - k) + m + 1) ≠
        (α : ℂ) ^ (N + 1) * ((Real.pi : ℂ) / (2 * (m : ℂ))) * (Real.sqrt (β / α) : ℂ) *
            ∑' n : ℕ+, (1 / (n : ℂ) ^ (2 * N + 1)) *
              ∑ j ∈ Finset.Icc (-(((m : ℤ) - 1) / 2)) (((m : ℤ) - 1) / 2),
                (-1 : ℂ) ^ j * Complex.coth ((Real.pi : ℂ) * (((n : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ) *
                  ((Real.sqrt (β / α) ^ (1 / (m : ℝ)) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ))) +
          ((-(β : ℂ)) ^ (N + 1) / 2) * riemannZeta (2 * (m : ℂ) * N + m + 1) -
          (-(β : ℂ)) ^ (N + 1) * ((Real.pi : ℂ) / 2) * (Real.sqrt (α / β) : ℂ) *
            ∑' n : ℕ+, (1 / (n : ℂ) ^ (2 * m * N + 1)) *
              (Real.coth (Real.pi * Real.sqrt (α / β) * (n : ℝ) ^ m) : ℂ) := by
  intro m α β N
  refine ⟨by decide, zero_lt_one, zero_lt_one, le_rfl, fun h ↦ ?_⟩
  have htrue := dixit_multisection_convolution (m := 5) (by decide) (by decide)
    (α := 1) (β := 1) zero_lt_one zero_lt_one (N := 1) le_rfl
  set M5 : ℂ := ((1 : ℝ) : ℂ) ^ (1 + 1) * ((Real.pi : ℂ) / (2 * (5 : ℂ))) *
    (Real.sqrt (1 / 1) : ℂ) * ∑' n : ℕ+, (1 / (n : ℂ) ^ (2 * 1 + 1)) *
      ∑ j ∈ Finset.Icc (-(((5 : ℤ) - 1) / 2)) (((5 : ℤ) - 1) / 2),
        (-1 : ℂ) ^ j * Complex.coth ((Real.pi : ℂ) * (((n : ℝ) ^ (1 / (5 : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt (1 / 1) ^ (1 / (5 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (5 : ℂ)))
  have hM5_zero : M5 = 0 := by
    have hm_neg : (-1 : ℂ) ^ ((5 + 1) / 2) = -1 := by norm_num
    dsimp only [m, α, β, N] at h
    rw [htrue, hm_neg] at h
    simp only [Nat.cast_ofNat, Nat.cast_one] at h
    have h2 : (-2 : ℂ) * M5 = 0 := by
      dsimp only [M5]
      linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hev : ∀ n : ℕ+,
      ((Real.pi : ℂ) / (2 * (5 : ℂ))) *
        ∑ j ∈ Finset.Icc (-(((5 : ℤ) - 1) / 2)) (((5 : ℤ) - 1) / 2),
          (-1 : ℂ) ^ j * Complex.coth ((Real.pi : ℂ) * (((n : ℝ) ^ (1 / (5 : ℝ)) : ℝ) : ℂ) *
            ((Real.sqrt (1 / 1) ^ (1 / (5 : ℝ)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (5 : ℂ))) =
      (1 / (n : ℂ)) * ∑' p : ℕ+,
        ((p : ℂ) ^ 4 * (n : ℂ) ^ 2 / ((p : ℂ) ^ 10 + (n : ℂ) ^ 2)) := fun n ↦ by
    have hz := zetaGenFun_neg_pow_div_at_sq_div (m := 5) (by decide) (by decide)
      (α := 1) (β := 1) zero_lt_one zero_lt_one n
    have hneg : (-1 : ℂ) ^ ((5 + 1) / 2) = -1 := by norm_num
    rw [hneg, div_self (one_ne_zero : (1 : ℝ) ≠ 0), Real.sqrt_one, Real.one_rpow,
      Complex.ofReal_one] at hz
    have hzz : zetaGenFun (fun p : ℕ+ ↦ -((p : ℂ) ^ (2 * 5)) / 1)
        (fun p : ℕ+ ↦ (p : ℂ) ^ (5 - 1)) ((n : ℂ) ^ 2 / 1) =
        -∑' p : ℕ+, (p : ℂ) ^ 4 * (n : ℂ) ^ 2 / ((p : ℂ) ^ 10 + (n : ℂ) ^ 2) := by
      rw [zetaGenFun_apply, ← tsum_neg]; refine tsum_congr fun p ↦ ?_
      have hsub : -((p : ℂ) ^ 10) - (n : ℂ) ^ 2 = -((p : ℂ) ^ 10 + (n : ℂ) ^ 2) := by ring
      rw [div_one, div_one, show 5 - 1 = 4 by rfl, show 2 * 5 = 10 by rfl, hsub, div_neg]
      ring
    rw [hzz] at hz
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
    simp only [Nat.cast_ofNat, mul_one] at hz
    simp only [div_self (one_ne_zero : (1 : ℝ) ≠ 0), Real.sqrt_one, Real.one_rpow,
      Complex.ofReal_one, mul_one]
    have hz' := congrArg (-(1 / (n : ℂ)) * ·) hz
    have hlhs : -(1 / (n : ℂ)) *
        (-∑' p : ℕ+, (p : ℂ) ^ 4 * (n : ℂ) ^ 2 / ((p : ℂ) ^ 10 + (n : ℂ) ^ 2)) =
        (1 / (n : ℂ)) * ∑' p : ℕ+,
          (p : ℂ) ^ 4 * (n : ℂ) ^ 2 / ((p : ℂ) ^ 10 + (n : ℂ) ^ 2) := by ring
    rw [hlhs] at hz'
    have hn_mul : -(1 / (n : ℂ)) * (-1 * ((Real.pi : ℂ) * (n : ℂ) / (2 * 5))) =
        (Real.pi : ℂ) / (2 * 5) := by field_simp [hn0]
    rw [← hn_mul, mul_assoc, ← hz']
  have hM5_eq : M5 = ∑' n : ℕ+, (1 / (n : ℂ) ^ 4) * ∑' p : ℕ+,
      ((p : ℂ) ^ 4 * (n : ℂ) ^ 2 / ((p : ℂ) ^ 10 + (n : ℂ) ^ 2)) := by
    dsimp [M5]
    simp only [Complex.ofReal_one, one_pow, one_mul, div_self (one_ne_zero : (1 : ℝ) ≠ 0),
      Real.sqrt_one, Real.one_rpow, mul_one]
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hev' := hev n
    simp only [div_self (one_ne_zero : (1 : ℝ) ≠ 0), Real.sqrt_one, Real.one_rpow,
      Complex.ofReal_one, mul_one] at hev'
    have h := congrArg ((1 / (n : ℂ) ^ 3) * ·) hev'
    rw [show -(((5 : ℤ) - 1) / 2) = -2 by decide,
      show (((5 : ℤ) - 1) / 2) = 2 by decide] at h
    rw [mul_left_comm ((Real.pi : ℂ) / (2 * 5)), h]; ring
  let innerR : ℕ+ → ℝ := fun n ↦
    ∑' p : ℕ+, (p : ℝ) ^ 4 * (n : ℝ) ^ 2 / ((p : ℝ) ^ 10 + (n : ℝ) ^ 2)
  have hsum_p : ∀ n : ℕ+, Summable (fun p : ℕ+ ↦
      (p : ℝ) ^ 4 * (n : ℝ) ^ 2 / ((p : ℝ) ^ 10 + (n : ℝ) ^ 2)) := fun n ↦ by
    refine Summable.of_nonneg_of_le (fun p ↦ by positivity) (fun p ↦ ?_)
      ((summable_pnat_inv_pow_sc (by decide : 1 < 6)).mul_left ((n : ℝ) ^ 2))
    have hle : (p : ℝ) ^ 10 ≤ (p : ℝ) ^ 10 + (n : ℝ) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    calc (p : ℝ) ^ 4 * (n : ℝ) ^ 2 / ((p : ℝ) ^ 10 + (n : ℝ) ^ 2)
        ≤ (p : ℝ) ^ 4 * (n : ℝ) ^ 2 / (p : ℝ) ^ 10 := by gcongr
      _ = (n : ℝ) ^ 2 * (1 / (p : ℝ) ^ 6) := by
          rw [show (10 : ℕ) = 4 + 6 by rfl, pow_add]
          field_simp [(by positivity : (0 : ℝ) < p).ne']
  have hC_bd : ∀ n : ℕ+, innerR n ≤ (n : ℝ) ^ 2 * ∑' p : ℕ+, 1 / (p : ℝ) ^ 6 := fun n ↦ by
    dsimp [innerR]
    have hp6 : Summable (fun p : ℕ+ ↦ (n : ℝ) ^ 2 * (1 / (p : ℝ) ^ 6)) :=
      (summable_pnat_inv_pow_sc (by decide : 1 < 6)).mul_left _
    refine ((hsum_p n).tsum_le_tsum (fun p ↦ ?_) hp6).trans_eq tsum_mul_left
    have hle : (p : ℝ) ^ 10 ≤ (p : ℝ) ^ 10 + (n : ℝ) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    calc (p : ℝ) ^ 4 * (n : ℝ) ^ 2 / ((p : ℝ) ^ 10 + (n : ℝ) ^ 2)
        ≤ (p : ℝ) ^ 4 * (n : ℝ) ^ 2 / (p : ℝ) ^ 10 := by gcongr
      _ = (n : ℝ) ^ 2 * (1 / (p : ℝ) ^ 6) := by
          rw [show (10 : ℕ) = 4 + 6 by rfl, pow_add]
          field_simp [(by positivity : (0 : ℝ) < p).ne']
  have hsum_outer : Summable (fun n : ℕ+ ↦ (1 / (n : ℝ) ^ 4) * innerR n) := by
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity)
      (tsum_nonneg fun _ ↦ by positivity)) (fun n ↦ ?_)
      ((summable_pnat_inv_pow_sc (by decide : 1 < 2)).mul_left (∑' p : ℕ+, 1 / (p : ℝ) ^ 6))
    calc (1 / (n : ℝ) ^ 4) * innerR n
        ≤ (1 / (n : ℝ) ^ 4) * ((n : ℝ) ^ 2 * ∑' p : ℕ+, 1 / (p : ℝ) ^ 6) := by
          gcongr; exact hC_bd n
      _ = (∑' p : ℕ+, 1 / (p : ℝ) ^ 6) * (1 / (n : ℝ) ^ 2) := by
          rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
          field_simp [(by positivity : (0 : ℝ) < n).ne']
  have hM5_re : M5.re = ∑' n : ℕ+, (1 / (n : ℝ) ^ 4) * innerR n := by
    have hcast : ∀ n : ℕ+, (1 / (n : ℂ) ^ 4) * ∑' p : ℕ+,
        ((p : ℂ) ^ 4 * (n : ℂ) ^ 2 / ((p : ℂ) ^ 10 + (n : ℂ) ^ 2)) =
        (((1 / (n : ℝ) ^ 4) * innerR n : ℝ) : ℂ) := fun n ↦ by
      dsimp [innerR]; rw [Complex.ofReal_mul, Complex.ofReal_tsum]
      congr 1; · push_cast; rfl
      · refine tsum_congr fun p ↦ ?_; push_cast; rfl
    have hsc : Summable (fun n : ℕ+ ↦ ((1 / (n : ℝ) ^ 4 * innerR n : ℝ) : ℂ)) :=
      Complex.ofRealCLM.summable hsum_outer
    rw [hM5_eq]; simp_rw [hcast]
    rw [Complex.re_tsum hsc]
    exact tsum_congr fun _ ↦ Complex.ofReal_re _
  have hpos : 0 < M5.re := by
    rw [hM5_re]
    refine hsum_outer.tsum_pos
      (fun n ↦ mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)) 1 ?_
    refine mul_pos (by positivity) ((hsum_p 1).tsum_pos (fun _ ↦ by positivity) 1 (by norm_num))
  rw [hM5_zero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Counterexample refuting `m = 1` in both `eq:multisection` (`main.tex:928`, where at `z = 1/2`
the LHS is strictly negative while the RHS vanishes) and Theorem 3.12 (`Dixit_thm`,
`main.tex:932–935`, which fails at `m = 1, N = 1, α = 1, β = 1` under BOTH the printed `+` sign
and the `(-1)^((m+1)/2) = -1` sign by `(1/2) ζ(4)` relative to `generalized_ramanujan_identity`).
This justifies restricting `multisection_cot_identity` and `dixit_multisection_convolution` to
odd `m ≥ 3`. -/
theorem multisection_m_one_erratum :
    let m : ℕ := 1
    let z : ℂ := 1 / 2
    Odd m ∧ (∀ p : ℕ+, z ^ (2 * m) ≠ (p : ℂ) ^ (2 * m)) ∧
      (∑' p : ℕ+, (z ^ (2 * m) * (p : ℂ) ^ (m - 1)) / (z ^ (2 * m) - (p : ℂ) ^ (2 * m)) ≠
        ((Real.pi : ℂ) * z ^ m / (2 * (m : ℂ))) *
          ∑ j ∈ Finset.Icc (-(((m : ℤ) - 1) / 2)) (((m : ℤ) - 1) / 2),
            (-1 : ℂ) ^ j * Complex.cot ((Real.pi : ℂ) * z *
              Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ)))) ∧
      (∀ s ∈ ({(1 : ℂ), (-1 : ℂ) ^ ((m + 1) / 2)} : Finset ℂ),
        let α : ℝ := 1
        let β : ℝ := 1
        let N : ℕ := 1
        ∑ k ∈ Finset.Icc 1 N, (α : ℂ) ^ k * (-(β : ℂ)) ^ (N + 1 - k) *
            riemannZeta (2 * (k : ℂ)) * riemannZeta (2 * (m : ℂ) * ((N : ℂ) - k) + m + 1) ≠
          s * (α : ℂ) ^ (N + 1) * ((Real.pi : ℂ) / (2 * (m : ℂ))) * (Real.sqrt (β / α) : ℂ) *
              ∑' n : ℕ+, (1 / (n : ℂ) ^ (2 * N + 1)) *
                ∑ j ∈ Finset.Icc (-(((m : ℤ) - 1) / 2)) (((m : ℤ) - 1) / 2),
                  (-1 : ℂ) ^ j * Complex.coth ((Real.pi : ℂ) * (((n : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ) *
                    ((Real.sqrt (β / α) ^ (1 / (m : ℝ)) : ℝ) : ℂ) *
                    Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ))) +
            ((-(β : ℂ)) ^ (N + 1) / 2) * riemannZeta (2 * (m : ℂ) * N + m + 1) -
            (-(β : ℂ)) ^ (N + 1) * ((Real.pi : ℂ) / 2) * (Real.sqrt (α / β) : ℂ) *
              ∑' n : ℕ+, (1 / (n : ℂ) ^ (2 * m * N + 1)) *
                (Real.coth (Real.pi * Real.sqrt (α / β) * (n : ℝ) ^ m) : ℂ)) := by
  intro m z
  refine ⟨by decide, fun p h ↦ ?_, fun hcot ↦ ?_, ?_⟩
  · have hre := congrArg Complex.re h
    have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr p.pos)
    dsimp [m, z] at hre
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
    norm_num at hre
    nlinarith
  · have hcot_zero : Complex.cot ((Real.pi : ℂ) * (1 / 2 : ℂ)) = 0 := by
      rw [Complex.cot, show (Real.pi : ℂ) * (1 / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by
          push_cast; ring,
        ← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero, zero_div]
    have hR : ((Real.pi : ℂ) * z ^ m / (2 * (m : ℂ))) *
        ∑ j ∈ Finset.Icc (-(((m : ℤ) - 1) / 2)) (((m : ℤ) - 1) / 2),
          (-1 : ℂ) ^ j * Complex.cot ((Real.pi : ℂ) * z *
            Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ))) = 0 := by
      dsimp [m, z]
      rw [Finset.Icc_self, Finset.sum_singleton, zpow_zero, one_mul, Int.cast_zero, mul_zero,
        zero_mul, zero_div, Complex.exp_zero, mul_one, hcot_zero, mul_zero]
    let f : ℕ+ → ℝ := fun p ↦ (1 / 4 : ℝ) / ((p : ℝ) ^ 2 - 1 / 4)
    have hf_pos : ∀ p : ℕ+, 0 < f p := fun p ↦ by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr p.pos)
      have hden : 0 < (p : ℝ) ^ 2 - 1 / 4 := by linarith
      dsimp [f]; positivity
    have hsum_f : Summable f := by
      refine Summable.of_nonneg_of_le (fun p ↦ (hf_pos p).le) (fun p ↦ ?_)
        ((summable_pnat_inv_pow_sc (by decide : 1 < 2)).mul_left (1 / 3 : ℝ))
      have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr p.pos)
      have hden : (3 / 4 : ℝ) * (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 - 1 / 4 := by linarith
      calc f p = (1 / 4 : ℝ) / ((p : ℝ) ^ 2 - 1 / 4) := rfl
        _ ≤ (1 / 4 : ℝ) / ((3 / 4 : ℝ) * (p : ℝ) ^ 2) := by gcongr
        _ = (1 / 3 : ℝ) * (1 / (p : ℝ) ^ 2) := by ring
    have hL_eq : ∑' p : ℕ+, (z ^ (2 * m) * (p : ℂ) ^ (m - 1)) / (z ^ (2 * m) - (p : ℂ) ^ (2 * m)) =
        ∑' p : ℕ+, ((-f p : ℝ) : ℂ) := by
      refine tsum_congr fun p ↦ ?_
      have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr p.pos)
      have hden : (p : ℝ) ^ 2 - 1 / 4 ≠ 0 := by linarith
      dsimp [m, z, f]; push_cast
      rw [show (1 / 2 : ℂ) ^ 2 - (p : ℂ) ^ 2 = -((p : ℂ) ^ 2 - 1 / 4) by ring, div_neg]
      norm_num
    rw [hL_eq, hR, ← Complex.ofReal_tsum] at hcot
    have hre := congrArg Complex.re hcot
    rw [Complex.ofReal_re, Complex.zero_re] at hre
    have hneg_tsum : ∑' p : ℕ+, (-f p) < 0 := by
      rw [tsum_neg, neg_lt_zero]
      exact hsum_f.tsum_pos (fun p ↦ (hf_pos p).le) 1 (hf_pos 1)
    linarith
  · intro s hs α β N h
    have hgram := generalized_ramanujan_identity zero_lt_one zero_lt_one (N := 1) le_rfl
    set S : ℂ := ((Real.pi : ℂ) / 2) * ∑' n : ℕ+, (Real.coth (Real.pi * (n : ℝ)) : ℂ) / (n : ℂ) ^ 3
    have hLHS : ∑ k ∈ Finset.Icc 1 N, (α : ℂ) ^ k * (-(β : ℂ)) ^ (N + 1 - k) *
          riemannZeta (2 * (k : ℂ)) * riemannZeta (2 * (m : ℂ) * ((N : ℂ) - k) + m + 1) =
        -(riemannZeta 2 * riemannZeta 2) := by
      dsimp [m, α, β, N]
      rw [Finset.Icc_self, Finset.sum_singleton]
      norm_num
    have hRHS_gram : -(riemannZeta 2 * riemannZeta 2) = riemannZeta 4 - 2 * S := by
      simp only [Finset.Icc_self, Finset.sum_singleton, one_mul, mul_one,
        ofReal_one, one_pow, div_self (one_ne_zero : (1 : ℝ) ≠ 0), Real.sqrt_one] at hgram
      have hS_eq : ((Real.pi : ℂ) / 2) * ∑' n : ℕ+,
          ((n : ℂ) ^ 3)⁻¹ * (Real.coth (Real.pi * (n : ℝ)) : ℂ) = S := by
        dsimp [S]; congr 1; refine tsum_congr fun n ↦ by rw [inv_eq_one_div]; ring
      norm_num at hgram
      rw [hS_eq] at hgram
      linear_combination hgram
    have hRHS_m1 :
        s * (α : ℂ) ^ (N + 1) * ((Real.pi : ℂ) / (2 * (m : ℂ))) * (Real.sqrt (β / α) : ℂ) *
            ∑' n : ℕ+, (1 / (n : ℂ) ^ (2 * N + 1)) *
              ∑ j ∈ Finset.Icc (-(((m : ℤ) - 1) / 2)) (((m : ℤ) - 1) / 2),
                (-1 : ℂ) ^ j * Complex.coth ((Real.pi : ℂ) * (((n : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ) *
                  ((Real.sqrt (β / α) ^ (1 / (m : ℝ)) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ))) +
          ((-(β : ℂ)) ^ (N + 1) / 2) * riemannZeta (2 * (m : ℂ) * N + m + 1) -
          (-(β : ℂ)) ^ (N + 1) * ((Real.pi : ℂ) / 2) * (Real.sqrt (α / β) : ℂ) *
            ∑' n : ℕ+, (1 / (n : ℂ) ^ (2 * m * N + 1)) *
              (Real.coth (Real.pi * Real.sqrt (α / β) * (n : ℝ) ^ m) : ℂ) =
        s * S + (1 / 2 : ℂ) * riemannZeta 4 - S := by
      dsimp [m, α, β, N]
      simp_rw [Finset.Icc_self, Finset.sum_singleton]
      have hts1 :
          ∑' n : ℕ+, (1 / (n : ℂ) ^ (2 * 1 + 1)) *
            ((-1 : ℂ) ^ (0 : ℤ) * Complex.coth ((Real.pi : ℂ) *
              (((n : ℝ) ^ (1 / ((1 : ℕ) : ℝ)) : ℝ) : ℂ) *
              ((Real.sqrt (1 / 1) ^ (1 / ((1 : ℕ) : ℝ)) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * (Real.pi : ℂ) / ((1 : ℕ) : ℂ)))) =
          ∑' n : ℕ+, (Real.coth (Real.pi * (n : ℝ)) : ℂ) / (n : ℂ) ^ 3 := by
        refine tsum_congr fun n ↦ ?_
        rw [zpow_zero, one_mul, Int.cast_zero, mul_zero, zero_mul, zero_div,
          Complex.exp_zero, mul_one, Nat.cast_one, div_one, Real.sqrt_one, Real.one_rpow,
          Complex.ofReal_one, mul_one, mul_one, Real.rpow_one, ← Complex.ofReal_mul,
          Complex.coth_ofReal]
        ring
      have hts2 :
          ∑' n : ℕ+, (1 / (n : ℂ) ^ (2 * 1 * 1 + 1)) *
            (Real.coth (Real.pi * Real.sqrt (1 / 1) * (n : ℝ) ^ 1) : ℂ) =
          ∑' n : ℕ+, (Real.coth (Real.pi * (n : ℝ)) : ℂ) / (n : ℂ) ^ 3 := by
        refine tsum_congr fun n ↦ ?_
        rw [div_self one_ne_zero, Real.sqrt_one, mul_one, pow_one]
        ring
      rw [hts1, hts2, Nat.cast_one, div_self one_ne_zero, Real.sqrt_one, Complex.ofReal_one,
        show (2 : ℂ) * 1 * 1 + 1 + 1 = 4 by norm_num]
      dsimp [S]
      ring
    rw [hLHS, hRHS_gram, hRHS_m1] at h
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · have hz4 : (1 / 2 : ℂ) * riemannZeta 4 = 2 * S := by linear_combination h
      have hlhs_neg : -((Real.pi : ℂ) ^ 4 / 36) = riemannZeta 4 - 2 * S := by
        rw [← hRHS_gram, riemannZeta_two]; ring
      have hcontra : -((Real.pi : ℂ) ^ 4 / 36) = (Real.pi : ℂ) ^ 4 / 180 := by
        rw [hlhs_neg, ← hz4, riemannZeta_four]; ring
      have hre := congrArg Complex.re hcontra
      simp only [← Complex.ofReal_pow, ← Complex.ofReal_div, ← Complex.ofReal_ofNat,
        Complex.neg_re, Complex.ofReal_re] at hre
      have hpi4 : 0 < Real.pi ^ 4 := by positivity
      linarith
    · rw [Finset.mem_singleton] at hs'
      subst hs'
      have hz4 : riemannZeta 4 = 0 := by
        have hneg1 : (-1 : ℂ) ^ ((m + 1) / 2) = -1 := by simp [m]
        rw [hneg1] at h
        linear_combination 2 * h
      have hre := congrArg Complex.re hz4
      rw [riemannZeta_four] at hre
      simp only [← Complex.ofReal_pow, ← Complex.ofReal_div, ← Complex.ofReal_ofNat,
        Complex.ofReal_re, Complex.zero_re] at hre
      have hpi4 : 0 < Real.pi ^ 4 := by positivity
      linarith

/-! ### 5. Remark 3.13 (`rem3.13`, `eq:Atul`, `main.tex:937–952`) -/

/-- Non-Bernoulli exponential-series main term on the right-hand side of Remark 3.13
(`eq:Atul`, `main.tex:946`). -/
noncomputable def dixitMajiAtulMain (m N : ℕ) (β : ℝ) : ℂ :=
  (-((β ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1)) : ℝ) : ℂ)) ^ (-(N : ℤ)) *
    ((2 : ℂ) ^ (2 * N * (m - 1)) / (m : ℂ)) *
    ((1 / 2 : ℂ) * riemannZeta (2 * (N : ℂ) + 1) +
      (-1 : ℂ) ^ ((m + 3) / 2) *
        ∑ j ∈ Finset.Icc (-(((m : ℤ) - 1) / 2)) (((m : ℤ) - 1) / 2),
          (-1 : ℂ) ^ j * ∑' n : ℕ+, 1 / ((n : ℂ) ^ (2 * N + 1) *
            (Complex.exp ((((2 * (n : ℝ)) ^ (1 / (m : ℝ)) * β : ℝ) : ℂ) *
              Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) / (m : ℂ))) - 1)))

/-- Unfolding lemma for `dixitMajiAtulMain`. -/
theorem dixitMajiAtulMain_def :
    dixitMajiAtulMain = fun (m N : ℕ) (β : ℝ) ↦
      (-((β ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1)) : ℝ) : ℂ)) ^ (-(N : ℤ)) *
        ((2 : ℂ) ^ (2 * N * (m - 1)) / (m : ℂ)) *
        ((1 / 2 : ℂ) * riemannZeta (2 * (N : ℂ) + 1) +
          (-1 : ℂ) ^ ((m + 3) / 2) *
            ∑ j ∈ Finset.Icc (-(((m : ℤ) - 1) / 2)) (((m : ℤ) - 1) / 2),
              (-1 : ℂ) ^ j * ∑' n : ℕ+, 1 / ((n : ℂ) ^ (2 * N + 1) *
                (Complex.exp ((((2 * (n : ℝ)) ^ (1 / (m : ℝ)) * β : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) / (m : ℂ))) - 1))) := by
  rfl

/-- Evaluation lemma for `dixitMajiAtulMain`. -/
@[simp, grind =]
theorem dixitMajiAtulMain_apply (m N : ℕ) (β : ℝ) :
    dixitMajiAtulMain m N β =
      (-((β ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1)) : ℝ) : ℂ)) ^ (-(N : ℤ)) *
        ((2 : ℂ) ^ (2 * N * (m - 1)) / (m : ℂ)) *
        ((1 / 2 : ℂ) * riemannZeta (2 * (N : ℂ) + 1) +
          (-1 : ℂ) ^ ((m + 3) / 2) *
            ∑ j ∈ Finset.Icc (-(((m : ℤ) - 1) / 2)) (((m : ℤ) - 1) / 2),
              (-1 : ℂ) ^ j * ∑' n : ℕ+, 1 / ((n : ℂ) ^ (2 * N + 1) *
                (Complex.exp ((((2 * (n : ℝ)) ^ (1 / (m : ℝ)) * β : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) / (m : ℂ))) - 1))) := by
  rfl

/-- Counterexample to Remark 3.13 (`eq:Atul`, `main.tex:937–952`) at `m = 3, N = 1, α = π, β = π`
(which satisfies BOTH `α * β^N = π^{N+1}` and `α * β^m = π^{m+1}`): the printed `+` sign on the
Bernoulli sum contradicts `dixit_maji_rem`, whose Bernoulli sum is strictly positive. -/
theorem dixit_maji_rem_erratum :
    let m : ℕ := 3
    let N : ℕ := 1
    let α : ℝ := Real.pi
    let β : ℝ := Real.pi
    Odd m ∧ 0 < α ∧ 0 < β ∧ α * β ^ N = Real.pi ^ (N + 1) ∧
      α * β ^ m = Real.pi ^ (m + 1) ∧ 1 ≤ N ∧
      ((α ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1)) : ℝ) : ℂ) ^ (-(N : ℤ)) *
          ((1 / 2 : ℂ) * riemannZeta (2 * (m : ℂ) * N + 1) +
            ∑' n : ℕ+, 1 / ((n : ℂ) ^ (2 * m * N + 1) *
              (Complex.exp ((((2 * (n : ℝ)) ^ m * α : ℝ) : ℂ)) - 1))) ≠
        dixitMajiAtulMain m N β +
          (-1 : ℂ) ^ (N + (m + 1) / 2) * (2 : ℂ) ^ (2 * m * N) *
            ∑ j ∈ Finset.Icc 0 N,
              (-1 : ℂ) ^ j * ((bernoulli (2 * j) : ℂ) / ((2 * j).factorial : ℂ)) *
                ((bernoulli (2 * m * (N - j) + m + 1) : ℂ) /
                  ((2 * m * (N - j) + m + 1).factorial : ℂ)) *
                ((α ^ ((2 * (j : ℝ)) / ((m : ℝ) + 1)) : ℝ) : ℂ) *
                ((β ^ ((m : ℝ) + 2 * (m : ℝ) ^ 2 * ((N : ℝ) - j) / ((m : ℝ) + 1)) : ℝ) : ℂ) := by
  intro m N α β
  have h1 : α * β ^ N = Real.pi ^ (N + 1) := by dsimp [α, β, N]; ring
  have h3 : α * β ^ m = Real.pi ^ (m + 1) := by dsimp [α, β, m]; ring
  refine ⟨by decide, Real.pi_pos, Real.pi_pos, h1, h3, le_rfl, fun h ↦ ?_⟩
  have htrue := dixit_maji_rem (m := 3) (by decide) (by decide) Real.pi_pos Real.pi_pos h3
    (N := 1) le_rfl
  dsimp only [dixitMajiAtulMain, m, N, α, β] at h
  rw [htrue] at h
  simp only [Nat.cast_one, Nat.cast_ofNat] at h
  set Bsum : ℂ := ∑ j ∈ Finset.Icc 0 1,
    (-1 : ℂ) ^ j * ((bernoulli (2 * j) : ℂ) / ((2 * j).factorial : ℂ)) *
      ((bernoulli (2 * 3 * (1 - j) + 3 + 1) : ℂ) /
        ((2 * 3 * (1 - j) + 3 + 1).factorial : ℂ)) *
      ((Real.pi ^ ((2 * (j : ℝ)) / ((3 : ℝ) + 1)) : ℝ) : ℂ) *
      ((Real.pi ^ ((3 : ℝ) + 2 * (3 : ℝ) ^ 2 * ((1 : ℝ) - j) / ((3 : ℝ) + 1)) : ℝ) : ℂ)
  have hBzero : Bsum = 0 := by
    have hcoeff : (-1 : ℂ) ^ (1 + (3 + 1) / 2) * (2 : ℂ) ^ (2 * 3 * 1) = -64 := by norm_num
    have h2 : (-1 : ℂ) ^ (1 + (3 + 1) / 2) * (2 : ℂ) ^ (2 * 3 * 1) * Bsum = 0 := by
      dsimp only [Bsum]; linear_combination -h / 2
    rw [hcoeff] at h2; exact mul_left_cancel₀ (by norm_num : (-64 : ℂ) ≠ 0) (by simpa using h2)
  have hre := congrArg Complex.re hBzero
  dsimp [Bsum] at hre
  rw [show Finset.Icc 0 1 = {0, 1} by decide, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at hre
  have hB10_pos : (0 : ℝ) < (bernoulli 10 : ℝ) := bernoulli_ten_pos
  have hB4 : (bernoulli 4 : ℝ) = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1), bernoulli'_four]; norm_num
  have h0_pos : 0 < (((-1 : ℂ) ^ 0 * ((bernoulli (2 * 0) : ℂ) / ((2 * 0).factorial : ℂ)) *
      ((bernoulli (2 * 3 * (1 - 0) + 3 + 1) : ℂ) /
        ((2 * 3 * (1 - 0) + 3 + 1).factorial : ℂ)) *
      ((Real.pi ^ ((2 * ((0 : ℕ) : ℝ)) / ((3 : ℝ) + 1)) : ℝ) : ℂ) *
      ((Real.pi ^ ((3 : ℝ) + 2 * (3 : ℝ) ^ 2 * ((1 : ℝ) - 0) / ((3 : ℝ) + 1)) : ℝ) : ℂ))).re := by
    have heq : ((-1 : ℂ) ^ 0 * ((bernoulli (2 * 0) : ℂ) / ((2 * 0).factorial : ℂ)) *
        ((bernoulli (2 * 3 * (1 - 0) + 3 + 1) : ℂ) /
          ((2 * 3 * (1 - 0) + 3 + 1).factorial : ℂ)) *
        ((Real.pi ^ ((2 * ((0 : ℕ) : ℝ)) / ((3 : ℝ) + 1)) : ℝ) : ℂ) *
        ((Real.pi ^ ((3 : ℝ) + 2 * (3 : ℝ) ^ 2 * ((1 : ℝ) - 0) / ((3 : ℝ) + 1)) : ℝ) : ℂ)) =
        ((((bernoulli 10 : ℝ) / ((10 : ℕ).factorial : ℝ)) *
          Real.pi ^ ((3 : ℝ) + 2 * (3 : ℝ) ^ 2 * 1 / ((3 : ℝ) + 1)) : ℝ) : ℂ) := by
      simp only [Nat.cast_zero, mul_zero, Nat.sub_zero, pow_zero, one_mul,
        bernoulli_zero, Nat.factorial_zero, Nat.cast_one, div_one, Real.rpow_zero,
        Complex.ofReal_one, mul_one, zero_div, sub_zero]
      rw [show 2 * 3 * 1 + 3 + 1 = 10 by decide]
      push_cast; ring
    rw [heq, Complex.ofReal_re]
    exact mul_pos (div_pos hB10_pos (by positivity)) (Real.rpow_pos_of_pos Real.pi_pos _)
  have h1_pos : 0 < (((-1 : ℂ) ^ 1 * ((bernoulli (2 * 1) : ℂ) / ((2 * 1).factorial : ℂ)) *
      ((bernoulli (2 * 3 * (1 - 1) + 3 + 1) : ℂ) /
        ((2 * 3 * (1 - 1) + 3 + 1).factorial : ℂ)) *
      ((Real.pi ^ ((2 * ((1 : ℕ) : ℝ)) / ((3 : ℝ) + 1)) : ℝ) : ℂ) *
      ((Real.pi ^ ((3 : ℝ) + 2 * (3 : ℝ) ^ 2 * ((1 : ℝ) - 1) / ((3 : ℝ) + 1)) : ℝ) : ℂ))).re := by
    have heq : ((-1 : ℂ) ^ 1 * ((bernoulli (2 * 1) : ℂ) / ((2 * 1).factorial : ℂ)) *
        ((bernoulli (2 * 3 * (1 - 1) + 3 + 1) : ℂ) /
          ((2 * 3 * (1 - 1) + 3 + 1).factorial : ℂ)) *
        ((Real.pi ^ ((2 * ((1 : ℕ) : ℝ)) / ((3 : ℝ) + 1)) : ℝ) : ℂ) *
        ((Real.pi ^ ((3 : ℝ) + 2 * (3 : ℝ) ^ 2 * ((1 : ℝ) - 1) / ((3 : ℝ) + 1)) : ℝ) : ℂ)) =
        (((1 / 12 : ℝ) * (1 / 720 : ℝ) * Real.pi ^ ((2 : ℝ) / ((3 : ℝ) + 1)) *
          Real.pi ^ (3 : ℝ) : ℝ) : ℂ) := by
      simp only [Nat.cast_one, sub_self, mul_zero, mul_one, pow_one, bernoulli_two]
      have hB4c : (bernoulli 4 : ℂ) = (-1 / 30 : ℂ) := by exact_mod_cast hB4
      rw [show 2 * 3 * 0 + 3 + 1 = 4 by rfl, hB4c]
      push_cast; norm_num [Nat.factorial]
    rw [heq, Complex.ofReal_re]
    exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos Real.pi_pos _))
      (Real.rpow_pos_of_pos Real.pi_pos _)
  rw [Complex.add_re] at hre
  linarith

/-- Counterexample to `m = 1` in Remark 3.13 (`eq:Atul`, `main.tex:943–952`) at
`m = 1, N = 1, α = π, β = π`: `⌊N + (m + 1) / (2 * m)⌋ = N + 1 = 2 ≠ N`, and the printed formula
fails across all interpretations of the `j` range (`Icc 0 (N + 1)` with `ℤ`- or `ℕ`-indexed
second Bernoulli factor, as well as `Icc 0 N`), reducing via `ramanujan_odd_zeta` to
`7 * π^2 / 180` vs `-7 * π^2 / 180`, `3 * π^2 / 10`, or `-π^2 / 30`. -/
theorem dixit_maji_rem_m_one_erratum :
    let m : ℕ := 1
    let N : ℕ := 1
    let α : ℝ := Real.pi
    let β : ℝ := Real.pi
    let lhs : ℂ := ((α ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1)) : ℝ) : ℂ) ^ (-(N : ℤ)) *
      ((1 / 2 : ℂ) * riemannZeta (2 * (m : ℂ) * N + 1) +
        ∑' n : ℕ+, 1 / ((n : ℂ) ^ (2 * m * N + 1) *
          (Complex.exp ((((2 * (n : ℝ)) ^ m * α : ℝ) : ℂ)) - 1)))
    let rhsMain : ℂ := dixitMajiAtulMain m N β
    let bernTermInt (j : ℕ) : ℂ :=
      (-1 : ℂ) ^ j * ((bernoulli (2 * j) : ℂ) / ((2 * j).factorial : ℂ)) *
        ((bernoulli (2 * (m : ℤ) * ((N : ℤ) - j) + m + 1).toNat : ℂ) /
          (((2 * (m : ℤ) * ((N : ℤ) - j) + m + 1).toNat).factorial : ℂ)) *
        ((α ^ ((2 * (j : ℝ)) / ((m : ℝ) + 1)) : ℝ) : ℂ) *
        ((β ^ ((m : ℝ) + 2 * (m : ℝ) ^ 2 * ((N : ℝ) - j) / ((m : ℝ) + 1)) : ℝ) : ℂ)
    let bernTermNat (j : ℕ) : ℂ :=
      (-1 : ℂ) ^ j * ((bernoulli (2 * j) : ℂ) / ((2 * j).factorial : ℂ)) *
        ((bernoulli (2 * m * (N - j) + m + 1) : ℂ) /
          ((2 * m * (N - j) + m + 1).factorial : ℂ)) *
        ((α ^ ((2 * (j : ℝ)) / ((m : ℝ) + 1)) : ℝ) : ℂ) *
        ((β ^ ((m : ℝ) + 2 * (m : ℝ) ^ 2 * ((N : ℝ) - j) / ((m : ℝ) + 1)) : ℝ) : ℂ)
    Odd m ∧ 0 < α ∧ 0 < β ∧ α * β ^ N = Real.pi ^ (N + 1) ∧ 1 ≤ N ∧
      Nat.floor ((N : ℝ) + ((m : ℝ) + 1) / (2 * (m : ℝ))) = N + 1 ∧
      lhs ≠ rhsMain + (-1 : ℂ) ^ (N + (m + 1) / 2) * (2 : ℂ) ^ (2 * m * N) *
        ∑ j ∈ Finset.Icc 0 (Nat.floor ((N : ℝ) + ((m : ℝ) + 1) / (2 * (m : ℝ)))), bernTermInt j ∧
      lhs ≠ rhsMain + (-1 : ℂ) ^ (N + (m + 1) / 2) * (2 : ℂ) ^ (2 * m * N) *
        ∑ j ∈ Finset.Icc 0 (Nat.floor ((N : ℝ) + ((m : ℝ) + 1) / (2 * (m : ℝ)))), bernTermNat j ∧
      lhs ≠ rhsMain + (-1 : ℂ) ^ (N + (m + 1) / 2) * (2 : ℂ) ^ (2 * m * N) *
        ∑ j ∈ Finset.Icc 0 N, bernTermNat j := by
  intro m N α β lhs rhsMain bernTermInt bernTermNat
  have hfl : Nat.floor ((N : ℝ) + ((m : ℝ) + 1) / (2 * (m : ℝ))) = 2 := by
    dsimp [m, N]; norm_num
  have hαβ : α * β ^ N = Real.pi ^ (N + 1) := by dsimp [α, β, N]; ring
  have hram := ramanujan_odd_zeta Real.pi_pos Real.pi_pos (sq Real.pi).symm (n := 1) one_ne_zero
  have hdiff : lhs - rhsMain = 7 * (Real.pi : ℂ) ^ 2 / 180 := by
    have hL : lhs = (Real.pi : ℂ) ^ (-(1 : ℤ)) * ((1 / 2 : ℂ) * riemannZeta 3 +
        ∑' n : ℕ+, 1 / ((n : ℂ) ^ 3 * (Complex.exp (2 * (Real.pi : ℂ) * n) - 1))) := by
      dsimp [lhs, m, N, α]
      rw [show (2 * ((1 : ℕ) : ℝ)) / (((1 : ℕ) : ℝ) + 1) = 1 by norm_num, Real.rpow_one,
        show (2 : ℂ) * ((1 : ℕ) : ℂ) * ((1 : ℕ) : ℂ) + 1 = 3 by norm_num]
      congr 2
      refine tsum_congr fun n ↦ ?_
      rw [show ((((2 * (n : ℝ)) ^ 1 * Real.pi : ℝ) : ℂ)) = 2 * (Real.pi : ℂ) * n by
        push_cast; ring]
    have hR : rhsMain = (-(Real.pi : ℂ)) ^ (-(1 : ℤ)) * ((1 / 2 : ℂ) * riemannZeta 3 +
        ∑' n : ℕ+, 1 / ((n : ℂ) ^ 3 * (Complex.exp (2 * (Real.pi : ℂ) * n) - 1))) := by
      dsimp [rhsMain, dixitMajiAtulMain, m, N, β]
      rw [Finset.Icc_self, Finset.sum_singleton]
      simp only [Nat.cast_one, pow_zero, div_one, zpow_zero, one_mul, mul_one,
        Int.cast_zero, mul_zero, Complex.exp_zero]
      rw [show (2 : ℝ) / (1 + 1) = 1 by norm_num, Real.rpow_one,
        show (2 : ℂ) + 1 = 3 by norm_num, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_mul]
      congr 2
      refine tsum_congr fun n ↦ ?_
      rw [Real.rpow_one, show ((((2 * (n : ℝ)) * Real.pi : ℝ) : ℂ)) = 2 * (Real.pi : ℂ) * n by
        push_cast; ring]
    have hram' : (Real.pi : ℂ) ^ (-(1 : ℤ)) * ((1 / 2 : ℂ) * riemannZeta 3 +
          ∑' m : ℕ+, 1 / ((m : ℂ) ^ 3 * (Complex.exp (2 * (Real.pi : ℂ) * m) - 1))) -
        (-(Real.pi : ℂ)) ^ (-(1 : ℤ)) * ((1 / 2 : ℂ) * riemannZeta 3 +
          ∑' m : ℕ+, 1 / ((m : ℂ) ^ 3 * (Complex.exp (2 * (Real.pi : ℂ) * m) - 1))) =
        (2 : ℂ) ^ 2 * ∑ k ∈ Finset.range 3, (-1 : ℂ) ^ ((k : ℤ) - 1) * (bernoulli (2 * k) : ℂ) *
          (bernoulli (4 - 2 * k) : ℂ) /
          (((2 * k).factorial : ℂ) * ((4 - 2 * k).factorial : ℂ)) *
          (Real.pi : ℂ) ^ (2 - k) * (Real.pi : ℂ) ^ k := by
      rw [show (-2 * (1 : ℤ) - 1 : ℤ) = -3 by rfl,
        show (2 : ℂ) * ((1 : ℤ) : ℂ) + 1 = 3 by norm_num] at hram
      have hts :
          (∑' m : ℕ+, (m : ℂ) ^ (-3 : ℤ) / (Complex.exp (2 * (Real.pi : ℂ) * m) - 1)) =
          ∑' m : ℕ+, 1 / ((m : ℂ) ^ 3 * (Complex.exp (2 * (Real.pi : ℂ) * m) - 1)) :=
        tsum_congr fun m ↦ by
          rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, ← one_div, div_div]
      rw [hts] at hram
      rw [hram]
      simp only [show ((1 : ℤ) + 2).toNat = 3 by rfl]
      refine congrArg ((2 : ℂ) ^ 2 * ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
      have hk3 : k < 3 := Finset.mem_range.mp hk
      rw [show (2 * (1 : ℤ) - 2 * (k : ℤ) + 2).toNat = 4 - 2 * k by omega,
        show ((1 : ℤ) - (k : ℤ) + 1 : ℤ) = ((2 - k : ℕ) : ℤ) by omega, zpow_natCast]
    have hsum_val : (2 : ℂ) ^ 2 * ∑ k ∈ Finset.range 3, (-1 : ℂ) ^ ((k : ℤ) - 1) *
        (bernoulli (2 * k) : ℂ) * (bernoulli (4 - 2 * k) : ℂ) /
        (((2 * k).factorial : ℂ) * ((4 - 2 * k).factorial : ℂ)) *
        (Real.pi : ℂ) ^ (2 - k) * (Real.pi : ℂ) ^ k = 7 * (Real.pi : ℂ) ^ 2 / 180 := by
      have hB4 : (bernoulli 4 : ℂ) = (-1 / 30 : ℂ) := by
        exact_mod_cast (by rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1),
          bernoulli'_four]; norm_num : (bernoulli 4 : ℝ) = -1 / 30)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num [bernoulli_zero, bernoulli_two, hB4, Nat.factorial]; ring
    rw [hL, hR, hram', hsum_val]
  have hB4 : (bernoulli 4 : ℂ) = (-1 / 30 : ℂ) := by
    exact_mod_cast (by rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1),
      bernoulli'_four]; norm_num : (bernoulli 4 : ℝ) = -1 / 30)
  have hpi2_ne : (Real.pi : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hexp2 : ∀ j : ℝ,
      2 * j / (1 + 1) + (1 + 2 * (1 ^ 2 * (1 - j)) / (1 + 1)) = ((2 : ℕ) : ℝ) := fun j ↦ by
    norm_num; ring
  refine ⟨by decide, Real.pi_pos, Real.pi_pos, hαβ, le_rfl, hfl, fun h ↦ ?_, fun h ↦ ?_,
      fun h ↦ ?_⟩
  · have hc : 7 * (Real.pi : ℂ) ^ 2 / 180 = (-1 : ℂ) ^ (N + (m + 1) / 2) * (2 : ℂ) ^ (2 * m * N) *
        ∑ j ∈ Finset.Icc 0 (Nat.floor ((N : ℝ) + ((m : ℝ) + 1) / (2 * (m : ℝ)))),
          bernTermInt j := by
      linear_combination h - hdiff
    rw [hfl, show Finset.Icc (0 : ℕ) 2 = {0, 1, 2} by decide] at hc
    simp only [bernTermInt, m, N, α, β,
      Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton] at hc
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hc
    simp_rw [mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add Real.pi_pos, hexp2,
      Real.rpow_natCast, Complex.ofReal_pow] at hc
    have hc' := congrArg (· / (Real.pi : ℂ) ^ 2) hc
    field_simp [hpi2_ne] at hc'
    norm_num [bernoulli_zero, bernoulli_two, hB4, Nat.factorial] at hc'
  · have hc : 7 * (Real.pi : ℂ) ^ 2 / 180 = (-1 : ℂ) ^ (N + (m + 1) / 2) * (2 : ℂ) ^ (2 * m * N) *
        ∑ j ∈ Finset.Icc 0 (Nat.floor ((N : ℝ) + ((m : ℝ) + 1) / (2 * (m : ℝ)))),
          bernTermNat j := by
      linear_combination h - hdiff
    rw [hfl, show Finset.Icc (0 : ℕ) 2 = {0, 1, 2} by decide] at hc
    simp only [bernTermNat, m, N, α, β,
      Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton] at hc
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hc
    simp_rw [mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add Real.pi_pos, hexp2,
      Real.rpow_natCast, Complex.ofReal_pow] at hc
    have hc' := congrArg (· / (Real.pi : ℂ) ^ 2) hc
    field_simp [hpi2_ne] at hc'
    norm_num [bernoulli_zero, bernoulli_two, hB4, Nat.factorial] at hc'
  · have hc : 7 * (Real.pi : ℂ) ^ 2 / 180 = (-1 : ℂ) ^ (N + (m + 1) / 2) * (2 : ℂ) ^ (2 * m * N) *
        ∑ j ∈ Finset.Icc 0 N, bernTermNat j := by
      linear_combination h - hdiff
    simp only [bernTermNat, m, N, α, β, show Finset.Icc 0 1 = {0, 1} by decide,
      Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at hc
    simp only [Nat.cast_zero, Nat.cast_one] at hc
    simp_rw [mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add Real.pi_pos, hexp2,
      Real.rpow_natCast, Complex.ofReal_pow] at hc
    have hc' := congrArg (· / (Real.pi : ℂ) ^ 2) hc
    field_simp [hpi2_ne] at hc'
    norm_num [bernoulli_zero, bernoulli_two, hB4, Nat.factorial] at hc'

/-- Counterexample refuting the parameter condition `α * β ^ N = π ^ (N + 1)` in Remark 3.13
(`eq:Atul`, `main.tex:943–951`) at `m = 3, N = 1, α = 1, β = π^2`: `α * β ^ N = π ^ (N + 1)` holds
while `α * β ^ m ≠ π ^ (m + 1)`, and the identity fails under BOTH the printed `+` sign and the
repaired `-` sign on the Bernoulli sum. -/
theorem dixit_maji_rem_param_erratum :
    let m : ℕ := 3
    let N : ℕ := 1
    let α : ℝ := 1
    let β : ℝ := Real.pi ^ 2
    Odd m ∧ 0 < α ∧ 0 < β ∧ α * β ^ N = Real.pi ^ (N + 1) ∧
      α * β ^ m ≠ Real.pi ^ (m + 1) ∧ 1 ≤ N ∧
      ∀ s ∈ ({(1 : ℂ), -1} : Finset ℂ),
        ((α ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1)) : ℝ) : ℂ) ^ (-(N : ℤ)) *
            ((1 / 2 : ℂ) * riemannZeta (2 * (m : ℂ) * N + 1) +
              ∑' n : ℕ+, 1 / ((n : ℂ) ^ (2 * m * N + 1) *
                (Complex.exp ((((2 * (n : ℝ)) ^ m * α : ℝ) : ℂ)) - 1))) ≠
          dixitMajiAtulMain m N β +
            s * (-1 : ℂ) ^ (N + (m + 1) / 2) * (2 : ℂ) ^ (2 * m * N) *
              ∑ j ∈ Finset.Icc 0 N,
                (-1 : ℂ) ^ j * ((bernoulli (2 * j) : ℂ) / ((2 * j).factorial : ℂ)) *
                  ((bernoulli (2 * m * (N - j) + m + 1) : ℂ) /
                    ((2 * m * (N - j) + m + 1).factorial : ℂ)) *
                  ((α ^ ((2 * (j : ℝ)) / ((m : ℝ) + 1)) : ℝ) : ℂ) *
                  ((β ^ ((m : ℝ) + 2 * (m : ℝ) ^ 2 * ((N : ℝ) - j) / ((m : ℝ) + 1)) : ℝ) : ℂ) := by
  intro m N α β
  have h1 : α * β ^ N = Real.pi ^ (N + 1) := by dsimp [α, β, N]; ring
  have hne : α * β ^ m ≠ Real.pi ^ (m + 1) := by
    dsimp [α, β, m]
    rw [one_mul, ← pow_mul]
    intro heq
    have hpi4 : 0 < Real.pi ^ 4 := by positivity
    have hpi2 : Real.pi ^ 2 = 1 := by
      have : Real.pi ^ 4 * (Real.pi ^ 2 - 1) = 0 := by linear_combination heq
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hpi4.ne')
    nlinarith [Real.pi_gt_three]
  refine ⟨by decide, zero_lt_one, sq_pos_of_pos Real.pi_pos, h1, hne, le_rfl, fun s hs h ↦ ?_⟩
  have hz_le2 : ∀ p : ℕ, 2 ≤ p → (riemannZeta p).re < 3 := fun p hp ↦ by
    rw [pnat_zeta_real_eq_sc (by omega)]
    have hle : ∑' n : ℕ+, (1 : ℝ) / (n : ℝ) ^ p ≤ ∑' n : ℕ+, (1 : ℝ) / (n : ℝ) ^ 2 :=
      (summable_pnat_inv_pow_sc (by omega)).tsum_le_tsum
        (fun n ↦ one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (Nat.one_le_cast.mpr n.pos) hp))
        (summable_pnat_inv_pow_sc (by decide : 1 < 2))
    rw [← pnat_zeta_real_eq_sc (by decide : 1 < 2), Nat.cast_ofNat, riemannZeta_two] at hle
    have hpi2_re : (((Real.pi : ℂ) ^ 2 / 6).re) = Real.pi ^ 2 / 6 := by
      simp [← Complex.ofReal_pow]
    rw [hpi2_re] at hle
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hexp_sum : Summable (fun n : ℕ+ ↦
      1 / ((n : ℝ) ^ 7 * (Real.exp (8 * (n : ℝ) ^ 3) - 1))) := by
    refine Summable.of_nonneg_of_le (fun n ↦ by
      have : 1 < Real.exp (8 * (n : ℝ) ^ 3) := Real.one_lt_exp_iff.mpr (by positivity)
      positivity) (fun n ↦ ?_) (summable_pnat_inv_pow_sc (by decide : 1 < 7))
    have hge1 : (1 : ℝ) ≤ Real.exp (8 * (n : ℝ) ^ 3) - 1 := by
      have hlt : (8 : ℝ) * (n : ℝ) ^ 3 + 1 < Real.exp (8 * (n : ℝ) ^ 3) :=
        Real.add_one_lt_exp (by positivity)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (Nat.one_le_cast.mpr n.pos)
      linarith
    calc 1 / ((n : ℝ) ^ 7 * (Real.exp (8 * (n : ℝ) ^ 3) - 1))
        ≤ 1 / ((n : ℝ) ^ 7 * 1) := by gcongr
      _ = 1 / (n : ℝ) ^ 7 := by ring
  have hL_eq : (((α ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1)) : ℝ) : ℂ) ^ (-(N : ℤ)) *
      ((1 / 2 : ℂ) * riemannZeta (2 * (m : ℂ) * N + 1) +
        ∑' n : ℕ+, 1 / ((n : ℂ) ^ (2 * m * N + 1) *
          (Complex.exp ((((2 * (n : ℝ)) ^ m * α : ℝ) : ℂ)) - 1)))).re =
      (1 / 2 : ℝ) * (riemannZeta 7).re +
        ∑' n : ℕ+, 1 / ((n : ℝ) ^ 7 * (Real.exp (8 * (n : ℝ) ^ 3) - 1)) := by
    dsimp [m, N, α]
    simp only [Real.one_rpow, Complex.ofReal_one, one_zpow, one_mul, Nat.cast_one]
    have hsc : Summable (fun n : ℕ+ ↦
        ((1 / ((n : ℝ) ^ 7 * (Real.exp (8 * (n : ℝ) ^ 3) - 1)) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.summable hexp_sum
    have hts_c : (∑' n : ℕ+, 1 / ((n : ℂ) ^ 7 *
          (Complex.exp ((((2 * (n : ℝ)) ^ 3 * 1 : ℝ) : ℂ)) - 1))) =
        ∑' n : ℕ+, ((1 / ((n : ℝ) ^ 7 * (Real.exp (8 * (n : ℝ) ^ 3) - 1)) : ℝ) : ℂ) := by
      refine tsum_congr fun n ↦ ?_
      rw [mul_one, mul_pow, show (2 : ℝ) ^ 3 = 8 by norm_num, ← Complex.ofReal_exp]
      push_cast; rfl
    rw [show (2 : ℂ) * 3 * 1 + 1 = 7 by norm_num, hts_c,
      Complex.add_re, Complex.mul_re, show (1 / 2 : ℂ).re = 1 / 2 by norm_num,
      show (1 / 2 : ℂ).im = 0 by norm_num, zero_mul, sub_zero, Complex.re_tsum hsc]
    simp_rw [Complex.ofReal_re]
  have hLHS_pos : 0 < (((α ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1)) : ℝ) : ℂ) ^ (-(N : ℤ)) *
      ((1 / 2 : ℂ) * riemannZeta (2 * (m : ℂ) * N + 1) +
        ∑' n : ℕ+, 1 / ((n : ℂ) ^ (2 * m * N + 1) *
          (Complex.exp ((((2 * (n : ℝ)) ^ m * α : ℝ) : ℂ)) - 1)))).re := by
    rw [hL_eq]
    have hz7 : 1 < (riemannZeta 7).re := pnat_zeta_real_gt_one_sc (by decide : 1 < 7)
    have hnn : 0 ≤ ∑' n : ℕ+, 1 / ((n : ℝ) ^ 7 * (Real.exp (8 * (n : ℝ) ^ 3) - 1)) :=
      tsum_nonneg fun n ↦ by
        have : 1 < Real.exp (8 * (n : ℝ) ^ 3) := Real.one_lt_exp_iff.mpr (by positivity)
        positivity
    linarith
  have hLHS_lt : (((α ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1)) : ℝ) : ℂ) ^ (-(N : ℤ)) *
      ((1 / 2 : ℂ) * riemannZeta (2 * (m : ℂ) * N + 1) +
        ∑' n : ℕ+, 1 / ((n : ℂ) ^ (2 * m * N + 1) *
          (Complex.exp ((((2 * (n : ℝ)) ^ m * α : ℝ) : ℂ)) - 1)))).re < 3 := by
    have hsum_le : ∑' n : ℕ+, 1 / ((n : ℝ) ^ 7 * (Real.exp (8 * (n : ℝ) ^ 3) - 1)) ≤
        ∑' n : ℕ+, (1 / 8 : ℝ) * (1 / (n : ℝ) ^ 7) :=
      hexp_sum.tsum_le_tsum (fun n ↦ by
        have hlt : (8 : ℝ) * (n : ℝ) ^ 3 + 1 < Real.exp (8 * (n : ℝ) ^ 3) :=
          Real.add_one_lt_exp (by positivity)
        have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (Nat.one_le_cast.mpr n.pos)
        have hge8 : (8 : ℝ) ≤ Real.exp (8 * (n : ℝ) ^ 3) - 1 := by linarith
        calc 1 / ((n : ℝ) ^ 7 * (Real.exp (8 * (n : ℝ) ^ 3) - 1))
            ≤ 1 / ((n : ℝ) ^ 7 * 8) := by gcongr
          _ = (1 / 8 : ℝ) * (1 / (n : ℝ) ^ 7) := by ring)
        ((summable_pnat_inv_pow_sc (by decide : 1 < 7)).mul_left (1 / 8))
    rw [tsum_mul_left, ← pnat_zeta_real_eq_sc (by decide : 1 < 7), Nat.cast_ofNat] at hsum_le
    rw [hL_eq]
    have hz7_lt : (riemannZeta 7).re < 3 := by simpa using hz_le2 7 (by decide)
    linarith
  set T1 : ℂ := dixitMajiAtulMain m N β
  have hT1_norm : ‖T1‖ < 1 := by
    have hre_ge : ∀ (n : ℕ+) (j : ℤ), j ∈ Finset.Icc (-1 : ℤ) 1 →
        (4 : ℝ) ≤ ((((2 * (n : ℝ)) ^ (1 / (3 : ℝ)) * Real.pi ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) / (3 : ℂ))).re := fun n j hj ↦ by
      have hj' : j = -1 ∨ j = 0 ∨ j = 1 := by
        rw [Finset.mem_Icc] at hj; omega
      have hcos : (1 / 2 : ℝ) ≤
          (Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) / (3 : ℂ))).re := by
        rw [show Complex.I * (Real.pi : ℂ) * (j : ℂ) / (3 : ℂ) =
          (((j : ℝ) * (Real.pi / 3) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I_re]
        rcases hj' with rfl | rfl | rfl
        · rw [Int.cast_neg, Int.cast_one, neg_one_mul, Real.cos_neg, Real.cos_pi_div_three]
        · norm_num
        · rw [Int.cast_one, one_mul, Real.cos_pi_div_three]
      have hn_ge : (1 : ℝ) ≤ (2 * (n : ℝ)) ^ (1 / (3 : ℝ)) :=
        Real.one_le_rpow (by exact_mod_cast (by have := n.pos; omega : 1 ≤ 2 * (n : ℕ)))
          (by positivity)
      have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      rw [Complex.re_ofReal_mul]
      calc (4 : ℝ) ≤ 1 * 9 * (1 / 2 : ℝ) := by norm_num
        _ ≤ (2 * (n : ℝ)) ^ (1 / (3 : ℝ)) * Real.pi ^ 2 *
              (Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) / (3 : ℂ))).re := by gcongr
    have hexp_ge : ∀ (n : ℕ+) (j : ℤ), j ∈ Finset.Icc (-1 : ℤ) 1 →
        (4 : ℝ) ≤ ‖Complex.exp ((((2 * (n : ℝ)) ^ (1 / (3 : ℝ)) * Real.pi ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) / (3 : ℂ))) - 1‖ := fun n j hj ↦ by
      have h1 : (5 : ℝ) ≤ ‖Complex.exp ((((2 * (n : ℝ)) ^ (1 / (3 : ℝ)) * Real.pi ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) / (3 : ℂ)))‖ := by
        rw [Complex.norm_exp]
        exact (by linarith [Real.add_one_lt_exp (by norm_num : (4 : ℝ) ≠ 0)] :
          (5 : ℝ) ≤ Real.exp 4).trans (Real.exp_le_exp.mpr (hre_ge n j hj))
      linarith [norm_sub_norm_le
        (Complex.exp ((((2 * (n : ℝ)) ^ (1 / (3 : ℝ)) * Real.pi ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) / (3 : ℂ)))) 1,
        norm_one (α := ℂ)]
    have hj_bd : ∀ j ∈ Finset.Icc (-1 : ℤ) 1,
        ‖∑' n : ℕ+, 1 / ((n : ℂ) ^ 3 *
          (Complex.exp ((((2 * (n : ℝ)) ^ (1 / (3 : ℝ)) * Real.pi ^ 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) / (3 : ℂ))) - 1))‖ ≤
          (1 / 4 : ℝ) * (riemannZeta 3).re := fun j hj ↦ by
      have hp3 : Summable (fun n : ℕ+ ↦ (1 / 4 : ℝ) * ((1 : ℝ) / (n : ℝ) ^ 3)) :=
        (summable_pnat_inv_pow_sc (by decide : 1 < 3)).mul_left (1 / 4)
      have hle_n : ∀ n : ℕ+,
          ‖1 / ((n : ℂ) ^ 3 *
            (Complex.exp ((((2 * (n : ℝ)) ^ (1 / (3 : ℝ)) * Real.pi ^ 2 : ℝ) : ℂ) *
              Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) / (3 : ℂ))) - 1))‖ ≤
            (1 / 4 : ℝ) * ((1 : ℝ) / (n : ℝ) ^ 3) := fun n ↦ by
        rw [norm_div, norm_one, norm_mul, norm_pow, Complex.norm_natCast]
        have hd := hexp_ge n j hj
        calc 1 / ((n : ℝ) ^ 3 *
              ‖Complex.exp ((((2 * (n : ℝ)) ^ (1 / (3 : ℝ)) * Real.pi ^ 2 : ℝ) : ℂ) *
                Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) / (3 : ℂ))) - 1‖)
            ≤ 1 / ((n : ℝ) ^ 3 * 4) := by gcongr
          _ = (1 / 4 : ℝ) * ((1 : ℝ) / (n : ℝ) ^ 3) := by ring
      have hs : Summable (fun n : ℕ+ ↦
          ‖1 / ((n : ℂ) ^ 3 *
            (Complex.exp ((((2 * (n : ℝ)) ^ (1 / (3 : ℝ)) * Real.pi ^ 2 : ℝ) : ℂ) *
              Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) / (3 : ℂ))) - 1))‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_n hp3
      refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hle_n hp3).trans_eq ?_)
      rw [tsum_mul_left, ← pnat_zeta_real_eq_sc (by decide : 1 < 3)]
      norm_num
    have hsum_j_bd :
        ‖∑ j ∈ Finset.Icc (-1 : ℤ) 1, (-1 : ℂ) ^ j * ∑' n : ℕ+, 1 / ((n : ℂ) ^ 3 *
          (Complex.exp ((((2 * (n : ℝ)) ^ (1 / (3 : ℝ)) * Real.pi ^ 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) / (3 : ℂ))) - 1))‖ ≤
          (3 / 4 : ℝ) * (riemannZeta 3).re := by
      have hle : ∑ j ∈ Finset.Icc (-1 : ℤ) 1,
            ‖(-1 : ℂ) ^ j * ∑' n : ℕ+, 1 / ((n : ℂ) ^ 3 *
              (Complex.exp ((((2 * (n : ℝ)) ^ (1 / (3 : ℝ)) * Real.pi ^ 2 : ℝ) : ℂ) *
                Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) / (3 : ℂ))) - 1))‖ ≤
          ∑ _j ∈ Finset.Icc (-1 : ℤ) 1, (1 / 4 : ℝ) * (riemannZeta 3).re := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [norm_mul, show ‖(-1 : ℂ) ^ j‖ = 1 by simp, one_mul]
        exact hj_bd j hj
      refine (norm_sum_le _ _).trans (hle.trans_eq ?_)
      simp [Finset.sum_const, Int.card_Icc]; ring
    have hβ_pow : ((Real.pi ^ 2 : ℝ) ^ ((2 * (3 : ℝ)) / ((3 : ℝ) + 1))) = Real.pi ^ 3 := by
      rw [← Real.rpow_natCast Real.pi 2, ← Real.rpow_mul Real.pi_pos.le]
      norm_num
    have hT1_norm_pref :
        ‖(-((((Real.pi ^ 2 : ℝ) ^ ((2 * (3 : ℝ)) / ((3 : ℝ) + 1)) : ℝ) : ℂ))) ^ (-(1 : ℤ)) *
          ((2 : ℂ) ^ (2 * 1 * (3 - 1)) / (3 : ℂ))‖ ≤ 16 / 81 := by
      rw [hβ_pow, norm_mul, norm_zpow, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg Real.pi_pos.le 3), norm_div, norm_pow, Complex.norm_ofNat]
      have hpi3 : (27 : ℝ) ≤ Real.pi ^ 3 := by
        have hpi2 : 9 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
        nlinarith [Real.pi_gt_three]
      rw [zpow_neg_one, show (2 : ℝ) ^ (2 * 1 * (3 - 1)) = 16 by norm_num,
        show ‖(3 : ℂ)‖ = 3 by norm_num]
      norm_num
      calc (Real.pi ^ 3)⁻¹ * (16 / 3) ≤ (27 : ℝ)⁻¹ * (16 / 3) := by gcongr
        _ = 16 / 81 := by norm_num
    have hz3_nonneg : 0 ≤ (riemannZeta 3).re :=
      (zero_lt_one.trans (pnat_zeta_real_gt_one_sc (by decide : 1 < 3))).le
    have hz3_norm : ‖riemannZeta 3‖ = (riemannZeta 3).re := by
      have hz_eq : riemannZeta 3 = (((riemannZeta 3).re : ℝ) : ℂ) := by
        have hr3 : (riemannZeta 3).re = ∑' n : ℕ+, (1 : ℝ) / (n : ℝ) ^ 3 := by
          simpa using pnat_zeta_real_eq_sc (by decide : 1 < 3)
        have hcast : ∑' n : ℕ+, (((1 : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ) =
            ∑' n : ℕ+, (1 : ℂ) / (n : ℂ) ^ 3 := tsum_congr fun n ↦ by push_cast; rfl
        rw [hr3, Complex.ofReal_tsum, hcast,
          tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ 3),
          zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num : 1 < (3 : ℂ).re)]
        exact tsum_congr fun n ↦ by simp [Nat.cast_add_one]
      nth_rw 1 [hz_eq]
      rw [Complex.norm_real, Real.norm_of_nonneg hz3_nonneg]
    have hz3_lt : (riemannZeta 3).re < 3 := hz_le2 3 (by decide)
    have hT1_in :
        ‖(1 / 2 : ℂ) * riemannZeta 3 + (-1 : ℂ) ^ ((3 + 3) / 2) *
          ∑ j ∈ Finset.Icc (-1 : ℤ) 1, (-1 : ℂ) ^ j * ∑' n : ℕ+, 1 / ((n : ℂ) ^ 3 *
            (Complex.exp ((((2 * (n : ℝ)) ^ (1 / (3 : ℝ)) * Real.pi ^ 2 : ℝ) : ℂ) *
              Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) / (3 : ℂ))) - 1))‖ ≤
          (5 / 4 : ℝ) * (riemannZeta 3).re := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, hz3_norm,
        norm_mul, show ‖(-1 : ℂ) ^ ((3 + 3) / 2)‖ = 1 by simp, one_mul]
      linarith
    have hT1_rew : T1 =
        (-((((Real.pi ^ 2 : ℝ) ^ ((2 * (3 : ℝ)) / ((3 : ℝ) + 1)) : ℝ) : ℂ))) ^ (-(1 : ℤ)) *
          ((2 : ℂ) ^ (2 * 1 * (3 - 1)) / (3 : ℂ)) *
          ((1 / 2 : ℂ) * riemannZeta 3 + (-1 : ℂ) ^ ((3 + 3) / 2) *
            ∑ j ∈ Finset.Icc (-1 : ℤ) 1, (-1 : ℂ) ^ j * ∑' n : ℕ+, 1 / ((n : ℂ) ^ 3 *
              (Complex.exp ((((2 * (n : ℝ)) ^ (1 / (3 : ℝ)) * Real.pi ^ 2 : ℝ) : ℂ) *
                Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) / (3 : ℂ))) - 1))) := by
      dsimp [T1, dixitMajiAtulMain, m, N, β]
      norm_num
    rw [hT1_rew, norm_mul]
    calc ‖(-((((Real.pi ^ 2 : ℝ) ^ ((2 * (3 : ℝ)) / ((3 : ℝ) + 1)) : ℝ) : ℂ))) ^ (-(1 : ℤ)) *
            ((2 : ℂ) ^ (2 * 1 * (3 - 1)) / (3 : ℂ))‖ *
          ‖(1 / 2 : ℂ) * riemannZeta 3 + (-1 : ℂ) ^ ((3 + 3) / 2) *
            ∑ j ∈ Finset.Icc (-1 : ℤ) 1, (-1 : ℂ) ^ j * ∑' n : ℕ+, 1 / ((n : ℂ) ^ 3 *
              (Complex.exp ((((2 * (n : ℝ)) ^ (1 / (3 : ℝ)) * Real.pi ^ 2 : ℝ) : ℂ) *
                Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) / (3 : ℂ))) - 1))‖
        ≤ (16 / 81 : ℝ) * ((5 / 4 : ℝ) * (riemannZeta 3).re) :=
          mul_le_mul hT1_norm_pref hT1_in (norm_nonneg _) (by positivity)
      _ < (16 / 81 : ℝ) * ((5 / 4 : ℝ) * 3) := by gcongr
      _ = 20 / 27 := by norm_num
      _ < 1 := by norm_num
  have hT1_re_abs : |T1.re| < 1 :=
    (Complex.abs_re_le_norm T1).trans_lt hT1_norm
  set B : ℂ := (2 : ℂ) ^ (2 * m * N) *
    ∑ j ∈ Finset.Icc 0 N,
      (-1 : ℂ) ^ j * ((bernoulli (2 * j) : ℂ) / ((2 * j).factorial : ℂ)) *
        ((bernoulli (2 * m * (N - j) + m + 1) : ℂ) /
          ((2 * m * (N - j) + m + 1).factorial : ℂ)) *
        ((α ^ ((2 * (j : ℝ)) / ((m : ℝ) + 1)) : ℝ) : ℂ) *
        ((β ^ ((m : ℝ) + 2 * (m : ℝ) ^ 2 * ((N : ℝ) - j) / ((m : ℝ) + 1)) : ℝ) : ℂ)
  have hB_gt : 5 < B.re := by
    dsimp [B, m, N, α, β]
    rw [show Finset.Icc 0 1 = {0, 1} by decide, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1),
      mul_add, Complex.add_re]
    have ht0_pos : 0 < ((2 : ℂ) ^ (2 * 3 * 1) *
        ((-1 : ℂ) ^ 0 * ((bernoulli (2 * 0) : ℂ) / ((2 * 0).factorial : ℂ)) *
          ((bernoulli (2 * 3 * (1 - 0) + 3 + 1) : ℂ) /
            ((2 * 3 * (1 - 0) + 3 + 1).factorial : ℂ)) *
          (((1 : ℝ) ^ ((2 * ((0 : ℕ) : ℝ)) / ((3 : ℝ) + 1)) : ℝ) : ℂ) *
          (((Real.pi ^ 2 : ℝ) ^ ((3 : ℝ) + 2 * (3 : ℝ) ^ 2 * ((1 : ℝ) - 0) /
            ((3 : ℝ) + 1)) : ℝ) : ℂ))).re := by
      have heq : (2 : ℂ) ^ (2 * 3 * 1) *
          ((-1 : ℂ) ^ 0 * ((bernoulli (2 * 0) : ℂ) / ((2 * 0).factorial : ℂ)) *
            ((bernoulli (2 * 3 * (1 - 0) + 3 + 1) : ℂ) /
              ((2 * 3 * (1 - 0) + 3 + 1).factorial : ℂ)) *
            (((1 : ℝ) ^ ((2 * ((0 : ℕ) : ℝ)) / ((3 : ℝ) + 1)) : ℝ) : ℂ) *
            (((Real.pi ^ 2 : ℝ) ^ ((3 : ℝ) + 2 * (3 : ℝ) ^ 2 * ((1 : ℝ) - 0) /
              ((3 : ℝ) + 1)) : ℝ) : ℂ)) =
          (((64 : ℝ) * ((bernoulli 10 : ℝ) / ((10 : ℕ).factorial : ℝ)) *
            (Real.pi ^ 2) ^ ((3 : ℝ) + 2 * (3 : ℝ) ^ 2 * 1 / ((3 : ℝ) + 1)) : ℝ) : ℂ) := by
        simp only [Nat.cast_zero, mul_zero, Nat.sub_zero, pow_zero, one_mul,
          bernoulli_zero, Nat.factorial_zero, Nat.cast_one, div_one, Real.rpow_zero,
          Complex.ofReal_one, mul_one, zero_div, sub_zero]
        rw [show 2 * 3 * 1 + 3 + 1 = 10 by decide]
        push_cast; norm_num; ring
      rw [heq, Complex.ofReal_re]
      exact mul_pos (mul_pos (by norm_num) (div_pos bernoulli_ten_pos (by positivity)))
        (Real.rpow_pos_of_pos (sq_pos_of_pos Real.pi_pos) _)
    have ht1_eq : ((2 : ℂ) ^ (2 * 3 * 1) *
        ((-1 : ℂ) ^ 1 * ((bernoulli (2 * 1) : ℂ) / ((2 * 1).factorial : ℂ)) *
          ((bernoulli (2 * 3 * (1 - 1) + 3 + 1) : ℂ) /
            ((2 * 3 * (1 - 1) + 3 + 1).factorial : ℂ)) *
          (((1 : ℝ) ^ ((2 * ((1 : ℕ) : ℝ)) / ((3 : ℝ) + 1)) : ℝ) : ℂ) *
          (((Real.pi ^ 2 : ℝ) ^ ((3 : ℝ) + 2 * (3 : ℝ) ^ 2 * ((1 : ℝ) - 1) /
            ((3 : ℝ) + 1)) : ℝ) : ℂ))).re = Real.pi ^ 6 / 135 := by
      have hB4 : (bernoulli 4 : ℂ) = (-1 / 30 : ℂ) := by
        exact_mod_cast (by rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1),
          bernoulli'_four]; norm_num : (bernoulli 4 : ℝ) = -1 / 30)
      have heq : (2 : ℂ) ^ (2 * 3 * 1) *
          ((-1 : ℂ) ^ 1 * ((bernoulli (2 * 1) : ℂ) / ((2 * 1).factorial : ℂ)) *
            ((bernoulli (2 * 3 * (1 - 1) + 3 + 1) : ℂ) /
              ((2 * 3 * (1 - 1) + 3 + 1).factorial : ℂ)) *
            (((1 : ℝ) ^ ((2 * ((1 : ℕ) : ℝ)) / ((3 : ℝ) + 1)) : ℝ) : ℂ) *
            (((Real.pi ^ 2 : ℝ) ^ ((3 : ℝ) + 2 * (3 : ℝ) ^ 2 * ((1 : ℝ) - 1) /
              ((3 : ℝ) + 1)) : ℝ) : ℂ)) =
          (((Real.pi ^ 6 / 135 : ℝ) : ℂ)) := by
        simp only [Nat.cast_one, sub_self, mul_zero, mul_one, pow_one, bernoulli_two,
          Real.one_rpow, Complex.ofReal_one, zero_div, add_zero, Real.rpow_ofNat]
        rw [show 2 * 3 * 0 + 3 + 1 = 4 by rfl, hB4]
        push_cast; norm_num [Nat.factorial]; ring
      rw [heq, Complex.ofReal_re]
    have hpi6 : (729 : ℝ) ≤ Real.pi ^ 6 := by
      have hpi2 : 9 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have hpi4 : 81 ≤ Real.pi ^ 4 := by nlinarith
      nlinarith
    linarith
  have hsign_B : (s * (-1 : ℂ) ^ (N + (m + 1) / 2) * B).re = -s.re * B.re := by
    have hpow : (-1 : ℂ) ^ (N + (m + 1) / 2) = -1 := by norm_num [m, N]
    rw [hpow, mul_neg_one]
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · simp
    · rw [Finset.mem_singleton] at hs'; subst hs'; simp
  have hRHS_re := congrArg Complex.re h
  rw [mul_assoc (s * (-1 : ℂ) ^ (N + (m + 1) / 2))] at hRHS_re
  change _ = (T1 + s * (-1 : ℂ) ^ (N + (m + 1) / 2) * B).re at hRHS_re
  rw [Complex.add_re, hsign_B] at hRHS_re
  obtain ⟨hT1_lo, hT1_hi⟩ := abs_lt.mp hT1_re_abs
  rcases Finset.mem_insert.mp hs with rfl | hs'
  · rw [show -(1 : ℂ).re * B.re = -B.re by simp] at hRHS_re
    linarith
  · rw [Finset.mem_singleton] at hs'; subst hs'
    rw [show -(-1 : ℂ).re * B.re = B.re by simp] at hRHS_re
    linarith

/-! ### 6. Proposition 3.14 (`Atul_Herglotz`, `main.tex:958–961`) -/

/-- Counterexample to Proposition 3.14 (`main.tex:958–961`, which writes `ζ(2m - 2k - 1)` instead of
`ζ(2m - 2k + 1)`): first, for `m = 2` and `k = 1`, `ζ(2m - 2k - 1) = ζ(1)` hits the simple pole
of `riemannZeta`; second, for ANY finite replacement `c : ℂ` assigned to `ζ(1)`, the source formula
cannot hold simultaneously at `(m = 2, α = 2π, β = 2π)` (which forces `c = ζ(3)`) and at
`(m = 3, α = 2π, β = 2π)` (which forces `ζ(5) * c = ζ(3)^2`), since `ζ(3) ≠ ζ(5)`. (Repaired in
`dixit_gupta_kumar_herglotz`.) -/
theorem herglotz_prop_erratum :
    (∀ z : ℂ, ¬ Tendsto riemannZeta (𝓝[≠] 1) (𝓝 z)) ∧
    (∀ c : ℂ,
      let α : ℂ := 2 * Real.pi
      let β : ℂ := 2 * Real.pi
      let lhs (m : ℕ) : ℂ :=
        (-β) ^ (-(m : ℤ)) * (2 * (Real.eulerMascheroniConstant : ℂ) * riemannZeta (2 * m + 1) +
          ∑' n : ℕ+, 1 / (n : ℂ) ^ (2 * m + 1) *
            (Complex.digamma (Complex.I * n * β / (2 * Real.pi)) +
              Complex.digamma (-Complex.I * n * β / (2 * Real.pi)))) +
        α ^ (-(m : ℤ)) * (2 * (Real.eulerMascheroniConstant : ℂ) * riemannZeta (2 * m + 1) +
          ∑' n : ℕ+, 1 / (n : ℂ) ^ (2 * m + 1) *
            (Complex.digamma (Complex.I * n * α / (2 * Real.pi)) +
              Complex.digamma (-Complex.I * n * α / (2 * Real.pi))))
      let rhs (m : ℕ) : ℂ :=
        -2 * ∑ k ∈ Finset.Icc 1 (m - 1), (-1 : ℂ) ^ k * riemannZeta (2 * k + 1) *
          (if 2 * m - 2 * k - 1 = 1 then c else riemannZeta (2 * m - 2 * k - 1)) *
          α ^ ((k : ℤ) - m) * β ^ (-(k : ℤ))
      ¬ (lhs 2 = rhs 2 ∧ lhs 3 = rhs 3)) := by
  refine ⟨riemannZeta_no_limit_at_one_sc, ?_⟩
  intro c α β lhs rhs ⟨h2, h3⟩
  have hα : 0 < α.re := by simp [α, Real.pi_pos]
  have hβ : 0 < β.re := by simp [β, Real.pi_pos]
  have hαβ : α * β = 4 * (Real.pi : ℂ) ^ 2 := by dsimp [α, β]; ring
  have ht2 := dixit_gupta_kumar_herglotz hα hβ hαβ (m := 2) (by decide)
  have ht3 := dixit_gupta_kumar_herglotz hα hβ hαβ (m := 3) (by decide)
  have h2_eq : -2 * ∑ k ∈ Finset.Icc (1 : ℕ) 1, (-1 : ℂ) ^ k * riemannZeta (2 * (k : ℂ) + 1) *
      riemannZeta (2 * (2 : ℂ) - 2 * (k : ℂ) + 1) * α ^ ((k : ℤ) - 2) * β ^ (-(k : ℤ)) =
      rhs 2 := by
    have ht2' : lhs 2 = -2 * ∑ k ∈ Finset.Icc (1 : ℕ) (2 - 1), (-1 : ℂ) ^ k *
        riemannZeta (2 * (k : ℂ) + 1) * riemannZeta (2 * (2 : ℂ) - 2 * (k : ℂ) + 1) *
        α ^ ((k : ℤ) - 2) * β ^ (-(k : ℤ)) := ht2
    rw [← ht2', h2]
  have h3_eq : -2 * ∑ k ∈ Finset.Icc (1 : ℕ) 2, (-1 : ℂ) ^ k * riemannZeta (2 * (k : ℂ) + 1) *
      riemannZeta (2 * (3 : ℂ) - 2 * (k : ℂ) + 1) * α ^ ((k : ℤ) - 3) * β ^ (-(k : ℤ)) =
      rhs 3 := by
    have ht3' : lhs 3 = -2 * ∑ k ∈ Finset.Icc (1 : ℕ) (3 - 1), (-1 : ℂ) ^ k *
        riemannZeta (2 * (k : ℂ) + 1) * riemannZeta (2 * (3 : ℂ) - 2 * (k : ℂ) + 1) *
        α ^ ((k : ℤ) - 3) * β ^ (-(k : ℤ)) := ht3
    rw [← ht3', h3]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  simp only [Finset.Icc_self, Finset.sum_singleton, rhs,
    show Finset.Icc (1 : ℕ) (3 - 1) = {1, 2} by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Nat.cast_one, Nat.cast_ofNat,
    ite_true] at h2_eq h3_eq
  rw [show (2 : ℂ) * 1 + 1 = 3 by norm_num, show (2 : ℂ) * 2 - 2 * 1 + 1 = 3 by norm_num,
    show (1 : ℤ) - 2 = -1 by rfl] at h2_eq
  rw [show (2 : ℂ) * 1 + 1 = 3 by norm_num, show (2 : ℂ) * 2 + 1 = 5 by norm_num,
    show (2 : ℂ) * 3 - 2 * 1 + 1 = 5 by norm_num,
    show (2 : ℂ) * 3 - 2 * 2 + 1 = 3 by norm_num,
    show (1 : ℤ) - 3 = -2 by rfl, show (2 : ℤ) - 3 = -1 by rfl,
    show (2 : ℂ) * 3 - 2 * 1 - 1 = 3 by norm_num] at h3_eq
  simp only [eq_false (by decide : ¬ (2 * 3 - 2 * 1 - 1 = 1)), ite_false] at h3_eq
  have hz3_ne : riemannZeta 3 ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  have hc_val : c = riemannZeta 3 := by
    have h2' : 2 * (riemannZeta 3 * riemannZeta 3) * α⁻¹ * β⁻¹ =
        2 * (riemannZeta 3 * c) * α⁻¹ * β⁻¹ := by
      rw [pow_one, zpow_neg_one] at h2_eq
      linear_combination h2_eq
    have ha : (α : ℂ)⁻¹ ≠ 0 := inv_ne_zero hpi
    have hb : (β : ℂ)⁻¹ ≠ 0 := inv_ne_zero hpi
    have h'' := mul_right_cancel₀ hb (mul_right_cancel₀ ha h2')
    have h''' : riemannZeta 3 * riemannZeta 3 = riemannZeta 3 * c := by
      linear_combination h'' / 2
    exact (mul_left_cancel₀ hz3_ne h''').symm
  rw [hc_val] at h3_eq
  have hpow : ∀ k : ℤ, α ^ (k - 3) * β ^ (-k) = (2 * (Real.pi : ℂ)) ^ (-3 : ℤ) := fun k ↦ by
    dsimp [α, β]; rw [← zpow_add₀ hpi]; congr 1; ring
  have ha1 : α ^ (-2 : ℤ) * β ^ (-(1 : ℤ)) = (2 * (Real.pi : ℂ)) ^ (-3 : ℤ) := hpow 1
  have ha2 : α ^ (-1 : ℤ) * β ^ (-(2 : ℤ)) = (2 * (Real.pi : ℂ)) ^ (-3 : ℤ) := hpow 2
  have hp3 : (2 * (Real.pi : ℂ)) ^ (-3 : ℤ) ≠ 0 := zpow_ne_zero _ hpi
  have hdiff : 2 * (riemannZeta 3 * (riemannZeta 3 - riemannZeta 5)) *
      (2 * (Real.pi : ℂ)) ^ (-3 : ℤ) = 0 := by
    rw [pow_one, show (-1 : ℂ) ^ 2 = 1 by norm_num] at h3_eq
    simp only [mul_assoc] at h3_eq
    rw [ha1, ha2] at h3_eq
    linear_combination -h3_eq
  have hz35 : riemannZeta 3 = riemannZeta 5 := by
    have h1 := (mul_eq_zero.mp hdiff).resolve_right hp3
    have h2' : riemannZeta 3 * (riemannZeta 3 - riemannZeta 5) = 0 := by linear_combination h1 / 2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2').resolve_left hz3_ne)
  have hgt : (riemannZeta 5).re < (riemannZeta 3).re := by
    rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, show (5 : ℂ) = ((5 : ℕ) : ℂ) by norm_num,
      pnat_zeta_real_eq_sc (by decide : 1 < 3), pnat_zeta_real_eq_sc (by decide : 1 < 5)]
    exact (summable_pnat_inv_pow_sc (by decide : 1 < 5)).tsum_lt_tsum (i := (2 : ℕ+))
      (fun n ↦ one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (Nat.one_le_cast.mpr n.pos) (by decide : 3 ≤ 5)))
      (by norm_num) (summable_pnat_inv_pow_sc (by decide : 1 < 3))
  exact hgt.ne' (congrArg Complex.re hz35)

end Papers.arxiv_2107_06457
