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

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2107_06457.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.PNat.Equiv
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ZetaValues
import Papers.arxiv_2107_06457.BernoulliEuler
import Papers.arxiv_2107_06457.BernoulliFourier
import Papers.arxiv_2107_06457.RamanujanIdentities

/-!
# Formal Counterexamples (Sections 1–3.1.2) for `arXiv:2107.06457`

Formalizes genuine-carrier disproofs (without relying on Lean's totalized pole or divergent-sum
values) for the Sections 1–3.1.2 discrepancies in `main.tex`
(Berndt–Straub `coth`, Lerch `eq1.1`, Dedekind eta log sign, divisor `2n-1` typos, `Prop 2.1`,
`Thm 3.1` ratio form, Oberhettinger `(1.53)` and `ψ_x(z)` at `y = 0`, `Thm 3.2`, and `Cor 3.3`),
pairing each with its repaired counterpart. See `ErrataSpecialCases.lean` for Sections 3.1.3–3.5.
All results hold under standard Lean axioms.
-/

open Complex Filter Topology
open scoped ArithmeticFunction.sigma BigOperators Real

public section

namespace Papers.arxiv_2107_06457

private lemma summable_pnat_inv_pow {p : ℕ} (hp : 1 < p) :
    Summable (fun n : ℕ+ ↦ (1 : ℝ) / (n : ℝ) ^ p) :=
  ((Real.summable_nat_pow_inv.mpr hp).comp_injective PNat.coe_injective).congr fun _ ↦
    (one_div _).symm

private lemma pnat_zeta_real_eq {p : ℕ} (hp : 1 < p) :
    (riemannZeta p).re = ∑' n : ℕ+, (1 : ℝ) / (n : ℝ) ^ p := by
  have hz : riemannZeta p = ∑' n : ℕ+, (1 : ℂ) / (n : ℂ) ^ p := by
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ p),
      zeta_eq_tsum_one_div_nat_add_one_cpow (by exact_mod_cast hp : 1 < ((p : ℂ)).re)]
    exact tsum_congr fun _ ↦ by simp [cpow_natCast, Nat.cast_add_one]
  have hsum := summable_pnat_inv_pow hp
  have hsumC : Summable (fun n : ℕ+ ↦ (1 : ℂ) / (n : ℂ) ^ p) :=
    (Complex.ofRealCLM.summable hsum).congr fun _ ↦ by simp [Complex.ofRealCLM_apply]
  rw [hz, Complex.re_tsum hsumC]
  exact tsum_congr fun n ↦ by
    have : ((1 : ℂ) / (n : ℂ) ^ p) = (((1 : ℝ) / (n : ℝ) ^ p : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]

private lemma pnat_zeta_real_gt_one {p : ℕ} (hp : 1 < p) : 1 < (riemannZeta p).re := by
  rw [pnat_zeta_real_eq hp]
  have hle : (1 : ℝ) / ((1 : ℕ+) : ℝ) ^ p + (1 : ℝ) / ((2 : ℕ+) : ℝ) ^ p ≤
      ∑' n : ℕ+, (1 : ℝ) / (n : ℝ) ^ p := by
    have hs := (summable_pnat_inv_pow hp).sum_le_tsum ({(1 : ℕ+), (2 : ℕ+)} : Finset ℕ+)
      (fun _ _ ↦ by positivity)
    rwa [Finset.sum_pair (by decide)] at hs
  rw [show ((1 : ℕ+) : ℝ) = 1 by norm_num, one_pow, div_one,
    show ((2 : ℕ+) : ℝ) = 2 by norm_num] at hle
  linarith [show (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ p by positivity]

private lemma riemannZeta_no_limit_at_one :
    ∀ z : ℂ, ¬ Tendsto riemannZeta (𝓝[≠] 1) (𝓝 z) := by
  intro z hz
  have h0 : Tendsto (fun s : ℂ ↦ (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 ((1 - 1) * z)) :=
    (((continuous_id.sub continuous_const).tendsto' 1 (1 - 1) rfl).mono_left
      nhdsWithin_le_nhds).mul hz
  rw [sub_self, zero_mul] at h0
  exact zero_ne_one (tendsto_nhds_unique h0 riemannZeta_residue_one)

/-! ### 1. Lerch's identity (`eq1.1`, `main.tex:223–227`) -/

/-- At `n = 0` in `eq1.1` (`main.tex:223–227`), `ζ(1)` is a simple pole (the harmonic series
diverges and `riemannZeta` has no finite limit as `s → 1`), whereas the exponential series on the
right-hand side converges. -/
theorem lerch_eq1_pole_at_zero :
    (¬ Summable (fun m : ℕ+ ↦ (1 : ℝ) / (m : ℝ))) ∧
      (∀ z : ℂ, ¬ Tendsto riemannZeta (𝓝[≠] 1) (𝓝 z)) ∧
      Summable (fun m : ℕ+ ↦
        (1 : ℂ) / ((m : ℂ) * (Complex.exp (2 * (Real.pi : ℂ) * m) - 1))) := by
  refine ⟨?_, riemannZeta_no_limit_at_one, ?_⟩
  · intro hsum
    have hnat : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
      have h' : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) :=
        (Equiv.pnatEquivNat.symm.summable_iff.mpr hsum).congr fun n ↦ by
          simp [Equiv.pnatEquivNat_symm_apply, one_div]
      exact (summable_nat_add_iff 1).mp h'
    exact Real.not_summable_natCast_inv hnat
  · have hq : 0 < Real.exp (2 * Real.pi) - 1 := by
      rw [sub_pos, Real.one_lt_exp_iff]; positivity
    refine Summable.of_norm_bounded ((summable_pnat_inv_pow (by decide : 1 < 2)).mul_left
      (Real.exp (2 * Real.pi) - 1)⁻¹) fun m ↦ ?_
    have hexp_ge : Real.exp (2 * Real.pi * m) - 1 ≥ (m : ℝ) * (Real.exp (2 * Real.pi) - 1) := by
      have h2 : (-2 : ℝ) ≤ Real.exp (2 * Real.pi) - 1 := by linarith
      have h1 : (Real.exp (2 * Real.pi)) ^ (m : ℕ) ≥
          1 + (m : ℝ) * (Real.exp (2 * Real.pi) - 1) := by
        simpa [add_sub_cancel] using one_add_mul_le_pow h2 (m : ℕ)
      rw [← Real.exp_nat_mul, mul_comm (m : ℝ)] at h1; linarith
    have hnorm : Real.exp (2 * Real.pi * m) - 1 ≤
        ‖Complex.exp (2 * (Real.pi : ℂ) * m) - 1‖ := by
      have hre : ‖Complex.exp (2 * (Real.pi : ℂ) * m)‖ = Real.exp (2 * Real.pi * m) := by
        rw [Complex.norm_exp]; congr 1
        simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      linarith [norm_sub_norm_le (Complex.exp (2 * (Real.pi : ℂ) * m)) 1,
        norm_one (α := ℂ)]
    rw [norm_div, norm_one, norm_mul, Complex.norm_natCast]
    have hm_pos : (0 : ℝ) < m := by positivity
    have hden_ge : (m : ℝ) ^ 2 * (Real.exp (2 * Real.pi) - 1) ≤
        (m : ℝ) * ‖Complex.exp (2 * (Real.pi : ℂ) * m) - 1‖ := by
      calc (m : ℝ) ^ 2 * (Real.exp (2 * Real.pi) - 1)
          = (m : ℝ) * ((m : ℝ) * (Real.exp (2 * Real.pi) - 1)) := by ring
        _ ≤ (m : ℝ) * ‖Complex.exp (2 * (Real.pi : ℂ) * m) - 1‖ :=
            mul_le_mul_of_nonneg_left (hexp_ge.trans hnorm) hm_pos.le
    calc 1 / ((m : ℝ) * ‖Complex.exp (2 * (Real.pi : ℂ) * m) - 1‖)
        ≤ 1 / ((m : ℝ) ^ 2 * (Real.exp (2 * Real.pi) - 1)) :=
          one_div_le_one_div_of_le (by positivity) hden_ge
      _ = (Real.exp (2 * Real.pi) - 1)⁻¹ * (1 / (m : ℝ) ^ 2) := by
          field_simp [hm_pos.ne', hq.ne']

/-- Counterexample to `eq1.1` (`main.tex:223–227`) at even `n = 2` (pole-free): the left-hand
side satisfies `Re(ζ(5)) > 1`, while the Bernoulli sum vanishes identically and the right-hand
side has real part `≤ 0`. (Repaired for `Odd n` in `lerch_odd_zeta`.) -/
theorem lerch_eq1_even_counterexample :
    let n : ℕ := 2
    riemannZeta (2 * (n : ℂ) + 1) ≠
      (Real.pi : ℂ) * (2 * (Real.pi : ℂ)) ^ (2 * n) *
        ∑ k ∈ Finset.range (n + 2), (-1 : ℂ) ^ ((k : ℤ) - 1) * (bernoulli (2 * k) : ℂ) *
          (bernoulli (2 * n + 2 - 2 * k) : ℂ) /
          (((2 * k).factorial : ℂ) * ((2 * n + 2 - 2 * k).factorial : ℂ)) -
      2 * ∑' m : ℕ+, 1 / ((m : ℂ) ^ (2 * n + 1) * (Complex.exp (2 * (Real.pi : ℂ) * m) - 1)) := by
  intro n h
  have hsum_zero : ∑ k ∈ Finset.range 4, (-1 : ℂ) ^ ((k : ℤ) - 1) * (bernoulli (2 * k) : ℂ) *
      (bernoulli (6 - 2 * k) : ℂ) /
      (((2 * k).factorial : ℂ) * ((6 - 2 * k).factorial : ℂ)) = 0 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [bernoulli_zero, bernoulli_two, Nat.factorial]; ring
  have h5_re : 1 < (riemannZeta 5).re := by
    simpa using pnat_zeta_real_gt_one (p := 5) (by decide)
  have htsum_re : (∑' m : ℕ+,
      1 / ((m : ℂ) ^ 5 * (Complex.exp (2 * (Real.pi : ℂ) * m) - 1))).re =
      ∑' m : ℕ+, 1 / ((m : ℝ) ^ 5 * (Real.exp (2 * Real.pi * m) - 1)) := by
    have he1 : 0 < Real.exp (2 * Real.pi) - 1 := by
      rw [sub_pos, Real.one_lt_exp_iff]; positivity
    have hsum_r : Summable (fun m : ℕ+ ↦
        1 / ((m : ℝ) ^ 5 * (Real.exp (2 * Real.pi * m) - 1))) := by
      refine Summable.of_nonneg_of_le (fun m ↦ by
        have : 1 < Real.exp (2 * Real.pi * m) := Real.one_lt_exp_iff.mpr (by positivity)
        positivity) (fun m ↦ ?_) ((summable_pnat_inv_pow (by decide : 1 < 5)).mul_left
          (Real.exp (2 * Real.pi) - 1)⁻¹)
      have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr m.pos
      have hexp : Real.exp (2 * Real.pi) - 1 ≤ Real.exp (2 * Real.pi * m) - 1 := by
        have := Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos] : 2 * Real.pi ≤ 2 * Real.pi * m)
        linarith
      calc 1 / ((m : ℝ) ^ 5 * (Real.exp (2 * Real.pi * m) - 1))
          ≤ 1 / ((m : ℝ) ^ 5 * (Real.exp (2 * Real.pi) - 1)) :=
            one_div_le_one_div_of_le (by positivity)
              (mul_le_mul_of_nonneg_left hexp (by positivity))
        _ = (Real.exp (2 * Real.pi) - 1)⁻¹ * (1 / (m : ℝ) ^ 5) := by
            field_simp [he1.ne', (by positivity : (0 : ℝ) < m).ne']
    have hsum_c : Summable (fun m : ℕ+ ↦
        (1 / ((m : ℂ) ^ 5 * (Complex.exp (2 * (Real.pi : ℂ) * m) - 1)))) :=
      (Complex.ofRealCLM.summable hsum_r).congr fun m ↦ by
        simp [Complex.ofRealCLM_apply, Complex.ofReal_exp]
    rw [Complex.re_tsum hsum_c]
    exact tsum_congr fun m ↦ by
      have hreal : (1 : ℂ) / ((m : ℂ) ^ 5 * (Complex.exp (2 * (Real.pi : ℂ) * m) - 1)) =
          ((1 / ((m : ℝ) ^ 5 * (Real.exp (2 * Real.pi * m) - 1)) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hreal, Complex.ofReal_re]
  have hB0 : (Real.pi : ℂ) * (2 * (Real.pi : ℂ)) ^ (2 * n) *
      ∑ k ∈ Finset.range (n + 2), (-1 : ℂ) ^ ((k : ℤ) - 1) * (bernoulli (2 * k) : ℂ) *
        (bernoulli (2 * n + 2 - 2 * k) : ℂ) /
        (((2 * k).factorial : ℂ) * ((2 * n + 2 - 2 * k).factorial : ℂ)) = 0 := by
    dsimp [n]
    rw [hsum_zero, mul_zero]
  rw [hB0, zero_sub] at h
  have hre := congrArg Complex.re h
  dsimp only [n] at hre
  rw [show (2 : ℂ) * ↑(2 : ℕ) + 1 = 5 by norm_num, show 2 * 2 + 1 = 5 by decide] at hre
  have h2re : (2 * ∑' m : ℕ+, 1 / ((m : ℂ) ^ 5 *
      (Complex.exp (2 * (Real.pi : ℂ) * m) - 1))).re =
      2 * (∑' m : ℕ+, 1 / ((m : ℂ) ^ 5 *
        (Complex.exp (2 * (Real.pi : ℂ) * m) - 1))).re := by simp
  rw [Complex.neg_re, h2re, htsum_re] at hre
  have hnn : 0 ≤ ∑' m : ℕ+, 1 / ((m : ℝ) ^ 5 * (Real.exp (2 * Real.pi * m) - 1)) :=
    tsum_nonneg fun m ↦ by
      have : 1 < Real.exp (2 * Real.pi * m) := Real.one_lt_exp_iff.mpr (by positivity)
      positivity
  linarith

/-! ### 2. Dedekind eta logarithm sign (`main.tex:241`) -/

/-- Counterexample to the sign of `(1/4) * log (α / β)` in the Dedekind eta remark
(`main.tex:241`) at `α = 1, β = π^2`. (Repaired in `ramanujan_eta_log_identity`.) -/
theorem eta_log_sign_erratum :
    let α : ℝ := 1
    let β : ℝ := Real.pi ^ 2
    0 < α ∧ 0 < β ∧ α * β = Real.pi ^ 2 ∧
      ∑' m : ℕ+, 1 / ((m : ℝ) * (Real.exp (2 * α * m) - 1)) -
          ∑' m : ℕ+, 1 / ((m : ℝ) * (Real.exp (2 * β * m) - 1)) ≠
        (β - α) / 12 - (1 / 4 : ℝ) * Real.log (α / β) := by
  intro α β
  have hα : 0 < α := zero_lt_one
  have hβ : 0 < β := sq_pos_of_pos Real.pi_pos
  have hαβ : α * β = Real.pi ^ 2 := one_mul _
  refine ⟨hα, hβ, hαβ, fun h ↦ ?_⟩
  rw [ramanujan_eta_log_identity hα hβ hαβ] at h
  have hlog : Real.log (α / β) = 0 := by linarith
  have hdiv : α / β < 1 := by
    rw [div_lt_one hβ]; dsimp [α, β]; nlinarith [Real.two_le_pi]
  linarith [Real.log_neg (div_pos hα hβ) hdiv]

/-! ### 3. Proposition 2.1 (`Ramanujan_zeta`, `main.tex:290–297`) -/

/-- Counterexample to Proposition 2.1 (`main.tex:290–297`, missing `(-1)^k` and writing `ζ(2n)` in
place of `ζ(2k)`) at `n = 1, α = π, β = π`: the left-hand side is `+π^2 / 36 > 0`, whereas the
source formula gives `-π^2 / 36 < 0`. (Repaired in `ramanujan_zeta_convolution`.) -/
theorem ramanujan_zeta_prop_erratum_one :
    let α : ℝ := Real.pi
    let β : ℝ := Real.pi
    let n : ℕ := 1
    0 < α ∧ 0 < β ∧ α * β = Real.pi ^ 2 ∧
      (α : ℂ) ^ (-(n : ℤ)) * ((1 / 2 : ℂ) * riemannZeta (2 * n + 1) +
          ∑' m : ℕ+, 1 / ((m : ℂ) ^ (2 * n + 1) * (Complex.exp (2 * (α : ℂ) * m) - 1)) -
          (1 / (2 * (α : ℂ))) * riemannZeta (2 * n + 2)) -
        (-(β : ℂ)) ^ (-(n : ℤ)) * ((1 / 2 : ℂ) * riemannZeta (2 * n + 1) +
          ∑' m : ℕ+, 1 / ((m : ℂ) ^ (2 * n + 1) * (Complex.exp (2 * (β : ℂ) * m) - 1)) -
          (1 / (2 * (β : ℂ))) * riemannZeta (2 * n + 2)) ≠
        ((-1 : ℂ) ^ n / (Real.pi : ℂ) ^ (2 * n + 2)) * ∑ k ∈ Finset.Icc 1 n,
          riemannZeta (2 * n) * riemannZeta (2 * n - 2 * k + 2) * (α : ℂ) ^ (n - k + 1) *
          (β : ℂ) ^ k := by
  intro α β n
  have hαβ : α * β = Real.pi ^ 2 := (sq Real.pi).symm
  refine ⟨Real.pi_pos, Real.pi_pos, hαβ, fun h ↦ ?_⟩
  rw [ramanujan_zeta_convolution Real.pi_pos Real.pi_pos hαβ (n := 1) le_rfl] at h
  simp only [n, α, β, Finset.Icc_self, Finset.sum_singleton, pow_one, Nat.cast_one, mul_one,
    Nat.sub_self, zero_add] at h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have heq : ((-1 : ℂ) / (Real.pi : ℂ) ^ 4) * (-1 * riemannZeta 2 * riemannZeta 2 *
      (Real.pi : ℂ) * (Real.pi : ℂ)) =
      ((-1 : ℂ) / (Real.pi : ℂ) ^ 4) * (riemannZeta 2 * riemannZeta 2 *
        (Real.pi : ℂ) * (Real.pi : ℂ)) := by simpa using h
  have h' := mul_left_cancel₀ (div_ne_zero (by norm_num : (-1 : ℂ) ≠ 0) (pow_ne_zero 4 hpi)) heq
  have h2 : riemannZeta 2 * riemannZeta 2 * ((Real.pi : ℂ) * (Real.pi : ℂ)) = 0 := by
    linear_combination -h' / 2
  have h3 : riemannZeta 2 * riemannZeta 2 = 0 :=
    (mul_eq_zero.mp h2).resolve_right (mul_ne_zero hpi hpi)
  have hz0 : riemannZeta 2 = 0 := mul_self_eq_zero.mp h3
  have hre_z2 : (riemannZeta 2).re = Real.pi ^ 2 / 6 := by
    rw [riemannZeta_two]; simp [← Complex.ofReal_pow]
  have hre : (riemannZeta 2).re ≠ 0 := by rw [hre_z2]; positivity
  exact hre (by simp [hz0])

/-- Secondary check on Proposition 2.1 at `n = 2, α = π, β = π` showing that even if `(-1)^k` were
inserted, the printed factor `ζ(2n)` (rather than `ζ(2k)`) remains false because `ζ(4) ≠ ζ(2)`. -/
theorem ramanujan_zeta_prop_erratum_two :
    let α : ℝ := Real.pi
    let β : ℝ := Real.pi
    let n : ℕ := 2
    ((-1 : ℂ) ^ n / (Real.pi : ℂ) ^ (2 * n + 2)) * ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ k *
        riemannZeta (2 * k) * riemannZeta (2 * n - 2 * k + 2) * (α : ℂ) ^ (n - k + 1) *
        (β : ℂ) ^ k ≠
      ((-1 : ℂ) ^ n / (Real.pi : ℂ) ^ (2 * n + 2)) * ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ k *
        riemannZeta (2 * n) * riemannZeta (2 * n - 2 * k + 2) * (α : ℂ) ^ (n - k + 1) *
        (β : ℂ) ^ k := by
  intro α β n h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set c : ℂ := (-1 : ℂ) ^ 2 / (Real.pi : ℂ) ^ 6
  have hc : c ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero 6 hpi)
  have h' := mul_left_cancel₀ hc (by simpa [n, c] using h)
  rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at h'
  simp only [Nat.cast_one, Nat.cast_ofNat, pow_one] at h'
  dsimp [α, β, n] at h'
  rw [show (2 : ℂ) * 1 = 2 by norm_num, show (2 : ℂ) * 2 = 4 by norm_num,
    show (4 : ℂ) - 2 + 2 = 4 by norm_num, show (4 : ℂ) - 4 + 2 = 2 by norm_num] at h'
  have h''' : riemannZeta 2 * riemannZeta 4 * (Real.pi : ℂ) ^ 3 =
      riemannZeta 4 * riemannZeta 4 * (Real.pi : ℂ) ^ 3 := by
    linear_combination -h'
  have hre := congrArg Complex.re h'''
  rw [riemannZeta_two, riemannZeta_four] at hre
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
    ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  have hdiv : Real.pi ^ 2 / 6 = Real.pi ^ 4 / 90 := by
    have hpi3 : (Real.pi ^ 4 / 90) * Real.pi ^ 3 ≠ 0 := by positivity
    exact mul_right_cancel₀ hpi3 (by linear_combination hre)
  have hgt : Real.pi ^ 2 ≠ 15 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have hpi2 : Real.pi ^ 2 ≠ 0 := by positivity
  exact hgt (by field_simp at hdiv; linarith)

/-! ### 4. Theorem 3.2 (`thm:Bernoulli n terms`, `main.tex:533–542`) -/

private lemma bernoulliFun_odd_half {k : ℕ} (hk : Odd k) : bernoulliFun k (1 / 2) = 0 := by
  obtain ⟨m, rfl⟩ := hk
  simpa [one_div] using bernoulliFun_eval_half_eq_zero m

private lemma complex_one_add_I_ne_zero : (1 + Complex.I : ℂ) ≠ 0 := fun h0 ↦ by
  have := congrArg Complex.re h0; simp at this

private lemma inv_one_add_I : (1 + Complex.I : ℂ)⁻¹ = (1 - Complex.I) / 2 := by
  rw [inv_eq_one_div, div_eq_iff complex_one_add_I_ne_zero]
  calc (1 : ℂ) = (1 - Complex.I ^ 2) / 2 := by rw [Complex.I_sq]; norm_num
    _ = (1 - Complex.I) / 2 * (1 + Complex.I) := by ring

private lemma pow_three_one_add_I : (1 + Complex.I : ℂ) ^ 3 = -2 + 2 * Complex.I := by
  calc (1 + Complex.I : ℂ) ^ 3
      = 1 + 3 * Complex.I + 3 * Complex.I ^ 2 + Complex.I ^ 2 * Complex.I := by ring
    _ = -2 + 2 * Complex.I := by rw [Complex.I_sq]; ring

/-- Counterexample to Theorem 3.2 (`main.tex:533–542`, which sums over `∑ k_i = N + 1` rather than
`∑ k_i = N + n - 1`) at `n = 3, N = 2`, `ω = ![1, I, 1 + I]`, and `y = ![1/2, 1/2, 1/2]`: every term
in the source left-hand side vanishes by parity (`B_odd(1/2) = 0`), whereas the right-hand side
equals `(1 + I) / 480 ≠ 0` by `bernoulli_n_fold_conv`. -/
theorem bernoulli_n_terms_index_erratum :
    let n : ℕ := 3
    let N : ℕ := 2
    let ω : Fin n → ℂ := ![1, Complex.I, 1 + Complex.I]
    let y : Fin n → ℝ := fun _ ↦ 1 / 2
    (∀ i j, i ≠ j → (ω i / ω j).im ≠ 0) ∧ (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ k ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.range (N + 2)).filter
          (fun k ↦ ∑ i, k i = N + 1),
        ∏ i : Fin n,
          ω i ^ ((k i : ℤ) - 1) * (bernoulliFun (k i) (y i) : ℂ) / ((k i).factorial : ℂ)) ≠
      -∑ i : Fin n, (1 / ω i) *
        ∑' m : {m : ℤ // m ≠ 0},
          (Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (y i : ℂ)) /
            (2 * Real.pi * Complex.I * (m.1 : ℂ) / ω i) ^ N) *
            ∏ j ∈ Finset.univ.erase i,
              Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (ω j / ω i) * (y j : ℂ)) /
                (Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (ω j / ω i)) - 1) := by
  intro n N ω y
  have hω_im : ∀ i j, i ≠ j → (ω i / ω j).im ≠ 0 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [ω, Complex.div_im, Complex.normSq] at hij ⊢
  have hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  refine ⟨hω_im, hy, fun h ↦ ?_⟩
  have hlhs_zero : ∑ k ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.range (N + 2)).filter
      (fun k ↦ ∑ i, k i = N + 1),
      ∏ i : Fin n, ω i ^ ((k i : ℤ) - 1) * (bernoulliFun (k i) (y i) : ℂ) /
        ((k i).factorial : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hsum3 : k 0 + k 1 + k 2 = 3 := by
      simpa [n, N, Fin.sum_univ_three, add_assoc] using (Finset.mem_filter.mp hk).2
    have hodd : ∃ i : Fin 3, Odd (k i) := by
      by_contra hnone; push Not at hnone
      obtain ⟨a, ha⟩ := hnone 0
      obtain ⟨b, hb⟩ := hnone 1
      obtain ⟨c, hc⟩ := hnone 2
      omega
    obtain ⟨i₀, hi₀⟩ := hodd
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    have hb : bernoulliFun (k i₀) (y i₀) = 0 := bernoulliFun_odd_half hi₀
    simp [hb]
  have hS : (∑ k ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range 5).filter
        (fun k ↦ ∑ i, k i = 4),
      ∏ i : Fin 3, ω i ^ ((k i : ℤ) - 1) * (bernoulliFun (k i) (y i) : ℂ) /
        ((k i).factorial : ℂ)) = 0 := by
    rw [bernoulli_n_fold_conv (n := 3) (N := 2) (by decide) (by decide) hω_im hy, ← h, hlhs_zero]
  have hkeep : ∀ k ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range 5).filter
        (fun k ↦ ∑ i, k i = 4),
      (∏ i : Fin 3, ω i ^ ((k i : ℤ) - 1) * (bernoulliFun (k i) (y i) : ℂ) /
        ((k i).factorial : ℂ)) =
      if Even (k 0) ∧ Even (k 1) ∧ Even (k 2) then
        ∏ i : Fin 3, ω i ^ ((k i : ℤ) - 1) * (bernoulliFun (k i) (y i) : ℂ) /
          ((k i).factorial : ℂ)
      else 0 := fun k _ ↦ by
    split_ifs with he
    · rfl
    · have hodd : ∃ i : Fin 3, Odd (k i) := by
        by_contra hnone; push Not at hnone
        exact he ⟨hnone 0, hnone 1, hnone 2⟩
      obtain ⟨i₀, hi₀⟩ := hodd
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      have hb : bernoulliFun (k i₀) (y i₀) = 0 := bernoulliFun_odd_half hi₀
      simp [hb]
  rw [Finset.sum_congr rfl hkeep] at hS
  have heq_set : ((Fintype.piFinset fun _ : Fin 3 ↦ Finset.range 5).filter
      (fun k ↦ ∑ i, k i = 4)).filter (fun k ↦ Even (k 0) ∧ Even (k 1) ∧ Even (k 2)) =
      {![4, 0, 0], ![0, 4, 0], ![0, 0, 4], ![2, 2, 0], ![2, 0, 2], ![0, 2, 2]} := by
    ext k; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Fin.sum_univ_three, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hklt, hksum⟩, hk0, hk1, hk2⟩
      have h0 := hklt 0; have h1 := hklt 1; have h2 := hklt 2
      rcases hk0 with ⟨a, ha⟩; rcases hk1 with ⟨b, hb⟩; rcases hk2 with ⟨c, hc⟩
      have hfin : (k 0 = 4 ∧ k 1 = 0 ∧ k 2 = 0) ∨ (k 0 = 0 ∧ k 1 = 4 ∧ k 2 = 0) ∨
          (k 0 = 0 ∧ k 1 = 0 ∧ k 2 = 4) ∨ (k 0 = 2 ∧ k 1 = 2 ∧ k 2 = 0) ∨
          (k 0 = 2 ∧ k 1 = 0 ∧ k 2 = 2) ∨ (k 0 = 0 ∧ k 1 = 2 ∧ k 2 = 2) := by omega
      rcases hfin with ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩ |
          ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩
      · left; ext i; fin_cases i <;> assumption
      · right; left; ext i; fin_cases i <;> assumption
      · right; right; left; ext i; fin_cases i <;> assumption
      · right; right; right; left; ext i; fin_cases i <;> assumption
      · right; right; right; right; left; ext i; fin_cases i <;> assumption
      · right; right; right; right; right; ext i; fin_cases i <;> assumption
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        refine ⟨⟨fun i ↦ by fin_cases i <;> decide, by decide⟩, by decide, by decide, by decide⟩
  rw [← Finset.sum_filter, heq_set] at hS
  have hB0 : bernoulliFun 0 (1 / 2) = 1 := bernoulliFun_zero _
  have hB2 : bernoulliFun 2 (1 / 2) = -1 / 12 := by
    rw [bernoulliFun_two]; norm_num
  have hB4 : bernoulliFun 4 (1 / 2) = 7 / 240 := by
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, bernoulliFun_eval_half,
      bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1), bernoulli'_four]
    norm_num
  have hval : (∑ k ∈ ({![4, 0, 0], ![0, 4, 0], ![0, 0, 4],
      ![2, 2, 0], ![2, 0, 2], ![0, 2, 2]} : Finset (Fin 3 → ℕ)),
      ∏ i : Fin 3, ω i ^ ((k i : ℤ) - 1) * (bernoulliFun (k i) (y i) : ℂ) /
        ((k i).factorial : ℂ)) = (1 + Complex.I) / 480 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Fin.prod_univ_three, ω, y, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hB0, hB2, hB4]
    norm_num [Nat.factorial]
    rw [inv_one_add_I, pow_three_one_add_I]
    ring_nf; rw [Complex.I_sq]; ring
  rw [hval] at hS
  have hre := congrArg Complex.re hS
  norm_num at hre

/-! ### 5. Corollary 3.3 (`cor:Euler`, `main.tex:560–571`) -/

private lemma eulerFun_one_half_odd {k : ℕ} (hk : Odd k) : eulerFun k (1 / 2) = 0 := by
  have h := eulerFun_one_sub k (1 / 2)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hk.neg_one_pow, neg_one_mul] at h
  linarith

private lemma eulerFun_two_half : eulerFun 2 (1 / 2) = -1 / 4 := by
  rw [eulerFun_two]; norm_num

private lemma eulerFun_four_half : eulerFun 4 (1 / 2) = 5 / 16 := by
  have h := eulerNumber_cast_real 4
  rw [eulerNumber_four] at h; norm_num at h; linarith

private lemma inv_two_mul_I : (2 * Complex.I : ℂ)⁻¹ = -Complex.I / 2 := by
  rw [inv_eq_one_div, div_eq_iff (by simp)]
  calc (1 : ℂ) = -(Complex.I ^ 2) := by rw [Complex.I_sq]; norm_num
    _ = -Complex.I / 2 * (2 * Complex.I) := by ring

/-- Counterexample to the power prefactor `2 ^ (2N + n + 3)` in Corollary 3.3 (`main.tex:560–571`)
at `n = 2, N = 1`, `ω = ![1, 2 * I]`, `x = ![1/4, 1/4]`: even when `N + 1 = N + n - 1 = 2`, the
source prefactor `2 ^ 7 = 128` is 4 times the true prefactor `2 ^ 5 = 32` of `euler_n_fold_conv`,
giving a nonzero mismatch `-3/4 * I ≠ 0`. -/
theorem euler_cor_pow_erratum :
    let n : ℕ := 2
    let N : ℕ := 1
    let ω : Fin n → ℂ := ![1, 2 * Complex.I]
    let x : Fin n → ℝ := fun _ ↦ 1 / 4
    (∀ i j, i ≠ j → (ω i / ω j).im ≠ 0) ∧ (∀ i, x i ∈ Set.Icc (0 : ℝ) (1 / 2)) ∧
      (∑ k ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.range (N + 2)).filter
          (fun k ↦ ∑ i, k i = N + 1),
        ∏ i : Fin n,
          ω i ^ ((k i : ℤ) - 1) * (eulerFun (k i) (2 * x i) : ℂ) / ((k i).factorial : ℂ)) ≠
      ((2 : ℂ) ^ (2 * N + n + 3) / ∏ i : Fin n, ω i) *
        ∑ i : Fin n, ∑' m : {m : ℤ // Odd m},
          ((Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (x i : ℂ)) /
              (2 * Real.pi * Complex.I * (m.1 : ℂ))) /
            (2 * Real.pi * Complex.I * (m.1 : ℂ) / ω i) ^ (N + n - 1)) *
            ∏ j ∈ Finset.univ.erase i,
              Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (ω j / ω i) * (x j : ℂ)) /
                (Complex.exp (Real.pi * Complex.I * (m.1 : ℂ) * (ω j / ω i)) + 1) := by
  intro n N ω x
  have hω_im : ∀ i j, i ≠ j → (ω i / ω j).im ≠ 0 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [ω]
  have hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) (1 / 2) := fun _ ↦ ⟨by norm_num, by norm_num⟩
  refine ⟨hω_im, hx, fun h ↦ ?_⟩
  have htrue := euler_n_fold_conv (n := 2) (N := 1) (le_refl 2) (le_refl 1) hω_im hx
  set S : ℂ := ∑ i : Fin 2, ∑' m : {m : ℤ // Odd m},
    ((Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (x i : ℂ)) /
        (2 * Real.pi * Complex.I * (m.1 : ℂ))) /
      (2 * Real.pi * Complex.I * (m.1 : ℂ) / ω i) ^ (1 + 2 - 1)) *
      ∏ j ∈ Finset.univ.erase i,
        Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (ω j / ω i) * (x j : ℂ)) /
          (Complex.exp (Real.pi * Complex.I * (m.1 : ℂ) * (ω j / ω i)) + 1)
  have hsame :
      (∑ k ∈ (Fintype.piFinset fun _ : Fin 2 ↦ Finset.range (1 + 2)).filter
          (fun k ↦ ∑ i, k i = 1 + 1),
        ∏ i : Fin 2,
          ω i ^ ((k i : ℤ) - 1) * (eulerFun (k i) (2 * x i) : ℂ) / ((k i).factorial : ℂ)) =
      ((2 : ℂ) ^ (1 + 2 * 2) / ∏ i : Fin 2, ω i) * S := by
    simpa [S] using htrue
  rw [hsame] at h
  have hS_mul : (4 * ((2 : ℂ) ^ 5 / ∏ i : Fin 2, ω i) - (2 : ℂ) ^ 5 / ∏ i : Fin 2, ω i) * S =
      0 := by
    have h4 : (2 : ℂ) ^ (2 * 1 + 2 + 3) / ∏ i : Fin 2, ω i =
        4 * ((2 : ℂ) ^ (1 + 2 * 2) / ∏ i : Fin 2, ω i) := by
      rw [show 2 * 1 + 2 + 3 = 7 by rfl, show 1 + 2 * 2 = 5 by rfl]
      norm_num; ring
    have h' : ((2 : ℂ) ^ 5 / ∏ i : Fin 2, ω i) * S =
        ((2 : ℂ) ^ 7 / ∏ i : Fin 2, ω i) * S := by simpa [n, N] using h
    linear_combination -h' + S * h4
  have hL0 : ((2 : ℂ) ^ 5 / ∏ i : Fin 2, ω i) * S = 0 := by
    linear_combination (1 / 3 : ℂ) * hS_mul
  rw [← show 1 + 2 * 2 = 5 by rfl, ← hsame] at hL0
  have heq_set : (Fintype.piFinset fun _ : Fin 2 ↦ Finset.range 3).filter
      (fun k ↦ ∑ i, k i = 2) = {![2, 0], ![1, 1], ![0, 2]} := by
    ext k; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Fin.sum_univ_two, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hklt, hsum⟩
      have h0 := hklt 0; have h1 := hklt 1
      have hfin : (k 0 = 2 ∧ k 1 = 0) ∨ (k 0 = 1 ∧ k 1 = 1) ∨ (k 0 = 0 ∧ k 1 = 2) := by omega
      rcases hfin with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
      · left; ext i; fin_cases i <;> simp [h2, h3]
      · right; left; ext i; fin_cases i <;> simp [h2, h3]
      · right; right; ext i; fin_cases i <;> simp [h2, h3]
    · rintro (rfl | rfl | rfl) <;> refine ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩
  rw [show 1 + 2 = 3 by rfl, show 1 + 1 = 2 by rfl, heq_set] at hL0
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hL0
  simp only [Fin.prod_univ_two, ω, x, Matrix.cons_val_zero, Matrix.cons_val_one,
    show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num, eulerFun_zero,
    eulerFun_one_half_odd (by decide : Odd 1), eulerFun_two_half] at hL0
  norm_num [Nat.factorial] at hL0
  have him := congrArg Complex.im hL0
  norm_num at him

/-- Counterexample to the index sum `∑ k_i = N + 1` in Corollary 3.3 (`main.tex:560–571`) at
`n = 3, N = 2`, `ω = ![1, I, 1 + I]`, `x = ![1/4, 1/4, 1/4]`: the source left-hand side vanishes
identically (`E_odd(1/2) = 0`), while the source right-hand side is `4 * (1 + I) / 48 ≠ 0`. -/
theorem euler_cor_index_erratum :
    let n : ℕ := 3
    let N : ℕ := 2
    let ω : Fin n → ℂ := ![1, Complex.I, 1 + Complex.I]
    let x : Fin n → ℝ := fun _ ↦ 1 / 4
    (∀ i j, i ≠ j → (ω i / ω j).im ≠ 0) ∧ (∀ i, x i ∈ Set.Icc (0 : ℝ) (1 / 2)) ∧
      (∑ k ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.range (N + 2)).filter
          (fun k ↦ ∑ i, k i = N + 1),
        ∏ i : Fin n,
          ω i ^ ((k i : ℤ) - 1) * (eulerFun (k i) (2 * x i) : ℂ) / ((k i).factorial : ℂ)) ≠
      ((2 : ℂ) ^ (2 * N + n + 3) / ∏ i : Fin n, ω i) *
        ∑ i : Fin n, ∑' m : {m : ℤ // Odd m},
          ((Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (x i : ℂ)) /
              (2 * Real.pi * Complex.I * (m.1 : ℂ))) /
            (2 * Real.pi * Complex.I * (m.1 : ℂ) / ω i) ^ (N + n - 1)) *
            ∏ j ∈ Finset.univ.erase i,
              Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (ω j / ω i) * (x j : ℂ)) /
                (Complex.exp (Real.pi * Complex.I * (m.1 : ℂ) * (ω j / ω i)) + 1) := by
  intro n N ω x
  have hω_im : ∀ i j, i ≠ j → (ω i / ω j).im ≠ 0 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [ω, Complex.div_im, Complex.normSq] at hij ⊢
  have hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) (1 / 2) := fun _ ↦ ⟨by norm_num, by norm_num⟩
  refine ⟨hω_im, hx, fun h ↦ ?_⟩
  have h2x : ∀ i, 2 * x i = 1 / 2 := fun _ ↦ by dsimp [x]; norm_num
  have hlhs_zero : ∑ k ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.range (N + 2)).filter
      (fun k ↦ ∑ i, k i = N + 1),
      ∏ i : Fin n, ω i ^ ((k i : ℤ) - 1) * (eulerFun (k i) (2 * x i) : ℂ) /
        ((k i).factorial : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hsum3 : k 0 + k 1 + k 2 = 3 := by
      simpa [n, N, Fin.sum_univ_three, add_assoc] using (Finset.mem_filter.mp hk).2
    have hodd : ∃ i : Fin 3, Odd (k i) := by
      by_contra hnone; push Not at hnone
      obtain ⟨a, ha⟩ := hnone 0
      obtain ⟨b, hb⟩ := hnone 1
      obtain ⟨c, hc⟩ := hnone 2
      omega
    obtain ⟨i₀, hi₀⟩ := hodd
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [h2x i₀, eulerFun_one_half_odd hi₀]; simp
  have htrue := euler_n_fold_conv (n := 3) (N := 2) (by decide) (by decide) hω_im hx
  rw [hlhs_zero] at h
  have htrue_zero : (∑ k ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range 5).filter
      (fun k ↦ ∑ i, k i = 4),
      ∏ i : Fin 3, ω i ^ ((k i : ℤ) - 1) * (eulerFun (k i) (2 * x i) : ℂ) /
        ((k i).factorial : ℂ)) = 0 := by
    rw [htrue]
    have hscale : ((2 : ℂ) ^ (2 + 2 * 3) / ∏ i : Fin 3, ω i) =
        (1 / 4 : ℂ) * ((2 : ℂ) ^ (2 * 2 + 3 + 3) / ∏ i : Fin 3, ω i) := by norm_num; ring
    rw [hscale, mul_assoc, ← h]; ring
  have hkeep : ∀ k ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range 5).filter
        (fun k ↦ ∑ i, k i = 4),
      (∏ i : Fin 3, ω i ^ ((k i : ℤ) - 1) * (eulerFun (k i) (2 * x i) : ℂ) /
        ((k i).factorial : ℂ)) =
      if Even (k 0) ∧ Even (k 1) ∧ Even (k 2) then
        ∏ i : Fin 3, ω i ^ ((k i : ℤ) - 1) * (eulerFun (k i) (2 * x i) : ℂ) /
          ((k i).factorial : ℂ)
      else 0 := fun k _ ↦ by
    split_ifs with he
    · rfl
    · have hodd : ∃ i : Fin 3, Odd (k i) := by
        by_contra hnone; push Not at hnone
        exact he ⟨hnone 0, hnone 1, hnone 2⟩
      obtain ⟨i₀, hi₀⟩ := hodd
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [h2x i₀, eulerFun_one_half_odd hi₀]; simp
  rw [Finset.sum_congr rfl hkeep] at htrue_zero
  have heq_set : ((Fintype.piFinset fun _ : Fin 3 ↦ Finset.range 5).filter
      (fun k ↦ ∑ i, k i = 4)).filter (fun k ↦ Even (k 0) ∧ Even (k 1) ∧ Even (k 2)) =
      {![4, 0, 0], ![0, 4, 0], ![0, 0, 4], ![2, 2, 0], ![2, 0, 2], ![0, 2, 2]} := by
    ext k; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Fin.sum_univ_three, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hklt, hksum⟩, hk0, hk1, hk2⟩
      have h0 := hklt 0; have h1 := hklt 1; have h2 := hklt 2
      rcases hk0 with ⟨a, ha⟩; rcases hk1 with ⟨b, hb⟩; rcases hk2 with ⟨c, hc⟩
      have hfin : (k 0 = 4 ∧ k 1 = 0 ∧ k 2 = 0) ∨ (k 0 = 0 ∧ k 1 = 4 ∧ k 2 = 0) ∨
          (k 0 = 0 ∧ k 1 = 0 ∧ k 2 = 4) ∨ (k 0 = 2 ∧ k 1 = 2 ∧ k 2 = 0) ∨
          (k 0 = 2 ∧ k 1 = 0 ∧ k 2 = 2) ∨ (k 0 = 0 ∧ k 1 = 2 ∧ k 2 = 2) := by omega
      rcases hfin with ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩ |
          ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩
      · left; ext i; fin_cases i <;> assumption
      · right; left; ext i; fin_cases i <;> assumption
      · right; right; left; ext i; fin_cases i <;> assumption
      · right; right; right; left; ext i; fin_cases i <;> assumption
      · right; right; right; right; left; ext i; fin_cases i <;> assumption
      · right; right; right; right; right; ext i; fin_cases i <;> assumption
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        refine ⟨⟨fun i ↦ by fin_cases i <;> decide, by decide⟩, by decide, by decide, by decide⟩
  rw [← Finset.sum_filter, heq_set] at htrue_zero
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at htrue_zero
  simp only [Fin.prod_univ_three, ω, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num, eulerFun_zero, eulerFun_two_half,
    eulerFun_four_half] at htrue_zero
  norm_num [Nat.factorial] at htrue_zero
  rw [inv_one_add_I, pow_three_one_add_I] at htrue_zero
  have hval : (1 + Complex.I) / 48 = 0 := by
    rw [← htrue_zero]; ring_nf; rw [Complex.I_sq]; ring
  have hre := congrArg Complex.re hval
  norm_num at hre

private lemma summable_inv_mul_exp_sub_one {γ : ℝ} (hγ : 0 < γ) :
    Summable (fun m : ℕ+ ↦ 1 / ((m : ℝ) * (Real.exp (2 * γ * m) - 1))) := by
  have hpos : ∀ m : ℕ+, 0 < Real.exp (2 * γ * m) - 1 := fun m ↦
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  refine Summable.of_nonneg_of_le (fun m ↦ by have := hpos m; positivity) (fun m ↦ ?_)
    ((summable_pnat_inv_pow (by decide : 1 < 2)).mul_left (1 / (2 * γ)))
  have hexp := Real.add_one_lt_exp (by positivity : (2 * γ * (m : ℝ)) ≠ 0)
  have hge : 2 * γ * (m : ℝ) ≤ Real.exp (2 * γ * m) - 1 := by linarith
  calc 1 / ((m : ℝ) * (Real.exp (2 * γ * m) - 1))
      ≤ 1 / ((m : ℝ) * (2 * γ * (m : ℝ))) := by gcongr
    _ = (1 / (2 * γ)) * (1 / (m : ℝ) ^ 2) := by
        field_simp [hγ.ne', (by positivity : (0 : ℝ) < m).ne']

private lemma sum_erase_zero_Icc_eq_add_err {G : Type*} [AddCommMonoid G] (M : ℕ) (f : ℤ → G) :
    ∑ m ∈ (Finset.Icc (-(M : ℤ)) M).erase 0, f m =
      (∑ m ∈ Finset.Icc 1 M, f m) + ∑ m ∈ Finset.Icc 1 M, f (-m) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hs : (Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ)).erase 0 = insert
        ((M + 1 : ℕ) : ℤ) (insert (-((M + 1 : ℕ) : ℤ)) ((Finset.Icc (-(M : ℤ)) M).erase 0)) := by
      ext k; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
      Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    push_cast; abel

/-! ### 6. Berndt–Straub `coth` identity (`main.tex:210–213`) -/

/-- Counterexample to the Berndt–Straub `coth` identity (`main.tex:210–213`), which prints
`-2 ^ (2 * n)` instead of `+2 ^ (2 * n + 1)` on the right-hand side, at `n = 1, α = π, β = π`:
the left-hand side equals `7 * π ^ 2 / 90 > 0`, whereas the source right-hand side equals
`-7 * π ^ 2 / 180 < 0`. (Repaired in `ramanujan_coth_identity`.) -/
theorem ramanujan_coth_identity_erratum :
    let α : ℝ := Real.pi
    let β : ℝ := Real.pi
    let n : ℕ := 1
    0 < α ∧ 0 < β ∧ α * β = Real.pi ^ 2 ∧ 1 ≤ n ∧
      (α : ℂ) ^ (-(n : ℤ)) * ∑' m : ℕ+, (Real.coth (α * m) : ℂ) / (m : ℂ) ^ (2 * n + 1) -
        (-(β : ℂ)) ^ (-(n : ℤ)) * ∑' m : ℕ+,
          (Real.coth (β * m) : ℂ) / (m : ℂ) ^ (2 * n + 1) ≠
        -(2 : ℂ) ^ (2 * n) * ∑ k ∈ Finset.range (n + 2), (-1 : ℂ) ^ ((k : ℤ) - 1) *
          (bernoulli (2 * k) : ℂ) * (bernoulli (2 * n + 2 - 2 * k) : ℂ) /
          (((2 * k).factorial : ℂ) * ((2 * n + 2 - 2 * k).factorial : ℂ)) *
          (α : ℂ) ^ (n + 1 - k) * (β : ℂ) ^ k := by
  intro α β n
  have hαβ : α * β = Real.pi ^ 2 := (sq Real.pi).symm
  refine ⟨Real.pi_pos, Real.pi_pos, hαβ, le_rfl, fun h ↦ ?_⟩
  rw [ramanujan_coth_identity Real.pi_pos Real.pi_pos hαβ (n := 1) le_rfl] at h
  dsimp only [n, α, β] at h
  set S : ℂ := ∑ k ∈ Finset.range 3, (-1 : ℂ) ^ ((k : ℤ) - 1) *
    (bernoulli (2 * k) : ℂ) * (bernoulli (2 * 1 + 2 - 2 * k) : ℂ) /
    (((2 * k).factorial : ℂ) * ((2 * 1 + 2 - 2 * k).factorial : ℂ)) *
    (Real.pi : ℂ) ^ (1 + 1 - k) * (Real.pi : ℂ) ^ k
  have hS0 : (12 : ℂ) * S = 0 := by
    have h' : (2 : ℂ) ^ (2 * 1 + 1) * S = -(2 : ℂ) ^ (2 * 1) * S := by simpa [S] using h
    linear_combination h'
  have hS_zero : S = 0 := (mul_eq_zero.mp hS0).resolve_left (by norm_num)
  have hB4 : (bernoulli 4 : ℂ) = (-1 / 30 : ℂ) := by
    exact_mod_cast (by rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1),
      bernoulli'_four]; norm_num : (bernoulli 4 : ℝ) = -1 / 30)
  have hS_val : S = 7 * (Real.pi : ℂ) ^ 2 / 720 := by
    dsimp [S]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [bernoulli_zero, bernoulli_two, hB4, Nat.factorial]; ring
  rw [hS_val] at hS_zero
  have hre := congrArg Complex.re hS_zero
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
    ← Complex.ofReal_div, Complex.ofReal_re, Complex.zero_re] at hre
  nlinarith [Real.pi_gt_three]

/-! ### 7. Divisor-series `2n - 1` exponent typos (`main.tex:248`) -/

/-- Counterexample to the `2n - 1` exponent typos in the divisor-series rewrite (`main.tex:248`)
at `n = 1, α = 1` (with `q = exp (-2 * α)`): the left-hand series
`∑' m, 1 / (m ^ 3 * (exp (2 * m) - 1))` is strictly smaller in real part than both printed
`2n - 1 = 1` expressions. (Repaired in `ramanujan_series_inv_pow_eq_tsum_sigma`.) -/
theorem ramanujan_series_inv_pow_erratum :
    let n : ℕ := 1
    let α : ℝ := 1
    let q : ℂ := Complex.exp (-2 * (α : ℂ))
    0 < α ∧
      (∑' m : ℕ+, 1 / ((m : ℂ) ^ (2 * n + 1) * (Complex.exp (2 * (α : ℂ) * m) - 1)) ≠
        ∑' m : ℕ+, q ^ (m : ℕ) / ((m : ℂ) ^ (2 * n - 1) * (1 - q ^ (m : ℕ)))) ∧
      (∑' m : ℕ+, 1 / ((m : ℂ) ^ (2 * n + 1) * (Complex.exp (2 * (α : ℂ) * m) - 1)) ≠
        ∑' m : ℕ+, q ^ (m : ℕ) * ∑ d ∈ (m : ℕ).divisors, (1 : ℂ) / (d : ℂ) ^ (2 * n - 1)) := by
  intro n α q
  let f3 : ℕ+ → ℝ := fun m ↦ 1 / ((m : ℝ) ^ 3 * (Real.exp (2 * m) - 1))
  let f1 : ℕ+ → ℝ := fun m ↦ 1 / ((m : ℝ) * (Real.exp (2 * m) - 1))
  have hf1_sum : Summable f1 := by
    simpa [f1, mul_one] using summable_inv_mul_exp_sub_one zero_lt_one
  have hf3_le : ∀ m : ℕ+, f3 m ≤ f1 m := fun m ↦ by
    have hexp : 0 < Real.exp (2 * m) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr m.pos
    have hm2 : 1 ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
    have hm_le : (m : ℝ) ≤ (m : ℝ) ^ 3 := by nlinarith
    dsimp [f3, f1]; gcongr
  have hf3_sum : Summable f3 := Summable.of_nonneg_of_le (fun m ↦ by
    have : 1 < Real.exp (2 * (m : ℝ)) := Real.one_lt_exp_iff.mpr (by positivity)
    positivity) hf3_le hf1_sum
  have hlt_real : ∑' m : ℕ+, f3 m < ∑' m : ℕ+, f1 m := by
    refine hf3_sum.tsum_lt_tsum hf3_le (i := (2 : ℕ+)) ?_ hf1_sum
    have hexp4 : 0 < Real.exp (2 * (2 : ℝ)) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
    dsimp [f3, f1]
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  have hLHS_re : (∑' m : ℕ+,
      1 / ((m : ℂ) ^ (2 * n + 1) * (Complex.exp (2 * (α : ℂ) * m) - 1))).re =
      ∑' m : ℕ+, f3 m := by
    have hEq : (∑' m : ℕ+,
        1 / ((m : ℂ) ^ (2 * n + 1) * (Complex.exp (2 * (α : ℂ) * m) - 1))) =
        ∑' m : ℕ+, ((f3 m : ℝ) : ℂ) := by
      refine tsum_congr fun m ↦ ?_
      dsimp [n, α, f3]; push_cast; rw [mul_one]
    rw [hEq, ← Complex.ofReal_tsum, Complex.ofReal_re]
  have hexp_ne : ∀ m : ℕ+, Complex.exp (2 * (m : ℂ)) - 1 ≠ 0 := fun m h0 ↦ by
    have hre := congrArg Complex.re (sub_eq_zero.mp h0)
    rw [show (2 : ℂ) * (m : ℂ) = ((2 * (m : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.ofReal_re, Complex.one_re] at hre
    linarith [Real.one_lt_exp_iff.mpr (by positivity : 0 < 2 * (m : ℝ))]
  have hqm : ∀ m : ℕ+, q ^ (m : ℕ) = (Complex.exp (2 * (m : ℂ)))⁻¹ := fun m ↦ by
    dsimp [q, α]; rw [mul_one, ← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 1; ring
  have hE3_eq : (∑' m : ℕ+, q ^ (m : ℕ) / ((m : ℂ) ^ (2 * n - 1) * (1 - q ^ (m : ℕ)))) =
      ∑' m : ℕ+, ((f1 m : ℝ) : ℂ) := by
    refine tsum_congr fun m ↦ ?_
    have h1q : 1 - q ^ (m : ℕ) ≠ 0 := by
      rw [hqm m]; intro h0
      have h1 : Complex.exp (2 * (m : ℂ)) = 1 :=
        inv_inj.mp (by simpa using (sub_eq_zero.mp h0).symm)
      exact hexp_ne m (sub_eq_zero.mpr h1)
    have hcast : ((f1 m : ℝ) : ℂ) = 1 / ((m : ℂ) * (Complex.exp (2 * (m : ℂ)) - 1)) := by
      dsimp [f1]; push_cast; rfl
    rw [hcast, show 2 * n - 1 = 1 by decide, pow_one, hqm m]
    field_simp [Nat.cast_ne_zero.mpr m.ne_zero, Complex.exp_ne_zero _, hexp_ne m,
      show 1 - (Complex.exp (2 * (m : ℂ)))⁻¹ ≠ 0 by simpa [hqm m] using h1q]
  have hE3_re : (∑' m : ℕ+, q ^ (m : ℕ) / ((m : ℂ) ^ (2 * n - 1) * (1 - q ^ (m : ℕ)))).re =
      ∑' m : ℕ+, f1 m := by
    rw [hE3_eq, ← Complex.ofReal_tsum, Complex.ofReal_re]
  have hE4_eq : (∑' m : ℕ+,
      q ^ (m : ℕ) * ∑ d ∈ (m : ℕ).divisors, (1 : ℂ) / (d : ℂ) ^ (2 * n - 1)) =
      ∑' m : ℕ+, ((f1 m : ℝ) : ℂ) := by
    have hsig := ramanujan_series_inv_pow_eq_tsum_sigma 0 zero_lt_one
    simp only [Complex.ofReal_one] at hsig
    have hLHS1 : (∑' m : ℕ+, 1 / ((m : ℂ) ^ (2 * 0 + 1) * (Complex.exp (2 * (1 : ℂ) * m) - 1))) =
        ∑' m : ℕ+, ((f1 m : ℝ) : ℂ) := by
      refine tsum_congr fun m ↦ ?_
      dsimp [f1]; push_cast; rw [pow_one, mul_one]
    rw [hLHS1] at hsig
    rw [hsig]; refine tsum_congr fun m ↦ ?_
    rw [show 2 * n - 1 = 1 by decide, show 2 * 0 + 1 = 1 by decide, pow_one, mul_comm (q ^ (m : ℕ))]
    congr 1
    · rw [ArithmeticFunction.sigma_apply,
        ← Nat.sum_div_divisors (m : ℕ) (fun d ↦ d ^ 1), Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
      rw [pow_one, pow_one, Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd0]
      field_simp [hd0, Nat.cast_ne_zero.mpr m.ne_zero]
    · dsimp [q, α]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hE4_re : (∑' m : ℕ+,
      q ^ (m : ℕ) * ∑ d ∈ (m : ℕ).divisors, (1 : ℂ) / (d : ℂ) ^ (2 * n - 1)).re =
      ∑' m : ℕ+, f1 m := by
    rw [hE4_eq, ← Complex.ofReal_tsum, Complex.ofReal_re]
  refine ⟨zero_lt_one, fun h ↦ hlt_real.ne (by rw [← hLHS_re, ← hE3_re, h]),
    fun h ↦ hlt_real.ne (by rw [← hLHS_re, ← hE4_re, h])⟩

/-! ### 8. Proposition 2.1 at `n = 0` (`main.tex:290–297`) -/

/-- Counterexample to Proposition 2.1 (`main.tex:290–297`) at `n = 0`: first, `ζ(2 * 0 + 1) = ζ(1)`
hits the simple pole of `riemannZeta`; second, at `α = 1, β = π ^ 2` (`α * β = π ^ 2`), for ANY
finite complex number `c : ℂ` substituted for `ζ(1)`, the two `(1 / 2) * c` terms cancel while
`-(1 / (2 * α) - 1 / (2 * β)) * ζ(2) = (α - β) / 12` cancels `(β - α) / 12` from
`ramanujan_eta_log_identity`, leaving the nonzero residual `(1 / 4) * log (α / β) ≠ 0` against
the empty right-hand sum `0`. -/
theorem ramanujan_zeta_prop_zero_erratum :
    (∀ z : ℂ, ¬ Tendsto riemannZeta (𝓝[≠] 1) (𝓝 z)) ∧
    (∀ c : ℂ,
      let α : ℝ := 1
      let β : ℝ := Real.pi ^ 2
      let n : ℕ := 0
      0 < α ∧ 0 < β ∧ α * β = Real.pi ^ 2 ∧
        (α : ℂ) ^ (-(n : ℤ)) * ((1 / 2 : ℂ) * c +
            ∑' m : ℕ+, 1 / ((m : ℂ) ^ (2 * n + 1) * (Complex.exp (2 * (α : ℂ) * m) - 1)) -
            (1 / (2 * (α : ℂ))) * riemannZeta (2 * n + 2)) -
          (-(β : ℂ)) ^ (-(n : ℤ)) * ((1 / 2 : ℂ) * c +
            ∑' m : ℕ+, 1 / ((m : ℂ) ^ (2 * n + 1) * (Complex.exp (2 * (β : ℂ) * m) - 1)) -
            (1 / (2 * (β : ℂ))) * riemannZeta (2 * n + 2)) ≠
          ((-1 : ℂ) ^ n / (Real.pi : ℂ) ^ (2 * n + 2)) * ∑ k ∈ Finset.Icc 1 n,
            riemannZeta (2 * n) * riemannZeta (2 * n - 2 * k + 2) * (α : ℂ) ^ (n - k + 1) *
            (β : ℂ) ^ k) := by
  refine ⟨riemannZeta_no_limit_at_one, ?_⟩
  intro c α β n
  have hα : 0 < α := zero_lt_one
  have hβ : 0 < β := sq_pos_of_pos Real.pi_pos
  have hαβ : α * β = Real.pi ^ 2 := one_mul _
  refine ⟨hα, hβ, hαβ, fun h ↦ ?_⟩
  have hrhs0 : ((-1 : ℂ) ^ n / (Real.pi : ℂ) ^ (2 * n + 2)) * ∑ k ∈ Finset.Icc 1 n,
      riemannZeta (2 * n) * riemannZeta (2 * n - 2 * k + 2) * (α : ℂ) ^ (n - k + 1) *
      (β : ℂ) ^ k = 0 := by
    simp [n]
  rw [hrhs0] at h
  have hcast (γ : ℝ) :
      (∑' m : ℕ+, 1 / ((m : ℂ) ^ (2 * 0 + 1) * (Complex.exp (2 * (γ : ℂ) * m) - 1))) =
        ((∑' m : ℕ+, 1 / ((m : ℝ) * (Real.exp (2 * γ * m) - 1)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; refine tsum_congr fun m ↦ ?_
    rw [show 2 * 0 + 1 = 1 by decide, pow_one]; push_cast; rfl
  dsimp only [n] at h
  rw [Nat.cast_zero, neg_zero, zpow_zero, zpow_zero, one_mul, one_mul, hcast α, hcast β,
    show (2 : ℂ) * (0 : ℕ) + 2 = 2 by norm_num, riemannZeta_two] at h
  have hre := congrArg Complex.re h
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hz_term : (-(1 / (2 * (α : ℂ))) * ((Real.pi : ℂ) ^ 2 / 6) +
      (1 / (2 * (β : ℂ))) * ((Real.pi : ℂ) ^ 2 / 6)).re = (α - β) / 12 := by
    have hEq : -(1 / (2 * (α : ℂ))) * ((Real.pi : ℂ) ^ 2 / 6) +
        (1 / (2 * (β : ℂ))) * ((Real.pi : ℂ) ^ 2 / 6) = (((α - β) / 12 : ℝ) : ℂ) := by
      dsimp [α, β]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hpi_ne]; ring
    exact (congrArg Complex.re hEq).trans (Complex.ofReal_re _)
  have hL_re : ((1 / 2 * c + ((∑' m : ℕ+, 1 / ((m : ℝ) * (Real.exp (2 * α * m) - 1)) : ℝ) : ℂ) -
        1 / (2 * (α : ℂ)) * ((Real.pi : ℂ) ^ 2 / 6)) -
      (1 / 2 * c + ((∑' m : ℕ+, 1 / ((m : ℝ) * (Real.exp (2 * β * m) - 1)) : ℝ) : ℂ) -
        1 / (2 * (β : ℂ)) * ((Real.pi : ℂ) ^ 2 / 6))).re =
      (∑' m : ℕ+, 1 / ((m : ℝ) * (Real.exp (2 * α * m) - 1)) -
        ∑' m : ℕ+, 1 / ((m : ℝ) * (Real.exp (2 * β * m) - 1))) + (α - β) / 12 := by
    have hsplit : (1 / 2 * c + ((∑' m : ℕ+, 1 / ((m : ℝ) * (Real.exp (2 * α * m) - 1)) : ℝ) : ℂ) -
        1 / (2 * (α : ℂ)) * ((Real.pi : ℂ) ^ 2 / 6)) -
      (1 / 2 * c + ((∑' m : ℕ+, 1 / ((m : ℝ) * (Real.exp (2 * β * m) - 1)) : ℝ) : ℂ) -
        1 / (2 * (β : ℂ)) * ((Real.pi : ℂ) ^ 2 / 6)) =
      (((∑' m : ℕ+, 1 / ((m : ℝ) * (Real.exp (2 * α * m) - 1)) -
          ∑' m : ℕ+, 1 / ((m : ℝ) * (Real.exp (2 * β * m) - 1)) : ℝ) : ℂ)) +
        (-(1 / (2 * (α : ℂ))) * ((Real.pi : ℂ) ^ 2 / 6) +
          (1 / (2 * (β : ℂ))) * ((Real.pi : ℂ) ^ 2 / 6)) := by push_cast; ring
    rw [hsplit, Complex.add_re, Complex.ofReal_re, hz_term]
  rw [hL_re, ramanujan_eta_log_identity hα hβ hαβ, Complex.zero_re] at hre
  have hlog : Real.log (α / β) = 0 := by linarith
  have hdiv : α / β < 1 := by rw [div_lt_one hβ]; dsimp [α, β]; nlinarith [Real.two_le_pi]
  linarith [Real.log_neg (div_pos hα hβ) hdiv]

/-! ### 9. Generalized Ramanujan `μ`-ratio identity (`main.tex:513, 1142`) -/

/-- Counterexample to the `μ`-ratio identity (`main.tex:513, 1142`), which prints
`-(μ ^ (N + 1) + (-1) ^ (N + 1)) / 2` instead of `-(1 + (-μ) ^ (N + 1)) / 2`, at `N = 2, μ = 2`:
subtracting from `generalized_ramanujan_ratio` leaves `7 * ζ(6) = 0`. -/
theorem generalized_ramanujan_ratio_erratum :
    let μ : ℝ := 2
    let N : ℕ := 2
    0 < μ ∧ 1 ≤ N ∧
      ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ (k - 1) * (μ : ℂ) ^ k * riemannZeta (2 * k) *
          riemannZeta (2 * N + 2 - 2 * k) ≠
        -(((μ : ℂ) ^ (N + 1) + (-1 : ℂ) ^ (N + 1)) / 2) * riemannZeta (2 * N + 2) +
          ((Real.pi : ℂ) * (Real.sqrt μ : ℂ) / 2) * ∑' n : ℕ+,
            (Real.coth (Real.pi * (n : ℝ) * Real.sqrt μ) : ℂ) / (n : ℂ) ^ (2 * N + 1) +
          ((Real.pi : ℂ) * (-1 : ℂ) ^ (N + 1) / 2) *
            ((μ ^ ((N : ℝ) + 1 / 2) : ℝ) : ℂ) * ∑' n : ℕ+,
            (Real.coth (Real.pi * (n : ℝ) / Real.sqrt μ) : ℂ) / (n : ℂ) ^ (2 * N + 1) := by
  intro μ N
  refine ⟨by norm_num, by decide, fun h ↦ ?_⟩
  have htrue := generalized_ramanujan_ratio (μ := 2) (by norm_num) (N := 2) (by decide)
  have hrpow : ((μ ^ ((N : ℝ) + 1 / 2) : ℝ) : ℂ) = (μ : ℂ) ^ N * (Real.sqrt μ : ℂ) := by
    dsimp [μ, N]
    rw [show (2 : ℝ) + 1 / 2 = ((2 : ℕ) : ℝ) + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_natCast, ← Real.sqrt_eq_rpow, Complex.ofReal_mul, Complex.ofReal_pow]
    norm_num
  rw [hrpow] at h
  dsimp only [μ, N] at h
  rw [htrue] at h
  have hz6 : (7 : ℂ) * riemannZeta 6 = 0 := by
    push_cast at h
    have h' : -((1 + (-(2 : ℂ)) ^ (2 + 1)) / 2) * riemannZeta (2 * 2 + 2) =
        -(((2 : ℂ) ^ (2 + 1) + (-1 : ℂ) ^ (2 + 1)) / 2) * riemannZeta (2 * 2 + 2) := by
      linear_combination h
    norm_num at h'
    linear_combination h'
  have hz_pos : 1 < (riemannZeta 6).re := pnat_zeta_real_gt_one (by decide : 1 < 6)
  have hre := congrArg Complex.re hz6
  norm_num at hre
  linarith

/-! ### 10. Boundary `y = 0` counterexamples for `(1.53)`, `ψ_x`, and `N = 1` Bernoulli -/

/-- Boundary counterexample to Oberhettinger's sine expansion `(1.53)` (`main.tex:552, 1160`) at
`y = 0 ∈ [0, 1]` (with `ω = 1, z = 1`): every partial sum and the `tsum` vanish identically,
whereas the right-hand side equals `1 / (8 * π) ≠ 0`. (Repaired for `y ∈ (0, 1)` in
`tendsto_oberhettinger_sin`.) -/
theorem oberhettinger_sin_zero_erratum :
    let ω : ℂ := 1
    let z : ℂ := 1
    let y : ℝ := 0
    ω ≠ 0 ∧ z ≠ 0 ∧ (∀ m : ℤ, m ≠ 0 → 2 * Real.pi * Complex.I * m / ω ≠ z) ∧
      y ∈ Set.Icc (0 : ℝ) 1 ∧
      ¬ Tendsto
          (fun M : ℕ ↦ ∑ m ∈ Finset.Icc 1 M,
            (m : ℂ) * (Real.sin (2 * Real.pi * (m : ℝ) * y) : ℂ) /
              (z ^ 2 + 4 * Real.pi ^ 2 / ω ^ 2 * (m : ℂ) ^ 2))
          atTop
          (nhds (ω ^ 2 / (8 * Real.pi) *
            Complex.sinh (ω * z * (1 / 2 - y)) / Complex.sinh (ω * z / 2))) ∧
      (∑' m : ℕ+,
          (m : ℂ) * (Real.sin (2 * Real.pi * (m : ℝ) * y) : ℂ) /
            (z ^ 2 + 4 * Real.pi ^ 2 / ω ^ 2 * (m : ℂ) ^ 2)) ≠
        ω ^ 2 / (8 * Real.pi) *
          Complex.sinh (ω * z * (1 / 2 - y)) / Complex.sinh (ω * z / 2) := by
  intro ω z y
  have hne : ∀ m : ℤ, m ≠ 0 → 2 * Real.pi * Complex.I * m / ω ≠ z := fun m hm heq ↦ by
    have him : m = 0 := by simpa [ω, z] using congrArg Complex.im heq
    exact hm him
  have hsh : Complex.sinh (1 / 2 : ℂ) ≠ 0 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_sinh,
      Complex.ofReal_ne_zero]
    exact (Real.sinh_pos_iff.mpr (by norm_num)).ne'
  have hRHS : ω ^ 2 / (8 * Real.pi) *
      Complex.sinh (ω * z * (1 / 2 - y)) / Complex.sinh (ω * z / 2) = 1 / (8 * (Real.pi : ℂ)) := by
    dsimp [ω, z, y]; norm_num; field_simp [hsh]
  have hRHS_ne : (1 / (8 * (Real.pi : ℂ))) ≠ 0 :=
    div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  refine ⟨one_ne_zero, one_ne_zero, hne, ⟨le_rfl, zero_le_one⟩, fun ht ↦ ?_, fun hts ↦ ?_⟩
  · have hzero : (fun M : ℕ ↦ ∑ m ∈ Finset.Icc 1 M,
        (m : ℂ) * (Real.sin (2 * Real.pi * (m : ℝ) * y) : ℂ) /
          (z ^ 2 + 4 * Real.pi ^ 2 / ω ^ 2 * (m : ℂ) ^ 2)) = fun _ ↦ 0 := by
      ext M; simp [y]
    rw [hzero, hRHS] at ht
    exact hRHS_ne (tendsto_nhds_unique tendsto_const_nhds ht).symm
  · have hzero : (∑' m : ℕ+, (m : ℂ) * (Real.sin (2 * Real.pi * (m : ℝ) * y) : ℂ) /
        (z ^ 2 + 4 * Real.pi ^ 2 / ω ^ 2 * (m : ℂ) ^ 2)) = 0 := by simp [y]
    rw [hzero, hRHS] at hts
    exact hRHS_ne hts.symm

/-- Boundary counterexample to `ψ_x(z) = 1 - ω * z * exp (ω * z * y) / (exp (ω * z) - 1)`
(`main.tex:521–554, 1148–1167`) at `y = 0 ∈ [0, 1]` (with `ω = 1, z = 1`): the unordered series
is not `Summable`, and the symmetric partial sums converge to `1 - cosh(1/2) / (2 * sinh(1/2))`,
differing from the source value by `-1 / 2`. (Repaired for `y ∈ (0, 1)` in
`psi_bernoulli_genfun`.) -/
theorem psi_bernoulli_zero_erratum :
    let ω : ℂ := 1
    let z : ℂ := 1
    let y : ℝ := 0
    ω ≠ 0 ∧ z ≠ 0 ∧ (∀ m : ℤ, m ≠ 0 → 2 * Real.pi * Complex.I * m / ω ≠ z) ∧
      y ∈ Set.Icc (0 : ℝ) 1 ∧
      (¬ Summable (fun m : {m : ℤ // m ≠ 0} ↦
        Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (y : ℂ)) *
          (z / (2 * Real.pi * Complex.I * (m.1 : ℂ) / ω - z)))) ∧
      ¬ Tendsto
          (fun M : ℕ ↦
            zetaGenFunFinite ((Finset.Icc (-(M : ℤ)) M).erase 0)
              (fun m : ℤ ↦ 2 * Real.pi * Complex.I * m / ω)
              (fun m : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I * m * y)) z)
          atTop
          (nhds (1 - ω * z * Complex.exp (ω * z * y) / (Complex.exp (ω * z) - 1))) := by
  intro ω z y
  have hne : ∀ m : ℤ, m ≠ 0 → 2 * Real.pi * Complex.I * m / ω ≠ z := fun m hm heq ↦ by
    have him : m = 0 := by simpa [ω, z] using congrArg Complex.im heq
    exact hm him
  refine ⟨one_ne_zero, one_ne_zero, hne, ⟨le_rfl, zero_le_one⟩, fun hsum ↦ ?_, fun ht ↦ ?_⟩
  · have hinj : Function.Injective (fun m : ℕ+ ↦ (⟨(m : ℤ), Int.natCast_ne_zero.mpr m.ne_zero⟩ :
        {m : ℤ // m ≠ 0})) := fun a b h ↦ PNat.coe_injective (by simpa using congrArg Subtype.val h)
    have hnat_norm : Summable (fun m : ℕ+ ↦ ‖1 / (2 * Real.pi * Complex.I * (m : ℂ) - 1)‖) :=
      (hsum.norm.comp_injective hinj).congr fun m ↦ by simp [ω, z, y]
    have hinv_pnat : Summable (fun m : ℕ+ ↦ (1 : ℝ) / (m : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
        (hnat_norm.mul_left (2 * Real.pi + 1))
      have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr m.pos
      have hden_le : ‖2 * Real.pi * Complex.I * (m : ℂ) - 1‖ ≤ (2 * Real.pi + 1) * (m : ℝ) := by
        calc ‖2 * Real.pi * Complex.I * (m : ℂ) - 1‖
            ≤ ‖2 * Real.pi * Complex.I * (m : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 * Real.pi * (m : ℝ) + 1 := by simp
          _ ≤ 2 * Real.pi * (m : ℝ) + 1 * (m : ℝ) := by linarith
          _ = (2 * Real.pi + 1) * (m : ℝ) := by ring
      have hm_ne : (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) - 1) ≠ 0 :=
        sub_ne_zero.mpr (by simpa [ω, z] using hne m (Int.natCast_ne_zero.mpr m.ne_zero))
      have hden_pos : 0 < ‖2 * Real.pi * Complex.I * (m : ℂ) - 1‖ := norm_pos_iff.mpr hm_ne
      rw [norm_div, norm_one]
      calc (1 : ℝ) / (m : ℝ)
          = (2 * Real.pi + 1) * (1 / ((2 * Real.pi + 1) * (m : ℝ))) := by
              field_simp [show (2 * Real.pi + 1 : ℝ) ≠ 0 by positivity,
                (by positivity : (0 : ℝ) < m).ne']
        _ ≤ (2 * Real.pi + 1) * (1 / ‖2 * Real.pi * Complex.I * (m : ℂ) - 1‖) := by gcongr
    have hnat : Summable (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
      have h' : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) :=
        (Equiv.pnatEquivNat.symm.summable_iff.mpr hinv_pnat).congr fun k ↦ by
          simp [Equiv.pnatEquivNat_symm_apply, one_div]
      exact (summable_nat_add_iff 1).mp h'
    exact Real.not_summable_natCast_inv hnat
  · have hcos := oberhettinger_cos_hasSum (ω := 1) (z := 1) one_ne_zero one_ne_zero
      (by simpa [ω, z] using hne) (y := 0) ⟨le_rfl, zero_le_one⟩
    have hcos_nat : Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc 1 M,
        2 / (1 + 4 * Real.pi ^ 2 * (m : ℂ) ^ 2)) atTop
        (nhds ((1 / 2 : ℂ) * Complex.cosh (1 / 2) / Complex.sinh (1 / 2) - 1)) := by
      have hnat := (Equiv.pnatEquivNat.symm.hasSum_iff.mpr hcos).tendsto_sum_nat
      have hnat' : Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.range M,
          2 / (1 + 4 * (Real.pi : ℂ) ^ 2 * ((m + 1 : ℕ) : ℂ) ^ 2)) atTop
          (nhds ((1 / 2 : ℂ) * Complex.cosh (1 / 2) / Complex.sinh (1 / 2) - 1)) := by
        simpa [ω, z, y, Equiv.pnatEquivNat_symm_apply] using hnat
      refine hnat'.congr fun M ↦ ?_
      rw [show Finset.Icc 1 M = Finset.Ico 1 (M + 1) from rfl, Finset.sum_Ico_eq_sum_range]
      simp [add_comm]
    have hpsi_lim : Tendsto
        (fun M : ℕ ↦
          zetaGenFunFinite ((Finset.Icc (-(M : ℤ)) M).erase 0)
            (fun m : ℤ ↦ 2 * Real.pi * Complex.I * m / ω)
            (fun m : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I * m * y)) z)
        atTop (nhds (-((1 / 2 : ℂ) * Complex.cosh (1 / 2) / Complex.sinh (1 / 2) - 1))) := by
      refine hcos_nat.neg.congr fun M ↦ ?_
      rw [zetaGenFunFinite_apply, sum_erase_zero_Icc_eq_add_err M, ← Finset.sum_add_distrib,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmZ : (m : ℤ) ≠ 0 := by omega
      have h1 : 2 * Real.pi * Complex.I * (m : ℂ) - 1 ≠ 0 :=
        sub_ne_zero.mpr (by simpa [ω, z] using hne m hmZ)
      have h2 : -2 * Real.pi * Complex.I * (m : ℂ) - 1 ≠ 0 :=
        sub_ne_zero.mpr (by simpa [ω, z] using hne (-m) (neg_ne_zero.mpr hmZ))
      have hx : 2 * Real.pi * Complex.I * -(m : ℂ) - 1 =
          -2 * Real.pi * Complex.I * (m : ℂ) - 1 := by ring
      have hden2 : (2 * Real.pi * Complex.I * (m : ℂ) - 1) *
          (-2 * Real.pi * Complex.I * (m : ℂ) - 1) =
          1 + 4 * (Real.pi : ℂ) ^ 2 * (m : ℂ) ^ 2 := by
        calc (2 * Real.pi * Complex.I * (m : ℂ) - 1) *
              (-2 * Real.pi * Complex.I * (m : ℂ) - 1)
            = 1 - 4 * (Real.pi : ℂ) ^ 2 * Complex.I ^ 2 * (m : ℂ) ^ 2 := by ring
          _ = 1 + 4 * (Real.pi : ℂ) ^ 2 * (m : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
      dsimp [ω, z, y]
      simp only [Int.cast_neg, Int.cast_natCast, mul_zero, Complex.exp_zero, div_one, one_mul]
      rw [hx, one_div_add_one_div h1 h2, hden2]
      ring
    have heq := tendsto_nhds_unique hpsi_lim ht
    dsimp [ω, z, y] at heq
    have hexp1 : Complex.exp 1 = Complex.exp (1 / 2) * Complex.exp (1 / 2) := by
      rw [← Complex.exp_add]; norm_num
    have hexp12 : Complex.exp (1 / 2 : ℂ) ≠ 0 := Complex.exp_ne_zero _
    have hexp_sub : Complex.exp (1 : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (fun h0 ↦ by
      have hre := congrArg Complex.re h0
      rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp] at hre
      simp only [Complex.ofReal_re] at hre
      linarith [Real.one_lt_exp_iff.mpr zero_lt_one])
    have hsh : Complex.sinh (1 / 2 : ℂ) ≠ 0 := fun h0 ↦ hexp_sub <| by
      rw [Complex.sinh, div_eq_zero_iff] at h0
      rcases h0 with hs | hs
      · rw [Complex.exp_neg] at hs
        have hsq : Complex.exp (1 / 2 : ℂ) * Complex.exp (1 / 2 : ℂ) = 1 := by
          have := congrArg (Complex.exp (1 / 2 : ℂ) * ·) (sub_eq_zero.mp hs)
          simpa [mul_inv_cancel₀ hexp12] using this
        rw [← hexp1] at hsq; exact sub_eq_zero.mpr hsq
      · norm_num at hs
    rw [Complex.cosh, Complex.sinh, Complex.exp_neg, mul_one, hexp1] at heq
    have hsub := sub_eq_zero.mpr heq
    have he1sq : (Complex.exp (1 / 2 : ℂ)) ^ 2 - 1 ≠ 0 := by
      simpa [sq, hexp1] using hexp_sub
    rw [mul_zero, Complex.exp_zero, mul_one] at hsub
    field_simp [hexp12, he1sq, show Complex.exp (1 / 2) - (Complex.exp (1 / 2))⁻¹ ≠ 0 by
      simpa [Complex.sinh, Complex.exp_neg] using hsh] at hsub
    exact he1sq (by linear_combination -hsub)

/-- Boundary counterexample to `N = 1` Bernoulli polynomial convolutions (`eq:Bernoulli 2 terms`
and `thm:Bernoulli n terms`, `main.tex:527–542`) at `n = 2`, `ω = ![1, I]`, `y = ![0, 0]`:
the `i = 0` unordered series is not `Summable`, while the combined symmetric partial sums in both
`bernoulli_n_fold_conv_one` and `bernoulli_two_fold_conv_one` vanish identically (`≡ 0`) for every
truncation `M : ℕ`, contradicting the nonzero left-hand sides `1 / 4` and `I / 4`. -/
theorem bernoulli_n_terms_one_zero_erratum :
    let n : ℕ := 2
    let ω : Fin n → ℂ := ![1, Complex.I]
    let y : Fin n → ℝ := ![0, 0]
    (∀ i j, i ≠ j → (ω i / ω j).im ≠ 0) ∧ (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧
      (¬ Summable (fun m : {m : ℤ // m ≠ 0} ↦
        (Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (y 0 : ℂ)) /
          (2 * Real.pi * Complex.I * (m.1 : ℂ) / ω 0)) *
          ∏ j ∈ Finset.univ.erase (0 : Fin n),
            Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (ω j / ω 0) * (y j : ℂ)) /
              (Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (ω j / ω 0)) - 1))) ∧
      (¬ Tendsto
          (fun M : ℕ ↦ -∑ i : Fin n, (1 / ω i) *
            ∑ m ∈ (Finset.Icc (-(M : ℤ)) M).erase 0,
              (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (y i : ℂ)) /
                (2 * Real.pi * Complex.I * (m : ℂ) / ω i)) *
                ∏ j ∈ Finset.univ.erase i,
                  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (ω j / ω i) * (y j : ℂ)) /
                    (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (ω j / ω i)) - 1))
          atTop
          (nhds (∑ k ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.range (1 + n)).filter
              (fun k ↦ ∑ i, k i = n),
            ∏ i : Fin n, ω i ^ ((k i : ℤ) - 1) *
              (bernoulliFun (k i) (y i) : ℂ) / ((k i).factorial : ℂ)))) ∧
      (¬ Tendsto
          (fun M : ℕ ↦
            -(ω 0) * ∑ m ∈ (Finset.Icc (-(M : ℤ)) M).erase 0,
                (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (y 1 : ℂ)) /
                  (2 * Real.pi * Complex.I * (m : ℂ) / ω 1)) *
                  (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (ω 0 / ω 1) * (y 0 : ℂ)) /
                    (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (ω 0 / ω 1)) - 1)) -
              (ω 1) * ∑ m ∈ (Finset.Icc (-(M : ℤ)) M).erase 0,
                (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (y 0 : ℂ)) /
                  (2 * Real.pi * Complex.I * (m : ℂ) / ω 0)) *
                  (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (ω 1 / ω 0) * (y 1 : ℂ)) /
                    (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (ω 1 / ω 0)) - 1)))
          atTop
          (nhds (∑ k ∈ Finset.range 3,
            ω 0 ^ k * (bernoulliFun k (y 0) : ℂ) / (k.factorial : ℂ) *
              (ω 1 ^ (2 - k) * (bernoulliFun (2 - k) (y 1) : ℂ) /
                ((2 - k).factorial : ℂ))))) := by
  intro n ω y
  have hω_im : ∀ i j, i ≠ j → (ω i / ω j).im ≠ 0 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [ω] at hij ⊢
  have hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> exact ⟨le_rfl, zero_le_one⟩
  refine ⟨hω_im, hy, fun hsum ↦ ?_, ?_, ?_⟩
  · have hinj : Function.Injective (fun m : ℕ+ ↦ (⟨(m : ℤ), Int.natCast_ne_zero.mpr m.ne_zero⟩ :
        {m : ℤ // m ≠ 0})) := fun a b h ↦ PNat.coe_injective (by simpa using congrArg Subtype.val h)
    have hp_norm : Summable (fun m : ℕ+ ↦
        ‖(1 / (2 * Real.pi * Complex.I * (m : ℂ))) *
          (1 / (Complex.exp (-2 * Real.pi * (m : ℂ)) - 1))‖) := by
      refine (hsum.norm.comp_injective hinj).congr fun m ↦ ?_
      have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      have hI2 : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * Complex.I =
          -2 * Real.pi * (m : ℂ) := by
        ring_nf; rw [Complex.I_sq]; ring
      dsimp only [Function.comp_apply, n, ω, y]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        he0, Finset.prod_singleton, Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_one,
        Int.cast_natCast]
      rw [hI2]
    have hinv_pnat : Summable (fun m : ℕ+ ↦ (1 : ℝ) / (m : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
        (hp_norm.mul_left (2 * Real.pi))
      have hexp_lt : Real.exp (-2 * Real.pi * (m : ℝ)) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, (by positivity : (0 : ℝ) < m)])
      have hexp_pos : 0 < Real.exp (-2 * Real.pi * (m : ℝ)) := Real.exp_pos _
      have hsub_pos : 0 < 1 - Real.exp (-2 * Real.pi * (m : ℝ)) := sub_pos.mpr hexp_lt
      have hsub_le : 1 - Real.exp (-2 * Real.pi * (m : ℝ)) ≤ 1 := by linarith
      have hnrm : ‖Complex.exp (-2 * Real.pi * (m : ℂ)) - 1‖ =
          1 - Real.exp (-2 * Real.pi * (m : ℝ)) := by
        rw [show -2 * (Real.pi : ℂ) * (m : ℂ) = ((-2 * Real.pi * (m : ℝ) : ℝ) : ℂ) by
            push_cast; ring, ← Complex.ofReal_exp,
          show (Complex.ofReal (Real.exp (-2 * Real.pi * (m : ℝ))) : ℂ) - 1 =
            -((1 - Real.exp (-2 * Real.pi * (m : ℝ)) : ℝ) : ℂ) by push_cast; ring,
          norm_neg, Complex.norm_real, Real.norm_of_nonneg hsub_pos.le]
      rw [norm_mul, norm_div, norm_div, norm_one, hnrm,
        show ‖2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)‖ = 2 * Real.pi * (m : ℝ) by simp]
      have hge1 : 1 ≤ 1 / (1 - Real.exp (-2 * Real.pi * (m : ℝ))) :=
        one_le_one_div hsub_pos hsub_le
      calc (1 : ℝ) / (m : ℝ)
          = (2 * Real.pi) * ((1 / (2 * Real.pi * (m : ℝ))) * 1) := by
              field_simp [Real.pi_ne_zero, (by positivity : (0 : ℝ) < m).ne']
        _ ≤ (2 * Real.pi) *
              ((1 / (2 * Real.pi * (m : ℝ))) * (1 / (1 - Real.exp (-2 * Real.pi * (m : ℝ))))) := by
            gcongr
    have hnat : Summable (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
      have h' : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) :=
        (Equiv.pnatEquivNat.symm.summable_iff.mpr hinv_pnat).congr fun k ↦ by
          simp [Equiv.pnatEquivNat_symm_apply, one_div]
      exact (summable_nat_add_iff 1).mp h'
    exact Real.not_summable_natCast_inv hnat
  · have hsymm_zero : ∀ M : ℕ, (-∑ i : Fin n, (1 / ω i) *
        ∑ m ∈ (Finset.Icc (-(M : ℤ)) M).erase 0,
          (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (y i : ℂ)) /
            (2 * Real.pi * Complex.I * (m : ℂ) / ω i)) *
            ∏ j ∈ Finset.univ.erase i,
              Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (ω j / ω i) * (y j : ℂ)) /
                (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (ω j / ω i)) - 1)) = 0 := by
      intro M
      have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      rw [neg_eq_zero, Fin.sum_univ_two, he0, he1]
      simp only [ω, y, Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_one]
      rw [sum_erase_zero_Icc_eq_add_err M, sum_erase_zero_Icc_eq_add_err M, one_mul,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
      have hE_ne : Complex.exp (2 * Real.pi * (m : ℂ)) - 1 ≠ 0 := fun h0 ↦ by
        have hre := congrArg Complex.re (sub_eq_zero.mp h0)
        rw [show 2 * (Real.pi : ℂ) * (m : ℂ) = ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) by
            push_cast; ring, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.one_re] at hre
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        linarith [Real.one_lt_exp_iff.mpr (by positivity : 0 < 2 * Real.pi * (m : ℝ))]
      have hE_ne' : 1 - Complex.exp (2 * Real.pi * (m : ℂ)) ≠ 0 :=
        sub_ne_zero.mpr (fun h0 ↦ hE_ne (sub_eq_zero.mpr h0.symm))
      have hEn : Complex.exp (-2 * Real.pi * (m : ℂ)) =
          (Complex.exp (2 * Real.pi * (m : ℂ)))⁻¹ := by
        rw [← Complex.exp_neg]; congr 1; ring
      have hEn_ne : (Complex.exp (2 * Real.pi * (m : ℂ)))⁻¹ - 1 ≠ 0 := fun h0 ↦
        hE_ne (sub_eq_zero.mpr (inv_inj.mp (by simpa using (sub_eq_zero.mp h0).symm)))
      have harg0p : 2 * Real.pi * Complex.I * (m : ℂ) * Complex.I =
          -2 * Real.pi * (m : ℂ) := by ring_nf; rw [Complex.I_sq]; ring
      have harg0n : 2 * Real.pi * Complex.I * (-(m : ℤ) : ℂ) * Complex.I =
          2 * Real.pi * (m : ℂ) := by push_cast; ring_nf; rw [Complex.I_sq]; ring
      have harg1p : 2 * Real.pi * Complex.I * (m : ℂ) * (1 / Complex.I) =
          2 * Real.pi * (m : ℂ) := by
        field_simp [Complex.I_ne_zero]
      have harg1n : 2 * Real.pi * Complex.I * (-(m : ℤ) : ℂ) * (1 / Complex.I) =
          -2 * Real.pi * (m : ℂ) := by
        push_cast; field_simp [Complex.I_ne_zero]
      have hden1p : 2 * Real.pi * Complex.I * (m : ℂ) / Complex.I = 2 * Real.pi * (m : ℂ) := by
        field_simp [Complex.I_ne_zero]
      have hden1n : 2 * Real.pi * Complex.I * (-(m : ℤ) : ℂ) / Complex.I =
          -2 * Real.pi * (m : ℂ) := by
        push_cast; field_simp [Complex.I_ne_zero]
      simp only [Int.cast_neg, Int.cast_natCast]
      rw [harg0p, show 2 * Real.pi * Complex.I * -(m : ℂ) * Complex.I =
          2 * Real.pi * (m : ℂ) by simpa using harg0n,
        harg1p, show 2 * Real.pi * Complex.I * -(m : ℂ) * (1 / Complex.I) =
          -2 * Real.pi * (m : ℂ) by simpa using harg1n,
        hden1p, show 2 * Real.pi * Complex.I * -(m : ℂ) / Complex.I =
          -2 * Real.pi * (m : ℂ) by simpa using hden1n, hEn]
      have h2pi : (2 * (Real.pi : ℂ) * (m : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hm0
      field_simp [h2pi, Complex.I_ne_zero, hE_ne, hE_ne', hEn_ne, Complex.exp_ne_zero _]
      ring
    have heq_set : (Fintype.piFinset fun _ : Fin 2 ↦ Finset.range 3).filter
        (fun k ↦ ∑ i, k i = 2) = {![2, 0], ![1, 1], ![0, 2]} := by
      ext k; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        Fin.sum_univ_two, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hklt, hsum⟩
        have h0 := hklt 0; have h1 := hklt 1
        have hfin : (k 0 = 2 ∧ k 1 = 0) ∨ (k 0 = 1 ∧ k 1 = 1) ∨ (k 0 = 0 ∧ k 1 = 2) := by omega
        rcases hfin with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
        · left; ext i; fin_cases i <;> simp [h2, h3]
        · right; left; ext i; fin_cases i <;> simp [h2, h3]
        · right; right; ext i; fin_cases i <;> simp [h2, h3]
      · rintro (rfl | rfl | rfl) <;> refine ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩
    have hLHS : ∑ k ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.range (1 + n)).filter
          (fun k ↦ ∑ i, k i = n),
        ∏ i : Fin n, ω i ^ ((k i : ℤ) - 1) *
          (bernoulliFun (k i) (y i) : ℂ) / ((k i).factorial : ℂ) = (1 / 4 : ℂ) := by
      dsimp only [n]
      rw [show 1 + 2 = 3 by rfl, heq_set, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Fin.prod_univ_two, ω, y, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, bernoulliFun_zero, bernoulliFun_one, bernoulliFun_two]
      norm_num [Nat.factorial]; ring
    intro ht
    have hconst : Tendsto (fun _ : ℕ ↦ (0 : ℂ)) atTop (nhds 0) := tendsto_const_nhds
    simp_rw [hsymm_zero] at ht
    have h0 : (0 : ℂ) = 1 / 4 := tendsto_nhds_unique hconst (hLHS ▸ ht)
    norm_num at h0
  · have hsymm_zero : ∀ M : ℕ,
        -(ω 0) * ∑ m ∈ (Finset.Icc (-(M : ℤ)) M).erase 0,
            (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (y 1 : ℂ)) /
              (2 * Real.pi * Complex.I * (m : ℂ) / ω 1)) *
              (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (ω 0 / ω 1) * (y 0 : ℂ)) /
                (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (ω 0 / ω 1)) - 1)) -
          (ω 1) * ∑ m ∈ (Finset.Icc (-(M : ℤ)) M).erase 0,
            (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (y 0 : ℂ)) /
              (2 * Real.pi * Complex.I * (m : ℂ) / ω 0)) *
              (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (ω 1 / ω 0) * (y 1 : ℂ)) /
                (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (ω 1 / ω 0)) - 1)) = 0 := by
      intro M
      simp only [ω, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_one, neg_mul, one_mul]
      rw [sum_erase_zero_Icc_eq_add_err M, sum_erase_zero_Icc_eq_add_err M,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
        sub_eq_add_neg, ← neg_add, ← Finset.sum_add_distrib, neg_eq_zero]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
      have hE_ne : Complex.exp (2 * Real.pi * (m : ℂ)) - 1 ≠ 0 := fun h0 ↦ by
        have hre := congrArg Complex.re (sub_eq_zero.mp h0)
        rw [show 2 * (Real.pi : ℂ) * (m : ℂ) = ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) by
            push_cast; ring, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.one_re] at hre
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        linarith [Real.one_lt_exp_iff.mpr (by positivity : 0 < 2 * Real.pi * (m : ℝ))]
      have hE_ne' : 1 - Complex.exp (2 * Real.pi * (m : ℂ)) ≠ 0 :=
        sub_ne_zero.mpr (fun h0 ↦ hE_ne (sub_eq_zero.mpr h0.symm))
      have hEn : Complex.exp (-2 * Real.pi * (m : ℂ)) =
          (Complex.exp (2 * Real.pi * (m : ℂ)))⁻¹ := by
        rw [← Complex.exp_neg]; congr 1; ring
      have hEn_ne : (Complex.exp (2 * Real.pi * (m : ℂ)))⁻¹ - 1 ≠ 0 := fun h0 ↦
        hE_ne (sub_eq_zero.mpr (inv_inj.mp (by simpa using (sub_eq_zero.mp h0).symm)))
      have harg0p : 2 * Real.pi * Complex.I * (m : ℂ) * Complex.I =
          -2 * Real.pi * (m : ℂ) := by ring_nf; rw [Complex.I_sq]; ring
      have harg0n : 2 * Real.pi * Complex.I * (-(m : ℤ) : ℂ) * Complex.I =
          2 * Real.pi * (m : ℂ) := by push_cast; ring_nf; rw [Complex.I_sq]; ring
      have harg1p : 2 * Real.pi * Complex.I * (m : ℂ) * (1 / Complex.I) =
          2 * Real.pi * (m : ℂ) := by
        field_simp [Complex.I_ne_zero]
      have harg1n : 2 * Real.pi * Complex.I * (-(m : ℤ) : ℂ) * (1 / Complex.I) =
          -2 * Real.pi * (m : ℂ) := by
        push_cast; field_simp [Complex.I_ne_zero]
      have hden1p : 2 * Real.pi * Complex.I * (m : ℂ) / Complex.I = 2 * Real.pi * (m : ℂ) := by
        field_simp [Complex.I_ne_zero]
      have hden1n : 2 * Real.pi * Complex.I * (-(m : ℤ) : ℂ) / Complex.I =
          -2 * Real.pi * (m : ℂ) := by
        push_cast; field_simp [Complex.I_ne_zero]
      simp only [Int.cast_neg, Int.cast_natCast]
      rw [harg0p, show 2 * Real.pi * Complex.I * -(m : ℂ) * Complex.I =
          2 * Real.pi * (m : ℂ) by simpa using harg0n,
        harg1p, show 2 * Real.pi * Complex.I * -(m : ℂ) * (1 / Complex.I) =
          -2 * Real.pi * (m : ℂ) by simpa using harg1n,
        hden1p, show 2 * Real.pi * Complex.I * -(m : ℂ) / Complex.I =
          -2 * Real.pi * (m : ℂ) by simpa using hden1n, hEn]
      have h2pi : (2 * (Real.pi : ℂ) * (m : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hm0
      field_simp [h2pi, Complex.I_ne_zero, hE_ne, hE_ne', hEn_ne, Complex.exp_ne_zero _]
      ring
    have hLHS : ∑ k ∈ Finset.range 3,
        ω 0 ^ k * (bernoulliFun k (y 0) : ℂ) / (k.factorial : ℂ) *
          (ω 1 ^ (2 - k) * (bernoulliFun (2 - k) (y 1) : ℂ) / ((2 - k).factorial : ℂ)) =
        Complex.I / 4 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, ω, y,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, bernoulliFun_zero,
        bernoulliFun_one, bernoulliFun_two]
      norm_num [Nat.factorial]; ring
    intro ht
    have hconst : Tendsto (fun _ : ℕ ↦ (0 : ℂ)) atTop (nhds 0) := tendsto_const_nhds
    simp_rw [hsymm_zero] at ht
    have h0 := congrArg Complex.im (tendsto_nhds_unique hconst (hLHS ▸ ht))
    norm_num at h0

end Papers.arxiv_2107_06457
