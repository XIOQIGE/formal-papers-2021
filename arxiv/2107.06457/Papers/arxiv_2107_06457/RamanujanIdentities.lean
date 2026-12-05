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
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2107_06457.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Papers.arxiv_2107_06457.InfiniteConv

/-!
# Ramanujan's Identity for Odd Zeta Values and Generalizations

Formalizes cotangent/coth generating-function specializations, the generalized Ramanujan
identity (`thm:Generalized Ramanujan`, `eq:Ramanujan extended`), Berndt–Straub's `coth`
identity, Ramanujan's $\zeta(2n+1)$ formula ($n \in \mathbb{Z} \setminus \{0\}$, `thm`,
`eq:Ramanujan_main`), Lerch's `eq1.1`, Dedekind eta modularity & log form, Eisenstein divisor
series, and `Ramanujan_zeta`, all under standard Lean axioms.
-/

open Complex Filter
open scoped ArithmeticFunction.sigma BigOperators MatrixGroups Real

public section

namespace Papers.arxiv_2107_06457

/-! ### Shared elementary helpers and cotangent generating-function bridges -/

private lemma complex_sqrt_sq (z : ℂ) : (Complex.sqrt z) ^ 2 = z := by
  by_cases hz : z = 0; · subst hz; simp
  rw [sqrt_eq_exp hz, ← exp_nat_mul,
    show (2 : ℕ) * (Complex.log z / 2) = Complex.log z by push_cast; ring, exp_log hz]

private lemma coth_sq_pi_sqrt_eval {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ+) {z : ℂ}
    (hz : z = -(((Real.pi * (n : ℝ)) ^ 2 * (a / b) : ℝ) : ℂ)) :
    Complex.sqrt z * Complex.cot (Complex.sqrt z) = (Real.pi : ℂ) * (n : ℂ) *
      (Real.sqrt (a / b) : ℂ) * (Real.coth (Real.pi * (n : ℝ) * Real.sqrt (a / b)) : ℂ) := by
  have hr : 0 ≤ (Real.pi * (n : ℝ)) ^ 2 * (a / b) := by positivity
  subst hz; rw [sqrt_neg_of_nonneg (zero_le_real.mpr hr), sqrt_of_nonneg (zero_le_real.mpr hr),
    ofReal_re, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), mul_comm I _,
    Complex.cot, cos_mul_I, sin_mul_I, Real.coth_def]; push_cast [ofReal_cosh, ofReal_sinh]
  field_simp [ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr
    (by positivity : 0 < Real.pi * (n : ℝ) * Real.sqrt (a / b))).ne', I_ne_zero]

private lemma pnat_zeta_eq {p : ℕ} (hp : 1 < p) :
    ∑' n : ℕ+, (1 : ℂ) / (n : ℂ) ^ p = riemannZeta p := by
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ p),
    zeta_eq_tsum_one_div_nat_add_one_cpow (by exact_mod_cast hp)]
  exact tsum_congr fun _ ↦ by simp [cpow_natCast, Nat.cast_add_one]

private lemma neg_one_pow_sq (n : ℕ) : ((-1 : ℂ) ^ n) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

private lemma neg_one_zpow_eq_of_sub_two_mul (m : ℤ) {a b : ℤ} (h : a - b = 2 * m) :
    (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
  rw [show a = b + 2 * m by omega, zpow_add₀ (by norm_num), zpow_mul]; simp

private lemma sum_range_add_two_split (f : ℕ → ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 2), f k = f 0 + ∑ k ∈ Finset.Icc 1 n, f k + f (n + 1) := by
  rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n),
    show Finset.Ico 1 (n + 1) = Finset.Icc 1 n by ext; simp]

private lemma pi_pow_eq_mul_pow {α β : ℝ} (hαβ : α * β = Real.pi ^ 2) (n : ℕ) :
    (Real.pi : ℂ) ^ (2 * n + 2) = (α : ℂ) ^ (n + 1) * (β : ℂ) ^ (n + 1) := by
  rw [← mul_pow, show (α : ℂ) * β = (Real.pi : ℂ) ^ 2 by exact_mod_cast hαβ, ← pow_mul]; congr 1

private lemma tsum_zpow_neg_div_exp (γ : ℝ) (n : ℕ) :
    ∑' m : ℕ+, (m : ℂ) ^ (-2 * (n : ℤ) - 1) / (Complex.exp (2 * (γ : ℂ) * m) - 1) =
      ∑' m : ℕ+, 1 / ((m : ℂ) ^ (2 * n + 1) * (Complex.exp (2 * (γ : ℂ) * m) - 1)) :=
  tsum_congr fun _ ↦ by
    rw [show (-2 * (n : ℤ) - 1 : ℤ) = -((2 * n + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
      ← one_div, div_div]

private lemma sq_pi_div_ne_neg_sq_pi_div {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m n : ℕ+) :
    ((m : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2) / (β : ℂ) ≠
      -((n : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2) / (α : ℂ) := fun h ↦ by
  have hre := congrArg Complex.re h; norm_cast at hre
  simp only [PNat.pow_coe, Nat.cast_pow, neg_div] at hre
  linarith [show 0 < (m : ℝ) ^ 2 * Real.pi ^ 2 / β + (n : ℝ) ^ 2 * Real.pi ^ 2 / α by positivity]

/-- Cotangent generating-function identity for `x_n = n^2 * π^2 / β`. -/
theorem zetaGenFun_sq_pi_div {β : ℝ} (hβ : 0 < β) {z : ℂ} (hz0 : z ≠ 0)
    (hz : ∀ n : ℕ+, ((n : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2) / (β : ℂ) ≠ z) :
    zetaGenFun (fun n : ℕ+ ↦ ((n : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2) / (β : ℂ)) (fun _ ↦ 1) z =
      (1 - Complex.sqrt ((β : ℂ) * z) * Complex.cot (Complex.sqrt ((β : ℂ) * z))) / 2 := by
  have ⟨hpi, hβc⟩ : (Real.pi : ℂ) ≠ 0 ∧ (β : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, hβ.ne']
  let w : ℂ := Complex.sqrt ((β : ℂ) * z) / (Real.pi : ℂ)
  have hw2 : w ^ 2 = (β : ℂ) * z / (Real.pi : ℂ) ^ 2 := by rw [div_pow, complex_sqrt_sq]
  have hw' : w ∈ integerComplement := fun ⟨k, hk⟩ ↦ by
    have hsq : (β : ℂ) * z / (Real.pi : ℂ) ^ 2 = ((k : ℤ) : ℂ) ^ 2 := by rw [← hw2, hk]
    have hk0 : k ≠ 0 := by rintro rfl; simp [hpi, hβc, hz0] at hsq
    let m : ℕ+ := ⟨k.natAbs, Int.natAbs_pos.mpr hk0⟩; refine hz m ?_
    have hm : (m : ℂ) ^ 2 = ((k : ℤ) : ℂ) ^ 2 := by
      dsimp [m]; rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq k, Int.cast_pow]
    rw [hm, ← hsq]; field_simp [hβc, hpi]
  have hs : Summable (fun n : ℕ+ ↦ 1 / (w - (n : ℂ)) + 1 / (w + (n : ℂ))) := by
    rw [← Equiv.pnatEquivNat.symm.summable_iff]
    exact (summable_cotTerm hw').congr fun _ ↦ by simp [w, cotTerm, Nat.cast_add_one]
  have hterm : ∀ n : ℕ+, w * (1 / (w - (n : ℂ)) + 1 / (w + (n : ℂ))) =
      -2 * (1 * (z / (((n : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2) / (β : ℂ) - z))) := fun n ↦ by
    have hpn : w + (n : ℂ) ≠ 0 := integerComplement_add_ne_zero hw' (n : ℤ)
    have hmn : w - (n : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ hw' ⟨n, by simpa using h.symm⟩
    have hn : (n : ℂ) ^ 2 - w ^ 2 ≠ 0 := fun h0 ↦ mul_ne_zero hmn hpn (by linear_combination -h0)
    rw [show w * (1 / (w - (n : ℂ)) + 1 / (w + (n : ℂ))) = -(2 * w ^ 2 / ((n : ℂ) ^ 2 - w ^ 2))
      by field_simp [hmn, hpn, hn]; ring, hw2]; field_simp [hpi, hβc, sub_ne_zero.mpr (hz n)]
  rw [show Complex.sqrt ((β : ℂ) * z) = (Real.pi : ℂ) * w by dsimp [w]; field_simp [hpi],
    mul_assoc, mul_left_comm (Real.pi : ℂ) w, cot_series_rep hw', mul_add, ← hs.tsum_mul_left,
    mul_one_div_cancel (integerComplement.ne_zero hw'), tsum_congr hterm, tsum_mul_left,
    ← zetaGenFun_apply]; ring

/-- Cotangent generating-function identity for `y_n = -n^2 * π^2 / α`. -/
theorem zetaGenFun_neg_sq_pi_div {α : ℝ} (hα : 0 < α) {z : ℂ} (hz0 : z ≠ 0)
    (hz : ∀ n : ℕ+, -((n : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2) / (α : ℂ) ≠ z) :
    zetaGenFun (fun n : ℕ+ ↦ -((n : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2) / (α : ℂ)) (fun _ ↦ 1) z =
      (1 - Complex.sqrt (-(α : ℂ) * z) * Complex.cot (Complex.sqrt (-(α : ℂ) * z))) / 2 := by
  have h := zetaGenFun_sq_pi_div hα (neg_ne_zero.mpr hz0)
    fun n h ↦ hz n (by rw [neg_div, h, neg_neg])
  rw [mul_neg, ← neg_mul] at h; rw [← h, zetaGenFun_apply, zetaGenFun_apply]
  exact tsum_congr fun n ↦ by rw [show -((n : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2) / (α : ℂ) - z =
    -(((n : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2) / (α : ℂ) - (-z)) by ring, div_neg, neg_div]

/-- Specialization of `zetaGenFun_sq_pi_div` at negative nodes `y_n = -n^2 * π^2 / α`. -/
theorem zetaGenFun_sq_pi_div_at_neg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ+) :
    zetaGenFun (fun m : ℕ+ ↦ ((m : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2) / (β : ℂ)) (fun _ ↦ 1)
        (-((n : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2) / (α : ℂ)) =
      (1 - (Real.pi : ℂ) * (n : ℂ) * (Real.sqrt (β / α) : ℂ) *
        (Real.coth (Real.pi * (n : ℝ) * Real.sqrt (β / α)) : ℂ)) / 2 := by
  rw [zetaGenFun_sq_pi_div hβ (by simp [hα.ne', Real.pi_ne_zero, n.ne_zero])
    (fun m ↦ sq_pi_div_ne_neg_sq_pi_div hα hβ m n), coth_sq_pi_sqrt_eval hβ hα n
    (by push_cast; ring)]

/-- Specialization of `zetaGenFun_neg_sq_pi_div` at positive nodes `x_n = n^2 * π^2 / β`. -/
theorem zetaGenFun_neg_sq_pi_div_at_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ+) :
    zetaGenFun (fun m : ℕ+ ↦ -((m : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2) / (α : ℂ)) (fun _ ↦ 1)
        (((n : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2) / (β : ℂ)) =
      (1 - (Real.pi : ℂ) * (n : ℂ) * (Real.sqrt (α / β) : ℂ) *
        (Real.coth (Real.pi * (n : ℝ) * Real.sqrt (α / β)) : ℂ)) / 2 := by
  rw [zetaGenFun_neg_sq_pi_div hα (by simp [hβ.ne', Real.pi_ne_zero, n.ne_zero])
    (fun m ↦ (sq_pi_div_ne_neg_sq_pi_div hα hβ n m).symm), coth_sq_pi_sqrt_eval hα hβ n
    (by push_cast; ring)]

/-! ### Generalized Ramanujan identity (`thm:Generalized Ramanujan`, `eq:Ramanujan extended`) -/

private lemma summable_pnat_inv_pow_real {p : ℕ} (hp : 1 < p) :
    Summable (fun n : ℕ+ ↦ (1 : ℝ) / (n : ℝ) ^ p) :=
  ((Real.summable_nat_pow_inv.mpr hp).subtype (fun n : ℕ ↦ 0 < n)).congr fun _ ↦ (one_div _).symm

private lemma summable_pnat_inv_pow {p : ℕ} (hp : 1 < p) :
    Summable (fun n : ℕ+ ↦ (1 : ℂ) / (n : ℂ) ^ p) :=
  (ofRealCLM.summable (summable_pnat_inv_pow_real hp)).congr fun _ ↦ by simp [one_div]

private lemma dirichletSeries_signed_sq_pi_div {γ : ℝ} (hγ : 0 < γ) (s : ℂ) (hs : s = 1 ∨ s = -1)
    {k : ℕ} (hk : 1 ≤ k) : dirichletSeries (fun n : ℕ+ ↦ s * ((n : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2) /
      (γ : ℂ)) (fun _ ↦ 1) k = (s * (γ : ℂ) / (Real.pi : ℂ) ^ 2) ^ k * riemannZeta (2 * k) := by
  have ⟨hs_ne, hs_sq⟩ : s ≠ 0 ∧ s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [dirichletSeries_apply, show (fun n : ℕ+ ↦ (1 : ℂ) / (s * ((n : ℂ) ^ 2 *
      (Real.pi : ℂ) ^ 2) / (γ : ℂ)) ^ k) = fun n : ℕ+ ↦ (s * (γ : ℂ) / (Real.pi : ℂ) ^ 2) ^ k *
      (1 / (n : ℂ) ^ (2 * k)) from funext fun n ↦ by
    rw [div_pow, mul_pow, mul_pow, div_pow, ← pow_mul, mul_pow s (γ : ℂ)]
    field_simp [Nat.cast_ne_zero.mpr n.ne_zero, Real.pi_ne_zero, hγ.ne', pow_ne_zero k hs_ne]
    rw [← pow_mul, mul_comm k 2, pow_mul, hs_sq, one_pow],
    tsum_mul_left, pnat_zeta_eq (by omega : 1 < 2 * k)]; push_cast; rfl

private lemma summable_norm_sq_pi_div {γ : ℝ} (hγ : 0 < γ) (s : ℂ) (hs : ‖s‖ = 1) {k : ℕ}
    (hk : 1 ≤ k) : Summable (fun n : ℕ+ ↦
      ‖(1 : ℂ) / (s * (((n : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2) / (γ : ℂ))) ^ k‖) := by
  refine ((summable_pnat_inv_pow_real (by omega : 1 < 2 * k)).mul_left
    ((γ / Real.pi ^ 2) ^ k)).congr fun n ↦ ?_
  simp only [norm_div, norm_one, norm_pow, norm_mul, hs, one_pow, norm_natCast, norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hγ, div_pow, mul_pow, ← pow_mul]
  field_simp [Nat.cast_ne_zero.mpr n.ne_zero, Real.pi_ne_zero, hγ.ne']

private lemma real_coth_eq_one_add_two_div {u : ℝ} (hu : 0 < u) :
    Real.coth u = 1 + 2 / (Real.exp (2 * u) - 1) := by
  have he : Real.exp (2 * u) = Real.exp u ^ 2 := by rw [← Real.exp_nat_mul]; congr 1
  rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq, he, Real.exp_neg]
  field_simp [(sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith : -u < u))).ne',
    he ▸ sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (by linarith)).ne', (Real.exp_pos u).ne']; ring

private lemma dirichletSeries_coth_eval (γ r : ℝ) (hγ : 0 < γ) (hr : 0 < r) (s : ℂ)
    (hs1 : s = 1 ∨ s = -1) {N : ℕ} (hN : 1 ≤ N) (f : ℕ+ → ℂ)
    (hf : ∀ n : ℕ+, f n = (1 - (Real.pi : ℂ) * (n : ℂ) * (r : ℂ) *
      (Real.coth (Real.pi * (n : ℝ) * r) : ℂ)) / 2) :
    dirichletSeries (fun n : ℕ+ ↦ s * ((n : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2) / (γ : ℂ)) f (N + 1) =
      ((s * (γ : ℂ)) ^ (N + 1) / (Real.pi : ℂ) ^ (2 * N + 2)) * ((1 / 2 : ℂ) *
        riemannZeta (2 * N + 2) - ((Real.pi : ℂ) / 2) * ∑' n : ℕ+,
          (1 / (n : ℂ) ^ (2 * N + 1)) * (r : ℂ) * (Real.coth (Real.pi * (n : ℝ) * r) : ℂ)) := by
  have ⟨hs_ne, hs_sq⟩ : s ≠ 0 ∧ s ^ 2 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
  have hcoth_sum : Summable (fun n : ℕ+ ↦ (1 / (n : ℂ) ^ (2 * N + 1)) * (r : ℂ) *
      (Real.coth (Real.pi * (n : ℝ) * r) : ℂ)) := by
    refine Summable.of_norm_bounded ((summable_pnat_inv_pow_real (p := 2 * N + 1)
      (by omega)).mul_left (r * (1 + 2 / (Real.exp (2 * (Real.pi * r)) - 1)))) fun n ↦ ?_
    have hu : 0 < Real.pi * (n : ℝ) * r := by positivity
    have hle : Real.coth (Real.pi * (n : ℝ) * r) ≤
        1 + 2 / (Real.exp (2 * (Real.pi * r)) - 1) := by
      rw [real_coth_eq_one_add_two_div hu]; gcongr
      exacts [sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)),
        le_mul_of_one_le_right Real.pi_pos.le (Nat.one_le_cast.mpr n.pos)]
    simp only [norm_mul, norm_div, norm_one, norm_pow, norm_natCast, norm_real, Real.norm_eq_abs,
      abs_of_pos hr, abs_of_pos (Real.coth_pos_of_pos hu)]
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)
  rw [dirichletSeries_apply, show (fun n : ℕ+ ↦ f n / (s * ((n : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2) /
      (γ : ℂ)) ^ (N + 1)) = fun n : ℕ+ ↦ ((s * (γ : ℂ)) ^ (N + 1) / (Real.pi : ℂ) ^
      (2 * N + 2)) * ((1 / 2 : ℂ) * (1 / (n : ℂ) ^ (2 * N + 2)) - ((Real.pi : ℂ) / 2) *
      ((1 / (n : ℂ) ^ (2 * N + 1)) * (r : ℂ) * (Real.coth (Real.pi * (n : ℝ) * r) : ℂ))) from
    funext fun n ↦ by
      rw [hf n, div_pow, mul_pow, mul_pow, ← pow_mul, show 2 * (N + 1) = 2 * N + 2 by ring,
        pow_succ (n : ℂ) (2 * N + 1), mul_pow s (γ : ℂ)]
      field_simp [Nat.cast_ne_zero.mpr n.ne_zero, Real.pi_ne_zero, hγ.ne', pow_ne_zero _ hs_ne]
      rw [← pow_mul, mul_comm (N + 1) 2, pow_mul, hs_sq, one_pow]; ring,
    tsum_mul_left, ((summable_pnat_inv_pow (by omega : 1 < 2 * N + 2)).mul_left _).tsum_sub
    (hcoth_sum.mul_left _), tsum_mul_left, tsum_mul_left,
    pnat_zeta_eq (by omega : 1 < 2 * N + 2)]; push_cast; rfl

private lemma sq_pi_div_norm_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p q : ℕ+) :
    ‖((p : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2) / (a : ℂ)‖ ≤ 1 * ‖((p : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2) /
      (a : ℂ) - -((q : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2) / (b : ℂ)‖ := by
  rw [show ((p : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2) / (a : ℂ) = (((p : ℝ) ^ 2 * Real.pi ^ 2 / a : ℝ)
      : ℂ) by push_cast; ring, show (((p : ℝ) ^ 2 * Real.pi ^ 2 / a : ℝ) : ℂ) - -((q : ℂ) ^ 2
      * (Real.pi : ℂ) ^ 2) / (b : ℂ) = (((p : ℝ) ^ 2 * Real.pi ^ 2 / a + (q : ℝ) ^ 2 *
      Real.pi ^ 2 / b : ℝ) : ℂ) by push_cast; ring, one_mul, norm_real, norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  linarith [show 0 ≤ (q : ℝ) ^ 2 * Real.pi ^ 2 / b by positivity]

/-- Two-parameter generalized Ramanujan identity (`thm:Generalized Ramanujan`,
`eq:Ramanujan extended`). -/
theorem generalized_ramanujan_identity {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {N : ℕ}
    (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (-(β : ℂ)) ^ k * (α : ℂ) ^ (N + 1 - k) * riemannZeta (2 * k) *
        riemannZeta (2 * N + 2 - 2 * k) =
      (((α : ℂ) ^ (N + 1) + (-(β : ℂ)) ^ (N + 1)) / 2) * riemannZeta (2 * N + 2) -
        ((α : ℂ) ^ (N + 1) * (Real.pi : ℂ) / 2) * ∑' n : ℕ+, (1 / (n : ℂ) ^ (2 * N + 1)) *
          (Real.sqrt (β / α) : ℂ) * (Real.coth (Real.pi * (n : ℝ) * Real.sqrt (β / α)) : ℂ) -
        ((Real.pi : ℂ) * (-(β : ℂ)) ^ (N + 1) / 2) * ∑' n : ℕ+, (1 / (n : ℂ) ^ (2 * N + 1)) *
          (Real.sqrt (α / β) : ℂ) * (Real.coth (Real.pi * (n : ℝ) * Real.sqrt (α / β)) : ℂ) := by
  let x : ℕ+ → ℂ := fun n ↦ ((n : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2) / (β : ℂ)
  let y : ℕ+ → ℂ := fun n ↦ -((n : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2) / (α : ℂ)
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hconv := dirichletConv_tsum_two_of_bound x (fun _ ↦ 1) y (fun _ ↦ 1) hN 1 1 zero_le_one
    zero_le_one (fun p ↦ by simp [x, p.ne_zero, Real.pi_ne_zero, hβ.ne'])
    (fun q ↦ by simp [y, q.ne_zero, Real.pi_ne_zero, hα.ne']) (sq_pi_div_ne_neg_sq_pi_div hα hβ)
    (fun k hk ↦ (summable_norm_sq_pi_div hβ 1 norm_one (Finset.mem_Icc.mp hk).1).congr fun _ ↦
      by simp [x]) (fun k hk ↦ (summable_norm_sq_pi_div hα (-1) (by simp)
      (Finset.mem_Icc.mp hk).1).congr fun _ ↦ by simp [y, neg_div]) (sq_pi_div_norm_le hβ hα)
    fun p q ↦ by
      rw [← norm_neg (y q), ← norm_neg (y q - x p)]
      convert sq_pi_div_norm_le hα hβ q p using 2 <;> dsimp [x, y] <;> ring
  have hlhs : dirichletConv (dirichletSeries x (fun _ ↦ 1)) (dirichletSeries y (fun _ ↦ 1)) N =
      ((-1 : ℂ) ^ (N + 1) / (Real.pi : ℂ) ^ (2 * N + 2)) * ∑ k ∈ Finset.Icc 1 N,
        (-(β : ℂ)) ^ k * (α : ℂ) ^ (N + 1 - k) * riemannZeta (2 * k) *
          riemannZeta (2 * N + 2 - 2 * k) := by
    rw [dirichletConv_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
    have hx_d := dirichletSeries_signed_sq_pi_div hβ 1 (Or.inl rfl) hk1
    have hy_d := dirichletSeries_signed_sq_pi_div hα (-1) (Or.inr rfl) (k := N + 1 - k)
      (by omega)
    simp only [one_mul, neg_one_mul] at hx_d hy_d; change dirichletSeries x _ _ * _ = _
    rw [hx_d, hy_d, show (2 * N + 2 - 2 * k : ℂ) = ((2 * (N + 1 - k) : ℕ) : ℂ) by
      push_cast [Nat.cast_sub (by omega : k ≤ N + 1)]; ring,
      neg_pow (β : ℂ), div_pow, div_pow, neg_pow (α : ℂ),
      show (-1 : ℂ) ^ (N + 1 - k) = (-1 : ℂ) ^ (N + 1) * (-1 : ℂ) ^ k by
        rw [← pow_add]; simp_rw [← zpow_natCast (-1 : ℂ)]
        exact (neg_one_zpow_eq_of_sub_two_mul k (by omega)).symm]
    field_simp [hpi]; rw [show (Real.pi : ℂ) ^ (2 * N + 2) = (Real.pi : ℂ) ^ (2 * k) *
      (Real.pi : ℂ) ^ (2 * (N + 1 - k)) by rw [← pow_add]; congr 1; omega]; push_cast; ring
  have h1 := dirichletSeries_coth_eval β (Real.sqrt (α / β)) hβ (Real.sqrt_pos.mpr
    (div_pos hα hβ)) 1 (Or.inl rfl) hN _ (zetaGenFun_neg_sq_pi_div_at_pos hα hβ)
  have h2 := dirichletSeries_coth_eval α (Real.sqrt (β / α)) hα (Real.sqrt_pos.mpr
    (div_pos hβ hα)) (-1) (Or.inr rfl) hN _ (zetaGenFun_sq_pi_div_at_neg hα hβ)
  simp only [one_mul, neg_one_mul] at hconv h1 h2
  change _ = dirichletSeries x _ _ + dirichletSeries y _ _ at hconv; rw [hlhs, h1, h2] at hconv
  let c : ℂ := (-1 : ℂ) ^ (N + 1) * (Real.pi : ℂ) ^ (2 * N + 2)
  have hc2 (u : ℂ) : c * (u / (Real.pi : ℂ) ^ (2 * N + 2)) = (-1 : ℂ) ^ (N + 1) * u := by
    dsimp [c]; field_simp [pow_ne_zero (2 * N + 2) hpi]
  replace hconv := congrArg (c * ·) hconv
  rw [← mul_assoc, mul_add, hc2, ← sq, neg_one_pow_sq, one_mul, ← mul_assoc c (_ / _), hc2,
    ← neg_pow, ← mul_assoc c (_ / _), hc2, neg_pow (α : ℂ), ← mul_assoc, ← sq,
    neg_one_pow_sq, one_mul] at hconv; rw [hconv]; ring

/-- Repaired single-parameter (`μ = β / α`) ratio form of `generalized_ramanujan_identity`
(lines 511-515 of `arXiv:2107.06457`, correcting `-(μ^(N+1) + (-1)^(N+1))/2` to
`-(1 + (-μ)^(N+1))/2`). -/
theorem generalized_ramanujan_ratio {μ : ℝ} (hμ : 0 < μ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ (k - 1) * (μ : ℂ) ^ k * riemannZeta (2 * k) *
        riemannZeta (2 * N + 2 - 2 * k) =
      -((1 + (-(μ : ℂ)) ^ (N + 1)) / 2) * riemannZeta (2 * N + 2) +
        ((Real.pi : ℂ) * (Real.sqrt μ : ℂ) / 2) * ∑' n : ℕ+,
          (Real.coth (Real.pi * (n : ℝ) * Real.sqrt μ) : ℂ) / (n : ℂ) ^ (2 * N + 1) +
        ((Real.pi : ℂ) * (-1 : ℂ) ^ (N + 1) / 2) * (μ : ℂ) ^ N * (Real.sqrt μ : ℂ) * ∑' n : ℕ+,
          (Real.coth (Real.pi * (n : ℝ) / Real.sqrt μ) : ℂ) / (n : ℂ) ^ (2 * N + 1) := by
  have hid := congrArg Neg.neg (generalized_ramanujan_identity zero_lt_one hμ hN)
  have hlhs : -(∑ k ∈ Finset.Icc 1 N, (-(μ : ℂ)) ^ k * ((1 : ℝ) : ℂ) ^ (N + 1 - k) *
      riemannZeta (2 * k) * riemannZeta (2 * N + 2 - 2 * k)) = ∑ k ∈ Finset.Icc 1 N,
      (-1 : ℂ) ^ (k - 1) * (μ : ℂ) ^ k * riemannZeta (2 * k) *
        riemannZeta (2 * N + 2 - 2 * k) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := (Finset.mem_Icc.mp hk).1; omega⟩
    simp only [ofReal_one, one_pow, mul_one, neg_pow (μ : ℂ) (m + 1), pow_succ',
      Nat.add_sub_cancel]; ring
  have hpull (r : ℂ) (f : ℕ+ → ℂ) : (∑' n : ℕ+, (1 / (n : ℂ) ^ (2 * N + 1)) * r * f n) =
      r * ∑' n : ℕ+, f n / (n : ℂ) ^ (2 * N + 1) :=
    (tsum_congr fun _ ↦ by ring).trans tsum_mul_left
  rw [hlhs, div_one, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div (Real.sqrt μ),
    ofReal_inv, hpull _, hpull _, neg_pow (μ : ℂ) (N + 1)] at hid
  simp_rw [← div_eq_mul_inv (Real.pi * _)] at hid; push_cast at hid ⊢; rw [hid]
  linear_combination ((Real.pi : ℂ) * (-1 : ℂ) ^ (N + 1) / 2) * (∑' n : ℕ+,
    (Real.coth (Real.pi * (n : ℝ) / Real.sqrt μ) : ℂ) / (n : ℂ) ^ (2 * N + 1)) * (by
      rw [pow_succ, show (μ : ℂ) = (Real.sqrt μ : ℂ) * Real.sqrt μ by
        rw [← ofReal_mul, Real.mul_self_sqrt hμ.le]]; field_simp [(Real.sqrt_pos.mpr hμ).ne'] :
      (μ : ℂ) ^ (N + 1) * (Real.sqrt μ : ℂ)⁻¹ = (μ : ℂ) ^ N * (Real.sqrt μ : ℂ))

/-! ### Berndt–Straub `coth` identity and Ramanujan's formula for `n ≥ 1` -/

private noncomputable def bernTerm (n k : ℕ) : ℂ :=
  (-1 : ℂ) ^ ((k : ℤ) - 1) * (bernoulli (2 * k) : ℂ) * (bernoulli (2 * n + 2 - 2 * k) : ℂ) /
    (((2 * k).factorial : ℂ) * ((2 * n + 2 - 2 * k).factorial : ℂ))

private lemma sum_range_int_eq_bernTerm (n : ℕ) (α β : ℝ) :
    ∑ k ∈ Finset.range ((n : ℤ) + 2).toNat, (-1 : ℂ) ^ ((k : ℤ) - 1) * (bernoulli (2 * k) : ℂ) *
        (bernoulli (2 * (n : ℤ) - 2 * (k : ℤ) + 2).toNat : ℂ) / (((2 * k).factorial : ℂ) *
        (((2 * (n : ℤ) - 2 * (k : ℤ) + 2).toNat).factorial : ℂ)) *
        (α : ℂ) ^ ((n : ℤ) - (k : ℤ) + 1) * (β : ℂ) ^ k =
      ∑ k ∈ Finset.range (n + 2), bernTerm n k * (α : ℂ) ^ (n + 1 - k) * (β : ℂ) ^ k := by
  rw [show ((n : ℤ) + 2).toNat = n + 2 by omega]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; have := Finset.mem_range.mp hk; dsimp [bernTerm]
  rw [show (2 * (n : ℤ) - 2 * (k : ℤ) + 2).toNat = 2 * n + 2 - 2 * k by omega,
    show ((n : ℤ) - (k : ℤ) + 1 : ℤ) = ((n + 1 - k : ℕ) : ℤ) by omega, zpow_natCast]

private lemma pi_mul_sqrt_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b = Real.pi ^ 2) :
    Real.pi * Real.sqrt (a / b) = a := by
  rw [← Real.sqrt_sq Real.pi_pos.le, ← hab, mul_comm a b, Real.sqrt_mul hb.le,
    Real.sqrt_div ha.le]; field_simp [(Real.sqrt_pos.mpr hb).ne']; exact Real.sq_sqrt ha.le

private lemma tsum_coth_mul_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b = Real.pi ^ 2)
    (N : ℕ) : ∑' m : ℕ+, (1 / (m : ℂ) ^ (2 * N + 1)) * (Real.sqrt (a / b) : ℂ) *
      (Real.coth (Real.pi * (m : ℝ) * Real.sqrt (a / b)) : ℂ) =
    (Real.sqrt (a / b) : ℂ) * ∑' m : ℕ+, (Real.coth (a * m) : ℂ) / (m : ℂ) ^ (2 * N + 1) :=
  (tsum_congr fun m ↦ by rw [mul_right_comm Real.pi, pi_mul_sqrt_div ha hb hab]; ring).trans
    tsum_mul_left

private lemma neg_one_pow_mul_zeta_pair (n k : ℕ) (hk : k ≤ n + 1) :
    (-1 : ℂ) ^ k * riemannZeta (2 * k) * riemannZeta (2 * (n : ℂ) + 2 - 2 * k) =
      (-1 : ℂ) ^ n * (2 : ℂ) ^ (2 * n) * (Real.pi : ℂ) ^ (2 * n + 2) * bernTerm n k := by
  rw [show (2 : ℂ) * n + 2 - 2 * k = 2 * ((n + 1 - k : ℕ) : ℂ) by
      push_cast [Nat.cast_sub hk]; ring, mul_assoc, riemannZeta_two_mul_nat' (k := k),
    riemannZeta_two_mul_nat' (k := n + 1 - k), show 2 * (n + 1 - k) = 2 * n + 2 - 2 * k by omega,
    div_mul_div_comm]
  dsimp [bernTerm]; rw [mul_div_assoc', mul_div_assoc']; congr 1
  trans ((-1 : ℂ) ^ k * ((-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (n + 1 - k + 1))) *
    ((2 : ℂ) ^ (2 * (k : ℤ) - 1) * (2 : ℂ) ^ (2 * ((n + 1 - k : ℕ) : ℤ) - 1)) *
    ((Real.pi : ℂ) ^ (2 * k) * (Real.pi : ℂ) ^ (2 * n + 2 - 2 * k)) *
    (bernoulli (2 * k) : ℂ) * (bernoulli (2 * n + 2 - 2 * k) : ℂ); · ring
  rw [← pow_add, ← pow_add, ← pow_add, ← zpow_add₀ two_ne_zero,
    show 2 * k + (2 * n + 2 - 2 * k) = 2 * n + 2 by omega,
    show 2 * (k : ℤ) - 1 + (2 * ((n + 1 - k : ℕ) : ℤ) - 1) = ((2 * n : ℕ) : ℤ) by omega,
    zpow_natCast]; simp_rw [← zpow_natCast (-1 : ℂ)]
  rw [neg_one_zpow_eq_of_sub_two_mul 2 (a := ((k + (k + 1 + (n + 1 - k + 1)) : ℕ) : ℤ))
      (b := (n : ℤ) + ((k : ℤ) - 1)) (by omega), zpow_add₀ (by norm_num), zpow_natCast]; ring

/-- Repaired Berndt–Straub hyperbolic cotangent form of Ramanujan's identity (replacing the
paper's `-2^(2n)` with `+2^(2n+1)` on the right-hand side). -/
theorem ramanujan_coth_identity {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2) {n : ℕ} (hn : 1 ≤ n) :
    (α : ℂ) ^ (-(n : ℤ)) * ∑' m : ℕ+, (Real.coth (α * m) : ℂ) / (m : ℂ) ^ (2 * n + 1) -
      (-(β : ℂ)) ^ (-(n : ℤ)) * ∑' m : ℕ+, (Real.coth (β * m) : ℂ) / (m : ℂ) ^ (2 * n + 1) =
      (2 : ℂ) ^ (2 * n + 1) * ∑ k ∈ Finset.range (n + 2), (-1 : ℂ) ^ ((k : ℤ) - 1) *
        (bernoulli (2 * k) : ℂ) * (bernoulli (2 * n + 2 - 2 * k) : ℂ) /
        (((2 * k).factorial : ℂ) * ((2 * n + 2 - 2 * k).factorial : ℂ)) *
        (α : ℂ) ^ (n + 1 - k) * (β : ℂ) ^ k := by
  have ⟨hαc, hβc, hnb⟩ : (α : ℂ) ≠ 0 ∧ (β : ℂ) ≠ 0 ∧ -(β : ℂ) ≠ 0 := by simp [hα.ne', hβ.ne']
  have hpi_ba : (Real.pi : ℂ) * (Real.sqrt (β / α) : ℂ) = (β : ℂ) := by
    exact_mod_cast pi_mul_sqrt_div hβ hα (mul_comm β α ▸ hαβ)
  have hpi_ab : (Real.pi : ℂ) * (Real.sqrt (α / β) : ℂ) = (α : ℂ) := by
    exact_mod_cast pi_mul_sqrt_div hα hβ hαβ
  have hid := generalized_ramanujan_identity hα hβ hn
  rw [tsum_coth_mul_sqrt hβ hα (mul_comm β α ▸ hαβ) n, tsum_coth_mul_sqrt hα hβ hαβ n] at hid
  let A : ℂ := ∑' m : ℕ+, (Real.coth (α * m) : ℂ) / (m : ℂ) ^ (2 * n + 1)
  let B : ℂ := ∑' m : ℕ+, (Real.coth (β * m) : ℂ) / (m : ℂ) ^ (2 * n + 1)
  let S : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k * riemannZeta (2 * k) *
    riemannZeta (2 * (n : ℂ) + 2 - 2 * k) * (α : ℂ) ^ (n + 1 - k) * (β : ℂ) ^ k
  have hcast : ∑ k ∈ Finset.Icc 1 n, S k = ∑ k ∈ Finset.Icc 1 n, (-(β : ℂ)) ^ k *
      (α : ℂ) ^ (n + 1 - k) * riemannZeta (2 * k) * riemannZeta (2 * n + 2 - 2 * k) :=
    Finset.sum_congr rfl fun k _ ↦ by dsimp [S]; rw [neg_pow (β : ℂ) k]; ring
  have hid2 : ((α : ℂ) * (-(β : ℂ)) ^ (n + 1) / 2) * A + ((α : ℂ) ^ (n + 1) * (β : ℂ) / 2) * B =
      -(∑ k ∈ Finset.range (n + 2), S k) := by
    change _ = _ - ((α : ℂ) ^ (n + 1) * (Real.pi : ℂ) / 2) * (_ * B) -
      ((Real.pi : ℂ) * (-(β : ℂ)) ^ (n + 1) / 2) * (_ * A) at hid
    rw [sum_range_add_two_split S n, hcast, hid]
    simp only [S, Nat.cast_zero, mul_zero, sub_zero, riemannZeta_zero, pow_zero, Nat.sub_zero,
      Nat.sub_self, one_mul, show (2 : ℂ) * ((n + 1 : ℕ) : ℂ) = 2 * (n : ℂ) + 2 by
        push_cast; ring, sub_self, neg_pow (β : ℂ)]
    linear_combination -((α : ℂ) ^ (n + 1) / 2) * B * hpi_ba -
      ((-1 : ℂ) ^ (n + 1) * (β : ℂ) ^ (n + 1) / 2) * A * hpi_ab
  let d : ℂ := (α : ℂ) ^ (n + 1) * (-(β : ℂ)) ^ (n + 1) / 2
  have hid3 := congrArg (d⁻¹ * ·) hid2
  rw [mul_add, ← mul_assoc, show d⁻¹ * ((α : ℂ) * (-(β : ℂ)) ^ (n + 1) / 2) = (α : ℂ) ^ (-(n : ℤ))
      by dsimp [d]; rw [zpow_neg, zpow_natCast, pow_succ']; field_simp [hαc, hnb],
    ← mul_assoc, show d⁻¹ * ((α : ℂ) ^ (n + 1) * (β : ℂ) / 2) = -(-(β : ℂ)) ^ (-(n : ℤ)) by
      dsimp [d]; rw [zpow_neg, zpow_natCast, pow_succ' (-(β : ℂ)) n]; field_simp [hαc, hnb],
    neg_mul, ← sub_eq_add_neg, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib] at hid3
  change (α : ℂ) ^ (-(n : ℤ)) * A - (-(β : ℂ)) ^ (-(n : ℤ)) * B = _
  rw [hid3, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_; dsimp [S, d]
  rw [neg_one_pow_mul_zeta_pair n k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
    pi_pow_eq_mul_pow hαβ n, neg_pow (β : ℂ) (n + 1), inv_div, pow_succ' (2 : ℂ) (2 * n),
    pow_succ (-1 : ℂ) n]; dsimp [bernTerm]; field_simp [hαc, hβc, neg_ne_zero.mpr one_ne_zero]

private lemma cexp_two_mul_eq (γ : ℝ) (m : ℕ+) :
    Complex.exp (2 * (γ : ℂ) * m) = ((Real.exp (2 * γ * m) : ℝ) : ℂ) := by
  rw [show (2 : ℂ) * (γ : ℂ) * m = ((2 * γ * m : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp]

private lemma cexp_two_mul_sub_one_ne_zero {γ : ℝ} (hγ : 0 < γ) (m : ℕ+) :
    Complex.exp (2 * (γ : ℂ) * m) - 1 ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re (sub_eq_zero.mp h0)
  rw [cexp_two_mul_eq, ofReal_re, one_re] at hre
  linarith [Real.one_lt_exp_iff.mpr (by positivity : 0 < 2 * γ * m)]

private lemma one_sub_cexp_inv_ne_zero {γ : ℝ} (hγ : 0 < γ) (m : ℕ+) :
    1 - (Complex.exp (2 * (γ : ℂ) * m))⁻¹ ≠ 0 := fun h0 ↦ cexp_two_mul_sub_one_ne_zero hγ m
  (sub_eq_zero.mpr (inv_injective (by simpa using (sub_eq_zero.mp h0).symm)))

private lemma tsum_coth_div_pow_eq {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) :
    ∑' m : ℕ+, (Real.coth (γ * m) : ℂ) / (m : ℂ) ^ (2 * n + 1) = riemannZeta (2 * n + 1) +
      2 * ∑' m : ℕ+, 1 / ((m : ℂ) ^ (2 * n + 1) * (Complex.exp (2 * (γ : ℂ) * m) - 1)) := by
  have hexp_sum : Summable (fun m : ℕ+ ↦
      (1 : ℂ) / ((m : ℂ) ^ (2 * n + 1) * (Complex.exp (2 * (γ : ℂ) * m) - 1))) := by
    have he1 : 0 < Real.exp (2 * γ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
    refine Summable.of_norm_bounded ((summable_pnat_inv_pow_real
      (by omega : 1 < 2 * n + 1)).mul_left (Real.exp (2 * γ) - 1)⁻¹) fun m ↦ ?_
    have hle : Real.exp (2 * γ) - 1 ≤ Real.exp (2 * γ * m) - 1 := sub_le_sub_right
      (Real.exp_le_exp.mpr (le_mul_of_one_le_right (by linarith) (Nat.one_le_cast.mpr m.pos))) 1
    rw [norm_div, norm_one, norm_mul, norm_pow, norm_natCast, cexp_two_mul_eq, ← ofReal_one,
      ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_pos (he1.trans_le hle),
      mul_comm ((m : ℝ) ^ (2 * n + 1)), one_div, one_div, ← mul_inv]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hle (by positivity))
  rw [show (fun m : ℕ+ ↦ (Real.coth (γ * m) : ℂ) / (m : ℂ) ^ (2 * n + 1)) = fun m : ℕ+ ↦
      (1 : ℂ) / (m : ℂ) ^ (2 * n + 1) + 2 * (1 / ((m : ℂ) ^ (2 * n + 1) *
      (Complex.exp (2 * (γ : ℂ) * m) - 1))) from funext fun m ↦ by
    rw [real_coth_eq_one_add_two_div (mul_pos hγ (by exact_mod_cast m.pos))]; push_cast
    rw [show (2 : ℂ) * ((γ : ℂ) * m) = 2 * (γ : ℂ) * m by ring]
    field_simp [Nat.cast_ne_zero.mpr m.ne_zero, cexp_two_mul_sub_one_ne_zero hγ m],
    (summable_pnat_inv_pow (by omega : 1 < 2 * n + 1)).tsum_add (hexp_sum.mul_left 2),
    tsum_mul_left, pnat_zeta_eq (by omega : 1 < 2 * n + 1)]; push_cast; rfl

/-! ### Ramanujan's formula for $\zeta(2n+1)$ across $n \in \mathbb{Z} \setminus \{0\}$ (`thm`) -/

private noncomputable def uhpPt {γ : ℝ} (hγ : 0 < γ) : UpperHalfPlane :=
  ⟨I * ((γ / Real.pi : ℝ) : ℂ), by simp [div_pos hγ Real.pi_pos]⟩

private lemma two_pi_I_mul_uhpPt {γ : ℝ} (hγ : 0 < γ) :
    2 * (Real.pi : ℂ) * I * (uhpPt hγ : ℂ) = -2 * (γ : ℂ) := by
  dsimp [uhpPt]; push_cast; field_simp [Real.pi_ne_zero]; rw [I_sq]; ring

private lemma uhpPt_sq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β = Real.pi ^ 2) :
    (uhpPt hα : ℂ) ^ 2 = -(α : ℂ) / (β : ℂ) := by
  dsimp [uhpPt]; push_cast; rw [mul_pow, I_sq, div_pow, ← show (α : ℂ) * β = (Real.pi : ℂ) ^ 2
    by exact_mod_cast hαβ]; field_simp [hα.ne', hβ.ne']

private lemma riemann_S_smul_uhp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2) : ModularGroup.S • uhpPt hα = uhpPt hβ := by
  apply UpperHalfPlane.ext; rw [UpperHalfPlane.modular_S_smul]; dsimp [uhpPt]; push_cast
  field_simp [Real.pi_ne_zero, hα.ne', I_ne_zero]
  rw [← show (α : ℂ) * β = (Real.pi : ℂ) ^ 2 by exact_mod_cast hαβ]; ring_nf; rw [I_sq]; ring

private lemma tsum_pow_div_exp_sub_one_eq_sigma (k : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∑' m : ℕ+, (m : ℂ) ^ k / (Complex.exp (2 * (γ : ℂ) * m) - 1) =
      ∑' m : ℕ+, (ArithmeticFunction.sigma k m : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * I * (uhpPt hγ : ℂ)) ^ (m : ℕ) := by
  rw [← tsum_pow_div_one_sub_eq_tsum_sigma (UpperHalfPlane.norm_exp_two_pi_I_lt_one _) k]
  refine tsum_congr fun m ↦ ?_; rw [two_pi_I_mul_uhpPt hγ, ← exp_nat_mul,
    show (m : ℕ) * (-2 * (γ : ℂ)) = -(2 * (γ : ℂ) * m) by ring, exp_neg]
  field_simp [one_sub_cexp_inv_ne_zero hγ m, cexp_two_mul_sub_one_ne_zero hγ m, exp_ne_zero]

/-- The $n = -1$ case of Ramanujan's formula (`eq:Ramanujan_main`), deduced from the quasimodular
transformation of the weight-$2$ Eisenstein series `E2`. -/
theorem ramanujan_n_neg_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2) :
    (α : ℂ) * ((1 / 2 : ℂ) * riemannZeta (-1) +
        ∑' m : ℕ+, (m : ℂ) / (Complex.exp (2 * (α : ℂ) * m) - 1)) -
      (-(β : ℂ)) * ((1 / 2 : ℂ) * riemannZeta (-1) +
        ∑' m : ℕ+, (m : ℂ) / (Complex.exp (2 * (β : ℂ) * m) - 1)) = -(1 / 4 : ℂ) := by
  have hE2_eq : ∀ (γ : ℝ) (hγ : 0 < γ), (1 / 2 : ℂ) * riemannZeta (-1) + ∑' m : ℕ+, (m : ℂ) /
      (Complex.exp (2 * (γ : ℂ) * m) - 1) = -EisensteinSeries.E2 (uhpPt hγ) / 24 := fun γ hγ ↦ by
    have hsig := tsum_pow_div_exp_sub_one_eq_sigma 1 hγ; simp only [pow_one] at hsig
    have hz := riemannZeta_neg_nat_eq_bernoulli 1; norm_num [bernoulli_two] at hz
    rw [hsig, EisensteinSeries.E2_eq_tsum_cexp, hz]; ring
  rw [hE2_eq α hα, hE2_eq β hβ]
  have hslash := congrArg (· (uhpPt hα)) (EisensteinSeries.E2_slash_action ModularGroup.S)
  simp only [ModularForm.SL_slash_def, ModularGroup.denom_S, Int.reduceNeg, zpow_neg,
    riemannZeta_two, Pi.sub_apply, Pi.smul_apply, EisensteinSeries.D2_S, smul_eq_mul,
    riemann_S_smul_uhp hα hβ hαβ] at hslash
  have ⟨hαc, hβc⟩ : (α : ℂ) ≠ 0 ∧ (β : ℂ) ≠ 0 := by simp [hα.ne', hβ.ne']
  have h6 : (1 / (2 * ((Real.pi : ℂ) ^ 2 / 6))) * (2 * (Real.pi : ℂ) * I / (uhpPt hα : ℂ)) =
      6 / (α : ℂ) := by dsimp [uhpPt]; push_cast; field_simp [Real.pi_ne_zero, hαc, I_ne_zero]
  rw [zpow_two, ← sq, uhpPt_sq hα hβ hαβ, h6] at hslash
  field_simp [hαc, hβc] at hslash; linear_combination (1 / 24 : ℂ) * hslash

/-- Ramanujan's formula for $\zeta(2n+1)$ for all nonzero integers
$n \in \mathbb{Z} \setminus \{0\}$ (`thm`, `eq:Ramanujan_main`). -/
theorem ramanujan_odd_zeta {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β = Real.pi ^ 2)
    {n : ℤ} (hn : n ≠ 0) :
    (α : ℂ) ^ (-n) * ((1 / 2 : ℂ) * riemannZeta (2 * n + 1) +
        ∑' m : ℕ+, (m : ℂ) ^ (-2 * n - 1) / (Complex.exp (2 * (α : ℂ) * m) - 1)) -
      (-(β : ℂ)) ^ (-n) * ((1 / 2 : ℂ) * riemannZeta (2 * n + 1) +
        ∑' m : ℕ+, (m : ℂ) ^ (-2 * n - 1) / (Complex.exp (2 * (β : ℂ) * m) - 1)) =
      (2 : ℂ) ^ (2 * n) * ∑ k ∈ Finset.range (n + 2).toNat, (-1 : ℂ) ^ ((k : ℤ) - 1) *
        (bernoulli (2 * k) : ℂ) * (bernoulli (2 * n - 2 * (k : ℤ) + 2).toNat : ℂ) /
        (((2 * k).factorial : ℂ) * (((2 * n - 2 * (k : ℤ) + 2).toNat).factorial : ℂ)) *
        (α : ℂ) ^ (n - (k : ℤ) + 1) * (β : ℂ) ^ k := by
  rcases lt_trichotomy n (-1) with hlt | rfl | hgt
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
    subst hk; have ⟨hk3, hk0⟩ : 3 ≤ 2 * k ∧ k ≠ 0 := by omega
    rw [show (-(k : ℤ) + 2).toNat = 0 from Int.toNat_of_nonpos (by omega), Finset.range_zero,
      Finset.sum_empty, mul_zero, neg_neg, zpow_natCast, zpow_natCast,
      show 2 * ((-(k : ℤ) : ℤ) : ℂ) + 1 = -((2 * k - 1 : ℕ) : ℂ) by
        push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * k)]; ring]
    simp_rw [show (-2 * -(k : ℤ) - 1 : ℤ) = ((2 * k - 1 : ℕ) : ℤ) by omega, zpow_natCast]
    have hb_ne : (bernoulli (2 * k) : ℂ) ≠ 0 := fun hb0 ↦ riemannZeta_ne_zero_of_one_lt_re
      (s := 2 * (k : ℂ)) (by simp [mul_re]; norm_cast; omega)
      (by rw [riemannZeta_two_mul_nat' (k := k), hb0]; simp)
    have hE_eq : ∀ (γ : ℝ) (hγ : 0 < γ), (1 / 2 : ℂ) * riemannZeta (-(2 * k - 1 : ℕ)) +
        ∑' m : ℕ+, (m : ℂ) ^ (2 * k - 1) / (Complex.exp (2 * (γ : ℂ) * m) - 1) =
        -((bernoulli (2 * k) : ℂ) / (4 * k : ℂ)) * ModularForm.E hk3 (uhpPt hγ) := fun γ hγ ↦ by
      rw [tsum_pow_div_exp_sub_one_eq_sigma (2 * k - 1) hγ, riemannZeta_neg_nat_eq_bernoulli _,
        show 2 * k - 1 + 1 = 2 * k by omega, Odd.neg_one_pow ⟨k - 1, by omega⟩]
      simp_rw [← zpow_natCast (Complex.exp _)]
      rw [EisensteinSeries.q_expansion_bernoulli hk3 (even_two_mul k) (uhpPt hγ)]
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * k)]
      field_simp [hb_ne, (Nat.cast_ne_zero.mpr hk0 : (k : ℂ) ≠ 0)]; ring
    rw [hE_eq α hα, hE_eq β hβ]
    have hslash := (ModularForm.slash_action_eq'_iff ((2 * k : ℕ) : ℤ) (ModularForm.E hk3)
      ModularGroup.S (uhpPt hα)).mp (congrArg (· (uhpPt hα))
        ((ModularForm.E hk3).slash_action_eq' _ (MonoidHom.mem_range.mpr ⟨ModularGroup.S, rfl⟩)))
    rw [riemann_S_smul_uhp hα hβ hαβ, show (ModularGroup.S 1 0 : ℂ) = 1 by simp [ModularGroup.S],
      show (ModularGroup.S 1 1 : ℂ) = 0 by simp [ModularGroup.S], one_mul, add_zero, zpow_natCast,
      pow_mul, uhpPt_sq hα hβ hαβ] at hslash
    rw [hslash]; linear_combination ((bernoulli (2 * k) : ℂ) / (4 * k : ℂ)) * ModularForm.E hk3
      (uhpPt hα) * (by rw [← mul_pow]; congr 1; field_simp [hβ.ne'] :
        (-(β : ℂ)) ^ k * (-(α : ℂ) / (β : ℂ)) ^ k = (α : ℂ) ^ k)
  · norm_num [bernoulli_zero]; convert ramanujan_n_neg_one hα hβ hαβ using 2; ring
  · lift n to ℕ using (by omega)
    have hdiv2 := congrArg (· / 2) (ramanujan_coth_identity hα hβ hαβ (by omega : 1 ≤ n))
    rw [tsum_coth_div_pow_eq hα (by omega), tsum_coth_div_pow_eq hβ (by omega),
      pow_succ' (2 : ℂ) (2 * n)] at hdiv2
    rw [tsum_zpow_neg_div_exp α n, tsum_zpow_neg_div_exp β n, sum_range_int_eq_bernTerm n α β,
      show (2 : ℂ) ^ (2 * (n : ℤ)) = (2 : ℂ) ^ (2 * n) by norm_cast]
    dsimp [bernTerm]; push_cast at hdiv2 ⊢; linear_combination hdiv2

/-! ### Lerch's corollary (`eq1.1`), Dedekind eta, divisor series, and `Ramanujan_zeta` -/

/-- Repaired Lerch's odd-index formula (`eq1.1`), valid for all odd positive integers `n`
(`n = 0` fails due to `ζ(1)`, and all even `n ≥ 2` fail since `π^{-n} - (-π)^{-n} = 0`). -/
theorem lerch_odd_zeta {n : ℕ} (hn : Odd n) :
    riemannZeta (2 * n + 1) = (Real.pi : ℂ) * (2 * (Real.pi : ℂ)) ^ (2 * n) *
        ∑ k ∈ Finset.range (n + 2), (-1 : ℂ) ^ ((k : ℤ) - 1) * (bernoulli (2 * k) : ℂ) *
          (bernoulli (2 * n + 2 - 2 * k) : ℂ) /
          (((2 * k).factorial : ℂ) * ((2 * n + 2 - 2 * k).factorial : ℂ)) -
      2 * ∑' m : ℕ+, 1 / ((m : ℂ) ^ (2 * n + 1) * (Complex.exp (2 * (Real.pi : ℂ) * m) - 1)) := by
  have hram := congrArg ((Real.pi : ℂ) ^ (n : ℤ) * ·) (ramanujan_odd_zeta Real.pi_pos Real.pi_pos
    (sq Real.pi).symm (Nat.cast_ne_zero.mpr hn.pos.ne'))
  have hpi_inv : (Real.pi : ℂ) ^ (n : ℤ) * (Real.pi : ℂ) ^ (-(n : ℤ)) = 1 := by
    rw [← zpow_add₀ (ofReal_ne_zero.mpr Real.pi_ne_zero), add_neg_cancel, zpow_zero]
  rw [sum_range_int_eq_bernTerm n Real.pi Real.pi, tsum_zpow_neg_div_exp Real.pi n,
    show (-(Real.pi : ℂ)) ^ (-(n : ℤ)) = -((Real.pi : ℂ) ^ (-(n : ℤ))) by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, hn.neg_pow, inv_neg],
    show (Real.pi : ℂ) ^ (n : ℤ) * ((2 : ℂ) ^ (2 * (n : ℤ)) * ∑ k ∈ Finset.range (n + 2),
      bernTerm n k * (Real.pi : ℂ) ^ (n + 1 - k) * (Real.pi : ℂ) ^ k) =
      (Real.pi : ℂ) * (2 * (Real.pi : ℂ)) ^ (2 * n) * ∑ k ∈ Finset.range (n + 2), bernTerm n k by
      rw [zpow_natCast, show (2 : ℂ) ^ (2 * (n : ℤ)) = (2 : ℂ) ^ (2 * n) by norm_cast, mul_pow,
        ← mul_assoc, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have := Finset.mem_range.mp hk
      trans (2 : ℂ) ^ (2 * n) * bernTerm n k * (Real.pi : ℂ) ^ (2 * n + 1)
      · rw [show 2 * n + 1 = n + (n + 1 - k) + k by omega, pow_add, pow_add]; ring
      · rw [pow_succ']; ring] at hram
  dsimp [bernTerm] at hram; push_cast at hram ⊢
  linear_combination hram - (riemannZeta (2 * (n : ℂ) + 1) + 2 * ∑' m : ℕ+,
    1 / ((m : ℂ) ^ (2 * n + 1) * (Complex.exp (2 * (Real.pi : ℂ) * m) - 1))) * hpi_inv

private lemma tsum_pnat_pow {𝕜 : Type*} [NormedField 𝕜] {r : 𝕜} (hr : ‖r‖ < 1) :
    ∑' k : ℕ+, r ^ (k : ℕ) = r / (1 - r) := by
  rw [← Equiv.pnatEquivNat.symm.tsum_eq, div_eq_mul_inv]
  simpa [pow_succ', Equiv.pnatEquivNat_symm_apply] using
    ((hasSum_geometric_of_norm_lt_one hr).mul_left r).tsum_eq

private lemma eta_imag_mul_eq {γ : ℝ} (hγ : 0 < γ) :
    ModularForm.eta (I * ((γ / Real.pi : ℝ) : ℂ)) =
      ((Real.exp (-γ / 12) * ∏' m : ℕ+, (1 - Real.exp (-2 * γ * m)) : ℝ) : ℂ) := by
  change ModularForm.eta (uhpPt hγ : ℂ) = _
  have hterm (n : ℕ) : 1 - ModularForm.eta_q n (uhpPt hγ : ℂ) =
      ((1 - Real.exp (-2 * γ * (n + 1 : ℕ)) : ℝ) : ℂ) := by
    rw [ModularForm.eta_q_eq_cexp, show 2 * (Real.pi : ℂ) * I * (n + 1) * (uhpPt hγ : ℂ) =
        ((-2 * γ * (n + 1 : ℕ) : ℝ) : ℂ) by
      rw [mul_right_comm _ ((n : ℂ) + 1), two_pi_I_mul_uhpPt hγ]; push_cast; ring, ← ofReal_exp]
    push_cast; rfl
  have hmult : Multipliable (fun m : ℕ+ ↦ 1 - Real.exp (-2 * γ * m)) :=
    multipliable_one_add_of_summable (((summable_geometric_of_lt_one (Real.exp_pos (-2 * γ)).le
      (Real.exp_lt_one_iff.mpr (by linarith))).comp_injective PNat.coe_injective).congr fun m ↦
      by dsimp; rw [abs_neg, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]; congr 1; ring)
  rw [ModularForm.eta, Function.Periodic.qParam, two_pi_I_mul_uhpPt hγ,
    show -2 * (γ : ℂ) / ((24 : ℝ) : ℂ) = ((-γ / 12 : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp,
    show ∏' n : ℕ, (1 - ModularForm.eta_q n (uhpPt hγ : ℂ)) =
        ((∏' m : ℕ+, (1 - Real.exp (-2 * γ * m)) : ℝ) : ℂ) from by
      simp_rw [hterm]; exact HasProd.tprod_eq (((continuous_ofReal.tendsto _).comp
        (Equiv.pnatEquivNat.symm.hasProd_iff.mpr hmult.hasProd)).congr
        fun s ↦ by simp [Equiv.pnatEquivNat_symm_apply, ofReal_prod]), ← ofReal_mul]

/-- Real infinite-product modular invariance of the Dedekind eta function (`α^{1/4} e^{-α/12}
∏ (1 - e^{-2αm}) = β^{1/4} e^{-β/12} ∏ (1 - e^{-2βm})` for `α * β = π^2`). -/
theorem dedekind_eta_modular_invariance {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2) :
    α ^ (1 / 4 : ℝ) * Real.exp (-α / 12) * ∏' m : ℕ+, (1 - Real.exp (-2 * α * m)) =
      β ^ (1 / 4 : ℝ) * Real.exp (-β / 12) * ∏' m : ℕ+, (1 - Real.exp (-2 * β * m)) := by
  have heta := ModularForm.eta_comp_eq_csqrt_I_inv (uhpPt hα).2
  simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
    show -1 / (uhpPt hα : ℂ) = I * ((β / Real.pi : ℝ) : ℂ) by
      have hS := congrArg UpperHalfPlane.coe (riemann_S_smul_uhp hα hβ hαβ)
      rw [UpperHalfPlane.modular_S_smul] at hS; rwa [neg_div, one_div, ← inv_neg]] at heta
  have hsqrt_zα : Complex.sqrt (uhpPt hα : ℂ) =
      Complex.sqrt I * (Real.sqrt (α / Real.pi) : ℂ) := by
    have hr := div_pos hα Real.pi_pos; dsimp [uhpPt]
    rw [sqrt_eq_real_add_ite, sqrt_I, Real.sqrt_inv 2, norm_mul, norm_I, one_mul, norm_real,
      Real.norm_eq_abs, abs_of_pos hr]; simp [hr.le, Real.sqrt_div hr.le]; ring
  have hsqI : Complex.sqrt I ≠ 0 := fun h0 ↦ I_ne_zero (by rw [← complex_sqrt_sq I, h0]; norm_num)
  rw [hsqrt_zα, ← mul_assoc (Complex.sqrt I)⁻¹, ← mul_assoc (Complex.sqrt I)⁻¹,
    inv_mul_cancel₀ hsqI, one_mul] at heta
  change ModularForm.eta _ = _ * ModularForm.eta (I * ((α / Real.pi : ℝ) : ℂ)) at heta
  rw [eta_imag_mul_eq hβ, eta_imag_mul_eq hα, ← ofReal_mul] at heta
  have hβ_mul : β ^ (1 / 4 : ℝ) * Real.sqrt (α / Real.pi) = α ^ (1 / 4 : ℝ) := by
    rw [(div_eq_iff Real.pi_ne_zero).mpr (by rw [mul_comm, pi_mul_sqrt_div hα hβ hαβ]),
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (div_pos hα hβ).le,
      show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num, Real.div_rpow hα.le hβ.le,
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos hβ _).ne']
  have h := congrArg (β ^ (1 / 4 : ℝ) * ·) (ofReal_injective heta)
  rw [← mul_assoc _ (Real.sqrt _), hβ_mul] at h; linear_combination -h

private lemma tprod_one_sub_exp_eq {γ : ℝ} (hγ : 0 < γ) :
    ∏' k : ℕ+, (1 - Real.exp (-2 * γ * k)) =
      Real.exp (-∑' m : ℕ+, 1 / ((m : ℝ) * (Real.exp (2 * γ * m) - 1))) := by
  have hk_lt (k : ℕ+) : Real.exp (-2 * γ * k) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [show (1 : ℝ) ≤ k from Nat.one_le_cast.mpr k.pos])
  have hlog_sum (k : ℕ+) : HasSum (fun m : ℕ+ ↦ (Real.exp (-2 * γ * k)) ^ (m : ℕ) / (m : ℝ))
      (-Real.log (1 - Real.exp (-2 * γ * k))) := Equiv.pnatEquivNat.symm.hasSum_iff.mp
    ((Real.hasSum_pow_div_log_of_abs_lt_one ((abs_of_pos (Real.exp_pos _)).symm ▸ hk_lt
      k)).congr_fun fun _ ↦ by simp [Equiv.pnatEquivNat_symm_apply])
  have hprod_sum : Summable (fun km : ℕ+ × ℕ+ ↦
      (Real.exp (-2 * γ * km.1)) ^ (km.2 : ℕ) / (km.2 : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun ⟨k, m⟩ ↦ by
      rw [← Real.exp_nat_mul, show (m : ℕ) * (-2 * γ * k) = ((k * m : ℕ) : ℝ) * (-2 * γ) by
        push_cast; ring, Real.exp_nat_mul]
      exact div_le_self (by positivity) (Nat.one_le_cast.mpr m.pos))
      (by simpa using summable_prod_mul_pow 0 (r := Real.exp (-2 * γ)) (by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith) :
        Summable fun km : ℕ+ × ℕ+ ↦ Real.exp (-2 * γ) ^ (km.1 * km.2 : ℕ))
  rw [HasProd.tprod_eq (((Real.continuous_exp.tendsto _).comp (summable_neg_iff.mp
    (hprod_sum.prod.congr fun k ↦ (hlog_sum k).tsum_eq)).hasSum).congr fun s ↦ by
    simp [Real.exp_sum, fun k ↦ Real.exp_log (sub_pos.mpr (hk_lt k)), -neg_mul]),
    ← neg_neg (∑' k : ℕ+, Real.log (1 - Real.exp (-2 * γ * k))), ← tsum_neg]; congr 2
  rw [tsum_congr fun k ↦ (hlog_sum k).tsum_eq.symm, hprod_sum.prod_symm.tsum_comm]
  refine tsum_congr fun m ↦ ?_
  have hegt : 1 < Real.exp (2 * γ * m) := Real.one_lt_exp_iff.mpr (by positivity)
  rw [tsum_div_const, show ∑' k : ℕ+, (Real.exp (-2 * γ * k)) ^ (m : ℕ) =
      Real.exp (-2 * γ * m) / (1 - Real.exp (-2 * γ * m)) by
    rw [← tsum_pnat_pow (by simpa [abs_of_pos (Real.exp_pos _)] using hk_lt m)]
    exact tsum_congr fun k ↦ by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; ring,
    show Real.exp (-2 * γ * m) = (Real.exp (2 * γ * m))⁻¹ by rw [← Real.exp_neg]; congr 1; ring]
  field_simp [(sub_pos.mpr hegt).ne', (sub_pos.mpr (inv_lt_one_of_one_lt₀ hegt)).ne',
    (Nat.cast_pos.mpr m.pos).ne', (Real.exp_pos (2 * γ * m)).ne']

/-- Repaired logarithmic form of Dedekind eta modularity (`main.tex` line 241, replacing
`-(1/4) * log(α/β)` with `+(1/4) * log(α/β)`). -/
theorem ramanujan_eta_log_identity {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2) :
    ∑' m : ℕ+, 1 / ((m : ℝ) * (Real.exp (2 * α * m) - 1)) -
        ∑' m : ℕ+, 1 / ((m : ℝ) * (Real.exp (2 * β * m) - 1)) =
      (β - α) / 12 + (1 / 4 : ℝ) * Real.log (α / β) := by
  have heta := dedekind_eta_modular_invariance hα hβ hαβ
  rw [tprod_one_sub_exp_eq hα, tprod_one_sub_exp_eq hβ, Real.rpow_def_of_pos hα,
    Real.rpow_def_of_pos hβ, mul_comm (Real.log α), mul_comm (Real.log β), ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add] at heta
  have := Real.exp_injective heta; rw [Real.log_div hα.ne' hβ.ne']; linarith

/-! ### Eisenstein divisor series (`main.tex` line 248) and `Ramanujan_zeta` (`Prop 2.1`) -/

/-- Positive-integer-power Eisenstein divisor series (`n ≤ -1` case of `main.tex` line 248):
`∑' m : ℕ+, m ^ k / (exp(2 α m) - 1) = ∑' m : ℕ+, σ k m * exp(-2 α m)`. -/
theorem ramanujan_series_pow_eq_tsum_sigma (k : ℕ) {α : ℝ} (hα : 0 < α) :
    ∑' m : ℕ+, (m : ℂ) ^ k / (Complex.exp (2 * (α : ℂ) * m) - 1) =
      ∑' m : ℕ+, (ArithmeticFunction.sigma k m : ℂ) * Complex.exp (-2 * (α : ℂ) * m) := by
  rw [tsum_pow_div_exp_sub_one_eq_sigma k hα]; refine tsum_congr fun m ↦ ?_
  rw [two_pi_I_mul_uhpPt hα, ← exp_nat_mul]; congr 2; ring

/-- Repaired reciprocal-power divisor series (`main.tex` line 248, replacing the exponent typo
`2n - 1` with `2n + 1`). -/
theorem ramanujan_series_inv_pow_eq_tsum_sigma (n : ℕ) {α : ℝ} (hα : 0 < α) :
    ∑' m : ℕ+, 1 / ((m : ℂ) ^ (2 * n + 1) * (Complex.exp (2 * (α : ℂ) * m) - 1)) =
      ∑' m : ℕ+, ((ArithmeticFunction.sigma (2 * n + 1) m : ℂ) / (m : ℂ) ^ (2 * n + 1)) *
        Complex.exp (-2 * (α : ℂ) * m) := by
  let q : ℂ := Complex.exp (-2 * (α : ℂ))
  have hq_norm : ‖q‖ < 1 := by rw [norm_exp]; simp [Real.exp_lt_one_iff]; linarith
  have hprod_sum : Summable (fun mc : ℕ+ × ℕ+ ↦
      (1 / (mc.1 : ℂ) ^ (2 * n + 1)) * q ^ (mc.1 * mc.2 : ℕ)) :=
    Summable.of_norm_bounded (summable_prod_mul_pow 0 hq_norm).norm fun ⟨m, _⟩ ↦ by
      simp only [pow_zero, one_mul, norm_mul, norm_div, norm_one, norm_pow, norm_natCast]
      simpa [norm_pow] using mul_le_of_le_one_left (pow_nonneg (norm_nonneg q) _)
        (div_le_one_of_le₀ (one_le_pow₀ (by exact_mod_cast m.pos)) (by positivity))
  have hgeom (m : ℕ+) : 1 / ((m : ℂ) ^ (2 * n + 1) * (Complex.exp (2 * (α : ℂ) * m) - 1)) =
      ∑' c : ℕ+, (1 / (m : ℂ) ^ (2 * n + 1)) * q ^ (m * c : ℕ) := by
    have hqm : q ^ (m : ℕ) = (Complex.exp (2 * (α : ℂ) * m))⁻¹ := by
      dsimp [q]; rw [← exp_nat_mul, ← exp_neg]; congr 2; ring
    rw [tsum_mul_left]; simp_rw [pow_mul]
    rw [tsum_pnat_pow (norm_pow q m ▸ pow_lt_one₀ (norm_nonneg _) hq_norm m.ne_zero), hqm]
    field_simp [Nat.cast_ne_zero.mpr m.ne_zero, cexp_two_mul_sub_one_ne_zero hα m,
      one_sub_cexp_inv_ne_zero hα m, exp_ne_zero _]
  simp_rw [hgeom]; rw [← hprod_sum.tsum_prod, ← sigmaAntidiagonalEquivProd.tsum_eq]
  have hmul : ∀ (m : ℕ+) (d : (m : ℕ).divisorsAntidiagonal), ((sigmaAntidiagonalEquivProd
      ⟨m, d⟩).1 : ℕ) * (sigmaAntidiagonalEquivProd ⟨m, d⟩).2 = m := fun _ d ↦
    divisorsAntidiagonalFactors_eq d
  have heq : (fun p : (m : ℕ+) × (m : ℕ).divisorsAntidiagonal ↦ (1 /
        ((sigmaAntidiagonalEquivProd p).1 : ℂ) ^ (2 * n + 1)) * q ^
        ((sigmaAntidiagonalEquivProd p).1 * (sigmaAntidiagonalEquivProd p).2 : ℕ)) =
      fun p ↦ (1 / (p.2.1.1 : ℂ) ^ (2 * n + 1)) * q ^ (p.1 : ℕ) :=
    funext fun ⟨m, d, hd⟩ ↦ by rw [hmul m ⟨d, hd⟩]; rfl
  have hsum : Summable (fun p : (m : ℕ+) × (m : ℕ).divisorsAntidiagonal ↦
      (1 / (p.2.1.1 : ℂ) ^ (2 * n + 1)) * q ^ (p.1 : ℕ)) :=
    heq ▸ sigmaAntidiagonalEquivProd.summable_iff.mpr hprod_sum
  rw [heq, hsum.tsum_sigma]; refine tsum_congr fun m ↦ ?_
  rw [tsum_fintype, Finset.univ_eq_attach]; dsimp only
  rw [← Finset.sum_mul, show Complex.exp (-2 * (α : ℂ) * m) = q ^ (m : ℕ) by
    dsimp [q]; rw [← exp_nat_mul]; congr 1; ring]; congr 1
  rw [Finset.sum_attach _ (fun d : ℕ × ℕ ↦ (1 : ℂ) / (d.1 : ℂ) ^ (2 * n + 1)),
    Nat.sum_divisorsAntidiagonal (fun d _ ↦ (1 : ℂ) / (d : ℂ) ^ (2 * n + 1)),
    ArithmeticFunction.sigma_apply, ← Nat.sum_div_divisors (m : ℕ) (fun d ↦ (d : ℕ) ^
      (2 * n + 1)), Nat.cast_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
  rw [Nat.cast_pow, Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd0, div_pow]
  field_simp [hd0, Nat.cast_ne_zero.mpr m.ne_zero]

/-- Repaired Proposition 2.1 (`Ramanujan_zeta`, lines 290-297), with `1 ≤ n`, `(-1)^k`, and
`ζ(2k)` in place of `0 ≤ n` and `ζ(2n)`. -/
theorem ramanujan_zeta_convolution {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2) {n : ℕ} (hn : 1 ≤ n) :
    (α : ℂ) ^ (-(n : ℤ)) * ((1 / 2 : ℂ) * riemannZeta (2 * n + 1) +
        ∑' m : ℕ+, 1 / ((m : ℂ) ^ (2 * n + 1) * (Complex.exp (2 * (α : ℂ) * m) - 1)) -
        (1 / (2 * (α : ℂ))) * riemannZeta (2 * n + 2)) -
      (-(β : ℂ)) ^ (-(n : ℤ)) * ((1 / 2 : ℂ) * riemannZeta (2 * n + 1) +
        ∑' m : ℕ+, 1 / ((m : ℂ) ^ (2 * n + 1) * (Complex.exp (2 * (β : ℂ) * m) - 1)) -
        (1 / (2 * (β : ℂ))) * riemannZeta (2 * n + 2)) =
      ((-1 : ℂ) ^ n / (Real.pi : ℂ) ^ (2 * n + 2)) * ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ k *
        riemannZeta (2 * k) * riemannZeta (2 * n - 2 * k + 2) * (α : ℂ) ^ (n - k + 1) *
        (β : ℂ) ^ k := by
  have ⟨hαc, hβc⟩ : (α : ℂ) ≠ 0 ∧ (β : ℂ) ≠ 0 := by simp [hα.ne', hβ.ne']
  have hpi_ab := pi_pow_eq_mul_pow hαβ n
  have hram := ramanujan_odd_zeta hα hβ hαβ (Nat.cast_ne_zero.mpr (by omega : n ≠ 0))
  rw [sum_range_int_eq_bernTerm n α β, tsum_zpow_neg_div_exp α n, tsum_zpow_neg_div_exp β n,
    show (2 : ℂ) ^ (2 * (n : ℤ)) = (2 : ℂ) ^ (2 * n) by norm_cast, Finset.mul_sum] at hram
  let C : ℂ := (-1 : ℂ) ^ n / (Real.pi : ℂ) ^ (2 * n + 2)
  let T : ℕ → ℂ := fun k ↦ C * ((-1 : ℂ) ^ k * riemannZeta (2 * k) *
    riemannZeta (2 * (n : ℂ) + 2 - 2 * k) * (α : ℂ) ^ (n + 1 - k) * (β : ℂ) ^ k)
  have hterm : ∀ k ∈ Finset.range (n + 2), (2 : ℂ) ^ (2 * n) * (bernTerm n k *
      (α : ℂ) ^ (n + 1 - k) * (β : ℂ) ^ k) = T k := fun k hk ↦ by
    dsimp [T, C]; rw [neg_one_pow_mul_zeta_pair n k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]; rw [neg_one_pow_sq n, mul_one]
  rw [Finset.sum_congr rfl hterm, sum_range_add_two_split T n] at hram
  have ht0 : T 0 = -(-(β : ℂ)) ^ (-(n : ℤ)) * (1 / (2 * (β : ℂ)) * riemannZeta (2 * n + 2)) := by
    dsimp [T, C]; rw [hpi_ab, zpow_neg, zpow_natCast, neg_pow (β : ℂ) n, pow_succ' (β : ℂ) n]
    simp [riemannZeta_zero]; field_simp [hαc, hβc, pow_ne_zero n (by norm_num : (-1 : ℂ) ≠ 0)]
    rw [neg_one_pow_sq n, one_mul]
  have htn1 : T (n + 1) =
      (α : ℂ) ^ (-(n : ℤ)) * (1 / (2 * (α : ℂ)) * riemannZeta (2 * n + 2)) := by
    dsimp [T, C]; rw [hpi_ab, zpow_neg, zpow_natCast, Nat.sub_self, pow_succ' (α : ℂ) n,
      show 2 * (n : ℂ) + 2 - 2 * ((n + 1 : ℕ) : ℂ) = 0 by push_cast; ring]
    simp [riemannZeta_zero]; field_simp [hαc, hβc]
    rw [pow_succ (-1 : ℂ) n, ← mul_assoc, ← sq, neg_one_pow_sq n]; ring
  have hmid : ∑ k ∈ Finset.Icc 1 n, T k = C * ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ k *
      riemannZeta (2 * k) * riemannZeta (2 * n - 2 * k + 2) * (α : ℂ) ^ (n - k + 1) *
      (β : ℂ) ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have := Finset.mem_Icc.mp hk; dsimp [T]; rw [show n - k + 1 = n + 1 - k by omega]; ring_nf
  rw [ht0, htn1, hmid] at hram; dsimp [C] at hram; push_cast at hram ⊢; linear_combination hram

end Papers.arxiv_2107_06457
