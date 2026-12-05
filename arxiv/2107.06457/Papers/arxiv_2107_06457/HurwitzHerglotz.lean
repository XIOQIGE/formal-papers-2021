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

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.HurwitzZeta
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2107_06457.Defs

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Data.PNat.Equiv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2107_06457.InfiniteConv
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# Hurwitz Zeta and Higher Herglotz Function Ramanujan Identities

Formalizes the Hurwitz zeta Ramanujan identity (`thm:Hurwitz`, `eq:Hurwitz_main`) and the
repaired higher Herglotz function transformation of Dixit, Gupta, and Kumar (`Prop 3.14` /
`Atul_Herglotz` and its $m = 1$ modular corollary). All results hold under standard Lean axioms.
-/

open Complex
open scoped BigOperators

public section

namespace Papers.arxiv_2107_06457

/-! ### Elementary series and norm-bound helpers -/

private lemma pnat_zeta_eq {p : ℕ} (hp : 1 < p) :
    ∑' n : ℕ+, (1 : ℂ) / (n : ℂ) ^ p = riemannZeta p := by
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ p),
    zeta_eq_tsum_one_div_nat_add_one_cpow (by exact_mod_cast hp : 1 < (p : ℂ).re)]
  exact tsum_congr fun n ↦ by simp [cpow_natCast, Nat.cast_add_one]

private lemma summable_pnat_inv_pow_real {p : ℕ} (hp : 1 < p) :
    Summable (fun n : ℕ+ ↦ (1 : ℝ) / (n : ℝ) ^ p) :=
  ((Real.summable_nat_pow_inv.mpr hp).subtype (fun n : ℕ ↦ 0 < n)).congr fun _ ↦ (one_div _).symm

private lemma summable_nat_add_inv_pow_real {x : ℝ} (hx : 0 < x) {p : ℕ} (hp : 1 < p) :
    Summable (fun n : ℕ ↦ (1 : ℝ) / (n + x) ^ p) := by
  have h1 : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ p)⁻¹) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr hp)
  refine (summable_nat_add_iff 1).mp
    (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) h1)
  rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) p

private lemma re_inv_pos {z : ℂ} (hz : 0 < z.re) : 0 < z⁻¹.re := by
  rw [Complex.inv_re]
  exact div_pos hz (Complex.normSq_pos.mpr fun h ↦ by simp [h] at hz)

private lemma norm_sq_add_sq_mul_ge {k n : ℕ+} {u : ℂ} :
    2 * u.re * (k : ℝ) * (n : ℝ) ≤ ‖(k : ℂ) ^ 2 + (n : ℂ) ^ 2 * u ^ 2‖ := by
  have hsq : (2 * u.re * (k : ℝ) * (n : ℝ)) ^ 2 ≤ ‖(k : ℂ) ^ 2 + (n : ℂ) ^ 2 * u ^ 2‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, show Complex.normSq ((k : ℂ) ^ 2 + (n : ℂ) ^ 2 * u ^ 2) =
        ((k : ℝ) ^ 2 - (n : ℝ) ^ 2 * Complex.normSq u) ^ 2 + (2 * u.re * k * n) ^ 2 by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, sq, Complex.natCast_re, Complex.natCast_im]; ring]
    exact le_add_of_nonneg_left (sq_nonneg _)
  nlinarith [norm_nonneg ((k : ℂ) ^ 2 + (n : ℂ) ^ 2 * u ^ 2)]

/-! ### Digamma generating function identities -/

/-- Digamma generating function series (`eq:Hurwitz` prep, lines 870 & 1340):
`∑' n : ℕ, w^2 / ((n + x)^2 - w^2) = (w / 2) * (ψ(x + w) - ψ(x - w))`. -/
theorem digamma_diff_eq_tsum (x w : ℂ) (hxw : ∀ n : ℕ, ((n : ℂ) + x) ^ 2 ≠ w ^ 2) :
    Summable (fun n : ℕ ↦ w ^ 2 / (((n : ℂ) + x) ^ 2 - w ^ 2)) ∧
      ∑' n : ℕ, w ^ 2 / (((n : ℂ) + x) ^ 2 - w ^ 2) =
        (w / 2) * (Complex.digamma (x + w) - Complex.digamma (x - w)) := by
  have hpos : ∀ m : ℕ, x + w ≠ -(m : ℂ) := fun m h ↦ hxw m (by
    rw [show (m : ℂ) + x = -w by linear_combination h, neg_sq])
  have hneg : ∀ m : ℕ, x - w ≠ -(m : ℂ) := fun m h ↦ hxw m (by
    rw [show (m : ℂ) + x = w by linear_combination h])
  have hterm : ∀ n : ℕ,
      (1 / ((n : ℂ) + 1) - 1 / (x + w + n)) - (1 / ((n : ℂ) + 1) - 1 / (x - w + n)) =
        2 * w / (((n : ℂ) + x) ^ 2 - w ^ 2) := fun n ↦ by
    have hp : x + w + (n : ℂ) ≠ 0 := fun h ↦ hpos n (by linear_combination h)
    have hn : x - w + (n : ℂ) ≠ 0 := fun h ↦ hneg n (by linear_combination h)
    field_simp [hp, hn, sub_ne_zero.mpr (hxw n)]; ring
  have hsum2 : Summable (fun n : ℕ ↦ 2 * w / (((n : ℂ) + x) ^ 2 - w ^ 2)) :=
    ((Complex.summable_gaussSeries (x + w)).sub
      (Complex.summable_gaussSeries (x - w))).congr hterm
  refine ⟨(hsum2.mul_left (w / 2)).congr fun n ↦ by ring, ?_⟩
  rw [Complex.digamma_eq_gaussSeries hpos, Complex.digamma_eq_gaussSeries hneg,
    show ∀ A B : ℂ, (-Real.eulerMascheroniConstant + A) -
      (-Real.eulerMascheroniConstant + B) = A - B by intros; ring,
    ← (Complex.summable_gaussSeries (x + w)).tsum_sub (Complex.summable_gaussSeries (x - w)),
    tsum_congr hterm, ← hsum2.tsum_mul_left]
  exact tsum_congr fun n ↦ by ring

private lemma norm_inv_nat_add_sq_add_sq_le {y : ℝ} (hy : 0 < y) (t : ℝ) (k : ℕ) :
    ‖1 / (((k + y : ℝ) : ℂ) ^ 2 + (t : ℂ) ^ 2)‖ ≤ (1 : ℝ) / (k + y) ^ 2 := by
  rw [norm_div, norm_one, show ‖((k + y : ℝ) : ℂ) ^ 2 + (t : ℂ) ^ 2‖ = (k + y) ^ 2 + t ^ 2 by
    norm_cast; exact Real.norm_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right (sq_nonneg t))

private lemma summable_nat_add_sq_add_sq {y t : ℝ} (hy : 0 < y) :
    Summable (fun k : ℕ ↦ 1 / (((k + y : ℝ) : ℂ) ^ 2 + (t : ℂ) ^ 2)) :=
  Summable.of_norm_bounded (summable_nat_add_inv_pow_real hy (p := 2) (by decide))
    (norm_inv_nat_add_sq_add_sq_le hy t)

private lemma norm_digamma_add_I_mul_sub_le {y t : ℝ} (hy : 0 < y) :
    ‖Complex.digamma ((y : ℂ) + Complex.I * (t : ℂ)) -
        Complex.digamma ((y : ℂ) - Complex.I * (t : ℂ))‖ ≤
      2 * |t| * ∑' k : ℕ, (1 : ℝ) / (k + y) ^ 2 := by
  have hpos : ∀ m : ℕ, (y : ℂ) + Complex.I * (t : ℂ) ≠ -(m : ℂ) := fun m h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith
  have hneg : ∀ m : ℕ, (y : ℂ) - Complex.I * (t : ℂ) ≠ -(m : ℂ) := fun m h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith
  have hterm : ∀ k : ℕ,
      (1 / ((k : ℂ) + 1) - 1 / ((y : ℂ) + Complex.I * (t : ℂ) + k)) -
        (1 / ((k : ℂ) + 1) - 1 / ((y : ℂ) - Complex.I * (t : ℂ) + k)) =
      (2 * Complex.I * (t : ℂ)) * (1 / (((k + y : ℝ) : ℂ) ^ 2 + (t : ℂ) ^ 2)) := fun k ↦ by
    have hp : (y : ℂ) + Complex.I * (t : ℂ) + k ≠ 0 := fun h ↦ hpos k (by linear_combination h)
    have hn : (y : ℂ) - Complex.I * (t : ℂ) + k ≠ 0 := fun h ↦ hneg k (by linear_combination h)
    have hmul : ((y : ℂ) + Complex.I * (t : ℂ) + k) * ((y : ℂ) - Complex.I * (t : ℂ) + k) =
        (((k + y : ℝ) : ℂ) ^ 2 + (t : ℂ) ^ 2) := by
      push_cast; linear_combination -(t : ℂ) ^ 2 * Complex.I_sq
    rw [← hmul]; field_simp [hp, hn]; ring
  rw [show Complex.digamma ((y : ℂ) + Complex.I * (t : ℂ)) -
      Complex.digamma ((y : ℂ) - Complex.I * (t : ℂ)) =
      2 * Complex.I * (t : ℂ) * ∑' k : ℕ, 1 / (((k + y : ℝ) : ℂ) ^ 2 + (t : ℂ) ^ 2) by
    rw [Complex.digamma_eq_gaussSeries hpos, Complex.digamma_eq_gaussSeries hneg,
      show ∀ A B : ℂ, (-Real.eulerMascheroniConstant + A) -
        (-Real.eulerMascheroniConstant + B) = A - B by intros; ring,
      ← (Complex.summable_gaussSeries _).tsum_sub (Complex.summable_gaussSeries _),
      tsum_congr hterm, (summable_nat_add_sq_add_sq hy).tsum_mul_left]]
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  have hc := summable_nat_add_sq_add_sq (y := y) (t := t) hy
  exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hc.norm).trans
    (hc.norm.tsum_le_tsum (norm_inv_nat_add_sq_add_sq_le hy t)
      (summable_nat_add_inv_pow_real hy (p := 2) (by decide)))) (by positivity)

/-- Zeta generating function for `x_n = (n + x)^2 / β`, `a_n = 1`. -/
theorem zetaGenFun_sq_add_div {x β : ℝ} (hβ : 0 < β) {z w : ℂ}
    (hz : ∀ n : ℕ, ((n + x : ℝ) : ℂ) ^ 2 / (β : ℂ) ≠ z)
    (hw : w ^ 2 = (β : ℂ) * z) :
    zetaGenFun (fun n : ℕ ↦ ((n + x : ℝ) : ℂ) ^ 2 / (β : ℂ)) (fun _ ↦ 1) z =
      (w / 2) * (Complex.digamma ((x : ℂ) + w) - Complex.digamma ((x : ℂ) - w)) := by
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hxw : ∀ n : ℕ, ((n : ℂ) + (x : ℂ)) ^ 2 ≠ w ^ 2 := fun n h ↦ hz n (by
    have h2 : ((n + x : ℝ) : ℂ) ^ 2 = (β : ℂ) * z := by
      rw [← hw]; push_cast at h ⊢; exact h
    rw [h2]; field_simp [hβc])
  rw [zetaGenFun_apply, ← (digamma_diff_eq_tsum (x : ℂ) w hxw).2]
  refine tsum_congr fun n ↦ ?_
  have hsub : ((n + x : ℝ) : ℂ) ^ 2 / (β : ℂ) - z ≠ 0 := sub_ne_zero.mpr (hz n)
  have h1 : z / (((n + x : ℝ) : ℂ) ^ 2 / (β : ℂ) - z) =
      ((β : ℂ) * z) / (((n : ℂ) + (x : ℂ)) ^ 2 - (β : ℂ) * z) := by
    push_cast; field_simp [hβc, hsub]
  rw [one_mul, h1, ← hw]

/-- Zeta generating function for `y_n = -(n + y)^2 / α`, `b_n = 1`. -/
theorem zetaGenFun_neg_sq_add_div {y α : ℝ} (hα : 0 < α) {z w : ℂ}
    (hz : ∀ n : ℕ, -((n + y : ℝ) : ℂ) ^ 2 / (α : ℂ) ≠ z)
    (hw : w ^ 2 = -(α : ℂ) * z) :
    zetaGenFun (fun n : ℕ ↦ -((n + y : ℝ) : ℂ) ^ 2 / (α : ℂ)) (fun _ ↦ 1) z =
      (w / 2) * (Complex.digamma ((y : ℂ) + w) - Complex.digamma ((y : ℂ) - w)) := by
  have h := zetaGenFun_sq_add_div hα (x := y) (z := -z) (w := w)
    (fun n hn ↦ hz n (by rw [neg_div, hn, neg_neg])) (by rw [hw]; ring)
  rw [← h, zetaGenFun_apply, zetaGenFun_apply]
  exact tsum_congr fun n ↦ by
    rw [show -((n + y : ℝ) : ℂ) ^ 2 / (α : ℂ) - z =
      -(((n + y : ℝ) : ℂ) ^ 2 / (α : ℂ) - (-z)) by ring, div_neg, neg_div]

/-! ### Hurwitz zeta Ramanujan identity (`thm:Hurwitz`, `eq:Hurwitz_main`) -/

private lemma summable_hurwitz_digamma_tail {α β x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {N : ℕ} (hN : 1 ≤ N) :
    Summable (fun n : ℕ ↦
      (1 / ((x : ℂ) + n) ^ (2 * N + 1)) *
        (Complex.digamma ((y : ℂ) + Complex.I * (Real.sqrt (α / β) : ℂ) * ((x : ℂ) + n)) -
          Complex.digamma ((y : ℂ) - Complex.I * (Real.sqrt (α / β) : ℂ) * ((x : ℂ) + n)))) := by
  let C : ℝ := 2 * Real.sqrt (α / β) * ∑' k : ℕ, (1 : ℝ) / (k + y) ^ 2
  refine Summable.of_norm_bounded
    ((summable_nat_add_inv_pow_real hx (p := 2 * N) (by omega)).mul_left C) fun n ↦ ?_
  have hxn : 0 < x + n := by positivity
  have hdig := norm_digamma_add_I_mul_sub_le (t := Real.sqrt (α / β) * (x + n)) hy
  rw [abs_of_nonneg (by positivity : 0 ≤ Real.sqrt (α / β) * (x + n))] at hdig
  rw [norm_mul, norm_div, norm_one, norm_pow, show ‖(x : ℂ) + n‖ = x + n by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg hxn.le],
    show Complex.I * (Real.sqrt (α / β) : ℂ) * ((x : ℂ) + n) =
      Complex.I * ((Real.sqrt (α / β) * (x + n) : ℝ) : ℂ) by push_cast; ring]
  refine (mul_le_mul_of_nonneg_left hdig (by positivity)).trans_eq ?_
  dsimp [C]; rw [add_comm (n : ℝ) x, pow_succ' (x + n) (2 * N)]; field_simp [hxn.ne']

private lemma summable_signed_nat_add_inv {x γ : ℝ} (hx : 0 < x) (hγ : 0 < γ) (s : ℂ)
    (hs : ‖s‖ = 1) {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun n : ℕ ↦ ‖(1 : ℂ) / (s * ((n + x : ℝ) : ℂ) ^ 2 / (γ : ℂ)) ^ k‖) := by
  have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  refine ((summable_nat_add_inv_pow_real hx (p := 2 * k) (by omega)).mul_left
    (γ ^ k)).congr fun n ↦ ?_
  rw [norm_div, norm_one, norm_pow, norm_div, norm_mul, hs, one_mul, norm_pow, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < n + x), abs_of_pos hγ, div_pow, ← pow_mul]
  field_simp [hγc, (by positivity : (0 : ℝ) < n + x).ne']

/-- Hurwitz zeta Ramanujan identity (`thm:Hurwitz`, `eq:Hurwitz_main`) for arbitrary
`0 < x, 0 < y` in series form `\zeta_H(s; x) = \sum_{p=0}^\infty (p + x)^{-s}`. -/
theorem hurwitz_ramanujan_identity_of_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (-(α : ℂ)) ^ (N + 1 - k) * (β : ℂ) ^ k *
        (∑' p : ℕ, 1 / ((p + x : ℝ) : ℂ) ^ (2 * k)) *
        (∑' q : ℕ, 1 / ((q + y : ℝ) : ℂ) ^ (2 * N + 2 - 2 * k)) =
      (β : ℂ) ^ (N + 1) / 2 * Complex.I * (Real.sqrt (α / β) : ℂ) *
        ∑' n : ℕ, (1 / ((x : ℂ) + n) ^ (2 * N + 1)) *
          (Complex.digamma ((y : ℂ) + Complex.I * (Real.sqrt (α / β) : ℂ) * ((x : ℂ) + n)) -
            Complex.digamma ((y : ℂ) - Complex.I * (Real.sqrt (α / β) : ℂ) * ((x : ℂ) + n))) +
      (-(α : ℂ)) ^ (N + 1) / 2 * Complex.I * (Real.sqrt (β / α) : ℂ) *
        ∑' n : ℕ, (1 / ((y : ℂ) + n) ^ (2 * N + 1)) *
          (Complex.digamma ((x : ℂ) + Complex.I * (Real.sqrt (β / α) : ℂ) * ((y : ℂ) + n)) -
            Complex.digamma ((x : ℂ) - Complex.I * (Real.sqrt (β / α) : ℂ) * ((y : ℂ) + n))) := by
  let xSeq : ℕ → ℂ := fun n ↦ ((n + x : ℝ) : ℂ) ^ 2 / (β : ℂ)
  let ySeq : ℕ → ℂ := fun n ↦ -((n + y : ℝ) : ℂ) ^ 2 / (α : ℂ)
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hx_cast : ∀ n : ℕ, xSeq n = (((n + x) ^ 2 / β : ℝ) : ℂ) := fun n ↦ by
    dsimp [xSeq]; push_cast; rfl
  have hy_cast : ∀ n : ℕ, ySeq n = -(((n + y) ^ 2 / α : ℝ) : ℂ) := fun n ↦ by
    dsimp [ySeq]; push_cast; ring
  have hx_re : ∀ p : ℕ, 0 < (xSeq p).re := fun p ↦ by
    rw [hx_cast, Complex.ofReal_re]; positivity
  have hy_re : ∀ q : ℕ, (ySeq q).re < 0 := fun q ↦ by
    rw [hy_cast, Complex.neg_re, Complex.ofReal_re, neg_lt_zero]; positivity
  have hx0 : ∀ p : ℕ, xSeq p ≠ 0 := fun p h ↦ (hx_re p).ne' (by rw [h, Complex.zero_re])
  have hy0 : ∀ q : ℕ, ySeq q ≠ 0 := fun q h ↦ (hy_re q).ne (by rw [h, Complex.zero_re])
  have hxy : ∀ p q : ℕ, xSeq p ≠ ySeq q := fun p q h ↦ by
    linarith [hx_re p, hy_re q, congrArg Complex.re h]
  have hx_norm : ∀ k ∈ Finset.Icc 1 N, Summable (fun p : ℕ ↦ ‖(1 : ℂ) / xSeq p ^ k‖) :=
    fun k hk ↦ (summable_signed_nat_add_inv hx hβ 1 norm_one (Finset.mem_Icc.mp hk).1).congr
      fun p ↦ by dsimp [xSeq]; simp [one_mul]
  have hy_norm : ∀ k ∈ Finset.Icc 1 N, Summable (fun q : ℕ ↦ ‖(1 : ℂ) / ySeq q ^ k‖) :=
    fun k hk ↦ (summable_signed_nat_add_inv hy hα (-1) (by norm_num)
      (Finset.mem_Icc.mp hk).1).congr fun q ↦ by dsimp [ySeq]; simp [neg_div]
  have hbx : ∀ p q : ℕ, ‖xSeq p‖ ≤ 1 * ‖xSeq p - ySeq q‖ := fun p q ↦ by
    rw [one_mul, hx_cast, hy_cast, sub_neg_eq_add, ← Complex.ofReal_add, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact le_add_of_nonneg_right (by positivity)
  have hby : ∀ p q : ℕ, ‖ySeq q‖ ≤ 1 * ‖ySeq q - xSeq p‖ := fun p q ↦ by
    rw [one_mul, norm_sub_rev, hx_cast, hy_cast, sub_neg_eq_add, ← Complex.ofReal_add,
      norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    exact le_add_of_nonneg_left (by positivity)
  have hconv := dirichletConv_tsum_two_of_bound xSeq (fun _ ↦ 1) ySeq (fun _ ↦ 1)
    hN 1 1 zero_le_one zero_le_one hx0 hy0 hxy hx_norm hy_norm hbx hby
  have hlhs_eq :
      dirichletConv (dirichletSeries xSeq (fun _ ↦ 1)) (dirichletSeries ySeq (fun _ ↦ 1)) N =
      ∑ k ∈ Finset.Icc 1 N, (-(α : ℂ)) ^ (N + 1 - k) * (β : ℂ) ^ k *
        (∑' p : ℕ, 1 / ((p + x : ℝ) : ℂ) ^ (2 * k)) *
        (∑' q : ℕ, 1 / ((q + y : ℝ) : ℂ) ^ (2 * N + 2 - 2 * k)) := by
    simp only [dirichletConv_apply, dirichletSeries_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hdx : (∑' p : ℕ, (1 : ℂ) / xSeq p ^ k) =
        (β : ℂ) ^ k * ∑' p : ℕ, 1 / ((p + x : ℝ) : ℂ) ^ (2 * k) := by
      rw [← tsum_mul_left]; refine tsum_congr fun p ↦ ?_
      dsimp [xSeq]; rw [div_pow, ← pow_mul]
      field_simp [hβc, (by positivity : (0 : ℝ) < p + x).ne']
    have hdy : (∑' q : ℕ, (1 : ℂ) / ySeq q ^ (N + 1 - k)) =
        (-(α : ℂ)) ^ (N + 1 - k) * ∑' q : ℕ, 1 / ((q + y : ℝ) : ℂ) ^ (2 * N + 2 - 2 * k) := by
      have h1 : ((-1 : ℂ) ^ (N + 1 - k)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      rw [← tsum_mul_left]; refine tsum_congr fun q ↦ ?_
      dsimp [ySeq]
      rw [neg_div, neg_pow, neg_pow (α : ℂ), div_pow, ← pow_mul,
        show 2 * (N + 1 - k) = 2 * N + 2 - 2 * k by omega]
      field_simp [hαc, (by positivity : (0 : ℝ) < q + y).ne',
        pow_ne_zero (N + 1 - k) (by norm_num : (-1 : ℂ) ≠ 0)]
      rw [h1]
    rw [hdx, hdy]; ring
  have hrhs1 :
      dirichletSeries xSeq (fun p ↦ 1 * zetaGenFun ySeq (fun _ ↦ 1) (xSeq p)) (N + 1) =
      (β : ℂ) ^ (N + 1) / 2 * Complex.I * (Real.sqrt (α / β) : ℂ) *
        ∑' n : ℕ, (1 / ((x : ℂ) + n) ^ (2 * N + 1)) *
          (Complex.digamma ((y : ℂ) + Complex.I * (Real.sqrt (α / β) : ℂ) * ((x : ℂ) + n)) -
            Complex.digamma ((y : ℂ) - Complex.I * (Real.sqrt (α / β) : ℂ) * ((x : ℂ) + n))) := by
    rw [dirichletSeries_apply, ← (summable_hurwitz_digamma_tail hx hy hN).tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    let w : ℂ := Complex.I * (Real.sqrt (α / β) : ℂ) * ((x : ℂ) + n)
    have hw : w ^ 2 = -(α : ℂ) * xSeq n := by
      dsimp [w, xSeq]; rw [mul_pow, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
        Real.sq_sqrt (by positivity)]; push_cast; field_simp [hβc]; ring
    rw [one_mul, zetaGenFun_neg_sq_add_div hα (y := y) (fun m ↦ (hxy n m).symm) hw]
    have hxn0 : ((x : ℂ) + n) ≠ 0 := by exact_mod_cast (by positivity : 0 < x + n).ne'
    dsimp [xSeq, w]
    rw [div_pow, ← pow_mul, show ((n + x : ℝ) : ℂ) = (x : ℂ) + n by push_cast; ring,
      show ((x : ℂ) + n) ^ (2 * (N + 1)) = ((x : ℂ) + n) * ((x : ℂ) + n) ^ (2 * N + 1) by ring]
    field_simp [hβc, hxn0]
  have hrhs2 :
      dirichletSeries ySeq (fun q ↦ 1 * zetaGenFun xSeq (fun _ ↦ 1) (ySeq q)) (N + 1) =
      (-(α : ℂ)) ^ (N + 1) / 2 * Complex.I * (Real.sqrt (β / α) : ℂ) *
        ∑' n : ℕ, (1 / ((y : ℂ) + n) ^ (2 * N + 1)) *
          (Complex.digamma ((x : ℂ) + Complex.I * (Real.sqrt (β / α) : ℂ) * ((y : ℂ) + n)) -
            Complex.digamma ((x : ℂ) - Complex.I * (Real.sqrt (β / α) : ℂ) * ((y : ℂ) + n))) := by
    rw [dirichletSeries_apply, ← (summable_hurwitz_digamma_tail hy hx hN).tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    let w : ℂ := Complex.I * (Real.sqrt (β / α) : ℂ) * ((y : ℂ) + n)
    have hw : w ^ 2 = (β : ℂ) * ySeq n := by
      dsimp [w, ySeq]; rw [mul_pow, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
        Real.sq_sqrt (by positivity)]; push_cast; field_simp [hαc]; ring
    rw [one_mul, zetaGenFun_sq_add_div hβ (x := x) (fun m ↦ hxy m n) hw]
    have hyn0 : ((y : ℂ) + n) ≠ 0 := by exact_mod_cast (by positivity : 0 < y + n).ne'
    dsimp [ySeq, w]
    have h1 : ((-1 : ℂ) ^ (N + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [neg_div, neg_pow, neg_pow (α : ℂ), div_pow, ← pow_mul,
      show ((n + y : ℝ) : ℂ) = (y : ℂ) + n by push_cast; ring,
      show ((y : ℂ) + n) ^ (2 * (N + 1)) = ((y : ℂ) + n) * ((y : ℂ) + n) ^ (2 * N + 1) by ring]
    field_simp [hαc, hyn0, pow_ne_zero (N + 1) (by norm_num : (-1 : ℂ) ≠ 0)]
    rw [h1]; ring
  rw [← hlhs_eq, hconv, hrhs1, hrhs2]

private lemma hurwitzZeta_eq_tsum {z : ℝ} (hz : z ∈ Set.Ioc (0 : ℝ) 1) {d : ℕ} (hd : 1 < d) :
    ∑' n : ℕ, 1 / ((n + z : ℝ) : ℂ) ^ d = HurwitzZeta.hurwitzZeta (z : UnitAddCircle) d := by
  have hre : 1 < (d : ℂ).re := by norm_cast
  rw [← (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ⟨hz.1.le, hz.2⟩ hre).tsum_eq]
  exact tsum_congr fun n ↦ by rw [Complex.cpow_natCast]; push_cast; rfl

/-- Hurwitz zeta Ramanujan identity (`thm:Hurwitz`, `eq:Hurwitz_main`) on `x, y ∈ (0, 1]`
stated directly with Mathlib's `HurwitzZeta.hurwitzZeta`. -/
theorem hurwitz_ramanujan_identity {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {x y : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) (hy : y ∈ Set.Ioc (0 : ℝ) 1)
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (-(α : ℂ)) ^ (N + 1 - k) * (β : ℂ) ^ k *
        HurwitzZeta.hurwitzZeta (x : UnitAddCircle) (2 * k) *
        HurwitzZeta.hurwitzZeta (y : UnitAddCircle) (2 * N + 2 - 2 * k) =
      (β : ℂ) ^ (N + 1) / 2 * Complex.I * (Real.sqrt (α / β) : ℂ) *
        ∑' n : ℕ, (1 / ((x : ℂ) + n) ^ (2 * N + 1)) *
          (Complex.digamma ((y : ℂ) + Complex.I * (Real.sqrt (α / β) : ℂ) * ((x : ℂ) + n)) -
            Complex.digamma ((y : ℂ) - Complex.I * (Real.sqrt (α / β) : ℂ) * ((x : ℂ) + n))) +
      (-(α : ℂ)) ^ (N + 1) / 2 * Complex.I * (Real.sqrt (β / α) : ℂ) *
        ∑' n : ℕ, (1 / ((y : ℂ) + n) ^ (2 * N + 1)) *
          (Complex.digamma ((x : ℂ) + Complex.I * (Real.sqrt (β / α) : ℂ) * ((y : ℂ) + n)) -
            Complex.digamma ((x : ℂ) - Complex.I * (Real.sqrt (β / α) : ℂ) * ((y : ℂ) + n))) := by
  rw [← hurwitz_ramanujan_identity_of_pos hα hβ hx.1 hy.1 hN]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [hurwitzZeta_eq_tsum hx (by omega : 1 < 2 * k),
    hurwitzZeta_eq_tsum hy (by omega : 1 < 2 * N + 2 - 2 * k),
    show ((2 * k : ℕ) : ℂ) = 2 * (k : ℂ) by push_cast; rfl,
    show ((2 * N + 2 - 2 * k : ℕ) : ℂ) = 2 * (N : ℂ) + 2 - 2 * (k : ℂ) by
      push_cast [Nat.cast_sub (by omega : 2 * k ≤ 2 * N + 2)]; ring]

/-! ### Herglotz digamma generating functions and `Atul_Herglotz` (`Prop 3.14`) -/

private lemma digamma_one_add_eq_tsum_pnat {w : ℂ} (hw : ∀ m : ℕ, 1 + w ≠ -(m : ℂ)) :
    Summable (fun n : ℕ+ ↦ 1 / (n : ℂ) - 1 / ((n : ℂ) + w)) ∧
      Complex.digamma (1 + w) + (Real.eulerMascheroniConstant : ℂ) =
        ∑' n : ℕ+, (1 / (n : ℂ) - 1 / ((n : ℂ) + w)) := by
  have hs : Summable (fun n : ℕ+ ↦ 1 / (n : ℂ) - 1 / ((n : ℂ) + w)) :=
    Equiv.pnatEquivNat.symm.summable_iff.mp
      ((Complex.summable_gaussSeries (1 + w)).congr fun m ↦ by simp [Nat.cast_add_one]; ring_nf)
  refine ⟨hs, ?_⟩
  calc Complex.digamma (1 + w) + (Real.eulerMascheroniConstant : ℂ)
    _ = (-Real.eulerMascheroniConstant + ∑' m : ℕ,
          (1 / ((m : ℂ) + 1) - 1 / (1 + w + m))) + (Real.eulerMascheroniConstant : ℂ) := by
        rw [Complex.digamma_eq_gaussSeries hw]
    _ = ∑' m : ℕ, (1 / ((m : ℂ) + 1) - 1 / (1 + w + m)) := by ring
    _ = ∑' n : ℕ+, (1 / (n : ℂ) - 1 / ((n : ℂ) + w)) := by
        rw [← Equiv.pnatEquivNat.symm.tsum_eq]
        exact tsum_congr fun m ↦ by simp [Nat.cast_add_one]; ring_nf

/-- Herglotz digamma generating function (lines 1451–1458, repaired `+` sign):
`∑' n : ℕ+, w^2 / (n * (n^2 - w^2)) = -(1/2) * (ψ(1 + w) + ψ(1 - w) + 2γ)`. -/
theorem tsum_sq_div_pnat_mul_sq_sub {w : ℂ} (hw : ∀ n : ℕ+, (n : ℂ) ^ 2 ≠ w ^ 2) :
    Summable (fun n : ℕ+ ↦ w ^ 2 / ((n : ℂ) * ((n : ℂ) ^ 2 - w ^ 2))) ∧
      ∑' n : ℕ+, w ^ 2 / ((n : ℂ) * ((n : ℂ) ^ 2 - w ^ 2)) =
        -(1 / 2 : ℂ) * (Complex.digamma (1 + w) + Complex.digamma (1 - w) +
          2 * (Real.eulerMascheroniConstant : ℂ)) := by
  have hpos : ∀ m : ℕ, 1 + w ≠ -(m : ℂ) := fun m h ↦ by
    let n : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
    exact hw n (by rw [show w = -(n : ℂ) by dsimp [n]; push_cast; linear_combination h, neg_sq])
  have hneg : ∀ m : ℕ, 1 - w ≠ -(m : ℂ) := fun m h ↦ by
    let n : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
    exact hw n (by rw [show w = (n : ℂ) by dsimp [n]; push_cast; linear_combination -h])
  obtain ⟨hs1, hts1⟩ := digamma_one_add_eq_tsum_pnat hpos
  obtain ⟨hs2, hts2⟩ := digamma_one_add_eq_tsum_pnat (w := -w)
    (by simpa [sub_eq_add_neg] using hneg)
  simp only [← sub_eq_add_neg] at hs2 hts2
  have hterm : ∀ n : ℕ+,
      (1 / (n : ℂ) - 1 / ((n : ℂ) + w)) + (1 / (n : ℂ) - 1 / ((n : ℂ) - w)) =
        -2 * (w ^ 2 / ((n : ℂ) * ((n : ℂ) ^ 2 - w ^ 2))) := fun n ↦ by
    have h1 : (n : ℕ) = (n - 1) + 1 := (Nat.succ_pred_eq_of_pos n.pos).symm
    have hnp : (n : ℂ) + w ≠ 0 := fun h ↦ hpos (n - 1) (by
      rw [h1, Nat.cast_add_one] at h; linear_combination h)
    have hnn : (n : ℂ) - w ≠ 0 := fun h ↦ hneg (n - 1) (by
      rw [h1, Nat.cast_add_one] at h; linear_combination h)
    field_simp [Nat.cast_ne_zero.mpr n.ne_zero, hnp, hnn, sub_ne_zero.mpr (hw n)]; ring
  have hsum_w : Summable (fun n : ℕ+ ↦ w ^ 2 / ((n : ℂ) * ((n : ℂ) ^ 2 - w ^ 2))) :=
    (((hs1.add hs2).congr hterm).mul_left (-(1 / 2 : ℂ))).congr fun n ↦ by ring
  refine ⟨hsum_w, ?_⟩
  rw [show Complex.digamma (1 + w) + Complex.digamma (1 - w) +
      2 * (Real.eulerMascheroniConstant : ℂ) =
    (Complex.digamma (1 + w) + (Real.eulerMascheroniConstant : ℂ)) +
      (Complex.digamma (1 - w) + (Real.eulerMascheroniConstant : ℂ)) by ring,
    hts1, hts2, ← hs1.tsum_add hs2, tsum_congr hterm, hsum_w.tsum_mul_left (-2)]
  ring

/-- Herglotz digamma generating function shifted by `digamma (w + 1) = digamma w + w⁻¹`
for `w ≠ 0` and `∀ n : ℕ+, (n : ℂ) ^ 2 ≠ w ^ 2`. -/
theorem tsum_sq_div_pnat_mul_sq_sub_of_ne_zero {w : ℂ} (hw0 : w ≠ 0)
    (hw : ∀ n : ℕ+, (n : ℂ) ^ 2 ≠ w ^ 2) :
    Summable (fun n : ℕ+ ↦ w ^ 2 / ((n : ℂ) * ((n : ℂ) ^ 2 - w ^ 2))) ∧
      ∑' n : ℕ+, w ^ 2 / ((n : ℂ) * ((n : ℂ) ^ 2 - w ^ 2)) =
        -(1 / 2 : ℂ) * (Complex.digamma w + Complex.digamma (-w) +
          2 * (Real.eulerMascheroniConstant : ℂ)) := by
  obtain ⟨hs, heq⟩ := tsum_sq_div_pnat_mul_sq_sub hw
  have hwp : ∀ m : ℕ, w ≠ -(m : ℂ) := fun m h ↦ by
    rcases m with _ | m
    · exact hw0 (by simpa using h)
    · exact hw ⟨m + 1, Nat.succ_pos m⟩ (by
        have h' : (m : ℂ) + 1 = -w := by push_cast at h; linear_combination h
        simp [PNat.mk_coe, h'])
  have hwn : ∀ m : ℕ, -w ≠ -(m : ℂ) := fun m h ↦ by
    rcases m with _ | m
    · exact hw0 (neg_eq_zero.mp (by simpa using h))
    · exact hw ⟨m + 1, Nat.succ_pos m⟩ (by
        have h' : (m : ℂ) + 1 = w := by push_cast at h; linear_combination h
        simp [PNat.mk_coe, h'])
  refine ⟨hs, ?_⟩
  rw [heq, add_comm 1 w, Complex.digamma_apply_add_one w hwp,
    sub_eq_add_neg, add_comm 1 (-w), Complex.digamma_apply_add_one (-w) hwn, inv_neg]
  congr 1; ring

private lemma summable_herglotz_digamma_tail {α : ℂ} (hα : 0 < α.re) {m : ℕ} (hm : 1 ≤ m) :
    Summable (fun n : ℕ+ ↦ 1 / (n : ℂ) ^ (2 * m + 1) *
      (Complex.digamma (Complex.I * n * α / (2 * Real.pi)) +
        Complex.digamma (-Complex.I * n * α / (2 * Real.pi)))) := by
  let u : ℂ := α / (2 * Real.pi)
  have hu : 0 < u.re := by
    dsimp [u]; rw [div_eq_mul_inv, show (2 * (Real.pi : ℂ))⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by
      push_cast; rfl, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_pos hα (inv_pos.mpr (by positivity))
  let C₁ : ℝ := ‖u‖ ^ 2 / u.re * ∑' k : ℕ+, (1 : ℝ) / (k : ℝ) ^ 2
  let C : ℝ := C₁ + 2 * |Real.eulerMascheroniConstant|
  refine Summable.of_norm_bounded
    ((summable_pnat_inv_pow_real (p := 2 * m) (by omega)).mul_left C) fun n ↦ ?_
  let w : ℂ := Complex.I * n * α / (2 * Real.pi)
  have hw_eq : w = Complex.I * (n : ℂ) * u := by dsimp [w, u]; ring
  have hw0 : w ≠ 0 := by
    rw [hw_eq]; exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero
      (Nat.cast_ne_zero.mpr n.ne_zero)) (fun h ↦ by simp [h] at hu)
  have hw_ne : ∀ k : ℕ+, (k : ℂ) ^ 2 ≠ w ^ 2 := fun k hk ↦ by
    have hge := norm_sq_add_sq_mul_ge (k := k) (n := n) (u := u)
    rw [show (k : ℂ) ^ 2 + (n : ℂ) ^ 2 * u ^ 2 = 0 by
      rw [hk, hw_eq, mul_pow, mul_pow, Complex.I_sq]; ring, norm_zero] at hge
    linarith [show (0 : ℝ) < 2 * u.re * (k : ℝ) * (n : ℝ) by positivity]
  obtain ⟨hs_k, heq_k⟩ := tsum_sq_div_pnat_mul_sq_sub_of_ne_zero hw0 hw_ne
  have hnorm_sum :
      ‖∑' k : ℕ+, w ^ 2 / ((k : ℂ) * ((k : ℂ) ^ 2 - w ^ 2))‖ ≤ (C₁ / 2) * (n : ℝ) := by
    have hp2 : Summable (fun k : ℕ+ ↦ (‖u‖ ^ 2 / (2 * u.re) * (n : ℝ)) *
        ((1 : ℝ) / (k : ℝ) ^ 2)) :=
      (summable_pnat_inv_pow_real (p := 2) (by decide)).mul_left _
    refine (norm_tsum_le_tsum_norm hs_k.norm).trans
      ((hs_k.norm.tsum_le_tsum (fun k ↦ ?_) hp2).trans_eq
        (by rw [tsum_mul_left]; dsimp [C₁]; ring))
    have hge := norm_sq_add_sq_mul_ge (k := k) (n := n) (u := u)
    rw [norm_div, norm_mul, Complex.norm_natCast,
      show (k : ℂ) ^ 2 - w ^ 2 = (k : ℂ) ^ 2 + (n : ℂ) ^ 2 * u ^ 2 by
        rw [hw_eq, mul_pow, mul_pow, Complex.I_sq]; ring,
      show ‖w ^ 2‖ = (n : ℝ) ^ 2 * ‖u‖ ^ 2 by
        rw [hw_eq, norm_pow, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast,
          mul_pow]]
    calc (n : ℝ) ^ 2 * ‖u‖ ^ 2 / ((k : ℝ) * ‖(k : ℂ) ^ 2 + (n : ℂ) ^ 2 * u ^ 2‖)
      _ ≤ (n : ℝ) ^ 2 * ‖u‖ ^ 2 / ((k : ℝ) * (2 * u.re * (k : ℝ) * (n : ℝ))) := by gcongr
      _ = (‖u‖ ^ 2 / (2 * u.re) * (n : ℝ)) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
          field_simp [hu.ne', (by positivity : (0 : ℝ) < k).ne',
            (by positivity : (0 : ℝ) < n).ne']
  have hnorm_dig : ‖Complex.digamma w + Complex.digamma (-w)‖ ≤ C * (n : ℝ) := by
    have h2g : Complex.digamma w + Complex.digamma (-w) =
        -2 * ∑' k : ℕ+, w ^ 2 / ((k : ℂ) * ((k : ℂ) ^ 2 - w ^ 2)) -
          2 * (Real.eulerMascheroniConstant : ℂ) := by rw [heq_k]; ring
    have hle1 : ‖Complex.digamma w + Complex.digamma (-w)‖ ≤
        2 * ‖∑' k : ℕ+, w ^ 2 / ((k : ℂ) * ((k : ℂ) ^ 2 - w ^ 2))‖ +
          2 * |Real.eulerMascheroniConstant| := by
      rw [h2g]; refine (norm_sub_le _ _).trans_eq ?_
      simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    have hgam : 2 * |Real.eulerMascheroniConstant| ≤ 2 * |Real.eulerMascheroniConstant| * n :=
      le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr n.pos)
    dsimp [C]; linarith
  rw [show Complex.I * n * α / (2 * Real.pi) = w from rfl,
    show -Complex.I * n * α / (2 * Real.pi) = -w by dsimp [w]; ring, norm_mul, norm_div, norm_one,
    norm_pow, Complex.norm_natCast]
  calc (1 / (n : ℝ) ^ (2 * m + 1)) * ‖Complex.digamma w + Complex.digamma (-w)‖
    _ ≤ (1 / (n : ℝ) ^ (2 * m + 1)) * (C * (n : ℝ)) := by gcongr
    _ = C * ((1 : ℝ) / (n : ℝ) ^ (2 * m)) := by
        rw [pow_succ' (n : ℝ) (2 * m)]; field_simp [(by positivity : (0 : ℝ) < n).ne']

private lemma herglotz_summable_pnat_norm {γ : ℂ} (hγ : γ ≠ 0) (s : ℂ) (hs : ‖s‖ = 1)
    {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun n : ℕ+ ↦ ‖(1 / (n : ℂ)) / (s * (n : ℂ) ^ 2 / γ) ^ k‖) := by
  refine ((summable_pnat_inv_pow_real (p := 2 * k + 1) (by omega)).mul_left
    (‖γ‖ ^ k)).congr fun n ↦ ?_
  rw [div_div, norm_div, norm_one, norm_mul, Complex.norm_natCast, norm_pow, norm_div, norm_mul,
    hs, one_mul, norm_pow, Complex.norm_natCast, div_pow, ← pow_mul]
  field_simp [Nat.cast_ne_zero.mpr n.ne_zero, norm_ne_zero_iff.mpr hγ]
  rw [pow_succ' (n : ℝ) (2 * k)]

private lemma herglotz_summable_pair {γ : ℂ} (hγ : γ ≠ 0) (s : ℂ) (hs : ‖s‖ = 1)
    {c : ℝ} (hc : 0 < c) (N : ℕ) (x₁ x₂ : ℕ+ → ℂ)
    (hx₁ : ∀ p : ℕ+, x₁ p = s * (p : ℂ) ^ 2 / γ)
    (hlb : ∀ p q : ℕ+, c * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) ≤ ‖x₁ p - x₂ q‖) :
    Summable (fun pq : ℕ+ × ℕ+ ↦
      (1 / (pq.1 : ℂ)) * (1 / (pq.2 : ℂ)) / (x₁ pq.1 ^ N * (x₁ pq.1 - x₂ pq.2))) := by
  have hp2_prod : Summable (fun pq : ℕ+ × ℕ+ ↦
      ((1 : ℝ) / (pq.1 : ℝ) ^ 2) * ((1 : ℝ) / (pq.2 : ℝ) ^ 2)) :=
    (summable_pnat_inv_pow_real (p := 2) (by decide)).mul_of_nonneg
      (summable_pnat_inv_pow_real (p := 2) (by decide)) (fun _ ↦ by positivity)
      (fun _ ↦ by positivity)
  refine Summable.of_norm_bounded (hp2_prod.mul_left (‖γ‖ ^ N / (2 * c))) fun ⟨p, q⟩ ↦ ?_
  have hp_pos : (0 : ℝ) < p := by positivity
  have hq_pos : (0 : ℝ) < q := by positivity
  have h2pq : 2 * c * (p : ℝ) * (q : ℝ) ≤ ‖x₁ p - x₂ q‖ :=
    calc 2 * c * (p : ℝ) * (q : ℝ) = c * (2 * (p : ℝ) * (q : ℝ)) := by ring
      _ ≤ c * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) := by gcongr; nlinarith [sq_nonneg ((p : ℝ) - q)]
      _ ≤ ‖x₁ p - x₂ q‖ := hlb p q
  rw [hx₁ p]
  simp only [norm_div, norm_mul, norm_one, norm_pow, Complex.norm_natCast, hs, one_mul, div_pow,
    ← pow_mul]
  have hp2N : (1 : ℝ) ≤ (p : ℝ) ^ (2 * N) := one_le_pow₀ (Nat.one_le_cast.mpr p.pos)
  calc 1 / (p : ℝ) * (1 / (q : ℝ)) /
        ((p : ℝ) ^ (2 * N) / ‖γ‖ ^ N * ‖s * (p : ℂ) ^ 2 / γ - x₂ q‖)
    _ = ‖γ‖ ^ N / ((p : ℝ) * (q : ℝ) * (p : ℝ) ^ (2 * N) * ‖x₁ p - x₂ q‖) := by
        rw [← hx₁ p]; field_simp [hp_pos.ne', hq_pos.ne', norm_ne_zero_iff.mpr hγ]
    _ ≤ ‖γ‖ ^ N / ((p : ℝ) * (q : ℝ) * 1 * (2 * c * (p : ℝ) * (q : ℝ))) := by gcongr
    _ = ‖γ‖ ^ N / (2 * c) * ((1 / (p : ℝ) ^ 2) * (1 / (q : ℝ) ^ 2)) := by
        field_simp [hc.ne', hp_pos.ne', hq_pos.ne']

private lemma herglotz_zetaGenFun_eval {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
    (hαβ : α * β = 4 * (Real.pi : ℂ) ^ 2) (s₁ s₂ : ℂ) (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ = -s₁)
    (n : ℕ+) :
    zetaGenFun (fun k : ℕ+ ↦ s₁ * (k : ℂ) ^ 2 / α) (fun k ↦ 1 / (k : ℂ))
        (s₂ * (n : ℂ) ^ 2 / β) =
      -(1 / 2 : ℂ) * (Complex.digamma (Complex.I * n * α / (2 * Real.pi)) +
        Complex.digamma (-Complex.I * n * α / (2 * Real.pi)) +
        2 * (Real.eulerMascheroniConstant : ℂ)) := by
  have hα0 : α ≠ 0 := fun h ↦ by simp [h] at hα
  have hβ0 : β ≠ 0 := fun h ↦ by simp [h] at hβ
  have hs10 : s₁ ≠ 0 := fun h ↦ by simp [h] at hs₁
  let w : ℂ := Complex.I * n * α / (2 * Real.pi)
  have hw0 : w ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero
    (Nat.cast_ne_zero.mpr n.ne_zero)) hα0) (by simp [Real.pi_ne_zero])
  have hw_sq : w ^ 2 = -((n : ℂ) ^ 2 * α / β) := by
    have h4pi : (2 : ℂ) ^ 2 * (Real.pi : ℂ) ^ 2 = α * β := by rw [hαβ]; norm_num
    dsimp [w]; rw [div_pow, mul_pow, mul_pow, Complex.I_sq, mul_pow, h4pi]
    field_simp [hβ0, hα0]
  have hw_ne : ∀ k : ℕ+, (k : ℂ) ^ 2 ≠ w ^ 2 := fun k hk ↦ by
    have hre := congrArg Complex.re (show (k : ℂ) ^ 2 / α + (n : ℂ) ^ 2 / β = 0 by
      rw [hk, hw_sq]; field_simp [hα0, hβ0]; ring)
    have hkre : ((k : ℂ) ^ 2 / α).re = (k : ℝ) ^ 2 * α⁻¹.re := by
      rw [div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    have hnre : ((n : ℂ) ^ 2 / β).re = (n : ℝ) ^ 2 * β⁻¹.re := by
      rw [div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    rw [Complex.add_re, hkre, hnre, Complex.zero_re] at hre
    linarith [add_pos (mul_pos (by positivity : (0 : ℝ) < (k : ℝ) ^ 2) (re_inv_pos hα))
      (mul_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2) (re_inv_pos hβ))]
  have hz_eq := (tsum_sq_div_pnat_mul_sq_sub_of_ne_zero hw0 hw_ne).2
  rw [show Complex.I * n * α / (2 * Real.pi) = w from rfl,
    show -Complex.I * n * α / (2 * Real.pi) = -w by dsimp [w]; ring, ← hz_eq, zetaGenFun_apply]
  refine tsum_congr fun k ↦ ?_
  have hkd : (k : ℂ) ^ 2 - w ^ 2 ≠ 0 := sub_ne_zero.mpr (hw_ne k)
  have hsub : s₁ * (k : ℂ) ^ 2 / α - s₂ * (n : ℂ) ^ 2 / β =
      s₁ / α * ((k : ℂ) ^ 2 - w ^ 2) := by
    rw [hs₂, hw_sq]; field_simp [hα0, hβ0]
  rw [hsub, hs₂, hw_sq]
  field_simp [hα0, hβ0, hkd, Nat.cast_ne_zero.mpr k.ne_zero, hs10]

private lemma herglotz_outer_eval {γ₁ γ₂ : ℂ} (hγ₁ : γ₁ ≠ 0) (hγ₂ : 0 < γ₂.re) (s : ℂ)
    (hs : s ^ 2 = 1) {m : ℕ} (hm : 1 ≤ m) (zSeq : ℕ+ → ℂ)
    (hzSeq : ∀ n : ℕ+, zSeq n = s * (n : ℂ) ^ 2 / γ₁) (g : ℕ+ → ℂ)
    (hg : ∀ n : ℕ+, g n = -(1 / 2 : ℂ) *
      (Complex.digamma (Complex.I * n * γ₂ / (2 * Real.pi)) +
        Complex.digamma (-Complex.I * n * γ₂ / (2 * Real.pi)) +
        2 * (Real.eulerMascheroniConstant : ℂ))) :
    dirichletSeries zSeq (fun n ↦ (1 / (n : ℂ)) * g n) m =
      -(1 / 2 : ℂ) * (s * γ₁) ^ (m : ℤ) *
        (2 * (Real.eulerMascheroniConstant : ℂ) * riemannZeta (2 * m + 1) +
          ∑' n : ℕ+, 1 / (n : ℂ) ^ (2 * m + 1) *
            (Complex.digamma (Complex.I * n * γ₂ / (2 * Real.pi)) +
              Complex.digamma (-Complex.I * n * γ₂ / (2 * Real.pi)))) := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hs2m : (s ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hs, one_pow]
  have hs_inv2 : ∀ n : ℕ+, (1 / (n : ℂ)) * g n / zSeq n ^ m =
      (-(1 / 2 : ℂ) * (s * γ₁) ^ (m : ℤ)) *
        ((2 * (Real.eulerMascheroniConstant : ℂ)) * ((1 : ℂ) / (n : ℂ) ^ (2 * m + 1)) +
          1 / (n : ℂ) ^ (2 * m + 1) *
            (Complex.digamma (Complex.I * n * γ₂ / (2 * Real.pi)) +
              Complex.digamma (-Complex.I * n * γ₂ / (2 * Real.pi)))) := fun n ↦ by
    rw [hg n, hzSeq n, zpow_natCast, div_pow, mul_pow, mul_pow, ← pow_mul]
    field_simp [hγ₁, Nat.cast_ne_zero.mpr n.ne_zero, pow_ne_zero m hs0]
    rw [pow_succ' (n : ℂ) (2 * m), hs2m]; ring
  have hs_inv2m1 : Summable (fun n : ℕ+ ↦ (1 : ℂ) / (n : ℂ) ^ (2 * m + 1)) :=
    (Complex.ofRealCLM.summable (summable_pnat_inv_pow_real (p := 2 * m + 1) (by omega))).congr
      fun n ↦ by simp [one_div]
  have hsum_A := hs_inv2m1.mul_left (2 * (Real.eulerMascheroniConstant : ℂ))
  have hsum_B := summable_herglotz_digamma_tail hγ₂ hm
  rw [dirichletSeries_apply]; simp_rw [hs_inv2]
  rw [(hsum_A.add hsum_B).tsum_mul_left, hsum_A.tsum_add hsum_B, tsum_mul_left,
    pnat_zeta_eq (by omega : 1 < 2 * m + 1)]
  push_cast; rfl

private lemma herglotz_dirichlet_eval {γ : ℂ} (hγ0 : γ ≠ 0) (s : ℂ) (hs : s ^ 2 = 1)
    {k : ℕ} (hk : 1 ≤ k) :
    dirichletSeries (fun n : ℕ+ ↦ s * (n : ℂ) ^ 2 / γ) (fun n ↦ 1 / (n : ℂ)) k =
      (s * γ) ^ (k : ℤ) * riemannZeta (2 * k + 1) := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hs2k : (s ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hs, one_pow]
  have ht : ∀ n : ℕ+, (1 / (n : ℂ)) / (s * (n : ℂ) ^ 2 / γ) ^ k =
      (s * γ) ^ (k : ℤ) * ((1 : ℂ) / (n : ℂ) ^ (2 * k + 1)) := fun n ↦ by
    rw [zpow_natCast, div_pow, mul_pow, mul_pow, ← pow_mul]
    field_simp [hγ0, Nat.cast_ne_zero.mpr n.ne_zero, pow_ne_zero k hs0]
    rw [pow_succ' (n : ℂ) (2 * k), hs2k, mul_one]
  rw [dirichletSeries_apply]; simp_rw [ht]
  rw [tsum_mul_left, pnat_zeta_eq (by omega : 1 < 2 * k + 1)]; push_cast; rfl

/-- Repaired higher Herglotz function transformation of Dixit, Gupta, and Kumar
(`Prop 3.14` / `Atul_Herglotz`, `arXiv:2107.06457` L958–961 & L1446–1473, repairing the
index typo `ζ(2m - 2k - 1)` to `ζ(2m - 2k + 1)`), valid for all `1 ≤ m`. -/
theorem dixit_gupta_kumar_herglotz {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
    (hαβ : α * β = 4 * (Real.pi : ℂ) ^ 2) {m : ℕ} (hm : 1 ≤ m) :
    (-β) ^ (-(m : ℤ)) * (2 * (Real.eulerMascheroniConstant : ℂ) * riemannZeta (2 * m + 1) +
      ∑' n : ℕ+, 1 / (n : ℂ) ^ (2 * m + 1) *
        (Complex.digamma (Complex.I * n * β / (2 * Real.pi)) +
          Complex.digamma (-Complex.I * n * β / (2 * Real.pi)))) +
    α ^ (-(m : ℤ)) * (2 * (Real.eulerMascheroniConstant : ℂ) * riemannZeta (2 * m + 1) +
      ∑' n : ℕ+, 1 / (n : ℂ) ^ (2 * m + 1) *
        (Complex.digamma (Complex.I * n * α / (2 * Real.pi)) +
          Complex.digamma (-Complex.I * n * α / (2 * Real.pi)))) =
    -2 * ∑ k ∈ Finset.Icc 1 (m - 1), (-1 : ℂ) ^ k * riemannZeta (2 * k + 1) *
      riemannZeta (2 * m - 2 * k + 1) * α ^ ((k : ℤ) - m) * β ^ (-(k : ℤ)) := by
  have hα0 : α ≠ 0 := fun h ↦ by simp [h] at hα
  have hβ0 : β ≠ 0 := fun h ↦ by simp [h] at hβ
  have hnegβ0 : -β ≠ 0 := neg_ne_zero.mpr hβ0
  let xSeq : ℕ+ → ℂ := fun n ↦ (-1 : ℂ) * (n : ℂ) ^ 2 / β
  let ySeq : ℕ+ → ℂ := fun n ↦ (1 : ℂ) * (n : ℂ) ^ 2 / α
  let aSeq : ℕ+ → ℂ := fun n ↦ 1 / (n : ℂ)
  let c : ℝ := min β⁻¹.re α⁻¹.re
  have hc : 0 < c := lt_min (re_inv_pos hβ) (re_inv_pos hα)
  have hxy_lb : ∀ p q : ℕ+, c * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) ≤ ‖xSeq p - ySeq q‖ := fun p q ↦ by
    have hc2 : ∀ k : ℕ+, ((k : ℂ) ^ 2).re = (k : ℝ) ^ 2 ∧ ((k : ℂ) ^ 2).im = 0 := fun k ↦ by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow]; exact ⟨rfl, rfl⟩
    have hre : (p : ℝ) ^ 2 * β⁻¹.re + (q : ℝ) ^ 2 * α⁻¹.re = (ySeq q - xSeq p).re := by
      simp [xSeq, ySeq, div_eq_mul_inv, (hc2 p).1, (hc2 p).2, (hc2 q).1, (hc2 q).2]; ring
    have h1 : c * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) ≤ (ySeq q - xSeq p).re := by
      rw [← hre]; have hcb : c ≤ β⁻¹.re := min_le_left _ _
      have hca : c ≤ α⁻¹.re := min_le_right _ _
      nlinarith [sq_nonneg (p : ℝ), sq_nonneg (q : ℝ)]
    exact h1.trans ((Complex.re_le_norm _).trans_eq (norm_sub_rev _ _))
  have hx0 : ∀ p : ℕ+, xSeq p ≠ 0 := fun p ↦ div_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 (Nat.cast_ne_zero.mpr p.ne_zero))) hβ0
  have hy0 : ∀ q : ℕ+, ySeq q ≠ 0 := fun q ↦ div_ne_zero
    (mul_ne_zero one_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr q.ne_zero))) hα0
  have hxy : ∀ p q : ℕ+, xSeq p ≠ ySeq q := fun p q h ↦ by
    have hlb := hxy_lb p q; rw [h, sub_self, norm_zero] at hlb
    linarith [show 0 < c * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) by positivity]
  have hx_norm : ∀ k ∈ Finset.Icc 1 (m - 1), Summable (fun p : ℕ+ ↦ ‖aSeq p / xSeq p ^ k‖) :=
    fun k hk ↦ herglotz_summable_pnat_norm hβ0 (-1) (by norm_num) (Finset.mem_Icc.mp hk).1
  have hy_norm : ∀ k ∈ Finset.Icc 1 (m - 1), Summable (fun q : ℕ+ ↦ ‖aSeq q / ySeq q ^ k‖) :=
    fun k hk ↦ herglotz_summable_pnat_norm hα0 1 norm_one (Finset.mem_Icc.mp hk).1
  have hprod_k : ∀ k ∈ Finset.Icc 1 (m - 1), Summable (fun pq : ℕ+ × ℕ+ ↦
      (aSeq pq.1 / xSeq pq.1 ^ k) * (aSeq pq.2 / ySeq pq.2 ^ (m - 1 + 1 - k))) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    have hk' : m - 1 + 1 - k ∈ Finset.Icc 1 (m - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact Summable.of_norm_bounded ((hx_norm k (Finset.mem_Icc.mpr hk)).mul_of_nonneg
      (hy_norm (m - 1 + 1 - k) hk') (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
      fun ⟨p, q⟩ ↦ by rw [norm_mul]
  have hpair_y_swap := herglotz_summable_pair hα0 1 norm_one hc (m - 1) ySeq xSeq (fun _ ↦ rfl)
    (fun q p ↦ by rw [norm_sub_rev, add_comm ((q : ℝ) ^ 2)]; exact hxy_lb p q)
  have hpair_y : Summable (fun pq : ℕ+ × ℕ+ ↦
      aSeq pq.1 * aSeq pq.2 / (ySeq pq.2 ^ (m - 1) * (xSeq pq.1 - ySeq pq.2))) := by
    refine ((hpair_y_swap.comp_injective (Equiv.prodComm ℕ+ ℕ+).injective).neg).congr
      fun ⟨p, q⟩ ↦ ?_
    dsimp [aSeq]; rw [show ySeq q - xSeq p = -(xSeq p - ySeq q) by ring, mul_neg, div_neg,
      neg_neg, mul_comm]
  have hpair_x : Summable (fun pq : ℕ+ × ℕ+ ↦
      aSeq pq.1 * aSeq pq.2 / (xSeq pq.1 ^ (m - 1) * (xSeq pq.1 - ySeq pq.2))) :=
    herglotz_summable_pair hβ0 (-1) (by norm_num) hc (m - 1) xSeq ySeq (fun _ ↦ rfl) hxy_lb
  have hconv := dirichletConv_tsum_two xSeq aSeq ySeq aSeq (m - 1) hx0 hy0 hxy
    (fun k hk ↦ (hx_norm k hk).of_norm) (fun k hk ↦ (hy_norm k hk).of_norm)
    hprod_k hpair_y hpair_x
  let Sα : ℂ := 2 * (Real.eulerMascheroniConstant : ℂ) * riemannZeta (2 * m + 1) +
    ∑' n : ℕ+, 1 / (n : ℂ) ^ (2 * m + 1) *
      (Complex.digamma (Complex.I * n * α / (2 * Real.pi)) +
        Complex.digamma (-Complex.I * n * α / (2 * Real.pi)))
  let Sβ : ℂ := 2 * (Real.eulerMascheroniConstant : ℂ) * riemannZeta (2 * m + 1) +
    ∑' n : ℕ+, 1 / (n : ℂ) ^ (2 * m + 1) *
      (Complex.digamma (Complex.I * n * β / (2 * Real.pi)) +
        Complex.digamma (-Complex.I * n * β / (2 * Real.pi)))
  have hrhs1 : dirichletSeries xSeq (fun p ↦ aSeq p * zetaGenFun ySeq aSeq (xSeq p)) (m - 1 + 1) =
      -(1 / 2 : ℂ) * (-β) ^ (m : ℤ) * Sα := by
    rw [Nat.sub_add_cancel hm, ← show (-1 : ℂ) * β = -β by ring]
    exact herglotz_outer_eval hβ0 hα (-1) (by norm_num) hm xSeq (fun _ ↦ rfl)
      (fun p ↦ zetaGenFun ySeq aSeq (xSeq p))
      (fun n ↦ herglotz_zetaGenFun_eval hα hβ hαβ 1 (-1) (one_pow 2) rfl n)
  have hrhs2 : dirichletSeries ySeq (fun q ↦ aSeq q * zetaGenFun xSeq aSeq (ySeq q)) (m - 1 + 1) =
      -(1 / 2 : ℂ) * α ^ (m : ℤ) * Sβ := by
    rw [Nat.sub_add_cancel hm, ← one_mul α]
    exact herglotz_outer_eval hα0 hβ 1 (one_pow 2) hm ySeq (fun _ ↦ rfl)
      (fun q ↦ zetaGenFun xSeq aSeq (ySeq q))
      (fun n ↦ herglotz_zetaGenFun_eval hβ hα (by rw [mul_comm, hαβ]) (-1) 1 (by norm_num)
        (by norm_num) n)
  have hlhs_conv :
      dirichletConv (dirichletSeries xSeq aSeq) (dirichletSeries ySeq aSeq) (m - 1) =
      ∑ k ∈ Finset.Icc 1 (m - 1), (-β) ^ (k : ℤ) * riemannZeta (2 * k + 1) *
        α ^ ((m - k : ℕ) : ℤ) * riemannZeta (2 * m - 2 * k + 1) := by
    rw [dirichletConv_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [show m - 1 + 1 - k = m - k by omega]
    have hdx := herglotz_dirichlet_eval hβ0 (-1) (by norm_num) hk.1
    have hdy := herglotz_dirichlet_eval hα0 1 (one_pow 2) (by omega : 1 ≤ m - k)
    rw [neg_one_mul] at hdx; rw [one_mul] at hdy
    change dirichletSeries (fun n : ℕ+ ↦ (-1 : ℂ) * (n : ℂ) ^ 2 / β) aSeq k *
      dirichletSeries (fun n : ℕ+ ↦ (1 : ℂ) * (n : ℂ) ^ 2 / α) aSeq (m - k) = _
    rw [hdx, hdy, show 2 * ((m - k : ℕ) : ℂ) + 1 = 2 * (m : ℂ) - 2 * (k : ℂ) + 1 by
      push_cast [Nat.cast_sub (by omega : k ≤ m)]; ring]
    ring
  rw [hlhs_conv, hrhs1, hrhs2] at hconv
  have hmul := congrArg ((-2 : ℂ) * α ^ (-(m : ℤ)) * (-β) ^ (-(m : ℤ)) * ·) hconv
  have hL_simpl :
      (-2 : ℂ) * α ^ (-(m : ℤ)) * (-β) ^ (-(m : ℤ)) *
        ∑ k ∈ Finset.Icc 1 (m - 1), (-β) ^ (k : ℤ) * riemannZeta (2 * k + 1) *
          α ^ ((m - k : ℕ) : ℤ) * riemannZeta (2 * m - 2 * k + 1) =
      -2 * ∑ k ∈ Finset.Icc 1 (m - 1), (-1 : ℂ) ^ k * riemannZeta (2 * k + 1) *
        riemannZeta (2 * m - 2 * k + 1) * α ^ ((k : ℤ) - m) * β ^ (-(k : ℤ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ m - k) (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; exact ⟨m - j, Finset.mem_Icc.mpr ⟨by omega,
        by omega⟩, by omega⟩) (fun k hk ↦ ?_)
    rw [Finset.mem_Icc] at hk
    have hkm_eq : ((m - k : ℕ) : ℤ) = (m : ℤ) - k := Int.ofNat_sub (by omega)
    have hmk_c : ((m - k : ℕ) : ℂ) = (m : ℂ) - k := by
      rw [← Int.cast_natCast, hkm_eq]; push_cast; rfl
    have ha : α ^ (-(m : ℤ)) * α ^ ((m - k : ℕ) : ℤ) = α ^ (-(k : ℤ)) := by
      rw [← zpow_add₀ hα0, hkm_eq, show -(m : ℤ) + ((m : ℤ) - k) = -(k : ℤ) by ring]
    have hb : (-β) ^ (-(m : ℤ)) * (-β) ^ (k : ℤ) =
        (-1 : ℂ) ^ (m - k) * β ^ (-((m - k : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hnegβ0, show -(m : ℤ) + (k : ℤ) = -((m - k : ℕ) : ℤ) by omega,
        show -β = (-1 : ℂ) * β by ring, mul_zpow, zpow_neg, zpow_natCast,
        show ((-1 : ℂ) ^ (m - k))⁻¹ = (-1 : ℂ) ^ (m - k) by rw [← inv_pow, inv_neg, inv_one]]
    rw [show ((m - k : ℕ) : ℤ) - (m : ℤ) = -(k : ℤ) by rw [hkm_eq]; ring,
      show (2 : ℂ) * (m : ℂ) - 2 * (k : ℂ) + 1 = 2 * ((m - k : ℕ) : ℂ) + 1 by rw [hmk_c]; ring,
      show (2 : ℂ) * (m : ℂ) - 2 * ((m - k : ℕ) : ℂ) + 1 = 2 * (k : ℂ) + 1 by rw [hmk_c]; ring]
    linear_combination (-2 : ℂ) * riemannZeta (2 * (k : ℂ) + 1) *
      riemannZeta (2 * ((m - k : ℕ) : ℂ) + 1) * ((-β) ^ (k : ℤ) * (-β) ^ (-(m : ℤ)) * ha +
        α ^ (-(k : ℤ)) * hb)
  have hR_simpl :
      (-2 : ℂ) * α ^ (-(m : ℤ)) * (-β) ^ (-(m : ℤ)) *
        (-(1 / 2 : ℂ) * (-β) ^ (m : ℤ) * Sα + -(1 / 2 : ℂ) * α ^ (m : ℤ) * Sβ) =
      (-β) ^ (-(m : ℤ)) * Sβ + α ^ (-(m : ℤ)) * Sα := by
    have ha_inv : α ^ (-(m : ℤ)) * α ^ (m : ℤ) = 1 := by
      rw [← zpow_add₀ hα0, neg_add_cancel, zpow_zero]
    have hb_inv : (-β) ^ (-(m : ℤ)) * (-β) ^ (m : ℤ) = 1 := by
      rw [← zpow_add₀ hnegβ0, neg_add_cancel, zpow_zero]
    rw [mul_add]
    linear_combination α ^ (-(m : ℤ)) * Sα * hb_inv + (-β) ^ (-(m : ℤ)) * Sβ * ha_inv
  rw [hL_simpl, hR_simpl] at hmul
  exact hmul.symm

/-- Modular relation (`Cor` after `Prop 3.14`, `arXiv:2107.06457` L964–967), the `m = 1`
specialization of `dixit_gupta_kumar_herglotz`. -/
theorem herglotz_m_one_cor {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
    (hαβ : α * β = 4 * (Real.pi : ℂ) ^ 2) :
    α⁻¹ * (2 * (Real.eulerMascheroniConstant : ℂ) * riemannZeta 3 +
      ∑' n : ℕ+, 1 / (n : ℂ) ^ 3 *
        (Complex.digamma (Complex.I * n * α / (2 * Real.pi)) +
          Complex.digamma (-Complex.I * n * α / (2 * Real.pi)))) =
    β⁻¹ * (2 * (Real.eulerMascheroniConstant : ℂ) * riemannZeta 3 +
      ∑' n : ℕ+, 1 / (n : ℂ) ^ 3 *
        (Complex.digamma (Complex.I * n * β / (2 * Real.pi)) +
          Complex.digamma (-Complex.I * n * β / (2 * Real.pi)))) := by
  have h := dixit_gupta_kumar_herglotz hα hβ hαβ (m := 1) le_rfl
  simp only [Nat.cast_one, zpow_neg_one, inv_neg, show (2 : ℂ) * 1 + 1 = 3 by norm_num,
    show (2 : ℕ) * 1 + 1 = 3 by decide, Nat.sub_self, show Finset.Icc 1 0 = ∅ by decide,
    Finset.sum_empty, mul_zero] at h
  rw [neg_mul] at h
  exact (neg_add_eq_zero.mp h).symm

end Papers.arxiv_2107_06457
