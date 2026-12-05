module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Ji, "Several special cases of a square
   problem", arXiv:2105.05250 (v1), https://arxiv.org/abs/2105.05250. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2105_05250.Theorem3Reduction

import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 3 (Fermat Descent, Sharp Repair, Counterexamples) and Remarks 1–2

Formalization of the Fermat infinite descent for Theorem 3, its sharp repaired formulation,
compiling counterexamples to the two false intermediate proof steps in `arXiv:2105.05250v1`,
and Remarks 1–2 from Yang Ji's paper *Several special cases of a square problem*
(`arXiv:2105.05250v1`), under standard Lean axioms:

1. **Fermat's Infinite Descent & Sharp Repaired Theorem 3**: Under the sharp congruence
   $n \equiv 3 \pmod 4$ (or more generally when $n$ divides no primitive sum of two squares),
   $(a^2 + b^2)^2 + (n a b)^2 = e^2$ has no nontrivial coprime solution with $2 \mid a$ and $b$ odd,
   and hence no point $P \in \mathbb{R}^2$ with side-to-distance ratio $n$ has four rational
   vertex distances.
2. **Compiling Counterexamples for Theorem 3's Proof Gaps**: Explicit counterexamples at
   $(n, n^2 + 4) = (5, 29)$ demonstrating why the unguarded descent equation fails at $n = 5$
   ($5 \equiv 1 \pmod 4$) and why the coprime divisor $k \mid n^2 + 4$ need not equal $n^2 + 4$.
3. **Remarks 1–2**: Whole-plane applicability of the obstruction theorems (Remark 1) and the
   explicit infinite family $P_m = \left(\frac{2m+1}{2m(m+1)}, 0\right) \in [0, 1]^2$ ($m \ge 1$)
   having three rational distances to the vertices of the unit square (Remark 2).

## Main declarations

* `Papers.arxiv_2105_05250.not_dvd_sq_add_sq_of_prime_mod_four_eq_three`.
* `Papers.arxiv_2105_05250.no_solution_theorem3_eq_of_mod_four_eq_three`.
* `Papers.arxiv_2105_05250.no_four_rational_distances_of_prime_ratio_mod_four_eq_three`,
  `Papers.arxiv_2105_05250.no_four_rational_distances_of_prime_ratio_not_dvd`.
* `Papers.arxiv_2105_05250.errata_theorem3_descent_eq_counterexample_5`,
  `Papers.arxiv_2105_05250.errata_theorem3_descent_eq_coprime_not_dvd_5`,
  `Papers.arxiv_2105_05250.errata_theorem3_unit_square_two_rational_distances_5`,
  `Papers.arxiv_2105_05250.errata_theorem3_divisor_k_eq_one_counterexample`.
* `Papers.arxiv_2105_05250.remark2UnitSquarePoint`,
  `Papers.arxiv_2105_05250.remark2UnitSquarePoint_mem_unitSquareSet`,
  `Papers.arxiv_2105_05250.remark2UnitSquarePoint_three_rational_distances`,
  `Papers.arxiv_2105_05250.remark2_infinite_points_with_three_rational_distances`.

## Source correspondence
* `Several_special_cases_of_a_square_problem_revised_version.tex`: Theorem 3 descent proof
  (lines 228–261), Remark 1 (line 263), and Remark 2 (line 265).

## Formalization Notes
* See `README.md#formalization-notes` for details on the two intermediate proof gaps in
  Theorem 3 and their sharp repair under $n \equiv 3 \pmod 4$.
-/

@[expose] public section

namespace Papers.arxiv_2105_05250

/-! ### Elementary Arithmetic and Coprime Factorization Helpers -/

private lemma int_dvd_of_sq_dvd_sq' {g r s : ℤ} (h : g ^ 2 * s = r ^ 2) : g ∣ r :=
  (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨s, h.symm⟩

private lemma int_abs_emod_two_eq_one {x : ℤ} (hx : x % 2 = 1) : |x| % 2 = 1 := by
  by_cases hnn : 0 ≤ x
  · rwa [abs_of_nonneg hnn]
  · rw [abs_of_neg (not_le.mp hnn)]
    omega

private lemma int_dvd_abs {d x : ℤ} (h : d ∣ x) : d ∣ |x| := by
  by_cases hx : 0 ≤ x
  · rwa [abs_of_nonneg hx]
  · rw [abs_of_neg (not_le.mp hx)]
    exact dvd_neg.mpr h

private lemma int_eq_of_dvd_of_dvd_of_pos {u q : ℤ} (hu : 0 < u) (hq : 0 < q)
    (h1 : u ∣ q) (h2 : q ∣ u) : u = q := by
  rcases h1 with ⟨k1, hq_eq⟩
  rcases h2 with ⟨k2, hu_eq⟩
  have hk1_pos : 0 < k1 := pos_of_mul_pos_right (hq_eq ▸ hq) (le_of_lt hu)
  have hk2_pos : 0 < k2 := pos_of_mul_pos_right (hu_eq ▸ hu) (le_of_lt hq)
  have hprod : k1 * k2 = 1 := by
    apply mul_left_cancel₀ (ne_of_gt hu)
    calc u * (k1 * k2) = (u * k1) * k2 := by ring
      _ = q * k2 := by rw [← hq_eq]
      _ = u * 1 := by rw [← hu_eq, mul_one]
  have hk1_eq : k1 = 1 := by nlinarith only [hk1_pos, hk2_pos, hprod]
  rw [hq_eq, hk1_eq, mul_one]

private lemma odd_of_prime_and_sq_add_four_prime {n : ℕ}
    (hn : Nat.Prime n) (hn4 : Nat.Prime (n ^ 2 + 4)) :
    (n : ℤ) % 2 = 1 := by
  rcases hn.eq_two_or_odd with rfl | hodd
  · exfalso
    revert hn4
    decide
  · omega

private lemma gcd_sq_sq_eq_one {u v : ℤ} (huv : Int.gcd u v = 1) :
    Int.gcd (u ^ 2) (v ^ 2) = 1 := by
  apply Int.isCoprime_iff_gcd_eq_one.mp
  exact ((Int.isCoprime_iff_gcd_eq_one.mpr huv).pow_left).pow_right

private lemma gcd_sq_add_sq_left_eq_one {a b : ℤ} (hab : Int.gcd a b = 1) :
    Int.gcd (a ^ 2 + b ^ 2) a = 1 := by
  have hba : IsCoprime (b ^ 2) a :=
    ((Int.isCoprime_iff_gcd_eq_one.mpr hab).symm).pow_left
  have h1 : IsCoprime (b ^ 2 + a * a) a := hba.add_mul_right_left a
  have h2 : b ^ 2 + a * a = a ^ 2 + b ^ 2 := by ring
  rw [h2] at h1
  exact Int.isCoprime_iff_gcd_eq_one.mp h1

private lemma gcd_sq_add_sq_right_eq_one {a b : ℤ} (hab : Int.gcd a b = 1) :
    Int.gcd (a ^ 2 + b ^ 2) b = 1 := by
  rw [add_comm]
  exact gcd_sq_add_sq_left_eq_one (by rw [Int.gcd_comm]; exact hab)

private lemma dvd_one_or_sq_add_four_of_pos_dvd {n : ℕ} (hn4 : Nat.Prime (n ^ 2 + 4))
    {k : ℤ} (hk_pos : 0 < k) (hk_dvd : k ∣ (n : ℤ) ^ 2 + 4) :
    k = 1 ∨ k = (n : ℤ) ^ 2 + 4 := by
  have hk_nat_dvd : k.natAbs ∣ n ^ 2 + 4 := by
    apply Int.ofNat_dvd.mp
    push_cast
    rwa [abs_of_nonneg (le_of_lt hk_pos)]
  rcases (Nat.dvd_prime hn4).mp hk_nat_dvd with hk1 | hkn4
  · left
    have h1 : ((k.natAbs : ℕ) : ℤ) = (1 : ℤ) := congrArg Nat.cast hk1
    rwa [Int.natAbs_of_nonneg (le_of_lt hk_pos)] at h1
  · right
    have h1 : ((k.natAbs : ℕ) : ℤ) = ((n ^ 2 + 4 : ℕ) : ℤ) := congrArg Nat.cast hkn4
    push_cast at h1
    rwa [abs_of_nonneg (le_of_lt hk_pos)] at h1

private lemma exists_coprime_factorization_pos {u v w t : ℤ}
    (hu : 0 < u) (_hv : 0 < v) (hw : 0 < w) (ht : 0 < t)
    (huv : Int.gcd u v = 1) (hwt : Int.gcd w t = 1) (heq : u * v = w * t) :
    ∃ p q r s : ℤ,
      0 < p ∧ 0 < q ∧ 0 < r ∧ 0 < s ∧
      Int.gcd p q = 1 ∧ Int.gcd r s = 1 ∧
      Int.gcd p r = 1 ∧ Int.gcd p s = 1 ∧
      Int.gcd q r = 1 ∧ Int.gcd q s = 1 ∧
      u = p * r ∧ v = q * s ∧ w = q * r ∧ t = p * s := by
  let p₀ : ℤ := (Int.gcd u t : ℤ)
  have hp₀_pos : 0 < p₀ := by
    dsimp [p₀]
    apply Int.natCast_pos.mpr
    apply Nat.pos_of_ne_zero
    intro h0
    have hu0 : u = 0 := (Int.gcd_eq_zero_iff.mp h0).1
    omega
  obtain ⟨r₀, hr₀⟩ : p₀ ∣ u := Int.gcd_dvd_left u t
  obtain ⟨s₀, hs₀⟩ : p₀ ∣ t := Int.gcd_dvd_right u t
  have hr₀_pos : 0 < r₀ := pos_of_mul_pos_right (hr₀ ▸ hu) (le_of_lt hp₀_pos)
  have hs₀_pos : 0 < s₀ := pos_of_mul_pos_right (hs₀ ▸ ht) (le_of_lt hp₀_pos)
  have hr₀s₀ : Int.gcd r₀ s₀ = 1 := by
    have h1 : Int.gcd (p₀ * r₀) (p₀ * s₀) = Int.gcd u t * Int.gcd r₀ s₀ := by
      dsimp [p₀]
      rw [Int.gcd_mul_left (Int.gcd u t : ℤ) r₀ s₀, Int.natAbs_natCast]
    have h2 : Int.gcd (p₀ * r₀) (p₀ * s₀) = Int.gcd u t * 1 := by
      rw [← hr₀, ← hs₀, mul_one]
    have hp_nat : 0 < Int.gcd u t := Int.ofNat_lt.mp hp₀_pos
    exact Nat.eq_of_mul_eq_mul_left hp_nat (h1.symm.trans h2)
  have hr₀_dvd_w : r₀ ∣ w := by
    have h1 : w * s₀ = r₀ * v := mul_left_cancel₀ (ne_of_gt hp₀_pos) (by
      calc p₀ * (w * s₀) = w * (p₀ * s₀) := by ring
        _ = w * t := by rw [← hs₀]
        _ = u * v := heq.symm
        _ = (p₀ * r₀) * v := by rw [hr₀]
        _ = p₀ * (r₀ * v) := by ring)
    exact (Int.isCoprime_iff_gcd_eq_one.mpr hr₀s₀).dvd_of_dvd_mul_right ⟨v, h1⟩
  obtain ⟨q₀, hq₀⟩ := hr₀_dvd_w
  have hq₀_pos : 0 < q₀ := pos_of_mul_pos_right (hq₀ ▸ hw) (le_of_lt hr₀_pos)
  have hw_qr : w = q₀ * r₀ := by rw [hq₀, mul_comm]
  have hv_eq : v = q₀ * s₀ := by
    apply mul_left_cancel₀ (mul_ne_zero (ne_of_gt hp₀_pos) (ne_of_gt hr₀_pos))
    calc (p₀ * r₀) * v = u * v := by rw [← hr₀]
      _ = w * t := heq
      _ = (q₀ * r₀) * (p₀ * s₀) := by rw [hw_qr, hs₀]
      _ = (p₀ * r₀) * (q₀ * s₀) := by ring
  have huv_cop : IsCoprime (p₀ * r₀) (q₀ * s₀) := by
    rw [← hr₀, ← hv_eq]
    exact Int.isCoprime_iff_gcd_eq_one.mpr huv
  have hwt_cop : IsCoprime (q₀ * r₀) (p₀ * s₀) := by
    rw [← hw_qr, ← hs₀]
    exact Int.isCoprime_iff_gcd_eq_one.mpr hwt
  refine ⟨p₀, q₀, r₀, s₀, hp₀_pos, hq₀_pos, hr₀_pos, hs₀_pos, ?_, hr₀s₀, ?_, ?_, ?_, ?_,
    hr₀, hv_eq, hw_qr, hs₀⟩
  · exact Int.isCoprime_iff_gcd_eq_one.mp huv_cop.of_mul_left_left.of_mul_right_left
  · exact Int.isCoprime_iff_gcd_eq_one.mp (hwt_cop.of_mul_left_right.of_mul_right_left).symm
  · exact Int.isCoprime_iff_gcd_eq_one.mp huv_cop.of_mul_left_left.of_mul_right_right
  · exact Int.isCoprime_iff_gcd_eq_one.mp (huv_cop.of_mul_left_right.of_mul_right_left).symm
  · exact Int.isCoprime_iff_gcd_eq_one.mp hwt_cop.of_mul_left_left.of_mul_right_right

private lemma exists_sq_of_coprime_mul_eq_sq {U V W : ℤ}
    (hU : 0 < U) (_hV : 0 < V) (hW : 0 < W)
    (hUV : Int.gcd U V = 1) (heq : U * V = W ^ 2) :
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ Int.gcd u v = 1 ∧
      U = u ^ 2 ∧ V = v ^ 2 ∧ u * v = W := by
  let u : ℤ := (Int.gcd U W : ℤ)
  have hu_pos : 0 < u := by
    dsimp [u]
    apply Int.natCast_pos.mpr
    apply Nat.pos_of_ne_zero
    intro h0
    have hU0 : U = 0 := (Int.gcd_eq_zero_iff.mp h0).1
    omega
  obtain ⟨q, hq⟩ : u ∣ U := Int.gcd_dvd_left U W
  obtain ⟨w₁, hw₁⟩ : u ∣ W := Int.gcd_dvd_right U W
  have hq_pos : 0 < q := pos_of_mul_pos_right (hq ▸ hU) (le_of_lt hu_pos)
  have hqw₁ : Int.gcd q w₁ = 1 := by
    have h1 : Int.gcd (u * q) (u * w₁) = Int.gcd U W * Int.gcd q w₁ := by
      dsimp [u]
      rw [Int.gcd_mul_left (Int.gcd U W : ℤ) q w₁, Int.natAbs_natCast]
    have h2 : Int.gcd (u * q) (u * w₁) = Int.gcd U W * 1 := by
      rw [← hq, ← hw₁, mul_one]
    have hu_nat : 0 < Int.gcd U W := Int.ofNat_lt.mp hu_pos
    exact Nat.eq_of_mul_eq_mul_left hu_nat (h1.symm.trans h2)
  have hqV : q * V = u * w₁ ^ 2 := by
    apply mul_left_cancel₀ (ne_of_gt hu_pos)
    calc u * (q * V) = (u * q) * V := by ring
      _ = U * V := by rw [← hq]
      _ = W ^ 2 := heq
      _ = (u * w₁) ^ 2 := by rw [hw₁]
      _ = u * (u * w₁ ^ 2) := by ring
  have hq_dvd_u : q ∣ u := by
    have hcop : IsCoprime q (w₁ ^ 2) :=
      (Int.isCoprime_iff_gcd_eq_one.mpr hqw₁).pow_right
    exact hcop.dvd_of_dvd_mul_left ⟨V, by linarith⟩
  have hu_dvd_q : u ∣ q := by
    have huV_cop : IsCoprime u V := by
      have hUV' : IsCoprime (u * q) V := by
        rw [← hq]; exact Int.isCoprime_iff_gcd_eq_one.mpr hUV
      exact hUV'.of_mul_left_left
    exact huV_cop.dvd_of_dvd_mul_left ⟨w₁ ^ 2, by linarith⟩
  have hu_eq_q : u = q := int_eq_of_dvd_of_dvd_of_pos hu_pos hq_pos hu_dvd_q hq_dvd_u
  have hU_sq : U = u ^ 2 := by rw [hq, ← hu_eq_q]; ring
  have hw₁_pos : 0 < w₁ := pos_of_mul_pos_right (hw₁ ▸ hW) (le_of_lt hu_pos)
  have hV_sq : V = w₁ ^ 2 := by
    apply mul_left_cancel₀ (ne_of_gt (sq_pos_of_pos hu_pos))
    calc u ^ 2 * V = U * V := by rw [← hU_sq]
      _ = W ^ 2 := heq
      _ = (u * w₁) ^ 2 := by rw [hw₁]
      _ = u ^ 2 * w₁ ^ 2 := by ring
  have huw₁ : Int.gcd u w₁ = 1 := by rw [hu_eq_q]; exact hqw₁
  exact ⟨u, w₁, hu_pos, hw₁_pos, huw₁, hU_sq, hV_sq, hw₁.symm⟩

private lemma pythagorean_even_odd_params' {x y r : ℤ}
    (hpyth : PythagoreanTriple x y r) (hgcd : Int.gcd x y = 1) (hy_odd : y % 2 = 1) :
    ∃ u v : ℤ,
      Int.gcd u v = 1 ∧
      (u % 2 = 0 ∧ v % 2 = 1 ∨ u % 2 = 1 ∧ v % 2 = 0) ∧
      x = 2 * u * v ∧ y = u ^ 2 - v ^ 2 := by
  obtain ⟨u, v, hxy, _, huv_gcd, huv_par⟩ :=
    PythagoreanTriple.coprime_classification.mp ⟨hpyth, hgcd⟩
  rcases hxy with ⟨_, hy_eq⟩ | ⟨hx_eq, hy_eq⟩
  · exfalso
    rw [hy_eq, mul_assoc, Int.mul_emod_right] at hy_odd
    exact zero_ne_one hy_odd
  · exact ⟨u, v, huv_gcd, huv_par, hx_eq, hy_eq⟩

/-! ### Fermat's Infinite Descent and the Sharp Repaired Theorem 3 -/

/-- For a prime $n \equiv 3 \pmod 4$, $n$ divides no sum of two coprime squares $x^2 + y^2$. -/
theorem not_dvd_sq_add_sq_of_prime_mod_four_eq_three {n : ℕ}
    (hn : Nat.Prime n) (hn_mod : n % 4 = 3) {x y : ℤ} (hxy : Int.gcd x y = 1) :
    ¬ ((n : ℤ) ∣ x ^ 2 + y ^ 2) := by
  intro hdvd
  have hfact : Fact (Nat.Prime n) := ⟨hn⟩
  have hzmod : ((x ^ 2 + y ^ 2 : ℤ) : ZMod n) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr hdvd
  push_cast at hzmod
  have hy_ne : (y : ZMod n) ≠ 0 := by
    intro hy0
    have hxsq0 : (x : ZMod n) ^ 2 = 0 := by simpa [hy0] using hzmod
    have hx0 : (x : ZMod n) = 0 := sq_eq_zero_iff.mp hxsq0
    have hnx : (n : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x n).mp hx0
    have hny : (n : ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd y n).mp hy0
    have hng : (n : ℕ) ∣ Int.gcd x y := Int.dvd_gcd hnx hny
    rw [hxy] at hng
    have hle := Nat.le_of_dvd Nat.zero_lt_one hng
    linarith [hn.one_lt]
  have hneg1 : (-1 : ZMod n) = ((x : ZMod n) * (y : ZMod n)⁻¹) ^ 2 := by
    have h1 : ((x : ZMod n) * (y : ZMod n)⁻¹) ^ 2 =
        ((x : ZMod n) ^ 2) * ((y : ZMod n)⁻¹) ^ 2 := by ring
    have h2 : (x : ZMod n) ^ 2 = -((y : ZMod n) ^ 2) := eq_neg_of_add_eq_zero_left hzmod
    rw [h1, h2]
    field_simp [hy_ne]
  have hsq : IsSquare (-1 : ZMod n) := ⟨(x : ZMod n) * (y : ZMod n)⁻¹, by rw [hneg1]; ring⟩
  exact ((ZMod.exists_sq_eq_neg_one_iff (p := n)).mp hsq) hn_mod

private lemma theorem3_descent_case_dvd_u {n : ℕ}
    (hn : Nat.Prime n) (hn4 : Nat.Prime (n ^ 2 + 4))
    {a₁ b u v e : ℤ} (ha₁_pos : 0 < a₁) (hb_pos : 0 < b) (hu_pos : 0 < u) (hv_pos : 0 < v)
    (ha₁b : Int.gcd a₁ b = 1) (huv_gcd : Int.gcd u v = 1) (hb_odd : b % 2 = 1)
    (huv_eq : u * v = (n : ℤ) * a₁ * b) (he_uv : e = u ^ 2 + v ^ 2)
    (hS_uv : (2 * a₁) ^ 2 + b ^ 2 = v ^ 2 - u ^ 2) (hn_u : (n : ℤ) ∣ u) :
    ∃ a' b' e' : ℤ,
      0 < a' ∧ 0 < b' ∧ 0 < e' ∧ e' < e ∧
      Int.gcd a' b' = 1 ∧ 2 ∣ a' ∧ b' % 2 = 1 ∧
      (a' ^ 2 + b' ^ 2) ^ 2 + ((n : ℤ) * a' * b') ^ 2 = e' ^ 2 := by
  have hn_odd : (n : ℤ) % 2 = 1 := odd_of_prime_and_sq_add_four_prime hn hn4
  have hn_pos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn.pos
  have hn_prime_int : Prime (n : ℤ) := Nat.prime_iff_prime_int.mp hn
  obtain ⟨u₀, hu₀⟩ := hn_u
  have hu₀_pos : 0 < u₀ := pos_of_mul_pos_right (hu₀ ▸ hu_pos) (le_of_lt hn_pos)
  have hnot_nv : ¬ ((n : ℤ) ∣ v) := by
    intro hnv
    have hng : (n : ℕ) ∣ Int.gcd u v := Int.dvd_gcd (hu₀ ▸ dvd_mul_right _ _) hnv
    rw [huv_gcd] at hng
    linarith [Nat.le_of_dvd Nat.zero_lt_one hng, hn.one_lt]
  have hu₀v_gcd : Int.gcd u₀ v = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← huv_gcd]
    have hg1 : (Int.gcd u₀ v : ℤ) ∣ (n : ℤ) * u₀ :=
      dvd_mul_of_dvd_right (Int.gcd_dvd_left u₀ v) (n : ℤ)
    rw [← hu₀] at hg1
    exact Int.dvd_gcd hg1 (Int.gcd_dvd_right u₀ v)
  have hu₀v_eq : u₀ * v = a₁ * b := by
    apply mul_left_cancel₀ (ne_of_gt hn_pos)
    calc (n : ℤ) * (u₀ * v) = ((n : ℤ) * u₀) * v := by ring
      _ = u * v := by rw [← hu₀]
      _ = (n : ℤ) * a₁ * b := huv_eq
      _ = (n : ℤ) * (a₁ * b) := by ring
  obtain ⟨p, q, r, s, hp_pos, hq_pos, hr_pos, hs_pos, hpq, hrs, hpr, hps, _, hqs,
    hu₀_pr, hv_qs, ha₁_qr, hb_ps⟩ :=
    exists_coprime_factorization_pos hu₀_pos hv_pos ha₁_pos hb_pos hu₀v_gcd ha₁b hu₀v_eq
  have hp_odd : p % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one p with hp0 | hp1
    · obtain ⟨kp, rfl⟩ : ∃ k, p = 2 * k := ⟨p / 2, by omega⟩
      rw [hb_ps] at hb_odd
      have hid : 2 * kp * s = 2 * (kp * s) := by ring
      omega
    · exact hp1
  have hrel_pq : p ^ 2 * (s ^ 2 + (n : ℤ) ^ 2 * r ^ 2) = q ^ 2 * (s ^ 2 - 4 * r ^ 2) := by
    have h1 : (2 * (q * r)) ^ 2 + (p * s) ^ 2 = (q * s) ^ 2 - ((n : ℤ) * (p * r)) ^ 2 := by
      rw [← ha₁_qr, ← hb_ps, ← hv_qs, ← hu₀_pr, ← hu₀]; exact hS_uv
    linarith
  have hp2_dvd : p ^ 2 ∣ s ^ 2 - 4 * r ^ 2 :=
    (Int.isCoprime_iff_gcd_eq_one.mpr (gcd_sq_sq_eq_one hpq)).dvd_of_dvd_mul_left
      ⟨s ^ 2 + (n : ℤ) ^ 2 * r ^ 2, hrel_pq.symm⟩
  obtain ⟨k, hk1⟩ := hp2_dvd
  have hk2 : s ^ 2 + (n : ℤ) ^ 2 * r ^ 2 = k * q ^ 2 := by
    apply mul_left_cancel₀ (ne_of_gt (sq_pos_of_pos hp_pos))
    calc p ^ 2 * (s ^ 2 + (n : ℤ) ^ 2 * r ^ 2) = q ^ 2 * (p ^ 2 * k) := by rw [← hk1]; exact hrel_pq
      _ = p ^ 2 * (k * q ^ 2) := by ring
  have hk_pos : 0 < k := pos_of_mul_pos_left (hk2 ▸ by positivity) (sq_nonneg q)
  have hcomb1 : ((n : ℤ) ^ 2 + 4) * r ^ 2 = k * (q ^ 2 - p ^ 2) := by
    have hk1' : s ^ 2 - 4 * r ^ 2 = k * p ^ 2 := by linarith
    linear_combination hk2 - hk1'
  have hcomb2 : ((n : ℤ) ^ 2 + 4) * s ^ 2 = k * (4 * q ^ 2 + (n : ℤ) ^ 2 * p ^ 2) := by
    have hk1' : s ^ 2 - 4 * r ^ 2 = k * p ^ 2 := by linarith
    linear_combination 4 * hk2 + (n : ℤ) ^ 2 * hk1'
  have hk_dvd_n4 : k ∣ (n : ℤ) ^ 2 + 4 := by
    have hcop_rs : IsCoprime (r ^ 2) (s ^ 2) :=
      Int.isCoprime_iff_gcd_eq_one.mpr (gcd_sq_sq_eq_one hrs)
    rcases hcop_rs with ⟨α, β, hαβ⟩
    refine ⟨α * (q ^ 2 - p ^ 2) + β * (4 * q ^ 2 + (n : ℤ) ^ 2 * p ^ 2), ?_⟩
    calc (n : ℤ) ^ 2 + 4 = ((n : ℤ) ^ 2 + 4) * 1 := (mul_one _).symm
      _ = ((n : ℤ) ^ 2 + 4) * (α * r ^ 2 + β * s ^ 2) := by rw [hαβ]
      _ = α * (((n : ℤ) ^ 2 + 4) * r ^ 2) + β * (((n : ℤ) ^ 2 + 4) * s ^ 2) := by ring
      _ = α * (k * (q ^ 2 - p ^ 2)) + β * (k * (4 * q ^ 2 + (n : ℤ) ^ 2 * p ^ 2)) := by
            rw [hcomb1, hcomb2]
      _ = k * (α * (q ^ 2 - p ^ 2) + β * (4 * q ^ 2 + (n : ℤ) ^ 2 * p ^ 2)) := by ring
  rcases dvd_one_or_sq_add_four_of_pos_dvd hn4 hk_pos hk_dvd_n4 with hk_one | hk_n4
  · have hpyth1 : PythagoreanTriple (2 * r) p s := by
      change (2 * r) * (2 * r) + p * p = s * s
      rw [hk_one] at hk1
      linarith
    have hgcd_2rp : Int.gcd (2 * r) p = 1 := by
      apply Int.isCoprime_iff_gcd_eq_one.mp
      have h2p : IsCoprime 2 p := ⟨-(p / 2), 1, by omega⟩
      exact h2p.mul_left (Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact hpr))
    obtain ⟨m, t, hmt_gcd, hmt_par, h2r_mt, hp_mt⟩ :=
      pythagorean_even_odd_params' hpyth1 hgcd_2rp hp_odd
    have hr_mt : r = m * t := by linarith
    have hs_eq_mt : s = m ^ 2 + t ^ 2 := by
      apply mul_left_cancel₀ (by positivity : s + (m ^ 2 + t ^ 2) ≠ 0)
      calc (s + (m ^ 2 + t ^ 2)) * s = s ^ 2 + (m ^ 2 + t ^ 2) * s := by ring
        _ = (p ^ 2 + 4 * r ^ 2) + (m ^ 2 + t ^ 2) * s := by
              rw [hk_one] at hk1; linarith
        _ = ((m ^ 2 - t ^ 2) ^ 2 + (2 * (m * t)) ^ 2) + (m ^ 2 + t ^ 2) * s := by
              rw [hp_mt, hr_mt]; ring
        _ = (s + (m ^ 2 + t ^ 2)) * (m ^ 2 + t ^ 2) := by ring
    have hdesc_eq : (m ^ 2 + t ^ 2) ^ 2 + ((n : ℤ) * m * t) ^ 2 = q ^ 2 := by
      rw [hk_one] at hk2
      rw [← hs_eq_mt]
      calc s ^ 2 + ((n : ℤ) * m * t) ^ 2 = s ^ 2 + (n : ℤ) ^ 2 * (m * t) ^ 2 := by ring
        _ = s ^ 2 + (n : ℤ) ^ 2 * r ^ 2 := by rw [← hr_mt]
        _ = 1 * q ^ 2 := hk2
        _ = q ^ 2 := one_mul _
    have hq_lt_e : q < e := by
      have hq_le_v : q ≤ v := by
        rw [hv_qs]
        nlinarith only [hq_pos, hs_pos]
      have hv_le_v2 : v ≤ v ^ 2 := by nlinarith only [hv_pos]
      have hu2_pos : 0 < u ^ 2 := by nlinarith only [hu_pos]
      linarith [he_uv]
    rcases hmt_par with ⟨hm0, ht1⟩ | ⟨hm1, ht0⟩
    · have hm_ne : m ≠ 0 := by intro hm_z; rw [hm_z, zero_mul] at hr_mt; omega
      have ht_ne : t ≠ 0 := by omega
      refine ⟨|m|, |t|, q, abs_pos.mpr hm_ne, abs_pos.mpr ht_ne, hq_pos, hq_lt_e, ?_, ?_, ?_, ?_⟩
      · simp only [Int.gcd, Int.natAbs_abs]; exact hmt_gcd
      · exact int_dvd_abs (Int.dvd_of_emod_eq_zero hm0)
      · exact int_abs_emod_two_eq_one ht1
      · calc (|m| ^ 2 + |t| ^ 2) ^ 2 + ((n : ℤ) * |m| * |t|) ^ 2
            = (|m| ^ 2 + |t| ^ 2) ^ 2 + (n : ℤ) ^ 2 * |m| ^ 2 * |t| ^ 2 := by ring
          _ = (m ^ 2 + t ^ 2) ^ 2 + ((n : ℤ) * m * t) ^ 2 := by simp only [sq_abs]; ring
          _ = q ^ 2 := hdesc_eq
    · have ht_ne : t ≠ 0 := by intro ht_z; rw [ht_z, mul_zero] at hr_mt; omega
      have hm_ne : m ≠ 0 := by omega
      refine ⟨|t|, |m|, q, abs_pos.mpr ht_ne, abs_pos.mpr hm_ne, hq_pos, hq_lt_e, ?_, ?_, ?_, ?_⟩
      · rw [Int.gcd_comm]; simp only [Int.gcd, Int.natAbs_abs]; exact hmt_gcd
      · exact int_dvd_abs (Int.dvd_of_emod_eq_zero ht0)
      · exact int_abs_emod_two_eq_one hm1
      · calc (|t| ^ 2 + |m| ^ 2) ^ 2 + ((n : ℤ) * |t| * |m|) ^ 2
            = (|t| ^ 2 + |m| ^ 2) ^ 2 + (n : ℤ) ^ 2 * |t| ^ 2 * |m| ^ 2 := by ring
          _ = (m ^ 2 + t ^ 2) ^ 2 + ((n : ℤ) * m * t) ^ 2 := by simp only [sq_abs]; ring
          _ = q ^ 2 := hdesc_eq
  · exfalso
    have hn4_ne : (n : ℤ) ^ 2 + 4 ≠ 0 := by positivity
    have hpr_q : p ^ 2 + r ^ 2 = q ^ 2 := by
      apply mul_left_cancel₀ hn4_ne
      rw [hk_n4] at hcomb1
      linarith
    have hq_odd : q % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one q with hq0 | hq1
      · exfalso
        obtain ⟨kq, rfl⟩ : ∃ k, q = 2 * k := ⟨q / 2, by omega⟩
        rcases Int.emod_two_eq_zero_or_one r with hr0 | hr1
        · obtain ⟨kr, rfl⟩ : ∃ k, r = 2 * k := ⟨r / 2, by omega⟩
          obtain ⟨kp, rfl⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
          have hid : (2 * kp + 1) ^ 2 + (2 * kr) ^ 2 - (2 * kq) ^ 2 =
              4 * (kp ^ 2 + kp + kr ^ 2 - kq ^ 2) + 1 := by ring
          have hlin : 4 * (kp ^ 2 + kp + kr ^ 2 - kq ^ 2) + 1 = 0 := by linarith
          omega
        · exact not_sq_add_sq_eq_sq_of_odd hp_odd hr1 hpr_q
      · exact hq1
    have hpyth2 : PythagoreanTriple (2 * q) ((n : ℤ) * p) s := by
      change (2 * q) * (2 * q) + ((n : ℤ) * p) * ((n : ℤ) * p) = s * s
      apply mul_left_cancel₀ hn4_ne
      rw [hk_n4] at hcomb2
      linarith
    have hnp_odd : ((n : ℤ) * p) % 2 = 1 := by
      obtain ⟨kn, hkn⟩ : ∃ k, (n : ℤ) = 2 * k + 1 := ⟨(n : ℤ) / 2, by omega⟩
      obtain ⟨kp, hkp⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
      have hid : (2 * kn + 1) * (2 * kp + 1) = 2 * (2 * kn * kp + kn + kp) + 1 := by ring
      rw [hkn, hkp]; omega
    have hgcd_2q_np : Int.gcd (2 * q) ((n : ℤ) * p) = 1 := by
      apply Int.isCoprime_iff_gcd_eq_one.mp
      have h2_np : IsCoprime 2 ((n : ℤ) * p) := ⟨-(((n : ℤ) * p) / 2), 1, by omega⟩
      have hq_n : IsCoprime q (n : ℤ) := by
        refine (hn_prime_int.coprime_iff_not_dvd.mpr ?_).symm
        intro hnq
        exact hnot_nv (hv_qs ▸ dvd_mul_of_dvd_left hnq s)
      have hq_p : IsCoprime q p :=
        Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact hpq)
      exact h2_np.mul_left (hq_n.mul_right hq_p)
    obtain ⟨m, t, _, hmt_par, h2q_mt, _⟩ :=
      pythagorean_even_odd_params' hpyth2 hgcd_2q_np hnp_odd
    have hq_mt : q = m * t := by linarith
    rcases hmt_par with ⟨hm0, _⟩ | ⟨_, ht0⟩
    · obtain ⟨km, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      have hid : 2 * km * t = 2 * (km * t) := by ring
      rw [hq_mt] at hq_odd; omega
    · obtain ⟨kt, rfl⟩ : ∃ k, t = 2 * k := ⟨t / 2, by omega⟩
      have hid : m * (2 * kt) = 2 * (m * kt) := by ring
      rw [hq_mt] at hq_odd; omega

private lemma theorem3_descent_case_dvd_v {n : ℕ}
    (hn : Nat.Prime n) (hn4 : Nat.Prime (n ^ 2 + 4))
    {a₁ b u v : ℤ} (ha₁_pos : 0 < a₁) (hb_pos : 0 < b) (hu_pos : 0 < u) (hv_pos : 0 < v)
    (ha₁b : Int.gcd a₁ b = 1) (huv_gcd : Int.gcd u v = 1) (hb_odd : b % 2 = 1)
    (huv_eq : u * v = (n : ℤ) * a₁ * b)
    (hS_uv : (2 * a₁) ^ 2 + b ^ 2 = v ^ 2 - u ^ 2) (hn_v : (n : ℤ) ∣ v) :
    ∃ m t : ℤ, Int.gcd m t = 1 ∧ (n : ℤ) ∣ m ^ 2 + t ^ 2 := by
  have hn_pos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn.pos
  obtain ⟨v₀, hv₀⟩ := hn_v
  have hv₀_pos : 0 < v₀ := pos_of_mul_pos_right (hv₀ ▸ hv_pos) (le_of_lt hn_pos)
  have huv₀_gcd : Int.gcd u v₀ = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← huv_gcd]
    have hg2 : (Int.gcd u v₀ : ℤ) ∣ (n : ℤ) * v₀ :=
      dvd_mul_of_dvd_right (Int.gcd_dvd_right u v₀) (n : ℤ)
    rw [← hv₀] at hg2
    exact Int.dvd_gcd (Int.gcd_dvd_left u v₀) hg2
  have huv₀_eq : u * v₀ = a₁ * b := by
    apply mul_left_cancel₀ (ne_of_gt hn_pos)
    calc (n : ℤ) * (u * v₀) = u * ((n : ℤ) * v₀) := by ring
      _ = u * v := by rw [← hv₀]
      _ = (n : ℤ) * a₁ * b := huv_eq
      _ = (n : ℤ) * (a₁ * b) := by ring
  obtain ⟨p, q, r, s, hp_pos, hq_pos, hr_pos, hs_pos, hpq, hrs, hpr, hps, _, hqs,
    hu_pr, hv₀_qs, ha₁_qr, hb_ps⟩ :=
    exists_coprime_factorization_pos hu_pos hv₀_pos ha₁_pos hb_pos huv₀_gcd ha₁b huv₀_eq
  have hp_odd : p % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one p with hp0 | hp1
    · obtain ⟨kp, rfl⟩ : ∃ k, p = 2 * k := ⟨p / 2, by omega⟩
      rw [hb_ps] at hb_odd
      have hid : 2 * kp * s = 2 * (kp * s) := by ring
      omega
    · exact hp1
  have hrel_pq : p ^ 2 * (s ^ 2 + r ^ 2) = q ^ 2 * ((n : ℤ) ^ 2 * s ^ 2 - 4 * r ^ 2) := by
    have h1 : (2 * (q * r)) ^ 2 + (p * s) ^ 2 = ((n : ℤ) * (q * s)) ^ 2 - (p * r) ^ 2 := by
      rw [← ha₁_qr, ← hb_ps, ← hv₀_qs, ← hv₀, ← hu_pr]; exact hS_uv
    linarith
  have hp2_dvd : p ^ 2 ∣ (n : ℤ) ^ 2 * s ^ 2 - 4 * r ^ 2 :=
    (Int.isCoprime_iff_gcd_eq_one.mpr (gcd_sq_sq_eq_one hpq)).dvd_of_dvd_mul_left
      ⟨s ^ 2 + r ^ 2, hrel_pq.symm⟩
  obtain ⟨k, hk1⟩ := hp2_dvd
  have hk2 : s ^ 2 + r ^ 2 = k * q ^ 2 := by
    apply mul_left_cancel₀ (ne_of_gt (sq_pos_of_pos hp_pos))
    calc p ^ 2 * (s ^ 2 + r ^ 2) = q ^ 2 * (p ^ 2 * k) := by rw [← hk1]; exact hrel_pq
      _ = p ^ 2 * (k * q ^ 2) := by ring
  have hk_pos : 0 < k := pos_of_mul_pos_left (hk2 ▸ by positivity) (sq_nonneg q)
  have hcomb1 : ((n : ℤ) ^ 2 + 4) * r ^ 2 = k * ((n : ℤ) ^ 2 * q ^ 2 - p ^ 2) := by
    have hk1' : (n : ℤ) ^ 2 * s ^ 2 - 4 * r ^ 2 = k * p ^ 2 := by linarith
    linear_combination (n : ℤ) ^ 2 * hk2 - hk1'
  have hcomb2 : ((n : ℤ) ^ 2 + 4) * s ^ 2 = k * (4 * q ^ 2 + p ^ 2) := by
    have hk1' : (n : ℤ) ^ 2 * s ^ 2 - 4 * r ^ 2 = k * p ^ 2 := by linarith
    linear_combination 4 * hk2 + hk1'
  have hk_dvd_n4 : k ∣ (n : ℤ) ^ 2 + 4 := by
    have hcop_rs : IsCoprime (r ^ 2) (s ^ 2) :=
      Int.isCoprime_iff_gcd_eq_one.mpr (gcd_sq_sq_eq_one hrs)
    rcases hcop_rs with ⟨α, β, hαβ⟩
    refine ⟨α * ((n : ℤ) ^ 2 * q ^ 2 - p ^ 2) + β * (4 * q ^ 2 + p ^ 2), ?_⟩
    calc (n : ℤ) ^ 2 + 4 = ((n : ℤ) ^ 2 + 4) * 1 := (mul_one _).symm
      _ = ((n : ℤ) ^ 2 + 4) * (α * r ^ 2 + β * s ^ 2) := by rw [hαβ]
      _ = α * (((n : ℤ) ^ 2 + 4) * r ^ 2) + β * (((n : ℤ) ^ 2 + 4) * s ^ 2) := by ring
      _ = α * (k * ((n : ℤ) ^ 2 * q ^ 2 - p ^ 2)) + β * (k * (4 * q ^ 2 + p ^ 2)) := by
            rw [hcomb1, hcomb2]
      _ = k * (α * ((n : ℤ) ^ 2 * q ^ 2 - p ^ 2) + β * (4 * q ^ 2 + p ^ 2)) := by ring
  rcases dvd_one_or_sq_add_four_of_pos_dvd hn4 hk_pos hk_dvd_n4 with hk_one | hk_n4
  · have hpyth1 : PythagoreanTriple (2 * r) p ((n : ℤ) * s) := by
      change (2 * r) * (2 * r) + p * p = ((n : ℤ) * s) * ((n : ℤ) * s)
      rw [hk_one] at hk1
      linarith
    have hgcd_2rp : Int.gcd (2 * r) p = 1 := by
      apply Int.isCoprime_iff_gcd_eq_one.mp
      have h2p : IsCoprime 2 p := ⟨-(p / 2), 1, by omega⟩
      exact h2p.mul_left (Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact hpr))
    obtain ⟨m, t, hmt_gcd, _, h2r_mt, hp_mt⟩ :=
      pythagorean_even_odd_params' hpyth1 hgcd_2rp hp_odd
    have hns_eq_mt : (n : ℤ) * s = m ^ 2 + t ^ 2 := by
      have hid2 : (2 * (m * t)) ^ 2 = (2 * r) ^ 2 := by
        have h1 : 2 * (m * t) = 2 * r := by linarith
        rw [h1]
      apply mul_left_cancel₀ (by positivity : (n : ℤ) * s + (m ^ 2 + t ^ 2) ≠ 0)
      calc ((n : ℤ) * s + (m ^ 2 + t ^ 2)) * ((n : ℤ) * s)
          = ((n : ℤ) * s) ^ 2 + (m ^ 2 + t ^ 2) * ((n : ℤ) * s) := by ring
        _ = (p ^ 2 + 4 * r ^ 2) + (m ^ 2 + t ^ 2) * ((n : ℤ) * s) := by
              rw [hk_one] at hk1; linarith
        _ = ((m ^ 2 - t ^ 2) ^ 2 + (2 * (m * t)) ^ 2) + (m ^ 2 + t ^ 2) * ((n : ℤ) * s) := by
              rw [hp_mt, hid2]; ring
        _ = ((n : ℤ) * s + (m ^ 2 + t ^ 2)) * (m ^ 2 + t ^ 2) := by ring
    exact ⟨m, t, hmt_gcd, ⟨s, hns_eq_mt.symm⟩⟩
  · exfalso
    have hn4_ne : (n : ℤ) ^ 2 + 4 ≠ 0 := by positivity
    have hpr_nq : p ^ 2 + r ^ 2 = ((n : ℤ) * q) ^ 2 := by
      apply mul_left_cancel₀ hn4_ne
      rw [hk_n4] at hcomb1
      linarith
    have hnq_odd : ((n : ℤ) * q) % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one ((n : ℤ) * q) with hq0 | hq1
      · exfalso
        obtain ⟨kq, hkq⟩ : ∃ k, (n : ℤ) * q = 2 * k := ⟨((n : ℤ) * q) / 2, by omega⟩
        rcases Int.emod_two_eq_zero_or_one r with hr0 | hr1
        · obtain ⟨kr, rfl⟩ : ∃ k, r = 2 * k := ⟨r / 2, by omega⟩
          obtain ⟨kp, rfl⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
          have hid : (2 * kp + 1) ^ 2 + (2 * kr) ^ 2 - (2 * kq) ^ 2 =
              4 * (kp ^ 2 + kp + kr ^ 2 - kq ^ 2) + 1 := by ring
          have hlin : 4 * (kp ^ 2 + kp + kr ^ 2 - kq ^ 2) + 1 = 0 := by
            rw [hkq] at hpr_nq; linarith
          omega
        · exact not_sq_add_sq_eq_sq_of_odd hp_odd hr1 hpr_nq
      · exact hq1
    have hq_odd : q % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one q with hq0 | hq1
      · obtain ⟨kq, rfl⟩ : ∃ k, q = 2 * k := ⟨q / 2, by omega⟩
        have hid : (n : ℤ) * (2 * kq) = 2 * ((n : ℤ) * kq) := by ring
        omega
      · exact hq1
    have hpyth2 : PythagoreanTriple (2 * q) p s := by
      change (2 * q) * (2 * q) + p * p = s * s
      apply mul_left_cancel₀ hn4_ne
      rw [hk_n4] at hcomb2
      linarith
    have hgcd_2qp : Int.gcd (2 * q) p = 1 := by
      apply Int.isCoprime_iff_gcd_eq_one.mp
      have h2p : IsCoprime 2 p := ⟨-(p / 2), 1, by omega⟩
      exact h2p.mul_left (Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact hpq))
    obtain ⟨m, t, _, hmt_par, h2q_mt, _⟩ :=
      pythagorean_even_odd_params' hpyth2 hgcd_2qp hp_odd
    have hq_mt : q = m * t := by linarith
    rcases hmt_par with ⟨hm0, _⟩ | ⟨_, ht0⟩
    · obtain ⟨km, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      have hid : 2 * km * t = 2 * (km * t) := by ring
      rw [hq_mt] at hq_odd; omega
    · obtain ⟨kt, rfl⟩ : ∃ k, t = 2 * k := ⟨t / 2, by omega⟩
      have hid : m * (2 * kt) = 2 * (m * kt) := by ring
      rw [hq_mt] at hq_odd; omega

private lemma theorem3_descent_step_or_sum_sq_dvd {n : ℕ}
    (hn : Nat.Prime n) (hn4 : Nat.Prime (n ^ 2 + 4)) {a b e : ℤ}
    (ha_pos : 0 < a) (hb_pos : 0 < b) (he_pos : 0 < e)
    (hab : Int.gcd a b = 1) (ha_even : 2 ∣ a) (hb_odd : b % 2 = 1)
    (hndvd : ¬ ((n : ℤ) ∣ a ^ 2 + b ^ 2))
    (heq : (a ^ 2 + b ^ 2) ^ 2 + ((n : ℤ) * a * b) ^ 2 = e ^ 2) :
    (∃ a' b' e' : ℤ,
      0 < a' ∧ 0 < b' ∧ 0 < e' ∧ e' < e ∧
      Int.gcd a' b' = 1 ∧ 2 ∣ a' ∧ b' % 2 = 1 ∧
      (a' ^ 2 + b' ^ 2) ^ 2 + ((n : ℤ) * a' * b') ^ 2 = e' ^ 2) ∨
    (∃ m t : ℤ, Int.gcd m t = 1 ∧ (n : ℤ) ∣ m ^ 2 + t ^ 2) := by
  have hn_pos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn.pos
  have hn_prime_int : Prime (n : ℤ) := Nat.prime_iff_prime_int.mp hn
  obtain ⟨a₁, ha₁⟩ := ha_even
  have ha₁_pos : 0 < a₁ := by omega
  have ha₁b : Int.gcd a₁ b = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← hab]
    have hg1 : (Int.gcd a₁ b : ℤ) ∣ 2 * a₁ :=
      dvd_mul_of_dvd_right (Int.gcd_dvd_left a₁ b) 2
    rw [← ha₁] at hg1
    exact Int.dvd_gcd hg1 (Int.gcd_dvd_right a₁ b)
  have hS_odd : (a ^ 2 + b ^ 2) % 2 = 1 := by
    obtain ⟨kb, rfl⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
    have hid : (2 * a₁) ^ 2 + (2 * kb + 1) ^ 2 =
        2 * (2 * a₁ ^ 2 + 2 * kb ^ 2 + 2 * kb) + 1 := by ring
    rw [ha₁]; omega
  have he_odd : e % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one e with he0 | he1
    · exfalso
      obtain ⟨ke, rfl⟩ : ∃ k, e = 2 * k := ⟨e / 2, by omega⟩
      obtain ⟨kS, hkS⟩ : ∃ k, a ^ 2 + b ^ 2 = 2 * k + 1 := ⟨(a ^ 2 + b ^ 2) / 2, by omega⟩
      have hid : (2 * kS + 1) ^ 2 + ((n : ℤ) * (2 * a₁) * b) ^ 2 - (2 * ke) ^ 2 =
          2 * (2 * kS ^ 2 + 2 * kS + 2 * ((n : ℤ) * a₁ * b) ^ 2 - 2 * ke ^ 2) + 1 := by ring
      rw [hkS, ha₁] at heq
      omega
    · exact he1
  let U : ℤ := (e - (a ^ 2 + b ^ 2)) / 2
  let V : ℤ := (e + (a ^ 2 + b ^ 2)) / 2
  have h2U : 2 * U = e - (a ^ 2 + b ^ 2) := by dsimp [U]; omega
  have h2V : 2 * V = e + (a ^ 2 + b ^ 2) := by dsimp [V]; omega
  have hUV_prod : U * V = ((n : ℤ) * a₁ * b) ^ 2 := by
    apply mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0)
    calc 4 * (U * V) = (2 * U) * (2 * V) := by ring
      _ = (e - (a ^ 2 + b ^ 2)) * (e + (a ^ 2 + b ^ 2)) := by rw [h2U, h2V]
      _ = e ^ 2 - (a ^ 2 + b ^ 2) ^ 2 := by ring
      _ = ((n : ℤ) * a * b) ^ 2 := by linarith
      _ = 4 * ((n : ℤ) * a₁ * b) ^ 2 := by rw [ha₁]; ring
  have hUV_prod_pos : 0 < U * V := by
    rw [hUV_prod]
    exact sq_pos_of_pos (mul_pos (mul_pos hn_pos ha₁_pos) hb_pos)
  have hU_pos : 0 < U := by
    have hsum_pos : 0 < U + V := by linarith
    nlinarith only [hUV_prod_pos, hsum_pos]
  have hV_pos : 0 < V := by
    have hsum_pos : 0 < U + V := by linarith
    nlinarith only [hUV_prod_pos, hsum_pos]
  have hUV_gcd : Int.gcd U V = 1 := by
    let g : ℕ := Int.gcd U V
    have hgU : (g : ℤ) ∣ U := Int.gcd_dvd_left U V
    have hgV : (g : ℤ) ∣ V := Int.gcd_dvd_right U V
    have hgS : (g : ℤ) ∣ a ^ 2 + b ^ 2 := by
      have hsub := dvd_sub hgV hgU
      have hid : V - U = a ^ 2 + b ^ 2 := by linarith
      rwa [hid] at hsub
    have hg_nab : (g : ℤ) ∣ (n : ℤ) * a * b := by
      have hg1 : (g : ℤ) ∣ (n : ℤ) * a₁ * b :=
        int_dvd_of_sq_dvd_sq' (s := (U / (g : ℤ)) * (V / (g : ℤ))) (by
          have hUg : (g : ℤ) * (U / (g : ℤ)) = U := Int.mul_ediv_cancel' hgU
          have hVg : (g : ℤ) * (V / (g : ℤ)) = V := Int.mul_ediv_cancel' hgV
          calc (g : ℤ) ^ 2 * ((U / (g : ℤ)) * (V / (g : ℤ)))
              = ((g : ℤ) * (U / (g : ℤ))) * ((g : ℤ) * (V / (g : ℤ))) := by ring
            _ = U * V := by rw [hUg, hVg]
            _ = ((n : ℤ) * a₁ * b) ^ 2 := hUV_prod)
      rw [ha₁]
      obtain ⟨k1, hk1⟩ := hg1
      refine ⟨2 * k1, ?_⟩
      calc (n : ℤ) * (2 * a₁) * b = 2 * ((n : ℤ) * a₁ * b) := by ring
        _ = 2 * ((g : ℤ) * k1) := by rw [hk1]
        _ = (g : ℤ) * (2 * k1) := by ring
    have hcop_S_n : IsCoprime (a ^ 2 + b ^ 2) (n : ℤ) :=
      (hn_prime_int.coprime_iff_not_dvd.mpr hndvd).symm
    have hcop_S_a : IsCoprime (a ^ 2 + b ^ 2) a :=
      Int.isCoprime_iff_gcd_eq_one.mpr (gcd_sq_add_sq_left_eq_one hab)
    have hcop_S_b : IsCoprime (a ^ 2 + b ^ 2) b :=
      Int.isCoprime_iff_gcd_eq_one.mpr (gcd_sq_add_sq_right_eq_one hab)
    have hcop_S_nab : IsCoprime (a ^ 2 + b ^ 2) ((n : ℤ) * a * b) :=
      (hcop_S_n.mul_right hcop_S_a).mul_right hcop_S_b
    rcases hcop_S_nab with ⟨α, β, hαβ⟩
    obtain ⟨k1, hk1⟩ := hgS
    obtain ⟨k2, hk2⟩ := hg_nab
    have hgdvd1 : (g : ℤ) ∣ 1 := ⟨α * k1 + β * k2, by
      calc (1 : ℤ) = α * (a ^ 2 + b ^ 2) + β * ((n : ℤ) * a * b) := hαβ.symm
        _ = α * ((g : ℤ) * k1) + β * ((g : ℤ) * k2) := by rw [hk1, hk2]
        _ = (g : ℤ) * (α * k1 + β * k2) := by ring⟩
    exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hgdvd1)
  have hW_pos : 0 < (n : ℤ) * a₁ * b := mul_pos (mul_pos hn_pos ha₁_pos) hb_pos
  obtain ⟨u, v, hu_pos, hv_pos, huv_gcd, hU_sq, hV_sq, huv_eq⟩ :=
    exists_sq_of_coprime_mul_eq_sq hU_pos hV_pos hW_pos hUV_gcd hUV_prod
  have he_uv : e = u ^ 2 + v ^ 2 := by linarith
  have hS_uv : (2 * a₁) ^ 2 + b ^ 2 = v ^ 2 - u ^ 2 := by
    have ha_sq : (2 * a₁) ^ 2 = a ^ 2 := by rw [← ha₁]
    linarith
  have hn_dvd_uv : (n : ℤ) ∣ u * v := by
    rw [huv_eq]
    exact ⟨a₁ * b, by ring⟩
  rcases hn_prime_int.dvd_mul.mp hn_dvd_uv with hn_u | hn_v
  · exact Or.inl (theorem3_descent_case_dvd_u hn hn4 ha₁_pos hb_pos hu_pos hv_pos
      ha₁b huv_gcd hb_odd huv_eq he_uv hS_uv hn_u)
  · exact Or.inr (theorem3_descent_case_dvd_v hn hn4 ha₁_pos hb_pos hu_pos hv_pos
      ha₁b huv_gcd hb_odd huv_eq hS_uv hn_v)

private theorem no_solution_theorem3_eq_of_forall_not_dvd {n : ℕ}
    (hn : Nat.Prime n) (hn4 : Nat.Prime (n ^ 2 + 4))
    (hforall : ∀ u v : ℤ, Int.gcd u v = 1 → ¬ ((n : ℤ) ∣ u ^ 2 + v ^ 2)) :
    ∀ (N : ℕ) {a b e : ℤ}, e.natAbs = N →
      Int.gcd a b = 1 → 2 ∣ a → b % 2 = 1 → a ≠ 0 →
      (a ^ 2 + b ^ 2) ^ 2 + ((n : ℤ) * a * b) ^ 2 ≠ e ^ 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro a b e hN hab ha_even hb_odd ha_ne heq
    have ha_abs_pos : 0 < |a| := abs_pos.mpr ha_ne
    have hb_ne : b ≠ 0 := by omega
    have hb_abs_pos : 0 < |b| := abs_pos.mpr hb_ne
    have he_sq_pos : 0 < e ^ 2 := by
      rw [← heq]
      positivity
    have he_ne : e ≠ 0 := by
      intro he0; rw [he0] at he_sq_pos; norm_num at he_sq_pos
    have he_abs_pos : 0 < |e| := abs_pos.mpr he_ne
    have hab_abs : Int.gcd |a| |b| = 1 := by
      simp only [Int.gcd, Int.natAbs_abs]; exact hab
    have hb_abs_odd : |b| % 2 = 1 := int_abs_emod_two_eq_one hb_odd
    have heq_abs : (|a| ^ 2 + |b| ^ 2) ^ 2 + ((n : ℤ) * |a| * |b|) ^ 2 = |e| ^ 2 := by
      simp only [sq_abs]
      calc (a ^ 2 + b ^ 2) ^ 2 + ((n : ℤ) * |a| * |b|) ^ 2
          = (a ^ 2 + b ^ 2) ^ 2 + (n : ℤ) ^ 2 * |a| ^ 2 * |b| ^ 2 := by ring
        _ = (a ^ 2 + b ^ 2) ^ 2 + ((n : ℤ) * a * b) ^ 2 := by simp only [sq_abs]; ring
        _ = e ^ 2 := heq
    rcases theorem3_descent_step_or_sum_sq_dvd hn hn4 ha_abs_pos hb_abs_pos he_abs_pos
      hab_abs (int_dvd_abs ha_even) hb_abs_odd (hforall |a| |b| hab_abs) heq_abs with
      ⟨a', b', e', ha'_pos, hb'_pos, he'_pos, he'_lt, hab', ha'_even, hb'_odd, heq'⟩ |
      ⟨m, t, hmt, hdvd⟩
    · have hlt : e'.natAbs < N := by
        rw [← hN]
        have h1 : (e'.natAbs : ℤ) = e' := Int.natAbs_of_nonneg (le_of_lt he'_pos)
        have h2 : (e.natAbs : ℤ) = |e| := by
          by_cases he : 0 ≤ e
          · rw [Int.natAbs_of_nonneg he, abs_of_nonneg he]
          · rw [Int.ofNat_natAbs_of_nonpos (le_of_not_ge he), abs_of_neg (not_le.mp he)]
        omega
      exact ih e'.natAbs hlt rfl hab' ha'_even hb'_odd (ne_of_gt ha'_pos) heq'
    · exact hforall m t hmt hdvd

/-- **Fermat Descent for Theorem 3 ($n \equiv 3 \pmod 4$)**: When $n$ and $n^2 + 4$ are prime and
$n \equiv 3 \pmod 4$, the equation $(a^2 + b^2)^2 + (n a b)^2 = e^2$ has no integer solution with
$\gcd(a, b) = 1$, $2 \mid a$, $b$ odd, and $a \ne 0$. -/
theorem no_solution_theorem3_eq_of_mod_four_eq_three {n : ℕ}
    (hn : Nat.Prime n) (hn4 : Nat.Prime (n ^ 2 + 4)) (hn_mod : n % 4 = 3)
    {a b e : ℤ} (hab : Int.gcd a b = 1) (ha_even : 2 ∣ a) (hb_odd : b % 2 = 1) (ha : a ≠ 0) :
    (a ^ 2 + b ^ 2) ^ 2 + ((n : ℤ) * a * b) ^ 2 ≠ e ^ 2 :=
  no_solution_theorem3_eq_of_forall_not_dvd hn hn4
    (fun _ _ huv ↦ not_dvd_sq_add_sq_of_prime_mod_four_eq_three hn hn_mod huv)
    e.natAbs rfl hab ha_even hb_odd ha

/-- **Sharp Repaired Theorem 3 (General Coprime Non-Divisibility Form)**: If $n$ and $n^2 + 4$
are prime, $n$ divides no sum of two coprime squares, and $P \in \mathbb{R}^2$ has side-length
$1$ equal to $n$ times the distance from $P$ to one of the four side-lines of the unit square,
then $P$ cannot have four rational distances to the vertices. -/
theorem no_four_rational_distances_of_prime_ratio_not_dvd {n : ℕ}
    (hn : Nat.Prime n) (hn4 : Nat.Prime (n ^ 2 + 4))
    (hndvd : ∀ u v : ℤ, Int.gcd u v = 1 → ¬ ((n : ℤ) ∣ u ^ 2 + v ^ 2))
    {P : EuclideanSpace ℝ (Fin 2)}
    (hratio : (n : ℝ) * |P 0| = 1 ∨ (n : ℝ) * |1 - P 0| = 1 ∨
      (n : ℝ) * |P 1| = 1 ∨ (n : ℝ) * |1 - P 1| = 1) :
    ¬ HasFourRationalVertexDistances P := by
  intro hP
  obtain ⟨a, b, _, _, e, hab, _, ha_even, hb_odd, _, _, ha_ne, _, heq⟩ :=
    exists_theorem3_descent_equation hn hn4 hP hratio
  exact no_solution_theorem3_eq_of_forall_not_dvd hn hn4 hndvd e.natAbs rfl
    hab ha_even hb_odd ha_ne heq

/-- **Sharp Repaired Theorem 3 ($n \equiv 3 \pmod 4$, Whole Plane)**: If $n$ and $n^2 + 4$ are
prime and $n \equiv 3 \pmod 4$ (e.g. $n = 3, 7, 11, 19, 23, \dots$), no point $P \in \mathbb{R}^2$
whose distance to one of the four side-lines of the unit square is $1 / n$ can have four rational
distances to the vertices of the unit square. -/
theorem no_four_rational_distances_of_prime_ratio_mod_four_eq_three {n : ℕ}
    (hn : Nat.Prime n) (hn4 : Nat.Prime (n ^ 2 + 4)) (hn_mod : n % 4 = 3)
    {P : EuclideanSpace ℝ (Fin 2)}
    (hratio : (n : ℝ) * |P 0| = 1 ∨ (n : ℝ) * |1 - P 0| = 1 ∨
      (n : ℝ) * |P 1| = 1 ∨ (n : ℝ) * |1 - P 1| = 1) :
    ¬ HasFourRationalVertexDistances P :=
  no_four_rational_distances_of_prime_ratio_not_dvd hn hn4
    (fun _ _ huv ↦ not_dvd_sq_add_sq_of_prime_mod_four_eq_three hn hn_mod huv) hratio

/-! ### Compiling Counterexamples for Theorem 3's Proof Gaps (`README.md#formalization-notes`) -/

/-- **Counterexample 1 to Theorem 3's Descent Equation ($n = 5$)**: Both $n = 5$ and
$n^2 + 4 = 29$ are prime, yet $(a, b, e) = (4, 3, 65)$ is a nontrivial coprime solution with
$2 \mid a$ and $b$ odd to $(a^2 + b^2)^2 + (n a b)^2 = e^2$. -/
theorem errata_theorem3_descent_eq_counterexample_5 :
    Nat.Prime 5 ∧ Nat.Prime (5 ^ 2 + 4) ∧ 2 ∣ (4 : ℤ) ∧ (3 : ℤ) % 2 = 1 ∧
      Int.gcd 4 3 = 1 ∧ (4 ^ 2 + 3 ^ 2 : ℤ) ^ 2 + (5 * 4 * 3 : ℤ) ^ 2 = 65 ^ 2 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by norm_num⟩

/-- **Counterexample 2 to Theorem 3's Unconditional Descent ($n = 5$, $5 \nmid a^2 + b^2$)**:
Even when $n \nmid a^2 + b^2$, the triple $(a, b, e) = (312, 35, 112681)$ satisfies
$\gcd(a, b) = 1$, $2 \mid a$, $b$ odd, $5 \nmid 312^2 + 35^2$, and
$(312^2 + 35^2)^2 + (5 \cdot 312 \cdot 35)^2 = 112681^2$, descending in one step to $(4, 3, 65)$. -/
theorem errata_theorem3_descent_eq_coprime_not_dvd_5 :
    Nat.Prime 5 ∧ Nat.Prime (5 ^ 2 + 4) ∧ 2 ∣ (312 : ℤ) ∧ (35 : ℤ) % 2 = 1 ∧
      Int.gcd 312 35 = 1 ∧ ¬ ((5 : ℤ) ∣ 312 ^ 2 + 35 ^ 2) ∧
      (312 ^ 2 + 35 ^ 2 : ℤ) ^ 2 + (5 * 312 * 35 : ℤ) ^ 2 = 112681 ^ 2 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by norm_num⟩

/-- **Geometric Realization of the $n = 5$ Counterexample in $[0, 1]^2$**: The interior point
$P = (1/5, 391/600) \in [0, 1]^2$ has side-to-distance ratio $5$ to $x = 0$ and rational
distances $409/600$ and $241/600$ to $(0, 0)$ and $(0, 1)$ respectively. -/
theorem errata_theorem3_unit_square_two_rational_distances_5 :
    planePoint (1 / 5) (391 / 600) ∈ unitSquareSet ∧
      (5 : ℝ) * |planePoint (1 / 5) (391 / 600) 0| = 1 ∧
      dist (planePoint (1 / 5) (391 / 600)) (squareVertex₀₀ 1) = ((409 / 600 : ℚ) : ℝ) ∧
      dist (planePoint (1 / 5) (391 / 600)) (squareVertex₀₁ 1) = ((241 / 600 : ℚ) : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mem_unitSquareSet_iff, planePoint_apply_zero, planePoint_apply_one]
    norm_num
  · simp only [planePoint_apply_zero]
    norm_num
  · have hsq : dist (planePoint (1 / 5) (391 / 600)) (squareVertex₀₀ 1) ^ 2 =
        (((409 / 600 : ℚ) : ℝ)) ^ 2 := by
      rw [dist_sq_eq]
      simp only [planePoint_apply_zero, planePoint_apply_one,
        squareVertex₀₀_apply_zero, squareVertex₀₀_apply_one]
      norm_num
    have hnn : 0 ≤ dist (planePoint (1 / 5) (391 / 600)) (squareVertex₀₀ 1) := dist_nonneg
    norm_num at hsq ⊢
    nlinarith
  · have hsq : dist (planePoint (1 / 5) (391 / 600)) (squareVertex₀₁ 1) ^ 2 =
        (((241 / 600 : ℚ) : ℝ)) ^ 2 := by
      rw [dist_sq_eq]
      simp only [planePoint_apply_zero, planePoint_apply_one,
        squareVertex₀₁_apply_zero, squareVertex₀₁_apply_one]
      norm_num
    have hnn : 0 ≤ dist (planePoint (1 / 5) (391 / 600)) (squareVertex₀₁ 1) := dist_nonneg
    norm_num at hsq ⊢
    nlinarith

/-- **Counterexample 3 to Theorem 3's Divisor Claim ($k = 1 \ne n^2 + 4$)**: For $n = 5$
($n^2 + 4 = 29$), the coprime pair $(c, d) = (1, 0)$ with $(a, b) = (1, 2)$ satisfies
$(n^2 + 4) c^2 = k (n^2 a^2 + b^2)$ and $(n^2 + 4) d^2 = k (b^2 - 4 a^2)$ with $k = 1 \ne 29$. -/
theorem errata_theorem3_divisor_k_eq_one_counterexample :
    Nat.Prime 5 ∧ Nat.Prime (5 ^ 2 + 4) ∧ Int.gcd 1 0 = 1 ∧
      (5 ^ 2 + 4 : ℤ) * 1 ^ 2 = 1 * (5 ^ 2 * 1 ^ 2 + 2 ^ 2) ∧
      (5 ^ 2 + 4 : ℤ) * 0 ^ 2 = 1 * (2 ^ 2 - 4 * 1 ^ 2) ∧
      (1 : ℤ) ≠ 5 ^ 2 + 4 := by
  refine ⟨by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

/-! ### Remarks 1 and 2 -/

/-- **Remark 2 Parameter Family**: For $m \ge 1$, the point
$P_m = \left(\frac{2m + 1}{2m(m + 1)}, 0\right)$ lies on the bottom edge of the unit square
$[0, 1]^2$ and is obtained by extending the shorter leg $2m + 1$ of the primitive Pythagorean
triangle $(2m + 1, 2m(m + 1), 2m^2 + 2m + 1)$ to length $2m(m + 1)$ and rescaling by
$1 / (2m(m + 1))$. -/
noncomputable def remark2UnitSquarePoint (m : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  planePoint ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) * ((m : ℝ) + 1))) 0

theorem remark2UnitSquarePoint_def (m : ℕ) :
    remark2UnitSquarePoint m =
      planePoint ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) * ((m : ℝ) + 1))) 0 := rfl

@[simp] theorem remark2UnitSquarePoint_apply_zero (m : ℕ) :
    remark2UnitSquarePoint m 0 = (2 * (m : ℝ) + 1) / (2 * (m : ℝ) * ((m : ℝ) + 1)) := rfl

@[simp] theorem remark2UnitSquarePoint_apply_one (m : ℕ) :
    remark2UnitSquarePoint m 1 = 0 := rfl

/-- For every $m \ge 1$, `remark2UnitSquarePoint m` belongs to the unit square $[0, 1]^2$. -/
theorem remark2UnitSquarePoint_mem_unitSquareSet (m : ℕ) (hm : 1 ≤ m) :
    remark2UnitSquarePoint m ∈ unitSquareSet := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hden_pos : (0 : ℝ) < 2 * (m : ℝ) * ((m : ℝ) + 1) := by positivity
  simp only [mem_unitSquareSet_iff, remark2UnitSquarePoint_apply_zero,
    remark2UnitSquarePoint_apply_one]
  refine ⟨by positivity, ?_, le_rfl, zero_le_one⟩
  rw [div_le_one hden_pos]
  nlinarith

/-- **Remark 2 Rational Distances**: For every $m \ge 1$, `remark2UnitSquarePoint m` has rational
Euclidean distances $\frac{2m + 1}{2m(m + 1)}$, $\frac{2m^2 - 1}{2m(m + 1)}$, and
$\frac{2m^2 + 2m + 1}{2m(m + 1)}$ to the three vertices $(0, 0)$, $(1, 0)$, and $(0, 1)$ of the
unit square. -/
theorem remark2UnitSquarePoint_three_rational_distances (m : ℕ) (hm : 1 ≤ m) :
    dist (remark2UnitSquarePoint m) (squareVertex₀₀ 1) =
      (((2 * (m : ℚ) + 1) / (2 * (m : ℚ) * ((m : ℚ) + 1)) : ℚ) : ℝ) ∧
    dist (remark2UnitSquarePoint m) (squareVertex₁₀ 1) =
      (((2 * (m : ℚ) ^ 2 - 1) / (2 * (m : ℚ) * ((m : ℚ) + 1)) : ℚ) : ℝ) ∧
    dist (remark2UnitSquarePoint m) (squareVertex₀₁ 1) =
      (((2 * (m : ℚ) ^ 2 + 2 * (m : ℚ) + 1) / (2 * (m : ℚ) * ((m : ℚ) + 1)) : ℚ) : ℝ) := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hden_ne : (2 * (m : ℝ) * ((m : ℝ) + 1)) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have hq : (((2 * (m : ℚ) + 1) / (2 * (m : ℚ) * ((m : ℚ) + 1)) : ℚ) : ℝ) =
        (2 * (m : ℝ) + 1) / (2 * (m : ℝ) * ((m : ℝ) + 1)) := by push_cast; rfl
    rw [hq]
    have hsq : dist (remark2UnitSquarePoint m) (squareVertex₀₀ 1) ^ 2 =
        ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) * ((m : ℝ) + 1))) ^ 2 := by
      rw [dist_sq_eq]
      simp only [remark2UnitSquarePoint_apply_zero, remark2UnitSquarePoint_apply_one,
        squareVertex₀₀_apply_zero, squareVertex₀₀_apply_one]
      ring
    have hnn1 : 0 ≤ dist (remark2UnitSquarePoint m) (squareVertex₀₀ 1) := dist_nonneg
    have hnn2 : 0 ≤ (2 * (m : ℝ) + 1) / (2 * (m : ℝ) * ((m : ℝ) + 1)) := by positivity
    nlinarith
  · have hq : (((2 * (m : ℚ) ^ 2 - 1) / (2 * (m : ℚ) * ((m : ℚ) + 1)) : ℚ) : ℝ) =
        (2 * (m : ℝ) ^ 2 - 1) / (2 * (m : ℝ) * ((m : ℝ) + 1)) := by push_cast; rfl
    rw [hq]
    have hsq : dist (remark2UnitSquarePoint m) (squareVertex₁₀ 1) ^ 2 =
        ((2 * (m : ℝ) ^ 2 - 1) / (2 * (m : ℝ) * ((m : ℝ) + 1))) ^ 2 := by
      rw [dist_sq_eq]
      simp only [remark2UnitSquarePoint_apply_zero, remark2UnitSquarePoint_apply_one,
        squareVertex₁₀_apply_zero, squareVertex₁₀_apply_one]
      field_simp [hden_ne]
      ring
    have hnn1 : 0 ≤ dist (remark2UnitSquarePoint m) (squareVertex₁₀ 1) := dist_nonneg
    have hnum_nn : 0 ≤ 2 * (m : ℝ) ^ 2 - 1 := by nlinarith
    have hden_nn : 0 ≤ 2 * (m : ℝ) * ((m : ℝ) + 1) := by positivity
    have hnn2 : 0 ≤ (2 * (m : ℝ) ^ 2 - 1) / (2 * (m : ℝ) * ((m : ℝ) + 1)) :=
      div_nonneg hnum_nn hden_nn
    nlinarith
  · have hq : (((2 * (m : ℚ) ^ 2 + 2 * (m : ℚ) + 1) / (2 * (m : ℚ) * ((m : ℚ) + 1)) : ℚ) : ℝ) =
        (2 * (m : ℝ) ^ 2 + 2 * (m : ℝ) + 1) / (2 * (m : ℝ) * ((m : ℝ) + 1)) := by push_cast; rfl
    rw [hq]
    have hsq : dist (remark2UnitSquarePoint m) (squareVertex₀₁ 1) ^ 2 =
        ((2 * (m : ℝ) ^ 2 + 2 * (m : ℝ) + 1) / (2 * (m : ℝ) * ((m : ℝ) + 1))) ^ 2 := by
      rw [dist_sq_eq]
      simp only [remark2UnitSquarePoint_apply_zero, remark2UnitSquarePoint_apply_one,
        squareVertex₀₁_apply_zero, squareVertex₀₁_apply_one]
      field_simp [hden_ne]
      ring
    have hnn1 : 0 ≤ dist (remark2UnitSquarePoint m) (squareVertex₀₁ 1) := dist_nonneg
    have hnn2 : 0 ≤ (2 * (m : ℝ) ^ 2 + 2 * (m : ℝ) + 1) / (2 * (m : ℝ) * ((m : ℝ) + 1)) := by
      positivity
    nlinarith

/-- **Remark 2 Infinitude**: There are infinitely many distinct points in the unit square
$[0, 1]^2$ having three rational distances to the vertices of the unit square. -/
theorem remark2_infinite_points_with_three_rational_distances :
    (Set.range (fun m : ℕ ↦ remark2UnitSquarePoint (m + 1))).Infinite := by
  apply Set.infinite_range_of_injective
  intro m₁ m₂ h
  have h0 : remark2UnitSquarePoint (m₁ + 1) 0 = remark2UnitSquarePoint (m₂ + 1) 0 :=
    congrArg (fun P ↦ P 0) h
  simp only [remark2UnitSquarePoint_apply_zero, Nat.cast_add, Nat.cast_one] at h0
  set x₁ : ℝ := (m₁ : ℝ) + 1
  set x₂ : ℝ := (m₂ : ℝ) + 1
  have hx₁ : (1 : ℝ) ≤ x₁ := by dsimp [x₁]; linarith [Nat.cast_nonneg (α := ℝ) m₁]
  have hx₂ : (1 : ℝ) ≤ x₂ := by dsimp [x₂]; linarith [Nat.cast_nonneg (α := ℝ) m₂]
  have hd₁ : 2 * x₁ * (x₁ + 1) ≠ 0 := by positivity
  have hd₂ : 2 * x₂ * (x₂ + 1) ≠ 0 := by positivity
  rw [div_eq_div_iff hd₁ hd₂] at h0
  have hfac : 2 * (x₁ - x₂) * (2 * x₁ * x₂ + x₁ + x₂ + 1) = 0 := by linarith
  have hpos : 0 < 2 * x₁ * x₂ + x₁ + x₂ + 1 := by nlinarith
  have hx_eq : x₁ = x₂ := by
    rcases mul_eq_zero.mp hfac with hlin | hquad
    · linarith
    · linarith
  have hm_eq : (m₁ : ℝ) = (m₂ : ℝ) := by dsimp [x₁, x₂] at hx_eq; linarith
  exact Nat.cast_injective hm_eq

end Papers.arxiv_2105_05250
