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
public import Papers.arxiv_2105_05250.Preliminaries

import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 3 Reduction: Side-Length Equal to a Prime Multiple of Side Distance

Reduction of the geometric problem in Theorem 3 of Yang Ji's paper *Several special cases of a
square problem* (`arXiv:2105.05250v1`) to the Diophantine descent equation
$(a^2 + b^2)^2 + (n a b)^2 = e^2$:

If $n$ and $n^2 + 4$ are prime, $P \in \mathbb{R}^2$ has four rational distances to the vertices of
the unit square $[0, 1]^2$, and $1$ equals $n$ times the distance from $P$ to one of the four
side-lines, then there exist integers $a, b, c, d, e$ with $\gcd(a, b) = \gcd(c, d) = 1$,
$2 \mid a$, $b, c, d$ odd, $a \ne 0$, $2 n a b c d = (a^2 + b^2)(c^2 - d^2)$, and
$(a^2 + b^2)^2 + (n a b)^2 = e^2$.

## Main declarations

* `Papers.arxiv_2105_05250.exists_theorem3_descent_equation`.

## Source correspondence
* `Several_special_cases_of_a_square_problem_revised_version.tex`: Section 1 prime-ratio setup
  (lines 55–57) and Theorem 3 reduction (lines 220–230).

## Formalization Notes
* See `README.md#formalization-notes` and `Papers/arxiv_2105_05250/Theorem3AndRemarks.lean`
  for the subsequent Fermat descent analysis, sharp $n \equiv 3 \pmod 4$ repair, and compiling
  counterexamples at $n = 5$.
-/

@[expose] public section

namespace Papers.arxiv_2105_05250

private lemma int_dvd_abs {d x : ℤ} (h : d ∣ x) : d ∣ |x| := by
  by_cases hx : 0 ≤ x
  · rwa [abs_of_nonneg hx]
  · rw [abs_of_neg (not_le.mp hx)]
    exact dvd_neg.mpr h

private lemma int_abs_emod_two_eq_one {x : ℤ} (hx : x % 2 = 1) : |x| % 2 = 1 := by
  by_cases hnn : 0 ≤ x
  · rwa [abs_of_nonneg hnn]
  · rw [abs_of_neg (not_le.mp hnn)]
    omega

private lemma int_gcd_neg_left (x y : ℤ) : Int.gcd (-x) y = Int.gcd x y := by
  simp [Int.gcd]

private lemma odd_of_prime_and_sq_add_four_prime {n : ℕ}
    (hn : Nat.Prime n) (hn4 : Nat.Prime (n ^ 2 + 4)) :
    (n : ℤ) % 2 = 1 := by
  rcases hn.eq_two_or_odd with rfl | hodd
  · exfalso
    revert hn4
    decide
  · omega

private lemma pythagorean_even_odd_params_red {x y r : ℤ}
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

private lemma abs_coord_ratio_eq {x z : ℤ} {n : ℕ} (hz : 0 < z)
    (hr : (n : ℝ) * |(x : ℝ) / (z : ℝ)| = 1) :
    (n : ℤ) * |x| = z := by
  have hzR : (0 : ℝ) < (z : ℝ) := Int.cast_pos.mpr hz
  have hzR_ne : (z : ℝ) ≠ 0 := ne_of_gt hzR
  have habs : |(x : ℝ) / (z : ℝ)| = |(x : ℝ)| / (z : ℝ) := by
    rw [abs_div, abs_of_pos hzR]
  rw [habs] at hr
  have hR : (((n : ℤ) * |x| : ℤ) : ℝ) = (z : ℝ) := by
    push_cast
    calc (n : ℝ) * |(x : ℝ)| = ((n : ℝ) * (|(x : ℝ)| / (z : ℝ))) * (z : ℝ) := by
          field_simp [hzR_ne]
      _ = 1 * (z : ℝ) := by rw [hr]
      _ = (z : ℝ) := one_mul _
  exact Int.cast_injective (α := ℝ) hR

/-- **Theorem 3 Reduction**: If $n$ and $n^2 + 4$ are prime, $P \in \mathbb{R}^2$ has four
rational distances to the vertices of the unit square, and $1$ equals $n$ times the distance
from $P$ to one of the four side-lines, then there exist integers $a, b, c, d, e$ with
$\gcd(a, b) = 1$, $\gcd(c, d) = 1$, $2 \mid a$, $b, c, d$ odd, $a \ne 0$,
$2 n a b c d = (a^2 + b^2)(c^2 - d^2)$, and $(a^2 + b^2)^2 + (n a b)^2 = e^2$. -/
theorem exists_theorem3_descent_equation {n : ℕ} (hn : Nat.Prime n)
    (hn4 : Nat.Prime (n ^ 2 + 4)) {P : EuclideanSpace ℝ (Fin 2)}
    (hP : HasFourRationalVertexDistances P)
    (hratio : (n : ℝ) * |P 0| = 1 ∨ (n : ℝ) * |1 - P 0| = 1 ∨
      (n : ℝ) * |P 1| = 1 ∨ (n : ℝ) * |1 - P 1| = 1) :
    ∃ a b c d e : ℤ,
      Int.gcd a b = 1 ∧ Int.gcd c d = 1 ∧
      2 ∣ a ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ d % 2 = 1 ∧ a ≠ 0 ∧
      2 * (n : ℤ) * a * b * c * d = (a ^ 2 + b ^ 2) * (c ^ 2 - d ^ 2) ∧
      (a ^ 2 + b ^ 2) ^ 2 + ((n : ℤ) * a * b) ^ 2 = e ^ 2 := by
  have hn_odd : (n : ℤ) % 2 = 1 := odd_of_prime_and_sq_add_four_prime hn hn4
  obtain ⟨x₀, y₀, z, hprim₀, hx₀P, hy₀P⟩ := exists_primitive_integral_square_of_rational hP
  have hzR_ne : (z : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hprim₀.1)
  have hnorm : ∃ x y : ℤ, IsPrimitiveIntegralSquareSolution x y z ∧ (n : ℤ) * |x| = z := by
    rcases hratio with h1 | h2 | h3 | h4
    · rw [hx₀P] at h1
      exact ⟨x₀, y₀, hprim₀, abs_coord_ratio_eq hprim₀.1 h1⟩
    · have h1x : 1 - P 0 = ((z - x₀ : ℤ) : ℝ) / (z : ℝ) := by
        rw [hx₀P]; push_cast; field_simp [hzR_ne]
      rw [h1x] at h2
      exact ⟨z - x₀, y₀, hprim₀.reflect_fst, abs_coord_ratio_eq hprim₀.1 h2⟩
    · rw [hy₀P] at h3
      exact ⟨y₀, x₀, hprim₀.swap, abs_coord_ratio_eq hprim₀.1 h3⟩
    · have h1y : 1 - P 1 = ((z - y₀ : ℤ) : ℝ) / (z : ℝ) := by
        rw [hy₀P]; push_cast; field_simp [hzR_ne]
      rw [h1y] at h4
      exact ⟨z - y₀, x₀, hprim₀.reflect_snd.swap, abs_coord_ratio_eq hprim₀.1 h4⟩
  obtain ⟨x, y, hprim, hz_nx⟩ := hnorm
  obtain ⟨hz_even, hxy_opp⟩ := hprim.even_z_and_opposite_parity
  have hx_even : x % 2 = 0 := by
    obtain ⟨kz, hkz⟩ := hz_even
    obtain ⟨kn, hkn⟩ : ∃ k, (n : ℤ) = 2 * k + 1 := ⟨(n : ℤ) / 2, by omega⟩
    rw [hkn, hkz] at hz_nx
    rcases Int.emod_two_eq_zero_or_one x with hx0 | hx1
    · exact hx0
    · exfalso
      have habs1 : |x| % 2 = 1 := int_abs_emod_two_eq_one hx1
      obtain ⟨kx, hkx⟩ : ∃ k, |x| = 2 * k + 1 := ⟨|x| / 2, by omega⟩
      rw [hkx] at hz_nx
      have hid : (2 * kn + 1) * (2 * kx + 1) = 2 * (2 * kn * kx + kn + kx) + 1 := by ring
      omega
  have hy_odd : y % 2 = 1 := by
    rcases hxy_opp with ⟨_, hy1⟩ | ⟨hx1, _⟩
    · exact hy1
    · omega
  have hxy : Int.gcd x y = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← hprim.2.1]
    have hg_x : (Int.gcd x y : ℤ) ∣ x := Int.gcd_dvd_left x y
    have hg_y : (Int.gcd x y : ℤ) ∣ y := Int.gcd_dvd_right x y
    have hg_z : (Int.gcd x y : ℤ) ∣ z :=
      hz_nx ▸ dvd_mul_of_dvd_right (int_dvd_abs hg_x) (n : ℤ)
    exact Int.dvd_gcd hg_x (Int.ofNat_dvd.mpr (Int.dvd_gcd hg_y hg_z))
  have hxzy : Int.gcd x (z - y) = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← hprim.2.1]
    have hg_x : (Int.gcd x (z - y) : ℤ) ∣ x := Int.gcd_dvd_left x (z - y)
    have hg_zy : (Int.gcd x (z - y) : ℤ) ∣ z - y := Int.gcd_dvd_right x (z - y)
    have hg_z : (Int.gcd x (z - y) : ℤ) ∣ z :=
      hz_nx ▸ dvd_mul_of_dvd_right (int_dvd_abs hg_x) (n : ℤ)
    have hg_y : (Int.gcd x (z - y) : ℤ) ∣ y := by
      have hsub := dvd_sub hg_z hg_zy
      rwa [sub_sub_cancel] at hsub
    exact Int.dvd_gcd hg_x (Int.ofNat_dvd.mpr (Int.dvd_gcd hg_y hg_z))
  have hz4 : (4 : ℤ) ∣ z := by
    obtain ⟨r₁, hr₁⟩ := hprim.2.2.1
    have hpyth : PythagoreanTriple x y r₁ := by
      change x * x + y * y = r₁ * r₁; linear_combination hr₁
    obtain ⟨u, v, _, huv_par, hx_uv, _⟩ := pythagorean_even_odd_params_red hpyth hxy hy_odd
    have hx4 : (4 : ℤ) ∣ x := by
      rcases huv_par with ⟨hu0, _⟩ | ⟨_, hv0⟩
      · obtain ⟨ku, rfl⟩ : ∃ k, u = 2 * k := ⟨u / 2, by omega⟩
        exact ⟨ku * v, by rw [hx_uv]; ring⟩
      · obtain ⟨kv, rfl⟩ : ∃ k, v = 2 * k := ⟨v / 2, by omega⟩
        exact ⟨u * kv, by rw [hx_uv]; ring⟩
    rw [← hz_nx]
    exact dvd_mul_of_dvd_right (int_dvd_abs hx4) (n : ℤ)
  obtain ⟨a₀, b₀, c₀, d₀, hab₀, hcd₀, hab_par, hc₀_odd, hd₀_odd, hx_eq, _, _, hz_eq⟩ :=
    exists_abcd_of_primitive_integral_square hprim hxy hxzy hx_even hy_odd hz4
  let c₁ : ℤ := if 0 ≤ x then c₀ else -c₀
  have hc₁_sq : c₁ ^ 2 = c₀ ^ 2 := by
    by_cases hx_nn : 0 ≤ x <;> simp [c₁, hx_nn]
  have hrel₁ : 2 * (n : ℤ) * a₀ * b₀ * c₁ * d₀ = (a₀ ^ 2 + b₀ ^ 2) * (c₁ ^ 2 - d₀ ^ 2) := by
    by_cases hx_nn : 0 ≤ x
    · simp only [c₁, hx_nn, ↓reduceIte]
      have habs : |x| = x := abs_of_nonneg hx_nn
      calc 2 * (n : ℤ) * a₀ * b₀ * c₀ * d₀
          = (n : ℤ) * (2 * a₀ * b₀ * c₀ * d₀) := by ring
        _ = (n : ℤ) * x := by rw [← hx_eq]
        _ = (n : ℤ) * |x| := by rw [habs]
        _ = z := hz_nx
        _ = (a₀ ^ 2 + b₀ ^ 2) * (c₀ ^ 2 - d₀ ^ 2) := hz_eq
    · simp only [c₁, hx_nn, ↓reduceIte]
      have habs : |x| = -x := abs_of_neg (not_le.mp hx_nn)
      calc 2 * (n : ℤ) * a₀ * b₀ * (-c₀) * d₀
          = -((n : ℤ) * (2 * a₀ * b₀ * c₀ * d₀)) := by ring
        _ = -((n : ℤ) * x) := by rw [← hx_eq]
        _ = (n : ℤ) * |x| := by rw [habs]; ring
        _ = z := hz_nx
        _ = (a₀ ^ 2 + b₀ ^ 2) * ((-c₀) ^ 2 - d₀ ^ 2) := by rw [hz_eq]; ring
  have hc₁_odd : c₁ % 2 = 1 := by
    by_cases hx_nn : 0 ≤ x
    · simp only [c₁, hx_nn, ↓reduceIte]; exact hc₀_odd
    · simp only [c₁, hx_nn, ↓reduceIte]; omega
  have hc₁d₀ : Int.gcd c₁ d₀ = 1 := by
    by_cases hx_nn : 0 ≤ x
    · simp only [c₁, hx_nn, ↓reduceIte]; exact hcd₀
    · simp only [c₁, hx_nn, ↓reduceIte, int_gcd_neg_left]; exact hcd₀
  have hnorm_abcd :
      ∃ a b c d : ℤ,
        Int.gcd a b = 1 ∧ Int.gcd c d = 1 ∧
        2 ∣ a ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ d % 2 = 1 ∧ a ≠ 0 ∧
        2 * (n : ℤ) * a * b * c * d = (a ^ 2 + b ^ 2) * (c ^ 2 - d ^ 2) := by
    rcases hab_par with ⟨ha0, hb1⟩ | ⟨ha1, hb0⟩
    · have ha_ne : a₀ ≠ 0 := by
        intro ha_z
        have hz0 : z = 0 := by
          calc z = (a₀ ^ 2 + b₀ ^ 2) * (c₁ ^ 2 - d₀ ^ 2) := by rw [hz_eq, hc₁_sq]
            _ = 2 * (n : ℤ) * a₀ * b₀ * c₁ * d₀ := hrel₁.symm
            _ = 0 := by rw [ha_z]; ring
        linarith [hprim.1]
      exact ⟨a₀, b₀, c₁, d₀, hab₀, hc₁d₀, Int.dvd_of_emod_eq_zero ha0, hb1,
        hc₁_odd, hd₀_odd, ha_ne, hrel₁⟩
    · have hb_ne : b₀ ≠ 0 := by
        intro hb_z
        have hz0 : z = 0 := by
          calc z = (a₀ ^ 2 + b₀ ^ 2) * (c₁ ^ 2 - d₀ ^ 2) := by rw [hz_eq, hc₁_sq]
            _ = 2 * (n : ℤ) * a₀ * b₀ * c₁ * d₀ := hrel₁.symm
            _ = 0 := by rw [hb_z]; ring
        linarith [hprim.1]
      refine ⟨b₀, a₀, c₁, d₀, by rw [Int.gcd_comm]; exact hab₀,
        hc₁d₀, Int.dvd_of_emod_eq_zero hb0, ha1,
        hc₁_odd, hd₀_odd, hb_ne, ?_⟩
      calc 2 * (n : ℤ) * b₀ * a₀ * c₁ * d₀
          = 2 * (n : ℤ) * a₀ * b₀ * c₁ * d₀ := by ring
        _ = (a₀ ^ 2 + b₀ ^ 2) * (c₁ ^ 2 - d₀ ^ 2) := hrel₁
        _ = (b₀ ^ 2 + a₀ ^ 2) * (c₁ ^ 2 - d₀ ^ 2) := by ring
  obtain ⟨a, b, c, d, hab, hcd, ha_even, hb_odd, hc_odd, hd_odd, ha_ne, hrel⟩ := hnorm_abcd
  set A : ℤ := a ^ 2 + b ^ 2
  set B : ℤ := (n : ℤ) * a * b
  have hd_ne : d ≠ 0 := by omega
  have hd_dvd_A : d ∣ A := by
    have hd_dvd_prod : d ∣ A * (c ^ 2 - d ^ 2) := by
      rw [← hrel]
      exact ⟨2 * B * c, by dsimp [B]; ring⟩
    have hcop_d : IsCoprime d (c ^ 2 - d ^ 2) := by
      have hdc : IsCoprime d (c ^ 2) :=
        ((Int.isCoprime_iff_gcd_eq_one.mpr hcd).symm).pow_right
      have hsub : c ^ 2 + d * (-d) = c ^ 2 - d ^ 2 := by ring
      rw [← hsub]
      exact hdc.add_mul_left_right (-d)
    exact hcop_d.dvd_of_dvd_mul_right hd_dvd_prod
  obtain ⟨q, hq⟩ := hd_dvd_A
  refine ⟨a, b, c, d, q * c - B, hab, hcd, ha_even, hb_odd, hc_odd, hd_odd, ha_ne, hrel, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hd_ne)
  calc d ^ 2 * (A ^ 2 + B ^ 2)
      = (A * c - B * d) ^ 2 - A * (A * c ^ 2 - 2 * B * c * d - A * d ^ 2) := by ring
    _ = (A * c - B * d) ^ 2 := by
          have h0 : A * c ^ 2 - 2 * B * c * d - A * d ^ 2 = 0 := by
            dsimp [B] at hrel ⊢; linarith
          rw [h0, mul_zero, sub_zero]
    _ = ((d * q) * c - B * d) ^ 2 := by rw [hq]
    _ = d ^ 2 * (q * c - B) ^ 2 := by ring

end Papers.arxiv_2105_05250
