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

public import Papers.arxiv_2105_05250.Preliminaries

import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Theorem 2: Non-existence of Rational-Distance Points on the Midlines

Formalization of Section 1 (midline parity), Theorem 2, and Remark 1 (whole-plane extension for
midlines) of Yang Ji's paper *Several special cases of a square problem* (`arXiv:2105.05250v1`):
1. **Midline Divisibility by 4 (`four_dvd_z_of_midline`)**: In any primitive integer square
   solution $(x, y, z)$ with $z = 2x$, we must have $4 \mid z$, $x$ even, and $y$ odd.
2. **Fermat's Infinite Descent (`no_solution_sq_add_sq_sq_add_two_mul_sq`)**: The Diophantine
   equation $(a^2 + b^2)^2 + (2ab)^2 = e^2$ has no integer solution with $\gcd(a, b) = 1$,
   $a \neq 0$, and $b \neq 0$.
3. **Theorem 2 (`no_four_rational_distances_on_midlines`,
   `no_four_rational_distances_on_unit_square_midlines`)**: No point $P \in \mathbb{R}^2$ on
   either midline $P_0 = \tfrac{1}{2}$ or $P_1 = \tfrac{1}{2}$ (in particular, on the midlines of
   the unit square $[0, 1]^2$) has four rational distances to the vertices of the unit square.

## Main declarations

* `Papers.arxiv_2105_05250.four_dvd_z_of_midline`.
* `Papers.arxiv_2105_05250.exists_midline_descent_equation`.
* `Papers.arxiv_2105_05250.no_solution_sq_add_sq_sq_add_two_mul_sq`.
* `Papers.arxiv_2105_05250.no_four_rational_distances_on_midlines`.
* `Papers.arxiv_2105_05250.no_four_rational_distances_on_unit_square_midlines`.

## Source correspondence
* `Several_special_cases_of_a_square_problem_revised_version.tex`: Section 1 midline parity
  (line 53), Theorem 2 and proof (lines 174–218), and Remark 1 whole-plane extension (line 263).

## Formalization Notes
None in this module; see `README.md#formalization-notes` for Theorem 3 proof notes.
-/

@[expose] public section

namespace Papers.arxiv_2105_05250

/-! ### Section 1: Midline Parity and Divisibility by 4 -/

private lemma four_dvd_even_leg_of_primitive_pyth (u v r : ℤ)
    (hsq : u ^ 2 + v ^ 2 = r ^ 2) (hgcd : Int.gcd u v = 1) (hv_odd : v % 2 = 1) :
    (4 : ℤ) ∣ u := by
  have hpyth : PythagoreanTriple u v r := by
    change u * u + v * v = r * r
    linear_combination hsq
  obtain ⟨m, n, huv, _, _, hmn_par⟩ :=
    PythagoreanTriple.coprime_classification.mp ⟨hpyth, hgcd⟩
  rcases huv with ⟨_, hv_eq⟩ | ⟨hu_eq, _⟩
  · exfalso
    rw [hv_eq, mul_assoc, Int.mul_emod_right] at hv_odd
    exact zero_ne_one hv_odd
  · rw [hu_eq]
    rcases hmn_par with ⟨hm0, _⟩ | ⟨_, hn0⟩
    · obtain ⟨km, rfl⟩ := Int.dvd_of_emod_eq_zero hm0
      exact ⟨km * n, by ring⟩
    · obtain ⟨kn, rfl⟩ := Int.dvd_of_emod_eq_zero hn0
      exact ⟨m * kn, by ring⟩

private lemma gcd_fst_snd_eq_one_of_midline {x y z : ℤ}
    (hgcd : Int.gcd x (Int.gcd y z) = 1) (hz : z = 2 * x) :
    Int.gcd x y = 1 ∧ Int.gcd x (z - y) = 1 := by
  refine ⟨?_, ?_⟩
  · apply Nat.eq_one_of_dvd_one
    rw [← hgcd]
    have hd_x : (Int.gcd x y : ℤ) ∣ x := Int.gcd_dvd_left x y
    have hd_y : (Int.gcd x y : ℤ) ∣ y := Int.gcd_dvd_right x y
    have hd_z : (Int.gcd x y : ℤ) ∣ z := by
      have h2x : (Int.gcd x y : ℤ) ∣ 2 * x := dvd_mul_of_dvd_right hd_x 2
      rwa [← hz] at h2x
    exact Int.dvd_gcd hd_x (Int.ofNat_dvd.mpr (Int.dvd_gcd hd_y hd_z))
  · apply Nat.eq_one_of_dvd_one
    rw [← hgcd]
    have hd_x : (Int.gcd x (z - y) : ℤ) ∣ x := Int.gcd_dvd_left x (z - y)
    have hd_zy : (Int.gcd x (z - y) : ℤ) ∣ z - y := Int.gcd_dvd_right x (z - y)
    have hd_z : (Int.gcd x (z - y) : ℤ) ∣ z := by
      have h2x : (Int.gcd x (z - y) : ℤ) ∣ 2 * x := dvd_mul_of_dvd_right hd_x 2
      rwa [← hz] at h2x
    have hd_y : (Int.gcd x (z - y) : ℤ) ∣ y := by
      have hsub := dvd_sub hd_z hd_zy
      rwa [sub_sub_cancel] at hsub
    exact Int.dvd_gcd hd_x (Int.ofNat_dvd.mpr (Int.dvd_gcd hd_y hd_z))

/-- **Section 1 Midline Divisibility by 4**: In any primitive integer square solution
$(x, y, z)$ lying on the midline $z = 2x$, the side-length $z$ is divisible by $4$, $x$ is even,
and $y$ is odd. -/
theorem four_dvd_z_of_midline {x y z : ℤ}
    (h : IsPrimitiveIntegralSquareSolution x y z) (hz : z = 2 * x) :
    (4 : ℤ) ∣ z ∧ x % 2 = 0 ∧ y % 2 = 1 := by
  obtain ⟨_, hpar⟩ := h.even_z_and_opposite_parity
  rcases hpar with ⟨hx0, hy1⟩ | ⟨hx1, hy0⟩
  · refine ⟨?_, hx0, hy1⟩
    obtain ⟨kx, rfl⟩ := Int.dvd_of_emod_eq_zero hx0
    exact ⟨kx, by omega⟩
  · exfalso
    obtain ⟨hxy, hxzy⟩ := gcd_fst_snd_eq_one_of_midline h.2.1 hz
    rcases h.2.2 with ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩, _, _⟩
    have hy4 : (4 : ℤ) ∣ y :=
      four_dvd_even_leg_of_primitive_pyth y x r₁ (by linear_combination hr₁)
        (by rw [Int.gcd_comm]; exact hxy) hx1
    have hzy4 : (4 : ℤ) ∣ z - y :=
      four_dvd_even_leg_of_primitive_pyth (z - y) x r₂ (by linear_combination hr₂)
        (by rw [Int.gcd_comm]; exact hxzy) hx1
    have hz4 : (4 : ℤ) ∣ z := by
      have hsum := dvd_add hy4 hzy4
      rwa [add_sub_cancel] at hsum
    omega

/-- **Theorem 2 Diophantine Reduction**: Any primitive integer square solution $(x, y, z)$ with
$z = 2x$ produces coprime nonzero integers $a, b$ and an integer $e$ satisfying
$(a^2 + b^2)^2 + (2ab)^2 = e^2$. -/
theorem exists_midline_descent_equation {x y z : ℤ}
    (h : IsPrimitiveIntegralSquareSolution x y z) (hz : z = 2 * x) :
    ∃ a b e : ℤ,
      Int.gcd a b = 1 ∧ a ≠ 0 ∧ b ≠ 0 ∧
      (a ^ 2 + b ^ 2) ^ 2 + (2 * a * b) ^ 2 = e ^ 2 := by
  obtain ⟨hz4, hx_even, hy_odd⟩ := four_dvd_z_of_midline h hz
  obtain ⟨hxy, hxzy⟩ := gcd_fst_snd_eq_one_of_midline h.2.1 hz
  obtain ⟨a, b, c, d, hab, _, _, _, _, hx_eq, _, _, hz_eq⟩ :=
    exists_abcd_of_primitive_integral_square h hxy hxzy hx_even hy_odd hz4
  have hx_ne : x ≠ 0 := by
    have hz_pos := h.1
    omega
  have ha_ne : a ≠ 0 := by
    intro ha0
    apply hx_ne
    rw [hx_eq, ha0]
    ring
  have hb_ne : b ≠ 0 := by
    intro hb0
    apply hx_ne
    rw [hx_eq, hb0]
    ring
  have hd_ne : d ≠ 0 := by
    intro hd0
    apply hx_ne
    rw [hx_eq, hd0]
    ring
  have hrel : (a ^ 2 + b ^ 2) * (c ^ 2 - d ^ 2) = 4 * a * b * c * d := by
    calc (a ^ 2 + b ^ 2) * (c ^ 2 - d ^ 2) = z := hz_eq.symm
      _ = 2 * x := hz
      _ = 2 * (2 * a * b * c * d) := by rw [hx_eq]
      _ = 4 * a * b * c * d := by ring
  have hdisc : ((a ^ 2 + b ^ 2) * c - 2 * a * b * d) ^ 2 =
      ((a ^ 2 + b ^ 2) ^ 2 + (2 * a * b) ^ 2) * d ^ 2 := by
    linear_combination (a ^ 2 + b ^ 2) * hrel
  have hd_dvd : d ∣ (a ^ 2 + b ^ 2) * c - 2 * a * b * d := by
    have hd2 : d ^ 2 ∣ ((a ^ 2 + b ^ 2) * c - 2 * a * b * d) ^ 2 :=
      ⟨(a ^ 2 + b ^ 2) ^ 2 + (2 * a * b) ^ 2, by linear_combination hdisc⟩
    exact (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd2
  obtain ⟨e, he⟩ := hd_dvd
  have hd2_ne : d ^ 2 ≠ 0 := pow_ne_zero 2 hd_ne
  refine ⟨a, b, e, hab, ha_ne, hb_ne, ?_⟩
  apply mul_right_cancel₀ hd2_ne
  calc ((a ^ 2 + b ^ 2) ^ 2 + (2 * a * b) ^ 2) * d ^ 2
      = ((a ^ 2 + b ^ 2) * c - 2 * a * b * d) ^ 2 := hdisc.symm
    _ = (d * e) ^ 2 := by rw [he]
    _ = e ^ 2 * d ^ 2 := by ring

/-! ### Section 2: Fermat's Infinite Descent for $(a^2 + b^2)^2 + (2ab)^2 = e^2$ -/

private lemma sq_mod_sixteen_ne_eight (e : ℤ) : e ^ 2 % 16 ≠ 8 := by
  let q : ℤ := e / 4
  let r : ℤ := e % 4
  have he : e = 4 * q + r := by omega
  have hr0 : 0 ≤ r := Int.emod_nonneg e (by decide)
  have hr4 : r < 4 := Int.emod_lt_of_pos e (by decide)
  rw [he]
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hcases with hr | hr | hr | hr <;> rw [hr]
  · have hid : (4 * q + 0) ^ 2 = 16 * q ^ 2 := by ring
    omega
  · have hid : (4 * q + 1) ^ 2 = 16 * q ^ 2 + 8 * q + 1 := by ring
    omega
  · have hid : (4 * q + 2) ^ 2 = 16 * (q ^ 2 + q) + 4 := by ring
    omega
  · have hid : (4 * q + 3) ^ 2 = 16 * (q ^ 2 + q) + 8 * q + 9 := by ring
    omega

private lemma sq_add_sq_odd_of_descent_eq {a b e : ℤ}
    (hab : Int.gcd a b = 1) (heq : (a ^ 2 + b ^ 2) ^ 2 + (2 * a * b) ^ 2 = e ^ 2) :
    (a ^ 2 + b ^ 2) % 2 = 1 := by
  rcases Int.emod_two_eq_zero_or_one a with ha0 | ha1 <;>
    rcases Int.emod_two_eq_zero_or_one b with hb0 | hb1
  · exfalso
    have h2 : (2 : ℕ) ∣ Int.gcd a b :=
      Int.dvd_gcd (Int.dvd_of_emod_eq_zero ha0) (Int.dvd_of_emod_eq_zero hb0)
    rw [hab] at h2
    omega
  · obtain ⟨ka, rfl⟩ := Int.dvd_of_emod_eq_zero ha0
    obtain ⟨kb, rfl⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
    have hid : (2 * ka) ^ 2 + (2 * kb + 1) ^ 2 = 2 * (2 * ka ^ 2 + 2 * kb ^ 2 + 2 * kb) + 1 := by
      ring
    omega
  · obtain ⟨ka, rfl⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
    obtain ⟨kb, rfl⟩ := Int.dvd_of_emod_eq_zero hb0
    have hid : (2 * ka + 1) ^ 2 + (2 * kb) ^ 2 = 2 * (2 * ka ^ 2 + 2 * ka + 2 * kb ^ 2) + 1 := by
      ring
    omega
  · exfalso
    obtain ⟨ka, rfl⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
    obtain ⟨kb, rfl⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
    set M : ℤ := ka ^ 2 + ka + kb ^ 2 + kb
    set N : ℤ := 2 * ka * kb + ka + kb
    have hid :
        ((2 * ka + 1) ^ 2 + (2 * kb + 1) ^ 2) ^ 2 +
          (2 * (2 * ka + 1) * (2 * kb + 1)) ^ 2 =
        16 * (M ^ 2 + M + N ^ 2 + N) + 8 := by
      dsimp [M, N]
      ring
    have hmod : e ^ 2 % 16 = 8 := by
      rw [← heq, hid]
      omega
    exact sq_mod_sixteen_ne_eight e hmod

private lemma gcd_sq_add_sq_two_mul_eq_one {a b : ℤ}
    (hab : Int.gcd a b = 1) (hodd : (a ^ 2 + b ^ 2) % 2 = 1) :
    Int.gcd (a ^ 2 + b ^ 2) (2 * a * b) = 1 := by
  apply Int.isCoprime_iff_gcd_eq_one.mp
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hab
  obtain ⟨k, hk⟩ : ∃ k, a ^ 2 + b ^ 2 = 2 * k + 1 := ⟨(a ^ 2 + b ^ 2) / 2, by omega⟩
  have h2 : IsCoprime (a ^ 2 + b ^ 2) 2 := ⟨1, -k, by linarith⟩
  have ha : IsCoprime (a ^ 2 + b ^ 2) a := by
    refine ⟨v ^ 2, (u ^ 2 - v ^ 2) * a + 2 * u * v * b, ?_⟩
    calc v ^ 2 * (a ^ 2 + b ^ 2) + ((u ^ 2 - v ^ 2) * a + 2 * u * v * b) * a
        = (u * a + v * b) ^ 2 := by ring
      _ = 1 := by rw [huv]; ring
  have hb : IsCoprime (a ^ 2 + b ^ 2) b := by
    refine ⟨u ^ 2, (v ^ 2 - u ^ 2) * b + 2 * u * v * a, ?_⟩
    calc u ^ 2 * (a ^ 2 + b ^ 2) + ((v ^ 2 - u ^ 2) * b + 2 * u * v * a) * b
        = (u * a + v * b) ^ 2 := by ring
      _ = 1 := by rw [huv]; ring
  have h2a : IsCoprime (a ^ 2 + b ^ 2) (2 * a) := h2.mul_right ha
  simpa [mul_assoc] using h2a.mul_right hb

private lemma coprime_factorization_pos {u v a b : ℤ}
    (hu : 0 < u) (hv : 0 < v) (ha : 0 < a)
    (hab : Int.gcd a b = 1) (heq : u * v = a * b) :
    ∃ p q r s : ℤ,
      0 < p ∧ 0 < q ∧ 0 < r ∧ 0 < s ∧
      Int.gcd p s = 1 ∧ Int.gcd q r = 1 ∧
      u = p * r ∧ v = q * s ∧ a = p * q ∧ b = r * s := by
  let p : ℤ := (Int.gcd u a : ℤ)
  have hp_nat : 0 < Int.gcd u a := Nat.pos_of_ne_zero (by
    intro h0
    have hu0 : u = 0 := (Int.gcd_eq_zero_iff.mp h0).1
    omega)
  have hp : 0 < p := Int.natCast_pos.mpr hp_nat
  obtain ⟨r, hr⟩ : p ∣ u := Int.gcd_dvd_left u a
  obtain ⟨q, hq⟩ : p ∣ a := Int.gcd_dvd_right u a
  have hr_pos : 0 < r := pos_of_mul_pos_right (hr ▸ hu) (le_of_lt hp)
  have hq_pos : 0 < q := pos_of_mul_pos_right (hq ▸ ha) (le_of_lt hp)
  have hrq : Int.gcd r q = 1 := by
    have h1 : Int.gcd (p * r) (p * q) = Int.gcd u a * Int.gcd r q := by
      rw [Int.gcd_mul_left p r q, Int.natAbs_natCast]
    have h2 : Int.gcd (p * r) (p * q) = Int.gcd u a * 1 := by
      rw [← hr, ← hq, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hp_nat (h1.symm.trans h2)
  have hrv_qb : r * v = q * b := by
    apply mul_left_cancel₀ (ne_of_gt hp)
    calc p * (r * v) = (p * r) * v := by ring
      _ = u * v := by rw [← hr]
      _ = a * b := heq
      _ = (p * q) * b := by rw [← hq]
      _ = p * (q * b) := by ring
  have hq_dvd_v : q ∣ v :=
    (Int.isCoprime_iff_gcd_eq_one.mpr hrq).symm.dvd_of_dvd_mul_left ⟨b, hrv_qb⟩
  obtain ⟨s, hs⟩ := hq_dvd_v
  have hs_pos : 0 < s := pos_of_mul_pos_right (hs ▸ hv) (le_of_lt hq_pos)
  have hb_rs : b = r * s := by
    apply mul_left_cancel₀ (ne_of_gt hq_pos)
    calc q * b = r * v := hrv_qb.symm
      _ = r * (q * s) := by rw [hs]
      _ = q * (r * s) := by ring
  have hps : Int.gcd p s = 1 := by
    apply Int.isCoprime_iff_gcd_eq_one.mp
    have hab_cop : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr hab
    rw [hq, hb_rs] at hab_cop
    exact hab_cop.of_mul_left_left.of_mul_right_right
  have hqr : Int.gcd q r = 1 := by
    rw [Int.gcd_comm]
    exact hrq
  exact ⟨p, q, r, s, hp, hq_pos, hr_pos, hs_pos, hps, hqr, hr, hs, hq, hb_rs⟩

private lemma descent_step_of_double_pythagorean {X Y Z W : ℤ}
    (hX : 0 < X) (hY : 0 < Y) (hW : 0 < W)
    (hXY : Int.gcd X Y = 1)
    (h1 : X ^ 2 + Y ^ 2 = Z ^ 2) (h2 : W ^ 2 + X ^ 2 = Y ^ 2) :
    ∃ m n : ℤ,
      Int.gcd m n = 1 ∧ m ≠ 0 ∧ n ≠ 0 ∧
      (m ^ 2 + n ^ 2) ^ 2 + (2 * m * n) ^ 2 = Z ^ 2 := by
  have hY_odd : Y % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one Y with hY0 | hY1
    · exfalso
      have hX_odd : X % 2 = 1 := by
        rcases Int.emod_two_eq_zero_or_one X with hX0 | hX1
        · have h2d : (2 : ℕ) ∣ Int.gcd X Y :=
            Int.dvd_gcd (Int.dvd_of_emod_eq_zero hX0) (Int.dvd_of_emod_eq_zero hY0)
          rw [hXY] at h2d
          omega
        · exact hX1
      rcases Int.emod_two_eq_zero_or_one W with hW0 | hW1
      · obtain ⟨kW, rfl⟩ := Int.dvd_of_emod_eq_zero hW0
        obtain ⟨kX, rfl⟩ : ∃ k, X = 2 * k + 1 := ⟨X / 2, by omega⟩
        obtain ⟨kY, rfl⟩ := Int.dvd_of_emod_eq_zero hY0
        have hid : (2 * kW) ^ 2 + (2 * kX + 1) ^ 2 - (2 * kY) ^ 2 =
            2 * (2 * kW ^ 2 + 2 * kX ^ 2 + 2 * kX - 2 * kY ^ 2) + 1 := by ring
        omega
      · exact not_sq_add_sq_eq_sq_of_odd hW1 hX_odd h2
    · exact hY1
  have hX_even : X % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one X with hX0 | hX1
    · exact hX0
    · exfalso
      exact not_sq_add_sq_eq_sq_of_odd hX1 hY_odd h1
  have hW_odd : W % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one W with hW0 | hW1
    · exfalso
      obtain ⟨kW, rfl⟩ := Int.dvd_of_emod_eq_zero hW0
      obtain ⟨kX, rfl⟩ := Int.dvd_of_emod_eq_zero hX_even
      obtain ⟨kY, rfl⟩ : ∃ k, Y = 2 * k + 1 := ⟨Y / 2, by omega⟩
      have hid : (2 * kW) ^ 2 + (2 * kX) ^ 2 - (2 * kY + 1) ^ 2 =
          2 * (2 * kW ^ 2 + 2 * kX ^ 2 - 2 * kY ^ 2 - 2 * kY) - 1 := by ring
      omega
    · exact hW1
  have hXW : Int.gcd X W = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← hXY]
    have hdX : (Int.gcd X W : ℤ) ∣ X := Int.gcd_dvd_left X W
    have hdW : (Int.gcd X W : ℤ) ∣ W := Int.gcd_dvd_right X W
    have hdY2 : (Int.gcd X W : ℤ) ^ 2 ∣ Y ^ 2 := by
      rw [← h2]
      exact dvd_add (pow_dvd_pow_of_dvd hdW 2) (pow_dvd_pow_of_dvd hdX 2)
    have hdY : (Int.gcd X W : ℤ) ∣ Y :=
      (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hdY2
    exact Int.dvd_gcd hdX hdY
  have hpyth : PythagoreanTriple X W Y := by
    change X * X + W * W = Y * Y
    linear_combination h2
  obtain ⟨m, n, hXW_eq, hY_eq, hmn_gcd, _⟩ :=
    PythagoreanTriple.coprime_classification.mp ⟨hpyth, hXW⟩
  rcases hXW_eq with ⟨_, hW_eq⟩ | ⟨hX_eq, _⟩
  · exfalso
    rw [hW_eq, mul_assoc, Int.mul_emod_right] at hW_odd
    exact zero_ne_one hW_odd
  · have hY_pos_eq : Y = m ^ 2 + n ^ 2 := by
      rcases hY_eq with hy | hy
      · exact hy
      · exfalso
        have hnn : 0 ≤ m ^ 2 + n ^ 2 := by positivity
        omega
    have hm_ne : m ≠ 0 := by
      intro hm0
      rw [hX_eq, hm0, mul_zero, zero_mul] at hX
      omega
    have hn_ne : n ≠ 0 := by
      intro hn0
      rw [hX_eq, hn0, mul_zero] at hX
      omega
    refine ⟨m, n, hmn_gcd, hm_ne, hn_ne, ?_⟩
    calc (m ^ 2 + n ^ 2) ^ 2 + (2 * m * n) ^ 2 = Y ^ 2 + X ^ 2 := by rw [← hY_pos_eq, ← hX_eq]
      _ = Z ^ 2 := by linear_combination h1

private lemma descent_parameters_of_pos_solution {a b e : ℤ}
    (ha : 0 < a) (hb : 0 < b) (he : 0 < e) (hab : Int.gcd a b = 1)
    (heq : (a ^ 2 + b ^ 2) ^ 2 + (2 * a * b) ^ 2 = e ^ 2) :
    ∃ m n Z : ℤ,
      0 < Z ∧ Z < e ∧ Int.gcd m n = 1 ∧ m ≠ 0 ∧ n ≠ 0 ∧
      (m ^ 2 + n ^ 2) ^ 2 + (2 * m * n) ^ 2 = Z ^ 2 := by
  have hodd : (a ^ 2 + b ^ 2) % 2 = 1 := sq_add_sq_odd_of_descent_eq hab heq
  have hgcd_leg : Int.gcd (2 * a * b) (a ^ 2 + b ^ 2) = 1 := by
    rw [Int.gcd_comm]
    exact gcd_sq_add_sq_two_mul_eq_one hab hodd
  have hpyth : PythagoreanTriple (2 * a * b) (a ^ 2 + b ^ 2) e := by
    change (2 * a * b) * (2 * a * b) + (a ^ 2 + b ^ 2) * (a ^ 2 + b ^ 2) = e * e
    linear_combination heq
  obtain ⟨v₀, u₀, hlegs, he_eq, hvu_gcd, _⟩ :=
    PythagoreanTriple.coprime_classification.mp ⟨hpyth, hgcd_leg⟩
  rcases hlegs with ⟨_, hodd_eq⟩ | ⟨heven_eq, hdiff_eq⟩
  · exfalso
    rw [hodd_eq, mul_assoc, Int.mul_emod_right] at hodd
    exact zero_ne_one hodd
  · have he_pos_eq : e = v₀ ^ 2 + u₀ ^ 2 := by
      rcases he_eq with hy | hy
      · exact hy
      · exfalso
        have hnn : 0 ≤ v₀ ^ 2 + u₀ ^ 2 := by positivity
        omega
    have huv0_mul : u₀ * v₀ = a * b := by linarith
    have huv0_pos : 0 < u₀ * v₀ := by rw [huv0_mul]; exact mul_pos ha hb
    have hsigns : (0 < u₀ ∧ 0 < v₀) ∨ (u₀ < 0 ∧ v₀ < 0) := by
      rcases lt_trichotomy u₀ 0 with hu_neg | rfl | hu_pos
      · rcases lt_trichotomy v₀ 0 with hv_neg | rfl | hv_pos
        · exact Or.inr ⟨hu_neg, hv_neg⟩
        · simp at huv0_pos
        · exfalso; nlinarith
      · simp at huv0_pos
      · rcases lt_trichotomy v₀ 0 with hv_neg | rfl | hv_pos
        · exfalso; nlinarith
        · simp at huv0_pos
        · exact Or.inl ⟨hu_pos, hv_pos⟩
    obtain ⟨u, v, hu, hv, huv_gcd, huv_mul, hdiff, he_vu⟩ :
        ∃ u v : ℤ,
          0 < u ∧ 0 < v ∧ Int.gcd u v = 1 ∧
          u * v = a * b ∧ a ^ 2 + b ^ 2 = v ^ 2 - u ^ 2 ∧ e = v ^ 2 + u ^ 2 := by
      rcases hsigns with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · refine ⟨u₀, v₀, hu, hv, ?_, huv0_mul, hdiff_eq, he_pos_eq⟩
        rw [Int.gcd_comm]
        exact hvu_gcd
      · refine ⟨-u₀, -v₀, by omega, by omega, ?_, ?_, ?_, ?_⟩
        · simp only [Int.gcd_neg, Int.neg_gcd]
          rw [Int.gcd_comm]
          exact hvu_gcd
        · linear_combination huv0_mul
        · linear_combination hdiff_eq
        · linear_combination he_pos_eq
    obtain ⟨p, q, r, s, hp, hq, hr, hs, hps, hqr, rfl, rfl, rfl, rfl⟩ :=
      coprime_factorization_pos hu hv ha hab huv_mul
    have hps_eq : p ^ 2 * (q ^ 2 + r ^ 2) = s ^ 2 * (q ^ 2 - r ^ 2) := by
      linear_combination hdiff
    have hp2_s2 : IsCoprime (p ^ 2) (s ^ 2) :=
      (Int.isCoprime_iff_gcd_eq_one.mpr hps).pow
    have hp2_dvd : p ^ 2 ∣ q ^ 2 - r ^ 2 :=
      hp2_s2.dvd_of_dvd_mul_left ⟨q ^ 2 + r ^ 2, hps_eq.symm⟩
    obtain ⟨k, hk_sub⟩ := hp2_dvd
    have hp2_ne : p ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hp)
    have hk_add : q ^ 2 + r ^ 2 = k * s ^ 2 := by
      apply mul_left_cancel₀ hp2_ne
      calc p ^ 2 * (q ^ 2 + r ^ 2) = s ^ 2 * (q ^ 2 - r ^ 2) := hps_eq
        _ = s ^ 2 * (p ^ 2 * k) := by rw [hk_sub]
        _ = p ^ 2 * (k * s ^ 2) := by ring
    have hk_pos : 0 < k := by
      have hpos : 0 < k * s ^ 2 := by
        rw [← hk_add]
        positivity
      exact pos_of_mul_pos_left hpos (by positivity)
    have hk_dvd_2 : k ∣ 2 := by
      obtain ⟨uq, vr, hqr_bez⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hqr
      set A : ℤ := uq ^ 3 * q + 3 * uq ^ 2 * vr * r
      set B : ℤ := 3 * uq * vr ^ 2 * q + vr ^ 3 * r
      have hq2_bez : A * q ^ 2 + B * r ^ 2 = 1 := by
        calc A * q ^ 2 + B * r ^ 2 = (uq * q + vr * r) ^ 3 := by dsimp [A, B]; ring
          _ = 1 := by rw [hqr_bez]; ring
      have hk_2q2 : k ∣ 2 * q ^ 2 := ⟨s ^ 2 + p ^ 2, by linear_combination hk_add + hk_sub⟩
      have hk_2r2 : k ∣ 2 * r ^ 2 := ⟨s ^ 2 - p ^ 2, by linear_combination hk_add - hk_sub⟩
      have hcomb : A * (2 * q ^ 2) + B * (2 * r ^ 2) = 2 := by
        linear_combination 2 * hq2_bez
      rw [← hcomb]
      exact dvd_add (dvd_mul_of_dvd_right hk_2q2 A) (dvd_mul_of_dvd_right hk_2r2 B)
    have hk_cases : k = 1 ∨ k = 2 := by
      have hk_le : k ≤ 2 := Int.le_of_dvd (by decide) hk_dvd_2
      omega
    rcases hk_cases with rfl | rfl
    · have hZ_lt : s < e := by
        have hqs : s ≤ q * s := le_mul_of_one_le_left (le_of_lt hs) hq
        have hqs2 : q * s ≤ (q * s) ^ 2 := le_self_pow₀ (by nlinarith) (by decide)
        have hpr2 : 0 < (p * r) ^ 2 := by positivity
        linarith
      have hrq_gcd : Int.gcd r q = 1 := by
        rw [Int.gcd_comm]
        exact hqr
      obtain ⟨m, n, hmn, hm, hn, hdesc⟩ :=
        descent_step_of_double_pythagorean (Z := s) hr hq hp hrq_gcd
          (by linarith) (by linarith)
      exact ⟨m, n, s, hs, hZ_lt, hmn, hm, hn, hdesc⟩
    · have hZ_lt : q < e := by
        have hqs : q ≤ q * s := le_mul_of_one_le_right (le_of_lt hq) hs
        have hqs2 : q * s ≤ (q * s) ^ 2 := le_self_pow₀ (by nlinarith) (by decide)
        have hpr2 : 0 < (p * r) ^ 2 := by positivity
        linarith
      have hpyth1 : p ^ 2 + s ^ 2 = q ^ 2 := by linarith
      have hpyth2 : r ^ 2 + p ^ 2 = s ^ 2 := by linarith
      obtain ⟨m, n, hmn, hm, hn, hdesc⟩ :=
        descent_step_of_double_pythagorean hp hs hr hps hpyth1 hpyth2
      exact ⟨m, n, q, hq, hZ_lt, hmn, hm, hn, hdesc⟩

/-- **Theorem 2 Infinite Descent**: The Diophantine equation $(a^2 + b^2)^2 + (2ab)^2 = e^2$ has
no integer solution with $\gcd(a, b) = 1$, $a \neq 0$, and $b \neq 0$. -/
theorem no_solution_sq_add_sq_sq_add_two_mul_sq {a b e : ℤ}
    (hab : Int.gcd a b = 1) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a ^ 2 + b ^ 2) ^ 2 + (2 * a * b) ^ 2 ≠ e ^ 2 := by
  induction hN : e.natAbs using Nat.strong_induction_on generalizing a b e with
  | ind N ih =>
    intro heq
    let a' : ℤ := (a.natAbs : ℤ)
    let b' : ℤ := (b.natAbs : ℤ)
    let e' : ℤ := (e.natAbs : ℤ)
    have ha' : 0 < a' := Int.natCast_pos.mpr (Int.natAbs_pos.mpr ha)
    have hb' : 0 < b' := Int.natCast_pos.mpr (Int.natAbs_pos.mpr hb)
    have he'_sq : (a' ^ 2 + b' ^ 2) ^ 2 + (2 * a' * b') ^ 2 = e' ^ 2 := by
      have ha2 : a' ^ 2 = a ^ 2 := Int.natAbs_sq a
      have hb2 : b' ^ 2 = b ^ 2 := Int.natAbs_sq b
      have he2 : e' ^ 2 = e ^ 2 := Int.natAbs_sq e
      have hcross : (2 * a' * b') ^ 2 = (2 * a * b) ^ 2 := by
        calc (2 * a' * b') ^ 2 = 4 * a' ^ 2 * b' ^ 2 := by ring
          _ = 4 * a ^ 2 * b ^ 2 := by rw [ha2, hb2]
          _ = (2 * a * b) ^ 2 := by ring
      rw [ha2, hb2, hcross, he2]
      exact heq
    have he' : 0 < e' := by
      have he'_nn : 0 ≤ e' := Int.natCast_nonneg e.natAbs
      have hpos : 0 < e' ^ 2 := by
        rw [← he'_sq]
        positivity
      nlinarith
    have hab' : Int.gcd a' b' = 1 := by
      change Nat.gcd (a.natAbs : ℤ).natAbs (b.natAbs : ℤ).natAbs = 1
      rw [Int.natAbs_natCast, Int.natAbs_natCast]
      exact hab
    obtain ⟨m, n, Z, hZ_pos, hZ_lt, hmn, hm, hn, hdesc⟩ :=
      descent_parameters_of_pos_solution ha' hb' he' hab' he'_sq
    have hZ_abs_lt : Z.natAbs < N := by
      rw [← hN]
      have hZ_nat : (Z.natAbs : ℤ) = Z := Int.natAbs_of_nonneg (le_of_lt hZ_pos)
      have he_nat : (e.natAbs : ℤ) = e' := rfl
      omega
    exact ih Z.natAbs hZ_abs_lt hmn hm hn rfl hdesc

/-! ### Section 3: Theorem 2 (Whole Plane & Unit Square Midlines) -/

/-- **Theorem 2 (Whole Plane, Remark 1)**: No point $P \in \mathbb{R}^2$ lying on either midline
$P_0 = \tfrac{1}{2}$ or $P_1 = \tfrac{1}{2}$ of the unit square has four rational distances to the
vertices of the unit square. -/
theorem no_four_rational_distances_on_midlines {P : EuclideanSpace ℝ (Fin 2)}
    (hmid : P 0 = 1 / 2 ∨ P 1 = 1 / 2) :
    ¬ HasFourRationalVertexDistances P := by
  intro hP
  obtain ⟨x₀, y₀, z, hprim₀, hx₀, hy₀⟩ := exists_primitive_integral_square_of_rational hP
  have hz_ne : (z : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hprim₀.1)
  have hex : ∃ x y : ℤ, IsPrimitiveIntegralSquareSolution x y z ∧ z = 2 * x := by
    rcases hmid with hm0 | hm1
    · refine ⟨x₀, y₀, hprim₀, ?_⟩
      apply Int.cast_injective (α := ℝ)
      rw [hx₀] at hm0
      have h1 : (z : ℝ) = 2 * (x₀ : ℝ) := by
        calc (z : ℝ) = 2 * ((x₀ : ℝ) / (z : ℝ)) * (z : ℝ) := by
              rw [hm0]; ring
          _ = 2 * (x₀ : ℝ) := by field_simp [hz_ne]
      exact_mod_cast h1
    · refine ⟨y₀, x₀, hprim₀.swap, ?_⟩
      apply Int.cast_injective (α := ℝ)
      rw [hy₀] at hm1
      have h1 : (z : ℝ) = 2 * (y₀ : ℝ) := by
        calc (z : ℝ) = 2 * ((y₀ : ℝ) / (z : ℝ)) * (z : ℝ) := by
              rw [hm1]; ring
          _ = 2 * (y₀ : ℝ) := by field_simp [hz_ne]
      exact_mod_cast h1
  obtain ⟨x, y, hprim, hz⟩ := hex
  obtain ⟨a, b, e, hab, ha, hb, heq⟩ := exists_midline_descent_equation hprim hz
  exact no_solution_sq_add_sq_sq_add_two_mul_sq hab ha hb heq

/-- **Theorem 2 (Unit Square)**: No point on the midlines of the unit square $[0, 1]^2$ has four
rational distances to the vertices. -/
theorem no_four_rational_distances_on_unit_square_midlines {P : EuclideanSpace ℝ (Fin 2)}
    (_hmem : P ∈ unitSquareSet) (hmid : P 0 = 1 / 2 ∨ P 1 = 1 / 2) :
    ¬ HasFourRationalVertexDistances P :=
  no_four_rational_distances_on_midlines hmid

end Papers.arxiv_2105_05250
