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
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Theorem 1: Edge Lines of the Unit Square

Formalization of Theorem 1 and its whole-plane extension (Remark 1) from Yang Ji's paper
*Several special cases of a square problem* (`arXiv:2105.05250v1`):
1. **Fermat's Infinite Descent** (`no_solution_sq_add_sq_sq_add_mul_sq`): the Diophantine equation
   $(a^2 + b^2)^2 + (ab)^2 = e^2$ has no nonzero coprime integer solutions $(a, b, e)$.
2. **Theorem 1 (Whole Plane & Unit Square)** (`no_four_rational_distances_on_edge_lines` and
   `no_four_rational_distances_on_unit_square_edges`): no point $P \in \mathbb{R}^2$ lying on any
   of the four edge lines $x = 0$, $x = 1$, $y = 0$, or $y = 1$ of the unit square $[0, 1]^2$ has
   four rational distances to the vertices $(0,0), (0,1), (1,1), (1,0)$.

## Main declarations

* `Papers.arxiv_2105_05250.no_solution_sq_add_sq_sq_add_mul_sq`.
* `Papers.arxiv_2105_05250.no_four_rational_distances_on_edge_lines`.
* `Papers.arxiv_2105_05250.no_four_rational_distances_on_unit_square_edges`.

## Source correspondence
* `Several_special_cases_of_a_square_problem_revised_version.tex`: Theorem 1 (lines 64–173) and
  Remark 1 (line 263).
-/

@[expose] public section

namespace Papers.arxiv_2105_05250

/-! ### Arithmetic Helpers for Fermat's Infinite Descent -/

private lemma odd_sq_eq_eight_mul_add_one (n : ℤ) : ∃ q : ℤ, (2 * n + 1) ^ 2 = 8 * q + 1 := by
  rcases Int.emod_two_eq_zero_or_one n with h | h
  · obtain ⟨r, rfl⟩ : ∃ r, n = 2 * r := ⟨n / 2, by omega⟩; exact ⟨r * (2 * r + 1), by ring⟩
  · obtain ⟨r, rfl⟩ : ∃ r, n = 2 * r + 1 := ⟨n / 2, by omega⟩
    exact ⟨(2 * r + 1) * (r + 1), by ring⟩

private lemma not_eight_mul_add_five_eq_sq (Q e : ℤ) : 8 * Q + 5 ≠ e ^ 2 := by
  intro he2
  set ke : ℤ := e / 4; set re : ℤ := e % 4
  have he_decomp : e = 4 * ke + re := by dsimp [ke, re]; omega
  have hre_bounds : 0 ≤ re ∧ re < 4 := by dsimp [re]; omega
  have he2' : e ^ 2 = 8 * (2 * ke ^ 2 + ke * re) + re ^ 2 := by
    calc e ^ 2 = (4 * ke + re) ^ 2 := by rw [← he_decomp]
      _ = 8 * (2 * ke ^ 2 + ke * re) + re ^ 2 := by ring
  rcases (by omega : re = 0 ∨ re = 1 ∨ re = 2 ∨ re = 3) with h | h | h | h <;>
    (rw [h] at he2'; omega)

private lemma not_sq_add_sq_sq_add_mul_sq_of_odd {a b e : ℤ}
    (ha : a % 2 = 1) (hb : b % 2 = 1) : (a ^ 2 + b ^ 2) ^ 2 + (a * b) ^ 2 ≠ e ^ 2 := by
  intro heq
  obtain ⟨ka, rfl⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
  obtain ⟨kb, rfl⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
  obtain ⟨qa, ha2⟩ := odd_sq_eq_eight_mul_add_one ka
  obtain ⟨qb, hb2⟩ := odd_sq_eq_eight_mul_add_one kb
  set Q : ℤ := 8 * (qa + qb) ^ 2 + 4 * (qa + qb) + 8 * qa * qb + qa + qb
  have hlhs : ((2 * ka + 1) ^ 2 + (2 * kb + 1) ^ 2) ^ 2 +
      ((2 * ka + 1) * (2 * kb + 1)) ^ 2 = 8 * Q + 5 := by
    calc ((2 * ka + 1) ^ 2 + (2 * kb + 1) ^ 2) ^ 2 + ((2 * ka + 1) * (2 * kb + 1)) ^ 2
        = ((2 * ka + 1) ^ 2 + (2 * kb + 1) ^ 2) ^ 2 +
            (2 * ka + 1) ^ 2 * (2 * kb + 1) ^ 2 := by ring
      _ = (8 * qa + 1 + (8 * qb + 1)) ^ 2 + (8 * qa + 1) * (8 * qb + 1) := by rw [ha2, hb2]
      _ = 8 * Q + 5 := by dsimp [Q]; ring
  exact not_eight_mul_add_five_eq_sq Q e (hlhs.symm.trans heq)

private lemma nat_eq_sq_of_coprime_mul_eq_sq :
    ∀ n m k : ℕ, Nat.Coprime n m → n * m = k ^ 2 → ∃ u : ℕ, n = u ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m k hcop hmul
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact ⟨0, by simp⟩
    by_cases hn1 : n = 1
    · exact ⟨1, by simp [hn1]⟩
    have hn2 : 2 ≤ n := by omega
    let p : ℕ := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd_n : p ∣ n := Nat.minFac_dvd n
    obtain ⟨k', rfl⟩ : p ∣ k := hp.dvd_of_dvd_pow (hmul ▸ dvd_mul_of_dvd_left hp_dvd_n m)
    have hp_not_dvd_m : ¬ p ∣ m := fun hpm ↦
      hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hp_dvd_n hpm)
    have hp2_cop_m : Nat.Coprime (p ^ 2) m :=
      (hp.coprime_iff_not_dvd.mpr hp_not_dvd_m).pow_left 2
    have hp2_dvd_nm : p ^ 2 ∣ n * m :=
      ⟨k' ^ 2, by linarith [show (p * k') ^ 2 = p ^ 2 * k' ^ 2 by ring]⟩
    obtain ⟨n', hn_eq⟩ : p ^ 2 ∣ n := hp2_cop_m.dvd_of_dvd_mul_right hp2_dvd_nm
    have hn'_pos : 0 < n' := Nat.pos_of_mul_pos_left (hn_eq ▸ hn_pos)
    have hp2_ge : 4 ≤ p ^ 2 := by nlinarith [hp.two_le]
    have hn'_lt : n' < n := by rw [hn_eq]; nlinarith
    have hcop' : Nat.Coprime n' m := by
      rw [hn_eq] at hcop
      exact Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd
        (dvd_mul_of_dvd_right (Nat.gcd_dvd_left n' m) (p ^ 2)) (Nat.gcd_dvd_right n' m))
    have hmul' : n' * m = k' ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (pow_ne_zero 2 hp.ne_zero))
      calc p ^ 2 * (n' * m) = p ^ 2 * n' * m := by ring
        _ = n * m := by rw [← hn_eq]
        _ = p ^ 2 * k' ^ 2 := by rw [hmul]; ring
    obtain ⟨u', hu'⟩ := ih n' hn'_lt m k' hcop' hmul'
    exact ⟨p * u', by rw [hn_eq, hu']; ring⟩

private lemma pos_sq_of_coprime_mul_eq_sq {U V W : ℤ}
    (hU : 0 < U) (hV : 0 < V) (hUV : Int.gcd U V = 1) (hmul : U * V = W ^ 2) :
    ∃ u : ℤ, 0 < u ∧ U = u ^ 2 := by
  have hU_eq : ((U.toNat : ℕ) : ℤ) = U := Int.toNat_of_nonneg (le_of_lt hU)
  have hV_eq : ((V.toNat : ℕ) : ℤ) = V := Int.toNat_of_nonneg (le_of_lt hV)
  have hcop : Nat.Coprime U.toNat V.toNat := by
    rw [Nat.Coprime, ← Int.gcd_natCast_natCast, hU_eq, hV_eq, hUV]
  have hmul_nat : U.toNat * V.toNat = W.natAbs ^ 2 := by
    apply Int.ofNat.inj
    change ((U.toNat * V.toNat : ℕ) : ℤ) = ((W.natAbs ^ 2 : ℕ) : ℤ)
    rw [Int.natCast_mul, Int.natCast_pow, hU_eq, hV_eq, Int.natAbs_sq, hmul]
  obtain ⟨u, hu⟩ := nat_eq_sq_of_coprime_mul_eq_sq U.toNat V.toNat W.natAbs hcop hmul_nat
  have hu_pos : 0 < u := Nat.pos_of_ne_zero (fun hu0 ↦ by simp [hu, hu0] at hU_eq; omega)
  exact ⟨(u : ℤ), Int.natCast_pos.mpr hu_pos, by rw [← hU_eq, hu, Int.natCast_pow]⟩

private lemma gcd_eq_one_of_sq {u v : ℤ} (h : Int.gcd (u ^ 2) (v ^ 2) = 1) : Int.gcd u v = 1 := by
  apply Nat.eq_one_of_dvd_one
  rw [← h]
  exact Int.dvd_gcd (dvd_trans (Int.gcd_dvd_left u v) (dvd_pow_self u (by decide : 2 ≠ 0)))
    (dvd_trans (Int.gcd_dvd_right u v) (dvd_pow_self v (by decide : 2 ≠ 0)))

private lemma exists_pos_coprime_factorization_of_mul_eq {u v w t : ℤ}
    (hu_pos : 0 < u) (hw_pos : 0 < w) (ht_pos : 0 < t)
    (huv : Int.gcd u v = 1) (heq : u * v = w * t) :
    ∃ a b c d : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      Int.gcd a b = 1 ∧ Int.gcd c d = 1 ∧
      u = a * c ∧ v = b * d ∧ w = b * c ∧ t = a * d := by
  let a : ℤ := (Int.gcd u t : ℤ)
  have ha_pos : 0 < a := Int.natCast_pos.mpr
    (Nat.pos_of_ne_zero (fun h ↦ ne_of_gt hu_pos (Int.gcd_eq_zero_iff.mp h).1))
  obtain ⟨c, hc⟩ : a ∣ u := Int.gcd_dvd_left u t
  obtain ⟨d, hd⟩ : a ∣ t := Int.gcd_dvd_right u t
  have hc_pos : 0 < c := pos_of_mul_pos_right (hc ▸ hu_pos) (le_of_lt ha_pos)
  have hd_pos : 0 < d := pos_of_mul_pos_right (hd ▸ ht_pos) (le_of_lt ha_pos)
  have hcd : Int.gcd c d = 1 := by
    have h1 : Int.gcd (a * c) (a * d) = Int.gcd u t * Int.gcd c d := by
      dsimp [a]; rw [Int.gcd_mul_left, Int.natAbs_natCast]
    have h2 : Int.gcd (a * c) (a * d) = Int.gcd u t * 1 := by rw [← hc, ← hd, mul_one]
    exact Nat.eq_of_mul_eq_mul_left (Int.natCast_pos.mp ha_pos) (h1.symm.trans h2)
  have hc_dvd_w : c ∣ w := by
    have h1 : w * d = c * v := mul_left_cancel₀ (ne_of_gt ha_pos) (by
      calc a * (w * d) = w * (a * d) := by ring
        _ = u * v := by rw [← hd, heq]
        _ = a * (c * v) := by rw [hc]; ring)
    exact (Int.isCoprime_iff_gcd_eq_one.mpr hcd).dvd_of_dvd_mul_right ⟨v, h1⟩
  obtain ⟨b, hb⟩ := hc_dvd_w
  have hb_pos : 0 < b := pos_of_mul_pos_right (hb ▸ hw_pos) (le_of_lt hc_pos)
  have hv_eq : v = b * d := by
    apply mul_left_cancel₀ (mul_ne_zero (ne_of_gt ha_pos) (ne_of_gt hc_pos))
    calc (a * c) * v = w * t := by rw [← hc, heq]
      _ = (a * c) * (b * d) := by rw [hb, hd]; ring
  have hab : Int.gcd a b = 1 := by
    apply Int.isCoprime_iff_gcd_eq_one.mp
    have huv_cop : IsCoprime u v := Int.isCoprime_iff_gcd_eq_one.mpr huv
    rw [hc, hv_eq] at huv_cop; exact huv_cop.of_mul_left_left.of_mul_right_left
  exact ⟨a, b, c, d, ha_pos, hb_pos, hc_pos, hd_pos, hab, hcd, hc, hv_eq, by rw [hb, mul_comm], hd⟩

private lemma pythagorean_even_odd_params {x y r : ℤ}
    (hpyth : PythagoreanTriple x y r) (hgcd : Int.gcd x y = 1) (hy_odd : y % 2 = 1) :
    ∃ u v : ℤ,
      Int.gcd u v = 1 ∧ (u % 2 = 0 ∧ v % 2 = 1 ∨ u % 2 = 1 ∧ v % 2 = 0) ∧
      x = 2 * u * v ∧ y = u ^ 2 - v ^ 2 := by
  obtain ⟨u, v, hxy, _, huv_gcd, huv_par⟩ :=
    PythagoreanTriple.coprime_classification.mp ⟨hpyth, hgcd⟩
  rcases hxy with ⟨_, hy_eq⟩ | ⟨hx_eq, hy_eq⟩
  · exfalso; rw [hy_eq, mul_assoc, Int.mul_emod_right] at hy_odd; exact zero_ne_one hy_odd
  · exact ⟨u, v, huv_gcd, huv_par, hx_eq, hy_eq⟩

private lemma coprime_factors_of_descent {a b e : ℤ}
    (ha_pos : 0 < a) (hb_pos : 0 < b) (he_pos : 0 < e)
    (hab : Int.gcd a b = 1) (ha_even : a % 2 = 0) (hb_odd : b % 2 = 1)
    (heq : (a ^ 2 + b ^ 2) ^ 2 + (a * b) ^ 2 = e ^ 2) :
    ∃ U V : ℤ,
      0 < U ∧ 0 < V ∧ Int.gcd U V = 1 ∧ U * V = ((a / 2) * b) ^ 2 ∧
      V - U = a ^ 2 + b ^ 2 ∧ V + U = e := by
  obtain ⟨a', rfl⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
  have ha'_pos : 0 < a' := by omega
  have ha'_eq : (2 * a') / 2 = a' := by omega
  obtain ⟨kb, rfl⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
  have hb_pos' : 0 < 2 * kb + 1 := by omega
  have hab2_odd : ((2 * a') ^ 2 + (2 * kb + 1) ^ 2) % 2 = 1 := by
    have hid : (2 * a') ^ 2 + (2 * kb + 1) ^ 2 =
        2 * (2 * a' ^ 2 + 2 * kb ^ 2 + 2 * kb) + 1 := by ring
    omega
  have he_odd : e % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one e with he0 | he1
    · exfalso
      obtain ⟨ke, rfl⟩ : ∃ k, e = 2 * k := ⟨e / 2, by omega⟩
      set S : ℤ := (2 * a') ^ 2 + (2 * kb + 1) ^ 2
      obtain ⟨ks, hks⟩ : ∃ k, S = 2 * k + 1 := ⟨S / 2, by omega⟩
      have hid : (2 * ke) ^ 2 - ((2 * a') * (2 * kb + 1)) ^ 2 - (2 * ks + 1) ^ 2 =
          2 * (2 * ke ^ 2 - 2 * a' ^ 2 * (2 * kb + 1) ^ 2 - 2 * ks ^ 2 - 2 * ks) - 1 := by ring
      have heq' : S ^ 2 + ((2 * a') * (2 * kb + 1)) ^ 2 = (2 * ke) ^ 2 := heq
      rw [hks] at heq'; omega
    · exact he1
  let U : ℤ := (e - ((2 * a') ^ 2 + (2 * kb + 1) ^ 2)) / 2
  let V : ℤ := (e + ((2 * a') ^ 2 + (2 * kb + 1) ^ 2)) / 2
  have h2U : 2 * U = e - ((2 * a') ^ 2 + (2 * kb + 1) ^ 2) := by dsimp [U]; omega
  have h2V : 2 * V = e + ((2 * a') ^ 2 + (2 * kb + 1) ^ 2) := by dsimp [V]; omega
  have hVU_sub : V - U = (2 * a') ^ 2 + (2 * kb + 1) ^ 2 := by omega
  have hUV_mul : U * V = (a' * (2 * kb + 1)) ^ 2 := by
    have h4 : 4 * (U * V) = 4 * (a' * (2 * kb + 1)) ^ 2 := by
      calc 4 * (U * V) = (2 * U) * (2 * V) := by ring
        _ = e ^ 2 - ((2 * a') ^ 2 + (2 * kb + 1) ^ 2) ^ 2 := by rw [h2U, h2V]; ring
        _ = 4 * (a' * (2 * kb + 1)) ^ 2 := by linear_combination -heq
    linarith
  have hV_pos : 0 < V := by
    have hsq_pos : 0 < (2 * a') ^ 2 + (2 * kb + 1) ^ 2 := by nlinarith
    omega
  have hU_pos : 0 < U :=
    pos_of_mul_pos_left (hUV_mul ▸ sq_pos_of_pos (mul_pos ha'_pos hb_pos')) (le_of_lt hV_pos)
  have hUV_gcd : Int.gcd U V = 1 := by
    by_contra hne
    have hg_ne : Int.gcd U V ≠ 0 := fun hg0 ↦ by
      have hU0 : U = 0 := (Int.gcd_eq_zero_iff.mp hg0).1; omega
    let p : ℕ := (Int.gcd U V).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp_prime_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hp_dvd_g : (p : ℤ) ∣ (Int.gcd U V : ℤ) := Int.ofNat_dvd.mpr (Nat.minFac_dvd _)
    have hp_dvd_U : (p : ℤ) ∣ U := dvd_trans hp_dvd_g (Int.gcd_dvd_left U V)
    have hp_dvd_V : (p : ℤ) ∣ V := dvd_trans hp_dvd_g (Int.gcd_dvd_right U V)
    have hp_dvd_sum : (p : ℤ) ∣ (2 * a') ^ 2 + (2 * kb + 1) ^ 2 :=
      hVU_sub ▸ dvd_sub hp_dvd_V hp_dvd_U
    have hp_dvd_prod : (p : ℤ) ∣ a' * (2 * kb + 1) :=
      hp_prime_int.dvd_of_dvd_pow (hUV_mul ▸ dvd_mul_of_dvd_left hp_dvd_U V)
    rcases hp_prime_int.dvd_or_dvd hp_dvd_prod with hp_a' | hp_b
    · have hp_a : (p : ℤ) ∣ 2 * a' := dvd_mul_of_dvd_right hp_a' 2
      have hp_b : (p : ℤ) ∣ 2 * kb + 1 := hp_prime_int.dvd_of_dvd_pow (by
        have h := dvd_sub hp_dvd_sum (dvd_trans hp_a (dvd_pow_self _ (by decide : 2 ≠ 0)))
        simpa using h)
      exact hp.not_dvd_one (hab ▸ Int.dvd_gcd hp_a hp_b)
    · have hp_a : (p : ℤ) ∣ 2 * a' := hp_prime_int.dvd_of_dvd_pow (by
        have h := dvd_sub hp_dvd_sum (dvd_trans hp_b (dvd_pow_self _ (by decide : 2 ≠ 0)))
        simpa using h)
      exact hp.not_dvd_one (hab ▸ Int.dvd_gcd hp_a hp_b)
  exact ⟨U, V, hU_pos, hV_pos, hUV_gcd, by rw [ha'_eq]; exact hUV_mul, hVU_sub, by omega⟩

private lemma descent_factors_pqrs {a b e : ℤ}
    (ha_pos : 0 < a) (hb_pos : 0 < b) (he_pos : 0 < e)
    (hab : Int.gcd a b = 1) (ha_even : a % 2 = 0) (hb_odd : b % 2 = 1)
    (heq : (a ^ 2 + b ^ 2) ^ 2 + (a * b) ^ 2 = e ^ 2) :
    ∃ p s r q : ℤ,
      0 < p ∧ 0 < s ∧ 0 < r ∧ 0 < q ∧
      Int.gcd p s = 1 ∧ Int.gcd q r = 1 ∧
      a = 2 * p * q ∧ b = s * r ∧ r % 2 = 1 ∧
      p ^ 2 * (4 * q ^ 2 + r ^ 2) = s ^ 2 * (q ^ 2 - r ^ 2) := by
  obtain ⟨U, V, hU_pos, hV_pos, hUV_gcd, hUV_mul, hVU_sub, _⟩ :=
    coprime_factors_of_descent ha_pos hb_pos he_pos hab ha_even hb_odd heq
  obtain ⟨u, hu_pos, rfl⟩ := pos_sq_of_coprime_mul_eq_sq hU_pos hV_pos hUV_gcd hUV_mul
  have hVU_gcd : Int.gcd V (u ^ 2) = 1 := by rw [Int.gcd_comm]; exact hUV_gcd
  have hVU_mul : V * u ^ 2 = ((a / 2) * b) ^ 2 := by rw [mul_comm]; exact hUV_mul
  obtain ⟨v, hv_pos, rfl⟩ := pos_sq_of_coprime_mul_eq_sq hV_pos hU_pos hVU_gcd hVU_mul
  have huv_gcd : Int.gcd u v = 1 := gcd_eq_one_of_sq hUV_gcd
  obtain ⟨a', ha_eq⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
  have ha'_eq : a / 2 = a' := by omega
  have ha'_pos : 0 < a' := by omega
  have huv_eq : u * v = b * a' := by
    have hsq : (u * v) ^ 2 = (b * a') ^ 2 := by
      calc (u * v) ^ 2 = u ^ 2 * v ^ 2 := by ring
        _ = ((a / 2) * b) ^ 2 := hUV_mul
        _ = (b * a') ^ 2 := by rw [ha'_eq]; ring
    have huv_pos : 0 < u * v := mul_pos hu_pos hv_pos
    have hba'_pos : 0 < b * a' := mul_pos hb_pos ha'_pos
    nlinarith
  have hba'_gcd : Int.gcd b a' = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← hab]
    have hda' : (Int.gcd b a' : ℤ) ∣ a' := Int.gcd_dvd_right b a'
    exact Int.dvd_gcd (by rw [ha_eq]; exact dvd_mul_of_dvd_right hda' 2) (Int.gcd_dvd_left b a')
  obtain ⟨p, s, r, q, hp_pos, hs_pos, hr_pos, hq_pos, hps, hrq, hu_eq, hv_eq, hb_eq, ha'_eq2⟩ :=
    exists_pos_coprime_factorization_of_mul_eq hu_pos hb_pos ha'_pos huv_gcd huv_eq
  have hqr : Int.gcd q r = 1 := by rw [Int.gcd_comm]; exact hrq
  have hr_odd : r % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one r with hr0 | hr1
    · exfalso; obtain ⟨kr, rfl⟩ : ∃ k, r = 2 * k := ⟨r / 2, by omega⟩
      have hid : s * (2 * kr) = 2 * (s * kr) := by ring
      omega
    · exact hr1
  have hps_rel : p ^ 2 * (4 * q ^ 2 + r ^ 2) = s ^ 2 * (q ^ 2 - r ^ 2) := by
    have h1 : (2 * (p * q)) ^ 2 + (s * r) ^ 2 = (s * q) ^ 2 - (p * r) ^ 2 := by
      rw [← ha'_eq2, ← ha_eq, ← hb_eq, ← hv_eq, ← hu_eq]; exact hVU_sub.symm
    linear_combination h1
  refine ⟨p, s, r, q, hp_pos, hs_pos, hr_pos, hq_pos, hps, hqr, ?_, hb_eq, hr_odd, hps_rel⟩
  rw [ha_eq, ha'_eq2]; ring

private lemma k_eq_five_of_pqrs_rel {p s r q k : ℤ}
    (hk_pos : 0 < k) (hqr : Int.gcd q r = 1) (hr_odd : r % 2 = 1)
    (hk_sub : q ^ 2 - r ^ 2 = p ^ 2 * k) (hk_add : 4 * q ^ 2 + r ^ 2 = k * s ^ 2) :
    k = 5 := by
  have hk_5q : k * (s ^ 2 + p ^ 2) = 5 * q ^ 2 := by
    calc k * (s ^ 2 + p ^ 2) = k * s ^ 2 + p ^ 2 * k := by ring
      _ = (4 * q ^ 2 + r ^ 2) + (q ^ 2 - r ^ 2) := by rw [hk_add, hk_sub]
      _ = 5 * q ^ 2 := by ring
  have hk_5r : k * (s ^ 2 - 4 * p ^ 2) = 5 * r ^ 2 := by
    calc k * (s ^ 2 - 4 * p ^ 2) = k * s ^ 2 - 4 * (p ^ 2 * k) := by ring
      _ = (4 * q ^ 2 + r ^ 2) - 4 * (q ^ 2 - r ^ 2) := by rw [hk_add, hk_sub]
      _ = 5 * r ^ 2 := by ring
  have hk_dvd_5 : k ∣ 5 := by
    obtain ⟨u₀, v₀, huv₀⟩ := (Int.isCoprime_iff_gcd_eq_one.mpr hqr).pow
    refine ⟨u₀ * (s ^ 2 + p ^ 2) + v₀ * (s ^ 2 - 4 * p ^ 2), ?_⟩
    calc (5 : ℤ) = 5 * (u₀ * q ^ 2 + v₀ * r ^ 2) := by rw [huv₀]; ring
      _ = u₀ * (5 * q ^ 2) + v₀ * (5 * r ^ 2) := by ring
      _ = u₀ * (k * (s ^ 2 + p ^ 2)) + v₀ * (k * (s ^ 2 - 4 * p ^ 2)) := by rw [hk_5q, hk_5r]
      _ = k * (u₀ * (s ^ 2 + p ^ 2) + v₀ * (s ^ 2 - 4 * p ^ 2)) := by ring
  have hk_nat_dvd : k.toNat ∣ 5 := by
    rw [← Int.ofNat_dvd, Int.toNat_of_nonneg (le_of_lt hk_pos)]; exact hk_dvd_5
  have hk_le : k.toNat ≤ 5 := Nat.le_of_dvd (by decide) hk_nat_dvd
  have hk_eq_toNat : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (le_of_lt hk_pos)
  have hk_cases : k = 1 ∨ k = 5 := by interval_cases hkn : k.toNat <;> simp_all
  rcases hk_cases with rfl | rfl
  · exfalso
    have hq_odd : q % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one q with hq0 | hq1
      · exfalso
        obtain ⟨kq, rfl⟩ : ∃ x, q = 2 * x := ⟨q / 2, by omega⟩
        obtain ⟨kr, rfl⟩ : ∃ x, r = 2 * x + 1 := ⟨r / 2, by omega⟩
        have hid : (2 * kq) ^ 2 - (2 * kr + 1) ^ 2 = 4 * (kq ^ 2 - kr ^ 2 - kr) - 1 := by ring
        rcases Int.emod_two_eq_zero_or_one p with hp0 | hp1
        · obtain ⟨kp, rfl⟩ : ∃ x, p = 2 * x := ⟨p / 2, by omega⟩
          have hidp : (2 * kp) ^ 2 * 1 = 4 * kp ^ 2 := by ring
          omega
        · obtain ⟨kp, rfl⟩ : ∃ x, p = 2 * x + 1 := ⟨p / 2, by omega⟩
          have hidp : (2 * kp + 1) ^ 2 * 1 = 4 * (kp ^ 2 + kp) + 1 := by ring
          omega
      · exact hq1
    obtain ⟨kq, rfl⟩ : ∃ x, q = 2 * x + 1 := ⟨q / 2, by omega⟩
    obtain ⟨kr, rfl⟩ : ∃ x, r = 2 * x + 1 := ⟨r / 2, by omega⟩
    obtain ⟨qq, hq2⟩ := odd_sq_eq_eight_mul_add_one kq
    obtain ⟨qr, hr2⟩ := odd_sq_eq_eight_mul_add_one kr
    have hlhs : 4 * (2 * kq + 1) ^ 2 + (2 * kr + 1) ^ 2 = 8 * (4 * qq + qr) + 5 := by
      rw [hq2, hr2]; ring
    exact not_eight_mul_add_five_eq_sq (4 * qq + qr) s
      (hlhs.symm.trans (hk_add.trans (one_mul _)))
  · rfl

private lemma gcd_two_mul_odd_eq_one {p s r : ℤ}
    (hps : Int.gcd p s = 1) (hr_odd : r % 2 = 1) (hpr_s : (2 * p) ^ 2 + r ^ 2 = s ^ 2) :
    Int.gcd (2 * p) r = 1 := by
  apply Nat.eq_one_of_dvd_one
  by_contra hne
  have hg_ne_zero : Int.gcd (2 * p) r ≠ 0 := fun hg0 ↦ by
    have hr0 : r = 0 := (Int.gcd_eq_zero_iff.mp hg0).2; omega
  have hg_ne_one : Int.gcd (2 * p) r ≠ 1 := fun h1 ↦ hne (by rw [h1])
  let d : ℕ := (Int.gcd (2 * p) r).minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hd_prime_int : Prime (d : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hd)
  have hd_dvd_g : (d : ℤ) ∣ (Int.gcd (2 * p) r : ℤ) := Int.ofNat_dvd.mpr (Nat.minFac_dvd _)
  have hd_dvd_2p : (d : ℤ) ∣ 2 * p := dvd_trans hd_dvd_g (Int.gcd_dvd_left (2 * p) r)
  have hd_dvd_r : (d : ℤ) ∣ r := dvd_trans hd_dvd_g (Int.gcd_dvd_right (2 * p) r)
  have hd_dvd_p : (d : ℤ) ∣ p := by
    rcases hd_prime_int.dvd_or_dvd hd_dvd_2p with hd2 | hdp
    · exfalso
      have hd_eq_2 : d = 2 := ((Nat.prime_two.dvd_iff_eq hd.ne_one).mp (Int.ofNat_dvd.mp hd2)).symm
      rw [hd_eq_2] at hd_dvd_r; omega
    · exact hdp
  have hd_dvd_s2 : (d : ℤ) ∣ s ^ 2 := by
    rw [← hpr_s]
    exact dvd_add (dvd_trans hd_dvd_2p (dvd_pow_self _ (by decide : 2 ≠ 0)))
      (dvd_trans hd_dvd_r (dvd_pow_self _ (by decide : 2 ≠ 0)))
  have hd_gcd : d ∣ Int.gcd p s := Int.dvd_gcd hd_dvd_p (hd_prime_int.dvd_of_dvd_pow hd_dvd_s2)
  rw [hps] at hd_gcd; exact hd.not_dvd_one hd_gcd

/-! ### Fermat's Infinite Descent for $(a^2 + b^2)^2 + (ab)^2 = e^2$ -/

private lemma descent_step_even_odd {a b e : ℤ}
    (ha_pos : 0 < a) (hb_pos : 0 < b) (he_pos : 0 < e)
    (hab : Int.gcd a b = 1) (ha_even : a % 2 = 0) (hb_odd : b % 2 = 1)
    (heq : (a ^ 2 + b ^ 2) ^ 2 + (a * b) ^ 2 = e ^ 2) :
    ∃ m n q : ℤ,
      Int.gcd m n = 1 ∧ m ≠ 0 ∧ n ≠ 0 ∧
      (m ^ 2 + n ^ 2) ^ 2 + (m * n) ^ 2 = q ^ 2 ∧
      m.natAbs + n.natAbs < a.natAbs + b.natAbs := by
  obtain ⟨p, s, r, q, hp_pos, _, _, hq_pos, hps, hqr, ha_eq, _, hr_odd, hps_rel⟩ :=
    descent_factors_pqrs ha_pos hb_pos he_pos hab ha_even hb_odd heq
  have hp2s2_cop : IsCoprime (p ^ 2) (s ^ 2) :=
    (Int.isCoprime_iff_gcd_eq_one.mpr hps).pow
  obtain ⟨k, hk_sub⟩ : p ^ 2 ∣ q ^ 2 - r ^ 2 :=
    hp2s2_cop.dvd_of_dvd_mul_left ⟨4 * q ^ 2 + r ^ 2, by linarith⟩
  have hk_add : 4 * q ^ 2 + r ^ 2 = k * s ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hp_pos))
    calc p ^ 2 * (4 * q ^ 2 + r ^ 2) = s ^ 2 * (q ^ 2 - r ^ 2) := hps_rel
      _ = s ^ 2 * (p ^ 2 * k) := by rw [hk_sub]
      _ = p ^ 2 * (k * s ^ 2) := by ring
  have hk_pos : 0 < k := by
    have hpos : 0 < k * s ^ 2 := by rw [← hk_add]; positivity
    exact pos_of_mul_pos_left hpos (sq_nonneg s)
  have hk_eq_5 : k = 5 := k_eq_five_of_pqrs_rel hk_pos hqr hr_odd hk_sub hk_add
  rw [hk_eq_5] at hk_sub hk_add
  have hps_q : p ^ 2 + s ^ 2 = q ^ 2 := by linarith
  have hpr_s : (2 * p) ^ 2 + r ^ 2 = s ^ 2 := by linarith
  have hpyth : PythagoreanTriple (2 * p) r s := by
    change (2 * p) * (2 * p) + r * r = s * s; linear_combination hpr_s
  obtain ⟨m, n, hmn_gcd, _, h2p_eq, hr_eq⟩ :=
    pythagorean_even_odd_params hpyth (gcd_two_mul_odd_eq_one hps hr_odd hpr_s) hr_odd
  have hp_eq : p = m * n := by linarith
  have hm_ne : m ≠ 0 := fun hm0 ↦ by rw [hm0, zero_mul] at hp_eq; omega
  have hn_ne : n ≠ 0 := fun hn0 ↦ by rw [hn0, mul_zero] at hp_eq; omega
  have hs2_eq : s ^ 2 = (m ^ 2 + n ^ 2) ^ 2 := by
    calc s ^ 2 = (2 * p) ^ 2 + r ^ 2 := hpr_s.symm
      _ = (2 * (m * n)) ^ 2 + (m ^ 2 - n ^ 2) ^ 2 := by rw [hp_eq, hr_eq]
      _ = (m ^ 2 + n ^ 2) ^ 2 := by ring
  have hdesc_eq : (m ^ 2 + n ^ 2) ^ 2 + (m * n) ^ 2 = q ^ 2 := by
    calc (m ^ 2 + n ^ 2) ^ 2 + (m * n) ^ 2 = s ^ 2 + p ^ 2 := by rw [← hs2_eq, ← hp_eq]
      _ = q ^ 2 := by linarith
  have hdec : m.natAbs + n.natAbs < a.natAbs + b.natAbs := by
    have hm_ge : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm_ne
    have hn_ge : 1 ≤ n.natAbs := Int.natAbs_pos.mpr hn_ne
    have hq_ge : 1 ≤ q.natAbs := Int.natAbs_pos.mpr (ne_of_gt hq_pos)
    have hb_ge : 1 ≤ b.natAbs := Int.natAbs_pos.mpr (ne_of_gt hb_pos)
    have hp_abs : p.natAbs = m.natAbs * n.natAbs := by rw [hp_eq, Int.natAbs_mul]
    have ha_abs : a.natAbs = 2 * p.natAbs * q.natAbs := by
      rw [ha_eq, Int.natAbs_mul, Int.natAbs_mul]; rfl
    have h1 : 1 * n.natAbs ≤ m.natAbs * n.natAbs := Nat.mul_le_mul_right n.natAbs hm_ge
    have h2 : m.natAbs * 1 ≤ m.natAbs * n.natAbs := Nat.mul_le_mul_left m.natAbs hn_ge
    have h3 : (2 * p.natAbs) * 1 ≤ (2 * p.natAbs) * q.natAbs :=
      Nat.mul_le_mul_left (2 * p.natAbs) hq_ge
    omega
  exact ⟨m, n, q, hmn_gcd, hm_ne, hn_ne, hdesc_eq, hdec⟩

private lemma no_pos_solution_sq_add_sq_sq_add_mul_sq :
    ∀ N : ℕ, ∀ a b e : ℤ,
      a.natAbs + b.natAbs ≤ N → 0 < a → 0 < b → Int.gcd a b = 1 →
      (a ^ 2 + b ^ 2) ^ 2 + (a * b) ^ 2 ≠ e ^ 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro a b e hN ha_pos hb_pos hab heq
    have he₁_pos : 0 < (e.natAbs : ℤ) := by
      rcases Nat.eq_zero_or_pos e.natAbs with he0 | he_pos
      · have he_zero : e = 0 := Int.natAbs_eq_zero.mp he0
        rw [he_zero] at heq
        have hpos : 0 < (a ^ 2 + b ^ 2) ^ 2 + (a * b) ^ 2 := by positivity
        linarith
      · exact Int.natCast_pos.mpr he_pos
    have heq₁ : (a ^ 2 + b ^ 2) ^ 2 + (a * b) ^ 2 = (e.natAbs : ℤ) ^ 2 := by
      rw [Int.natAbs_sq]; exact heq
    have step : ∀ {x y : ℤ}, 0 < x → 0 < y → Int.gcd x y = 1 → x % 2 = 0 → y % 2 = 1 →
        (x ^ 2 + y ^ 2) ^ 2 + (x * y) ^ 2 = (e.natAbs : ℤ) ^ 2 →
        x.natAbs + y.natAbs ≤ N → False := by
      intro x y hx hy hxy hx0 hy1 hxy_eq hxyN
      obtain ⟨m, n, q, hmn_gcd, hm_ne, hn_ne, hdesc_eq, hdec⟩ :=
        descent_step_even_odd hx hy he₁_pos hxy hx0 hy1 hxy_eq
      exact ih (m.natAbs + n.natAbs) (lt_of_lt_of_le hdec hxyN)
        (m.natAbs : ℤ) (n.natAbs : ℤ) q (by omega)
        (Int.natCast_pos.mpr (Int.natAbs_pos.mpr hm_ne))
        (Int.natCast_pos.mpr (Int.natAbs_pos.mpr hn_ne))
        (by rw [Int.gcd_natCast_natCast]; exact hmn_gcd)
        (by rw [Int.natAbs_sq, Int.natAbs_sq, mul_pow, Int.natAbs_sq, Int.natAbs_sq]
            linear_combination hdesc_eq)
    rcases Int.emod_two_eq_zero_or_one a with ha0 | ha1 <;>
      rcases Int.emod_two_eq_zero_or_one b with hb0 | hb1
    · have h2dvd : (2 : ℕ) ∣ Int.gcd a b :=
        Int.dvd_gcd (Int.dvd_of_emod_eq_zero ha0) (Int.dvd_of_emod_eq_zero hb0)
      rw [hab] at h2dvd; omega
    · exact step ha_pos hb_pos hab ha0 hb1 heq₁ hN
    · exact step hb_pos ha_pos (by rw [Int.gcd_comm]; exact hab) hb0 ha1
        (by linear_combination heq₁) (by omega)
    · exact not_sq_add_sq_sq_add_mul_sq_of_odd ha1 hb1 heq

/-- **Fermat's Infinite Descent (Theorem 1 Core)**: The Diophantine equation
$(a^2 + b^2)^2 + (ab)^2 = e^2$ has no integer solutions with $\gcd(a, b) = 1$, $a \ne 0$, and
$b \ne 0$. -/
theorem no_solution_sq_add_sq_sq_add_mul_sq {a b e : ℤ}
    (hab : Int.gcd a b = 1) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a ^ 2 + b ^ 2) ^ 2 + (a * b) ^ 2 ≠ e ^ 2 := by
  intro heq
  apply no_pos_solution_sq_add_sq_sq_add_mul_sq (a.natAbs + b.natAbs)
    (a.natAbs : ℤ) (b.natAbs : ℤ) e (by omega)
    (Int.natCast_pos.mpr (Int.natAbs_pos.mpr ha))
    (Int.natCast_pos.mpr (Int.natAbs_pos.mpr hb))
    (by rw [Int.gcd_natCast_natCast]; exact hab)
  rw [Int.natAbs_sq, Int.natAbs_sq, mul_pow, Int.natAbs_sq, Int.natAbs_sq]
  linear_combination heq

/-! ### Theorem 1: Non-Existence on the Edge Lines of the Unit Square -/

private lemma gcd_two_of_gcd_three_self {y z : ℤ} (h : Int.gcd z (Int.gcd y z) = 1) :
    Int.gcd z y = 1 := by
  apply Nat.eq_one_of_dvd_one
  rw [← h]
  exact Int.dvd_gcd (Int.gcd_dvd_left z y) (Int.ofNat_dvd_left.mpr (Int.dvd_gcd
    (Int.gcd_dvd_right z y) (Int.gcd_dvd_left z y)))

private lemma gcd_sub_self {y z : ℤ} (h : Int.gcd z y = 1) : Int.gcd z (z - y) = 1 := by
  apply Nat.eq_one_of_dvd_one
  rw [← h]
  exact Int.dvd_gcd (Int.gcd_dvd_left z (z - y)) (by
    have h1 := dvd_sub (Int.gcd_dvd_left z (z - y)) (Int.gcd_dvd_right z (z - y))
    simpa using h1)

private lemma int_eq_zero_of_div_eq_zero {x z : ℤ} (hz : (z : ℝ) ≠ 0)
    (h : (x : ℝ) / (z : ℝ) = 0) : x = 0 := by
  rw [div_eq_zero_iff] at h
  rcases h with hx0 | hz0
  · rw [← Int.cast_zero] at hx0; exact Int.cast_injective hx0
  · exact absurd hz0 hz

private lemma int_eq_of_div_eq_one {x z : ℤ} (hz : (z : ℝ) ≠ 0)
    (h : (x : ℝ) / (z : ℝ) = 1) : x = z := by
  rw [div_eq_one_iff_eq hz] at h; exact Int.cast_injective h

/-- **Theorem 1 (Whole Plane, Remark 1)**: No point $P \in \mathbb{R}^2$ lying on any of the four
edge lines $P\ 0 = 0$, $P\ 0 = 1$, $P\ 1 = 0$, or $P\ 1 = 1$ of the unit square has four rational
distances to the vertices of the unit square. -/
theorem no_four_rational_distances_on_edge_lines {P : EuclideanSpace ℝ (Fin 2)}
    (hedge : P 0 = 0 ∨ P 0 = 1 ∨ P 1 = 0 ∨ P 1 = 1) :
    ¬ HasFourRationalVertexDistances P := by
  intro hP
  obtain ⟨x, y, z, hprim, hxP, hyP⟩ := exists_primitive_integral_square_of_rational hP
  have hz_ne : (z : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hprim.1)
  have hedge_int : x = 0 ∨ x = z ∨ y = 0 ∨ y = z := by
    rcases hedge with h | h | h | h
    · exact Or.inl (int_eq_zero_of_div_eq_zero hz_ne (hxP ▸ h))
    · exact Or.inr (Or.inl (int_eq_of_div_eq_one hz_ne (hxP ▸ h)))
    · exact Or.inr (Or.inr (Or.inl (int_eq_zero_of_div_eq_zero hz_ne (hyP ▸ h))))
    · exact Or.inr (Or.inr (Or.inr (int_eq_of_div_eq_one hz_ne (hyP ▸ h))))
  obtain ⟨y₀, hprim₀⟩ : ∃ y₀ : ℤ, IsPrimitiveIntegralSquareSolution z y₀ z := by
    rcases hedge_int with rfl | rfl | rfl | rfl
    · exact ⟨y, by simpa using hprim.reflect_fst⟩
    · exact ⟨y, hprim⟩
    · exact ⟨x, by simpa using hprim.reflect_snd.swap⟩
    · exact ⟨x, hprim.swap⟩
  obtain ⟨hz_even, hzy_opp⟩ := hprim₀.even_z_and_opposite_parity
  have hz_mod2 : z % 2 = 0 := Int.emod_eq_zero_of_dvd hz_even
  have hy₀_odd : y₀ % 2 = 1 := by omega
  have hzy₀_gcd : Int.gcd z y₀ = 1 := gcd_two_of_gcd_three_self hprim₀.2.1
  have hz4 : (4 : ℤ) ∣ z := by
    obtain ⟨r₁, hr₁⟩ := hprim₀.2.2.1
    have hpyth : PythagoreanTriple z y₀ r₁ := by
      change z * z + y₀ * y₀ = r₁ * r₁; linear_combination hr₁
    obtain ⟨u, v, _, huv_par, hz_uv, _⟩ :=
      pythagorean_even_odd_params hpyth hzy₀_gcd hy₀_odd
    rcases huv_par with ⟨hu0, _⟩ | ⟨_, hv0⟩
    · obtain ⟨ku, rfl⟩ : ∃ k, u = 2 * k := ⟨u / 2, by omega⟩
      exact ⟨ku * v, by rw [hz_uv]; ring⟩
    · obtain ⟨kv, rfl⟩ : ∃ k, v = 2 * k := ⟨v / 2, by omega⟩
      exact ⟨u * kv, by rw [hz_uv]; ring⟩
  obtain ⟨a, b, c, d, hab, hcd, _, _, _, hz_eq1, _, _, hz_eq2⟩ :=
    exists_abcd_of_primitive_integral_square hprim₀ hzy₀_gcd (gcd_sub_self hzy₀_gcd)
      hz_mod2 hy₀_odd hz4
  have hz_pos : 0 < z := hprim₀.1
  have ha_ne : a ≠ 0 := fun h ↦ by rw [h] at hz_eq1; simp at hz_eq1; omega
  have hb_ne : b ≠ 0 := fun h ↦ by rw [h] at hz_eq1; simp at hz_eq1; omega
  have hd_ne : d ≠ 0 := fun h ↦ by rw [h] at hz_eq1; simp at hz_eq1; omega
  have habcd_eq : 2 * a * b * c * d = (a ^ 2 + b ^ 2) * (c ^ 2 - d ^ 2) :=
    hz_eq1.symm.trans hz_eq2
  have hd_dvd_a2b2 : d ∣ a ^ 2 + b ^ 2 := by
    have hd_dvd_c2 : d ∣ (a ^ 2 + b ^ 2) * c ^ 2 := by
      have hid : (a ^ 2 + b ^ 2) * c ^ 2 =
          (a ^ 2 + b ^ 2) * (c ^ 2 - d ^ 2) + d * ((a ^ 2 + b ^ 2) * d) := by ring
      rw [hid]
      exact dvd_add ⟨2 * a * b * c, by linear_combination -habcd_eq⟩ (dvd_mul_right d _)
    have hdc2_cop : IsCoprime d (c ^ 2) :=
      (Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact hcd)).pow_right
    exact hdc2_cop.dvd_of_dvd_mul_right hd_dvd_c2
  obtain ⟨e, he⟩ : d ∣ (a ^ 2 + b ^ 2) * c - a * b * d :=
    dvd_sub (dvd_mul_of_dvd_left hd_dvd_a2b2 c) ⟨a * b, by ring⟩
  have hsq_id : d ^ 2 * ((a ^ 2 + b ^ 2) ^ 2 + (a * b) ^ 2) = d ^ 2 * e ^ 2 := by
    calc d ^ 2 * ((a ^ 2 + b ^ 2) ^ 2 + (a * b) ^ 2)
        = ((a ^ 2 + b ^ 2) * c - a * b * d) ^ 2 := by
            linear_combination (a ^ 2 + b ^ 2) * habcd_eq
      _ = d ^ 2 * e ^ 2 := by rw [he]; ring
  exact no_solution_sq_add_sq_sq_add_mul_sq hab ha_ne hb_ne
    (mul_left_cancel₀ (pow_ne_zero 2 hd_ne) hsq_id)

/-- **Theorem 1 (Unit Square)**: No point on the edges of the unit square $[0, 1]^2$ has four
rational distances to the vertices of the unit square. -/
theorem no_four_rational_distances_on_unit_square_edges {P : EuclideanSpace ℝ (Fin 2)}
    (_hmem : P ∈ unitSquareSet) (hedge : P 0 = 0 ∨ P 0 = 1 ∨ P 1 = 0 ∨ P 1 = 1) :
    ¬ HasFourRationalVertexDistances P :=
  no_four_rational_distances_on_edge_lines hedge

end Papers.arxiv_2105_05250
