module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Enste, "Simple proof of the
   integrality of the Somos-5 sequence", arXiv:2105.03524, https://arxiv.org/abs/2105.03524.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.ModEq

/-!
# Arithmetic and Modular Coprimality Lemmas for Somos-5

Elementary divisibility, greatest common divisor, and zero-congruence lemmas used in Anton Enste's
proof of the integrality and predecessor-coprimality of the Somos-5 sequence (`arXiv:2105.03524`).

## Main declarations

- `euclid_dvd_of_dvd_mul`: Euclid's lemma for natural numbers (`d ∣ m * n` and `Nat.gcd d m = 1`
  implies `d ∣ n`).
- `gcd_mul_right_eq_one_iff`: coprimality with a product `Nat.gcd a (x * y) = 1` iff
  `Nat.gcd a x = 1` and `Nat.gcd a y = 1`.
- `gcd_mul_eq_one_iff`: coprimality of two products `Nat.gcd (a * b) (x * y) = 1` iff all four
  cross pairs `(a, x)`, `(a, y)`, `(b, x)`, `(b, y)` have `gcd = 1`.
- `gcd_add_self_left_eq_one_iff`, `gcd_add_self_right_eq_one_iff`: invariance of `Nat.gcd x y = 1`
  under adding one argument to the other.
- `mul_modEq_zero_iff_of_gcd_eq_one`, `modEq_zero_iff_of_mul_modEq`: invariance of vanishing modulo
  `z` under multiplication by `b` with `Nat.gcd b z = 1`.

## Source correspondence

- `main.tex` (`arXiv:2105.03524`, 2021-05-07):
  - Unlabelled Lemma (Euclid's Lemma, lines 59--62): `euclid_dvd_of_dvd_mul`.
  - Lemma (``, lines 64--110): `gcd_mul_right_eq_one_iff`.
  - Lemma (``, lines 112--138): `gcd_mul_eq_one_iff`.
  - Lemma (``, lines 140--170): `gcd_add_self_left_eq_one_iff` and
    `gcd_add_self_right_eq_one_iff`.
  - Lemma (``, lines 270--291): `mul_modEq_zero_iff_of_gcd_eq_one` and
    `modEq_zero_iff_of_mul_modEq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_03524

/-- Euclid's lemma: if `d ∣ m * n` and `Nat.gcd d m = 1`, then `d ∣ n`. -/
theorem euclid_dvd_of_dvd_mul {d m n : ℕ} (hd : d ∣ m * n) (hg : Nat.gcd d m = 1) : d ∣ n :=
  (Nat.coprime_iff_gcd_eq_one.mpr hg).dvd_of_dvd_mul_left hd

/-- Characterization of coprimality to a product: for `a x y : ℕ`,
`Nat.gcd a x = 1 ∧ Nat.gcd a y = 1` if and only if `Nat.gcd a (x * y) = 1`. -/
theorem gcd_mul_right_eq_one_iff (a x y : ℕ) :
    (Nat.gcd a x = 1 ∧ Nat.gcd a y = 1) ↔ Nat.gcd a (x * y) = 1 := by
  constructor
  · rintro ⟨hax, hay⟩
    set d := Nat.gcd a (x * y)
    have hda : d ∣ a := Nat.gcd_dvd_left a (x * y)
    have hdxy : d ∣ x * y := Nat.gcd_dvd_right a (x * y)
    set e := Nat.gcd d x
    have hed : e ∣ d := Nat.gcd_dvd_left d x
    have hex : e ∣ x := Nat.gcd_dvd_right d x
    have hea : e ∣ a := dvd_trans hed hda
    have he1 : e = 1 := by
      have hedvd : e ∣ Nat.gcd a x := Nat.dvd_gcd hea hex
      rw [hax] at hedvd
      exact Nat.eq_one_of_dvd_one hedvd
    have hdy : d ∣ y := euclid_dvd_of_dvd_mul hdxy he1
    have hddvd : d ∣ Nat.gcd a y := Nat.dvd_gcd hda hdy
    rw [hay] at hddvd
    exact Nat.eq_one_of_dvd_one hddvd
  · intro haxy
    constructor
    · have hd : Nat.gcd a x ∣ Nat.gcd a (x * y) :=
        Nat.dvd_gcd (Nat.gcd_dvd_left a x) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right a x) y)
      rw [haxy] at hd
      exact Nat.eq_one_of_dvd_one hd
    · have hd : Nat.gcd a y ∣ Nat.gcd a (x * y) :=
        Nat.dvd_gcd (Nat.gcd_dvd_left a y) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right a y) x)
      rw [haxy] at hd
      exact Nat.eq_one_of_dvd_one hd

/-- Characterization of coprimality of two products: for `a b x y : ℕ`,
`Nat.gcd a x = 1 ∧ Nat.gcd a y = 1 ∧ Nat.gcd b x = 1 ∧ Nat.gcd b y = 1`
if and only if `Nat.gcd (a * b) (x * y) = 1`. -/
theorem gcd_mul_eq_one_iff (a b x y : ℕ) :
    (Nat.gcd a x = 1 ∧ Nat.gcd a y = 1 ∧ Nat.gcd b x = 1 ∧ Nat.gcd b y = 1) ↔
      Nat.gcd (a * b) (x * y) = 1 := by
  have h1 : (Nat.gcd a x = 1 ∧ Nat.gcd a y = 1) ↔ Nat.gcd (x * y) a = 1 := by
    rw [gcd_mul_right_eq_one_iff a x y, Nat.gcd_comm]
  have h2 : (Nat.gcd b x = 1 ∧ Nat.gcd b y = 1) ↔ Nat.gcd (x * y) b = 1 := by
    rw [gcd_mul_right_eq_one_iff b x y, Nat.gcd_comm]
  calc
    (Nat.gcd a x = 1 ∧ Nat.gcd a y = 1 ∧ Nat.gcd b x = 1 ∧ Nat.gcd b y = 1)
      ↔ (Nat.gcd a x = 1 ∧ Nat.gcd a y = 1) ∧ (Nat.gcd b x = 1 ∧ Nat.gcd b y = 1) :=
        and_assoc.symm
    _ ↔ Nat.gcd (x * y) a = 1 ∧ Nat.gcd (x * y) b = 1 := and_congr h1 h2
    _ ↔ Nat.gcd (x * y) (a * b) = 1 := gcd_mul_right_eq_one_iff (x * y) a b
    _ ↔ Nat.gcd (a * b) (x * y) = 1 := by rw [Nat.gcd_comm]

/-- Invariance of coprimality under adding the second argument: for `x y : ℕ`,
`Nat.gcd x y = 1 ↔ Nat.gcd (x + y) y = 1`. -/
theorem gcd_add_self_left_eq_one_iff (x y : ℕ) :
    Nat.gcd x y = 1 ↔ Nat.gcd (x + y) y = 1 := by
  constructor
  · intro hxy
    set d := Nat.gcd (x + y) y
    have hdxy : d ∣ x + y := Nat.gcd_dvd_left (x + y) y
    have hdy : d ∣ y := Nat.gcd_dvd_right (x + y) y
    have hdx : d ∣ x := (Nat.dvd_add_iff_left hdy).mpr hdxy
    have hd : d ∣ Nat.gcd x y := Nat.dvd_gcd hdx hdy
    rw [hxy] at hd
    exact Nat.eq_one_of_dvd_one hd
  · intro hadd
    set d := Nat.gcd x y
    have hdx : d ∣ x := Nat.gcd_dvd_left x y
    have hdy : d ∣ y := Nat.gcd_dvd_right x y
    have hdxy : d ∣ x + y := Nat.dvd_add hdx hdy
    have hd : d ∣ Nat.gcd (x + y) y := Nat.dvd_gcd hdxy hdy
    rw [hadd] at hd
    exact Nat.eq_one_of_dvd_one hd

/-- Invariance of coprimality under adding the first argument: for `x y : ℕ`,
`Nat.gcd x y = 1 ↔ Nat.gcd x (x + y) = 1`. -/
theorem gcd_add_self_right_eq_one_iff (x y : ℕ) :
    Nat.gcd x y = 1 ↔ Nat.gcd x (x + y) = 1 := by
  rw [Nat.gcd_comm x y, Nat.gcd_comm x (x + y), add_comm x y]
  exact gcd_add_self_left_eq_one_iff y x

/-- Cancellation of a coprime multiplier in zero-congruences: if `Nat.gcd b z = 1`, then
`y ≡ 0 [MOD z] ↔ y * b ≡ 0 [MOD z]` and `¬ y ≡ 0 [MOD z] ↔ ¬ y * b ≡ 0 [MOD z]`. -/
theorem mul_modEq_zero_iff_of_gcd_eq_one {y b z : ℕ} (hg : Nat.gcd b z = 1) :
    (y ≡ 0 [MOD z] ↔ y * b ≡ 0 [MOD z]) ∧ (¬ y ≡ 0 [MOD z] ↔ ¬ y * b ≡ 0 [MOD z]) := by
  have hzero : y ≡ 0 [MOD z] ↔ y * b ≡ 0 [MOD z] := by
    rw [Nat.modEq_zero_iff_dvd, Nat.modEq_zero_iff_dvd]
    constructor
    · intro hzy
      exact dvd_mul_of_dvd_left hzy b
    · intro hzyb
      have hzb : z ∣ b * y := by simpa [mul_comm] using hzyb
      exact euclid_dvd_of_dvd_mul hzb (by simpa [Nat.gcd_comm] using hg)
  exact ⟨hzero, not_congr hzero⟩

/-- Residue-equation form of the coprime zero-congruence equivalence: given `y ≡ a [MOD z]`,
`y * b ≡ c [MOD z]`, and `Nat.gcd b z = 1`, `a ≡ 0 [MOD z] ↔ c ≡ 0 [MOD z]` and
`¬ a ≡ 0 [MOD z] ↔ ¬ c ≡ 0 [MOD z]`. -/
theorem modEq_zero_iff_of_mul_modEq {y a b c z : ℕ}
    (ha : y ≡ a [MOD z]) (hc : y * b ≡ c [MOD z]) (hg : Nat.gcd b z = 1) :
    (a ≡ 0 [MOD z] ↔ c ≡ 0 [MOD z]) ∧ (¬ a ≡ 0 [MOD z] ↔ ¬ c ≡ 0 [MOD z]) := by
  have hy : y ≡ 0 [MOD z] ↔ a ≡ 0 [MOD z] := ⟨fun h ↦ ha.symm.trans h, fun h ↦ ha.trans h⟩
  have hyb : y * b ≡ 0 [MOD z] ↔ c ≡ 0 [MOD z] := ⟨fun h ↦ hc.symm.trans h, fun h ↦ hc.trans h⟩
  have hzero : a ≡ 0 [MOD z] ↔ c ≡ 0 [MOD z] :=
    hy.symm.trans ((mul_modEq_zero_iff_of_gcd_eq_one hg).1.trans hyb)
  exact ⟨hzero, not_congr hzero⟩

end Papers.arxiv_2105_03524
