module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Jaklitsch, Thomas C. Martinez,
   Steven J. Miller, Sagnik Mukherjee, "Connections of Class Numbers to the Group Structure of
   Generalized Pythagorean Triples", arXiv:2112.03663, https://arxiv.org/abs/2112.03663.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.Zsqrtd.Basic

import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Normalized Solutions, Ellipse Group Structure, Parity, and Hensel Lifting

Foundational definitions and elementary lemmas for generalized Pythagorean triples
$x^2 + D y^2 = z^2$ and rational unit-ellipse points $G_D(\mathbb{Q})$:

1. **Normalized solutions (`IsNormalizedSolution`)**: positive integer triples $(a, b, c)$
   satisfying $a^2 + D b^2 = c^2$ and $\gcd(a, b, c) = 1$, pairwise coprimality properties
   under squarefreeness of $D$, and equivalence with nonnegative coprime triples for $D > 1$
   squarefree and $c > 1$.
2. **Ellipse group $G_D(\mathbb{Q})$ (`PellCircle`, `EllipsePoints`, `ellipseMul`)**: the unitary
   group of $\mathbb{Q}[\sqrt{-D}]$, multiplicativity of the quadratic norm, explicit inverse
   formula, identification with rational points on $x^2 + D y^2 = 1$ under ellipse
   multiplication, embedding of $\mathbb{Z}[\sqrt{-D}]$, and characterization of its unit
   subgroup $U$ ($U = \{\pm 1\}$ for $D > 1$, and $U = \{\pm 1, \pm i\}$ for $D = 1$).
3. **Parity and Hensel lifting**: oddness of $c$ when $-D \equiv 2, 3 \pmod 4$
   (`odd_c_of_isNormalizedSolution`) and simple-root Hensel lifting modulo prime powers
   $p^{k+m}$ for $1 \le m \le k$ (`hensel_lift_mod_prime_pow`).

## Main declarations

- `Papers.arxiv_2112_03663.IsNormalizedSolution`,
  `Papers.arxiv_2112_03663.isNormalizedSolution_iff_of_one_lt_of_squarefree`
- `Papers.arxiv_2112_03663.PellCircle`, `Papers.arxiv_2112_03663.ellipseMul`,
  `Papers.arxiv_2112_03663.EllipsePoints`,
  `Papers.arxiv_2112_03663.pellCircleEquivEllipsePoints`
- `Papers.arxiv_2112_03663.zsqrtdToQuadField`, `Papers.arxiv_2112_03663.pellUnits`,
  `Papers.arxiv_2112_03663.mem_pellUnits_iff_eq_one_or_neg_one`,
  `Papers.arxiv_2112_03663.mem_pellUnits_one_iff`,
  `Papers.arxiv_2112_03663.ofNormalizedSolution`,
  `Papers.arxiv_2112_03663.exists_reduced_rat_repr`,
  `Papers.arxiv_2112_03663.unique_reduced_rat_repr`
- `Papers.arxiv_2112_03663.odd_c_of_isNormalizedSolution`
- `Papers.arxiv_2112_03663.hensel_lift_mod_prime_pow`

## Source correspondence

- `generalizedpellstructure10.tex`:
  - `\label{def:normsoln}` & Eq. `\label{eq:pelleq}`: `IsNormalizedSolution`
  - Section 2 & Eq. `\label{Elliptic Multiplication}`: `PellCircle`, `ellipseMul`,
    `EllipsePoints`, `pellCircleEquivEllipsePoints`, `pellUnits`
  - `\label{lem:oddsols}`: `odd_c_of_isNormalizedSolution`
  - `\label{lem:hensel}`: `hensel_lift_mod_prime_pow`

## Formalization Notes

None in this module.
-/

@[expose] public section

open QuadraticAlgebra

namespace Papers.arxiv_2112_03663

/-! ### Normalized Solutions to $x^2 + D y^2 = z^2$ -/

/-- A positive integer triple `(a, b, c)` is a **normalized solution** to
`x ^ 2 + D * y ^ 2 = z ^ 2` when `a ^ 2 + D * b ^ 2 = c ^ 2` and `gcd(a, b, c) = 1`. -/
def IsNormalizedSolution (D a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + D * b ^ 2 = c ^ 2 ∧ Nat.gcd a (Nat.gcd b c) = 1

/-- Definitional formula for `IsNormalizedSolution`. -/
theorem isNormalizedSolution_def (D a b c : ℕ) :
    IsNormalizedSolution D a b c =
      (0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + D * b ^ 2 = c ^ 2 ∧ Nat.gcd a (Nat.gcd b c) = 1) :=
  rfl

/-- Unfolding characterization of `IsNormalizedSolution`. -/
@[simp]
theorem isNormalizedSolution_iff {D a b c : ℕ} :
    IsNormalizedSolution D a b c ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + D * b ^ 2 = c ^ 2 ∧ Nat.gcd a (Nat.gcd b c) = 1 :=
  Iff.rfl

/-- In any normalized solution `(a, b, c)`, the first two coordinates `a` and `b` are coprime. -/
theorem IsNormalizedSolution.coprime_ab {D a b c : ℕ} (h : IsNormalizedSolution D a b c) :
    Nat.gcd a b = 1 := by
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hpa : p ∣ a := dvd_trans hpdvd (Nat.gcd_dvd_left a b)
  have hpb : p ∣ b := dvd_trans hpdvd (Nat.gcd_dvd_right a b)
  have hpc2 : p ^ 2 ∣ c ^ 2 := by
    rw [← h.2.2.2.1]
    exact dvd_add (pow_dvd_pow_of_dvd hpa 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpb 2) D)
  have hpc : p ∣ c := (Nat.pow_dvd_pow_iff two_ne_zero).mp hpc2
  have hpall : p ∣ Nat.gcd a (Nat.gcd b c) := Nat.dvd_gcd hpa (Nat.dvd_gcd hpb hpc)
  rw [h.2.2.2.2] at hpall
  exact hp.not_dvd_one hpall

/-- When `D` is squarefree, `c` and `D` are coprime in any normalized solution `(a, b, c)`. -/
theorem IsNormalizedSolution.coprime_c_D {D a b c : ℕ} (hsf : Squarefree D)
    (h : IsNormalizedSolution D a b c) : Nat.gcd c D = 1 := by
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hpc : p ∣ c := dvd_trans hpdvd (Nat.gcd_dvd_left c D)
  have hpD : p ∣ D := dvd_trans hpdvd (Nat.gcd_dvd_right c D)
  have hpa2 : p ∣ a ^ 2 := by
    have hsum : a ^ 2 + D * b ^ 2 = c ^ 2 := h.2.2.2.1
    have h1 : p ∣ c ^ 2 := dvd_trans hpc (dvd_pow_self c two_ne_zero)
    have h2 : p ∣ D * b ^ 2 := dvd_mul_of_dvd_left hpD (b ^ 2)
    exact (Nat.dvd_add_iff_left h2).mpr (hsum ▸ h1)
  have hpa : p ∣ a := hp.dvd_of_dvd_pow hpa2
  have hp2Db2 : p ^ 2 ∣ D * b ^ 2 := by
    have hsum : a ^ 2 + D * b ^ 2 = c ^ 2 := h.2.2.2.1
    exact (Nat.dvd_add_iff_right (pow_dvd_pow_of_dvd hpa 2)).mpr (hsum ▸ pow_dvd_pow_of_dvd hpc 2)
  have hpb : p ∣ b := by
    obtain ⟨k, rfl⟩ := hpD
    have hpk : p ∣ k * b ^ 2 :=
      (mul_dvd_mul_iff_left hp.ne_zero).mp (by simpa [sq, mul_assoc] using hp2Db2)
    rcases hp.dvd_mul.mp hpk with hpk' | hpb2
    · exact False.elim (hp.not_isUnit (hsf p (mul_dvd_mul_left p hpk')))
    · exact hp.dvd_of_dvd_pow hpb2
  have hpall : p ∣ Nat.gcd a (Nat.gcd b c) := Nat.dvd_gcd hpa (Nat.dvd_gcd hpb hpc)
  rw [h.2.2.2.2] at hpall
  exact hp.not_dvd_one hpall

/-- For `1 < D` squarefree and `1 < c`, positivity of `a, b, c` follows automatically from
`a ^ 2 + D * b ^ 2 = c ^ 2` and `gcd(a, b, c) = 1`. -/
theorem isNormalizedSolution_iff_of_one_lt_of_squarefree {D a b c : ℕ}
    (hD : 1 < D) (hsf : Squarefree D) (hc : 1 < c) :
    IsNormalizedSolution D a b c ↔ a ^ 2 + D * b ^ 2 = c ^ 2 ∧ Nat.gcd a (Nat.gcd b c) = 1 := by
  refine ⟨fun h ↦ ⟨h.2.2.2.1, h.2.2.2.2⟩, fun ⟨heq, hgcd⟩ ↦ ?_⟩
  have hc0 : 0 < c := by omega
  have hb0 : 0 < b := by
    by_contra hb
    have hb' : b = 0 := by omega
    subst hb'
    have hac : a = c := by nlinarith
    subst hac
    simp only [Nat.gcd_zero_left, Nat.gcd_self] at hgcd
    omega
  have ha0 : 0 < a := by
    by_contra ha
    have ha' : a = 0 := by omega
    subst ha'
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      Nat.gcd_zero_left] at heq hgcd
    have hD1 : D = 1 := by
      by_contra hDne
      obtain ⟨p, hp, hpD⟩ := Nat.exists_prime_and_dvd hDne
      have hpc : p ∣ c := hp.dvd_of_dvd_pow (heq ▸ dvd_mul_of_dvd_left hpD (b ^ 2))
      have hp2 : p ^ 2 ∣ D * b ^ 2 := heq ▸ pow_dvd_pow_of_dvd hpc 2
      obtain ⟨k, rfl⟩ := hpD
      have hpk : p ∣ k * b ^ 2 :=
        (mul_dvd_mul_iff_left hp.ne_zero).mp (by simpa [sq, mul_assoc] using hp2)
      rcases hp.dvd_mul.mp hpk with hpk' | hpb2
      · exact hp.not_isUnit (hsf p (mul_dvd_mul_left p hpk'))
      · exact hp.not_dvd_one (hgcd ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow hpb2) hpc)
    omega
  exact ⟨ha0, hb0, hc0, heq, hgcd⟩

/-- Constructing a normalized solution from integer coordinates `(a, b)` with `a ≠ 0`, `b ≠ 0`,
`gcd(a, b) = 1`, and `a ^ 2 + D * b ^ 2 = c ^ 2`. -/
theorem isNormalizedSolution_natAbs {D c : ℕ} {a b : ℤ} (hc : 0 < c) (ha : a ≠ 0) (hb : b ≠ 0)
    (heq : a ^ 2 + (D : ℤ) * b ^ 2 = (c : ℤ) ^ 2) (hgcd : Int.gcd a b = 1) :
    IsNormalizedSolution D a.natAbs b.natAbs c := by
  refine ⟨Int.natAbs_pos.mpr ha, Int.natAbs_pos.mpr hb, hc, ?_, ?_⟩
  · have ha2 : ((a.natAbs : ℤ) ^ 2) = a ^ 2 := Int.natAbs_sq a
    have hb2 : ((b.natAbs : ℤ) ^ 2) = b ^ 2 := Int.natAbs_sq b
    exact_mod_cast (by linear_combination ha2 + (D : ℤ) * hb2 + heq :
      ((a.natAbs : ℤ) ^ 2) + (D : ℤ) * ((b.natAbs : ℤ) ^ 2) = (c : ℤ) ^ 2)
  · have hgab : a.natAbs.gcd b.natAbs = 1 := hgcd
    have hdvd1 : a.natAbs.gcd (b.natAbs.gcd c) ∣ a.natAbs :=
      Nat.gcd_dvd_left a.natAbs (b.natAbs.gcd c)
    have hdvd2 : a.natAbs.gcd (b.natAbs.gcd c) ∣ b.natAbs :=
      dvd_trans (Nat.gcd_dvd_right a.natAbs (b.natAbs.gcd c)) (Nat.gcd_dvd_left b.natAbs c)
    exact Nat.dvd_one.mp (hgab ▸ Nat.dvd_gcd hdvd1 hdvd2)

/-! ### The Unit-Ellipse Group $G_D(\mathbb{Q})$ and Ring Units $U$ -/

/-- The group $G_D(\mathbb{Q}) = \{a + b\sqrt{-D} \in \mathbb{Q}[\sqrt{-D}] : a^2 + D b^2 = 1\}$,
realized as the unitary group of the quadratic field `QuadraticAlgebra ℚ ((-D : ℤ) : ℚ) 0`. -/
abbrev PellCircle (D : ℕ) :=
  unitary (QuadraticAlgebra ℚ ((-D : ℤ) : ℚ) 0)

/-- An element of `ℚ[√(-D)]` lies in `PellCircle D` if and only if its norm `a² + D b²` is `1`. -/
@[simp]
theorem mem_pellCircle_iff (D : ℕ) (z : QuadraticAlgebra ℚ ((-D : ℤ) : ℚ) 0) :
    z ∈ PellCircle D ↔ z.re ^ 2 + (D : ℚ) * z.im ^ 2 = 1 := by
  rw [← QuadraticAlgebra.norm_eq_one_iff_mem_unitary, QuadraticAlgebra.norm_def]
  simp only [Int.cast_neg, Int.cast_natCast, zero_mul, add_zero]
  ring_nf

/-- Multiplicativity of the norm `a² + D b²` on `ℚ[√(-D)]`. -/
theorem pellCircle_norm_mul (D : ℕ) (z w : QuadraticAlgebra ℚ ((-D : ℤ) : ℚ) 0) :
    (z * w).re ^ 2 + (D : ℚ) * (z * w).im ^ 2 =
      (z.re ^ 2 + (D : ℚ) * z.im ^ 2) * (w.re ^ 2 + (D : ℚ) * w.im ^ 2) := by
  have hm := QuadraticAlgebra.norm.map_mul z w
  simp only [QuadraticAlgebra.norm_def, Int.cast_neg, Int.cast_natCast, zero_mul, add_zero] at hm
  linear_combination hm

/-- Explicit inverse formula `(a - b√(-D)) / (a² + D b²)` on `PellCircle D`. -/
theorem pellCircle_inv_val (D : ℕ) (z : PellCircle D) :
    (z⁻¹ : PellCircle D).1 =
      ⟨z.1.re / (z.1.re ^ 2 + (D : ℚ) * z.1.im ^ 2),
        -z.1.im / (z.1.re ^ 2 + (D : ℚ) * z.1.im ^ 2)⟩ := by
  have hnorm : z.1.re ^ 2 + (D : ℚ) * z.1.im ^ 2 = 1 := (mem_pellCircle_iff D z.1).mp z.2
  rw [hnorm, div_one, div_one, ← Unitary.star_eq_inv, Unitary.coe_star]
  ext
  · rw [QuadraticAlgebra.re_star]
    ring
  · exact QuadraticAlgebra.im_star _

/-- Simplified real coordinate `z⁻¹ = star z = ⟨z.re, -z.im⟩` on `PellCircle D`. -/
@[simp]
theorem pellCircle_inv_re (D : ℕ) (z : PellCircle D) : (z⁻¹ : PellCircle D).1.re = z.1.re := by
  rw [← Unitary.star_eq_inv, Unitary.coe_star, QuadraticAlgebra.re_star]
  ring

/-- Simplified imaginary coordinate `z⁻¹ = star z = ⟨z.re, -z.im⟩` on `PellCircle D`. -/
@[simp]
theorem pellCircle_inv_im (D : ℕ) (z : PellCircle D) : (z⁻¹ : PellCircle D).1.im = -z.1.im := by
  rw [← Unitary.star_eq_inv, Unitary.coe_star]
  exact QuadraticAlgebra.im_star _

/-- Ellipse multiplication `(x₁, y₁) * (x₂, y₂) := (x₁ x₂ - D y₁ y₂, x₁ y₂ + x₂ y₁)` on `ℚ × ℚ`. -/
def ellipseMul (D : ℕ) (p q : ℚ × ℚ) : ℚ × ℚ :=
  (p.1 * q.1 - (D : ℚ) * p.2 * q.2, p.1 * q.2 + q.1 * p.2)

/-- Definitional formula for `ellipseMul`. -/
theorem ellipseMul_def (D : ℕ) (p q : ℚ × ℚ) :
    ellipseMul D p q = (p.1 * q.1 - (D : ℚ) * p.2 * q.2, p.1 * q.2 + q.1 * p.2) :=
  rfl

/-- Rational points on the ellipse `x² + D y² = 1`. -/
abbrev EllipsePoints (D : ℕ) :=
  {p : ℚ × ℚ // p.1 ^ 2 + (D : ℚ) * p.2 ^ 2 = 1}

/-- Bijection between `PellCircle D` and rational points `EllipsePoints D` on `x² + D y² = 1`. -/
def pellCircleEquivEllipsePoints (D : ℕ) : PellCircle D ≃ EllipsePoints D where
  toFun z := ⟨(z.1.re, z.1.im), (mem_pellCircle_iff D z.1).mp z.2⟩
  invFun p := ⟨⟨p.1.1, p.1.2⟩, (mem_pellCircle_iff D ⟨p.1.1, p.1.2⟩).mpr p.2⟩
  left_inv z := by ext <;> rfl
  right_inv p := by ext <;> rfl

/-- Multiplication in `PellCircle D` corresponds to `ellipseMul D` on rational ellipse points. -/
theorem pellCircleEquivEllipsePoints_mul (D : ℕ) (z w : PellCircle D) :
    (pellCircleEquivEllipsePoints D (z * w)).1 =
      ellipseMul D (pellCircleEquivEllipsePoints D z).1 (pellCircleEquivEllipsePoints D w).1 := by
  simp only [pellCircleEquivEllipsePoints, Equiv.coe_fn_mk, Submonoid.coe_mul,
    QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Int.cast_neg, Int.cast_natCast, zero_mul,
    add_zero, ellipseMul_def]
  ext <;> dsimp only <;> ring

/-- Canonical ring embedding `ℤ[√(-D)] →+* ℚ[√(-D)]`. -/
def zsqrtdToQuadField (D : ℕ) : ℤ√(-D) →+* QuadraticAlgebra ℚ ((-D : ℤ) : ℚ) 0 :=
  Zsqrtd.lift ⟨QuadraticAlgebra.omega, by
    ext
    · change (0 : ℚ) * 0 + ((-D : ℤ) : ℚ) * 1 * 1 = ((-D : ℤ) : ℚ)
      ring
    · change (0 : ℚ) * 1 + 1 * 0 + 0 * 1 * 1 = (0 : ℚ)
      ring⟩

/-- Coordinate formula for `zsqrtdToQuadField`. -/
theorem zsqrtdToQuadField_apply (D : ℕ) (x y : ℤ) :
    zsqrtdToQuadField D ⟨x, y⟩ = ⟨(x : ℚ), (y : ℚ)⟩ := by
  dsimp only [zsqrtdToQuadField]
  rw [Zsqrtd.lift_apply_apply]
  dsimp only
  ext
  · rw [re_add, re_mul, re_omega, im_omega]
    change (x : ℚ) + ((y : ℚ) * 0 + ((-D : ℤ) : ℚ) * 0 * 1) = (x : ℚ)
    ring
  · rw [im_add, im_mul, re_omega, im_omega]
    change (0 : ℚ) + ((y : ℚ) * 1 + 0 * 0 + 0 * 0 * 1) = (y : ℚ)
    ring

/-- For `0 < D`, `zsqrtdToQuadField D` is injective. -/
theorem zsqrtdToQuadField_injective (D : ℕ) [NeZero D] :
    Function.Injective (zsqrtdToQuadField D) := by
  refine Zsqrtd.lift_injective _ fun n hn ↦ ?_
  have hpos : (0 : ℤ) < D := Nat.cast_pos.mpr (NeZero.pos D)
  have hsq : 0 ≤ n * n := mul_self_nonneg n
  omega

/-- The subgroup `U ≤ G_D(ℚ)` of units of `ℤ[√(-D)]`. -/
def pellUnits (D : ℕ) : Subgroup (PellCircle D) where
  carrier := {z : PellCircle D | ∃ u : (ℤ√(-D))ˣ, (z : QuadraticAlgebra ℚ ((-D : ℤ) : ℚ) 0) =
    zsqrtdToQuadField D u.1}
  one_mem' := ⟨1, by
    have h1 : (1 : ℤ√(-D)) = ⟨1, 0⟩ := rfl
    rw [Units.val_one, h1, zsqrtdToQuadField_apply]
    ext <;> simp⟩
  mul_mem' := by
    rintro z w ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u * v, by rw [Submonoid.coe_mul, hu, hv, Units.val_mul, map_mul]⟩
  inv_mem' := by
    rintro z ⟨u, hu⟩
    refine ⟨u⁻¹, ?_⟩
    have hmul :
        (zsqrtdToQuadField D (u⁻¹ : (ℤ√(-D))ˣ).1) *
          (z : QuadraticAlgebra ℚ ((-D : ℤ) : ℚ) 0) = 1 := by
      rw [hu, ← map_mul, Units.inv_mul, map_one]
    have hinv : ((z⁻¹ : PellCircle D) : QuadraticAlgebra ℚ ((-D : ℤ) : ℚ) 0) * z.1 = 1 := by
      exact_mod_cast congrArg Subtype.val (inv_mul_cancel z)
    have hunit : IsUnit z.1 := ⟨Unitary.toUnits z, rfl⟩
    exact hunit.mul_right_cancel (hinv.trans hmul.symm)

/-- Membership characterization of `pellUnits D`. -/
@[simp]
theorem mem_pellUnits_iff (D : ℕ) (z : PellCircle D) :
    z ∈ pellUnits D ↔
      ∃ u : (ℤ√(-D))ˣ, (z : QuadraticAlgebra ℚ ((-D : ℤ) : ℚ) 0) = zsqrtdToQuadField D u.1 :=
  Iff.rfl

/-- For `D > 1`, the unit subgroup `pellUnits D` of `ℤ[√(-D)]` is `{1, -1}`. -/
theorem mem_pellUnits_iff_eq_one_or_neg_one {D : ℕ} (hD : 1 < D) (z : PellCircle D) :
    z ∈ pellUnits D ↔ z = 1 ∨ z = -1 := by
  constructor
  · rintro ⟨u, hu⟩
    have hnorm : u.1.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by omega) u.1).mpr u.isUnit
    rw [Zsqrtd.norm_def] at hnorm
    have him0 : u.1.im = 0 := by
      by_contra him
      have him2 : 1 ≤ u.1.im * u.1.im := by
        have hpos : 0 < u.1.im * u.1.im := mul_self_pos.mpr him
        omega
      have hre2 : 0 ≤ u.1.re * u.1.re := mul_self_nonneg u.1.re
      have hD2 : (2 : ℤ) ≤ D := by exact_mod_cast hD
      nlinarith
    have hre : u.1.re = 1 ∨ u.1.re = -1 := by
      rw [him0] at hnorm
      have hre1 : u.1.re * u.1.re = 1 := by linear_combination hnorm
      exact Int.eq_one_or_neg_one_of_mul_eq_one hre1
    have hu_val : u.1 = ⟨u.1.re, u.1.im⟩ := by ext <;> rfl
    rcases hre with h1 | hm1
    · left
      apply Subtype.ext
      rw [hu, hu_val, h1, him0, zsqrtdToQuadField_apply]
      ext <;> norm_num
    · right
      apply Subtype.ext
      rw [hu, hu_val, hm1, him0, zsqrtdToQuadField_apply, Unitary.coe_neg]
      ext <;> norm_num
  · rintro (rfl | rfl)
    · exact (pellUnits D).one_mem
    · refine ⟨-1, ?_⟩
      have hm1 : (-1 : ℤ√(-D)) = ⟨-1, 0⟩ := rfl
      rw [Units.val_neg, Units.val_one, hm1, zsqrtdToQuadField_apply, Unitary.coe_neg]
      ext <;> norm_num

/-- For `D = 1`, the unit subgroup `pellUnits 1` of `ℤ[i]` is `{1, -1, i, -i}`. -/
theorem mem_pellUnits_one_iff (z : PellCircle 1) :
    z ∈ pellUnits 1 ↔
      z = 1 ∨ z = -1 ∨
        z = ⟨QuadraticAlgebra.omega, by rw [mem_pellCircle_iff]; simp⟩ ∨
        z = -⟨QuadraticAlgebra.omega, by rw [mem_pellCircle_iff]; simp⟩ := by
  constructor
  · rintro ⟨u, hu⟩
    have hnorm : u.1.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by omega) u.1).mpr u.isUnit
    rw [Zsqrtd.norm_def] at hnorm
    have hsum : u.1.re * u.1.re + u.1.im * u.1.im = 1 := by linear_combination hnorm
    have hre_bnd : -1 ≤ u.1.re ∧ u.1.re ≤ 1 := by
      constructor <;> nlinarith [mul_self_nonneg u.1.im]
    have hcases : u.1.re = -1 ∨ u.1.re = 0 ∨ u.1.re = 1 := by omega
    have hu_val : u.1 = ⟨u.1.re, u.1.im⟩ := by ext <;> rfl
    rcases hcases with hre | hre | hre
    · have him : u.1.im = 0 := by nlinarith
      right; left; apply Subtype.ext
      rw [hu, hu_val, hre, him, zsqrtdToQuadField_apply, Unitary.coe_neg]
      ext <;> norm_num
    · have him2 : u.1.im * u.1.im = 1 := by nlinarith
      rcases Int.eq_one_or_neg_one_of_mul_eq_one him2 with him | him
      · right; right; left; apply Subtype.ext
        rw [hu, hu_val, hre, him, zsqrtdToQuadField_apply]
        ext <;> norm_num
      · right; right; right; apply Subtype.ext
        rw [hu, hu_val, hre, him, zsqrtdToQuadField_apply, Unitary.coe_neg]
        ext <;> norm_num
    · have him : u.1.im = 0 := by nlinarith
      left; apply Subtype.ext
      rw [hu, hu_val, hre, him, zsqrtdToQuadField_apply]
      ext <;> norm_num
  · rintro (rfl | rfl | rfl | rfl)
    · exact (pellUnits 1).one_mem
    · refine ⟨-1, ?_⟩
      have hm1 : (-1 : ℤ√(-1)) = ⟨-1, 0⟩ := rfl
      rw [Units.val_neg, Units.val_one, hm1, zsqrtdToQuadField_apply, Unitary.coe_neg]
      ext <;> norm_num
    · refine ⟨⟨⟨0, 1⟩, ⟨0, -1⟩,
        by ext <;> simp [Zsqrtd.re_one, Zsqrtd.im_one],
        by ext <;> simp [Zsqrtd.re_one, Zsqrtd.im_one]⟩, ?_⟩
      rw [zsqrtdToQuadField_apply]
      ext <;> norm_num
    · refine ⟨⟨⟨0, -1⟩, ⟨0, 1⟩,
        by ext <;> simp [Zsqrtd.re_one, Zsqrtd.im_one],
        by ext <;> simp [Zsqrtd.re_one, Zsqrtd.im_one]⟩, ?_⟩
      rw [Unitary.coe_neg, zsqrtdToQuadField_apply]
      ext <;> norm_num

/-- Element of `PellCircle D` attached to a normalized solution `(a, b, c)`. -/
def ofNormalizedSolution {D a b c : ℕ} (h : IsNormalizedSolution D a b c) : PellCircle D :=
  ⟨⟨(a : ℚ) / c, (b : ℚ) / c⟩, by
    rw [mem_pellCircle_iff]
    have hc : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h.2.2.1.ne'
    have heq : (a : ℚ) ^ 2 + (D : ℚ) * (b : ℚ) ^ 2 = (c : ℚ) ^ 2 := by exact_mod_cast h.2.2.2.1
    dsimp only
    field_simp
    linarith⟩

/-- Real coordinate of `ofNormalizedSolution`. -/
@[simp]
theorem ofNormalizedSolution_re {D a b c : ℕ} (h : IsNormalizedSolution D a b c) :
    (ofNormalizedSolution h).1.re = (a : ℚ) / c :=
  rfl

/-- Imaginary coordinate of `ofNormalizedSolution`. -/
@[simp]
theorem ofNormalizedSolution_im {D a b c : ℕ} (h : IsNormalizedSolution D a b c) :
    (ofNormalizedSolution h).1.im = (b : ℚ) / c :=
  rfl

/-- Every element `z ∈ PellCircle D` can be written in reduced rational form `(a + b√(-D)) / c`
with `a, b : ℤ`, `0 < c`, and `Int.gcd a b = 1`. -/
theorem exists_reduced_rat_repr (D : ℕ) (z : PellCircle D) :
    ∃ (a b : ℤ) (c : ℕ), 0 < c ∧ Int.gcd a b = 1 ∧
      z.1 = ⟨(a : ℚ) / c, (b : ℚ) / c⟩ ∧ a ^ 2 + (D : ℤ) * b ^ 2 = (c : ℤ) ^ 2 := by
  have hz := (mem_pellCircle_iff D z.1).mp z.2
  let d₁ : ℕ := z.1.re.den
  let d₂ : ℕ := z.1.im.den
  let L : ℕ := d₁ * d₂
  have hL_pos : 0 < L := Nat.mul_pos z.1.re.pos z.1.im.pos
  let A : ℤ := z.1.re.num * (d₂ : ℤ)
  let B : ℤ := z.1.im.num * (d₁ : ℤ)
  have hd₁_ne : (d₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.1.re.den_nz
  have hd₂_ne : (d₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.1.im.den_nz
  have hre_eq : z.1.re = (A : ℚ) / (L : ℚ) := by
    have h1 : z.1.re = (z.1.re.num : ℚ) / (d₁ : ℚ) := (Rat.num_div_den z.1.re).symm
    rw [h1]
    simp only [A, L, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    field_simp
  have him_eq : z.1.im = (B : ℚ) / (L : ℚ) := by
    have h2 : z.1.im = (z.1.im.num : ℚ) / (d₂ : ℚ) := (Rat.num_div_den z.1.im).symm
    rw [h2]
    simp only [B, L, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    field_simp
  have hL_ne : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
  have hAB_eq : A ^ 2 + (D : ℤ) * B ^ 2 = (L : ℤ) ^ 2 := by
    have hQ : ((A ^ 2 + (D : ℤ) * B ^ 2 : ℤ) : ℚ) = ((L : ℤ) ^ 2 : ℚ) := by
      push_cast
      rw [hre_eq, him_eq] at hz
      field_simp at hz
      linarith
    exact Int.cast_injective hQ
  let g : ℕ := Int.gcd A B
  have hg_pos : 0 < g := by
    by_contra hg0
    have hg0' : g = 0 := by omega
    have hA0 : A = 0 := (Int.gcd_eq_zero_iff.mp hg0').1
    have hB0 : B = 0 := (Int.gcd_eq_zero_iff.mp hg0').2
    rw [hA0, hB0] at hAB_eq
    norm_num at hAB_eq
    have hL0 : (L : ℤ) = 0 := (pow_eq_zero_iff two_ne_zero).mp hAB_eq.symm
    exact Int.natCast_ne_zero.mpr hL_pos.ne' hL0
  obtain ⟨a, b, hab_gcd, hA, hB⟩ := Int.exists_gcd_one hg_pos
  change A = a * (g : ℤ) at hA
  change B = b * (g : ℤ) at hB
  have hgL : g ∣ L := by
    have hg2 : (g : ℤ) ^ 2 ∣ (L : ℤ) ^ 2 := by
      rw [← hAB_eq, hA, hB]
      refine ⟨a ^ 2 + (D : ℤ) * b ^ 2, ?_⟩
      ring
    have hg2_nat : g ^ 2 ∣ L ^ 2 := by exact_mod_cast hg2
    exact (Nat.pow_dvd_pow_iff two_ne_zero).mp hg2_nat
  obtain ⟨c, hcL⟩ := hgL
  have hc_pos : 0 < c := by
    by_contra hc0
    have hc0' : c = 0 := by omega
    rw [hc0', mul_zero] at hcL
    exact hL_pos.ne' hcL
  have hg_ne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg_pos.ne'
  have hg_neQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hc_neQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
  refine ⟨a, b, c, hc_pos, hab_gcd, ?_, ?_⟩
  · ext
    · dsimp only
      rw [hre_eq, hA, hcL]
      push_cast
      field_simp
    · dsimp only
      rw [him_eq, hB, hcL]
      push_cast
      field_simp
  · apply mul_left_cancel₀ (pow_ne_zero 2 hg_ne)
    calc
      (g : ℤ) ^ 2 * (a ^ 2 + (D : ℤ) * b ^ 2) = (a * g) ^ 2 + (D : ℤ) * (b * g) ^ 2 := by ring
      _ = A ^ 2 + (D : ℤ) * B ^ 2 := by rw [← hA, ← hB]
      _ = (L : ℤ) ^ 2 := hAB_eq
      _ = (g : ℤ) ^ 2 * (c : ℤ) ^ 2 := by rw [hcL]; push_cast; ring

/-- Uniqueness of reduced rational representation `(a + b√(-D)) / c` (`0 < c`,
`Int.gcd a b = 1`). -/
theorem unique_reduced_rat_repr {a₁ b₁ a₂ b₂ : ℤ} {c₁ c₂ : ℕ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hg₁ : Int.gcd a₁ b₁ = 1) (hg₂ : Int.gcd a₂ b₂ = 1)
    (hre : (a₁ : ℚ) / c₁ = (a₂ : ℚ) / c₂) (him : (b₁ : ℚ) / c₁ = (b₂ : ℚ) / c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have hc₁_ne : (c₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc₁.ne'
  have hc₂_ne : (c₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc₂.ne'
  have ha_eq : a₁ * (c₂ : ℤ) = a₂ * (c₁ : ℤ) := by
    have hQ : ((a₁ * (c₂ : ℤ) : ℤ) : ℚ) = ((a₂ * (c₁ : ℤ) : ℤ) : ℚ) := by
      push_cast
      field_simp at hre
      linarith
    exact Int.cast_injective hQ
  have hb_eq : b₁ * (c₂ : ℤ) = b₂ * (c₁ : ℤ) := by
    have hQ : ((b₁ * (c₂ : ℤ) : ℤ) : ℚ) = ((b₂ * (c₁ : ℤ) : ℤ) : ℚ) := by
      push_cast
      field_simp at him
      linarith
    exact Int.cast_injective hQ
  have hcop₁ : IsCoprime a₁ b₁ := Int.isCoprime_iff_gcd_eq_one.mpr hg₁
  have hcop₂ : IsCoprime a₂ b₂ := Int.isCoprime_iff_gcd_eq_one.mpr hg₂
  obtain ⟨u, v, huv⟩ := hcop₁
  have hc₁_dvd_c₂ : (c₁ : ℤ) ∣ (c₂ : ℤ) := by
    refine ⟨u * a₂ + v * b₂, ?_⟩
    calc
      (c₂ : ℤ) = (u * a₁ + v * b₁) * (c₂ : ℤ) := by rw [huv, one_mul]
      _ = u * (a₁ * (c₂ : ℤ)) + v * (b₁ * (c₂ : ℤ)) := by ring
      _ = u * (a₂ * (c₁ : ℤ)) + v * (b₂ * (c₁ : ℤ)) := by rw [ha_eq, hb_eq]
      _ = (c₁ : ℤ) * (u * a₂ + v * b₂) := by ring
  obtain ⟨u', v', huv'⟩ := hcop₂
  have hc₂_dvd_c₁ : (c₂ : ℤ) ∣ (c₁ : ℤ) := by
    refine ⟨u' * a₁ + v' * b₁, ?_⟩
    calc
      (c₁ : ℤ) = (u' * a₂ + v' * b₂) * (c₁ : ℤ) := by rw [huv', one_mul]
      _ = u' * (a₂ * (c₁ : ℤ)) + v' * (b₂ * (c₁ : ℤ)) := by ring
      _ = u' * (a₁ * (c₂ : ℤ)) + v' * (b₁ * (c₂ : ℤ)) := by rw [← ha_eq, ← hb_eq]
      _ = (c₂ : ℤ) * (u' * a₁ + v' * b₁) := by ring
  have hc_eq : c₁ = c₂ := Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp hc₁_dvd_c₂)
    (Int.natCast_dvd_natCast.mp hc₂_dvd_c₁)
  subst hc_eq
  have hc_neZ : (c₁ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hc₁.ne'
  exact ⟨mul_right_cancel₀ hc_neZ ha_eq, mul_right_cancel₀ hc_neZ hb_eq, rfl⟩

/-! ### Parity of Hypotenuses and Hensel's Lemma -/

/-- **Lemma 3.1 (`lem:oddsols`)**: If `-D ≡ 2` or `3 (mod 4)` and `(a, b, c)` is a normalized
solution to `x ^ 2 + D * y ^ 2 = z ^ 2`, then `c` is odd. -/
theorem odd_c_of_isNormalizedSolution {D a b c : ℕ}
    (hmod : (-(D : ℤ)) % 4 = 2 ∨ (-(D : ℤ)) % 4 = 3)
    (hsol : IsNormalizedSolution D a b c) : Odd c := by
  by_contra hnot
  have hc_even : Even c := Nat.not_odd_iff_even.mp hnot
  obtain ⟨k, hk⟩ := hc_even
  have heq : (a : ℤ) ^ 2 + (D : ℤ) * (b : ℤ) ^ 2 = (c : ℤ) ^ 2 := by exact_mod_cast hsol.2.2.2.1
  have hc2 : (4 : ℤ) ∣ (c : ℤ) ^ 2 := ⟨(k : ℤ) ^ 2, by rw [hk]; push_cast; ring⟩
  have ha_mod : (a : ℤ) ^ 2 % 4 = 0 ∨ (a : ℤ) ^ 2 % 4 = 1 := by
    have h4 : (a : ℤ) = 2 * ((a : ℤ) / 2) + (a : ℤ) % 2 := by omega
    have h2 : (a : ℤ) % 2 = 0 ∨ (a : ℤ) % 2 = 1 := by omega
    rcases h2 with h2 | h2
    · left
      have hsq : (a : ℤ) ^ 2 = 4 * (((a : ℤ) / 2) ^ 2) := by
        calc
          (a : ℤ) ^ 2 = (2 * ((a : ℤ) / 2) + (a : ℤ) % 2) ^ 2 := by rw [← h4]
          _ = 4 * (((a : ℤ) / 2) ^ 2) := by rw [h2]; ring
      omega
    · right
      have hsq : (a : ℤ) ^ 2 = 4 * (((a : ℤ) / 2) ^ 2 + (a : ℤ) / 2) + 1 := by
        calc
          (a : ℤ) ^ 2 = (2 * ((a : ℤ) / 2) + (a : ℤ) % 2) ^ 2 := by rw [← h4]
          _ = 4 * (((a : ℤ) / 2) ^ 2 + (a : ℤ) / 2) + 1 := by rw [h2]; ring
      omega
  have hb_mod : (b : ℤ) ^ 2 % 4 = 0 ∨ (b : ℤ) ^ 2 % 4 = 1 := by
    have h4 : (b : ℤ) = 2 * ((b : ℤ) / 2) + (b : ℤ) % 2 := by omega
    have h2 : (b : ℤ) % 2 = 0 ∨ (b : ℤ) % 2 = 1 := by omega
    rcases h2 with h2 | h2
    · left
      have hsq : (b : ℤ) ^ 2 = 4 * (((b : ℤ) / 2) ^ 2) := by
        calc
          (b : ℤ) ^ 2 = (2 * ((b : ℤ) / 2) + (b : ℤ) % 2) ^ 2 := by rw [← h4]
          _ = 4 * (((b : ℤ) / 2) ^ 2) := by rw [h2]; ring
      omega
    · right
      have hsq : (b : ℤ) ^ 2 = 4 * (((b : ℤ) / 2) ^ 2 + (b : ℤ) / 2) + 1 := by
        calc
          (b : ℤ) ^ 2 = (2 * ((b : ℤ) / 2) + (b : ℤ) % 2) ^ 2 := by rw [← h4]
          _ = 4 * (((b : ℤ) / 2) ^ 2 + (b : ℤ) / 2) + 1 := by rw [h2]; ring
      omega
  have hD_mod : (D : ℤ) % 4 = 1 ∨ (D : ℤ) % 4 = 2 := by omega
  have hsum_mod : ((a : ℤ) ^ 2 + (D : ℤ) * (b : ℤ) ^ 2) % 4 = 0 := by
    rw [heq]; obtain ⟨m, hm⟩ := hc2; rw [hm]; omega
  have ha0 : (a : ℤ) ^ 2 % 4 = 0 ∧ (b : ℤ) ^ 2 % 4 = 0 := by
    rw [Int.add_emod, Int.mul_emod] at hsum_mod
    rcases ha_mod with ha | ha <;> rcases hb_mod with hb | hb <;>
      rcases hD_mod with hD | hD <;> simp [ha, hb, hD] at hsum_mod ⊢
  have h2a : 2 ∣ a := by
    have ha2 : (2 : ℤ) ∣ (a : ℤ) ^ 2 := ⟨((a : ℤ) ^ 2) / 4 * 2, by omega⟩
    exact Int.natCast_dvd_natCast.mp (Int.prime_two.dvd_of_dvd_pow ha2)
  have h2b : 2 ∣ b := by
    have hb2 : (2 : ℤ) ∣ (b : ℤ) ^ 2 := ⟨((b : ℤ) ^ 2) / 4 * 2, by omega⟩
    exact Int.natCast_dvd_natCast.mp (Int.prime_two.dvd_of_dvd_pow hb2)
  have h2c : 2 ∣ c := ⟨k, by omega⟩
  have h2gcd : 2 ∣ Nat.gcd a (Nat.gcd b c) := Nat.dvd_gcd h2a (Nat.dvd_gcd h2b h2c)
  rw [hsol.2.2.2.2] at h2gcd
  omega

/-- Second-order Taylor expansion of an integer polynomial `f(r + u) = f(r) + f'(r) u + u² Q`. -/
private theorem poly_taylor_second (f : Polynomial ℤ) (r u : ℤ) :
    ∃ Q : ℤ, f.eval (r + u) = f.eval r + f.derivative.eval r * u + u ^ 2 * Q := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨Qp, hp⟩ := ihp
    obtain ⟨Qq, hq⟩ := ihq
    refine ⟨Qp + Qq, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.derivative_add, hp, hq]
    ring
  | monomial n a =>
    induction n with
    | zero =>
      exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨Q, hQ⟩ := ih
      have hmul :
          Polynomial.monomial (n + 1) a = Polynomial.monomial n a * Polynomial.X := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, pow_succ]
        ring
      rw [hmul]
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.derivative_mul,
        Polynomial.derivative_X, mul_one, Polynomial.eval_add, hQ]
      refine ⟨(Polynomial.monomial n a).derivative.eval r + (r + u) * Q, ?_⟩
      ring

/-- **Lemma 3.2 (`lem:hensel`, Hensel's Lemma)**: Let `f` be a polynomial with integer
coefficients, `p` a prime, `k ≥ 1`, `1 ≤ m ≤ k`, and `r : ℤ` such that `p ^ k ∣ f.eval r` and
`¬ (p ∣ f.derivative.eval r)`. Then there exists `s : ℤ` such that `p ^ (k + m) ∣ f.eval s` and
`p ^ k ∣ (s - r)`. -/
theorem hensel_lift_mod_prime_pow (f : Polynomial ℤ) {p : ℕ} (hp : p.Prime)
    {k m : ℕ} (hmk : m ≤ k) (r : ℤ)
    (hfr : (p : ℤ) ^ k ∣ f.eval r) (hf'r : ¬ (p : ℤ) ∣ f.derivative.eval r) :
    ∃ s : ℤ, (p : ℤ) ^ (k + m) ∣ f.eval s ∧ (p : ℤ) ^ k ∣ (s - r) := by
  obtain ⟨w, hw⟩ := hfr
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcop1 : IsCoprime (f.derivative.eval r) (p : ℤ) :=
    (hpZ.irreducible.coprime_iff_not_dvd.mpr hf'r).symm
  have hcop_pow : IsCoprime (f.derivative.eval r) ((p : ℤ) ^ m) := hcop1.pow_right
  obtain ⟨u, v, huv⟩ := hcop_pow
  let t : ℤ := -w * u
  let s : ℤ := r + t * (p : ℤ) ^ k
  obtain ⟨Q, hQ⟩ := poly_taylor_second f r (t * (p : ℤ) ^ k)
  refine ⟨s, ?_, ⟨t, by simp [s, mul_comm]⟩⟩
  have hlin : w + f.derivative.eval r * t = (p : ℤ) ^ m * (w * v) := by
    dsimp only [t]
    linear_combination -w * huv
  have hpow_dvd : (p : ℤ) ^ (k + m) ∣ (p : ℤ) ^ (2 * k) :=
    pow_dvd_pow (p : ℤ) (by omega)
  have hquad : (p : ℤ) ^ (k + m) ∣ (t * (p : ℤ) ^ k) ^ 2 * Q := by
    have hrew : (t * (p : ℤ) ^ k) ^ 2 * Q = (p : ℤ) ^ (2 * k) * (t ^ 2 * Q) := by
      rw [mul_pow, ← pow_mul, mul_comm k 2]
      ring
    rw [hrew]
    exact dvd_mul_of_dvd_left hpow_dvd _
  have hfirst : (p : ℤ) ^ (k + m) ∣ f.eval r + f.derivative.eval r * (t * (p : ℤ) ^ k) := by
    refine ⟨w * v, ?_⟩
    calc
      f.eval r + f.derivative.eval r * (t * (p : ℤ) ^ k)
          = (p : ℤ) ^ k * (w + f.derivative.eval r * t) := by rw [hw]; ring
      _ = (p : ℤ) ^ k * ((p : ℤ) ^ m * (w * v)) := by rw [hlin]
      _ = (p : ℤ) ^ (k + m) * (w * v) := by rw [pow_add, mul_assoc]
  change (p : ℤ) ^ (k + m) ∣ f.eval (r + t * (p : ℤ) ^ k)
  rw [hQ]
  exact dvd_add hfirst hquad

end Papers.arxiv_2112_03663
