module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan G. Murray, "More Counterexamples to
   the Unit Conjecture for Group Rings", arXiv:2106.02147v1, https://arxiv.org/abs/2106.02147.
   Original paper copyright (c) 2021 Alan G. Murray, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.Torsion

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# The Torsion-Free Promislow–Hantzsche–Wendt Group `P`

This module formalizes the torsion-free group
$$P = \langle a, b \mid (a^2)^b = a^{-2},\ (b^2)^a = b^{-2} \rangle$$
used throughout Alan G. Murray's *More Counterexamples to the Unit Conjecture for Group Rings*
(`arXiv:2106.02147v1`, Section 1), together with its distinguished elements $x = a^2$, $y = b^2$,
$z = (ab)^2$, conjugation laws, unique normal form $x^i y^j z^k g$ ($g \in \{1, a, b, ab\}$), and
torsion-freeness (`IsMulTorsionFree P`).

## Main declarations

- `Papers.arxiv_2106_02147.PGen`, `Papers.arxiv_2106_02147.rels`,
  `Papers.arxiv_2106_02147.P`: presentation of $P$ on two generators $a, b$.
- `Papers.arxiv_2106_02147.a`, `Papers.arxiv_2106_02147.b`,
  `Papers.arxiv_2106_02147.x`, `Papers.arxiv_2106_02147.y`,
  `Papers.arxiv_2106_02147.z`: canonical generators and squared elements.
- `Papers.arxiv_2106_02147.liftP`, `Papers.arxiv_2106_02147.homP_ext`:
  universal property of $P$.
- `Papers.arxiv_2106_02147.a_mul_x`, `Papers.arxiv_2106_02147.a_mul_y`,
  `Papers.arxiv_2106_02147.a_mul_z`, `Papers.arxiv_2106_02147.b_mul_x`,
  `Papers.arxiv_2106_02147.b_mul_y`, `Papers.arxiv_2106_02147.b_mul_z`,
  `Papers.arxiv_2106_02147.ab_mul_x`, `Papers.arxiv_2106_02147.ab_mul_y`,
  `Papers.arxiv_2106_02147.ab_mul_z`, `Papers.arxiv_2106_02147.b_mul_a`: commutation and
  reordering identities in $P$.
- `Papers.arxiv_2106_02147.normalFormEquiv`: bijection
  $(\mathbb{Z}^3) \times \mathrm{Fin}\,4 \simeq P$ realizing the unique normal form
  $x^i y^j z^k g$ for $g \in \{1, a, b, ab\}$.
- `Papers.arxiv_2106_02147.instIsMulTorsionFreeP`: proof that $P$ is torsion-free.

## Source correspondence

- `main.tex`, Section 1 (lines 36–47): group presentation of $P$,
  elements $x, y, z$, conjugation relations $a f = f_{yz} a$, $b f = f_{xz} b$,
  $ab f = f_{xy} ab$, identity $ba = x^{-1} y z^{-1} ab$, unique normal form, and torsion-freeness.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_02147

/-- The two generators `a` and `b` of the group `P`. -/
inductive PGen : Type
  | a
  | b
  deriving DecidableEq

/-- First defining relator $(a^2)^b a^2 = b^{-1} a^2 b a^2$ of `P`. -/
@[expose] def relOne : FreeGroup PGen :=
  (FreeGroup.of .b)⁻¹ * (FreeGroup.of .a) ^ 2 * FreeGroup.of .b * (FreeGroup.of .a) ^ 2

/-- Second defining relator $(b^2)^a b^2 = a^{-1} b^2 a b^2$ of `P`. -/
@[expose] def relTwo : FreeGroup PGen :=
  (FreeGroup.of .a)⁻¹ * (FreeGroup.of .b) ^ 2 * FreeGroup.of .a * (FreeGroup.of .b) ^ 2

/-- The defining relator set of `P`. -/
@[expose] def rels : Set (FreeGroup PGen) :=
  {relOne, relTwo}

/-- The torsion-free group `P = ⟨a, b | (a^2)^b = a^{-2}, (b^2)^a = b^{-2}⟩`. -/
abbrev P : Type :=
  PresentedGroup rels

/-- First generator `a` of `P`. -/
@[expose] def a : P :=
  PresentedGroup.of .a

/-- Unfolding equation for `a`. -/
theorem a_def : a = PresentedGroup.of .a :=
  rfl

/-- Second generator `b` of `P`. -/
@[expose] def b : P :=
  PresentedGroup.of .b

/-- Unfolding equation for `b`. -/
theorem b_def : b = PresentedGroup.of .b :=
  rfl

/-- Distinguished element `x = a^2` of `P`. -/
@[expose] def x : P :=
  a ^ 2

/-- Unfolding equation for `x`. -/
theorem x_def : x = a ^ 2 :=
  rfl

/-- Distinguished element `y = b^2` of `P`. -/
@[expose] def y : P :=
  b ^ 2

/-- Unfolding equation for `y`. -/
theorem y_def : y = b ^ 2 :=
  rfl

/-- Distinguished element `z = (ab)^2` of `P`. -/
@[expose] def z : P :=
  (a * b) ^ 2

/-- Unfolding equation for `z`. -/
theorem z_def : z = (a * b) ^ 2 :=
  rfl

/-- Universal homomorphism out of `P` into a group `G`. -/
@[expose] def liftP {G : Type*} [Group G] (ga gb : G)
    (h₁ : gb⁻¹ * ga ^ 2 * gb = ga⁻¹ ^ 2) (h₂ : ga⁻¹ * gb ^ 2 * ga = gb⁻¹ ^ 2) : P →* G :=
  PresentedGroup.toGroup (f := fun | .a => ga | .b => gb) fun r hr ↦ by
    rcases hr with rfl | rfl
    · simp only [relOne, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
      rw [h₁]
      group
    · simp only [relTwo, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
      rw [h₂]
      group

/-- Evaluation of `liftP` on `a`. -/
@[simp, grind =] theorem liftP_a {G : Type*} [Group G] (ga gb : G)
    (h₁ : gb⁻¹ * ga ^ 2 * gb = ga⁻¹ ^ 2) (h₂ : ga⁻¹ * gb ^ 2 * ga = gb⁻¹ ^ 2) :
    liftP ga gb h₁ h₂ a = ga :=
  PresentedGroup.toGroup.of _

/-- Evaluation of `liftP` on `b`. -/
@[simp, grind =] theorem liftP_b {G : Type*} [Group G] (ga gb : G)
    (h₁ : gb⁻¹ * ga ^ 2 * gb = ga⁻¹ ^ 2) (h₂ : ga⁻¹ * gb ^ 2 * ga = gb⁻¹ ^ 2) :
    liftP ga gb h₁ h₂ b = gb :=
  PresentedGroup.toGroup.of _

/-- Two homomorphisms out of `P` agree if they agree on `a` and `b`. -/
@[ext] theorem homP_ext {G : Type*} [Group G] {φ ψ : P →* G}
    (ha : φ a = ψ a) (hb : φ b = ψ b) : φ = ψ :=
  PresentedGroup.ext fun
    | .a => ha
    | .b => hb

/-- Conjugating `x = a^2` by `b` gives `x⁻¹`. -/
theorem conj_b_x : b⁻¹ * x * b = x⁻¹ := by
  have h : PresentedGroup.mk rels relOne = 1 :=
    PresentedGroup.one_of_mem (Set.mem_insert relOne {relTwo})
  simp only [relOne, map_mul, map_inv, map_pow] at h
  change b⁻¹ * a ^ 2 * b * a ^ 2 = 1 at h
  rw [← x_def] at h
  exact eq_inv_of_mul_eq_one_left h

/-- Conjugating `y = b^2` by `a` gives `y⁻¹`. -/
theorem conj_a_y : a⁻¹ * y * a = y⁻¹ := by
  have h : PresentedGroup.mk rels relTwo = 1 :=
    PresentedGroup.one_of_mem (Set.mem_insert_of_mem relOne (Set.mem_singleton relTwo))
  simp only [relTwo, map_mul, map_inv, map_pow] at h
  change a⁻¹ * b ^ 2 * a * b ^ 2 = 1 at h
  rw [← y_def] at h
  exact eq_inv_of_mul_eq_one_left h

/-- `a` commutes with `x = a^2`. -/
theorem a_mul_x : a * x = x * a := by
  rw [x_def]; group

/-- `b` commutes with `x` up to inversion: `b * x = x⁻¹ * b`. -/
theorem b_mul_x : b * x = x⁻¹ * b := by
  have h : b⁻¹ * x⁻¹ * b = x := by
    calc b⁻¹ * x⁻¹ * b = (b⁻¹ * x * b)⁻¹ := by group
      _ = (x⁻¹)⁻¹ := by rw [conj_b_x]
      _ = x := inv_inv x
  calc b * x = b * (b⁻¹ * x⁻¹ * b) := by rw [h]
    _ = x⁻¹ * b := by group

/-- Moving `x` past `b`: `x * b = b * x⁻¹`. -/
theorem x_mul_b : x * b = b * x⁻¹ := by
  calc x * b = b * (b⁻¹ * x * b) := by group
    _ = b * x⁻¹ := by rw [conj_b_x]

/-- Moving `x⁻¹` past `b`: `x⁻¹ * b = b * x`. -/
theorem x_inv_mul_b : x⁻¹ * b = b * x :=
  b_mul_x.symm

/-- `a` commutes with `y` up to inversion: `a * y = y⁻¹ * a`. -/
theorem a_mul_y : a * y = y⁻¹ * a := by
  have h : a⁻¹ * y⁻¹ * a = y := by
    calc a⁻¹ * y⁻¹ * a = (a⁻¹ * y * a)⁻¹ := by group
      _ = (y⁻¹)⁻¹ := by rw [conj_a_y]
      _ = y := inv_inv y
  calc a * y = a * (a⁻¹ * y⁻¹ * a) := by rw [h]
    _ = y⁻¹ * a := by group

/-- Moving `y` past `a`: `y * a = a * y⁻¹`. -/
theorem y_mul_a : y * a = a * y⁻¹ := by
  calc y * a = a * (a⁻¹ * y * a) := by group
    _ = a * y⁻¹ := by rw [conj_a_y]

/-- Moving `y⁻¹` past `a`: `y⁻¹ * a = a * y`. -/
theorem y_inv_mul_a : y⁻¹ * a = a * y :=
  a_mul_y.symm

/-- `b` commutes with `y = b^2`. -/
theorem b_mul_y : b * y = y * b := by
  rw [y_def]; group

/-- `x` and `y` commute in `P`. -/
theorem commute_x_y : Commute x y := by
  rw [Commute, SemiconjBy]
  calc x * y
      = a * (a * y) := by rw [x_def]; simp only [pow_two]; group
    _ = a * (y⁻¹ * a) := by rw [a_mul_y]
    _ = (a * y⁻¹) * a := by rw [mul_assoc]
    _ = y * a * a := by rw [← y_mul_a]
    _ = y * x := by rw [x_def]; simp only [pow_two]; group

/-- `a` commutes with `z = (ab)^2` up to inversion: `a * z = z⁻¹ * a`. -/
theorem a_mul_z : a * z = z⁻¹ * a := by
  have hx2 : a * a = x := by rw [x_def, pow_two]
  have hy2 : b * b = y := by rw [y_def, pow_two]
  have hax : a * x⁻¹ = x⁻¹ * a := (Commute.inv_right a_mul_x).eq
  have hxy : (x⁻¹ * y⁻¹) * x = y⁻¹ := by
    rw [commute_x_y.inv_left.inv_right.eq]
    group
  have h : (b * a * b) * (a * (a * b) ^ 2) = 1 := by
    calc (b * a * b) * (a * (a * b) ^ 2)
        = b * a * (b * (a * a)) * b * a * b := by simp only [pow_two]; group
      _ = b * a * (b * x) * b * a * b := by rw [hx2]
      _ = b * a * (x⁻¹ * b) * b * a * b := by rw [b_mul_x]
      _ = b * (a * x⁻¹) * (b * b) * a * b := by group
      _ = b * (x⁻¹ * a) * y * a * b := by rw [hax, hy2]
      _ = b * x⁻¹ * (a * y) * a * b := by group
      _ = b * x⁻¹ * (y⁻¹ * a) * a * b := by rw [a_mul_y]
      _ = b * (x⁻¹ * y⁻¹) * (a * a) * b := by group
      _ = b * ((x⁻¹ * y⁻¹) * x) * b := by rw [hx2]; group
      _ = b * y⁻¹ * b := by rw [hxy]
      _ = b * (b * b)⁻¹ * b := by rw [hy2]
      _ = 1 := by group
  rw [z_def]
  calc a * (a * b) ^ 2
      = ((a * b) ^ 2)⁻¹ * a * ((b * a * b) * (a * (a * b) ^ 2)) := by
        simp only [pow_two]; group
    _ = ((a * b) ^ 2)⁻¹ * a := by rw [h, mul_one]

/-- Moving `z` past `a`: `z * a = a * z⁻¹`. -/
theorem z_mul_a : z * a = a * z⁻¹ := by
  have h : a⁻¹ * z * a = z⁻¹ := by
    calc a⁻¹ * z * a = (a⁻¹ * z⁻¹ * a)⁻¹ := by group
      _ = (a⁻¹ * (a * z))⁻¹ := by rw [a_mul_z]; group
      _ = z⁻¹ := by group
  calc z * a = a * (a⁻¹ * z * a) := by group
    _ = a * z⁻¹ := by rw [h]

/-- Moving `z⁻¹` past `a`: `z⁻¹ * a = a * z`. -/
theorem z_inv_mul_a : z⁻¹ * a = a * z :=
  a_mul_z.symm

/-- `b` commutes with `z = (ab)^2` up to inversion: `b * z = z⁻¹ * b`. -/
theorem b_mul_z : b * z = z⁻¹ * b := by
  have hx2 : a * a = x := by rw [x_def, pow_two]
  have hy2 : b * b = y := by rw [y_def, pow_two]
  have hby : b * y⁻¹ = y⁻¹ * b := (Commute.inv_right b_mul_y).eq
  have hyx : (y⁻¹ * x⁻¹) * y = x⁻¹ := by
    rw [commute_x_y.symm.inv_left.inv_right.eq]
    group
  have h : (a * b) ^ 2 * b * (a * b) ^ 2 = b := by
    calc (a * b) ^ 2 * b * (a * b) ^ 2
        = a * b * (a * (b * b)) * a * b * a * b := by simp only [pow_two]; group
      _ = a * b * (a * y) * a * b * a * b := by rw [hy2]
      _ = a * b * (y⁻¹ * a) * a * b * a * b := by rw [a_mul_y]
      _ = a * (b * y⁻¹) * (a * a) * b * a * b := by group
      _ = a * (y⁻¹ * b) * x * b * a * b := by rw [hby, hx2]
      _ = a * y⁻¹ * (b * x) * b * a * b := by group
      _ = a * y⁻¹ * (x⁻¹ * b) * b * a * b := by rw [b_mul_x]
      _ = a * (y⁻¹ * x⁻¹) * (b * b) * a * b := by group
      _ = a * ((y⁻¹ * x⁻¹) * y) * a * b := by rw [hy2]; group
      _ = a * x⁻¹ * a * b := by rw [hyx]
      _ = a * (a * a)⁻¹ * a * b := by rw [hx2]
      _ = b := by group
  rw [z_def]
  calc b * (a * b) ^ 2
      = ((a * b) ^ 2)⁻¹ * ((a * b) ^ 2 * b * (a * b) ^ 2) := by
        simp only [pow_two]; group
    _ = ((a * b) ^ 2)⁻¹ * b := by rw [h]

/-- Moving `z` past `b`: `z * b = b * z⁻¹`. -/
theorem z_mul_b : z * b = b * z⁻¹ := by
  have h : b⁻¹ * z * b = z⁻¹ := by
    calc b⁻¹ * z * b = (b⁻¹ * z⁻¹ * b)⁻¹ := by group
      _ = (b⁻¹ * (b * z))⁻¹ := by rw [b_mul_z]; group
      _ = z⁻¹ := by group
  calc z * b = b * (b⁻¹ * z * b) := by group
    _ = b * z⁻¹ := by rw [h]

/-- Moving `z⁻¹` past `b`: `z⁻¹ * b = b * z`. -/
theorem z_inv_mul_b : z⁻¹ * b = b * z :=
  b_mul_z.symm

/-- `(ab) * x = x⁻¹ * (ab)`. -/
theorem ab_mul_x : (a * b) * x = x⁻¹ * (a * b) := by
  calc (a * b) * x = a * (b * x) := by group
    _ = a * (x⁻¹ * b) := by rw [b_mul_x]
    _ = (a * x⁻¹) * b := by group
    _ = x⁻¹ * (a * b) := by rw [x_def]; simp only [pow_two]; group

/-- `(ab) * y = y⁻¹ * (ab)`. -/
theorem ab_mul_y : (a * b) * y = y⁻¹ * (a * b) := by
  rw [mul_assoc, b_mul_y, ← mul_assoc, a_mul_y, mul_assoc]

/-- `(ab) * z = z * (ab)`. -/
theorem ab_mul_z : (a * b) * z = z * (a * b) := by
  rw [z_def]; simp only [pow_two]; group

/-- Reordering `ba = x⁻¹ * y * z⁻¹ * (ab)`. -/
theorem b_mul_a : b * a = x⁻¹ * y * z⁻¹ * (a * b) := by
  have h : x⁻¹ * b = b * x := x_inv_mul_b
  rw [x_def] at h
  rw [x_def, y_def, z_def]
  calc b * a
      = b * a ^ 2 * a⁻¹ := by simp only [pow_two]; group
    _ = (a ^ 2)⁻¹ * b * a⁻¹ := by
        calc b * a ^ 2 * a⁻¹ = (b * a ^ 2) * a⁻¹ := rfl
          _ = ((a ^ 2)⁻¹ * b) * a⁻¹ := by rw [← h]
          _ = (a ^ 2)⁻¹ * b * a⁻¹ := rfl
    _ = (a ^ 2)⁻¹ * b ^ 2 * ((a * b) ^ 2)⁻¹ * (a * b) := by simp only [pow_two]; group

/-- `x` and `z` commute in `P`. -/
theorem commute_x_z : Commute x z := by
  rw [Commute, SemiconjBy]
  calc x * z
      = a * (a * z) := by rw [x_def]; simp only [pow_two]; group
    _ = a * (z⁻¹ * a) := by rw [a_mul_z]
    _ = (a * z⁻¹) * a := by rw [mul_assoc]
    _ = z * a * a := by rw [← z_mul_a]
    _ = z * x := by rw [x_def]; simp only [pow_two]; group

/-- `y` and `z` commute in `P`. -/
theorem commute_y_z : Commute y z := by
  rw [Commute, SemiconjBy]
  calc y * z
      = b * (b * z) := by rw [y_def]; simp only [pow_two]; group
    _ = b * (z⁻¹ * b) := by rw [b_mul_z]
    _ = (b * z⁻¹) * b := by rw [mul_assoc]
    _ = z * b * b := by rw [← z_mul_b]
    _ = z * y := by rw [y_def]; simp only [pow_two]; group

private lemma semiconj_zpow {G : Type*} [Group G] {g u v : G} (h : g * u = v * g) (k : ℤ) :
    g * u ^ k = v ^ k * g := by
  have hsc : SemiconjBy g u v := h
  exact (hsc.zpow_right k).eq

private lemma semiconj_inv_zpow {G : Type*} [Group G] {g u : G} (h : g * u = u⁻¹ * g) (k : ℤ) :
    g * u ^ k = u ^ (-k) * g := by
  rw [zpow_neg, ← inv_zpow]
  exact semiconj_zpow h k

/-- Moving `a` across `x^i y^j z^k` inverts `y` and `z`. -/
theorem a_mul_xyz (i j k : ℤ) :
    a * (x ^ i * y ^ j * z ^ k) = (x ^ i * y ^ (-j) * z ^ (-k)) * a := by
  have h1 : a * x ^ i = x ^ i * a := semiconj_zpow a_mul_x i
  have h2 : a * y ^ j = y ^ (-j) * a := semiconj_inv_zpow a_mul_y j
  have h3 : a * z ^ k = z ^ (-k) * a := semiconj_inv_zpow a_mul_z k
  calc a * (x ^ i * y ^ j * z ^ k)
      = (a * x ^ i) * y ^ j * z ^ k := by group
    _ = x ^ i * (a * y ^ j) * z ^ k := by rw [h1]; group
    _ = x ^ i * y ^ (-j) * (a * z ^ k) := by rw [h2]; group
    _ = (x ^ i * y ^ (-j) * z ^ (-k)) * a := by rw [h3]; group

/-- Moving `b` across `x^i y^j z^k` inverts `x` and `z`. -/
theorem b_mul_xyz (i j k : ℤ) :
    b * (x ^ i * y ^ j * z ^ k) = (x ^ (-i) * y ^ j * z ^ (-k)) * b := by
  have h1 : b * x ^ i = x ^ (-i) * b := semiconj_inv_zpow b_mul_x i
  have h2 : b * y ^ j = y ^ j * b := semiconj_zpow b_mul_y j
  have h3 : b * z ^ k = z ^ (-k) * b := semiconj_inv_zpow b_mul_z k
  calc b * (x ^ i * y ^ j * z ^ k)
      = (b * x ^ i) * y ^ j * z ^ k := by group
    _ = x ^ (-i) * (b * y ^ j) * z ^ k := by rw [h1]; group
    _ = x ^ (-i) * y ^ j * (b * z ^ k) := by rw [h2]; group
    _ = (x ^ (-i) * y ^ j * z ^ (-k)) * b := by rw [h3]; group

/-- Moving `ab` across `x^i y^j z^k` inverts `x` and `y`. -/
theorem ab_mul_xyz (i j k : ℤ) :
    (a * b) * (x ^ i * y ^ j * z ^ k) = (x ^ (-i) * y ^ (-j) * z ^ k) * (a * b) := by
  calc (a * b) * (x ^ i * y ^ j * z ^ k)
      = a * (b * (x ^ i * y ^ j * z ^ k)) := by group
    _ = a * ((x ^ (-i) * y ^ j * z ^ (-k)) * b) := by rw [b_mul_xyz]
    _ = (a * (x ^ (-i) * y ^ j * z ^ (-k))) * b := by group
    _ = (x ^ (-i) * y ^ (-j) * z ^ (-(-k))) * (a * b) := by rw [a_mul_xyz]; group
    _ = (x ^ (-i) * y ^ (-j) * z ^ k) * (a * b) := by rw [neg_neg]

/-- Product law for `(x^i y^j z^k) * (x^i' y^j' z^k')`. -/
theorem xyz_mul_xyz (i j k i' j' k' : ℤ) :
    (x ^ i * y ^ j * z ^ k) * (x ^ i' * y ^ j' * z ^ k') =
      x ^ (i + i') * y ^ (j + j') * z ^ (k + k') := by
  have hxy : Commute (y ^ j) (x ^ i') := (commute_x_y.symm.zpow_left j).zpow_right i'
  have hxz : Commute (z ^ k) (x ^ i') := (commute_x_z.symm.zpow_left k).zpow_right i'
  have hyz : Commute (z ^ k) (y ^ j') := (commute_y_z.symm.zpow_left k).zpow_right j'
  calc (x ^ i * y ^ j * z ^ k) * (x ^ i' * y ^ j' * z ^ k')
      = x ^ i * y ^ j * (z ^ k * x ^ i') * y ^ j' * z ^ k' := by group
    _ = x ^ i * (y ^ j * x ^ i') * z ^ k * y ^ j' * z ^ k' := by rw [hxz.eq]; group
    _ = (x ^ i * x ^ i') * y ^ j * (z ^ k * y ^ j') * z ^ k' := by rw [hxy.eq]; group
    _ = (x ^ i * x ^ i') * (y ^ j * y ^ j') * (z ^ k * z ^ k') := by rw [hyz.eq]; group
    _ = x ^ (i + i') * y ^ (j + j') * z ^ (k + k') := by
      rw [← zpow_add, ← zpow_add, ← zpow_add]

/-- The four coset representatives `{1, a, b, ab}` indexed by `Fin 4`. -/
@[expose] def cosetRep : Fin 4 → P
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => a
  | ⟨2, _⟩ => b
  | ⟨3, _⟩ => a * b

/-- Unfolding equations for `cosetRep`. -/
@[simp, grind =] theorem cosetRep_zero : cosetRep 0 = 1 := rfl
@[simp, grind =] theorem cosetRep_one : cosetRep 1 = a := rfl
@[simp, grind =] theorem cosetRep_two : cosetRep 2 = b := rfl
@[simp, grind =] theorem cosetRep_three : cosetRep 3 = a * b := rfl

private lemma left_mul_a_normalForm (i j k : ℤ) (c : Fin 4) :
    ∃ i' j' k' : ℤ, ∃ c' : Fin 4, a * (x ^ i * y ^ j * z ^ k * cosetRep c) =
      x ^ i' * y ^ j' * z ^ k' * cosetRep c' := by
  rw [← mul_assoc, a_mul_xyz]
  fin_cases c <;> dsimp
  · exact ⟨i, -j, -k, 1, by simp⟩
  · refine ⟨i + 1, -j, -k, 0, ?_⟩
    simp only [cosetRep_zero, mul_one]
    calc (x ^ i * y ^ (-j) * z ^ (-k)) * a * a
        = (x ^ i * y ^ (-j) * z ^ (-k)) * (x ^ (1 : ℤ) * y ^ (0 : ℤ) * z ^ (0 : ℤ)) := by
          rw [x_def]; simp only [pow_two]; group
      _ = x ^ (i + 1) * y ^ (-j + 0) * z ^ (-k + 0) := xyz_mul_xyz _ _ _ _ _ _
      _ = x ^ (i + 1) * y ^ (-j) * z ^ (-k) := by simp
  · exact ⟨i, -j, -k, 3, by simp [mul_assoc]⟩
  · refine ⟨i + 1, -j, -k, 2, ?_⟩
    simp only [cosetRep_two]
    calc (x ^ i * y ^ (-j) * z ^ (-k)) * a * (a * b)
        = (x ^ i * y ^ (-j) * z ^ (-k)) * (x ^ (1 : ℤ) * y ^ (0 : ℤ) * z ^ (0 : ℤ)) * b := by
          rw [x_def]; simp only [pow_two]; group
      _ = x ^ (i + 1) * y ^ (-j) * z ^ (-k) * b := by
          rw [xyz_mul_xyz]; simp

private lemma left_mul_b_normalForm (i j k : ℤ) (c : Fin 4) :
    ∃ i' j' k' : ℤ, ∃ c' : Fin 4, b * (x ^ i * y ^ j * z ^ k * cosetRep c) =
      x ^ i' * y ^ j' * z ^ k' * cosetRep c' := by
  rw [← mul_assoc, b_mul_xyz]
  fin_cases c <;> dsimp
  · exact ⟨-i, j, -k, 2, by simp⟩
  · refine ⟨-i - 1, j + 1, -k - 1, 3, ?_⟩
    simp only [cosetRep_three]
    calc (x ^ (-i) * y ^ j * z ^ (-k)) * b * a
        = (x ^ (-i) * y ^ j * z ^ (-k)) * (b * a) := by group
      _ = (x ^ (-i) * y ^ j * z ^ (-k)) *
            (x ^ (-1 : ℤ) * y ^ (1 : ℤ) * z ^ (-1 : ℤ)) * (a * b) := by
          rw [b_mul_a]; group
      _ = x ^ (-i - 1) * y ^ (j + 1) * z ^ (-k - 1) * (a * b) := by
          rw [xyz_mul_xyz]; ring_nf
  · refine ⟨-i, j + 1, -k, 0, ?_⟩
    simp only [cosetRep_zero, mul_one]
    calc (x ^ (-i) * y ^ j * z ^ (-k)) * b * b
        = (x ^ (-i) * y ^ j * z ^ (-k)) * (x ^ (0 : ℤ) * y ^ (1 : ℤ) * z ^ (0 : ℤ)) := by
          rw [y_def]; simp only [pow_two]; group
      _ = x ^ (-i) * y ^ (j + 1) * z ^ (-k) := by
          rw [xyz_mul_xyz]; simp
  · refine ⟨-i - 1, j, -k - 1, 1, ?_⟩
    simp only [cosetRep_one]
    calc (x ^ (-i) * y ^ j * z ^ (-k)) * b * (a * b)
        = (x ^ (-i) * y ^ j * z ^ (-k)) * (b * a) * b := by group
      _ = (x ^ (-i) * y ^ j * z ^ (-k)) *
            (x ^ (-1 : ℤ) * y ^ (1 : ℤ) * z ^ (-1 : ℤ)) * (a * b) * b := by
          rw [b_mul_a]; group
      _ = x ^ (-i - 1) * y ^ (j + 1) * z ^ (-k - 1) * (a * (b * b)) := by
          rw [xyz_mul_xyz]; group
      _ = x ^ (-i - 1) * y ^ (j + 1) * z ^ (-k - 1) * (a * y) := by
          rw [y_def]; simp only [pow_two]
      _ = x ^ (-i - 1) * y ^ (j + 1) * z ^ (-k - 1) *
            (x ^ (0 : ℤ) * y ^ (-1 : ℤ) * z ^ (0 : ℤ)) * a := by
          rw [a_mul_y]; group
      _ = x ^ (-i - 1) * y ^ j * z ^ (-k - 1) * a := by
          rw [xyz_mul_xyz]
          have h1 : -i - 1 + (0 : ℤ) = -i - 1 := by ring
          have h2 : j + 1 + (-1 : ℤ) = j := by ring
          have h3 : -k - 1 + (0 : ℤ) = -k - 1 := by ring
          rw [h1, h2, h3]

private lemma left_mul_a_inv_normalForm (i j k : ℤ) (c : Fin 4) :
    ∃ i' j' k' : ℤ, ∃ c' : Fin 4, a⁻¹ * (x ^ i * y ^ j * z ^ k * cosetRep c) =
      x ^ i' * y ^ j' * z ^ k' * cosetRep c' := by
  have ha : a⁻¹ = x⁻¹ * a := by rw [x_def]; simp only [pow_two]; group
  rw [ha, mul_assoc]
  obtain ⟨i₁, j₁, k₁, c₁, h₁⟩ := left_mul_a_normalForm i j k c
  rw [h₁]
  refine ⟨i₁ - 1, j₁, k₁, c₁, ?_⟩
  calc x⁻¹ * (x ^ i₁ * y ^ j₁ * z ^ k₁ * cosetRep c₁)
      = (x ^ (-1 : ℤ) * y ^ (0 : ℤ) * z ^ (0 : ℤ)) *
          (x ^ i₁ * y ^ j₁ * z ^ k₁) * cosetRep c₁ := by group
    _ = x ^ (i₁ - 1) * y ^ j₁ * z ^ k₁ * cosetRep c₁ := by
        rw [xyz_mul_xyz]; ring_nf

private lemma left_mul_b_inv_normalForm (i j k : ℤ) (c : Fin 4) :
    ∃ i' j' k' : ℤ, ∃ c' : Fin 4, b⁻¹ * (x ^ i * y ^ j * z ^ k * cosetRep c) =
      x ^ i' * y ^ j' * z ^ k' * cosetRep c' := by
  have hb : b⁻¹ = y⁻¹ * b := by rw [y_def]; simp only [pow_two]; group
  rw [hb, mul_assoc]
  obtain ⟨i₁, j₁, k₁, c₁, h₁⟩ := left_mul_b_normalForm i j k c
  rw [h₁]
  refine ⟨i₁, j₁ - 1, k₁, c₁, ?_⟩
  calc y⁻¹ * (x ^ i₁ * y ^ j₁ * z ^ k₁ * cosetRep c₁)
      = (x ^ (0 : ℤ) * y ^ (-1 : ℤ) * z ^ (0 : ℤ)) *
          (x ^ i₁ * y ^ j₁ * z ^ k₁) * cosetRep c₁ := by group
    _ = x ^ i₁ * y ^ (j₁ - 1) * z ^ k₁ * cosetRep c₁ := by
        rw [xyz_mul_xyz]; ring_nf

private lemma left_mul_word_normalForm (w₁ : FreeGroup PGen) :
    ∀ {g₂ : P}, (∃ i j k : ℤ, ∃ c : Fin 4, g₂ = x ^ i * y ^ j * z ^ k * cosetRep c) →
      ∃ i j k : ℤ, ∃ c : Fin 4,
        PresentedGroup.mk rels w₁ * g₂ = x ^ i * y ^ j * z ^ k * cosetRep c := by
  induction w₁ using FreeGroup.induction_on with
  | one => intro g₂ hg₂; simpa using hg₂
  | of s =>
    intro g₂ ⟨i, j, k, c, hc⟩
    subst hc
    cases s with
    | a => exact left_mul_a_normalForm i j k c
    | b => exact left_mul_b_normalForm i j k c
  | inv_of s =>
    intro g₂ ⟨i, j, k, c, hc⟩
    subst hc
    rw [map_inv]
    cases s with
    | a => exact left_mul_a_inv_normalForm i j k c
    | b => exact left_mul_b_inv_normalForm i j k c
  | mul u₁ u₂ ihu₁ ihu₂ =>
    intro g₂ hg₂
    rw [map_mul, mul_assoc]
    exact ihu₁ (ihu₂ hg₂)

private lemma exists_normalForm_word (w : FreeGroup PGen) :
    ∃ i j k : ℤ, ∃ c : Fin 4,
      PresentedGroup.mk rels w = x ^ i * y ^ j * z ^ k * cosetRep c := by
  simpa using left_mul_word_normalForm w (g₂ := 1) ⟨0, 0, 0, 0, by simp⟩

/-- Every element of `P` can be written in the form `x^i * y^j * z^k * cosetRep c`. -/
theorem exists_normalForm (g : P) :
    ∃ (i j k : ℤ) (c : Fin 4), g = x ^ i * y ^ j * z ^ k * cosetRep c := by
  induction g using PresentedGroup.induction_on with
  | H w => exact exists_normalForm_word w

private def affA : Equiv.Perm (ℤ × ℤ × ℤ) where
  toFun p := (p.1 + 1, -p.2.1, -p.2.2)
  invFun p := (p.1 - 1, -p.2.1, -p.2.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private def affB : Equiv.Perm (ℤ × ℤ × ℤ) where
  toFun p := (-p.1, p.2.1 + 1, -p.2.2 - 1)
  invFun p := (-p.1, p.2.1 - 1, -p.2.2 - 1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private lemma aff_rel₁ : affB⁻¹ * affA ^ 2 * affB = affA⁻¹ ^ 2 := by
  ext ⟨u, v, w⟩ <;> simp [affA, affB, pow_two]; omega

private lemma aff_rel₂ : affA⁻¹ * affB ^ 2 * affA = affB⁻¹ ^ 2 := by
  ext ⟨u, v, w⟩ <;> simp [affA, affB, pow_two]; omega

/-- Faithful affine permutation representation of `P` on `ℤ × ℤ × ℤ`. -/
def toAffPerm : P →* Equiv.Perm (ℤ × ℤ × ℤ) :=
  liftP affA affB aff_rel₁ aff_rel₂

private lemma toAffPerm_x_apply (p : ℤ × ℤ × ℤ) :
    toAffPerm x p = (p.1 + 2, p.2.1, p.2.2) := by
  rw [toAffPerm, x_def, map_pow, liftP_a, pow_two, Equiv.Perm.mul_apply]
  ext <;> simp [affA]; omega

private lemma toAffPerm_y_apply (p : ℤ × ℤ × ℤ) :
    toAffPerm y p = (p.1, p.2.1 + 2, p.2.2) := by
  rw [toAffPerm, y_def, map_pow, liftP_b, pow_two, Equiv.Perm.mul_apply]
  ext <;> simp [affB]; omega

private lemma toAffPerm_z_apply (p : ℤ × ℤ × ℤ) :
    toAffPerm z p = (p.1, p.2.1, p.2.2 + 2) := by
  rw [toAffPerm, z_def, map_pow, map_mul, liftP_a, liftP_b, pow_two, Equiv.Perm.mul_apply]
  ext <;> simp [affA, affB]; omega

private lemma toAffPerm_x_zpow (i : ℤ) :
    ∀ p : ℤ × ℤ × ℤ, toAffPerm (x ^ i) p = (p.1 + 2 * i, p.2.1, p.2.2) := by
  induction i using Int.induction_on with
  | zero => intro p; simp
  | succ n ih =>
    intro p
    rw [zpow_add, zpow_one, map_mul, Equiv.Perm.mul_apply, toAffPerm_x_apply, ih]
    ext <;> simp; ring
  | pred n ih =>
    intro p
    rw [zpow_sub, zpow_one, map_mul, Equiv.Perm.mul_apply]
    have hinv : toAffPerm x⁻¹ p = (p.1 - 2, p.2.1, p.2.2) := by
      apply (toAffPerm x).injective
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply,
        toAffPerm_x_apply]
      ext <;> simp
    rw [hinv, ih]
    ext <;> simp; ring

private lemma toAffPerm_y_zpow (j : ℤ) :
    ∀ p : ℤ × ℤ × ℤ, toAffPerm (y ^ j) p = (p.1, p.2.1 + 2 * j, p.2.2) := by
  induction j using Int.induction_on with
  | zero => intro p; simp
  | succ n ih =>
    intro p
    rw [zpow_add, zpow_one, map_mul, Equiv.Perm.mul_apply, toAffPerm_y_apply, ih]
    ext <;> simp; ring
  | pred n ih =>
    intro p
    rw [zpow_sub, zpow_one, map_mul, Equiv.Perm.mul_apply]
    have hinv : toAffPerm y⁻¹ p = (p.1, p.2.1 - 2, p.2.2) := by
      apply (toAffPerm y).injective
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply,
        toAffPerm_y_apply]
      ext <;> simp
    rw [hinv, ih]
    ext <;> simp; ring

private lemma toAffPerm_z_zpow (k : ℤ) :
    ∀ p : ℤ × ℤ × ℤ, toAffPerm (z ^ k) p = (p.1, p.2.1, p.2.2 + 2 * k) := by
  induction k using Int.induction_on with
  | zero => intro p; simp
  | succ n ih =>
    intro p
    rw [zpow_add, zpow_one, map_mul, Equiv.Perm.mul_apply, toAffPerm_z_apply, ih]
    ext <;> simp; ring
  | pred n ih =>
    intro p
    rw [zpow_sub, zpow_one, map_mul, Equiv.Perm.mul_apply]
    have hinv : toAffPerm z⁻¹ p = (p.1, p.2.1, p.2.2 - 2) := by
      apply (toAffPerm z).injective
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply,
        toAffPerm_z_apply]
      ext <;> simp
    rw [hinv, ih]
    ext <;> simp; ring

private lemma toAffPerm_normalForm_apply (i j k : ℤ) (c : Fin 4) (u v w : ℤ) :
    toAffPerm (x ^ i * y ^ j * z ^ k * cosetRep c) (u, v, w) =
      match c with
      | ⟨0, _⟩ => (u + 2 * i, v + 2 * j, w + 2 * k)
      | ⟨1, _⟩ => (u + 2 * i + 1, -v + 2 * j, -w + 2 * k)
      | ⟨2, _⟩ => (-u + 2 * i, v + 2 * j + 1, -w + 2 * k - 1)
      | ⟨3, _⟩ => (-u + 2 * i + 1, -v + 2 * j - 1, w + 2 * k + 1) := by
  simp only [map_mul, Equiv.Perm.mul_apply]
  fin_cases c <;> dsimp
  · rw [map_one, Equiv.Perm.one_apply, toAffPerm_z_zpow, toAffPerm_y_zpow, toAffPerm_x_zpow]
  · have ha : toAffPerm a (u, v, w) = affA (u, v, w) := by rw [toAffPerm, liftP_a]
    rw [ha, toAffPerm_z_zpow, toAffPerm_y_zpow, toAffPerm_x_zpow]
    ext <;> simp [affA]; ring
  · have hb : toAffPerm b (u, v, w) = affB (u, v, w) := by rw [toAffPerm, liftP_b]
    rw [hb, toAffPerm_z_zpow, toAffPerm_y_zpow, toAffPerm_x_zpow]
    ext <;> simp [affB] <;> ring
  · have hab : toAffPerm (a * b) (u, v, w) = (affA * affB) (u, v, w) := by
      rw [map_mul, toAffPerm, liftP_a, liftP_b]
    rw [hab, toAffPerm_z_zpow, toAffPerm_y_zpow, toAffPerm_x_zpow]
    ext <;> simp [affA, affB] <;> ring

/-- Uniqueness of the normal form `x^i * y^j * z^k * cosetRep c` in `P`. -/
theorem normalForm_injective :
    Function.Injective (fun p : (ℤ × ℤ × ℤ) × Fin 4 ↦
      x ^ p.1.1 * y ^ p.1.2.1 * z ^ p.1.2.2 * cosetRep p.2) := by
  rintro ⟨⟨i₁, j₁, k₁⟩, c₁⟩ ⟨⟨i₂, j₂, k₂⟩, c₂⟩ h
  have happ := congrArg (fun g ↦ toAffPerm g (0, 0, 0)) h
  rw [toAffPerm_normalForm_apply, toAffPerm_normalForm_apply] at happ
  fin_cases c₁ <;> fin_cases c₂ <;> simp at happ <;>
    (try omega) <;>
    (obtain ⟨hi, hj, hk⟩ := happ
     have hi' : i₁ = i₂ := by omega
     have hj' : j₁ = j₂ := by omega
     have hk' : k₁ = k₂ := by omega
     subst hi'; subst hj'; subst hk'; rfl)

/-- Normal-form bijection `(ℤ × ℤ × ℤ) × Fin 4 ≃ P` sending `((i, j, k), c)` to
`x^i * y^j * z^k * cosetRep c`. -/
@[expose] noncomputable def normalFormEquiv : (ℤ × ℤ × ℤ) × Fin 4 ≃ P :=
  Equiv.ofBijective
    (fun p : (ℤ × ℤ × ℤ) × Fin 4 ↦ x ^ p.1.1 * y ^ p.1.2.1 * z ^ p.1.2.2 * cosetRep p.2)
    ⟨normalForm_injective, fun g ↦ by
      obtain ⟨i, j, k, c, rfl⟩ := exists_normalForm g
      exact ⟨((i, j, k), c), rfl⟩⟩

/-- Evaluation of `normalFormEquiv`. -/
@[simp, grind =] theorem normalFormEquiv_apply (i j k : ℤ) (c : Fin 4) :
    normalFormEquiv ((i, j, k), c) = x ^ i * y ^ j * z ^ k * cosetRep c :=
  rfl

/-- The affine permutation representation `toAffPerm` is injective. -/
theorem toAffPerm_injective : Function.Injective toAffPerm := by
  intro g₁ g₂ h
  obtain ⟨i₁, j₁, k₁, c₁, rfl⟩ := exists_normalForm g₁
  obtain ⟨i₂, j₂, k₂, c₂, rfl⟩ := exists_normalForm g₂
  have happ := congrArg (fun φ : Equiv.Perm (ℤ × ℤ × ℤ) ↦ φ (0, 0, 0)) h
  rw [toAffPerm_normalForm_apply, toAffPerm_normalForm_apply] at happ
  fin_cases c₁ <;> fin_cases c₂ <;> simp at happ <;>
    (try omega) <;>
    (obtain ⟨hi, hj, hk⟩ := happ
     have hi' : i₁ = i₂ := by omega
     have hj' : j₁ = j₂ := by omega
     have hk' : k₁ = k₂ := by omega
     subst hi'; subst hj'; subst hk'; rfl)

private lemma toAffPerm_sq_normalForm (i j k : ℤ) (c : Fin 4) (u v w : ℤ) :
    (toAffPerm (x ^ i * y ^ j * z ^ k * cosetRep c) ^ 2) (u, v, w) =
      match c with
      | ⟨0, _⟩ => (u + 4 * i, v + 4 * j, w + 4 * k)
      | ⟨1, _⟩ => (u + 2 * (2 * i + 1), v, w)
      | ⟨2, _⟩ => (u, v + 2 * (2 * j + 1), w)
      | ⟨3, _⟩ => (u, v, w + 2 * (2 * k + 1)) := by
  rw [pow_two, Equiv.Perm.mul_apply, toAffPerm_normalForm_apply]
  fin_cases c
  · rw [toAffPerm_normalForm_apply]; ext <;> simp <;> ring
  · rw [toAffPerm_normalForm_apply]; ext <;> simp; ring
  · rw [toAffPerm_normalForm_apply]; ext <;> simp <;> ring
  · rw [toAffPerm_normalForm_apply]; ext <;> simp <;> ring

private lemma toAffPerm_even_pow_normalForm (i j k : ℤ) (c : Fin 4) (n : ℕ) :
    (toAffPerm (x ^ i * y ^ j * z ^ k * cosetRep c) ^ (2 * n)) (0, 0, 0) =
      match c with
      | ⟨0, _⟩ => (4 * (n : ℤ) * i, 4 * (n : ℤ) * j, 4 * (n : ℤ) * k)
      | ⟨1, _⟩ => (2 * (n : ℤ) * (2 * i + 1), 0, 0)
      | ⟨2, _⟩ => (0, 2 * (n : ℤ) * (2 * j + 1), 0)
      | ⟨3, _⟩ => (0, 0, 2 * (n : ℤ) * (2 * k + 1)) := by
  induction n with
  | zero =>
    fin_cases c
    · simp
    · simp
    · simp
    · simp
  | succ m ih =>
    have hpow : 2 * (m + 1) = 2 + 2 * m := by ring
    rw [hpow, pow_add, Equiv.Perm.mul_apply, ih, toAffPerm_sq_normalForm]
    fin_cases c <;> simp only <;> ext <;> simp <;> ring

/-- The group `P` is torsion-free (`IsMulTorsionFree P`). -/
instance instIsMulTorsionFreeP : IsMulTorsionFree P := by
  rw [isMulTorsionFree_iff_not_isOfFinOrder]
  intro g hg hfin
  rw [isOfFinOrder_iff_pow_eq_one] at hfin
  obtain ⟨n, hn_pos, hn_pow⟩ := hfin
  obtain ⟨i, j, k, c, rfl⟩ := exists_normalForm g
  have h2n :
      (toAffPerm (x ^ i * y ^ j * z ^ k * cosetRep c) ^ (2 * n)) (0, 0, 0) = (0, 0, 0) := by
    rw [mul_comm 2 n, pow_mul, ← map_pow, hn_pow, map_one, one_pow, Equiv.Perm.one_apply]
  rw [toAffPerm_even_pow_normalForm] at h2n
  have hn0 : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn_pos.ne'
  fin_cases c
  · simp only [Prod.mk.injEq, mul_eq_zero, OfNat.ofNat_ne_zero, hn0, false_or] at h2n
    rcases h2n with ⟨rfl, rfl, rfl⟩
    exact hg (by simp)
  · simp only [Prod.mk.injEq, mul_eq_zero, OfNat.ofNat_ne_zero, hn0, false_or] at h2n
    omega
  · simp only [Prod.mk.injEq, mul_eq_zero, OfNat.ofNat_ne_zero, hn0, false_or] at h2n
    omega
  · simp only [Prod.mk.injEq, mul_eq_zero, OfNat.ofNat_ne_zero, hn0, false_or] at h2n
    omega

end Papers.arxiv_2106_02147
