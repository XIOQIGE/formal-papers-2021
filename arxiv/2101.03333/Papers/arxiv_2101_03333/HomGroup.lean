module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imed Basdouri, Sami Chouaibi, Abdenacer Makhlouf, Esmael Peyghan, "Free Hom-groups, Hom-rings
and Semisimple modules", arXiv:2101.03333 (arXiv:2101.03333v1),
https://arxiv.org/abs/2101.03333. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Nat.Find

import Mathlib.Algebra.Group.Int.Units
import Mathlib.Tactic.Ring

/-!
# Hom-groups, Basic Properties, and Canonical Examples

Formalization of Sections 1.1–1.2 of Imed Basdouri, Sami Chouaibi, Abdenacer Makhlouf,
and Esmael Peyghan, *Free Hom-groups, Hom-rings and Semisimple modules* (`arXiv:2101.03333v1`,
`main.tex`, lines 776–925).

## Main declarations

- `HomGroup`, `AddHomGroup`: multiplicative and additive Hom-groups (Definition 1.1), with
  invertibility index `HomGroup.invIndex`, `IsRegularHomGroup`, and `IsCommHomGroup`.
- `HomGroup.twist_inv_one`, `HomGroup.invIndex_twist_of_pos`, `HomGroup.inv_one`,
  `HomGroup.twist_inv`, `TwoElemBadHomGroup`: exact Hom-group calculus (Remarks 1.2).
- `TwistHomGroup`, `AddTwistHomGroup`, `Prod.instHomGroup` (Example 1.4),
  `intEndRingEquivInt`, `IntQAddHomGroup`: twisted Hom-groups, products, and `q`-additive `ℤ`.
- `HomGroup.eq_one_of_mul_self_eq_twist_of_twist_sq`, `HomGroup.twist_sq_eq_of_forall_ge_invIndex`
  (Proposition 1.7), `HomGroup.twist_cube_mul_eq_of_forall_ge_invIndex` (Lemma 1.9),
  `HomGroup.twist_add_three_comm_of_commutator_eq_one` (Proposition 1.11), and
  `HomGroup.mul_mul_mul_comm` (Proposition 1.13).

## Source correspondence

- Definition 1.1: `HomGroup`, `AddHomGroup`, `IsRegularHomGroup`,
  `IsCommHomGroup`, `HomGroup.invIndex`, `HomGroup.ofMulInv`.
- Remarks 1.2: `HomGroup.map_mul_of_homAssoc_homUnit`,
  `HomGroup.twist_inv_one`, `HomGroup.invIndex_twist_of_pos`, `HomGroup.inv_one`,
  `HomGroup.twist_inv`, `HomGroup.eq_inv_of_mul_eq_one`.
- Examples 1.3–1.5: `TwistHomGroup`, `Prod.instHomGroup` (Example 1.4),
  `IntQAddHomGroup`, `intEndRingEquivInt`.
- Section 1.2 (Lemma 1.6–Proposition 1.13): `HomGroup.eq_one_of_mul_self_eq_twist_of_twist_sq`,
  Proposition 1.7, Lemma 1.9, Proposition 1.11, Proposition 1.13 and their regular corollaries.

## Formalization Notes

- Remarks 1.2 (3)–(4) state `1⁻¹ = 1`, `α(g⁻¹) = α(g)⁻¹`, and
  that `α(g)` has invertibility index `k - 1` when `g` has index `k`. On the 2-element
  non-regular Hom-group `TwoElemBadHomGroup` over `Fin 2`, `1⁻¹ ≠ 1`, `α(1⁻¹) ≠ (α 1)⁻¹`,
  and at `k = 0` (`invIndex 1 = 0`) the integer `k - 1 = -1` differs from `0 = invIndex (α 1)`.
  Unconditionally, `α(1⁻¹) = 1` and `invIndex (α g) = invIndex g - 1` (in `ℕ`, for
  `1 ≤ invIndex g`) hold; all identities hold for regular Hom-groups.
-/

@[expose] public section

namespace Papers.arxiv_2101_03333

open Function

universe u v

/-- An additive Hom-group `(G, +, 0, twist, -)`: a set with addition, zero, negation, and a
twist map `twist : G → G` satisfying Hom-associativity, additivity of `twist`, Hom-unitarity,
the negation antimorphism law, and finite-iterate Hom-invertibility. -/
class AddHomGroup (G : Type u) extends Add G, Zero G, Neg G where
  /-- The twisting self-map `α : G → G`. -/
  twist : G → G
  /-- Hom-associativity: `α g + (h + k) = (g + h) + α k`. -/
  add_hom_assoc : ∀ g h k : G, twist g + (h + k) = (g + h) + twist k
  /-- The twist map preserves addition. -/
  map_add : ∀ g h : G, twist (g + h) = twist g + twist h
  /-- Right Hom-unitarity: `g + 0 = α g`. -/
  add_zero : ∀ g : G, g + 0 = twist g
  /-- Left Hom-unitarity: `0 + g = α g`. -/
  zero_add : ∀ g : G, 0 + g = twist g
  /-- The twist map fixes zero. -/
  map_zero : twist 0 = 0
  /-- Negation is an antimorphism: `-(g + h) = -h + -g`. -/
  add_neg_rev : ∀ g h : G, -(g + h) = -h + -g
  /-- Every element has an invertibility index `k : ℕ`. -/
  exists_neg_index : ∀ g : G, ∃ k : ℕ, twist^[k] (g + -g) = 0 ∧ twist^[k] (-g + g) = 0

/-- A multiplicative Hom-group `(G, *, 1, twist, ⁻¹)`: a set with multiplication, identity `1`,
inversion `⁻¹`, and a twist map `twist : G → G` satisfying Hom-associativity, multiplicativity
of `twist`, Hom-unitarity, the inverse antimorphism law, and finite-iterate Hom-invertibility. -/
@[to_additive existing AddHomGroup]
class HomGroup (G : Type u) extends Mul G, One G, Inv G where
  /-- The twisting self-map `α : G → G`. -/
  twist : G → G
  /-- Hom-associativity: `α g * (h * k) = (g * h) * α k`. -/
  mul_hom_assoc : ∀ g h k : G, twist g * (h * k) = (g * h) * twist k
  /-- The twist map preserves multiplication. -/
  map_mul : ∀ g h : G, twist (g * h) = twist g * twist h
  /-- Right Hom-unitarity: `g * 1 = α g`. -/
  mul_one : ∀ g : G, g * 1 = twist g
  /-- Left Hom-unitarity: `1 * g = α g`. -/
  one_mul : ∀ g : G, 1 * g = twist g
  /-- The twist map fixes the unit. -/
  map_one : twist 1 = 1
  /-- Inversion is an antimorphism: `(g * h)⁻¹ = h⁻¹ * g⁻¹`. -/
  mul_inv_rev : ∀ g h : G, (g * h)⁻¹ = h⁻¹ * g⁻¹
  /-- Every element has an invertibility index `k : ℕ`. -/
  exists_inv_index : ∀ g : G, ∃ k : ℕ, twist^[k] (g * g⁻¹) = 1 ∧ twist^[k] (g⁻¹ * g) = 1

/-- Typeclass asserting that an additive Hom-group is regular, i.e., its twist map is
bijective. -/
class IsRegularAddHomGroup (G : Type u) [AddHomGroup G] : Prop where
  /-- The twist map of a regular additive Hom-group is bijective. -/
  bijective_twist : Function.Bijective (AddHomGroup.twist (G := G))

/-- Typeclass asserting that a Hom-group is regular, i.e., its twist map is bijective. -/
@[to_additive existing IsRegularAddHomGroup]
class IsRegularHomGroup (G : Type u) [HomGroup G] : Prop where
  /-- The twist map of a regular Hom-group is bijective. -/
  bijective_twist : Function.Bijective (HomGroup.twist (G := G))

/-- Typeclass asserting that an additive Hom-group has commutative addition. -/
class IsAddCommHomGroup (G : Type u) [AddHomGroup G] : Prop where
  /-- Addition is commutative. -/
  add_comm : ∀ g h : G, g + h = h + g

/-- Typeclass asserting that a Hom-group is abelian (commutative). -/
@[to_additive existing IsAddCommHomGroup]
class IsCommHomGroup (G : Type u) [HomGroup G] : Prop where
  /-- Multiplication is commutative. -/
  mul_comm : ∀ g h : G, g * h = h * g

namespace HomGroup

section Basic

variable {G : Type u} [HomGroup G]

@[to_additive]
theorem mul_hom_assoc_eq (g h k : G) :
    twist g * (h * k) = (g * h) * twist k :=
  HomGroup.mul_hom_assoc g h k

@[to_additive (attr := simp)]
theorem map_mul_twist (g h : G) : twist (g * h) = twist g * twist h :=
  HomGroup.map_mul g h

@[to_additive (attr := simp)]
theorem mul_one_eq (g : G) : g * 1 = twist g :=
  HomGroup.mul_one g

@[to_additive (attr := simp)]
theorem one_mul_eq (g : G) : 1 * g = twist g :=
  HomGroup.one_mul g

@[to_additive (attr := simp)]
theorem map_one_twist : twist (1 : G) = 1 :=
  HomGroup.map_one

@[to_additive (attr := simp)]
theorem mul_inv_rev_eq (g h : G) : (g * h)⁻¹ = h⁻¹ * g⁻¹ :=
  HomGroup.mul_inv_rev g h

@[to_additive (attr := simp)]
theorem iterate_twist_mul (n : ℕ) (g h : G) :
    twist^[n] (g * h) = twist^[n] g * twist^[n] h := by
  induction n generalizing g h with
  | zero => rfl
  | succ n ih =>
      simp only [Function.iterate_succ_apply']
      rw [ih, map_mul_twist]

@[to_additive (attr := simp)]
theorem iterate_twist_one (n : ℕ) : twist^[n] (1 : G) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', ih]

/-- The invertibility index of an element `g` in a Hom-group: the smallest `k : ℕ` such that
`α^[k] (g * g⁻¹) = 1` and `α^[k] (g⁻¹ * g) = 1`. -/
@[to_additive /-- The invertibility index of an element `g` in an additive Hom-group: the
smallest `k : ℕ` such that `α^[k] (g + -g) = 0` and `α^[k] (-g + g) = 0`. -/]
noncomputable def invIndex (g : G) : ℕ := by
  classical
  exact Nat.find (HomGroup.exists_inv_index g)

@[to_additive]
theorem invIndex_spec (g : G) :
    twist^[invIndex g] (g * g⁻¹) = 1 ∧ twist^[invIndex g] (g⁻¹ * g) = 1 := by
  classical
  exact Nat.find_spec (HomGroup.exists_inv_index g)

@[to_additive]
theorem twist_invIndex_mul_inv (g : G) : twist^[invIndex g] (g * g⁻¹) = 1 :=
  (invIndex_spec g).1

@[to_additive]
theorem twist_invIndex_inv_mul (g : G) : twist^[invIndex g] (g⁻¹ * g) = 1 :=
  (invIndex_spec g).2

@[to_additive]
theorem invIndex_le {g : G} {k : ℕ}
    (hk : twist^[k] (g * g⁻¹) = 1 ∧ twist^[k] (g⁻¹ * g) = 1) : invIndex g ≤ k := by
  classical
  exact Nat.find_le hk

@[to_additive]
theorem twist_mul_inv_eq_one_of_le {g : G} {i : ℕ} (hi : invIndex g ≤ i) :
    twist^[i] (g * g⁻¹) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [add_comm, Function.iterate_add_apply, twist_invIndex_mul_inv, iterate_twist_one]

@[to_additive]
theorem twist_inv_mul_eq_one_of_le {g : G} {i : ℕ} (hi : invIndex g ≤ i) :
    twist^[i] (g⁻¹ * g) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [add_comm, Function.iterate_add_apply, twist_invIndex_inv_mul, iterate_twist_one]

/-- Multiplicativity of the twist map follows automatically from left Hom-unitarity,
`twist 1 = 1`, and Hom-associativity. -/
@[to_additive /-- Additivity of the twist map follows automatically from left additive
Hom-unitarity, `twist 0 = 0`, and additive Hom-associativity. -/]
theorem map_mul_of_homAssoc_homUnit {M : Type u} [Mul M] [One M] (α : M → M)
    (h_assoc : ∀ g h k : M, α g * (h * k) = (g * h) * α k)
    (h_one_mul : ∀ g : M, 1 * g = α g)
    (h_map_one : α 1 = 1) (g h : M) : α (g * h) = α g * α h := by
  calc
    α (g * h) = 1 * (g * h) := (h_one_mul _).symm
    _ = α 1 * (g * h) := by rw [h_map_one]
    _ = (1 * g) * α h := h_assoc 1 g h
    _ = α g * α h := by rw [h_one_mul]

/-- Construct a Hom-group from the stronger inverse law `g * g⁻¹ = 1` and `g⁻¹ * g = 1`. -/
@[instance_reducible, to_additive /-- Construct an additive Hom-group from the stronger negation law
`g + -g = 0` and `-g + g = 0`. -/]
def ofMulInv {M : Type u} [Mul M] [One M] [Inv M] (twist : M → M)
    (mul_hom_assoc : ∀ g h k : M, twist g * (h * k) = (g * h) * twist k)
    (map_mul : ∀ g h : M, twist (g * h) = twist g * twist h)
    (mul_one : ∀ g : M, g * 1 = twist g)
    (one_mul : ∀ g : M, 1 * g = twist g)
    (map_one : twist 1 = 1)
    (mul_inv_rev : ∀ g h : M, (g * h)⁻¹ = h⁻¹ * g⁻¹)
    (mul_inv : ∀ g : M, g * g⁻¹ = 1)
    (inv_mul : ∀ g : M, g⁻¹ * g = 1) : HomGroup M where
  twist := twist
  mul_hom_assoc := mul_hom_assoc
  map_mul := map_mul
  mul_one := mul_one
  one_mul := one_mul
  map_one := map_one
  mul_inv_rev := mul_inv_rev
  exists_inv_index g := ⟨0, mul_inv g, inv_mul g⟩

/-- In every Hom-group, `twist (1⁻¹) = 1` unconditionally. -/
@[to_additive (attr := simp) /-- In every additive Hom-group, `twist (-0) = 0`
unconditionally. -/]
theorem twist_inv_one : twist ((1 : G)⁻¹) = 1 := by
  have hsq : ∀ w : G, w * w = w → twist^[2] w = 1 → twist w = 1 := by
    intro w hw h2
    have hv : twist (twist w) = 1 := h2
    have hvv : twist w * twist w = twist w := by
      rw [← map_mul_twist, hw]
    have h1 : twist (twist w) * (twist w * w) = (twist w * twist w) * twist w :=
      mul_hom_assoc_eq (twist w) (twist w) w
    rw [hv, one_mul_eq, map_mul_twist, hv, one_mul_eq, hv, hvv] at h1
    exact (h1.trans hvv).symm
  obtain ⟨k, hk, _⟩ := HomGroup.exists_inv_index (1 : G)
  have h1k : twist^[k + 1] ((1 : G)⁻¹) = 1 := by
    rw [Function.iterate_succ_apply, ← one_mul_eq ((1 : G)⁻¹)]
    exact hk
  have hidem : (1 : G)⁻¹ * (1 : G)⁻¹ = (1 : G)⁻¹ := by
    rw [← mul_inv_rev_eq, one_mul_eq, map_one_twist]
  have hidem_iter : ∀ m : ℕ, twist^[m] ((1 : G)⁻¹) * twist^[m] ((1 : G)⁻¹) =
      twist^[m] ((1 : G)⁻¹) := fun m => by
    rw [← iterate_twist_mul, hidem]
  suffices hstep : ∀ n : ℕ, 1 ≤ n → twist^[n] ((1 : G)⁻¹) = 1 → twist ((1 : G)⁻¹) = 1 from
    hstep (k + 1) (Nat.succ_pos k) h1k
  intro n hn
  induction n with
  | zero => exact absurd hn (by omega)
  | succ m ih =>
      intro hm
      cases m with
      | zero => simpa using hm
      | succ j =>
          apply ih (Nat.succ_pos j)
          rw [Function.iterate_succ_apply']
          apply hsq (twist^[j] ((1 : G)⁻¹)) (hidem_iter j)
          rw [show j + 1 + 1 = 2 + j by omega, Function.iterate_add_apply] at hm
          exact hm

@[to_additive]
theorem one_mul_inv_one : (1 : G) * (1 : G)⁻¹ = 1 := by
  rw [one_mul_eq, twist_inv_one]

@[to_additive]
theorem inv_one_mul_one : (1 : G)⁻¹ * (1 : G) = 1 := by
  rw [mul_one_eq, twist_inv_one]

@[to_additive (attr := simp)]
theorem invIndex_one : invIndex (1 : G) = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact invIndex_le ⟨one_mul_inv_one, inv_one_mul_one⟩

@[to_additive]
theorem twist_mul_inv_twist (g : G) : twist g * (twist g)⁻¹ = twist (g * g⁻¹) := by
  have h : (twist g)⁻¹ = g⁻¹ * (1 : G)⁻¹ := by
    rw [← mul_inv_rev_eq, one_mul_eq]
  rw [h, mul_hom_assoc_eq, twist_inv_one, mul_one_eq]

@[to_additive]
theorem inv_twist_mul_twist (g : G) : (twist g)⁻¹ * twist g = twist (g⁻¹ * g) := by
  have h : (twist g)⁻¹ = (1 : G)⁻¹ * g⁻¹ := by
    rw [← mul_inv_rev_eq, mul_one_eq]
  rw [h, ← mul_hom_assoc_eq, twist_inv_one, one_mul_eq]

/-- For every Hom-group and every `g` with `1 ≤ invIndex g`,
`invIndex (twist g) = invIndex g - 1`. -/
@[to_additive /-- For every additive Hom-group and every `g` with `1 ≤ negIndex g`,
`negIndex (twist g) = negIndex g - 1`. -/]
theorem invIndex_twist_of_pos {g : G} (hg : 1 ≤ invIndex g) :
    invIndex (twist g) = invIndex g - 1 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hg
  rw [add_comm] at hk
  have h_le : invIndex (twist g) ≤ k := by
    apply invIndex_le
    have hsp := invIndex_spec g
    rw [hk, Function.iterate_succ_apply, Function.iterate_succ_apply,
      ← twist_mul_inv_twist, ← inv_twist_mul_twist] at hsp
    exact hsp
  have h_ge : k + 1 ≤ invIndex (twist g) + 1 := by
    rw [← hk]
    apply invIndex_le
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      ← twist_mul_inv_twist, ← inv_twist_mul_twist]
    exact invIndex_spec (twist g)
  omega

@[to_additive]
theorem invIndex_twist_of_eq_zero {g : G} (hg : invIndex g = 0) :
    invIndex (twist g) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply invIndex_le
  have hspec := invIndex_spec g
  rw [hg] at hspec
  simp only [Function.iterate_zero_apply] at hspec
  simp [twist_mul_inv_twist, inv_twist_mul_twist, hspec.1, hspec.2]

end Basic

/-- The twist map of a regular Hom-group as an equivalence `G ≃ G`. -/
@[to_additive /-- The twist map of a regular additive Hom-group as an equivalence `G ≃ G`. -/]
noncomputable def twistEquiv (G : Type u) [HomGroup G] [IsRegularHomGroup G] : G ≃ G :=
  Equiv.ofBijective twist IsRegularHomGroup.bijective_twist

section Regular

variable {G : Type u} [HomGroup G]

@[to_additive]
theorem twist_inv_of_inv_one (h1 : (1 : G)⁻¹ = 1) (g : G) :
    twist g⁻¹ = (twist g)⁻¹ := by
  have h : (twist g)⁻¹ = (1 : G)⁻¹ * g⁻¹ := by
    rw [← mul_inv_rev_eq, mul_one_eq]
  rw [h, h1, one_mul_eq]

@[to_additive]
theorem inv_one_eq_one_iff_forall_twist_inv :
    (1 : G)⁻¹ = 1 ↔ ∀ g : G, twist g⁻¹ = (twist g)⁻¹ := by
  refine ⟨fun h => twist_inv_of_inv_one h, fun h => ?_⟩
  have h1 := h (1 : G)
  rw [twist_inv_one, map_one_twist] at h1
  exact h1.symm

section IsRegular

variable [IsRegularHomGroup G]

@[to_additive]
theorem twist_bijective : Function.Bijective (twist (G := G)) :=
  IsRegularHomGroup.bijective_twist

@[to_additive]
theorem twist_injective : Function.Injective (twist (G := G)) :=
  twist_bijective.injective

@[to_additive]
theorem twist_surjective : Function.Surjective (twist (G := G)) :=
  twist_bijective.surjective

@[to_additive]
theorem iterate_twist_injective (n : ℕ) : Function.Injective (twist^[n] : G → G) :=
  twist_injective.iterate n

@[to_additive]
theorem iterate_twist_surjective (n : ℕ) : Function.Surjective (twist^[n] : G → G) :=
  twist_surjective.iterate n

@[to_additive (attr := simp)]
theorem twistEquiv_apply (g : G) : twistEquiv G g = twist g :=
  rfl

@[to_additive (attr := simp)]
theorem twist_twistEquiv_symm (g : G) : twist ((twistEquiv G).symm g) = g :=
  (twistEquiv G).apply_symm_apply g

@[to_additive (attr := simp)]
theorem twistEquiv_symm_twist (g : G) : (twistEquiv G).symm (twist g) = g :=
  (twistEquiv G).symm_apply_apply g

@[to_additive (attr := simp)]
theorem twistEquiv_symm_one : (twistEquiv G).symm (1 : G) = 1 := by
  apply twist_injective
  simp

@[to_additive (attr := simp)]
theorem twistEquiv_symm_mul (g h : G) :
    (twistEquiv G).symm (g * h) = (twistEquiv G).symm g * (twistEquiv G).symm h := by
  apply twist_injective
  simp

@[to_additive (attr := simp)]
theorem mul_inv_self (g : G) : g * g⁻¹ = 1 := by
  apply iterate_twist_injective (invIndex g)
  rw [twist_invIndex_mul_inv, iterate_twist_one]

@[to_additive (attr := simp)]
theorem inv_mul_self (g : G) : g⁻¹ * g = 1 := by
  apply iterate_twist_injective (invIndex g)
  rw [twist_invIndex_inv_mul, iterate_twist_one]

@[to_additive (attr := simp)]
theorem invIndex_eq_zero_of_isRegular (g : G) : invIndex g = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact invIndex_le ⟨mul_inv_self g, inv_mul_self g⟩

@[to_additive (attr := simp)]
theorem inv_one : (1 : G)⁻¹ = 1 := by
  apply twist_injective
  rw [twist_inv_one, map_one_twist]

@[to_additive (attr := simp)]
theorem twist_inv (g : G) : twist g⁻¹ = (twist g)⁻¹ :=
  twist_inv_of_inv_one inv_one g

@[to_additive (attr := simp)]
theorem twistEquiv_symm_inv (g : G) :
    (twistEquiv G).symm g⁻¹ = ((twistEquiv G).symm g)⁻¹ := by
  apply twist_injective
  simp

/-- Uniqueness of right inverse in a regular Hom-group. -/
@[to_additive /-- Uniqueness of right additive inverse in a regular additive Hom-group. -/]
theorem eq_inv_of_mul_eq_one {g h : G} (hgh : g * h = 1) : h = g⁻¹ := by
  apply iterate_twist_injective 2
  have h1 : (g⁻¹ * g) * twist h = twist g⁻¹ * (g * h) :=
    (mul_hom_assoc_eq g⁻¹ g h).symm
  rw [inv_mul_self, one_mul_eq, hgh, mul_one_eq] at h1
  simpa [Function.iterate_succ_apply'] using h1

/-- Uniqueness of left inverse in a regular Hom-group. -/
@[to_additive /-- Uniqueness of left additive inverse in a regular additive Hom-group. -/]
theorem eq_inv_of_eq_one_mul {g h : G} (hhg : h * g = 1) : h = g⁻¹ := by
  apply iterate_twist_injective 2
  have h1 : twist h * (g * g⁻¹) = (h * g) * twist g⁻¹ :=
    mul_hom_assoc_eq h g g⁻¹
  rw [mul_inv_self, mul_one_eq, hhg, one_mul_eq] at h1
  simpa [Function.iterate_succ_apply'] using h1

@[to_additive (attr := simp)]
theorem inv_inv (g : G) : (g⁻¹)⁻¹ = g :=
  (eq_inv_of_mul_eq_one (inv_mul_self g)).symm

@[to_additive]
theorem inv_injective : Function.Injective (Inv.inv : G → G) := fun a b hab => by
  simpa using congrArg Inv.inv hab

end IsRegular

end Regular

section Comm

variable {G : Type u} [HomGroup G] [IsCommHomGroup G]

@[to_additive]
theorem mul_comm_eq (g h : G) : g * h = h * g :=
  IsCommHomGroup.mul_comm g h

end Comm

end HomGroup

section NonRegularCounterexample

/-- A 2-element Hom-group on `Fin 2` with `1 = 0`, `α _ = 0`,
`μ x y = if x = 1 ∧ y = 1 then 1 else 0`, and constant inversion `inv _ = 1`, witnessing that
non-regular Hom-groups need not satisfy `1⁻¹ = 1` or `α(g⁻¹) = α(g)⁻¹`. -/
@[ext]
structure TwoElemBadHomGroup where
  /-- Underlying `Fin 2` value. -/
  val : Fin 2
  deriving DecidableEq

/-- Equivalence between `TwoElemBadHomGroup` and `Fin 2`. -/
def twoElemBadEquiv : TwoElemBadHomGroup ≃ Fin 2 where
  toFun := TwoElemBadHomGroup.val
  invFun := TwoElemBadHomGroup.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : HomGroup TwoElemBadHomGroup where
  mul x y := ⟨if x.val = 1 ∧ y.val = 1 then 1 else 0⟩
  one := ⟨0⟩
  inv _ := ⟨1⟩
  twist _ := ⟨0⟩
  mul_hom_assoc g h k := by
    cases g with | mk g =>
    cases h with | mk h =>
    cases k with | mk k =>
    have hdec : ∀ a b c : Fin 2,
        (⟨if (0 : Fin 2) = 1 ∧ (if b = 1 ∧ c = 1 then (1 : Fin 2) else 0) = 1 then 1 else 0⟩ :
          TwoElemBadHomGroup) =
        ⟨if (if a = 1 ∧ b = 1 then (1 : Fin 2) else 0) = 1 ∧ (0 : Fin 2) = 1 then 1 else 0⟩ := by
      decide
    exact hdec g h k
  map_mul g h := by
    cases g with | mk g =>
    cases h with | mk h =>
    have hdec : (⟨0⟩ : TwoElemBadHomGroup) =
        ⟨if (0 : Fin 2) = 1 ∧ (0 : Fin 2) = 1 then 1 else 0⟩ := by
      decide
    exact hdec
  mul_one g := by
    cases g with | mk g =>
    have hdec : ∀ a : Fin 2,
        (⟨if a = 1 ∧ (0 : Fin 2) = 1 then 1 else 0⟩ : TwoElemBadHomGroup) = ⟨0⟩ := by decide
    exact hdec g
  one_mul g := by
    cases g with | mk g =>
    have hdec : ∀ a : Fin 2,
        (⟨if (0 : Fin 2) = 1 ∧ a = 1 then 1 else 0⟩ : TwoElemBadHomGroup) = ⟨0⟩ := by decide
    exact hdec g
  map_one := rfl
  mul_inv_rev _ _ := rfl
  exists_inv_index g := ⟨1, rfl, rfl⟩

/-- Counterexample showing `1⁻¹ ≠ 1` in `TwoElemBadHomGroup`. -/
theorem twoElemBad_inv_one_ne : (1 : TwoElemBadHomGroup)⁻¹ ≠ 1 := by
  decide

/-- Counterexample showing `α(1⁻¹) ≠ (α 1)⁻¹` in `TwoElemBadHomGroup`. -/
theorem twoElemBad_twist_inv_ne_inv_twist :
    HomGroup.twist (1 : TwoElemBadHomGroup)⁻¹ ≠ (HomGroup.twist (1 : TwoElemBadHomGroup))⁻¹ := by
  decide

/-- At `g = 1`, `invIndex 1 = 0` so `(invIndex (twist 1) : ℤ) ≠ (invIndex 1 : ℤ) - 1`. -/
theorem twoElemBad_invIndex_twist_one_ne_sub_one_int :
    (HomGroup.invIndex (HomGroup.twist (1 : TwoElemBadHomGroup)) : ℤ) ≠
      (HomGroup.invIndex (1 : TwoElemBadHomGroup) : ℤ) - 1 := by
  rw [HomGroup.map_one_twist, HomGroup.invIndex_one]
  norm_num

end NonRegularCounterexample

section Examples

/-- The twisted Hom-group `G_φ` of an ordinary group `(G, *)` along a group endomorphism
`φ : G →* G`, with multiplication `x * y = φ (x * y)`. -/
@[ext]
structure TwistHomGroup {G : Type u} [Group G] (φ : G →* G) where
  /-- Underlying group element. -/
  val : G

/-- The additive twisted Hom-group `A_φ` of an ordinary additive group `(A, +)` along an
additive group endomorphism `φ : A →+ A`, with addition `x + y = φ (x + y)`. -/
@[ext]
structure AddTwistHomGroup {A : Type u} [AddGroup A] (φ : A →+ A) where
  /-- Underlying additive group element. -/
  val : A

namespace TwistHomGroup

variable {G : Type u} [Group G] {φ : G →* G}

/-- Canonical bijection between `TwistHomGroup φ` and `G`. -/
def equiv (φ : G →* G) : TwistHomGroup φ ≃ G where
  toFun := TwistHomGroup.val
  invFun := TwistHomGroup.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : Mul (TwistHomGroup φ) := ⟨fun x y => ⟨φ (x.val * y.val)⟩⟩
instance : One (TwistHomGroup φ) := ⟨⟨1⟩⟩
instance : Inv (TwistHomGroup φ) := ⟨fun x => ⟨x.val⁻¹⟩⟩

@[simp]
theorem val_mul (x y : TwistHomGroup φ) : (x * y).val = φ (x.val * y.val) :=
  rfl

@[simp]
theorem val_one : (1 : TwistHomGroup φ).val = 1 :=
  rfl

@[simp]
theorem val_inv (x : TwistHomGroup φ) : x⁻¹.val = x.val⁻¹ :=
  rfl

instance : HomGroup (TwistHomGroup φ) :=
  HomGroup.ofMulInv (fun x => ⟨φ x.val⟩)
    (fun _ _ _ => by ext; simp [map_mul, mul_assoc])
    (fun _ _ => by ext; simp [map_mul])
    (fun _ => by ext; simp)
    (fun _ => by ext; simp)
    (by ext; simp)
    (fun _ _ => by ext; simp)
    (fun _ => by ext; simp)
    (fun _ => by ext; simp)

@[simp]
theorem val_twist (x : TwistHomGroup φ) : (HomGroup.twist x).val = φ x.val :=
  rfl

theorem isRegular_iff :
    IsRegularHomGroup (TwistHomGroup φ) ↔ Function.Bijective φ := by
  constructor
  · intro h
    refine ⟨fun a b hab => ?_, fun b => ?_⟩
    · have h1 : HomGroup.twist (⟨a⟩ : TwistHomGroup φ) = HomGroup.twist ⟨b⟩ := by
        ext; exact hab
      exact congrArg TwistHomGroup.val (h.bijective_twist.injective h1)
    · obtain ⟨⟨a⟩, ha⟩ := h.bijective_twist.surjective ⟨b⟩
      exact ⟨a, congrArg TwistHomGroup.val ha⟩
  · intro hbij
    refine ⟨⟨fun a b h => by ext; exact hbij.injective (congrArg TwistHomGroup.val h),
      fun ⟨b⟩ => ?_⟩⟩
    obtain ⟨a, ha⟩ := hbij.surjective b
    exact ⟨⟨a⟩, by ext; exact ha⟩

instance [hbij : Fact (Function.Bijective φ)] : IsRegularHomGroup (TwistHomGroup φ) :=
  isRegular_iff.mpr hbij.out

theorem invIndex_eq_zero (x : TwistHomGroup φ) : HomGroup.invIndex x = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply HomGroup.invIndex_le
  constructor <;> ext <;> simp

end TwistHomGroup

instance {G : Type u} [CommGroup G] (φ : G →* G) : IsCommHomGroup (TwistHomGroup φ) where
  mul_comm x y := by ext; simp [mul_comm]

namespace AddTwistHomGroup

variable {A : Type u} [AddGroup A] {φ : A →+ A}

/-- Canonical bijection between `AddTwistHomGroup φ` and `A`. -/
def equiv (φ : A →+ A) : AddTwistHomGroup φ ≃ A where
  toFun := AddTwistHomGroup.val
  invFun := AddTwistHomGroup.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : Add (AddTwistHomGroup φ) := ⟨fun x y => ⟨φ (x.val + y.val)⟩⟩
instance : Zero (AddTwistHomGroup φ) := ⟨⟨0⟩⟩
instance : Neg (AddTwistHomGroup φ) := ⟨fun x => ⟨-x.val⟩⟩

@[simp]
theorem val_add (x y : AddTwistHomGroup φ) : (x + y).val = φ (x.val + y.val) :=
  rfl

@[simp]
theorem val_zero : (0 : AddTwistHomGroup φ).val = 0 :=
  rfl

@[simp]
theorem val_neg (x : AddTwistHomGroup φ) : (-x).val = -x.val :=
  rfl

instance : AddHomGroup (AddTwistHomGroup φ) where
  twist x := ⟨φ x.val⟩
  add_hom_assoc _ _ _ := by ext; simp [map_add, add_assoc]
  map_add _ _ := by ext; simp [map_add]
  add_zero _ := by ext; simp
  zero_add _ := by ext; simp
  map_zero := by ext; simp
  add_neg_rev _ _ := by ext; simp
  exists_neg_index _ := ⟨0, by ext; simp, by ext; simp⟩

@[simp]
theorem val_twist (x : AddTwistHomGroup φ) : (AddHomGroup.twist x).val = φ x.val :=
  rfl

theorem isRegular_iff :
    IsRegularAddHomGroup (AddTwistHomGroup φ) ↔ Function.Bijective φ := by
  constructor
  · intro h
    refine ⟨fun a b hab => ?_, fun b => ?_⟩
    · have h1 : AddHomGroup.twist (⟨a⟩ : AddTwistHomGroup φ) = AddHomGroup.twist ⟨b⟩ := by
        ext; exact hab
      exact congrArg AddTwistHomGroup.val (h.bijective_twist.injective h1)
    · obtain ⟨⟨a⟩, ha⟩ := h.bijective_twist.surjective ⟨b⟩
      exact ⟨a, congrArg AddTwistHomGroup.val ha⟩
  · intro hbij
    refine ⟨⟨fun a b h => by ext; exact hbij.injective (congrArg AddTwistHomGroup.val h),
      fun ⟨b⟩ => ?_⟩⟩
    obtain ⟨a, ha⟩ := hbij.surjective b
    exact ⟨⟨a⟩, by ext; exact ha⟩

instance [hbij : Fact (Function.Bijective φ)] : IsRegularAddHomGroup (AddTwistHomGroup φ) :=
  isRegular_iff.mpr hbij.out

theorem negIndex_eq_zero (x : AddTwistHomGroup φ) : AddHomGroup.negIndex x = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply AddHomGroup.negIndex_le
  constructor <;> ext <;> simp

end AddTwistHomGroup

instance {A : Type u} [AddCommGroup A] (φ : A →+ A) :
    IsAddCommHomGroup (AddTwistHomGroup φ) where
  add_comm x y := by
    ext
    simp [AddTwistHomGroup.val_add, add_comm]

section Prod

private lemma iterate_prod_map {α β : Type*} (f : α → α) (g : β → β) (n : ℕ) (x : α × β) :
    (fun p : α × β => (f p.1, g p.2))^[n] x = (f^[n] x.1, g^[n] x.2) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', ih]

variable {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]

/-- Direct product of two Hom-groups. -/
@[to_additive /-- Direct product of two additive Hom-groups. -/]
instance Prod.instHomGroup : HomGroup (G × H) where
  mul x y := (x.1 * y.1, x.2 * y.2)
  one := (1, 1)
  inv x := (x.1⁻¹, x.2⁻¹)
  twist x := (HomGroup.twist x.1, HomGroup.twist x.2)
  mul_hom_assoc a b c := Prod.ext (HomGroup.mul_hom_assoc _ _ _) (HomGroup.mul_hom_assoc _ _ _)
  map_mul a b := Prod.ext (HomGroup.map_mul _ _) (HomGroup.map_mul _ _)
  mul_one a := Prod.ext (HomGroup.mul_one _) (HomGroup.mul_one _)
  one_mul a := Prod.ext (HomGroup.one_mul _) (HomGroup.one_mul _)
  map_one := Prod.ext HomGroup.map_one HomGroup.map_one
  mul_inv_rev a b := Prod.ext (HomGroup.mul_inv_rev _ _) (HomGroup.mul_inv_rev _ _)
  exists_inv_index a := by
    refine ⟨max (HomGroup.invIndex a.1) (HomGroup.invIndex a.2), ?_, ?_⟩
    · rw [iterate_prod_map]
      exact Prod.ext (HomGroup.twist_mul_inv_eq_one_of_le (le_max_left _ _))
        (HomGroup.twist_mul_inv_eq_one_of_le (le_max_right _ _))
    · rw [iterate_prod_map]
      exact Prod.ext (HomGroup.twist_inv_mul_eq_one_of_le (le_max_left _ _))
        (HomGroup.twist_inv_mul_eq_one_of_le (le_max_right _ _))

@[to_additive (attr := simp) fst_add_twist]
theorem Prod.fst_twist (x : G × H) : (HomGroup.twist x).1 = HomGroup.twist x.1 :=
  rfl

@[to_additive (attr := simp) snd_add_twist]
theorem Prod.snd_twist (x : G × H) : (HomGroup.twist x).2 = HomGroup.twist x.2 :=
  rfl

@[to_additive (attr := simp)]
theorem Prod.fst_mul_hom (x y : G × H) : (x * y).1 = x.1 * y.1 :=
  rfl

@[to_additive (attr := simp)]
theorem Prod.snd_mul_hom (x y : G × H) : (x * y).2 = x.2 * y.2 :=
  rfl

@[to_additive (attr := simp)]
theorem Prod.fst_one_hom : ((1 : G × H)).1 = 1 :=
  rfl

@[to_additive (attr := simp)]
theorem Prod.snd_one_hom : ((1 : G × H)).2 = 1 :=
  rfl

@[to_additive (attr := simp)]
theorem Prod.fst_inv_hom (x : G × H) : (x⁻¹).1 = x.1⁻¹ :=
  rfl

@[to_additive (attr := simp)]
theorem Prod.snd_inv_hom (x : G × H) : (x⁻¹).2 = x.2⁻¹ :=
  rfl

@[to_additive]
instance Prod.instIsRegularHomGroup [IsRegularHomGroup G] [IsRegularHomGroup H] :
    IsRegularHomGroup (G × H) where
  bijective_twist := by
    refine ⟨fun a b hab => Prod.ext (HomGroup.twist_injective (congrArg Prod.fst hab))
      (HomGroup.twist_injective (congrArg Prod.snd hab)), fun b => ?_⟩
    obtain ⟨a1, ha1⟩ := HomGroup.twist_surjective (G := G) b.1
    obtain ⟨a2, ha2⟩ := HomGroup.twist_surjective (G := H) b.2
    exact ⟨(a1, a2), Prod.ext ha1 ha2⟩

@[to_additive]
instance Prod.instIsCommHomGroup [IsCommHomGroup G] [IsCommHomGroup H] :
    IsCommHomGroup (G × H) where
  mul_comm a b := Prod.ext (HomGroup.mul_comm_eq a.1 b.1) (HomGroup.mul_comm_eq a.2 b.2)

end Prod

/-- The ring isomorphism `End(ℤ) ≃+* ℤ` sending `f : AddMonoid.End ℤ` to `f 1`. -/
def intEndRingEquivInt : AddMonoid.End ℤ ≃+* ℤ where
  toFun f := f 1
  invFun q := AddMonoidHom.mulLeft q
  left_inv f := by
    ext x
    change (AddMonoidHom.mulLeft (f 1) : ℤ →+ ℤ) x = (f : ℤ →+ ℤ) x
    simp only [AddMonoidHom.coe_mulLeft]
    have hf := (f : ℤ →+ ℤ).map_zsmul x 1
    simp only [zsmul_eq_mul, mul_one] at hf
    rw [Int.mul_comm]
    exact hf.symm
  right_inv q := by
    change AddMonoidHom.mulLeft q 1 = q
    simp [AddMonoidHom.coe_mulLeft]
  map_mul' f g := by
    change (f : ℤ →+ ℤ) ((g : ℤ →+ ℤ) 1) = (f : ℤ →+ ℤ) 1 * (g : ℤ →+ ℤ) 1
    have hf := (f : ℤ →+ ℤ).map_zsmul ((g : ℤ →+ ℤ) 1) 1
    simp only [zsmul_eq_mul, Int.cast_id, mul_one] at hf
    exact hf.trans (Int.mul_comm _ _)
  map_add' _ _ := rfl

/-- The `q`-additive Hom-group of integers `(ℤ, +_q, 0, α)` with `n +_q m = q * (n + m)` and
`α n = q * n`. -/
abbrev IntQAddHomGroup (q : ℤ) : Type :=
  AddTwistHomGroup (AddMonoidHom.mulLeft q)

/-- The `q`-additive Hom-associativity identity `q * n +_q (m +_q p) = (n +_q m) +_q q * p
= q^2 * (n + m + p)`. -/
theorem intQAdd_hom_assoc_formula (q : ℤ) (n m p : IntQAddHomGroup q) :
    (AddHomGroup.twist n + (m + p)).val = q ^ 2 * (n.val + m.val + p.val) ∧
      ((n + m) + AddHomGroup.twist p).val = q ^ 2 * (n.val + m.val + p.val) := by
  constructor <;> · simp only [AddTwistHomGroup.val_add, AddTwistHomGroup.val_twist,
      AddMonoidHom.coe_mulLeft]; ring

/-- `(ℤ, +_q, 0, α)` is regular iff `q = 1 ∨ q = -1`. -/
theorem isRegularAddHomGroup_intQAdd_iff (q : ℤ) :
    IsRegularAddHomGroup (IntQAddHomGroup q) ↔ q = 1 ∨ q = -1 := by
  rw [AddTwistHomGroup.isRegular_iff]
  constructor
  · intro hbij
    obtain ⟨n, hn⟩ := hbij.surjective 1
    simp only [AddMonoidHom.coe_mulLeft] at hn
    exact Int.eq_one_or_neg_one_of_mul_eq_one hn
  · rintro (rfl | rfl)
    · refine ⟨fun a b h => by simpa using h, fun b => ⟨b, by simp⟩⟩
    · refine ⟨fun a b h => by simpa using h, fun b => ⟨-b, by simp⟩⟩

end Examples

namespace HomGroup

section Properties

variable {G : Type u} [HomGroup G]

/-- If `g * g = α g` and `α^[2] g = g` in a Hom-group, then `g = 1`. -/
@[to_additive /-- If `g + g = α g` and `α^[2] g = g` in an additive Hom-group, then `g = 0`. -/]
theorem eq_one_of_mul_self_eq_twist_of_twist_sq {g : G}
    (hsq : g * g = twist g) (h2 : twist^[2] g = g) : g = 1 := by
  have h2k : ∀ k : ℕ, twist^[2 * k] g = g := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ, Function.iterate_add_apply, h2, ih]
  set k := invIndex g
  let h : G := twist^[2 * k] g⁻¹
  have hhg : h * g = 1 := by
    change twist^[2 * k] g⁻¹ * g = 1
    nth_rw 2 [← h2k k]
    rw [← iterate_twist_mul]
    exact twist_inv_mul_eq_one_of_le (by omega)
  have hchain : twist^[2] g = 1 := by
    calc
      twist^[2] g = 1 * twist g := by simp [Function.iterate_succ_apply']
      _ = (h * g) * twist g := by rw [hhg]
      _ = twist h * (g * g) := (mul_hom_assoc_eq h g g).symm
      _ = twist h * twist g := by rw [hsq]
      _ = twist (h * g) := (map_mul_twist h g).symm
      _ = twist 1 := by rw [hhg]
      _ = 1 := map_one_twist
  exact h2.symm.trans hchain

/-- Cancellation of `twist^[i] g` on the left up to `twist^[2]` when `twist^[i] (g⁻¹ * g) = 1`. -/
@[to_additive /-- Additive cancellation of `twist^[i] g` on the left up to `twist^[2]` when
`twist^[i] (-g + g) = 0`. -/]
theorem twist_sq_eq_of_twist_inv_mul_eq_one {g h k : G} {i : ℕ}
    (hi : twist^[i] (g⁻¹ * g) = 1)
    (heq : twist^[i] g * h = twist^[i] g * k) :
    twist^[2] h = twist^[2] k := by
  have step : ∀ x : G, twist^[2] x = twist^[i + 1] g⁻¹ * (twist^[i] g * x) := fun x => by
    calc
      twist^[2] x = 1 * twist x := by simp [Function.iterate_succ_apply']
      _ = twist^[i] (g⁻¹ * g) * twist x := by rw [hi]
      _ = (twist^[i] g⁻¹ * twist^[i] g) * twist x := by rw [iterate_twist_mul]
      _ = twist (twist^[i] g⁻¹) * (twist^[i] g * x) := (mul_hom_assoc_eq _ _ _).symm
      _ = twist^[i + 1] g⁻¹ * (twist^[i] g * x) := by rw [Function.iterate_succ_apply']
  rw [step h, heq, ← step k]

/-- If `twist^[i] g * h = twist^[i] g * k` for all `i ≥ invIndex g`, then
`twist^[2] h = twist^[2] k`. -/
@[to_additive /-- If `twist^[i] g + h = twist^[i] g + k` for all `i ≥ negIndex g`, then
`twist^[2] h = twist^[2] k`. -/]
theorem twist_sq_eq_of_forall_ge_invIndex (g h k : G)
    (heq : ∀ i ≥ invIndex g, twist^[i] g * h = twist^[i] g * k) :
    twist^[2] h = twist^[2] k :=
  twist_sq_eq_of_twist_inv_mul_eq_one (twist_invIndex_inv_mul g) (heq _ le_rfl)

/-- Left cancellation in a regular Hom-group. -/
@[to_additive /-- Left cancellation in a regular additive Hom-group. -/]
theorem mul_left_cancel [IsRegularHomGroup G] {g h k : G} (heq : g * h = g * k) :
    h = k := by
  apply iterate_twist_injective 2
  exact twist_sq_eq_of_twist_inv_mul_eq_one (i := 0) (inv_mul_self g) heq

/-- Right cancellation in a regular Hom-group. -/
@[to_additive /-- Right cancellation in a regular additive Hom-group. -/]
theorem mul_right_cancel [IsRegularHomGroup G] {g h k : G} (heq : h * g = k * g) :
    h = k := by
  apply inv_injective
  apply mul_left_cancel (g := g⁻¹)
  rw [← mul_inv_rev_eq, ← mul_inv_rev_eq, heq]

/-- If `(twist^[i] g * h) * (k * twist^[j] l) = (twist^[i] g * k) * (h * twist^[j] l)` at
`i, j` satisfying `twist^[i] (g⁻¹ * g) = 1` and `twist^[j] (l * l⁻¹) = 1`, then
`twist^[3] (h * k) = twist^[3] (k * h)`. -/
@[to_additive /-- Additive interchange cancellation up to `twist^[3]` at arbitrary `i, j`. -/]
theorem twist_cube_mul_eq_of_interchange_at {g h k l : G} {i j : ℕ}
    (hi : twist^[i] (g⁻¹ * g) = 1) (hj : twist^[j] (l * l⁻¹) = 1)
    (heq : (twist^[i] g * h) * (k * twist^[j] l) = (twist^[i] g * k) * (h * twist^[j] l)) :
    twist^[3] (h * k) = twist^[3] (k * h) := by
  have step : ∀ a b : G, twist^[3] (a * b) =
      twist^[i + 3] g⁻¹ * (((twist^[i] g * a) * (b * twist^[j] l)) * twist^[j + 2] l⁻¹) := by
    intro a b
    have ha : twist^[2] a = twist^[i + 1] g⁻¹ * (twist^[i] g * a) := by
      calc
        twist^[2] a = 1 * twist a := by simp [Function.iterate_succ_apply']
        _ = (twist^[i] g⁻¹ * twist^[i] g) * twist a := by rw [← iterate_twist_mul, hi]
        _ = twist^[i + 1] g⁻¹ * (twist^[i] g * a) := by
            rw [← mul_hom_assoc_eq, Function.iterate_succ_apply']
    have ha3 : twist^[3] a = twist^[i + 2] g⁻¹ * (twist^[i + 1] g * twist a) := by
      rw [show (3 : ℕ) = 1 + 2 by rfl, Function.iterate_add_apply, ha]
      simp [Function.iterate_succ_apply']
    have hb3 : twist^[3] b = (twist b * twist^[j + 1] l) * twist^[j + 2] l⁻¹ := by
      have hb2 : twist^[2] b = (b * twist^[j] l) * twist^[j + 1] l⁻¹ := by
        calc
          twist^[2] b = twist b * 1 := by simp [Function.iterate_succ_apply']
          _ = twist b * (twist^[j] l * twist^[j] l⁻¹) := by rw [← iterate_twist_mul, hj]
          _ = (b * twist^[j] l) * twist^[j + 1] l⁻¹ := by
              rw [mul_hom_assoc_eq, Function.iterate_succ_apply']
      rw [show (3 : ℕ) = 1 + 2 by rfl, Function.iterate_add_apply, hb2]
      simp [Function.iterate_succ_apply']
    calc
      twist^[3] (a * b) = twist^[3] a * twist^[3] b := iterate_twist_mul 3 a b
      _ = (twist^[i + 2] g⁻¹ * (twist^[i + 1] g * twist a)) *
            ((twist b * twist^[j + 1] l) * twist^[j + 2] l⁻¹) := by rw [ha3, hb3]
      _ = (twist (twist^[i + 1] g⁻¹) * (twist^[i + 1] g * twist a)) *
            twist ((b * twist^[j] l) * twist^[j + 1] l⁻¹) := by
              rw [show twist (twist^[i + 1] g⁻¹) = twist^[i + 2] g⁻¹ from
                  (Function.iterate_succ_apply' _ _ _).symm,
                map_mul_twist, map_mul_twist,
                show twist (twist^[j] l) = twist^[j + 1] l from
                  (Function.iterate_succ_apply' _ _ _).symm,
                show twist (twist^[j + 1] l⁻¹) = twist^[j + 2] l⁻¹ from
                  (Function.iterate_succ_apply' _ _ _).symm]
      _ = twist^[i + 3] g⁻¹ *
            ((twist^[i + 1] g * twist a) * ((b * twist^[j] l) * twist^[j + 1] l⁻¹)) := by
              rw [← mul_hom_assoc_eq,
                show twist (twist (twist^[i + 1] g⁻¹)) = twist^[i + 3] g⁻¹ by
                  rw [← Function.iterate_succ_apply' twist (i + 1),
                    ← Function.iterate_succ_apply' twist (i + 2)]]
      _ = twist^[i + 3] g⁻¹ *
            (((twist^[i] g * a) * (b * twist^[j] l)) * twist^[j + 2] l⁻¹) := by
              congr 1
              have hh := mul_hom_assoc_eq (twist^[i] g * a) (b * twist^[j] l)
                (twist^[j + 1] l⁻¹)
              rw [map_mul_twist, show twist (twist^[i] g) = twist^[i + 1] g from
                (Function.iterate_succ_apply' _ _ _).symm,
                show twist (twist^[j + 1] l⁻¹) = twist^[j + 2] l⁻¹ from
                  (Function.iterate_succ_apply' _ _ _).symm] at hh
              exact hh
  rw [step h k, heq, ← step k h]

/-- If `(twist^[i] g * h) * (k * twist^[j] l) = (twist^[i] g * k) * (h * twist^[j] l)` for all
`i ≥ invIndex g` and `j ≥ invIndex l`, then `twist^[3] (h * k) = twist^[3] (k * h)`. -/
@[to_additive /-- Additive interchange cancellation up to `twist^[3]` for all
`i ≥ negIndex g`, `j ≥ negIndex l`. -/]
theorem twist_cube_mul_eq_of_forall_ge_invIndex (g h k l : G)
    (heq : ∀ i ≥ invIndex g, ∀ j ≥ invIndex l,
      (twist^[i] g * h) * (k * twist^[j] l) = (twist^[i] g * k) * (h * twist^[j] l)) :
    twist^[3] (h * k) = twist^[3] (k * h) :=
  twist_cube_mul_eq_of_interchange_at (twist_invIndex_inv_mul g) (twist_invIndex_mul_inv l)
    (heq _ le_rfl _ le_rfl)

/-- If `(g * h) * (k * l) = (g * k) * (h * l)` in a regular Hom-group, then `h * k = k * h`. -/
@[to_additive /-- If `(g + h) + (k + l) = (g + k) + (h + l)` in a regular additive Hom-group,
then `h + k = k + h`. -/]
theorem mul_comm_of_interchange [IsRegularHomGroup G] {g h k l : G}
    (heq : (g * h) * (k * l) = (g * k) * (h * l)) : h * k = k * h := by
  apply iterate_twist_injective 3
  exact twist_cube_mul_eq_of_interchange_at (i := 0) (j := 0) (inv_mul_self g) (mul_inv_self l)
    heq

/-- Sharper commutator-triviality commutation at twist offset `+3`. -/
@[to_additive /-- Sharper additive commutator-triviality commutation at twist offset `+3`. -/]
theorem twist_add_three_comm_of_commutator_eq_one {g h : G} {i j : ℕ}
    (hg : twist^[i] (g * g⁻¹) = 1) (hh : twist^[j] (h * h⁻¹) = 1)
    (hcomm : (twist^[i] g⁻¹ * twist^[j] h⁻¹) * (twist^[i] g * twist^[j] h) = 1) :
    twist^[i + 3] g * twist^[j + 3] h = twist^[j + 3] h * twist^[i + 3] g := by
  let a := twist^[i] g
  let a' := twist^[i] g⁻¹
  let b := twist^[j] h
  let b' := twist^[j] h⁻¹
  have ha : a * a' = 1 := by rw [← iterate_twist_mul, hg]
  have hb : b * b' = 1 := by rw [← iterate_twist_mul, hh]
  have h1 : twist^[3] a = twist^[2] b' * twist (a * b) := by
    calc
      twist^[3] a = twist^[2] a * 1 := by simp [Function.iterate_succ_apply']
      _ = twist (twist a) * ((a' * b') * (a * b)) := by
          rw [hcomm, Function.iterate_succ_apply', Function.iterate_one]
      _ = (twist a * (a' * b')) * twist (a * b) := mul_hom_assoc_eq (twist a) (a' * b') (a * b)
      _ = ((a * a') * twist b') * twist (a * b) := by rw [mul_hom_assoc_eq]
      _ = (1 * twist b') * twist (a * b) := by rw [ha]
      _ = twist^[2] b' * twist (a * b) := by simp [Function.iterate_succ_apply']
  calc
    twist^[i + 3] g * twist^[j + 3] h = twist^[3] (a * b) := by
      rw [iterate_twist_mul, ← Function.iterate_add_apply, ← Function.iterate_add_apply,
        show 3 + i = i + 3 by omega, show 3 + j = j + 3 by omega]
    _ = 1 * twist^[2] (a * b) := by simp [Function.iterate_succ_apply']
    _ = twist^[2] (b * b') * twist^[2] (a * b) := by rw [hb, iterate_twist_one]
    _ = (twist^[2] b * twist^[2] b') * twist (twist (a * b)) := by
        rw [iterate_twist_mul, Function.iterate_succ_apply' twist 1 (a * b), Function.iterate_one]
    _ = twist^[3] b * (twist^[2] b' * twist (a * b)) := by
        rw [← mul_hom_assoc_eq, ← Function.iterate_succ_apply' twist 2 b]
    _ = twist^[3] b * twist^[3] a := by rw [← h1]
    _ = twist^[j + 3] h * twist^[i + 3] g := by
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
          show 3 + j = j + 3 by omega, show 3 + i = i + 3 by omega]

/-- If `(twist^[i] g⁻¹ * twist^[j] h⁻¹) * (twist^[i] g * twist^[j] h) = 1` for all
`i ≥ invIndex g` and `j ≥ invIndex h`, then `twist^[i + 5] g` and `twist^[j + 5] h` commute. -/
@[to_additive /-- Additive commutator-triviality commutation at twist offset `+5`. -/]
theorem twist_add_five_comm_of_commutator_eq_one (g h : G)
    (hcomm : ∀ i ≥ invIndex g, ∀ j ≥ invIndex h,
      (twist^[i] g⁻¹ * twist^[j] h⁻¹) * (twist^[i] g * twist^[j] h) = 1) :
    ∀ i ≥ invIndex g, ∀ j ≥ invIndex h,
      twist^[i + 5] g * twist^[j + 5] h = twist^[j + 5] h * twist^[i + 5] g := by
  intro i hi j hj
  have h3 := twist_add_three_comm_of_commutator_eq_one
    (twist_mul_inv_eq_one_of_le hi) (twist_mul_inv_eq_one_of_le hj) (hcomm i hi j hj)
  have h5 := congrArg (twist^[2]) h3
  rw [iterate_twist_mul, iterate_twist_mul, ← Function.iterate_add_apply,
    ← Function.iterate_add_apply, show 2 + (i + 3) = i + 5 by omega,
    show 2 + (j + 3) = j + 5 by omega] at h5
  exact h5

/-- In a regular Hom-group, `(g⁻¹ * h⁻¹) * (g * h) = 1 → g * h = h * g`. -/
@[to_additive /-- In a regular additive Hom-group, `(-g + -h) + (g + h) = 0 → g + h = h + g`. -/]
theorem comm_of_inv_mul_mul_eq_one [IsRegularHomGroup G] {g h : G}
    (hcomm : (g⁻¹ * h⁻¹) * (g * h) = 1) : g * h = h * g := by
  apply iterate_twist_injective 3
  rw [iterate_twist_mul, iterate_twist_mul]
  exact twist_add_three_comm_of_commutator_eq_one (i := 0) (j := 0)
    (mul_inv_self g) (mul_inv_self h) hcomm

/-- In a regular abelian Hom-group, `(g * h) * (k * l) = (g * k) * (h * l)`. -/
@[to_additive /-- In a regular abelian additive Hom-group,
`(g + h) + (k + l) = (g + k) + (h + l)`. -/]
theorem mul_mul_mul_comm [IsRegularHomGroup G] [IsCommHomGroup G] (g h k l : G) :
    (g * h) * (k * l) = (g * k) * (h * l) := by
  have h_assoc_inv : ∀ a b c : G, (a * b) * c = twist a * (b * (twistEquiv G).symm c) :=
    fun a b c => by
      calc
        (a * b) * c = (a * b) * twist ((twistEquiv G).symm c) := by simp
        _ = twist a * (b * (twistEquiv G).symm c) := (mul_hom_assoc_eq _ _ _).symm
  have h_mid : ∀ x y z : G,
      x * (twistEquiv G).symm (y * z) = (twistEquiv G).symm (x * y) * z :=
    fun x y z => by
      calc
        x * (twistEquiv G).symm (y * z)
            = twist ((twistEquiv G).symm x) *
                ((twistEquiv G).symm y * (twistEquiv G).symm z) := by simp
        _ = ((twistEquiv G).symm x * (twistEquiv G).symm y) * twist ((twistEquiv G).symm z) :=
              mul_hom_assoc_eq _ _ _
        _ = (twistEquiv G).symm (x * y) * z := by simp
  calc
    (g * h) * (k * l) = twist g * (h * (twistEquiv G).symm (k * l)) := h_assoc_inv g h (k * l)
    _ = twist g * ((twistEquiv G).symm (h * k) * l) := by rw [h_mid h k l]
    _ = twist g * ((twistEquiv G).symm (k * h) * l) := by rw [mul_comm_eq h k]
    _ = twist g * (k * (twistEquiv G).symm (h * l)) := by rw [← h_mid k h l]
    _ = (g * k) * (h * l) := (h_assoc_inv g k (h * l)).symm

end Properties

end HomGroup

end Papers.arxiv_2101_03333

end
