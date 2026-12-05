module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Li, Ying Hou, Liangyun Chen, "Product
   and complex structures on 3-Bihom-Lie algebras", arXiv:2101.01113 (v1),
   https://arxiv.org/abs/2101.01113. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01113.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Projection

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Product and Strict Product Structures on $3$-Bihom-Lie Algebras

This module formalizes Definitions 3.1 and 3.5, Remark 3.2, Theorem 3.3, Proposition 3.4, and
Corollary 3.6 of Juan Li, Ying Hou, and Liangyun Chen, *Product and complex structures on
3-Bihom-Lie algebras* (`arXiv:2101.01113v1`), over a field `K` (with `NeZero (2 : K)` for the
eigenspace decomposition results):

1. **Almost product and product structures**: `Bihom3LieAlgebra.IsAlmostProductStructure`,
   `Bihom3LieAlgebra.IsProductStructure`, characterization via Nijenhuis operators
   `Bihom3LieAlgebra.isProductStructure_iff_isNijenhuisOp`, eigenspace decomposition
   `L = L₊ ⊕ L₋` on `Module.End.eigenspace`, and `Bihom3LieAlgebra.exists_productStructure_iff`.
2. **Strict product structures**: `Bihom3LieAlgebra.IsStrictProductStructure`, vanishing of mixed
   brackets `[L₊, L₊, L₋] = 0` and `[L₋, L₋, L₊] = 0` when `α, β` are surjective, and
   `Bihom3LieAlgebra.exists_strictProductStructure_iff`.

## Main declarations

- `Bihom3LieAlgebra.IsAlmostProductStructure`, `Bihom3LieAlgebra.IsProductStructure`: almost
  product and product structures on a $3$-Bihom-Lie algebra.
- `Bihom3LieAlgebra.plusSubmodule`, `Bihom3LieAlgebra.minusSubmodule`: `+1` and `-1` eigenspaces
  via `Module.End.eigenspace`.
- `Bihom3LieAlgebra.exists_productStructure_iff`: decomposition $L = L_+ \oplus L_-$ into
  non-trivial Bihom subalgebras.
- `Bihom3LieAlgebra.IsStrictProductStructure`, `Bihom3LieAlgebra.exists_strictProductStructure_iff`:
  strict product structures and direct-sum decompositions with vanishing mixed brackets.

## Source correspondence

From `main.tex` (Section 3, `arXiv:2101.01113v1`):
- Definition 3.1 (`defn` at line 127): `Bihom3LieAlgebra.IsAlmostProductStructure`,
  `Bihom3LieAlgebra.IsProductStructure`.
- Remark 3.2 (`re` at line 139): `Bihom3LieAlgebra.isProductStructure_iff_isNijenhuisOp`,
  `Bihom3LieAlgebra.IsNijenhuisOp.isProductStructure`.
- Theorem 3.3 (`thm1` at line 143): `Bihom3LieAlgebra.exists_productStructure_iff`.
- Proposition 3.4 (`prop1` at line 183):
  `Bihom3LieAlgebra.IsStrictProductStructure.isProductStructure`,
  `Bihom3LieAlgebra.IsStrictProductStructure.bracket_plus_plus_minus_eq_zero`,
  `Bihom3LieAlgebra.IsStrictProductStructure.bracket_minus_minus_plus_eq_zero`.
- Definition 3.5 (`defn` at line 213): `Bihom3LieAlgebra.IsStrictProductStructure`.
- Corollary 3.6 (`cor` at line 218): `Bihom3LieAlgebra.exists_strictProductStructure_iff`.

## Formalization notes

In Definition 3.1 (`main.tex`, line 135), the left-hand side of the
defining equation prints `E[x, y, x]` rather than `E[x, y, z]`; the paper's own subsequent proofs
use `E[x, y, z]`.
-/

@[expose] public section

namespace Papers.arxiv_2101_01113

universe u v

namespace Bihom3LieAlgebra

private theorem four_ne_zero_of_neZero_two {K : Type u} [Field K] [NeZero (2 : K)] :
    (4 : K) ≠ 0 := by
  have h4 : (4 : K) = (2 : K) * (2 : K) := by ring
  rw [h4]
  exact mul_ne_zero two_ne_zero two_ne_zero

/-- Cancel scalar multiplication by `2` over a field of characteristic `≠ 2`. -/
theorem cancel_two_smul {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    [NeZero (2 : K)] {x y : V} (h : (2 : K) • x = (2 : K) • y) : x = y := by
  calc
    x = (2 : K)⁻¹ • ((2 : K) • x) := (inv_smul_smul₀ two_ne_zero x).symm
    _ = (2 : K)⁻¹ • ((2 : K) • y) := by rw [h]
    _ = y := inv_smul_smul₀ two_ne_zero y

/-- Cancel scalar multiplication by `4` over a field of characteristic `≠ 2`. -/
theorem cancel_four_smul {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    [NeZero (2 : K)] {x y : V} (h : (4 : K) • x = (4 : K) • y) : x = y := by
  have h4 := four_ne_zero_of_neZero_two (K := K)
  calc
    x = (4 : K)⁻¹ • ((4 : K) • x) := (inv_smul_smul₀ h4 x).symm
    _ = (4 : K)⁻¹ • ((4 : K) • y) := by rw [h]
    _ = y := inv_smul_smul₀ h4 y

private theorem eq_of_add_three_eq {K : Type u} {V : Type v} [Field K] [AddCommGroup V]
    [Module K V] [NeZero (2 : K)] {a b : V} (h : a = b + b + b + b - a - a - a) :
    a = b := by
  apply cancel_four_smul (K := K)
  have heq : a + a + a + a = b + b + b + b := by
    nth_rw 1 [h]
    abel
  calc
    (4 : K) • a = a + a + a + a := by module
    _ = b + b + b + b := heq
    _ = (4 : K) • b := by module

private theorem eq_zero_of_eq_neg {K : Type u} {V : Type v} [Field K] [AddCommGroup V]
    [Module K V] [NeZero (2 : K)] {x : V} (h : x = -x) : x = 0 := by
  apply cancel_two_smul (K := K)
  have hsum : x + x = 0 := by
    calc
      x + x = x + -x := by conv_rhs => rhs; rw [← h]
      _ = 0 := add_neg_cancel x
  rw [two_smul, hsum, smul_zero]

private theorem eq_zero_of_invol_eq_both {K : Type u} {V : Type v} [Field K] [AddCommGroup V]
    [Module K V] [NeZero (2 : K)] {E : Module.End K V} {w : V}
    (h1 : E w = w) (h2 : E w = -w) : w = 0 :=
  eq_zero_of_eq_neg (K := K) (h1.symm.trans h2)

/-- Reduce a trilinear property `P u v w` on `V = L₁ ⊕ L₂` to decomposed elements
`x₁ + y₁`, `x₂ + y₂`, `x₃ + y₃`. -/
theorem trilinear_eq_of_isCompl {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {L₁ L₂ : Submodule K V} (hcompl : IsCompl L₁ L₂) (P : V → V → V → Prop)
    (hP : ∀ x₁ ∈ L₁, ∀ y₁ ∈ L₂, ∀ x₂ ∈ L₁, ∀ y₂ ∈ L₂, ∀ x₃ ∈ L₁, ∀ y₃ ∈ L₂,
      P (x₁ + y₁) (x₂ + y₂) (x₃ + y₃))
    (u v w : V) : P u v w := by
  obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ :=
    Submodule.mem_sup.mp (hcompl.codisjoint.eq_top ▸ Submodule.mem_top (x := u))
  obtain ⟨x₂, hx₂, y₂, hy₂, rfl⟩ :=
    Submodule.mem_sup.mp (hcompl.codisjoint.eq_top ▸ Submodule.mem_top (x := v))
  obtain ⟨x₃, hx₃, y₃, hy₃, rfl⟩ :=
    Submodule.mem_sup.mp (hcompl.codisjoint.eq_top ▸ Submodule.mem_top (x := w))
  exact hP x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ x₃ hx₃ y₃ hy₃

/-! ### 1. Almost Product and Product Structures (Definition 3.1, Remark 3.2) -/

section Definitions

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
  (L : Bihom3LieAlgebra K V)

/-- An *almost product structure* on a $3$-Bihom-Lie algebra `L` is a linear endomorphism
`E : Module.End K V` satisfying `E ^ 2 = 1`, `E ≠ 1`, `E ≠ -1`, `α ∘ E = E ∘ α`, and
`β ∘ E = E ∘ β`. -/
def IsAlmostProductStructure (E : Module.End K V) : Prop :=
  E ^ 2 = 1 ∧ E ≠ 1 ∧ E ≠ -1 ∧ L.alpha.comp E = E.comp L.alpha ∧ L.beta.comp E = E.comp L.beta

/-- Definitional unfolding of `Bihom3LieAlgebra.IsAlmostProductStructure`. -/
theorem isAlmostProductStructure_def (E : Module.End K V) :
    L.IsAlmostProductStructure E =
      (E ^ 2 = 1 ∧ E ≠ 1 ∧ E ≠ -1 ∧
        L.alpha.comp E = E.comp L.alpha ∧ L.beta.comp E = E.comp L.beta) := rfl

/-- Characterization of `Bihom3LieAlgebra.IsAlmostProductStructure`. -/
@[simp, grind =]
theorem isAlmostProductStructure_iff (E : Module.End K V) :
    L.IsAlmostProductStructure E ↔
      E ^ 2 = 1 ∧ E ≠ 1 ∧ E ≠ -1 ∧
        L.alpha.comp E = E.comp L.alpha ∧ L.beta.comp E = E.comp L.beta := Iff.rfl

/-- A *product structure* on a $3$-Bihom-Lie algebra `L` is an almost product structure `E`
satisfying the integrability equation
`E [x, y, z] = [Ex, Ey, Ez] + [Ex, y, z] + [x, Ey, z] + [x, y, Ez]
  - E [Ex, Ey, z] - E [x, Ey, Ez] - E [Ex, y, Ez]`. -/
def IsProductStructure (E : Module.End K V) : Prop :=
  L.IsAlmostProductStructure E ∧
  ∀ x y z : V,
    E (L.bracket x y z) =
      L.bracket (E x) (E y) (E z) + L.bracket (E x) y z + L.bracket x (E y) z +
      L.bracket x y (E z) - E (L.bracket (E x) (E y) z) - E (L.bracket x (E y) (E z)) -
      E (L.bracket (E x) y (E z))

/-- Definitional unfolding of `Bihom3LieAlgebra.IsProductStructure`. -/
theorem isProductStructure_def (E : Module.End K V) :
    L.IsProductStructure E =
      (L.IsAlmostProductStructure E ∧
        ∀ x y z : V,
          E (L.bracket x y z) =
            L.bracket (E x) (E y) (E z) + L.bracket (E x) y z + L.bracket x (E y) z +
            L.bracket x y (E z) - E (L.bracket (E x) (E y) z) - E (L.bracket x (E y) (E z)) -
            E (L.bracket (E x) y (E z))) := rfl

/-- Characterization of `Bihom3LieAlgebra.IsProductStructure`. -/
@[simp, grind =]
theorem isProductStructure_iff (E : Module.End K V) :
    L.IsProductStructure E ↔
      L.IsAlmostProductStructure E ∧
      ∀ x y z : V,
        E (L.bracket x y z) =
          L.bracket (E x) (E y) (E z) + L.bracket (E x) y z + L.bracket x (E y) z +
          L.bracket x y (E z) - E (L.bracket (E x) (E y) z) - E (L.bracket x (E y) (E z)) -
          E (L.bracket (E x) y (E z)) := Iff.rfl

/-- An almost product structure `E` is a product structure if and only if `E` is a Nijenhuis
operator on `L`. -/
theorem isProductStructure_iff_isNijenhuisOp {E : Module.End K V}
    (hE : L.IsAlmostProductStructure E) :
    L.IsProductStructure E ↔ L.IsNijenhuisOp E := by
  have hsq : ∀ w : V, E (E w) = w := fun w ↦ by
    have := LinearMap.congr_fun hE.1 w
    simpa [pow_two, mul_apply_eq_comp] using this
  have hcube : ∀ w : V, E (E (E w)) = E w := fun w ↦ by rw [hsq]
  rw [isProductStructure_iff, isNijenhuisOp_def]
  refine ⟨fun ⟨_, hbr⟩ ↦ ⟨hE.2.2.2.1, hE.2.2.2.2, fun x y z ↦ ?_⟩,
    fun ⟨_, _, hnij⟩ ↦ ⟨hE, fun x y z ↦ ?_⟩⟩
  · have h := hbr x y z
    rw [hcube, hsq, hsq, hsq]
    calc
      L.bracket (E x) (E y) (E z)
          = (L.bracket (E x) (E y) (E z) + L.bracket (E x) y z + L.bracket x (E y) z +
              L.bracket x y (E z) - E (L.bracket (E x) (E y) z) - E (L.bracket x (E y) (E z)) -
              E (L.bracket (E x) y (E z))) +
            E (L.bracket (E x) (E y) z) + E (L.bracket (E x) y (E z)) +
            E (L.bracket x (E y) (E z)) - L.bracket (E x) y z - L.bracket x (E y) z -
            L.bracket x y (E z) := by abel
      _ = E (L.bracket x y z) + E (L.bracket (E x) (E y) z) + E (L.bracket (E x) y (E z)) +
          E (L.bracket x (E y) (E z)) - L.bracket (E x) y z - L.bracket x (E y) z -
          L.bracket x y (E z) := by rw [← h]
      _ = E (L.bracket (E x) (E y) z) + E (L.bracket (E x) y (E z)) +
          E (L.bracket x (E y) (E z)) - L.bracket (E x) y z - L.bracket x (E y) z -
          L.bracket x y (E z) + E (L.bracket x y z) := by abel
  · have h := hnij x y z
    rw [hsq, hsq, hsq, hcube] at h
    calc
      E (L.bracket x y z)
          = (E (L.bracket (E x) (E y) z) + E (L.bracket (E x) y (E z)) +
              E (L.bracket x (E y) (E z)) - L.bracket (E x) y z - L.bracket x (E y) z -
              L.bracket x y (E z) + E (L.bracket x y z)) +
            L.bracket (E x) y z + L.bracket x (E y) z + L.bracket x y (E z) -
            E (L.bracket (E x) (E y) z) - E (L.bracket x (E y) (E z)) -
            E (L.bracket (E x) y (E z)) := by abel
      _ = L.bracket (E x) (E y) (E z) + L.bracket (E x) y z + L.bracket x (E y) z +
          L.bracket x y (E z) - E (L.bracket (E x) (E y) z) - E (L.bracket x (E y) (E z)) -
          E (L.bracket (E x) y (E z)) := by rw [← h]

/-- A Nijenhuis operator `E` satisfying `E ^ 2 = 1` and `E ≠ ±1` is a product structure. -/
theorem IsNijenhuisOp.isProductStructure {E : Module.End K V} (hN : L.IsNijenhuisOp E)
    (hsq : E ^ 2 = 1) (hne1 : E ≠ 1) (hneneg1 : E ≠ -1) :
    L.IsProductStructure E :=
  (L.isProductStructure_iff_isNijenhuisOp ⟨hsq, hne1, hneneg1, hN.1, hN.2.1⟩).mpr hN

end Definitions

/-! ### 2. Eigenspace Decomposition and Theorem 3.3 -/

section Eigenspaces

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- The `+1` eigenspace `L₊ = {x ∈ L | E x = x}` of an endomorphism `E`, defined using Mathlib's
`Module.End.eigenspace`. -/
def plusSubmodule (E : Module.End K V) : Submodule K V :=
  E.eigenspace (1 : K)

/-- The `-1` eigenspace `L₋ = {x ∈ L | E x = -x}` of an endomorphism `E`, defined using Mathlib's
`Module.End.eigenspace`. -/
def minusSubmodule (E : Module.End K V) : Submodule K V :=
  E.eigenspace (-1 : K)

@[simp, grind =]
theorem mem_plusSubmodule {E : Module.End K V} {x : V} :
    x ∈ plusSubmodule E ↔ E x = x := by
  simp [plusSubmodule]

@[simp, grind =]
theorem mem_minusSubmodule {E : Module.End K V} {x : V} :
    x ∈ minusSubmodule E ↔ E x = -x := by
  simp [minusSubmodule]

/-- Applying `E ^ 2 = 1` twice yields the identity pointwise. -/
theorem apply_sq_eq_self_of_sq_eq_one {E : Module.End K V} (hsq : E ^ 2 = 1) (x : V) :
    E (E x) = x := by
  have := LinearMap.congr_fun hsq x
  simpa [pow_two, mul_apply_eq_comp] using this

theorem alpha_mem_plusSubmodule {L : Bihom3LieAlgebra K V} {E : Module.End K V}
    (hα : L.alpha.comp E = E.comp L.alpha) {x : V} (hx : x ∈ plusSubmodule E) :
    L.alpha x ∈ plusSubmodule E :=
  Module.End.mapsTo_genEigenspace_of_comm (hα.symm : Commute E L.alpha) 1 1 hx

theorem beta_mem_plusSubmodule {L : Bihom3LieAlgebra K V} {E : Module.End K V}
    (hβ : L.beta.comp E = E.comp L.beta) {x : V} (hx : x ∈ plusSubmodule E) :
    L.beta x ∈ plusSubmodule E :=
  Module.End.mapsTo_genEigenspace_of_comm (hβ.symm : Commute E L.beta) 1 1 hx

theorem alpha_mem_minusSubmodule {L : Bihom3LieAlgebra K V} {E : Module.End K V}
    (hα : L.alpha.comp E = E.comp L.alpha) {x : V} (hx : x ∈ minusSubmodule E) :
    L.alpha x ∈ minusSubmodule E :=
  Module.End.mapsTo_genEigenspace_of_comm (hα.symm : Commute E L.alpha) (-1) 1 hx

theorem beta_mem_minusSubmodule {L : Bihom3LieAlgebra K V} {E : Module.End K V}
    (hβ : L.beta.comp E = E.comp L.beta) {x : V} (hx : x ∈ minusSubmodule E) :
    L.beta x ∈ minusSubmodule E :=
  Module.End.mapsTo_genEigenspace_of_comm (hβ.symm : Commute E L.beta) (-1) 1 hx

/-- Given complementary submodules `V = L₁ ⊕ L₂`, construct the linear involution
`E(x + y) = x - y` for `x ∈ L₁`, `y ∈ L₂`. -/
noncomputable def productMapOfIsCompl {L₁ L₂ : Submodule K V} (h : IsCompl L₁ L₂) :
    Module.End K V :=
  LinearMap.ofIsCompl h L₁.subtype (-L₂.subtype)

@[simp]
theorem productMapOfIsCompl_apply_left {L₁ L₂ : Submodule K V} (h : IsCompl L₁ L₂)
    {x : V} (hx : x ∈ L₁) : productMapOfIsCompl h x = x :=
  LinearMap.ofIsCompl_apply_left h ⟨x, hx⟩

@[simp]
theorem productMapOfIsCompl_apply_right {L₁ L₂ : Submodule K V} (h : IsCompl L₁ L₂)
    {y : V} (hy : y ∈ L₂) : productMapOfIsCompl h y = -y :=
  LinearMap.ofIsCompl_apply_right h ⟨y, hy⟩

theorem productMapOfIsCompl_sq {L₁ L₂ : Submodule K V} (h : IsCompl L₁ L₂) :
    productMapOfIsCompl h ^ 2 = 1 := by
  ext z
  obtain ⟨x, hx, y, hy, rfl⟩ :=
    Submodule.mem_sup.mp (h.codisjoint.eq_top ▸ Submodule.mem_top (x := z))
  simp [pow_two, mul_apply_eq_comp, hx, hy]

section CharNeTwo

variable [NeZero (2 : K)]

/-- When `E ^ 2 = 1` over a field of characteristic `≠ 2`, the `+1` and `-1` eigenspaces are
complementary: `V = L₊ ⊕ L₋`. -/
theorem isCompl_plus_minus {E : Module.End K V} (hsq : E ^ 2 = 1) :
    IsCompl (plusSubmodule E) (minusSubmodule E) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  rw [isCompl_iff]
  refine ⟨?_, ?_⟩
  · have hne : (1 : K) ≠ -1 := by
      intro heq
      apply h2
      calc
        (2 : K) = 1 + 1 := one_add_one_eq_two.symm
        _ = 1 + (-1) := by conv_rhs => rw [← heq]
        _ = 0 := add_neg_cancel 1
    exact E.disjoint_genEigenspace hne 1 1
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    let xp : V := (2 : K)⁻¹ • (x + E x)
    let xm : V := (2 : K)⁻¹ • (x - E x)
    have hxp : xp ∈ plusSubmodule E := by
      rw [mem_plusSubmodule]
      dsimp [xp]
      rw [map_smul, map_add, apply_sq_eq_self_of_sq_eq_one hsq, add_comm]
    have hxm : xm ∈ minusSubmodule E := by
      rw [mem_minusSubmodule]
      dsimp [xm]
      rw [map_smul, map_sub, apply_sq_eq_self_of_sq_eq_one hsq, ← smul_neg, neg_sub]
    have hdecomp : xp + xm = x := by
      dsimp [xp, xm]
      rw [← smul_add, add_add_sub_cancel, ← two_smul K x, inv_smul_smul₀ h2]
    rw [← hdecomp]
    exact Submodule.add_mem_sup hxp hxm

theorem plusSubmodule_ne_bot {E : Module.End K V} (hsq : E ^ 2 = 1) (hneneg1 : E ≠ -1) :
    plusSubmodule E ≠ ⊥ := by
  intro hbot
  apply hneneg1
  ext x
  obtain ⟨xp, hxp, xm, hxm, rfl⟩ :=
    Submodule.mem_sup.mp ((isCompl_plus_minus hsq).codisjoint.eq_top ▸ Submodule.mem_top (x := x))
  rw [hbot, Submodule.mem_bot] at hxp
  subst hxp
  rw [mem_minusSubmodule] at hxm
  simpa using hxm

theorem minusSubmodule_ne_bot {E : Module.End K V} (hsq : E ^ 2 = 1) (hne1 : E ≠ 1) :
    minusSubmodule E ≠ ⊥ := by
  intro hbot
  apply hne1
  ext x
  obtain ⟨xp, hxp, xm, hxm, rfl⟩ :=
    Submodule.mem_sup.mp ((isCompl_plus_minus hsq).codisjoint.eq_top ▸ Submodule.mem_top (x := x))
  rw [hbot, Submodule.mem_bot] at hxm
  subst hxm
  rw [mem_plusSubmodule] at hxp
  simpa using hxp

/-- When `E ^ 2 = 1`, `μ ^ 2 = 1`, and a surjective endomorphism `f` commutes with `E`, `f` maps
`E.eigenspace μ` onto `E.eigenspace μ`. -/
theorem surj_eigenspace_of_sq_eq_one {E f : Module.End K V} (hsq : E ^ 2 = 1)
    (hf : f.comp E = E.comp f) (hsurj : Function.Surjective f) {μ : K} (hμ : μ ^ 2 = 1)
    {x : V} (hx : x ∈ E.eigenspace μ) :
    ∃ x' ∈ E.eigenspace μ, f x' = x := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  obtain ⟨y, rfl⟩ := hsurj x
  rw [Module.End.mem_eigenspace_iff] at hx
  have hμsq : μ * μ = 1 := by simpa [sq] using hμ
  refine ⟨(2 : K)⁻¹ • (y + μ • E y), ?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    calc
      E ((2 : K)⁻¹ • (y + μ • E y))
          = (2 : K)⁻¹ • (E y + μ • E (E y)) := by rw [map_smul, map_add, map_smul]
      _ = (2 : K)⁻¹ • (E y + μ • y) := by rw [apply_sq_eq_self_of_sq_eq_one hsq]
      _ = (2 : K)⁻¹ • ((μ * μ) • E y + μ • y) := by rw [hμsq, one_smul]
      _ = (2 : K)⁻¹ • (μ • (μ • E y) + μ • y) := by rw [smul_smul]
      _ = (2 : K)⁻¹ • (μ • (y + μ • E y)) := by rw [← smul_add, add_comm y _]
      _ = μ • ((2 : K)⁻¹ • (y + μ • E y)) := smul_comm (2 : K)⁻¹ μ _
  · calc
      f ((2 : K)⁻¹ • (y + μ • E y))
          = (2 : K)⁻¹ • (f y + μ • f (E y)) := by rw [map_smul, map_add, map_smul]
      _ = (2 : K)⁻¹ • (f y + μ • (f.comp E) y) := rfl
      _ = (2 : K)⁻¹ • (f y + μ • (E.comp f) y) := by rw [hf]
      _ = (2 : K)⁻¹ • (f y + μ • (μ • f y)) := by rw [LinearMap.comp_apply, hx]
      _ = (2 : K)⁻¹ • (f y + f y) := by rw [smul_smul, hμsq, one_smul]
      _ = (2 : K)⁻¹ • ((2 : K) • f y) := by rw [two_smul]
      _ = f y := inv_smul_smul₀ h2 _

/-- When `α` is surjective and commutes with `E` (`E ^ 2 = 1`), `α` maps `L₊` onto `L₊`. -/
theorem surj_alpha_plusSubmodule {L : Bihom3LieAlgebra K V} {E : Module.End K V}
    (hsq : E ^ 2 = 1) (hα : L.alpha.comp E = E.comp L.alpha)
    (hsurj : Function.Surjective L.alpha) {x : V} (hx : x ∈ plusSubmodule E) :
    ∃ x' ∈ plusSubmodule E, L.alpha x' = x :=
  surj_eigenspace_of_sq_eq_one hsq hα hsurj (one_pow 2) hx

/-- When `β` is surjective and commutes with `E` (`E ^ 2 = 1`), `β` maps `L₊` onto `L₊`. -/
theorem surj_beta_plusSubmodule {L : Bihom3LieAlgebra K V} {E : Module.End K V}
    (hsq : E ^ 2 = 1) (hβ : L.beta.comp E = E.comp L.beta)
    (hsurj : Function.Surjective L.beta) {x : V} (hx : x ∈ plusSubmodule E) :
    ∃ x' ∈ plusSubmodule E, L.beta x' = x :=
  surj_eigenspace_of_sq_eq_one hsq hβ hsurj (one_pow 2) hx

/-- When `α` is surjective and commutes with `E` (`E ^ 2 = 1`), `α` maps `L₋` onto `L₋`. -/
theorem surj_alpha_minusSubmodule {L : Bihom3LieAlgebra K V} {E : Module.End K V}
    (hsq : E ^ 2 = 1) (hα : L.alpha.comp E = E.comp L.alpha)
    (hsurj : Function.Surjective L.alpha) {x : V} (hx : x ∈ minusSubmodule E) :
    ∃ x' ∈ minusSubmodule E, L.alpha x' = x :=
  surj_eigenspace_of_sq_eq_one hsq hα hsurj (neg_one_sq) hx

/-- When `β` is surjective and commutes with `E` (`E ^ 2 = 1`), `β` maps `L₋` onto `L₋`. -/
theorem surj_beta_minusSubmodule {L : Bihom3LieAlgebra K V} {E : Module.End K V}
    (hsq : E ^ 2 = 1) (hβ : L.beta.comp E = E.comp L.beta)
    (hsurj : Function.Surjective L.beta) {x : V} (hx : x ∈ minusSubmodule E) :
    ∃ x' ∈ minusSubmodule E, L.beta x' = x :=
  surj_eigenspace_of_sq_eq_one hsq hβ hsurj (neg_one_sq) hx

theorem productMapOfIsCompl_ne_one {L₁ L₂ : Submodule K V} (h : IsCompl L₁ L₂)
    (hL₂ : L₂ ≠ ⊥) : productMapOfIsCompl h ≠ 1 := by
  intro heq
  apply hL₂
  rw [eq_bot_iff]
  intro y hy
  have h1 := LinearMap.congr_fun heq y
  rw [productMapOfIsCompl_apply_right h hy, one_apply_eq_self] at h1
  rw [Submodule.mem_bot]
  exact eq_zero_of_eq_neg (K := K) h1.symm

theorem productMapOfIsCompl_ne_neg_one {L₁ L₂ : Submodule K V} (h : IsCompl L₁ L₂)
    (hL₁ : L₁ ≠ ⊥) : productMapOfIsCompl h ≠ -1 := by
  intro heq
  apply hL₁
  rw [eq_bot_iff]
  intro x hx
  have h1 := LinearMap.congr_fun heq x
  rw [productMapOfIsCompl_apply_left h hx, LinearMap.neg_apply, one_apply_eq_self] at h1
  rw [Submodule.mem_bot]
  exact eq_zero_of_eq_neg (K := K) h1

theorem plusSubmodule_productMapOfIsCompl {L₁ L₂ : Submodule K V} (h : IsCompl L₁ L₂) :
    plusSubmodule (productMapOfIsCompl h) = L₁ := by
  apply le_antisymm
  · intro z hz
    rw [mem_plusSubmodule] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ :=
      Submodule.mem_sup.mp (h.codisjoint.eq_top ▸ Submodule.mem_top (x := z))
    simp only [map_add, productMapOfIsCompl_apply_left h hx,
      productMapOfIsCompl_apply_right h hy] at hz
    have hy' : y = 0 := eq_zero_of_eq_neg (K := K) (add_left_cancel hz).symm
    simpa [hy'] using hx
  · intro x hx
    rw [mem_plusSubmodule]
    exact productMapOfIsCompl_apply_left h hx

theorem minusSubmodule_productMapOfIsCompl {L₁ L₂ : Submodule K V} (h : IsCompl L₁ L₂) :
    minusSubmodule (productMapOfIsCompl h) = L₂ := by
  apply le_antisymm
  · intro z hz
    rw [mem_minusSubmodule] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ :=
      Submodule.mem_sup.mp (h.codisjoint.eq_top ▸ Submodule.mem_top (x := z))
    simp only [map_add, productMapOfIsCompl_apply_left h hx,
      productMapOfIsCompl_apply_right h hy, neg_add_rev, add_comm (-y) (-x)] at hz
    have hx' : x = 0 := eq_zero_of_eq_neg (K := K) (add_right_cancel hz)
    simpa [hx'] using hy
  · intro y hy
    rw [mem_minusSubmodule]
    exact productMapOfIsCompl_apply_right h hy

theorem isAlmostProductStructure_productMapOfIsCompl {L : Bihom3LieAlgebra K V}
    {L₁ L₂ : BihomSubalgebra L} (hL₁ : L₁.toSubmodule ≠ ⊥) (hL₂ : L₂.toSubmodule ≠ ⊥)
    (hcompl : IsCompl L₁.toSubmodule L₂.toSubmodule) :
    L.IsAlmostProductStructure (productMapOfIsCompl hcompl) := by
  refine ⟨productMapOfIsCompl_sq hcompl, productMapOfIsCompl_ne_one hcompl hL₂,
    productMapOfIsCompl_ne_neg_one hcompl hL₁, ?_, ?_⟩
  · ext z
    obtain ⟨x, hx, y, hy, rfl⟩ :=
      Submodule.mem_sup.mp (hcompl.codisjoint.eq_top ▸ Submodule.mem_top (x := z))
    simp only [LinearMap.comp_apply, map_add,
      productMapOfIsCompl_apply_left hcompl hx,
      productMapOfIsCompl_apply_right hcompl hy,
      productMapOfIsCompl_apply_left hcompl (L₁.alpha_mem hx),
      productMapOfIsCompl_apply_right hcompl (L₂.alpha_mem hy), map_neg]
  · ext z
    obtain ⟨x, hx, y, hy, rfl⟩ :=
      Submodule.mem_sup.mp (hcompl.codisjoint.eq_top ▸ Submodule.mem_top (x := z))
    simp only [LinearMap.comp_apply, map_add,
      productMapOfIsCompl_apply_left hcompl hx,
      productMapOfIsCompl_apply_right hcompl hy,
      productMapOfIsCompl_apply_left hcompl (L₁.beta_mem hx),
      productMapOfIsCompl_apply_right hcompl (L₂.beta_mem hy), map_neg]

/-- The `+1` eigenspace of a product structure `E` is a Bihom subalgebra of `L`. -/
def IsProductStructure.plusSubalgebra {L : Bihom3LieAlgebra K V} {E : Module.End K V}
    (hE : L.IsProductStructure E) : BihomSubalgebra L :=
  ⟨plusSubmodule E,
    ⟨fun _ hx ↦ alpha_mem_plusSubmodule hE.1.2.2.2.1 hx,
     fun _ hx ↦ beta_mem_plusSubmodule hE.1.2.2.2.2 hx,
     fun x₁ hx₁ x₂ hx₂ x₃ hx₃ ↦ by
       rw [mem_plusSubmodule] at hx₁ hx₂ hx₃ ⊢
       have hbr := hE.2 x₁ x₂ x₃
       rw [hx₁, hx₂, hx₃] at hbr
       exact eq_of_add_three_eq (K := K) hbr⟩⟩

@[simp]
theorem IsProductStructure.plusSubalgebra_toSubmodule {L : Bihom3LieAlgebra K V}
    {E : Module.End K V} (hE : L.IsProductStructure E) :
    (IsProductStructure.plusSubalgebra hE).toSubmodule = plusSubmodule E := rfl

/-- The `-1` eigenspace of a product structure `E` is a Bihom subalgebra of `L`. -/
def IsProductStructure.minusSubalgebra {L : Bihom3LieAlgebra K V} {E : Module.End K V}
    (hE : L.IsProductStructure E) : BihomSubalgebra L :=
  ⟨minusSubmodule E,
    ⟨fun _ hx ↦ alpha_mem_minusSubmodule hE.1.2.2.2.1 hx,
     fun _ hx ↦ beta_mem_minusSubmodule hE.1.2.2.2.2 hx,
     fun y₁ hy₁ y₂ hy₂ y₃ hy₃ ↦ by
       rw [mem_minusSubmodule] at hy₁ hy₂ hy₃ ⊢
       have hbr := hE.2 y₁ y₂ y₃
       rw [hy₁, hy₂, hy₃] at hbr
       simp only [map_neg, LinearMap.neg_apply, neg_neg] at hbr
       exact eq_of_add_three_eq (K := K) hbr⟩⟩

@[simp]
theorem IsProductStructure.minusSubalgebra_toSubmodule {L : Bihom3LieAlgebra K V}
    {E : Module.End K V} (hE : L.IsProductStructure E) :
    (IsProductStructure.minusSubalgebra hE).toSubmodule = minusSubmodule E := rfl

/-- Given a direct sum decomposition `L = L₁ ⊕ L₂` into two non-trivial Bihom subalgebras,
`E(x + y) = x - y` defines a product structure on `L`. -/
theorem isProductStructure_productMapOfIsCompl {L : Bihom3LieAlgebra K V}
    {L₁ L₂ : BihomSubalgebra L} (hL₁ : L₁.toSubmodule ≠ ⊥) (hL₂ : L₂.toSubmodule ≠ ⊥)
    (hcompl : IsCompl L₁.toSubmodule L₂.toSubmodule) :
    L.IsProductStructure (productMapOfIsCompl hcompl) := by
  refine ⟨isAlmostProductStructure_productMapOfIsCompl hL₁ hL₂ hcompl,
    trilinear_eq_of_isCompl hcompl _ fun x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ x₃ hx₃ y₃ hy₃ ↦ ?_⟩
  have hx123 : L.bracket x₁ x₂ x₃ ∈ L₁ := L₁.bracket_mem hx₁ hx₂ hx₃
  have hy123 : L.bracket y₁ y₂ y₃ ∈ L₂ := L₂.bracket_mem hy₁ hy₂ hy₃
  simp only [productMapOfIsCompl_apply_left hcompl hx₁,
    productMapOfIsCompl_apply_left hcompl hx₂,
    productMapOfIsCompl_apply_left hcompl hx₃,
    productMapOfIsCompl_apply_right hcompl hy₁,
    productMapOfIsCompl_apply_right hcompl hy₂,
    productMapOfIsCompl_apply_right hcompl hy₃,
    map_add, map_neg,
    LinearMap.add_apply, LinearMap.neg_apply,
    productMapOfIsCompl_apply_left hcompl hx123,
    productMapOfIsCompl_apply_right hcompl hy123]
  abel

/-- A $3$-Bihom-Lie algebra `L` admits a product structure if and only if
`L = L₊ ⊕ L₋` for two non-trivial Bihom subalgebras `L₊` and `L₋`. -/
theorem exists_productStructure_iff (L : Bihom3LieAlgebra K V) :
    Nonempty { E : Module.End K V // L.IsProductStructure E } ↔
      ∃ (L₁ L₂ : BihomSubalgebra L),
        L₁.toSubmodule ≠ ⊥ ∧ L₂.toSubmodule ≠ ⊥ ∧ IsCompl L₁.toSubmodule L₂.toSubmodule := by
  constructor
  · rintro ⟨⟨E, hE⟩⟩
    exact ⟨IsProductStructure.plusSubalgebra hE, IsProductStructure.minusSubalgebra hE,
      plusSubmodule_ne_bot hE.1.1 hE.1.2.2.1,
      minusSubmodule_ne_bot hE.1.1 hE.1.2.1,
      isCompl_plus_minus hE.1.1⟩
  · rintro ⟨L₁, L₂, hL₁, hL₂, hcompl⟩
    exact ⟨⟨productMapOfIsCompl hcompl,
      isProductStructure_productMapOfIsCompl hL₁ hL₂ hcompl⟩⟩

end CharNeTwo

end Eigenspaces

/-! ### 3. Strict Product Structures (Proposition 3.4, Definition 3.5, Corollary 3.6) -/

section Strict

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- A *strict product structure* on a $3$-Bihom-Lie algebra `L` is an almost product structure `E`
satisfying `E [x, y, z] = [E x, y, z]` for all `x, y, z ∈ L`. -/
def IsStrictProductStructure (L : Bihom3LieAlgebra K V) (E : Module.End K V) : Prop :=
  L.IsAlmostProductStructure E ∧
  ∀ x y z : V, E (L.bracket x y z) = L.bracket (E x) y z

/-- Definitional unfolding of `Bihom3LieAlgebra.IsStrictProductStructure`. -/
theorem isStrictProductStructure_def (L : Bihom3LieAlgebra K V) (E : Module.End K V) :
    L.IsStrictProductStructure E =
      (L.IsAlmostProductStructure E ∧ ∀ x y z : V, E (L.bracket x y z) = L.bracket (E x) y z) :=
  rfl

/-- Characterization of `Bihom3LieAlgebra.IsStrictProductStructure`. -/
@[simp, grind =]
theorem isStrictProductStructure_iff (L : Bihom3LieAlgebra K V) (E : Module.End K V) :
    L.IsStrictProductStructure E ↔
      L.IsAlmostProductStructure E ∧ ∀ x y z : V, E (L.bracket x y z) = L.bracket (E x) y z :=
  Iff.rfl

/-- Every strict product structure is a product structure. -/
theorem IsStrictProductStructure.isProductStructure {L : Bihom3LieAlgebra K V}
    {E : Module.End K V} (hE : L.IsStrictProductStructure E) :
    L.IsProductStructure E := by
  refine ⟨hE.1, fun x y z ↦ ?_⟩
  have hsq : ∀ w : V, E (E w) = w := apply_sq_eq_self_of_sq_eq_one hE.1.1
  calc
    E (L.bracket x y z)
        = L.bracket (E x) (E y) (E z) + E (L.bracket x y z) + L.bracket x (E y) z +
          L.bracket x y (E z) - L.bracket (E (E x)) (E y) z - L.bracket (E x) (E y) (E z) -
          L.bracket (E (E x)) y (E z) := by
          rw [hsq]
          abel
    _ = L.bracket (E x) (E y) (E z) + L.bracket (E x) y z + L.bracket x (E y) z +
        L.bracket x y (E z) - E (L.bracket (E x) (E y) z) - E (L.bracket x (E y) (E z)) -
        E (L.bracket (E x) y (E z)) := by
        rw [← hE.2 x y z, ← hE.2 (E x) (E y) z, ← hE.2 x (E y) (E z), ← hE.2 (E x) y (E z)]

variable [NeZero (2 : K)]

/-- When `α, β` are surjective and `E` is a strict product structure, `[L₊, L₊, L₋] = 0`. -/
theorem IsStrictProductStructure.bracket_plus_plus_minus_eq_zero {L : Bihom3LieAlgebra K V}
    {E : Module.End K V} (hE : L.IsStrictProductStructure E)
    (hα : Function.Surjective L.alpha) (hβ : Function.Surjective L.beta)
    {x₁ x₂ y₃ : V} (hx₁ : x₁ ∈ plusSubmodule E) (hx₂ : x₂ ∈ plusSubmodule E)
    (hy₃ : y₃ ∈ minusSubmodule E) :
    L.bracket x₁ x₂ y₃ = 0 := by
  obtain ⟨tx₁, _, rfl⟩ := surj_beta_plusSubmodule hE.1.1 hE.1.2.2.2.2 hβ hx₁
  obtain ⟨tx₂, _, rfl⟩ := surj_beta_plusSubmodule hE.1.1 hE.1.2.2.2.2 hβ hx₂
  obtain ⟨ty₃, hty₃, rfl⟩ := surj_alpha_minusSubmodule hE.1.1 hE.1.2.2.2.1 hα hy₃
  have hx₁' : E (L.beta tx₁) = L.beta tx₁ := mem_plusSubmodule.mp hx₁
  have hEβ : E (L.beta ty₃) = -L.beta ty₃ :=
    mem_minusSubmodule.mp (beta_mem_minusSubmodule hE.1.2.2.2.2 hty₃)
  have h1 : E (L.bracket (L.beta tx₁) (L.beta tx₂) (L.alpha ty₃)) =
      L.bracket (L.beta tx₁) (L.beta tx₂) (L.alpha ty₃) := by
    rw [hE.2, hx₁']
  have h2 : E (L.bracket (L.beta tx₁) (L.beta tx₂) (L.alpha ty₃)) =
      -L.bracket (L.beta tx₁) (L.beta tx₂) (L.alpha ty₃) := by
    rw [L.bihom_skew_cyclic tx₁ tx₂ ty₃, hE.2, hEβ,
      map_neg, LinearMap.neg_apply, LinearMap.neg_apply]
  exact eq_zero_of_invol_eq_both (K := K) h1 h2

/-- When `α, β` are surjective and `E` is a strict product structure, `[L₋, L₋, L₊] = 0`. -/
theorem IsStrictProductStructure.bracket_minus_minus_plus_eq_zero {L : Bihom3LieAlgebra K V}
    {E : Module.End K V} (hE : L.IsStrictProductStructure E)
    (hα : Function.Surjective L.alpha) (hβ : Function.Surjective L.beta)
    {y₁ y₂ x₃ : V} (hy₁ : y₁ ∈ minusSubmodule E) (hy₂ : y₂ ∈ minusSubmodule E)
    (hx₃ : x₃ ∈ plusSubmodule E) :
    L.bracket y₁ y₂ x₃ = 0 := by
  obtain ⟨ty₁, _, rfl⟩ := surj_beta_minusSubmodule hE.1.1 hE.1.2.2.2.2 hβ hy₁
  obtain ⟨ty₂, _, rfl⟩ := surj_beta_minusSubmodule hE.1.1 hE.1.2.2.2.2 hβ hy₂
  obtain ⟨tx₃, htx₃, rfl⟩ := surj_alpha_plusSubmodule hE.1.1 hE.1.2.2.2.1 hα hx₃
  have hy₁' : E (L.beta ty₁) = -L.beta ty₁ := mem_minusSubmodule.mp hy₁
  have hEβ : E (L.beta tx₃) = L.beta tx₃ :=
    mem_plusSubmodule.mp (beta_mem_plusSubmodule hE.1.2.2.2.2 htx₃)
  have h1 : E (L.bracket (L.beta ty₁) (L.beta ty₂) (L.alpha tx₃)) =
      -L.bracket (L.beta ty₁) (L.beta ty₂) (L.alpha tx₃) := by
    rw [hE.2, hy₁', map_neg, LinearMap.neg_apply, LinearMap.neg_apply]
  have h2 : E (L.bracket (L.beta ty₁) (L.beta ty₂) (L.alpha tx₃)) =
      L.bracket (L.beta ty₁) (L.beta ty₂) (L.alpha tx₃) := by
    rw [L.bihom_skew_cyclic ty₁ ty₂ tx₃, hE.2, hEβ, ← L.bihom_skew_cyclic ty₁ ty₂ tx₃]
  exact eq_zero_of_invol_eq_both (K := K) h2 h1

/-- Given two Bihom subalgebras `L₁, L₂` complementing each other with `[L₁, L₁, L₂] = 0` and
`[L₂, L₂, L₁] = 0` under surjective `α, β`, all six mixed triple brackets vanish. -/
theorem mixed_brackets_eq_zero_of_surj {L : Bihom3LieAlgebra K V}
    {L₁ L₂ : BihomSubalgebra L} (hα : Function.Surjective L.alpha)
    (hβ : Function.Surjective L.beta) (hL₁ : L₁.toSubmodule ≠ ⊥) (hL₂ : L₂.toSubmodule ≠ ⊥)
    (hcompl : IsCompl L₁.toSubmodule L₂.toSubmodule)
    (hppm : ∀ x₁ ∈ L₁, ∀ x₂ ∈ L₁, ∀ y₃ ∈ L₂, L.bracket x₁ x₂ y₃ = 0)
    (hmmp : ∀ y₁ ∈ L₂, ∀ y₂ ∈ L₂, ∀ x₃ ∈ L₁, L.bracket y₁ y₂ x₃ = 0) :
    (∀ x₁ ∈ L₁, ∀ y₂ ∈ L₂, ∀ x₃ ∈ L₁, L.bracket x₁ y₂ x₃ = 0) ∧
    (∀ y₁ ∈ L₂, ∀ x₂ ∈ L₁, ∀ x₃ ∈ L₁, L.bracket y₁ x₂ x₃ = 0) ∧
    (∀ y₁ ∈ L₂, ∀ x₂ ∈ L₁, ∀ y₃ ∈ L₂, L.bracket y₁ x₂ y₃ = 0) ∧
    (∀ x₁ ∈ L₁, ∀ y₂ ∈ L₂, ∀ y₃ ∈ L₂, L.bracket x₁ y₂ y₃ = 0) := by
  let E := productMapOfIsCompl hcompl
  have hE : L.IsAlmostProductStructure E :=
    isAlmostProductStructure_productMapOfIsCompl hL₁ hL₂ hcompl
  have h121 : ∀ x₁ ∈ L₁, ∀ y₂ ∈ L₂, ∀ x₃ ∈ L₁, L.bracket x₁ y₂ x₃ = 0 := by
    intro x₁ hx₁ y₂ hy₂ x₃ hx₃
    obtain ⟨tx₁, htx₁, rfl⟩ := surj_beta_plusSubmodule hE.1 hE.2.2.2.2 hβ
      (mem_plusSubmodule.mpr (productMapOfIsCompl_apply_left hcompl hx₁))
    obtain ⟨ty₂, hty₂, rfl⟩ := surj_beta_minusSubmodule hE.1 hE.2.2.2.2 hβ
      (mem_minusSubmodule.mpr (productMapOfIsCompl_apply_right hcompl hy₂))
    obtain ⟨tx₃, htx₃, rfl⟩ := surj_alpha_plusSubmodule hE.1 hE.2.2.2.1 hα
      (mem_plusSubmodule.mpr (productMapOfIsCompl_apply_left hcompl hx₃))
    rw [plusSubmodule_productMapOfIsCompl hcompl] at htx₁ htx₃
    rw [minusSubmodule_productMapOfIsCompl hcompl] at hty₂
    rw [L.bihom_skew_right tx₁ ty₂ tx₃, hppm _ (L₁.beta_mem htx₁) _ (L₁.beta_mem htx₃)
      _ (L₂.alpha_mem hty₂), neg_zero]
  have h211 : ∀ y₁ ∈ L₂, ∀ x₂ ∈ L₁, ∀ x₃ ∈ L₁, L.bracket y₁ x₂ x₃ = 0 := by
    intro y₁ hy₁ x₂ hx₂ x₃ hx₃
    obtain ⟨ty₁, hty₁, rfl⟩ := surj_beta_minusSubmodule hE.1 hE.2.2.2.2 hβ
      (mem_minusSubmodule.mpr (productMapOfIsCompl_apply_right hcompl hy₁))
    obtain ⟨tx₂, htx₂, rfl⟩ := surj_beta_plusSubmodule hE.1 hE.2.2.2.2 hβ
      (mem_plusSubmodule.mpr (productMapOfIsCompl_apply_left hcompl hx₂))
    obtain ⟨tx₃, htx₃, rfl⟩ := surj_alpha_plusSubmodule hE.1 hE.2.2.2.1 hα
      (mem_plusSubmodule.mpr (productMapOfIsCompl_apply_left hcompl hx₃))
    rw [plusSubmodule_productMapOfIsCompl hcompl] at htx₂ htx₃
    rw [minusSubmodule_productMapOfIsCompl hcompl] at hty₁
    rw [L.bihom_skew_left ty₁ tx₂ tx₃, h121 _ (L₁.beta_mem htx₂) _ (L₂.beta_mem hty₁)
      _ (L₁.alpha_mem htx₃), neg_zero]
  have h212 : ∀ y₁ ∈ L₂, ∀ x₂ ∈ L₁, ∀ y₃ ∈ L₂, L.bracket y₁ x₂ y₃ = 0 := by
    intro y₁ hy₁ x₂ hx₂ y₃ hy₃
    obtain ⟨ty₁, hty₁, rfl⟩ := surj_beta_minusSubmodule hE.1 hE.2.2.2.2 hβ
      (mem_minusSubmodule.mpr (productMapOfIsCompl_apply_right hcompl hy₁))
    obtain ⟨tx₂, htx₂, rfl⟩ := surj_beta_plusSubmodule hE.1 hE.2.2.2.2 hβ
      (mem_plusSubmodule.mpr (productMapOfIsCompl_apply_left hcompl hx₂))
    obtain ⟨ty₃, hty₃, rfl⟩ := surj_alpha_minusSubmodule hE.1 hE.2.2.2.1 hα
      (mem_minusSubmodule.mpr (productMapOfIsCompl_apply_right hcompl hy₃))
    rw [plusSubmodule_productMapOfIsCompl hcompl] at htx₂
    rw [minusSubmodule_productMapOfIsCompl hcompl] at hty₁ hty₃
    rw [L.bihom_skew_right ty₁ tx₂ ty₃, hmmp _ (L₂.beta_mem hty₁) _ (L₂.beta_mem hty₃)
      _ (L₁.alpha_mem htx₂), neg_zero]
  have h122 : ∀ x₁ ∈ L₁, ∀ y₂ ∈ L₂, ∀ y₃ ∈ L₂, L.bracket x₁ y₂ y₃ = 0 := by
    intro x₁ hx₁ y₂ hy₂ y₃ hy₃
    obtain ⟨tx₁, htx₁, rfl⟩ := surj_beta_plusSubmodule hE.1 hE.2.2.2.2 hβ
      (mem_plusSubmodule.mpr (productMapOfIsCompl_apply_left hcompl hx₁))
    obtain ⟨ty₂, hty₂, rfl⟩ := surj_beta_minusSubmodule hE.1 hE.2.2.2.2 hβ
      (mem_minusSubmodule.mpr (productMapOfIsCompl_apply_right hcompl hy₂))
    obtain ⟨ty₃, hty₃, rfl⟩ := surj_alpha_minusSubmodule hE.1 hE.2.2.2.1 hα
      (mem_minusSubmodule.mpr (productMapOfIsCompl_apply_right hcompl hy₃))
    rw [plusSubmodule_productMapOfIsCompl hcompl] at htx₁
    rw [minusSubmodule_productMapOfIsCompl hcompl] at hty₂ hty₃
    rw [L.bihom_skew_left tx₁ ty₂ ty₃, h212 _ (L₂.beta_mem hty₂) _ (L₁.beta_mem htx₁)
      _ (L₂.alpha_mem hty₃), neg_zero]
  exact ⟨h121, h211, h212, h122⟩

/-- When `α, β` are surjective, `L` admits a strict product structure if and
only if `L = L₊ ⊕ L₋` for two non-trivial Bihom subalgebras with `[L₊, L₊, L₋] = 0` and
`[L₋, L₋, L₊] = 0`. -/
theorem exists_strictProductStructure_iff (L : Bihom3LieAlgebra K V)
    (hα : Function.Surjective L.alpha) (hβ : Function.Surjective L.beta) :
    Nonempty { E : Module.End K V // L.IsStrictProductStructure E } ↔
      ∃ (L₁ L₂ : BihomSubalgebra L),
        L₁.toSubmodule ≠ ⊥ ∧ L₂.toSubmodule ≠ ⊥ ∧
        IsCompl L₁.toSubmodule L₂.toSubmodule ∧
        (∀ x₁ ∈ L₁, ∀ x₂ ∈ L₁, ∀ y₃ ∈ L₂, L.bracket x₁ x₂ y₃ = 0) ∧
        (∀ y₁ ∈ L₂, ∀ y₂ ∈ L₂, ∀ x₃ ∈ L₁, L.bracket y₁ y₂ x₃ = 0) := by
  constructor
  · rintro ⟨⟨E, hE⟩⟩
    exact ⟨IsProductStructure.plusSubalgebra hE.isProductStructure,
      IsProductStructure.minusSubalgebra hE.isProductStructure,
      plusSubmodule_ne_bot hE.1.1 hE.1.2.2.1,
      minusSubmodule_ne_bot hE.1.1 hE.1.2.1,
      isCompl_plus_minus hE.1.1,
      fun _ hx₁ _ hx₂ _ hy₃ ↦ hE.bracket_plus_plus_minus_eq_zero hα hβ hx₁ hx₂ hy₃,
      fun _ hy₁ _ hy₂ _ hx₃ ↦ hE.bracket_minus_minus_plus_eq_zero hα hβ hy₁ hy₂ hx₃⟩
  · rintro ⟨L₁, L₂, hL₁, hL₂, hcompl, hppm, hmmp⟩
    let E := productMapOfIsCompl hcompl
    have hE : L.IsAlmostProductStructure E :=
      isAlmostProductStructure_productMapOfIsCompl hL₁ hL₂ hcompl
    obtain ⟨h121, h211, h212, h122⟩ :=
      mixed_brackets_eq_zero_of_surj hα hβ hL₁ hL₂ hcompl hppm hmmp
    refine ⟨⟨E, hE,
      trilinear_eq_of_isCompl hcompl _ fun x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ x₃ hx₃ y₃ hy₃ ↦ ?_⟩⟩
    have hx123 : L.bracket x₁ x₂ x₃ ∈ L₁ := L₁.bracket_mem hx₁ hx₂ hx₃
    have hy123 : L.bracket y₁ y₂ y₃ ∈ L₂ := L₂.bracket_mem hy₁ hy₂ hy₃
    simp only [E, productMapOfIsCompl_apply_left hcompl hx₁,
      productMapOfIsCompl_apply_right hcompl hy₁,
      map_add, map_neg, map_zero,
      LinearMap.add_apply, LinearMap.neg_apply,
      hppm x₁ hx₁ x₂ hx₂ y₃ hy₃, h121 x₁ hx₁ y₂ hy₂ x₃ hx₃, h122 x₁ hx₁ y₂ hy₂ y₃ hy₃,
      h211 y₁ hy₁ x₂ hx₂ x₃ hx₃, h212 y₁ hy₁ x₂ hx₂ y₃ hy₃, hmmp y₁ hy₁ y₂ hy₂ x₃ hx₃,
      productMapOfIsCompl_apply_left hcompl hx123,
      productMapOfIsCompl_apply_right hcompl hy123]
    abel

end Strict

end Bihom3LieAlgebra

end Papers.arxiv_2101_01113
