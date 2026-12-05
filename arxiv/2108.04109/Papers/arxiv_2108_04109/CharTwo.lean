module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. V. Markova, C. Martínez, R. L.
   Rodrigues, "Algebras of length one", arXiv:2108.04109, https://arxiv.org/abs/2108.04109.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04109.CharTwoBase
public import Papers.arxiv_2108_04109.CharTwoDimGeFour
public import Mathlib.Algebra.Field.ZMod

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Length-One Algebras Over Fields of Characteristic Two

This module formalizes Section 4 of O. V. Markova, C. Martínez, and R. L. Rodrigues,
*Algebras of length one* (`arXiv:2108.04109`), under standard Lean axioms, classifying
finite-dimensional unital nonassociative algebras of length one over fields of characteristic two.

## Main declarations

- `Papers.«arxiv-2108.04109».congOne`: congruence modulo `F · 1_A`, with reflexivity, symmetry,
  transitivity, linearity, and scalar-shift API (`CharTwoBase`).
- `Papers.«arxiv-2108.04109».lemma4_1`: structure-constant relation for `3`-dimensional length-one
  algebras in characteristic `2`.
- `Papers.«arxiv-2108.04109».IsCharTwoDimThreeType1`,
  `Papers.«arxiv-2108.04109».IsCharTwoDimThreeType2`,
  `Papers.«arxiv-2108.04109».IsCharTwoDimThreeType3`,
  `Papers.«arxiv-2108.04109».IsCharTwoDimThreeType4`,
  `Papers.«arxiv-2108.04109».theorem4_2_repaired`,
  `Papers.«arxiv-2108.04109».theorem4_2_types_mutually_exclusive`,
  `Papers.«arxiv-2108.04109».remark_zmod2_prod_is_type2`: repaired `4`-type classification of
  `3`-dimensional length-one algebras over the two-element field.
- `Papers.«arxiv-2108.04109».theorem4_3`: structure-constant characterization of `3`-dimensional
  length-one algebras over proper extensions of the two-element field.
- `Papers.«arxiv-2108.04109».IsCharTwoProperDimThreeType2`,
  `Papers.«arxiv-2108.04109».corollary4_5_repaired`,
  `Papers.«arxiv-2108.04109».corollary4_5_types_disjoint`,
  `Papers.«arxiv-2108.04109».not_algLength_eq_one_of_type3_proper_ext`: repaired `2`-type normal
  form over proper extensions of the two-element field and counterexample refuting the third
  normal form over proper extensions.
- `Papers.«arxiv-2108.04109».IsCharTwoDimGeFourTypeI`,
  `Papers.«arxiv-2108.04109».IsCharTwoDimGeFourTypeII`,
  `Papers.«arxiv-2108.04109».theorem4_6_repaired`,
  `Papers.«arxiv-2108.04109».theorem4_6_typeII_commutator`,
  `Papers.«arxiv-2108.04109».remark_743_typeI`,
  `Papers.«arxiv-2108.04109».remark_743_typeII`,
  `Papers.«arxiv-2108.04109».theorem4_6_types_disjoint`: repaired single-indexed classification of
  length-one algebras of dimension at least `4` in characteristic `2` (`CharTwoDimGeFour`).

## Source correspondence

- `main.tex`, Section 4:
  - Congruence modulo `1_A`, Lemma 4.1 (`\label{lemma4.1}`), Theorem 4.2 (`\label{theorem4.2}`),
    Remark 4.3, Theorem 4.4 (`\label{theorem4.3}`), Corollary 4.5 (`\label{corollary4.5}`),
    Theorem 4.6 (`\label{4.6}`), and Remark 4.7.

## Formalization Notes

- Over the two-element field in dimension `3`, the source classification lists three normal forms
  and omits the fourth normal form `IsCharTwoDimThreeType4`, which arises in the asymmetric case
  with off-diagonal product `b_2 b_1 ≡ b_1` (captured in `theorem4_2_repaired`).
- Over proper extensions of the two-element field in dimension `3`, the source normal-form
  corollary retains the third type due to a substitution swap; `corollary4_5_repaired` establishes
  the exact `2`-type equivalence and `not_algLength_eq_one_of_type3_proper_ext` rules out the third
  type.
- In dimension `≥ 4`, the source statement writes doubly-indexed parameters `β_{ij}, β_{ji}`
  whereas the proof and valid characterization require singly-indexed `β_j, β_i`
  (`theorem4_6_repaired`).
-/

public section

namespace Papers.arxiv_2108_04109

/-! ### 3. Structure-constant lemma in dimension `3` and characteristic `2` -/

section Lemma41

/-- Structure-constant equations for a `3`-dimensional length-one unital algebra over an arbitrary
field (used in characteristic `2` in Section 4). -/
theorem lemma4_1 {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] {b : Module.Basis (Fin 3) F A}
    (hb0 : b 0 = 1) (hlen : NonAssocAlgebra.algLength F A = 1) :
    ∃ δ₂ δ₃ β₂ β₂s β₃ β₃s : F,
      congOne F (b 1 * b 1) (δ₂ • b 1) ∧
      congOne F (b 2 * b 2) (δ₃ • b 2) ∧
      congOne F (b 1 * b 2) (β₂ • b 1 + β₃s • b 2) ∧
      congOne F (b 2 * b 1) (β₃ • b 2 + β₂s • b 1) ∧
      β₂ + β₂s + δ₂ = β₃ + β₃s + δ₃ := by
  have hfd : FiniteDimensional F A := Module.Finite.of_basis b
  have hmul : ∀ x y : A, x * y ∈ Submodule.span F ({1, x, y} : Set A) :=
    NonAssocAlgebra.algLength_le_one_iff_forall_mul_mem_span.mp hlen.le
  have hsq : ∀ x : A, x * x ∈ Submodule.span F ({1, x} : Set A) :=
    NonAssocAlgebra.sq_mem_span_of_algLength_le_one hlen.le
  rcases mem_span_one_single_iff_congOne.mp (hsq (b 1)) with ⟨δ₂, h11⟩
  rcases mem_span_one_single_iff_congOne.mp (hsq (b 2)) with ⟨δ₃, h22⟩
  rcases mem_span_one_pair_iff_congOne.mp (hmul (b 1) (b 2)) with ⟨β₂, β₃s, h12⟩
  rcases mem_span_one_pair_iff_congOne.mp (hmul (b 2) (b 1)) with ⟨β₃', β₂s', h21'⟩
  have h21 : congOne F (b 2 * b 1) (β₃' • b 2 + β₂s' • b 1) := by
    simpa [add_comm] using h21'
  rcases mem_span_one_single_iff_congOne.mp (hsq (b 1 + b 2)) with ⟨γ, hsum⟩
  have hexp : (b 1 + b 2) * (b 1 + b 2) = b 1 * b 1 + b 1 * b 2 + b 2 * b 1 + b 2 * b 2 := by
    simp only [add_mul, mul_add]; abel
  have hrhs : congOne F ((b 1 + b 2) * (b 1 + b 2))
      ((δ₂ + β₂ + β₂s') • b 1 + (β₃s + β₃' + δ₃) • b 2) := by
    rw [hexp]
    have hadd := congOne_add (congOne_add (congOne_add h11 h12) h21) h22
    have heq : δ₂ • b 1 + (β₂ • b 1 + β₃s • b 2) + (β₃' • b 2 + β₂s' • b 1) + δ₃ • b 2 =
        (δ₂ + β₂ + β₂s') • b 1 + (β₃s + β₃' + δ₃) • b 2 := by module
    exact heq ▸ hadd
  have hγ : congOne F (γ • b 1 + γ • b 2)
      ((δ₂ + β₂ + β₂s') • b 1 + (β₃s + β₃' + δ₃) • b 2) := by
    rw [← smul_add]
    exact congOne_trans (congOne_symm hsum) hrhs
  have hrepr := (congOne_iff_repr_eq b hb0).mp hγ
  have h1 : γ = δ₂ + β₂ + β₂s' := by
    have hr1 := hrepr 1 (by decide)
    simpa [map_add, map_smul, b.repr_self] using hr1
  have h2 : γ = β₃s + β₃' + δ₃ := by
    have hr2 := hrepr 2 (by decide)
    simpa [map_add, map_smul, b.repr_self] using hr2
  refine ⟨δ₂, δ₃, β₂, β₂s', β₃', β₃s, h11, h22, h12, h21, ?_⟩
  linear_combination -h1 + h2

/-- Any `3`-dimensional unital algebra in characteristic `2` whose elements in `span {b 1, b 2}`
have squares congruent to a scalar multiple of themselves modulo `1` has length `1`. -/
private theorem algLength_eq_one_of_dimThree_sq {F A : Type*} [Field F] [CharP F 2]
    [NonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    {b : Module.Basis (Fin 3) F A} (hb0 : b 0 = 1)
    (hsq : ∀ u₁ u₂ : F, ∃ μ : F,
      congOne F ((u₁ • b 1 + u₂ • b 2) * (u₁ • b 1 + u₂ • b 2)) (μ • (u₁ • b 1 + u₂ • b 2))) :
    NonAssocAlgebra.algLength F A = 1 := by
  have hfd : FiniteDimensional F A := Module.Finite.of_basis b
  have hdim : Module.finrank F A = 3 := by simpa using Module.finrank_eq_card_basis b
  rw [NonAssocAlgebra.algLength_eq_one_iff_forall_mul_mem_span]
  refine ⟨by omega, fun x y ↦ ?_⟩
  apply mul_mem_span_of_shift (b.repr x 0) (b.repr y 0)
  have hdec : ∀ z : A, z - b.repr z 0 • (1 : A) = b.repr z 1 • b 1 + b.repr z 2 • b 2 := fun z ↦ by
    have hz := b.sum_repr z; rw [Fin.sum_univ_three, hb0] at hz
    change b.repr z 0 • (1 : A) + b.repr z 1 • b 1 + b.repr z 2 • b 2 = z at hz
    exact sub_eq_of_eq_add' (hz.symm.trans (add_assoc _ _ _))
  rw [hdec x, hdec y]
  set c₁ := b.repr x 1; set c₂ := b.repr x 2; set d₁ := b.repr y 1; set d₂ := b.repr y 2
  by_cases hdet : c₁ * d₂ + c₂ * d₁ = 0
  · have hvec : (c₁ = 0 ∧ c₂ = 0) ∨
        ∃ t : F, d₁ • b 1 + d₂ • b 2 = t • (c₁ • b 1 + c₂ • b 2) := by
      by_cases hc1 : c₁ = 0
      · by_cases hc2 : c₂ = 0
        · exact Or.inl ⟨hc1, hc2⟩
        · right; refine ⟨d₂ * c₂⁻¹, ?_⟩
          have hd1 : d₁ = 0 := by
            rw [hc1, zero_mul, zero_add] at hdet; exact (mul_eq_zero.mp hdet).resolve_left hc2
          simp [hc1, hd1, smul_smul, mul_assoc, inv_mul_cancel₀ hc2]
      · right; refine ⟨d₁ * c₁⁻¹, ?_⟩
        have heq : c₁ * d₂ = c₂ * d₁ := (eq_iff_add_eq_zero_of_charTwo F).mpr hdet
        have hd2 : d₂ = d₁ * c₁⁻¹ * c₂ := by
          calc d₂ = c₁⁻¹ * (c₁ * d₂) := by rw [← mul_assoc, inv_mul_cancel₀ hc1, one_mul]
            _ = _ := by rw [heq]; ring
        calc d₁ • b 1 + d₂ • b 2 = (d₁ * c₁⁻¹ * c₁) • b 1 + (d₁ * c₁⁻¹ * c₂) • b 2 := by
              rw [mul_assoc, inv_mul_cancel₀ hc1, mul_one, hd2]
          _ = _ := by module
    rcases hvec with ⟨hc1, hc2⟩ | ⟨t, ht⟩
    · rw [hc1, hc2]; simp [zero_mem]
    · rcases hsq c₁ c₂ with ⟨μ, hμ⟩
      rw [ht, mul_smul_comm]
      have hsm := congOne_smul t hμ; rw [smul_smul] at hsm
      exact mem_span_one_pair_iff_congOne.mpr ⟨t * μ, 0, by simpa using hsm⟩
  · let S : Submodule F A :=
      Submodule.span F ({1, c₁ • b 1 + c₂ • b 2, d₁ • b 1 + d₂ • b 2} : Set A)
    have hxS : c₁ • b 1 + c₂ • b 2 ∈ S := Submodule.subset_span (by simp)
    have hyS : d₁ • b 1 + d₂ • b 2 ∈ S := Submodule.subset_span (by simp)
    let invdet := (c₁ * d₂ + c₂ * d₁)⁻¹
    have h1m : b 1 ∈ S := by
      have heq : b 1 = invdet • (d₂ • (c₁ • b 1 + c₂ • b 2) + c₂ • (d₁ • b 1 + d₂ • b 2)) :=
        Eq.symm (calc invdet • (d₂ • (c₁ • b 1 + c₂ • b 2) + c₂ • (d₁ • b 1 + d₂ • b 2))
            = invdet • ((c₁ * d₂ + c₂ * d₁) • b 1 + (c₂ * d₂ + c₂ * d₂) • b 2) := by module
          _ = b 1 := by
              rw [add_self_eq_zero_of_charTwo (F := F) (c₂ * d₂), zero_smul, add_zero,
                smul_smul, inv_mul_cancel₀ hdet, one_smul])
      rw [heq]; exact Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _ hxS)
        (Submodule.smul_mem _ _ hyS))
    have h2m : b 2 ∈ S := by
      have heq : b 2 = invdet • (d₁ • (c₁ • b 1 + c₂ • b 2) + c₁ • (d₁ • b 1 + d₂ • b 2)) :=
        Eq.symm (calc invdet • (d₁ • (c₁ • b 1 + c₂ • b 2) + c₁ • (d₁ • b 1 + d₂ • b 2))
            = invdet • ((c₁ * d₁ + c₁ * d₁) • b 1 + (c₁ * d₂ + c₂ * d₁) • b 2) := by module
          _ = b 2 := by
              rw [add_self_eq_zero_of_charTwo (F := F) (c₁ * d₁), zero_smul, zero_add,
                smul_smul, inv_mul_cancel₀ hdet, one_smul])
      rw [heq]; exact Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _ hxS)
        (Submodule.smul_mem _ _ hyS))
    have htop : S = ⊤ := by
      rw [eq_top_iff, ← b.span_eq, Submodule.span_le]; rintro _ ⟨i, rfl⟩
      fin_cases i
      · change b 0 ∈ S; rw [hb0]; exact Submodule.subset_span (by simp)
      · exact h1m
      · exact h2m
    change _ ∈ S; rw [htop]; exact Submodule.mem_top

end Lemma41

/-! ### 4. Classification of `3`-dimensional length-one algebras over the two-element field -/

section CardTwoDimThree

section TypeDefs

variable {F A : Type*} [CommSemiring F] [NonAssocRing A] [Module F A]

/-- First normal form for a `3`-dimensional length-one algebra over the two-element field:
`b 0 = 1` and `b 1^2 ≡ 0`, `b 2^2 ≡ 0`, `b 1 * b 2 ≡ 0`, `b 2 * b 1 ≡ 0`. -/
@[expose]
def IsCharTwoDimThreeType1 (b : Module.Basis (Fin 3) F A) : Prop :=
  b 0 = 1 ∧ congOne F (b 1 * b 1) 0 ∧ congOne F (b 2 * b 2) 0 ∧
    congOne F (b 1 * b 2) 0 ∧ congOne F (b 2 * b 1) 0

/-- Definitional unfolding of `IsCharTwoDimThreeType1`. -/
theorem isCharTwoDimThreeType1_def (b : Module.Basis (Fin 3) F A) :
    IsCharTwoDimThreeType1 b =
      (b 0 = 1 ∧ congOne F (b 1 * b 1) 0 ∧ congOne F (b 2 * b 2) 0 ∧
        congOne F (b 1 * b 2) 0 ∧ congOne F (b 2 * b 1) 0) := rfl

/-- Characterization of `IsCharTwoDimThreeType1`. -/
@[simp, grind =]
theorem isCharTwoDimThreeType1_iff (b : Module.Basis (Fin 3) F A) :
    IsCharTwoDimThreeType1 b ↔
      b 0 = 1 ∧ congOne F (b 1 * b 1) 0 ∧ congOne F (b 2 * b 2) 0 ∧
        congOne F (b 1 * b 2) 0 ∧ congOne F (b 2 * b 1) 0 := Iff.rfl

/-- Second normal form for a `3`-dimensional length-one algebra over the two-element field:
`b 0 = 1` and `b 1^2 ≡ b 1`, `b 2^2 ≡ b 2`, `b 1 * b 2 ≡ 0`, `b 2 * b 1 ≡ 0`. -/
@[expose]
def IsCharTwoDimThreeType2 (b : Module.Basis (Fin 3) F A) : Prop :=
  b 0 = 1 ∧ congOne F (b 1 * b 1) (b 1) ∧ congOne F (b 2 * b 2) (b 2) ∧
    congOne F (b 1 * b 2) 0 ∧ congOne F (b 2 * b 1) 0

/-- Definitional unfolding of `IsCharTwoDimThreeType2`. -/
theorem isCharTwoDimThreeType2_def (b : Module.Basis (Fin 3) F A) :
    IsCharTwoDimThreeType2 b =
      (b 0 = 1 ∧ congOne F (b 1 * b 1) (b 1) ∧ congOne F (b 2 * b 2) (b 2) ∧
        congOne F (b 1 * b 2) 0 ∧ congOne F (b 2 * b 1) 0) := rfl

/-- Characterization of `IsCharTwoDimThreeType2`. -/
@[simp, grind =]
theorem isCharTwoDimThreeType2_iff (b : Module.Basis (Fin 3) F A) :
    IsCharTwoDimThreeType2 b ↔
      b 0 = 1 ∧ congOne F (b 1 * b 1) (b 1) ∧ congOne F (b 2 * b 2) (b 2) ∧
        congOne F (b 1 * b 2) 0 ∧ congOne F (b 2 * b 1) 0 := Iff.rfl

/-- Third normal form for a `3`-dimensional length-one algebra over the two-element field:
`b 0 = 1` and `b 1^2 ≡ 0`, `b 2^2 ≡ b 2`, `b 1 * b 2 ≡ 0`, `b 2 * b 1 ≡ b 2`. -/
@[expose]
def IsCharTwoDimThreeType3 (b : Module.Basis (Fin 3) F A) : Prop :=
  b 0 = 1 ∧ congOne F (b 1 * b 1) 0 ∧ congOne F (b 2 * b 2) (b 2) ∧
    congOne F (b 1 * b 2) 0 ∧ congOne F (b 2 * b 1) (b 2)

/-- Definitional unfolding of `IsCharTwoDimThreeType3`. -/
theorem isCharTwoDimThreeType3_def (b : Module.Basis (Fin 3) F A) :
    IsCharTwoDimThreeType3 b =
      (b 0 = 1 ∧ congOne F (b 1 * b 1) 0 ∧ congOne F (b 2 * b 2) (b 2) ∧
        congOne F (b 1 * b 2) 0 ∧ congOne F (b 2 * b 1) (b 2)) := rfl

/-- Characterization of `IsCharTwoDimThreeType3`. -/
@[simp, grind =]
theorem isCharTwoDimThreeType3_iff (b : Module.Basis (Fin 3) F A) :
    IsCharTwoDimThreeType3 b ↔
      b 0 = 1 ∧ congOne F (b 1 * b 1) 0 ∧ congOne F (b 2 * b 2) (b 2) ∧
        congOne F (b 1 * b 2) 0 ∧ congOne F (b 2 * b 1) (b 2) := Iff.rfl

/-- Fourth normal form for a `3`-dimensional length-one algebra over the two-element field:
`b 0 = 1` and `b 1^2 ≡ 0`, `b 2^2 ≡ b 2`, `b 1 * b 2 ≡ 0`, `b 2 * b 1 ≡ b 1`. -/
@[expose]
def IsCharTwoDimThreeType4 (b : Module.Basis (Fin 3) F A) : Prop :=
  b 0 = 1 ∧ congOne F (b 1 * b 1) 0 ∧ congOne F (b 2 * b 2) (b 2) ∧
    congOne F (b 1 * b 2) 0 ∧ congOne F (b 2 * b 1) (b 1)

/-- Definitional unfolding of `IsCharTwoDimThreeType4`. -/
theorem isCharTwoDimThreeType4_def (b : Module.Basis (Fin 3) F A) :
    IsCharTwoDimThreeType4 b =
      (b 0 = 1 ∧ congOne F (b 1 * b 1) 0 ∧ congOne F (b 2 * b 2) (b 2) ∧
        congOne F (b 1 * b 2) 0 ∧ congOne F (b 2 * b 1) (b 1)) := rfl

/-- Characterization of `IsCharTwoDimThreeType4`. -/
@[simp, grind =]
theorem isCharTwoDimThreeType4_iff (b : Module.Basis (Fin 3) F A) :
    IsCharTwoDimThreeType4 b ↔
      b 0 = 1 ∧ congOne F (b 1 * b 1) 0 ∧ congOne F (b 2 * b 2) (b 2) ∧
        congOne F (b 1 * b 2) 0 ∧ congOne F (b 2 * b 1) (b 1) := Iff.rfl

end TypeDefs

/-- Every element of a field of cardinality `2` is `0` or `1`. -/
private theorem eq_zero_or_one_of_card_eq_two {F : Type*} [Field F] (hc : Nat.card F = 2)
    (x : F) : x = 0 ∨ x = 1 := by
  have hfin : Finite F := Nat.finite_of_card_ne_zero (by omega)
  rcases (Nat.card_eq_two_iff' (0 : F)).mp hc with ⟨u, _, hu⟩
  have h1 : (1 : F) = u := hu 1 one_ne_zero
  by_cases hx : x = 0
  · exact Or.inl hx
  · exact Or.inr ((hu x hx).trans h1.symm)

/-- A field of cardinality `2` has characteristic `2`. -/
private theorem charP_two_of_card_eq_two {F : Type*} [Field F] (hc : Nat.card F = 2) :
    CharP F 2 := by
  have h2 : (1 : F) + 1 = 0 :=
    (eq_zero_or_one_of_card_eq_two hc ((1 : F) + 1)).resolve_right fun h1 ↦
      one_ne_zero (by linear_combination h1)
  have h2f : (2 : F) = 0 := by rw [← one_add_one_eq_two, h2]
  refine ⟨fun n ↦ ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · simp [Nat.cast_mul, h2f]
  · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h2f, zero_mul, zero_add]
    exact ⟨fun h ↦ absurd h one_ne_zero, fun ⟨m, hm⟩ ↦ by omega⟩

/-- Any basis of a `3`-dimensional algebra over a field of cardinality `2` satisfying the
structure-constant relations forces algebra length `1`. -/
private theorem algLength_eq_one_of_c2_card_two {F A : Type*} [Field F] (hF : Nat.card F = 2)
    [NonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    {b : Module.Basis (Fin 3) F A} (hb0 : b 0 = 1) (δ₂ δ₃ β₂ β₂s β₃ β₃s : F)
    (h11 : congOne F (b 1 * b 1) (δ₂ • b 1)) (h22 : congOne F (b 2 * b 2) (δ₃ • b 2))
    (h12 : congOne F (b 1 * b 2) (β₂ • b 1 + β₃s • b 2))
    (h21 : congOne F (b 2 * b 1) (β₃ • b 2 + β₂s • b 1))
    (hrel : β₂ + β₂s + δ₂ = β₃ + β₃s + δ₃) :
    NonAssocAlgebra.algLength F A = 1 := by
  have : CharP F 2 := charP_two_of_card_eq_two hF
  refine algLength_eq_one_of_dimThree_sq hb0 fun u₁ u₂ ↦ ?_
  have h12_sum : congOne F ((b 1 + b 2) * (b 1 + b 2)) ((β₂ + β₂s + δ₂) • (b 1 + b 2)) := by
    have heq : δ₂ • b 1 + (β₂ • b 1 + β₃s • b 2) + (β₃ • b 2 + β₂s • b 1) + δ₃ • b 2 =
        (β₂ + β₂s + δ₂) • (b 1 + b 2) := by
      calc _ = (β₂ + β₂s + δ₂) • b 1 + (β₃ + β₃s + δ₃) • b 2 := by module
        _ = _ := by rw [← hrel, smul_add]
    exact heq ▸ congOne_add_sq h11 h12 h21 h22
  rcases eq_zero_or_one_of_card_eq_two hF u₁ with rfl | rfl <;>
  rcases eq_zero_or_one_of_card_eq_two hF u₂ with rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨δ₃, by simpa using h22⟩
  · exact ⟨δ₂, by simpa using h11⟩
  · exact ⟨β₂ + β₂s + δ₂, by simpa using h12_sum⟩

/-- Helper for `(δ₂ = 0, δ₃ = 1)`: any basis with `b 0 = 1`, `b 1^2 ≡ 0`, `b 2^2 ≡ b 2`
yields a `Type3` or `Type4` basis. -/
private theorem exists_type3_or_type4_of_sq {F A : Type*} [Field F] (hF : Nat.card F = 2)
    [NonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (hlen : NonAssocAlgebra.algLength F A = 1) (b : Module.Basis (Fin 3) F A) (hb0 : b 0 = 1)
    (h11 : congOne F (b 1 * b 1) 0) (h22 : congOne F (b 2 * b 2) (b 2)) :
    ∃ a : Module.Basis (Fin 3) F A,
      IsCharTwoDimThreeType3 a ∨ IsCharTwoDimThreeType4 a := by
  have : CharP F 2 := charP_two_of_card_eq_two hF
  rcases lemma4_1 hb0 hlen with ⟨δ₂, δ₃, β₂, β₂s, β₃, β₃s, h11', h22', h12, h21, hrel⟩
  have hδ2 : δ₂ = 0 := by
    have h0 := congOne_trans (congOne_symm h11') h11
    simpa [map_smul, b.repr_self] using (congOne_iff_repr_eq b hb0).mp h0 1 (by decide)
  have hδ3 : δ₃ = 1 := by
    have h0 := congOne_trans (congOne_symm h22') h22
    simpa [map_smul, b.repr_self] using (congOne_iff_repr_eq b hb0).mp h0 2 (by decide)
  subst hδ2; subst hδ3
  rcases eq_zero_or_one_of_card_eq_two hF (β₂ + β₂s) with hsum0 | hsum1
  · have hβ2 : β₂s = β₂ := (eq_iff_add_eq_zero_of_charTwo F).mpr (by rwa [add_comm])
    have hβ3 : β₃s + (β₃ + 1) = 0 := by
      calc β₃s + (β₃ + 1) = β₃ + β₃s + 1 := by ring
        _ = β₂ + β₂s + 0 := hrel.symm
        _ = 0 := by rw [hsum0, add_zero]
    have h3s : β₃ + (β₃ + 1) = 1 := by
      calc β₃ + (β₃ + 1) = (β₃ + β₃) + 1 := by ring
        _ = 1 := by rw [add_self_eq_zero_of_charTwo (F := F) β₃, zero_add]
    rcases shift_basis_charTwo_mul b hb0 0 1 β₂ β₂s β₃ β₃s (β₃ + 1) β₂ (Or.inl rfl) (Or.inr rfl)
      (by simpa using h11) (by simpa using h22) h12 h21 with ⟨ha0, ha11, ha22, ha12, ha21⟩
    refine ⟨_, Or.inl ⟨ha0, by simpa using ha11, by simpa using ha22, ?_, ?_⟩⟩
    · simpa [add_self_eq_zero_of_charTwo (F := F) β₂, hβ3] using ha12
    · simpa [h3s, hβ2, add_self_eq_zero_of_charTwo (F := F) β₂] using ha21
  · have hβ2 : β₂s + β₂ = 1 := by rwa [add_comm]
    have hβ3 : β₃s + β₃ = 0 := by
      calc β₃s + β₃ = β₃ + β₃s + (1 + 1) := by
            rw [add_self_eq_zero_of_charTwo (F := F) (1 : F), add_zero]; ring
        _ = (β₃ + β₃s + 1) + 1 := by ring
        _ = (β₂ + β₂s + 0) + 1 := by rw [hrel]
        _ = 1 + 1 := by rw [hsum1, add_zero]
        _ = 0 := add_self_eq_zero_of_charTwo (F := F) (1 : F)
    rcases shift_basis_charTwo_mul b hb0 0 1 β₂ β₂s β₃ β₃s β₃ β₂ (Or.inl rfl) (Or.inr rfl)
      (by simpa using h11) (by simpa using h22) h12 h21 with ⟨ha0, ha11, ha22, ha12, ha21⟩
    refine ⟨_, Or.inr ⟨ha0, by simpa using ha11, by simpa using ha22, ?_, ?_⟩⟩
    · simpa [add_self_eq_zero_of_charTwo (F := F) β₂, hβ3] using ha12
    · simpa [add_self_eq_zero_of_charTwo (F := F) β₃, hβ2] using ha21

/-- **Repaired classification of `3`-dimensional length-one algebras over the two-element field**:
an algebra `A` of dimension `3` over `F` with `|F| = 2` has length `1` if and only if it admits a
basis satisfying one of the four normal forms `IsCharTwoDimThreeType1` through
`IsCharTwoDimThreeType4`. -/
theorem theorem4_2_repaired {F A : Type*} [Field F] (hF : Nat.card F = 2) [NonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    (hdim : Module.finrank F A = 3) :
    NonAssocAlgebra.algLength F A = 1 ↔
      ∃ b : Module.Basis (Fin 3) F A,
        IsCharTwoDimThreeType1 b ∨ IsCharTwoDimThreeType2 b ∨
          IsCharTwoDimThreeType3 b ∨ IsCharTwoDimThreeType4 b := by
  have : CharP F 2 := charP_two_of_card_eq_two hF
  constructor
  · intro hlen
    rcases exists_basis_fin_zero_eq_one hdim with ⟨b, hb0⟩
    rcases lemma4_1 hb0 hlen with ⟨δ₂, δ₃, β₂, β₂s, β₃, β₃s, h11, h22, h12, h21, hrel⟩
    have hsame : ∀ δ : F, δ = 0 ∨ δ = 1 →
        congOne F (b 1 * b 1) (δ • b 1) → congOne F (b 2 * b 2) (δ • b 2) →
        β₂ + β₂s + δ = β₃ + β₃s + δ →
        ∃ a : Module.Basis (Fin 3) F A,
          IsCharTwoDimThreeType1 a ∨ IsCharTwoDimThreeType2 a ∨
            IsCharTwoDimThreeType3 a ∨ IsCharTwoDimThreeType4 a := by
      intro δ hδ hs1 hs2 hrel'
      rcases eq_zero_or_one_of_card_eq_two hF (β₂ + β₂s) with hsum0 | hsum1
      · have h3s : β₃s + β₃ = 0 := by linear_combination -hrel' + hsum0
        have h2s : β₂s + β₂ = 0 := by rwa [add_comm]
        rcases shift_basis_charTwo_mul b hb0 δ δ β₂ β₂s β₃ β₃s β₃ β₂ hδ hδ hs1 hs2 h12 h21 with
          ⟨ha0, ha11, ha22, ha12, ha21⟩
        rcases hδ with rfl | rfl
        · exact ⟨_, Or.inl ⟨ha0, by simpa using ha11, by simpa using ha22,
            by simpa [add_self_eq_zero_of_charTwo (F := F) β₂, h3s] using ha12,
            by simpa [add_self_eq_zero_of_charTwo (F := F) β₃, h2s] using ha21⟩⟩
        · exact ⟨_, Or.inr (Or.inl ⟨ha0, by simpa using ha11, by simpa using ha22,
            by simpa [add_self_eq_zero_of_charTwo (F := F) β₂, h3s] using ha12,
            by simpa [add_self_eq_zero_of_charTwo (F := F) β₃, h2s] using ha21⟩)⟩
      · have h3eq : β₃ + β₃s = 1 := by linear_combination -hrel' + hsum1
        have hsum_sq : congOne F ((b 1 + b 2) * (b 1 + b 2)) ((1 + δ) • (b 1 + b 2)) := by
          have heq : δ • b 1 + (β₂ • b 1 + β₃s • b 2) + (β₃ • b 2 + β₂s • b 1) + δ • b 2 =
              (1 + δ) • (b 1 + b 2) := by
            calc _ = ((β₂ + β₂s) + δ) • b 1 + ((β₃ + β₃s) + δ) • b 2 := by module
              _ = (1 + δ) • (b 1 + b 2) := by rw [hsum1, h3eq, smul_add]
          exact congOne_trans (congOne_add_sq hs1 h12 h21 hs2) (by rw [heq]; exact congOne_refl _)
        rcases hδ with rfl | rfl
        · have hb2m : b 2 ∈ Submodule.span F ({1, b 1, b 1 + b 2} : Set A) := by
            rw [show b 2 = (b 1 + b 2) - b 1 by abel]
            exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
              (Submodule.subset_span (by simp))
          let b' := basisFinThreeOfSpan b hb0 (b 1) (b 1 + b 2)
            (Submodule.subset_span (by simp)) hb2m
          have hb'0 := basisFinThreeOfSpan_zero b hb0 (b 1) (b 1 + b 2)
            (hb1 := Submodule.subset_span (by simp)) (hb2 := hb2m)
          have hb'1 := basisFinThreeOfSpan_one b hb0 (b 1) (b 1 + b 2)
            (hb1 := Submodule.subset_span (by simp)) (hb2 := hb2m)
          have hb'2 := basisFinThreeOfSpan_two b hb0 (b 1) (b 1 + b 2)
            (hb1 := Submodule.subset_span (by simp)) (hb2 := hb2m)
          rcases exists_type3_or_type4_of_sq hF hlen b' hb'0 (by rw [hb'1]; simpa using hs1)
            (by rw [hb'2]; simpa using hsum_sq) with ⟨a, ha | ha⟩
          · exact ⟨a, Or.inr (Or.inr (Or.inl ha))⟩
          · exact ⟨a, Or.inr (Or.inr (Or.inr ha))⟩
        · have hb1m : b 1 ∈ Submodule.span F ({1, b 1 + b 2, b 2} : Set A) := by
            rw [show b 1 = (b 1 + b 2) - b 2 by abel]
            exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
              (Submodule.subset_span (by simp))
          let b' := basisFinThreeOfSpan b hb0 (b 1 + b 2) (b 2)
            hb1m (Submodule.subset_span (by simp))
          have hb'0 := basisFinThreeOfSpan_zero b hb0 (b 1 + b 2) (b 2)
            (hb1 := hb1m) (hb2 := Submodule.subset_span (by simp))
          have hb'1 := basisFinThreeOfSpan_one b hb0 (b 1 + b 2) (b 2)
            (hb1 := hb1m) (hb2 := Submodule.subset_span (by simp))
          have hb'2 := basisFinThreeOfSpan_two b hb0 (b 1 + b 2) (b 2)
            (hb1 := hb1m) (hb2 := Submodule.subset_span (by simp))
          have h1z : (1 : F) + 1 = 0 := add_self_eq_zero_of_charTwo (F := F) (1 : F)
          rcases exists_type3_or_type4_of_sq hF hlen b' hb'0
            (by rw [hb'1]; simpa [h1z] using hsum_sq) (by rw [hb'2]; simpa using hs2) with
            ⟨a, ha | ha⟩
          · exact ⟨a, Or.inr (Or.inr (Or.inl ha))⟩
          · exact ⟨a, Or.inr (Or.inr (Or.inr ha))⟩
    rcases eq_zero_or_one_of_card_eq_two hF δ₂ with hδ2 | hδ2 <;>
    rcases eq_zero_or_one_of_card_eq_two hF δ₃ with hδ3 | hδ3
    · exact hsame 0 (Or.inl rfl) (by simpa [hδ2] using h11) (by simpa [hδ3] using h22)
        (by rw [hδ2, hδ3] at hrel; exact hrel)
    · rcases exists_type3_or_type4_of_sq hF hlen b hb0 (by simpa [hδ2] using h11)
        (by simpa [hδ3] using h22) with ⟨a, ha | ha⟩
      · exact ⟨a, Or.inr (Or.inr (Or.inl ha))⟩
      · exact ⟨a, Or.inr (Or.inr (Or.inr ha))⟩
    · let b' := basisFinThreeOfSpan b hb0 (b 2) (b 1)
        (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
      have hb'0 := basisFinThreeOfSpan_zero b hb0 (b 2) (b 1)
        (hb1 := Submodule.subset_span (by simp)) (hb2 := Submodule.subset_span (by simp))
      have hb'1 := basisFinThreeOfSpan_one b hb0 (b 2) (b 1)
        (hb1 := Submodule.subset_span (by simp)) (hb2 := Submodule.subset_span (by simp))
      have hb'2 := basisFinThreeOfSpan_two b hb0 (b 2) (b 1)
        (hb1 := Submodule.subset_span (by simp)) (hb2 := Submodule.subset_span (by simp))
      rcases exists_type3_or_type4_of_sq hF hlen b' hb'0
        (by rw [hb'1]; simpa [hδ3] using h22) (by rw [hb'2]; simpa [hδ2] using h11) with
        ⟨a, ha | ha⟩
      · exact ⟨a, Or.inr (Or.inr (Or.inl ha))⟩
      · exact ⟨a, Or.inr (Or.inr (Or.inr ha))⟩
    · exact hsame 1 (Or.inr rfl) (by simpa [hδ2] using h11) (by simpa [hδ3] using h22)
        (by rw [hδ2, hδ3] at hrel; exact hrel)
  · rintro ⟨b, ⟨hb0, h11, h22, h12, h21⟩ | ⟨hb0, h11, h22, h12, h21⟩ |
      ⟨hb0, h11, h22, h12, h21⟩ | ⟨hb0, h11, h22, h12, h21⟩⟩
    · exact algLength_eq_one_of_c2_card_two hF hb0 0 0 0 0 0 0
        (by simpa using h11) (by simpa using h22) (by simpa using h12) (by simpa using h21)
        (by ring)
    · exact algLength_eq_one_of_c2_card_two hF hb0 1 1 0 0 0 0
        (by simpa using h11) (by simpa using h22) (by simpa using h12) (by simpa using h21)
        (by ring)
    · exact algLength_eq_one_of_c2_card_two hF hb0 0 1 0 0 1 0
        (by simpa using h11) (by simpa using h22) (by simpa using h12) (by simpa using h21)
        (by simp [add_self_eq_zero_of_charTwo (F := F) (1 : F)])
    · exact algLength_eq_one_of_c2_card_two hF hb0 0 1 0 1 0 0
        (by simpa using h11) (by simpa using h22) (by simpa using h12) (by simpa using h21)
        (by ring)

private theorem type1_forall_sq_congOne_zero {F A : Type*} [Field F] [CharP F 2]
    [NonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    {b : Module.Basis (Fin 3) F A} (h : IsCharTwoDimThreeType1 b) :
    ∀ x : A, congOne F (x * x) 0 := by
  rcases h with ⟨hb0, h11, h22, h12, h21⟩; intro x
  have hx := b.sum_repr x; rw [Fin.sum_univ_three, hb0] at hx
  let c₀ := b.repr x 0; let c₁ := b.repr x 1; let c₂ := b.repr x 2
  have hshift : congOne F x (c₁ • b 1 + c₂ • b 2) := by
    change c₀ • (1 : A) + c₁ • b 1 + c₂ • b 2 = x at hx
    rw [← hx, add_assoc]; exact congOne_smul_one_add c₀ _
  have hsq : (c₁ • b 1 + c₂ • b 2) * (c₁ • b 1 + c₂ • b 2) =
      (c₁ * c₁) • (b 1 * b 1) + (c₁ * c₂) • (b 1 * b 2 + b 2 * b 1) + (c₂ * c₂) • (b 2 * b 2) := by
    simp only [add_mul, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm c₂ c₁]; module
  have h0' : congOne F ((c₁ • b 1 + c₂ • b 2) * (c₁ • b 1 + c₂ • b 2)) 0 := by
    rw [hsq]
    simpa only [smul_zero, add_zero] using congOne_add (congOne_add
      (congOne_smul (c₁ * c₁) h11) (congOne_smul (c₁ * c₂) (congOne_add h12 h21)))
      (congOne_smul (c₂ * c₂) h22)
  exact congOne_trans (congOne_sq_of_congOne hshift) h0'

private theorem type3_sq_self_unique {F A : Type*} [Field F] (hF : Nat.card F = 2)
    [NonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    {b : Module.Basis (Fin 3) F A} (h : IsCharTwoDimThreeType3 b) :
    ∀ x y : A,
      x ∉ Submodule.span F {(1 : A)} → congOne F (x * x) x →
      y ∉ Submodule.span F {(1 : A)} → congOne F (y * y) y →
      congOne F x y := by
  have : CharP F 2 := charP_two_of_card_eq_two hF
  rcases h with ⟨hb0, h11, h22, h12, h21⟩
  have hchar : ∀ z : A, z ∉ Submodule.span F {(1 : A)} → congOne F (z * z) z →
      congOne F z (b 2) := by
    intro z hzNot hzSq
    have hz := b.sum_repr z; rw [Fin.sum_univ_three, hb0] at hz
    let c₀ := b.repr z 0; let c₁ := b.repr z 1; let c₂ := b.repr z 2
    have hz_shift : congOne F z (c₁ • b 1 + c₂ • b 2) := by
      change c₀ • (1 : A) + c₁ • b 1 + c₂ • b 2 = z at hz
      rw [← hz, add_assoc]; exact congOne_smul_one_add c₀ _
    have hsq' := (congOne_sq_self_congr hz_shift).mp hzSq
    rcases eq_zero_or_one_of_card_eq_two hF c₁ with hc1 | hc1 <;>
    rcases eq_zero_or_one_of_card_eq_two hF c₂ with hc2 | hc2
    · exfalso; apply hzNot; rw [← hz]
      change c₀ • (1 : A) + c₁ • b 1 + c₂ • b 2 ∈ Submodule.span F {(1 : A)}
      rw [hc1, hc2, zero_smul, zero_smul, add_zero, add_zero]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [hc1, hc2, zero_smul, one_smul, zero_add] at hz_shift; exact hz_shift
    · exfalso; rw [hc1, hc2, one_smul, zero_smul, add_zero] at hsq'
      exact not_congOne_zero_of_basis_ne b hb0 (by decide) (congOne_trans (congOne_symm hsq') h11)
    · exfalso; rw [hc1, hc2, one_smul, one_smul] at hsq'
      have hsum2 : (0 : A) + 0 + b 2 + b 2 = 0 := by
        rw [zero_add, zero_add]; exact add_self_eq_zero_of_charTwo (F := F) (b 2)
      have h0 := congOne_trans (congOne_symm hsq') (hsum2 ▸ congOne_add_sq h11 h12 h21 h22)
      have hrepr := (congOne_iff_repr_eq b hb0).mp h0 1 (by decide)
      simp [map_add, b.repr_self] at hrepr
  exact fun x y hx1 hx2 hy1 hy2 ↦
    congOne_trans (hchar x hx1 hx2) (congOne_symm (hchar y hy1 hy2))

/-- **Mutual exclusivity of the four `3`-dimensional types over the two-element field**: no
`3`-dimensional algebra over `F` with `|F| = 2` can admit bases of two distinct normal-form
types. -/
theorem theorem4_2_types_mutually_exclusive {F A : Type*} [Field F] (hF : Nat.card F = 2)
    [NonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] :
    (¬ ((∃ b₁ : Module.Basis (Fin 3) F A, IsCharTwoDimThreeType1 b₁) ∧
        (∃ b₂ : Module.Basis (Fin 3) F A, IsCharTwoDimThreeType2 b₂))) ∧
    (¬ ((∃ b₁ : Module.Basis (Fin 3) F A, IsCharTwoDimThreeType1 b₁) ∧
        (∃ b₂ : Module.Basis (Fin 3) F A, IsCharTwoDimThreeType3 b₂))) ∧
    (¬ ((∃ b₁ : Module.Basis (Fin 3) F A, IsCharTwoDimThreeType1 b₁) ∧
        (∃ b₂ : Module.Basis (Fin 3) F A, IsCharTwoDimThreeType4 b₂))) ∧
    (¬ ((∃ b₁ : Module.Basis (Fin 3) F A, IsCharTwoDimThreeType2 b₁) ∧
        (∃ b₂ : Module.Basis (Fin 3) F A, IsCharTwoDimThreeType3 b₂))) ∧
    (¬ ((∃ b₁ : Module.Basis (Fin 3) F A, IsCharTwoDimThreeType2 b₁) ∧
        (∃ b₂ : Module.Basis (Fin 3) F A, IsCharTwoDimThreeType4 b₂))) ∧
    (¬ ((∃ b₁ : Module.Basis (Fin 3) F A, IsCharTwoDimThreeType3 b₁) ∧
        (∃ b₂ : Module.Basis (Fin 3) F A, IsCharTwoDimThreeType4 b₂))) := by
  have : CharP F 2 := charP_two_of_card_eq_two hF
  have hnot1 : ∀ {b : Module.Basis (Fin 3) F A} {x : A},
      IsCharTwoDimThreeType1 b → x ∉ Submodule.span F {(1 : A)} → ¬ congOne F (x * x) x := by
    intro b x h1 hx hsq
    exact hx (by simpa [congOne_iff] using
      congOne_trans (congOne_symm hsq) (type1_forall_sq_congOne_zero h1 x))
  have h2_all : ∀ {b : Module.Basis (Fin 3) F A}, IsCharTwoDimThreeType2 b →
      ∀ x : A, x ∉ Submodule.span F {(1 : A)} → congOne F (x * x) x := by
    intro b ⟨hb0, h11, h22, h12, h21⟩ x hx
    have hxrep := b.sum_repr x; rw [Fin.sum_univ_three, hb0] at hxrep
    let c₀ := b.repr x 0; let c₁ := b.repr x 1; let c₂ := b.repr x 2
    have hshift : congOne F x (c₁ • b 1 + c₂ • b 2) := by
      change c₀ • (1 : A) + c₁ • b 1 + c₂ • b 2 = x at hxrep
      rw [← hxrep, add_assoc]; exact congOne_smul_one_add c₀ _
    rw [congOne_sq_self_congr hshift]
    rcases eq_zero_or_one_of_card_eq_two hF c₁ with hc1 | hc1 <;>
    rcases eq_zero_or_one_of_card_eq_two hF c₂ with hc2 | hc2
    · exfalso; apply hx; rw [← hxrep]
      change c₀ • (1 : A) + c₁ • b 1 + c₂ • b 2 ∈ Submodule.span F {(1 : A)}
      rw [hc1, hc2, zero_smul, zero_smul, add_zero, add_zero]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [hc1, hc2, zero_smul, one_smul, zero_add]; exact h22
    · rw [hc1, hc2, one_smul, zero_smul, add_zero]; exact h11
    · rw [hc1, hc2, one_smul, one_smul]
      simpa only [add_zero] using congOne_add_sq h11 h12 h21 h22
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨b₁, h1⟩, ⟨b₂, h2⟩⟩
    exact hnot1 h1 (not_mem_span_one_of_basis_ne b₂ h2.1 (by decide)) h2.2.1
  · rintro ⟨⟨b₁, h1⟩, ⟨b₂, h3⟩⟩
    exact hnot1 h1 (not_mem_span_one_of_basis_ne b₂ h3.1 (by decide)) h3.2.2.1
  · rintro ⟨⟨b₁, h1⟩, ⟨b₂, h4⟩⟩
    exact hnot1 h1 (not_mem_span_one_of_basis_ne b₂ h4.1 (by decide)) h4.2.2.1
  · rintro ⟨⟨b₁, h2⟩, ⟨b₂, h3⟩⟩
    exact not_congOne_zero_of_basis_ne b₂ h3.1 (by decide)
      (congOne_trans (congOne_symm (h2_all h2 _ (not_mem_span_one_of_basis_ne b₂ h3.1 (by decide))))
        h3.2.1)
  · rintro ⟨⟨b₁, h2⟩, ⟨b₂, h4⟩⟩
    exact not_congOne_zero_of_basis_ne b₂ h4.1 (by decide)
      (congOne_trans (congOne_symm (h2_all h2 _ (not_mem_span_one_of_basis_ne b₂ h4.1 (by decide))))
        h4.2.1)
  · rintro ⟨⟨b₁, h3⟩, ⟨b₂, h4⟩⟩
    rcases h4 with ⟨hb0, h11, h22, h12, h21⟩
    have hsum_not : b₂ 1 + b₂ 2 ∉ Submodule.span F {(1 : A)} := fun hmem ↦ by
      have h0 : congOne F (b₂ 1 + b₂ 2) 0 := (congOne_iff F _ _).mpr (by simpa using hmem)
      have hrepr := (congOne_iff_repr_eq b₂ hb0).mp h0 1 (by decide)
      simp [map_add, b₂.repr_self] at hrepr
    have hsum_sq : congOne F ((b₂ 1 + b₂ 2) * (b₂ 1 + b₂ 2)) (b₂ 1 + b₂ 2) := by
      simpa only [zero_add] using congOne_add_sq h11 h12 h21 h22
    have hcong := type3_sq_self_unique hF h3 (b₂ 2) (b₂ 1 + b₂ 2)
      (not_mem_span_one_of_basis_ne b₂ hb0 (by decide)) h22 hsum_not hsum_sq
    exact not_congOne_zero_of_basis_ne b₂ hb0 (by decide : (1 : Fin 3) ≠ 0)
      (by simpa using congOne_symm (congOne_sub hcong (congOne_refl (b₂ 2))))

/-- The product algebra `ZMod 2 × ZMod 2 × ZMod 2` admits a basis satisfying
`IsCharTwoDimThreeType2`. -/
theorem remark_zmod2_prod_is_type2 :
    ∃ b : Module.Basis (Fin 3) (ZMod 2) (ZMod 2 × ZMod 2 × ZMod 2),
      IsCharTwoDimThreeType2 b := by
  let v : Fin 3 → ZMod 2 × ZMod 2 × ZMod 2 :=
    ![((1 : ZMod 2), (1 : ZMod 2), (1 : ZMod 2)), (1, 0, 0), (0, 1, 0)]
  have hli : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_three] at hc
    have h0 : c 0 = 0 := by simpa [v] using congrArg (fun p : ZMod 2 × ZMod 2 × ZMod 2 ↦ p.2.2) hc
    have h1 : c 1 = 0 := by simpa [v, h0] using congrArg (fun p : ZMod 2 × ZMod 2 × ZMod 2 ↦ p.1) hc
    have h2 : c 2 = 0 := by
      simpa [v, h0] using congrArg (fun p : ZMod 2 × ZMod 2 × ZMod 2 ↦ p.2.1) hc
    intro i; fin_cases i <;> assumption
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [Module.finrank_prod])
  have hb0 : b 0 = 1 := by simp [b, v]
  have hb1 : b 1 = ((1 : ZMod 2), (0 : ZMod 2), (0 : ZMod 2)) := by simp [b, v]
  have hb2 : b 2 = ((0 : ZMod 2), (1 : ZMod 2), (0 : ZMod 2)) := by simp [b, v]
  refine ⟨b, hb0, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [hb1, hb2, Prod.mk_mul_mk, mul_one, mul_zero]
      exact congOne_refl _

end CardTwoDimThree

/-! ### 5. Classification of `3`-dimensional length-one algebras over proper extensions of `𝔽₂` -/

section ProperDimThree

/-- **Classification of `3`-dimensional length-one algebras over proper extensions of `𝔽₂`**:
over a field `F` of characteristic `2` with `|F| > 2`, a `3`-dimensional unital algebra has
length `1` if and only if it admits a basis `{1, b 1, b 2}` with `b 1^2 ≡ δ₂ b 1`,
`b 2^2 ≡ δ₃ b 2` (`δ₂, δ₃ ∈ {0, 1}`), `b 1 * b 2 ≡ β₂ b 1 + β₃* b 2`,
`b 2 * b 1 ≡ β₃ b 2 + β₂* b 1`, and `β₂ + β₂* + δ₃ = 0 = β₃ + β₃* + δ₂`. -/
theorem theorem4_3 {F A : Type*} [Field F] [CharP F 2]
    (hF : 2 < Nat.card F ∨ Infinite F)
    [NonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    [FiniteDimensional F A] (hdim : Module.finrank F A = 3) :
    NonAssocAlgebra.algLength F A = 1 ↔
      ∃ (b : Module.Basis (Fin 3) F A) (δ₂ δ₃ β₂ β₂s β₃ β₃s : F),
        b 0 = 1 ∧ (δ₂ = 0 ∨ δ₂ = 1) ∧ (δ₃ = 0 ∨ δ₃ = 1) ∧
        congOne F (b 1 * b 1) (δ₂ • b 1) ∧
        congOne F (b 2 * b 2) (δ₃ • b 2) ∧
        congOne F (b 1 * b 2) (β₂ • b 1 + β₃s • b 2) ∧
        congOne F (b 2 * b 1) (β₃ • b 2 + β₂s • b 1) ∧
        β₂ + β₂s + δ₃ = 0 ∧ β₃ + β₃s + δ₂ = 0 := by
  classical
  constructor
  · intro hlen
    rcases exists_basis_fin_zero_eq_one hdim with ⟨b₀, hb0⟩
    rcases lemma4_1 hb0 hlen with ⟨γ₂, γ₃, _, _, _, _, h11₀, h22₀, _, _, _⟩
    let u : Fin 3 → F := ![1, if γ₂ = 0 then 1 else γ₂⁻¹, if γ₃ = 0 then 1 else γ₃⁻¹]
    have hu : ∀ i : Fin 3, u i ≠ 0 := fun i ↦ by
      fin_cases i
      · exact one_ne_zero
      · dsimp [u]; split_ifs with h <;> simp [h]
      · dsimp [u]; split_ifs with h <;> simp [h]
    let b := basisScaleOne b₀ u hu
    have ha0 : b 0 = 1 := by simp [b, basisScaleOne_apply, u, hb0]
    let δ₂ : F := if γ₂ = 0 then 0 else 1
    let δ₃ : F := if γ₃ = 0 then 0 else 1
    have hδ2 : δ₂ = 0 ∨ δ₂ = 1 := by dsimp [δ₂]; split_ifs <;> simp
    have hδ3 : δ₃ = 0 ∨ δ₃ = 1 := by dsimp [δ₃]; split_ifs <;> simp
    have h11 : congOne F (b 1 * b 1) (δ₂ • b 1) := by
      have hb1 : b 1 = u 1 • b₀ 1 := basisScaleOne_apply b₀ u hu 1
      by_cases h0 : γ₂ = 0
      · simp only [δ₂, h0, ↓reduceIte, zero_smul, hb1, u, Matrix.cons_val_one]
        simpa [h0] using h11₀
      · simp only [δ₂, h0, ↓reduceIte, one_smul]
        rw [hb1]; simp only [u, Matrix.cons_val_one, h0, ↓reduceIte, smul_mul_assoc,
          mul_smul_comm, smul_smul]
        simpa [smul_smul, mul_assoc, inv_mul_cancel₀ h0] using congOne_smul (γ₂⁻¹ * γ₂⁻¹) h11₀
    have h22 : congOne F (b 2 * b 2) (δ₃ • b 2) := by
      have hb2 : b 2 = u 2 • b₀ 2 := basisScaleOne_apply b₀ u hu 2
      by_cases h0 : γ₃ = 0
      · simp only [δ₃, h0, ↓reduceIte, zero_smul, hb2, u, Matrix.cons_val_two]
        simpa [h0] using h22₀
      · simp only [δ₃, h0, ↓reduceIte, one_smul]
        rw [hb2]; simp only [u, Matrix.cons_val_two, h0, ↓reduceIte, smul_mul_assoc,
          mul_smul_comm, smul_smul]
        simpa [smul_smul, mul_assoc, inv_mul_cancel₀ h0] using congOne_smul (γ₃⁻¹ * γ₃⁻¹) h22₀
    have hmul := NonAssocAlgebra.algLength_le_one_iff_forall_mul_mem_span.mp hlen.le
    have hsq := NonAssocAlgebra.sq_mem_span_of_algLength_le_one hlen.le
    rcases mem_span_one_pair_iff_congOne.mp (hmul (b 1) (b 2)) with ⟨β₂, β₃s, h12⟩
    rcases mem_span_one_pair_iff_congOne.mp (hmul (b 2) (b 1)) with ⟨β₃, β₂s, h21⟩
    have hquad : ∀ lam : F, lam * (β₃ + β₃s + δ₂) = (lam * lam) * (β₂ + β₂s + δ₃) := by
      intro lam
      rcases mem_span_one_single_iff_congOne.mp (hsq (b 1 + lam • b 2)) with ⟨μ, hμ⟩
      have hexp : (b 1 + lam • b 2) * (b 1 + lam • b 2) =
          b 1 * b 1 + lam • (b 1 * b 2 + b 2 * b 1) + (lam * lam) • (b 2 * b 2) := by
        simp only [add_mul, mul_add, smul_add]
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; abel
      have hrhs : congOne F ((b 1 + lam • b 2) * (b 1 + lam • b 2))
          ((δ₂ + lam * (β₂ + β₂s)) • b 1 + (lam * (β₃s + β₃) + lam * lam * δ₃) • b 2) := by
        rw [hexp]
        have hadd := congOne_add (congOne_add h11 (congOne_smul lam (congOne_add h12 h21)))
          (congOne_smul (lam * lam) h22)
        have heq : δ₂ • b 1 + lam • (β₂ • b 1 + β₃s • b 2 + (β₃ • b 2 + β₂s • b 1)) +
            (lam * lam) • (δ₃ • b 2) =
            (δ₂ + lam * (β₂ + β₂s)) • b 1 + (lam * (β₃s + β₃) + lam * lam * δ₃) • b 2 := by
          module
        exact heq ▸ hadd
      have hrepr := (congOne_iff_repr_eq b ha0).mp (congOne_trans (congOne_symm hμ) hrhs)
      have hc1 : μ = δ₂ + lam * (β₂ + β₂s) := by
        simpa [map_add, map_smul, b.repr_self] using hrepr 1 (by decide)
      have hc2 : μ * lam = lam * (β₃s + β₃) + lam * lam * δ₃ := by
        simpa [map_add, map_smul, b.repr_self, mul_comm lam μ] using hrepr 2 (by decide)
      have hbal : (δ₂ + lam * (β₂ + β₂s)) * lam = lam * (β₃s + β₃) + lam * lam * δ₃ := hc1 ▸ hc2
      have hdiff : lam * (β₃ + β₃s + δ₂) + (lam * lam) * (β₂ + β₂s + δ₃) = 0 := by
        calc lam * (β₃ + β₃s + δ₂) + (lam * lam) * (β₂ + β₂s + δ₃)
            = (δ₂ + lam * (β₂ + β₂s)) * lam + (lam * (β₃s + β₃) + lam * lam * δ₃) := by ring
          _ = 0 := by rw [hbal, add_self_eq_zero_of_charTwo (F := F) _]
      exact (eq_iff_add_eq_zero_of_charTwo F).mpr hdiff
    have h1eq : β₃ + β₃s + δ₂ = β₂ + β₂s + δ₃ := by simpa using hquad 1
    rcases exists_ne_zero_ne_one hF with ⟨c, hc0, hc1⟩
    have hceq := hquad c; rw [h1eq] at hceq
    have hfac : (c * (c + 1)) * (β₂ + β₂s + δ₃) = 0 := by
      have hsum := (eq_iff_add_eq_zero_of_charTwo F).mp hceq
      calc _ = c * (β₂ + β₂s + δ₃) + (c * c) * (β₂ + β₂s + δ₃) := by ring
        _ = 0 := hsum
    have hβ2 : β₂ + β₂s + δ₃ = 0 := (mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero hc0 fun h ↦ hc1 ((eq_iff_add_eq_zero_of_charTwo F).mpr h))
    exact ⟨b, δ₂, δ₃, β₂, β₂s, β₃, β₃s, ha0, hδ2, hδ3, h11, h22, h12, h21, hβ2, h1eq.trans hβ2⟩
  · rintro ⟨b, δ₂, δ₃, β₂, β₂s, β₃, β₃s, hb0, _, _, h11, h22, h12, h21, hrel1, hrel2⟩
    refine algLength_eq_one_of_dimThree_sq hb0 fun u₁ u₂ ↦ ⟨u₁ * δ₂ + u₂ * δ₃, ?_⟩
    have hβ2_eq : β₂ + β₂s = δ₃ :=
      (eq_iff_add_eq_zero_of_charTwo F).mpr (by linear_combination hrel1)
    have hβ3_eq : β₃ + β₃s = δ₂ :=
      (eq_iff_add_eq_zero_of_charTwo F).mpr (by linear_combination hrel2)
    have hexp : (u₁ • b 1 + u₂ • b 2) * (u₁ • b 1 + u₂ • b 2) =
        (u₁ * u₁) • (b 1 * b 1) + (u₁ * u₂) • (b 1 * b 2 + b 2 * b 1) +
          (u₂ * u₂) • (b 2 * b 2) := by
      simp only [add_mul, mul_add]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm u₂ u₁]; module
    rw [hexp]
    have hadd := congOne_add (congOne_add (congOne_smul (u₁ * u₁) h11)
      (congOne_smul (u₁ * u₂) (congOne_add h12 h21))) (congOne_smul (u₂ * u₂) h22)
    have heq : (u₁ * u₁) • (δ₂ • b 1) +
        (u₁ * u₂) • (β₂ • b 1 + β₃s • b 2 + (β₃ • b 2 + β₂s • b 1)) +
        (u₂ * u₂) • (δ₃ • b 2) = (u₁ * δ₂ + u₂ * δ₃) • (u₁ • b 1 + u₂ • b 2) := by
      calc _ = (u₁ * u₁ * δ₂ + u₁ * u₂ * (β₂ + β₂s)) • b 1 +
              (u₁ * u₂ * (β₃ + β₃s) + u₂ * u₂ * δ₃) • b 2 := by module
        _ = (u₁ * u₁ * δ₂ + u₁ * u₂ * δ₃) • b 1 +
              (u₁ * u₂ * δ₂ + u₂ * u₂ * δ₃) • b 2 := by rw [hβ2_eq, hβ3_eq]
        _ = _ := by module
    exact heq ▸ hadd

end ProperDimThree

/-! ### 6. Repaired classification in dimension `3` over proper extensions of `𝔽₂` -/

section ProperDimThreeCor

/-- Second normal form for a `3`-dimensional length-one algebra over a proper extension of `𝔽₂`:
`b 0 = 1` and `b 1^2 ≡ b 1`, `b 2^2 ≡ b 2`, `b 1 * b 2 ≡ b 2`, `b 2 * b 1 ≡ b 1`. -/
@[expose]
def IsCharTwoProperDimThreeType2 {F A : Type*} [CommSemiring F] [NonAssocRing A] [Module F A]
    (b : Module.Basis (Fin 3) F A) : Prop :=
  b 0 = 1 ∧ congOne F (b 1 * b 1) (b 1) ∧ congOne F (b 2 * b 2) (b 2) ∧
    congOne F (b 1 * b 2) (b 2) ∧ congOne F (b 2 * b 1) (b 1)

/-- Definitional unfolding of `IsCharTwoProperDimThreeType2`. -/
theorem isCharTwoProperDimThreeType2_def {F A : Type*} [CommSemiring F] [NonAssocRing A]
    [Module F A] (b : Module.Basis (Fin 3) F A) :
    IsCharTwoProperDimThreeType2 b =
      (b 0 = 1 ∧ congOne F (b 1 * b 1) (b 1) ∧ congOne F (b 2 * b 2) (b 2) ∧
        congOne F (b 1 * b 2) (b 2) ∧ congOne F (b 2 * b 1) (b 1)) := rfl

/-- Characterization of `IsCharTwoProperDimThreeType2`. -/
@[simp, grind =]
theorem isCharTwoProperDimThreeType2_iff {F A : Type*} [CommSemiring F] [NonAssocRing A]
    [Module F A] (b : Module.Basis (Fin 3) F A) :
    IsCharTwoProperDimThreeType2 b ↔
      b 0 = 1 ∧ congOne F (b 1 * b 1) (b 1) ∧ congOne F (b 2 * b 2) (b 2) ∧
        congOne F (b 1 * b 2) (b 2) ∧ congOne F (b 2 * b 1) (b 1) := Iff.rfl

/-- **Repaired normal-form classification over proper extensions of `𝔽₂`**: over a proper
extension `F` of `𝔽₂`, a `3`-dimensional unital algebra has length `1` if and only if it admits
a basis of type `IsCharTwoDimThreeType1` or `IsCharTwoProperDimThreeType2`. -/
theorem corollary4_5_repaired {F A : Type*} [Field F] [CharP F 2]
    (hF : 2 < Nat.card F ∨ Infinite F)
    [NonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    [FiniteDimensional F A] (hdim : Module.finrank F A = 3) :
    NonAssocAlgebra.algLength F A = 1 ↔
      ∃ b : Module.Basis (Fin 3) F A,
        IsCharTwoDimThreeType1 b ∨ IsCharTwoProperDimThreeType2 b := by
  have htype4_to_2 : ∀ {c : Module.Basis (Fin 3) F A}, IsCharTwoDimThreeType4 c →
      ∃ b : Module.Basis (Fin 3) F A, IsCharTwoProperDimThreeType2 b := by
    intro c ⟨hc0, hc11, hc22, hc12, hc21⟩
    rcases exists_ne_zero_ne_one hF with ⟨k, _, hk1⟩
    have hk1' : (1 : F) + k ≠ 0 := fun h ↦ hk1 ((eq_iff_add_eq_zero_of_charTwo F).mpr h).symm
    have hmul_c : c 1 = (1 + k)⁻¹ • ((c 1 + c 2) - (k • c 1 + c 2)) := Eq.symm (calc
      (1 + k)⁻¹ • ((c 1 + c 2) - (k • c 1 + c 2))
          = (1 + k)⁻¹ • ((1 + (-k)) • c 1) := by module
        _ = (1 + k)⁻¹ • ((1 + k) • c 1) := by
            rw [show (-k : F) = k from (eq_iff_add_eq_zero_of_charTwo F).mpr (neg_add_cancel k)]
        _ = c 1 := by rw [smul_smul, inv_mul_cancel₀ hk1', one_smul])
    let S : Submodule F A :=
      Submodule.span F ({1, c 1 + c 2, k • c 1 + c 2} : Set A)
    have hu1 : c 1 + c 2 ∈ S := Submodule.subset_span (by simp)
    have hu2 : k • c 1 + c 2 ∈ S := Submodule.subset_span (by simp)
    have hb1_mem : c 1 ∈ S := by
      rw [hmul_c]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hu1 hu2)
    have hb2_mem : c 2 ∈ S := by
      rw [show c 2 = (c 1 + c 2) - c 1 by abel]; exact Submodule.sub_mem _ hu1 hb1_mem
    let b := basisFinThreeOfSpan c hc0 (c 1 + c 2) (k • c 1 + c 2) hb1_mem hb2_mem
    have hb0 := basisFinThreeOfSpan_zero c hc0 (c 1 + c 2) (k • c 1 + c 2)
      (hb1 := hb1_mem) (hb2 := hb2_mem)
    have hb1 := basisFinThreeOfSpan_one c hc0 (c 1 + c 2) (k • c 1 + c 2)
      (hb1 := hb1_mem) (hb2 := hb2_mem)
    have hb2 := basisFinThreeOfSpan_two c hc0 (c 1 + c 2) (k • c 1 + c 2)
      (hb1 := hb1_mem) (hb2 := hb2_mem)
    have hmul_gen : ∀ r s : F,
        congOne F ((r • c 1 + c 2) * (s • c 1 + c 2)) (s • c 1 + c 2) := fun r s ↦ by
      have hexp : (r • c 1 + c 2) * (s • c 1 + c 2) =
          (r * s) • (c 1 * c 1) + r • (c 1 * c 2) + s • (c 2 * c 1) + c 2 * c 2 := by
        simp only [add_mul, mul_add]
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm s r]; abel
      rw [hexp]
      simpa [smul_zero, zero_add] using congOne_add (congOne_add
        (congOne_add (congOne_smul (r * s) hc11) (congOne_smul r hc12))
        (congOne_smul s hc21)) hc22
    refine ⟨b, hb0, ?_, ?_, ?_, ?_⟩
    · rw [hb1]; simpa using hmul_gen 1 1
    · rw [hb2]; exact hmul_gen k k
    · rw [hb1, hb2]; simpa using hmul_gen 1 k
    · rw [hb2, hb1]; simpa using hmul_gen k 1
  constructor
  · intro hlen
    rcases (theorem4_3 hF hdim).mp hlen with
      ⟨b, δ₂, δ₃, β₂, β₂s, β₃, β₃s, hb0, hδ2, hδ3, h11, h22, h12, h21, hrel1, hrel2⟩
    rcases shift_basis_charTwo_mul b hb0 δ₂ δ₃ β₂ β₂s β₃ β₃s β₃ β₂ hδ2 hδ3
      h11 h22 h12 h21 with ⟨ha0, ha11, ha22, ha12, ha21⟩
    rcases hδ2 with rfl | rfl <;> rcases hδ3 with rfl | rfl
    · have hs1' : β₂s + β₂ = 0 := by linear_combination hrel1
      have hs2' : β₃s + β₃ = 0 := by linear_combination hrel2
      exact ⟨_, Or.inl ⟨ha0, by simpa using ha11, by simpa using ha22,
        by simpa [add_self_eq_zero_of_charTwo (F := F) β₂, hs2'] using ha12,
        by simpa [add_self_eq_zero_of_charTwo (F := F) β₃, hs1'] using ha21⟩⟩
    · have hs1 : β₂s + β₂ = 1 := by
        rw [add_comm]; exact (eq_iff_add_eq_zero_of_charTwo F).mpr (by linear_combination hrel1)
      have hs2 : β₃s + β₃ = 0 := by rw [add_comm]; simpa using hrel2
      have h4 : IsCharTwoDimThreeType4 _ := ⟨ha0, by simpa using ha11, by simpa using ha22,
        by simpa [add_self_eq_zero_of_charTwo (F := F) β₂, hs2] using ha12,
        by simpa [add_self_eq_zero_of_charTwo (F := F) β₃, hs1] using ha21⟩
      rcases htype4_to_2 h4 with ⟨b', hb'⟩; exact ⟨b', Or.inr hb'⟩
    · let c := basisFinThreeOfSpan b hb0 (b 2) (b 1)
        (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
      have hc0 := basisFinThreeOfSpan_zero b hb0 (b 2) (b 1)
        (hb1 := Submodule.subset_span (by simp)) (hb2 := Submodule.subset_span (by simp))
      have hc1 := basisFinThreeOfSpan_one b hb0 (b 2) (b 1)
        (hb1 := Submodule.subset_span (by simp)) (hb2 := Submodule.subset_span (by simp))
      have hc2 := basisFinThreeOfSpan_two b hb0 (b 2) (b 1)
        (hb1 := Submodule.subset_span (by simp)) (hb2 := Submodule.subset_span (by simp))
      rcases shift_basis_charTwo_mul c hc0 0 1 β₃ β₃s β₂ β₂s β₂ β₃ (Or.inl rfl) (Or.inr rfl)
        (by rw [hc1]; simpa using h22) (by rw [hc2]; simpa using h11)
        (by rw [hc1, hc2]; simpa using h21) (by rw [hc1, hc2]; simpa using h12) with
        ⟨ha0', ha11', ha22', ha12', ha21'⟩
      have hs1 : β₂s + β₂ = 0 := by rw [add_comm]; simpa using hrel1
      have hs2 : β₃s + β₃ = 1 := by
        rw [add_comm]; exact (eq_iff_add_eq_zero_of_charTwo F).mpr (by linear_combination hrel2)
      have h4 : IsCharTwoDimThreeType4 _ := ⟨ha0', by simpa using ha11', by simpa using ha22',
        by simpa [add_self_eq_zero_of_charTwo (F := F) β₃, hs1] using ha12',
        by simpa [add_self_eq_zero_of_charTwo (F := F) β₂, hs2] using ha21'⟩
      rcases htype4_to_2 h4 with ⟨b', hb'⟩; exact ⟨b', Or.inr hb'⟩
    · have hs1 : β₂s + β₂ = 1 := by
        rw [add_comm]; exact (eq_iff_add_eq_zero_of_charTwo F).mpr (by linear_combination hrel1)
      have hs2 : β₃s + β₃ = 1 := by
        rw [add_comm]; exact (eq_iff_add_eq_zero_of_charTwo F).mpr (by linear_combination hrel2)
      exact ⟨_, Or.inr ⟨ha0, by simpa using ha11, by simpa using ha22,
        by simpa [add_self_eq_zero_of_charTwo (F := F) β₂, hs2] using ha12,
        by simpa [add_self_eq_zero_of_charTwo (F := F) β₃, hs1] using ha21⟩⟩
  · rintro ⟨b, ⟨hb0, h11, h22, h12, h21⟩ | ⟨hb0, h11, h22, h12, h21⟩⟩
    · exact (theorem4_3 hF hdim).mpr ⟨b, 0, 0, 0, 0, 0, 0, hb0, Or.inl rfl, Or.inl rfl,
        by simpa using h11, by simpa using h22, by simpa using h12, by simpa using h21,
        by simp, by simp⟩
    · exact (theorem4_3 hF hdim).mpr ⟨b, 1, 1, 0, 1, 0, 1, hb0, Or.inr rfl, Or.inr rfl,
        by simpa using h11, by simpa using h22, by simpa using h12, by simpa using h21,
        by simpa using add_self_eq_zero_of_charTwo (F := F) (1 : F),
        by simpa using add_self_eq_zero_of_charTwo (F := F) (1 : F)⟩

/-- Mutual exclusivity of the two normal forms in `corollary4_5_repaired`. -/
theorem corollary4_5_types_disjoint {F A : Type*} [Field F] [CharP F 2]
    [NonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] :
    ¬ ((∃ b₁ : Module.Basis (Fin 3) F A, IsCharTwoDimThreeType1 b₁) ∧
       (∃ b₂ : Module.Basis (Fin 3) F A, IsCharTwoProperDimThreeType2 b₂)) := by
  rintro ⟨⟨_, h1⟩, ⟨b₂, hb20, h11, _, _, _⟩⟩
  exact not_congOne_zero_of_basis_ne b₂ hb20 (by decide : (1 : Fin 3) ≠ 0)
    (congOne_trans (congOne_symm h11) (type1_forall_sq_congOne_zero h1 (b₂ 1)))

/-- Counterexample showing that the asymmetric normal form `IsCharTwoDimThreeType3` never has
algebra length `1` over a proper extension of `𝔽₂`. -/
theorem not_algLength_eq_one_of_type3_proper_ext {F A : Type*} [Field F] [CharP F 2]
    (hF : 2 < Nat.card F ∨ Infinite F)
    [NonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    {b : Module.Basis (Fin 3) F A} (h3 : IsCharTwoDimThreeType3 b) :
    NonAssocAlgebra.algLength F A ≠ 1 := by
  have hfd : FiniteDimensional F A := Module.Finite.of_basis b
  intro hlen; rcases h3 with ⟨hb0, h11, h22, h12, h21⟩
  rcases exists_ne_zero_ne_one hF with ⟨k, hk0, hk1⟩
  rcases mem_span_one_single_iff_congOne.mp
    (NonAssocAlgebra.sq_mem_span_of_algLength_le_one hlen.le (b 1 + k • b 2)) with ⟨μ, hμ⟩
  have hexp : (b 1 + k • b 2) * (b 1 + k • b 2) =
      b 1 * b 1 + k • (b 1 * b 2 + b 2 * b 1) + (k * k) • (b 2 * b 2) := by
    simp only [add_mul, mul_add, smul_add]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; abel
  have h0 : congOne F (μ • (b 1 + k • b 2)) ((k + k * k) • b 2) := by
    refine congOne_trans (congOne_symm hμ) ?_
    rw [hexp]
    have hadd := congOne_add (congOne_add h11 (congOne_smul k (congOne_add h12 h21)))
      (congOne_smul (k * k) h22)
    have heq : 0 + k • ((0 : A) + b 2) + (k * k) • b 2 = (k + k * k) • b 2 := by module
    exact heq ▸ hadd
  have hrepr := (congOne_iff_repr_eq b hb0).mp h0
  have hμ0 : μ = 0 := by simpa [map_add, map_smul, b.repr_self] using hrepr 1 (by decide)
  have hk2 : μ * k = k + k * k := by
    simpa [map_add, map_smul, b.repr_self] using hrepr 2 (by decide)
  rw [hμ0, zero_mul] at hk2
  exact (mul_eq_zero.mp (by linear_combination -hk2 : k * (1 + k) = 0)).elim hk0
    fun h ↦ hk1 ((eq_iff_add_eq_zero_of_charTwo F).mpr h).symm

end ProperDimThreeCor

end Papers.arxiv_2108_04109
