module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mafoya Landry Dassoundo, Sergei Silvestrov,
   "Nearly associative and nearly Hom-associative algebras and bialgebras", arXiv:2101.12377,
   https://arxiv.org/abs/2101.12377. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2101_12377.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open scoped NonUnitalAlgEquiv

/-!
# Classification of Two-Dimensional Nearly Associative Algebras

Formalization under standard Lean axioms of Section 3 (`\label{section2}`) of
Mafoya Landry Dassoundo and Sergei Silvestrov, *Nearly associative and nearly Hom-associative
algebras and bialgebras* (`arXiv:2101.12377`).

We formalize the eight-identity basis characterization of two-dimensional nearly associative
algebras, the sixteen-equation coordinate system and reduced polynomial system on
`TwoDimAlgebra.StructMatrix`, the theorem that every two-dimensional nearly associative algebra
over a field of characteristic different from `2` is both commutative and associative, the three
canonical structure-constants families (`classFamily1`, `classFamily2`, `classFamily3OfRoot`, and
`classFamily3Real`), and the full isomorphism classification of two-dimensional nearly associative
algebras over fields of characteristic different from `2` and over `ℝ`.

## Main declarations

- `isNearlyAssociative_iff_two_dim_basis`, `isNearlyAssociative_structMatrix_iff`,
  `isNearlyAssociative_structMatrix_iff_reduced`
- `comm_of_structMatrix_nearlyAssociative`, `assoc_of_structMatrix_nearlyAssociative`,
  `comm_and_assoc_of_two_dim_nearlyAssociative`
- `classFamily1`, `instIsNearlyAssociativeClassFamily1`, `classFamily2`,
  `instIsNearlyAssociativeClassFamily2`, `classFamily3OfRoot`,
  `isNearlyAssociative_classFamily3OfRoot_iff`, `classFamily3Real`,
  `isNearlyAssociative_classFamily3Real`,
  `not_isNearlyAssociative_classFamily3Real_of_neg_disc`
- `exists_algEquiv_twoDimClassification_field`, `exists_algEquiv_twoDimClassification_real`,
  `exists_algEquiv_twoDimClassification_real_prod`

## Source correspondence

- Section 3 (`\label{section2}`, lines 729–1005 of `main.tex`):
  - Theorem 3.1 (`\label{thm_fond}`, lines 730–744): `isNearlyAssociative_iff_two_dim_basis`,
    `isNearlyAssociative_structMatrix_iff`, `isNearlyAssociative_structMatrix_iff_reduced`.
  - Proof of Theorem 3.2 (lines 757–990): `comm_of_structMatrix_nearlyAssociative`,
    `assoc_of_structMatrix_nearlyAssociative`, `comm_and_assoc_of_two_dim_nearlyAssociative`.
  - Theorem 3.2 (`\label{Thm_Classification_two_dim}`, lines 745–756 and 991–1004):
    `classFamily1`, `classFamily2`, `classFamily3OfRoot`, `classFamily3Real`,
    `instIsNearlyAssociativeClassFamily1`, `instIsNearlyAssociativeClassFamily2`,
    `isNearlyAssociative_classFamily3OfRoot_iff`, `isNearlyAssociative_classFamily3Real`,
    `not_isNearlyAssociative_classFamily3Real_of_neg_disc`,
    `exists_algEquiv_twoDimClassification_field`, `exists_algEquiv_twoDimClassification_real`,
    `exists_algEquiv_twoDimClassification_real_prod`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_12377

/-! ### 1. Basis and coordinate characterizations of two-dimensional nearly associative algebras -/

/-- A non-unital `R`-algebra equipped with a two-element basis `(e 0, e 1)` is nearly associative
if and only if the eight basis-triple identities `e i * (e j * e k) = (e k * e i) * e j` hold. -/
theorem isNearlyAssociative_iff_two_dim_basis {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (e : Module.Basis (Fin 2) R A) :
    IsNearlyAssociative A ↔
      e 0 * (e 0 * e 0) = (e 0 * e 0) * e 0 ∧
      e 0 * (e 0 * e 1) = (e 1 * e 0) * e 0 ∧
      e 0 * (e 1 * e 0) = (e 0 * e 0) * e 1 ∧
      e 1 * (e 0 * e 0) = (e 0 * e 1) * e 0 ∧
      e 0 * (e 1 * e 1) = (e 1 * e 0) * e 1 ∧
      e 1 * (e 0 * e 1) = (e 1 * e 1) * e 0 ∧
      e 1 * (e 1 * e 0) = (e 0 * e 1) * e 1 ∧
      e 1 * (e 1 * e 1) = (e 1 * e 1) * e 1 := by
  rw [isNearlyAssociative_iff_basis e]
  simp only [Fin.forall_fin_two]
  tauto

/-- Coordinate characterization of nearly associativity on `M.Alg` for a structure-constants matrix
`M : TwoDimAlgebra.StructMatrix R`, expressing the sixteen scalar equations for the basis products
`eᵢ * eⱼ = α_{2i+j+1} • e₁ + β_{2i+j+1} • e₂`. -/
theorem isNearlyAssociative_structMatrix_iff {R : Type*} [CommRing R]
    (M : TwoDimAlgebra.StructMatrix R) :
    IsNearlyAssociative M.Alg ↔
      M.α₁ * M.α₁ + M.β₁ * M.α₂ = M.α₁ * M.α₁ + M.β₁ * M.α₃ ∧
      M.α₁ * M.β₁ + M.β₁ * M.β₂ = M.α₁ * M.β₁ + M.β₁ * M.β₃ ∧
      M.α₂ * M.α₁ + M.β₂ * M.α₂ = M.α₃ * M.α₁ + M.β₃ * M.α₃ ∧
      M.α₂ * M.β₁ + M.β₂ * M.β₂ = M.α₃ * M.β₁ + M.β₃ * M.β₃ ∧
      M.α₃ * M.α₁ + M.β₃ * M.α₂ = M.α₁ * M.α₂ + M.β₁ * M.α₄ ∧
      M.α₃ * M.β₁ + M.β₃ * M.β₂ = M.α₁ * M.β₂ + M.β₁ * M.β₄ ∧
      M.α₁ * M.α₃ + M.β₁ * M.α₄ = M.α₂ * M.α₁ + M.β₂ * M.α₃ ∧
      M.α₁ * M.β₃ + M.β₁ * M.β₄ = M.α₂ * M.β₁ + M.β₂ * M.β₃ ∧
      M.α₄ * M.α₁ + M.β₄ * M.α₂ = M.α₃ * M.α₂ + M.β₃ * M.α₄ ∧
      M.α₄ * M.β₁ + M.β₄ * M.β₂ = M.α₃ * M.β₂ + M.β₃ * M.β₄ ∧
      M.α₂ * M.α₃ + M.β₂ * M.α₄ = M.α₄ * M.α₁ + M.β₄ * M.α₃ ∧
      M.α₂ * M.β₃ + M.β₂ * M.β₄ = M.α₄ * M.β₁ + M.β₄ * M.β₃ ∧
      M.α₃ * M.α₃ + M.β₃ * M.α₄ = M.α₂ * M.α₂ + M.β₂ * M.α₄ ∧
      M.α₃ * M.β₃ + M.β₃ * M.β₄ = M.α₂ * M.β₂ + M.β₂ * M.β₄ ∧
      M.α₄ * M.α₃ + M.β₄ * M.α₄ = M.α₄ * M.α₂ + M.β₄ * M.α₄ ∧
      M.α₄ * M.β₃ + M.β₄ * M.β₄ = M.α₄ * M.β₂ + M.β₄ * M.β₄ := by
  rw [isNearlyAssociative_iff_two_dim_basis M.stdBasis]
  simp only [TwoDimAlgebra.StructMatrix.stdBasis_zero, TwoDimAlgebra.StructMatrix.stdBasis_one,
    TwoDimAlgebra.StructMatrix.Alg.ext_iff, TwoDimAlgebra.StructMatrix.mul_fst,
    TwoDimAlgebra.StructMatrix.mul_snd, TwoDimAlgebra.StructMatrix.e₁_fst,
    TwoDimAlgebra.StructMatrix.e₁_snd, TwoDimAlgebra.StructMatrix.e₂_fst,
    TwoDimAlgebra.StructMatrix.e₂_snd]
  refine ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, ⟨h7, h8⟩, ⟨h9, h10⟩, ⟨h11, h12⟩,
      ⟨h13, h14⟩, ⟨h15, h16⟩⟩ ↦ ?_,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ ↦ ?_⟩
  · exact ⟨by linear_combination h1, by linear_combination h2,
      by linear_combination h3, by linear_combination h4,
      by linear_combination h5, by linear_combination h6,
      by linear_combination h7, by linear_combination h8,
      by linear_combination h9, by linear_combination h10,
      by linear_combination h11, by linear_combination h12,
      by linear_combination h13, by linear_combination h14,
      by linear_combination h15, by linear_combination h16⟩
  · exact ⟨⟨by linear_combination h1, by linear_combination h2⟩,
      ⟨by linear_combination h3, by linear_combination h4⟩,
      ⟨by linear_combination h5, by linear_combination h6⟩,
      ⟨by linear_combination h7, by linear_combination h8⟩,
      ⟨by linear_combination h9, by linear_combination h10⟩,
      ⟨by linear_combination h11, by linear_combination h12⟩,
      ⟨by linear_combination h13, by linear_combination h14⟩,
      ⟨by linear_combination h15, by linear_combination h16⟩⟩

/-! ### 2. Commutativity and associativity over fields of characteristic different from `2` -/

/-- Every nearly associative structure-constants algebra `M.Alg` over a field `K` with `2 ≠ 0` has
symmetric mixed basis products `M.α₂ = M.α₃` and `M.β₂ = M.β₃`, and is therefore commutative. -/
theorem comm_of_structMatrix_nearlyAssociative {K : Type*} [Field K] [NeZero (2 : K)]
    (M : TwoDimAlgebra.StructMatrix K) [IsNearlyAssociative M.Alg] :
    ∀ x y : M.Alg, x * y = y * x := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  obtain ⟨h1, h2', _, h4, h5, h6, h7, h8, h9, _, h11, _, h13, _, h15, h16⟩ :=
    (isNearlyAssociative_structMatrix_iff M).mp ‹_›
  have he_bc : M.β₁ * (M.α₂ - M.α₃) = 0 := by linear_combination h1
  have he_fg : M.β₁ * (M.β₂ - M.β₃) = 0 := by linear_combination h2'
  have hd_bc : M.α₄ * (M.α₂ - M.α₃) = 0 := by linear_combination -h15
  have hd_fg : M.α₄ * (M.β₂ - M.β₃) = 0 := by linear_combination -h16
  have hbc_sq : (M.α₂ - M.α₃) * (M.α₂ + M.α₃) = 0 := by linear_combination -h13 - hd_fg
  have hfg_sq : (M.β₂ - M.β₃) * (M.β₂ + M.β₃) = 0 := by linear_combination h4 - he_bc
  have hbc : M.α₂ = M.α₃ := by
    by_contra hne
    have hdiff : M.α₂ - M.α₃ ≠ 0 := sub_ne_zero.mpr hne
    have hsum : M.α₂ + M.α₃ = 0 := (mul_eq_zero.mp hbc_sq).resolve_left hdiff
    have hc : M.α₃ = -M.α₂ := eq_neg_of_add_eq_zero_right hsum
    have hb0 : M.α₂ ≠ 0 := fun hb ↦ hdiff (by rw [hc, hb]; ring)
    have he0 : M.β₁ = 0 := (mul_eq_zero.mp he_bc).resolve_right hdiff
    have hd0 : M.α₄ = 0 := (mul_eq_zero.mp hd_bc).resolve_right hdiff
    have hg : M.β₃ = 2 * M.α₁ := by
      apply mul_right_cancel₀ hb0
      rw [hc, he0, hd0] at h5
      linear_combination h5
    have hf : M.β₂ = 2 * M.α₁ := by
      apply mul_right_cancel₀ hb0
      rw [hc, he0, hd0] at h7
      linear_combination h7
    have ha2 : 2 * M.α₁ ^ 2 = 0 := by
      rw [he0, hf, hg] at h6
      linear_combination h6
    have ha0 : M.α₁ = 0 := pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp ha2).resolve_left h2)
    have hf0 : M.β₂ = 0 := by rw [hf, ha0, mul_zero]
    have hg0 : M.β₃ = 0 := by rw [hg, ha0, mul_zero]
    have hh : M.β₄ = -M.α₂ := by
      apply mul_right_cancel₀ hb0
      rw [hd0, hc, hg0] at h9
      linear_combination h9
    have hb2 : 2 * M.α₂ ^ 2 = 0 := by
      rw [hc, hf0, hd0, hh] at h11
      linear_combination -h11
    exact hb0 (pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp hb2).resolve_left h2))
  have hfg : M.β₂ = M.β₃ := by
    by_contra hne
    have hdiff : M.β₂ - M.β₃ ≠ 0 := sub_ne_zero.mpr hne
    have hsum : M.β₂ + M.β₃ = 0 := (mul_eq_zero.mp hfg_sq).resolve_left hdiff
    have hg : M.β₃ = -M.β₂ := eq_neg_of_add_eq_zero_right hsum
    have hf0 : M.β₂ ≠ 0 := fun hf ↦ hdiff (by rw [hg, hf]; ring)
    have he0 : M.β₁ = 0 := (mul_eq_zero.mp he_fg).resolve_right hdiff
    have ha : M.α₁ = -M.β₂ := by
      apply mul_right_cancel₀ hf0
      rw [he0, hg] at h6
      linear_combination -h6
    have hf2 : 2 * M.β₂ ^ 2 = 0 := by
      rw [ha, hg, he0] at h8
      linear_combination h8
    exact hf0 (pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp hf2).resolve_left h2))
  exact (M.isCommutative_alg_iff).mpr ⟨hbc, hfg⟩

/-- Every nearly associative structure-constants algebra `M.Alg` over a field `K` with `2 ≠ 0` is
associative. -/
theorem assoc_of_structMatrix_nearlyAssociative {K : Type*} [Field K] [NeZero (2 : K)]
    (M : TwoDimAlgebra.StructMatrix K) [IsNearlyAssociative M.Alg] :
    ∀ x y z : M.Alg, (x * y) * z = x * (y * z) :=
  IsNearlyAssociative.mul_assoc_of_mul_comm (comm_of_structMatrix_nearlyAssociative M)

/-- Every two-dimensional nearly associative algebra over a field `K` of characteristic different
from `2` is both commutative and associative. -/
theorem comm_and_assoc_of_two_dim_nearlyAssociative {K A : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [IsNearlyAssociative A] (hdim : Module.finrank K A = 2) :
    (∀ x y : A, x * y = y * x) ∧ (∀ x y z : A, (x * y) * z = x * (y * z)) := by
  obtain ⟨M, ⟨e⟩⟩ := TwoDimAlgebra.exists_algEquiv_structMatrix hdim
  have : IsNearlyAssociative M.Alg := (isNearlyAssociative_algEquiv_congr e).mp ‹_›
  have hcommM := comm_of_structMatrix_nearlyAssociative M
  have hcomm : ∀ x y : A, x * y = y * x := fun x y ↦
    e.injective (by rw [map_mul, map_mul, hcommM])
  exact ⟨hcomm, IsNearlyAssociative.mul_assoc_of_mul_comm hcomm⟩

/-- Over a field `K` with `2 ≠ 0`, `M.Alg` is nearly associative if and only if `M` satisfies the
reduced commutative-associative structure-constants equations `α₂ = α₃`, `β₂ = β₃`,
`α₄ * β₁ = α₂ * β₂`, `β₁ * (β₄ - α₂) = β₂ * (β₂ - α₁)`, and `α₄ * (α₁ - β₂) = α₂ * (α₂ - β₄)`. -/
theorem isNearlyAssociative_structMatrix_iff_reduced {K : Type*} [Field K] [NeZero (2 : K)]
    (M : TwoDimAlgebra.StructMatrix K) :
    IsNearlyAssociative M.Alg ↔
      M.α₂ = M.α₃ ∧
      M.β₂ = M.β₃ ∧
      M.α₄ * M.β₁ = M.α₂ * M.β₂ ∧
      M.β₁ * (M.β₄ - M.α₂) = M.β₂ * (M.β₂ - M.α₁) ∧
      M.α₄ * (M.α₁ - M.β₂) = M.α₂ * (M.α₂ - M.β₄) := by
  refine ⟨fun hna ↦ ?_, fun ⟨hbc, hfg, hde, heh, hda⟩ ↦ ?_⟩
  · have ⟨hbc, hfg⟩ := (M.isCommutative_alg_iff).mp (comm_of_structMatrix_nearlyAssociative M)
    obtain ⟨_, _, _, _, h5, h6, _, _, h9, _, _, _, _, _, _, _⟩ :=
      (isNearlyAssociative_structMatrix_iff M).mp hna
    rw [← hbc, ← hfg] at h5 h6 h9
    exact ⟨hbc, hfg, by linear_combination -h5, by linear_combination -h6,
      by linear_combination h9⟩
  · rw [isNearlyAssociative_structMatrix_iff, ← hbc, ← hfg]
    exact ⟨by ring, by ring, by ring, by ring,
      by linear_combination -hde, by linear_combination -heh,
      by linear_combination hde, by linear_combination heh,
      by linear_combination hda, by linear_combination hde,
      by linear_combination -hda, by linear_combination -hde,
      by ring, by ring, by ring, by ring⟩

/-! ### 3. The three canonical structure-constants families -/

/-- First canonical structure-constants family of two-dimensional nearly associative algebras:
`e₁ * e₁ = α • e₂`, `e₁ * e₂ = β • e₁ = e₂ * e₁`, and `e₂ * e₂ = β • e₂`. -/
def classFamily1 {R : Type*} [Zero R] (α β : R) : TwoDimAlgebra.StructMatrix R :=
  ⟨0, β, β, 0, α, 0, 0, β⟩

/-- Definitional unfolding of `classFamily1`. -/
theorem classFamily1_def {R : Type*} [Zero R] (α β : R) :
    classFamily1 α β = ⟨0, β, β, 0, α, 0, 0, β⟩ := rfl

section ClassFamily1
variable {R : Type*}

@[simp, grind =] theorem classFamily1_α₁ [Zero R] (α β : R) : (classFamily1 α β).α₁ = 0 := rfl
@[simp, grind =] theorem classFamily1_α₂ [Zero R] (α β : R) : (classFamily1 α β).α₂ = β := rfl
@[simp, grind =] theorem classFamily1_α₃ [Zero R] (α β : R) : (classFamily1 α β).α₃ = β := rfl
@[simp, grind =] theorem classFamily1_α₄ [Zero R] (α β : R) : (classFamily1 α β).α₄ = 0 := rfl
@[simp, grind =] theorem classFamily1_β₁ [Zero R] (α β : R) : (classFamily1 α β).β₁ = α := rfl
@[simp, grind =] theorem classFamily1_β₂ [Zero R] (α β : R) : (classFamily1 α β).β₂ = 0 := rfl
@[simp, grind =] theorem classFamily1_β₃ [Zero R] (α β : R) : (classFamily1 α β).β₃ = 0 := rfl
@[simp, grind =] theorem classFamily1_β₄ [Zero R] (α β : R) : (classFamily1 α β).β₄ = β := rfl

section CommRing
variable [CommRing R] (α β : R)

/-- In `(classFamily1 α β).Alg`, `e₁ * e₁ = α • e₂`. -/
theorem classFamily1_e₁_mul_e₁ :
    (classFamily1 α β).e₁ * (classFamily1 α β).e₁ = α • (classFamily1 α β).e₂ := by ext <;> simp

/-- In `(classFamily1 α β).Alg`, `e₁ * e₂ = β • e₁`. -/
theorem classFamily1_e₁_mul_e₂ :
    (classFamily1 α β).e₁ * (classFamily1 α β).e₂ = β • (classFamily1 α β).e₁ := by ext <;> simp

/-- In `(classFamily1 α β).Alg`, `e₂ * e₁ = β • e₁`. -/
theorem classFamily1_e₂_mul_e₁ :
    (classFamily1 α β).e₂ * (classFamily1 α β).e₁ = β • (classFamily1 α β).e₁ := by ext <;> simp

/-- In `(classFamily1 α β).Alg`, `e₂ * e₂ = β • e₂`. -/
theorem classFamily1_e₂_mul_e₂ :
    (classFamily1 α β).e₂ * (classFamily1 α β).e₂ = β • (classFamily1 α β).e₂ := by ext <;> simp

/-- For all `α, β : R` over any commutative ring `R`, `(classFamily1 α β).Alg` is nearly
associative. -/
instance instIsNearlyAssociativeClassFamily1 : IsNearlyAssociative (classFamily1 α β).Alg where
  nearly_assoc x y z := by ext <;> simp <;> ring

end CommRing
end ClassFamily1

/-- Second canonical structure-constants family of two-dimensional nearly associative algebras:
`e₁ * e₁ = α • e₁ + β • e₂`, `e₁ * e₂ = β • e₁ + α • e₂ = e₂ * e₁`, and
`e₂ * e₂ = α • e₁ + β • e₂`. -/
def classFamily2 {R : Type*} (α β : R) : TwoDimAlgebra.StructMatrix R :=
  ⟨α, β, β, α, β, α, α, β⟩

/-- Definitional unfolding of `classFamily2`. -/
theorem classFamily2_def {R : Type*} (α β : R) :
    classFamily2 α β = ⟨α, β, β, α, β, α, α, β⟩ := rfl

section ClassFamily2
variable {R : Type*}

@[simp, grind =] theorem classFamily2_α₁ (α β : R) : (classFamily2 α β).α₁ = α := rfl
@[simp, grind =] theorem classFamily2_α₂ (α β : R) : (classFamily2 α β).α₂ = β := rfl
@[simp, grind =] theorem classFamily2_α₃ (α β : R) : (classFamily2 α β).α₃ = β := rfl
@[simp, grind =] theorem classFamily2_α₄ (α β : R) : (classFamily2 α β).α₄ = α := rfl
@[simp, grind =] theorem classFamily2_β₁ (α β : R) : (classFamily2 α β).β₁ = β := rfl
@[simp, grind =] theorem classFamily2_β₂ (α β : R) : (classFamily2 α β).β₂ = α := rfl
@[simp, grind =] theorem classFamily2_β₃ (α β : R) : (classFamily2 α β).β₃ = α := rfl
@[simp, grind =] theorem classFamily2_β₄ (α β : R) : (classFamily2 α β).β₄ = β := rfl

section CommRing
variable [CommRing R] (α β : R)

/-- In `(classFamily2 α β).Alg`, `e₁ * e₁ = α • e₁ + β • e₂`. -/
theorem classFamily2_e₁_mul_e₁ :
    (classFamily2 α β).e₁ * (classFamily2 α β).e₁ =
      α • (classFamily2 α β).e₁ + β • (classFamily2 α β).e₂ := by ext <;> simp

/-- In `(classFamily2 α β).Alg`, `e₁ * e₂ = β • e₁ + α • e₂`. -/
theorem classFamily2_e₁_mul_e₂ :
    (classFamily2 α β).e₁ * (classFamily2 α β).e₂ =
      β • (classFamily2 α β).e₁ + α • (classFamily2 α β).e₂ := by ext <;> simp

/-- In `(classFamily2 α β).Alg`, `e₂ * e₁ = β • e₁ + α • e₂`. -/
theorem classFamily2_e₂_mul_e₁ :
    (classFamily2 α β).e₂ * (classFamily2 α β).e₁ =
      β • (classFamily2 α β).e₁ + α • (classFamily2 α β).e₂ := by ext <;> simp

/-- In `(classFamily2 α β).Alg`, `e₂ * e₂ = α • e₁ + β • e₂`. -/
theorem classFamily2_e₂_mul_e₂ :
    (classFamily2 α β).e₂ * (classFamily2 α β).e₂ =
      α • (classFamily2 α β).e₁ + β • (classFamily2 α β).e₂ := by ext <;> simp

/-- For all `α, β : R` over any commutative ring `R`, `(classFamily2 α β).Alg` is nearly
associative. -/
instance instIsNearlyAssociativeClassFamily2 : IsNearlyAssociative (classFamily2 α β).Alg where
  nearly_assoc x y z := by ext <;> simp <;> ring

end CommRing
end ClassFamily2

/-- Third canonical structure-constants family of two-dimensional nearly associative algebras over
a general ring `R`, parameterized by `(α, β, γ, s)` with `e₁ * e₁ = α • e₁`,
`e₂ * e₂ = β • e₁ + γ • e₂`, and `e₁ * e₂ = s • e₁ = e₂ * e₁` (where `s * (s - γ) = α * β`). -/
def classFamily3OfRoot {R : Type*} [Zero R] (α β γ s : R) : TwoDimAlgebra.StructMatrix R :=
  ⟨α, s, s, β, 0, 0, 0, γ⟩

/-- Definitional unfolding of `classFamily3OfRoot`. -/
theorem classFamily3OfRoot_def {R : Type*} [Zero R] (α β γ s : R) :
    classFamily3OfRoot α β γ s = ⟨α, s, s, β, 0, 0, 0, γ⟩ := rfl

section ClassFamily3OfRoot
variable {R : Type*}

@[simp, grind =] theorem classFamily3OfRoot_α₁ [Zero R] (α β γ s : R) :
    (classFamily3OfRoot α β γ s).α₁ = α := rfl
@[simp, grind =] theorem classFamily3OfRoot_α₂ [Zero R] (α β γ s : R) :
    (classFamily3OfRoot α β γ s).α₂ = s := rfl
@[simp, grind =] theorem classFamily3OfRoot_α₃ [Zero R] (α β γ s : R) :
    (classFamily3OfRoot α β γ s).α₃ = s := rfl
@[simp, grind =] theorem classFamily3OfRoot_α₄ [Zero R] (α β γ s : R) :
    (classFamily3OfRoot α β γ s).α₄ = β := rfl
@[simp, grind =] theorem classFamily3OfRoot_β₁ [Zero R] (α β γ s : R) :
    (classFamily3OfRoot α β γ s).β₁ = 0 := rfl
@[simp, grind =] theorem classFamily3OfRoot_β₂ [Zero R] (α β γ s : R) :
    (classFamily3OfRoot α β γ s).β₂ = 0 := rfl
@[simp, grind =] theorem classFamily3OfRoot_β₃ [Zero R] (α β γ s : R) :
    (classFamily3OfRoot α β γ s).β₃ = 0 := rfl
@[simp, grind =] theorem classFamily3OfRoot_β₄ [Zero R] (α β γ s : R) :
    (classFamily3OfRoot α β γ s).β₄ = γ := rfl

section CommRing
variable [CommRing R] (α β γ s : R)

/-- In `(classFamily3OfRoot α β γ s).Alg`, `e₁ * e₁ = α • e₁`. -/
theorem classFamily3OfRoot_e₁_mul_e₁ :
    (classFamily3OfRoot α β γ s).e₁ * (classFamily3OfRoot α β γ s).e₁ =
      α • (classFamily3OfRoot α β γ s).e₁ := by ext <;> simp

/-- In `(classFamily3OfRoot α β γ s).Alg`, `e₁ * e₂ = s • e₁`. -/
theorem classFamily3OfRoot_e₁_mul_e₂ :
    (classFamily3OfRoot α β γ s).e₁ * (classFamily3OfRoot α β γ s).e₂ =
      s • (classFamily3OfRoot α β γ s).e₁ := by ext <;> simp

/-- In `(classFamily3OfRoot α β γ s).Alg`, `e₂ * e₁ = s • e₁`. -/
theorem classFamily3OfRoot_e₂_mul_e₁ :
    (classFamily3OfRoot α β γ s).e₂ * (classFamily3OfRoot α β γ s).e₁ =
      s • (classFamily3OfRoot α β γ s).e₁ := by ext <;> simp

/-- In `(classFamily3OfRoot α β γ s).Alg`, `e₂ * e₂ = β • e₁ + γ • e₂`. -/
theorem classFamily3OfRoot_e₂_mul_e₂ :
    (classFamily3OfRoot α β γ s).e₂ * (classFamily3OfRoot α β γ s).e₂ =
      β • (classFamily3OfRoot α β γ s).e₁ + γ • (classFamily3OfRoot α β γ s).e₂ := by ext <;> simp

/-- Over any commutative ring `R`, `(classFamily3OfRoot α β γ s).Alg` is nearly associative if and
only if `s * (s - γ) = α * β` (equivalently `s * s = γ * s + α * β`). -/
theorem isNearlyAssociative_classFamily3OfRoot_iff :
    IsNearlyAssociative (classFamily3OfRoot α β γ s).Alg ↔ s * (s - γ) = α * β := by
  rw [isNearlyAssociative_structMatrix_iff]
  dsimp only [classFamily3OfRoot_α₁, classFamily3OfRoot_α₂, classFamily3OfRoot_α₃,
    classFamily3OfRoot_α₄, classFamily3OfRoot_β₁, classFamily3OfRoot_β₂, classFamily3OfRoot_β₃,
    classFamily3OfRoot_β₄]
  refine ⟨fun ⟨_, _, _, _, _, _, _, _, h9, _, _, _, _, _, _, _⟩ ↦ ?_, fun hs ↦ ?_⟩
  · linear_combination -h9
  · exact ⟨rfl, rfl, rfl, rfl, by ring, by ring, by ring, by ring,
      by linear_combination -hs, by ring, by linear_combination hs, by ring,
      rfl, rfl, rfl, rfl⟩

/-- `(classFamily3OfRoot α β γ s).Alg` is nearly associative whenever `s * s = γ * s + α * β`. -/
theorem isNearlyAssociative_classFamily3OfRoot (hs : s * s = γ * s + α * β) :
    IsNearlyAssociative (classFamily3OfRoot α β γ s).Alg :=
  (isNearlyAssociative_classFamily3OfRoot_iff α β γ s).mpr (by linear_combination hs)

end CommRing
end ClassFamily3OfRoot

/-- Third canonical structure-constants family over `ℝ`, defined for `α, β, γ : ℝ` by
`e₁ * e₁ = α • e₁`, `e₂ * e₂ = β • e₁ + γ • e₂`, and
`e₁ * e₂ = ((γ + √(γ² + 4 α β)) / 2) • e₁ = e₂ * e₁`. -/
noncomputable def classFamily3Real (α β γ : ℝ) : TwoDimAlgebra.StructMatrix ℝ :=
  classFamily3OfRoot α β γ ((γ + Real.sqrt (γ ^ 2 + 4 * α * β)) / 2)

/-- Definitional unfolding of `classFamily3Real`. -/
theorem classFamily3Real_def (α β γ : ℝ) :
    classFamily3Real α β γ =
      classFamily3OfRoot α β γ ((γ + Real.sqrt (γ ^ 2 + 4 * α * β)) / 2) := rfl

/-- Over `ℝ`, `(classFamily3Real α β γ).Alg` is nearly associative whenever `0 ≤ γ ^ 2 + 4 * α * β`.
-/
theorem isNearlyAssociative_classFamily3Real {α β γ : ℝ} (hdisc : 0 ≤ γ ^ 2 + 4 * α * β) :
    IsNearlyAssociative (classFamily3Real α β γ).Alg := by
  rw [classFamily3Real_def, isNearlyAssociative_classFamily3OfRoot_iff]
  have hsq : Real.sqrt (γ ^ 2 + 4 * α * β) ^ 2 = γ ^ 2 + 4 * α * β := Real.sq_sqrt hdisc
  linear_combination (1 / 4 : ℝ) * hsq

/-! ### 4. Full isomorphism classification of two-dimensional nearly associative algebras -/

/-- Left multiplication trace `tr(L_u)` on `M.Alg` for `u : M.Alg`. -/
private def leftMulTrace {R : Type*} [CommRing R] {M : TwoDimAlgebra.StructMatrix R} (u : M.Alg) :
    R :=
  (M.α₁ * u.fst + M.α₃ * u.snd) + (M.β₂ * u.fst + M.β₄ * u.snd)

/-- Left multiplication determinant `det(L_u)` on `M.Alg` for `u : M.Alg`. -/
private def leftMulDet {R : Type*} [CommRing R] {M : TwoDimAlgebra.StructMatrix R} (u : M.Alg) :
    R :=
  (M.α₁ * u.fst + M.α₃ * u.snd) * (M.β₂ * u.fst + M.β₄ * u.snd) -
    (M.α₂ * u.fst + M.α₄ * u.snd) * (M.β₁ * u.fst + M.β₃ * u.snd)

/-- Two-dimensional Cayley–Hamilton identity for left multiplication on `M.Alg`:
`u * (u * v) = tr(L_u) • (u * v) - det(L_u) • v`. -/
private theorem mul_mul_eq_trace_smul_sub_det_smul {R : Type*} [CommRing R]
    {M : TwoDimAlgebra.StructMatrix R} (u v : M.Alg) :
    u * (u * v) = leftMulTrace u • (u * v) - leftMulDet u • v := by
  ext <;> simp [leftMulTrace, leftMulDet] <;> ring

/-- If left multiplication by `e` fixes both standard basis vectors `M.e₁` and `M.e₂`, then
`leftMulDet e = 1`. -/
private theorem leftMulDet_eq_one_of_mul_basis {R : Type*} [CommRing R]
    {M : TwoDimAlgebra.StructMatrix R} {e : M.Alg}
    (he1 : e * M.e₁ = M.e₁) (he2 : e * M.e₂ = M.e₂) :
    leftMulDet e = 1 := by
  have h1f : M.α₁ * e.fst + M.α₃ * e.snd = 1 := by
    simpa using congrArg TwoDimAlgebra.StructMatrix.Alg.fst he1
  have h1s : M.β₁ * e.fst + M.β₃ * e.snd = 0 := by
    simpa using congrArg TwoDimAlgebra.StructMatrix.Alg.snd he1
  have h2f : M.α₂ * e.fst + M.α₄ * e.snd = 0 := by
    simpa using congrArg TwoDimAlgebra.StructMatrix.Alg.fst he2
  have h2s : M.β₂ * e.fst + M.β₄ * e.snd = 1 := by
    simpa using congrArg TwoDimAlgebra.StructMatrix.Alg.snd he2
  dsimp only [leftMulDet]
  rw [h1f, h1s, h2f, h2s]
  ring

/-- Expansion of any vector `w : M.Alg` in a two-vector basis `(v₁, v₂)` with nonzero determinant
`v₁.fst * v₂.snd - v₂.fst * v₁.snd ≠ 0`. -/
private theorem decomp_in_pair {K : Type*} [Field K] {M : TwoDimAlgebra.StructMatrix K}
    {v₁ v₂ : M.Alg} (hdet : v₁.fst * v₂.snd - v₂.fst * v₁.snd ≠ 0) (w : M.Alg) :
    w = ((w.fst * v₂.snd - v₂.fst * w.snd) * (v₁.fst * v₂.snd - v₂.fst * v₁.snd)⁻¹) • v₁ +
      ((v₁.fst * w.snd - w.fst * v₁.snd) * (v₁.fst * v₂.snd - v₂.fst * v₁.snd)⁻¹) • v₂ := by
  ext
  · apply mul_right_cancel₀ hdet
    simp only [TwoDimAlgebra.StructMatrix.add_fst, TwoDimAlgebra.StructMatrix.smul_fst]
    calc
      w.fst * (v₁.fst * v₂.snd - v₂.fst * v₁.snd) =
          ((w.fst * v₂.snd - v₂.fst * w.snd) * v₁.fst +
            (v₁.fst * w.snd - w.fst * v₁.snd) * v₂.fst) *
            ((v₁.fst * v₂.snd - v₂.fst * v₁.snd)⁻¹ *
              (v₁.fst * v₂.snd - v₂.fst * v₁.snd)) := by
        rw [inv_mul_cancel₀ hdet]; ring
      _ = _ := by ring
  · apply mul_right_cancel₀ hdet
    simp only [TwoDimAlgebra.StructMatrix.add_snd, TwoDimAlgebra.StructMatrix.smul_snd]
    calc
      w.snd * (v₁.fst * v₂.snd - v₂.fst * v₁.snd) =
          ((w.fst * v₂.snd - v₂.fst * w.snd) * v₁.snd +
            (v₁.fst * w.snd - w.fst * v₁.snd) * v₂.snd) *
            ((v₁.fst * v₂.snd - v₂.fst * v₁.snd)⁻¹ *
              (v₁.fst * v₂.snd - v₂.fst * v₁.snd)) := by
        rw [inv_mul_cancel₀ hdet]; ring
      _ = _ := by ring

/-- If `det(L_u) ≠ 0` on a commutative associative `M.Alg`, then `M.Alg` possesses a two-sided
multiplicative identity `e`. -/
private theorem exists_isIdentity_of_leftMulDet_ne_zero {K : Type*} [Field K]
    {M : TwoDimAlgebra.StructMatrix K}
    (hcomm : ∀ x y : M.Alg, x * y = y * x)
    (hassoc : ∀ x y z : M.Alg, (x * y) * z = x * (y * z))
    {u : M.Alg} (hdet : leftMulDet u ≠ 0) :
    ∃ e : M.Alg, e ≠ 0 ∧ ∀ x : M.Alg, x * e = x ∧ e * x = x := by
  have hsurj : ∀ w : M.Alg, ∃ z : M.Alg, u * z = w := fun w ↦ by
    set a := M.α₁ * u.fst + M.α₃ * u.snd
    set b := M.α₂ * u.fst + M.α₄ * u.snd
    set c := M.β₁ * u.fst + M.β₃ * u.snd
    set d := M.β₂ * u.fst + M.β₄ * u.snd
    have hd : a * d - b * c = leftMulDet u := rfl
    refine ⟨⟨(d * w.fst - b * w.snd) * (leftMulDet u)⁻¹,
        (-c * w.fst + a * w.snd) * (leftMulDet u)⁻¹⟩, ?_⟩
    ext
    · apply mul_right_cancel₀ hdet
      simp only [TwoDimAlgebra.StructMatrix.mul_fst]
      change (M.α₁ * (u.fst * ((d * w.fst - b * w.snd) * (leftMulDet u)⁻¹)) +
        M.α₂ * (u.fst * ((-c * w.fst + a * w.snd) * (leftMulDet u)⁻¹)) +
        M.α₃ * (u.snd * ((d * w.fst - b * w.snd) * (leftMulDet u)⁻¹)) +
        M.α₄ * (u.snd * ((-c * w.fst + a * w.snd) * (leftMulDet u)⁻¹))) * leftMulDet u =
        w.fst * leftMulDet u
      calc
        _ = (a * d - b * c) * w.fst * ((leftMulDet u)⁻¹ * leftMulDet u) := by
          dsimp only [a, b, c, d]; ring
        _ = w.fst * leftMulDet u := by rw [hd, inv_mul_cancel₀ hdet]; ring
    · apply mul_right_cancel₀ hdet
      simp only [TwoDimAlgebra.StructMatrix.mul_snd]
      change (M.β₁ * (u.fst * ((d * w.fst - b * w.snd) * (leftMulDet u)⁻¹)) +
        M.β₂ * (u.fst * ((-c * w.fst + a * w.snd) * (leftMulDet u)⁻¹)) +
        M.β₃ * (u.snd * ((d * w.fst - b * w.snd) * (leftMulDet u)⁻¹)) +
        M.β₄ * (u.snd * ((-c * w.fst + a * w.snd) * (leftMulDet u)⁻¹))) * leftMulDet u =
        w.snd * leftMulDet u
      calc
        _ = (a * d - b * c) * w.snd * ((leftMulDet u)⁻¹ * leftMulDet u) := by
          dsimp only [a, b, c, d]; ring
        _ = w.snd * leftMulDet u := by rw [hd, inv_mul_cancel₀ hdet]; ring
  obtain ⟨e, hue⟩ := hsurj u
  have hid : ∀ x : M.Alg, x * e = x ∧ e * x = x := fun x ↦ by
    obtain ⟨z, rfl⟩ := hsurj x
    have hxe : (u * z) * e = u * z := by
      rw [hassoc u z e, hcomm z e, ← hassoc u e z, hue]
    exact ⟨hxe, (hcomm e (u * z)).trans hxe⟩
  refine ⟨e, fun he0 ↦ ?_, hid⟩
  have h10 : M.e₁ = 0 := by
    have h := (hid M.e₁).1
    rw [he0, mul_zero] at h
    exact h.symm
  have h10f : (1 : K) = 0 := by simpa using congrArg TwoDimAlgebra.StructMatrix.Alg.fst h10
  exact one_ne_zero h10f

/-- Basis construction helper: any two vectors `v₁, v₂ : M.Alg` with nonzero determinant
`v₁.fst * v₂.snd - v₂.fst * v₁.snd ≠ 0` form a basis of `M.Alg`, inducing an isomorphism
`M.Alg ≃ₙₐ[K] N.Alg` whenever their basis products satisfy the structure constants of `N`. -/
private def algEquivOfBasisVectors {K : Type*} [Field K]
    {M N : TwoDimAlgebra.StructMatrix K} (v₁ v₂ : M.Alg)
    (hdet : v₁.fst * v₂.snd - v₂.fst * v₁.snd ≠ 0)
    (hp11 : v₁ * v₁ = N.α₁ • v₁ + N.β₁ • v₂)
    (hp12 : v₁ * v₂ = N.α₂ • v₁ + N.β₂ • v₂)
    (hp21 : v₂ * v₁ = N.α₃ • v₁ + N.β₃ • v₂)
    (hp22 : v₂ * v₂ = N.α₄ • v₁ + N.β₄ • v₂) :
    M.Alg ≃ₙₐ[K] N.Alg :=
  let g := TwoDimAlgebra.gl2Mk v₁.fst v₂.fst v₁.snd v₂.snd hdet
  { toFun u := ⟨g⁻¹ 0 0 * u.fst + g⁻¹ 0 1 * u.snd, g⁻¹ 1 0 * u.fst + g⁻¹ 1 1 * u.snd⟩
    invFun w := w.fst • v₁ + w.snd • v₂
    left_inv u := by
      obtain ⟨h00, h01, h10, h11⟩ := TwoDimAlgebra.gl2_mul_inv_entries g
      have hg00 : g 0 0 = v₁.fst := rfl
      have hg01 : g 0 1 = v₂.fst := rfl
      have hg10 : g 1 0 = v₁.snd := rfl
      have hg11 : g 1 1 = v₂.snd := rfl
      rw [hg00, hg01] at h00 h01
      rw [hg10, hg11] at h10 h11
      ext
      · dsimp; linear_combination u.fst * h00 + u.snd * h01
      · dsimp; linear_combination u.fst * h10 + u.snd * h11
    right_inv w := by
      obtain ⟨h00, h01, h10, h11⟩ := TwoDimAlgebra.gl2_inv_mul_entries g
      have hg00 : g 0 0 = v₁.fst := rfl
      have hg01 : g 0 1 = v₂.fst := rfl
      have hg10 : g 1 0 = v₁.snd := rfl
      have hg11 : g 1 1 = v₂.snd := rfl
      rw [hg00, hg10] at h00 h10
      rw [hg01, hg11] at h01 h11
      ext
      · dsimp; linear_combination w.fst * h00 + w.snd * h01
      · dsimp; linear_combination w.fst * h10 + w.snd * h11
    map_mul' u w := by
      obtain ⟨m00, m01, m10, m11⟩ := TwoDimAlgebra.gl2_mul_inv_entries g
      obtain ⟨i00, i01, i10, i11⟩ := TwoDimAlgebra.gl2_inv_mul_entries g
      have hg00 : g 0 0 = v₁.fst := rfl
      have hg01 : g 0 1 = v₂.fst := rfl
      have hg10 : g 1 0 = v₁.snd := rfl
      have hg11 : g 1 1 = v₂.snd := rfl
      rw [hg00, hg01] at m00 m01
      rw [hg10, hg11] at m10 m11
      rw [hg00, hg10] at i00 i10
      rw [hg01, hg11] at i01 i11
      set u₀ := g⁻¹ 0 0 * u.fst + g⁻¹ 0 1 * u.snd
      set u₁ := g⁻¹ 1 0 * u.fst + g⁻¹ 1 1 * u.snd
      set w₀ := g⁻¹ 0 0 * w.fst + g⁻¹ 0 1 * w.snd
      set w₁ := g⁻¹ 1 0 * w.fst + g⁻¹ 1 1 * w.snd
      have hu : u = u₀ • v₁ + u₁ • v₂ := by
        ext
        · dsimp only [u₀, u₁, TwoDimAlgebra.StructMatrix.add_fst,
            TwoDimAlgebra.StructMatrix.smul_fst]
          linear_combination -(u.fst * m00 + u.snd * m01)
        · dsimp only [u₀, u₁, TwoDimAlgebra.StructMatrix.add_snd,
            TwoDimAlgebra.StructMatrix.smul_snd]
          linear_combination -(u.fst * m10 + u.snd * m11)
      have hw : w = w₀ • v₁ + w₁ • v₂ := by
        ext
        · dsimp only [w₀, w₁, TwoDimAlgebra.StructMatrix.add_fst,
            TwoDimAlgebra.StructMatrix.smul_fst]
          linear_combination -(w.fst * m00 + w.snd * m01)
        · dsimp only [w₀, w₁, TwoDimAlgebra.StructMatrix.add_snd,
            TwoDimAlgebra.StructMatrix.smul_snd]
          linear_combination -(w.fst * m10 + w.snd * m11)
      have hprod : u * w =
          (N.α₁ * (u₀ * w₀) + N.α₂ * (u₀ * w₁) + N.α₃ * (u₁ * w₀) + N.α₄ * (u₁ * w₁)) • v₁ +
          (N.β₁ * (u₀ * w₀) + N.β₂ * (u₀ * w₁) + N.β₃ * (u₁ * w₀) + N.β₄ * (u₁ * w₁)) • v₂ := by
        conv_lhs => rw [hu, hw]
        rw [add_mul, mul_add, mul_add]
        simp only [smul_mul_assoc, mul_smul_comm, hp11, hp12, hp21, hp22]
        ext <;>
          simp only [TwoDimAlgebra.StructMatrix.add_fst, TwoDimAlgebra.StructMatrix.smul_fst,
            TwoDimAlgebra.StructMatrix.add_snd, TwoDimAlgebra.StructMatrix.smul_snd] <;>
          ring
      set a := N.α₁ * (u₀ * w₀) + N.α₂ * (u₀ * w₁) + N.α₃ * (u₁ * w₀) + N.α₄ * (u₁ * w₁)
      set b := N.β₁ * (u₀ * w₀) + N.β₂ * (u₀ * w₁) + N.β₃ * (u₁ * w₀) + N.β₄ * (u₁ * w₁)
      have hpf : (u * w).fst = a * v₁.fst + b * v₂.fst := by rw [hprod]; simp
      have hps : (u * w).snd = a * v₁.snd + b * v₂.snd := by rw [hprod]; simp
      ext
      · change g⁻¹ 0 0 * (u * w).fst + g⁻¹ 0 1 * (u * w).snd = a
        rw [hpf, hps]
        linear_combination a * i00 + b * i01
      · change g⁻¹ 1 0 * (u * w).fst + g⁻¹ 1 1 * (u * w).snd = b
        rw [hpf, hps]
        linear_combination a * i10 + b * i11
    map_add' _ _ := by ext <;> simp <;> ring
    map_smul' _ _ := by ext <;> simp <;> ring }

/-- Unital case of `classify_structMatrix_field`: if `leftMulDet u ≠ 0` for some `u : M.Alg`,
then `M.Alg` is isomorphic to `(classFamily1 α 1).Alg` for some `α : K`. -/
private theorem classify_structMatrix_of_exists_leftMulDet_ne_zero
    {K : Type*} [Field K] [NeZero (2 : K)]
    (M : TwoDimAlgebra.StructMatrix K) [IsNearlyAssociative M.Alg]
    (hreg : ∃ u : M.Alg, leftMulDet u ≠ 0) :
    ∃ α β : K, (α, β) ≠ (0, 0) ∧ Nonempty (M.Alg ≃ₙₐ[K] (classFamily1 α β).Alg) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hcomm := comm_of_structMatrix_nearlyAssociative M
  have hassoc := assoc_of_structMatrix_nearlyAssociative M
  obtain ⟨u, hu⟩ := hreg
  obtain ⟨e, he0, hid⟩ := exists_isIdentity_of_leftMulDet_ne_zero hcomm hassoc hu
  have hex_indep : ∃ x : M.Alg, x.fst * e.snd - e.fst * x.snd ≠ 0 := by
    by_cases hefst : e.fst = 0
    · have hesnd : e.snd ≠ 0 := fun hs ↦ he0 (by ext <;> assumption)
      exact ⟨M.e₁, by simpa [hefst] using hesnd⟩
    · exact ⟨M.e₂, by simpa using hefst⟩
  obtain ⟨x, hxdet⟩ := hex_indep
  set p : K := ((x * x).fst * e.snd - e.fst * (x * x).snd) *
    (x.fst * e.snd - e.fst * x.snd)⁻¹
  set q : K := (x.fst * (x * x).snd - (x * x).fst * x.snd) *
    (x.fst * e.snd - e.fst * x.snd)⁻¹
  have hxx : x * x = p • x + q • e := decomp_in_pair hxdet (x * x)
  set v₁ : M.Alg := x - (p * (2 : K)⁻¹) • e
  set α : K := q + p ^ 2 * (2 : K)⁻¹ * (2 : K)⁻¹
  have hvdet : v₁.fst * e.snd - e.fst * v₁.snd ≠ 0 := by
    have hveq : v₁.fst * e.snd - e.fst * v₁.snd = x.fst * e.snd - e.fst * x.snd := by
      dsimp only [v₁]
      simp only [TwoDimAlgebra.StructMatrix.sub_fst, TwoDimAlgebra.StructMatrix.sub_snd,
        TwoDimAlgebra.StructMatrix.smul_fst, TwoDimAlgebra.StructMatrix.smul_snd]
      ring
    rwa [hveq]
  have hv11 : v₁ * v₁ = (0 : K) • v₁ + α • e := by
    have hxe : x * e = x := (hid x).1
    have hex : e * x = x := (hid x).2
    have hee : e * e = e := (hid e).1
    have hv_unfold : v₁ = x - (p * (2 : K)⁻¹) • e := rfl
    rw [hv_unfold, zero_smul, zero_add, sub_mul, mul_sub, mul_sub, smul_mul_assoc,
      mul_smul_comm, smul_mul_assoc, mul_smul_comm, hxx, hxe, hex, hee]
    dsimp only [α]
    ext <;>
      simp only [TwoDimAlgebra.StructMatrix.sub_fst, TwoDimAlgebra.StructMatrix.add_fst,
        TwoDimAlgebra.StructMatrix.smul_fst, TwoDimAlgebra.StructMatrix.sub_snd,
        TwoDimAlgebra.StructMatrix.add_snd, TwoDimAlgebra.StructMatrix.smul_snd] <;>
      (field_simp [h2]; ring)
  refine ⟨α, 1, fun h ↦ one_ne_zero (Prod.mk.inj h).2,
    ⟨algEquivOfBasisVectors v₁ e hvdet hv11 ?_ ?_ ?_⟩⟩
  · simp [(hid v₁).1]
  · simp [(hid v₁).2]
  · simp [(hid e).1]

/-- Idempotent singular case of `classify_structMatrix_field`: if `leftMulDet u = 0` for all
`u : M.Alg` and `leftMulTrace u₀ ≠ 0` for some `u₀ : M.Alg`, then `M.Alg` is isomorphic to
`(classFamily3OfRoot 1 0 0 0).Alg`. -/
private theorem classify_structMatrix_of_leftMulDet_zero_exists_trace
    {K : Type*} [Field K] [NeZero (2 : K)]
    (M : TwoDimAlgebra.StructMatrix K) [IsNearlyAssociative M.Alg]
    (hreg : ∀ u : M.Alg, leftMulDet u = 0)
    (htr : ∃ u₀ : M.Alg, leftMulTrace u₀ ≠ 0) :
    Nonempty (M.Alg ≃ₙₐ[K] (classFamily3OfRoot (1 : K) 0 0 0).Alg) := by
  have hcomm := comm_of_structMatrix_nearlyAssociative M
  have hassoc := assoc_of_structMatrix_nearlyAssociative M
  obtain ⟨u₀, hu₀⟩ := htr
  set u : M.Alg := (leftMulTrace u₀)⁻¹ • u₀
  have htru : leftMulTrace u = 1 := by
    have : leftMulTrace u = (leftMulTrace u₀)⁻¹ * leftMulTrace u₀ := by
      dsimp [u, leftMulTrace]; ring
    exact this.trans (inv_mul_cancel₀ hu₀)
  have hproj : ∀ v : M.Alg, u * (u * v) = u * v := fun v ↦ by
    rw [mul_mul_eq_trace_smul_sub_det_smul, htru, hreg u, one_smul, zero_smul, sub_zero]
  have hex_uz : ∃ z : M.Alg, u * z ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 := congrArg TwoDimAlgebra.StructMatrix.Alg.fst (hall M.e₁)
    have h2' := congrArg TwoDimAlgebra.StructMatrix.Alg.snd (hall M.e₂)
    simp only [TwoDimAlgebra.StructMatrix.mul_fst, TwoDimAlgebra.StructMatrix.mul_snd,
      TwoDimAlgebra.StructMatrix.e₁_fst, TwoDimAlgebra.StructMatrix.e₁_snd,
      TwoDimAlgebra.StructMatrix.e₂_fst, TwoDimAlgebra.StructMatrix.e₂_snd,
      TwoDimAlgebra.StructMatrix.zero_fst, TwoDimAlgebra.StructMatrix.zero_snd] at h1 h2'
    have htr0 : leftMulTrace u = 0 := by dsimp only [leftMulTrace]; linear_combination h1 + h2'
    exact one_ne_zero (htru.symm.trans htr0)
  obtain ⟨z₁, hw₁0⟩ := hex_uz
  set w₁ : M.Alg := u * z₁
  have huw₁ : u * w₁ = w₁ := hproj z₁
  have hex_ker : ∃ v₂ : M.Alg, v₂ ≠ 0 ∧ u * v₂ = 0 := by
    by_cases hk1 : M.e₁ - u * M.e₁ ≠ 0
    · exact ⟨M.e₁ - u * M.e₁, hk1, by rw [mul_sub, hproj M.e₁, sub_self]⟩
    · push Not at hk1
      have hu1 : u * M.e₁ = M.e₁ := (sub_eq_zero.mp hk1).symm
      by_cases hk2 : M.e₂ - u * M.e₂ ≠ 0
      · exact ⟨M.e₂ - u * M.e₂, hk2, by rw [mul_sub, hproj M.e₂, sub_self]⟩
      · push Not at hk2
        have hu2 : u * M.e₂ = M.e₂ := (sub_eq_zero.mp hk2).symm
        exact False.elim (one_ne_zero
          ((leftMulDet_eq_one_of_mul_basis hu1 hu2).symm.trans (hreg u)))
  obtain ⟨v₂, hv₂0, huv₂⟩ := hex_ker
  have hwv_det : w₁.fst * v₂.snd - v₂.fst * w₁.snd ≠ 0 := by
    intro hdet0
    have hcol : ∃ c : K, w₁ = c • v₂ := by
      by_cases hvf : v₂.fst = 0
      · have hvs : v₂.snd ≠ 0 := fun hvs ↦ hv₂0 (by ext <;> assumption)
        have hwf : w₁.fst = 0 :=
          mul_right_cancel₀ hvs (by linear_combination hdet0 + w₁.snd * hvf)
        exact ⟨w₁.snd * v₂.snd⁻¹, by ext <;> simp [hwf, hvf, mul_assoc, inv_mul_cancel₀ hvs]⟩
      · refine ⟨w₁.fst * v₂.fst⁻¹, ?_⟩
        ext
        · simp [mul_assoc, inv_mul_cancel₀ hvf]
        · apply mul_right_cancel₀ hvf
          simp only [TwoDimAlgebra.StructMatrix.smul_snd]
          linear_combination -hdet0 - w₁.fst * v₂.snd * inv_mul_cancel₀ hvf
    obtain ⟨c, hc⟩ := hcol
    exact hw₁0 (by rw [← huw₁, hc, mul_smul_comm, huv₂, smul_zero])
  set c₁ : K := (u.fst * v₂.snd - v₂.fst * u.snd) * (w₁.fst * v₂.snd - v₂.fst * w₁.snd)⁻¹
  set c₂ : K := (w₁.fst * u.snd - u.fst * w₁.snd) * (w₁.fst * v₂.snd - v₂.fst * w₁.snd)⁻¹
  have hu_decomp : u = c₁ • w₁ + c₂ • v₂ := decomp_in_pair hwv_det u
  have hw₁v₂ : w₁ * v₂ = 0 := by rw [← huw₁, hcomm u w₁, hassoc w₁ u v₂, huv₂, mul_zero]
  have hv₂w₁ : v₂ * w₁ = 0 := (hcomm v₂ w₁).trans hw₁v₂
  have hc₁_mul : c₁ • (w₁ * w₁) = w₁ := by
    have h := huw₁
    conv_lhs at h => rw [hu_decomp]
    rwa [add_mul, smul_mul_assoc, smul_mul_assoc, hv₂w₁, smul_zero, add_zero] at h
  have hc₁0 : c₁ ≠ 0 := fun hc0 ↦ hw₁0 (by rw [← hc₁_mul, hc0, zero_smul])
  obtain ⟨v₁, hv₁_eq⟩ : ∃ v₁ : M.Alg, v₁ = c₁ • w₁ := ⟨c₁ • w₁, rfl⟩
  have hv₁_det : v₁.fst * v₂.snd - v₂.fst * v₁.snd ≠ 0 := by
    have heq : v₁.fst * v₂.snd - v₂.fst * v₁.snd =
        c₁ * (w₁.fst * v₂.snd - v₂.fst * w₁.snd) := by
      simp only [hv₁_eq, TwoDimAlgebra.StructMatrix.smul_fst, TwoDimAlgebra.StructMatrix.smul_snd]
      ring
    exact heq ▸ mul_ne_zero hc₁0 hwv_det
  have hv₁v₁ : v₁ * v₁ = v₁ := by rw [hv₁_eq, smul_mul_assoc, mul_smul_comm, hc₁_mul]
  have hv₁v₂ : v₁ * v₂ = 0 := by rw [hv₁_eq, smul_mul_assoc, hw₁v₂, smul_zero]
  have hv₂v₁ : v₂ * v₁ = 0 := by rw [hv₁_eq, mul_smul_comm, hv₂w₁, smul_zero]
  set r₁ : K := ((v₂ * v₂).fst * v₂.snd - v₂.fst * (v₂ * v₂).snd) *
    (v₁.fst * v₂.snd - v₂.fst * v₁.snd)⁻¹
  set r₂ : K := (v₁.fst * (v₂ * v₂).snd - (v₂ * v₂).fst * v₁.snd) *
    (v₁.fst * v₂.snd - v₂.fst * v₁.snd)⁻¹
  have hv₂v₂_decomp : v₂ * v₂ = r₁ • v₁ + r₂ • v₂ := decomp_in_pair hv₁_det (v₂ * v₂)
  have hr₁0 : r₁ = 0 := by
    have h0 : v₁ * (v₂ * v₂) = 0 := by rw [← hassoc v₁ v₂ v₂, hv₁v₂, zero_mul]
    rw [hv₂v₂_decomp, mul_add, mul_smul_comm, mul_smul_comm, hv₁v₁, hv₁v₂,
      smul_zero, add_zero] at h0
    by_contra hr1
    have hv10 : v₁ = 0 := by
      rw [← one_smul K v₁, ← inv_mul_cancel₀ hr1, mul_smul, h0, smul_zero]
    exact hv₁_det (by simp [hv10])
  have hv₂v₂_r₂ : v₂ * v₂ = r₂ • v₂ := by rw [hv₂v₂_decomp, hr₁0, zero_smul, zero_add]
  have hr₂0 : r₂ = 0 := by
    by_contra hr2
    let e' : M.Alg := v₁ + r₂⁻¹ • v₂
    have he'v₁ : e' * v₁ = v₁ := by
      dsimp only [e']; rw [add_mul, hv₁v₁, smul_mul_assoc, hv₂v₁, smul_zero, add_zero]
    have he'v₂ : e' * v₂ = v₂ := by
      dsimp only [e']
      rw [add_mul, hv₁v₂, zero_add, smul_mul_assoc, hv₂v₂_r₂, smul_smul,
        inv_mul_cancel₀ hr2, one_smul]
    have he'_all : ∀ x : M.Alg, e' * x = x := fun x ↦ by
      conv_lhs => rw [decomp_in_pair hv₁_det x]
      conv_rhs => rw [decomp_in_pair hv₁_det x]
      rw [mul_add, mul_smul_comm, mul_smul_comm, he'v₁, he'v₂]
    exact one_ne_zero
      ((leftMulDet_eq_one_of_mul_basis (he'_all M.e₁) (he'_all M.e₂)).symm.trans (hreg e'))
  have hv₂v₂ : v₂ * v₂ = 0 := by rw [hv₂v₂_r₂, hr₂0, zero_smul]
  exact ⟨algEquivOfBasisVectors v₁ v₂ hv₁_det
    (by simp [hv₁v₁]) (by simp [hv₁v₂]) (by simp [hv₂v₁]) (by simp [hv₂v₂])⟩

/-- Nilpotent nonzero case of `classify_structMatrix_field`: if `M.Alg` has nonzero multiplication
and `leftMulDet u = 0` and `leftMulTrace u = 0` for all `u : M.Alg`, then `M.Alg` is isomorphic to
`(classFamily1 1 0).Alg`. -/
private theorem classify_structMatrix_of_nilpotent_nonzero
    {K : Type*} [Field K] [NeZero (2 : K)]
    (M : TwoDimAlgebra.StructMatrix K) [IsNearlyAssociative M.Alg]
    (hzero : NonAssocAlgebra.IsNonZeroMul M.Alg)
    (hreg : ∀ u : M.Alg, leftMulDet u = 0)
    (htr : ∀ u : M.Alg, leftMulTrace u = 0) :
    ∃ α β : K, (α, β) ≠ (0, 0) ∧ Nonempty (M.Alg ≃ₙₐ[K] (classFamily1 α β).Alg) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hcomm := comm_of_structMatrix_nearlyAssociative M
  have hassoc := assoc_of_structMatrix_nearlyAssociative M
  have hsq_mul : ∀ u v : M.Alg, u * (u * v) = 0 := fun u v ↦ by
    rw [mul_mul_eq_trace_smul_sub_det_smul, htr u, hreg u, zero_smul, zero_smul, sub_self]
  have hex_sq : ∃ v₁ : M.Alg, v₁ * v₁ ≠ 0 := by
    obtain ⟨x, y, hxy⟩ := hzero
    by_contra hnsq
    push Not at hnsq
    have hpol : (2 : K) • (x * y) = (x + y) * (x + y) - x * x - y * y := by
      rw [add_mul, mul_add, mul_add, hcomm y x]
      ext <;> simp <;> ring
    rw [hnsq (x + y), hnsq x, hnsq y, sub_zero, sub_self] at hpol
    have hxy0 : x * y = 0 := by
      ext
      · have hf : (2 : K) * (x * y).fst = 0 := by
          simpa using congrArg TwoDimAlgebra.StructMatrix.Alg.fst hpol
        exact (mul_eq_zero.mp hf).resolve_left h2
      · have hs : (2 : K) * (x * y).snd = 0 := by
          simpa using congrArg TwoDimAlgebra.StructMatrix.Alg.snd hpol
        exact (mul_eq_zero.mp hs).resolve_left h2
    exact hxy hxy0
  obtain ⟨v₁, hv₁sq⟩ := hex_sq
  let v₂ : M.Alg := v₁ * v₁
  have hv₁v₂ : v₁ * v₂ = 0 := hsq_mul v₁ v₁
  have hv₂v₁ : v₂ * v₁ = 0 := (hcomm v₂ v₁).trans hv₁v₂
  have hv₂v₂ : v₂ * v₂ = 0 := by
    change (v₁ * v₁) * v₂ = 0
    rw [hassoc v₁ v₁ v₂, hv₁v₂, mul_zero]
  have hv_det : v₁.fst * v₂.snd - v₂.fst * v₁.snd ≠ 0 := by
    intro hdet0
    have hcol : ∃ c : K, v₂ = c • v₁ := by
      have hv₁0 : v₁ ≠ 0 := fun h0 ↦ hv₁sq (by rw [h0, zero_mul])
      by_cases hvf : v₁.fst = 0
      · have hvs : v₁.snd ≠ 0 := fun hvs ↦ hv₁0 (by ext <;> assumption)
        have hwf : v₂.fst = 0 :=
          mul_right_cancel₀ hvs (by linear_combination -hdet0 + v₂.snd * hvf)
        exact ⟨v₂.snd * v₁.snd⁻¹, by ext <;> simp [hwf, hvf, mul_assoc, inv_mul_cancel₀ hvs]⟩
      · refine ⟨v₂.fst * v₁.fst⁻¹, ?_⟩
        ext
        · simp [mul_assoc, inv_mul_cancel₀ hvf]
        · apply mul_right_cancel₀ hvf
          simp only [TwoDimAlgebra.StructMatrix.smul_snd]
          linear_combination hdet0 - v₂.fst * v₁.snd * inv_mul_cancel₀ hvf
    obtain ⟨c, hc⟩ := hcol
    have hc0 : c • v₂ = 0 := by
      change c • (v₁ * v₁) = 0
      rw [← mul_smul_comm, ← hc, hv₁v₂]
    by_cases hc_z : c = 0
    · exact hv₁sq (by change v₂ = 0; rw [hc, hc_z, zero_smul])
    · exact hv₁sq (by
        change v₂ = 0
        rw [← one_smul K v₂, ← inv_mul_cancel₀ hc_z, mul_smul, hc0, smul_zero])
  exact ⟨1, 0, fun h ↦ one_ne_zero (Prod.mk.inj h).1,
    ⟨algEquivOfBasisVectors v₁ v₂ hv_det
      (by simp [v₂]) (by simp [hv₁v₂]) (by simp [hv₂v₁]) (by simp [hv₂v₂])⟩⟩

/-- Classification of structure-constants nearly associative algebras `M.Alg` over any field `K`
of characteristic different from `2`: every `M.Alg` is isomorphic to `(classFamily1 α β).Alg`
with `(α, β) ≠ (0, 0)` or to `(classFamily3OfRoot α 0 0 0).Alg`. -/
private theorem classify_structMatrix_field {K : Type*} [Field K] [NeZero (2 : K)]
    (M : TwoDimAlgebra.StructMatrix K) [IsNearlyAssociative M.Alg] :
    (∃ α β : K, (α, β) ≠ (0, 0) ∧ Nonempty (M.Alg ≃ₙₐ[K] (classFamily1 α β).Alg)) ∨
    (∃ α : K, Nonempty (M.Alg ≃ₙₐ[K] (classFamily3OfRoot α 0 0 0).Alg)) := by
  by_cases hzero : ¬ NonAssocAlgebra.IsNonZeroMul M.Alg
  · -- Case 1: Zero multiplication (`dim(A²) = 0`) -> `classFamily3OfRoot 0 0 0 0`.
    rw [NonAssocAlgebra.isNonZeroMul_iff] at hzero
    push Not at hzero
    exact Or.inr ⟨0, ⟨algEquivOfBasisVectors M.e₁ M.e₂ (by simp)
      (by simp [hzero]) (by simp [hzero]) (by simp [hzero]) (by simp [hzero])⟩⟩
  · push Not at hzero
    by_cases hreg : ∃ u : M.Alg, leftMulDet u ≠ 0
    · -- Case 2: Unital commutative associative 2D algebra -> `classFamily1 α 1`.
      exact Or.inl (classify_structMatrix_of_exists_leftMulDet_ne_zero M hreg)
    · -- Case 3: Nonzero multiplication and `leftMulDet u = 0` for all `u : M.Alg`.
      push Not at hreg
      by_cases htr : ∃ u₀ : M.Alg, leftMulTrace u₀ ≠ 0
      · -- Subcase 3a: `∃ u₀, tr(L_{u₀}) ≠ 0` -> `classFamily3OfRoot 1 0 0 0`.
        exact Or.inr ⟨1, classify_structMatrix_of_leftMulDet_zero_exists_trace M hreg htr⟩
      · -- Subcase 3b: `leftMulDet u = 0` and `leftMulTrace u = 0` for all `u : M.Alg`.
        push Not at htr
        exact Or.inl (classify_structMatrix_of_nilpotent_nonzero M hzero hreg htr)

/-- Isomorphism classification of two-dimensional nearly associative algebras over any field `K`
of characteristic different from `2`: every two-dimensional nearly associative `K`-algebra `A` is
isomorphic to one of the three canonical structure-constants families `(classFamily1 α β).Alg`
with `(α, β) ≠ (0, 0)`, `(classFamily2 α β).Alg` with `(α, β) ≠ (0, 0)`, or
`(classFamily3OfRoot α β γ s).Alg` with `s * (s - γ) = α * β`. -/
theorem exists_algEquiv_twoDimClassification_field {K A : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [IsNearlyAssociative A] (hdim : Module.finrank K A = 2) :
    (∃ α β : K, (α, β) ≠ (0, 0) ∧ Nonempty (A ≃ₙₐ[K] (classFamily1 α β).Alg)) ∨
    (∃ α β : K, (α, β) ≠ (0, 0) ∧ Nonempty (A ≃ₙₐ[K] (classFamily2 α β).Alg)) ∨
    (∃ α β γ s : K, s * (s - γ) = α * β ∧
      Nonempty (A ≃ₙₐ[K] (classFamily3OfRoot α β γ s).Alg)) := by
  obtain ⟨M, ⟨e⟩⟩ := TwoDimAlgebra.exists_algEquiv_structMatrix hdim
  have : IsNearlyAssociative M.Alg := (isNearlyAssociative_algEquiv_congr e).mp ‹_›
  rcases classify_structMatrix_field M with ⟨α, β, hne, ⟨f⟩⟩ | ⟨α, ⟨f⟩⟩
  · exact Or.inl ⟨α, β, hne, ⟨e.trans f⟩⟩
  · exact Or.inr (Or.inr ⟨α, 0, 0, 0, by ring, ⟨e.trans f⟩⟩)

/-- Isomorphism classification of two-dimensional nearly associative algebras over `ℝ`: every
two-dimensional nearly associative `ℝ`-algebra `A` is isomorphic to `(classFamily1 α β).Alg` for
some `(α, β) ≠ (0, 0)`, to `(classFamily2 α β).Alg` for some `(α, β) ≠ (0, 0)`, or to
`(classFamily3Real α β γ).Alg` for some `α, β, γ : ℝ` satisfying `0 ≤ γ ^ 2 + 4 * α * β`. -/
theorem exists_algEquiv_twoDimClassification_real {A : Type*}
    [NonUnitalNonAssocRing A] [Module ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [IsNearlyAssociative A] (hdim : Module.finrank ℝ A = 2) :
    (∃ α β : ℝ, (α, β) ≠ (0, 0) ∧ Nonempty (A ≃ₙₐ[ℝ] (classFamily1 α β).Alg)) ∨
    (∃ α β : ℝ, (α, β) ≠ (0, 0) ∧ Nonempty (A ≃ₙₐ[ℝ] (classFamily2 α β).Alg)) ∨
    (∃ α β γ : ℝ, 0 ≤ γ ^ 2 + 4 * α * β ∧ Nonempty (A ≃ₙₐ[ℝ] (classFamily3Real α β γ).Alg)) := by
  obtain ⟨M, ⟨e⟩⟩ := TwoDimAlgebra.exists_algEquiv_structMatrix hdim
  have : IsNearlyAssociative M.Alg := (isNearlyAssociative_algEquiv_congr e).mp ‹_›
  rcases classify_structMatrix_field M with ⟨α, β, hne, ⟨f⟩⟩ | ⟨α, ⟨f⟩⟩
  · exact Or.inl ⟨α, β, hne, ⟨e.trans f⟩⟩
  · have h3 : classFamily3Real α 0 0 = classFamily3OfRoot α 0 0 0 := by
      rw [classFamily3Real_def]
      congr 1
      norm_num
    exact Or.inr (Or.inr ⟨α, 0, 0, by norm_num, ⟨h3 ▸ e.trans f⟩⟩)

/-- Sharpness of the discriminant hypothesis `0 ≤ γ ^ 2 + 4 * α * β` in
`isNearlyAssociative_classFamily3Real`: when `γ ^ 2 + 4 * α * β < 0` (for instance `α = 1`,
`β = -1`, `γ = 0`), `(classFamily3Real α β γ).Alg` is not nearly associative. -/
theorem not_isNearlyAssociative_classFamily3Real_of_neg_disc {α β γ : ℝ}
    (hneg : γ ^ 2 + 4 * α * β < 0) :
    ¬ IsNearlyAssociative (classFamily3Real α β γ).Alg := by
  rw [classFamily3Real_def, isNearlyAssociative_classFamily3OfRoot_iff,
    Real.sqrt_eq_zero_of_nonpos hneg.le]
  intro h
  have h0 : γ ^ 2 + 4 * α * β = 0 := by linear_combination -4 * h
  linarith

/-- Non-vacuity witness for `exists_algEquiv_twoDimClassification_real` on the canonical
two-dimensional real algebra `ℝ × ℝ` (`Module.finrank ℝ (ℝ × ℝ) = 2`). -/
theorem exists_algEquiv_twoDimClassification_real_prod :
    (∃ α β : ℝ, (α, β) ≠ (0, 0) ∧ Nonempty ((ℝ × ℝ) ≃ₙₐ[ℝ] (classFamily1 α β).Alg)) ∨
    (∃ α β : ℝ, (α, β) ≠ (0, 0) ∧ Nonempty ((ℝ × ℝ) ≃ₙₐ[ℝ] (classFamily2 α β).Alg)) ∨
    (∃ α β γ : ℝ, 0 ≤ γ ^ 2 + 4 * α * β ∧
      Nonempty ((ℝ × ℝ) ≃ₙₐ[ℝ] (classFamily3Real α β γ).Alg)) :=
  exists_algEquiv_twoDimClassification_real (by simp)

end Papers.arxiv_2101_12377
