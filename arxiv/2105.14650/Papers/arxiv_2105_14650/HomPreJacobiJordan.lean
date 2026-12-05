module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Attan, "Representations and
   O-operators of Hom-(pre)-Jacobi-Jordan algebras", arXiv:2105.14650 (v1),
   https://arxiv.org/abs/2105.14650. Original paper copyright (c) 2021 Sylvain Attan, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_14650.RepHomJacobiJordan

/-!
# Hom-Pre-Jacobi–Jordan Algebras (`arXiv:2105.14650`)

Formalization of `arXiv:2105.14650v1` (`main.tex`, lines 441–524):
anti-Hom-associators, anti-Hom-associative algebras, two-way counterexamples between
Hom-associativity and anti-Hom-associativity, left and right Hom-pre-Jacobi–Jordan algebras,
opposite duality, Yau twisting by $\beta^n$ and $\alpha^n$, sub-adjacent Hom-Jacobi–Jordan
algebras `H.plus`, the left-multiplication representation characterization, and a concrete
4-dimensional nontrivial regular left Hom-pre-Jacobi–Jordan witness.

## Main declarations

- `antiHomAssociator`, `antiHomAssociator_def`, `antiHomAssociator_apply`,
  `IsAntiHomAssociative`, `isAntiHomAssociative_def`, `isAntiHomAssociative_iff`,
  `isAntiHomAssociative_iff_mul_assoc_twist`, `isAntiHomAssociative_ofNonUnitalAlg_iff`:
  anti-Hom-associators and anti-Hom-associative algebras (`main.tex`, lines 446–454,
  ``).
- `homAssociative_not_antiHomAssociative`, `antiAssocThreeHomAlg`,
  `antiHomAssociative_not_homAssociative`: two-way counterexamples refuting the remark at
  `main.tex`, line 455.
- `IsLeftHomPreJacobiJordan`, `isLeftHomPreJacobiJordan_iff`,
  `isLeftHomPreJacobiJordan_iff_antiCommutator`, `isLeftHomPreJacobiJordan_ofNonUnitalAlg_iff`,
  `IsRightHomPreJacobiJordan`, `isRightHomPreJacobiJordan_iff`,
  `isRightHomPreJacobiJordan_iff_antiCommutator`, `isRightHomPreJacobiJordan_ofNonUnitalAlg_iff`,
  `IsAntiHomAssociative.toIsLeftHomPreJacobiJordan`,
  `IsAntiHomAssociative.toIsRightHomPreJacobiJordan`,
  `isLeftHomPreJacobiJordan_of_antiAssociative`, `isRightHomPreJacobiJordan_of_antiAssociative`,
  `opHomAlg`, `isLeftHomPreJacobiJordan_iff_op_isRightHomPreJacobiJordan`,
  `isRightHomPreJacobiJordan_iff_op_isLeftHomPreJacobiJordan`: left/right Hom-pre-Jacobi–Jordan
  algebras, anti-associative inclusions, and opposite duality (`main.tex`, lines 457–487,
  ``, ``, ``).
- `IsLeftHomPreJacobiJordan.yauTwist_pow`, `IsLeftHomPreJacobiJordan.yauTwist_self_pow`,
  `IsRightHomPreJacobiJordan.yauTwist_pow`, `IsRightHomPreJacobiJordan.yauTwist_self_pow`,
  `nonUnitalAlgEndToHomAlgHom`, `isLeftHomPreJacobiJordan_ofNonUnitalAlg_yauTwist_pow`,
  `isRightHomPreJacobiJordan_ofNonUnitalAlg_yauTwist_pow`: Yau twisting by $\beta^n$ and
  $\alpha^n$ (`main.tex`, lines 489–497).
- `IsLeftHomPreJacobiJordan.plus_isHomJacobiJordan`,
  `IsRightHomPreJacobiJordan.plus_isHomJacobiJordan`,
  `isLeftHomPreJacobiJordan_iff_plus_and_mul_isHomJJRepr`: sub-adjacent Hom-Jacobi–Jordan
  algebra `H.plus` and left-multiplication representation equivalence (`main.tex`, lines 498–524,
  ``, ``).
- `leftPreJJTwist`, `leftPreJJTwistEquiv`, `leftPreJJMul`, `leftPreJJHomAlg`,
  `leftPreJJ_witness`, `leftPreJJMul_nonAssociative`: 4-dimensional nontrivial regular
  non-associative left Hom-pre-Jacobi–Jordan $\mathbb{Q}$-algebra witness.

## Source correspondence

- `main.tex` (`arXiv:2105.14650v1`, lines 441–524):
  - Lines 446–454 (``): anti-Hom-associator and anti-Hom-associative algebras.
  - Line 455: erroneous claim that every Hom-associative algebra is anti-Hom-associative.
  - Lines 457–487 (``, ``, ``): left/right
    Hom-pre-Jacobi–Jordan algebras, $\alpha = \mathrm{id}$ specialization, and opposite duality.
  - Lines 489–497: Yau twisting by $\beta^n$, $\alpha^n$, and ordinary algebra endomorphisms.
  - Lines 498–524 (``, ``): sub-adjacent Hom-Jacobi–Jordan algebra
    and left-multiplication representation characterization.

## Formalization Notes

- Line 455 asserts that *"Clearly, any Hom-associative algebra is an anti-Hom-associative
  algebra"*; this fails in general (and conversely anti-Hom-associative need not be
  Hom-associative), witnessed by `homAssociative_not_antiHomAssociative` and
  `antiHomAssociative_not_homAssociative`.
- Line 467 (``) prints $x \star y = x \cdot y = y \cdot x$ where
  $x \star y = x \cdot y + y \cdot x$ is meant.
- Lines 485–486 repeat *"left Hom-pre-Jacobi-Jordan algebras"* where the second occurrence
  refers to right Hom-pre-Jacobi–Jordan algebras.
-/

public section

namespace Papers.arxiv_2105_14650

/-! ### 1. Anti-Hom-associators and anti-Hom-associative algebras -/

section AntiHomAssociator

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- The *anti-Hom-associator* of a multiplicative Hom-algebra `H : HomAlgebra R A`, defined by
$(x \cdot y) \cdot \alpha(z) + \alpha(x) \cdot (y \cdot z)$ (``). -/
@[expose] def antiHomAssociator (H : HomAlgebra R A) (x y z : A) : A :=
  H.mul (H.mul x y) (H.twist z) + H.mul (H.twist x) (H.mul y z)

/-- Definitional unfolding of `antiHomAssociator`. -/
theorem antiHomAssociator_def (H : HomAlgebra R A) (x y z : A) :
    antiHomAssociator H x y z = H.mul (H.mul x y) (H.twist z) + H.mul (H.twist x) (H.mul y z) :=
  rfl

/-- Evaluation of `antiHomAssociator`. -/
@[simp, grind =]
theorem antiHomAssociator_apply (H : HomAlgebra R A) (x y z : A) :
    antiHomAssociator H x y z = H.mul (H.mul x y) (H.twist z) + H.mul (H.twist x) (H.mul y z) :=
  rfl

/-- Vanishing of `antiHomAssociator` in the first argument. -/
theorem antiHomAssociator_zero_left (H : HomAlgebra R A) (y z : A) :
    antiHomAssociator H 0 y z = 0 := by
  simp [antiHomAssociator_apply]

/-- Vanishing of `antiHomAssociator` in the second argument. -/
theorem antiHomAssociator_zero_mid (H : HomAlgebra R A) (x z : A) :
    antiHomAssociator H x 0 z = 0 := by
  simp [antiHomAssociator_apply]

/-- Vanishing of `antiHomAssociator` in the third argument. -/
theorem antiHomAssociator_zero_right (H : HomAlgebra R A) (x y : A) :
    antiHomAssociator H x y 0 = 0 := by
  simp [antiHomAssociator_apply]

/-- Additivity of `antiHomAssociator` in its first argument. -/
theorem antiHomAssociator_add_left (H : HomAlgebra R A) (x₁ x₂ y z : A) :
    antiHomAssociator H (x₁ + x₂) y z =
      antiHomAssociator H x₁ y z + antiHomAssociator H x₂ y z := by
  simp only [antiHomAssociator_apply, map_add, LinearMap.add_apply]
  abel

/-- Additivity of `antiHomAssociator` in its second argument. -/
theorem antiHomAssociator_add_mid (H : HomAlgebra R A) (x y₁ y₂ z : A) :
    antiHomAssociator H x (y₁ + y₂) z =
      antiHomAssociator H x y₁ z + antiHomAssociator H x y₂ z := by
  simp only [antiHomAssociator_apply, map_add, LinearMap.add_apply]
  abel

/-- Additivity of `antiHomAssociator` in its third argument. -/
theorem antiHomAssociator_add_right (H : HomAlgebra R A) (x y z₁ z₂ : A) :
    antiHomAssociator H x y (z₁ + z₂) =
      antiHomAssociator H x y z₁ + antiHomAssociator H x y z₂ := by
  simp only [antiHomAssociator_apply, map_add]
  abel

/-- Scalar homogeneity of `antiHomAssociator` in its first argument. -/
theorem antiHomAssociator_smul_left (H : HomAlgebra R A) (r : R) (x y z : A) :
    antiHomAssociator H (r • x) y z = r • antiHomAssociator H x y z := by
  simp only [antiHomAssociator_apply, map_smul, LinearMap.smul_apply, smul_add]

/-- Scalar homogeneity of `antiHomAssociator` in its second argument. -/
theorem antiHomAssociator_smul_mid (H : HomAlgebra R A) (r : R) (x y z : A) :
    antiHomAssociator H x (r • y) z = r • antiHomAssociator H x y z := by
  simp only [antiHomAssociator_apply, map_smul, LinearMap.smul_apply, smul_add]

/-- Scalar homogeneity of `antiHomAssociator` in its third argument. -/
theorem antiHomAssociator_smul_right (H : HomAlgebra R A) (r : R) (x y z : A) :
    antiHomAssociator H x y (r • z) = r • antiHomAssociator H x y z := by
  simp only [antiHomAssociator_apply, map_smul, smul_add]

/-- Commutation of `H.twist` with `antiHomAssociator`. -/
theorem map_twist_antiHomAssociator (H : HomAlgebra R A) (x y z : A) :
    H.twist (antiHomAssociator H x y z) =
      antiHomAssociator H (H.twist x) (H.twist y) (H.twist z) := by
  simp [antiHomAssociator_apply]

/-- Commutation of `H.twistPow n` with `antiHomAssociator`. -/
theorem map_twistPow_antiHomAssociator (H : HomAlgebra R A) (n : ℕ) (x y z : A) :
    H.twistPow n (antiHomAssociator H x y z) =
      antiHomAssociator H (H.twistPow n x) (H.twistPow n y) (H.twistPow n z) := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [HomModule.twistPow_succ_apply, ih, map_twist_antiHomAssociator]

/-- Evaluation of `antiHomAssociator` on an untwisted ordinary non-unital algebra
`HomAlgebra.ofNonUnitalAlg R A₀`. -/
@[simp, grind =]
theorem ofNonUnitalAlg_antiHomAssociator {A₀ : Type*} [NonUnitalNonAssocRing A₀] [Module R A₀]
    [IsScalarTower R A₀ A₀] [SMulCommClass R A₀ A₀] (x y z : A₀) :
    antiHomAssociator (HomAlgebra.ofNonUnitalAlg R A₀) x y z = x * y * z + x * (y * z) :=
  rfl

/-- A multiplicative Hom-algebra `H` is *anti-Hom-associative* if its anti-Hom-associator vanishes
everywhere (`main.tex`, lines 452–453). -/
@[expose] def IsAntiHomAssociative (H : HomAlgebra R A) : Prop :=
  ∀ x y z : A, antiHomAssociator H x y z = 0

/-- Definitional unfolding of `IsAntiHomAssociative`. -/
theorem isAntiHomAssociative_def (H : HomAlgebra R A) :
    IsAntiHomAssociative H = ∀ x y z : A, antiHomAssociator H x y z = 0 :=
  rfl

/-- Characterization of `IsAntiHomAssociative`. -/
@[simp, grind =]
theorem isAntiHomAssociative_iff (H : HomAlgebra R A) :
    IsAntiHomAssociative H ↔ ∀ x y z : A, antiHomAssociator H x y z = 0 :=
  Iff.rfl

/-- Vanishing of `antiHomAssociator` in an anti-Hom-associative algebra. -/
theorem IsAntiHomAssociative.antiHomAssociator_eq_zero {H : HomAlgebra R A}
    (hH : IsAntiHomAssociative H) (x y z : A) : antiHomAssociator H x y z = 0 :=
  hH x y z

/-- Equality form of anti-Hom-associativity: `(x * y) * α(z) = -(α(x) * (y * z))`. -/
theorem isAntiHomAssociative_iff_mul_assoc_twist (H : HomAlgebra R A) :
    IsAntiHomAssociative H ↔
      ∀ x y z : A, H.mul (H.mul x y) (H.twist z) = -(H.mul (H.twist x) (H.mul y z)) := by
  rw [isAntiHomAssociative_iff]
  refine forall₃_congr fun x y z ↦ ?_
  rw [antiHomAssociator_apply, add_eq_zero_iff_eq_neg]

/-- Reduction of `IsAntiHomAssociative` at $\alpha = \mathrm{id}$ to ordinary
anti-associativity. -/
theorem isAntiHomAssociative_ofNonUnitalAlg_iff {A₀ : Type*} [NonUnitalNonAssocRing A₀]
    [Module R A₀] [IsScalarTower R A₀ A₀] [SMulCommClass R A₀ A₀] :
    IsAntiHomAssociative (HomAlgebra.ofNonUnitalAlg R A₀) ↔
      ∀ x y z : A₀, (x * y) * z = -(x * (y * z)) := by
  rw [isAntiHomAssociative_iff]
  refine forall₃_congr fun x y z ↦ ?_
  rw [ofNonUnitalAlg_antiHomAssociator, add_eq_zero_iff_eq_neg]

end AntiHomAssociator

section AntiHomAssociativeErratum

/-- Erratum (`main.tex`, line 455): `HomAlgebra.ofNonUnitalAlg ℚ ℚ` is Hom-associative but not
anti-Hom-associative. -/
theorem homAssociative_not_antiHomAssociative :
    (HomAlgebra.ofNonUnitalAlg ℚ ℚ).IsHomAssociative ∧
      ¬ IsAntiHomAssociative (HomAlgebra.ofNonUnitalAlg ℚ ℚ) := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have h1 := h.antiHomAssociator_eq_zero 1 1 1
  simp only [ofNonUnitalAlg_antiHomAssociator] at h1
  norm_num at h1

/-- Three-dimensional untwisted Hom-algebra over `ℚ` with product
`(x₀, x₁, x₂) * (y₀, y₁, y₂) = (0, x₀ y₀, x₁ y₀ - x₀ y₁)`, which is anti-Hom-associative but not
Hom-associative. -/
@[expose] def antiAssocThreeHomAlg : HomAlgebra ℚ (ℚ × ℚ × ℚ) where
  twist := LinearMap.id
  mul :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (0, x.1 * y.1, x.2.1 * y.1 - x.1 * y.2.1)
          map_add' := fun y₁ y₂ ↦ by ext <;> simp <;> ring
          map_smul' := fun r y ↦ by ext <;> simp <;> ring }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by ext <;> simp <;> ring
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by ext <;> simp <;> ring }
  map_mul' _ _ := rfl

/-- The twisting map of `antiAssocThreeHomAlg` is `LinearMap.id`. -/
theorem antiAssocThreeHomAlg_twist : antiAssocThreeHomAlg.twist = LinearMap.id :=
  rfl

/-- Evaluation of the twist map of `antiAssocThreeHomAlg`. -/
@[simp, grind =]
theorem antiAssocThreeHomAlg_twist_apply (x : ℚ × ℚ × ℚ) :
    antiAssocThreeHomAlg.twist x = x :=
  rfl

/-- Evaluation of the multiplication of `antiAssocThreeHomAlg`. -/
@[simp, grind =]
theorem antiAssocThreeHomAlg_mul_apply (x y : ℚ × ℚ × ℚ) :
    antiAssocThreeHomAlg.mul x y = (0, x.1 * y.1, x.2.1 * y.1 - x.1 * y.2.1) :=
  rfl

/-- Converse erratum witness (`main.tex`, line 455): `antiAssocThreeHomAlg` is a nontrivial
anti-Hom-associative `ℚ`-algebra that is not Hom-associative. -/
theorem antiHomAssociative_not_homAssociative :
    Nontrivial (ℚ × ℚ × ℚ) ∧
      IsAntiHomAssociative antiAssocThreeHomAlg ∧
      ¬ antiAssocThreeHomAlg.IsHomAssociative := by
  refine ⟨inferInstance, ?_, fun h ↦ ?_⟩
  · rw [isAntiHomAssociative_iff]
    intro x y z
    ext <;> simp; ring
  · have hz := h.homAssociator_eq_zero (1, 0, 0) (1, 0, 0) (1, 0, 0)
    have h3 := congrArg (fun p : ℚ × ℚ × ℚ ↦ p.2.2) hz
    simp [HomAlgebra.homAssociator_def] at h3

end AntiHomAssociativeErratum

/-! ### 2. Left and right Hom-pre-Jacobi–Jordan algebras and opposite duality -/

section HomPreJacobiJordanDefs

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- A multiplicative Hom-algebra `H` is a *left Hom-pre-Jacobi–Jordan algebra* if its
anti-Hom-associator is left skew-symmetric (``):
`antiHomAssociator H x y z = -antiHomAssociator H y x z`. -/
@[expose] def IsLeftHomPreJacobiJordan (H : HomAlgebra R A) : Prop :=
  ∀ x y z : A, antiHomAssociator H x y z = -antiHomAssociator H y x z

/-- Definitional unfolding of `IsLeftHomPreJacobiJordan`. -/
theorem isLeftHomPreJacobiJordan_def (H : HomAlgebra R A) :
    IsLeftHomPreJacobiJordan H =
      ∀ x y z : A, antiHomAssociator H x y z = -antiHomAssociator H y x z :=
  rfl

/-- Characterization of `IsLeftHomPreJacobiJordan`. -/
@[simp, grind =]
theorem isLeftHomPreJacobiJordan_iff (H : HomAlgebra R A) :
    IsLeftHomPreJacobiJordan H ↔
      ∀ x y z : A, antiHomAssociator H x y z = -antiHomAssociator H y x z :=
  Iff.rfl

/-- Left skew-symmetry of `antiHomAssociator` in a left Hom-pre-Jacobi–Jordan algebra. -/
theorem IsLeftHomPreJacobiJordan.antiHomAssociator_swap {H : HomAlgebra R A}
    (hH : IsLeftHomPreJacobiJordan H) (x y z : A) :
    antiHomAssociator H x y z = -antiHomAssociator H y x z :=
  hH x y z

/-- Anticommutator characterization `` of `IsLeftHomPreJacobiJordan`
(`main.tex`, lines 463–468). -/
theorem isLeftHomPreJacobiJordan_iff_antiCommutator (H : HomAlgebra R A) :
    IsLeftHomPreJacobiJordan H ↔
      ∀ x y z : A,
        H.mul (H.mul x y + H.mul y x) (H.twist z) =
          -(H.mul (H.twist x) (H.mul y z)) - H.mul (H.twist y) (H.mul x z) := by
  rw [isLeftHomPreJacobiJordan_iff]
  refine forall₃_congr fun x y z ↦ ?_
  simp only [antiHomAssociator_apply, map_add, LinearMap.add_apply]
  rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, eq_neg_iff_add_eq_zero]
  constructor
  · intro h; rw [← h]; abel
  · intro h; rw [← h]; abel

/-- Reduction of `IsLeftHomPreJacobiJordan` at $\alpha = \mathrm{id}$ to an ordinary left
pre-Jacobi–Jordan algebra (`main.tex`, line 480). -/
theorem isLeftHomPreJacobiJordan_ofNonUnitalAlg_iff {A₀ : Type*} [NonUnitalNonAssocRing A₀]
    [Module R A₀] [IsScalarTower R A₀ A₀] [SMulCommClass R A₀ A₀] :
    IsLeftHomPreJacobiJordan (HomAlgebra.ofNonUnitalAlg R A₀) ↔
      ∀ x y z : A₀, (x * y) * z + x * (y * z) = -((y * x) * z + y * (x * z)) := by
  rw [isLeftHomPreJacobiJordan_iff]
  refine forall₃_congr fun x y z ↦ ?_
  simp only [ofNonUnitalAlg_antiHomAssociator]

/-- A multiplicative Hom-algebra `H` is a *right Hom-pre-Jacobi–Jordan algebra* if its
anti-Hom-associator is right skew-symmetric (``):
`antiHomAssociator H x y z = -antiHomAssociator H x z y`. -/
@[expose] def IsRightHomPreJacobiJordan (H : HomAlgebra R A) : Prop :=
  ∀ x y z : A, antiHomAssociator H x y z = -antiHomAssociator H x z y

/-- Definitional unfolding of `IsRightHomPreJacobiJordan`. -/
theorem isRightHomPreJacobiJordan_def (H : HomAlgebra R A) :
    IsRightHomPreJacobiJordan H =
      ∀ x y z : A, antiHomAssociator H x y z = -antiHomAssociator H x z y :=
  rfl

/-- Characterization of `IsRightHomPreJacobiJordan`. -/
@[simp, grind =]
theorem isRightHomPreJacobiJordan_iff (H : HomAlgebra R A) :
    IsRightHomPreJacobiJordan H ↔
      ∀ x y z : A, antiHomAssociator H x y z = -antiHomAssociator H x z y :=
  Iff.rfl

/-- Right skew-symmetry of `antiHomAssociator` in a right Hom-pre-Jacobi–Jordan algebra. -/
theorem IsRightHomPreJacobiJordan.antiHomAssociator_swap {H : HomAlgebra R A}
    (hH : IsRightHomPreJacobiJordan H) (x y z : A) :
    antiHomAssociator H x y z = -antiHomAssociator H x z y :=
  hH x y z

/-- Anticommutator characterization of `IsRightHomPreJacobiJordan` (`main.tex`, lines 474–477).
-/
theorem isRightHomPreJacobiJordan_iff_antiCommutator (H : HomAlgebra R A) :
    IsRightHomPreJacobiJordan H ↔
      ∀ x y z : A,
        H.mul (H.twist x) (H.mul y z + H.mul z y) =
          -(H.mul (H.mul x y) (H.twist z)) - H.mul (H.mul x z) (H.twist y) := by
  rw [isRightHomPreJacobiJordan_iff]
  refine forall₃_congr fun x y z ↦ ?_
  simp only [antiHomAssociator_apply, map_add]
  rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, eq_neg_iff_add_eq_zero]
  constructor
  · intro h; rw [← h]; abel
  · intro h; rw [← h]; abel

/-- Reduction of `IsRightHomPreJacobiJordan` at $\alpha = \mathrm{id}$ to an ordinary right
pre-Jacobi–Jordan algebra (`main.tex`, line 480). -/
theorem isRightHomPreJacobiJordan_ofNonUnitalAlg_iff {A₀ : Type*} [NonUnitalNonAssocRing A₀]
    [Module R A₀] [IsScalarTower R A₀ A₀] [SMulCommClass R A₀ A₀] :
    IsRightHomPreJacobiJordan (HomAlgebra.ofNonUnitalAlg R A₀) ↔
      ∀ x y z : A₀, (x * y) * z + x * (y * z) = -((x * z) * y + x * (z * y)) := by
  rw [isRightHomPreJacobiJordan_iff]
  refine forall₃_congr fun x y z ↦ ?_
  simp only [ofNonUnitalAlg_antiHomAssociator]

/-- Every anti-Hom-associative algebra is a left Hom-pre-Jacobi–Jordan algebra. -/
theorem IsAntiHomAssociative.toIsLeftHomPreJacobiJordan {H : HomAlgebra R A}
    (hH : IsAntiHomAssociative H) : IsLeftHomPreJacobiJordan H :=
  fun x y z ↦ by
    rw [hH.antiHomAssociator_eq_zero x y z, hH.antiHomAssociator_eq_zero y x z, neg_zero]

/-- Every anti-Hom-associative algebra is a right Hom-pre-Jacobi–Jordan algebra. -/
theorem IsAntiHomAssociative.toIsRightHomPreJacobiJordan {H : HomAlgebra R A}
    (hH : IsAntiHomAssociative H) : IsRightHomPreJacobiJordan H :=
  fun x y z ↦ by
    rw [hH.antiHomAssociator_eq_zero x y z, hH.antiHomAssociator_eq_zero x z y, neg_zero]

/-- Remark (`main.tex`, line 482): any ordinary anti-associative algebra is a left
Hom-pre-Jacobi–Jordan algebra with $\alpha = \mathrm{id}$. -/
theorem isLeftHomPreJacobiJordan_of_antiAssociative {A₀ : Type*} [NonUnitalNonAssocRing A₀]
    [Module R A₀] [IsScalarTower R A₀ A₀] [SMulCommClass R A₀ A₀]
    (hanti : ∀ x y z : A₀, (x * y) * z = -(x * (y * z))) :
    IsLeftHomPreJacobiJordan (HomAlgebra.ofNonUnitalAlg R A₀) :=
  (isAntiHomAssociative_ofNonUnitalAlg_iff.mpr hanti).toIsLeftHomPreJacobiJordan

/-- Remark (`main.tex`, line 482): any ordinary anti-associative algebra is a right
Hom-pre-Jacobi–Jordan algebra with $\alpha = \mathrm{id}$. -/
theorem isRightHomPreJacobiJordan_of_antiAssociative {A₀ : Type*} [NonUnitalNonAssocRing A₀]
    [Module R A₀] [IsScalarTower R A₀ A₀] [SMulCommClass R A₀ A₀]
    (hanti : ∀ x y z : A₀, (x * y) * z = -(x * (y * z))) :
    IsRightHomPreJacobiJordan (HomAlgebra.ofNonUnitalAlg R A₀) :=
  (isAntiHomAssociative_ofNonUnitalAlg_iff.mpr hanti).toIsRightHomPreJacobiJordan

/-- The opposite Hom-algebra `opHomAlg H` of a multiplicative Hom-algebra `H`, with reversed
multiplication `x ⊥ y := H.mul y x` and the same twisting map `H.twist` (`main.tex`,
lines 483–485). -/
@[expose] def opHomAlg (H : HomAlgebra R A) : HomAlgebra R A where
  twist := H.twist
  mul := H.mul.flip
  map_mul' x y := H.map_mul y x

/-- The underlying Hom-module of `opHomAlg H` is `H.toHomModule`. -/
theorem opHomAlg_toHomModule (H : HomAlgebra R A) : (opHomAlg H).toHomModule = H.toHomModule :=
  rfl

/-- The twisting map of `opHomAlg H` is `H.twist`. -/
@[simp, grind =]
theorem opHomAlg_twist (H : HomAlgebra R A) : (opHomAlg H).twist = H.twist :=
  rfl

/-- Evaluation of the opposite multiplication `(opHomAlg H).mul x y = H.mul y x`. -/
@[simp, grind =]
theorem opHomAlg_mul_apply (H : HomAlgebra R A) (x y : A) :
    (opHomAlg H).mul x y = H.mul y x :=
  rfl

/-- Taking the opposite Hom-algebra twice recovers `H`. -/
@[simp, grind =]
theorem opHomAlg_opHomAlg (H : HomAlgebra R A) : opHomAlg (opHomAlg H) = H :=
  HomAlgebra.ext rfl (LinearMap.ext₂ fun _ _ ↦ rfl)

/-- The anti-Hom-associator of `opHomAlg H` reverses argument order:
`antiHomAssociator (opHomAlg H) x y z = antiHomAssociator H z y x`. -/
theorem opHomAlg_antiHomAssociator (H : HomAlgebra R A) (x y z : A) :
    antiHomAssociator (opHomAlg H) x y z = antiHomAssociator H z y x := by
  simp only [antiHomAssociator_apply, opHomAlg_mul_apply, opHomAlg_twist]
  exact add_comm _ _

/-- The plus Hom-algebra of `opHomAlg H` coincides with `H.plus`. -/
theorem opHomAlg_plus (H : HomAlgebra R A) : (opHomAlg H).plus = H.plus :=
  HomAlgebra.ext rfl (LinearMap.ext₂ fun x y ↦ by
    simp only [HomAlgebra.plus_mul_apply, opHomAlg_mul_apply]
    exact add_comm _ _)

/-- Opposite duality (`main.tex`, lines 483–487): `H` is left Hom-pre-Jacobi–Jordan if and
only if `opHomAlg H` is right Hom-pre-Jacobi–Jordan. -/
theorem isLeftHomPreJacobiJordan_iff_op_isRightHomPreJacobiJordan (H : HomAlgebra R A) :
    IsLeftHomPreJacobiJordan H ↔ IsRightHomPreJacobiJordan (opHomAlg H) := by
  rw [isLeftHomPreJacobiJordan_iff, isRightHomPreJacobiJordan_iff]
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · simpa only [opHomAlg_antiHomAssociator] using h z y x
  · have hz := h z y x
    simpa only [opHomAlg_antiHomAssociator] using hz

/-- Opposite duality (`main.tex`, lines 483–487): `H` is right Hom-pre-Jacobi–Jordan if and
only if `opHomAlg H` is left Hom-pre-Jacobi–Jordan. -/
theorem isRightHomPreJacobiJordan_iff_op_isLeftHomPreJacobiJordan (H : HomAlgebra R A) :
    IsRightHomPreJacobiJordan H ↔ IsLeftHomPreJacobiJordan (opHomAlg H) := by
  rw [isLeftHomPreJacobiJordan_iff_op_isRightHomPreJacobiJordan, opHomAlg_opHomAlg]

end HomPreJacobiJordanDefs

/-! ### 3. Yau twisting by $\beta^n$ and $\alpha^n$ -/

section YauTwist

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- The anti-Hom-associator of `yauTwistPow H β n` equals
`β^(2n) (antiHomAssociator H x y z)`. -/
theorem yauTwistPow_antiHomAssociator (H : HomAlgebra R A) (β : HomAlgebraHom H H) (n : ℕ)
    (x y z : A) :
    antiHomAssociator (yauTwistPow H β n) x y z =
      (β.toLinearMap ^ n) ((β.toLinearMap ^ n) (antiHomAssociator H x y z)) := by
  simp only [antiHomAssociator_apply, yauTwistPow_mul_apply, yauTwistPow_twist,
    LinearMap.comp_apply, map_add]
  rw [← homAlgHom_pow_map_mul β n, ← homAlgHom_pow_map_mul β n]

/-- The twisting map of `yauTwistPow H (twistHomAlgHom H) n` equals `H.twist ^ (n + 1)`. -/
theorem yauTwistPow_self_twist (H : HomAlgebra R A) (n : ℕ) :
    (yauTwistPow H (twistHomAlgHom H) n).twist = H.twist ^ (n + 1) := by
  rw [yauTwistPow_twist, pow_succ, Module.End.mul_eq_comp]
  rfl

/-- Yau twisting (`main.tex`, lines 489–493): if `H` is left Hom-pre-Jacobi–Jordan and
`β : HomAlgebraHom H H`, then `yauTwistPow H β n` is left Hom-pre-Jacobi–Jordan for every
$n \in \mathbb{N}$. -/
theorem IsLeftHomPreJacobiJordan.yauTwist_pow {H : HomAlgebra R A}
    (hH : IsLeftHomPreJacobiJordan H) (β : HomAlgebraHom H H) (n : ℕ) :
    IsLeftHomPreJacobiJordan (yauTwistPow H β n) := by
  rw [isLeftHomPreJacobiJordan_iff]
  intro x y z
  rw [yauTwistPow_antiHomAssociator, yauTwistPow_antiHomAssociator, hH.antiHomAssociator_swap,
    map_neg, map_neg]

/-- Self-twisting (`main.tex`, lines 491–493): if `H` is left Hom-pre-Jacobi–Jordan, then
`yauTwistPow H (twistHomAlgHom H) n` is left Hom-pre-Jacobi–Jordan for every $n$. -/
theorem IsLeftHomPreJacobiJordan.yauTwist_self_pow {H : HomAlgebra R A}
    (hH : IsLeftHomPreJacobiJordan H) (n : ℕ) :
    IsLeftHomPreJacobiJordan (yauTwistPow H (twistHomAlgHom H) n) :=
  hH.yauTwist_pow (twistHomAlgHom H) n

/-- Right Hom-pre-Jacobi–Jordan analogue of `IsLeftHomPreJacobiJordan.yauTwist_pow`. -/
theorem IsRightHomPreJacobiJordan.yauTwist_pow {H : HomAlgebra R A}
    (hH : IsRightHomPreJacobiJordan H) (β : HomAlgebraHom H H) (n : ℕ) :
    IsRightHomPreJacobiJordan (yauTwistPow H β n) := by
  rw [isRightHomPreJacobiJordan_iff]
  intro x y z
  rw [yauTwistPow_antiHomAssociator, yauTwistPow_antiHomAssociator, hH.antiHomAssociator_swap,
    map_neg, map_neg]

/-- Right Hom-pre-Jacobi–Jordan analogue of `IsLeftHomPreJacobiJordan.yauTwist_self_pow`. -/
theorem IsRightHomPreJacobiJordan.yauTwist_self_pow {H : HomAlgebra R A}
    (hH : IsRightHomPreJacobiJordan H) (n : ℕ) :
    IsRightHomPreJacobiJordan (yauTwistPow H (twistHomAlgHom H) n) :=
  hH.yauTwist_pow (twistHomAlgHom H) n

/-- Viewing a non-unital algebra endomorphism `β : A₀ →ₙₐ[R] A₀` as a Hom-algebra
self-morphism on `HomAlgebra.ofNonUnitalAlg R A₀`. -/
@[expose] def nonUnitalAlgEndToHomAlgHom {A₀ : Type*} [NonUnitalNonAssocRing A₀] [Module R A₀]
    [IsScalarTower R A₀ A₀] [SMulCommClass R A₀ A₀] (β : A₀ →ₙₐ[R] A₀) :
    HomAlgebraHom (HomAlgebra.ofNonUnitalAlg R A₀) (HomAlgebra.ofNonUnitalAlg R A₀) where
  toLinearMap :=
    { toFun := β
      map_add' := map_add β
      map_smul' := map_smul β }
  map_twist' _ := rfl
  map_mul' x y := map_mul β x y

/-- Definitional unfolding of `nonUnitalAlgEndToHomAlgHom`. -/
theorem nonUnitalAlgEndToHomAlgHom_def {A₀ : Type*} [NonUnitalNonAssocRing A₀] [Module R A₀]
    [IsScalarTower R A₀ A₀] [SMulCommClass R A₀ A₀] (β : A₀ →ₙₐ[R] A₀) :
    (nonUnitalAlgEndToHomAlgHom β).toLinearMap = (β : A₀ →ₗ[R] A₀) :=
  LinearMap.ext fun _ ↦ rfl

/-- Evaluation of `nonUnitalAlgEndToHomAlgHom`. -/
@[simp, grind =]
theorem nonUnitalAlgEndToHomAlgHom_apply {A₀ : Type*} [NonUnitalNonAssocRing A₀] [Module R A₀]
    [IsScalarTower R A₀ A₀] [SMulCommClass R A₀ A₀] (β : A₀ →ₙₐ[R] A₀) (x : A₀) :
    nonUnitalAlgEndToHomAlgHom β x = β x :=
  rfl

/-- Example (`main.tex`, lines 494–497): twisting an ordinary left pre-Jacobi–Jordan algebra `A₀`
by the $n$-th iterate of an algebra endomorphism `β : A₀ →ₙₐ[R] A₀` yields a left
Hom-pre-Jacobi–Jordan algebra for every $n \in \mathbb{N}$. -/
theorem isLeftHomPreJacobiJordan_ofNonUnitalAlg_yauTwist_pow {A₀ : Type*}
    [NonUnitalNonAssocRing A₀] [Module R A₀] [IsScalarTower R A₀ A₀] [SMulCommClass R A₀ A₀]
    (hpre : ∀ x y z : A₀, (x * y) * z + x * (y * z) = -((y * x) * z + y * (x * z)))
    (β : A₀ →ₙₐ[R] A₀) (n : ℕ) :
    IsLeftHomPreJacobiJordan
      (yauTwistPow (HomAlgebra.ofNonUnitalAlg R A₀) (nonUnitalAlgEndToHomAlgHom β) n) :=
  (isLeftHomPreJacobiJordan_ofNonUnitalAlg_iff.mpr hpre).yauTwist_pow
    (nonUnitalAlgEndToHomAlgHom β) n

/-- Right pre-Jacobi–Jordan analogue of `isLeftHomPreJacobiJordan_ofNonUnitalAlg_yauTwist_pow`.
-/
theorem isRightHomPreJacobiJordan_ofNonUnitalAlg_yauTwist_pow {A₀ : Type*}
    [NonUnitalNonAssocRing A₀] [Module R A₀] [IsScalarTower R A₀ A₀] [SMulCommClass R A₀ A₀]
    (hpre : ∀ x y z : A₀, (x * y) * z + x * (y * z) = -((x * z) * y + x * (z * y)))
    (β : A₀ →ₙₐ[R] A₀) (n : ℕ) :
    IsRightHomPreJacobiJordan
      (yauTwistPow (HomAlgebra.ofNonUnitalAlg R A₀) (nonUnitalAlgEndToHomAlgHom β) n) :=
  (isRightHomPreJacobiJordan_ofNonUnitalAlg_iff.mpr hpre).yauTwist_pow
    (nonUnitalAlgEndToHomAlgHom β) n

/-- Specialization at `n = 1` using `HomAlgebra.ofNonUnitalAlgTwist`: twisting an ordinary left
pre-Jacobi–Jordan algebra `A₀` along `β : A₀ →ₙₐ[R] A₀` yields a left Hom-pre-Jacobi–Jordan
algebra. -/
theorem isLeftHomPreJacobiJordan_ofNonUnitalAlgTwist {A₀ : Type*}
    [NonUnitalNonAssocRing A₀] [Module R A₀] [IsScalarTower R A₀ A₀] [SMulCommClass R A₀ A₀]
    (hpre : ∀ x y z : A₀, (x * y) * z + x * (y * z) = -((y * x) * z + y * (x * z)))
    (β : A₀ →ₙₐ[R] A₀) :
    IsLeftHomPreJacobiJordan (HomAlgebra.ofNonUnitalAlgTwist β) := by
  have heq : HomAlgebra.ofNonUnitalAlgTwist β =
      yauTwistPow (HomAlgebra.ofNonUnitalAlg R A₀) (nonUnitalAlgEndToHomAlgHom β) 1 :=
    HomAlgebra.ext (LinearMap.ext fun x ↦ by simp) (LinearMap.ext₂ fun x y ↦ by simp)
  rw [heq]
  exact isLeftHomPreJacobiJordan_ofNonUnitalAlg_yauTwist_pow hpre β 1

end YauTwist

/-! ### 4. Sub-adjacent Hom-Jacobi–Jordan algebra and left-multiplication representation -/

section SubAdjacent

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Proposition `` (`main.tex`, lines 498–515): the anticommutator plus
Hom-algebra `H.plus` (``) of any left Hom-pre-Jacobi–Jordan algebra `H` is a
Hom-Jacobi–Jordan algebra. -/
theorem IsLeftHomPreJacobiJordan.plus_isHomJacobiJordan {H : HomAlgebra R A}
    (hH : IsLeftHomPreJacobiJordan H) : IsHomJacobiJordan H.plus := by
  refine isHomJacobiJordan_iff.mpr ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [HomAlgebra.plus_mul_apply, add_comm]
  · have hxy := add_eq_zero_iff_eq_neg.mpr (hH.antiHomAssociator_swap x y z)
    have hyz := add_eq_zero_iff_eq_neg.mpr (hH.antiHomAssociator_swap y z x)
    have hzx := add_eq_zero_iff_eq_neg.mpr (hH.antiHomAssociator_swap z x y)
    have hsum :
        (antiHomAssociator H x y z + antiHomAssociator H y x z) +
          (antiHomAssociator H y z x + antiHomAssociator H z y x) +
          (antiHomAssociator H z x y + antiHomAssociator H x z y) = 0 := by
      rw [hxy, hyz, hzx, zero_add, zero_add]
    rw [← hsum]
    simp only [homJacobian_apply, HomAlgebra.plus_mul_apply, HomAlgebra.plus_twist,
      antiHomAssociator_apply, map_add, LinearMap.add_apply]
    abel

/-- Sub-adjacent Hom-Jacobi–Jordan property of `H.plus` for a right Hom-pre-Jacobi–Jordan
algebra `H`. -/
theorem IsRightHomPreJacobiJordan.plus_isHomJacobiJordan {H : HomAlgebra R A}
    (hH : IsRightHomPreJacobiJordan H) : IsHomJacobiJordan H.plus := by
  rw [← opHomAlg_plus H]
  exact ((isRightHomPreJacobiJordan_iff_op_isLeftHomPreJacobiJordan H).mp
    hH).plus_isHomJacobiJordan

/-- Proposition (`main.tex`, lines 517–524): a multiplicative Hom-algebra `H` is left
Hom-pre-Jacobi–Jordan if and only if its sub-adjacent algebra `H.plus` is Hom-Jacobi–Jordan and
left multiplication `(H.toHomModule, H.mul)` is a representation of `H.plus`. -/
theorem isLeftHomPreJacobiJordan_iff_plus_and_mul_isHomJJRepr (H : HomAlgebra R A) :
    IsLeftHomPreJacobiJordan H ↔
      IsHomJacobiJordan H.plus ∧ IsHomJJRepr H.plus H.toHomModule H.mul := by
  refine ⟨fun hH ↦ ⟨hH.plus_isHomJacobiJordan, isHomJJRepr_iff_pointwise.mpr
      ⟨fun x v ↦ H.map_mul x v, fun x y z ↦ ?_⟩⟩, fun ⟨_, hrep⟩ ↦ ?_⟩
  · simpa only [HomAlgebra.plus_mul_apply, HomAlgebra.plus_twist] using
      (isLeftHomPreJacobiJordan_iff_antiCommutator H).mp hH x y z
  · refine (isLeftHomPreJacobiJordan_iff_antiCommutator H).mpr fun x y z ↦ ?_
    simpa only [HomAlgebra.plus_mul_apply, HomAlgebra.plus_twist] using
      hrep.map_mul_comp_apply x y z

end SubAdjacent

/-! ### 5. Concrete 4-dimensional nontrivial regular left Hom-pre-Jacobi–Jordan witness -/

section Witness

/-- Diagonal twisting map `(x₀, x₁, x₂, x₃) ↦ (2 x₀, 3 x₁, 6 x₂, 12 x₃)` on `ℚ × ℚ × ℚ × ℚ`. -/
@[expose] def leftPreJJTwist : (ℚ × ℚ × ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ × ℚ × ℚ) where
  toFun x := (2 * x.1, 3 * x.2.1, 6 * x.2.2.1, 12 * x.2.2.2)
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring

/-- Definitional unfolding of `leftPreJJTwist`. -/
theorem leftPreJJTwist_def :
    (leftPreJJTwist : (ℚ × ℚ × ℚ × ℚ) → (ℚ × ℚ × ℚ × ℚ)) =
      fun x ↦ (2 * x.1, 3 * x.2.1, 6 * x.2.2.1, 12 * x.2.2.2) :=
  rfl

/-- Evaluation of `leftPreJJTwist`. -/
@[simp, grind =]
theorem leftPreJJTwist_apply (x : ℚ × ℚ × ℚ × ℚ) :
    leftPreJJTwist x = (2 * x.1, 3 * x.2.1, 6 * x.2.2.1, 12 * x.2.2.2) :=
  rfl

/-- `leftPreJJTwist` upgraded to a `ℚ`-linear equivalence `(ℚ × ℚ × ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ × ℚ × ℚ)`,
exhibiting regularity of `leftPreJJHomAlg`. -/
@[expose] def leftPreJJTwistEquiv : (ℚ × ℚ × ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ × ℚ × ℚ) where
  toLinearMap := leftPreJJTwist
  invFun x := (x.1 / 2, x.2.1 / 3, x.2.2.1 / 6, x.2.2.2 / 12)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> (dsimp [leftPreJJTwist]; rw [mul_comm]; simp)

/-- Evaluation of `leftPreJJTwistEquiv`. -/
@[simp, grind =]
theorem leftPreJJTwistEquiv_apply (x : ℚ × ℚ × ℚ × ℚ) :
    leftPreJJTwistEquiv x = leftPreJJTwist x :=
  rfl

/-- Evaluation of `leftPreJJTwistEquiv.symm`. -/
@[simp, grind =]
theorem leftPreJJTwistEquiv_symm_apply (x : ℚ × ℚ × ℚ × ℚ) :
    leftPreJJTwistEquiv.symm x = (x.1 / 2, x.2.1 / 3, x.2.2.1 / 6, x.2.2.2 / 12) :=
  rfl

/-- Bilinear product `(x₀, x₁, x₂, x₃) * (y₀, y₁, y₂, y₃) = (0, 0, x₀ y₁ - x₁ y₀, x₂ y₀)` on
`ℚ × ℚ × ℚ × ℚ`. -/
@[expose] def leftPreJJMul : (ℚ × ℚ × ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ × ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ × ℚ × ℚ) where
  toFun x :=
    { toFun := fun y ↦ (0, 0, x.1 * y.2.1 - x.2.1 * y.1, x.2.2.1 * y.1)
      map_add' _ _ := by ext <;> simp <;> ring
      map_smul' _ _ := by ext <;> simp <;> ring }
  map_add' _ _ := LinearMap.ext fun _ ↦ by ext <;> simp <;> ring
  map_smul' _ _ := LinearMap.ext fun _ ↦ by ext <;> simp <;> ring

/-- Definitional unfolding of `leftPreJJMul`. -/
theorem leftPreJJMul_def (x y : ℚ × ℚ × ℚ × ℚ) :
    leftPreJJMul x y = (0, 0, x.1 * y.2.1 - x.2.1 * y.1, x.2.2.1 * y.1) :=
  rfl

/-- Evaluation of `leftPreJJMul`. -/
@[simp, grind =]
theorem leftPreJJMul_apply (x y : ℚ × ℚ × ℚ × ℚ) :
    leftPreJJMul x y = (0, 0, x.1 * y.2.1 - x.2.1 * y.1, x.2.2.1 * y.1) :=
  rfl

/-- Concrete 4-dimensional nontrivial regular non-associative left Hom-pre-Jacobi–Jordan
`ℚ`-algebra `HomAlgebra ℚ (ℚ × ℚ × ℚ × ℚ)`. -/
@[expose] def leftPreJJHomAlg : HomAlgebra ℚ (ℚ × ℚ × ℚ × ℚ) where
  twist := leftPreJJTwist
  mul := leftPreJJMul
  map_mul' x y := by ext <;> simp <;> ring

/-- `leftPreJJTwistEquiv.toLinearMap` equals `leftPreJJHomAlg.twist`. -/
theorem leftPreJJTwistEquiv_toLinearMap :
    leftPreJJTwistEquiv.toLinearMap = leftPreJJHomAlg.twist :=
  rfl

/-- Evaluation of the twist map of `leftPreJJHomAlg`. -/
@[simp, grind =]
theorem leftPreJJHomAlg_twist_apply (x : ℚ × ℚ × ℚ × ℚ) :
    leftPreJJHomAlg.twist x = leftPreJJTwist x :=
  rfl

/-- Evaluation of the multiplication of `leftPreJJHomAlg`. -/
@[simp, grind =]
theorem leftPreJJHomAlg_mul_apply (x y : ℚ × ℚ × ℚ × ℚ) :
    leftPreJJHomAlg.mul x y = leftPreJJMul x y :=
  rfl

/-- Concrete 4-dimensional witness showing that `leftPreJJHomAlg` is a nontrivial regular left
Hom-pre-Jacobi–Jordan algebra with non-identity twist, neither right Hom-pre-Jacobi–Jordan nor
anti-Hom-associative, with nontrivial sub-adjacent product `leftPreJJHomAlg.plus.mul` and nonzero
Hom-associator. -/
theorem leftPreJJ_witness :
    Nontrivial (ℚ × ℚ × ℚ × ℚ) ∧
      IsLeftHomPreJacobiJordan leftPreJJHomAlg ∧
      leftPreJJHomAlg.twist ≠ LinearMap.id ∧
      ¬ IsRightHomPreJacobiJordan leftPreJJHomAlg ∧
      ¬ IsAntiHomAssociative leftPreJJHomAlg ∧
      (∃ x y, leftPreJJHomAlg.plus.mul x y ≠ 0) ∧
      ∃ x y z, leftPreJJHomAlg.homAssociator x y z ≠ 0 := by
  have hL : IsLeftHomPreJacobiJordan leftPreJJHomAlg := by
    rw [isLeftHomPreJacobiJordan_iff]
    intro x y z
    ext <;> simp; ring
  refine ⟨inferInstance, hL, fun h ↦ ?_, fun hr ↦ ?_, fun ha ↦ ?_,
      ⟨(0, 0, 1, 0), (1, 0, 0, 0), fun h ↦ ?_⟩,
      ⟨(1, 0, 0, 0), (0, 1, 0, 0), (1, 0, 0, 0), fun h ↦ ?_⟩⟩
  · have h0 := congrArg Prod.fst (DFunLike.congr_fun h (1, 0, 0, 0))
    simp at h0
  · have h3 := congrArg (fun p : ℚ × ℚ × ℚ × ℚ ↦ p.2.2.2)
      (hr.antiHomAssociator_swap (1, 0, 0, 0) (0, 1, 0, 0) (1, 0, 0, 0))
    simp at h3
  · have h3 := congrArg (fun p : ℚ × ℚ × ℚ × ℚ ↦ p.2.2.2)
      (ha.antiHomAssociator_eq_zero (1, 0, 0, 0) (0, 1, 0, 0) (1, 0, 0, 0))
    simp at h3
  · have h3 := congrArg (fun p : ℚ × ℚ × ℚ × ℚ ↦ p.2.2.2) h
    simp at h3
  · have h3 := congrArg (fun p : ℚ × ℚ × ℚ × ℚ ↦ p.2.2.2) h
    simp [HomAlgebra.homAssociator_def] at h3

/-- Ordinary non-associativity of the multiplication `leftPreJJMul`. -/
theorem leftPreJJMul_nonAssociative :
    ∃ x y z : ℚ × ℚ × ℚ × ℚ,
      leftPreJJMul (leftPreJJMul x y) z ≠ leftPreJJMul x (leftPreJJMul y z) := by
  refine ⟨(1, 0, 0, 0), (0, 1, 0, 0), (1, 0, 0, 0), fun h ↦ ?_⟩
  have h3 := congrArg (fun p : ℚ × ℚ × ℚ × ℚ ↦ p.2.2.2) h
  simp at h3

end Witness

end Papers.arxiv_2105_14650
