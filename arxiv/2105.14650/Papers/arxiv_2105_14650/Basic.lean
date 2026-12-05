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

public import PaperLib.Algebra.NonAssociative.RotaBaxterOperator
public import PaperLib.Algebra.HomAlgebra.Basic
public import PaperLib.Algebra.NonAssociative.JacobiJordan.Basic

/-!
# Hom-Algebras and Hom-Jacobi–Jordan Algebras (`arXiv:2105.14650`, Sections 2 and 3.1)

Formalization of Sections 2 and 3.1 of Sylvain Attan, *"Representations and $\mathcal{O}$-operators
of Hom-(pre)-Jacobi-Jordan algebras"* (`arXiv:2105.14650v1`, `main.tex` lines 61–163), built on the
canonical `HomModule`/`HomAlgebra` carriers from `PaperLib.Algebra.HomAlgebra.Basic`,
`IsJacobiJordan` from `PaperLib.Algebra.NonAssociative.JacobiJordan.Basic`, and
`LinearMap.IsRotaBaxterOp` from `PaperLib.Algebra.FormalizedPaper.RotaBaxterOperator`.

## Main declarations

- `homModuleHom_iff_comp`, `homAlgebraHom_iff_comp_tensor`: characterizations of morphisms of
  Hom-modules and multiplicative Hom-algebras (`main.tex`, lines 64–73).
- `IsHomRotaBaxterOp`, `isHomRotaBaxterOp_def`, `isHomRotaBaxterOp_iff`,
  `isHomRotaBaxterOp_zero_iff`, `IsHomRotaBaxterOp.smul`, `IsHomRotaBaxterOp.smul_inv`,
  `isHomRotaBaxterOp_ofNonUnitalAlg_iff`: Hom-Rota–Baxter operators of weight $w$ and weight $0$,
  scalar rescaling, and bridge to `LinearMap.IsRotaBaxterOp` (`main.tex`, lines 74–83).
- `isHomAssociative_iff_eq`, `isHomJordan_iff_eq`: Hom-associative and Hom-Jordan characterizations
  (`main.tex`, lines 85–97).
- `homJacobian`, `IsHomJacobiJordan`, `isHomJacobiJordan_def`, `isHomJacobiJordan_iff`,
  `isHomJacobiJordan_ofNonUnitalAlg_iff`: Hom-Jacobi–Jordan algebras and reduction at
  $\alpha = \mathrm{id}$ to `IsJacobiJordan` (`main.tex`, lines 99–111).
- `yauTwistPow`, `IsHomJacobiJordan.yauTwist_pow`, `IsHomJacobiJordan.yauTwist_self_pow`,
  `jacobiJordanHomToNonUnitalAlgHom`, `isHomJacobiJordan_ofNonUnitalAlgTwist`:
  $\beta^n$-twisting and ordinary Jacobi–Jordan endomorphism twisting (`main.tex`, lines 113–120).
- `JJFourAlg`, `jjFourTwist`, `jjFourSourceVerbatim_counterexample`, `jjFour_homJJ_witness`:
  counterexample showing the verbatim Example (ii) formulas fail both the Jacobi–Jordan identity and
  self-morphism multiplicativity, together with the repaired 4-dimensional Jacobi–Jordan
  $\mathbb{Q}$-algebra and nontrivial involution twist (`main.tex`, lines 121–124).
- `IsHomJacobiJordan.mul_sq_twist_add_two_nsmul`,
  `IsHomJacobiJordan.twist_mul_sq_add_two_nsmul`, `IsHomJacobiJordan.toIsHomJordan`,
  `IsHomAssociative.plus_isHomJordan`, `IsHomAssociative.isHomJacobiJordan_plus_iff_nsmul`,
  `IsHomAssociative.isHomJacobiJordan_plus_iff`: Hom-Jordan inclusion and anticommutator
  Hom-Jacobi–Jordan admissibility criteria (`main.tex`, lines 126–163).

## Source correspondence

- `main.tex` (`arXiv:2105.14650v1`):
  - Line 61: standing characteristic-zero ground field (`[Field K] [CharZero K]`).
  - Section 2 (lines 64–97, ``, ``): Hom-modules, multiplicative
    Hom-algebras, Rota–Baxter operators, Hom-associative and Hom-Jordan algebras.
  - Section 3.1 (lines 99–163, ``, ``, ``): Hom-Jacobi–Jordan
    algebras, $\alpha = \mathrm{id}$ reduction, $\beta^n$-twisting, Examples (i)–(ii), Hom-Jordan
    inclusion, and Hom-associative anticommutator admissibility.

## Formalization Notes

- Section 3.1, Example (ii) (`main.tex`, lines 121–124) states basis products and a four-parameter
  map $\alpha$ that both fail as written (`jjFourSourceVerbatim_counterexample`); repaired via
  `JJFourAlg` and `jjFourTwist` (`jjFour_homJJ_witness`).
- Definition `` (`main.tex`, lines 74–82) writes only the Rota–Baxter identity
  while subsequent results (`main.tex`, lines 383, 404–410, 553–559, 1030–1036) require
  commutation $P \circ \alpha = \alpha \circ P$, which `IsHomRotaBaxterOp` includes explicitly.
-/

public section

namespace Papers.arxiv_2105_14650

/-! ### 1. Section 2: Hom-modules, Hom-algebras, Rota–Baxter, Hom-associative, and Hom-Jordan -/

section MorphismsAndRotaBaxter

variable {R A B : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]

/-- An $R$-linear map `f : M →ₗ[R] N` lifts to a `HomModuleHom V W` if and only if
`f ∘ₗ V.twist = W.twist ∘ₗ f`. -/
theorem homModuleHom_iff_comp {V : HomModule R A} {W : HomModule R B} (f : A →ₗ[R] B) :
    (∃ g : HomModuleHom V W, g.toLinearMap = f) ↔ f ∘ₗ V.twist = W.twist ∘ₗ f := by
  refine ⟨fun ⟨g, hg⟩ ↦ hg ▸ g.comp_twist, fun h ↦
    ⟨⟨f, fun m ↦ DFunLike.congr_fun h m⟩, rfl⟩⟩

/-- Tensor-product multiplicativity characterization for an arbitrary bilinear product
`μ : A →ₗ[R] A →ₗ[R] A` on a `HomModule R A` (`main.tex`, line 71). -/
theorem twist_comp_tensorMul_iff (V : HomModule R A) (μ : A →ₗ[R] A →ₗ[R] A) :
    V.twist.comp (TensorProduct.lift μ) =
      (TensorProduct.lift μ).comp (TensorProduct.map V.twist V.twist) ↔
      ∀ x y : A, V.twist (μ x y) = μ (V.twist x) (V.twist y) := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ TensorProduct.ext' fun x y ↦ by simp [h x y]⟩
  simpa using DFunLike.congr_fun h (TensorProduct.tmul R x y)

/-- Characterization of Hom-algebra morphisms via twist commutation and tensor-product
multiplication (`main.tex`, lines 71–73). -/
theorem homAlgebraHom_iff_comp_tensor {H₁ : HomAlgebra R A} {H₂ : HomAlgebra R B}
    (f : A →ₗ[R] B) :
    (∃ g : HomAlgebraHom H₁ H₂, g.toLinearMap = f) ↔
      f ∘ₗ H₁.twist = H₂.twist ∘ₗ f ∧
        f ∘ₗ H₁.mulTensor = H₂.mulTensor ∘ₗ TensorProduct.map f f := by
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨hg ▸ g.toHomModuleHom.comp_twist, TensorProduct.ext' fun x y ↦ ?_⟩,
    fun ⟨htw, hmul⟩ ↦
      ⟨{ toHomModuleHom := ⟨f, fun x ↦ DFunLike.congr_fun htw x⟩
         map_mul' := fun x y ↦ by
           simpa using DFunLike.congr_fun hmul (TensorProduct.tmul R x y) }, rfl⟩⟩
  subst hg
  simp

/-- A *Hom-Rota–Baxter operator* of weight `w : R` on a multiplicative Hom-algebra
`H : HomAlgebra R A` is an $R$-linear endomorphism `P : A →ₗ[R] A` commuting with `H.twist`
and satisfying `H.mul (P x) (P y) = P (H.mul (P x) y + H.mul x (P y) + w • H.mul x y)`. -/
@[expose] def IsHomRotaBaxterOp (H : HomAlgebra R A) (w : R) (P : A →ₗ[R] A) : Prop :=
  P ∘ₗ H.twist = H.twist ∘ₗ P ∧
    ∀ x y : A, H.mul (P x) (P y) = P (H.mul (P x) y + H.mul x (P y) + w • H.mul x y)

/-- Definitional unfolding of `IsHomRotaBaxterOp`. -/
theorem isHomRotaBaxterOp_def (H : HomAlgebra R A) (w : R) (P : A →ₗ[R] A) :
    IsHomRotaBaxterOp H w P =
      (P ∘ₗ H.twist = H.twist ∘ₗ P ∧
        ∀ x y : A, H.mul (P x) (P y) = P (H.mul (P x) y + H.mul x (P y) + w • H.mul x y)) :=
  rfl

/-- Characterization of `IsHomRotaBaxterOp`. -/
@[simp, grind =]
theorem isHomRotaBaxterOp_iff {H : HomAlgebra R A} {w : R} {P : A →ₗ[R] A} :
    IsHomRotaBaxterOp H w P ↔
      P ∘ₗ H.twist = H.twist ∘ₗ P ∧
        ∀ x y : A, H.mul (P x) (P y) = P (H.mul (P x) y + H.mul x (P y) + w • H.mul x y) :=
  Iff.rfl

/-- Weight-zero specialization of `IsHomRotaBaxterOp` (`main.tex`, line 83). -/
theorem isHomRotaBaxterOp_zero_iff (H : HomAlgebra R A) (P : A →ₗ[R] A) :
    IsHomRotaBaxterOp H (0 : R) P ↔
      P ∘ₗ H.twist = H.twist ∘ₗ P ∧
        ∀ x y : A, H.mul (P x) (P y) = P (H.mul (P x) y + H.mul x (P y)) := by
  simp only [isHomRotaBaxterOp_iff, zero_smul, add_zero]

/-- Scalar multiplication rescales the weight of a Hom-Rota–Baxter operator. -/
theorem IsHomRotaBaxterOp.smul {H : HomAlgebra R A} {w : R} {P : A →ₗ[R] A}
    (hP : IsHomRotaBaxterOp H w P) (c : R) : IsHomRotaBaxterOp H (c * w) (c • P) := by
  refine ⟨LinearMap.ext fun x ↦ ?_, fun x y ↦ ?_⟩
  · have htw := DFunLike.congr_fun hP.1 x
    simp only [LinearMap.comp_apply] at htw
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, htw]
  · have hrb := hP.2 x y
    calc H.mul ((c • P) x) ((c • P) y)
        = (c * c) • H.mul (P x) (P y) := by
          simp only [LinearMap.smul_apply, map_smul, smul_smul]
      _ = (c * c) • P (H.mul (P x) y + H.mul x (P y) + w • H.mul x y) := by rw [hrb]
      _ = c • P (c • (H.mul (P x) y + H.mul x (P y) + w • H.mul x y)) := by
          rw [map_smul, smul_smul]
      _ = (c • P) (H.mul ((c • P) x) y + H.mul x ((c • P) y) + (c * w) • H.mul x y) := by
          simp only [LinearMap.smul_apply, map_smul, smul_add, mul_smul]

/-- Rescaling a Hom-Rota–Baxter operator of nonzero weight $w$ over a field by $w^{-1}$ yields
a Hom-Rota–Baxter operator of weight $1$. -/
theorem IsHomRotaBaxterOp.smul_inv {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {H : HomAlgebra K M} {w : K} {P : M →ₗ[K] M} (hP : IsHomRotaBaxterOp H w P) (hw : w ≠ 0) :
    IsHomRotaBaxterOp H (1 : K) (w⁻¹ • P) := by
  simpa [inv_mul_cancel₀ hw] using hP.smul w⁻¹

/-- On an untwisted ordinary non-unital algebra `HomAlgebra.ofNonUnitalAlg R M`,
`IsHomRotaBaxterOp` coincides with `LinearMap.IsRotaBaxterOp`. -/
theorem isHomRotaBaxterOp_ofNonUnitalAlg_iff {M : Type*} [NonUnitalNonAssocRing M] [Module R M]
    [IsScalarTower R M M] [SMulCommClass R M M] (w : R) (P : M →ₗ[R] M) :
    IsHomRotaBaxterOp (HomAlgebra.ofNonUnitalAlg R M) w P ↔
      PaperLib.LinearMap.IsRotaBaxterOp P w := by
  rw [isHomRotaBaxterOp_iff, PaperLib.LinearMap.isRotaBaxterOp_iff]
  refine ⟨fun ⟨_, h⟩ x y ↦ ?_, fun h ↦ ⟨LinearMap.ext fun x ↦ ?_, fun x y ↦ ?_⟩⟩
  · simpa only [HomAlgebra.ofNonUnitalAlg_mul] using h x y
  · simp only [LinearMap.comp_apply, HomAlgebra.ofNonUnitalAlg_twist]
  · simpa only [HomAlgebra.ofNonUnitalAlg_mul] using h x y

/-- Explicit equality characterization of `HomAlgebra.IsHomAssociative` (``). -/
theorem isHomAssociative_iff_eq (H : HomAlgebra R A) :
    H.IsHomAssociative ↔
      ∀ x y z : A, H.mul (H.mul x y) (H.twist z) = H.mul (H.twist x) (H.mul y z) := by
  rw [HomAlgebra.isHomAssociative_iff]
  refine forall₃_congr fun x y z ↦ ?_
  rw [HomAlgebra.homAssociator_def, sub_eq_zero]

/-- Explicit equality characterization of `HomAlgebra.IsHomJordan` (`main.tex`, lines 92–97). -/
theorem isHomJordan_iff_eq (H : HomAlgebra R A) :
    H.IsHomJordan ↔
      (∀ x y : A, H.mul x y = H.mul y x) ∧
        ∀ x y : A,
          H.mul (H.mul (H.mul x x) (H.twist y)) (H.twist (H.twist x)) =
            H.mul (H.twist (H.mul x x)) (H.mul (H.twist y) (H.twist x)) := by
  rw [HomAlgebra.isHomJordan_iff, HomAlgebra.isCommutative_iff]
  refine and_congr Iff.rfl (forall₂_congr fun x y ↦ ?_)
  rw [HomAlgebra.homAssociator_def, sub_eq_zero]

end MorphismsAndRotaBaxter

/-! ### 2. Section 3.1: Hom-Jacobi–Jordan algebras -/

section HomJacobiJordanDefs

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- The *Hom-Jacobian* of a multiplicative Hom-algebra `H`:
$J_\alpha(x, y, z) = (x \ast y) \ast \alpha(z) + (y \ast z) \ast \alpha(x)
  + (z \ast x) \ast \alpha(y)$. -/
@[expose] def homJacobian (H : HomAlgebra R A) (x y z : A) : A :=
  H.mul (H.mul x y) (H.twist z) + H.mul (H.mul y z) (H.twist x) +
    H.mul (H.mul z x) (H.twist y)

/-- Definitional unfolding of `homJacobian`. -/
theorem homJacobian_def (H : HomAlgebra R A) (x y z : A) :
    homJacobian H x y z =
      H.mul (H.mul x y) (H.twist z) + H.mul (H.mul y z) (H.twist x) +
        H.mul (H.mul z x) (H.twist y) :=
  rfl

/-- Evaluation of `homJacobian`. -/
@[simp, grind =]
theorem homJacobian_apply (H : HomAlgebra R A) (x y z : A) :
    homJacobian H x y z =
      H.mul (H.mul x y) (H.twist z) + H.mul (H.mul y z) (H.twist x) +
        H.mul (H.mul z x) (H.twist y) :=
  rfl

/-- A multiplicative Hom-algebra `H : HomAlgebra R A` is a *Hom-Jacobi–Jordan algebra* if its
product is commutative and `homJacobian H x y z = 0` for all `x, y, z : A` (``). -/
@[expose] def IsHomJacobiJordan (H : HomAlgebra R A) : Prop :=
  (∀ x y : A, H.mul x y = H.mul y x) ∧ ∀ x y z : A, homJacobian H x y z = 0

/-- Definitional unfolding of `IsHomJacobiJordan`. -/
theorem isHomJacobiJordan_def (H : HomAlgebra R A) :
    IsHomJacobiJordan H =
      ((∀ x y : A, H.mul x y = H.mul y x) ∧ ∀ x y z : A, homJacobian H x y z = 0) :=
  rfl

/-- Characterization of `IsHomJacobiJordan`. -/
@[simp, grind =]
theorem isHomJacobiJordan_iff {H : HomAlgebra R A} :
    IsHomJacobiJordan H ↔
      (∀ x y : A, H.mul x y = H.mul y x) ∧ ∀ x y z : A, homJacobian H x y z = 0 :=
  Iff.rfl

/-- Commutativity of multiplication in a Hom-Jacobi–Jordan algebra. -/
theorem IsHomJacobiJordan.mul_comm {H : HomAlgebra R A} (hH : IsHomJacobiJordan H) (x y : A) :
    H.mul x y = H.mul y x :=
  hH.1 x y

/-- Vanishing of the Hom-Jacobian in a Hom-Jacobi–Jordan algebra. -/
theorem IsHomJacobiJordan.homJacobian_eq_zero {H : HomAlgebra R A} (hH : IsHomJacobiJordan H)
    (x y z : A) : homJacobian H x y z = 0 :=
  hH.2 x y z

/-- Commutative `HomAlgebra.IsCommutative` instance derived from `IsHomJacobiJordan`. -/
theorem IsHomJacobiJordan.isCommutative {H : HomAlgebra R A} (hH : IsHomJacobiJordan H) :
    H.IsCommutative :=
  ⟨hH.1⟩

/-- Reduction of `IsHomJacobiJordan` at $\alpha = \mathrm{id}$ to an ordinary Jacobi–Jordan
algebra `IsJacobiJordan A` (`main.tex`, lines 108–111). -/
theorem isHomJacobiJordan_ofNonUnitalAlg_iff {M : Type*} [NonUnitalNonAssocCommRing M]
    [Module R M] [IsScalarTower R M M] [SMulCommClass R M M] :
    IsHomJacobiJordan (HomAlgebra.ofNonUnitalAlg R M) ↔ IsJacobiJordan M := by
  rw [isHomJacobiJordan_iff, _root_.isJacobiJordan_iff]
  refine ⟨fun ⟨_, hjac⟩ x y z ↦ ?_, fun hjac ↦ ⟨fun x y ↦ _root_.mul_comm x y, fun x y z ↦ ?_⟩⟩
  · simpa [homJacobian_apply] using hjac x y z
  · simpa [homJacobian_apply] using hjac x y z

end HomJacobiJordanDefs

section YauTwistPow

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Iterates of a Hom-algebra self-morphism `β : HomAlgebraHom H H` preserve multiplication. -/
theorem homAlgHom_pow_map_mul {H : HomAlgebra R A} (β : HomAlgebraHom H H)
    (n : ℕ) (x y : A) :
    (β.toLinearMap ^ n) (H.mul x y) =
      H.mul ((β.toLinearMap ^ n) x) ((β.toLinearMap ^ n) y) := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ', mul_apply_eq_comp]
    change β ((β.toLinearMap ^ k) (H.mul x y)) = _
    rw [ih, β.map_mul]
    rfl

/-- Iterates of a Hom-algebra self-morphism `β : HomAlgebraHom H H` commute with `H.twist`. -/
theorem homAlgHom_pow_map_twist {H : HomAlgebra R A} (β : HomAlgebraHom H H)
    (n : ℕ) (x : A) :
    (β.toLinearMap ^ n) (H.twist x) = H.twist ((β.toLinearMap ^ n) x) := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ', mul_apply_eq_comp]
    change β ((β.toLinearMap ^ k) (H.twist x)) = _
    rw [ih, β.map_twist]
    rfl

/-- Twisting a multiplicative Hom-algebra `H : HomAlgebra R A` by the $n$-th iterate
`β^n` of a Hom-algebra self-morphism `β : HomAlgebraHom H H` (`main.tex`, lines 113–116). -/
@[expose] def yauTwistPow (H : HomAlgebra R A) (β : HomAlgebraHom H H) (n : ℕ) :
    HomAlgebra R A :=
  H.yauTwist (β.toLinearMap ^ n)
    (homAlgHom_pow_map_mul β n)
    (homAlgHom_pow_map_twist β n)

/-- The twisting map of `yauTwistPow H β n` is `(β.toLinearMap ^ n).comp H.twist`. -/
@[simp, grind =]
theorem yauTwistPow_twist (H : HomAlgebra R A) (β : HomAlgebraHom H H) (n : ℕ) :
    (yauTwistPow H β n).twist = (β.toLinearMap ^ n).comp H.twist :=
  rfl

/-- Evaluation of the multiplication of `yauTwistPow H β n`. -/
@[simp, grind =]
theorem yauTwistPow_mul_apply (H : HomAlgebra R A) (β : HomAlgebraHom H H) (n : ℕ) (x y : A) :
    (yauTwistPow H β n).mul x y = (β.toLinearMap ^ n) (H.mul x y) :=
  rfl

/-- The twisting map `H.twist` of a multiplicative Hom-algebra viewed as a self-morphism
`HomAlgebraHom H H`. -/
@[expose] def twistHomAlgHom (H : HomAlgebra R A) : HomAlgebraHom H H where
  toLinearMap := H.twist
  map_twist' _ := rfl
  map_mul' x y := H.map_mul x y

/-- Evaluation of `twistHomAlgHom`. -/
@[simp, grind =]
theorem twistHomAlgHom_apply (H : HomAlgebra R A) (x : A) : twistHomAlgHom H x = H.twist x :=
  rfl

/-- Yau twisting a Hom-Jacobi–Jordan algebra `H` by the $n$-th iterate of a Hom-algebra
self-morphism `β` yields a Hom-Jacobi–Jordan algebra (`main.tex`, lines 113–116). -/
theorem IsHomJacobiJordan.yauTwist_pow {H : HomAlgebra R A} (hH : IsHomJacobiJordan H)
    (β : HomAlgebraHom H H) (n : ℕ) : IsHomJacobiJordan (yauTwistPow H β n) := by
  refine isHomJacobiJordan_iff.mpr ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [yauTwistPow_mul_apply, hH.mul_comm x y]
  · have hjac := hH.homJacobian_eq_zero x y z
    rw [homJacobian_apply] at hjac
    simp only [homJacobian_apply, yauTwistPow_mul_apply, yauTwistPow_twist,
      LinearMap.comp_apply]
    rw [← homAlgHom_pow_map_mul β n, ← homAlgHom_pow_map_mul β n,
      ← homAlgHom_pow_map_mul β n, ← map_add, ← map_add, ← map_add, ← map_add, hjac,
      map_zero, map_zero]

/-- Specializing `IsHomJacobiJordan.yauTwist_pow` to `twistHomAlgHom H` gives the
$\alpha^n$-twisted Hom-Jacobi–Jordan algebra. -/
theorem IsHomJacobiJordan.yauTwist_self_pow {H : HomAlgebra R A} (hH : IsHomJacobiJordan H)
    (n : ℕ) : IsHomJacobiJordan (yauTwistPow H (twistHomAlgHom H) n) :=
  hH.yauTwist_pow (twistHomAlgHom H) n

/-- Viewing a `JacobiJordanHom R M M` as a non-unital algebra endomorphism `M →ₙₐ[R] M`. -/
@[expose] def jacobiJordanHomToNonUnitalAlgHom {M : Type*} [NonUnitalNonAssocCommRing M]
    [Module R M] (α : JacobiJordanHom R M M) : M →ₙₐ[R] M where
  toFun := α
  map_zero' := map_zero α
  map_add' := map_add α
  map_smul' := α.map_smul'
  map_mul' := α.map_mul'

/-- Evaluation of `jacobiJordanHomToNonUnitalAlgHom`. -/
@[simp, grind =]
theorem jacobiJordanHomToNonUnitalAlgHom_apply {M : Type*} [NonUnitalNonAssocCommRing M]
    [Module R M] (α : JacobiJordanHom R M M) (x : M) :
    jacobiJordanHomToNonUnitalAlgHom α x = α x :=
  rfl

/-- Example (i) (`main.tex`, lines 117–120): twisting an ordinary Jacobi–Jordan algebra `M` by
an algebra endomorphism `α` produces a Hom-Jacobi–Jordan algebra
`HomAlgebra.ofNonUnitalAlgTwist (jacobiJordanHomToNonUnitalAlgHom α)`. -/
theorem isHomJacobiJordan_ofNonUnitalAlgTwist {M : Type*} [NonUnitalNonAssocCommRing M]
    [IsJacobiJordan M] [Module R M] [IsScalarTower R M M] [SMulCommClass R M M]
    (α : JacobiJordanHom R M M) :
    IsHomJacobiJordan (HomAlgebra.ofNonUnitalAlgTwist (jacobiJordanHomToNonUnitalAlgHom α)) := by
  let H : HomAlgebra R M := HomAlgebra.ofNonUnitalAlg R M
  have hH : IsHomJacobiJordan H := isHomJacobiJordan_ofNonUnitalAlg_iff.mpr inferInstance
  let β : HomAlgebraHom H H :=
    { toLinearMap := α.toLinearMap
      map_twist' := fun _ ↦ rfl
      map_mul' := fun x y ↦ α.map_mul' x y }
  have heq : HomAlgebra.ofNonUnitalAlgTwist (jacobiJordanHomToNonUnitalAlgHom α) =
      yauTwistPow H β 1 := by
    refine HomAlgebra.ext (LinearMap.ext fun x ↦ ?_) (LinearMap.ext₂ fun x y ↦ ?_)
    · simp [H, β]
    · simp [H, β]
  rw [heq]
  exact hH.yauTwist_pow β 1

end YauTwistPow

/-! ### 3. Section 3.1 Example (ii): Counterexample and Repaired 4D Witness -/

section Witness

/-- The 4-dimensional nilpotent Jacobi–Jordan $\mathbb{Q}$-algebra (Burde–Fialowski 2014) with basis
$(e_0, e_1, e_2, e_3)$ and nonzero products $e_0^2 = e_1$, $e_0 e_2 = e_2 e_0 = e_3$. -/
@[expose] def JJFourAlg : Type :=
  ℚ × ℚ × ℚ × ℚ

namespace JJFourAlg

/-- Canonical equivalence between `ℚ × ℚ × ℚ × ℚ` and `JJFourAlg`. -/
@[expose] def ofProd : (ℚ × ℚ × ℚ × ℚ) ≃ JJFourAlg :=
  Equiv.refl (ℚ × ℚ × ℚ × ℚ)

instance instNontrivial : Nontrivial JJFourAlg :=
  inferInstanceAs (Nontrivial (ℚ × ℚ × ℚ × ℚ))

instance instAddCommGroup : AddCommGroup JJFourAlg :=
  inferInstanceAs (AddCommGroup (ℚ × ℚ × ℚ × ℚ))

instance instModule : Module ℚ JJFourAlg :=
  inferInstanceAs (Module ℚ (ℚ × ℚ × ℚ × ℚ))

instance instMul : Mul JJFourAlg where
  mul x y :=
    ofProd (0, (ofProd.symm x).1 * (ofProd.symm y).1, 0,
      (ofProd.symm x).1 * (ofProd.symm y).2.2.1 + (ofProd.symm x).2.2.1 * (ofProd.symm y).1)

@[simp, grind =] theorem symm_zero : ofProd.symm (0 : JJFourAlg) = 0 := rfl
@[simp, grind =] theorem symm_add (x y : JJFourAlg) :
    ofProd.symm (x + y) = ofProd.symm x + ofProd.symm y := rfl
@[simp, grind =] theorem symm_neg (x : JJFourAlg) : ofProd.symm (-x) = -ofProd.symm x := rfl
@[simp, grind =] theorem symm_sub (x y : JJFourAlg) :
    ofProd.symm (x - y) = ofProd.symm x - ofProd.symm y := rfl
@[simp, grind =] theorem symm_smul (r : ℚ) (x : JJFourAlg) :
    ofProd.symm (r • x) = r • ofProd.symm x := rfl
@[simp, grind =] theorem symm_mul (x y : JJFourAlg) :
    ofProd.symm (x * y) = (0, (ofProd.symm x).1 * (ofProd.symm y).1, 0,
      (ofProd.symm x).1 * (ofProd.symm y).2.2.1 + (ofProd.symm x).2.2.1 * (ofProd.symm y).1) :=
  rfl

instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing JJFourAlg where
  zero_mul x := ofProd.symm.injective <| by ext <;> simp
  mul_zero x := ofProd.symm.injective <| by ext <;> simp
  left_distrib x y z := ofProd.symm.injective <| by ext <;> simp <;> ring
  right_distrib x y z := ofProd.symm.injective <| by ext <;> simp <;> ring
  mul_comm x y := ofProd.symm.injective <| by ext <;> simp <;> ring

@[expose] instance instIsScalarTower : IsScalarTower ℚ JJFourAlg JJFourAlg where
  smul_assoc r x y := ofProd.symm.injective <| by ext <;> simp <;> ring

@[expose] instance instSMulCommClass : SMulCommClass ℚ JJFourAlg JJFourAlg where
  smul_comm r x y := ofProd.symm.injective <| by ext <;> simp <;> ring

@[expose] instance instIsJacobiJordan : IsJacobiJordan JJFourAlg where
  jacobi x y z := ofProd.symm.injective <| by ext <;> simp

end JJFourAlg

/-- Involution algebra automorphism of `JJFourAlg`:
$\alpha(x_0, x_1, x_2, x_3) = (-x_0, x_1, x_0 + x_2, -2 x_1 - x_3)$. -/
@[expose] def jjFourTwist : JacobiJordanEquiv ℚ JJFourAlg JJFourAlg where
  toFun x := JJFourAlg.ofProd (-(JJFourAlg.ofProd.symm x).1, (JJFourAlg.ofProd.symm x).2.1,
    (JJFourAlg.ofProd.symm x).1 + (JJFourAlg.ofProd.symm x).2.2.1,
    -2 * (JJFourAlg.ofProd.symm x).2.1 - (JJFourAlg.ofProd.symm x).2.2.2)
  invFun x := JJFourAlg.ofProd (-(JJFourAlg.ofProd.symm x).1, (JJFourAlg.ofProd.symm x).2.1,
    (JJFourAlg.ofProd.symm x).1 + (JJFourAlg.ofProd.symm x).2.2.1,
    -2 * (JJFourAlg.ofProd.symm x).2.1 - (JJFourAlg.ofProd.symm x).2.2.2)
  left_inv x := JJFourAlg.ofProd.symm.injective <| by ext <;> simp
  right_inv x := JJFourAlg.ofProd.symm.injective <| by ext <;> simp
  map_add' x y := JJFourAlg.ofProd.symm.injective <| by ext <;> simp <;> ring
  map_smul' r x := JJFourAlg.ofProd.symm.injective <| by ext <;> simp <;> ring
  map_mul' x y := JJFourAlg.ofProd.symm.injective <| by ext <;> simp; ring

@[simp, grind =]
theorem jjFourTwist_apply (x : JJFourAlg) :
    JJFourAlg.ofProd.symm (jjFourTwist x) =
      (-(JJFourAlg.ofProd.symm x).1, (JJFourAlg.ofProd.symm x).2.1,
        (JJFourAlg.ofProd.symm x).1 + (JJFourAlg.ofProd.symm x).2.2.1,
        -2 * (JJFourAlg.ofProd.symm x).2.1 - (JJFourAlg.ofProd.symm x).2.2.2) :=
  rfl

/-- View `jjFourTwist` as a `JacobiJordanHom ℚ JJFourAlg JJFourAlg`. -/
@[expose] def jjFourTwistHom : JacobiJordanHom ℚ JJFourAlg JJFourAlg where
  toLinearMap := jjFourTwist.toLinearMap
  map_mul' := jjFourTwist.map_mul'

/-- Repaired 4-dimensional nontrivial Hom-Jacobi–Jordan $\mathbb{Q}$-algebra
`HomAlgebra.ofNonUnitalAlgTwist (jacobiJordanHomToNonUnitalAlgHom jjFourTwistHom)`. -/
@[expose] def jjFourHomAlg : HomAlgebra ℚ JJFourAlg :=
  HomAlgebra.ofNonUnitalAlgTwist (jacobiJordanHomToNonUnitalAlgHom jjFourTwistHom)

/-- Evaluation of `jjFourHomAlg.twist`. -/
@[simp, grind =]
theorem jjFourHomAlg_twist_apply (x : JJFourAlg) :
    jjFourHomAlg.twist x = jjFourTwist x :=
  rfl

/-- Evaluation of `jjFourHomAlg.mul`. -/
@[simp, grind =]
theorem jjFourHomAlg_mul_apply (x y : JJFourAlg) :
    jjFourHomAlg.mul x y = jjFourTwist (x * y) :=
  rfl

/-- Counterexample to the verbatim formulas in Section 3.1, Example (ii) (`main.tex`, lines
121–124): (1) the product $e_1 \ast e_1 = e_2$, $e_1 \ast e_4 = e_4 \ast e_1 = e_4$ violates the
Jacobi–Jordan identity at $(e_1, e_1, e_4)$; and (2) even on the repaired 4-dimensional
Jacobi–Jordan algebra `JJFourAlg`, the linear map $\alpha$ written at lines 121–122 fails
multiplicativity $\alpha(e_1 \ast e_3) = \alpha(e_1) \ast \alpha(e_3)$ for every choice of the
parameters $a_{12}, a_{23}, a_{14}, a_{34} \in \mathbb{Q}$. -/
theorem jjFourSourceVerbatim_counterexample :
    (let mul : (ℚ × ℚ × ℚ × ℚ) → (ℚ × ℚ × ℚ × ℚ) → (ℚ × ℚ × ℚ × ℚ) :=
      fun x y ↦ (0, x.1 * y.1, 0, x.1 * y.2.2.2 + x.2.2.2 * y.1)
    let e₁ : ℚ × ℚ × ℚ × ℚ := (1, 0, 0, 0)
    let e₄ : ℚ × ℚ × ℚ × ℚ := (0, 0, 0, 1)
    mul (mul e₁ e₁) e₄ + mul (mul e₁ e₄) e₁ + mul (mul e₄ e₁) e₁ ≠ 0) ∧
    ∀ a₁₂ a₂₃ a₁₄ a₃₄ : ℚ,
      let α : JJFourAlg →ₗ[ℚ] JJFourAlg :=
        { toFun := fun x ↦
            JJFourAlg.ofProd
              (-(JJFourAlg.ofProd.symm x).1 + a₁₂ * (JJFourAlg.ofProd.symm x).2.1 +
                  (JJFourAlg.ofProd.symm x).2.2.1 + a₁₄ * (JJFourAlg.ofProd.symm x).2.2.2,
                (JJFourAlg.ofProd.symm x).2.1 + a₂₃ * (JJFourAlg.ofProd.symm x).2.2.1 -
                  (JJFourAlg.ofProd.symm x).2.2.2,
                -(JJFourAlg.ofProd.symm x).1 + (JJFourAlg.ofProd.symm x).2.2.1 +
                  a₃₄ * (JJFourAlg.ofProd.symm x).2.2.2,
                2 * (JJFourAlg.ofProd.symm x).2.1 - (JJFourAlg.ofProd.symm x).2.2.2)
          map_add' := fun _ _ ↦ JJFourAlg.ofProd.symm.injective <| by ext <;> (simp; ring)
          map_smul' := fun _ _ ↦ JJFourAlg.ofProd.symm.injective <| by ext <;> (simp; ring) }
      ∃ x y : JJFourAlg, α (x * y) ≠ α x * α y := by
  refine ⟨fun h ↦ ?_, fun a₁₂ a₂₃ a₁₄ a₃₄ ↦
      ⟨JJFourAlg.ofProd (1, 0, 0, 0), JJFourAlg.ofProd (0, 0, 1, 0), fun h ↦ ?_⟩⟩
  · have h3 := congrArg (fun w : ℚ × ℚ × ℚ × ℚ ↦ w.2.2.2) h
    norm_num at h3
  · have h3 := congrArg (fun w : JJFourAlg ↦ (JJFourAlg.ofProd.symm w).2.2.2) h
    simp at h3

/-- The 4-dimensional Jacobi–Jordan $\mathbb{Q}$-algebra `JJFourAlg` twisted by the automorphism
`jjFourTwist` yields a nontrivial Hom-Jacobi–Jordan algebra `jjFourHomAlg` with non-identity twist
map and nonzero multiplication. -/
theorem jjFour_homJJ_witness :
    Nontrivial JJFourAlg ∧
      IsHomJacobiJordan (HomAlgebra.ofNonUnitalAlg ℚ JJFourAlg) ∧
      (∃ x : JJFourAlg, x * x ≠ 0) ∧
      Function.Bijective jjFourTwist ∧
      IsHomJacobiJordan jjFourHomAlg ∧
      jjFourHomAlg.twist ≠ LinearMap.id ∧
      ∃ y : JJFourAlg, jjFourHomAlg.mul y y ≠ 0 := by
  have h1 : IsHomJacobiJordan (HomAlgebra.ofNonUnitalAlg ℚ JJFourAlg) :=
    isHomJacobiJordan_ofNonUnitalAlg_iff.mpr inferInstance
  have h2 : IsHomJacobiJordan jjFourHomAlg :=
    isHomJacobiJordan_ofNonUnitalAlgTwist jjFourTwistHom
  refine ⟨inferInstance, h1, ⟨JJFourAlg.ofProd (1, 0, 0, 0), fun h ↦ ?_⟩,
    jjFourTwist.bijective, h2, fun h ↦ ?_, ⟨JJFourAlg.ofProd (1, 0, 0, 0), fun h ↦ ?_⟩⟩
  · have h1' := congrArg (fun w : JJFourAlg ↦ (JJFourAlg.ofProd.symm w).2.1) h
    simp at h1'
  · have h0 := congrArg (fun w : JJFourAlg ↦ (JJFourAlg.ofProd.symm w).1)
      (DFunLike.congr_fun h (JJFourAlg.ofProd (1, 0, 0, 0)))
    simp at h0
    norm_num at h0
  · have h1' := congrArg (fun w : JJFourAlg ↦ (JJFourAlg.ofProd.symm w).2.1) h
    simp at h1'

end Witness

/-! ### 4. Hom-Jordan Inclusion and Anticommutator Admissibility -/

section HomJordanAndAdmissible

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- First auxiliary identity `` in any Hom-Jacobi–Jordan algebra (`main.tex`, line 132):
$(x \ast x) \ast \alpha(y) + 2 \alpha(x) \ast (x \ast y) = 0$. -/
theorem IsHomJacobiJordan.mul_sq_twist_add_two_nsmul {H : HomAlgebra R A}
    (hH : IsHomJacobiJordan H) (x y : A) :
    H.mul (H.mul x x) (H.twist y) + (2 : ℕ) • H.mul (H.twist x) (H.mul x y) = 0 := by
  have hJ := hH.homJacobian_eq_zero x y x
  simp only [homJacobian_apply, hH.mul_comm y x, hH.mul_comm (H.mul x y) (H.twist x)] at hJ
  rw [two_nsmul]
  calc H.mul (H.mul x x) (H.twist y) +
        (H.mul (H.twist x) (H.mul x y) + H.mul (H.twist x) (H.mul x y))
      = H.mul (H.twist x) (H.mul x y) + H.mul (H.twist x) (H.mul x y) +
          H.mul (H.mul x x) (H.twist y) := by abel
    _ = 0 := hJ

/-- Second auxiliary identity `` in any Hom-Jacobi–Jordan algebra (`main.tex`,
line 138): $\alpha(x \ast x) \ast \alpha(y) + 2 \alpha^2(x) \ast (\alpha(x) \ast y) = 0$. -/
theorem IsHomJacobiJordan.twist_mul_sq_add_two_nsmul {H : HomAlgebra R A}
    (hH : IsHomJacobiJordan H) (x y : A) :
    H.mul (H.twist (H.mul x x)) (H.twist y) +
      (2 : ℕ) • H.mul (H.twist (H.twist x)) (H.mul (H.twist x) y) = 0 := by
  simpa [H.map_mul x x] using hH.mul_sq_twist_add_two_nsmul (H.twist x) y

/-- Every Hom-Jacobi–Jordan algebra over a commutative ring is a Hom-Jordan algebra
(`main.tex`, lines 126–149). -/
theorem IsHomJacobiJordan.toIsHomJordan {H : HomAlgebra R A} (hH : IsHomJacobiJordan H) :
    H.IsHomJordan := by
  refine (isHomJordan_iff_eq H).mpr ⟨hH.mul_comm, fun x y ↦ ?_⟩
  have h1 := eq_neg_of_add_eq_zero_left (hH.mul_sq_twist_add_two_nsmul x y)
  have h2 := eq_neg_of_add_eq_zero_left (hH.twist_mul_sq_add_two_nsmul x (H.mul x y))
  rw [hH.mul_comm (H.twist y) (H.twist x), ← H.map_mul x y,
    hH.mul_comm (H.mul (H.mul x x) (H.twist y)) (H.twist (H.twist x))]
  symm
  calc H.mul (H.twist (H.mul x x)) (H.twist (H.mul x y))
      = -((2 : ℕ) • H.mul (H.twist (H.twist x)) (H.mul (H.twist x) (H.mul x y))) := h2
    _ = H.mul (H.twist (H.twist x)) (-((2 : ℕ) • H.mul (H.twist x) (H.mul x y))) := by
        simp [map_neg, map_nsmul]
    _ = H.mul (H.twist (H.twist x)) (H.mul (H.mul x x) (H.twist y)) := by rw [← h1]

/-- Over any commutative ring, the plus Hom-algebra `H.plus` of a Hom-associative algebra `H` is
Hom-Jordan (`main.tex`, line 150). -/
theorem IsHomAssociative.plus_isHomJordan {H : HomAlgebra R A} [H.IsHomAssociative] :
    H.plus.IsHomJordan :=
  HomAlgebra.IsHomAssociative.isHomJordan_plus

/-- Over any commutative ring, `H.plus` of a Hom-associative algebra `H` is Hom-Jacobi–Jordan if
and only if twice the cyclic anticommutator Jacobian vanishes (`main.tex`, lines 151–163). -/
theorem IsHomAssociative.isHomJacobiJordan_plus_iff_nsmul {H : HomAlgebra R A}
    [H.IsHomAssociative] :
    IsHomJacobiJordan H.plus ↔
      ∀ x y z : A, (2 : ℕ) • ((H.mul (H.mul x y) (H.twist z) + H.mul (H.mul y x) (H.twist z)) +
        (H.mul (H.mul y z) (H.twist x) + H.mul (H.mul z y) (H.twist x)) +
        (H.mul (H.mul z x) (H.twist y) + H.mul (H.mul x z) (H.twist y))) = 0 := by
  have hass (a b c : A) : H.mul (H.twist a) (H.mul b c) = H.mul (H.mul a b) (H.twist c) :=
    (HomAlgebra.IsHomAssociative.mul_mul_twist a b c).symm
  have hjac_eq (x y z : A) :
      homJacobian H.plus x y z =
        (2 : ℕ) • ((H.mul (H.mul x y) (H.twist z) + H.mul (H.mul y x) (H.twist z)) +
          (H.mul (H.mul y z) (H.twist x) + H.mul (H.mul z y) (H.twist x)) +
          (H.mul (H.mul z x) (H.twist y) + H.mul (H.mul x z) (H.twist y))) := by
    simp only [homJacobian_apply, HomAlgebra.plus_mul_apply, HomAlgebra.plus_twist, map_add,
      LinearMap.add_apply, hass, two_nsmul]
    abel
  rw [isHomJacobiJordan_iff]
  refine ⟨fun ⟨_, hj⟩ x y z ↦ ?_, fun h ↦ ⟨fun x y ↦ add_comm _ _, fun x y z ↦ ?_⟩⟩
  · rw [← hjac_eq]; exact hj x y z
  · rw [hjac_eq]; exact h x y z

/-- Over a field of characteristic zero, `H.plus` of a Hom-associative algebra `H` is
Hom-Jacobi–Jordan if and only if the cyclic anticommutator Jacobian vanishes (`main.tex`, lines
151–163). -/
theorem IsHomAssociative.isHomJacobiJordan_plus_iff {K M : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] {H : HomAlgebra K M} [H.IsHomAssociative] :
    IsHomJacobiJordan H.plus ↔
      ∀ x y z : M, (H.mul (H.mul x y) (H.twist z) + H.mul (H.mul y x) (H.twist z)) +
        (H.mul (H.mul y z) (H.twist x) + H.mul (H.mul z y) (H.twist x)) +
        (H.mul (H.mul z x) (H.twist y) + H.mul (H.mul x z) (H.twist y)) = 0 := by
  rw [IsHomAssociative.isHomJacobiJordan_plus_iff_nsmul]
  refine forall₃_congr fun x y z ↦ ?_
  have htwo : (2 : K) ≠ 0 := two_ne_zero
  let S := (H.mul (H.mul x y) (H.twist z) + H.mul (H.mul y x) (H.twist z)) +
    (H.mul (H.mul y z) (H.twist x) + H.mul (H.mul z y) (H.twist x)) +
    (H.mul (H.mul z x) (H.twist y) + H.mul (H.mul x z) (H.twist y))
  have hcast : (2 : ℕ) • S = (2 : K) • S := by
    rw [← Nat.cast_smul_eq_nsmul K (2 : ℕ), Nat.cast_ofNat]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  change (2 : ℕ) • S = 0 at h
  rw [hcast] at h
  have h' := congrArg ((2 : K)⁻¹ • ·) h
  rw [smul_smul, inv_mul_cancel₀ htwo, one_smul, smul_zero] at h'
  exact h'

end HomJordanAndAdmissible

end Papers.arxiv_2105_14650
