module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ved Prakash Gupta, Lav Kumar Singh, "On
   strong Arens irregularity of projective tensor product of Hilbert-Schmidt space",
   arXiv:2108.13946, https://arxiv.org/abs/2108.13946. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
  Authors: Ved Prakash Gupta, Lav Kumar Singh
  Title: On strong Arens irregularity of projective tensor product of Hilbert-Schmidt space
  Source: arXiv:2108.13946 (https://arxiv.org/abs/2108.13946);
    Houston J. Mathematics 48 (2) (2022), 337-351
  Copyright: Copyright (c) 2021-2022 Ved Prakash Gupta, Lav Kumar Singh (retained under CC BY 4.0)
  Source license: Creative Commons Attribution 4.0 International (CC BY 4.0)
    https://creativecommons.org/licenses/by/4.0/
    https://creativecommons.org/licenses/by/4.0/legalcode
    (provided without warranties per Section 5, Disclaimer of Warranties)
  Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the source.
  Non-endorsement: No endorsement by the original authors or publisher is implied.
-/

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Basic.Denumerable
public import Papers.arxiv_2108_13946.MainTheorem

/-!
# Induced Banach Algebra Structure on the Predual $S_1(\mathcal{H})$ of $B(\mathcal{H})$

This module formalizes Section 3.3.1 (*"The predual of $B(\ell^2)$"*) and Remark 3.11 of Ved
Prakash Gupta and Lav Kumar Singh, *"On strong Arens irregularity of
projective tensor product of Hilbert-Schmidt space"* (`arXiv:2108.13946`, Houston J. Mathematics
48 (2) (2022), 337–351), under standard Lean axioms:

1. **Banach algebra structure on $\mathcal{K}^* = \mathrm{StrongDual}\;\mathbb{C}\;\mathcal{K}$
   (`DualHSAlgebra H`)**: Under the Fréchet–Riesz identification
   `InnerProductSpace.toDual ℂ (HSAlgebra H) : HSAlgebra H ≃ₗᵢ⋆[ℂ] StrongDual ℂ (HSAlgebra H)`,
   operator composition on $\mathcal{K} = S_2(\mathcal{H})$ induces the Banach algebra product
   $\langle \cdot, T \rangle \cdot \langle \cdot, S \rangle := \langle \cdot, T \circ S \rangle$.
2. **Coordinatewise conjugation and $\mathcal{K} \cong \mathcal{K}^*$ (`entrywiseConjHS e`,
   `hsEquivDualHS e`)**: For a Hilbert basis `e : HilbertBasis ℕ ℂ H`, coordinatewise complex
   conjugation in the matrix-unit basis `{e_{ij}}` is a conjugate-linear isometric algebra
   involution on `HSAlgebra H`, yielding a $\mathbb{C}$-linear isometric algebra isomorphism
   `hsEquivDualHS e : HSAlgebra H ≃ₗᵢ[ℂ] DualHSAlgebra H`.
3. **Induced Banach algebra structure on $S_1(\mathcal{H})$ (`PredualTraceClassAlgebra H e`)**:
   Transporting the projective tensor algebra structure of
   $\mathcal{K}^* \otimes^\gamma \mathcal{K}$ along the Hilbert-space identification
   $\mathcal{H} \cong \mathcal{K}$ and the canonical isometric isomorphism
   $\mathcal{H}^* \otimes^\gamma \mathcal{H} \cong S_1(\mathcal{H})$
   (`OperatorIdeal.projectiveTensorDualEquivTraceClass ℂ H H`) endows $S_1(\mathcal{H})$ with a
   Banach algebra structure isometrically algebra-isomorphic to
   $A = \mathcal{K} \otimes^\gamma \mathcal{K}$ (`projectiveHSSquareEquivPredualTraceClass e`).
   Consequently, `PredualTraceClassAlgebra H e` is not Arens regular, and its strong Arens
   irregularity is equivalent to that of `ProjectiveHSSquare H`.
4. **Direct-sum counterexamples (`ZeroRightDirectSum E₁ E₂`, Remark 3.11(2))**: For any Banach
   algebra `E₁` and Banach space `E₂`, the $\ell^1$-direct sum $E_1 \oplus_1 E_2$ with
   multiplication $(a, y) \cdot (b, z) = (a \cdot b, 0)$ is a Banach algebra that fails to be
   Arens regular whenever `E₁` is not Arens regular, and fails to be strongly Arens irregular
   whenever `E₂` is non-reflexive.
-/

public section

noncomputable section

open Filter Topology ContinuousLinearMap InnerProductSpace UniformSpace PaperLib
  PaperLib.OperatorIdeal BanachAlgebra NormedSpace
open scoped ENNReal NNReal InnerProductSpace TensorProduct ComplexConjugate lp

namespace Papers.arxiv_2108_13946

/-! ### 1. Banach Algebra Structure on $\mathcal{K}^*$ (`DualHSAlgebra H`) -/

section DualHSDef

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The dual space $\mathcal{K}^* = \mathrm{StrongDual}\;\mathbb{C}\;\mathcal{K}$ equipped with
the Banach algebra multiplication
$\langle \cdot, T \rangle \cdot \langle \cdot, S \rangle := \langle \cdot, T \circ S \rangle$. -/
@[ext]
structure DualHSAlgebra where
  /-- The underlying continuous linear functional in `StrongDual ℂ (HSAlgebra H)`. -/
  toStrongDual : StrongDual ℂ (HSAlgebra H)

end DualHSDef

namespace DualHSAlgebra

section VectorSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem toStrongDual_injective :
    Function.Injective (toStrongDual : DualHSAlgebra H → StrongDual ℂ (HSAlgebra H)) :=
  fun _ _ ↦ DualHSAlgebra.ext

instance : Zero (DualHSAlgebra H) := ⟨⟨0⟩⟩
instance : Add (DualHSAlgebra H) := ⟨fun x y ↦ ⟨x.toStrongDual + y.toStrongDual⟩⟩
instance : Neg (DualHSAlgebra H) := ⟨fun x ↦ ⟨-x.toStrongDual⟩⟩
instance : Sub (DualHSAlgebra H) := ⟨fun x y ↦ ⟨x.toStrongDual - y.toStrongDual⟩⟩
instance {R : Type*} [SMul R (StrongDual ℂ (HSAlgebra H))] : SMul R (DualHSAlgebra H) :=
  ⟨fun c x ↦ ⟨c • x.toStrongDual⟩⟩

@[simp, grind =] theorem toStrongDual_zero : (0 : DualHSAlgebra H).toStrongDual = 0 := rfl
@[simp, grind =] theorem toStrongDual_add (x y : DualHSAlgebra H) :
    (x + y).toStrongDual = x.toStrongDual + y.toStrongDual := rfl
@[simp, grind =] theorem toStrongDual_smul {R : Type*} [SMul R (StrongDual ℂ (HSAlgebra H))]
    (c : R) (x : DualHSAlgebra H) : (c • x).toStrongDual = c • x.toStrongDual := rfl

instance : AddCommGroup (DualHSAlgebra H) :=
  toStrongDual_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance : Module ℂ (DualHSAlgebra H) :=
  toStrongDual_injective.module ℂ
    { toFun := toStrongDual, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } fun _ _ ↦ rfl

/-- The operator dual norm on `DualHSAlgebra H` as an `AddGroupNorm`. -/
@[expose] def addGroupNorm : AddGroupNorm (DualHSAlgebra H) where
  toFun x := ‖x.toStrongDual‖
  map_zero' := by simp
  add_le' x y := norm_add_le x.toStrongDual y.toStrongDual
  neg' x := norm_neg x.toStrongDual
  eq_zero_of_map_eq_zero' x hx := DualHSAlgebra.ext <| by
    rw [toStrongDual_zero]; ext T
    exact norm_le_zero_iff.mp (by simpa [hx] using x.toStrongDual.le_opNorm T)

instance : NormedAddCommGroup (DualHSAlgebra H) := addGroupNorm.toNormedAddCommGroup
@[simp, grind =] theorem norm_eq (x : DualHSAlgebra H) : ‖x‖ = ‖x.toStrongDual‖ := rfl
instance : NormedSpace ℂ (DualHSAlgebra H) where
  norm_smul_le c x := by rw [norm_eq, norm_eq, toStrongDual_smul]; exact norm_smul_le c _

/-- Linear isometric equivalence between `DualHSAlgebra H` and `StrongDual ℂ (HSAlgebra H)`. -/
@[expose] def toStrongDualEquiv : DualHSAlgebra H ≃ₗᵢ[ℂ] StrongDual ℂ (HSAlgebra H) where
  toFun := toStrongDual; invFun := mk; map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv _ := rfl; right_inv _ := rfl; norm_map' _ := rfl

@[simp, grind =] theorem toStrongDualEquiv_apply (x : DualHSAlgebra H) :
    toStrongDualEquiv x = x.toStrongDual := rfl
@[simp, grind =] theorem toStrongDualEquiv_symm_apply (f : StrongDual ℂ (HSAlgebra H)) :
    toStrongDualEquiv.symm f = ⟨f⟩ := rfl
instance : CompleteSpace (DualHSAlgebra H) :=
  (completeSpace_congr (e := toStrongDualEquiv.toEquiv)
    toStrongDualEquiv.isometry.isUniformEmbedding).mpr inferInstance

/-- Fréchet–Riesz conjugate-linear isometric equivalence
`HSAlgebra H ≃ₗᵢ⋆[ℂ] DualHSAlgebra H` sending `T` to `⟨T, ·⟩`. -/
@[expose] def toDualEquiv : HSAlgebra H ≃ₗᵢ⋆[ℂ] DualHSAlgebra H :=
  (InnerProductSpace.toDual ℂ (HSAlgebra H)).trans toStrongDualEquiv.symm

@[simp, grind =] theorem toStrongDual_toDualEquiv (T : HSAlgebra H) :
    (toDualEquiv T).toStrongDual = InnerProductSpace.toDual ℂ (HSAlgebra H) T := rfl
@[simp, grind =] theorem toDualEquiv_symm_apply (φ : DualHSAlgebra H) :
    toDualEquiv.symm φ = (InnerProductSpace.toDual ℂ (HSAlgebra H)).symm φ.toStrongDual := rfl
end VectorSpace

section Algebra
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

instance : Mul (DualHSAlgebra H) where
  mul φ ψ := toDualEquiv (toDualEquiv.symm φ * toDualEquiv.symm ψ)
theorem mul_def (φ ψ : DualHSAlgebra H) :
    φ * ψ = toDualEquiv (toDualEquiv.symm φ * toDualEquiv.symm ψ) := rfl
@[simp, grind =] theorem toDualEquiv_mul (T S : HSAlgebra H) :
    toDualEquiv (T * S) = toDualEquiv T * toDualEquiv S := by
  rw [mul_def, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
theorem toDualEquiv_symm_mul (φ ψ : DualHSAlgebra H) :
    toDualEquiv.symm (φ * ψ) = toDualEquiv.symm φ * toDualEquiv.symm ψ := by
  rw [mul_def, LinearIsometryEquiv.symm_apply_apply]

instance : NonUnitalRing (DualHSAlgebra H) where
  mul_assoc _ _ _ := toDualEquiv.symm.injective (by simp only [toDualEquiv_symm_mul, mul_assoc])
  left_distrib _ _ _ :=
    toDualEquiv.symm.injective (by simp only [toDualEquiv_symm_mul, map_add, mul_add])
  right_distrib _ _ _ :=
    toDualEquiv.symm.injective (by simp only [toDualEquiv_symm_mul, map_add, add_mul])
  zero_mul _ := toDualEquiv.symm.injective (by simp only [toDualEquiv_symm_mul, map_zero, zero_mul])
  mul_zero _ := toDualEquiv.symm.injective (by simp only [toDualEquiv_symm_mul, map_zero, mul_zero])
instance : IsScalarTower ℂ (DualHSAlgebra H) (DualHSAlgebra H) where
  smul_assoc _ _ _ := toDualEquiv.symm.injective
    (by simp only [smul_eq_mul, toDualEquiv_symm_mul, map_smulₛₗ, smul_mul_assoc])
instance : SMulCommClass ℂ (DualHSAlgebra H) (DualHSAlgebra H) where
  smul_comm _ _ _ := toDualEquiv.symm.injective
    (by simp only [smul_eq_mul, toDualEquiv_symm_mul, map_smulₛₗ, mul_smul_comm])
instance : NonUnitalNormedRing (DualHSAlgebra H) where
  dist_eq x y := by rw [dist_eq_norm_sub, norm_sub_rev, sub_eq_add_neg, add_comm]
  norm_mul_le φ ψ := by
    rw [← toDualEquiv.symm.norm_map, toDualEquiv_symm_mul]
    exact (norm_mul_le _ _).trans (by rw [toDualEquiv.symm.norm_map, toDualEquiv.symm.norm_map])

end Algebra

end DualHSAlgebra

/-! ### 2. Entrywise Conjugation on $\mathcal{K}$ and $\mathcal{K} \cong \mathcal{K}^*$ -/

section EntrywiseConjugation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Coordinatewise complex conjugation on `HSAlgebra H` in the matrix-unit basis
`{e_{ij}}`, sending `∑ c_{ij} e_{ij} ↦ ∑ conj(c_{ij}) e_{ij}`. -/
@[expose] def entrywiseConjHS (e : HilbertBasis ℕ ℂ H) : HSAlgebra H ≃ₗᵢ⋆[ℂ] HSAlgebra H where
  toFun X := (matrixUnitBasis e).repr.symm (star ((matrixUnitBasis e).repr X))
  invFun X := (matrixUnitBasis e).repr.symm (star ((matrixUnitBasis e).repr X))
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  left_inv _ := by simp
  right_inv _ := by simp
  norm_map' _ := by simp

theorem entrywiseConjHS_def (e : HilbertBasis ℕ ℂ H) (X : HSAlgebra H) :
    entrywiseConjHS e X = (matrixUnitBasis e).repr.symm (star ((matrixUnitBasis e).repr X)) := rfl

@[simp, grind =] theorem entrywiseConjHS_symm_apply (e : HilbertBasis ℕ ℂ H) (X : HSAlgebra H) :
    (entrywiseConjHS e).symm X = entrywiseConjHS e X := rfl

@[simp, grind =] theorem entrywiseConjHS_involutive (e : HilbertBasis ℕ ℂ H) (X : HSAlgebra H) :
    entrywiseConjHS e (entrywiseConjHS e X) = X := by simp [entrywiseConjHS_def]

@[simp, grind =] theorem entrywiseConjHS_matrixUnit (e : HilbertBasis ℕ ℂ H) (i j : ℕ) :
    entrywiseConjHS e (matrixUnit e i j) = matrixUnit e i j := by
  rw [entrywiseConjHS_def]
  have hstar : star ((matrixUnitBasis e).repr (matrixUnit e i j)) =
      (matrixUnitBasis e).repr (matrixUnit e i j) := by
    have hr := (matrixUnitBasis e).repr_self (i, j)
    rw [HilbertSchmidtOp.matrixUnitHilbertBasis_apply] at hr
    rw [hr]; ext p; simp only [lp.star_apply, lp.single_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [hstar, LinearIsometryEquiv.symm_apply_apply]

private lemma eq_of_map_matrixUnit_eq (e : HilbertBasis ℕ ℂ H)
    {f g : HSAlgebra H →L⋆[ℂ] HSAlgebra H}
    (h : ∀ i j, f (matrixUnit e i j) = g (matrixUnit e i j)) (X : HSAlgebra H) : f X = g X := by
  let S : Submodule ℂ (HSAlgebra H) :=
    { carrier := {x | f x = g x}
      add_mem' {x y} hx hy := by change f (x + y) = g (x + y); rw [map_add, map_add, hx, hy]
      zero_mem' := by change f 0 = g 0; simp
      smul_mem' c {x} hx := by
        change f (c • x) = g (c • x); rw [map_smulₛₗ, map_smulₛₗ, hx] }
  have hspan : Submodule.span ℂ (Set.range (matrixUnitBasis e)) ≤ S := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨⟨i, j⟩, rfl⟩; simpa [S] using h i j
  have hcl := closure_minimal hspan (isClosed_eq f.continuous g.continuous)
  have hx : X ∈ (Submodule.span ℂ (Set.range (matrixUnitBasis e))).topologicalClosure := by
    rw [(matrixUnitBasis e).dense_span]; exact Submodule.mem_top
  exact hcl hx

/-- Coordinatewise complex conjugation in the matrix-unit basis preserves operator multiplication:
`entrywiseConjHS e (X * Y) = entrywiseConjHS e X * entrywiseConjHS e Y`. -/
@[simp, grind =] theorem entrywiseConjHS_mul (e : HilbertBasis ℕ ℂ H) (X Y : HSAlgebra H) :
    entrywiseConjHS e (X * Y) = entrywiseConjHS e X * entrywiseConjHS e Y := by
  let cCLM := (entrywiseConjHS e).toContinuousLinearEquiv.toContinuousLinearMap
  have hunit (i j : ℕ) (Z : HSAlgebra H) :
      entrywiseConjHS e (matrixUnit e i j * Z) = matrixUnit e i j * entrywiseConjHS e Z :=
    eq_of_map_matrixUnit_eq e
      (f := cCLM.comp (ContinuousLinearMap.mul ℂ (HSAlgebra H) (matrixUnit e i j)))
      (g := (ContinuousLinearMap.mul ℂ (HSAlgebra H) (matrixUnit e i j)).comp cCLM) (fun k l ↦ by
        change entrywiseConjHS e (matrixUnit e i j * matrixUnit e k l) =
          matrixUnit e i j * entrywiseConjHS e (matrixUnit e k l)
        rw [entrywiseConjHS_matrixUnit, matrixUnit_mul]; split_ifs <;> simp) Z
  exact eq_of_map_matrixUnit_eq e
    (f := cCLM.comp ((ContinuousLinearMap.mul ℂ (HSAlgebra H)).flip Y))
    (g := ((ContinuousLinearMap.mul ℂ (HSAlgebra H)).flip (entrywiseConjHS e Y)).comp cCLM)
    (fun i j ↦ by
      change entrywiseConjHS e (matrixUnit e i j * Y) =
        entrywiseConjHS e (matrixUnit e i j) * entrywiseConjHS e Y
      rw [entrywiseConjHS_matrixUnit]; exact hunit i j Y) X

/-- Canonical $\mathbb{C}$-linear isometric algebra isomorphism
`HSAlgebra H ≃ₗᵢ[ℂ] DualHSAlgebra H` obtained by composing coordinatewise matrix conjugation
with the Fréchet–Riesz representation `DualHSAlgebra.toDualEquiv`. -/
@[expose] def hsEquivDualHS (e : HilbertBasis ℕ ℂ H) : HSAlgebra H ≃ₗᵢ[ℂ] DualHSAlgebra H :=
  (entrywiseConjHS e).trans DualHSAlgebra.toDualEquiv

theorem hsEquivDualHS_def (e : HilbertBasis ℕ ℂ H) (X : HSAlgebra H) :
    hsEquivDualHS e X = DualHSAlgebra.toDualEquiv (entrywiseConjHS e X) := rfl

@[simp, grind =] theorem hsEquivDualHS_mul (e : HilbertBasis ℕ ℂ H) (X Y : HSAlgebra H) :
    hsEquivDualHS e (X * Y) = hsEquivDualHS e X * hsEquivDualHS e Y := by
  simp [hsEquivDualHS_def]

end EntrywiseConjugation

/-! ### 3. Induced Banach Algebra Structure on $S_1(\mathcal{H})$ (`PredualTraceClassAlgebra`) -/

section HilbertEquivHS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def lpTwoCongr {ι κ : Type*} (σ : ι ≃ κ) : ℓ²(ι, ℂ) ≃ₗᵢ[ℂ] ℓ²(κ, ℂ) where
  toFun f := ⟨fun k ↦ f (σ.symm k), by
    change Memℓp (fun k ↦ f (σ.symm k)) 2; rw [memℓp_gen_iff (by norm_num)]
    exact σ.symm.summable_iff.mpr ((lp.memℓp f).summable (by norm_num))⟩
  invFun g := ⟨fun i ↦ g (σ i), by
    change Memℓp (fun i ↦ g (σ i)) 2; rw [memℓp_gen_iff (by norm_num)]
    exact σ.summable_iff.mpr ((lp.memℓp g).summable (by norm_num))⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ rfl)
  left_inv _ := Subtype.ext (funext fun _ ↦ by simp)
  right_inv _ := Subtype.ext (funext fun _ ↦ by simp)
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    congr 1; exact σ.symm.tsum_eq fun i ↦ ‖f i‖ ^ (2 : ℝ)

/-- Canonical Hilbert-space linear isometric equivalence `H ≃ₗᵢ[ℂ] HSAlgebra H` induced by
`e : HilbertBasis ℕ ℂ H`, the matrix-unit Hilbert basis `matrixUnitBasis e`, and
`Denumerable.eqv (ℕ × ℕ) : (ℕ × ℕ) ≃ ℕ`. -/
def hilbertEquivHSAlgebra (e : HilbertBasis ℕ ℂ H) : H ≃ₗᵢ[ℂ] HSAlgebra H :=
  (e.repr.trans (lpTwoCongr (Denumerable.eqv (ℕ × ℕ)).symm)).trans
    (matrixUnitBasis e).repr.symm

private def dualHSOpEquivDualH (e : HilbertBasis ℕ ℂ H) :
    StrongDual ℂ (HSAlgebra H) ≃ₗᵢ[ℂ] StrongDual ℂ H :=
  LinearIsometryEquiv.ofBounds
    { toFun f := f.comp (hilbertEquivHSAlgebra e).toLinearIsometry.toContinuousLinearMap
      invFun g := g.comp (hilbertEquivHSAlgebra e).symm.toLinearIsometry.toContinuousLinearMap
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp
      left_inv _ := by ext; simp
      right_inv _ := by ext; simp }
    (fun f ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x ↦ by
      simpa [(hilbertEquivHSAlgebra e).norm_map] using f.le_opNorm (hilbertEquivHSAlgebra e x))
    (fun g ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun X ↦ by
      simpa [(hilbertEquivHSAlgebra e).symm.norm_map] using
        g.le_opNorm ((hilbertEquivHSAlgebra e).symm X))

/-- Canonical linear isometric equivalence `StrongDual ℂ H ≃ₗᵢ[ℂ] DualHSAlgebra H` induced by
`hilbertEquivHSAlgebra e`. -/
def dualHEquivDualHS (e : HilbertBasis ℕ ℂ H) : StrongDual ℂ H ≃ₗᵢ[ℂ] DualHSAlgebra H :=
  (DualHSAlgebra.toStrongDualEquiv.trans (dualHSOpEquivDualH e)).symm

/-- Canonical linear isometric equivalence
`TraceClassOp ℂ H H ≃ₗᵢ[ℂ] CompletedProjectiveTensor ℂ (DualHSAlgebra H) (HSAlgebra H)`
combining `OperatorIdeal.projectiveTensorDualEquivTraceClass ℂ H H` with
`dualHEquivDualHS e` and `hilbertEquivHSAlgebra e`. -/
def predualEquivDualHSTensorHS (e : HilbertBasis ℕ ℂ H) :
    TraceClassOp ℂ H H ≃ₗᵢ[ℂ]
      TauCeti.CompletedProjectiveTensor ℂ (DualHSAlgebra H) (HSAlgebra H) :=
  (OperatorIdeal.projectiveTensorDualEquivTraceClass ℂ H H).symm.trans
    (TauCeti.CompletedProjectiveTensor.mapIsometryEquiv
      (dualHEquivDualHS e) (hilbertEquivHSAlgebra e))

end HilbertEquivHS

section PredualDef
/-- The predual $S_1(\mathcal{H}) = \mathrm{TraceClassOp}\;\mathbb{C}\;H\;H$ of $B(\mathcal{H})$
equipped with the Banach algebra structure transported from
$\mathcal{K}^* \otimes^\gamma \mathcal{K}$ along `predualEquivDualHSTensorHS e`
(Section 3.3.1 of `arXiv:2108.13946`). -/
@[ext]
structure PredualTraceClassAlgebra
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (_e : HilbertBasis ℕ ℂ H) where
  /-- The underlying trace-class operator in `TraceClassOp ℂ H H`. -/
  toTraceClass : TraceClassOp ℂ H H
end PredualDef

namespace PredualTraceClassAlgebra
section VectorSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {e : HilbertBasis ℕ ℂ H}

theorem toTraceClass_injective :
    Function.Injective (toTraceClass : PredualTraceClassAlgebra H e → TraceClassOp ℂ H H) :=
  fun _ _ ↦ PredualTraceClassAlgebra.ext

instance : Zero (PredualTraceClassAlgebra H e) := ⟨⟨0⟩⟩
instance : Add (PredualTraceClassAlgebra H e) := ⟨fun x y ↦ ⟨x.toTraceClass + y.toTraceClass⟩⟩
instance : Neg (PredualTraceClassAlgebra H e) := ⟨fun x ↦ ⟨-x.toTraceClass⟩⟩
instance : Sub (PredualTraceClassAlgebra H e) := ⟨fun x y ↦ ⟨x.toTraceClass - y.toTraceClass⟩⟩
instance {R : Type*} [SMul R (TraceClassOp ℂ H H)] : SMul R (PredualTraceClassAlgebra H e) :=
  ⟨fun c x ↦ ⟨c • x.toTraceClass⟩⟩

@[simp, grind =] theorem toTraceClass_zero : (0 : PredualTraceClassAlgebra H e).toTraceClass = 0 :=
  rfl
@[simp, grind =] theorem toTraceClass_add (x y : PredualTraceClassAlgebra H e) :
    (x + y).toTraceClass = x.toTraceClass + y.toTraceClass := rfl
@[simp, grind =] theorem toTraceClass_smul {R : Type*} [SMul R (TraceClassOp ℂ H H)]
    (c : R) (x : PredualTraceClassAlgebra H e) : (c • x).toTraceClass = c • x.toTraceClass := rfl

instance : AddCommGroup (PredualTraceClassAlgebra H e) :=
  toTraceClass_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance : Module ℂ (PredualTraceClassAlgebra H e) :=
  toTraceClass_injective.module ℂ
    { toFun := toTraceClass, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } fun _ _ ↦ rfl

/-- The trace-class norm on `PredualTraceClassAlgebra H e` as an `AddGroupNorm`. -/
@[expose] def addGroupNorm : AddGroupNorm (PredualTraceClassAlgebra H e) where
  toFun x := ‖x.toTraceClass‖
  map_zero' := by simp
  add_le' x y := norm_add_le x.toTraceClass y.toTraceClass
  neg' x := norm_neg x.toTraceClass
  eq_zero_of_map_eq_zero' x hx := PredualTraceClassAlgebra.ext <| norm_eq_zero.mp hx

instance : NormedAddCommGroup (PredualTraceClassAlgebra H e) := addGroupNorm.toNormedAddCommGroup
@[simp, grind =] theorem norm_eq (x : PredualTraceClassAlgebra H e) : ‖x‖ = ‖x.toTraceClass‖ := rfl
instance : NormedSpace ℂ (PredualTraceClassAlgebra H e) where
  norm_smul_le c x := by rw [norm_eq, norm_eq, toTraceClass_smul]; exact norm_smul_le c _

/-- Linear isometric equivalence between `PredualTraceClassAlgebra H e` and
`TraceClassOp ℂ H H` as Banach spaces. -/
@[expose] def toTraceClassEquiv : PredualTraceClassAlgebra H e ≃ₗᵢ[ℂ] TraceClassOp ℂ H H where
  toFun := toTraceClass; invFun := mk; map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv _ := rfl; right_inv _ := rfl; norm_map' _ := rfl

@[simp, grind =] theorem toTraceClassEquiv_apply (x : PredualTraceClassAlgebra H e) :
    toTraceClassEquiv x = x.toTraceClass := rfl
@[simp, grind =] theorem toTraceClassEquiv_symm_apply (T : TraceClassOp ℂ H H) :
    (toTraceClassEquiv (H := H) (e := e)).symm T = ⟨T⟩ := rfl
instance : CompleteSpace (PredualTraceClassAlgebra H e) :=
  (completeSpace_congr (e := toTraceClassEquiv.toEquiv)
    toTraceClassEquiv.isometry.isUniformEmbedding).mpr inferInstance

/-- Linear isometric equivalence between `PredualTraceClassAlgebra H e` and
`TauCeti.CompletedProjectiveTensor ℂ (DualHSAlgebra H) (HSAlgebra H)`. -/
@[expose] def toDualHSTensorHSEquiv :
    PredualTraceClassAlgebra H e ≃ₗᵢ[ℂ]
      TauCeti.CompletedProjectiveTensor ℂ (DualHSAlgebra H) (HSAlgebra H) :=
  toTraceClassEquiv.trans (predualEquivDualHSTensorHS e)

end VectorSpace

section Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {e : HilbertBasis ℕ ℂ H}

instance : Mul (PredualTraceClassAlgebra H e) where
  mul x y := toDualHSTensorHSEquiv.symm (toDualHSTensorHSEquiv x * toDualHSTensorHSEquiv y)
theorem mul_def (x y : PredualTraceClassAlgebra H e) :
    x * y = toDualHSTensorHSEquiv.symm (toDualHSTensorHSEquiv x * toDualHSTensorHSEquiv y) := rfl
@[simp, grind =] theorem toDualHSTensorHSEquiv_mul (x y : PredualTraceClassAlgebra H e) :
    toDualHSTensorHSEquiv (x * y) = toDualHSTensorHSEquiv x * toDualHSTensorHSEquiv y := by
  rw [mul_def, LinearIsometryEquiv.apply_symm_apply]

instance : NonUnitalRing (PredualTraceClassAlgebra H e) where
  mul_assoc _ _ _ := toDualHSTensorHSEquiv.injective (by simp [mul_assoc])
  left_distrib _ _ _ := toDualHSTensorHSEquiv.injective (by simp [mul_add])
  right_distrib _ _ _ := toDualHSTensorHSEquiv.injective (by simp [add_mul])
  zero_mul _ := toDualHSTensorHSEquiv.injective (by simp)
  mul_zero _ := toDualHSTensorHSEquiv.injective (by simp)
instance : IsScalarTower ℂ (PredualTraceClassAlgebra H e) (PredualTraceClassAlgebra H e) where
  smul_assoc _ _ _ := toDualHSTensorHSEquiv.injective (by simp [smul_mul_assoc])
instance : SMulCommClass ℂ (PredualTraceClassAlgebra H e) (PredualTraceClassAlgebra H e) where
  smul_comm _ _ _ := toDualHSTensorHSEquiv.injective (by simp [mul_smul_comm])
instance : NonUnitalNormedRing (PredualTraceClassAlgebra H e) where
  dist_eq x y := by rw [dist_eq_norm_sub, norm_sub_rev, sub_eq_add_neg, add_comm]
  norm_mul_le x y := by
    rw [← toDualHSTensorHSEquiv.norm_map, toDualHSTensorHSEquiv_mul]
    exact (norm_mul_le _ _).trans
      (by rw [toDualHSTensorHSEquiv.norm_map, toDualHSTensorHSEquiv.norm_map])

end Algebra

end PredualTraceClassAlgebra

/-! ### 4. Isometric Algebra Equivalence $A \cong S_1(\mathcal{H})$ and Non-Arens-Regularity -/

section PredualMain

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Section 3.3.1 of `arXiv:2108.13946`**: Canonical $\mathbb{C}$-linear isometric algebra
isomorphism $A = \mathcal{K} \otimes^\gamma \mathcal{K} \simeqₗᵢ[\mathbb{C}] S_1(\mathcal{H})$
between `ProjectiveHSSquare H` and `PredualTraceClassAlgebra H e`. -/
@[expose] def projectiveHSSquareEquivPredualTraceClass (e : HilbertBasis ℕ ℂ H) :
    ProjectiveHSSquare H ≃ₗᵢ[ℂ] PredualTraceClassAlgebra H e :=
  (TauCeti.CompletedProjectiveTensor.mapIsometryEquiv
    (hsEquivDualHS e) (LinearIsometryEquiv.refl ℂ (HSAlgebra H))).trans
    PredualTraceClassAlgebra.toDualHSTensorHSEquiv.symm

@[simp, grind =] theorem projectiveHSSquareEquivPredualTraceClass_mul
    (e : HilbertBasis ℕ ℂ H) (u v : ProjectiveHSSquare H) :
    projectiveHSSquareEquivPredualTraceClass e (u * v) =
      projectiveHSSquareEquivPredualTraceClass e u *
        projectiveHSSquareEquivPredualTraceClass e v := by
  apply PredualTraceClassAlgebra.toDualHSTensorHSEquiv.injective
  simp only [projectiveHSSquareEquivPredualTraceClass, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply, PredualTraceClassAlgebra.toDualHSTensorHSEquiv_mul]
  exact TauCeti.CompletedProjectiveTensor.mapIsometryEquiv_mul
    (hsEquivDualHS e) (LinearIsometryEquiv.refl ℂ (HSAlgebra H))
    (hsEquivDualHS_mul e) (fun _ _ ↦ rfl) u v

/-- **Section 3.3.1 of `arXiv:2108.13946`**: With the induced Banach algebra multiplication,
the predual `PredualTraceClassAlgebra H e` of $B(\mathcal{H})$ is **not** Arens regular. -/
theorem not_isArensRegular_predualTraceClass (e : HilbertBasis ℕ ℂ H) :
    ¬ IsArensRegular ℂ (PredualTraceClassAlgebra H e) := by
  rw [← isArensRegular_iff_of_equiv
    (projectiveHSSquareEquivPredualTraceClass e).toContinuousLinearEquiv
    (projectiveHSSquareEquivPredualTraceClass_mul e)]
  exact not_isArensRegular_projectiveHSSquare e

/-- **Section 3.3.1 of `arXiv:2108.13946`**: `PredualTraceClassAlgebra H e` is strongly Arens
irregular if and only if `ProjectiveHSSquare H` is strongly Arens irregular. -/
theorem isStronglyArensIrregular_predualTraceClass_iff (e : HilbertBasis ℕ ℂ H) :
    IsStronglyArensIrregular ℂ (PredualTraceClassAlgebra H e) ↔
      IsStronglyArensIrregular ℂ (ProjectiveHSSquare H) :=
  (isStronglyArensIrregular_iff_of_equiv
    (projectiveHSSquareEquivPredualTraceClass e).toContinuousLinearEquiv
    (projectiveHSSquareEquivPredualTraceClass_mul e)).symm

/-- **Section 3.3.1 of `arXiv:2108.13946` (Headline Predual Result)**: With the Banach algebra
structure induced via $S_1(\mathcal{H}) \cong \mathcal{H}^* \otimes^\gamma \mathcal{H} \cong
\mathcal{K}^* \otimes^\gamma \mathcal{K} \cong \mathcal{K} \otimes^\gamma \mathcal{K}$, the
predual `PredualTraceClassAlgebra H e` of $B(\mathcal{H})$ is neither Arens regular nor
strongly Arens irregular. -/
theorem not_isArensRegular_and_not_isStronglyArensIrregular_predualTraceClass
    (e : HilbertBasis ℕ ℂ H) :
    ¬ IsArensRegular ℂ (PredualTraceClassAlgebra H e) ∧
      ¬ IsStronglyArensIrregular ℂ (PredualTraceClassAlgebra H e) :=
  ⟨not_isArensRegular_predualTraceClass e,
    fun hSAI ↦ (not_isArensRegular_and_not_isStronglyArensIrregular_projectiveHSSquare e).2.2.2
      ((isStronglyArensIrregular_predualTraceClass_iff e).mp hSAI)⟩

end PredualMain

/-! ### 5. Remark 3.11(2): Direct-Sum Banach Algebras $E_1 \oplus_1 E_2$ -/

section ZeroRightDirectSumDef

/-- **Remark 3.11(2)**: The $\ell^1$-direct sum $E_1 \oplus_1 E_2$
(`WithLp 1 (E₁ × E₂)`) equipped with the multiplication $(a, y) \cdot (b, z) = (a \cdot b, 0)$. -/
@[ext]
structure ZeroRightDirectSum (E₁ E₂ : Type*) where
  /-- The underlying pair in `WithLp 1 (E₁ × E₂)`. -/
  toWithLp : WithLp 1 (E₁ × E₂)

end ZeroRightDirectSumDef

namespace ZeroRightDirectSum

section VectorSpace

variable {E₁ E₂ : Type*}

/-- Construct an element of `ZeroRightDirectSum E₁ E₂` from coordinates `a : E₁` and `y : E₂`. -/
@[expose] def mkPair (a : E₁) (y : E₂) : ZeroRightDirectSum E₁ E₂ := ⟨WithLp.toLp 1 (a, y)⟩
/-- First coordinate in `E₁`. -/
@[expose] def fst (x : ZeroRightDirectSum E₁ E₂) : E₁ := x.toWithLp.fst
/-- Second coordinate in `E₂`. -/
@[expose] def snd (x : ZeroRightDirectSum E₁ E₂) : E₂ := x.toWithLp.snd

@[simp, grind =] theorem mkPair_fst (a : E₁) (y : E₂) : (mkPair a y).fst = a := rfl
@[simp, grind =] theorem mkPair_snd (a : E₁) (y : E₂) : (mkPair a y).snd = y := rfl
@[ext] theorem ext_pair {x y : ZeroRightDirectSum E₁ E₂}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  ZeroRightDirectSum.ext (WithLp.ofLp_injective (p := 1) (Prod.ext h1 h2))

instance [Zero E₁] [Zero E₂] : Zero (ZeroRightDirectSum E₁ E₂) := ⟨mkPair 0 0⟩
instance [Add E₁] [Add E₂] : Add (ZeroRightDirectSum E₁ E₂) :=
  ⟨fun x y ↦ mkPair (x.fst + y.fst) (x.snd + y.snd)⟩
instance [Neg E₁] [Neg E₂] : Neg (ZeroRightDirectSum E₁ E₂) := ⟨fun x ↦ mkPair (-x.fst) (-x.snd)⟩
instance [Sub E₁] [Sub E₂] : Sub (ZeroRightDirectSum E₁ E₂) :=
  ⟨fun x y ↦ mkPair (x.fst - y.fst) (x.snd - y.snd)⟩
instance {R : Type*} [SMul R E₁] [SMul R E₂] : SMul R (ZeroRightDirectSum E₁ E₂) :=
  ⟨fun c x ↦ mkPair (c • x.fst) (c • x.snd)⟩

@[simp, grind =] theorem zero_fst [Zero E₁] [Zero E₂] :
    (0 : ZeroRightDirectSum E₁ E₂).fst = 0 := rfl
@[simp, grind =] theorem zero_snd [Zero E₁] [Zero E₂] :
    (0 : ZeroRightDirectSum E₁ E₂).snd = 0 := rfl
@[simp, grind =] theorem add_fst [Add E₁] [Add E₂] (x y : ZeroRightDirectSum E₁ E₂) :
    (x + y).fst = x.fst + y.fst := rfl
@[simp, grind =] theorem add_snd [Add E₁] [Add E₂] (x y : ZeroRightDirectSum E₁ E₂) :
    (x + y).snd = x.snd + y.snd := rfl
@[simp, grind =] theorem smul_fst {R : Type*} [SMul R E₁] [SMul R E₂]
    (c : R) (x : ZeroRightDirectSum E₁ E₂) : (c • x).fst = c • x.fst := rfl
@[simp, grind =] theorem smul_snd {R : Type*} [SMul R E₁] [SMul R E₂]
    (c : R) (x : ZeroRightDirectSum E₁ E₂) : (c • x).snd = c • x.snd := rfl

section Normed
variable [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]

instance : AddCommGroup (ZeroRightDirectSum E₁ E₂) where
  add_assoc x y z := ext_pair (add_assoc x.fst y.fst z.fst) (add_assoc x.snd y.snd z.snd)
  zero_add x := ext_pair (zero_add x.fst) (zero_add x.snd)
  add_zero x := ext_pair (add_zero x.fst) (add_zero x.snd)
  neg_add_cancel x := ext_pair (neg_add_cancel x.fst) (neg_add_cancel x.snd)
  sub_eq_add_neg x y := ext_pair (sub_eq_add_neg x.fst y.fst) (sub_eq_add_neg x.snd y.snd)
  add_comm x y := ext_pair (add_comm x.fst y.fst) (add_comm x.snd y.snd)
  nsmul := nsmulRec
  zsmul := zsmulRec

private lemma norm_toWithLp_eq (x : ZeroRightDirectSum E₁ E₂) :
    ‖x.toWithLp‖ = ‖x.fst‖ + ‖x.snd‖ := WithLp.prod_norm_eq_of_L1 x.toWithLp

/-- The $\ell^1$-sum norm `‖x.fst‖ + ‖x.snd‖` on `ZeroRightDirectSum E₁ E₂`. -/
@[expose] def addGroupNorm : AddGroupNorm (ZeroRightDirectSum E₁ E₂) where
  toFun x := ‖x.toWithLp‖
  map_zero' := by simp [norm_toWithLp_eq]
  add_le' x y := by
    simp only [norm_toWithLp_eq, add_fst, add_snd]
    linarith [norm_add_le x.fst y.fst, norm_add_le x.snd y.snd]
  neg' x := by
    simp only [norm_toWithLp_eq]
    change ‖-x.fst‖ + ‖-x.snd‖ = ‖x.fst‖ + ‖x.snd‖; simp
  eq_zero_of_map_eq_zero' x hx := by
    rw [norm_toWithLp_eq] at hx
    exact ext_pair
      (norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg x.snd]) (norm_nonneg x.fst)))
      (norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg x.fst]) (norm_nonneg x.snd)))

instance : NormedAddCommGroup (ZeroRightDirectSum E₁ E₂) := addGroupNorm.toNormedAddCommGroup
@[simp, grind =] theorem norm_eq (x : ZeroRightDirectSum E₁ E₂) : ‖x‖ = ‖x.fst‖ + ‖x.snd‖ :=
  norm_toWithLp_eq x

instance [NormedSpace ℂ E₁] [NormedSpace ℂ E₂] : Module ℂ (ZeroRightDirectSum E₁ E₂) where
  one_smul x := ext_pair (one_smul ℂ x.fst) (one_smul ℂ x.snd)
  mul_smul c d x := ext_pair (mul_smul c d x.fst) (mul_smul c d x.snd)
  smul_zero c := ext_pair (smul_zero c) (smul_zero c)
  smul_add c x y := ext_pair (smul_add c x.fst y.fst) (smul_add c x.snd y.snd)
  add_smul c d x := ext_pair (add_smul c d x.fst) (add_smul c d x.snd)
  zero_smul x := ext_pair (zero_smul ℂ x.fst) (zero_smul ℂ x.snd)
instance [NormedSpace ℂ E₁] [NormedSpace ℂ E₂] : NormedSpace ℂ (ZeroRightDirectSum E₁ E₂) where
  norm_smul_le c x := by simp only [norm_eq, smul_fst, smul_snd, norm_smul, ← mul_add]; exact le_rfl
instance [CompleteSpace E₁] [CompleteSpace E₂] : CompleteSpace (ZeroRightDirectSum E₁ E₂) :=
  let e : ZeroRightDirectSum E₁ E₂ ≃ᵢ WithLp 1 (E₁ × E₂) :=
    { toFun := toWithLp, invFun := mk, left_inv _ := rfl, right_inv _ := rfl
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, WithLp.prod_norm_eq_of_L1, norm_eq,
          WithLp.sub_fst, WithLp.sub_snd]; rfl }
  (completeSpace_congr (e := e.toEquiv) e.isometry.isUniformEmbedding).mpr inferInstance

end Normed
end VectorSpace

section Algebra
variable {E₁ E₂ : Type*} [NonUnitalNormedRing E₁] [NormedSpace ℂ E₁]
  [IsScalarTower ℂ E₁ E₁] [SMulCommClass ℂ E₁ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]

instance : Mul (ZeroRightDirectSum E₁ E₂) where mul x y := mkPair (x.fst * y.fst) 0
omit [NormedSpace ℂ E₁] [IsScalarTower ℂ E₁ E₁] [SMulCommClass ℂ E₁ E₁] [NormedSpace ℂ E₂] in
theorem mul_def (x y : ZeroRightDirectSum E₁ E₂) : x * y = mkPair (x.fst * y.fst) 0 := rfl
omit [NormedSpace ℂ E₁] [IsScalarTower ℂ E₁ E₁] [SMulCommClass ℂ E₁ E₁] [NormedSpace ℂ E₂] in
@[simp, grind =] theorem mul_fst (x y : ZeroRightDirectSum E₁ E₂) :
    (x * y).fst = x.fst * y.fst := rfl
omit [NormedSpace ℂ E₁] [IsScalarTower ℂ E₁ E₁] [SMulCommClass ℂ E₁ E₁] [NormedSpace ℂ E₂] in
@[simp, grind =] theorem mul_snd (x y : ZeroRightDirectSum E₁ E₂) : (x * y).snd = 0 := rfl

instance : NonUnitalRing (ZeroRightDirectSum E₁ E₂) where
  mul_assoc x y z := ext_pair (mul_assoc x.fst y.fst z.fst) (by simp)
  left_distrib x y z := ext_pair (mul_add x.fst y.fst z.fst) (by simp)
  right_distrib x y z := ext_pair (add_mul x.fst y.fst z.fst) (by simp)
  zero_mul x := ext_pair (zero_mul x.fst) (by simp)
  mul_zero x := ext_pair (mul_zero x.fst) (by simp)
instance : IsScalarTower ℂ (ZeroRightDirectSum E₁ E₂) (ZeroRightDirectSum E₁ E₂) where
  smul_assoc c x y := ext_pair (smul_mul_assoc c x.fst y.fst) (by simp)
instance : SMulCommClass ℂ (ZeroRightDirectSum E₁ E₂) (ZeroRightDirectSum E₁ E₂) where
  smul_comm c x y := ext_pair (mul_smul_comm c x.fst y.fst).symm (by simp)
instance : NonUnitalNormedRing (ZeroRightDirectSum E₁ E₂) where
  dist_eq x y := by rw [dist_eq_norm_sub, norm_sub_rev, sub_eq_add_neg, add_comm]
  norm_mul_le x y := by
    rw [norm_eq, mul_fst, mul_snd, norm_zero, add_zero, norm_eq, norm_eq]
    calc ‖x.fst * y.fst‖ ≤ ‖x.fst‖ * ‖y.fst‖ := norm_mul_le x.fst y.fst
      _ ≤ (‖x.fst‖ + ‖x.snd‖) * (‖y.fst‖ + ‖y.snd‖) := by gcongr <;> simp [norm_nonneg]

attribute [local instance] ContinuousLinearMap.strongDualSeminormedAddCommGroup
  ContinuousLinearMap.strongDualNormedSpace
  ContinuousLinearMap.strongBidualSeminormedAddCommGroup
  ContinuousLinearMap.strongBidualNormedSpace

/-- Canonical left embedding `a ↦ (a, 0)` of `E₁` into `ZeroRightDirectSum E₁ E₂`. -/
@[expose] def inlCLM : E₁ →L[ℂ] ZeroRightDirectSum E₁ E₂ :=
  LinearMap.mkContinuous ⟨⟨(mkPair · 0), fun _ _ ↦ ext_pair rfl (add_zero 0).symm⟩,
    fun _ _ ↦ ext_pair rfl (smul_zero _).symm⟩ 1 fun a ↦ by simp
/-- Canonical projection `(a, y) ↦ a` from `ZeroRightDirectSum E₁ E₂` onto `E₁`. -/
@[expose] def fstCLM : ZeroRightDirectSum E₁ E₂ →L[ℂ] E₁ :=
  LinearMap.mkContinuous { toFun := fst, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    1 fun x ↦ by rw [one_mul, norm_eq]; exact le_add_of_nonneg_right (norm_nonneg x.snd)
/-- Canonical right embedding `y ↦ (0, y)` of `E₂` into `ZeroRightDirectSum E₁ E₂`. -/
@[expose] def inrCLM : E₂ →L[ℂ] ZeroRightDirectSum E₁ E₂ :=
  LinearMap.mkContinuous ⟨⟨(mkPair 0 ·), fun _ _ ↦ ext_pair (add_zero 0).symm rfl⟩,
    fun _ _ ↦ ext_pair (smul_zero _).symm rfl⟩ 1 fun y ↦ by simp
/-- Canonical projection `(a, y) ↦ y` from `ZeroRightDirectSum E₁ E₂` onto `E₂`. -/
@[expose] def sndCLM : ZeroRightDirectSum E₁ E₂ →L[ℂ] E₂ :=
  LinearMap.mkContinuous { toFun := snd, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    1 fun x ↦ by rw [one_mul, norm_eq]; exact le_add_of_nonneg_left (norm_nonneg x.fst)
omit [IsScalarTower ℂ E₁ E₁] [SMulCommClass ℂ E₁ E₁] in
theorem inlCLM_apply (a : E₁) : (inlCLM : E₁ →L[ℂ] ZeroRightDirectSum E₁ E₂) a = mkPair a 0 := rfl
omit [IsScalarTower ℂ E₁ E₁] [SMulCommClass ℂ E₁ E₁] in
theorem fstCLM_apply (x : ZeroRightDirectSum E₁ E₂) :
    (fstCLM : ZeroRightDirectSum E₁ E₂ →L[ℂ] E₁) x = x.fst := rfl
omit [IsScalarTower ℂ E₁ E₁] [SMulCommClass ℂ E₁ E₁] in
theorem inrCLM_apply (y : E₂) : (inrCLM : E₂ →L[ℂ] ZeroRightDirectSum E₁ E₂) y = mkPair 0 y := rfl
omit [IsScalarTower ℂ E₁ E₁] [SMulCommClass ℂ E₁ E₁] in
theorem sndCLM_apply (x : ZeroRightDirectSum E₁ E₂) :
    (sndCLM : ZeroRightDirectSum E₁ E₂ →L[ℂ] E₂) x = x.snd := rfl

/-- **Remark 3.11(2), part 1**: If `E₁` is not Arens regular, then
`ZeroRightDirectSum E₁ E₂` is not Arens regular. -/
theorem not_isArensRegular_of_not_isArensRegular_left (h1 : ¬ IsArensRegular ℂ E₁) :
    ¬ IsArensRegular ℂ (ZeroRightDirectSum E₁ E₂) := by
  have hmul : ∀ a b : E₁, (inlCLM : E₁ →L[ℂ] ZeroRightDirectSum E₁ E₂) (a * b) =
      inlCLM a * inlCLM b := fun a b ↦ ext_pair (by simp [inlCLM_apply]) (by simp [inlCLM_apply])
  intro hreg; apply h1; intro φ ψ
  have heq := congrArg
    (ContinuousLinearMap.precomp ℂ (ContinuousLinearMap.precomp ℂ
      (fstCLM : ZeroRightDirectSum E₁ E₂ →L[ℂ] E₁)))
    (hreg (ContinuousLinearMap.precomp ℂ (ContinuousLinearMap.precomp ℂ
        (inlCLM : E₁ →L[ℂ] ZeroRightDirectSum E₁ E₂)) φ)
      (ContinuousLinearMap.precomp ℂ (ContinuousLinearMap.precomp ℂ
        (inlCLM : E₁ →L[ℂ] ZeroRightDirectSum E₁ E₂)) ψ))
  rw [← ContinuousLinearMap.precomp_precomp_arensMul _ hmul,
    ← ContinuousLinearMap.precomp_precomp_arensMulRev _ hmul] at heq
  ext f
  have hf := congrArg (fun ξ : StrongDual ℂ (StrongDual ℂ E₁) ↦ ξ f) heq
  have hcomp : (f.comp (fstCLM : ZeroRightDirectSum E₁ E₂ →L[ℂ] E₁)).comp
      (inlCLM : E₁ →L[ℂ] ZeroRightDirectSum E₁ E₂) = f := by
    ext a; simp [fstCLM_apply, inlCLM_apply]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply, hcomp] using hf

/-- **Remark 3.11(2), part 2**: If `E₂` is non-reflexive, then
`ZeroRightDirectSum E₁ E₂` is not strongly Arens irregular. -/
theorem not_isStronglyArensIrregular_of_not_reflexive_right
    (h2 : ∃ Ψ : StrongDual ℂ (StrongDual ℂ E₂), Ψ ∉ (inclusionInDoubleDual ℂ E₂).range) :
    ¬ IsStronglyArensIrregular ℂ (ZeroRightDirectSum E₁ E₂) := by
  rcases h2 with ⟨Ψ, hΨ_not⟩
  let Φ : StrongDual ℂ (StrongDual ℂ (ZeroRightDirectSum E₁ E₂)) :=
    ContinuousLinearMap.precomp ℂ (ContinuousLinearMap.precomp ℂ
      (inrCLM : E₂ →L[ℂ] ZeroRightDirectSum E₁ E₂)) Ψ
  have hzero_left (f : StrongDual ℂ (ZeroRightDirectSum E₁ E₂)) (y : E₂) :
      dualRightAction ℂ (ZeroRightDirectSum E₁ E₂) f (inrCLM y) = 0 := by
    ext x
    have hx : (inrCLM y : ZeroRightDirectSum E₁ E₂) * x = 0 :=
      ext_pair (by simp [inrCLM_apply]) (by simp)
    simp [hx]
  have hzero_right (f : StrongDual ℂ (ZeroRightDirectSum E₁ E₂))
      (x : ZeroRightDirectSum E₁ E₂) :
      (dualLeftAction ℂ (ZeroRightDirectSum E₁ E₂) x f).comp
        (inrCLM : E₂ →L[ℂ] ZeroRightDirectSum E₁ E₂) = 0 := by
    ext y
    have hy : (inrCLM y : ZeroRightDirectSum E₁ E₂) * x = 0 :=
      ext_pair (by simp [inrCLM_apply]) (by simp)
    simp [hy]
  have hmem : Φ ∈ leftTopologicalCenter ℂ (ZeroRightDirectSum E₁ E₂) := by
    intro χ; ext f
    have hbox : TauCeti.arensMul ℂ (ZeroRightDirectSum E₁ E₂) Φ χ f = 0 := by
      rw [arensMul_apply_eq_bidualLeftAction]
      have hb : (bidualLeftAction ℂ (ZeroRightDirectSum E₁ E₂) χ f).comp
          (inrCLM : E₂ →L[ℂ] ZeroRightDirectSum E₁ E₂) = 0 := by ext y; simp [hzero_left f y]
      change Ψ ((bidualLeftAction ℂ (ZeroRightDirectSum E₁ E₂) χ f).comp
        (inrCLM : E₂ →L[ℂ] ZeroRightDirectSum E₁ E₂)) = 0
      rw [hb, map_zero]
    have hdiamond : TauCeti.arensMulRev ℂ (ZeroRightDirectSum E₁ E₂) Φ χ f = 0 := by
      rw [arensMulRev_apply_eq_bidualRightAction]
      have hb : bidualRightAction ℂ (ZeroRightDirectSum E₁ E₂) f Φ = 0 := by
        ext x; rw [bidualRightAction_apply]
        change Ψ ((dualLeftAction ℂ (ZeroRightDirectSum E₁ E₂) x f).comp
          (inrCLM : E₂ →L[ℂ] ZeroRightDirectSum E₁ E₂)) = 0
        rw [hzero_right f x, map_zero]
      rw [hb, map_zero]
    rw [hbox, hdiamond]
  have hnot_range : Φ ∉ (inclusionInDoubleDual ℂ (ZeroRightDirectSum E₁ E₂)).range := by
    rintro ⟨x, hx⟩; apply hΨ_not; refine ⟨snd x, ?_⟩; ext g
    have h1 := congrArg (fun ξ : StrongDual ℂ (StrongDual ℂ (ZeroRightDirectSum E₁ E₂)) ↦
      ξ (g.comp (sndCLM : ZeroRightDirectSum E₁ E₂ →L[ℂ] E₂))) hx
    have hcomp : (g.comp (sndCLM : ZeroRightDirectSum E₁ E₂ →L[ℂ] E₂)).comp
        (inrCLM : E₂ →L[ℂ] ZeroRightDirectSum E₁ E₂) = g := by
      ext y; simp [sndCLM_apply, inrCLM_apply]
    simpa [Φ, ContinuousLinearMap.precomp_apply, hcomp, sndCLM_apply] using h1
  intro hSAI
  exact not_isLeftStronglyArensIrregular_of_exists ⟨Φ, hmem, hnot_range⟩ hSAI.1

end Algebra
end ZeroRightDirectSum
end Papers.arxiv_2108_13946
