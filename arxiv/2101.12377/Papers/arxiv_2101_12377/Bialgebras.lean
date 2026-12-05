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

public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Contraction
public import Papers.arxiv_2101_12377.ManinTriple

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open scoped NonUnitalAlgEquiv

/-!
# Coalgebras and Bialgebras of Nearly Associative Algebras

Formalization under standard Lean axioms of the second half of Section 5 (`\label{section4}`,
lines 1894–2082) of Mafoya Landry Dassoundo and Sergei Silvestrov, *Nearly associative and nearly
Hom-associative algebras and bialgebras* (`arXiv:2101.12377v1`).

## Main declarations

- `dualMulOfComul`, `comulOfDualMul`, `comulEquivDualMul`, `SatisfiesCoalgebraEq1`,
  `SatisfiesCoalgebraEq2`, `satisfiesCoalgebraEq1_iff_primal`, `satisfiesCoalgebraEq2_iff_primal`
- `primalEvalDualEquiv`, `isNearlyBimodule_primal_iff`, `isNearlyMatchedPair_of_comul_iff`,
  `isNearlyMatchedPair_of_comul_comm_iff`, `ZeroFiveAlg`,
  `exists_coalgebra_matchedPair_counterexample`
- `dualAct_leftMulOp_comm_rightMulOp`, `primalMulOnDualDual`, `dualComulOfPrimalMul`,
  `satisfiesCoalgebraEq1_dualComul_iff`, `satisfiesCoalgebraEq2_dualComul_iff`,
  `satisfiesCoalgebraEqs_and_dualEq1_iff_primal`, `satisfiesCoalgebraEqs_iff_dualComul_of_comm`
- `IsNearlyAssocBialgebra`, `standardManinTriple_tfae`, `standardManinTriple_tfae_of_comm`,
  `dualSignDualMul`, `exists_nontrivial_twoDim_nearlyAssocBialgebra`, `FourDimDualCoalgAlg`,
  `fourDimDualMul`, `exists_dualComul_bialgebra_counterexample`

## Source correspondence

- Section 5 (`\label{section4}`, lines 1894–2082 of `main.tex` in `arXiv:2101.12377v1`):
  - Thm. 5.7 (`\label{eq:coalgebra1}`–`\label{eq:coalgebra2}`, lines 1894–2033): `dualMulOfComul`,
    `comulOfDualMul`, `comulEquivDualMul`, `SatisfiesCoalgebraEq1`, `SatisfiesCoalgebraEq2`,
    `satisfiesCoalgebraEq1_iff_primal`, `satisfiesCoalgebraEq2_iff_primal`, `primalEvalDualEquiv`,
    `isNearlyBimodule_primal_iff`, `exists_coalgebra_matchedPair_counterexample`,
    `isNearlyMatchedPair_of_comul_iff`, `isNearlyMatchedPair_of_comul_comm_iff`.
  - Rem. 5.8, Def. 5.9 & Thm. 5.10 (lines 2034–2082): `dualAct_leftMulOp_comm_rightMulOp`,
    `primalMulOnDualDual`, `dualComulOfPrimalMul`, `satisfiesCoalgebraEq1_dualComul_iff`,
    `satisfiesCoalgebraEq2_dualComul_iff`, `satisfiesCoalgebraEqs_and_dualEq1_iff_primal`,
    `satisfiesCoalgebraEqs_iff_dualComul_of_comm`, `IsNearlyAssocBialgebra`,
    `standardManinTriple_tfae`, `standardManinTriple_tfae_of_comm`, `dualSignDualMul`,
    `exists_nontrivial_twoDim_nearlyAssocBialgebra`, `FourDimDualCoalgAlg`, `fourDimDualMul`,
    `exists_dualComul_bialgebra_counterexample`.

## Formalization notes

- Theorem 5.7 (lines 1894–2033 of `arXiv:2101.12377v1`): `\eqref{eq:coalgebra1}` and
  `\eqref{eq:coalgebra2}` are equivalent to the first three primal matched-pair equations (with
  $+ y \cdot (L_\circ^*(a) x)$ in the first equation and $a, b$ exchanged in lines 2008–2029;
  `satisfiesCoalgebraEq1_iff_primal`, `satisfiesCoalgebraEq2_iff_primal`), whereas the coadjoint
  bimodule conditions and fourth primal equation do not follow from commuting $L, R$ and nearly
  associativity of $(A^*, \circ)$ (`exists_coalgebra_matchedPair_counterexample`,
  `exists_dualComul_bialgebra_counterexample`); see `isNearlyMatchedPair_of_comul_iff` and
  `isNearlyMatchedPair_of_comul_comm_iff`.
- Remark 5.8 (lines 2034–2051): $L_\circ(x)$ on line 2045 is a typographical slip for $L_\circ(a)$;
  for the dual coalgebra map $\gamma : A^* \to A^* \otimes A^*$, `\eqref{eq:coalgebra2}` for
  $\gamma$ is unconditionally equivalent to `\eqref{eq:coalgebra2}` for $\Delta$
  (`satisfiesCoalgebraEq2_dualComul_iff`), whereas `\eqref{eq:coalgebra1}` for $\gamma$ is
  equivalent to the fourth primal matched-pair identity (`satisfiesCoalgebraEq1_dualComul_iff`) and
  does not follow from `\eqref{eq:coalgebra1}`–`\eqref{eq:coalgebra2}` for $\Delta$ even when both
  coadjoint bimodule conditions hold (`exists_dualComul_bialgebra_counterexample`); in the
  commutative case both pairs of coalgebra equations are equivalent
  (`satisfiesCoalgebraEqs_iff_dualComul_of_comm`).
- Definition 5.9 & Theorem 5.10 (lines 2052–2082): Definition 5.9 writes "nearly anti-flexible",
  "structure on $A$", and "`\eqref{eq:coalgebra2}` and `\eqref{eq:coalgebra2}`" for "nearly
  associative", "structure on $A^*$", and "`\eqref{eq:coalgebra1}` and `\eqref{eq:coalgebra2}`"
  (`IsNearlyAssocBialgebra`), and `(iii) → (ii)` requires the coadjoint bimodule and dual coalgebra
  conditions in general (`exists_dualComul_bialgebra_counterexample`, `standardManinTriple_tfae`,
  `standardManinTriple_tfae_of_comm`).
-/

@[expose] public section

namespace Papers.arxiv_2101_12377

private theorem eq_zero_of_forall_dual_apply_eq_zero (R : Type*) {A : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [Module.IsReflexive R A] {x : A}
    (h : ∀ b : Module.Dual R A, b x = 0) : x = 0 :=
  (Module.bijective_dual_eval R A).injective (LinearMap.ext fun b ↦ by simpa using h b)

/-! ### 1. Coalgebra–dual multiplication correspondence and coalgebra identities -/

section ComulDualMul
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Bilinear multiplication on `Module.Dual R A` induced by `Δ : A →ₗ[R] TensorProduct R A A`
via `dualMulOfComul Δ a b x = TensorProduct.dualDistrib R A A (a ⊗ₜ b) (Δ x)`. -/
def dualMulOfComul (Δ : A →ₗ[R] TensorProduct R A A) :
    Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A :=
  LinearMap.mk₂ R (fun a b ↦ (TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b)).comp Δ)
    (fun _ _ _ ↦ by ext x; simp [TensorProduct.add_tmul])
    (fun c a b ↦ by
      ext x; have h : (c • a) ⊗ₜ[R] b = c • (a ⊗ₜ[R] b) := TensorProduct.smul_tmul' c a b
      rw [LinearMap.comp_apply, h, map_smul]; rfl)
    (fun _ _ _ ↦ by ext x; simp [TensorProduct.tmul_add])
    (fun c a b ↦ by
      ext x; have h : a ⊗ₜ[R] (c • b) = c • (a ⊗ₜ[R] b) := TensorProduct.tmul_smul c a b
      rw [LinearMap.comp_apply, h, map_smul]; rfl)
/-- Definitional unfolding of `dualMulOfComul` on `a, b : Module.Dual R A`. -/
theorem dualMulOfComul_def (Δ : A →ₗ[R] TensorProduct R A A) (a b : Module.Dual R A) :
    dualMulOfComul Δ a b = (TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b)).comp Δ := rfl
@[simp, grind =] theorem dualMulOfComul_apply (Δ : A →ₗ[R] TensorProduct R A A)
    (a b : Module.Dual R A) (x : A) :
    dualMulOfComul Δ a b x = TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b) (Δ x) := rfl

section FiniteProjective
variable [Module.Finite R A] [Module.Projective R A]

/-- Canonical `R`-linear equivalence between `TensorProduct R A A` and
`Module.Dual R (TensorProduct R (Module.Dual R A) (Module.Dual R A))` for finite projective `A`. -/
noncomputable def tensorDualPairEquiv :
    TensorProduct R A A ≃ₗ[R] Module.Dual R (TensorProduct R (Module.Dual R A) (Module.Dual R A)) :=
  (TensorProduct.congr (Module.evalEquiv R A) (Module.evalEquiv R A)).trans
    (TensorProduct.dualDistribEquiv R (Module.Dual R A) (Module.Dual R A))

private theorem tensorDualPairEquiv_apply (t : TensorProduct R A A)
    (w : TensorProduct R (Module.Dual R A) (Module.Dual R A)) :
    tensorDualPairEquiv t w = TensorProduct.dualDistrib R A A w t := by
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    induction w using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [tensorDualPairEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
        TensorProduct.dualDistribEquiv_tmul_tmul, Module.evalEquiv_apply, Module.Dual.eval_apply,
        TensorProduct.dualDistrib_apply]
      exact mul_comm _ _
    | add _ _ hw₁ hw₂ => simp [map_add, hw₁, hw₂]
  | add _ _ ht₁ ht₂ => simp [map_add, ht₁, ht₂]

private theorem tensor_eq_zero_iff_forall_dualDistrib (t : TensorProduct R A A) :
    t = 0 ↔ ∀ a b : Module.Dual R A, TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b) t = 0 :=
  ⟨fun ht _ _ ↦ by simp [ht], fun h ↦ tensorDualPairEquiv.injective <| by
    rw [map_zero]
    exact TensorProduct.ext' fun a b ↦ by rw [tensorDualPairEquiv_apply]; exact h a b⟩

/-- Inverse coalgebra map `A →ₗ[R] TensorProduct R A A` associated with a bilinear multiplication
`μ` on `Module.Dual R A` when `A` is finite projective over `R`. -/
noncomputable def comulOfDualMul
    (μ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    A →ₗ[R] TensorProduct R A A :=
  tensorDualPairEquiv.symm.toLinearMap.comp
    ((TensorProduct.lift μ).dualMap.comp (Module.Dual.eval R A))
/-- `dualMulOfComul` is a left inverse to `comulOfDualMul` on a finite projective module `A`. -/
@[simp, grind =] theorem dualMulOfComul_comulOfDualMul
    (μ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    dualMulOfComul (comulOfDualMul μ) = μ := by
  ext a b x; rw [dualMulOfComul_apply, ← tensorDualPairEquiv_apply]; simp [comulOfDualMul]
/-- `comulOfDualMul` is a left inverse to `dualMulOfComul` on a finite projective module `A`. -/
@[simp, grind =] theorem comulOfDualMul_dualMulOfComul (Δ : A →ₗ[R] TensorProduct R A A) :
    comulOfDualMul (dualMulOfComul Δ) = Δ := by
  ext x; apply tensorDualPairEquiv.injective; refine TensorProduct.ext' fun a b ↦ ?_
  rw [comulOfDualMul, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    tensorDualPairEquiv_apply]; rfl
/-- Linear equivalence between coalgebra maps `A →ₗ[R] TensorProduct R A A` and bilinear
multiplications on `Module.Dual R A` for a finite projective `R`-module `A`. -/
noncomputable def comulEquivDualMul :
    (A →ₗ[R] TensorProduct R A A) ≃ₗ[R]
      (Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) where
  toFun := dualMulOfComul; invFun := comulOfDualMul
  left_inv := comulOfDualMul_dualMulOfComul; right_inv := dualMulOfComul_comulOfDualMul
  map_add' _ _ := by ext a b x; simp
  map_smul' _ _ := by ext a b x; simp
end FiniteProjective
end ComulDualMul

section CoalgebraIdentities
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

section Defs
variable (Δ : A →ₗ[R] TensorProduct R A A)
/-- First coalgebra compatibility identity on `Δ : A →ₗ[R] TensorProduct R A A`:
`((R(x) ⊗ id - σ(R(x) ⊗ id)) Δ(y)) + ((id ⊗ L(y) - σ(id ⊗ L(y))) Δ(x)) = 0` for all `x, y : A`. -/
def SatisfiesCoalgebraEq1 : Prop :=
  ∀ x y : A,
    ((rightMulOp R A x).rTensor A -
        (TensorProduct.comm R A A).toLinearMap.comp ((rightMulOp R A x).rTensor A)) (Δ y) +
      ((leftMulOp R A y).lTensor A -
        (TensorProduct.comm R A A).toLinearMap.comp ((leftMulOp R A y).lTensor A)) (Δ x) = 0
/-- Definitional unfolding of `SatisfiesCoalgebraEq1`. -/
theorem satisfiesCoalgebraEq1_def :
    SatisfiesCoalgebraEq1 Δ = ∀ x y : A,
      ((rightMulOp R A x).rTensor A -
          (TensorProduct.comm R A A).toLinearMap.comp ((rightMulOp R A x).rTensor A)) (Δ y) +
        ((leftMulOp R A y).lTensor A -
          (TensorProduct.comm R A A).toLinearMap.comp ((leftMulOp R A y).lTensor A)) (Δ x) = 0 :=
  rfl
@[simp, grind =] theorem satisfiesCoalgebraEq1_iff :
    SatisfiesCoalgebraEq1 Δ ↔ ∀ x y : A,
      ((rightMulOp R A x).rTensor A -
          (TensorProduct.comm R A A).toLinearMap.comp ((rightMulOp R A x).rTensor A)) (Δ y) +
        ((leftMulOp R A y).lTensor A -
          (TensorProduct.comm R A A).toLinearMap.comp ((leftMulOp R A y).lTensor A)) (Δ x) = 0 :=
  Iff.rfl
/-- Second coalgebra compatibility identity on `Δ : A →ₗ[R] TensorProduct R A A`:
`(L(x) ⊗ id) Δ(y) + σ(L(y) ⊗ id) Δ(x) = Δ(x * y) = σ(id ⊗ R(x)) Δ(y) + (id ⊗ R(y)) Δ(x)`
for all `x, y : A`. -/
def SatisfiesCoalgebraEq2 : Prop :=
  ∀ x y : A,
    (leftMulOp R A x).rTensor A (Δ y) +
        (TensorProduct.comm R A A).toLinearMap ((leftMulOp R A y).rTensor A (Δ x)) = Δ (x * y) ∧
      Δ (x * y) =
        (TensorProduct.comm R A A).toLinearMap ((rightMulOp R A x).lTensor A (Δ y)) +
          (rightMulOp R A y).lTensor A (Δ x)
/-- Definitional unfolding of `SatisfiesCoalgebraEq2`. -/
theorem satisfiesCoalgebraEq2_def :
    SatisfiesCoalgebraEq2 Δ = ∀ x y : A,
      (leftMulOp R A x).rTensor A (Δ y) +
          (TensorProduct.comm R A A).toLinearMap ((leftMulOp R A y).rTensor A (Δ x)) = Δ (x * y) ∧
        Δ (x * y) =
          (TensorProduct.comm R A A).toLinearMap ((rightMulOp R A x).lTensor A (Δ y)) +
            (rightMulOp R A y).lTensor A (Δ x) := rfl
@[simp, grind =] theorem satisfiesCoalgebraEq2_iff :
    SatisfiesCoalgebraEq2 Δ ↔ ∀ x y : A,
      (leftMulOp R A x).rTensor A (Δ y) +
          (TensorProduct.comm R A A).toLinearMap ((leftMulOp R A y).rTensor A (Δ x)) = Δ (x * y) ∧
        Δ (x * y) =
          (TensorProduct.comm R A A).toLinearMap ((rightMulOp R A x).lTensor A (Δ y)) +
            (rightMulOp R A y).lTensor A (Δ x) := Iff.rfl
end Defs

omit [IsScalarTower R A A] [SMulCommClass R A A] in
private theorem dualDistrib_rTensor (f : Module.End R A) (a b : Module.Dual R A)
    (t : TensorProduct R A A) :
    TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b) (f.rTensor A t) =
      TensorProduct.dualDistrib R A A (f.dualMap a ⊗ₜ[R] b) t := by
  induction t using TensorProduct.inductionOn with
  | tmul _ _ => rfl | add _ _ ht₁ ht₂ => simp [map_add, ht₁, ht₂]
omit [IsScalarTower R A A] [SMulCommClass R A A] in
private theorem dualDistrib_lTensor (f : Module.End R A) (a b : Module.Dual R A)
    (t : TensorProduct R A A) :
    TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b) (f.lTensor A t) =
      TensorProduct.dualDistrib R A A (a ⊗ₜ[R] f.dualMap b) t := by
  induction t using TensorProduct.inductionOn with
  | tmul _ _ => rfl | add _ _ ht₁ ht₂ => simp [map_add, ht₁, ht₂]
omit [IsScalarTower R A A] [SMulCommClass R A A] in
private theorem dualDistrib_comm_tmul (a b : Module.Dual R A) (t : TensorProduct R A A) :
    TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b) (TensorProduct.comm R A A t) =
      TensorProduct.dualDistrib R A A (b ⊗ₜ[R] a) t :=
  TensorProduct.dualDistrib_apply_comm (a ⊗ₜ[R] b) t

section FiniteProjectivePairing
variable [Module.Finite R A] [Module.Projective R A] (Δ : A →ₗ[R] TensorProduct R A A)
private theorem coalgebraEq1_pairing (x y : A) (a b : Module.Dual R A) :
    TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b)
        (((rightMulOp R A x).rTensor A -
            (TensorProduct.comm R A A).toLinearMap.comp ((rightMulOp R A x).rTensor A)) (Δ y) +
          ((leftMulOp R A y).lTensor A -
            (TensorProduct.comm R A A).toLinearMap.comp ((leftMulOp R A y).lTensor A)) (Δ x)) =
      b (dualLeftOnPrimal (dualMulOfComul Δ) (dualAct (rightMulOp R A) x a) y +
        y * dualLeftOnPrimal (dualMulOfComul Δ) a x -
        dualRightOnPrimal (dualMulOfComul Δ) a y * x -
        dualRightOnPrimal (dualMulOfComul Δ) (dualAct (leftMulOp R A) y a) x) := by
  set μ := dualMulOfComul Δ
  have h2 : b (y * dualLeftOnPrimal μ a x) = μ a (dualAct (leftMulOp R A) y b) x :=
    apply_dualLeftOnPrimal μ (dualAct (leftMulOp R A) y b) a x
  have h3 : b (dualRightOnPrimal μ a y * x) = μ (dualAct (rightMulOp R A) x b) a y :=
    apply_dualRightOnPrimal μ (dualAct (rightMulOp R A) x b) a y
  simp only [map_add, map_sub, LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    dualDistrib_comm_tmul, dualDistrib_rTensor, dualDistrib_lTensor, apply_dualLeftOnPrimal,
    apply_dualRightOnPrimal, h2, h3]
  dsimp only [μ, dualMulOfComul, LinearMap.mk₂_apply, LinearMap.comp_apply,
    dualAct_apply_eq_dualMap]; abel
/-- Unconditional equivalence on a finite projective `R`-algebra `A` between `SatisfiesCoalgebraEq1`
and the first primal matched-pair equation (with `+ y * L_∘*(a) x`). -/
theorem satisfiesCoalgebraEq1_iff_primal :
    SatisfiesCoalgebraEq1 Δ ↔
      ∀ (x y : A) (a : Module.Dual R A),
        dualLeftOnPrimal (dualMulOfComul Δ) (dualAct (rightMulOp R A) x a) y +
          y * dualLeftOnPrimal (dualMulOfComul Δ) a x -
          dualRightOnPrimal (dualMulOfComul Δ) a y * x -
          dualRightOnPrimal (dualMulOfComul Δ) (dualAct (leftMulOp R A) y a) x = 0 := by
  refine ⟨fun h x y a ↦ eq_zero_of_forall_dual_apply_eq_zero R fun b ↦ ?_,
    fun h x y ↦ (tensor_eq_zero_iff_forall_dualDistrib _).mpr fun a b ↦ ?_⟩
  · rw [← coalgebraEq1_pairing, h x y, map_zero]
  · rw [coalgebraEq1_pairing, h x y a, map_zero]
private theorem coalgebraEq2_fst_pairing (x y : A) (a b : Module.Dual R A) :
    TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b)
        (Δ (x * y) - ((leftMulOp R A x).rTensor A (Δ y) +
          (TensorProduct.comm R A A).toLinearMap ((leftMulOp R A y).rTensor A (Δ x)))) =
      b (dualLeftOnPrimal (dualMulOfComul Δ) a (x * y) -
        y * dualRightOnPrimal (dualMulOfComul Δ) a x -
        dualLeftOnPrimal (dualMulOfComul Δ) (dualAct (leftMulOp R A) x a) y) := by
  set μ := dualMulOfComul Δ
  have h2 : b (y * dualRightOnPrimal μ a x) = μ (dualAct (leftMulOp R A) y b) a x :=
    apply_dualRightOnPrimal μ (dualAct (leftMulOp R A) y b) a x
  simp only [map_sub, map_add, LinearEquiv.coe_coe, dualDistrib_comm_tmul, dualDistrib_rTensor,
    apply_dualLeftOnPrimal, h2]
  dsimp only [μ, dualMulOfComul, LinearMap.mk₂_apply, LinearMap.comp_apply,
    dualAct_apply_eq_dualMap]; abel
private theorem coalgebraEq2_snd_pairing (x y : A) (a b : Module.Dual R A) :
    TensorProduct.dualDistrib R A A (b ⊗ₜ[R] a)
        (Δ (x * y) - ((TensorProduct.comm R A A).toLinearMap ((rightMulOp R A x).lTensor A (Δ y)) +
          (rightMulOp R A y).lTensor A (Δ x))) =
      b (dualRightOnPrimal (dualMulOfComul Δ) a (x * y) -
        dualLeftOnPrimal (dualMulOfComul Δ) a y * x -
        dualRightOnPrimal (dualMulOfComul Δ) (dualAct (rightMulOp R A) y a) x) := by
  set μ := dualMulOfComul Δ
  have h2 : b (dualLeftOnPrimal μ a y * x) = μ a (dualAct (rightMulOp R A) x b) y :=
    apply_dualLeftOnPrimal μ (dualAct (rightMulOp R A) x b) a y
  simp only [map_sub, map_add, LinearEquiv.coe_coe, dualDistrib_comm_tmul, dualDistrib_lTensor,
    apply_dualRightOnPrimal, h2]
  dsimp only [μ, dualMulOfComul, LinearMap.mk₂_apply, LinearMap.comp_apply,
    dualAct_apply_eq_dualMap]; abel
/-- Unconditional equivalence on a finite projective `R`-algebra `A` between `SatisfiesCoalgebraEq2`
and the second and third primal matched-pair equations. -/
theorem satisfiesCoalgebraEq2_iff_primal :
    SatisfiesCoalgebraEq2 Δ ↔
      (∀ (x y : A) (a : Module.Dual R A),
        dualLeftOnPrimal (dualMulOfComul Δ) a (x * y) -
          y * dualRightOnPrimal (dualMulOfComul Δ) a x -
          dualLeftOnPrimal (dualMulOfComul Δ) (dualAct (leftMulOp R A) x a) y = 0) ∧
      (∀ (x y : A) (a : Module.Dual R A),
        dualRightOnPrimal (dualMulOfComul Δ) a (x * y) -
          dualLeftOnPrimal (dualMulOfComul Δ) a y * x -
          dualRightOnPrimal (dualMulOfComul Δ) (dualAct (rightMulOp R A) y a) x = 0) := by
  refine ⟨fun h ↦ ⟨fun x y a ↦ eq_zero_of_forall_dual_apply_eq_zero R fun b ↦ ?_,
      fun x y a ↦ eq_zero_of_forall_dual_apply_eq_zero R fun b ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ x y ↦ ⟨?_, ?_⟩⟩
  · rw [← coalgebraEq2_fst_pairing, (h x y).1, sub_self, map_zero]
  · rw [← coalgebraEq2_snd_pairing, (h x y).2, sub_self, map_zero]
  · rw [eq_comm, ← sub_eq_zero]
    exact (tensor_eq_zero_iff_forall_dualDistrib _).mpr fun a b ↦ by
      rw [coalgebraEq2_fst_pairing, h₁ x y a, map_zero]
  · rw [← sub_eq_zero]
    exact (tensor_eq_zero_iff_forall_dualDistrib _).mpr fun b a ↦ by
      rw [coalgebraEq2_snd_pairing, h₂ x y a, map_zero]
end FiniteProjectivePairing
end CoalgebraIdentities

/-! ### 2. Primal bimodule criterion, 5D counterexample, and sharp coalgebra matched-pair theorem -/
section PrimalBimoduleAndMatchedPair
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [Module.Finite R A] [Module.Projective R A]
section OfDualMul
variable (μ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A)
/-- Canonical evaluation `R`-linear equivalence `A ≃ₗ[R] Module.Dual R (DualAlg μ)` sending `x` to
`b ↦ b.val x`. -/
noncomputable def primalEvalDualEquiv : A ≃ₗ[R] Module.Dual R (DualAlg μ) :=
  (Module.evalEquiv R A).trans (DualAlg.toDualEquiv μ).dualMap
@[simp, grind =] theorem primalEvalDualEquiv_apply (x : A) (b : DualAlg μ) :
    primalEvalDualEquiv μ x b = b.val x := rfl
private theorem primalEvalDualEquiv_rightOnPrimal (a : DualAlg μ) (x : A) :
    primalEvalDualEquiv μ (DualAlg.rightOnPrimal μ a x) =
      dualAct (rightMulOp R (DualAlg μ)) a (primalEvalDualEquiv μ x) :=
  LinearMap.ext fun b ↦ apply_dualRightOnPrimal μ b.val a.val x
private theorem primalEvalDualEquiv_leftOnPrimal (a : DualAlg μ) (x : A) :
    primalEvalDualEquiv μ (DualAlg.leftOnPrimal μ a x) =
      dualAct (leftMulOp R (DualAlg μ)) a (primalEvalDualEquiv μ x) :=
  LinearMap.ext fun b ↦ apply_dualLeftOnPrimal μ b.val a.val x
/-- On a finite projective `R`-module `A` with nearly associative `DualAlg μ`, `(R_∘*, L_∘*, A)` is
a bimodule of `DualAlg μ` if and only if `μ (μ a b) c = μ (μ a c) b` for all `a, b, c`. -/
theorem isNearlyBimodule_primal_iff [IsNearlyAssociative (DualAlg μ)] :
    IsNearlyBimodule (DualAlg.rightOnPrimal μ) (DualAlg.leftOnPrimal μ) ↔
      ∀ a b c : Module.Dual R A, μ (μ a b) c = μ (μ a c) b := by
  have _ : Module.Projective R (DualAlg μ) :=
    Module.Projective.of_equiv (DualAlg.toDualEquiv μ).symm
  rw [isNearlyBimodule_congr (primalEvalDualEquiv μ)
      (primalEvalDualEquiv_rightOnPrimal μ) (primalEvalDualEquiv_leftOnPrimal μ),
    isNearlyBimodule_coadjoint_iff]
  exact ⟨fun h a b c ↦ congrArg BilinAlg.val (h ⟨a⟩ ⟨b⟩ ⟨c⟩),
    fun h a b c ↦ BilinAlg.ext (h a.val b.val c.val)⟩
end OfDualMul
section OfComul
variable [IsScalarTower R A A] [SMulCommClass R A A] [IsNearlyAssociative A]
  (Δ : A →ₗ[R] TensorProduct R A A) [IsNearlyAssociative (DualAlg (dualMulOfComul Δ))]
/-- Sharp characterization of when `(A, DualAlg (dualMulOfComul Δ), R_·*, L_·*, R_∘*, L_∘*)` is a
matched pair of nearly associative algebras in terms of `SatisfiesCoalgebraEq1 Δ`,
`SatisfiesCoalgebraEq2 Δ`, the two coadjoint bimodule conditions, and the fourth primal equation. -/
theorem isNearlyMatchedPair_of_comul_iff :
    IsNearlyMatchedPair (DualAlg.coadjointLeft (dualMulOfComul Δ))
        (DualAlg.coadjointRight (dualMulOfComul Δ)) (DualAlg.rightOnPrimal (dualMulOfComul Δ))
        (DualAlg.leftOnPrimal (dualMulOfComul Δ)) ↔
      IsNearlyBimodule (dualAct (rightMulOp R A)) (dualAct (leftMulOp R A)) ∧
        IsNearlyBimodule (DualAlg.rightOnPrimal (dualMulOfComul Δ))
          (DualAlg.leftOnPrimal (dualMulOfComul Δ)) ∧
        SatisfiesCoalgebraEq1 Δ ∧ SatisfiesCoalgebraEq2 Δ ∧
        (∀ (x y : A) (a : Module.Dual R A),
          dualRightOnPrimal (dualMulOfComul Δ) a x * y +
            dualRightOnPrimal (dualMulOfComul Δ) (dualAct (leftMulOp R A) x a) y -
            dualRightOnPrimal (dualMulOfComul Δ) a y * x -
            dualRightOnPrimal (dualMulOfComul Δ) (dualAct (leftMulOp R A) y a) x = 0) := by
  rw [isNearlyMatchedPair_dual_iff, satisfiesCoalgebraEq1_iff_primal,
    satisfiesCoalgebraEq2_iff_primal]
  exact ⟨fun ⟨_, _, hcA, hcD, h1, hd4, h2, h3⟩ ↦ ⟨hcA, hcD, h1, ⟨h2, h3⟩, hd4⟩,
    fun ⟨hcA, hcD, h1, ⟨h2, h3⟩, hd4⟩ ↦ ⟨‹_›, ‹_›, hcA, hcD, h1, hd4, h2, h3⟩⟩
/-- When `A` and `DualAlg (dualMulOfComul Δ)` are commutative nearly associative algebras on a
finite projective `R`-module `A`, `(A, DualAlg (dualMulOfComul Δ), R_·*, L_·*, R_∘*, L_∘*)` is a
matched pair if and only if `SatisfiesCoalgebraEq1 Δ` and `SatisfiesCoalgebraEq2 Δ` hold. -/
theorem isNearlyMatchedPair_of_comul_comm_iff (hcommA : ∀ x y : A, x * y = y * x)
    (hcommD : ∀ a b : Module.Dual R A, dualMulOfComul Δ a b = dualMulOfComul Δ b a) :
    IsNearlyMatchedPair (DualAlg.coadjointLeft (dualMulOfComul Δ))
        (DualAlg.coadjointRight (dualMulOfComul Δ)) (DualAlg.rightOnPrimal (dualMulOfComul Δ))
        (DualAlg.leftOnPrimal (dualMulOfComul Δ)) ↔
      SatisfiesCoalgebraEq1 Δ ∧ SatisfiesCoalgebraEq2 Δ := by
  rw [isNearlyMatchedPair_dual_comm_iff (dualMulOfComul Δ) hcommA hcommD,
    satisfiesCoalgebraEq1_iff_primal, satisfiesCoalgebraEq2_iff_primal]
end OfComul
end PrimalBimoduleAndMatchedPair

/-- Five-dimensional `R`-algebra carrier on `Fin 5 → R` equipped with zero multiplication. -/
abbrev ZeroFiveAlg (R : Type*) [CommRing R] :=
  BilinAlg (0 : (Fin 5 → R) →ₗ[R] (Fin 5 → R) →ₗ[R] (Fin 5 → R))
namespace ZeroFiveAlg
variable {R : Type*} [CommRing R]
/-- `ZeroFiveAlg R` is nearly associative over every commutative ring `R`. -/
instance instIsNearlyAssociative : IsNearlyAssociative (ZeroFiveAlg R) := ⟨fun _ _ _ ↦ rfl⟩
private def dualToFiveDimEquiv : Module.Dual R (ZeroFiveAlg R) ≃ₗ[R] FiveDimNonAssocAlg R where
  toFun φ := ⟨fun i ↦ φ ⟨Pi.single i 1⟩⟩
  invFun u :=
    { toFun := fun v ↦ ∑ i : Fin 5, u.coords i * v.val i
      map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [BilinAlg.smul_val, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  left_inv φ := by
    ext v; have hv : v = ∑ i : Fin 5, v.val i • (⟨Pi.single i (1 : R)⟩ : ZeroFiveAlg R) :=
      BilinAlg.ext (funext fun j ↦ by
        change v.val j = (∑ i : Fin 5, v.val i • (Pi.single i (1 : R) : Fin 5 → R)) j
        rw [Finset.sum_apply]; simp [Pi.single_apply])
    change (∑ i : Fin 5, φ ⟨Pi.single i (1 : R)⟩ * v.val i) = φ v
    exact (Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm, ← smul_eq_mul, ← map_smul]).trans
      ((map_sum φ _ _).symm.trans (congrArg φ hv.symm))
  right_inv u := by ext j; simp [Pi.single_apply]
  map_add' _ _ := rfl; map_smul' _ _ := rfl
end ZeroFiveAlg

/-- Over any field `K`, the `5`-dimensional nearly associative algebra `ZeroFiveAlg K` has commuting
`L` and `R` and admits a non-zero `Δ` whose dual multiplication is nearly associative (isomorphic to
`FiveDimNonAssocAlg K`) and satisfies `SatisfiesCoalgebraEq1 Δ` and `SatisfiesCoalgebraEq2 Δ`, yet
`(ZeroFiveAlg K, DualAlg (dualMulOfComul Δ))` is not a matched pair because
`(R_∘*, L_∘*, ZeroFiveAlg K)` is not a bimodule. -/
theorem exists_coalgebra_matchedPair_counterexample (K : Type*) [Field K] :
    Module.finrank K (ZeroFiveAlg K) = 5 ∧
      (∀ x y : ZeroFiveAlg K,
        (leftMulOp K (ZeroFiveAlg K) x).comp (rightMulOp K (ZeroFiveAlg K) y) =
          (rightMulOp K (ZeroFiveAlg K) y).comp (leftMulOp K (ZeroFiveAlg K) x)) ∧
      ∃ Δ : ZeroFiveAlg K →ₗ[K] TensorProduct K (ZeroFiveAlg K) (ZeroFiveAlg K),
        Δ ≠ 0 ∧ IsNearlyAssociative (DualAlg (dualMulOfComul Δ)) ∧
        SatisfiesCoalgebraEq1 Δ ∧ SatisfiesCoalgebraEq2 Δ ∧
        ¬ IsNearlyBimodule (DualAlg.rightOnPrimal (dualMulOfComul Δ))
            (DualAlg.leftOnPrimal (dualMulOfComul Δ)) ∧
        ¬ IsNearlyMatchedPair (DualAlg.coadjointLeft (dualMulOfComul Δ))
            (DualAlg.coadjointRight (dualMulOfComul Δ)) (DualAlg.rightOnPrimal (dualMulOfComul Δ))
            (DualAlg.leftOnPrimal (dualMulOfComul Δ)) := by
  have hfin : Module.finrank K (ZeroFiveAlg K) = 5 := by
    rw [LinearEquiv.finrank_eq (BilinAlg.toLinearEquiv 0), Module.finrank_pi, Fintype.card_fin]
  let f := ZeroFiveAlg.dualToFiveDimEquiv (R := K)
  let μ : Module.Dual K (ZeroFiveAlg K) →ₗ[K] Module.Dual K (ZeroFiveAlg K) →ₗ[K]
      Module.Dual K (ZeroFiveAlg K) :=
    LinearMap.mk₂ K (fun a b ↦ f.symm (f a * f b))
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [smul_mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_smul_comm])
  let Δ := comulOfDualMul μ; have hΔμ : dualMulOfComul Δ = μ := dualMulOfComul_comulOfDualMul μ
  let eAlg : DualAlg (dualMulOfComul Δ) ≃ₙₐ[K] FiveDimNonAssocAlg K :=
    { toFun := fun a ↦ f a.val, invFun := fun u ↦ ⟨f.symm u⟩
      left_inv := fun a ↦ BilinAlg.ext (f.symm_apply_apply a.val), right_inv := f.apply_symm_apply
      map_add' := fun a b ↦ f.map_add a.val b.val, map_smul' := fun c a ↦ f.map_smul c a.val
      map_mul' := fun a b ↦ by
        let a' : Module.Dual K (ZeroFiveAlg K) := a.val
        let b' : Module.Dual K (ZeroFiveAlg K) := b.val
        change f (dualMulOfComul Δ a' b') = f a' * f b'; rw [hΔμ]; exact f.apply_symm_apply _ }
  have hDualNA : IsNearlyAssociative (DualAlg (dualMulOfComul Δ)) :=
    (isNearlyAssociative_algEquiv_congr eAlg).mpr inferInstance
  have hLzero : leftMulOp K (ZeroFiveAlg K) = 0 := by ext _ _; rfl
  have hRzero : rightMulOp K (ZeroFiveAlg K) = 0 := by ext _ _; rfl
  let e₀ := FiveDimNonAssocAlg.basisVec (R := K) 0; let e₁ := FiveDimNonAssocAlg.basisVec (R := K) 1
  have hnotBimod : ¬ IsNearlyBimodule (DualAlg.rightOnPrimal (dualMulOfComul Δ))
      (DualAlg.leftOnPrimal (dualMulOfComul Δ)) := fun hb ↦ by
    have heq := congrArg f ((isNearlyBimodule_primal_iff (dualMulOfComul Δ)).mp hb
      (f.symm e₀) (f.symm e₁) (f.symm e₀))
    simp only [hΔμ, μ, LinearMap.mk₂_apply, f.apply_symm_apply] at heq
    have h3 := congrArg (fun u ↦ u.coords 3) heq; simp [e₀, e₁] at h3
  have hΔne : Δ ≠ 0 := fun h0 ↦ by
    have hμ0 : μ = 0 := by rw [← hΔμ, h0]; ext a b x; simp
    have heq : f (μ (f.symm e₀) (f.symm e₁)) = 0 := by rw [hμ0]; simp
    simp only [μ, LinearMap.mk₂_apply, f.apply_symm_apply] at heq
    have h2 := congrArg (fun u ↦ u.coords 2) heq; simp [e₀, e₁] at h2
  exact ⟨hfin, fun _ _ ↦ LinearMap.ext fun _ ↦ rfl, Δ, hΔne, hDualNA,
    fun _ _ ↦ by simp [hLzero, hRzero],
    fun x y ↦ by have hxy : x * y = 0 := rfl; simp [hLzero, hRzero, hxy],
    hnotBimod, fun hmp ↦ hnotBimod hmp.2.2.2.1⟩

/-! ### 3. Dual multiplication commutativity and dual coalgebra symmetry -/

section DualCoalgebraRemark
/-- If `leftMulOp R A x` commutes with `rightMulOp R A y` for all `x, y : A`, then
`dualAct (leftMulOp R A) x` commutes with `dualAct (rightMulOp R A) y` for all `x, y : A`. -/
theorem dualAct_leftMulOp_comm_rightMulOp {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (hcomm : ∀ x y : A,
      (leftMulOp R A x).comp (rightMulOp R A y) = (rightMulOp R A y).comp (leftMulOp R A x))
    (x y : A) :
    (dualAct (leftMulOp R A) x).comp (dualAct (rightMulOp R A) y) =
      (dualAct (rightMulOp R A) y).comp (dualAct (leftMulOp R A) x) := by
  rw [dualAct_comp_dualAct, dualAct_comp_dualAct, hcomm x y]

section FiniteProjectiveDualCoalgebra
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [Module.Finite R A] [Module.Projective R A]

private instance instFiniteDualAlg
    (μ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    Module.Finite R (DualAlg μ) := Module.Finite.equiv (DualAlg.toDualEquiv μ).symm
private instance instProjectiveDualAlg
    (μ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    Module.Projective R (DualAlg μ) := Module.Projective.of_equiv (DualAlg.toDualEquiv μ).symm

/-- Bilinear multiplication on `Module.Dual R (DualAlg μ)` transported from `A` along
`primalEvalDualEquiv μ`. -/
noncomputable def primalMulOnDualDual
    (μ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    Module.Dual R (DualAlg μ) →ₗ[R] Module.Dual R (DualAlg μ) →ₗ[R] Module.Dual R (DualAlg μ) :=
  LinearMap.mk₂ R
    (fun φ ψ ↦ primalEvalDualEquiv μ ((primalEvalDualEquiv μ).symm φ *
      (primalEvalDualEquiv μ).symm ψ))
    (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [smul_mul_assoc])
    (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_smul_comm])
/-- Dual coalgebra map `γ : DualAlg μ →ₗ[R] TensorProduct R (DualAlg μ) (DualAlg μ)` whose dual
multiplication on `Module.Dual R (DualAlg μ)` induces the multiplication of `A` under
`primalEvalDualEquiv μ`. -/
noncomputable def dualComulOfPrimalMul
    (μ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A) :
    DualAlg μ →ₗ[R] TensorProduct R (DualAlg μ) (DualAlg μ) :=
  have : Module.Finite R (DualAlg μ) := Module.Finite.equiv (DualAlg.toDualEquiv μ).symm
  have : Module.Projective R (DualAlg μ) := Module.Projective.of_equiv (DualAlg.toDualEquiv μ).symm
  comulOfDualMul (primalMulOnDualDual μ)

section DualComulHelpers
variable (μ : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A)

private theorem dualLeftOnPrimal_dualComul (x : A) (a : DualAlg μ) :
    dualLeftOnPrimal (dualMulOfComul (dualComulOfPrimalMul μ)) (primalEvalDualEquiv μ x) a =
      DualAlg.coadjointRight μ x a := by
  rw [← sub_eq_zero]; refine eq_zero_of_forall_dual_apply_eq_zero R fun ψ ↦ ?_
  obtain ⟨y, rfl⟩ := (primalEvalDualEquiv μ).surjective ψ
  have hinv : dualMulOfComul (dualComulOfPrimalMul μ) = primalMulOnDualDual μ :=
    dualMulOfComul_comulOfDualMul (primalMulOnDualDual μ)
  rw [map_sub, apply_dualLeftOnPrimal, hinv]; simp [primalMulOnDualDual]
private theorem dualRightOnPrimal_dualComul (x : A) (a : DualAlg μ) :
    dualRightOnPrimal (dualMulOfComul (dualComulOfPrimalMul μ)) (primalEvalDualEquiv μ x) a =
      DualAlg.coadjointLeft μ x a := by
  rw [← sub_eq_zero]; refine eq_zero_of_forall_dual_apply_eq_zero R fun ψ ↦ ?_
  obtain ⟨y, rfl⟩ := (primalEvalDualEquiv μ).surjective ψ
  have hinv : dualMulOfComul (dualComulOfPrimalMul μ) = primalMulOnDualDual μ :=
    dualMulOfComul_comulOfDualMul (primalMulOnDualDual μ)
  rw [map_sub, apply_dualRightOnPrimal, hinv]; simp [primalMulOnDualDual]
private theorem dual_mp4_pairing_local (x y : A) (a b : Module.Dual R A) :
    b (dualRightOnPrimal μ a x * y + dualRightOnPrimal μ (dualAct (leftMulOp R A) x a) y -
        dualRightOnPrimal μ a y * x - dualRightOnPrimal μ (dualAct (leftMulOp R A) y a) x) =
      (DualAlg.coadjointRight μ (DualAlg.rightOnPrimal μ ⟨a⟩ x) ⟨b⟩ +
        (⟨b⟩ : DualAlg μ) * DualAlg.coadjointRight μ x ⟨a⟩ -
        DualAlg.coadjointLeft μ x ⟨b⟩ * ⟨a⟩ -
        DualAlg.coadjointLeft μ (DualAlg.leftOnPrimal μ ⟨b⟩ x) ⟨a⟩).val y := by
  have t3 : b (dualRightOnPrimal μ a y * x) = μ (dualAct (rightMulOp R A) x b) a y :=
    apply_dualRightOnPrimal μ (dualAct (rightMulOp R A) x b) a y
  have t4 : b (dualRightOnPrimal μ (dualAct (leftMulOp R A) y a) x) =
      a (y * dualLeftOnPrimal μ b x) :=
    (apply_dualRightOnPrimal μ b (dualAct (leftMulOp R A) y a) x).trans
      (apply_dualLeftOnPrimal μ (dualAct (leftMulOp R A) y a) b x).symm
  simp only [map_sub, map_add, t3, t4, apply_dualRightOnPrimal, DualAlg.coadjointRight_val,
    DualAlg.coadjointLeft_val, DualAlg.rightOnPrimal_apply, DualAlg.leftOnPrimal_apply,
    BilinAlg.sub_val, BilinAlg.add_val, BilinAlg.mul_val, LinearMap.sub_apply, LinearMap.add_apply,
    dualAct_apply, leftMulOp_apply, rightMulOp_apply]
private theorem dual_mp5_pairing_local (x y : A) (a b : Module.Dual R A) :
    b (dualRightOnPrimal μ a (x * y) - dualLeftOnPrimal μ a y * x -
        dualRightOnPrimal μ (dualAct (rightMulOp R A) y a) x) =
      (DualAlg.coadjointRight μ x (⟨b⟩ * ⟨a⟩) - (⟨a⟩ : DualAlg μ) * DualAlg.coadjointLeft μ x ⟨b⟩ -
        DualAlg.coadjointRight μ (DualAlg.leftOnPrimal μ ⟨b⟩ x) ⟨a⟩).val y := by
  have t2 : b (dualLeftOnPrimal μ a y * x) = μ a (dualAct (rightMulOp R A) x b) y :=
    apply_dualLeftOnPrimal μ (dualAct (rightMulOp R A) x b) a y
  have t3 : b (dualRightOnPrimal μ (dualAct (rightMulOp R A) y a) x) =
      a (dualLeftOnPrimal μ b x * y) :=
    (apply_dualRightOnPrimal μ b (dualAct (rightMulOp R A) y a) x).trans
      (apply_dualLeftOnPrimal μ (dualAct (rightMulOp R A) y a) b x).symm
  simp only [map_sub, t2, t3, apply_dualRightOnPrimal, DualAlg.coadjointRight_val,
    DualAlg.coadjointLeft_val, DualAlg.leftOnPrimal_apply, BilinAlg.sub_val, BilinAlg.mul_val,
    LinearMap.sub_apply, dualAct_apply, leftMulOp_apply]
private theorem dual_mp6_pairing_local (x y : A) (a b : Module.Dual R A) :
    b (dualLeftOnPrimal μ a (x * y) - y * dualRightOnPrimal μ a x -
        dualLeftOnPrimal μ (dualAct (leftMulOp R A) x a) y) =
      (DualAlg.coadjointLeft μ y (⟨a⟩ * ⟨b⟩) - DualAlg.coadjointRight μ y ⟨b⟩ * ⟨a⟩ -
        DualAlg.coadjointLeft μ (DualAlg.rightOnPrimal μ ⟨b⟩ y) ⟨a⟩).val x := by
  have t2 : b (y * dualRightOnPrimal μ a x) = μ (dualAct (leftMulOp R A) y b) a x :=
    apply_dualRightOnPrimal μ (dualAct (leftMulOp R A) y b) a x
  have t3 : b (dualLeftOnPrimal μ (dualAct (leftMulOp R A) x a) y) =
      a (x * dualRightOnPrimal μ b y) :=
    (apply_dualLeftOnPrimal μ b (dualAct (leftMulOp R A) x a) y).trans
      (apply_dualRightOnPrimal μ (dualAct (leftMulOp R A) x a) b y).symm
  simp only [map_sub, t2, t3, apply_dualLeftOnPrimal, DualAlg.coadjointRight_val,
    DualAlg.coadjointLeft_val, DualAlg.rightOnPrimal_apply, BilinAlg.sub_val, BilinAlg.mul_val,
    LinearMap.sub_apply, dualAct_apply, rightMulOp_apply]

/-- `SatisfiesCoalgebraEq1 (dualComulOfPrimalMul μ)` on `DualAlg μ` is unconditionally equivalent
to the fourth primal matched-pair compatibility equation. -/
theorem satisfiesCoalgebraEq1_dualComul_iff :
    SatisfiesCoalgebraEq1 (dualComulOfPrimalMul μ) ↔
      ∀ (x y : A) (a : Module.Dual R A),
        dualRightOnPrimal μ a x * y + dualRightOnPrimal μ (dualAct (leftMulOp R A) x a) y -
          dualRightOnPrimal μ a y * x -
          dualRightOnPrimal μ (dualAct (leftMulOp R A) y a) x = 0 := by
  rw [satisfiesCoalgebraEq1_iff_primal]
  refine ⟨fun h x y a ↦ eq_zero_of_forall_dual_apply_eq_zero R fun b ↦ ?_, fun h a b φ ↦ ?_⟩
  · rw [dual_mp4_pairing_local]; have hab := h ⟨a⟩ ⟨b⟩ (primalEvalDualEquiv μ x)
    rw [← primalEvalDualEquiv_rightOnPrimal, ← primalEvalDualEquiv_leftOnPrimal,
      dualLeftOnPrimal_dualComul, dualLeftOnPrimal_dualComul,
      dualRightOnPrimal_dualComul, dualRightOnPrimal_dualComul] at hab; rw [hab]; rfl
  · obtain ⟨x, rfl⟩ := (primalEvalDualEquiv μ).surjective φ
    rw [← primalEvalDualEquiv_rightOnPrimal, ← primalEvalDualEquiv_leftOnPrimal,
      dualLeftOnPrimal_dualComul, dualLeftOnPrimal_dualComul,
      dualRightOnPrimal_dualComul, dualRightOnPrimal_dualComul]; apply BilinAlg.ext; ext y
    rw [← dual_mp4_pairing_local μ x y a.val b.val, h x y a.val, map_zero]; rfl
end DualComulHelpers

section DualComulOfDelta
variable (Δ : A →ₗ[R] TensorProduct R A A)

/-- `SatisfiesCoalgebraEq2 (dualComulOfPrimalMul (dualMulOfComul Δ))` on
`DualAlg (dualMulOfComul Δ)` is unconditionally equivalent to `SatisfiesCoalgebraEq2 Δ` on `A`. -/
theorem satisfiesCoalgebraEq2_dualComul_iff :
    SatisfiesCoalgebraEq2 (dualComulOfPrimalMul (dualMulOfComul Δ)) ↔ SatisfiesCoalgebraEq2 Δ := by
  let μ := dualMulOfComul Δ
  rw [satisfiesCoalgebraEq2_iff_primal, satisfiesCoalgebraEq2_iff_primal]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun x y a ↦ eq_zero_of_forall_dual_apply_eq_zero R fun b ↦ ?_,
      fun x y a ↦ eq_zero_of_forall_dual_apply_eq_zero R fun b ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun a b φ ↦ ?_, fun a b φ ↦ ?_⟩⟩
  · rw [dual_mp6_pairing_local]; have hab := h₂ ⟨a⟩ ⟨b⟩ (primalEvalDualEquiv μ y)
    rw [← primalEvalDualEquiv_rightOnPrimal, dualRightOnPrimal_dualComul,
      dualLeftOnPrimal_dualComul, dualRightOnPrimal_dualComul] at hab; rw [hab]; rfl
  · rw [dual_mp5_pairing_local]; have hab := h₁ ⟨b⟩ ⟨a⟩ (primalEvalDualEquiv μ x)
    rw [← primalEvalDualEquiv_leftOnPrimal, dualLeftOnPrimal_dualComul,
      dualRightOnPrimal_dualComul, dualLeftOnPrimal_dualComul] at hab; rw [hab]; rfl
  · obtain ⟨x, rfl⟩ := (primalEvalDualEquiv μ).surjective φ
    rw [← primalEvalDualEquiv_leftOnPrimal, dualLeftOnPrimal_dualComul,
      dualRightOnPrimal_dualComul, dualLeftOnPrimal_dualComul]; apply BilinAlg.ext; ext y
    rw [← dual_mp5_pairing_local μ x y b.val a.val, h₂ x y b.val, map_zero]; rfl
  · obtain ⟨y, rfl⟩ := (primalEvalDualEquiv μ).surjective φ
    rw [← primalEvalDualEquiv_rightOnPrimal, dualRightOnPrimal_dualComul,
      dualLeftOnPrimal_dualComul, dualRightOnPrimal_dualComul]; apply BilinAlg.ext; ext x
    rw [← dual_mp6_pairing_local μ x y a.val b.val, h₁ x y a.val, map_zero]; rfl

/-- `SatisfiesCoalgebraEq1 Δ`, `SatisfiesCoalgebraEq2 Δ`, and
`SatisfiesCoalgebraEq1 (dualComulOfPrimalMul (dualMulOfComul Δ))` hold jointly if and only if all
four primal matched-pair compatibility equations hold. -/
theorem satisfiesCoalgebraEqs_and_dualEq1_iff_primal :
    (SatisfiesCoalgebraEq1 Δ ∧ SatisfiesCoalgebraEq2 Δ ∧
        SatisfiesCoalgebraEq1 (dualComulOfPrimalMul (dualMulOfComul Δ))) ↔
      (∀ (x y : A) (a : Module.Dual R A),
        dualLeftOnPrimal (dualMulOfComul Δ) (dualAct (rightMulOp R A) x a) y +
          y * dualLeftOnPrimal (dualMulOfComul Δ) a x -
          dualRightOnPrimal (dualMulOfComul Δ) a y * x -
          dualRightOnPrimal (dualMulOfComul Δ) (dualAct (leftMulOp R A) y a) x = 0) ∧
      (∀ (x y : A) (a : Module.Dual R A),
        dualRightOnPrimal (dualMulOfComul Δ) a x * y +
          dualRightOnPrimal (dualMulOfComul Δ) (dualAct (leftMulOp R A) x a) y -
          dualRightOnPrimal (dualMulOfComul Δ) a y * x -
          dualRightOnPrimal (dualMulOfComul Δ) (dualAct (leftMulOp R A) y a) x = 0) ∧
      (∀ (x y : A) (a : Module.Dual R A),
        dualLeftOnPrimal (dualMulOfComul Δ) a (x * y) -
          y * dualRightOnPrimal (dualMulOfComul Δ) a x -
          dualLeftOnPrimal (dualMulOfComul Δ) (dualAct (leftMulOp R A) x a) y = 0) ∧
      (∀ (x y : A) (a : Module.Dual R A),
        dualRightOnPrimal (dualMulOfComul Δ) a (x * y) -
          dualLeftOnPrimal (dualMulOfComul Δ) a y * x -
          dualRightOnPrimal (dualMulOfComul Δ) (dualAct (rightMulOp R A) y a) x = 0) := by
  rw [satisfiesCoalgebraEq1_iff_primal, satisfiesCoalgebraEq2_iff_primal,
    satisfiesCoalgebraEq1_dualComul_iff]; tauto

/-- When `A` and `DualAlg (dualMulOfComul Δ)` are commutative, `Δ` satisfies the two coalgebra
identities if and only if `dualComulOfPrimalMul (dualMulOfComul Δ)` satisfies both identities. -/
theorem satisfiesCoalgebraEqs_iff_dualComul_of_comm (hcommA : ∀ x y : A, x * y = y * x)
    (hcommD : ∀ a b : Module.Dual R A, dualMulOfComul Δ a b = dualMulOfComul Δ b a) :
    (SatisfiesCoalgebraEq1 Δ ∧ SatisfiesCoalgebraEq2 Δ) ↔
      (SatisfiesCoalgebraEq1 (dualComulOfPrimalMul (dualMulOfComul Δ)) ∧
        SatisfiesCoalgebraEq2 (dualComulOfPrimalMul (dualMulOfComul Δ))) := by
  let μ := dualMulOfComul Δ
  have hLR : leftMulOp R A = rightMulOp R A := by ext x y; exact hcommA x y
  have hLROnP : dualRightOnPrimal μ = dualLeftOnPrimal μ := by
    ext a x; apply (Module.evalEquiv R A).injective; ext b
    simp only [Module.evalEquiv_apply, Module.Dual.eval_apply, apply_dualRightOnPrimal,
      apply_dualLeftOnPrimal]; exact DFunLike.congr_fun (hcommD b a) x
  have h1_iff : SatisfiesCoalgebraEq1 Δ ↔ SatisfiesCoalgebraEq1 (dualComulOfPrimalMul μ) := by
    rw [satisfiesCoalgebraEq1_iff_primal, satisfiesCoalgebraEq1_dualComul_iff]
    refine forall₃_congr fun x y a ↦ ?_
    change dualLeftOnPrimal μ (dualAct (rightMulOp R A) x a) y + y * dualLeftOnPrimal μ a x -
        dualRightOnPrimal μ a y * x - dualRightOnPrimal μ (dualAct (leftMulOp R A) y a) x = 0 ↔
      dualRightOnPrimal μ a x * y + dualRightOnPrimal μ (dualAct (leftMulOp R A) x a) y -
        dualRightOnPrimal μ a y * x - dualRightOnPrimal μ (dualAct (leftMulOp R A) y a) x = 0
    rw [← hLR, hLROnP, hcommA (dualLeftOnPrimal μ a x) y, add_comm (y * dualLeftOnPrimal μ a x)]
  rw [h1_iff, satisfiesCoalgebraEq2_dualComul_iff]
end DualComulOfDelta
end FiniteProjectiveDualCoalgebra
end DualCoalgebraRemark

/-! ### 4. Nearly associative bialgebras, three-way TFAE, 2D witness, and 4D counterexample -/

section NearlyAssocBialgebra
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] (Δ : A →ₗ[R] TensorProduct R A A)

/-- A linear map `Δ : A →ₗ[R] TensorProduct R A A` defines a nearly associative bialgebra structure
on `(A, *)` if `A` is nearly associative, `leftMulOp R A` and `rightMulOp R A` commute,
`DualAlg (dualMulOfComul Δ)` is nearly associative, and `Δ` satisfies `SatisfiesCoalgebraEq1 Δ` and
`SatisfiesCoalgebraEq2 Δ`. -/
def IsNearlyAssocBialgebra : Prop :=
  IsNearlyAssociative A ∧
    (∀ x y : A,
      (leftMulOp R A x).comp (rightMulOp R A y) = (rightMulOp R A y).comp (leftMulOp R A x)) ∧
    IsNearlyAssociative (DualAlg (dualMulOfComul Δ)) ∧
    SatisfiesCoalgebraEq1 Δ ∧ SatisfiesCoalgebraEq2 Δ
/-- Definitional unfolding of `IsNearlyAssocBialgebra`. -/
theorem isNearlyAssocBialgebra_def :
    IsNearlyAssocBialgebra Δ =
      (IsNearlyAssociative A ∧
        (∀ x y : A,
          (leftMulOp R A x).comp (rightMulOp R A y) = (rightMulOp R A y).comp (leftMulOp R A x)) ∧
        IsNearlyAssociative (DualAlg (dualMulOfComul Δ)) ∧
        SatisfiesCoalgebraEq1 Δ ∧ SatisfiesCoalgebraEq2 Δ) := rfl
@[simp, grind =] theorem isNearlyAssocBialgebra_iff :
    IsNearlyAssocBialgebra Δ ↔
      IsNearlyAssociative A ∧
        (∀ x y : A,
          (leftMulOp R A x).comp (rightMulOp R A y) = (rightMulOp R A y).comp (leftMulOp R A x)) ∧
        IsNearlyAssociative (DualAlg (dualMulOfComul Δ)) ∧
        SatisfiesCoalgebraEq1 Δ ∧ SatisfiesCoalgebraEq2 Δ := Iff.rfl

section BialgebraTFAE
variable [Module.Finite R A] [Module.Projective R A] [IsNearlyAssociative A]
  [IsNearlyAssociative (DualAlg (dualMulOfComul Δ))]

omit [IsNearlyAssociative A] [IsNearlyAssociative (DualAlg (dualMulOfComul Δ))] in
private theorem tfae_of_matchedPair_iff_bialgebra
    (h₂₃ : IsNearlyMatchedPair (DualAlg.coadjointLeft (dualMulOfComul Δ))
        (DualAlg.coadjointRight (dualMulOfComul Δ)) (DualAlg.rightOnPrimal (dualMulOfComul Δ))
        (DualAlg.leftOnPrimal (dualMulOfComul Δ)) ↔ IsNearlyAssocBialgebra Δ) :
    [(∃ starMul, IsStandardManinTriple (dualMulOfComul Δ) starMul),
      IsNearlyMatchedPair (DualAlg.coadjointLeft (dualMulOfComul Δ))
        (DualAlg.coadjointRight (dualMulOfComul Δ)) (DualAlg.rightOnPrimal (dualMulOfComul Δ))
        (DualAlg.leftOnPrimal (dualMulOfComul Δ)),
      IsNearlyAssocBialgebra Δ].TFAE := by
  refine List.tfae_of_forall (b := IsNearlyMatchedPair (DualAlg.coadjointLeft (dualMulOfComul Δ))
      (DualAlg.coadjointRight (dualMulOfComul Δ)) (DualAlg.rightOnPrimal (dualMulOfComul Δ))
      (DualAlg.leftOnPrimal (dualMulOfComul Δ))) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  exacts [exists_isStandardManinTriple_iff_isNearlyMatchedPair (dualMulOfComul Δ), Iff.rfl,
    h₂₃.symm]

/-- Three-way equivalence on a finite projective nearly associative `R`-algebra `A` with commuting
`L` and `R` and nearly associative `DualAlg (dualMulOfComul Δ)`: under the coadjoint bimodule and
dual coalgebra compatibility conditions, `(i)` existence of a standard Manin triple, `(ii)` the
matched-pair property, and `(iii)` `IsNearlyAssocBialgebra Δ` are equivalent. -/
theorem standardManinTriple_tfae
    (hLR : ∀ x y : A,
      (leftMulOp R A x).comp (rightMulOp R A y) = (rightMulOp R A y).comp (leftMulOp R A x))
    (hcoadjA : IsNearlyBimodule (dualAct (rightMulOp R A)) (dualAct (leftMulOp R A)))
    (hcoadjD : IsNearlyBimodule (DualAlg.rightOnPrimal (dualMulOfComul Δ))
      (DualAlg.leftOnPrimal (dualMulOfComul Δ)))
    (hdual1 : SatisfiesCoalgebraEq1 (dualComulOfPrimalMul (dualMulOfComul Δ))) :
    [(∃ starMul, IsStandardManinTriple (dualMulOfComul Δ) starMul),
      IsNearlyMatchedPair (DualAlg.coadjointLeft (dualMulOfComul Δ))
        (DualAlg.coadjointRight (dualMulOfComul Δ)) (DualAlg.rightOnPrimal (dualMulOfComul Δ))
        (DualAlg.leftOnPrimal (dualMulOfComul Δ)),
      IsNearlyAssocBialgebra Δ].TFAE := by
  have hd4 := (satisfiesCoalgebraEq1_dualComul_iff (dualMulOfComul Δ)).mp hdual1
  refine tfae_of_matchedPair_iff_bialgebra Δ ?_
  rw [isNearlyMatchedPair_of_comul_iff, isNearlyAssocBialgebra_iff]
  exact ⟨fun ⟨_, _, h1, h2, _⟩ ↦ ⟨‹_›, hLR, ‹_›, h1, h2⟩,
    fun ⟨_, _, _, h1, h2⟩ ↦ ⟨hcoadjA, hcoadjD, h1, h2, hd4⟩⟩

/-- Unconditional three-way equivalence when `A` and `DualAlg (dualMulOfComul Δ)` are commutative
nearly associative algebras on a finite projective `R`-module `A`: `(i)` existence of a standard
Manin triple, `(ii)` the matched-pair property, and `(iii)` `IsNearlyAssocBialgebra Δ` are
equivalent. -/
theorem standardManinTriple_tfae_of_comm (hcommA : ∀ x y : A, x * y = y * x)
    (hcommD : ∀ a b : Module.Dual R A, dualMulOfComul Δ a b = dualMulOfComul Δ b a) :
    [(∃ starMul, IsStandardManinTriple (dualMulOfComul Δ) starMul),
      IsNearlyMatchedPair (DualAlg.coadjointLeft (dualMulOfComul Δ))
        (DualAlg.coadjointRight (dualMulOfComul Δ)) (DualAlg.rightOnPrimal (dualMulOfComul Δ))
        (DualAlg.leftOnPrimal (dualMulOfComul Δ)),
      IsNearlyAssocBialgebra Δ].TFAE := by
  have hLR : ∀ x y : A,
      (leftMulOp R A x).comp (rightMulOp R A y) = (rightMulOp R A y).comp (leftMulOp R A x) :=
    fun x y ↦ LinearMap.ext fun z ↦ (IsNearlyAssociative.mul_assoc_of_mul_comm hcommA x z y).symm
  refine tfae_of_matchedPair_iff_bialgebra Δ ?_
  rw [isNearlyMatchedPair_of_comul_comm_iff Δ hcommA hcommD, isNearlyAssocBialgebra_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨‹_›, hLR, ‹_›, h1, h2⟩, fun ⟨_, _, _, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
end BialgebraTFAE
end NearlyAssocBialgebra

section TwoDimWitness
/-- Dual-numbers bilinear multiplication on `Module.Dual R (DualSignTwoAlg R)` given in coordinates
by `(a e₀ * b e₀) * u₀ + (a e₀ * b e₁ + a e₁ * b e₀) * u₁`. -/
def dualSignDualMul (R : Type*) [CommRing R] :
    Module.Dual R (DualSignTwoAlg R) →ₗ[R]
      Module.Dual R (DualSignTwoAlg R) →ₗ[R] Module.Dual R (DualSignTwoAlg R) :=
  let e₀ := DualSignTwoAlg.e₀ R; let e₁ := DualSignTwoAlg.e₁ R
  LinearMap.mk₂ R
    (fun a b ↦
      { toFun := fun u ↦ (a e₀ * b e₀) * u.val 0 + (a e₀ * b e₁ + a e₁ * b e₀) * u.val 1
        map_add' := fun _ _ ↦ by simp; ring, map_smul' := fun _ _ ↦ by simp; ring })
    (fun _ _ _ ↦ by ext u; simp; ring) (fun _ _ _ ↦ by ext u; simp; ring)
    (fun _ _ _ ↦ by ext u; simp; ring) (fun _ _ _ ↦ by ext u; simp; ring)

section DualSignHelpers
variable {R : Type*} [CommRing R]
private theorem dualSignBilin_eq (u v : Fin 2 → R) : dualSignBilin R u v = ![0, u 1 * v 1] := rfl
private theorem dualSign_e₀_val : (DualSignTwoAlg.e₀ R).val = ![1, 0] := rfl
private theorem dualSign_e₁_val : (DualSignTwoAlg.e₁ R).val = ![0, 1] := rfl
private theorem dualSignTwoAlg_mul_comm (x y : DualSignTwoAlg R) : x * y = y * x := by
  apply BilinAlg.ext; ext i; (fin_cases i <;> simp [dualSignBilin_eq]); ring
private theorem dualSignTwoAlg_decomp (x : DualSignTwoAlg R) :
    x = x.val 0 • DualSignTwoAlg.e₀ R + x.val 1 • DualSignTwoAlg.e₁ R := by
  apply BilinAlg.ext; rw [BilinAlg.add_val, BilinAlg.smul_val, BilinAlg.smul_val]; ext i
  fin_cases i <;> simp [dualSign_e₀_val, dualSign_e₁_val]
end DualSignHelpers

/-- Over every field `K`, `DualSignTwoAlg K` (`finrank = 2`, non-zero multiplication) equipped with
`Δ := comulOfDualMul (dualSignDualMul K)` is a non-degenerate nearly associative bialgebra whose
dual algebra also has non-zero multiplication, forming a matched pair and a `4`-dimensional standard
Manin triple with non-zero multiplication on both isotropic subalgebras. -/
theorem exists_nontrivial_twoDim_nearlyAssocBialgebra (K : Type*) [Field K] :
    Module.finrank K (DualSignTwoAlg K) = 2 ∧
      NonAssocAlgebra.IsNonZeroMul (DualSignTwoAlg K) ∧
      ∃ Δ : DualSignTwoAlg K →ₗ[K] TensorProduct K (DualSignTwoAlg K) (DualSignTwoAlg K),
        Δ ≠ 0 ∧ NonAssocAlgebra.IsNonZeroMul (DualAlg (dualMulOfComul Δ)) ∧
        IsNearlyAssocBialgebra Δ ∧
        IsNearlyMatchedPair (DualAlg.coadjointLeft (dualMulOfComul Δ))
          (DualAlg.coadjointRight (dualMulOfComul Δ)) (DualAlg.rightOnPrimal (dualMulOfComul Δ))
          (DualAlg.leftOnPrimal (dualMulOfComul Δ)) ∧
        ∃ (starMul : (DualSignTwoAlg K × Module.Dual K (DualSignTwoAlg K)) →ₗ[K]
            (DualSignTwoAlg K × Module.Dual K (DualSignTwoAlg K)) →ₗ[K]
            (DualSignTwoAlg K × Module.Dual K (DualSignTwoAlg K)))
          (hstd : IsStandardManinTriple (dualMulOfComul Δ) starMul),
          Module.finrank K (BilinAlg starMul) = 4 ∧
          NonAssocAlgebra.IsNonZeroMul hstd.toManinTriple.A₁ ∧
          NonAssocAlgebra.IsNonZeroMul hstd.toManinTriple.A₂ := by
  have hfin : Module.finrank K (DualSignTwoAlg K) = 2 := by
    rw [LinearEquiv.finrank_eq (BilinAlg.toLinearEquiv (dualSignBilin K)),
      Module.finrank_pi, Fintype.card_fin]
  let e₀ := DualSignTwoAlg.e₀ K; let e₁ := DualSignTwoAlg.e₁ K
  have he₁_sq : (e₁ * e₁).val 1 = 1 := by simp [e₁, dualSignBilin_eq, dualSign_e₁_val]
  have hnzA : NonAssocAlgebra.IsNonZeroMul (DualSignTwoAlg K) :=
    ⟨e₁, e₁, fun h ↦ one_ne_zero (he₁_sq.symm.trans (by rw [h]; rfl))⟩
  let μ := dualSignDualMul K; let Δ := comulOfDualMul μ
  have hΔμ : dualMulOfComul Δ = μ := dualMulOfComul_comulOfDualMul μ
  have hDualNA : IsNearlyAssociative (DualAlg (dualMulOfComul Δ)) := by
    rw [hΔμ]; exact BilinAlg.isNearlyAssociative_iff_bilin.mpr fun a b c ↦ by
      ext u; simp [μ, dualSignDualMul, dualSign_e₀_val, dualSign_e₁_val]; ring
  have hcommD : ∀ a b : Module.Dual K (DualSignTwoAlg K),
      dualMulOfComul Δ a b = dualMulOfComul Δ b a := fun a b ↦ by
    rw [hΔμ]; ext u; simp [μ, dualSignDualMul]; ring
  let a₀ : Module.Dual K (DualSignTwoAlg K) :=
    (LinearMap.proj 0).comp (BilinAlg.toLinearEquiv (dualSignBilin K)).toLinearMap
  have ha₀_mul_e₀ : (⟨a₀⟩ * ⟨a₀⟩ : DualAlg (dualMulOfComul Δ)).val e₀ = 1 := by
    change dualMulOfComul Δ a₀ a₀ e₀ = 1; rw [hΔμ]
    simp [μ, dualSignDualMul, a₀, e₀, dualSign_e₀_val, dualSign_e₁_val]
  have hnzD : NonAssocAlgebra.IsNonZeroMul (DualAlg (dualMulOfComul Δ)) :=
    ⟨⟨a₀⟩, ⟨a₀⟩, fun h ↦ one_ne_zero (ha₀_mul_e₀.symm.trans (by rw [h]; rfl))⟩
  have hΔne : Δ ≠ 0 := fun h0 ↦ by
    rcases hnzD with ⟨a, b, hab⟩
    apply hab; apply BilinAlg.ext; ext u; change dualMulOfComul Δ a.val b.val u = 0; simp [h0]
  let act (b : Module.Dual K (DualSignTwoAlg K)) (z : DualSignTwoAlg K) : DualSignTwoAlg K :=
    ⟨(![b e₀ * z.val 0 + b e₁ * z.val 1, b e₀ * z.val 1] : Fin 2 → K)⟩
  have hLval (a : Module.Dual K (DualSignTwoAlg K)) (x : DualSignTwoAlg K) :
      dualLeftOnPrimal (dualMulOfComul Δ) a x = act a x := by
    rw [← sub_eq_zero]; refine eq_zero_of_forall_dual_apply_eq_zero K fun b ↦ ?_
    rw [map_sub, apply_dualLeftOnPrimal, hΔμ, dualSignTwoAlg_decomp (act a x),
      map_add, map_smul, map_smul]; simp [act, μ, dualSignDualMul, e₀, e₁]; ring
  have hRval (a : Module.Dual K (DualSignTwoAlg K)) (x : DualSignTwoAlg K) :
      dualRightOnPrimal (dualMulOfComul Δ) a x = act a x := by
    rw [← hLval, ← sub_eq_zero]; refine eq_zero_of_forall_dual_apply_eq_zero K fun b ↦ ?_
    rw [map_sub, apply_dualRightOnPrimal, apply_dualLeftOnPrimal, hcommD b a, sub_self]
  have he₀_mul (z : DualSignTwoAlg K) : e₀ * z = 0 := by
    apply BilinAlg.ext; ext i; fin_cases i <;> simp [e₀, dualSignBilin_eq, dualSign_e₀_val]
  have hmul_e₀ (z : DualSignTwoAlg K) : z * e₀ = 0 :=
    (dualSignTwoAlg_mul_comm z e₀).trans (he₀_mul z)
  have he₁_mul (z : DualSignTwoAlg K) : e₁ * z = z.val 1 • e₁ := by
    apply BilinAlg.ext; rw [BilinAlg.mul_val, BilinAlg.smul_val]; ext i
    fin_cases i <;> simp [e₁, dualSignBilin_eq, dualSign_e₁_val]
  have hmul_e₁ (z : DualSignTwoAlg K) : z * e₁ = z.val 1 • e₁ :=
    (dualSignTwoAlg_mul_comm z e₁).trans (he₁_mul z)
  have hMP : IsNearlyMatchedPair (DualAlg.coadjointLeft (dualMulOfComul Δ))
      (DualAlg.coadjointRight (dualMulOfComul Δ)) (DualAlg.rightOnPrimal (dualMulOfComul Δ))
      (DualAlg.leftOnPrimal (dualMulOfComul Δ)) := by
    have : IsNearlyAssociative (DualAlg (dualMulOfComul Δ)) := hDualNA
    refine (isNearlyMatchedPair_dual_comm_iff (dualMulOfComul Δ)
      dualSignTwoAlg_mul_comm hcommD).mpr ⟨fun x y a ↦ ?_, fun x y a ↦ ?_, fun x y a ↦ ?_⟩
    all_goals
      simp only [hLval, hRval, act, dualAct_apply, leftMulOp_apply, rightMulOp_apply,
        he₀_mul, hmul_e₀, he₁_mul, hmul_e₁, map_zero, map_smul, smul_eq_mul]
      apply BilinAlg.ext; ext i; (fin_cases i <;> simp [dualSignBilin_eq]); all_goals ring
  have htfae : [(∃ starMul, IsStandardManinTriple (dualMulOfComul Δ) starMul),
      IsNearlyMatchedPair (DualAlg.coadjointLeft (dualMulOfComul Δ))
        (DualAlg.coadjointRight (dualMulOfComul Δ)) (DualAlg.rightOnPrimal (dualMulOfComul Δ))
        (DualAlg.leftOnPrimal (dualMulOfComul Δ)), IsNearlyAssocBialgebra Δ].TFAE := by
    have : IsNearlyAssociative (DualAlg (dualMulOfComul Δ)) := hDualNA
    exact standardManinTriple_tfae_of_comm Δ dualSignTwoAlg_mul_comm hcommD
  have hBialg : IsNearlyAssocBialgebra Δ := (htfae.out 2 3).mp hMP
  obtain ⟨starMul, hstd⟩ := (htfae.out 2 1).mp hMP
  have hfin4 : Module.finrank K (BilinAlg starMul) = 4 := by
    rw [LinearEquiv.finrank_eq (BilinAlg.toLinearEquiv starMul),
      Module.finrank_prod, Subspace.dual_finrank_eq, hfin]
  have hnzA₁ : NonAssocAlgebra.IsNonZeroMul hstd.toManinTriple.A₁ := by
    let u₁ : hstd.toManinTriple.A₁ := ⟨⟨(e₁, 0)⟩, rfl⟩
    refine ⟨u₁, u₁, fun h ↦ ?_⟩
    have hval : starMul (e₁, 0) (e₁, 0) = 0 := congrArg (fun w ↦ w.1.val) h
    rw [hstd.2.2.2.1] at hval
    exact one_ne_zero (he₁_sq.symm.trans (congrArg (fun w ↦ w.1.val 1) hval))
  have hnzA₂ : NonAssocAlgebra.IsNonZeroMul hstd.toManinTriple.A₂ := by
    let u₂ : hstd.toManinTriple.A₂ := ⟨⟨(0, a₀)⟩, rfl⟩
    refine ⟨u₂, u₂, fun h ↦ ?_⟩
    have hval : starMul (0, a₀) (0, a₀) = 0 := congrArg (fun w ↦ w.1.val) h
    rw [hstd.2.2.2.2.1] at hval
    exact one_ne_zero (ha₀_mul_e₀.symm.trans (DFunLike.congr_fun (congrArg Prod.snd hval) e₀))
  exact ⟨hfin, hnzA, Δ, hΔne, hnzD, hBialg, hMP, starMul, hstd, hfin4, hnzA₁, hnzA₂⟩
end TwoDimWitness

section FourDimDualCoalgCounterexample

/-- Bilinear multiplication `u * v = ![u 2 * v 1, 0, 0, 0]` (`e₂ * e₁ = e₀`) on `Fin 4 → R`. -/
def fourDimPrimalBilin (R : Type*) [CommRing R] :
    (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R) :=
  LinearMap.mk₂ R (fun u v ↦ ![u 2 * v 1, 0, 0, 0])
    (fun _ _ _ ↦ by ext i; (fin_cases i <;> simp); ring)
    (fun _ _ _ ↦ by ext i; (fin_cases i <;> simp); ring)
    (fun _ _ _ ↦ by ext i; (fin_cases i <;> simp); ring)
    (fun _ _ _ ↦ by ext i; (fin_cases i <;> simp); ring)

/-- Four-dimensional 2-step nilpotent non-commutative associative algebra on `Fin 4 → R` with sole
non-zero basis product `e₂ * e₁ = e₀`. -/
abbrev FourDimDualCoalgAlg (R : Type*) [CommRing R] := BilinAlg (fourDimPrimalBilin R)

namespace FourDimDualCoalgAlg
/-- First standard basis vector `e₀ = ![1, 0, 0, 0]` of `FourDimDualCoalgAlg R`. -/
def e₀ (R : Type*) [CommRing R] : FourDimDualCoalgAlg R := ⟨(![1, 0, 0, 0] : Fin 4 → R)⟩
/-- Second standard basis vector `e₁ = ![0, 1, 0, 0]` of `FourDimDualCoalgAlg R`. -/
def e₁ (R : Type*) [CommRing R] : FourDimDualCoalgAlg R := ⟨(![0, 1, 0, 0] : Fin 4 → R)⟩
/-- Third standard basis vector `e₂ = ![0, 0, 1, 0]` of `FourDimDualCoalgAlg R`. -/
def e₂ (R : Type*) [CommRing R] : FourDimDualCoalgAlg R := ⟨(![0, 0, 1, 0] : Fin 4 → R)⟩
/-- Fourth standard basis vector `e₃ = ![0, 0, 0, 1]` of `FourDimDualCoalgAlg R`. -/
def e₃ (R : Type*) [CommRing R] : FourDimDualCoalgAlg R := ⟨(![0, 0, 0, 1] : Fin 4 → R)⟩

section Helpers
variable {R : Type*} [CommRing R]

private theorem primalBilin_eq (u v : Fin 4 → R) :
    fourDimPrimalBilin R u v = ![u 2 * v 1, 0, 0, 0] := rfl
private theorem e₀_val : (e₀ R).val = ![1, 0, 0, 0] := rfl
private theorem e₁_val : (e₁ R).val = ![0, 1, 0, 0] := rfl
private theorem e₂_val : (e₂ R).val = ![0, 0, 1, 0] := rfl
private theorem e₃_val : (e₃ R).val = ![0, 0, 0, 1] := rfl

private theorem mul_mul_eq_zero (x y z : FourDimDualCoalgAlg R) : (x * y) * z = 0 := by
  apply BilinAlg.ext; ext i; fin_cases i <;> simp [primalBilin_eq]
private theorem mul_mul_right_eq_zero (x y z : FourDimDualCoalgAlg R) : x * (y * z) = 0 := by
  apply BilinAlg.ext; ext i; fin_cases i <;> simp [primalBilin_eq]

/-- `FourDimDualCoalgAlg R` is nearly associative over every commutative ring `R`. -/
instance instIsNearlyAssociative : IsNearlyAssociative (FourDimDualCoalgAlg R) where
  nearly_assoc x y z := (mul_mul_right_eq_zero x y z).trans (mul_mul_eq_zero z x y).symm

private theorem leftMulOp_comm_rightMulOp (x y : FourDimDualCoalgAlg R) :
    (leftMulOp R (FourDimDualCoalgAlg R) x).comp (rightMulOp R (FourDimDualCoalgAlg R) y) =
      (rightMulOp R (FourDimDualCoalgAlg R) y).comp (leftMulOp R (FourDimDualCoalgAlg R) x) :=
  LinearMap.ext fun z ↦ (mul_mul_right_eq_zero x z y).trans (mul_mul_eq_zero x z y).symm

private theorem isNearlyBimodule_coadjoint :
    IsNearlyBimodule (dualAct (rightMulOp R (FourDimDualCoalgAlg R)))
      (dualAct (leftMulOp R (FourDimDualCoalgAlg R))) :=
  isNearlyBimodule_coadjoint_of_right_comm fun x y z ↦
    (mul_mul_eq_zero x y z).trans (mul_mul_eq_zero x z y).symm

private theorem decomp (x : FourDimDualCoalgAlg R) :
    x = x.val 0 • e₀ R + x.val 1 • e₁ R + x.val 2 • e₂ R + x.val 3 • e₃ R := by
  apply BilinAlg.ext; simp only [BilinAlg.add_val, BilinAlg.smul_val]
  ext i; fin_cases i <;> simp [e₀_val, e₁_val, e₂_val, e₃_val]

private theorem mul_e₀ (x : FourDimDualCoalgAlg R) : x * e₀ R = 0 := by
  apply BilinAlg.ext; ext i; fin_cases i <;> simp [primalBilin_eq, e₀_val]
private theorem mul_e₁ (x : FourDimDualCoalgAlg R) : x * e₁ R = x.val 2 • e₀ R := by
  apply BilinAlg.ext; rw [BilinAlg.mul_val, BilinAlg.smul_val]; ext i
  fin_cases i <;> simp [primalBilin_eq, e₀_val, e₁_val]
private theorem e₀_mul (x : FourDimDualCoalgAlg R) : e₀ R * x = 0 := by
  apply BilinAlg.ext; ext i; fin_cases i <;> simp [primalBilin_eq, e₀_val]
private theorem e₁_mul (x : FourDimDualCoalgAlg R) : e₁ R * x = 0 := by
  apply BilinAlg.ext; ext i; fin_cases i <;> simp [primalBilin_eq, e₁_val]
end Helpers
end FourDimDualCoalgAlg

/-- Bilinear multiplication on `Module.Dual R (FourDimDualCoalgAlg R)` given in coordinates by
`(fourDimDualMul R a b) u = (a e₀ * b e₀) * u.val 2 + (a e₀ * b e₁) * u.val 3`
(`a₀ * a₀ = a₂`, `a₀ * a₁ = a₃`). -/
def fourDimDualMul (R : Type*) [CommRing R] :
    Module.Dual R (FourDimDualCoalgAlg R) →ₗ[R]
      Module.Dual R (FourDimDualCoalgAlg R) →ₗ[R] Module.Dual R (FourDimDualCoalgAlg R) :=
  let e₀ := FourDimDualCoalgAlg.e₀ R; let e₁ := FourDimDualCoalgAlg.e₁ R
  LinearMap.mk₂ R
    (fun a b ↦
      { toFun := fun u ↦ (a e₀ * b e₀) * u.val 2 + (a e₀ * b e₁) * u.val 3
        map_add' := fun _ _ ↦ by simp; ring, map_smul' := fun _ _ ↦ by simp; ring })
    (fun _ _ _ ↦ by ext u; simp; ring) (fun _ _ _ ↦ by ext u; simp; ring)
    (fun _ _ _ ↦ by ext u; simp; ring) (fun _ _ _ ↦ by ext u; simp; ring)

/-- Over any field `K`, the `4`-dimensional non-commutative associative algebra
`FourDimDualCoalgAlg K` has commuting `L` and `R` and admits a coalgebra map `Δ` whose dual
algebra is nearly associative, satisfies both coadjoint bimodule conditions, and forms a nearly
associative bialgebra (`SatisfiesCoalgebraEq1 Δ` and `SatisfiesCoalgebraEq2 Δ`), yet the dual
coalgebra map `dualComulOfPrimalMul (dualMulOfComul Δ)` fails `SatisfiesCoalgebraEq1`, so
`(FourDimDualCoalgAlg K, DualAlg (dualMulOfComul Δ))` is neither a matched pair nor part of a
standard Manin triple. -/
theorem exists_dualComul_bialgebra_counterexample (K : Type*) [Field K] :
    Module.finrank K (FourDimDualCoalgAlg K) = 4 ∧
      IsNearlyAssociative (FourDimDualCoalgAlg K) ∧
      (∀ x y : FourDimDualCoalgAlg K,
        (leftMulOp K (FourDimDualCoalgAlg K) x).comp
            (rightMulOp K (FourDimDualCoalgAlg K) y) =
          (rightMulOp K (FourDimDualCoalgAlg K) y).comp
            (leftMulOp K (FourDimDualCoalgAlg K) x)) ∧
      ∃ Δ : FourDimDualCoalgAlg K →ₗ[K]
          TensorProduct K (FourDimDualCoalgAlg K) (FourDimDualCoalgAlg K),
        IsNearlyAssociative (DualAlg (dualMulOfComul Δ)) ∧
        IsNearlyBimodule (dualAct (rightMulOp K (FourDimDualCoalgAlg K)))
          (dualAct (leftMulOp K (FourDimDualCoalgAlg K))) ∧
        IsNearlyBimodule (DualAlg.rightOnPrimal (dualMulOfComul Δ))
          (DualAlg.leftOnPrimal (dualMulOfComul Δ)) ∧
        SatisfiesCoalgebraEq1 Δ ∧ SatisfiesCoalgebraEq2 Δ ∧
        IsNearlyAssocBialgebra Δ ∧
        ¬ SatisfiesCoalgebraEq1 (dualComulOfPrimalMul (dualMulOfComul Δ)) ∧
        ¬ IsNearlyMatchedPair (DualAlg.coadjointLeft (dualMulOfComul Δ))
            (DualAlg.coadjointRight (dualMulOfComul Δ))
            (DualAlg.rightOnPrimal (dualMulOfComul Δ))
            (DualAlg.leftOnPrimal (dualMulOfComul Δ)) ∧
        ¬ ∃ starMul, IsStandardManinTriple (dualMulOfComul Δ) starMul := by
  have hfin : Module.finrank K (FourDimDualCoalgAlg K) = 4 := by
    rw [LinearEquiv.finrank_eq (BilinAlg.toLinearEquiv (fourDimPrimalBilin K)),
      Module.finrank_pi, Fintype.card_fin]
  let e₀ := FourDimDualCoalgAlg.e₀ K; let e₁ := FourDimDualCoalgAlg.e₁ K
  let e₂ := FourDimDualCoalgAlg.e₂ K; let e₃ := FourDimDualCoalgAlg.e₃ K
  let μ := fourDimDualMul K; let Δ := comulOfDualMul μ
  have hΔμ : dualMulOfComul Δ = μ := dualMulOfComul_comulOfDualMul μ
  have hμ_triple_l (a b c : Module.Dual K (FourDimDualCoalgAlg K)) : μ (μ a b) c = 0 := by
    ext u; simp [μ, fourDimDualMul, FourDimDualCoalgAlg.e₀_val]
  have hμ_triple_r (a b c : Module.Dual K (FourDimDualCoalgAlg K)) : μ a (μ b c) = 0 := by
    ext u; simp [μ, fourDimDualMul, FourDimDualCoalgAlg.e₀_val, FourDimDualCoalgAlg.e₁_val]
  have hDualNA : IsNearlyAssociative (DualAlg (dualMulOfComul Δ)) := by
    rw [hΔμ]; exact BilinAlg.isNearlyAssociative_iff_bilin.mpr fun a b c ↦ by
      rw [hμ_triple_r, hμ_triple_l]
  have hcoadjD : IsNearlyBimodule (DualAlg.rightOnPrimal (dualMulOfComul Δ))
      (DualAlg.leftOnPrimal (dualMulOfComul Δ)) := by
    have : IsNearlyAssociative (DualAlg (dualMulOfComul Δ)) := hDualNA
    refine (isNearlyBimodule_primal_iff (dualMulOfComul Δ)).mpr fun a b c ↦ ?_
    rw [hΔμ, hμ_triple_l, hμ_triple_l]
  let actL (a : Module.Dual K (FourDimDualCoalgAlg K)) (z : FourDimDualCoalgAlg K) :
      FourDimDualCoalgAlg K := ⟨(![a e₀ * z.val 2, a e₀ * z.val 3, 0, 0] : Fin 4 → K)⟩
  let actR (a : Module.Dual K (FourDimDualCoalgAlg K)) (z : FourDimDualCoalgAlg K) :
      FourDimDualCoalgAlg K := ⟨(![a e₀ * z.val 2 + a e₁ * z.val 3, 0, 0, 0] : Fin 4 → K)⟩
  have hLval (a : Module.Dual K (FourDimDualCoalgAlg K)) (z : FourDimDualCoalgAlg K) :
      dualLeftOnPrimal (dualMulOfComul Δ) a z = actL a z := by
    rw [← sub_eq_zero]; refine eq_zero_of_forall_dual_apply_eq_zero K fun b ↦ ?_
    rw [map_sub, apply_dualLeftOnPrimal, hΔμ, FourDimDualCoalgAlg.decomp (actL a z)]
    simp [actL, μ, fourDimDualMul, e₀]; ring
  have hRval (a : Module.Dual K (FourDimDualCoalgAlg K)) (z : FourDimDualCoalgAlg K) :
      dualRightOnPrimal (dualMulOfComul Δ) a z = actR a z := by
    rw [← sub_eq_zero]; refine eq_zero_of_forall_dual_apply_eq_zero K fun b ↦ ?_
    rw [map_sub, apply_dualRightOnPrimal, hΔμ, FourDimDualCoalgAlg.decomp (actR a z)]
    simp [actR, μ, fourDimDualMul, e₀, e₁]; ring
  have hEq1 : SatisfiesCoalgebraEq1 Δ := by
    refine (satisfiesCoalgebraEq1_iff_primal Δ).mpr fun x y a ↦ ?_
    simp only [hLval, hRval, actL, actR, e₀, e₁, dualAct_apply, leftMulOp_apply, rightMulOp_apply,
      FourDimDualCoalgAlg.e₀_mul, FourDimDualCoalgAlg.mul_e₀, FourDimDualCoalgAlg.mul_e₁,
      map_zero, map_smul, smul_eq_mul]
    apply BilinAlg.ext; ext i; (fin_cases i <;> simp [FourDimDualCoalgAlg.primalBilin_eq]); ring
  have hEq2 : SatisfiesCoalgebraEq2 Δ := by
    refine (satisfiesCoalgebraEq2_iff_primal Δ).mpr ⟨fun x y a ↦ ?_, fun x y a ↦ ?_⟩
    · simp only [hLval, hRval, actL, actR, e₀, dualAct_apply, leftMulOp_apply,
        FourDimDualCoalgAlg.mul_e₀, map_zero]
      apply BilinAlg.ext; ext i; fin_cases i <;> simp [FourDimDualCoalgAlg.primalBilin_eq]
    · simp only [hLval, hRval, actL, actR, e₀, e₁, dualAct_apply, rightMulOp_apply,
        FourDimDualCoalgAlg.e₀_mul, FourDimDualCoalgAlg.e₁_mul, map_zero]
      apply BilinAlg.ext; ext i; fin_cases i <;> simp [FourDimDualCoalgAlg.primalBilin_eq]
  have hBialg : IsNearlyAssocBialgebra Δ :=
    ⟨inferInstance, FourDimDualCoalgAlg.leftMulOp_comm_rightMulOp, hDualNA, hEq1, hEq2⟩
  let a₀ : Module.Dual K (FourDimDualCoalgAlg K) :=
    (LinearMap.proj 0).comp (BilinAlg.toLinearEquiv (fourDimPrimalBilin K)).toLinearMap
  have hnotDual1 : ¬ SatisfiesCoalgebraEq1 (dualComulOfPrimalMul (dualMulOfComul Δ)) := fun hd ↦ by
    have h4 := (satisfiesCoalgebraEq1_dualComul_iff (dualMulOfComul Δ)).mp hd e₂ e₃ a₀
    have h4_0 := congrArg (fun w ↦ w.val 0) h4
    simp [hRval, actR, a₀, e₀, e₁, e₂, e₃, FourDimDualCoalgAlg.primalBilin_eq,
      FourDimDualCoalgAlg.e₀_val, FourDimDualCoalgAlg.e₁_val, FourDimDualCoalgAlg.e₂_val,
      FourDimDualCoalgAlg.e₃_val] at h4_0
  have hnotMP : ¬ IsNearlyMatchedPair (DualAlg.coadjointLeft (dualMulOfComul Δ))
      (DualAlg.coadjointRight (dualMulOfComul Δ)) (DualAlg.rightOnPrimal (dualMulOfComul Δ))
      (DualAlg.leftOnPrimal (dualMulOfComul Δ)) := fun hmp ↦ by
    have : IsNearlyAssociative (DualAlg (dualMulOfComul Δ)) := hDualNA
    exact hnotDual1 ((satisfiesCoalgebraEq1_dualComul_iff (dualMulOfComul Δ)).mpr
      ((isNearlyMatchedPair_of_comul_iff Δ).mp hmp).2.2.2.2)
  have hnotStd : ¬ ∃ starMul, IsStandardManinTriple (dualMulOfComul Δ) starMul :=
    fun hstd ↦ hnotMP ((exists_isStandardManinTriple_iff_isNearlyMatchedPair _).mp hstd)
  exact ⟨hfin, inferInstance, FourDimDualCoalgAlg.leftMulOp_comm_rightMulOp, Δ, hDualNA,
    FourDimDualCoalgAlg.isNearlyBimodule_coadjoint, hcoadjD, hEq1, hEq2, hBialg, hnotDual1,
    hnotMP, hnotStd⟩

end FourDimDualCoalgCounterexample

end Papers.arxiv_2101_12377
