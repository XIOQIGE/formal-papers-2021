module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Jiang, Yunhe Sheng, "Representations
   and cohomologies of relative Rota-Baxter Lie algebras and applications", arXiv:2108.08294,
   https://arxiv.org/abs/2108.08294, DOI: https://doi.org/10.1016/j.jalgebra.2022.03.027.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_08294.AbelianExtensionClass
public import Papers.arxiv_2108_08294.CohomologyMaps
public import Papers.arxiv_2108_08294.RelativeRBLieTwo
public import Papers.arxiv_2108_08294.RotaBaxterApplications
public import Papers.arxiv_2108_08294.RotaBaxterSpecialization

/-!
# Nontriviality and Non-Vacuity Witnesses

This module constructs concrete, non-degenerate witnesses over an arbitrary nontrivial
commutative ring `R` (`[CommRing R] [Nontrivial R]`, without characteristic or field assumptions)
verifying joint intended-domain non-vacuity and nontriviality for all major structures and
cohomology theorems of `arXiv:2108.08294` under standard Lean axioms:

1. **Matrix Rota--Baxter, pre-Lie, coadjoint/semidirect, and `EndZero` witnesses**:
   `RotaBaxter.lowerToUpperMatrixEnd R` on `Matrix (Fin 2) (Fin 2) R` gives a non-abelian
   relative/Lie Rota--Baxter operator with `E₁₀ * E₁₀ ≠ 0` in `RelRBPreLie`, nonzero pre-Lie
   bimodule actions, nonzero coadjoint/semidirect actions, and
   `endZeroOmega (LinearMap.fst R R R) ≠ 0`.
2. **Derivations, `H^1`, and connecting map**: the inner derivation `ad(E₀₁)` commutes with
   `RotaBaxter.lowerToUpperMatrixEnd R`, giving `Nontrivial (RBDerivation T)`,
   `Nontrivial (RelRBDerivation T)`, `Nontrivial (rbCohomology T T 1)`,
   `Nontrivial (adjCohomology T 1)`, and `connectingMap ≠ 0`.
3. **Heisenberg `H^2` and non-split abelian extensions**: `TauCeti.heisenberg R` with central
   projection `T u = u_z • z` and trivial representation `(R, 0)` has non-coboundary 2-cocycles
   `ω ![u, v] = u_x * v_y - u_y * v_x` and `ω₂ ![u, v] = u_x * v_z - u_z * v_x`, giving
   `Nontrivial (rbCohomology T 0 2)`, `Nontrivial (cohomology T 0 ... 2)`, and three pairwise
   non-equivalent abelian extensions (`E₀`, RB-non-split `E`, and Lie-non-split `E₂`).
4. **Skeletal non-strict `RelRBOpLieTwo` and `H^3`**: `heisenbergSkeletal R` with `(T, 0, 0)`
   witnesses `Nontrivial (SkeletalRelRBFiber ...)`, `Nontrivial (cohomology ... 3)`, and
   `Nontrivial (rbCohomology T 0 3)`.
5. **Associative Rota--Baxter module witness**: `lowerToUpperMatrixEnd R` acting on the left
   `Matrix (Fin 2) (Fin 2) R`-module `Matrix (Fin 2) (Fin 2) R`.
6. **Rota--Baxter abelian extension & Lie 2-algebra specialization witnesses**: non-equivalent
   `RBLieAbelianExtension` classes under `rbAbelianExtEquivSecondCohomology` and nontrivial
   skeletal `RBLieTwoOp` / `SkeletalRBLieTwoFiber` under `skeletalRBLieTwoEquivThreeCocycle`.

## Main declarations

* `Papers.arxiv_2108_08294.lowerToUpperMatrixEnd_isRelRotaBaxterOp`,
  `Papers.arxiv_2108_08294.relRBPreLie_lowerToUpper_mul_ne_zero`,
  `Papers.arxiv_2108_08294.leftPreLieModule_lowerToUpper_ne_zero`,
  `Papers.arxiv_2108_08294.coadjoint_and_semidirect_lowerToUpper_ne_zero`,
  `Papers.arxiv_2108_08294.endZeroOmega_fst_ne_zero`.
* `Papers.arxiv_2108_08294.nontrivial_rbCohomology_one_lowerToUpper`,
  `Papers.arxiv_2108_08294.nontrivial_adjCohomology_one_lowerToUpper`,
  `Papers.arxiv_2108_08294.connectingMap_lowerToUpper_ne_zero`.
* `Papers.arxiv_2108_08294.nontrivial_rbCohomology_two_heisenberg`,
  `Papers.arxiv_2108_08294.nontrivial_cohomology_two_heisenberg`,
  `Papers.arxiv_2108_08294.heisenbergAbelianExt_nontrivial`,
  `Papers.arxiv_2108_08294.heisenbergAbelianExtXZ_no_lieSection`.
* `Papers.arxiv_2108_08294.nontrivial_cohomology_three_heisenbergSkeletal`,
  `Papers.arxiv_2108_08294.heisenbergSkeletal_skeletalRelRBFiber_nontrivial`,
  `Papers.arxiv_2108_08294.nontrivial_rbCohomology_three_heisenberg`.
* `Papers.arxiv_2108_08294.lowerToUpperMatrixEnd_associative_isLieRotaBaxterRep`,
  `Papers.arxiv_2108_08294.lowerToUpperMatrixEnd_associative_action_ne_zero`,
  `Papers.arxiv_2108_08294.heisenbergRBLieAbelianExt_nontrivial`,
  `Papers.arxiv_2108_08294.heisenbergSkeletal_rbLieTwo_nontrivial`.

## Source correspondence

Verifies joint intended-domain non-vacuity and nontriviality for all major constructions and
classification results of `main.tex` (`arXiv:2108.08294`, Sections
2--6, lines 367--1536) over an arbitrary nontrivial commutative ring `[CommRing R] [Nontrivial R]`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_08294

open CategoryTheory LieAlgebra

/-! ### 1. Matrix Rota--Baxter, Pre-Lie, Coadjoint, Semidirect, and `EndZero` Witnesses -/

section MatrixWitnesses

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The upper-right `2 × 2` matrix unit `E₀₁` over `R`. -/
def matE01 (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![0, 1], ![0, 0]]

/-- Definitional formula for `matE01`. -/
theorem matE01_def (R : Type*) [CommRing R] :
    matE01 R = Matrix.of ![![0, 1], ![0, 0]] := by rfl

/-- Entrywise evaluation of `matE01 R`. -/
@[simp]
theorem matE01_apply {R : Type*} [CommRing R] (i j : Fin 2) :
    matE01 R i j = (![![0, 1], ![0, 0]] : Fin 2 → Fin 2 → R) i j := by rfl

/-- The lower-left `2 × 2` matrix unit `E₁₀` over `R`. -/
def matE10 (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![0, 0], ![1, 0]]

/-- Definitional formula for `matE10`. -/
theorem matE10_def (R : Type*) [CommRing R] :
    matE10 R = Matrix.of ![![0, 0], ![1, 0]] := by rfl

/-- Entrywise evaluation of `matE10 R`. -/
@[simp]
theorem matE10_apply {R : Type*} [CommRing R] (i j : Fin 2) :
    matE10 R i j = (![![0, 0], ![1, 0]] : Fin 2 → Fin 2 → R) i j := by rfl

private lemma bracket_matE01_matE10_zero_zero (R : Type*) [CommRing R] :
    (⁅matE01 R, matE10 R⁆ : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 := by
  simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_two]

private lemma lowerToUpperMatrixEnd_matE10 (R : Type*) [CommRing R] :
    RotaBaxter.lowerToUpperMatrixEnd R (matE10 R) = matE01 R := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [RotaBaxter.lowerToUpperMatrixEnd_apply]

/-- Over any nontrivial commutative ring `R`, `Matrix (Fin 2) (Fin 2) R` is not Lie abelian. -/
theorem not_isLieAbelian_matrix_two (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsLieAbelian (Matrix (Fin 2) (Fin 2) R) := by
  intro h
  have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 0)
    (trivial_lie_zero _ _ (matE01 R) (matE10 R))
  rw [bracket_matE01_matE10_zero_zero] at h0
  exact one_ne_zero h0

/-- `RotaBaxter.lowerToUpperMatrixEnd R` is a nonzero relative and Lie Rota--Baxter operator
on `Matrix (Fin 2) (Fin 2) R` supporting adjoint representations. -/
theorem lowerToUpperMatrixEnd_isRelRotaBaxterOp (R : Type*) [CommRing R] [Nontrivial R] :
    RotaBaxter.lowerToUpperMatrixEnd R ≠ 0 ∧
      IsRelRotaBaxterOp (RotaBaxter.lowerToUpperMatrixEnd R) ∧
      RotaBaxter.IsLieRotaBaxterOp (0 : R) (RotaBaxter.lowerToUpperMatrixEnd R) ∧
      IsLieRotaBaxterRep (RotaBaxter.lowerToUpperMatrixEnd R)
        (RotaBaxter.lowerToUpperMatrixEnd R) ∧
      IsRelRotaBaxterRep (RotaBaxter.lowerToUpperMatrixEnd R)
        (RotaBaxter.lowerToUpperMatrixEnd R)
        (LieModule.toEnd R (Matrix (Fin 2) (Fin 2) R) (Matrix (Fin 2) (Fin 2) R)) :=
  ⟨RotaBaxter.lowerToUpperMatrixEnd_ne_zero R, inferInstance, inferInstance,
    inferInstance, inferInstance⟩

/-- In `RelRBPreLie (RotaBaxter.lowerToUpperMatrixEnd R)`, `E₁₀ * E₁₀ = E₀₀ - E₁₁ ≠ 0`. -/
theorem relRBPreLie_lowerToUpper_mul_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    RelRBPreLie.ofRelRB (RotaBaxter.lowerToUpperMatrixEnd R) (matE10 R) *
      RelRBPreLie.ofRelRB (RotaBaxter.lowerToUpperMatrixEnd R) (matE10 R) ≠ 0 := by
  intro h
  have hsym := congrArg (fun x ↦ ((RelRBPreLie.ofRelRB
    (RotaBaxter.lowerToUpperMatrixEnd R)).symm x) 0 0) h
  rw [RelRBPreLie.symm_mul, Equiv.symm_apply_apply, lowerToUpperMatrixEnd_matE10,
    bracket_matE01_matE10_zero_zero, RelRBPreLie.symm_zero] at hsym
  exact one_ne_zero hsym

/-- Both pre-Lie bimodule actions `(relRBPreLieTheta, relRBPreLieVartheta)` for the adjoint
representation of `RotaBaxter.lowerToUpperMatrixEnd R` are nonzero. -/
theorem leftPreLieModule_lowerToUpper_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    relRBPreLieTheta (Matrix (Fin 2) (Fin 2) R) (RotaBaxter.lowerToUpperMatrixEnd R) ≠ 0 ∧
      relRBPreLieVartheta (RotaBaxter.lowerToUpperMatrixEnd R)
        (RotaBaxter.lowerToUpperMatrixEnd R)
        (adjMu R (Matrix (Fin 2) (Fin 2) R) (Matrix (Fin 2) (Fin 2) R)) ≠ 0 := by
  let T := RotaBaxter.lowerToUpperMatrixEnd R
  let e10 := RelRBPreLie.ofRelRB T (matE10 R)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrArg (fun f ↦ f e10 (matE10 R) 0 0) h
    rw [relRBPreLieTheta_apply, Equiv.symm_apply_apply, lowerToUpperMatrixEnd_matE10,
      bracket_matE01_matE10_zero_zero] at h0
    exact one_ne_zero h0
  · have h0 := congrArg (fun f ↦ f e10 (matE10 R) 0 0) h
    rw [relRBPreLieVartheta_apply, Equiv.symm_apply_apply, adjMu_apply, neg_neg,
      lowerToUpperMatrixEnd_matE10, bracket_matE01_matE10_zero_zero] at h0
    exact one_ne_zero h0

/-- `coadjointMu` on `Matrix (Fin 2) (Fin 2) R` and `semidirectRelRB` for
`RotaBaxter.lowerToUpperMatrixEnd R` are both nonzero. -/
theorem coadjoint_and_semidirect_lowerToUpper_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    coadjointMu R (Matrix (Fin 2) (Fin 2) R) (Matrix (Fin 2) (Fin 2) R) ≠ 0 ∧
      semidirectRelRB (RotaBaxter.lowerToUpperMatrixEnd R) (RotaBaxter.lowerToUpperMatrixEnd R)
        (adjMu R (Matrix (Fin 2) (Fin 2) R) (Matrix (Fin 2) (Fin 2) R)) ≠ 0 := by
  let T := RotaBaxter.lowerToUpperMatrixEnd R
  let eval00 : Module.Dual R (Matrix (Fin 2) (Fin 2) R) :=
    { toFun := fun M ↦ M 0 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrArg (fun μ ↦ μ (matE10 R) eval00 (matE01 R)) h
    rw [coadjointMu_apply] at h0
    change (⁅matE01 R, matE10 R⁆ : Matrix (Fin 2) (Fin 2) R) 0 0 = 0 at h0
    rw [bracket_matE01_matE10_zero_zero] at h0
    exact one_ne_zero h0
  · have h0 := congrArg (fun f ↦ (f (SemidirectMod.ofProd T T (adjMu R _ _)
      (matE10 R, 0))).fst 0 1) h
    rw [semidirectRelRB_apply, SemidirectMod.ofProd_fst, lowerToUpperMatrixEnd_matE10] at h0
    exact one_ne_zero h0

/-- `endZeroOmega (LinearMap.fst R R R)` is a nonzero relative Rota--Baxter operator and
`EndZeroTargetHom (LinearMap.fst R R R)` is nontrivial over any nontrivial commutative ring
`R`. -/
theorem endZeroOmega_fst_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    endZeroOmega (LinearMap.fst R R R) ≠ 0 ∧
      Nontrivial (EndZeroTargetHom (LinearMap.fst R R R)) ∧
      IsRelRotaBaxterOp (endZeroOmega (LinearMap.fst R R R)) := by
  let φ : R →ₗ[R] LinearMap.ker (LinearMap.fst R R R) :=
    { toFun := fun r ↦ ⟨(0, r), rfl⟩
      map_add' := fun a b ↦ Subtype.ext <| Prod.ext (add_zero 0).symm rfl
      map_smul' := fun c a ↦ Subtype.ext <| Prod.ext (smul_zero c).symm rfl }
  let Φ := EndZeroTargetHom.ofHom (LinearMap.fst R R R) φ
  have hΦ : (EndZeroTargetHom.ofHom (LinearMap.fst R R R)).symm Φ = φ :=
    EndZeroTargetHom.ofHom_def φ
  have hΦne : Φ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun Ψ ↦
      (((EndZeroTargetHom.ofHom (LinearMap.fst R R R)).symm Ψ 1 :
        LinearMap.ker (LinearMap.fst R R R)) : R × R).2) h0
    rw [hΦ, map_zero, LinearMap.zero_apply, ZeroMemClass.coe_zero, Prod.snd_zero] at h1
    exact one_ne_zero h1
  refine ⟨fun h ↦ ?_, ⟨⟨Φ, 0, hΦne⟩⟩, isRelRotaBaxterOp_endZeroOmega (LinearMap.fst R R R)⟩
  have h0 := congrArg (fun f ↦
    ((f Φ : TwoTermComplex.EndZero (LinearMap.fst R R R)) :
      Module.End R R × Module.End R (R × R)).2 (1, 0) |>.2) h
  simp only [coe_endZeroOmega, LinearMap.zero_apply, ZeroMemClass.coe_zero, Prod.snd_zero,
    LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.fst_apply, hΦ] at h0
  exact one_ne_zero h0

end MatrixWitnesses

/-! ### 2. Nontrivial Derivations, First Cohomology, and Connecting Map -/

section DerivationWitnesses

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma bracket_matE01_entry_one_zero (R : Type*) [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) :
    (⁅matE01 R, M⁆ : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := by
  rw [LieRing.of_associative_ring_bracket]
  simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]

private lemma lowerToUpper_comp_ad_matE01 (R : Type*) [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) :
    RotaBaxter.lowerToUpperMatrixEnd R ⁅matE01 R, M⁆ =
      ⁅matE01 R, RotaBaxter.lowerToUpperMatrixEnd R M⁆ := by
  ext i j
  rw [RotaBaxter.lowerToUpperMatrixEnd_apply, bracket_matE01_entry_one_zero,
    LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two, RotaBaxter.lowerToUpperMatrixEnd_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- The inner derivation `M ↦ ⁅E₀₁, M⁆` as a Rota--Baxter Lie derivation on
`(Matrix (Fin 2) (Fin 2) R, RotaBaxter.lowerToUpperMatrixEnd R)`. -/
def adE01RBDerivation (R : Type*) [CommRing R] :
    RBDerivation (RotaBaxter.lowerToUpperMatrixEnd R) where
  toLinearMap := LieAlgebra.ad R (Matrix (Fin 2) (Fin 2) R) (matE01 R)
  leibniz' x y := by
    change ⁅matE01 R, ⁅x, y⁆⁆ = ⁅x, ⁅matE01 R, y⁆⁆ - ⁅y, ⁅matE01 R, x⁆⁆
    rw [leibniz_lie, ← lie_skew y ⁅matE01 R, x⁆, sub_neg_eq_add, add_comm]
  comm := LinearMap.ext fun M ↦ lowerToUpper_comp_ad_matE01 R M

/-- Pointwise evaluation of `adE01RBDerivation R`. -/
@[simp]
theorem adE01RBDerivation_apply {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    adE01RBDerivation R M = ⁅matE01 R, M⁆ := by rfl

/-- Over any nontrivial commutative ring `R`, `adE01RBDerivation R ≠ 0`, witnessing nontriviality
of `RBDerivation T` and `rbCohomology T T 1` for `T = RotaBaxter.lowerToUpperMatrixEnd R`. -/
theorem nontrivial_rbCohomology_one_lowerToUpper (R : Type*) [CommRing R] [Nontrivial R] :
    adE01RBDerivation R ≠ 0 ∧
      Nontrivial (RBDerivation (RotaBaxter.lowerToUpperMatrixEnd R)) ∧
      Nontrivial (rbCohomology (RotaBaxter.lowerToUpperMatrixEnd R)
        (RotaBaxter.lowerToUpperMatrixEnd R) 1) := by
  let T := RotaBaxter.lowerToUpperMatrixEnd R
  have hne : adE01RBDerivation R ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun D : RBDerivation T ↦ D (matE10 R) 0 0) h
    rw [adE01RBDerivation_apply, bracket_matE01_matE10_zero_zero, RBDerivation.zero_apply,
      Matrix.zero_apply] at h0
    exact one_ne_zero h0
  let e : RBDerivation T ≃ₗ[R] rbCohomology T T 1 :=
    (rbDerivationEquivOneCocycle T).trans (firstRbCohomologyEquivKer T T).symm
  exact ⟨hne, ⟨⟨adE01RBDerivation R, 0, hne⟩⟩,
    ⟨⟨e (adE01RBDerivation R), 0, fun h0 ↦ hne (e.injective (h0.trans (map_zero e).symm))⟩⟩⟩

/-- The inner derivation pair `(ad(E₀₁), ad(E₀₁))` as a relative Rota--Baxter derivation on
`RotaBaxter.lowerToUpperMatrixEnd R`. -/
def adE01RelRBDerivation (R : Type*) [CommRing R] :
    RelRBDerivation (RotaBaxter.lowerToUpperMatrixEnd R) where
  toLieDerivation := (adE01RBDerivation R).toLieDerivation
  toLinearMap := (adE01RBDerivation R).toLinearMap
  comp_eq := (adE01RBDerivation R).comm
  map_lie' x u := (adE01RBDerivation R).map_lie x u

/-- Over any nontrivial commutative ring `R`, `adE01RelRBDerivation R ≠ 0`, witnessing
nontriviality of `RelRBDerivation T` and `adjCohomology T 1`. -/
theorem nontrivial_adjCohomology_one_lowerToUpper (R : Type*) [CommRing R] [Nontrivial R] :
    adE01RelRBDerivation R ≠ 0 ∧
      Nontrivial (RelRBDerivation (RotaBaxter.lowerToUpperMatrixEnd R)) ∧
      Nontrivial (adjCohomology (RotaBaxter.lowerToUpperMatrixEnd R) 1) := by
  let T := RotaBaxter.lowerToUpperMatrixEnd R
  have hne : adE01RelRBDerivation R ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun D : RelRBDerivation T ↦ D.toLinearMap (matE10 R) 0 0) h
    change ⁅matE01 R, matE10 R⁆ 0 0 = 0 at h0
    rw [bracket_matE01_matE10_zero_zero] at h0
    exact one_ne_zero h0
  let c := relRBDerivationEquivOneCocycle T (adE01RelRBDerivation R)
  have hc : c.1 ∈ LinearMap.ker (dRelRB T T (adjMu R _ _) 1) := by
    rw [← dRelRBAdj_def]; exact c.2
  let x := (firstCohomologyEquivKer T T (adjMu R _ _)).symm ⟨c.1, hc⟩
  have hx : x ≠ 0 := fun h0 ↦ hne (by
    have h1 := congrArg (fun y ↦ ((firstCohomologyEquivKer T T (adjMu R _ _)) y).1) h0
    simp only [x, LinearEquiv.apply_symm_apply, map_zero, ZeroMemClass.coe_zero] at h1
    exact (relRBDerivationEquivOneCocycle T).injective
      ((Subtype.ext h1).trans (map_zero _).symm))
  refine ⟨hne, ⟨⟨adE01RelRBDerivation R, 0, hne⟩⟩, ?_⟩
  change Nontrivial ((adjCochainComplex T).homology 1)
  rw [adjCochainComplex_def]
  exact ⟨⟨x, 0, hx⟩⟩

/-- In the adjoint cohomology exact sequence of `RotaBaxter.lowerToUpperMatrixEnd R`,
`connectingMap` is nonzero on `[(0, id)] ∈ lieRepCohomology 1`, witnessing nontriviality of
`lieRepCohomology 1`, `opCohomology 2`, and `connectingMap`. -/
theorem connectingMap_lowerToUpper_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    let T := RotaBaxter.lowerToUpperMatrixEnd R
    let μ := adjMu R (Matrix (Fin 2) (Fin 2) R) (Matrix (Fin 2) (Fin 2) R)
    Nontrivial (lieRepCohomology T T μ 1) ∧
      Nontrivial (opCohomology T T μ 2) ∧
      connectingMap T T μ 1 ≠ 0 := by
  let T := RotaBaxter.lowerToUpperMatrixEnd R
  let μ := adjMu R (Matrix (Fin 2) (Fin 2) R) (Matrix (Fin 2) (Fin 2) R)
  let α : lieRepCochain R (Matrix (Fin 2) (Fin 2) R) (Matrix (Fin 2) (Fin 2) R)
      (Matrix (Fin 2) (Fin 2) R) (Matrix (Fin 2) (Fin 2) R) 1 := (0, LinearMap.id)
  have hα : deltaLieRep μ 1 α = 0 := by
    refine Prod.ext (by rw [deltaLieRep_one_fst]; simp [α]) (by
      ext x v
      rw [show x = ![x 0] from funext fun i ↦ by fin_cases i; rfl, deltaLieRep_one_snd_apply]
      simp [α, μ])
  let z := (lieRepCochainComplex T T μ).moduleCatCyclesMk (n := 1) α 2
    (CochainComplex.next ℕ 1) (lieRepComplex_d_eq_zero_of_delta T T μ hα)
  let cls : lieRepCohomology T T μ 1 := (lieRepCochainComplex T T μ).homologyπ 1 z
  have hconn := connectingMap_cyclesMk_apply T T μ 1 α hα
  have him : connectingMap T T μ 1 cls ≠ 0 := by
    intro hzero
    have hπ : (opCochainComplex T T μ).homologyπ (1 + 1)
        ((opCochainComplex T T μ).moduleCatCyclesMk (hMap T T 1 α) (1 + 2)
          (CochainComplex.next ℕ (1 + 1)) (opComplex_d_hMap_eq_zero_of_delta T T μ hα)) = 0 :=
      hconn.symm.trans hzero
    obtain ⟨y, hy⟩ := ((opCochainComplex T T μ).moduleCat_homologyπ_eq_zero_iff (m := 1)
      (CochainComplex.prev_nat_succ 1) _).mp hπ
    have hi := (opCochainComplex T T μ).iCycles_moduleCatCyclesMk (1 + 1) (hMap T T 1 α)
      (1 + 2) (CochainComplex.next ℕ (1 + 1)) (opComplex_d_hMap_eq_zero_of_delta T T μ hα)
    have h0 : hMap T T 1 α = 0 := by
      rw [← hi, ← hy, HomologicalComplex.moduleCat_iCycles_toCycles_apply,
        opCochainComplex_d_succ, dRelRBOp_one]
      rfl
    have h01 := congrArg (fun θ ↦ θ ![matE10 R] 0 1) h0
    rw [hMap_one_apply] at h01
    have hα1 : α.1 = 0 := rfl
    have hα2 : α.2 = LinearMap.id := rfl
    rw [hα1, hα2, LinearMap.zero_apply, neg_zero, zero_add, LinearMap.id_apply] at h01
    change RotaBaxter.lowerToUpperMatrixEnd R (matE10 R) 0 1 = 0 at h01
    rw [lowerToUpperMatrixEnd_matE10] at h01
    exact one_ne_zero h01
  exact ⟨⟨⟨cls, 0, fun h ↦ him (by rw [h, map_zero])⟩⟩,
    ⟨⟨connectingMap T T μ 1 cls, 0, him⟩⟩, fun h ↦ him (by rw [h]; rfl)⟩

end DerivationWitnesses

/-! ### 3. Heisenberg `H^2` and Non-Split Abelian Extensions -/

section HeisenbergTwoCohomology

namespace TrivialLieAbelian

variable (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]

/-- Abelian `LieRing` structure on `TrivialLieModule R L M` with zero Lie bracket. -/
scoped instance instLieRingTrivialLieModule : LieRing (TrivialLieModule R L M) :=
  { (inferInstance : AddCommGroup (TrivialLieModule R L M)) with
    bracket := fun _ _ ↦ 0, add_lie := fun _ _ _ ↦ (add_zero 0).symm,
    lie_add := fun _ _ _ ↦ (add_zero 0).symm, lie_self := fun _ ↦ rfl,
    leibniz_lie := fun _ _ _ ↦ (add_zero 0).symm }

/-- `TrivialLieModule R L M` is an abelian Lie ring. -/
scoped instance instIsLieAbelianTrivialLieModule : IsLieAbelian (TrivialLieModule R L M) :=
  ⟨fun _ _ ↦ rfl⟩

/-- Abelian `LieAlgebra R` structure on `TrivialLieModule R L M`. -/
scoped instance instLieAlgebraTrivialLieModule : LieAlgebra R (TrivialLieModule R L M) :=
  { (inferInstance : Module R (TrivialLieModule R L M)) with
    lie_smul := fun r _ _ ↦ (smul_zero r).symm }

end TrivialLieAbelian

/-- Central projection `u ↦ u_z • z` on `TauCeti.heisenberg R`. -/
def heisenbergCentralProj (R : Type*) [CommRing R] :
    TauCeti.heisenberg R →ₗ[R] TauCeti.heisenberg R where
  toFun u := (TauCeti.heisenbergEquivFun R u 2) • TauCeti.heisenbergZ R
  map_add' u v := by simp [add_smul]
  map_smul' r u := by simp [smul_smul]

/-- Pointwise evaluation formula for `heisenbergCentralProj R`. -/
@[simp]
theorem heisenbergCentralProj_apply {R : Type*} [CommRing R] (u : TauCeti.heisenberg R) :
    heisenbergCentralProj R u =
      (TauCeti.heisenbergEquivFun R u 2) • TauCeti.heisenbergZ R := by rfl

/-- Evaluation of `heisenbergCentralProj R` on `TauCeti.heisenbergX R`. -/
theorem heisenbergCentralProj_heisenbergX {R : Type*} [CommRing R] :
    heisenbergCentralProj R (TauCeti.heisenbergX R) = 0 := by simp

/-- Evaluation of `heisenbergCentralProj R` on `TauCeti.heisenbergY R`. -/
theorem heisenbergCentralProj_heisenbergY {R : Type*} [CommRing R] :
    heisenbergCentralProj R (TauCeti.heisenbergY R) = 0 := by simp

/-- Evaluation of `heisenbergCentralProj R` on `TauCeti.heisenbergZ R`. -/
theorem heisenbergCentralProj_heisenbergZ {R : Type*} [CommRing R] :
    heisenbergCentralProj R (TauCeti.heisenbergZ R) = TauCeti.heisenbergZ R := by simp

/-- Over any nontrivial commutative ring `R`, `heisenbergCentralProj R` is nonzero. -/
theorem heisenbergCentralProj_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    heisenbergCentralProj R ≠ 0 := fun h ↦ by
  have hz := LinearMap.congr_fun h (TauCeti.heisenbergZ R)
  rw [heisenbergCentralProj_heisenbergZ, LinearMap.zero_apply] at hz
  exact TauCeti.heisenbergZ_ne_zero hz

/-- Since `im(heisenbergCentralProj R) ⊆ R·z` is central, `heisenbergCentralProj R` is a
weight-`0` Lie Rota--Baxter operator. -/
instance instIsLieRotaBaxterOpHeisenbergCentralProj (R : Type*) [CommRing R] :
    RotaBaxter.IsLieRotaBaxterOp (0 : R) (heisenbergCentralProj R) where
  map_lie_rotaBaxter u v := by simp

/-- `(TrivialLieModule R (TauCeti.heisenberg R) R, 0)` is a representation of
`(TauCeti.heisenberg R, heisenbergCentralProj R)`. -/
instance instIsLieRotaBaxterRepHeisenbergZero (R : Type*) [CommRing R] :
    IsLieRotaBaxterRep (heisenbergCentralProj R)
      (0 : TrivialLieModule R (TauCeti.heisenberg R) R →ₗ[R]
        TrivialLieModule R (TauCeti.heisenberg R) R) where
  map_lie_rb_tau _ _ := by simp

private def heisenbergXYProj (R : Type*) [CommRing R] :
    TauCeti.heisenberg R →ₗ[R] (Fin 2 → R) where
  toFun u := ![TauCeti.heisenbergEquivFun R u 0, TauCeti.heisenbergEquivFun R u 1]
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' r u := by ext i; fin_cases i <;> simp

private def heisenbergXZProj (R : Type*) [CommRing R] :
    TauCeti.heisenberg R →ₗ[R] (Fin 2 → R) where
  toFun u := ![TauCeti.heisenbergEquivFun R u 0, TauCeti.heisenbergEquivFun R u 2]
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' r u := by ext i; fin_cases i <;> simp

/-- Alternating 2-cochain `ω ![u, v] = u_x * v_y - u_y * v_x` on `TauCeti.heisenberg R` valued in
`TrivialLieModule R (TauCeti.heisenberg R) R`. -/
def heisenbergDetXY (R : Type*) [CommRing R] :
    (TauCeti.heisenberg R) [⋀^Fin 2]→ₗ[R]
      TrivialLieModule R (TauCeti.heisenberg R) R :=
  ((TrivialLieModule.equiv R (TauCeti.heisenberg R) R).symm.toLinearMap).compAlternatingMap
    (Matrix.detRowAlternating.compLinearMap (heisenbergXYProj R))

/-- Pointwise evaluation of `heisenbergDetXY R`. -/
@[simp]
theorem heisenbergDetXY_apply {R : Type*} [CommRing R] (u v : TauCeti.heisenberg R) :
    TrivialLieModule.equiv R (TauCeti.heisenberg R) R (heisenbergDetXY R ![u, v]) =
      TauCeti.heisenbergEquivFun R u 0 * TauCeti.heisenbergEquivFun R v 1 -
        TauCeti.heisenbergEquivFun R u 1 * TauCeti.heisenbergEquivFun R v 0 := by
  change Matrix.det (Matrix.of (fun i : Fin 2 ↦ heisenbergXYProj R (![u, v] i))) = _
  rw [Matrix.det_fin_two]; rfl

/-- Alternating 2-cochain `ω₂ ![u, v] = u_x * v_z - u_z * v_x` on `TauCeti.heisenberg R` valued in
`TrivialLieModule R (TauCeti.heisenberg R) R`. -/
def heisenbergDetXZ (R : Type*) [CommRing R] :
    (TauCeti.heisenberg R) [⋀^Fin 2]→ₗ[R]
      TrivialLieModule R (TauCeti.heisenberg R) R :=
  ((TrivialLieModule.equiv R (TauCeti.heisenberg R) R).symm.toLinearMap).compAlternatingMap
    (Matrix.detRowAlternating.compLinearMap (heisenbergXZProj R))

/-- Pointwise evaluation of `heisenbergDetXZ R`. -/
@[simp]
theorem heisenbergDetXZ_apply {R : Type*} [CommRing R] (u v : TauCeti.heisenberg R) :
    TrivialLieModule.equiv R (TauCeti.heisenberg R) R (heisenbergDetXZ R ![u, v]) =
      TauCeti.heisenbergEquivFun R u 0 * TauCeti.heisenbergEquivFun R v 2 -
        TauCeti.heisenbergEquivFun R u 2 * TauCeti.heisenbergEquivFun R v 0 := by
  change Matrix.det (Matrix.of (fun i : Fin 2 ↦ heisenbergXZProj R (![u, v] i))) = _
  rw [Matrix.det_fin_two]; rfl

private lemma heisenbergEquivFun_lie_zero (R : Type*) [CommRing R]
    (a b : TauCeti.heisenberg R) : TauCeti.heisenbergEquivFun R ⁅a, b⁆ 0 = 0 := by
  rw [TauCeti.lie_eq_smul_heisenbergZ]; simp

private lemma heisenbergEquivFun_lie_one (R : Type*) [CommRing R]
    (a b : TauCeti.heisenberg R) : TauCeti.heisenbergEquivFun R ⁅a, b⁆ 1 = 0 := by
  rw [TauCeti.lie_eq_smul_heisenbergZ]; simp

private lemma heisenbergEquivFun_lie_two (R : Type*) [CommRing R]
    (a b : TauCeti.heisenberg R) :
    TauCeti.heisenbergEquivFun R ⁅a, b⁆ 2 =
      TauCeti.heisenbergEquivFun R a 0 * TauCeti.heisenbergEquivFun R b 1 -
        TauCeti.heisenbergEquivFun R b 0 * TauCeti.heisenbergEquivFun R a 1 := by
  rw [TauCeti.lie_eq_smul_heisenbergZ]; simp

private lemma heisenbergDetXY_lie_left (R : Type*) [CommRing R]
    (a b c : TauCeti.heisenberg R) : heisenbergDetXY R ![⁅a, b⁆, c] = 0 := by
  apply (TrivialLieModule.equiv R (TauCeti.heisenberg R) R).injective
  simp [heisenbergEquivFun_lie_zero, heisenbergEquivFun_lie_one]

private lemma heisenbergDetXY_proj (R : Type*) [CommRing R] (u v : TauCeti.heisenberg R) :
    heisenbergDetXY R ![heisenbergCentralProj R u, heisenbergCentralProj R v] = 0 := by
  apply (TrivialLieModule.equiv R (TauCeti.heisenberg R) R).injective; simp

private lemma heisenbergDetXZ_proj (R : Type*) [CommRing R] (u v : TauCeti.heisenberg R) :
    heisenbergDetXZ R ![heisenbergCentralProj R u, heisenbergCentralProj R v] = 0 := by
  apply (TrivialLieModule.equiv R (TauCeti.heisenberg R) R).injective; simp

/-- `(heisenbergDetXY R, 0)` is a Rota--Baxter 2-cocycle for
`(TauCeti.heisenberg R, heisenbergCentralProj R)` with coefficients `(R, 0)`. -/
theorem heisenbergDetXY_mem_ker_dRB (R : Type*) [CommRing R] :
    ((heisenbergDetXY R, 0) :
        rbCochain R (TauCeti.heisenberg R)
          (TrivialLieModule R (TauCeti.heisenberg R) R) 2) ∈
      LinearMap.ker (dRB (heisenbergCentralProj R)
        (0 : TrivialLieModule R (TauCeti.heisenberg R) R →ₗ[R]
          TrivialLieModule R (TauCeti.heisenberg R) R) 2) := by
  rw [mem_ker_dRB_two_iff]
  refine ⟨fun x y z ↦ ?_, fun x y ↦ ?_⟩
  · simp [trivial_lie_zero, heisenbergDetXY_lie_left]
  · simp only [trivial_lie_zero, zero_apply, LinearMap.zero_apply,
      sub_zero, map_zero, add_zero, zero_add]
    exact heisenbergDetXY_proj R x y

/-- `(heisenbergDetXY R, 0)` is not a Rota--Baxter 2-coboundary over any nontrivial commutative
ring `R`, proving `Nontrivial (rbCohomology (heisenbergCentralProj R) 0 2)`. -/
theorem nontrivial_rbCohomology_two_heisenberg (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial (rbCohomology (heisenbergCentralProj R)
      (0 : TrivialLieModule R (TauCeti.heisenberg R) R →ₗ[R]
        TrivialLieModule R (TauCeti.heisenberg R) R) 2) := by
  let T := heisenbergCentralProj R
  let tau : TrivialLieModule R (TauCeti.heisenberg R) R →ₗ[R]
      TrivialLieModule R (TauCeti.heisenberg R) R := 0
  let c : rbCochain R (TauCeti.heisenberg R)
      (TrivialLieModule R (TauCeti.heisenberg R) R) 2 := (heisenbergDetXY R, 0)
  refine nontrivial_rbCohomology_of_exists T tau c
    (LinearMap.mem_ker.mp (heisenbergDetXY_mem_ker_dRB R)) fun ⟨f, hf⟩ ↦ ?_
  have hz := congrArg (fun p ↦ p.2 ![TauCeti.heisenbergZ R]) hf
  rw [dRB_one_snd_apply, heisenbergCentralProj_heisenbergZ] at hz
  have hfz : f (TauCeti.heisenbergZ R) = 0 := neg_eq_zero.mp (by simpa [tau, c] using hz)
  have hxy := congrArg (fun p ↦ TrivialLieModule.equiv R (TauCeti.heisenberg R) R
    (p.1 ![TauCeti.heisenbergX R, TauCeti.heisenbergY R])) hf
  rw [dRB_one_fst_apply] at hxy
  dsimp only [c] at hxy
  simp [trivial_lie_zero, hfz] at hxy

/-- The relative Rota--Baxter 2-cocycle `rbCochainIncl (heisenbergCentralProj R) 0 2 (ω, 0)` on
`TauCeti.heisenberg R` with trivial coefficients `(R, 0)`. -/
def heisenbergTwoCocycle (R : Type*) [CommRing R] :
    LinearMap.ker (dRelRB (heisenbergCentralProj R)
      (0 : TrivialLieModule R (TauCeti.heisenberg R) R →ₗ[R]
        TrivialLieModule R (TauCeti.heisenberg R) R)
      (LieModule.toEnd R (TauCeti.heisenberg R)
        (TrivialLieModule R (TauCeti.heisenberg R) R)) 2) :=
  ⟨rbCochainIncl (heisenbergCentralProj R) 0 2 (heisenbergDetXY R, 0), by
    rw [LinearMap.mem_ker, dRelRB_rbCochainIncl,
      LinearMap.mem_ker.mp (heisenbergDetXY_mem_ker_dRB R), map_zero]⟩

@[simp]
private lemma coe_heisenbergTwoCocycle (R : Type*) [CommRing R] :
    (heisenbergTwoCocycle R :
      relRBCochain R (TauCeti.heisenberg R) (TauCeti.heisenberg R)
        (TrivialLieModule R (TauCeti.heisenberg R) R)
        (TrivialLieModule R (TauCeti.heisenberg R) R) 2) =
      rbCochainIncl (heisenbergCentralProj R) 0 2 (heisenbergDetXY R, 0) := rfl

private lemma heisenbergTwoCocycle_fst_fst (R : Type*) [CommRing R] :
    (heisenbergTwoCocycle R).1.1.1 = heisenbergDetXY R := by
  rw [coe_heisenbergTwoCocycle, rbCochainIncl_succ_fst_fst _ _ 0]

private lemma heisenbergTwoCocycle_snd (R : Type*) [CommRing R] :
    (heisenbergTwoCocycle R).1.2 = 0 := by
  rw [coe_heisenbergTwoCocycle, rbCochainIncl_succ_snd _ _ 0]

/-- The relative Rota--Baxter 2-cocycle `((heisenbergDetXZ R, 0), 0)` on `TauCeti.heisenberg R`
with trivial coefficients `(R, 0)`. -/
def heisenbergTwoCocycleXZ (R : Type*) [CommRing R] :
    LinearMap.ker (dRelRB (heisenbergCentralProj R)
      (0 : TrivialLieModule R (TauCeti.heisenberg R) R →ₗ[R]
        TrivialLieModule R (TauCeti.heisenberg R) R)
      (LieModule.toEnd R (TauCeti.heisenberg R)
        (TrivialLieModule R (TauCeti.heisenberg R) R)) 2) :=
  ⟨((heisenbergDetXZ R, 0), 0), by
    rw [mem_ker_dRelRB_two_iff]
    refine ⟨fun x y z ↦ ?_, fun _ _ _ ↦ by simp, fun u v ↦ ?_⟩
    · simp only [trivial_lie_zero, sub_zero]
      apply (TrivialLieModule.equiv R (TauCeti.heisenberg R) R).injective
      simp [heisenbergEquivFun_lie_zero, heisenbergEquivFun_lie_two]
      ring
    · simp only [trivial_lie_zero, zero_apply, LinearMap.zero_apply,
        sub_zero, map_zero, add_zero, zero_add]
      exact heisenbergDetXZ_proj R u v⟩

@[simp]
private lemma coe_heisenbergTwoCocycleXZ (R : Type*) [CommRing R] :
    (heisenbergTwoCocycleXZ R :
      relRBCochain R (TauCeti.heisenberg R) (TauCeti.heisenberg R)
        (TrivialLieModule R (TauCeti.heisenberg R) R)
        (TrivialLieModule R (TauCeti.heisenberg R) R) 2) =
      ((heisenbergDetXZ R, 0), 0) := rfl

private lemma heisenbergTwoCocycle_notMem_range (R : Type*) [CommRing R] [Nontrivial R] :
    (heisenbergTwoCocycle R : relRBCochain R (TauCeti.heisenberg R) (TauCeti.heisenberg R)
      (TrivialLieModule R (TauCeti.heisenberg R) R)
      (TrivialLieModule R (TauCeti.heisenberg R) R) 2) ∉
      LinearMap.range (dRelRB (heisenbergCentralProj R)
        (0 : TrivialLieModule R (TauCeti.heisenberg R) R →ₗ[R]
          TrivialLieModule R (TauCeti.heisenberg R) R)
        (LieModule.toEnd R (TauCeti.heisenberg R)
          (TrivialLieModule R (TauCeti.heisenberg R) R)) 1) := by
  rintro ⟨b, hb⟩
  have hz := congrArg (fun p ↦ p.2 ![TauCeti.heisenbergZ R]) hb
  rw [dRelRB_one_snd_apply, heisenbergCentralProj_heisenbergZ, coe_heisenbergTwoCocycle,
    rbCochainIncl_succ_snd _ _ 0] at hz
  have hbz : b.1.1 (TauCeti.heisenbergZ R) = 0 :=
    neg_eq_zero.mp (by simpa using hz)
  have hxy := congrArg (fun p ↦ TrivialLieModule.equiv R (TauCeti.heisenberg R) R
    (p.1.1 ![TauCeti.heisenbergX R, TauCeti.heisenbergY R])) hb
  rw [dRelRB_one_fst_fst_apply, coe_heisenbergTwoCocycle, rbCochainIncl_succ_fst_fst _ _ 0] at hxy
  simp [trivial_lie_zero, hbz] at hxy

private lemma heisenbergTwoCocycleXZ_notMem_range (R : Type*) [CommRing R] [Nontrivial R] :
    (heisenbergTwoCocycleXZ R : relRBCochain R (TauCeti.heisenberg R) (TauCeti.heisenberg R)
      (TrivialLieModule R (TauCeti.heisenberg R) R)
      (TrivialLieModule R (TauCeti.heisenberg R) R) 2) ∉
      LinearMap.range (dRelRB (heisenbergCentralProj R)
        (0 : TrivialLieModule R (TauCeti.heisenberg R) R →ₗ[R]
          TrivialLieModule R (TauCeti.heisenberg R) R)
        (LieModule.toEnd R (TauCeti.heisenberg R)
          (TrivialLieModule R (TauCeti.heisenberg R) R)) 1) := by
  rintro ⟨b, hb⟩
  have hxz := congrArg (fun p ↦ TrivialLieModule.equiv R (TauCeti.heisenberg R) R
    (p.1.1 ![TauCeti.heisenbergX R, TauCeti.heisenbergZ R])) hb
  rw [dRelRB_one_fst_fst_apply, coe_heisenbergTwoCocycleXZ] at hxz
  simp [trivial_lie_zero] at hxz

/-- `cohomology (heisenbergCentralProj R) 0 (LieModule.toEnd ...) 2` is nontrivial over any
nontrivial commutative ring `R`. -/
theorem nontrivial_cohomology_two_heisenberg (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial (cohomology (heisenbergCentralProj R)
      (0 : TrivialLieModule R (TauCeti.heisenberg R) R →ₗ[R]
        TrivialLieModule R (TauCeti.heisenberg R) R)
      (LieModule.toEnd R (TauCeti.heisenberg R)
        (TrivialLieModule R (TauCeti.heisenberg R) R)) 2) := by
  change Nontrivial (cohomology (heisenbergCentralProj R)
    (0 : TrivialLieModule R (TauCeti.heisenberg R) R →ₗ[R]
      TrivialLieModule R (TauCeti.heisenberg R) R)
    (LieModule.toEnd R (TauCeti.heisenberg R)
      (TrivialLieModule R (TauCeti.heisenberg R) R)) (1 + 1))
  exact nontrivial_cohomology_of_exists (heisenbergCentralProj R) 0
    (LieModule.toEnd R (TauCeti.heisenberg R) (TrivialLieModule R (TauCeti.heisenberg R) R))
    (n := 1) (heisenbergTwoCocycle R).1 (LinearMap.mem_ker.mp (heisenbergTwoCocycle R).2)
    (heisenbergTwoCocycle_notMem_range R)

section AbelianExtWitness

universe u v

open scoped TrivialLieAbelian

private lemma extOfTwoCocycle_lie_snd {R : Type u} {g V h W : Type v} [CommRing R]
    [LieRing g] [LieAlgebra R g] [LieRing h] [LieAlgebra R h]
    [LieRingModule g h] [LieModule R g h] [AddCommGroup V] [Module R V]
    [LieRingModule g V] [LieModule R g V] [AddCommGroup W] [Module R W]
    [LieRingModule h W] [LieModule R h W] [LieRingModule g W] [LieModule R g W]
    [IsLieAbelian h] [LieModule.IsTrivial h W]
    {T : V →ₗ[R] g} {tau : W →ₗ[R] h} {mu : V →ₗ[R] h →ₗ[R] W}
    [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu]
    (c : LinearMap.ker (dRelRB T tau mu 2)) (x y : (extOfTwoCocycle c).gHat) :
    TwistedLie.snd (⁅x, y⁆ : (extOfTwoCocycle c).gHat) =
      ⁅TwistedLie.fst x, TwistedLie.snd y⁆ -
        ⁅TwistedLie.fst y, TwistedLie.snd x⁆ +
        c.1.1.1 ![TwistedLie.fst x, TwistedLie.fst y] :=
  TwistedLie.lie_snd x y

private lemma extOfTwoCocycle_zero_snd {R : Type u} {g V h W : Type v} [CommRing R]
    [LieRing g] [LieAlgebra R g] [LieRing h] [LieAlgebra R h]
    [LieRingModule g h] [LieModule R g h] [AddCommGroup V] [Module R V]
    [LieRingModule g V] [LieModule R g V] [AddCommGroup W] [Module R W]
    [LieRingModule h W] [LieModule R h W] [LieRingModule g W] [LieModule R g W]
    [IsLieAbelian h] [LieModule.IsTrivial h W]
    {T : V →ₗ[R] g} {tau : W →ₗ[R] h} {mu : V →ₗ[R] h →ₗ[R] W}
    [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu]
    (c : LinearMap.ker (dRelRB T tau mu 2)) :
    TwistedLie.snd (0 : (extOfTwoCocycle c).gHat) = 0 := rfl

private lemma extOfTwoCocycle_trivial_lie_snd {R : Type u} {g V h W : Type v} [CommRing R]
    [LieRing g] [LieAlgebra R g] [LieRing h] [LieAlgebra R h]
    [LieRingModule g h] [LieModule R g h] [AddCommGroup V] [Module R V]
    [LieRingModule g V] [LieModule R g V] [AddCommGroup W] [Module R W]
    [LieRingModule h W] [LieModule R h W] [LieRingModule g W] [LieModule R g W]
    [IsLieAbelian h] [LieModule.IsTrivial h W] [LieModule.IsTrivial g h]
    {T : V →ₗ[R] g} {tau : W →ₗ[R] h} {mu : V →ₗ[R] h →ₗ[R] W}
    [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu]
    (c : LinearMap.ker (dRelRB T tau mu 2)) (x y : (extOfTwoCocycle c).gHat) :
    TwistedLie.snd (⁅x, y⁆ : (extOfTwoCocycle c).gHat) =
      c.1.1.1 ![TwistedLie.fst x, TwistedLie.fst y] := by
  rw [extOfTwoCocycle_lie_snd c x y, trivial_lie_zero, trivial_lie_zero, sub_self, zero_add]

private lemma heisenbergDetXY_xy (R : Type*) [CommRing R] :
    heisenbergDetXY R ![TauCeti.heisenbergX R, TauCeti.heisenbergY R] =
      (TrivialLieModule.equiv R (TauCeti.heisenberg R) R).symm 1 := by
  apply (TrivialLieModule.equiv R (TauCeti.heisenberg R) R).injective
  rw [heisenbergDetXY_apply, LinearEquiv.apply_symm_apply]
  simp

private lemma extOfTwoCocycle_heisenberg_THat_snd (R : Type*) [CommRing R]
    (m : (extOfTwoCocycle (heisenbergTwoCocycle R)).VHat) :
    TwistedLie.snd ((extOfTwoCocycle (heisenbergTwoCocycle R)).THat m) = 0 := by
  have h1 : TwistedLie.snd ((extOfTwoCocycle (heisenbergTwoCocycle R)).THat m) =
      (0 : TrivialLieModule R (TauCeti.heisenberg R) R →ₗ[R]
        TrivialLieModule R (TauCeti.heisenberg R) R) (TwistedMod.snd m) +
      (heisenbergTwoCocycle R).1.2 ![TwistedMod.fst m] := rfl
  have h2 : (heisenbergTwoCocycle R).1.2 = 0 := heisenbergTwoCocycle_snd R
  rw [h1, h2, LinearMap.zero_apply, zero_apply, add_zero]

private lemma heisenbergTwoCocycle_no_relRBSection (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ ∃ s : RelRBHom (heisenbergCentralProj R)
        (extOfTwoCocycle (heisenbergTwoCocycle R)).THat,
      (extOfTwoCocycle (heisenbergTwoCocycle R)).projHom.comp s =
        RelRBHom.id (heisenbergCentralProj R) := by
  let T := heisenbergCentralProj R
  rintro ⟨s, hs⟩
  have hpx : TwistedLie.fst (s.toLieHom (TauCeti.heisenbergX R)) =
      TauCeti.heisenbergX R := by
    have h := congrArg (fun f : RelRBHom T T ↦ f.toLieHom (TauCeti.heisenbergX R)) hs
    rw [RelRBHom.comp_toLieHom, LieHom.comp_apply, RelRBHom.id_toLieHom, LieHom.id_apply] at h
    exact h
  have hpy : TwistedLie.fst (s.toLieHom (TauCeti.heisenbergY R)) =
      TauCeti.heisenbergY R := by
    have h := congrArg (fun f : RelRBHom T T ↦ f.toLieHom (TauCeti.heisenbergY R)) hs
    rw [RelRBHom.comp_toLieHom, LieHom.comp_apply, RelRBHom.id_toLieHom, LieHom.id_apply] at h
    exact h
  have hlie := congrArg (fun z : (extOfTwoCocycle (heisenbergTwoCocycle R)).gHat ↦
      TrivialLieModule.equiv R (TauCeti.heisenberg R) R (TwistedLie.snd z))
    (s.toLieHom.map_lie (TauCeti.heisenbergX R) (TauCeti.heisenbergY R))
  rw [TauCeti.lie_heisenbergX_heisenbergY,
    extOfTwoCocycle_trivial_lie_snd (heisenbergTwoCocycle R), hpx, hpy,
    heisenbergTwoCocycle_fst_fst R, heisenbergDetXY_xy, LinearEquiv.apply_symm_apply] at hlie
  have hT := congrArg (fun z : (extOfTwoCocycle (heisenbergTwoCocycle R)).gHat ↦
      TrivialLieModule.equiv R (TauCeti.heisenberg R) R (TwistedLie.snd z))
    (s.map_apply (TauCeti.heisenbergZ R))
  rw [heisenbergCentralProj_heisenbergZ, hlie, extOfTwoCocycle_heisenberg_THat_snd R,
    map_zero] at hT
  exact zero_ne_one hT

private lemma heisenbergTwoCocycleXZ_no_lieSection (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ ∃ sg : TauCeti.heisenberg R →ₗ⁅R⁆ (extOfTwoCocycle (heisenbergTwoCocycleXZ R)).gHat,
      (extOfTwoCocycle (heisenbergTwoCocycleXZ R)).gProj.comp sg = LieHom.id := by
  rintro ⟨sg, hsg⟩
  have hpx : TwistedLie.fst (sg (TauCeti.heisenbergX R)) = TauCeti.heisenbergX R := by
    have h := congrArg (fun f : TauCeti.heisenberg R →ₗ⁅R⁆ TauCeti.heisenberg R ↦
      f (TauCeti.heisenbergX R)) hsg
    rw [LieHom.comp_apply, LieHom.id_apply] at h
    exact h
  have hpz : TwistedLie.fst (sg (TauCeti.heisenbergZ R)) = TauCeti.heisenbergZ R := by
    have h := congrArg (fun f : TauCeti.heisenberg R →ₗ⁅R⁆ TauCeti.heisenberg R ↦
      f (TauCeti.heisenbergZ R)) hsg
    rw [LieHom.comp_apply, LieHom.id_apply] at h
    exact h
  have hlie := congrArg (fun z : (extOfTwoCocycle (heisenbergTwoCocycleXZ R)).gHat ↦
      TrivialLieModule.equiv R (TauCeti.heisenberg R) R (TwistedLie.snd z))
    (sg.map_lie (TauCeti.heisenbergX R) (TauCeti.heisenbergZ R))
  rw [TauCeti.lie_heisenbergZ, map_zero, extOfTwoCocycle_zero_snd (heisenbergTwoCocycleXZ R),
    map_zero] at hlie
  change _ = TrivialLieModule.equiv R (TauCeti.heisenberg R) R
    (TwistedLie.snd (⁅sg (TauCeti.heisenbergX R), sg (TauCeti.heisenbergZ R)⁆ :
      (extOfTwoCocycle (heisenbergTwoCocycleXZ R)).gHat)) at hlie
  rw [extOfTwoCocycle_lie_snd (heisenbergTwoCocycleXZ R), hpx, hpz,
    coe_heisenbergTwoCocycleXZ] at hlie
  simp [trivial_lie_zero] at hlie

private def heisenbergTwoCocycleLieSection (R : Type*) [CommRing R] :
    TauCeti.heisenberg R →ₗ⁅R⁆ TwistedLie (heisenbergTwoCocycle R) where
  toFun u :=
    ⟨u, (TrivialLieModule.equiv R (TauCeti.heisenberg R) R).symm
      (TauCeti.heisenbergEquivFun R u 2)⟩
  map_add' _ _ := TwistedLie.ext rfl (by simp)
  map_smul' r u := TwistedLie.ext rfl (by
    change (TrivialLieModule.equiv R (TauCeti.heisenberg R) R).symm
        (TauCeti.heisenbergEquivFun R (r • u) 2) =
      r • (TrivialLieModule.equiv R (TauCeti.heisenberg R) R).symm
        (TauCeti.heisenbergEquivFun R u 2)
    rw [map_smul, Pi.smul_apply, map_smul])
  map_lie' {u v} := by
    refine TwistedLie.ext rfl ?_
    apply (TrivialLieModule.equiv R (TauCeti.heisenberg R) R).injective
    change TauCeti.heisenbergEquivFun R ⁅u, v⁆ 2 =
      TrivialLieModule.equiv R (TauCeti.heisenberg R) R
        (⁅u, _⁆ - ⁅v, _⁆ + (heisenbergTwoCocycle R).1.1.1 ![u, v])
    rw [heisenbergTwoCocycle_fst_fst]
    simp [heisenbergEquivFun_lie_two, trivial_lie_zero, mul_comm]

private def zeroRelRBSection {R : Type u} {g V h W : Type v} [CommRing R]
    [LieRing g] [LieAlgebra R g] [LieRing h] [LieAlgebra R h]
    [LieRingModule g h] [LieModule R g h] [AddCommGroup V] [Module R V]
    [LieRingModule g V] [LieModule R g V] [AddCommGroup W] [Module R W]
    [LieRingModule g W] [LieModule R g W] [LieRingModule h W] [LieModule R h W]
    [IsLieAbelian h] [LieModule.IsTrivial h W]
    (T : V →ₗ[R] g) (tau : W →ₗ[R] h) (mu : V →ₗ[R] h →ₗ[R] W)
    [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu] :
    RelRBHom T (extOfTwoCocycle (0 : LinearMap.ker (dRelRB T tau mu 2))).THat where
  toLieHom :=
    { toFun x := (⟨x, 0⟩ : TwistedLie (0 : LinearMap.ker (dRelRB T tau mu 2)))
      map_add' _ _ := TwistedLie.ext rfl (add_zero 0).symm
      map_smul' r _ := TwistedLie.ext rfl (smul_zero r).symm
      map_lie' {x y} := TwistedLie.ext rfl (by
        change (0 : h) =
          ⁅(⟨x, 0⟩ : TwistedLie (0 : LinearMap.ker (dRelRB T tau mu 2))),
            (⟨y, 0⟩ : TwistedLie (0 : LinearMap.ker (dRelRB T tau mu 2)))⁆.snd
        rw [TwistedLie.lie_snd, lie_zero, lie_zero, sub_self, zero_add,
          ZeroMemClass.coe_zero, Prod.fst_zero, Prod.fst_zero, zero_apply]) }
  toLinearMap :=
    { toFun u := (⟨u, 0⟩ : TwistedMod (0 : LinearMap.ker (dRelRB T tau mu 2)))
      map_add' _ _ := TwistedMod.ext rfl (add_zero 0).symm
      map_smul' r _ := TwistedMod.ext rfl (smul_zero r).symm }
  comp_eq := LinearMap.ext fun u ↦ TwistedLie.ext rfl (by
    change (twistedOp (0 : LinearMap.ker (dRelRB T tau mu 2)) ⟨u, 0⟩).snd = 0
    rw [twistedOp_snd, map_zero, ZeroMemClass.coe_zero, Prod.snd_zero, zero_apply, add_zero])
  map_lie' x u := TwistedMod.ext rfl (by
    change (0 : W) =
      ⁅(⟨x, 0⟩ : TwistedLie (0 : LinearMap.ker (dRelRB T tau mu 2))),
        (⟨u, 0⟩ : TwistedMod (0 : LinearMap.ker (dRelRB T tau mu 2)))⁆.snd
    rw [TwistedMod.lie_snd, lie_zero, map_zero, sub_self, zero_add,
      ZeroMemClass.coe_zero, Prod.fst_zero, Prod.snd_zero, zero_apply, LinearMap.zero_apply])

/-- The abelian extension `E := extOfTwoCocycle (heisenbergTwoCocycle R)` is abelian, induces
`μ`, splits as a Lie algebra extension yet admits no relative Rota--Baxter homomorphism section
(hence is not equivalent to the trivial extension `E₀`), and witnesses nontriviality of
`Quotient (splitAbelianExtSetoid ...)`, `Quotient (abelianExtSetoid ...)`, and their images in
`cohomology ... 2`. -/
theorem heisenbergAbelianExt_nontrivial (R : Type*) [CommRing R] [Nontrivial R] :
    let T := heisenbergCentralProj R
    let W := TrivialLieModule R (TauCeti.heisenberg R) R
    let τ : W →ₗ[R] W := 0
    let μ := LieModule.toEnd R (TauCeti.heisenberg R) W
    let E := extOfTwoCocycle (heisenbergTwoCocycle R)
    let E₀ := extOfTwoCocycle (0 : LinearMap.ker (dRelRB T τ μ 2))
    let _ : Module.Projective R (TauCeti.heisenberg R) :=
      Module.Projective.of_basis (TauCeti.heisenbergBasis R)
    E.IsAbelian ∧ E.InducesRep μ ∧
      (extOfTwoCocycleSection (heisenbergTwoCocycle R)).twoCochain =
        (heisenbergTwoCocycle R).1 ∧
      (∃ sg : TauCeti.heisenberg R →ₗ⁅R⁆ E.gHat, E.gProj.comp sg = LieHom.id) ∧
      (¬ ∃ s : RelRBHom T E.THat, E.projHom.comp s = RelRBHom.id T) ∧
      ¬ Nonempty (RelRBExtEquiv E E₀) ∧
      (∃ q : Quotient (splitAbelianExtSetoid T τ μ),
        splitAbelianExtEquivSecondCohomology T τ μ q ≠ 0) ∧
      (∃ q : Quotient (abelianExtSetoid T τ μ),
        abelianExtEquivSecondCohomology T τ μ q ≠ 0) ∧
      Nontrivial (Quotient (splitAbelianExtSetoid T τ μ)) ∧
      Nontrivial (Quotient (abelianExtSetoid T τ μ)) := by
  let T := heisenbergCentralProj R
  let W := TrivialLieModule R (TauCeti.heisenberg R) R
  let τ : W →ₗ[R] W := 0
  let μ := LieModule.toEnd R (TauCeti.heisenberg R) W
  let E := extOfTwoCocycle (heisenbergTwoCocycle R)
  let E₀ := extOfTwoCocycle (0 : LinearMap.ker (dRelRB T τ μ 2))
  let _ : Module.Projective R (TauCeti.heisenberg R) :=
    Module.Projective.of_basis (TauCeti.heisenbergBasis R)
  have hno := heisenbergTwoCocycle_no_relRBSection R
  let s₀ := zeroRelRBSection T τ μ
  have hs₀ : E₀.projHom.comp s₀ = RelRBHom.id T := by
    refine RelRBHom.ext (LieHom.ext fun x ↦ ?_) (LinearMap.ext fun u ↦ ?_)
    · rw [RelRBHom.comp_toLieHom, LieHom.comp_apply, RelRBHom.id_toLieHom]; rfl
    · rw [RelRBHom.comp_toLinearMap, LinearMap.comp_apply, RelRBHom.id_toLinearMap]; rfl
  have hneExt : ¬ Nonempty (RelRBExtEquiv E E₀) := by
    rintro ⟨e⟩
    refine hno ⟨e.equiv.symm.toRelRBHom.comp s₀, ?_⟩
    rw [← e.proj_comp, RelRBHom.comp_assoc, ← RelRBHom.comp_assoc e.equiv.toRelRBHom,
      RelRBEquiv.toRelRBHom_comp_symm, RelRBHom.id_comp, hs₀]
  have hnt : Nontrivial (cohomology T τ μ 2) := nontrivial_cohomology_two_heisenberg R
  obtain ⟨cls, hcls⟩ := exists_ne (0 : cohomology T τ μ 2)
  refine ⟨extOfTwoCocycle_isAbelian _, extOfTwoCocycle_inducesRep _,
    extOfTwoCocycleSection_twoCochain _,
    ⟨heisenbergTwoCocycleLieSection R, LieHom.ext fun _ ↦ rfl⟩,
    hno, hneExt,
    ⟨(splitAbelianExtEquivSecondCohomology T τ μ).symm cls, ?_⟩,
    ⟨(abelianExtEquivSecondCohomology T τ μ).symm cls, ?_⟩,
    (splitAbelianExtEquivSecondCohomology T τ μ).symm.injective.nontrivial,
    (abelianExtEquivSecondCohomology T τ μ).symm.injective.nontrivial⟩
  · change splitAbelianExtEquivSecondCohomology T τ μ
      ((splitAbelianExtEquivSecondCohomology T τ μ).symm cls) ≠ 0
    rw [Equiv.apply_symm_apply]; exact hcls
  · change abelianExtEquivSecondCohomology T τ μ
      ((abelianExtEquivSecondCohomology T τ μ).symm cls) ≠ 0
    rw [Equiv.apply_symm_apply]; exact hcls

private lemma no_lieSection_of_equiv {R : Type u} {g V h W : Type v} [CommRing R]
    [LieRing g] [LieAlgebra R g] [AddCommGroup V] [Module R V]
    [LieRingModule g V] [LieModule R g V] [LieRing h] [LieAlgebra R h]
    [AddCommGroup W] [Module R W] [LieRingModule h W] [LieModule R h W]
    {T : V →ₗ[R] g} {tau : W →ₗ[R] h} {E₁ E₂ : RelRBExtension T tau}
    (hno : ¬ ∃ sg : g →ₗ⁅R⁆ E₁.gHat, E₁.gProj.comp sg = LieHom.id)
    (hsec : ∃ sg : g →ₗ⁅R⁆ E₂.gHat, E₂.gProj.comp sg = LieHom.id) :
    ¬ Nonempty (RelRBExtEquiv E₁ E₂) := by
  rintro ⟨e⟩
  obtain ⟨sg, hsg⟩ := hsec
  refine hno ⟨e.equiv.toLieEquiv.symm.toLieHom.comp sg, LieHom.ext fun x ↦ ?_⟩
  rw [LieHom.comp_apply, LieHom.comp_apply]
  change E₁.gProj (e.equiv.toLieEquiv.symm (sg x)) = x
  rw [← e.gProj_equiv, LieEquiv.apply_symm_apply, ← LieHom.comp_apply, hsg, LieHom.id_apply]

/-- The abelian extension `E₂ := extOfTwoCocycle (heisenbergTwoCocycleXZ R)` admits NO Lie
algebra homomorphism section `sg : heisenberg R →ₗ⁅R⁆ E₂.gHat` and is non-equivalent to both
the trivial extension `E₀` and `extOfTwoCocycle (heisenbergTwoCocycle R)`. -/
theorem heisenbergAbelianExtXZ_no_lieSection (R : Type*) [CommRing R] [Nontrivial R] :
    let T := heisenbergCentralProj R
    let W := TrivialLieModule R (TauCeti.heisenberg R) R
    let τ : W →ₗ[R] W := 0
    let μ := LieModule.toEnd R (TauCeti.heisenberg R) W
    let E := extOfTwoCocycle (heisenbergTwoCocycle R)
    let E₀ := extOfTwoCocycle (0 : LinearMap.ker (dRelRB T τ μ 2))
    let E₂ := extOfTwoCocycle (heisenbergTwoCocycleXZ R)
    (heisenbergTwoCocycleXZ R : relRBCochain R (TauCeti.heisenberg R) (TauCeti.heisenberg R)
        W W 2) ∉ LinearMap.range (dRelRB T τ μ 1) ∧
      (¬ ∃ sg : TauCeti.heisenberg R →ₗ⁅R⁆ E₂.gHat, E₂.gProj.comp sg = LieHom.id) ∧
      ¬ Nonempty (RelRBExtEquiv E₂ E₀) ∧
      ¬ Nonempty (RelRBExtEquiv E₂ E) := by
  intro T W τ μ E E₀ E₂
  have hno := heisenbergTwoCocycleXZ_no_lieSection R
  exact ⟨heisenbergTwoCocycleXZ_notMem_range R, hno,
    no_lieSection_of_equiv hno ⟨(zeroRelRBSection T τ μ).toLieHom, LieHom.ext fun _ ↦ rfl⟩,
    no_lieSection_of_equiv hno ⟨heisenbergTwoCocycleLieSection R, LieHom.ext fun _ ↦ rfl⟩⟩

end AbelianExtWitness

end HeisenbergTwoCohomology

/-! ### 4. Skeletal Non-Strict Relative Rota--Baxter Lie 2-Algebra and `H^3` -/

section LieTwoAndThreeCohomology

private lemma heisenberg_l3_proj (R : Type*) [CommRing R]
    (v₁ v₂ v₃ : TauCeti.heisenberg R) :
    (LieAlgebra.heisenbergSkeletal R).l3
      ![heisenbergCentralProj R v₁, heisenbergCentralProj R v₂,
        heisenbergCentralProj R v₃] = 0 := by
  let z := TauCeti.heisenbergZ R
  let a₁ := TauCeti.heisenbergEquivFun R v₁ 2
  let a₂ := TauCeti.heisenbergEquivFun R v₂ 2
  let a₃ := TauCeti.heisenbergEquivFun R v₃ 2
  have h1 : ![a₁ • z, a₂ • z, a₃ • z] =
      Function.update ![z, a₂ • z, a₃ • z] 0 (a₁ • z) := by
    ext i; fin_cases i <;> rfl
  have h1' : ![z, a₂ • z, a₃ • z] = Function.update ![z, a₂ • z, a₃ • z] 0 z := by
    ext i; fin_cases i <;> rfl
  have h2 : ![z, a₂ • z, a₃ • z] = Function.update ![z, z, a₃ • z] 1 (a₂ • z) := by
    ext i; fin_cases i <;> rfl
  have h2' : ![z, z, a₃ • z] = Function.update ![z, z, a₃ • z] 1 z := by
    ext i; fin_cases i <;> rfl
  change (LieAlgebra.heisenbergSkeletal R).l3 ![a₁ • z, a₂ • z, a₃ • z] = 0
  rw [h1, (LieAlgebra.heisenbergSkeletal R).l3.map_update_smul, ← h1',
    h2, (LieAlgebra.heisenbergSkeletal R).l3.map_update_smul, ← h2']
  have h01 : (LieAlgebra.heisenbergSkeletal R).l3 ![z, z, a₃ • z] = 0 :=
    (LieAlgebra.heisenbergSkeletal R).l3.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  rw [h01, smul_zero, smul_zero]

/-- Concrete relative Rota--Baxter operator `(heisenbergCentralProj R, 0, 0)` on the skeletal
non-strict Lie 2-algebra `LieAlgebra.heisenbergSkeletal R` with respect to `adjointRep`. -/
def heisenbergSkeletalRelRBOp (R : Type*) [CommRing R] :
    RelRBOpLieTwo (LieAlgebra.heisenbergSkeletal R)
      (LieAlgebra.heisenbergSkeletal R).adjointRep where
  T0 := heisenbergCentralProj R
  T1 := 0
  T2 := 0
  chain_comm := by ext x; simp [LieTwoAlgebra.d_apply_of_isSkeletal]
  op_zero u v := by
    change heisenbergCentralProj R
      (⁅heisenbergCentralProj R u, v⁆ - ⁅heisenbergCentralProj R v, u⁆) -
      ⁅heisenbergCentralProj R u, heisenbergCentralProj R v⁆ =
      (LieAlgebra.heisenbergSkeletal R).d _
    simp [LieTwoAlgebra.d_apply_of_isSkeletal]
  op_mixed ξ v := by
    change (0 : R →ₗ[R] R) _ - _ = 0
    simp
  op_three v₁ v₂ v₃ := by
    simp only [zero_apply, LinearMap.zero_apply, map_zero, add_zero, zero_add]
    exact heisenberg_l3_proj R v₁ v₂ v₃

@[simp] theorem heisenbergSkeletalRelRBOp_T0 {R : Type*} [CommRing R] :
    (heisenbergSkeletalRelRBOp R).T0 = heisenbergCentralProj R := by rfl

@[simp] theorem heisenbergSkeletalRelRBOp_T1 {R : Type*} [CommRing R] :
    (heisenbergSkeletalRelRBOp R).T1 = 0 := by rfl

@[simp] theorem heisenbergSkeletalRelRBOp_T2 {R : Type*} [CommRing R] :
    (heisenbergSkeletalRelRBOp R).T2 = 0 := by rfl

/-- Over any nontrivial commutative ring `R`, `heisenbergSkeletalRelRBOp R` is nonzero and the
underlying Lie 2-algebra is skeletal and non-strict. -/
theorem heisenbergSkeletalRelRBOp_nontrivial (R : Type*) [CommRing R] [Nontrivial R] :
    (heisenbergSkeletalRelRBOp R).T0 ≠ 0 ∧
      heisenbergSkeletalRelRBOp R ≠ 0 ∧
      (LieAlgebra.heisenbergSkeletal R).IsSkeletal ∧
      ¬ (LieAlgebra.heisenbergSkeletal R).IsStrict := by
  refine ⟨heisenbergCentralProj_ne_zero R, fun h ↦ ?_, inferInstance,
    LieAlgebra.not_isStrict_heisenbergSkeletal R⟩
  have h0 := congrArg RelRBOpLieTwo.T0 h
  simp only [RelRBOpLieTwo.zero_T0, heisenbergSkeletalRelRBOp_T0] at h0
  exact heisenbergCentralProj_ne_zero R h0

private lemma skeletalThreeCocycle_heisenberg_apply_xyz (R : Type*) [CommRing R] :
    (skeletalThreeCocycle (heisenbergSkeletalRelRBOp R)).1.1.1
      ![(LieTwoAlgebra.ofSkeletalZero (LieAlgebra.heisenbergSkeletal R)).symm
          (TauCeti.heisenbergX R),
        (LieTwoAlgebra.ofSkeletalZero (LieAlgebra.heisenbergSkeletal R)).symm
          (TauCeti.heisenbergY R),
        (LieTwoAlgebra.ofSkeletalZero (LieAlgebra.heisenbergSkeletal R)).symm
          (TauCeti.heisenbergZ R)] =
      (LieTwoAlgebra.ofSkeletalOne (LieAlgebra.heisenbergSkeletal R)).symm 1 := by
  rw [coe_skeletalThreeCocycle, skeletalThreeCochain_fst_fst]
  exact LieAlgebra.heisenbergSkeletal_l3_apply_xyz R

private lemma skeletal_heisenberg_l21_zero (R : Type*) [CommRing R]
    (x : LieTwoAlgebra.SkeletalZero (LieAlgebra.heisenbergSkeletal R))
    (α : LieTwoAlgebra.SkeletalOne (LieAlgebra.heisenbergSkeletal R)) :
    ⁅x, α⁆ = 0 := by
  rw [LieTwoAlgebra.skeletalOne_bracket]
  have hl21 : (LieAlgebra.heisenbergSkeletal R).l21 = 0 := rfl
  rw [hl21, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

private lemma skeletal_heisenberg_l20_xyz (R : Type*) [CommRing R] :
    ⁅(LieTwoAlgebra.ofSkeletalZero (LieAlgebra.heisenbergSkeletal R)).symm
        (TauCeti.heisenbergX R),
      (LieTwoAlgebra.ofSkeletalZero (LieAlgebra.heisenbergSkeletal R)).symm
        (TauCeti.heisenbergY R)⁆ =
      (LieTwoAlgebra.ofSkeletalZero (LieAlgebra.heisenbergSkeletal R)).symm
        (TauCeti.heisenbergZ R) ∧
    ⁅(LieTwoAlgebra.ofSkeletalZero (LieAlgebra.heisenbergSkeletal R)).symm
        (TauCeti.heisenbergX R),
      (LieTwoAlgebra.ofSkeletalZero (LieAlgebra.heisenbergSkeletal R)).symm
        (TauCeti.heisenbergZ R)⁆ = 0 ∧
    ⁅(LieTwoAlgebra.ofSkeletalZero (LieAlgebra.heisenbergSkeletal R)).symm
        (TauCeti.heisenbergY R),
      (LieTwoAlgebra.ofSkeletalZero (LieAlgebra.heisenbergSkeletal R)).symm
        (TauCeti.heisenbergZ R)⁆ = 0 := by
  have hl20 (a b : TauCeti.heisenberg R) :
      (LieAlgebra.heisenbergSkeletal R).l20 a b = ⁅a, b⁆ := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [LieTwoAlgebra.skeletalZero_bracket, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, hl20, TauCeti.lie_heisenbergX_heisenbergY]
  · rw [LieTwoAlgebra.skeletalZero_bracket, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, hl20, TauCeti.lie_heisenbergZ, map_zero]
  · rw [LieTwoAlgebra.skeletalZero_bracket, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, hl20, TauCeti.lie_heisenbergZ, map_zero]

private lemma dRelRB_two_fst_fst_apply_zero_l21 {R g V h W : Type*} [CommRing R]
    [LieRing g] [LieAlgebra R g] [AddCommGroup h] [Module R h]
    [LieRingModule g h] [LieModule R g h] [AddCommGroup V] [Module R V]
    [LieRingModule g V] [LieModule R g V] [AddCommGroup W] [Module R W]
    [LieRingModule g W] [LieModule R g W]
    {T : V →ₗ[R] g} {tau : W →ₗ[R] h} {mu : V →ₗ[R] h →ₗ[R] W}
    [IsRelRotaBaxterOp T] [IsRelRotaBaxterRep T tau mu]
    (hl21 : ∀ (a : g) (α : h), ⁅a, α⁆ = 0)
    (b : relRBCochain R g V h W 2) {x y z : g}
    (hxy : ⁅x, y⁆ = z) (hxz : ⁅x, z⁆ = 0) (hyz : ⁅y, z⁆ = 0) :
    (dRelRB T tau mu 2 b).1.1 ![x, y, z] = 0 := by
  rw [dRelRB_two_fst_fst_apply, hl21, hl21, hl21, hxy, hxz, hyz]
  have hzz : b.1.1 ![z, z] = 0 := b.1.1.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  have hb0y : b.1.1 ![0, y] = 0 := b.1.1.map_coord_zero 0 rfl
  have hb0x : b.1.1 ![0, x] = 0 := b.1.1.map_coord_zero 0 rfl
  rw [hzz, hb0y, hb0x]
  simp

private lemma skeletalThreeCocycle_heisenberg_notMem_range (R : Type*) [CommRing R]
    [Nontrivial R] :
    (skeletalThreeCocycle (heisenbergSkeletalRelRBOp R) :
      relRBCochain R (LieTwoAlgebra.SkeletalZero (LieAlgebra.heisenbergSkeletal R))
        (SkeletalRepV0 (LieAlgebra.heisenbergSkeletal R).adjointRep)
        (LieTwoAlgebra.SkeletalOne (LieAlgebra.heisenbergSkeletal R))
        (SkeletalRepV1 (LieAlgebra.heisenbergSkeletal R).adjointRep) 3) ∉
      LinearMap.range (dRelRB (skeletalT0 (heisenbergSkeletalRelRBOp R))
        (skeletalT1 (heisenbergSkeletalRelRBOp R))
        (skeletalMu (LieAlgebra.heisenbergSkeletal R).adjointRep) 2) := by
  rintro ⟨b, hb⟩
  have hxyz := congrArg (fun p ↦ p.1.1
    ![(LieTwoAlgebra.ofSkeletalZero (LieAlgebra.heisenbergSkeletal R)).symm
        (TauCeti.heisenbergX R),
      (LieTwoAlgebra.ofSkeletalZero (LieAlgebra.heisenbergSkeletal R)).symm
        (TauCeti.heisenbergY R),
      (LieTwoAlgebra.ofSkeletalZero (LieAlgebra.heisenbergSkeletal R)).symm
        (TauCeti.heisenbergZ R)]) hb
  obtain ⟨hxy, hxz, hyz⟩ := skeletal_heisenberg_l20_xyz R
  rw [dRelRB_two_fst_fst_apply_zero_l21 (skeletal_heisenberg_l21_zero R) b hxy hxz hyz,
    skeletalThreeCocycle_heisenberg_apply_xyz R] at hxyz
  have h1 := congrArg (LieTwoAlgebra.ofSkeletalOne (LieAlgebra.heisenbergSkeletal R)) hxyz
  rw [map_zero, LinearEquiv.apply_symm_apply] at h1
  exact zero_ne_one h1

/-- Over any nontrivial commutative ring `R`, `skeletalThreeCocycle (heisenbergSkeletalRelRBOp R)`
is not a coboundary, witnessing `Nontrivial (cohomology ... 3)`. -/
theorem nontrivial_cohomology_three_heisenbergSkeletal (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial (cohomology (skeletalT0 (heisenbergSkeletalRelRBOp R))
      (skeletalT1 (heisenbergSkeletalRelRBOp R))
      (skeletalMu (LieAlgebra.heisenbergSkeletal R).adjointRep) 3) := by
  change Nontrivial (cohomology (skeletalT0 (heisenbergSkeletalRelRBOp R))
    (skeletalT1 (heisenbergSkeletalRelRBOp R))
    (skeletalMu (LieAlgebra.heisenbergSkeletal R).adjointRep) (2 + 1))
  exact nontrivial_cohomology_of_exists (skeletalT0 (heisenbergSkeletalRelRBOp R))
    (skeletalT1 (heisenbergSkeletalRelRBOp R))
    (skeletalMu (LieAlgebra.heisenbergSkeletal R).adjointRep) (n := 2)
    (skeletalThreeCocycle (heisenbergSkeletalRelRBOp R)).1
    (LinearMap.mem_ker.mp (skeletalThreeCocycle (heisenbergSkeletalRelRBOp R)).2)
    (skeletalThreeCocycle_heisenberg_notMem_range R)

/-- `skeletalThreeCocycle (heisenbergSkeletalRelRBOp R)` inhabits `SkeletalRelRBFiber` via
`SkeletalRelRBFiber.ofThreeCocycle` and witnesses nontriviality of both the skeletal fiber and its
`skeletalRelRBLieTwoEquivThreeCocycle` image. -/
theorem heisenbergSkeletal_skeletalRelRBFiber_nontrivial (R : Type*) [CommRing R] [Nontrivial R] :
    let G := LieAlgebra.heisenbergSkeletal R
    let Θ := heisenbergSkeletalRelRBOp R
    Nontrivial (SkeletalRelRBFiber (skeletalT0 Θ) (skeletalT1 Θ) (skeletalMu G.adjointRep)) ∧
      ∃ S : SkeletalRelRBFiber (skeletalT0 Θ) (skeletalT1 Θ) (skeletalMu G.adjointRep),
        (skeletalRelRBLieTwoEquivThreeCocycle (skeletalT0 Θ) (skeletalT1 Θ)
          (skeletalMu G.adjointRep) S :
          relRBCochain R (LieTwoAlgebra.SkeletalZero G) (SkeletalRepV0 G.adjointRep)
            (LieTwoAlgebra.SkeletalOne G) (SkeletalRepV1 G.adjointRep) 3) ≠ 0 := by
  let G := LieAlgebra.heisenbergSkeletal R
  let Θ := heisenbergSkeletalRelRBOp R
  let x' : LieTwoAlgebra.SkeletalZero G :=
    (LieTwoAlgebra.ofSkeletalZero G).symm (TauCeti.heisenbergX R)
  let y' : LieTwoAlgebra.SkeletalZero G :=
    (LieTwoAlgebra.ofSkeletalZero G).symm (TauCeti.heisenbergY R)
  let z' : LieTwoAlgebra.SkeletalZero G :=
    (LieTwoAlgebra.ofSkeletalZero G).symm (TauCeti.heisenbergZ R)
  let S := SkeletalRelRBFiber.ofThreeCocycle (skeletalThreeCocycle Θ)
  have hs1 : S.G.l3 = (skeletalThreeCocycle Θ).1.1.1 :=
    SkeletalRelRBFiber.ofThreeCocycle_l3 (skeletalThreeCocycle Θ)
  have hne : S ≠ SkeletalRelRBFiber.ofThreeCocycle 0 := fun h ↦ by
    have hl3 := congrArg (fun D : SkeletalRelRBFiber (skeletalT0 Θ) (skeletalT1 Θ)
        (skeletalMu G.adjointRep) ↦ D.G.l3 ![x', y', z']) h
    have hs0 : (SkeletalRelRBFiber.ofThreeCocycle
        (0 : LinearMap.ker (dRelRB (skeletalT0 Θ) (skeletalT1 Θ)
          (skeletalMu G.adjointRep) 3))).G.l3 = 0 :=
      SkeletalRelRBFiber.ofThreeCocycle_l3 0
    rw [hs1, hs0, zero_apply, skeletalThreeCocycle_heisenberg_apply_xyz R] at hl3
    have h1 := congrArg (LieTwoAlgebra.ofSkeletalOne G) hl3
    rw [LinearEquiv.apply_symm_apply, map_zero] at h1
    exact one_ne_zero h1
  have him : (skeletalRelRBLieTwoEquivThreeCocycle (skeletalT0 Θ) (skeletalT1 Θ)
      (skeletalMu G.adjointRep) S :
      relRBCochain R (LieTwoAlgebra.SkeletalZero G) (SkeletalRepV0 G.adjointRep)
        (LieTwoAlgebra.SkeletalOne G) (SkeletalRepV1 G.adjointRep) 3) ≠ 0 := by
    intro h0
    have hl3 := congrArg (fun p ↦ p.1.1 ![x', y', z']) h0
    rw [coe_skeletalRelRBLieTwoEquivThreeCocycle_apply] at hl3
    change S.G.l3 ![x', y', z'] = 0 at hl3
    rw [hs1, skeletalThreeCocycle_heisenberg_apply_xyz R] at hl3
    have h1 := congrArg (LieTwoAlgebra.ofSkeletalOne G) hl3
    rw [LinearEquiv.apply_symm_apply, map_zero] at h1
    exact one_ne_zero h1
  exact ⟨⟨⟨S, SkeletalRelRBFiber.ofThreeCocycle 0, hne⟩⟩, ⟨S, him⟩⟩

/-- `heisenbergThreeForm R` lifts to a non-coboundary 3-cocycle in
`rbCohomology (heisenbergCentralProj R) 0 3` over any nontrivial commutative ring `R`. -/
theorem nontrivial_rbCohomology_three_heisenberg (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial (rbCohomology (heisenbergCentralProj R)
      (0 : TrivialLieModule R (TauCeti.heisenberg R) R →ₗ[R]
        TrivialLieModule R (TauCeti.heisenberg R) R) 3) := by
  let T := heisenbergCentralProj R
  let W := TrivialLieModule R (TauCeti.heisenberg R) R
  let τ : W →ₗ[R] W := 0
  let c : rbCochain R (TauCeti.heisenberg R) W 3 := (LieAlgebra.heisenbergThreeForm R, 0)
  have hc : c ∈ LinearMap.ker (dRB T τ 3) := by
    rw [LinearMap.mem_ker, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
    refine ⟨?_, ?_⟩
    · rw [dRB_succ_fst]
      exact LinearMap.mem_ker.mp (LieAlgebra.heisenbergThreeForm_mem_ker_ce_d R)
    · ext v
      rw [show v = ![v 0, v 1, v 2] from funext fun i ↦ by fin_cases i <;> rfl,
        dRB_three_snd_apply]
      simp only [c, τ, zero_apply, LinearMap.zero_apply, trivial_lie_zero,
        sub_zero, add_zero, zero_sub]
      apply neg_eq_zero.mpr
      apply (TrivialLieModule.equiv R (TauCeti.heisenberg R) R).injective
      rw [map_zero]
      exact heisenberg_l3_proj R (v 0) (v 1) (v 2)
  refine nontrivial_rbCohomology_of_exists T τ c (LinearMap.mem_ker.mp hc) fun ⟨b, hb⟩ ↦ ?_
  have hxyz := congrArg (fun p ↦ TrivialLieModule.equiv R (TauCeti.heisenberg R) R
    (p.1 ![TauCeti.heisenbergX R, TauCeti.heisenbergY R, TauCeti.heisenbergZ R])) hb
  rw [dRB_two_fst_apply] at hxyz
  have hzz : b.1 ![TauCeti.heisenbergZ R, TauCeti.heisenbergZ R] = 0 :=
    b.1.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  have hb0y : b.1 ![0, TauCeti.heisenbergY R] = 0 := b.1.map_coord_zero 0 rfl
  have hb0x : b.1 ![0, TauCeti.heisenbergX R] = 0 := b.1.map_coord_zero 0 rfl
  simp only [c, trivial_lie_zero, TauCeti.lie_heisenbergX_heisenbergY,
    TauCeti.lie_heisenbergZ, hzz, hb0y, hb0x, sub_zero, add_zero, map_zero] at hxyz
  rw [LieAlgebra.heisenbergThreeForm_apply_xyz R] at hxyz
  exact zero_ne_one hxyz

end LieTwoAndThreeCohomology

/-! ### 5. Associative Left Rota--Baxter Module Witness -/

section AssociativeModuleWitness

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Over any commutative ring `R`, `RotaBaxter.lowerToUpperMatrixEnd R` acting on
`Matrix (Fin 2) (Fin 2) R` as a left associative module induces a Rota--Baxter Lie representation
via `isLieRotaBaxterRep_of_leftRotaBaxterModule`. -/
theorem lowerToUpperMatrixEnd_associative_isLieRotaBaxterRep (R : Type*) [CommRing R] :
    @IsLieRotaBaxterRep R (Matrix (Fin 2) (Fin 2) R) (Matrix (Fin 2) (Fin 2) R) _
      LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra _ _
      LieRingModule.ofAssociativeModule LieModule.ofAssociativeModule
      (RotaBaxter.lowerToUpperMatrixEnd R) (RotaBaxter.lowerToUpperMatrixEnd R) := by
  refine isLieRotaBaxterRep_of_leftRotaBaxterModule
    (R := R) (A := Matrix (Fin 2) (Fin 2) R) (M := Matrix (Fin 2) (Fin 2) R)
    (RotaBaxter.lowerToUpperMatrixEnd R) (RotaBaxter.lowerToUpperMatrixEnd R) fun a m ↦ ?_
  have h := (RotaBaxter.instIsRotaBaxterOpLowerToUpperMatrixEnd (R := R)).map_mul_rotaBaxter a m
  simpa [zero_smul, add_zero, add_comm] using h

/-- The associative left-module action `a • m = a * m` satisfies `E₁₀ • T E₁₀ = E₁₁ ≠ 0`,
confirming nontriviality and distinguishing it from the commutator action. -/
theorem lowerToUpperMatrixEnd_associative_action_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    @Bracket.bracket (Matrix (Fin 2) (Fin 2) R) (Matrix (Fin 2) (Fin 2) R)
        (@LieRingModule.toBracket _ _ _ _ LieRingModule.ofAssociativeModule)
        (matE10 R) (RotaBaxter.lowerToUpperMatrixEnd R (matE10 R)) 0 0 = 0 ∧
      @Bracket.bracket (Matrix (Fin 2) (Fin 2) R) (Matrix (Fin 2) (Fin 2) R)
        (@LieRingModule.toBracket _ _ _ _ LieRingModule.ofAssociativeModule)
        (matE10 R) (RotaBaxter.lowerToUpperMatrixEnd R (matE10 R)) 1 1 = 1 ∧
      @Bracket.bracket (Matrix (Fin 2) (Fin 2) R) (Matrix (Fin 2) (Fin 2) R)
        (@LieRingModule.toBracket _ _ _ _ LieRingModule.ofAssociativeModule)
        (matE10 R) (RotaBaxter.lowerToUpperMatrixEnd R (matE10 R)) ≠ 0 := by
  have hval :
      @Bracket.bracket (Matrix (Fin 2) (Fin 2) R) (Matrix (Fin 2) (Fin 2) R)
        (@LieRingModule.toBracket _ _ _ _ LieRingModule.ofAssociativeModule)
        (matE10 R) (RotaBaxter.lowerToUpperMatrixEnd R (matE10 R)) =
        Matrix.of ![![0, 0], ![0, 1]] := by
    rw [lowerToUpperMatrixEnd_matE10]
    change matE10 R * matE01 R = Matrix.of ![![0, 0], ![0, 1]]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨by rw [hval]; rfl, by rw [hval]; rfl, fun h ↦ ?_⟩
  have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 1 1) h
  rw [hval] at h1
  exact one_ne_zero h1

end AssociativeModuleWitness

/-! ### 6. Rota--Baxter Abelian Extension and Lie 2-Algebra Specialization Witnesses -/

section RotaBaxterApplicationsWitness

open scoped TrivialLieAbelian

/-- On `TauCeti.heisenberg R` with central projection `T` and trivial `(R, 0)` module,
`rbExtOfTwoCocycle` gives an abelian Rota--Baxter Lie extension non-equivalent to the trivial
extension and witnesses nontriviality of both `splitRBLieAbelianExtEquivSecondCohomology` and
`rbAbelianExtEquivSecondCohomology`. -/
theorem heisenbergRBLieAbelianExt_nontrivial (R : Type*) [CommRing R] [Nontrivial R] :
    let T := heisenbergCentralProj R
    let W := TrivialLieModule R (TauCeti.heisenberg R) R
    let τ : W →ₗ[R] W := 0
    let c : LinearMap.ker (dRB T τ 2) :=
      ⟨(heisenbergDetXY R, 0), LinearMap.mem_ker.mp (heisenbergDetXY_mem_ker_dRB R)⟩
    let E := rbExtOfTwoCocycle T τ c
    let E₀ := rbExtOfTwoCocycle T τ 0
    let _ : Module.Projective R (TauCeti.heisenberg R) :=
      Module.Projective.of_basis (TauCeti.heisenbergBasis R)
    E.InducesRep ∧ ¬ Nonempty (RBLieExtEquiv E E₀) ∧
      (∃ q : Quotient (splitRBLieAbelianExtSetoid T τ),
        splitRBLieAbelianExtEquivSecondCohomology T τ q ≠ 0) ∧
      (∃ q : Quotient (rbAbelianExtSetoid T τ),
        rbAbelianExtEquivSecondCohomology T τ q ≠ 0) ∧
      Nontrivial (Quotient (splitRBLieAbelianExtSetoid T τ)) ∧
      Nontrivial (Quotient (rbAbelianExtSetoid T τ)) := by
  let T := heisenbergCentralProj R
  let W := TrivialLieModule R (TauCeti.heisenberg R) R
  let τ : W →ₗ[R] W := 0
  let c : LinearMap.ker (dRB T τ 2) :=
    ⟨(heisenbergDetXY R, 0), LinearMap.mem_ker.mp (heisenbergDetXY_mem_ker_dRB R)⟩
  let E := rbExtOfTwoCocycle T τ c
  let E₀ := rbExtOfTwoCocycle T τ 0
  let _ : Module.Projective R (TauCeti.heisenberg R) :=
    Module.Projective.of_basis (TauCeti.heisenbergBasis R)
  have hne : ¬ Nonempty (RBLieExtEquiv E E₀) := by
    rintro ⟨e⟩
    have hsub := RBLieSection.twoCochain_sub_eq_dRB
      (e.symm.mapSection (rbExtOfTwoCocycleSection T τ 0))
      (rbExtOfTwoCocycleSection T τ c) (rbExtOfTwoCocycle_inducesRep T τ c)
    rw [e.symm.mapSection_twoCochain, rbExtOfTwoCocycleSection_twoCochain,
      rbExtOfTwoCocycleSection_twoCochain, ZeroMemClass.coe_zero, zero_sub] at hsub
    replace hsub := congrArg Neg.neg hsub
    rw [neg_neg, ← map_neg] at hsub
    have hz := congrArg (fun p ↦ p.2 ![TauCeti.heisenbergZ R]) hsub
    rw [dRB_one_snd_apply, heisenbergCentralProj_heisenbergZ] at hz
    have hbz : (-RBLieSection.diffOneCochain (e.symm.mapSection (rbExtOfTwoCocycleSection T τ 0))
        (rbExtOfTwoCocycleSection T τ c)) (TauCeti.heisenbergZ R) = 0 :=
      neg_eq_zero.mp (by simpa [τ, c] using hz.symm)
    have hxy := congrArg (fun p ↦ p.1 ![TauCeti.heisenbergX R, TauCeti.heisenbergY R]) hsub
    rw [dRB_one_fst_apply] at hxy
    simp only [c, trivial_lie_zero, TauCeti.lie_heisenbergX_heisenbergY, hbz, sub_self] at hxy
    have h1 := congrArg (TrivialLieModule.equiv R (TauCeti.heisenberg R) R) hxy
    rw [heisenbergDetXY_apply] at h1
    simp at h1
  have hnt2 : Nontrivial (rbCohomology T τ 2) := nontrivial_rbCohomology_two_heisenberg R
  obtain ⟨cls, hcls⟩ := exists_ne (0 : rbCohomology T τ 2)
  refine ⟨rbExtOfTwoCocycle_inducesRep T τ c, hne,
    ⟨(splitRBLieAbelianExtEquivSecondCohomology T τ).symm cls, ?_⟩,
    ⟨(rbAbelianExtEquivSecondCohomology T τ).symm cls, ?_⟩,
    (splitRBLieAbelianExtEquivSecondCohomology T τ).symm.injective.nontrivial,
    (rbAbelianExtEquivSecondCohomology T τ).symm.injective.nontrivial⟩
  · change splitRBLieAbelianExtEquivSecondCohomology T τ
      ((splitRBLieAbelianExtEquivSecondCohomology T τ).symm cls) ≠ 0
    rw [Equiv.apply_symm_apply]; exact hcls
  · change rbAbelianExtEquivSecondCohomology T τ
      ((rbAbelianExtEquivSecondCohomology T τ).symm cls) ≠ 0
    rw [Equiv.apply_symm_apply]; exact hcls

/-- `heisenbergSkeletalRelRBOp R` is a skeletal non-strict Rota--Baxter Lie 2-algebra
`RBLieTwoOp (LieAlgebra.heisenbergSkeletal R)` witnessing nontriviality of `SkeletalRBLieTwoFiber`
and a nonzero `skeletalRBLieTwoEquivThreeCocycle` image over any `[CommRing R] [Nontrivial R]`. -/
theorem heisenbergSkeletal_rbLieTwo_nontrivial (R : Type*) [CommRing R] [Nontrivial R] :
    let G := LieAlgebra.heisenbergSkeletal R
    let Θ : RBLieTwoOp G := heisenbergSkeletalRelRBOp R
    let T0 := rbSkeletalT0 Θ
    let T1 := rbSkeletalT1 Θ
    (G.IsSkeletal ∧ ¬ G.IsStrict ∧ Θ.T0 ≠ 0) ∧
      Nontrivial (SkeletalRBLieTwoFiber T0 T1) ∧
      ∃ S : SkeletalRBLieTwoFiber T0 T1,
        (skeletalRBLieTwoEquivThreeCocycle T0 T1 S :
          rbCochain R (LieTwoAlgebra.SkeletalZero G) (LieTwoAlgebra.SkeletalOne G) 3) ≠ 0 := by
  let G := LieAlgebra.heisenbergSkeletal R
  let Θ : RBLieTwoOp G := heisenbergSkeletalRelRBOp R
  let T0 := rbSkeletalT0 Θ
  let T1 := rbSkeletalT1 Θ
  let x' : LieTwoAlgebra.SkeletalZero G :=
    (LieTwoAlgebra.ofSkeletalZero G).symm (TauCeti.heisenbergX R)
  let y' : LieTwoAlgebra.SkeletalZero G :=
    (LieTwoAlgebra.ofSkeletalZero G).symm (TauCeti.heisenbergY R)
  let z' : LieTwoAlgebra.SkeletalZero G :=
    (LieTwoAlgebra.ofSkeletalZero G).symm (TauCeti.heisenbergZ R)
  let S := SkeletalRBLieTwoFiber.ofThreeCocycle (rbSkeletalThreeCocycle Θ)
  have hne : S ≠ SkeletalRBLieTwoFiber.ofThreeCocycle 0 := fun h ↦ by
    have hl3 := congrArg (fun D : SkeletalRBLieTwoFiber T0 T1 ↦ D.G.l3 ![x', y', z']) h
    simp only [S, SkeletalRBLieTwoFiber.ofThreeCocycle_G, ofThreeCocycleRBLieTwo_l3,
      coe_rbSkeletalThreeCocycle, rbSkeletalThreeCochain_fst, ZeroMemClass.coe_zero,
      Prod.fst_zero, zero_apply] at hl3
    change G.l3 ![TauCeti.heisenbergX R, TauCeti.heisenbergY R, TauCeti.heisenbergZ R] = 0 at hl3
    rw [LieAlgebra.heisenbergSkeletal_l3_apply_xyz R] at hl3
    exact one_ne_zero hl3
  have him : (skeletalRBLieTwoEquivThreeCocycle T0 T1 S :
      rbCochain R (LieTwoAlgebra.SkeletalZero G) (LieTwoAlgebra.SkeletalOne G) 3) ≠ 0 := by
    intro h0
    have hl3 := congrArg (fun p ↦ p.1 ![x', y', z']) h0
    rw [coe_skeletalRBLieTwoEquivThreeCocycle_apply] at hl3
    change S.G.l3 ![x', y', z'] = 0 at hl3
    simp only [S, SkeletalRBLieTwoFiber.ofThreeCocycle_G, ofThreeCocycleRBLieTwo_l3,
      coe_rbSkeletalThreeCocycle, rbSkeletalThreeCochain_fst] at hl3
    change G.l3 ![TauCeti.heisenbergX R, TauCeti.heisenbergY R, TauCeti.heisenbergZ R] = 0 at hl3
    rw [LieAlgebra.heisenbergSkeletal_l3_apply_xyz R] at hl3
    exact one_ne_zero hl3
  exact ⟨⟨inferInstance, LieAlgebra.not_isStrict_heisenbergSkeletal R,
      heisenbergCentralProj_ne_zero R⟩,
    ⟨⟨S, SkeletalRBLieTwoFiber.ofThreeCocycle 0, hne⟩⟩, ⟨S, him⟩⟩

end RotaBaxterApplicationsWitness

end Papers.arxiv_2108_08294
