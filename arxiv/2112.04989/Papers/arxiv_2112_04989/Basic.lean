module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Neri, Paolo Santonastaso,
   Ferdinando Zullo, "The geometry of one-weight codes in the sum-rank metric",
   arXiv:2112.04989, https://arxiv.org/abs/2112.04989, DOI:
   https://doi.org/10.1016/j.jcta.2022.105703. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ResidualGriesmer
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Papers.arxiv_2112_04989.BasicMetrics
public import Papers.arxiv_2112_04989.BasicIsometries

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Sum-Rank Supports, Basis Expansion, Nondegeneracy, and Witness

Formalization of Section 2.4–2.5 (vector-matrix basis expansion Theorem 2.6, basis-independent
supports Proposition 2.8, isometry action on supports Proposition 2.11, and four-way
nondegeneracy characterization Proposition 2.12) of Alessandro Neri, Paolo Santonastaso, and
Ferdinando Zullo, "The geometry of one-weight codes in the sum-rank metric" (`arXiv:2112.04989`,
JCTA 2023), under standard Lean axioms. Also publicly re-exports `BasicMetrics` and
`BasicIsometries`.

## Main declarations

* `basisExpandBlock`, `basisExpandMap`, `matSumRankWeight_basisExpandMap`, `vecBlockSupport`,
  `vecBlockSupport_eq_matColSpace`, `vecSumRankSupport`, `vecSumRankSupportSubmodule`,
  `vecCodeSupport`, `vecCodeSupportSubmodule`, `IsVecSumRankNondegenerate`
* `vecSumRankSupport_sumRankBlockAct`, `AreSumRankEquivalent.exists_vecCodeSupport_eq`,
  `blockMatrix`, `isVecSumRankNondegenerate_tfae`, `exists_nondegenerate_msrd_witness_gf4`

## Source correspondence

* `main.tex` (Section 2, Theorem `thm:isometry_vector_matrix`,
  Proposition 2.8, Proposition `prop:support_isometry`, Proposition `prop:charact_nondegenarate`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_04989

open Matrix

/-! ### 4. Vector-matrix isometry, basis-independent supports, and nondegeneracy -/

section SupportsAndNondegeneracy

/-- Basis-independent support of $v \in E^{n_0}$, defined as
$\ker(\lambda \mapsto \sum_k \lambda_k v_k)^\perp \le F^{n_0}$. -/
def vecBlockSupport (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {n₀ : ℕ}
    (v : Fin n₀ → E) : Submodule F (Fin n₀ → F) :=
  (LinearMap.ker (Fintype.linearCombination F v)).euclideanDual

/-- Blockwise sum-rank support of a vector $x \in \mathrm{VecSumRank}\,E\,n$. -/
def vecSumRankSupport (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {t : ℕ} {n : Fin t → ℕ} (x : VecSumRank E n) :
    (i : Fin t) → Submodule F (Fin (n i) → F) := fun i ↦ vecBlockSupport F (x i)

/-- Sum-rank support of $x \in \mathrm{VecSumRank}\,E\,n$ as a submodule of `VecSumRank F n`. -/
def vecSumRankSupportSubmodule (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {t : ℕ} {n : Fin t → ℕ} (x : VecSumRank E n) : Submodule F (VecSumRank F n) :=
  Submodule.pi Set.univ (vecSumRankSupport F x)

/-- Blockwise sum-rank support of a vector sum-rank code $C \le \mathrm{VecSumRank}\,E\,n$. -/
def vecCodeSupport (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {t : ℕ} {n : Fin t → ℕ} (C : Submodule E (VecSumRank E n)) :
    (i : Fin t) → Submodule F (Fin (n i) → F) := fun i ↦ ⨆ c ∈ C, vecSumRankSupport F c i

/-- Sum-rank support of a vector sum-rank code $C$ as a submodule of `VecSumRank F n`. -/
def vecCodeSupportSubmodule (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {t : ℕ} {n : Fin t → ℕ} (C : Submodule E (VecSumRank E n)) :
    Submodule F (VecSumRank F n) := ⨆ c ∈ C, vecSumRankSupportSubmodule F c

/-- A vector sum-rank code $C$ is *sum-rank nondegenerate* if its support is
$\bigoplus_i F^{n_i}$. -/
def IsVecSumRankNondegenerate (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {t : ℕ} {n : Fin t → ℕ} (C : Submodule E (VecSumRank E n)) : Prop :=
  ∀ i : Fin t, vecCodeSupport F C i = ⊤

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Coordinate expansion of $v \in E^{n_0}$ with respect to an ordered $F$-basis $b$ of $E$. -/
noncomputable def basisExpandBlock {n₀ m₀ : ℕ} (b : Module.Basis (Fin m₀) F E) :
    (Fin n₀ → E) ≃ₗ[F] Matrix (Fin n₀) (Fin m₀) F where
  toFun v := Matrix.of fun i j ↦ b.repr (v i) j
  invFun X i := ∑ j : Fin m₀, X i j • b j
  left_inv v := funext fun i ↦ by
    change (∑ j : Fin m₀, b.repr (v i) j • b j) = v i; simp [b.sum_repr]
  right_inv X := Matrix.ext fun i j ↦ by
    simp only [Matrix.of_apply, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  map_add' _ _ := Matrix.ext fun _ _ ↦ by simp
  map_smul' _ _ := Matrix.ext fun _ _ ↦ by simp

@[simp] theorem basisExpandBlock_apply {n₀ m₀ : ℕ} (b : Module.Basis (Fin m₀) F E)
    (v : Fin n₀ → E) (i : Fin n₀) (j : Fin m₀) :
    basisExpandBlock b v i j = b.repr (v i) j := rfl

/-- The $F$-linear equivalence $\Gamma : \mathrm{VecSumRank}\,E\,n \xrightarrow{\sim}
\mathrm{MatSumRank}\,F\,n\,(m,\dots,m)$ associated with a tuple of $F$-bases $\Gamma_r$ of $E$. -/
noncomputable def basisExpandMap {t m₀ : ℕ} {n : Fin t → ℕ}
    (Γ : (i : Fin t) → Module.Basis (Fin m₀) F E) :
    VecSumRank E n ≃ₗ[F] MatSumRank F n (fun _ ↦ m₀) :=
  LinearEquiv.piCongrRight fun i ↦ basisExpandBlock (Γ i)

@[simp] theorem basisExpandMap_apply {t m₀ : ℕ} {n : Fin t → ℕ}
    (Γ : (i : Fin t) → Module.Basis (Fin m₀) F E) (x : VecSumRank E n) (r : Fin t)
    (i : Fin (n r)) (j : Fin m₀) : basisExpandMap Γ x r i j = (Γ r).repr (x r i) j := rfl

theorem vecBlockSupport_def {n₀ : ℕ} (v : Fin n₀ → E) :
    vecBlockSupport F v = (LinearMap.ker (Fintype.linearCombination F v)).euclideanDual := rfl

theorem mem_vecBlockSupport_iff {n₀ : ℕ} {v : Fin n₀ → E} {y : Fin n₀ → F} :
    y ∈ vecBlockSupport F v ↔ ∀ g : Fin n₀ → F, (∑ k : Fin n₀, g k • v k = 0) → g ⬝ᵥ y = 0 := by
  simp only [vecBlockSupport_def, Submodule.mem_euclideanDual, LinearMap.mem_ker,
    Fintype.linearCombination_apply]

theorem ker_linearCombination_eq_euclideanDual_matColSpace {n₀ m₀ : ℕ}
    (b : Module.Basis (Fin m₀) F E) (v : Fin n₀ → E) :
    LinearMap.ker (Fintype.linearCombination F v) =
      (matColSpace (basisExpandBlock b v)).euclideanDual := by
  ext g
  rw [LinearMap.mem_ker, Fintype.linearCombination_apply, matColSpace_def,
    Submodule.mem_euclideanDual_span]
  constructor
  · intro hg _ hj; obtain ⟨j, rfl⟩ := hj
    have hj' := congrArg (fun e : E ↦ b.repr e j) hg
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hj'
    simpa [dotProduct, mul_comm] using hj'
  · intro hg; apply b.repr.injective; ext j
    have hj := hg (Set.mem_range_self j)
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    simpa [dotProduct, mul_comm] using hj

/-- The block support of $v$ equals the column space of $\Gamma_r(v)$ for every $F$-basis $b$. -/
theorem vecBlockSupport_eq_matColSpace {n₀ m₀ : ℕ} (b : Module.Basis (Fin m₀) F E)
    (v : Fin n₀ → E) : vecBlockSupport F v = matColSpace (basisExpandBlock b v) := by
  rw [vecBlockSupport_def, ker_linearCombination_eq_euclideanDual_matColSpace b v,
    Submodule.euclideanDual_euclideanDual]

theorem finrank_vecBlockSupport {n₀ : ℕ} (v : Fin n₀ → E) :
    Module.finrank F (vecBlockSupport F v) = vecRank F v := by
  have h1 := Submodule.finrank_add_finrank_euclideanDual
    (LinearMap.ker (Fintype.linearCombination F v))
  have h2 := (Fintype.linearCombination F v).finrank_range_add_finrank_ker
  rw [Fintype.range_linearCombination, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h2
  rw [Fintype.card_fin] at h1; rw [vecBlockSupport_def, vecRank_def]; omega

/-- **Theorem 2.6 (`thm:isometry_vector_matrix`)**: `basisExpandMap Γ` is an $F$-linear
isometry from $(\mathrm{VecSumRank}\,E\,n, \mathrm{d})$ to
$(\mathrm{MatSumRank}\,F\,n\,(m,\dots,m), \mathrm{d}_{\mathrm{srk}})$. -/
theorem matSumRankWeight_basisExpandMap {t m₀ : ℕ} {n : Fin t → ℕ}
    (Γ : (i : Fin t) → Module.Basis (Fin m₀) F E) (x : VecSumRank E n) :
    matSumRankWeight (basisExpandMap Γ x) = vecSumRankWeight F x := by
  rw [matSumRankWeight_def, vecSumRankWeight_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfr : Module.finrank F (vecBlockSupport F (x i)) =
      Module.finrank F (matColSpace (basisExpandBlock (Γ i) (x i))) := by
    rw [vecBlockSupport_eq_matColSpace (Γ i) (x i)]
  rw [finrank_vecBlockSupport] at hfr; rw [hfr, matColSpace_eq_range_mulVecLin, ← Matrix.rank]; rfl

theorem matSumRankDist_basisExpandMap {t m₀ : ℕ} {n : Fin t → ℕ}
    (Γ : (i : Fin t) → Module.Basis (Fin m₀) F E) (x y : VecSumRank E n) :
    matSumRankDist (basisExpandMap Γ x) (basisExpandMap Γ y) = vecSumRankDist F x y := by
  rw [matSumRankDist_def, ← map_sub, matSumRankWeight_basisExpandMap, vecSumRankDist_def]

/-- **Proposition 2.8**: `matSumRankSupport`, `matRankList`, and `matRankProfile` of
`basisExpandMap Γ x` coincide with their vector counterparts and are basis-independent. -/
theorem matSumRankSupport_basisExpandMap_eq {t m₀ : ℕ} {n : Fin t → ℕ}
    (Γ : (i : Fin t) → Module.Basis (Fin m₀) F E) (x : VecSumRank E n) :
    matSumRankSupport (basisExpandMap Γ x) = vecSumRankSupport F x := by
  ext i u; exact SetLike.ext_iff.mp (vecBlockSupport_eq_matColSpace (Γ i) (x i)).symm u

theorem matSumRankSupport_basisExpandMap_eq_of_bases {t m₀ : ℕ} {n : Fin t → ℕ}
    (Γ Λ : (i : Fin t) → Module.Basis (Fin m₀) F E) (x : VecSumRank E n) :
    matSumRankSupport (basisExpandMap Γ x) = matSumRankSupport (basisExpandMap Λ x) := by
  rw [matSumRankSupport_basisExpandMap_eq Γ x, matSumRankSupport_basisExpandMap_eq Λ x]

theorem matRankList_basisExpandMap_eq {t m₀ : ℕ} {n : Fin t → ℕ}
    (Γ : (i : Fin t) → Module.Basis (Fin m₀) F E) (x : VecSumRank E n) :
    matRankList (basisExpandMap Γ x) = vecRankList F x := by
  ext i; change Module.finrank F (matColSpace (basisExpandBlock (Γ i) (x i))) = vecRank F (x i)
  rw [← vecBlockSupport_eq_matColSpace (Γ i) (x i), finrank_vecBlockSupport]

theorem matRankList_basisExpandMap_eq_of_bases {t m₀ : ℕ} {n : Fin t → ℕ}
    (Γ Λ : (i : Fin t) → Module.Basis (Fin m₀) F E) (x : VecSumRank E n) :
    matRankList (basisExpandMap Γ x) = matRankList (basisExpandMap Λ x) := by
  rw [matRankList_basisExpandMap_eq Γ x, matRankList_basisExpandMap_eq Λ x]

theorem matRankProfile_basisExpandMap_eq {t m₀ : ℕ} {n : Fin t → ℕ}
    (Γ : (i : Fin t) → Module.Basis (Fin m₀) F E) (x : VecSumRank E n) :
    matRankProfile (basisExpandMap Γ x) = vecRankProfile F x := by
  rw [matRankProfile_def, vecRankProfile_def, matRankList_basisExpandMap_eq Γ x]

theorem matRankProfile_basisExpandMap_eq_of_bases {t m₀ : ℕ} {n : Fin t → ℕ}
    (Γ Λ : (i : Fin t) → Module.Basis (Fin m₀) F E) (x : VecSumRank E n) :
    matRankProfile (basisExpandMap Γ x) = matRankProfile (basisExpandMap Λ x) := by
  rw [matRankProfile_basisExpandMap_eq Γ x, matRankProfile_basisExpandMap_eq Λ x]

theorem vecCodeSupport_def {t : ℕ} {n : Fin t → ℕ} (C : Submodule E (VecSumRank E n)) :
    vecCodeSupport F C = fun i ↦ ⨆ c ∈ C, vecSumRankSupport F c i := rfl

theorem vecCodeSupportSubmodule_eq_pi {t : ℕ} {n : Fin t → ℕ}
    (C : Submodule E (VecSumRank E n)) :
    vecCodeSupportSubmodule F C = Submodule.pi Set.univ (vecCodeSupport F C) :=
  iSup₂_pi_univ_eq_pi (C : Set (VecSumRank E n)) (vecSumRankSupport F)

theorem isVecSumRankNondegenerate_def {t : ℕ} {n : Fin t → ℕ}
    (C : Submodule E (VecSumRank E n)) :
    IsVecSumRankNondegenerate F C ↔ ∀ i : Fin t, vecCodeSupport F C i = ⊤ := Iff.rfl

theorem isVecSumRankNondegenerate_iff_supportSubmodule_eq_top {t : ℕ} {n : Fin t → ℕ}
    (C : Submodule E (VecSumRank E n)) :
    IsVecSumRankNondegenerate F C ↔ vecCodeSupportSubmodule F C = ⊤ := by
  rw [isVecSumRankNondegenerate_def, vecCodeSupportSubmodule_eq_pi, pi_univ_eq_top_iff]

@[simp] theorem vecBlockSupport_smul {n₀ : ℕ} {a : E} (ha : a ≠ 0) (v : Fin n₀ → E) :
    vecBlockSupport F (a • v) = vecBlockSupport F v := by
  rw [vecBlockSupport_def, vecBlockSupport_def]; congr 1; ext g
  simp only [LinearMap.mem_ker, Fintype.linearCombination_apply, Pi.smul_apply, smul_comm _ a,
    ← Finset.smul_sum, smul_eq_zero, ha, false_or]

theorem vecBlockSupport_vecMul {n₀ : ℕ} (v : Fin n₀ → E) (A : GL (Fin n₀) F) :
    vecBlockSupport F (v ᵥ* A.1.map (algebraMap F E)) =
      (vecBlockSupport F v).map A.1.transpose.mulVecLin := by
  have hlin (g : Fin n₀ → F) :
      Fintype.linearCombination F (v ᵥ* A.1.map (algebraMap F E)) g =
        Fintype.linearCombination F v (A.1 *ᵥ g) := by
    simp only [Fintype.linearCombination_apply, vecMul, dotProduct, Matrix.map_apply,
      Matrix.mulVec, Algebra.smul_def, Finset.sum_mul, Finset.mul_sum, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul]; ring
  ext y; rw [mem_vecBlockSupport_iff, Submodule.mem_map]
  constructor
  · intro hy; refine ⟨(A⁻¹).1.transpose *ᵥ y, ?_, ?_⟩
    · rw [mem_vecBlockSupport_iff]; intro h hh
      have hg : Fintype.linearCombination F (v ᵥ* A.1.map (algebraMap F E)) ((A⁻¹).1 *ᵥ h) = 0 := by
        rw [hlin, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.one_mulVec]
        simpa [Fintype.linearCombination_apply] using hh
      have hdot := hy ((A⁻¹).1 *ᵥ h) (by simpa [Fintype.linearCombination_apply] using hg)
      rw [← Matrix.vecMul_transpose] at hdot
      rw [Matrix.dotProduct_mulVec]; exact hdot
    · rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, Matrix.transpose_one, Matrix.one_mulVec]
  · rintro ⟨z, hz, rfl⟩ g hg
    have hg' : Fintype.linearCombination F v (A.1 *ᵥ g) = 0 := by
      rw [← hlin]; simpa [Fintype.linearCombination_apply] using hg
    have hdot := mem_vecBlockSupport_iff.mp hz (A.1 *ᵥ g)
      (by simpa [Fintype.linearCombination_apply] using hg')
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, dotProduct_comm,
      ← Matrix.dotProduct_mulVec, dotProduct_comm]
    exact hdot

theorem vecBlockSupport_vecMul_eq_vecMulLinear {n₀ : ℕ} (v : Fin n₀ → E) (A : GL (Fin n₀) F) :
    vecBlockSupport F (v ᵥ* A.1.map (algebraMap F E)) =
      (vecBlockSupport F v).map A.1.vecMulLinear := by
  rw [vecBlockSupport_vecMul, Matrix.mulVecLin_transpose]

private theorem vecBlockSupport_cast {a b : ℕ} (h : a = b) (v : Fin a → E) :
    vecBlockSupport F (v ∘ Fin.cast h.symm) =
      (vecBlockSupport F v).map (LinearEquiv.funCongrLeft F F (finCongr h.symm)).toLinearMap := by
  subst h; ext y; simp [LinearEquiv.funCongrLeft_id]

/-- **Proposition 2.11(1) (`prop:support_isometry`)**: blockwise matrix action acts on supports
by right multiplication by $A_i$ (equivalently left multiplication by $A_i^\top$). -/
theorem vecSumRankSupport_sumRankBlockAct {t : ℕ} {n : Fin t → ℕ}
    (A : ∀ i : Fin t, GL (Fin (n i)) F) (x : VecSumRank E n) (i : Fin t) :
    vecSumRankSupport F (sumRankBlockAct A x) i =
      (vecSumRankSupport F x i).map (A i).1.transpose.mulVecLin :=
  vecBlockSupport_vecMul (x i) (A i)

theorem vecSumRankSupport_sumRankIsoEquiv {t : ℕ} {n : Fin t → ℕ}
    (a : Fin t → Eˣ) (A : ∀ i : Fin t, GL (Fin (n i)) F) (π : SumRankPermSubgroup n)
    (x : VecSumRank E n) (i : Fin t) :
    vecSumRankSupport F (sumRankIsoEquiv a A π x) i =
      ((vecSumRankSupport F x (π.1 i)).map
        (LinearEquiv.funCongrLeft F F (finCongr (π.2 i).symm)).toLinearMap).map
        (A i).1.transpose.mulVecLin := by
  change vecBlockSupport F ((sumRankIsoEquiv a A π x) i) = _
  rw [sumRankIsoEquiv_apply, vecBlockSupport_smul (Units.ne_zero _),
    vecBlockSupport_vecMul, vecBlockSupport_cast (π.2 i) (x (π.1 i))]; rfl

theorem vecSumRankSupportSubmodule_sumRankIsoEquiv {t : ℕ} {n : Fin t → ℕ}
    (a : Fin t → Eˣ) (A : ∀ i : Fin t, GL (Fin (n i)) F) (π : SumRankPermSubgroup n)
    (x : VecSumRank E n) :
    vecSumRankSupportSubmodule F (sumRankIsoEquiv a A π x) =
      (vecSumRankSupportSubmodule F x).map
        (sumRankIsoEquiv (F := F) (E := F) (1 : Fin t → Fˣ) A π).toLinearMap := by
  let T : VecSumRank F n ≃ₗ[F] VecSumRank F n :=
    sumRankIsoEquiv (F := F) (E := F) (1 : Fin t → Fˣ) A π
  ext y; rw [Submodule.mem_map_equiv]
  simp only [vecSumRankSupportSubmodule, Submodule.mem_pi, Set.mem_univ, forall_true_left]
  constructor
  · intro hy j
    let i := π.1⁻¹ j; have hyi := hy i
    rw [vecSumRankSupport_sumRankIsoEquiv, Submodule.mem_map] at hyi
    obtain ⟨z, hz, hzy⟩ := hyi
    rw [Matrix.mulVecLin_transpose, Matrix.vecMulLinear_apply] at hzy
    rw [Submodule.mem_map_equiv] at hz
    have hTy : T.symm y (π.1 i) =
        (LinearEquiv.funCongrLeft F F (finCongr (π.2 i).symm)).symm z := by
      have happly := congrFun (T.apply_symm_apply y) i
      have hT' : T (T.symm y) i = (T.symm y (π.1 i) ∘ Fin.cast (π.2 i).symm) ᵥ* (A i).1 := by
        simp [T, sumRankIsoEquiv_apply]
      have hcancel := congrArg (· ᵥ* (A i)⁻¹.1) (hT'.symm.trans (happly.trans hzy.symm))
      simp only [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.vecMul_one] at hcancel
      ext s
      simpa [LinearEquiv.funCongrLeft_symm] using congrFun hcancel (Fin.cast (π.2 i) s)
    have hpi : π.1 i = j := π.1.apply_symm_apply j
    rw [← hpi, hTy]; exact hz
  · intro hy i; rw [vecSumRankSupport_sumRankIsoEquiv, Submodule.mem_map]
    refine ⟨(LinearEquiv.funCongrLeft F F (finCongr (π.2 i).symm)) (T.symm y (π.1 i)), ?_, ?_⟩
    · rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]; exact hy (π.1 i)
    · have happly : (T.symm y (π.1 i) ∘ Fin.cast (π.2 i).symm) ᵥ* (A i).1 = y i := by
        simpa [T, sumRankIsoEquiv_apply] using congrFun (T.apply_symm_apply y) i
      rw [Matrix.mulVecLin_transpose, Matrix.vecMulLinear_apply]
      exact happly

private theorem iSup_mem_map_eq {R M₁ M₂ : Type*} [Semiring R] [AddCommMonoid M₁]
    [AddCommMonoid M₂] [Module R M₁] [Module R M₂] {N : Type*} [CompleteLattice N]
    (C : Submodule R M₁) (f : M₁ →ₗ[R] M₂) (g : M₂ → N) :
    (⨆ c ∈ C.map f, g c) = ⨆ x ∈ C, g (f x) :=
  le_antisymm (iSup₂_le fun _ ⟨_, hx, hfx⟩ ↦ hfx ▸ le_biSup (fun z ↦ g (f z)) hx)
    (iSup₂_le fun _ hx ↦ le_biSup g (Submodule.mem_map_of_mem hx))

/-- **Proposition 2.11(2) (`prop:support_isometry`)**: if `C₁` and `C₂` are sum-rank equivalent,
then their supports are related by some `(A, π)`. -/
theorem AreSumRankEquivalent.exists_vecCodeSupport_eq {t : ℕ} {n : Fin t → ℕ}
    (hn : ∀ i, 1 ≤ n i) {C₁ C₂ : Submodule E (VecSumRank E n)}
    (h : AreSumRankEquivalent F C₁ C₂) :
    ∃ (π : SumRankPermSubgroup n) (A : ∀ i : Fin t, GL (Fin (n i)) F),
      (∀ i : Fin t,
        vecCodeSupport F C₂ i =
          ((vecCodeSupport F C₁ (π.1 i)).map
            (LinearEquiv.funCongrLeft F F (finCongr (π.2 i).symm)).toLinearMap).map
            (A i).1.transpose.mulVecLin) ∧
      vecCodeSupportSubmodule F C₂ =
        (vecCodeSupportSubmodule F C₁).map
          (sumRankIsoEquiv (F := F) (E := F) (1 : Fin t → Fˣ) A π).toLinearMap := by
  obtain ⟨a, A, π, rfl⟩ := (areSumRankEquivalent_iff_exists_isoEquiv hn C₁ C₂).mp h
  refine ⟨π, A, fun i ↦ ?_, ?_⟩
  · rw [vecCodeSupport_def]; dsimp only; rw [iSup_mem_map_eq]
    have hmap : (⨆ c ∈ C₁, vecSumRankSupport F ((sumRankIsoEquiv a A π).toLinearMap c) i) =
        ⨆ c ∈ C₁, ((vecSumRankSupport F c (π.1 i)).map
          (LinearEquiv.funCongrLeft F F (finCongr (π.2 i).symm)).toLinearMap).map
          (A i).1.transpose.mulVecLin :=
      iSup_congr fun c ↦ iSup_congr fun _ ↦ vecSumRankSupport_sumRankIsoEquiv a A π c i
    rw [hmap, vecCodeSupport_def]; dsimp only; simp_rw [← Submodule.map_iSup]
  · rw [vecCodeSupportSubmodule, vecCodeSupportSubmodule, iSup_mem_map_eq]
    have hmap :
        (⨆ x ∈ C₁, vecSumRankSupportSubmodule F ((sumRankIsoEquiv a A π).toLinearMap x)) =
        ⨆ c ∈ C₁, (vecSumRankSupportSubmodule F c).map
          (sumRankIsoEquiv (F := F) (E := F) (1 : Fin t → Fˣ) A π).toLinearMap :=
      iSup_congr fun c ↦ iSup_congr fun _ ↦ vecSumRankSupportSubmodule_sumRankIsoEquiv a A π c
    rw [hmap]; simp_rw [← Submodule.map_iSup]

/-- Concatenate `G : (i : Fin t) → Matrix ρ (Fin (n i)) E` into a single generator matrix. -/
def blockMatrix {ρ : Type*} {t : ℕ} {n : Fin t → ℕ}
    (G : (i : Fin t) → Matrix ρ (Fin (n i)) E) : Matrix ρ (Σ i : Fin t, Fin (n i)) E :=
  Matrix.of fun r p ↦ G p.1 r p.2

omit [Field E] in @[simp]
theorem blockMatrix_apply {ρ : Type*} {t : ℕ} {n : Fin t → ℕ}
    (G : (i : Fin t) → Matrix ρ (Fin (n i)) E) (r : ρ) (p : Σ i : Fin t, Fin (n i)) :
    blockMatrix G r p = G p.1 r p.2 := rfl

private theorem exists_gl_with_col {n₀ : ℕ} (v : Fin n₀ → F) (hv : v ≠ 0) :
    ∃ (A : GL (Fin n₀) F) (j₀ : Fin n₀), A.1.col j₀ = v := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
  have hj₀' : v j₀ ≠ 0 := hj₀
  let M : Matrix (Fin n₀) (Fin n₀) F := Matrix.of fun i j ↦
    if j = j₀ then v i else if i = j then 1 else 0
  have hcol : M.col j₀ = v := by ext i; simp [M]
  have hinj : Function.Injective M.mulVecLin := by
    rw [injective_iff_map_eq_zero]; intro μ hμ
    have hμ0 : μ j₀ * v j₀ = 0 := by
      have h0 := congrFun hμ j₀
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at h0
      rw [Finset.sum_eq_single j₀] at h0
      · simpa [M, mul_comm] using h0
      · intro k _ hkj; simp [M, hkj, hkj.symm]
      · intro hjmem; exact absurd (Finset.mem_univ j₀) hjmem
    have hj₀0 : μ j₀ = 0 := (mul_eq_zero.mp hμ0).resolve_right hj₀'
    ext j; by_cases hj : j = j₀; · subst hj; exact hj₀0
    · have hj_eq := congrFun hμ j
      have hrow : ∑ k : Fin n₀, M j k * μ k = μ j := by
        rw [Finset.sum_eq_single j]
        · simp [M, hj]
        · intro k _ hkj; by_cases hk0 : k = j₀ <;> simp [M, hk0, hkj.symm, hj₀0]
        · intro hjmem; exact absurd (Finset.mem_univ j) hjmem
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hrow] using hj_eq
  obtain ⟨A, hA⟩ := Matrix.mulVec_injective_iff_isUnit.mp hinj
  exact ⟨A, j₀, hA ▸ hcol⟩

private theorem exists_ne_zero_mem_dual_vecCodeSupport {t : ℕ} {n : Fin t → ℕ}
    {C : Submodule E (VecSumRank E n)} {i : Fin t} (hne : vecCodeSupport F C i ≠ ⊤) :
    ∃ v ∈ (vecCodeSupport F C i).euclideanDual, v ≠ 0 := by
  have hdim_lt : Module.finrank F ↥(vecCodeSupport F C i) <
      Module.finrank F (Fin (n i) → F) := by
    rw [← finrank_top F (Fin (n i) → F)]
    exact Submodule.finrank_strictMono (lt_of_le_of_ne le_top hne)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim_lt
  have hsum := Submodule.finrank_add_finrank_euclideanDual (vecCodeSupport F C i)
  rw [Fintype.card_fin] at hsum
  have hdual_ne : (vecCodeSupport F C i).euclideanDual ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hsum; omega
  exact (vecCodeSupport F C i).euclideanDual.ne_bot_iff.mp hdual_ne

private theorem eq_zero_of_vecCodeSupport_eq_top_of_ker {t : ℕ} {n : Fin t → ℕ}
    {C : Submodule E (VecSumRank E n)} {i : Fin t} (hnd : vecCodeSupport F C i = ⊤)
    {v : Fin (n i) → F} (hker : ∀ c ∈ C, v ∈ LinearMap.ker (Fintype.linearCombination F (c i))) :
    v = 0 := by
  have horth : v ∈ (vecCodeSupport F C i).euclideanDual := by
    rw [vecCodeSupport_def, Submodule.mem_euclideanDual]; intro y hy
    have hle : vecCodeSupport F C i ≤ (Submodule.span F {v}).euclideanDual := by
      refine iSup₂_le fun c hc u hu ↦ ?_
      rw [Submodule.mem_euclideanDual_span]; intro _ hw; rw [Set.mem_singleton_iff.mp hw]
      simpa [dotProduct_comm] using Submodule.mem_euclideanDual.mp hu v (hker c hc)
    rw [dotProduct_comm]; exact Submodule.mem_euclideanDual_span.mp (hle hy) rfl
  rw [hnd, Submodule.euclideanDual_top_eq_bot, Submodule.mem_bot] at horth; exact horth

private theorem weight_one_dual_mem_ker_block {t : ℕ} {n : Fin t → ℕ}
    {C : Submodule E (VecSumRank E n)} {y : VecSumRank E n} (hy : y ∈ sumRankDual C)
    (hy0 : y ≠ 0) (hwt : vecSumRankWeight F y ≤ 1) :
    ∃ (i : Fin t) (α : Eˣ) (lam : Fin (n i) → F),
      lam ≠ 0 ∧ y i = (α : E) • (algebraMap F E ∘ lam) ∧ (∀ r ≠ i, y r = 0) ∧
        ∀ c ∈ C, lam ∈ LinearMap.ker (Fintype.linearCombination F (c i)) := by
  have hpos : 0 < vecSumRankWeight F y :=
    Nat.pos_of_ne_zero (fun h0 ↦ hy0 (vecSumRankWeight_eq_zero_iff.mp h0))
  obtain ⟨i, hi1, hi0⟩ := nat_sum_eq_one_iff (by rw [← vecSumRankWeight_def (F := F) y]; omega)
  obtain ⟨α, lam, hlam0, hlameq⟩ := vecRank_eq_one_iff_exists_smul_algebraMap hi1
  have hy_off : ∀ r ≠ i, y r = 0 := fun r hr ↦ vecRank_eq_zero_iff.mp (hi0 r hr)
  refine ⟨i, α, lam, hlam0, hlameq, hy_off, fun c hc ↦ ?_⟩
  have hdot := (mem_sumRankDual_iff.mp hy) c hc
  rw [sumRankDot_def, Finset.sum_eq_single i] at hdot
  · rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
    have hdot' : (α : E) * ∑ j : Fin (n i), algebraMap F E (lam j) * c i j = 0 := by
      calc (α : E) * ∑ j : Fin (n i), algebraMap F E (lam j) * c i j
          = ∑ j : Fin (n i), c i j * ((α : E) * algebraMap F E (lam j)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = c i ⬝ᵥ y i := Finset.sum_congr rfl fun j _ ↦ by
            simpa [Pi.smul_apply, smul_eq_mul] using congrArg (c i j * ·) (congrFun hlameq j).symm
        _ = 0 := hdot
    simpa [Algebra.smul_def] using (mul_eq_zero.mp hdot').resolve_left α.ne_zero
  · intro r _ hri; simp [hy_off r hri]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem isVecSumRankNondegenerate_iff_forall_blockAct_isFullLength {t : ℕ} {n : Fin t → ℕ}
    (C : Submodule E (VecSumRank E n)) :
    IsVecSumRankNondegenerate F C ↔
      ∀ A : (∀ i : Fin t, GL (Fin (n i)) F),
        (flatCode (C.map (sumRankBlockAct A).toLinearMap)).IsFullLength := by
  constructor
  · intro hnd A; rw [TauCeti.LinearCode.isFullLength_iff]; rintro ⟨i, j⟩
    by_contra hzero; push Not at hzero
    have hcol0 : (A i).1.col j = 0 := eq_zero_of_vecCodeSupport_eq_top_of_ker (hnd i) fun c hc ↦ by
      have hc0 := hzero (vecFlatEquiv (sumRankBlockAct A c)) (by
        rw [mem_flatCode_iff, LinearEquiv.symm_apply_apply]; exact Submodule.mem_map_of_mem hc)
      rw [vecFlatEquiv_apply, sumRankBlockAct_apply] at hc0
      rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
      simpa [vecMul, dotProduct, Algebra.smul_def, mul_comm] using hc0
    have he0 : Pi.single j (1 : F) = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr (A i).isUnit)
      (by rw [Matrix.mulVec_single_one, hcol0, Matrix.mulVec_zero])
    have h1 : (1 : F) = 0 := by simpa using congrFun he0 j
    exact one_ne_zero h1
  · intro hfull i; by_contra hne
    obtain ⟨v, hv, hv0⟩ := exists_ne_zero_mem_dual_vecCodeSupport (F := F) hne
    obtain ⟨Ai, j₀, hcol⟩ := exists_gl_with_col v hv0
    classical
    let A : ∀ r : Fin t, GL (Fin (n r)) F := fun r ↦ if hr : r = i then hr ▸ Ai else 1
    have hAi : A i = Ai := by
      dsimp [A]; split_ifs with h
      · rfl
      · exact absurd rfl h
    obtain ⟨y, hy, hy0⟩ := (TauCeti.LinearCode.isFullLength_iff.mp (hfull A)) ⟨i, j₀⟩
    rw [mem_flatCode_iff] at hy; obtain ⟨c, hc, hc_eq⟩ := Submodule.mem_map.mp hy
    have hyc : y ⟨i, j₀⟩ = (sumRankBlockAct A c) i j₀ := by
      simpa using (congrFun (congrFun hc_eq i) j₀).symm
    have hv_ker : v ∈ LinearMap.ker (Fintype.linearCombination F (c i)) := by
      have hvv := Submodule.euclideanDual_antitone (le_biSup _ hc) hv
      change v ∈ (vecBlockSupport F (c i)).euclideanDual at hvv
      rwa [vecBlockSupport_def, Submodule.euclideanDual_euclideanDual] at hvv
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at hv_ker
    apply hy0; rw [hyc, sumRankBlockAct_apply, hAi]
    have hcol_pt (k : Fin (n i)) : (Ai : Matrix (Fin (n i)) (Fin (n i)) F) k j₀ = v k := by
      simpa [Matrix.col_apply] using congrFun hcol k
    have hsum : (c i ᵥ* Ai.1.map (algebraMap F E)) j₀ = ∑ k : Fin (n i), v k • c i k := by
      rw [vecMul, dotProduct]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.map_apply, hcol_pt k, mul_comm, ← Algebra.smul_def]
    rw [hsum]; exact hv_ker

private theorem blockAct_isFullLength_of_genColIndep {t : ℕ} {n : Fin t → ℕ}
    {C : Submodule E (VecSumRank E n)}
    (hgen : ∀ (G : (i : Fin t) → Matrix (Fin (Module.finrank E (flatCode C))) (Fin (n i)) E),
      (flatCode C).IsGeneratorMatrix (blockMatrix G) → ∀ i : Fin t, LinearIndependent F (G i).col) :
    ∀ A : (∀ i : Fin t, GL (Fin (n i)) F),
      (flatCode (C.map (sumRankBlockAct A).toLinearMap)).IsFullLength := by
  intro A; rw [TauCeti.LinearCode.isFullLength_iff]; rintro ⟨i, j⟩
  obtain ⟨Gflat, hGflat, _⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix (flatCode C)
  let G : (r : Fin t) → Matrix (Fin (Module.finrank E (flatCode C))) (Fin (n r)) E :=
    fun r ↦ Matrix.of fun row col ↦ Gflat row ⟨r, col⟩
  have hG : (flatCode C).IsGeneratorMatrix (blockMatrix G) := by
    rwa [show blockMatrix G = Gflat from Matrix.ext fun row ⟨r, col⟩ ↦ rfl]
  have hli := hgen G hG i
  by_contra hzero; push Not at hzero
  have hdep : ∑ k : Fin (n i), (A i).1 k j • (G i).col k = 0 := by
    ext row
    have hrow_mem : Gflat.row row ∈ flatCode C :=
      SetLike.ext_iff.mp ((TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hGflat)
        (Gflat.row row) |>.mp (Matrix.row_mem_generatedBy Gflat row)
    have h0 := hzero (vecFlatEquiv (sumRankBlockAct A (vecFlatEquiv.symm (Gflat.row row)))) (by
      rw [mem_flatCode_iff, LinearEquiv.symm_apply_apply]
      exact Submodule.mem_map_of_mem (mem_flatCode_iff.mp hrow_mem))
    simpa [vecFlatEquiv_apply, sumRankBlockAct_apply, vecMul, dotProduct, Algebra.smul_def,
      Finset.sum_apply, Pi.smul_apply, mul_comm, G] using h0
  have hcol0 : (A i).1.col j = 0 :=
    funext ((Fintype.linearIndependent_iff.mp hli) (fun k ↦ (A i).1 k j) hdep)
  have he0 : Pi.single j (1 : F) = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr (A i).isUnit)
    (by rw [Matrix.mulVec_single_one, hcol0, Matrix.mulVec_zero])
  have h1 : (1 : F) = 0 := by simpa using congrFun he0 j
  exact one_ne_zero h1

theorem isVecSumRankNondegenerate_iff_forall_generatorMatrix_linearIndependent
    {t : ℕ} {n : Fin t → ℕ} (C : Submodule E (VecSumRank E n)) :
    IsVecSumRankNondegenerate F C ↔
      ∀ {ρ : Type} [Fintype ρ] (G : (i : Fin t) → Matrix ρ (Fin (n i)) E),
        (flatCode C).IsGeneratorMatrix (blockMatrix G) →
          ∀ i : Fin t, LinearIndependent F (G i).col := by
  constructor
  · intro hnd ρ _ G hG i; rw [Fintype.linearIndependent_iff]; intro u hsum
    have hu0 : u = 0 := eq_zero_of_vecCodeSupport_eq_top_of_ker (hnd i) fun c hc ↦ by
      have hmem : vecFlatEquiv c ∈ (blockMatrix G).generatedBy := by
        rw [(TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hG]
        exact mem_flatCode_iff.mpr (by simpa using hc)
      obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp hmem
      rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
      have hci (j : Fin (n i)) : c i j = ∑ r : ρ, a r * G i r j := by
        dsimp [blockMatrix] at ha; simpa [vecMul, dotProduct] using (congrFun ha ⟨i, j⟩).symm
      simp_rw [hci, Algebra.smul_def, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hr : ∑ j : Fin (n i), algebraMap F E (u j) * G i r j = 0 := by
        simpa [Finset.sum_apply, Pi.smul_apply, Algebra.smul_def] using congrFun hsum r
      calc ∑ j : Fin (n i), algebraMap F E (u j) * (a r * G i r j)
          = a r * ∑ j : Fin (n i), algebraMap F E (u j) * G i r j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 := by rw [hr, mul_zero]
    exact fun j ↦ congrFun hu0 j
  · intro hgen; rw [isVecSumRankNondegenerate_iff_forall_blockAct_isFullLength]
    exact blockAct_isFullLength_of_genColIndep (F := F) fun G hG i ↦ hgen G hG i

theorem isVecSumRankNondegenerate_iff_forall_dual_weight_gt_one {t : ℕ} {n : Fin t → ℕ}
    (C : Submodule E (VecSumRank E n)) :
    IsVecSumRankNondegenerate F C ↔ ∀ c ∈ sumRankDual C, c ≠ 0 → 1 < vecSumRankWeight F c := by
  constructor
  · intro hnd y hy hy0; by_contra hle
    obtain ⟨i, _, lam, hlam0, _, _, hker⟩ :=
      weight_one_dual_mem_ker_block (F := F) hy hy0 (by omega)
    exact hlam0 (eq_zero_of_vecCodeSupport_eq_top_of_ker (hnd i) hker)
  · intro hdual i; by_contra hne
    obtain ⟨lam, hlam, hlam0⟩ := exists_ne_zero_mem_dual_vecCodeSupport (F := F) hne
    let y : VecSumRank E n :=
      LinearMap.single E (fun r ↦ Fin (n r) → E) i (algebraMap F E ∘ lam)
    have hyi : y i = algebraMap F E ∘ lam := by simp [y]
    have hy_off : ∀ r ≠ i, y r = 0 := fun r hr ↦ by simp [y, hr]
    have hy_dual : y ∈ sumRankDual C := by
      rw [mem_sumRankDual_iff]; intro c hc
      have hlam_ker : lam ∈ LinearMap.ker (Fintype.linearCombination F (c i)) := by
        have h := Submodule.euclideanDual_antitone (le_biSup _ hc) hlam
        change lam ∈ (vecBlockSupport F (c i)).euclideanDual at h
        rwa [vecBlockSupport_def, Submodule.euclideanDual_euclideanDual] at h
      rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at hlam_ker
      rw [sumRankDot_def, Finset.sum_eq_single i]
      · rw [hyi]; simpa [dotProduct, mul_comm, Algebra.smul_def] using hlam_ker
      · intro r _ hri; simp [hy_off r hri]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hy0 : y ≠ 0 := fun h0 ↦ hlam0 (funext fun j ↦
      (algebraMap F E).injective (by simpa using congrFun (hyi.symm.trans (congrFun h0 i)) j))
    have hy_wt : vecSumRankWeight F y ≤ 1 := by
      rw [vecSumRankWeight_def, Finset.sum_eq_single i]
      · rw [hyi]; exact vecRank_algebraMap_comp_le_one lam
      · intro r _ hri; rw [hy_off r hri, vecRank_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hgt := hdual y hy_dual hy0; omega

/-- **Proposition 2.12 (`prop:charact_nondegenarate`)**: four-way characterization of sum-rank
nondegeneracy for any vector sum-rank code `C ≤ VecSumRank E n`. -/
theorem isVecSumRankNondegenerate_tfae {t : ℕ} {n : Fin t → ℕ}
    (C : Submodule E (VecSumRank E n)) :
    List.TFAE
      [ IsVecSumRankNondegenerate F C,
        ∀ A : (∀ i : Fin t, GL (Fin (n i)) F),
          (flatCode (C.map (sumRankBlockAct A).toLinearMap)).IsFullLength,
        ∀ {k : ℕ} (G : (i : Fin t) → Matrix (Fin k) (Fin (n i)) E),
          (flatCode C).IsGeneratorMatrix (blockMatrix G) →
            ∀ i : Fin t, LinearIndependent F (G i).col,
        ∀ c ∈ sumRankDual C, c ≠ 0 → 1 < vecSumRankWeight F c ] := by
  have h12 := isVecSumRankNondegenerate_iff_forall_blockAct_isFullLength (F := F) C
  have h13_all := isVecSumRankNondegenerate_iff_forall_generatorMatrix_linearIndependent (F := F) C
  have h14 := isVecSumRankNondegenerate_iff_forall_dual_weight_gt_one (F := F) C
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 → 3 := fun hnd k G hG i ↦ h13_all.mp hnd G hG i
  tfae_have 3 → 2 := fun hfin ↦ blockAct_isFullLength_of_genColIndep (F := F) (@hfin _)
  tfae_have 1 ↔ 4 := h14
  tfae_finish

theorem isVecSumRankNondegenerate_iff_one_lt_minDist_dual {t : ℕ} {n : Fin t → ℕ}
    {C : Submodule E (VecSumRank E n)} (hdual : sumRankDual C ≠ ⊥) :
    IsVecSumRankNondegenerate F C ↔ 1 < vecCodeMinDist F (sumRankDual C) := by
  rw [isVecSumRankNondegenerate_iff_forall_dual_weight_gt_one]
  refine ⟨fun h ↦ ?_, fun h c hc hc0 ↦ lt_of_lt_of_le h (vecCodeMinDist_le hc hc0)⟩
  obtain ⟨c, hc, hc0, hwt⟩ := exists_vecSumRankWeight_eq_vecCodeMinDist (F := F) hdual
  exact hwt ▸ h c hc hc0

end SupportsAndNondegeneracy

/-! ### 5. Non-vacuity witness: a `[ (2, 1), 2, 2 ]_{4/2}` MSRD nondegenerate code -/

section ConcreteWitness

private abbrev witnessLen : Fin 2 → ℕ := fun i ↦ match i with | 0 => 2 | 1 => 1

private theorem witnessLen_eq : witnessLen = ![2, 1] := by ext i; fin_cases i <;> rfl

private theorem exists_primitive_gf4 : ∃ α : GaloisField 2 2, α ≠ 0 ∧ α ≠ 1 := by
  classical
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 2 two_ne_zero
  have hsub : (Finset.univ \ ({0, 1} : Finset (GaloisField 2 2))).Nonempty := by
    rw [← Finset.card_pos]
    have hle := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (GaloisField 2 2)) {0, 1}
    have hinter : (Finset.univ ∩ ({0, 1} : Finset (GaloisField 2 2))).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
    rw [Finset.card_univ, hcard] at hle; omega
  obtain ⟨α, hα⟩ := hsub
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    not_or, true_and] at hα
  exact ⟨α, hα.1, hα.2⟩

private theorem gf4_linIndep {β : GaloisField 2 2} (h0 : β ≠ 0) (h1 : β ≠ 1) :
    LinearIndependent (ZMod 2) ![1, β] := by
  rw [Fintype.linearIndependent_iff]; intro f hf
  have hchar2 : (2 : GaloisField 2 2) = 0 := CharTwo.two_eq_zero
  have hsum : f 0 • (1 : GaloisField 2 2) + f 1 • β = 0 := by simpa [Fin.sum_univ_two] using hf
  have hZ2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦ by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hab : f 0 = 0 ∧ f 1 = 0 := by
    rcases hZ2 (f 0) with h0f | h0f <;> rcases hZ2 (f 1) with h1f | h1f
    · exact ⟨h0f, h1f⟩
    · simp only [h0f, h1f, zero_smul, one_smul, zero_add] at hsum; exact absurd hsum h0
    · simp only [h0f, h1f, zero_smul, one_smul, add_zero] at hsum; exact absurd hsum one_ne_zero
    · simp only [h0f, h1f, one_smul] at hsum; exfalso; apply h1
      calc β = (1 + 1) + β := by rw [one_add_one_eq_two, hchar2, zero_add]
        _ = 1 + (1 + β) := by ring
        _ = 1 := by rw [hsum, add_zero]
  intro i; fin_cases i <;> [exact hab.1; exact hab.2]

private theorem vecRank_gf4_pair {β : GaloisField 2 2} (h0 : β ≠ 0) (h1 : β ≠ 1) :
    vecRank (ZMod 2) (![1, β] : Fin 2 → GaloisField 2 2) = 2 := by
  rw [vecRank_def, finrank_span_eq_card (gf4_linIndep h0 h1), Fintype.card_fin]

/-- Concrete non-vacuity witness: there exists a `2`-dimensional nondegenerate MSRD code
in `VecSumRank (GaloisField 2 2) ![2, 1]` over `ZMod 2` with minimum sum-rank distance `2`,
non-constant codeword weights (`2` and `3`), and full supports on both blocks. -/
theorem exists_nondegenerate_msrd_witness_gf4 :
    ∃ C : Submodule (GaloisField 2 2) (VecSumRank (GaloisField 2 2) ![2, 1]),
      Module.finrank (GaloisField 2 2) C = 2 ∧
      IsVecSumRankNondegenerate (ZMod 2) C ∧
      vecCodeMinDist (ZMod 2) C = 2 ∧
      IsMSRD (ZMod 2) C ∧
      (∃ x ∈ C, vecSumRankWeight (ZMod 2) x = 2) ∧
      (∃ y ∈ C, vecSumRankWeight (ZMod 2) y = 3) := by
  rw [← witnessLen_eq]
  obtain ⟨α, hα0, hα1⟩ := exists_primitive_gf4
  have hchar2 : (2 : GaloisField 2 2) = 0 := CharTwo.two_eq_zero
  have hα1_0 : α + 1 ≠ 0 := fun h ↦ hα1 (by
    calc α = (α + 1) + 1 := by rw [add_assoc, one_add_one_eq_two, hchar2, add_zero]
      _ = 1 := by rw [h, zero_add])
  have hα1_1 : α + 1 ≠ 1 := fun h ↦ hα0 (by
    calc α = (α + 1) + 1 := by rw [add_assoc, one_add_one_eq_two, hchar2, add_zero]
      _ = 0 := by rw [h, one_add_one_eq_two, hchar2])
  let E := GaloisField 2 2
  let g₀ : VecSumRank E witnessLen := fun i ↦ match i with | 0 => ![1, α] | 1 => ![0]
  let g₁ : VecSumRank E witnessLen := fun i ↦ match i with | 0 => ![0, 1] | 1 => ![1]
  let C : Submodule E (VecSumRank E witnessLen) := Submodule.span E {g₀, g₁}
  have hli : LinearIndependent E ![g₀, g₁] := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have h0 := congrFun (congrFun ha 0) ⟨0, by decide⟩
    have h1 := congrFun (congrFun ha 1) ⟨0, by decide⟩
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, g₀, g₁, Fin.isValue, Pi.zero_apply] at h0 h1
    have ha0 : a 0 = 0 := by simpa using h0
    have ha1 : a 1 = 0 := by simpa using h1
    intro i; fin_cases i <;> [exact ha0; exact ha1]
  have hspan : C = Submodule.span E (Set.range ![g₀, g₁]) := by
    have hr : Set.range ![g₀, g₁] = {g₀, g₁} := by ext x; simp [or_comm]
    rw [hr]
  have hdim : Module.finrank E C = 2 := by rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]
  have hg₀_mem : g₀ ∈ C := Submodule.subset_span (by simp)
  have hg₁_mem : g₁ ∈ C := Submodule.subset_span (by simp)
  have h1_sing : (![1] : Fin 1 → E) = Pi.single 0 1 := funext fun j ↦ by fin_cases j; rfl
  have h0_sing : (![0] : Fin 1 → E) = 0 := funext fun j ↦ by fin_cases j; rfl
  have hwt_g₀ : vecSumRankWeight (ZMod 2) g₀ = 2 := by
    rw [vecSumRankWeight_def, Fin.sum_univ_two]
    change vecRank (ZMod 2) (![1, α] : Fin 2 → E) + vecRank (ZMod 2) (![0] : Fin 1 → E) = 2
    rw [vecRank_gf4_pair hα0 hα1, h0_sing, vecRank_zero]
  have hwt_sum : vecSumRankWeight (ZMod 2) (g₀ + g₁) = 3 := by
    rw [vecSumRankWeight_def, Fin.sum_univ_two]
    have hs0 : (g₀ + g₁) 0 = (![1, α + 1] : Fin 2 → E) := funext fun j ↦ by
      fin_cases j <;> simp [g₀, g₁]
    have hs1 : (g₀ + g₁) 1 = (![1] : Fin 1 → E) := funext fun j ↦ by fin_cases j; simp [g₀, g₁]
    change vecRank (ZMod 2) ((g₀ + g₁) 0) + vecRank (ZMod 2) ((g₀ + g₁) 1) = 3
    rw [hs0, hs1, vecRank_gf4_pair hα1_0 hα1_1, h1_sing, vecRank_piSingle_one]
  have hnd : IsVecSumRankNondegenerate (ZMod 2) C := by
    intro i; fin_cases i
    · refine top_unique (le_trans ?_ (le_biSup (fun c ↦ vecSumRankSupport (ZMod 2) c 0) hg₀_mem))
      refine (Submodule.eq_top_of_finrank_eq ?_).ge
      rw [vecSumRankSupport, finrank_vecBlockSupport, Module.finrank_fin_fun]
      exact vecRank_gf4_pair hα0 hα1
    · refine top_unique (le_trans ?_ (le_biSup (fun c ↦ vecSumRankSupport (ZMod 2) c 1) hg₁_mem))
      refine (Submodule.eq_top_of_finrank_eq ?_).ge
      rw [vecSumRankSupport, finrank_vecBlockSupport, Module.finrank_fin_fun]
      change vecRank (ZMod 2) (![1] : Fin 1 → E) = 1
      rw [h1_sing, vecRank_piSingle_one]
  have hge2 : ∀ x ∈ C, x ≠ 0 → 2 ≤ vecSumRankWeight (ZMod 2) x := by
    intro x hx hx0
    have hmem : x ∈ Submodule.span E ({g₀, g₁} : Set (VecSumRank E witnessLen)) := hx
    rw [Set.pair_comm, Submodule.mem_span_insert] at hmem
    obtain ⟨c₁, y, hy, rfl⟩ := hmem
    rw [Submodule.mem_span_singleton] at hy; obtain ⟨c₀, rfl⟩ := hy
    by_cases hc₁ : c₁ = 0
    · subst hc₁; have hc₀ : c₀ ≠ 0 := fun h ↦ hx0 (by simp [h])
      rw [zero_smul, zero_add, vecSumRankWeight_smul hc₀, hwt_g₀]
    · rw [vecSumRankWeight_def, Fin.sum_univ_two]
      have hx1 : (c₁ • g₁ + c₀ • g₀) 1 = c₁ • (![1] : Fin 1 → E) := funext fun j ↦ by
        fin_cases j; simp [g₀, g₁]
      have hrk1 : vecRank (ZMod 2) ((c₁ • g₁ + c₀ • g₀) 1) = 1 := by
        rw [hx1, vecRank_smul hc₁, h1_sing, vecRank_piSingle_one]
      have hx0_blk : (c₁ • g₁ + c₀ • g₀) 0 ≠ 0 := fun h0 ↦ by
        have h00 : c₀ = 0 := by simpa [g₀, g₁] using congrFun h0 ⟨0, by decide⟩
        have h01 : c₁ + c₀ * α = 0 := by simpa [g₀, g₁] using congrFun h0 ⟨1, by decide⟩
        rw [h00, zero_mul, add_zero] at h01
        exact hc₁ h01
      have hrk0_pos : 0 < vecRank (ZMod 2) ((c₁ • g₁ + c₀ • g₀) 0) :=
        Nat.pos_of_ne_zero fun h0 ↦ hx0_blk (vecRank_eq_zero_iff.mp h0)
      omega
  have hg₀0 : g₀ ≠ 0 := fun h0 ↦ by
    have h1 : (1 : E) = 0 := by simpa [g₀] using congrFun (congrFun h0 (0 : Fin 2)) ⟨0, by decide⟩
    exact one_ne_zero h1
  have hd_eq : vecCodeMinDist (ZMod 2) C = 2 := by
    refine le_antisymm ((vecCodeMinDist_le hg₀_mem hg₀0).trans_eq hwt_g₀) ?_
    have hCne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; exact absurd hdim (by decide)
    obtain ⟨x, hx, hx0, hwt⟩ := exists_vecSumRankWeight_eq_vecCodeMinDist (F := ZMod 2) hCne
    exact hwt ▸ hge2 x hx hx0
  have hmsrd : IsMSRD (ZMod 2) C := by
    rw [isMSRD_def, hdim, hd_eq, Fin.sum_univ_two]; decide
  exact ⟨C, hdim, hnd, hd_eq, hmsrd, ⟨g₀, hg₀_mem, hwt_g₀⟩,
    ⟨g₀ + g₁, C.add_mem hg₀_mem hg₁_mem, hwt_sum⟩⟩

end ConcreteWitness

end Papers.arxiv_2112_04989
