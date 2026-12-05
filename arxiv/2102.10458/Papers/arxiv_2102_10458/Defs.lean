module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, "Efficient
   Tomography of Non-Interacting Fermion States", arXiv:2102.10458,
   https://arxiv.org/abs/2102.10458. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Order.Hom.PowersetCard
public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic

import CslibFrontier.Foundations.LinearAlgebra.Matrix.CauchyBinet
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Core Definitions for Non-Interacting Fermion Distributions

This module formalizes the foundational objects of Sections 1.1 and 1.3 of
Scott Aaronson and Sabee Grewal, *"Efficient Learning of Non-Interacting Fermion Distributions"*
(`arXiv:2102.10458`):

* The configuration space `FermionConfig m n` (`Λ_{m,n}`) of `n` fermions in `m` modes,
  represented canonically by `Set.powersetCard (Fin m) n` (`#Λ_{m,n} = m.choose n`).
* Column-orthonormal matrices `IsColOrthonormal A` (`Aᴴ * A = 1`) and rank-`n` fermionic kernel
  matrices `IsFermionKernel m n K` (`∃ A, Aᴴ * A = 1 ∧ K = A * Aᴴ`), proved equivalent to
  Hermitian idempotent matrices of trace `n`.
* The `n`-fermion unitary lift / compound matrix `fermionLift n X` (`φ(X)_{S,T} = det(X_{S,T})`,
  equation `eq:hom` at `main.tex:616`), proved multiplicative via Cauchy–Binet
  (`Matrix.det_mul_eq_sum_powersetCard`), and the state vector `fermionState A` (`φ(A)`).
* The non-interacting fermion probability distribution `fermionDist A hA` (`𝒟_K`, `PMF`), proved
  invariant under right unitary transformations `A ↦ A * R`, giving the kernel-indexed distribution
  `fermionDistOfKernel K hK`.
* The exact `k`-mode marginal formula (`sum_fermionDist_subset_eq_det`, `main.tex:643`), its
  1-mode and 2-mode specializations, and the linear-functional variance bound for determinantal
  fermion distributions (`fermionDist_linear_var_le`).

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_10458

open Matrix Finset
open Set.powersetCard
open scoped MatrixOrder ComplexOrder BigOperators NNReal ENNReal

/-! ### Configuration space `Λ_{m,n}` -/

/-- The set `Λ_{m,n}` of occupation configurations of `n` fermions in `m` modes, represented as
`n`-element subsets of `Fin m`. -/
abbrev FermionConfig (m n : ℕ) : Type := Set.powersetCard (Fin m) n

/-- The canonical strictly increasing enumeration `Fin n ↪o Fin m` of the occupied modes in a
configuration `S : FermionConfig m n`. -/
noncomputable def configEnum {m n : ℕ} (S : FermionConfig m n) : Fin n ↪o Fin m :=
  Set.powersetCard.ofFinEmbEquiv.symm S

/-- The number of configurations in `Λ_{m,n}` is `m.choose n` (`main.tex:578`). -/
theorem card_fermionConfig (m n : ℕ) :
    Fintype.card (FermionConfig m n) = m.choose n := by
  have h1 :
      Fintype.card (FermionConfig m n) =
        Fintype.card (Finset.powersetCard n (Finset.univ : Finset (Fin m))) := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun S => ⟨S.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.prop⟩⟩
        invFun := fun s => ⟨s.val, (Finset.mem_powersetCard.mp s.prop).2⟩
        left_inv := fun S => Subtype.ext rfl
        right_inv := fun s => Subtype.ext rfl }
  rw [h1, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The standard initial configuration `1_n = {0, 1, ..., n - 1}` for `n ≤ m` (`main.tex:629`). -/
noncomputable def initialConfig {m n : ℕ} (hnm : n ≤ m) : FermionConfig m n :=
  Set.powersetCard.ofFinEmbEquiv (Fin.castLEOrderEmb hnm)

/-- The increasing enumeration of `initialConfig hnm` is `Fin.castLE hnm`. -/
@[simp]
theorem configEnum_initialConfig {m n : ℕ} (hnm : n ≤ m) (i : Fin n) :
    configEnum (initialConfig hnm) i = Fin.castLE hnm i := by
  simp [configEnum, initialConfig]

/-- Membership in `S.val` is equivalent to lying in the range of `configEnum S`. -/
theorem mem_config_iff_exists_configEnum {m n : ℕ} (S : FermionConfig m n) (i : Fin m) :
    i ∈ S.val ↔ ∃ j : Fin n, configEnum S j = i := by
  change i ∈ S ↔ i ∈ Set.range (configEnum S)
  exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S i).symm

/-- `configEnum S` is injective. -/
theorem configEnum_injective {m n : ℕ} (S : FermionConfig m n) :
    Function.Injective (configEnum S) :=
  (configEnum S).injective

/-! ### Column-orthonormal matrices and fermionic kernels -/

/-- A complex `m × n` matrix `A` is column-orthonormal when `Aᴴ * A = 1` (`main.tex:412`). -/
def IsColOrthonormal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : Prop :=
  Aᴴ * A = 1

/-- Characterization of column-orthonormality as `Aᴴ * A = 1`. -/
theorem isColOrthonormal_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    IsColOrthonormal A ↔ Aᴴ * A = 1 := by
  rfl

/-- A column-orthonormal matrix satisfies `Aᴴ * A = 1`. -/
theorem IsColOrthonormal.conjTranspose_mul_self {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hA : IsColOrthonormal A) : Aᴴ * A = 1 :=
  hA

/-- Left multiplication by a unitary matrix preserves column-orthonormality. -/
theorem IsColOrthonormal.unitary_mul {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hA : IsColOrthonormal A) (V : Matrix.unitaryGroup (Fin m) ℂ) :
    IsColOrthonormal ((V : Matrix (Fin m) (Fin m) ℂ) * A) := by
  unfold IsColOrthonormal at hA ⊢
  have hV : (V : Matrix (Fin m) (Fin m) ℂ)ᴴ * (V : Matrix (Fin m) (Fin m) ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp V.property
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (V : Matrix (Fin m) (Fin m) ℂ)ᴴ (V : Matrix (Fin m) (Fin m) ℂ) A,
    hV, Matrix.one_mul, hA]

/-- Right multiplication by a unitary matrix preserves column-orthonormality. -/
theorem IsColOrthonormal.mul_unitary {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hA : IsColOrthonormal A) (R : Matrix.unitaryGroup (Fin n) ℂ) :
    IsColOrthonormal (A * (R : Matrix (Fin n) (Fin n) ℂ)) := by
  unfold IsColOrthonormal at hA ⊢
  have hR : (R : Matrix (Fin n) (Fin n) ℂ)ᴴ * (R : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp R.property
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A, hA, Matrix.one_mul, hR]

/-- The first `n` columns of an `m × m` unitary matrix form an `m × n` column-orthonormal matrix
(`main.tex:412`). -/
theorem isColOrthonormal_firstCols {m n : ℕ} (hnm : n ≤ m) (U : Matrix.unitaryGroup (Fin m) ℂ) :
    IsColOrthonormal ((U : Matrix (Fin m) (Fin m) ℂ).submatrix id (Fin.castLE hnm)) := by
  unfold IsColOrthonormal
  have hU : (U : Matrix (Fin m) (Fin m) ℂ)ᴴ * (U : Matrix (Fin m) (Fin m) ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp U.property
  ext i j
  have hij := congrFun (congrFun hU (Fin.castLE hnm i)) (Fin.castLE hnm j)
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.one_apply,
    Fin.ext_iff] using hij

/-- A column-orthonormal matrix acts as an `ℓ²` isometry on `EuclideanSpace ℂ (Fin n)`. -/
theorem IsColOrthonormal.norm_toEuclideanLin {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hA : IsColOrthonormal A) (x : EuclideanSpace ℂ (Fin n)) :
    ‖Matrix.toEuclideanLin A x‖ = ‖x‖ := by
  have hsq : ‖Matrix.toEuclideanLin A x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hinner :
        inner ℂ (Matrix.toEuclideanLin A x) (Matrix.toEuclideanLin A x) = inner ℂ x x := by
      rw [← LinearMap.adjoint_inner_right (Matrix.toEuclideanLin A)]
      have hcomp :
          LinearMap.adjoint (Matrix.toEuclideanLin A) (Matrix.toEuclideanLin A x) =
            Matrix.toEuclideanLin (Aᴴ * A) x := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
        change (Matrix.toLpLin 2 2 Aᴴ) (Matrix.toLpLin 2 2 A x) = Matrix.toLpLin 2 2 (Aᴴ * A) x
        rw [Matrix.toLpLin_mul_same]
        rfl
      rw [hcomp, hA]
      simp [Matrix.toEuclideanLin]
    have hre : RCLike.re (inner ℂ (Matrix.toEuclideanLin A x) (Matrix.toEuclideanLin A x)) =
        RCLike.re (inner ℂ x x) := congrArg RCLike.re hinner
    rwa [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hre
  nlinarith [norm_nonneg (Matrix.toEuclideanLin A x), norm_nonneg x]

/-- Every column of a column-orthonormal matrix has Euclidean norm `1`. -/
theorem IsColOrthonormal.col_norm_sq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hA : IsColOrthonormal A) (j : Fin n) :
    ∑ i : Fin m, ‖A i j‖ ^ 2 = 1 := by
  have hjj := congrFun (congrFun hA j) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hjj
  have hre := congrArg Complex.re hjj
  simp only [Complex.re_sum, Complex.one_re] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Every column-orthonormal matrix has spectral norm at most `1`. -/
theorem IsColOrthonormal.spectralOpNorm_le_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hA : IsColOrthonormal A) :
    Matrix.OrderedSVD.spectralOpNorm A ≤ 1 := by
  rw [Matrix.OrderedSVD.spectralOpNorm_eq_opNorm_toEuclideanLin]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  simpa [one_mul] using (hA.norm_toEuclideanLin x).le

/-- Every column-orthonormal matrix with `0 < n` has spectral norm equal to `1`. -/
theorem IsColOrthonormal.spectralOpNorm_eq_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hA : IsColOrthonormal A) (hn : 0 < n) :
    Matrix.OrderedSVD.spectralOpNorm A = 1 := by
  refine le_antisymm hA.spectralOpNorm_le_one ?_
  let e : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℂ)
  have he : ‖e‖ = 1 := by simp [e]
  have hle := Matrix.OrderedSVD.norm_toEuclideanLin_le_spectralOpNorm_mul A e
  rw [hA.norm_toEuclideanLin, he, mul_one] at hle
  exact hle

/-- A column-orthonormal `m × n` matrix forces `n ≤ m`. -/
theorem IsColOrthonormal.le_rows {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hA : IsColOrthonormal A) : n ≤ m := by
  have hinj : Function.Injective (Matrix.toEuclideanLin A) := by
    intro x y hxy
    have h0 : ‖Matrix.toEuclideanLin A (x - y)‖ = 0 := by
      rw [map_sub, hxy, sub_self, norm_zero]
    rw [hA.norm_toEuclideanLin] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using hle

/-- Every column-orthonormal `m × n` matrix has all ordered singular values equal to `1`. -/
theorem IsColOrthonormal.singVal_eq_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hA : IsColOrthonormal A) (k : Fin (min m n)) :
    Matrix.OrderedSVD.singVal A k = 1 := by
  have hle : Matrix.OrderedSVD.singVal A k ≤ 1 :=
    (Matrix.OrderedSVD.singVal_le_spectralOpNorm A k).trans hA.spectralOpNorm_le_one
  have hge : 1 ≤ Matrix.OrderedSVD.singVal A k := by
    obtain ⟨W, hW_rank, hW⟩ :=
      Matrix.OrderedSVD.exists_submodule_forall_unit_norm_apply_le_singVal A k
    have hpos : 0 < Module.finrank ℂ W := by
      have hk : (k : ℕ) < n := lt_of_lt_of_le k.isLt (Nat.min_le_right m n)
      omega
    have hnt : Nontrivial W := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨⟨x, hxW⟩, hx0⟩ := exists_ne (0 : W)
    have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (by simpa using hx0)
    let u : EuclideanSpace ℂ (Fin n) := (‖x‖⁻¹ : ℂ) • x
    have huW : u ∈ W := W.smul_mem _ hxW
    have hunorm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hxn]
    have h1 := hW u huW hunorm
    rwa [hA.norm_toEuclideanLin, hunorm] at h1
  exact le_antisymm hle hge

/-- A matrix `K : Matrix (Fin m) (Fin m) ℂ` is an `n`-fermion kernel matrix if `K = A * Aᴴ` for
some column-orthonormal `m × n` matrix `A` (`main.tex:413, 630`). -/
def IsFermionKernel (m n : ℕ) (K : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∃ A : Matrix (Fin m) (Fin n) ℂ, IsColOrthonormal A ∧ K = A * Aᴴ

/-- Any `n`-fermion kernel factors as `A * Aᴴ` for some column-orthonormal `m × n` matrix `A`. -/
theorem IsFermionKernel.exists_factorization {m n : ℕ} {K : Matrix (Fin m) (Fin m) ℂ}
    (hK : IsFermionKernel m n K) :
    ∃ A : Matrix (Fin m) (Fin n) ℂ, IsColOrthonormal A ∧ K = A * Aᴴ := hK

/-- `A * Aᴴ` is a fermionic kernel whenever `A` is column-orthonormal. -/
theorem IsColOrthonormal.isFermionKernel {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hA : IsColOrthonormal A) : IsFermionKernel m n (A * Aᴴ) :=
  ⟨A, hA, rfl⟩

private theorem isHermitian_mul_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    (A * Aᴴ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- If `A` is column-orthonormal, `K = A * Aᴴ` is a Hermitian positive semidefinite idempotent
matrix of trace `n` (`main.tex:645`). -/
theorem IsColOrthonormal.kernel_properties {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hA : IsColOrthonormal A) :
    (A * Aᴴ).IsHermitian ∧ (A * Aᴴ).PosSemidef ∧ (A * Aᴴ) * (A * Aᴴ) = A * Aᴴ ∧
      (A * Aᴴ).trace = (n : ℂ) := by
  refine ⟨isHermitian_mul_conjTranspose A, Matrix.posSemidef_self_mul_conjTranspose A, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A, hA, Matrix.one_mul]
  · rw [Matrix.trace_mul_comm, hA, Matrix.trace_one, Fintype.card_fin]

/-- Right unitary invariance of the kernel: `(A * R) * (A * R)ᴴ = A * Aᴴ` (`main.tex:647`). -/
theorem mul_unitary_gram_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (R : Matrix.unitaryGroup (Fin n) ℂ) :
    (A * (R : Matrix (Fin n) (Fin n) ℂ)) * (A * (R : Matrix (Fin n) (Fin n) ℂ))ᴴ = A * Aᴴ := by
  have hR : (R : Matrix (Fin n) (Fin n) ℂ) * (R : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp R.property
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (R : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin n) (Fin n) ℂ)ᴴ Aᴴ,
    hR, Matrix.one_mul]

/-- Unitary evolution preserves fermionic kernels (`K ↦ V * K * Vᴴ`, `main.tex:654`). -/
theorem IsFermionKernel.conj_unitary {m n : ℕ} {K : Matrix (Fin m) (Fin m) ℂ}
    (hK : IsFermionKernel m n K) (V : Matrix.unitaryGroup (Fin m) ℂ) :
    IsFermionKernel m n ((V : Matrix (Fin m) (Fin m) ℂ) * K * (V : Matrix (Fin m) (Fin m) ℂ)ᴴ) := by
  obtain ⟨A, hA, rfl⟩ := hK
  refine ⟨(V : Matrix (Fin m) (Fin m) ℂ) * A, hA.unitary_mul V, ?_⟩
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Every diagonal entry of a fermionic kernel `K = A * Aᴴ` is real and lies in `[0, 1]`. -/
theorem IsColOrthonormal.kernel_diag_mem_Icc {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hA : IsColOrthonormal A) (i : Fin m) :
    ((A * Aᴴ) i i).im = 0 ∧ ((A * Aᴴ) i i).re ∈ Set.Icc (0 : ℝ) 1 := by
  have hK := hA.kernel_properties
  have hdiag : (0 : ℂ) ≤ (A * Aᴴ) i i := hK.2.1.diag_nonneg
  have hre_nonneg : 0 ≤ ((A * Aᴴ) i i).re := (Complex.nonneg_iff.mp hdiag).1
  have him : ((A * Aᴴ) i i).im = 0 := (Complex.nonneg_iff.mp hdiag).2.symm
  have hle_one : ((A * Aᴴ) i i).re ≤ 1 := by
    have hKsq : ((A * Aᴴ) * (A * Aᴴ)) i i = (A * Aᴴ) i i := congrFun (congrFun hK.2.2.1 i) i
    have hsum : ((A * Aᴴ) i i).re = ∑ j : Fin m, ‖(A * Aᴴ) i j‖ ^ 2 := by
      rw [← hKsq, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hji : (A * Aᴴ) j i = star ((A * Aᴴ) i j) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hK.1.eq j) i).symm
      rw [hji, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hsq_le : ((A * Aᴴ) i i).re ^ 2 ≤ ((A * Aᴴ) i i).re := by
      have hterm : ‖(A * Aᴴ) i i‖ ^ 2 ≤ ∑ j : Fin m, ‖(A * Aᴴ) i j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j => ‖(A * Aᴴ) i j‖ ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i)
      rw [← hsum] at hterm
      have hnorm : ‖(A * Aᴴ) i i‖ = ((A * Aᴴ) i i).re := by
        rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero, ← sq,
          Real.sqrt_sq hre_nonneg]
      rwa [hnorm] at hterm
    nlinarith
  exact ⟨him, hre_nonneg, hle_one⟩

/-- Characterization of fermionic kernels: `K` is an `n`-fermion kernel if and only if `K` is
Hermitian, idempotent (`K * K = K`), and has trace `n` (`main.tex:645`). -/
theorem isFermionKernel_iff {m n : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) :
    IsFermionKernel m n K ↔ K.IsHermitian ∧ K * K = K ∧ K.trace = (n : ℂ) := by
  constructor
  · rintro ⟨A, hA, rfl⟩
    have h := hA.kernel_properties
    exact ⟨h.1, h.2.2.1, h.2.2.2⟩
  · rintro ⟨hHerm, hIdem, hTr⟩
    let U : Matrix (Fin m) (Fin m) ℂ := hHerm.eigenvectorUnitary
    have hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ := hHerm.eigenvectorUnitary.property
    have hSpec := hHerm.spectral_theorem
    have heig01 : ∀ i : Fin m, hHerm.eigenvalues i = 0 ∨ hHerm.eigenvalues i = 1 := by
      intro i
      have hD : Unitary.conjStarAlgAut ℂ _ (star hHerm.eigenvectorUnitary) K =
          Matrix.diagonal ((RCLike.ofReal (K := ℂ)) ∘ hHerm.eigenvalues) :=
        hHerm.conjStarAlgAut_star_eigenvectorUnitary
      have hD2 :
          Matrix.diagonal ((RCLike.ofReal (K := ℂ)) ∘ hHerm.eigenvalues) *
            Matrix.diagonal ((RCLike.ofReal (K := ℂ)) ∘ hHerm.eigenvalues) =
          Matrix.diagonal ((RCLike.ofReal (K := ℂ)) ∘ hHerm.eigenvalues) := by
        rw [← hD, ← map_mul, hIdem]
      have hii := congrFun (congrFun hD2 i) i
      simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal] at hii
      have hre : hHerm.eigenvalues i * hHerm.eigenvalues i = hHerm.eigenvalues i := by
        exact_mod_cast hii
      rcases mul_eq_zero.mp (by linarith : hHerm.eigenvalues i * (hHerm.eigenvalues i - 1) = 0) with
        h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    classical
    let s : Finset (Fin m) := Finset.univ.filter fun i => hHerm.eigenvalues i = 1
    have hcard : s.card = n := by
      have htrK : K.trace = ∑ i : Fin m, (hHerm.eigenvalues i : ℂ) := by
        simpa [RCLike.ofReal_eq_complex_ofReal] using hHerm.trace_eq_sum_eigenvalues
      rw [hTr] at htrK
      have hsum_re : (n : ℝ) = ∑ i : Fin m, hHerm.eigenvalues i := by
        have := congrArg Complex.re htrK
        simpa [Complex.re_sum] using this
      have hsum_s : ∑ i : Fin m, hHerm.eigenvalues i = (s.card : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => hHerm.eigenvalues i = 1)]
        have h1 : ∑ i ∈ s, hHerm.eigenvalues i = (s.card : ℝ) := by
          calc ∑ i ∈ s, hHerm.eigenvalues i = ∑ _i ∈ s, (1 : ℝ) :=
                Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
            _ = (s.card : ℝ) := by simp
        have h0 : ∑ i ∈ Finset.univ.filter (fun i => ¬hHerm.eigenvalues i = 1),
            hHerm.eigenvalues i = 0 :=
          Finset.sum_eq_zero fun i hi =>
            (heig01 i).resolve_right (Finset.mem_filter.mp hi).2
        linarith
      exact_mod_cast (hsum_s.symm.trans hsum_re.symm)
    let e : Fin n ≃ s := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
    let A : Matrix (Fin m) (Fin n) ℂ := U.submatrix id (fun j => (e j).val)
    refine ⟨A, ?_, ?_⟩
    · unfold IsColOrthonormal
      have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
      ext j k
      simp only [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
      rw [show (∑ i : Fin m, star (U i (e j).val) * U i (e k).val) = (Uᴴ * U) (e j).val (e k).val by
        rfl, hUU, Matrix.one_apply, Matrix.one_apply]
      have hinj : ((e j).val = (e k).val) ↔ (j = k) := by
        constructor
        · intro h; exact e.injective (Subtype.ext h)
        · rintro rfl; rfl
      simp [hinj]
    · have hU' : U * Matrix.diagonal ((RCLike.ofReal (K := ℂ)) ∘ hHerm.eigenvalues) * Uᴴ = K := by
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hSpec.symm
      rw [← hU']
      ext a b
      have hmul_diag :
          (U * Matrix.diagonal ((RCLike.ofReal (K := ℂ)) ∘ hHerm.eigenvalues) * Uᴴ) a b =
            ∑ x : Fin m, U a x * (hHerm.eigenvalues x : ℂ) * star (U b x) := by
        rw [Matrix.mul_apply]
        simp_rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Function.comp_apply,
          RCLike.ofReal_eq_complex_ofReal]
      rw [hmul_diag]
      have hsplit :
          ∑ x : Fin m, U a x * (hHerm.eigenvalues x : ℂ) * star (U b x) =
            ∑ x ∈ s, U a x * star (U b x) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => hHerm.eigenvalues i = 1)]
        have h1 :
            ∑ x ∈ s, U a x * (hHerm.eigenvalues x : ℂ) * star (U b x) =
              ∑ x ∈ s, U a x * star (U b x) :=
          Finset.sum_congr rfl fun x hx => by
            rw [(Finset.mem_filter.mp hx).2]; simp
        have h0 :
            ∑ x ∈ Finset.univ.filter (fun i => ¬hHerm.eigenvalues i = 1),
              U a x * (hHerm.eigenvalues x : ℂ) * star (U b x) = 0 :=
          Finset.sum_eq_zero fun x hx => by
            rw [(heig01 x).resolve_right (Finset.mem_filter.mp hx).2]; simp
        rw [h1, h0, add_zero]
      rw [hsplit]
      symm
      calc (A * Aᴴ) a b
          = ∑ j : Fin n, U a (e j).val * star (U b (e j).val) := by
            simp [A, Matrix.mul_apply, Matrix.conjTranspose_apply]
        _ = ∑ x : s, U a x.val * star (U b x.val) :=
            Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = ∑ x ∈ s, U a x * star (U b x) :=
            Finset.sum_coe_sort s (fun x => U a x * star (U b x))

/-! ### Fermion unitary lift `φ(X)` and state vector `φ(A)` -/

/-- The `n`-fermion compound / lift matrix `φ(X)` of an `a × b` matrix `X`, with `(S, T)` entry
`det(X_{S, T})` (`main.tex:616, 766`). -/
noncomputable def fermionLift {a b : ℕ} (n : ℕ) (X : Matrix (Fin a) (Fin b) ℂ) :
    Matrix (FermionConfig a n) (FermionConfig b n) ℂ :=
  fun S T => (X.submatrix (configEnum S) (configEnum T)).det

/-- Entry formula for `fermionLift`. -/
theorem fermionLift_apply {a b : ℕ} (n : ℕ) (X : Matrix (Fin a) (Fin b) ℂ)
    (S : FermionConfig a n) (T : FermionConfig b n) :
    fermionLift n X S T = (X.submatrix (configEnum S) (configEnum T)).det := by
  rfl

/-- `fermionLift n` is multiplicative by the Cauchy–Binet formula (`main.tex:613, 834`). -/
theorem fermionLift_mul {a b c : ℕ} (n : ℕ) (X : Matrix (Fin a) (Fin b) ℂ)
    (Y : Matrix (Fin b) (Fin c) ℂ) :
    fermionLift n (X * Y) = fermionLift n X * fermionLift n Y := by
  ext S T
  simp only [fermionLift_apply, Matrix.mul_apply]
  have hsub : (X * Y).submatrix (configEnum S) (configEnum T) =
      X.submatrix (configEnum S) id * Y.submatrix id (configEnum T) := by
    ext i j; simp [Matrix.mul_apply]
  rw [hsub]
  simpa [configEnum, Matrix.submatrix_submatrix] using
    Matrix.det_mul_eq_sum_powersetCard
      (X.submatrix (configEnum S) id) (Y.submatrix id (configEnum T))

/-- `fermionLift n` sends the identity matrix to the identity matrix. -/
theorem fermionLift_one (m n : ℕ) :
    fermionLift n (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  ext S T
  by_cases hST : S = T
  · subst hST
    simp only [fermionLift_apply, Matrix.one_apply_eq]
    have hsub : (1 : Matrix (Fin m) (Fin m) ℂ).submatrix (configEnum S) (configEnum S) = 1 := by
      ext i j
      simp [Matrix.submatrix_apply, Matrix.one_apply, (configEnum S).injective.eq_iff]
    rw [hsub, Matrix.det_one]
  · simp only [fermionLift_apply, Matrix.one_apply_ne hST]
    have hne : S.val ≠ T.val := fun h => hST (Subtype.ext h)
    have hnot : ¬ (S.val ⊆ T.val) := by
      intro hsub
      exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [S.prop, T.prop]))
    obtain ⟨x, hxS, hxT⟩ := Finset.not_subset.mp hnot
    obtain ⟨i, rfl⟩ := (mem_config_iff_exists_configEnum S x).mp hxS
    refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
    simp only [Matrix.submatrix_apply, Matrix.one_apply]
    have hneq : configEnum S i ≠ configEnum T j := fun heq =>
      hxT ((mem_config_iff_exists_configEnum T _).mpr ⟨j, heq.symm⟩)
    simp [hneq]

/-- `fermionLift n` commutes with conjugate transposition (`main.tex:768`). -/
theorem fermionLift_conjTranspose {a b : ℕ} (n : ℕ) (X : Matrix (Fin a) (Fin b) ℂ) :
    fermionLift n Xᴴ = (fermionLift n X)ᴴ := by
  ext T S
  simp only [fermionLift_apply, Matrix.conjTranspose_apply]
  have hsub : Xᴴ.submatrix (configEnum T) (configEnum S) =
      (X.submatrix (configEnum S) (configEnum T))ᴴ := by
    ext i j; rfl
  rw [hsub, Matrix.det_conjTranspose]

/-- Lifting a unitary `m × m` matrix yields a unitary matrix on `Λ_{m,n}` (`main.tex:613`). -/
theorem fermionLift_mem_unitaryGroup {m n : ℕ} (U : Matrix.unitaryGroup (Fin m) ℂ) :
    fermionLift n (U : Matrix (Fin m) (Fin m) ℂ) ∈
      Matrix.unitaryGroup (FermionConfig m n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← fermionLift_conjTranspose,
    ← fermionLift_mul]
  have hU : (U : Matrix (Fin m) (Fin m) ℂ) * (U : Matrix (Fin m) (Fin m) ℂ)ᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp U.property
  rw [hU, fermionLift_one]

/-- The `n`-fermion state vector `|Ψ⟩ = φ(A)` in `EuclideanSpace ℂ (FermionConfig m n)` whose `S`-th
amplitude is `det(A_S)` (`main.tex:635, 767`). -/
noncomputable def fermionState {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    EuclideanSpace ℂ (FermionConfig m n) :=
  WithLp.toLp 2 fun S : FermionConfig m n => (A.submatrix (configEnum S) id).det

/-- Coordinate formula for `fermionState A`. -/
@[simp]
theorem fermionState_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (S : FermionConfig m n) :
    (fermionState A).ofLp S = (A.submatrix (configEnum S) id).det := by
  rfl

/-- For any unitary `U` whose first `n` columns are `A`, `φ(U)|1_n⟩ = φ(A)` (`main.tex:635`). -/
theorem fermionLift_mulVec_initial {m n : ℕ} (hnm : n ≤ m) (U : Matrix (Fin m) (Fin m) ℂ)
    (S : FermionConfig m n) :
    fermionLift n U S (initialConfig hnm) =
      (fermionState (U.submatrix id (Fin.castLE hnm))).ofLp S := by
  simp only [fermionLift_apply, fermionState_apply]
  congr 1
  ext i j
  simp [Matrix.submatrix_apply, configEnum_initialConfig]

/-- The `n`-fermion state vector evolves by `φ(V)` under single-particle transformation `V`:
`φ(V * A) = φ(V) *ᵥ φ(A)` (`main.tex:649`). -/
theorem fermionState_mul {a b n : ℕ} (V : Matrix (Fin a) (Fin b) ℂ)
    (A : Matrix (Fin b) (Fin n) ℂ) (S : FermionConfig a n) :
    (fermionState (V * A)).ofLp S = (fermionLift n V *ᵥ (fermionState A).ofLp) S := by
  have h1 : (fermionState (V * A)).ofLp S =
      fermionLift n (V * A) S (initialConfig (le_refl n)) := by
    simp only [fermionLift_apply, fermionState_apply]
    congr 1
    ext i j
    simp [Matrix.submatrix_apply, configEnum_initialConfig]
  rw [h1, fermionLift_mul, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun T _ => ?_
  congr 1
  simp only [fermionLift_apply, fermionState_apply]
  congr 1
  ext i j
  simp [Matrix.submatrix_apply, configEnum_initialConfig]

/-- Cauchy–Binet inner-product identity: `⟪φ(B), φ(A)⟫_ℂ = det(Bᴴ * A)` (`main.tex:830–835`). -/
theorem inner_fermionState {m n : ℕ} (B A : Matrix (Fin m) (Fin n) ℂ) :
    inner ℂ (fermionState B) (fermionState A) = (Bᴴ * A).det := by
  rw [PiLp.inner_apply]
  have hcb := Matrix.det_mul_eq_sum_powersetCard Bᴴ A
  rw [hcb]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [RCLike.inner_apply, fermionState_apply]
  have hsub : Bᴴ.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm S) =
      (B.submatrix (configEnum S) id)ᴴ := by
    ext i j; rfl
  rw [hsub, Matrix.det_conjTranspose, mul_comm]
  rfl

/-- Squared norm of `fermionState A`: `‖φ(A)‖² = Re(det(Aᴴ * A))`. -/
theorem norm_sq_fermionState {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    ‖fermionState A‖ ^ 2 = (Aᴴ * A).det.re := by
  have h : RCLike.re (inner ℂ (fermionState A) (fermionState A)) = (Aᴴ * A).det.re :=
    congrArg RCLike.re (inner_fermionState A A)
  rwa [inner_self_eq_norm_sq] at h

/-- For a column-orthonormal `A`, `φ(A)` is a unit vector (`main.tex:582, 635`). -/
theorem IsColOrthonormal.norm_fermionState {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hA : IsColOrthonormal A) :
    ‖fermionState A‖ = 1 := by
  have hsq : ‖fermionState A‖ ^ 2 = 1 := by
    rw [norm_sq_fermionState, hA, Matrix.det_one, Complex.one_re]
  nlinarith [norm_nonneg (fermionState A)]

/-- Right unitary multiplication `A ↦ A * R` multiplies `φ(A)` by the unit-modulus phase `det R`. -/
theorem fermionState_mul_unitary {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (R : Matrix.unitaryGroup (Fin n) ℂ) :
    fermionState (A * (R : Matrix (Fin n) (Fin n) ℂ)) =
      (R : Matrix (Fin n) (Fin n) ℂ).det • fermionState A := by
  ext S
  simp only [fermionState_apply, PiLp.smul_apply, smul_eq_mul]
  have hsub :
      (A * (R : Matrix (Fin n) (Fin n) ℂ)).submatrix (configEnum S) id =
        A.submatrix (configEnum S) id * (R : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j; simp [Matrix.mul_apply]
  rw [hsub, Matrix.det_mul, mul_comm]

/-! ### Non-interacting fermion distribution `𝒟_K` -/

/-- Squared determinant of `A_S` equals the principal minor `det((A * Aᴴ)_S)` (`main.tex:639`). -/
theorem norm_sq_det_submatrix_eq_det_kernel {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (S : FermionConfig m n) :
    ((‖(A.submatrix (configEnum S) id).det‖ ^ 2 : ℝ) : ℂ) =
      ((A * Aᴴ).submatrix (configEnum S) (configEnum S)).det := by
  have hsub : (A * Aᴴ).submatrix (configEnum S) (configEnum S) =
      A.submatrix (configEnum S) id * (A.submatrix (configEnum S) id)ᴴ := by
    ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hsub, Matrix.det_mul, Matrix.det_conjTranspose]
  change ((‖(A.submatrix (configEnum S) id).det‖ ^ 2 : ℝ) : ℂ) =
    (A.submatrix (configEnum S) id).det * starRingEnd ℂ (A.submatrix (configEnum S) id).det
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Sum of squared minors equals `1` for column-orthonormal `A`. -/
theorem IsColOrthonormal.sum_norm_sq_det {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hA : IsColOrthonormal A) :
    ∑ S : FermionConfig m n, ‖(A.submatrix (configEnum S) id).det‖ ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq (fermionState A)
  rw [hA.norm_fermionState, one_pow] at h
  exact h.symm

/-- The non-interacting fermion probability distribution `𝒟_K` over `Λ_{m,n}` induced by a
column-orthonormal matrix `A` (`K = A * Aᴴ`), as a genuine `PMF` (`main.tex:420, 639`). -/
noncomputable def fermionDist {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (hA : IsColOrthonormal A) : PMF (FermionConfig m n) :=
  PMF.ofFintype
    (fun S => ENNReal.ofReal (‖(A.submatrix (configEnum S) id).det‖ ^ 2))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), hA.sum_norm_sq_det,
        ENNReal.ofReal_one])

/-- Probability mass of `S` under `fermionDist A hA` as a real number: `‖det(A_S)‖²`. -/
theorem fermionDist_toReal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (hA : IsColOrthonormal A) (S : FermionConfig m n) :
    (fermionDist A hA S).toReal = ‖(A.submatrix (configEnum S) id).det‖ ^ 2 := by
  simp [fermionDist]

/-- Probability mass of `S` under `fermionDist A hA` equals the principal minor `det(K_S)`
(`main.tex:420, 639`). -/
theorem fermionDist_toReal_eq_det_kernel {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (hA : IsColOrthonormal A) (S : FermionConfig m n) :
    (fermionDist A hA S).toReal =
      ((A * Aᴴ).submatrix (configEnum S) (configEnum S)).det.re := by
  rw [fermionDist_toReal, ← norm_sq_det_submatrix_eq_det_kernel, Complex.ofReal_re]

/-- `fermionDist A hA` depends only on the kernel matrix `K = A * Aᴴ` (`main.tex:647`). -/
theorem fermionDist_eq_of_kernel_eq {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℂ}
    (hA : IsColOrthonormal A) (hB : IsColOrthonormal B) (hK : A * Aᴴ = B * Bᴴ) :
    fermionDist A hA = fermionDist B hB := by
  ext S
  have h1 := fermionDist_toReal_eq_det_kernel A hA S
  have h2 := fermionDist_toReal_eq_det_kernel B hB S
  rw [hK] at h1
  exact (ENNReal.toReal_eq_toReal_iff' ((fermionDist A hA).apply_ne_top S)
    ((fermionDist B hB).apply_ne_top S)).mp (h1.trans h2.symm)

/-- The non-interacting fermion distribution `𝒟_K` defined directly from a fermionic kernel `K`
(`main.tex:400, 639`). -/
noncomputable def fermionDistOfKernel {m n : ℕ} (K : Matrix (Fin m) (Fin m) ℂ)
    (hK : IsFermionKernel m n K) : PMF (FermionConfig m n) :=
  fermionDist hK.choose hK.choose_spec.1

/-- `fermionDistOfKernel` agrees with `fermionDist A hA` whenever `K = A * Aᴴ`. -/
theorem fermionDistOfKernel_eq {m n : ℕ} {K : Matrix (Fin m) (Fin m) ℂ}
    (hK : IsFermionKernel m n K) {A : Matrix (Fin m) (Fin n) ℂ}
    (hA : IsColOrthonormal A) (hKA : K = A * Aᴴ) :
    fermionDistOfKernel K hK = fermionDist A hA :=
  fermionDist_eq_of_kernel_eq hK.choose_spec.1 hA (hK.choose_spec.2.symm.trans hKA)

/-- Probability mass of `S` under `fermionDistOfKernel K hK` is `det(K_S)`. -/
theorem fermionDistOfKernel_toReal {m n : ℕ} {K : Matrix (Fin m) (Fin m) ℂ}
    (hK : IsFermionKernel m n K) (S : FermionConfig m n) :
    (fermionDistOfKernel K hK S).toReal = (K.submatrix (configEnum S) (configEnum S)).det.re := by
  obtain ⟨A, hA, rfl⟩ := hK
  rw [fermionDistOfKernel_eq ⟨A, hA, rfl⟩ hA rfl, fermionDist_toReal_eq_det_kernel]

/-! ### Exact `k`-mode marginals and DPP linear-functional variance bound -/

private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  simp

private theorem det_one_add_X_smul_coeff {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) :
    ((1 : Matrix (Fin k) (Fin k) (Polynomial ℂ)) +
      (Polynomial.X : Polynomial ℂ) • M.map Polynomial.C).det.coeff k = M.det := by
  rw [Matrix.det_apply, Matrix.det_apply, coeff_finset_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, ← Polynomial.C_eq_intCast,
    Polynomial.coeff_C_mul]
  congr 1
  have hdeg : ∀ i : Fin k,
      (((1 : Matrix (Fin k) (Fin k) (Polynomial ℂ)) +
        (Polynomial.X : Polynomial ℂ) • M.map Polynomial.C) (σ i) i).natDegree ≤ 1 := by
    intro i
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Matrix.one_apply]
    split_ifs
    · exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_mul_le).trans (by simp)))
    · rw [zero_add]
      exact (Polynomial.natDegree_mul_le).trans (by simp)
  have hprod_coeff :
      ∀ (s : Finset (Fin k)) (f : Fin k → Polynomial ℂ),
        (∀ i ∈ s, (f i).natDegree ≤ 1) →
        (∏ i ∈ s, f i).coeff s.card = ∏ i ∈ s, (f i).coeff 1 := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha]
      have hf_a : (f a).natDegree ≤ 1 := hf a (Finset.mem_insert_self a s)
      have hf_s : (∏ i ∈ s, f i).natDegree ≤ s.card := by
        calc (∏ i ∈ s, f i).natDegree
            ≤ ∑ i ∈ s, (f i).natDegree := Polynomial.natDegree_prod_le _ _
          _ ≤ ∑ _i ∈ s, 1 := Finset.sum_le_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
          _ = s.card := by simp
      have hmul : (f a * ∏ i ∈ s, f i).coeff (s.card + 1) =
          (f a).coeff 1 * (∏ i ∈ s, f i).coeff s.card := by
        rw [Polynomial.coeff_mul, Finset.sum_eq_single (1, s.card)]
        · intro x hx hne
          have hsum : x.1 + x.2 = s.card + 1 := Finset.mem_antidiagonal.mp hx
          by_cases h1 : 1 < x.1
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf_a h1), zero_mul]
          · have h2 : s.card < x.2 := by
              by_contra hle
              apply hne
              ext <;> omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf_s h2), mul_zero]
        · intro hmem
          exact (hmem (Finset.mem_antidiagonal.mpr (add_comm 1 s.card))).elim
      rw [hmul, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
  have hpc := hprod_coeff Finset.univ
    (fun i => ((1 : Matrix (Fin k) (Fin k) (Polynomial ℂ)) +
      (Polynomial.X : Polynomial ℂ) • M.map Polynomial.C) (σ i) i)
    (fun i _ => hdeg i)
  rw [Finset.card_fin] at hpc
  rw [hpc]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Matrix.one_apply, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_zero]
  split_ifs
  · rw [Polynomial.coeff_one]; simp
  · simp

private theorem sylvester_det_one_add_X_mul {n k : ℕ}
    (B : Matrix (Fin n) (Fin k) ℂ) (C : Matrix (Fin k) (Fin n) ℂ) :
    ((1 : Matrix (Fin n) (Fin n) (Polynomial ℂ)) +
      (Polynomial.X : Polynomial ℂ) • (B * C).map Polynomial.C).det =
    ((1 : Matrix (Fin k) (Fin k) (Polynomial ℂ)) +
      (Polynomial.X : Polynomial ℂ) • (C * B).map Polynomial.C).det := by
  let B' : Matrix (Fin n) (Fin k) (Polynomial ℂ) :=
    (Polynomial.X : Polynomial ℂ) • B.map Polynomial.C
  let C' : Matrix (Fin k) (Fin n) (Polynomial ℂ) := C.map Polynomial.C
  have hBC : B' * C' = (Polynomial.X : Polynomial ℂ) • (B * C).map Polynomial.C := by
    refine Matrix.ext fun i j => ?_
    simp only [B', C', Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      map_sum, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by ring
  have hCB : C' * B' = (Polynomial.X : Polynomial ℂ) • (C * B).map Polynomial.C := by
    refine Matrix.ext fun i j => ?_
    simp only [B', C', Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      map_sum, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by ring
  rw [← hBC, ← hCB]
  exact Matrix.det_one_add_mul_comm B' C'

/-- Exact `k`-mode marginal formula (`main.tex:643`): for any `k`-element subset `T` of modes
enumerated by `e : Fin k ↪ Fin m`, the probability that all modes of `T` are occupied equals the
principal minor `det(K_T)`. -/
theorem sum_fermionDist_subset_eq_det {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hA : IsColOrthonormal A) (e : Fin k ↪ Fin m) :
    ∑ S : FermionConfig m n with Finset.univ.image e ⊆ S.val, (fermionDist A hA S).toReal =
      ((A * Aᴴ).submatrix e e).det.re := by
  classical
  let T : Finset (Fin m) := Finset.univ.image e
  have hTcard : T.card = k := by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin]
  let P : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun i => if i ∈ T then (1 : ℂ) else 0
  let AT : Matrix (Fin k) (Fin n) ℂ := A.submatrix e id
  have hAP : Aᴴ * P * A = ATᴴ * AT := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.mul_apply]
    simp_rw [P, Matrix.mul_diagonal, Matrix.conjTranspose_apply, mul_ite, mul_one, mul_zero]
    have hsum :
        ∑ i : Fin m, (if i ∈ T then star (A i a) else 0) * A i b =
          ∑ i ∈ T, star (A i a) * A i b := by
      simp [ite_mul, Finset.sum_ite_mem]
    rw [hsum, Finset.sum_image (fun x _ y _ hxy => e.injective hxy)]
    rfl
  have hKT : AT * ATᴴ = (A * Aᴴ).submatrix e e := by
    ext i j; simp [AT, Matrix.mul_apply, Matrix.conjTranspose_apply]
  let Dp : Matrix (Fin m) (Fin m) (Polynomial ℂ) :=
    Matrix.diagonal fun i => if i ∈ T then 1 + Polynomial.X else 1
  have hmap_mul : ∀ {p q r : ℕ} (X : Matrix (Fin p) (Fin q) ℂ) (Y : Matrix (Fin q) (Fin r) ℂ),
      X.map Polynomial.C * Y.map Polynomial.C = (X * Y).map Polynomial.C := fun X Y => by
    ext i j
    simp [Matrix.mul_apply, map_sum, map_mul]
  have hLHS_mat :
      Aᴴ.map Polynomial.C * (Dp * A.map Polynomial.C) =
        (1 : Matrix (Fin n) (Fin n) (Polynomial ℂ)) +
          (Polynomial.X : Polynomial ℂ) • (ATᴴ * AT).map Polynomial.C := by
    have hDp : Dp = (1 : Matrix (Fin m) (Fin m) (Polynomial ℂ)) +
        (Polynomial.X : Polynomial ℂ) • P.map Polynomial.C := by
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hi : i ∈ T <;> simp [Dp, P, hi]
      · simp [Dp, P, hij]
    rw [hDp, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
    have h1 : Aᴴ.map Polynomial.C * A.map Polynomial.C = 1 := by
      rw [hmap_mul, hA]
      ext i j
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have h2 : Aᴴ.map Polynomial.C * (P.map Polynomial.C * A.map Polynomial.C) =
        (ATᴴ * AT).map Polynomial.C := by
      rw [hmap_mul, hmap_mul, ← Matrix.mul_assoc, hAP]
    rw [h1, h2]
  have hpoly :
      ∑ S : FermionConfig m n,
          Polynomial.C (((fermionDist A hA S).toReal : ℂ)) *
            (1 + Polynomial.X) ^ (T.filter fun i => i ∈ S.val).card =
        ((1 : Matrix (Fin k) (Fin k) (Polynomial ℂ)) +
          (Polynomial.X : Polynomial ℂ) • ((A * Aᴴ).submatrix e e).map Polynomial.C).det := by
    rw [← hKT, ← sylvester_det_one_add_X_mul ATᴴ AT, ← hLHS_mat]
    rw [Matrix.det_mul_eq_sum_powersetCard]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hA1 :
        (Aᴴ.map Polynomial.C).submatrix id (Set.powersetCard.ofFinEmbEquiv.symm S) =
          ((A.submatrix (configEnum S) id)ᴴ).map Polynomial.C := by
      ext i j; rfl
    have hA2 :
        (Dp * A.map Polynomial.C).submatrix (Set.powersetCard.ofFinEmbEquiv.symm S) id =
          Matrix.diagonal (fun i : Fin n =>
            if configEnum S i ∈ T then (1 : Polynomial ℂ) + Polynomial.X else 1) *
          (A.submatrix (configEnum S) id).map Polynomial.C := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, Dp, Matrix.diagonal_apply,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, id_eq]
      rfl
    have hdet_map : ∀ M : Matrix (Fin n) (Fin n) ℂ,
        (M.map Polynomial.C).det = Polynomial.C M.det := fun M =>
      (RingHom.map_det Polynomial.C M).symm
    rw [hA1, hA2, Matrix.det_mul, Matrix.det_diagonal, hdet_map, hdet_map,
      Matrix.det_conjTranspose]
    have hprod :
        (∏ i : Fin n, if configEnum S i ∈ T then (1 : Polynomial ℂ) + Polynomial.X else 1) =
          (1 + Polynomial.X) ^ (T.filter fun i => i ∈ S.val).card := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      congr 1
      refine Finset.card_bij (fun i _ => configEnum S i) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨hi.2, (mem_config_iff_exists_configEnum S _).mpr ⟨i, rfl⟩⟩
      · intro i₁ _ i₂ _ h; exact configEnum_injective S h
      · intro x hx
        rw [Finset.mem_filter] at hx
        obtain ⟨i, rfl⟩ := (mem_config_iff_exists_configEnum S x).mp hx.2
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx.1⟩, rfl⟩
    rw [hprod]
    have hdet :
        star (A.submatrix (configEnum S) id).det * (A.submatrix (configEnum S) id).det =
          ((fermionDist A hA S).toReal : ℂ) := by
      rw [fermionDist_toReal, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    calc Polynomial.C ((fermionDist A hA S).toReal : ℂ) *
            (1 + Polynomial.X) ^ (T.filter fun i => i ∈ S.val).card
        = Polynomial.C (star (A.submatrix (configEnum S) id).det) *
            Polynomial.C (A.submatrix (configEnum S) id).det *
            (1 + Polynomial.X) ^ (T.filter fun i => i ∈ S.val).card := by
          rw [← map_mul, hdet]
      _ = Polynomial.C (star (A.submatrix (configEnum S) id).det) *
            ((1 + Polynomial.X) ^ (T.filter fun i => i ∈ S.val).card *
              Polynomial.C (A.submatrix (configEnum S) id).det) := by ring
  have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff k) hpoly
  rw [det_one_add_X_smul_coeff, coeff_finset_sum] at hcoeff
  have hLHS :
      ∑ S : FermionConfig m n,
          (Polynomial.C ((fermionDist A hA S).toReal : ℂ) *
            (1 + Polynomial.X) ^ (T.filter fun i => i ∈ S.val).card).coeff k =
        ∑ S : FermionConfig m n with T ⊆ S.val,
          ((fermionDist A hA S).toReal : ℂ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Polynomial.coeff_C_mul]
    have hle : (T.filter fun i => i ∈ S.val).card ≤ k := by
      rw [← hTcard]; exact Finset.card_filter_le _ _
    have hsub_iff : (T.filter fun i => i ∈ S.val).card = k ↔ T ⊆ S.val := by
      rw [← hTcard, Finset.card_filter_eq_iff]
      rfl
    by_cases hS : T ⊆ S.val
    · have hc : (T.filter fun i => i ∈ S.val).card = k := hsub_iff.mpr hS
      rw [ite_eq_left hS, hc]
      have hlead : ((1 + Polynomial.X : Polynomial ℂ) ^ k).coeff k = 1 := by
        have hnd : ((Polynomial.X + Polynomial.C (1 : ℂ)) ^ k).natDegree = k := by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
        have hmon : ((Polynomial.X + Polynomial.C (1 : ℂ)) ^ k).Monic :=
          (Polynomial.monic_X_add_C (1 : ℂ)).pow k
        have hlc := hmon.coeff_natDegree
        rw [hnd] at hlc
        simpa [add_comm] using hlc
      rw [hlead, mul_one]
    · have hlt : (T.filter fun i => i ∈ S.val).card < k :=
        lt_of_le_of_ne hle (fun heq => hS (hsub_iff.mp heq))
      rw [ite_eq_right hS]
      have hdeg : ((1 + Polynomial.X : Polynomial ℂ) ^ (T.filter fun i => i ∈ S.val).card).natDegree
          < k := by
        calc _ ≤ (T.filter fun i => i ∈ S.val).card * (1 + Polynomial.X : Polynomial ℂ).natDegree :=
              Polynomial.natDegree_pow_le
          _ ≤ (T.filter fun i => i ∈ S.val).card * 1 := by
              gcongr
              rw [add_comm]
              exact (Polynomial.natDegree_X_add_C (1 : ℂ)).le
          _ < k := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
  rw [hLHS] at hcoeff
  have hre := congrArg Complex.re hcoeff
  simpa [Complex.re_sum, T] using hre

/-- One-mode correlation formula (`main.tex:424`): the probability that mode `i` is occupied under
`𝒟_K` equals the diagonal entry `K_{ii}`. -/
theorem fermionDist_one_mode_marginal {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hA : IsColOrthonormal A) (i : Fin m) :
    ∑ S : FermionConfig m n,
      (fermionDist A hA S).toReal * (if i ∈ S.val then (1 : ℝ) else 0) =
      ((A * Aᴴ) i i).re := by
  classical
  let e : Fin 1 ↪ Fin m := ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩
  have he0 : e 0 = i := rfl
  have h := sum_fermionDist_subset_eq_det hA e
  have hdet : ((A * Aᴴ).submatrix e e).det = (A * Aᴴ) i i := by
    rw [Matrix.det_fin_one, Matrix.submatrix_apply, he0]
  rw [hdet] at h
  rw [← h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hi : i ∈ S.val
  · simp [hi, he0]
  · simp [hi, he0]

/-- Two-mode correlation formula (`main.tex:506, 643`): for distinct modes `i ≠ j`, the probability
that both `i` and `j` are occupied equals `K_{ii} K_{jj} - |K_{ij}|²`. -/
theorem fermionDist_two_mode_marginal {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hA : IsColOrthonormal A) {i j : Fin m} (hij : i ≠ j) :
    ∑ S : FermionConfig m n,
      (fermionDist A hA S).toReal *
        (if i ∈ S.val then (1 : ℝ) else 0) * (if j ∈ S.val then (1 : ℝ) else 0) =
      ((A * Aᴴ) i i).re * ((A * Aᴴ) j j).re - ‖(A * Aᴴ) i j‖ ^ 2 := by
  classical
  let e : Fin 2 ↪ Fin m :=
    ⟨fun t => if t = 0 then i else j, by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [hij.symm]⟩
  have he0 : e 0 = i := rfl
  have he1 : e 1 = j := rfl
  have h := sum_fermionDist_subset_eq_det hA e
  have hdet : (((A * Aᴴ).submatrix e e).det).re =
      ((A * Aᴴ) i i).re * ((A * Aᴴ) j j).re - ‖(A * Aᴴ) i j‖ ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, he0, he1]
    have hHerm := isHermitian_mul_conjTranspose A
    have hji : (A * Aᴴ) j i = star ((A * Aᴴ) i j) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hHerm.eq j) i).symm
    have hii_im := (hA.kernel_diag_mem_Icc i).1
    have hjj_im := (hA.kernel_diag_mem_Icc j).1
    rw [hji, Complex.sub_re, Complex.mul_re, hii_im, hjj_im, mul_zero, sub_zero,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hdet] at h
  rw [← h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hmem : Finset.univ.image e ⊆ S.val ↔ i ∈ S.val ∧ j ∈ S.val := by
    constructor
    · intro hs
      exact ⟨hs (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, he0⟩),
        hs (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, he1⟩)⟩
    · rintro ⟨hi, hj⟩ x hx
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
      fin_cases t
      · simpa [he0] using hi
      · simpa [he1] using hj
  by_cases hi : i ∈ S.val <;> by_cases hj : j ∈ S.val
  · simp [hmem.mpr ⟨hi, hj⟩, hi, hj]
  · simp [show ¬(Finset.univ.image e ⊆ S.val) from fun hs => hj (hmem.mp hs).2, hi, hj]
  · simp [show ¬(Finset.univ.image e ⊆ S.val) from fun hs => hi (hmem.mp hs).1, hi, hj]
  · simp [show ¬(Finset.univ.image e ⊆ S.val) from fun hs => hi (hmem.mp hs).1, hi, hj]

/-- Variance bound for linear functionals of a non-interacting fermion distribution: for any real
weights `w : Fin m → ℝ`, letting `f(S) = ∑ a, w a * 1_{a ∈ S}`, the variance of `f` under `𝒟_K`
is bounded above by `∑ a, w a ^ 2 * K_{aa}` (hence by `∑ a, w a ^ 2`). -/
theorem fermionDist_linear_var_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hA : IsColOrthonormal A) (w : Fin m → ℝ) :
    let K := A * Aᴴ
    let μ := ∑ a : Fin m, w a * (K a a).re
    ∑ S : FermionConfig m n,
      (fermionDist A hA S).toReal *
        ((∑ a : Fin m, w a * (if a ∈ S.val then (1 : ℝ) else 0)) - μ) ^ 2 ≤
      ∑ a : Fin m, w a ^ 2 * (K a a).re := by
  classical
  intro K μ
  let ind (S : FermionConfig m n) (a : Fin m) : ℝ := if a ∈ S.val then 1 else 0
  have hsum1 : ∑ S : FermionConfig m n, (fermionDist A hA S).toReal = 1 := by
    simp_rw [fermionDist_toReal]
    exact hA.sum_norm_sq_det
  have hmean :
      ∑ S : FermionConfig m n,
        (fermionDist A hA S).toReal * (∑ a : Fin m, w a * ind S a) = μ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 := fermionDist_one_mode_marginal hA a
    calc ∑ S : FermionConfig m n, (fermionDist A hA S).toReal * (w a * ind S a)
        = w a * ∑ S : FermionConfig m n, (fermionDist A hA S).toReal * ind S a := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = w a * (K a a).re := by rw [h1]
  have hvar_eq :
      ∑ S : FermionConfig m n,
        (fermionDist A hA S).toReal * ((∑ a : Fin m, w a * ind S a) - μ) ^ 2 =
      (∑ S : FermionConfig m n,
        (fermionDist A hA S).toReal * (∑ a : Fin m, w a * ind S a) ^ 2) - μ ^ 2 := by
    have hexp : ∀ S : FermionConfig m n,
        (fermionDist A hA S).toReal * ((∑ a : Fin m, w a * ind S a) - μ) ^ 2 =
          (fermionDist A hA S).toReal * (∑ a : Fin m, w a * ind S a) ^ 2 -
          2 * μ * ((fermionDist A hA S).toReal * (∑ a : Fin m, w a * ind S a)) +
          μ ^ 2 * (fermionDist A hA S).toReal := fun S => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hmean, hsum1]
    ring
  have hsecond :
      ∑ S : FermionConfig m n,
        (fermionDist A hA S).toReal * (∑ a : Fin m, w a * ind S a) ^ 2 =
      ∑ a : Fin m, w a ^ 2 * (K a a).re +
        ∑ a : Fin m, ∑ b : Fin m,
          if a = b then 0 else w a * w b * ((K a a).re * (K b b).re - ‖K a b‖ ^ 2) := by
    have hsq : ∀ S : FermionConfig m n,
        (fermionDist A hA S).toReal * (∑ a : Fin m, w a * ind S a) ^ 2 =
          ∑ a : Fin m, ∑ b : Fin m,
            w a * w b * ((fermionDist A hA S).toReal * ind S a * ind S b) := by
      intro S
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hswap : ∀ a : Fin m,
        ∑ S : FermionConfig m n, ∑ b : Fin m,
            w a * w b * ((fermionDist A hA S).toReal * ind S a * ind S b) =
          w a ^ 2 * (K a a).re +
            ∑ b : Fin m,
              if a = b then 0 else w a * w b * ((K a a).re * (K b b).re - ‖K a b‖ ^ 2) := by
      intro a
      rw [Finset.sum_comm]
      have hterm : ∀ b : Fin m,
          ∑ S : FermionConfig m n,
              w a * w b * ((fermionDist A hA S).toReal * ind S a * ind S b) =
            if a = b then w a ^ 2 * (K a a).re
            else w a * w b * ((K a a).re * (K b b).re - ‖K a b‖ ^ 2) := by
        intro b
        rw [← Finset.mul_sum]
        by_cases hab : a = b
        · subst hab
          rw [ite_eq_left rfl]
          have h1 := fermionDist_one_mode_marginal hA a
          have hmul :
              ∑ S : FermionConfig m n, (fermionDist A hA S).toReal * ind S a * ind S a =
                (K a a).re := by
            rw [← h1]
            refine Finset.sum_congr rfl fun S _ => ?_
            by_cases ha : a ∈ S.val <;> simp [ind, ha]
          rw [hmul]; ring
        · rw [ite_eq_right hab, fermionDist_two_mode_marginal hA hab]
      simp_rw [hterm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      simp only [↓reduceIte]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
      simp [hab]
    simp_rw [hswap, Finset.sum_add_distrib]
  have hmu_sq :
      μ ^ 2 = ∑ a : Fin m, ∑ b : Fin m, w a * w b * ((K a a).re * (K b b).re) := by
    simp only [μ, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hschur : 0 ≤ ∑ a : Fin m, ∑ b : Fin m, w a * w b * ‖K a b‖ ^ 2 := by
    let f : Fin m → Fin n → Fin n → ℂ := fun a r s => (w a : ℂ) * A a r * star (A a s)
    have hterm : ∀ a b : Fin m,
        ((w a : ℂ) * (w b : ℂ) * (‖K a b‖ : ℂ) ^ 2) =
          ∑ r : Fin n, ∑ s : Fin n, f a r s * star (f b r s) := by
      intro a b
      have hnorm : ((‖K a b‖ : ℂ) ^ 2) = K a b * star (K a b) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hnorm]
      simp only [K, f, Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum, map_mul,
        Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    have hident :
        ((∑ a : Fin m, ∑ b : Fin m, w a * w b * ‖K a b‖ ^ 2 : ℝ) : ℂ) =
          ∑ r : Fin n, ∑ s : Fin n, ((‖∑ a : Fin m, f a r s‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      simp_rw [hterm]
      calc ∑ a : Fin m, ∑ b : Fin m, ∑ r : Fin n, ∑ s : Fin n, f a r s * star (f b r s)
          = ∑ a : Fin m, ∑ r : Fin n, ∑ b : Fin m, ∑ s : Fin n, f a r s * star (f b r s) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r : Fin n, ∑ a : Fin m, ∑ b : Fin m, ∑ s : Fin n, f a r s * star (f b r s) :=
            Finset.sum_comm
        _ = ∑ r : Fin n, ∑ a : Fin m, ∑ s : Fin n, ∑ b : Fin m, f a r s * star (f b r s) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r : Fin n, ∑ s : Fin n, ∑ a : Fin m, ∑ b : Fin m, f a r s * star (f b r s) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r : Fin n, ∑ s : Fin n, ((‖∑ a : Fin m, f a r s‖ : ℂ) ^ 2) := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
            rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
              map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            rfl
    have hre := congrArg Complex.re hident
    simp only [Complex.ofReal_re, Complex.re_sum] at hre
    rw [hre]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdiff_eq :
      (∑ a : Fin m, ∑ b : Fin m,
          if a = b then 0 else w a * w b * ((K a a).re * (K b b).re - ‖K a b‖ ^ 2)) - μ ^ 2 =
        -(∑ a : Fin m, ∑ b : Fin m, w a * w b * ‖K a b‖ ^ 2) := by
    rw [hmu_sq, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, zero_sub]
      have him := (hA.kernel_diag_mem_Icc a).1
      have hre_nn := (hA.kernel_diag_mem_Icc a).2.1
      have hnorm : ‖K a a‖ = (K a a).re := by
        rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero, ← sq,
          Real.sqrt_sq hre_nn]
      rw [hnorm]; ring
    · simp only [hab, ↓reduceIte]; ring
  rw [hvar_eq, hsecond, add_sub_assoc, hdiff_eq]
  linarith

end Papers.arxiv_2102_10458
