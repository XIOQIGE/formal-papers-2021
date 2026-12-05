module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael P. Kaicher, "Low-rank decomposition
   for quantum simulations with complex basis functions", arXiv:2109.09404 (v1),
   https://arxiv.org/abs/2109.09404. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09404.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
import Papers.arxiv_2109_09404.LowRankDecomposition
import TauCeti.LinearAlgebra.ExteriorAlgebra.HermitianMetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fermionic Gaussian Unitaries and First-Order Lie–Trotter Simulation Bounds

This module formalizes the single-particle fermionic Gaussian basis-rotation unitary $\hat U$ on
canonical Fock space `FockOp N`, together with the first-order Lie–Trotter product formula error
bound for the complex-basis low-rank Hamiltonian decomposition. All results are proved using only
the standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_09404.fockGaussianUnitary`: unitary operator on Fock space induced by a
  single-particle unitary `U : Matrix.unitaryGroup (Fin N) ℂ` via `ExteriorAlgebra.map`, proved
  unitary using `ExteriorAlgebra.toLinearMapₛₗ₂_eq_of_toLinearMapₛₗ₂_eq`.
- `Papers.arxiv_2109_09404.fockGaussianUnitary_mulVec_equivFun`: Fock-space coordinate action of
  `fockGaussianUnitary`.
- `Papers.arxiv_2109_09404.fockGaussianUnitary_conj_fockCreate`,
  `Papers.arxiv_2109_09404.fockGaussianUnitary_conj_fockAnnihilate`,
  `Papers.arxiv_2109_09404.fockGaussianUnitary_conj_numberOp`: conjugation of creation,
  annihilation, and number operators by `fockGaussianUnitary`.
- `Papers.arxiv_2109_09404.fockGaussianUnitary_conj_exp_diagLowRankTerm`: conjugation
  identity for the exponential of each low-rank term.
- `Papers.arxiv_2109_09404.norm_exp_sub_one_le`,
  `Papers.arxiv_2109_09404.norm_exp_sub_one_sub_le`,
  `Papers.arxiv_2109_09404.norm_exp_add_sub_exp_mul_exp_le`,
  `Papers.arxiv_2109_09404.norm_exp_sum_sub_prod_exp_le`: norm bounds for exponentials and
  first-order Lie–Trotter product formulas in complete normed algebras.
- `Papers.arxiv_2109_09404.trotter_lowRank_hamiltonian_error_bound`: rigorous quadratic
  time-step error bound for the complex-basis low-rank Trotter step.

## Source correspondence

- `kaicher_JMP_submission_1.tex` (`arXiv:2109.09404v1`), Section `\ref{motta}`,
  Eq. `\eqref{mn5}`: `fockGaussianUnitary`, `fockGaussianUnitary_conj_exp_diagLowRankTerm`, and
  `trotter_lowRank_hamiltonian_error_bound`.
-/

public section

namespace Papers.arxiv_2109_09404

open scoped BigOperators Matrix

section FermionicGaussianUnitary

private noncomputable def unitaryLinEquiv {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ) :=
  let b := Pi.basisFun ℂ (Fin N)
  let U₀ : Matrix (Fin N) (Fin N) ℂ := (U : Matrix (Fin N) (Fin N) ℂ)
  { toLinearMap := Matrix.toLin b b U₀
    invFun := Matrix.toLin b b U₀ᴴ
    left_inv := fun v ↦ by
      have hU : U₀ᴴ * U₀ = 1 := (Matrix.mem_unitaryGroup_iff').mp U.2
      have h : (Matrix.toLin b b U₀ᴴ).comp (Matrix.toLin b b U₀) = LinearMap.id := by
        rw [← Matrix.toLin_mul b b b, hU, Matrix.toLin_one]
      exact LinearMap.congr_fun h v
    right_inv := fun v ↦ by
      have hU : U₀ * U₀ᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp U.2
      have h : (Matrix.toLin b b U₀).comp (Matrix.toLin b b U₀ᴴ) = LinearMap.id := by
        rw [← Matrix.toLin_mul b b b, hU, Matrix.toLin_one]
      exact LinearMap.congr_fun h v }

private lemma toMatrixAlgEquiv_basisFun_mulVec {N : ℕ}
    (f : Module.End ℂ (Finset (Fin N) → ℂ)) (v : Finset (Fin N) → ℂ) :
    LinearMap.toMatrixAlgEquiv (Pi.basisFun ℂ (Finset (Fin N))) f *ᵥ v = f v := by
  ext s
  simp only [Matrix.mulVec, dotProduct, LinearMap.toMatrixAlgEquiv_apply, Pi.basisFun_repr,
    Pi.basisFun_apply]
  have hrep : f v = ∑ t : Finset (Fin N), v t • f (Pi.single t 1) := by
    have hv : v = ∑ t : Finset (Fin N), v t • Pi.single t (1 : ℂ) := by
      ext u
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_smul]
  rw [hrep, Finset.sum_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma basis_exteriorAlgebra_equivFun_self {N : ℕ} (s : Finset (Fin N)) :
    (Pi.basisFun ℂ (Fin N)).ExteriorAlgebra.equivFun
      ((Pi.basisFun ℂ (Fin N)).ExteriorAlgebra s) = Pi.single s (1 : ℂ) := by
  ext t
  simp only [Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_apply,
    Pi.single_apply, eq_comm]

private lemma fockGaussianMatrix_mem_unitaryGroup (N : ℕ) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    LinearMap.toMatrixAlgEquiv (Pi.basisFun ℂ (Finset (Fin N)))
        ((Pi.basisFun ℂ (Fin N)).ExteriorAlgebra.equivFun.conj
          (ExteriorAlgebra.map
            (Matrix.toLin (Pi.basisFun ℂ (Fin N)) (Pi.basisFun ℂ (Fin N))
              (U : Matrix (Fin N) (Fin N) ℂ))).toLinearMap) ∈
      Matrix.unitaryGroup (Finset (Fin N)) ℂ := by
  classical
  let b := Pi.basisFun ℂ (Fin N)
  let bFock := Pi.basisFun ℂ (Finset (Fin N))
  let U₀ : Matrix (Fin N) (Fin N) ℂ := (U : Matrix (Fin N) (Fin N) ℂ)
  let e1 : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ) := unitaryLinEquiv U
  let b' : Module.Basis (Fin N) ℂ (Fin N → ℂ) := b.map e1
  let Φ : ExteriorAlgebra ℂ (Fin N → ℂ) →ₐ[ℂ] ExteriorAlgebra ℂ (Fin N → ℂ) :=
    ExteriorAlgebra.map e1.toLinearMap
  have he1_coe : e1.toLinearMap = Matrix.toLin b b U₀ := rfl
  let M_fock : FockOp N := LinearMap.toMatrixAlgEquiv bFock
    (b.ExteriorAlgebra.equivFun.conj
      (ExteriorAlgebra.map (Matrix.toLin b b U₀)).toLinearMap)
  have hmetric1 :
      Matrix.toLinearMapₛₗ₂ (starRingEnd ℂ) b b (1 : Matrix (Fin N) (Fin N) ℂ) =
        Matrix.toLinearMapₛₗ₂ (starRingEnd ℂ) b' b' (1 : Matrix (Fin N) (Fin N) ℂ) := by
    refine LinearMap.ext_basis b' b' fun a c ↦ ?_
    rw [Matrix.toLinearMapₛₗ₂_apply_basis, Matrix.toLinearMapₛₗ₂_one_apply]
    have hrepr : ∀ x p : Fin N, b.repr (b' x) p = U₀ p x := by
      intro x p
      have hbx : b' x = Matrix.toLin b b U₀ (b x) := by
        simp only [b', Module.Basis.map_apply, ← he1_coe]
        rfl
      rw [Pi.basisFun_repr, hbx, Matrix.toLin_self, Finset.sum_apply, Finset.sum_eq_single p]
      · simp [b, Pi.basisFun_apply]
      · intro q _ hqp
        simp [b, Pi.basisFun_apply, hqp.symm]
      · simp
    have hunit : U₀ᴴ * U₀ = 1 := (Matrix.mem_unitaryGroup_iff').mp U.2
    have hac := congrFun (congrFun hunit a) c
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hac
    calc
      (∑ p : Fin N, star (b.repr (b' a) p) * b.repr (b' c) p)
          = ∑ p : Fin N, star (U₀ p a) * U₀ p c := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [hrepr a p, hrepr c p]
      _ = (1 : Matrix (Fin N) (Fin N) ℂ) a c := hac
  have hmetricExt := ExteriorAlgebra.toLinearMapₛₗ₂_eq_of_toLinearMapₛₗ₂_eq b b' hmetric1
  have hphi_basis : ∀ s : Finset (Fin N), Φ (b.ExteriorAlgebra s) = b'.ExteriorAlgebra s := by
    intro s
    rw [b.exteriorAlgebra_eq_prod_map_sort, b'.exteriorAlgebra_eq_prod_map_sort, map_list_prod]
    congr 1
    simp only [List.map_map, Function.comp_def]
    refine List.map_congr_left fun i _ ↦ ?_
    dsimp only [Φ]
    rw [ExteriorAlgebra.map_apply_ι]
    rfl
  have hentry : ∀ u s : Finset (Fin N),
      M_fock u s = b.ExteriorAlgebra.repr (Φ (b.ExteriorAlgebra s)) u := by
    intro u s
    dsimp only [M_fock]
    rw [LinearMap.toMatrixAlgEquiv_apply]
    simp only [bFock, Pi.basisFun_repr, Pi.basisFun_apply]
    rw [LinearEquiv.conj_apply_apply]
    have hsymm : b.ExteriorAlgebra.equivFun.symm (Pi.single s (1 : ℂ)) = b.ExteriorAlgebra s := by
      rw [← basis_exteriorAlgebra_equivFun_self s, LinearEquiv.symm_apply_apply]
    rw [hsymm]
    rfl
  rw [Matrix.mem_unitaryGroup_iff']
  ext s t
  change (M_fockᴴ * M_fock) s t = (1 : Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ) s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  calc
    (∑ u : Finset (Fin N), star (M_fock u s) * M_fock u t)
        = ∑ u : Finset (Fin N),
            starRingEnd ℂ (b.ExteriorAlgebra.repr (Φ (b.ExteriorAlgebra s)) u) *
              b.ExteriorAlgebra.repr (Φ (b.ExteriorAlgebra t)) u := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [hentry u s, hentry u t, starRingEnd_apply]
    _ = Matrix.toLinearMapₛₗ₂ (starRingEnd ℂ) b.ExteriorAlgebra b.ExteriorAlgebra 1
          (Φ (b.ExteriorAlgebra s)) (Φ (b.ExteriorAlgebra t)) := by
          rw [Matrix.toLinearMapₛₗ₂_one_apply]
    _ = Matrix.toLinearMapₛₗ₂ (starRingEnd ℂ) b'.ExteriorAlgebra b'.ExteriorAlgebra 1
          (b'.ExteriorAlgebra s) (b'.ExteriorAlgebra t) := by
          rw [hmetricExt, hphi_basis s, hphi_basis t]
    _ = (1 : Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ) s t :=
          Matrix.toLinearMapₛₗ₂_apply_basis _ _ _ _ _

/-- Fermionic Gaussian basis-rotation unitary $\hat U$ on `FockOp N` induced by a single-particle
unitary matrix `U` via the functorial exterior-algebra lift `ExteriorAlgebra.map`. -/
noncomputable def fockGaussianUnitary (N : ℕ) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    Matrix.unitaryGroup (Finset (Fin N)) ℂ :=
  ⟨LinearMap.toMatrixAlgEquiv (Pi.basisFun ℂ (Finset (Fin N)))
      ((Pi.basisFun ℂ (Fin N)).ExteriorAlgebra.equivFun.conj
        (ExteriorAlgebra.map
          (Matrix.toLin (Pi.basisFun ℂ (Fin N)) (Pi.basisFun ℂ (Fin N))
            (U : Matrix (Fin N) (Fin N) ℂ))).toLinearMap),
    fockGaussianMatrix_mem_unitaryGroup N U⟩

/-- Underlying matrix characterization of `fockGaussianUnitary`. -/
theorem fockGaussianUnitary_def (N : ℕ) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    (fockGaussianUnitary N U : FockOp N) =
      LinearMap.toMatrixAlgEquiv (Pi.basisFun ℂ (Finset (Fin N)))
        ((Pi.basisFun ℂ (Fin N)).ExteriorAlgebra.equivFun.conj
          (ExteriorAlgebra.map
            (Matrix.toLin (Pi.basisFun ℂ (Fin N)) (Pi.basisFun ℂ (Fin N))
              (U : Matrix (Fin N) (Fin N) ℂ))).toLinearMap) := by
  rfl

/-- Coordinate action of `fockGaussianUnitary N U` on Fock space vectors: it intertwines
`ExteriorAlgebra.equivFun` with `ExteriorAlgebra.map` of the single-particle rotation. -/
theorem fockGaussianUnitary_mulVec_equivFun (N : ℕ) (U : Matrix.unitaryGroup (Fin N) ℂ)
    (x : ExteriorAlgebra ℂ (Fin N → ℂ)) :
    (fockGaussianUnitary N U : FockOp N) *ᵥ
        (Pi.basisFun ℂ (Fin N)).ExteriorAlgebra.equivFun x =
      (Pi.basisFun ℂ (Fin N)).ExteriorAlgebra.equivFun
        (ExteriorAlgebra.map
          (Matrix.toLin (Pi.basisFun ℂ (Fin N)) (Pi.basisFun ℂ (Fin N))
            (U : Matrix (Fin N) (Fin N) ℂ)) x) := by
  rw [fockGaussianUnitary_def, toMatrixAlgEquiv_basisFun_mulVec, LinearEquiv.conj_apply_apply,
    AlgHom.toLinearMap_apply, LinearEquiv.symm_apply_apply]

/-- Conjugating a canonical Fock creation operator by `fockGaussianUnitary N U` produces the
rotated creation operator. -/
theorem fockGaussianUnitary_conj_fockCreate (N : ℕ) (U : Matrix.unitaryGroup (Fin N) ℂ)
    (a : Fin N) :
    (fockGaussianUnitary N U : FockOp N) * fockCreate N a *
        (fockGaussianUnitary N U : FockOp N)ᴴ =
      rotatedCreate (fockAnnihilate N) (U : Matrix (Fin N) (Fin N) ℂ) a := by
  let b := Pi.basisFun ℂ (Fin N)
  let U₀ : Matrix (Fin N) (Fin N) ℂ := (U : Matrix (Fin N) (Fin N) ℂ)
  let U_fock : FockOp N := (fockGaussianUnitary N U : FockOp N)
  let Φ := ExteriorAlgebra.map (Matrix.toLin b b U₀)
  have hinter : U_fock * fockCreate N a = rotatedCreate (fockAnnihilate N) U₀ a * U_fock := by
    apply Matrix.mulVec_injective
    ext v
    obtain ⟨x, rfl⟩ := b.ExteriorAlgebra.equivFun.surjective v
    have hL :
        (U_fock * fockCreate N a) *ᵥ b.ExteriorAlgebra.equivFun x =
          b.ExteriorAlgebra.equivFun (Φ (ExteriorAlgebra.ι ℂ (b a) * x)) := by
      rw [← Matrix.mulVec_mulVec, fockCreate_def, toMatrixAlgEquiv_basisFun_mulVec,
        Module.Basis.exteriorCreation_equivFun]
      exact fockGaussianUnitary_mulVec_equivFun N U _
    have hphi_iota :
        Φ (ExteriorAlgebra.ι ℂ (b a)) = ∑ p : Fin N, U₀ p a • ExteriorAlgebra.ι ℂ (b p) := by
      rw [ExteriorAlgebra.map_apply_ι, Matrix.toLin_self, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_smul]
    have hL' :
        (U_fock * fockCreate N a) *ᵥ b.ExteriorAlgebra.equivFun x =
          ∑ p : Fin N, U₀ p a • b.ExteriorAlgebra.equivFun (ExteriorAlgebra.ι ℂ (b p) * Φ x) := by
      rw [hL, map_mul, hphi_iota, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [smul_mul_assoc, map_smul]
    have hR :
        (rotatedCreate (fockAnnihilate N) U₀ a * U_fock) *ᵥ b.ExteriorAlgebra.equivFun x =
          ∑ p : Fin N, U₀ p a • b.ExteriorAlgebra.equivFun (ExteriorAlgebra.ι ℂ (b p) * Φ x) := by
      rw [← Matrix.mulVec_mulVec, fockGaussianUnitary_mulVec_equivFun N U x, rotatedCreate_def,
        Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Matrix.smul_mulVec, star_fockAnnihilate, fockCreate_def,
        toMatrixAlgEquiv_basisFun_mulVec, Module.Basis.exteriorCreation_equivFun]
    exact congrFun (hL'.trans hR.symm) _
  have hunit : U_fock * U_fockᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp (fockGaussianUnitary N U).2
  calc
    U_fock * fockCreate N a * U_fockᴴ
        = (U_fock * fockCreate N a) * U_fockᴴ := rfl
    _ = (rotatedCreate (fockAnnihilate N) U₀ a * U_fock) * U_fockᴴ := by rw [hinter]
    _ = rotatedCreate (fockAnnihilate N) U₀ a * (U_fock * U_fockᴴ) := by rw [Matrix.mul_assoc]
    _ = rotatedCreate (fockAnnihilate N) U₀ a := by rw [hunit, Matrix.mul_one]

/-- Conjugating a canonical Fock annihilation operator by `fockGaussianUnitary N U` produces the
rotated annihilation operator. -/
theorem fockGaussianUnitary_conj_fockAnnihilate (N : ℕ) (U : Matrix.unitaryGroup (Fin N) ℂ)
    (a : Fin N) :
    (fockGaussianUnitary N U : FockOp N) * fockAnnihilate N a *
        (fockGaussianUnitary N U : FockOp N)ᴴ =
      rotatedAnnihilate (fockAnnihilate N) (U : Matrix (Fin N) (Fin N) ℂ) a := by
  have h := congrArg star (fockGaussianUnitary_conj_fockCreate N U a)
  have h1 :
      star (fockGaussianUnitary N U : FockOp N)ᴴ = (fockGaussianUnitary N U : FockOp N) :=
    Matrix.conjTranspose_conjTranspose _
  have h2 :
      star (fockGaussianUnitary N U : FockOp N) = (fockGaussianUnitary N U : FockOp N)ᴴ :=
    Matrix.star_eq_conjTranspose _
  rw [star_mul, star_mul, h1, h2, star_fockCreate, ← Matrix.mul_assoc,
    ← star_rotatedAnnihilate, star_star] at h
  exact h

/-- Conjugating a canonical number operator by `fockGaussianUnitary N U` produces the rotated
number operator. -/
theorem fockGaussianUnitary_conj_numberOp (N : ℕ) (U : Matrix.unitaryGroup (Fin N) ℂ)
    (a : Fin N) :
    (fockGaussianUnitary N U : FockOp N) * numberOp (fockAnnihilate N a) *
        (fockGaussianUnitary N U : FockOp N)ᴴ =
      rotatedNumberOp (fockAnnihilate N) (U : Matrix (Fin N) (Fin N) ℂ) a := by
  let U_fock : FockOp N := (fockGaussianUnitary N U : FockOp N)
  have hunit : U_fockᴴ * U_fock = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp (fockGaussianUnitary N U).2
  calc
    U_fock * numberOp (fockAnnihilate N a) * U_fockᴴ
        = U_fock * (fockCreate N a * fockAnnihilate N a) * U_fockᴴ := by
          rw [numberOp_def, star_fockAnnihilate]
    _ = (U_fock * fockCreate N a * U_fockᴴ) * (U_fock * fockAnnihilate N a * U_fockᴴ) := by
          simp only [Matrix.mul_assoc]
          have hmid :
              U_fockᴴ * (U_fock * (fockAnnihilate N a * U_fockᴴ)) =
                fockAnnihilate N a * U_fockᴴ := by
            rw [← Matrix.mul_assoc U_fockᴴ U_fock, hunit, Matrix.one_mul]
          rw [hmid]
    _ = rotatedCreate (fockAnnihilate N) (U : Matrix (Fin N) (Fin N) ℂ) a *
          rotatedAnnihilate (fockAnnihilate N) (U : Matrix (Fin N) (Fin N) ℂ) a := by
          rw [fockGaussianUnitary_conj_fockCreate, fockGaussianUnitary_conj_fockAnnihilate]
    _ = rotatedNumberOp (fockAnnihilate N) (U : Matrix (Fin N) (Fin N) ℂ) a :=
          (rotatedNumberOp_eq_mul (fockAnnihilate N) (U : Matrix (Fin N) (Fin N) ℂ) a).symm

private lemma rotatedNumberOp_one_eq (N : ℕ) (a : Fin N) :
    rotatedNumberOp (fockAnnihilate N) (1 : Matrix (Fin N) (Fin N) ℂ) a =
      numberOp (fockAnnihilate N a) := by
  rw [rotatedNumberOp_def]
  congr 1
  rw [rotatedAnnihilate_def, Finset.sum_eq_single a]
  · simp
  · intro p _ hpa
    simp [Matrix.one_apply_ne hpa]
  · simp

/-- The exponential of a rotated low-rank term is conjugate by `fockGaussianUnitary N U` to the
exponential of the corresponding diagonalized low-rank term in the computational Fock basis. -/
theorem fockGaussianUnitary_conj_exp_diagLowRankTerm (N : ℕ) (σL : ℝ)
    (U : Matrix.unitaryGroup (Fin N) ℂ) (lam : Fin N → ℂ) (t : ℂ) :
    NormedSpace.exp (t • lowRankTerm (fockAnnihilate N) σL (U : Matrix (Fin N) (Fin N) ℂ) lam) =
      (fockGaussianUnitary N U : FockOp N) *
        NormedSpace.exp
          (t • lowRankTerm (fockAnnihilate N) σL (1 : Matrix (Fin N) (Fin N) ℂ) lam) *
        (fockGaussianUnitary N U : FockOp N)ᴴ := by
  have hunitL :
      (fockGaussianUnitary N U : FockOp N)ᴴ * (fockGaussianUnitary N U : FockOp N) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp (fockGaussianUnitary N U).2
  have hunitR :
      (fockGaussianUnitary N U : FockOp N) * (fockGaussianUnitary N U : FockOp N)ᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp (fockGaussianUnitary N U).2
  let u : (FockOp N)ˣ :=
    ⟨(fockGaussianUnitary N U : FockOp N), (fockGaussianUnitary N U : FockOp N)ᴴ, hunitR, hunitL⟩
  let φ : FockOp N →ₐ[ℂ] FockOp N :=
    { toFun := fun X ↦
        (fockGaussianUnitary N U : FockOp N) * X * (fockGaussianUnitary N U : FockOp N)ᴴ
      map_one' := by rw [Matrix.mul_one, hunitR]
      map_mul' := fun X Y ↦ by
        simp only [Matrix.mul_assoc]
        have hmid :
            (fockGaussianUnitary N U : FockOp N)ᴴ *
                ((fockGaussianUnitary N U : FockOp N) *
                  (Y * (fockGaussianUnitary N U : FockOp N)ᴴ)) =
              Y * (fockGaussianUnitary N U : FockOp N)ᴴ := by
          rw [← Matrix.mul_assoc (fockGaussianUnitary N U : FockOp N)ᴴ, hunitL, Matrix.one_mul]
        rw [hmid]
      map_zero' := by simp
      map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          Matrix.mul_one, hunitR] }
  have hconj_term :
      φ (t • lowRankTerm (fockAnnihilate N) σL (1 : Matrix (Fin N) (Fin N) ℂ) lam) =
        t • lowRankTerm (fockAnnihilate N) σL (U : Matrix (Fin N) (Fin N) ℂ) lam := by
    rw [lowRankTerm_def, lowRankTerm_def, map_smul, map_smul, map_smul, map_sum]
    congr 1; congr 1; congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, map_mul]
    have hna :
        φ (rotatedNumberOp (fockAnnihilate N) (1 : Matrix (Fin N) (Fin N) ℂ) a) =
          rotatedNumberOp (fockAnnihilate N) (U : Matrix (Fin N) (Fin N) ℂ) a := by
      change (fockGaussianUnitary N U : FockOp N) *
          rotatedNumberOp (fockAnnihilate N) 1 a * (fockGaussianUnitary N U : FockOp N)ᴴ = _
      rw [rotatedNumberOp_one_eq, fockGaussianUnitary_conj_numberOp]
    have hnb :
        φ (rotatedNumberOp (fockAnnihilate N) (1 : Matrix (Fin N) (Fin N) ℂ) b) =
          rotatedNumberOp (fockAnnihilate N) (U : Matrix (Fin N) (Fin N) ℂ) b := by
      change (fockGaussianUnitary N U : FockOp N) *
          rotatedNumberOp (fockAnnihilate N) 1 b * (fockGaussianUnitary N U : FockOp N)ᴴ = _
      rw [rotatedNumberOp_one_eq, fockGaussianUnitary_conj_numberOp]
    rw [hna, hnb]
  have hconj_exp :=
    Matrix.exp_units_conj u
      (t • lowRankTerm (fockAnnihilate N) σL (1 : Matrix (Fin N) (Fin N) ℂ) lam)
  change NormedSpace.exp
      (φ (t • lowRankTerm (fockAnnihilate N) σL (1 : Matrix (Fin N) (Fin N) ℂ) lam)) =
    (fockGaussianUnitary N U : FockOp N) *
      NormedSpace.exp
        (t • lowRankTerm (fockAnnihilate N) σL (1 : Matrix (Fin N) (Fin N) ℂ) lam) *
      (fockGaussianUnitary N U : FockOp N)ᴴ at hconj_exp
  rw [hconj_term] at hconj_exp
  exact hconj_exp

end FermionicGaussianUnitary

section LieTrotterBounds

open scoped Topology

/-- Bound on `‖exp X - 1‖` in a complete normed `ℝ`-algebra. -/
theorem norm_exp_sub_one_le {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (X : B) :
    ‖NormedSpace.exp X - 1‖ ≤ ‖X‖ * Real.exp ‖X‖ := by
  let f : ℕ → B := fun n ↦ ((Nat.factorial n : ℝ)⁻¹) • X ^ n
  have hhas : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, f n) Filter.atTop
      (𝓝 (NormedSpace.exp X)) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X).tendsto_sum_nat
  have hshift :
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, f (n + 1)) Filter.atTop
        (𝓝 (NormedSpace.exp X - 1)) := by
    have h1 := (hhas.comp (Filter.tendsto_add_atTop_nat 1)).sub_const (1 : B)
    refine h1.congr fun N ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Finset.sum_range_succ']
    have hf0 : f 0 = 1 := by simp [f]
    rw [hf0, add_sub_cancel_right]
  refine le_of_tendsto hshift.norm (Filter.Eventually.of_forall fun N ↦ ?_)
  calc
    ‖∑ n ∈ Finset.range N, f (n + 1)‖
        ≤ ∑ n ∈ Finset.range N, ‖f (n + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range N, ‖X‖ * (‖X‖ ^ n / (Nat.factorial n : ℝ)) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          have hpow : ‖X ^ (n + 1)‖ ≤ ‖X‖ ^ (n + 1) := norm_pow_le' X (Nat.succ_pos n)
          have hfac : (Nat.factorial n : ℝ) ≤ ((n + 1).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le (Nat.le_succ n)
          have hinv : (((n + 1).factorial : ℝ)⁻¹) ≤ (Nat.factorial n : ℝ)⁻¹ := by gcongr
          calc
            ‖f (n + 1)‖ = ((n + 1).factorial : ℝ)⁻¹ * ‖X ^ (n + 1)‖ := by simp [f, norm_smul]
            _ ≤ ((n + 1).factorial : ℝ)⁻¹ * ‖X‖ ^ (n + 1) := by gcongr
            _ ≤ (Nat.factorial n : ℝ)⁻¹ * ‖X‖ ^ (n + 1) := by gcongr
            _ = ‖X‖ * (‖X‖ ^ n / (Nat.factorial n : ℝ)) := by
                  rw [pow_succ', div_eq_mul_inv]; ring
    _ = ‖X‖ * ∑ n ∈ Finset.range N, ‖X‖ ^ n / (Nat.factorial n : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ ‖X‖ * Real.exp ‖X‖ := by
          gcongr
          exact Real.sum_le_exp_of_nonneg (norm_nonneg X) N

/-- Quadratic remainder bound on `‖exp X - 1 - X‖` in a complete normed `ℝ`-algebra. -/
theorem norm_exp_sub_one_sub_le {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (X : B) :
    ‖NormedSpace.exp X - 1 - X‖ ≤ (‖X‖ ^ 2 / 2) * Real.exp ‖X‖ := by
  let f : ℕ → B := fun n ↦ ((Nat.factorial n : ℝ)⁻¹) • X ^ n
  have hhas : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, f n) Filter.atTop
      (𝓝 (NormedSpace.exp X)) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X).tendsto_sum_nat
  have hshift :
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, f (n + 2)) Filter.atTop
        (𝓝 (NormedSpace.exp X - 1 - X)) := by
    have h2 := ((hhas.comp (Filter.tendsto_add_atTop_nat 2)).sub_const (1 : B)).sub_const X
    refine h2.congr fun N ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hf0 : f 0 = 1 := by simp [f]
    have hf1 : f (0 + 1) = X := by simp [f]
    have hsum : (∑ m ∈ Finset.range N, f (m + 1 + 1)) = ∑ n ∈ Finset.range N, f (n + 2) := rfl
    rw [hf0, hf1, hsum]
    abel
  refine le_of_tendsto hshift.norm (Filter.Eventually.of_forall fun N ↦ ?_)
  calc
    ‖∑ n ∈ Finset.range N, f (n + 2)‖
        ≤ ∑ n ∈ Finset.range N, ‖f (n + 2)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range N, (‖X‖ ^ 2 / 2) * (‖X‖ ^ n / (Nat.factorial n : ℝ)) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          have hpow : ‖X ^ (n + 2)‖ ≤ ‖X‖ ^ (n + 2) := norm_pow_le' X (Nat.succ_pos (n + 1))
          have hfac : (2 * (Nat.factorial n : ℝ)) ≤ ((n + 2).factorial : ℝ) := by
            have hnat : 2 * Nat.factorial n ≤ (n + 2).factorial := by
              rw [Nat.factorial_succ, Nat.factorial_succ]
              have h2 : 2 ≤ (n + 2) * (n + 1) := by nlinarith
              calc
                2 * Nat.factorial n ≤ ((n + 2) * (n + 1)) * Nat.factorial n :=
                  Nat.mul_le_mul_right _ h2
                _ = (n + 1 + 1) * ((n + 1) * Nat.factorial n) := by ring
            exact_mod_cast hnat
          have hinv : (((n + 2).factorial : ℝ)⁻¹) ≤ (2 * (Nat.factorial n : ℝ))⁻¹ := by gcongr
          calc
            ‖f (n + 2)‖ = ((n + 2).factorial : ℝ)⁻¹ * ‖X ^ (n + 2)‖ := by simp [f, norm_smul]
            _ ≤ ((n + 2).factorial : ℝ)⁻¹ * ‖X‖ ^ (n + 2) := by gcongr
            _ ≤ (2 * (Nat.factorial n : ℝ))⁻¹ * ‖X‖ ^ (n + 2) := by gcongr
            _ = (‖X‖ ^ 2 / 2) * (‖X‖ ^ n / (Nat.factorial n : ℝ)) := by
                  rw [pow_add, mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
    _ = (‖X‖ ^ 2 / 2) * ∑ n ∈ Finset.range N, ‖X‖ ^ n / (Nat.factorial n : ℝ) := by
          rw [← Finset.mul_sum]
    _ ≤ (‖X‖ ^ 2 / 2) * Real.exp ‖X‖ := by
          gcongr
          exact Real.sum_le_exp_of_nonneg (norm_nonneg X) N

/-- Two-term first-order Lie–Trotter error bound in a complete normed `ℝ`-algebra. -/
theorem norm_exp_add_sub_exp_mul_exp_le {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] (X Y : B) :
    ‖NormedSpace.exp (X + Y) - NormedSpace.exp X * NormedSpace.exp Y‖ ≤
      (‖X + Y‖ ^ 2 / 2) * Real.exp ‖X + Y‖ +
        (‖X‖ ^ 2 / 2) * Real.exp ‖X‖ +
        (‖Y‖ ^ 2 / 2) * Real.exp ‖Y‖ +
        (‖X‖ * Real.exp ‖X‖) * (‖Y‖ * Real.exp ‖Y‖) := by
  have hid :
      NormedSpace.exp (X + Y) - NormedSpace.exp X * NormedSpace.exp Y =
        (NormedSpace.exp (X + Y) - 1 - (X + Y)) - (NormedSpace.exp X - 1 - X) -
          (NormedSpace.exp Y - 1 - Y) - (NormedSpace.exp X - 1) * (NormedSpace.exp Y - 1) := by
    noncomm_ring
  rw [hid]
  have h1 := norm_exp_sub_one_sub_le (X + Y)
  have h2 := norm_exp_sub_one_sub_le X
  have h3 := norm_exp_sub_one_sub_le Y
  have h4 := norm_exp_sub_one_le X
  have h5 := norm_exp_sub_one_le Y
  have hprod :
      ‖(NormedSpace.exp X - 1) * (NormedSpace.exp Y - 1)‖ ≤
        (‖X‖ * Real.exp ‖X‖) * (‖Y‖ * Real.exp ‖Y‖) :=
    (norm_mul_le _ _).trans (mul_le_mul h4 h5 (norm_nonneg _) (by positivity))
  have htri :
      ‖(NormedSpace.exp (X + Y) - 1 - (X + Y)) - (NormedSpace.exp X - 1 - X) -
          (NormedSpace.exp Y - 1 - Y) - (NormedSpace.exp X - 1) * (NormedSpace.exp Y - 1)‖ ≤
        ‖NormedSpace.exp (X + Y) - 1 - (X + Y)‖ + ‖NormedSpace.exp X - 1 - X‖ +
          ‖NormedSpace.exp Y - 1 - Y‖ +
          ‖(NormedSpace.exp X - 1) * (NormedSpace.exp Y - 1)‖ := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    exact norm_sub_le _ _
  linarith

private lemma norm_exp_smul_add_sub_le {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] (X Y : B) :
    ∃ K ≥ 0, ∀ t : ℂ, ‖t‖ ≤ 1 →
      ‖NormedSpace.exp (t • (X + Y)) -
        NormedSpace.exp (t • X) * NormedSpace.exp (t • Y)‖ ≤ K * ‖t‖ ^ 2 := by
  let K : ℝ :=
    (‖X + Y‖ ^ 2 / 2) * Real.exp ‖X + Y‖ + (‖X‖ ^ 2 / 2) * Real.exp ‖X‖ +
      (‖Y‖ ^ 2 / 2) * Real.exp ‖Y‖ + (‖X‖ * Real.exp ‖X‖) * (‖Y‖ * Real.exp ‖Y‖)
  refine ⟨K, by positivity, fun t ht ↦ ?_⟩
  rw [smul_add]
  have htwo := norm_exp_add_sub_exp_mul_exp_le (t • X) (t • Y)
  have hterm : ∀ Z : B, (‖t • Z‖ ^ 2 / 2) * Real.exp ‖t • Z‖ ≤
      ((‖Z‖ ^ 2 / 2) * Real.exp ‖Z‖) * ‖t‖ ^ 2 := by
    intro Z
    have hle : ‖t‖ * ‖Z‖ ≤ ‖Z‖ := by simpa using mul_le_mul_of_nonneg_right ht (norm_nonneg Z)
    have hexp : Real.exp (‖t‖ * ‖Z‖) ≤ Real.exp ‖Z‖ := Real.exp_le_exp.mpr hle
    rw [norm_smul]
    calc
      ((‖t‖ * ‖Z‖) ^ 2 / 2) * Real.exp (‖t‖ * ‖Z‖)
          = ((‖Z‖ ^ 2 / 2) * Real.exp (‖t‖ * ‖Z‖)) * ‖t‖ ^ 2 := by ring
      _ ≤ ((‖Z‖ ^ 2 / 2) * Real.exp ‖Z‖) * ‖t‖ ^ 2 := by gcongr
  have hlin : ∀ Z : B, ‖t • Z‖ * Real.exp ‖t • Z‖ ≤ (‖Z‖ * Real.exp ‖Z‖) * ‖t‖ := by
    intro Z
    have hle : ‖t‖ * ‖Z‖ ≤ ‖Z‖ := by simpa using mul_le_mul_of_nonneg_right ht (norm_nonneg Z)
    have hexp : Real.exp (‖t‖ * ‖Z‖) ≤ Real.exp ‖Z‖ := Real.exp_le_exp.mpr hle
    rw [norm_smul]
    calc
      (‖t‖ * ‖Z‖) * Real.exp (‖t‖ * ‖Z‖)
          = (‖Z‖ * Real.exp (‖t‖ * ‖Z‖)) * ‖t‖ := by ring
      _ ≤ (‖Z‖ * Real.exp ‖Z‖) * ‖t‖ := by gcongr
  have hXY : ‖t • X + t • Y‖ ^ 2 / 2 * Real.exp ‖t • X + t • Y‖ ≤
      ((‖X + Y‖ ^ 2 / 2) * Real.exp ‖X + Y‖) * ‖t‖ ^ 2 := by
    rw [← smul_add]; exact hterm (X + Y)
  have hcross :
      (‖t • X‖ * Real.exp ‖t • X‖) * (‖t • Y‖ * Real.exp ‖t • Y‖) ≤
        ((‖X‖ * Real.exp ‖X‖) * (‖Y‖ * Real.exp ‖Y‖)) * ‖t‖ ^ 2 := by
    calc
      (‖t • X‖ * Real.exp ‖t • X‖) * (‖t • Y‖ * Real.exp ‖t • Y‖)
          ≤ ((‖X‖ * Real.exp ‖X‖) * ‖t‖) * ((‖Y‖ * Real.exp ‖Y‖) * ‖t‖) :=
            mul_le_mul (hlin X) (hlin Y) (by positivity) (by positivity)
      _ = ((‖X‖ * Real.exp ‖X‖) * (‖Y‖ * Real.exp ‖Y‖)) * ‖t‖ ^ 2 := by ring
  calc
    ‖NormedSpace.exp (t • X + t • Y) - NormedSpace.exp (t • X) * NormedSpace.exp (t • Y)‖
        ≤ ((‖X + Y‖ ^ 2 / 2) * Real.exp ‖X + Y‖) * ‖t‖ ^ 2 +
            ((‖X‖ ^ 2 / 2) * Real.exp ‖X‖) * ‖t‖ ^ 2 +
            ((‖Y‖ ^ 2 / 2) * Real.exp ‖Y‖) * ‖t‖ ^ 2 +
            ((‖X‖ * Real.exp ‖X‖) * (‖Y‖ * Real.exp ‖Y‖)) * ‖t‖ ^ 2 := by
          linarith [htwo, hXY, hterm X, hterm Y, hcross]
    _ = K * ‖t‖ ^ 2 := by dsimp only [K]; ring

/-- Iterated first-order Lie–Trotter product error bound for an arbitrary finite list of
generators `xs : List B`, giving a quadratic bound `C * ‖t‖ ^ 2` for `‖t‖ ≤ 1`. -/
theorem norm_exp_sum_sub_prod_exp_le {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] (xs : List B) :
    ∃ C ≥ 0, ∀ t : ℂ, ‖t‖ ≤ 1 →
      ‖NormedSpace.exp (t • xs.sum) - (xs.map fun X ↦ NormedSpace.exp (t • X)).prod‖ ≤
        C * ‖t‖ ^ 2 := by
  induction xs with
  | nil => refine ⟨0, le_rfl, fun t _ ↦ by simp⟩
  | cons X ys ih =>
    obtain ⟨C_ys, hC_ys, hys⟩ := ih
    obtain ⟨K, hK, htwo⟩ := norm_exp_smul_add_sub_le X ys.sum
    let M : ℝ := ‖(1 : B)‖ + ‖X‖ * Real.exp ‖X‖
    have hM_nonneg : 0 ≤ M := by positivity
    refine ⟨K + M * C_ys, by positivity, fun t ht ↦ ?_⟩
    have hX_bound : ‖NormedSpace.exp (t • X)‖ ≤ M := by
      have hsplit : NormedSpace.exp (t • X) = 1 + (NormedSpace.exp (t • X) - 1) := by abel
      have hsub := norm_exp_sub_one_le (t • X)
      have hle : ‖t • X‖ ≤ ‖X‖ := by
        rw [norm_smul]; simpa using mul_le_mul_of_nonneg_right ht (norm_nonneg X)
      have hexp : Real.exp ‖t • X‖ ≤ Real.exp ‖X‖ := Real.exp_le_exp.mpr hle
      calc
        ‖NormedSpace.exp (t • X)‖ = ‖(1 : B) + (NormedSpace.exp (t • X) - 1)‖ := by rw [← hsplit]
        _ ≤ ‖(1 : B)‖ + ‖NormedSpace.exp (t • X) - 1‖ := norm_add_le _ _
        _ ≤ ‖(1 : B)‖ + ‖t • X‖ * Real.exp ‖t • X‖ := by linarith
        _ ≤ ‖(1 : B)‖ + ‖X‖ * Real.exp ‖X‖ := by gcongr
    have hsplit_err :
        NormedSpace.exp (t • (X :: ys).sum) -
            ((X :: ys).map fun Z ↦ NormedSpace.exp (t • Z)).prod =
          (NormedSpace.exp (t • (X + ys.sum)) -
            NormedSpace.exp (t • X) * NormedSpace.exp (t • ys.sum)) +
          NormedSpace.exp (t • X) *
            (NormedSpace.exp (t • ys.sum) - (ys.map fun Z ↦ NormedSpace.exp (t • Z)).prod) := by
      simp only [List.sum_cons, List.map_cons, List.prod_cons]
      noncomm_ring
    rw [hsplit_err]
    have h1 := htwo t ht
    have h2 := hys t ht
    have hmul :
        ‖NormedSpace.exp (t • X) *
            (NormedSpace.exp (t • ys.sum) - (ys.map fun Z ↦ NormedSpace.exp (t • Z)).prod)‖ ≤
          M * (C_ys * ‖t‖ ^ 2) :=
      (norm_mul_le _ _).trans (mul_le_mul hX_bound h2 (norm_nonneg _) hM_nonneg)
    refine (norm_add_le _ _).trans ?_
    calc
      ‖NormedSpace.exp (t • (X + ys.sum)) -
            NormedSpace.exp (t • X) * NormedSpace.exp (t • ys.sum)‖ +
          ‖NormedSpace.exp (t • X) *
            (NormedSpace.exp (t • ys.sum) - (ys.map fun Z ↦ NormedSpace.exp (t • Z)).prod)‖
          ≤ K * ‖t‖ ^ 2 + M * (C_ys * ‖t‖ ^ 2) := add_le_add h1 hmul
      _ = (K + M * C_ys) * ‖t‖ ^ 2 := by ring

end LieTrotterBounds

section TrotterBound

open scoped Matrix.Norms.Operator

/-- First-order Lie–Trotter simulation error bound for the complex-basis low-rank decomposition
of an eight-fold symmetric fermionic Hamiltonian on `FockOp N`: using the symmetric/antisymmetric
partition `(L_S, L_A)` and single-particle Gaussian unitaries `fockGaussianUnitary N (U_S L)` and
`fockGaussianUnitary N (U_A L)`, the Trotter error over step `Δt` (`|Δt| ≤ 1`) is `O(Δt ^ 2)`
under the matrix operator norm. -/
theorem trotter_lowRank_hamiltonian_error_bound (N : ℕ) (f : Fin N → Fin N → ℂ)
    {h : Fin N → Fin N → Fin N → Fin N → ℝ} (hh : IsEightfoldSymmetric h) :
    ∃ (σ : Fin N × Fin N → ℝ) (L_S L_A : Finset (Fin N × Fin N))
      (lS lA : List (Fin N × Fin N))
      (U_S U_A : Fin N × Fin N → Matrix.unitaryGroup (Fin N) ℂ)
      (d_S d_A : Fin N × Fin N → Fin N → ℝ) (C : ℝ),
      lS.Nodup ∧ lA.Nodup ∧ lS.toFinset = L_S ∧ lA.toFinset = L_A ∧
      Disjoint L_S L_A ∧ L_S ∪ L_A = Finset.univ ∧ 0 ≤ C ∧
      ∀ Δt : ℝ, |Δt| ≤ 1 →
        let t : ℂ := Complex.I * (Δt : ℂ)
        ‖NormedSpace.exp
            (t • hamiltonian (fockAnnihilate N) f (fun p q r s ↦ (h p q r s : ℂ))) -
          NormedSpace.exp
            (t • (oneBodyOp (fockAnnihilate N) f +
              oneBodyOp (fockAnnihilate N)
                (oneBodyCorrection fun p q r s ↦ (h p q r s : ℂ)))) *
            ((lS.map fun L ↦
                (fockGaussianUnitary N (U_S L) : FockOp N) *
                  NormedSpace.exp
                    (t • lowRankTerm (fockAnnihilate N) (σ L) 1 (fun a ↦ (d_S L a : ℂ))) *
                  (fockGaussianUnitary N (U_S L) : FockOp N)ᴴ).prod *
             (lA.map fun L ↦
                (fockGaussianUnitary N (U_A L) : FockOp N) *
                  NormedSpace.exp
                    (t • lowRankTerm (fockAnnihilate N) (σ L) 1
                      (fun a ↦ -(Complex.I * (d_A L a : ℂ)))) *
                  (fockGaussianUnitary N (U_A L) : FockOp N)ᴴ).prod)‖ ≤
          C * Δt ^ 2 := by
  classical
  obtain ⟨σ, L_S, L_A, U_S, U_A, d_S, d_A, hdisj, hunion, hdecomp⟩ :=
    hamiltonian_eq_lowRank (isFermionicCAR_fockAnnihilate N) f hh
  let lS : List (Fin N × Fin N) := L_S.toList
  let lA : List (Fin N × Fin N) := L_A.toList
  have hlS_nodup : lS.Nodup := Finset.nodup_toList L_S
  have hlA_nodup : lA.Nodup := Finset.nodup_toList L_A
  have hlS_finset : lS.toFinset = L_S := Finset.toList_toFinset L_S
  have hlA_finset : lA.toFinset = L_A := Finset.toList_toFinset L_A
  let H₁ : FockOp N :=
    oneBodyOp (fockAnnihilate N) f +
      oneBodyOp (fockAnnihilate N) (oneBodyCorrection fun p q r s ↦ (h p q r s : ℂ))
  let vS : Fin N × Fin N → FockOp N := fun L ↦
    lowRankTerm (fockAnnihilate N) (σ L) (U_S L : Matrix (Fin N) (Fin N) ℂ)
      (fun a ↦ (d_S L a : ℂ))
  let vA : Fin N × Fin N → FockOp N := fun L ↦
    lowRankTerm (fockAnnihilate N) (σ L) (U_A L : Matrix (Fin N) (Fin N) ℂ)
      (fun a ↦ -(Complex.I * (d_A L a : ℂ)))
  let xs : List (FockOp N) := H₁ :: (lS.map vS ++ lA.map vA)
  have hxs_sum : xs.sum = hamiltonian (fockAnnihilate N) f (fun p q r s ↦ (h p q r s : ℂ)) := by
    have hsumS : (lS.map vS).sum =
        lowRankInteractionSum (fockAnnihilate N) σ L_S
          (fun L ↦ (U_S L : Matrix (Fin N) (Fin N) ℂ)) (fun L a ↦ (d_S L a : ℂ)) := by
      rw [lowRankInteractionSum_def, ← hlS_finset, List.sum_toFinset _ hlS_nodup]
    have hsumA : (lA.map vA).sum =
        lowRankInteractionSum (fockAnnihilate N) σ L_A
          (fun L ↦ (U_A L : Matrix (Fin N) (Fin N) ℂ))
          (fun L a ↦ -(Complex.I * (d_A L a : ℂ))) := by
      rw [lowRankInteractionSum_def, ← hlA_finset, List.sum_toFinset _ hlA_nodup]
    calc
      xs.sum = H₁ + ((lS.map vS).sum + (lA.map vA).sum) := by simp [xs]
      _ = H₁ + lowRankInteractionSum (fockAnnihilate N) σ L_S
            (fun L ↦ (U_S L : Matrix (Fin N) (Fin N) ℂ)) (fun L a ↦ (d_S L a : ℂ)) +
          lowRankInteractionSum (fockAnnihilate N) σ L_A
            (fun L ↦ (U_A L : Matrix (Fin N) (Fin N) ℂ))
            (fun L a ↦ -(Complex.I * (d_A L a : ℂ))) := by
            rw [hsumS, hsumA, ← add_assoc]
      _ = hamiltonian (fockAnnihilate N) f (fun p q r s ↦ (h p q r s : ℂ)) := hdecomp.symm
  obtain ⟨C, hC, hbound⟩ := norm_exp_sum_sub_prod_exp_le xs
  refine ⟨σ, L_S, L_A, lS, lA, U_S, U_A, d_S, d_A, C,
    hlS_nodup, hlA_nodup, hlS_finset, hlA_finset, hdisj, hunion, hC, fun Δt hΔt ↦ ?_⟩
  dsimp only
  let t : ℂ := Complex.I * (Δt : ℂ)
  have ht_norm : ‖t‖ = |Δt| := by simp [t, Complex.norm_I, Complex.norm_real]
  have ht_le : ‖t‖ ≤ 1 := by rwa [ht_norm]
  have ht_sq : ‖t‖ ^ 2 = Δt ^ 2 := by rw [ht_norm, sq_abs]
  have hprod_eq :
      (xs.map fun X ↦ NormedSpace.exp (t • X)).prod =
        NormedSpace.exp (t • H₁) *
          ((lS.map fun L ↦
              (fockGaussianUnitary N (U_S L) : FockOp N) *
                NormedSpace.exp
                  (t • lowRankTerm (fockAnnihilate N) (σ L) 1 (fun a ↦ (d_S L a : ℂ))) *
                (fockGaussianUnitary N (U_S L) : FockOp N)ᴴ).prod *
           (lA.map fun L ↦
              (fockGaussianUnitary N (U_A L) : FockOp N) *
                NormedSpace.exp
                  (t • lowRankTerm (fockAnnihilate N) (σ L) 1
                    (fun a ↦ -(Complex.I * (d_A L a : ℂ)))) *
                (fockGaussianUnitary N (U_A L) : FockOp N)ᴴ).prod) := by
    simp only [xs, List.map_cons, List.prod_cons, List.map_append, List.prod_append, List.map_map]
    congr 1
    congr 1
    · congr 1
      refine List.map_congr_left fun L _ ↦ ?_
      exact fockGaussianUnitary_conj_exp_diagLowRankTerm N (σ L) (U_S L)
        (fun a ↦ (d_S L a : ℂ)) t
    · congr 1
      refine List.map_congr_left fun L _ ↦ ?_
      exact fockGaussianUnitary_conj_exp_diagLowRankTerm N (σ L) (U_A L)
        (fun a ↦ -(Complex.I * (d_A L a : ℂ))) t
  rw [← hxs_sum, ← hprod_eq, ← ht_sq]
  exact hbound t ht_le

end TrotterBound

end Papers.arxiv_2109_09404
