module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Noschese, Lothar Reichel,
   "Estimating and increasing the structural robustness of a network", arXiv:2103.00247,
   https://arxiv.org/abs/2103.00247. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TransientGrowth.Pseudospectrum
public import PaperLib.LinearAlgebra.Matrix.PerronSensitivity
public import Papers.arxiv_2103_00247.NetworkRobustness
public import Papers.arxiv_2103_00247.NonsymmTridiagonal
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Unstructured, Sparsity-Structured, and Tridiagonal Toeplitz Wilkinson Perturbations

This module formalizes the spectral-radius estimation and structured Wilkinson perturbation theory
from Section 3 of Noschese and Reichel, *Estimating and increasing the structural robustness of a
network*, under standard Lean axioms:

1. **Nonnegative reducible versus irreducible Perron eigenvectors**: nonnegative Perron eigenvector
   existence (`exists_nonneg_mulVec_eq_perronRoot_smul`), complex spectrum membership
   (`perronRoot_mem_complex_spectrum_of_nonneg`), non-uniqueness on reducible `1 : Matrix (Fin 2)
   (Fin 2) ℝ` (`exists_reducible_nonunique_perron_eigenvector`), and simultaneous uniqueness of
   positive unit right and left Perron eigenvectors (`existsUnique_unit_perronVecs`).
2. **Unstructured Wilkinson perturbations and uniform surrogates**: unit operator and Frobenius
   norms of `Matrix.wilkinsonMatrix A`, worst-case sensitivity bound `≤ perronCondNumber A` and
   attainment, local simple Perron branch (`exists_perronBranch_hasDerivAt_wilkinsonMatrix`),
   right derivative on `[0, ∞)` (`hasDerivWithinAt_perronRoot_wilkinsonMatrix`), failure of
   two-sided `HasDerivAt` of `Matrix.perronRoot` at `0` on `symmTridiagToeplitz 2 1`
   (`not_hasDerivAt_perronRoot_wilkinsonMatrix_symmTridiag_two`), positivity, irreducibility,
   `δ`-pseudospectrum containment, arbitrarily ill-conditioned `2 × 2` networks
   (`exists_perronCondNumber_gt`), and `uniformRankOneMatrix`.
3. **Sparsity-structured (`S`-structured) Wilkinson perturbations**: `supportSubspace A`,
   `supportCone A`, orthogonal Frobenius projection `supportProj A M`, `supportWilkinsonPerturb A`,
   `supportPerronCondNumber A`, Frobenius-unit optimality, `κ_S ≤ κ`, two-sided `HasDerivAt` at `0`,
   irreducibility, sparsity invariance, pseudospectrum containment, and `supportUniformPerturb A`.
4. **Tridiagonal Toeplitz (`T`-structured) Wilkinson perturbations**: `tridiagToeplitzCone n`, cone
   optimality of `tridiagToeplitzProj`, `tridiagToeplitzWilkinsonPerturb`,
   `tridiagToeplitzPerronCondNumber`, Frobenius-unit optimality, hierarchy `κ_T ≤ κ_S ≤ κ`,
   closed-form perturbed Perron root, irreducibility, two-sided `HasDerivAt`, pseudospectrum
   containment, and `tridiagToeplitzUniformPerturb n` (coinciding with the symmetric `E_T`).
5. **Joint intended-domain non-vacuity**: `intendedDomain_nonvacuity_section3` on `Fin 3`.

## Main declarations

* `exists_nonneg_mulVec_eq_perronRoot_smul`, `perronRoot_mem_complex_spectrum_of_nonneg`,
  `exists_reducible_nonunique_perron_eigenvector`, `existsUnique_unit_perronVecs`
* `l2_opNorm_wilkinsonMatrix`, `frobenius_norm_wilkinsonMatrix`,
  `perron_sensitivity_le_perronCondNumber`, `wilkinsonMatrix_attains_perronCondNumber`,
  `exists_perronBranch_hasDerivAt_wilkinsonMatrix`, `hasDerivWithinAt_perronRoot_wilkinsonMatrix`,
  `not_hasDerivAt_perronRoot_wilkinsonMatrix_symmTridiag_two`, `isPos_add_smul_wilkinsonMatrix`,
  `perronRoot_add_smul_wilkinsonMatrix_mem_pseudospectrum`, `exists_perronCondNumber_gt`,
  `uniformUnitVec`, `uniformRankOneMatrix`, `perron_sensitivity_uniformRankOneMatrix_le`
* `supportSubspace`, `supportCone`, `supportProj`, `supportWilkinsonPerturb`,
  `supportPerronCondNumber`, `support_perron_sensitivity_le_supportPerronCondNumber`,
  `supportPerronCondNumber_le_perronCondNumber`, `hasDerivAt_perronRoot_supportWilkinsonPerturb`,
  `supportUniformPerturb`, `perron_sensitivity_supportUniformPerturb_le`
* `tridiagToeplitzCone`, `tridiagToeplitzWilkinsonPerturb`, `tridiagToeplitzPerronCondNumber`,
  `tridiagToeplitz_perron_sensitivity_le_condNumber`,
  `tridiagToeplitzPerronCondNumber_le_support_le_perron`,
  `perronRoot_add_smul_tridiagToeplitzWilkinsonPerturb`,
  `hasDerivAt_perronRoot_tridiagToeplitzWilkinsonPerturb`, `tridiagToeplitzUniformPerturb`,
  `tridiagToeplitzUniformPerturb_eq_tridiagToeplitz`,
  `tridiagToeplitzWilkinsonPerturb_symm_eq_uniform`, `intendedDomain_nonvacuity_section3`

## Source correspondence

Corresponds to `paper.tex`, Section 3 (`\label{sec3}`,
lines 533–828):
* Preamble (lines 535–544): `exists_nonneg_mulVec_eq_perronRoot_smul`,
  `perronRoot_mem_complex_spectrum_of_nonneg`, `exists_reducible_nonunique_perron_eigenvector`,
  `existsUnique_unit_perronVecs`.
* Section 3.1 (`\label{alg1}`, `\label{matE}`, lines 559–664): unstructured Wilkinson and uniform
  rank-1 results (`l2_opNorm_wilkinsonMatrix` to `perron_sensitivity_uniformRankOneMatrix_le`).
* Section 3.2 (`\label{alg2}`, `\label{matES}`, lines 672–753): `supportSubspace` through
  `perron_sensitivity_supportUniformPerturb_le`.
* Section 3.3 (`\label{alg3}`, `\label{matET}`, lines 755–828): `tridiagToeplitzCone` through
  `tridiagToeplitzWilkinsonPerturb_symm_eq_uniform`.

## Formalization notes

Section 3.1 (`\label{alg1}`, `paper.tex` lines 581–586, `arXiv:2103.00247`) writes
`ρ(A + ε E) = ρ(A) + ε (vᵀ E u) / (vᵀ u) + O(ε²)` for `|ε|` sufficiently small. That two-sided
expansion holds for the simple Perron eigenvalue branch
(`exists_perronBranch_hasDerivAt_wilkinsonMatrix`) and right-sidedly for `Matrix.perronRoot` on
`ε ≥ 0` (`hasDerivWithinAt_perronRoot_wilkinsonMatrix`, matching `ε > 0` on line 600), whereas for
`ε < 0` on bipartite/imprimitive matrices such as `symmTridiagToeplitz 2 1`, the eigenvalue `-1`
keeps `Matrix.perronRoot` constant at `1` on `[-2, 0]`
(`not_hasDerivAt_perronRoot_wilkinsonMatrix_symmTridiag_two`). Sparsity-preserving perturbations in
Sections 3.2 and 3.3 keep `A + ε E` entrywise nonnegative around `0`, giving two-sided
`HasDerivAt`.
-/

@[expose] public section

open Filter Set
open scoped BigOperators InnerProductSpace Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2103_00247

/-! ### 1. Nonnegative Reducible vs. Irreducible Perron Eigenvectors -/

section NonnegativeVsIrreducible

/-- Every entrywise nonnegative real square matrix on a nonempty finite index type admits a nonzero
entrywise nonnegative right eigenvector for `Matrix.perronRoot A`. -/
theorem exists_nonneg_mulVec_eq_perronRoot_smul {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ∃ x : ι → ℝ, (∀ i, 0 ≤ x i) ∧ x ≠ 0 ∧ A *ᵥ x = Matrix.perronRoot A • x := by
  obtain ⟨r, hr, hspec, x, hx_nn, hx_ne, hAx⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA
  have hr_eq : Matrix.perronRoot A = r := by
    rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr]
  exact ⟨x, hx_nn, hx_ne, hr_eq.symm ▸ hAx⟩

/-- For any entrywise nonnegative real square matrix `A` on a nonempty finite index type,
`(Matrix.perronRoot A : ℂ)` belongs to `spectrum ℂ (A.map Complex.ofReal)`. -/
theorem perronRoot_mem_complex_spectrum_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    (Matrix.perronRoot A : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
  obtain ⟨x, _, hx_ne, hAx⟩ := exists_nonneg_mulVec_eq_perronRoot_smul hA
  let z : ι → ℂ := fun i ↦ (x i : ℂ)
  have hz_ne : z ≠ 0 := fun h0 ↦
    hx_ne (funext fun i ↦ Complex.ofReal_eq_zero.mp (congrFun h0 i))
  have hAz : A.map Complex.ofReal *ᵥ z = (Matrix.perronRoot A : ℂ) • z := funext fun i ↦ by
    have hi := congrFun hAx i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, z] at hi ⊢
    exact_mod_cast hi
  exact Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨z, hz_ne, hAz⟩

/-- Without irreducibility, nonnegative eigenvectors for `Matrix.perronRoot` need not be unique up
to scaling: `1 : Matrix (Fin 2) (Fin 2) ℝ` is nonnegative and reducible with `perronRoot 1 = 1` and
linearly independent nonnegative eigenvectors `![1, 0]` and `![0, 1]`. -/
theorem exists_reducible_nonunique_perron_eigenvector :
    (∀ i j : Fin 2, 0 ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) ∧
    ¬ (1 : Matrix (Fin 2) (Fin 2) ℝ).IsIrreducible ∧
    Matrix.perronRoot (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∧
    (∀ i : Fin 2, 0 ≤ (![1, 0] : Fin 2 → ℝ) i) ∧
    (∀ i : Fin 2, 0 ≤ (![0, 1] : Fin 2 → ℝ) i) ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0] =
      Matrix.perronRoot (1 : Matrix (Fin 2) (Fin 2) ℝ) • (![1, 0] : Fin 2 → ℝ) ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![0, 1] =
      Matrix.perronRoot (1 : Matrix (Fin 2) (Fin 2) ℝ) • (![0, 1] : Fin 2 → ℝ) ∧
    LinearIndependent ℝ ![(![1, 0] : Fin 2 → ℝ), (![0, 1] : Fin 2 → ℝ)] := by
  have hnn : ∀ i j : Fin 2, 0 ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp
  have hred : ¬ (1 : Matrix (Fin 2) (Fin 2) ℝ).IsIrreducible := fun hirr ↦ by
    obtain ⟨k, _, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hnn).mp hirr 0 1
    rw [one_pow] at hk; simp at hk
  have htri : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsLowerTriangular := fun i j hij ↦
    Matrix.one_apply_ne (show i < j from hij).ne
  have hroot : Matrix.perronRoot (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [Matrix.perronRoot_of_isLowerTriangular hnn htri]
    refine le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by simp) ?_
    exact (by simp : (1 : ℝ) ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0).trans
      (Finset.le_sup' (fun i : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i i) (Finset.mem_univ 0))
  refine ⟨hnn, hred, hroot, fun i ↦ by fin_cases i <;> norm_num,
    fun i ↦ by fin_cases i <;> norm_num, by rw [hroot, Matrix.one_mulVec, one_smul],
    by rw [hroot, Matrix.one_mulVec, one_smul], Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_⟩
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero,
    add_zero, zero_add] at h0 h1
  fin_cases i
  · exact h0
  · exact h1

/-- For an irreducible real square matrix `A` on a nonempty finite index type, there exist unique
positive L2-unit right and left Perron eigenvectors for `Matrix.perronRoot A`. -/
theorem existsUnique_unit_perronVecs {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    (∃! u : ι → ℝ, (∀ i, 0 < u i) ∧ u ⬝ᵥ u = 1 ∧ A *ᵥ u = Matrix.perronRoot A • u) ∧
    (∃! v : ι → ℝ, (∀ i, 0 < v i) ∧ v ⬝ᵥ v = 1 ∧ v ᵥ* A = Matrix.perronRoot A • v) :=
  ⟨⟨Matrix.perronVec A,
      ⟨Matrix.perronVec_pos hA, Matrix.perronVec_dotProduct_self hA, Matrix.mulVec_perronVec hA⟩,
      fun _ ⟨hu_pos, hu_norm, hu_eig⟩ ↦ (Matrix.existsUnique_unit_right_perronVec hA).unique
        ⟨hu_pos, hu_norm, Matrix.perronRoot A, hu_eig⟩
        ⟨Matrix.perronVec_pos hA, Matrix.perronVec_dotProduct_self hA,
          Matrix.perronRoot A, Matrix.mulVec_perronVec hA⟩⟩,
    ⟨Matrix.perronVec Aᵀ,
      ⟨Matrix.perronVec_pos hA.transpose, Matrix.perronVec_dotProduct_self hA.transpose,
        Matrix.vecMul_perronVec_transpose hA⟩,
      fun _ ⟨hv_pos, hv_norm, hv_eig⟩ ↦ (Matrix.existsUnique_unit_left_perronVec hA).unique
        ⟨hv_pos, hv_norm, Matrix.perronRoot A, hv_eig⟩
        ⟨Matrix.perronVec_pos hA.transpose, Matrix.perronVec_dotProduct_self hA.transpose,
          Matrix.perronRoot A, Matrix.vecMul_perronVec_transpose hA⟩⟩⟩

end NonnegativeVsIrreducible

/-! ### 2. Unstructured Wilkinson Perturbations and Uniform Rank-1 Surrogates -/

section PrivateHelpers
private lemma norm_toLp_eq_sqrt_dotProduct {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ‖WithLp.toLp 2 x‖ = Real.sqrt (x ⬝ᵥ x) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, dotProduct,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i))]
  exact Finset.sum_congr rfl fun i _ ↦ sq (x i)
private lemma norm_toLp_perronVec {ι : Type*} [Fintype ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) : ‖WithLp.toLp 2 (Matrix.perronVec A)‖ = 1 := by
  rw [norm_toLp_eq_sqrt_dotProduct, Matrix.perronVec_dotProduct_self hA, Real.sqrt_one]
private lemma vecMulVec_mulVec {ι : Type*} [Fintype ι] (y x z : ι → ℝ) :
    Matrix.vecMulVec y x *ᵥ z = (x ⬝ᵥ z) • y := funext fun i ↦ by
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma dotProduct_vecMulVec_mulVec {ι : Type*} [Fintype ι] (v y x u : ι → ℝ) :
    v ⬝ᵥ (Matrix.vecMulVec y x *ᵥ u) = (v ⬝ᵥ y) * (x ⬝ᵥ u) := by
  rw [vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, mul_comm]
private lemma isIrreducible_of_pos {ι : Type*} {B : Matrix ι ι ℝ} (hpos : ∀ i j, 0 < B i j) :
    B.IsIrreducible :=
  ⟨fun i j ↦ (hpos i j).le, fun i j ↦
    ⟨@Quiver.Path.cons ι B.toQuiver i i j (@Quiver.Path.nil ι B.toQuiver i) ⟨hpos i j⟩, by simp⟩⟩
private lemma isIrreducible_of_pos_imp_aux {ι : Type*} {A B : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) (hB_nn : ∀ i j, 0 ≤ B i j)
    (hpos : ∀ i j, 0 < A i j → 0 < B i j) : B.IsIrreducible := by
  refine ⟨hB_nn, fun u v ↦ ?_⟩
  obtain ⟨p, hp⟩ := hA.connected u v
  have hmap : ∀ {w : ι} (q : @Quiver.Path ι A.toQuiver u w), ∃ q' : @Quiver.Path ι B.toQuiver u w,
      @Quiver.Path.length ι B.toQuiver u w q' = @Quiver.Path.length ι A.toQuiver u w q := by
    intro w q; induction q with
    | nil => exact ⟨@Quiver.Path.nil ι B.toQuiver u, rfl⟩
    | @cons b c q e ih =>
      obtain ⟨q', hq'⟩ := ih
      exact ⟨@Quiver.Path.cons ι B.toQuiver u b c q' ⟨hpos b c e.down⟩, congrArg Nat.succ hq'⟩
  obtain ⟨p', hp'⟩ := hmap p; exact ⟨p', hp'.symm ▸ hp⟩
private lemma exists_entry_pos_of_isIrreducible {ι : Type*} [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) : ∃ i j : ι, 0 < A i j := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨p, hp⟩ := hA.connected i₀ i₀
  cases p with
  | nil => simp at hp
  | @cons b _ _ e => exact ⟨b, i₀, e.down⟩
private lemma dotProduct_perronVec_mulVec_pos_of_entry_pos {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsIrreducible) (hB_nn : ∀ i j, 0 ≤ B i j) {i₀ j₀ : ι}
    (hij : 0 < B i₀ j₀) : 0 < Matrix.perronVec Aᵀ ⬝ᵥ (B *ᵥ Matrix.perronVec A) := by
  have hrow : 0 < (B *ᵥ Matrix.perronVec A) i₀ :=
    lt_of_lt_of_le (mul_pos hij (Matrix.perronVec_pos hA j₀))
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hB_nn i₀ j) (Matrix.perronVec_nonneg A j))
        (Finset.mem_univ j₀))
  exact lt_of_lt_of_le (mul_pos (Matrix.perronVec_pos hA.transpose i₀) hrow)
    (Finset.single_le_sum (f := fun i : ι ↦ Matrix.perronVec Aᵀ i * (B *ᵥ Matrix.perronVec A) i)
      (fun i _ ↦ mul_nonneg (Matrix.perronVec_nonneg Aᵀ i)
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB_nn i j) (Matrix.perronVec_nonneg A j)))
      (Finset.mem_univ i₀))
end PrivateHelpers

section UniformRankOneDefs

/-- Canonical entrywise positive L2-unit vector `e = (1 / √|ι|) [1, ..., 1]ᵀ` on `ι`. -/
noncomputable def uniformUnitVec (ι : Type*) [Fintype ι] : ι → ℝ :=
  fun _ ↦ (Real.sqrt (Fintype.card ι : ℝ))⁻¹
/-- Definitional expansion of `uniformUnitVec`. -/
theorem uniformUnitVec_def (ι : Type*) [Fintype ι] :
    uniformUnitVec ι = fun _ ↦ (Real.sqrt (Fintype.card ι : ℝ))⁻¹ := rfl
/-- Coordinate evaluation of `uniformUnitVec`. -/
@[simp, grind =]
theorem uniformUnitVec_apply {ι : Type*} [Fintype ι] (i : ι) :
    uniformUnitVec ι i = (Real.sqrt (Fintype.card ι : ℝ))⁻¹ := rfl
/-- Every coordinate of `uniformUnitVec ι` is strictly positive when `ι` is nonempty. -/
theorem uniformUnitVec_pos {ι : Type*} [Fintype ι] [Nonempty ι] (i : ι) :
    0 < uniformUnitVec ι i :=
  inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
/-- Every coordinate of `uniformUnitVec ι` is nonnegative. -/
theorem uniformUnitVec_nonneg {ι : Type*} [Fintype ι] (i : ι) : 0 ≤ uniformUnitVec ι i :=
  inv_nonneg.mpr (Real.sqrt_nonneg _)

/-- On a nonempty finite index type `ι`, `uniformUnitVec ι` has unit Euclidean norm squared. -/
@[simp]
theorem uniformUnitVec_dotProduct_self {ι : Type*} [Fintype ι] [Nonempty ι] :
    uniformUnitVec ι ⬝ᵥ uniformUnitVec ι = 1 := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [dotProduct, uniformUnitVec_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_inv, Real.mul_self_sqrt hcard.le, mul_inv_cancel₀ hcard.ne']

/-- Uniform rank-1 matrix `e eᵀ = (1 / |ι|) J` formed from `uniformUnitVec ι`. -/
noncomputable def uniformRankOneMatrix (ι : Type*) [Fintype ι] : Matrix ι ι ℝ :=
  Matrix.vecMulVec (uniformUnitVec ι) (uniformUnitVec ι)
/-- Definitional expansion of `uniformRankOneMatrix`. -/
theorem uniformRankOneMatrix_def (ι : Type*) [Fintype ι] :
    uniformRankOneMatrix ι = Matrix.vecMulVec (uniformUnitVec ι) (uniformUnitVec ι) := rfl
/-- Entrywise evaluation of `uniformRankOneMatrix ι`: every entry equals `(|ι| : ℝ)⁻¹`. -/
@[simp, grind =]
theorem uniformRankOneMatrix_apply {ι : Type*} [Fintype ι] (i j : ι) :
    uniformRankOneMatrix ι i j = (Fintype.card ι : ℝ)⁻¹ := by
  rw [uniformRankOneMatrix_def, Matrix.vecMulVec_apply, uniformUnitVec_apply, uniformUnitVec_apply,
    ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
/-- Strict entrywise positivity of `uniformRankOneMatrix ι` on a nonempty finite index type. -/
theorem uniformRankOneMatrix_pos {ι : Type*} [Fintype ι] [Nonempty ι] (i j : ι) :
    0 < uniformRankOneMatrix ι i j := by
  rw [uniformRankOneMatrix_apply]; exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
/-- Entrywise nonnegativity of `uniformRankOneMatrix ι`. -/
theorem uniformRankOneMatrix_nonneg {ι : Type*} [Fintype ι] (i j : ι) :
    0 ≤ uniformRankOneMatrix ι i j := by
  rw [uniformRankOneMatrix_apply]; exact inv_nonneg.mpr (Nat.cast_nonneg _)

end UniformRankOneDefs

section UnstructuredFrobenius

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_vecMulVec {ι : Type*} [Fintype ι] (y x : ι → ℝ) :
    ‖Matrix.vecMulVec y x‖ ^ 2 = (y ⬝ᵥ y) * (x ⬝ᵥ x) := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, dotProduct, dotProduct,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [Matrix.vecMulVec_apply]; ring
private lemma frobenius_norm_vecMulVec_of_unit {ι : Type*} [Fintype ι] {y x : ι → ℝ}
    (hy : y ⬝ᵥ y = 1) (hx : x ⬝ᵥ x = 1) : ‖Matrix.vecMulVec y x‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [frobenius_norm_sq_vecMulVec, hy, hx, mul_one, one_pow]
private lemma dotProduct_mulVec_eq_frobenius_inner_vecMulVec {ι : Type*} [Fintype ι]
    (y x : ι → ℝ) (B : Matrix ι ι ℝ) : y ⬝ᵥ (B *ᵥ x) = ⟪Matrix.vecMulVec y x, B⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [Matrix.vecMulVec_apply]; ring
private lemma inner_normalized_self {ι : Type*} [Fintype ι] {X : Matrix ι ι ℝ} (hX : 0 < ‖X‖) :
    ⟪X, ‖X‖⁻¹ • X⟫_ℝ = ‖X‖ := by
  rw [real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
    sq, ← mul_assoc, inv_mul_cancel₀ hX.ne', one_mul]
/-- For an irreducible real square matrix `A` on a nonempty finite index type, the Wilkinson
perturbation `Matrix.wilkinsonMatrix A` has unit Frobenius norm (`Matrix.Norms.Frobenius`). -/
theorem frobenius_norm_wilkinsonMatrix {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) : ‖Matrix.wilkinsonMatrix A‖ = 1 :=
  frobenius_norm_vecMulVec_of_unit (Matrix.perronVec_dotProduct_self hA.transpose)
    (Matrix.perronVec_dotProduct_self hA)
/-- On a nonempty finite index type `ι`, `uniformRankOneMatrix ι` has unit Frobenius norm
(`Matrix.Norms.Frobenius`). -/
theorem frobenius_norm_uniformRankOneMatrix (ι : Type*) [Fintype ι] [Nonempty ι] :
    ‖uniformRankOneMatrix ι‖ = 1 :=
  frobenius_norm_vecMulVec_of_unit uniformUnitVec_dotProduct_self uniformUnitVec_dotProduct_self
end UnstructuredFrobenius

section UnstructuredL2AndPseudospectrum
open scoped Matrix.Norms.L2Operator

private lemma abs_dotProduct_mulVec_le_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y x : ι → ℝ) (E : Matrix ι ι ℝ) :
    |y ⬝ᵥ (E *ᵥ x)| ≤ ‖WithLp.toLp 2 y‖ * ‖E‖ * ‖WithLp.toLp 2 x‖ := by
  let uLp : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  let vLp : EuclideanSpace ℝ ι := WithLp.toLp 2 y
  have hact : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) E uLp = WithLp.toLp 2 (E *ᵥ x) :=
    WithLp.ofLp_injective 2 rfl
  have hinner : ⟪Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) E uLp, vLp⟫_ℝ = y ⬝ᵥ (E *ᵥ x) := by
    rw [hact, EuclideanSpace.inner_eq_star_dotProduct]; rfl
  rw [← hinner]
  calc |⟪Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) E uLp, vLp⟫_ℝ|
      ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) E uLp‖ * ‖vLp‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) E‖ * ‖uLp‖) * ‖vLp‖ :=
        mul_le_mul_of_nonneg_right
          (ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) E) uLp)
          (norm_nonneg vLp)
    _ = ‖vLp‖ * ‖E‖ * ‖uLp‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]; ring
private lemma l2_opNorm_vecMulVec_of_unit {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {y x : ι → ℝ} (hy : y ⬝ᵥ y = 1) (hx : x ⬝ᵥ x = 1) : ‖Matrix.vecMulVec y x‖ = 1 := by
  have hle : ‖Matrix.vecMulVec y x‖ ≤ 1 :=
    (perronRoot_le_l2_opNorm_le_frobenius_norm (Matrix.vecMulVec y x)).2.1.trans_eq
      (frobenius_norm_vecMulVec_of_unit hy hx)
  have hcs := abs_dotProduct_mulVec_le_l2_opNorm y x (Matrix.vecMulVec y x)
  rw [dotProduct_vecMulVec_mulVec, hy, hx, mul_one, abs_one, norm_toLp_eq_sqrt_dotProduct,
    norm_toLp_eq_sqrt_dotProduct, hy, hx, Real.sqrt_one, one_mul, mul_one] at hcs
  exact le_antisymm hle hcs
/-- For an irreducible real square matrix `A` on a nonempty finite index type, the Wilkinson
perturbation `Matrix.wilkinsonMatrix A` has unit Euclidean spectral operator norm
(`Matrix.Norms.L2Operator`). -/
theorem l2_opNorm_wilkinsonMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) : ‖Matrix.wilkinsonMatrix A‖ = 1 :=
  l2_opNorm_vecMulVec_of_unit (Matrix.perronVec_dotProduct_self hA.transpose)
    (Matrix.perronVec_dotProduct_self hA)
/-- On a nonempty finite index type `ι`, `uniformRankOneMatrix ι` has unit Euclidean spectral
operator norm (`Matrix.Norms.L2Operator`). -/
theorem l2_opNorm_uniformRankOneMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ‖uniformRankOneMatrix ι‖ = 1 :=
  l2_opNorm_vecMulVec_of_unit uniformUnitVec_dotProduct_self uniformUnitVec_dotProduct_self

/-- **Worst-case unstructured Perron sensitivity bound**: for an irreducible matrix `A` and any
perturbation `E` with Euclidean operator norm `‖E‖ ≤ 1`, the first-order sensitivity magnitude is at
most `perronCondNumber A`. -/
theorem perron_sensitivity_le_perronCondNumber {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A E : Matrix ι ι ℝ} (hA : A.IsIrreducible) (hE : ‖E‖ ≤ 1) :
    |Matrix.perronVec Aᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec A)| /
      (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A) ≤ perronCondNumber A := by
  rw [perronCondNumber_def]
  refine div_le_div_of_nonneg_right ?_ (Matrix.dotProduct_perronVec_transpose_pos hA).le
  have hcs := abs_dotProduct_mulVec_le_l2_opNorm (Matrix.perronVec Aᵀ) (Matrix.perronVec A) E
  rw [norm_toLp_perronVec hA.transpose, norm_toLp_perronVec hA, one_mul, mul_one] at hcs
  exact hcs.trans hE

/-- For an entrywise nonnegative perturbation `E` with Euclidean operator norm `‖E‖ ≤ 1`, the
first-order Perron sensitivity rate equals its absolute value and is bounded by
`perronCondNumber A`. -/
theorem perron_sensitivity_of_nonneg_le_perronCondNumber {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A E : Matrix ι ι ℝ} (hA : A.IsIrreducible) (hE_nn : ∀ i j, 0 ≤ E i j)
    (hE : ‖E‖ ≤ 1) :
    (Matrix.perronVec Aᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec A)) /
        (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A) =
      |Matrix.perronVec Aᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec A)| /
        (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A) ∧
    (Matrix.perronVec Aᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec A)) /
        (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A) ≤ perronCondNumber A := by
  have hnum_nn : 0 ≤ Matrix.perronVec Aᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec A) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Matrix.perronVec_nonneg Aᵀ i)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hE_nn i j) (Matrix.perronVec_nonneg A j))
  have habs : (Matrix.perronVec Aᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec A)) /
      (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A) =
    |Matrix.perronVec Aᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec A)| /
      (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A) := by rw [abs_of_nonneg hnum_nn]
  exact ⟨habs, habs.trans_le (perron_sensitivity_le_perronCondNumber hA hE)⟩

private lemma perronRoot_add_smul_mem_pseudospectrum_of_l2_opNorm_le_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {A E : Matrix ι ι ℝ}
    (hAE_nn : ∀ ε : ℝ, 0 ≤ ε → ∀ i j, 0 ≤ (A + ε • E) i j) (hE_op : ‖E‖ ≤ 1)
    {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε < δ) :
    (Matrix.perronRoot (A + ε • E) : ℂ) ∈ (A.map Complex.ofReal).pseudospectrum δ := by
  have hspec := perronRoot_mem_complex_spectrum_of_nonneg (hAE_nn ε hε.le)
  have hmap : (A + ε • E).map Complex.ofReal =
      A.map Complex.ofReal + (ε • E).map Complex.ofReal := by ext i j; simp
  rw [hmap] at hspec; rw [Matrix.mem_pseudospectrum_iff_exists_add_spectrum]
  refine ⟨(ε • E).map Complex.ofReal, ?_, hspec⟩
  rw [l2_opNorm_map_ofReal_eq, norm_smul, Real.norm_of_nonneg hε.le]
  exact (mul_le_of_le_one_right hε.le hE_op).trans_lt hεδ
/-- For an irreducible matrix `A` and `0 < ε < δ`, `(Matrix.perronRoot (A + ε • W) : ℂ)` belongs to
the open `δ`-pseudospectrum `(A.map Complex.ofReal).pseudospectrum δ`
(`W = Matrix.wilkinsonMatrix A`). -/
theorem perronRoot_add_smul_wilkinsonMatrix_mem_pseudospectrum {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) {ε δ : ℝ}
    (hε : 0 < ε) (hεδ : ε < δ) :
    (Matrix.perronRoot (A + ε • Matrix.wilkinsonMatrix A) : ℂ) ∈
      (A.map Complex.ofReal).pseudospectrum δ :=
  perronRoot_add_smul_mem_pseudospectrum_of_l2_opNorm_le_one
    (fun _ ht i j ↦
      add_nonneg (hA.nonneg i j) (mul_nonneg ht (Matrix.wilkinsonMatrix_nonneg A i j)))
    (l2_opNorm_wilkinsonMatrix hA).le hε hεδ
end UnstructuredL2AndPseudospectrum

section UnstructuredWilkinsonProperties
/-- **Wilkinson optimality**: `Matrix.wilkinsonMatrix A` attains `perronCondNumber A`. -/
theorem wilkinsonMatrix_attains_perronCondNumber {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    (Matrix.perronVec Aᵀ ⬝ᵥ (Matrix.wilkinsonMatrix A *ᵥ Matrix.perronVec A)) /
      (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A) = perronCondNumber A := by
  rw [Matrix.wilkinsonMatrix_def, dotProduct_vecMulVec_mulVec,
    Matrix.perronVec_dotProduct_self hA.transpose, Matrix.perronVec_dotProduct_self hA, mul_one,
    perronCondNumber_def]
/-- **Differentiable simple Perron eigenvalue branch under Wilkinson perturbation**: local positive
eigenpair branch `(lam, vec)` of `A + ε • Matrix.wilkinsonMatrix A` around `0` with two-sided
derivative `HasDerivAt lam (perronCondNumber A) 0`. -/
theorem exists_perronBranch_hasDerivAt_wilkinsonMatrix {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    ∃ δ > 0, ∃ (lam : ℝ → ℝ) (vec : ℝ → (ι → ℝ)),
      lam 0 = Matrix.perronRoot A ∧ vec 0 = Matrix.perronVec A ∧
      (∀ ε ∈ Ioo (-δ) δ,
        (A + ε • Matrix.wilkinsonMatrix A) *ᵥ vec ε = lam ε • vec ε ∧
        (∀ i, 0 < vec ε i) ∧
        Matrix.perronVec Aᵀ ⬝ᵥ vec ε = Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A) ∧
      HasDerivAt lam (perronCondNumber A) 0 := by
  obtain ⟨δ, hδ, lam, vec, hlam0, hvec0, hbr, hd⟩ :=
    hA.exists_perronBranch_hasDerivAt (Matrix.wilkinsonMatrix A)
  rw [wilkinsonMatrix_attains_perronCondNumber hA] at hd
  exact ⟨δ, hδ, lam, vec, hlam0, hvec0, hbr, hd⟩
/-- **Right derivative of `Matrix.perronRoot` along `Matrix.wilkinsonMatrix A`** on `[0, ∞)`. -/
theorem hasDerivWithinAt_perronRoot_wilkinsonMatrix {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    HasDerivWithinAt (fun ε : ℝ ↦ Matrix.perronRoot (A + ε • Matrix.wilkinsonMatrix A))
      (perronCondNumber A) (Ici 0) 0 := by
  have hnn : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), ∀ i j, 0 ≤ (A + ε • Matrix.wilkinsonMatrix A) i j := by
    filter_upwards [self_mem_nhdsWithin] with ε hε i j
    exact add_nonneg (hA.nonneg i j) (mul_nonneg hε (Matrix.wilkinsonMatrix_nonneg A i j))
  simpa only [wilkinsonMatrix_attains_perronCondNumber hA] using hA.hasDerivWithinAt_perronRoot hnn

/-- **Counterexample to two-sided `HasDerivAt` of `perronRoot` under unstructured Wilkinson
perturbation**: on the bipartite `2 × 2` symmetric irreducible network `symmTridiagToeplitz 2 1`,
`perronCondNumber = 1`, yet `Matrix.perronRoot (A + ε • W) = 1` for all `ε ∈ [-2, 0]`, refuting
two-sided `HasDerivAt` with derivative `perronCondNumber A` at `0`. -/
theorem not_hasDerivAt_perronRoot_wilkinsonMatrix_symmTridiag_two :
    IsNetworkAdjMatrix (symmTridiagToeplitz 2 1) ∧
    (symmTridiagToeplitz 2 1).IsIrreducible ∧
    (symmTridiagToeplitz 2 1).IsSymm ∧
    perronCondNumber (symmTridiagToeplitz 2 1) = 1 ∧
    (∀ ε ∈ Icc (-2 : ℝ) 0,
      Matrix.perronRoot
        (symmTridiagToeplitz 2 1 + ε • Matrix.wilkinsonMatrix (symmTridiagToeplitz 2 1)) = 1) ∧
    ¬ HasDerivAt
        (fun ε : ℝ ↦ Matrix.perronRoot
          (symmTridiagToeplitz 2 1 + ε • Matrix.wilkinsonMatrix (symmTridiagToeplitz 2 1)))
        (perronCondNumber (symmTridiagToeplitz 2 1)) 0 := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := symmTridiagToeplitz 2 1
  have hnet : IsNetworkAdjMatrix A :=
    ⟨symmTridiagToeplitz_nonneg zero_le_one, tridiagToeplitz_diag 2 1 1⟩
  have hirr : A.IsIrreducible := isIrreducible_symmTridiagToeplitz (by decide) zero_lt_one
  have hsymm : A.IsSymm := isSymm_symmTridiagToeplitz 2 1
  have hcond : perronCondNumber A = 1 := perronCondNumber_eq_one_of_isSymm hirr hsymm
  let u : Fin 2 → ℝ := fun _ ↦ (Real.sqrt 2)⁻¹
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hu_nn : 0 ≤ u := fun _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg 2)
  have hu_norm : u ⬝ᵥ u = 1 := by
    simp only [u, dotProduct, Fin.sum_univ_two, ← mul_inv, hs2]; norm_num
  have hAu : A *ᵥ u = (1 : ℝ) • u := by
    ext i; fin_cases i <;>
      simp [A, u, symmTridiagToeplitz_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hpv : Matrix.perronVec A = u :=
    (Matrix.eq_perronVec_of_mulVec_eq_of_nonneg_norm hirr hu_nn hu_norm hAu).symm
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  have hW_eq : Matrix.wilkinsonMatrix A = H := Matrix.ext fun i j ↦ by
    rw [Matrix.wilkinsonMatrix_apply, hsymm.eq, hpv]
    simp only [u, H, Matrix.of_apply, ← mul_inv, hs2, one_div]
  have hconst : ∀ ε ∈ Icc (-2 : ℝ) 0,
      Matrix.perronRoot (A + ε • Matrix.wilkinsonMatrix A) = 1 := by
    intro ε ⟨hε_lo, hε_hi⟩
    rw [hW_eq]
    let M : Matrix (Fin 2) (Fin 2) ℝ := A + ε • H
    have hle : Matrix.perronRoot M ≤ 1 := by
      refine (Matrix.perronRoot_le_linftyOpNorm M).trans ?_
      rw [Matrix.linftyOpNorm_eq_sup'_rowSum]
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have habs1 : |ε * 2⁻¹| = -(ε / 2) := by
        rw [show ε * (2⁻¹ : ℝ) = ε / 2 by ring, abs_of_nonpos (by linarith)]
      have habs2 : |1 + ε * 2⁻¹| = 1 + ε / 2 := by
        rw [show 1 + ε * (2⁻¹ : ℝ) = 1 + ε / 2 by ring, abs_of_nonneg (by linarith)]
      fin_cases i
      · have hr0 : ∑ j : Fin 2, |M 0 j| = |ε * 2⁻¹| + |1 + ε * 2⁻¹| := by
          simp [M, A, H, symmTridiagToeplitz_apply, Fin.sum_univ_two]
        change ∑ j : Fin 2, |M 0 j| ≤ 1; rw [hr0, habs1, habs2]; linarith
      · have hr1 : ∑ j : Fin 2, |M 1 j| = |1 + ε * 2⁻¹| + |ε * 2⁻¹| := by
          simp [M, A, H, symmTridiagToeplitz_apply, Fin.sum_univ_two]
        change ∑ j : Fin 2, |M 1 j| ≤ 1; rw [hr1, habs1, habs2]; linarith
    have hge : 1 ≤ Matrix.perronRoot M := by
      let w : Fin 2 → ℂ := ![1, -1]
      have hw_ne : w ≠ 0 := fun h0 ↦ by simpa [w] using congrFun h0 0
      have hMw : M.map Complex.ofReal *ᵥ w = (-1 : ℂ) • w := by
        ext i; fin_cases i <;>
          simp [M, A, H, w, symmTridiagToeplitz_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hmem : (-1 : ℂ) ∈ spectrum ℂ (M.map Complex.ofReal) :=
        Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨w, hw_ne, hMw⟩
      have hrad : (‖(-1 : ℂ)‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (M.map Complex.ofReal) := by
        rw [spectralRadius_eq_of_unital]
        exact le_iSup₂ (f := fun (z : ℂ) (_ : z ∈ spectrum ℂ _) ↦ (‖z‖₊ : ℝ≥0∞)) (-1 : ℂ) hmem
      rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot M, nnNorm_neg, nnNorm_one,
        ENNReal.coe_one] at hrad
      exact (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg M)).mp (by simpa using hrad)
    exact le_antisymm hle hge
  refine ⟨hnet, hirr, hsymm, hcond, hconst, fun hd ↦ ?_⟩
  let f : ℝ → ℝ := fun ε ↦ Matrix.perronRoot (A + ε • Matrix.wilkinsonMatrix A)
  have hev : f =ᶠ[𝓝[≤] (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
    filter_upwards [inter_mem_nhdsWithin (Iic 0) (Ioi_mem_nhds (by norm_num : (-2 : ℝ) < 0))]
      with ε hε
    exact hconst ε ⟨hε.2.le, hε.1⟩
  have hd0 : HasDerivWithinAt f 0 (Iic 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (1 : ℝ)).congr_of_eventuallyEq hev
      (hconst 0 ⟨by norm_num, le_rfl⟩)
  have h10 : perronCondNumber A = 0 :=
    (uniqueDiffOn_Iic (0 : ℝ) 0 (le_rfl : (0 : ℝ) ∈ Iic 0)).eq_deriv _ hd.hasDerivWithinAt hd0
  linarith [hcond, h10]

/-- For an irreducible matrix `A` and any `ε > 0`, `A + ε • Matrix.wilkinsonMatrix A` has strictly
positive entries everywhere and is irreducible. -/
theorem isPos_add_smul_wilkinsonMatrix {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) {ε : ℝ} (hε : 0 < ε) :
    (∀ i j, 0 < (A + ε • Matrix.wilkinsonMatrix A) i j) ∧
      (A + ε • Matrix.wilkinsonMatrix A).IsIrreducible := by
  have hpos : ∀ i j, 0 < (A + ε • Matrix.wilkinsonMatrix A) i j := fun i j ↦
    add_pos_of_nonneg_of_pos (hA.nonneg i j) (mul_pos hε (Matrix.wilkinsonMatrix_pos hA i j))
  exact ⟨hpos, isIrreducible_of_pos hpos⟩

/-- **Arbitrarily ill-conditioned Perron roots on `2 × 2` networks**: for every `C : ℝ`, there
exists an irreducible loop-free network `A` on `Fin 2` with `C < perronCondNumber A`. -/
theorem exists_perronCondNumber_gt (C : ℝ) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      IsNetworkAdjMatrix A ∧ A.IsIrreducible ∧ C < perronCondNumber A := by
  let s : ℝ := 2 * max C 1 + 1
  have hs : 0 < s := by positivity
  let A : Matrix (Fin 2) (Fin 2) ℝ := tridiagToeplitz 2 1 (s ^ 2)
  have hnet : IsNetworkAdjMatrix A :=
    ⟨tridiagToeplitz_nonneg zero_le_one (sq_nonneg s), tridiagToeplitz_diag 2 1 (s ^ 2)⟩
  have hirr : A.IsIrreducible :=
    isIrreducible_tridiagToeplitz (by decide) zero_lt_one (sq_pos_of_pos hs)
  let c : ℝ := (Real.sqrt (s ^ 2 + 1))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hc_sq : c * c * (s ^ 2 + 1) = 1 := by
    dsimp [c]; rw [← mul_inv, Real.mul_self_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  let u : Fin 2 → ℝ := ![c * s, c]
  let v : Fin 2 → ℝ := ![c, c * s]
  have hu_nn : 0 ≤ u := fun i ↦ by fin_cases i <;> dsimp [u] <;> positivity
  have hv_nn : 0 ≤ v := fun i ↦ by fin_cases i <;> dsimp [v] <;> positivity
  have hu_norm : u ⬝ᵥ u = 1 := by
    simp only [u, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination hc_sq
  have hv_norm : v ⬝ᵥ v = 1 := by
    simp only [v, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination hc_sq
  have hAu : A *ᵥ u = s • u := by
    ext i; fin_cases i <;>
      simp [A, u, tridiagToeplitz_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hvA : Aᵀ *ᵥ v = s • v := by
    ext i; fin_cases i <;>
      simp [A, v, tridiagToeplitz_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hpv_u : Matrix.perronVec A = u :=
    (Matrix.eq_perronVec_of_mulVec_eq_of_nonneg_norm hirr hu_nn hu_norm hAu).symm
  have hpv_v : Matrix.perronVec Aᵀ = v :=
    (Matrix.eq_perronVec_of_mulVec_eq_of_nonneg_norm hirr.transpose hv_nn hv_norm hvA).symm
  have hdot : v ⬝ᵥ u = 2 * s / (s ^ 2 + 1) := by
    simp only [u, v, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [eq_div_iff (by positivity : s ^ 2 + 1 ≠ 0)]; linear_combination (2 * s) * hc_sq
  refine ⟨A, hnet, hirr, ?_⟩
  rw [perronCondNumber_def, hpv_v, hpv_u, hdot, one_div_div, lt_div_iff₀ (by positivity)]
  dsimp [s] at *; nlinarith [le_max_left C 1, le_max_right C 1]

/-- `uniformRankOneMatrix ι` yields a strictly positive first-order Perron sensitivity rate bounded
above by `perronCondNumber A`, coinciding with the right derivative at `0`. -/
theorem perron_sensitivity_uniformRankOneMatrix_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    0 < (Matrix.perronVec Aᵀ ⬝ᵥ (uniformRankOneMatrix ι *ᵥ Matrix.perronVec A)) /
        (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A) ∧
    (Matrix.perronVec Aᵀ ⬝ᵥ (uniformRankOneMatrix ι *ᵥ Matrix.perronVec A)) /
        (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A) ≤ perronCondNumber A ∧
    HasDerivWithinAt (fun ε : ℝ ↦ Matrix.perronRoot (A + ε • uniformRankOneMatrix ι))
      ((Matrix.perronVec Aᵀ ⬝ᵥ (uniformRankOneMatrix ι *ᵥ Matrix.perronVec A)) /
        (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A)) (Ici 0) 0 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hnum_pos := dotProduct_perronVec_mulVec_pos_of_entry_pos hA uniformRankOneMatrix_nonneg
    (uniformRankOneMatrix_pos i₀ i₀)
  have hnn : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), ∀ i j, 0 ≤ (A + ε • uniformRankOneMatrix ι) i j := by
    filter_upwards [self_mem_nhdsWithin] with ε hε i j
    exact add_nonneg (hA.nonneg i j) (mul_nonneg hε (uniformRankOneMatrix_nonneg i j))
  exact ⟨div_pos hnum_pos (Matrix.dotProduct_perronVec_transpose_pos hA),
    (perron_sensitivity_of_nonneg_le_perronCondNumber hA uniformRankOneMatrix_nonneg
      (l2_opNorm_uniformRankOneMatrix ι).le).2,
    hA.hasDerivWithinAt_perronRoot hnn⟩

end UnstructuredWilkinsonProperties

/-! ### 3. Sparsity-Structured (`S`-Structured) Wilkinson Perturbations -/

section SparsityStructured

open scoped Matrix.Norms.Frobenius

/-- Linear subspace of matrices supported inside `A` (`{M | ∀ i j, A i j = 0 → M i j = 0}`). -/
def supportSubspace {ι : Type*} (A : Matrix ι ι ℝ) : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {M | ∀ i j, A i j = 0 → M i j = 0}
  add_mem' h₁ h₂ i j hij := by simp [h₁ i j hij, h₂ i j hij]
  zero_mem' _ _ _ := rfl
  smul_mem' _ _ h i j hij := by simp [h i j hij]
/-- Definitional expansion of `supportSubspace A`. -/
theorem supportSubspace_def {ι : Type*} (A : Matrix ι ι ℝ) :
    (supportSubspace A : Set (Matrix ι ι ℝ)) = {M | ∀ i j, A i j = 0 → M i j = 0} := rfl
/-- Membership characterization for `supportSubspace A`. -/
@[simp, grind =]
theorem mem_supportSubspace_iff {ι : Type*} {A M : Matrix ι ι ℝ} :
    M ∈ supportSubspace A ↔ ∀ i j, A i j = 0 → M i j = 0 := Iff.rfl
/-- Every matrix belongs to its own `supportSubspace`. -/
theorem self_mem_supportSubspace {ι : Type*} (A : Matrix ι ι ℝ) : A ∈ supportSubspace A :=
  fun _ _ h ↦ h

/-- Nonnegative sparsity cone `S = {M | (∀ i j, 0 ≤ M i j) ∧ M ∈ supportSubspace A}`. -/
def supportCone {ι : Type*} (A : Matrix ι ι ℝ) : Set (Matrix ι ι ℝ) :=
  {M | (∀ i j, 0 ≤ M i j) ∧ M ∈ supportSubspace A}
/-- Definitional expansion of `supportCone A`. -/
theorem supportCone_def {ι : Type*} (A : Matrix ι ι ℝ) :
    supportCone A = {M | (∀ i j, 0 ≤ M i j) ∧ M ∈ supportSubspace A} := rfl
/-- Membership characterization for `supportCone A`. -/
@[simp, grind =]
theorem mem_supportCone_iff {ι : Type*} {A M : Matrix ι ι ℝ} :
    M ∈ supportCone A ↔ (∀ i j, 0 ≤ M i j) ∧ M ∈ supportSubspace A := Iff.rfl

/-- Entrywise orthogonal Frobenius projection `M|_S` onto `supportSubspace A`. -/
noncomputable def supportProj {ι : Type*} (A M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if A i j = 0 then 0 else M i j
/-- Definitional expansion of `supportProj A M`. -/
theorem supportProj_def {ι : Type*} (A M : Matrix ι ι ℝ) :
    supportProj A M = Matrix.of fun i j ↦ if A i j = 0 then 0 else M i j := rfl
/-- Entrywise formula for `supportProj A M`. -/
@[simp, grind =]
theorem supportProj_apply {ι : Type*} (A M : Matrix ι ι ℝ) (i j : ι) :
    supportProj A M i j = if A i j = 0 then 0 else M i j := rfl
/-- `supportProj A M` lies in `supportSubspace A`. -/
theorem supportProj_mem_supportSubspace {ι : Type*} (A M : Matrix ι ι ℝ) :
    supportProj A M ∈ supportSubspace A := fun _ _ hij ↦ by simp [hij]
/-- Entrywise nonnegativity of `supportProj A M` when `M` is entrywise nonnegative. -/
theorem supportProj_nonneg {ι : Type*} (A : Matrix ι ι ℝ) {M : Matrix ι ι ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (i j : ι) : 0 ≤ supportProj A M i j := by
  rw [supportProj_apply]; split_ifs; exacts [le_rfl, hM i j]
/-- When `M` is entrywise nonnegative, `supportProj A M` lies in `supportCone A`. -/
theorem supportProj_mem_supportCone {ι : Type*} (A : Matrix ι ι ℝ) {M : Matrix ι ι ℝ}
    (hM : ∀ i j, 0 ≤ M i j) : supportProj A M ∈ supportCone A :=
  ⟨supportProj_nonneg A hM, supportProj_mem_supportSubspace A M⟩
/-- `supportProj A` fixes every matrix in `supportSubspace A`. -/
theorem supportProj_eq_self_of_mem {ι : Type*} {A M : Matrix ι ι ℝ}
    (hM : M ∈ supportSubspace A) : supportProj A M = M := by
  ext i j; rw [supportProj_apply]; split_ifs with h0; exacts [(hM i j h0).symm, rfl]

/-- Frobenius orthogonality of the residual `M - supportProj A M` against `supportSubspace A`. -/
theorem frobenius_inner_sub_supportProj_eq_zero {ι : Type*} [Fintype ι]
    (A M : Matrix ι ι ℝ) {B : Matrix ι ι ℝ} (hB : B ∈ supportSubspace A) :
    ⟪M - supportProj A M, B⟫_ℝ = 0 := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Matrix.sub_apply, supportProj_apply]; by_cases h0 : A i j = 0 <;> simp [h0, hB i j]

/-- Pythagorean Frobenius norm identity for `supportProj A M` and any `B ∈ supportSubspace A`. -/
theorem frobenius_norm_sq_sub_supportProj_eq {ι : Type*} [Fintype ι]
    (A M : Matrix ι ι ℝ) {B : Matrix ι ι ℝ} (hB : B ∈ supportSubspace A) :
    ‖M - B‖ ^ 2 = ‖M - supportProj A M‖ ^ 2 + ‖supportProj A M - B‖ ^ 2 := by
  have horth := frobenius_inner_sub_supportProj_eq_zero A M
    ((supportSubspace A).sub_mem (supportProj_mem_supportSubspace A M) hB)
  rw [show M - B = (M - supportProj A M) + (supportProj A M - B) by abel, norm_add_sq_real, horth]
  ring

/-- `supportProj A M` does not increase the Frobenius norm: `‖supportProj A M‖ ≤ ‖M‖`. -/
theorem frobenius_norm_supportProj_le {ι : Type*} [Fintype ι] (A M : Matrix ι ι ℝ) :
    ‖supportProj A M‖ ≤ ‖M‖ := by
  have hpyth := frobenius_norm_sq_sub_supportProj_eq A M (supportSubspace A).zero_mem
  simp only [sub_zero] at hpyth
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  nlinarith [sq_nonneg ‖M - supportProj A M‖]

/-- `supportProj A M` is the unique closest matrix to `M` in `supportSubspace A`. -/
theorem frobenius_norm_sub_supportProj_le_and_eq_iff {ι : Type*} [Fintype ι]
    (A M : Matrix ι ι ℝ) {B : Matrix ι ι ℝ} (hB : B ∈ supportSubspace A) :
    ‖M - supportProj A M‖ ≤ ‖M - B‖ ∧
      (‖M - B‖ = ‖M - supportProj A M‖ ↔ B = supportProj A M) := by
  have hpyth := frobenius_norm_sq_sub_supportProj_eq A M hB
  refine ⟨by nlinarith [norm_nonneg (M - supportProj A M), norm_nonneg (M - B),
      sq_nonneg ‖supportProj A M - B‖], ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩⟩
  have h0_sq : ‖supportProj A M - B‖ ^ 2 = 0 := by rw [heq] at hpyth; linarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0_sq))).symm
/-- For entrywise nonnegative `M`, `supportProj A M` is the unique closest matrix to `M` in
`supportCone A` in Frobenius norm. -/
theorem frobenius_norm_sub_supportProj_cone_le_and_eq_iff {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {B : Matrix ι ι ℝ} (hB : B ∈ supportCone A) :
    supportProj A M ∈ supportCone A ∧ ‖M - supportProj A M‖ ≤ ‖M - B‖ ∧
      (‖M - B‖ = ‖M - supportProj A M‖ ↔ B = supportProj A M) :=
  ⟨supportProj_mem_supportCone A hM, frobenius_norm_sub_supportProj_le_and_eq_iff A M hB.2⟩
/-- Strict positivity of `‖supportProj A (Matrix.wilkinsonMatrix A)‖` for irreducible `A`. -/
theorem frobenius_norm_supportProj_wilkinsonMatrix_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    0 < ‖supportProj A (Matrix.wilkinsonMatrix A)‖ := by
  obtain ⟨i₀, j₀, hij⟩ := exists_entry_pos_of_isIrreducible hA
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  have hentry : supportProj A (Matrix.wilkinsonMatrix A) i₀ j₀ = 0 := by rw [h0]; rfl
  rw [supportProj_apply, ite_eq_right_iff.mpr fun hz ↦ absurd hz hij.ne'] at hentry
  exact (Matrix.wilkinsonMatrix_pos hA i₀ j₀).ne' hentry

/-- Normalized `S`-structured Wilkinson perturbation `E_S = ‖(v uᵀ)|_S‖_F⁻¹ • (v uᵀ)|_S`. -/
noncomputable def supportWilkinsonPerturb {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  (‖supportProj A (Matrix.wilkinsonMatrix A)‖)⁻¹ • supportProj A (Matrix.wilkinsonMatrix A)
/-- Definitional expansion of `supportWilkinsonPerturb`. -/
theorem supportWilkinsonPerturb_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    supportWilkinsonPerturb A =
      (‖supportProj A (Matrix.wilkinsonMatrix A)‖)⁻¹ • supportProj A (Matrix.wilkinsonMatrix A) :=
  rfl
/-- Entrywise evaluation of `supportWilkinsonPerturb A`. -/
@[simp, grind =]
theorem supportWilkinsonPerturb_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (i j : ι) :
    supportWilkinsonPerturb A i j = (‖supportProj A (Matrix.wilkinsonMatrix A)‖)⁻¹ *
      (if A i j = 0 then 0 else Matrix.wilkinsonMatrix A i j) := by
  rw [supportWilkinsonPerturb_def, Matrix.smul_apply, smul_eq_mul, supportProj_apply]
/-- `S`-structured Perron condition number `κ_S(ρ(A)) = ‖(v uᵀ)|_S‖_F / (vᵀ u)`. -/
noncomputable def supportPerronCondNumber {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : ℝ :=
  ‖supportProj A (Matrix.wilkinsonMatrix A)‖ / (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A)
/-- Definitional expansion of `supportPerronCondNumber`. -/
theorem supportPerronCondNumber_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    supportPerronCondNumber A =
      ‖supportProj A (Matrix.wilkinsonMatrix A)‖ / (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A) :=
  rfl
/-- Strict positivity of `supportPerronCondNumber A` for irreducible `A` on nonempty `ι`. -/
theorem supportPerronCondNumber_pos {ι : Type*} [Fintype ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) : 0 < supportPerronCondNumber A :=
  div_pos (frobenius_norm_supportProj_wilkinsonMatrix_pos hA)
    (Matrix.dotProduct_perronVec_transpose_pos hA)
/-- `supportWilkinsonPerturb A` has unit Frobenius norm for irreducible `A` on nonempty `ι`. -/
theorem frobenius_norm_supportWilkinsonPerturb {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) : ‖supportWilkinsonPerturb A‖ = 1 := by
  have hpos := frobenius_norm_supportProj_wilkinsonMatrix_pos hA
  rw [supportWilkinsonPerturb_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']
/-- `supportWilkinsonPerturb A` belongs to `supportCone A` for every matrix `A`. -/
theorem supportWilkinsonPerturb_mem_supportCone {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    supportWilkinsonPerturb A ∈ supportCone A :=
  ⟨fun i j ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (supportProj_nonneg A (Matrix.wilkinsonMatrix_nonneg A) i j),
    (supportSubspace A).smul_mem _ (supportProj_mem_supportSubspace A _)⟩
private lemma dotProduct_mulVec_eq_inner_supportProj_wilkinsonMatrix {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) {B : Matrix ι ι ℝ} (hB : B ∈ supportSubspace A) :
    Matrix.perronVec Aᵀ ⬝ᵥ (B *ᵥ Matrix.perronVec A) =
      ⟪supportProj A (Matrix.wilkinsonMatrix A), B⟫_ℝ := by
  rw [dotProduct_mulVec_eq_frobenius_inner_vecMulVec, ← Matrix.wilkinsonMatrix_def]
  have horth := frobenius_inner_sub_supportProj_eq_zero A (Matrix.wilkinsonMatrix A) hB
  rwa [inner_sub_left, sub_eq_zero] at horth
/-- `supportWilkinsonPerturb A` attains `supportPerronCondNumber A`. -/
theorem supportWilkinsonPerturb_attains_supportPerronCondNumber {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    (Matrix.perronVec Aᵀ ⬝ᵥ (supportWilkinsonPerturb A *ᵥ Matrix.perronVec A)) /
      (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A) = supportPerronCondNumber A := by
  have hpos := frobenius_norm_supportProj_wilkinsonMatrix_pos hA
  rw [dotProduct_mulVec_eq_inner_supportProj_wilkinsonMatrix A
      (supportWilkinsonPerturb_mem_supportCone A).2,
    supportWilkinsonPerturb_def, inner_normalized_self hpos, supportPerronCondNumber_def]

/-- Chain of `S`-structured sensitivity identities for `supportWilkinsonPerturb A`. -/
theorem supportWilkinsonPerturb_sensitivity_eq_chain {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    let E := supportWilkinsonPerturb A
    (Matrix.perronVec Aᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec A)) /
        (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A) =
      |Matrix.perronVec Aᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec A)| /
        (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A) ∧
    |Matrix.perronVec Aᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec A)| /
        (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A) =
      (‖WithLp.toLp 2 (Matrix.perronVec Aᵀ)‖ * ‖supportProj A (Matrix.wilkinsonMatrix A)‖ *
          ‖WithLp.toLp 2 (Matrix.perronVec A)‖) / (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A) ∧
    (‖WithLp.toLp 2 (Matrix.perronVec Aᵀ)‖ * ‖supportProj A (Matrix.wilkinsonMatrix A)‖ *
        ‖WithLp.toLp 2 (Matrix.perronVec A)‖) / (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A) =
      supportPerronCondNumber A := by
  have hpos := frobenius_norm_supportProj_wilkinsonMatrix_pos hA
  have hnum : Matrix.perronVec Aᵀ ⬝ᵥ (supportWilkinsonPerturb A *ᵥ Matrix.perronVec A) =
      ‖supportProj A (Matrix.wilkinsonMatrix A)‖ := by
    rw [dotProduct_mulVec_eq_inner_supportProj_wilkinsonMatrix A
        (supportWilkinsonPerturb_mem_supportCone A).2,
      supportWilkinsonPerturb_def, inner_normalized_self hpos]
  dsimp only
  rw [hnum, abs_of_pos hpos, norm_toLp_perronVec hA.transpose, norm_toLp_perronVec hA, one_mul,
    mul_one, supportPerronCondNumber_def]
  exact ⟨rfl, rfl, rfl⟩
/-- **Worst-case `S`-structured optimality**: for every `B ∈ supportSubspace A` with `‖B‖ ≤ 1`,
its first-order Perron sensitivity magnitude is at most `supportPerronCondNumber A`. -/
theorem support_perron_sensitivity_le_supportPerronCondNumber {ι : Type*} [Fintype ι] [Nonempty ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsIrreducible) (hB : B ∈ supportSubspace A) (hB_norm : ‖B‖ ≤ 1) :
    |Matrix.perronVec Aᵀ ⬝ᵥ (B *ᵥ Matrix.perronVec A)| /
      (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A) ≤ supportPerronCondNumber A := by
  rw [dotProduct_mulVec_eq_inner_supportProj_wilkinsonMatrix A hB, supportPerronCondNumber_def]
  refine div_le_div_of_nonneg_right ?_ (Matrix.dotProduct_perronVec_transpose_pos hA).le
  exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hB_norm)
/-- Comparison `supportPerronCondNumber A ≤ perronCondNumber A`. -/
theorem supportPerronCondNumber_le_perronCondNumber {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    supportPerronCondNumber A ≤ perronCondNumber A := by
  rw [supportPerronCondNumber_def, perronCondNumber_def]
  refine div_le_div_of_nonneg_right ?_ (Matrix.dotProduct_perronVec_transpose_pos hA).le
  exact (frobenius_norm_supportProj_le A (Matrix.wilkinsonMatrix A)).trans_eq
    (frobenius_norm_wilkinsonMatrix hA)
/-- **Two-sided derivative of `Matrix.perronRoot` along `supportWilkinsonPerturb A`** at `0`. -/
theorem hasDerivAt_perronRoot_supportWilkinsonPerturb {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    HasDerivAt (fun ε : ℝ ↦ Matrix.perronRoot (A + ε • supportWilkinsonPerturb A))
      (supportPerronCondNumber A) 0 := by
  have hd := hA.hasDerivAt_perronRoot_of_support (supportWilkinsonPerturb_mem_supportCone A).2
  rwa [supportWilkinsonPerturb_attains_supportPerronCondNumber hA] at hd
/-- For irreducible `A` and `0 ≤ ε`, `A + ε • supportWilkinsonPerturb A` remains irreducible. -/
theorem isIrreducible_add_smul_supportWilkinsonPerturb {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) {ε : ℝ} (hε : 0 ≤ ε) :
    (A + ε • supportWilkinsonPerturb A).IsIrreducible := by
  have hE_nn := (supportWilkinsonPerturb_mem_supportCone A).1
  exact isIrreducible_of_pos_imp_aux hA
    (fun i j ↦ add_nonneg (hA.nonneg i j) (mul_nonneg hε (hE_nn i j)))
    fun i j hij ↦ add_pos_of_pos_of_nonneg hij (mul_nonneg hε (hE_nn i j))
/-- For entrywise nonnegative `A` and `0 ≤ ε`, `A + ε • supportWilkinsonPerturb A` preserves the
exact zero-entry pattern and `supportSubspace` of `A`. -/
theorem supportSubspace_add_smul_supportWilkinsonPerturb {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ i j, (A + ε • supportWilkinsonPerturb A) i j = 0 ↔ A i j = 0) ∧
      supportSubspace (A + ε • supportWilkinsonPerturb A) = supportSubspace A := by
  have hE := supportWilkinsonPerturb_mem_supportCone A
  have hiff : ∀ i j, (A + ε • supportWilkinsonPerturb A) i j = 0 ↔ A i j = 0 := fun i j ↦ by
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, hE.2 i j h0, mul_zero, add_zero]⟩
    linarith [hA i j, mul_nonneg hε (hE.1 i j)]
  exact ⟨hiff, Submodule.ext fun M ↦ by simp only [mem_supportSubspace_iff, hiff]⟩
/-- For irreducible `A` and `0 < ε < δ`, `(Matrix.perronRoot (A + ε • E_S) : ℂ)` belongs to
`(A.map Complex.ofReal).pseudospectrum δ`. -/
theorem perronRoot_add_smul_supportWilkinsonPerturb_mem_pseudospectrum {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) {ε δ : ℝ}
    (hε : 0 < ε) (hεδ : ε < δ) :
    (Matrix.perronRoot (A + ε • supportWilkinsonPerturb A) : ℂ) ∈
      (A.map Complex.ofReal).pseudospectrum δ := by
  have hop : @Norm.norm (Matrix ι ι ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm
      (supportWilkinsonPerturb A) ≤ 1 :=
    (perronRoot_le_l2_opNorm_le_frobenius_norm (supportWilkinsonPerturb A)).2.1.trans_eq
      (frobenius_norm_supportWilkinsonPerturb hA)
  exact perronRoot_add_smul_mem_pseudospectrum_of_l2_opNorm_le_one
    (fun _ ht i j ↦ add_nonneg (hA.nonneg i j)
      (mul_nonneg ht ((supportWilkinsonPerturb_mem_supportCone A).1 i j))) hop hε hεδ

/-- Uniform `S`-structured perturbation `‖(e eᵀ)|_S‖_F⁻¹ • (e eᵀ)|_S`. -/
noncomputable def supportUniformPerturb {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  (‖supportProj A (uniformRankOneMatrix ι)‖)⁻¹ • supportProj A (uniformRankOneMatrix ι)
/-- Definitional expansion of `supportUniformPerturb`. -/
theorem supportUniformPerturb_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    supportUniformPerturb A =
      (‖supportProj A (uniformRankOneMatrix ι)‖)⁻¹ • supportProj A (uniformRankOneMatrix ι) := rfl
/-- Entrywise evaluation of `supportUniformPerturb A`. -/
@[simp, grind =]
theorem supportUniformPerturb_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (i j : ι) :
    supportUniformPerturb A i j = (‖supportProj A (uniformRankOneMatrix ι)‖)⁻¹ *
      (if A i j = 0 then 0 else (Fintype.card ι : ℝ)⁻¹) := by
  rw [supportUniformPerturb_def, Matrix.smul_apply, smul_eq_mul, supportProj_apply,
    uniformRankOneMatrix_apply]
/-- Strict positivity of `‖supportProj A (uniformRankOneMatrix ι)‖` for irreducible `A`. -/
theorem frobenius_norm_supportProj_uniformRankOneMatrix_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    0 < ‖supportProj A (uniformRankOneMatrix ι)‖ := by
  obtain ⟨i₀, j₀, hij⟩ := exists_entry_pos_of_isIrreducible hA
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  have hentry : supportProj A (uniformRankOneMatrix ι) i₀ j₀ = 0 := by rw [h0]; rfl
  rw [supportProj_apply, ite_eq_right_iff.mpr fun hz ↦ absurd hz hij.ne'] at hentry
  exact (uniformRankOneMatrix_pos i₀ j₀).ne' hentry
/-- Unit Frobenius norm, cone membership, two-sided derivative, and sensitivity bound
`≤ supportPerronCondNumber A` for `supportUniformPerturb A`. -/
theorem perron_sensitivity_supportUniformPerturb_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    let E := supportUniformPerturb A
    E ∈ supportCone A ∧ ‖E‖ = 1 ∧
    0 < (Matrix.perronVec Aᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec A)) /
        (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A) ∧
    (Matrix.perronVec Aᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec A)) /
        (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A) ≤ supportPerronCondNumber A ∧
    HasDerivAt (fun ε : ℝ ↦ Matrix.perronRoot (A + ε • E))
      ((Matrix.perronVec Aᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec A)) /
        (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A)) 0 := by
  have hpos_norm := frobenius_norm_supportProj_uniformRankOneMatrix_pos hA
  have hcone : supportUniformPerturb A ∈ supportCone A :=
    ⟨fun i j ↦ mul_nonneg (inv_nonneg.mpr hpos_norm.le)
        (supportProj_nonneg A uniformRankOneMatrix_nonneg i j),
      (supportSubspace A).smul_mem _ (supportProj_mem_supportSubspace A _)⟩
  have hnorm1 : ‖supportUniformPerturb A‖ = 1 := by
    rw [supportUniformPerturb_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos_norm.le),
      inv_mul_cancel₀ hpos_norm.ne']
  obtain ⟨i₀, j₀, hij⟩ := exists_entry_pos_of_isIrreducible hA
  have hE_ij_pos : 0 < supportUniformPerturb A i₀ j₀ := by
    rw [supportUniformPerturb_apply, ite_eq_right_iff.mpr fun hz ↦ absurd hz hij.ne']
    exact mul_pos (inv_pos.mpr hpos_norm) (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
  have hnum_pos := dotProduct_perronVec_mulVec_pos_of_entry_pos hA hcone.1 hE_ij_pos
  have hle := support_perron_sensitivity_le_supportPerronCondNumber hA hcone.2 hnorm1.le
  rw [abs_of_pos hnum_pos] at hle
  exact ⟨hcone, hnorm1, div_pos hnum_pos (Matrix.dotProduct_perronVec_transpose_pos hA),
    hle, hA.hasDerivAt_perronRoot_of_support hcone.2⟩
end SparsityStructured

/-! ### 4. Tridiagonal Toeplitz (`T`-Structured) Wilkinson Perturbations -/

section TridiagToeplitzStructured
open scoped Matrix.Norms.Frobenius

/-- Convex cone `T` of entrywise nonnegative `n × n` zero-diagonal tridiagonal Toeplitz matrices. -/
def tridiagToeplitzCone (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {T | T ∈ zeroDiagTridiagToeplitzSubspace n ∧ ∀ i j, 0 ≤ T i j}
/-- Definitional expansion of `tridiagToeplitzCone n`. -/
theorem tridiagToeplitzCone_def (n : ℕ) :
    tridiagToeplitzCone n = {T | T ∈ zeroDiagTridiagToeplitzSubspace n ∧ ∀ i j, 0 ≤ T i j} := rfl
/-- Membership characterization for `tridiagToeplitzCone n`. -/
@[simp, grind =]
theorem mem_tridiagToeplitzCone_iff {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} :
    T ∈ tridiagToeplitzCone n ↔ T ∈ zeroDiagTridiagToeplitzSubspace n ∧ ∀ i j, 0 ≤ T i j :=
  Iff.rfl
/-- `tridiagToeplitz n tSub tSup` belongs to `tridiagToeplitzCone n` for `0 ≤ tSub`, `0 ≤ tSup`. -/
theorem tridiagToeplitz_mem_tridiagToeplitzCone (n : ℕ) {tSub tSup : ℝ}
    (hSub : 0 ≤ tSub) (hSup : 0 ≤ tSup) :
    tridiagToeplitz n tSub tSup ∈ tridiagToeplitzCone n :=
  ⟨⟨tSub, tSup, rfl⟩, tridiagToeplitz_nonneg hSub hSup⟩
/-- For any entrywise nonnegative matrix `M`, `tridiagToeplitzProj M ∈ tridiagToeplitzCone n`. -/
theorem tridiagToeplitzProj_mem_tridiagToeplitzCone {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) : tridiagToeplitzProj M ∈ tridiagToeplitzCone n :=
  tridiagToeplitz_mem_tridiagToeplitzCone n
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ hM _ _) (Nat.cast_nonneg _))
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ hM _ _) (Nat.cast_nonneg _))
/-- For `2 ≤ n` and entrywise nonnegative `M`, `tridiagToeplitzProj M` is the unique closest matrix
to `M` in `tridiagToeplitzCone n` in Frobenius norm. -/
theorem frobenius_norm_sub_tridiagToeplitzProj_cone_le_and_eq_iff {n : ℕ} (hn : 2 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T ∈ tridiagToeplitzCone n) :
    tridiagToeplitzProj M ∈ tridiagToeplitzCone n ∧ ‖M - tridiagToeplitzProj M‖ ≤ ‖M - T‖ ∧
      (‖M - T‖ = ‖M - tridiagToeplitzProj M‖ ↔ T = tridiagToeplitzProj M) :=
  ⟨tridiagToeplitzProj_mem_tridiagToeplitzCone hM,
    frobenius_norm_sub_tridiagToeplitzProj_le_and_eq_iff hn M hT.1⟩

/-- Normalized `T`-structured Wilkinson perturbation `E_T = ‖(v uᵀ)|_T‖_F⁻¹ • (v uᵀ)|_T`. -/
noncomputable def tridiagToeplitzWilkinsonPerturb (n : ℕ) (tSub tSup : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (‖tridiagToeplitzProj (Matrix.wilkinsonMatrix (tridiagToeplitz n tSub tSup))‖)⁻¹ •
    tridiagToeplitzProj (Matrix.wilkinsonMatrix (tridiagToeplitz n tSub tSup))
/-- Definitional expansion of `tridiagToeplitzWilkinsonPerturb`. -/
theorem tridiagToeplitzWilkinsonPerturb_def (n : ℕ) (tSub tSup : ℝ) :
    tridiagToeplitzWilkinsonPerturb n tSub tSup =
      (‖tridiagToeplitzProj (Matrix.wilkinsonMatrix (tridiagToeplitz n tSub tSup))‖)⁻¹ •
        tridiagToeplitzProj (Matrix.wilkinsonMatrix (tridiagToeplitz n tSub tSup)) := rfl
/-- Explicit `tridiagToeplitz` representation of `tridiagToeplitzWilkinsonPerturb n tSub tSup`. -/
theorem tridiagToeplitzWilkinsonPerturb_eq_tridiagToeplitz (n : ℕ) (tSub tSup : ℝ) :
    let W := Matrix.wilkinsonMatrix (tridiagToeplitz n tSub tSup)
    tridiagToeplitzWilkinsonPerturb n tSub tSup =
      tridiagToeplitz n (‖tridiagToeplitzProj W‖⁻¹ * subdiagMean W)
        (‖tridiagToeplitzProj W‖⁻¹ * superdiagMean W) := by
  dsimp only
  rw [tridiagToeplitzWilkinsonPerturb_def, tridiagToeplitzProj_def, tridiagToeplitz_smul]
/-- `T`-structured Perron condition number `κ_T(ρ(T)) = ‖(v uᵀ)|_T‖_F / (vᵀ u)`. -/
noncomputable def tridiagToeplitzPerronCondNumber (n : ℕ) (tSub tSup : ℝ) : ℝ :=
  ‖tridiagToeplitzProj (Matrix.wilkinsonMatrix (tridiagToeplitz n tSub tSup))‖ /
    (Matrix.perronVec (tridiagToeplitz n tSub tSup)ᵀ ⬝ᵥ
      Matrix.perronVec (tridiagToeplitz n tSub tSup))
/-- Definitional expansion of `tridiagToeplitzPerronCondNumber`. -/
theorem tridiagToeplitzPerronCondNumber_def (n : ℕ) (tSub tSup : ℝ) :
    tridiagToeplitzPerronCondNumber n tSub tSup =
      ‖tridiagToeplitzProj (Matrix.wilkinsonMatrix (tridiagToeplitz n tSub tSup))‖ /
        (Matrix.perronVec (tridiagToeplitz n tSub tSup)ᵀ ⬝ᵥ
          Matrix.perronVec (tridiagToeplitz n tSub tSup)) := rfl
private lemma subdiagMean_pos_of_pos {n : ℕ} (hn : 2 ≤ n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, 0 < M i j) : 0 < subdiagMean M := by
  have _ : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  exact div_pos (Finset.sum_pos (fun _ _ ↦ hM _ _) Finset.univ_nonempty)
    (by exact_mod_cast (by omega : 0 < n - 1))
private lemma superdiagMean_pos_of_pos {n : ℕ} (hn : 2 ≤ n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, 0 < M i j) : 0 < superdiagMean M := by
  rw [← subdiagMean_transpose]; exact subdiagMean_pos_of_pos hn fun i j ↦ hM j i
private lemma frobenius_norm_tridiagToeplitzProj_pos_of_pos {n : ℕ} (hn : 2 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, 0 < M i j) : 0 < ‖tridiagToeplitzProj M‖ := by
  have hsq : 0 < ‖tridiagToeplitzProj M‖ ^ 2 := by
    rw [tridiagToeplitzProj_def, frobenius_norm_sq_tridiagToeplitz]
    exact mul_pos (by exact_mod_cast (by omega : 0 < n - 1))
      (add_pos (sq_pos_of_pos (subdiagMean_pos_of_pos hn hM))
        (sq_pos_of_pos (superdiagMean_pos_of_pos hn hM)))
  nlinarith [norm_nonneg (tridiagToeplitzProj M)]
/-- Strict positivity of `‖tridiagToeplitzProj (Matrix.wilkinsonMatrix T)‖` (`2 ≤ n`, `0 < tSub`,
`0 < tSup`). -/
theorem frobenius_norm_tridiagToeplitzProj_wilkinsonMatrix_pos {n : ℕ} (hn : 2 ≤ n)
    {tSub tSup : ℝ} (hSub : 0 < tSub) (hSup : 0 < tSup) :
    0 < ‖tridiagToeplitzProj (Matrix.wilkinsonMatrix (tridiagToeplitz n tSub tSup))‖ :=
  frobenius_norm_tridiagToeplitzProj_pos_of_pos hn
    (Matrix.wilkinsonMatrix_pos (isIrreducible_tridiagToeplitz hn hSub hSup))
/-- Unit Frobenius norm of `tridiagToeplitzWilkinsonPerturb n tSub tSup`. -/
theorem frobenius_norm_tridiagToeplitzWilkinsonPerturb {n : ℕ} (hn : 2 ≤ n)
    {tSub tSup : ℝ} (hSub : 0 < tSub) (hSup : 0 < tSup) :
    ‖tridiagToeplitzWilkinsonPerturb n tSub tSup‖ = 1 := by
  have hpos := frobenius_norm_tridiagToeplitzProj_wilkinsonMatrix_pos hn hSub hSup
  rw [tridiagToeplitzWilkinsonPerturb_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']
/-- `tridiagToeplitzWilkinsonPerturb n tSub tSup` belongs to `tridiagToeplitzCone n`. -/
theorem tridiagToeplitzWilkinsonPerturb_mem_tridiagToeplitzCone (n : ℕ) (tSub tSup : ℝ) :
    tridiagToeplitzWilkinsonPerturb n tSub tSup ∈ tridiagToeplitzCone n := by
  have hproj := tridiagToeplitzProj_mem_tridiagToeplitzCone
    (Matrix.wilkinsonMatrix_nonneg (tridiagToeplitz n tSub tSup))
  exact ⟨(zeroDiagTridiagToeplitzSubspace n).smul_mem _ hproj.1, fun i j ↦
    mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (hproj.2 i j)⟩
/-- Strict positivity of `tridiagToeplitzPerronCondNumber n tSub tSup`. -/
theorem tridiagToeplitzPerronCondNumber_pos {n : ℕ} (hn : 2 ≤ n) {tSub tSup : ℝ}
    (hSub : 0 < tSub) (hSup : 0 < tSup) : 0 < tridiagToeplitzPerronCondNumber n tSub tSup := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact div_pos (frobenius_norm_tridiagToeplitzProj_wilkinsonMatrix_pos hn hSub hSup)
    (Matrix.dotProduct_perronVec_transpose_pos (isIrreducible_tridiagToeplitz hn hSub hSup))
private lemma dotProduct_mulVec_eq_inner_tridiagToeplitzProj_wilkinsonMatrix {n : ℕ} (hn : 2 ≤ n)
    (tSub tSup : ℝ) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B ∈ zeroDiagTridiagToeplitzSubspace n) :
    Matrix.perronVec (tridiagToeplitz n tSub tSup)ᵀ ⬝ᵥ
        (B *ᵥ Matrix.perronVec (tridiagToeplitz n tSub tSup)) =
      ⟪tridiagToeplitzProj (Matrix.wilkinsonMatrix (tridiagToeplitz n tSub tSup)), B⟫_ℝ := by
  obtain ⟨a, b, rfl⟩ := hB
  rw [dotProduct_mulVec_eq_frobenius_inner_vecMulVec, ← Matrix.wilkinsonMatrix_def]
  have horth := frobenius_inner_sub_tridiagToeplitzProj_eq_zero hn
    (Matrix.wilkinsonMatrix (tridiagToeplitz n tSub tSup)) a b
  rwa [inner_sub_left, sub_eq_zero] at horth
/-- `tridiagToeplitzWilkinsonPerturb n tSub tSup` attains `tridiagToeplitzPerronCondNumber`. -/
theorem tridiagToeplitzWilkinsonPerturb_attains_condNumber {n : ℕ} (hn : 2 ≤ n)
    {tSub tSup : ℝ} (hSub : 0 < tSub) (hSup : 0 < tSup) :
    let T := tridiagToeplitz n tSub tSup
    (Matrix.perronVec Tᵀ ⬝ᵥ (tridiagToeplitzWilkinsonPerturb n tSub tSup *ᵥ Matrix.perronVec T)) /
      (Matrix.perronVec Tᵀ ⬝ᵥ Matrix.perronVec T) =
      tridiagToeplitzPerronCondNumber n tSub tSup := by
  dsimp only
  rw [dotProduct_mulVec_eq_inner_tridiagToeplitzProj_wilkinsonMatrix hn tSub tSup
      (tridiagToeplitzWilkinsonPerturb_mem_tridiagToeplitzCone n tSub tSup).1,
    tridiagToeplitzWilkinsonPerturb_def,
    inner_normalized_self (frobenius_norm_tridiagToeplitzProj_wilkinsonMatrix_pos hn hSub hSup),
    tridiagToeplitzPerronCondNumber_def]
/-- Chain of `T`-structured sensitivity identities for `tridiagToeplitzWilkinsonPerturb`. -/
theorem tridiagToeplitzWilkinsonPerturb_sensitivity_eq_chain {n : ℕ} (hn : 2 ≤ n)
    {tSub tSup : ℝ} (hSub : 0 < tSub) (hSup : 0 < tSup) :
    let T := tridiagToeplitz n tSub tSup
    let E := tridiagToeplitzWilkinsonPerturb n tSub tSup
    (Matrix.perronVec Tᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec T)) /
        (Matrix.perronVec Tᵀ ⬝ᵥ Matrix.perronVec T) =
      |Matrix.perronVec Tᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec T)| /
        (Matrix.perronVec Tᵀ ⬝ᵥ Matrix.perronVec T) ∧
    |Matrix.perronVec Tᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec T)| /
        (Matrix.perronVec Tᵀ ⬝ᵥ Matrix.perronVec T) =
      (‖WithLp.toLp 2 (Matrix.perronVec Tᵀ)‖ * ‖tridiagToeplitzProj (Matrix.wilkinsonMatrix T)‖ *
          ‖WithLp.toLp 2 (Matrix.perronVec T)‖) / (Matrix.perronVec Tᵀ ⬝ᵥ Matrix.perronVec T) ∧
    (‖WithLp.toLp 2 (Matrix.perronVec Tᵀ)‖ * ‖tridiagToeplitzProj (Matrix.wilkinsonMatrix T)‖ *
        ‖WithLp.toLp 2 (Matrix.perronVec T)‖) / (Matrix.perronVec Tᵀ ⬝ᵥ Matrix.perronVec T) =
      tridiagToeplitzPerronCondNumber n tSub tSup := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hT := isIrreducible_tridiagToeplitz hn hSub hSup
  have hpos := frobenius_norm_tridiagToeplitzProj_wilkinsonMatrix_pos hn hSub hSup
  have hnum : Matrix.perronVec (tridiagToeplitz n tSub tSup)ᵀ ⬝ᵥ
      (tridiagToeplitzWilkinsonPerturb n tSub tSup *ᵥ
        Matrix.perronVec (tridiagToeplitz n tSub tSup)) =
      ‖tridiagToeplitzProj (Matrix.wilkinsonMatrix (tridiagToeplitz n tSub tSup))‖ := by
    rw [dotProduct_mulVec_eq_inner_tridiagToeplitzProj_wilkinsonMatrix hn tSub tSup
        (tridiagToeplitzWilkinsonPerturb_mem_tridiagToeplitzCone n tSub tSup).1,
      tridiagToeplitzWilkinsonPerturb_def, inner_normalized_self hpos]
  dsimp only
  rw [hnum, abs_of_pos hpos, norm_toLp_perronVec hT.transpose, norm_toLp_perronVec hT, one_mul,
    mul_one, tridiagToeplitzPerronCondNumber_def]
  exact ⟨rfl, rfl, rfl⟩
/-- **Worst-case `T`-structured optimality**: for `B ∈ zeroDiagTridiagToeplitzSubspace n` with
`‖B‖ ≤ 1`, its first-order Perron sensitivity magnitude is at most
`tridiagToeplitzPerronCondNumber n tSub tSup`. -/
theorem tridiagToeplitz_perron_sensitivity_le_condNumber {n : ℕ} (hn : 2 ≤ n)
    {tSub tSup : ℝ} (hSub : 0 < tSub) (hSup : 0 < tSup)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B ∈ zeroDiagTridiagToeplitzSubspace n)
    (hB_norm : ‖B‖ ≤ 1) :
    |Matrix.perronVec (tridiagToeplitz n tSub tSup)ᵀ ⬝ᵥ
        (B *ᵥ Matrix.perronVec (tridiagToeplitz n tSub tSup))| /
      (Matrix.perronVec (tridiagToeplitz n tSub tSup)ᵀ ⬝ᵥ
        Matrix.perronVec (tridiagToeplitz n tSub tSup)) ≤
      tridiagToeplitzPerronCondNumber n tSub tSup := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hT := isIrreducible_tridiagToeplitz hn hSub hSup
  rw [dotProduct_mulVec_eq_inner_tridiagToeplitzProj_wilkinsonMatrix hn tSub tSup hB,
    tridiagToeplitzPerronCondNumber_def]
  refine div_le_div_of_nonneg_right ?_ (Matrix.dotProduct_perronVec_transpose_pos hT).le
  exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hB_norm)
private lemma zeroDiagTridiagToeplitzSubspace_le_supportSubspace (n : ℕ) {tSub tSup : ℝ}
    (hSub : 0 < tSub) (hSup : 0 < tSup) :
    zeroDiagTridiagToeplitzSubspace n ≤ supportSubspace (tridiagToeplitz n tSub tSup) := by
  rintro _ ⟨a, b, rfl⟩ i j hij
  rw [tridiagToeplitz_apply] at hij ⊢
  by_cases h1 : i.1 + 1 = j.1
  · simp [h1] at hij; linarith
  · by_cases h2 : j.1 + 1 = i.1
    · simp [h1, h2] at hij; linarith
    · simp [h1, h2]
/-- **Condition-number hierarchy `κ_T ≤ κ_S ≤ κ`** for `tridiagToeplitz n tSub tSup`. -/
theorem tridiagToeplitzPerronCondNumber_le_support_le_perron {n : ℕ} (hn : 2 ≤ n)
    {tSub tSup : ℝ} (hSub : 0 < tSub) (hSup : 0 < tSup) :
    tridiagToeplitzPerronCondNumber n tSub tSup ≤
        supportPerronCondNumber (tridiagToeplitz n tSub tSup) ∧
      supportPerronCondNumber (tridiagToeplitz n tSub tSup) ≤
        perronCondNumber (tridiagToeplitz n tSub tSup) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hT := isIrreducible_tridiagToeplitz hn hSub hSup
  refine ⟨?_, supportPerronCondNumber_le_perronCondNumber hT⟩
  have hsupp := zeroDiagTridiagToeplitzSubspace_le_supportSubspace n hSub hSup
    (tridiagToeplitzWilkinsonPerturb_mem_tridiagToeplitzCone n tSub tSup).1
  have hle := support_perron_sensitivity_le_supportPerronCondNumber hT hsupp
    (frobenius_norm_tridiagToeplitzWilkinsonPerturb hn hSub hSup).le
  have hatt := tridiagToeplitzWilkinsonPerturb_attains_condNumber hn hSub hSup
  dsimp only at hatt
  rwa [← (tridiagToeplitzWilkinsonPerturb_sensitivity_eq_chain hn hSub hSup).1, hatt] at hle
/-- Closed-form Perron root of `T + ε • tridiagToeplitzWilkinsonPerturb n tSub tSup` for `0 ≤ ε`. -/
theorem perronRoot_add_smul_tridiagToeplitzWilkinsonPerturb {n : ℕ} (hn : 2 ≤ n)
    {tSub tSup : ℝ} (hSub : 0 < tSub) (hSup : 0 < tSup) {ε : ℝ} (hε : 0 ≤ ε) :
    let W := Matrix.wilkinsonMatrix (tridiagToeplitz n tSub tSup)
    Matrix.perronRoot
        (tridiagToeplitz n tSub tSup + ε • tridiagToeplitzWilkinsonPerturb n tSub tSup) =
      2 * Real.sqrt ((tSub + ε * (subdiagMean W / ‖tridiagToeplitzProj W‖)) *
        (tSup + ε * (superdiagMean W / ‖tridiagToeplitzProj W‖))) *
        Real.cos (Real.pi / ((n : ℝ) + 1)) := by
  set W := Matrix.wilkinsonMatrix (tridiagToeplitz n tSub tSup)
  have hWpos := Matrix.wilkinsonMatrix_pos (isIrreducible_tridiagToeplitz hn hSub hSup)
  have hsub_nn : 0 ≤ subdiagMean W / ‖tridiagToeplitzProj W‖ :=
    div_nonneg (subdiagMean_pos_of_pos hn hWpos).le (norm_nonneg _)
  have hsup_nn : 0 ≤ superdiagMean W / ‖tridiagToeplitzProj W‖ :=
    div_nonneg (superdiagMean_pos_of_pos hn hWpos).le (norm_nonneg _)
  have hmat : tridiagToeplitz n tSub tSup + ε • tridiagToeplitzWilkinsonPerturb n tSub tSup =
      tridiagToeplitz n (tSub + ε * (subdiagMean W / ‖tridiagToeplitzProj W‖))
        (tSup + ε * (superdiagMean W / ‖tridiagToeplitzProj W‖)) := by
    rw [tridiagToeplitzWilkinsonPerturb_eq_tridiagToeplitz, tridiagToeplitz_smul,
      tridiagToeplitz_add, div_eq_inv_mul, div_eq_inv_mul]
  dsimp only
  rw [hmat, perronRoot_tridiagToeplitz (by omega) (add_nonneg hSub.le (mul_nonneg hε hsub_nn))
    (add_nonneg hSup.le (mul_nonneg hε hsup_nn))]
/-- For `2 ≤ n`, `0 < tSub`, `0 < tSup`, and `0 ≤ ε`, `T + ε • E_T` lies in `tridiagToeplitzCone n`
and is irreducible. -/
theorem isIrreducible_add_smul_tridiagToeplitzWilkinsonPerturb {n : ℕ} (hn : 2 ≤ n)
    {tSub tSup : ℝ} (hSub : 0 < tSub) (hSup : 0 < tSup) {ε : ℝ} (hε : 0 ≤ ε) :
    let M := tridiagToeplitz n tSub tSup + ε • tridiagToeplitzWilkinsonPerturb n tSub tSup
    M ∈ tridiagToeplitzCone n ∧ M.IsIrreducible := by
  set W := Matrix.wilkinsonMatrix (tridiagToeplitz n tSub tSup)
  have hWpos := Matrix.wilkinsonMatrix_pos (isIrreducible_tridiagToeplitz hn hSub hSup)
  have ha : 0 < tSub + ε * (‖tridiagToeplitzProj W‖⁻¹ * subdiagMean W) :=
    add_pos_of_pos_of_nonneg hSub (mul_nonneg hε (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (subdiagMean_pos_of_pos hn hWpos).le))
  have hb : 0 < tSup + ε * (‖tridiagToeplitzProj W‖⁻¹ * superdiagMean W) :=
    add_pos_of_pos_of_nonneg hSup (mul_nonneg hε (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (superdiagMean_pos_of_pos hn hWpos).le))
  dsimp only
  rw [tridiagToeplitzWilkinsonPerturb_eq_tridiagToeplitz, tridiagToeplitz_smul, tridiagToeplitz_add]
  exact ⟨tridiagToeplitz_mem_tridiagToeplitzCone n ha.le hb.le,
    isIrreducible_tridiagToeplitz hn ha hb⟩
/-- **Two-sided derivative of `perronRoot` along `tridiagToeplitzWilkinsonPerturb`** at `0`. -/
theorem hasDerivAt_perronRoot_tridiagToeplitzWilkinsonPerturb {n : ℕ} (hn : 2 ≤ n)
    {tSub tSup : ℝ} (hSub : 0 < tSub) (hSup : 0 < tSup) :
    HasDerivAt (fun ε : ℝ ↦ Matrix.perronRoot
      (tridiagToeplitz n tSub tSup + ε • tridiagToeplitzWilkinsonPerturb n tSub tSup))
      (tridiagToeplitzPerronCondNumber n tSub tSup) 0 := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hT := isIrreducible_tridiagToeplitz hn hSub hSup
  have hsupp := zeroDiagTridiagToeplitzSubspace_le_supportSubspace n hSub hSup
    (tridiagToeplitzWilkinsonPerturb_mem_tridiagToeplitzCone n tSub tSup).1
  have hatt := tridiagToeplitzWilkinsonPerturb_attains_condNumber hn hSub hSup
  dsimp only at hatt
  simpa only [hatt] using hT.hasDerivAt_perronRoot_of_support hsupp

/-- For `2 ≤ n`, `0 < tSub`, `0 < tSup`, and `0 < ε < δ`, `(Matrix.perronRoot (T + ε • E_T) : ℂ)`
belongs to `((tridiagToeplitz n tSub tSup).map Complex.ofReal).pseudospectrum δ`. -/
theorem perronRoot_add_smul_tridiagToeplitzWilkinsonPerturb_mem_pseudospectrum {n : ℕ} (hn : 2 ≤ n)
    {tSub tSup : ℝ} (hSub : 0 < tSub) (hSup : 0 < tSup) {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε < δ) :
    (Matrix.perronRoot
        (tridiagToeplitz n tSub tSup + ε • tridiagToeplitzWilkinsonPerturb n tSub tSup) : ℂ) ∈
      ((tridiagToeplitz n tSub tSup).map Complex.ofReal).pseudospectrum δ := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hop : @Norm.norm (Matrix (Fin n) (Fin n) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm
      (tridiagToeplitzWilkinsonPerturb n tSub tSup) ≤ 1 :=
    (perronRoot_le_l2_opNorm_le_frobenius_norm
      (tridiagToeplitzWilkinsonPerturb n tSub tSup)).2.1.trans_eq
      (frobenius_norm_tridiagToeplitzWilkinsonPerturb hn hSub hSup)
  exact perronRoot_add_smul_mem_pseudospectrum_of_l2_opNorm_le_one
    (fun _ ht i j ↦ add_nonneg (tridiagToeplitz_nonneg hSub.le hSup.le i j)
      (mul_nonneg ht ((tridiagToeplitzWilkinsonPerturb_mem_tridiagToeplitzCone n tSub tSup).2 i j)))
    hop hε hεδ

/-- Uniform `T`-structured perturbation `‖(e eᵀ)|_T‖_F⁻¹ • (e eᵀ)|_T` on `Fin n`. -/
noncomputable def tridiagToeplitzUniformPerturb (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (‖tridiagToeplitzProj (uniformRankOneMatrix (Fin n))‖)⁻¹ •
    tridiagToeplitzProj (uniformRankOneMatrix (Fin n))
/-- Definitional expansion of `tridiagToeplitzUniformPerturb`. -/
theorem tridiagToeplitzUniformPerturb_def (n : ℕ) :
    tridiagToeplitzUniformPerturb n =
      (‖tridiagToeplitzProj (uniformRankOneMatrix (Fin n))‖)⁻¹ •
        tridiagToeplitzProj (uniformRankOneMatrix (Fin n)) := rfl

private lemma normalized_symm_tridiagToeplitzProj_eq {n : ℕ} (hn : 2 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hMs : M.IsSymm) (hMpos : ∀ i j, 0 < M i j) :
    (‖tridiagToeplitzProj M‖)⁻¹ • tridiagToeplitzProj M =
      tridiagToeplitz n (Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)))⁻¹
        (Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)))⁻¹ := by
  have hm_eq : superdiagMean M = subdiagMean M := by rw [← subdiagMean_transpose, hMs.eq]
  have hm_pos : 0 < subdiagMean M := subdiagMean_pos_of_pos hn hMpos
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hsqrt_pos : 0 < Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hnorm : ‖tridiagToeplitzProj M‖ = Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)) * subdiagMean M := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [tridiagToeplitzProj_def, hm_eq, frobenius_norm_sq_tridiagToeplitz, mul_pow,
      Real.sq_sqrt (by positivity)]; ring
  rw [hnorm, tridiagToeplitzProj_def, hm_eq, tridiagToeplitz_smul]
  congr 1 <;> field_simp [hm_pos.ne', hsqrt_pos.ne']

/-- Exact closed-form evaluation of `tridiagToeplitzUniformPerturb n` for `2 ≤ n`: all subdiagonal
and superdiagonal entries equal `(√(2 (n - 1)))⁻¹`. -/
theorem tridiagToeplitzUniformPerturb_eq_tridiagToeplitz {n : ℕ} (hn : 2 ≤ n) :
    tridiagToeplitzUniformPerturb n =
      tridiagToeplitz n (Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)))⁻¹
        (Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)))⁻¹ := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hsymm : (uniformRankOneMatrix (Fin n)).IsSymm := by ext i j; simp [Matrix.transpose_apply]
  exact normalized_symm_tridiagToeplitzProj_eq hn hsymm uniformRankOneMatrix_pos

/-- For `2 ≤ n`, `0 < tSub`, `0 < tSup`, `tridiagToeplitzUniformPerturb n` lies in
`tridiagToeplitzCone n`, has unit Frobenius norm, and yields a strictly positive Perron sensitivity
rate bounded above by `tridiagToeplitzPerronCondNumber n tSub tSup`. -/
theorem perron_sensitivity_tridiagToeplitzUniformPerturb_le {n : ℕ} (hn : 2 ≤ n)
    {tSub tSup : ℝ} (hSub : 0 < tSub) (hSup : 0 < tSup) :
    let T := tridiagToeplitz n tSub tSup
    let E := tridiagToeplitzUniformPerturb n
    E ∈ tridiagToeplitzCone n ∧ ‖E‖ = 1 ∧
    0 < (Matrix.perronVec Tᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec T)) /
        (Matrix.perronVec Tᵀ ⬝ᵥ Matrix.perronVec T) ∧
    (Matrix.perronVec Tᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec T)) /
        (Matrix.perronVec Tᵀ ⬝ᵥ Matrix.perronVec T) ≤
      tridiagToeplitzPerronCondNumber n tSub tSup := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hT := isIrreducible_tridiagToeplitz hn hSub hSup
  set w : ℝ := (Real.sqrt (2 * ((n - 1 : ℕ) : ℝ)))⁻¹
  have hw_pos : 0 < w := inv_pos.mpr (Real.sqrt_pos.mpr
    (mul_pos two_pos (by exact_mod_cast (by omega : 0 < n - 1))))
  have heq := tridiagToeplitzUniformPerturb_eq_tridiagToeplitz hn
  have hcone : tridiagToeplitzUniformPerturb n ∈ tridiagToeplitzCone n := by
    rw [heq]; exact tridiagToeplitz_mem_tridiagToeplitzCone n hw_pos.le hw_pos.le
  have hnorm1 : ‖tridiagToeplitzUniformPerturb n‖ = 1 := by
    have hpos := frobenius_norm_tridiagToeplitzProj_pos_of_pos hn
      (uniformRankOneMatrix_pos (ι := Fin n))
    rw [tridiagToeplitzUniformPerturb_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  have h01_pos : 0 < tridiagToeplitzUniformPerturb n ⟨0, by omega⟩ ⟨1, hn⟩ := by
    rw [heq, tridiagToeplitz_superdiag n w w ⟨0, by omega⟩]; exact hw_pos
  have hnum_pos := dotProduct_perronVec_mulVec_pos_of_entry_pos hT hcone.2 h01_pos
  have hle := tridiagToeplitz_perron_sensitivity_le_condNumber hn hSub hSup hcone.1 hnorm1.le
  rw [abs_of_pos hnum_pos] at hle
  exact ⟨hcone, hnorm1, div_pos hnum_pos (Matrix.dotProduct_perronVec_transpose_pos hT), hle⟩

/-- **Exact coincidence for symmetric tridiagonal Toeplitz matrices**: for `2 ≤ n` and `0 < σ`,
`tridiagToeplitzWilkinsonPerturb n σ σ = tridiagToeplitzUniformPerturb n`. -/
theorem tridiagToeplitzWilkinsonPerturb_symm_eq_uniform {n : ℕ} (hn : 2 ≤ n) {σ : ℝ}
    (hσ : 0 < σ) :
    tridiagToeplitzWilkinsonPerturb n σ σ = tridiagToeplitzUniformPerturb n := by
  have hTsymm : (tridiagToeplitz n σ σ).IsSymm := isSymm_symmTridiagToeplitz n σ
  have hWsymm : (Matrix.wilkinsonMatrix (tridiagToeplitz n σ σ)).IsSymm := by
    ext i j
    rw [Matrix.transpose_apply, Matrix.wilkinsonMatrix_apply, Matrix.wilkinsonMatrix_apply,
      hTsymm.eq, mul_comm]
  rw [tridiagToeplitzWilkinsonPerturb_def,
    normalized_symm_tridiagToeplitzProj_eq hn hWsymm
      (Matrix.wilkinsonMatrix_pos (isIrreducible_tridiagToeplitz hn hσ hσ)),
    tridiagToeplitzUniformPerturb_eq_tridiagToeplitz hn]

end TridiagToeplitzStructured

/-! ### 5. Joint Intended-Domain Non-Vacuity Theorem -/

section IntendedDomainNonvacuity

/-- **Joint intended-domain non-vacuity witness**: the `3 × 3` nonsymmetric, loop-free, irreducible
tridiagonal Toeplitz network `A = tridiagToeplitz 3 2 1` simultaneously inhabits all structural,
conditioning, and first-order sensitivity derivative hypotheses across all three perturbation
regimes, with `perronCondNumber A = 9 / 8 > 1` and strict gap
`supportPerronCondNumber A < perronCondNumber A`. -/
theorem intendedDomain_nonvacuity_section3 :
    let A : Matrix (Fin 3) (Fin 3) ℝ := tridiagToeplitz 3 2 1
    IsNetworkAdjMatrix A ∧ A.IsIrreducible ∧ ¬ A.IsSymm ∧ A ∈ tridiagToeplitzCone 3 ∧
    1 < perronCondNumber A ∧ 0 < tridiagToeplitzPerronCondNumber 3 2 1 ∧
    tridiagToeplitzPerronCondNumber 3 2 1 ≤ supportPerronCondNumber A ∧
    supportPerronCondNumber A ≤ perronCondNumber A ∧
    supportPerronCondNumber A < perronCondNumber A ∧
    HasDerivWithinAt (fun ε : ℝ ↦ Matrix.perronRoot (A + ε • Matrix.wilkinsonMatrix A))
      (perronCondNumber A) (Ici 0) 0 ∧
    HasDerivAt (fun ε : ℝ ↦ Matrix.perronRoot (A + ε • supportWilkinsonPerturb A))
      (supportPerronCondNumber A) 0 ∧
    HasDerivAt (fun ε : ℝ ↦ Matrix.perronRoot (A + ε • tridiagToeplitzWilkinsonPerturb 3 2 1))
      (tridiagToeplitzPerronCondNumber 3 2 1) 0 := by
  open scoped Matrix.Norms.Frobenius in
  set A : Matrix (Fin 3) (Fin 3) ℝ := tridiagToeplitz 3 2 1
  have hnet : IsNetworkAdjMatrix A :=
    ⟨tridiagToeplitz_nonneg (by norm_num) (by norm_num), tridiagToeplitz_diag 3 2 1⟩
  have hirr : A.IsIrreducible :=
    isIrreducible_tridiagToeplitz (by decide) (by norm_num) (by norm_num)
  have hnsymm : ¬ A.IsSymm := fun hs ↦ by
    have h01 := hs.apply 0 1; norm_num [A, tridiagToeplitz_apply] at h01
  have hcone : A ∈ tridiagToeplitzCone 3 :=
    tridiagToeplitz_mem_tridiagToeplitzCone 3 (by norm_num) (by norm_num)
  let u : Fin 3 → ℝ := ![1 / 3, 2 / 3, 2 / 3]
  let v : Fin 3 → ℝ := ![2 / 3, 2 / 3, 1 / 3]
  have hu_nn : 0 ≤ u := fun i ↦ by fin_cases i <;> norm_num [u]
  have hv_nn : 0 ≤ v := fun i ↦ by fin_cases i <;> norm_num [v]
  have hu_norm : u ⬝ᵥ u = 1 := by norm_num [u, dotProduct, Fin.sum_univ_three]
  have hv_norm : v ⬝ᵥ v = 1 := by norm_num [v, dotProduct, Fin.sum_univ_three]
  have hAu : A *ᵥ u = (2 : ℝ) • u := by
    ext i; fin_cases i <;>
      norm_num [A, u, tridiagToeplitz_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hvA : Aᵀ *ᵥ v = (2 : ℝ) • v := by
    ext i; fin_cases i <;>
      norm_num [A, v, tridiagToeplitz_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hpv_u : Matrix.perronVec A = u :=
    (Matrix.eq_perronVec_of_mulVec_eq_of_nonneg_norm hirr hu_nn hu_norm hAu).symm
  have hpv_v : Matrix.perronVec Aᵀ = v :=
    (Matrix.eq_perronVec_of_mulVec_eq_of_nonneg_norm hirr.transpose hv_nn hv_norm hvA).symm
  have hdot : Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A = 8 / 9 := by
    rw [hpv_v, hpv_u]; norm_num [u, v, dotProduct, Fin.sum_univ_three]
  have hcond : perronCondNumber A = 9 / 8 := by rw [perronCondNumber_def, hdot]; norm_num
  have hproj_sq : ‖supportProj A (Matrix.wilkinsonMatrix A)‖ ^ 2 = 40 / 81 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_three, supportProj_apply, Matrix.wilkinsonMatrix_apply, hpv_v, hpv_u,
      A, tridiagToeplitz_apply, u, v]
    norm_num
  have hstrict : supportPerronCondNumber A < perronCondNumber A := by
    have hs_pos : 0 < supportPerronCondNumber A := supportPerronCondNumber_pos hirr
    have hlt_sq : supportPerronCondNumber A ^ 2 < perronCondNumber A ^ 2 := by
      rw [supportPerronCondNumber_def, div_pow, hproj_sq, hdot, hcond]; norm_num
    nlinarith [hs_pos]
  obtain ⟨hle1, hle2⟩ :=
    tridiagToeplitzPerronCondNumber_le_support_le_perron (n := 3) (by decide)
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)
  exact ⟨hnet, hirr, hnsymm, hcone, by linarith [hcond],
    tridiagToeplitzPerronCondNumber_pos (by decide) (by norm_num) (by norm_num),
    hle1, hle2, hstrict,
    hasDerivWithinAt_perronRoot_wilkinsonMatrix hirr,
    hasDerivAt_perronRoot_supportWilkinsonPerturb hirr,
    hasDerivAt_perronRoot_tridiagToeplitzWilkinsonPerturb (by decide) (by norm_num) (by norm_num)⟩

end IntendedDomainNonvacuity

end Papers.arxiv_2103_00247
