module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel D. Bustamante, Pauline Mellon, M.
   Victoria Velasco, "Determining when an algebra is an evolution algebra", arXiv:2102.04493
   (v1), https://arxiv.org/abs/2102.04493, DOI: https://doi.org/10.3390/math8081349. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.SimultaneousCongruence
public import Papers.arxiv_2102_04493.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Characterization of Evolution Algebras via Simultaneous Diagonalization

Formalization of Section 2 of Bustamante, Mellon, and Velasco (`arXiv:2102.04493v1`): the
equivalence between being an evolution algebra and simultaneous diagonalizability by congruence
(SDC) of the multiplication structure matrices, reduction from real algebras to their
complexifications, the paper-facing review of the complex SDC solution (Subsection 2.1), and the
annihilator-based decision theorems for complex commutative algebras (Subsection 2.2).

## Main declarations

- **SDC characterization and real-to-complex reduction**:
  `isNaturalBasis_basisOfUnit_iff`, `isEvolutionAlgebra_iff_sdc`,
  `isNaturalBasis_complexifyBasis`, `isEvolutionAlgebra_iff_complexification`,
  `isEvolutionAlgebra_complexification_of_real`, `isEvolutionAlgebra_real_iff_sdc_real_matrix`,
  `exists_real_symm_sdc_complex_not_real`.
- **Review of the complex SDC problem (Subsection 2.1)**:
  `sds_iff_diag_and_commute`, `exists_commuting_symm_not_sds`,
  `sdc_iff_sds_of_full_rank`, `sdc_iff_diag_commute_of_full_rank`,
  `sdc_iff_ker_and_padZeroBlock`, `isUnit_det_reduced_pencil_of_sdc`.
- **Checking when a complex algebra is an evolution algebra (Subsection 2.2)**:
  `mem_annihilator_iff_mem_iInf_ker`, `annihilator_eq_map_iInf_ker`,
  `finrank_annihilator_eq_finrank_iInf_ker`, `isEvolutionAlgebra_iff_of_full_rank_pencil`,
  `not_isEvolutionAlgebra_of_annihilator_eq_bot_rank_lt`,
  `annihilator_eq_bot_of_isUnit_det_mStructMatrix`,
  `isEvolutionAlgebra_iff_of_isUnit_det_mStructMatrix`,
  `exists_basis_annihilator_block`, `topLeftBlock`,
  `mStructMatrix_eq_padZeroBlock_of_annihilator_span`, `iInf_ker_block_eq_bot`,
  `isEvolutionAlgebra_iff_sdc_block`, `isEvolutionAlgebra_iff_of_annihilator_block`,
  `isEvolutionAlgebra_annihilatorQuotient_of_isEvolutionAlgebra`,
  `annihilatorQuotientBasis`, `mStructMatrix_annihilatorQuotientBasis`,
  `isEvolutionAlgebra_annihilatorQuotient_iff_sdc_first`.

## Source correspondence

- `arXiv_Final_Revised_Version-MB-PM-VV-886888.tex`
  (`arXiv:2102.04493v1`):
  - Theorem `` (L363–395): `isNaturalBasis_basisOfUnit_iff`,
    `isEvolutionAlgebra_iff_sdc`.
  - Theorem `` (L413–424): `isNaturalBasis_complexifyBasis`,
    `isEvolutionAlgebra_iff_complexification`.
  - Corollary `` (L426–434): `isEvolutionAlgebra_real_iff_sdc_real_matrix`,
    `exists_real_symm_sdc_complex_not_real`.
  - Proposition `` (L465–469): `sds_iff_diag_and_commute`.
  - Remark `` (L471–477): `exists_commuting_symm_not_sds`.
  - Theorem `` (L516–521): `sdc_iff_sds_of_full_rank`.
  - Corollary `` (L525–534): `sdc_iff_diag_commute_of_full_rank`.
  - Theorem `` (L554–571): `sdc_iff_ker_and_padZeroBlock`,
    `isUnit_det_reduced_pencil_of_sdc`.
  - Lemma `` (L586–622): `mem_annihilator_iff_mem_iInf_ker`,
    `annihilator_eq_map_iInf_ker`, `finrank_annihilator_eq_finrank_iInf_ker`.
  - Theorem `` (L624–648):
    `isEvolutionAlgebra_iff_of_full_rank_pencil`,
    `not_isEvolutionAlgebra_of_annihilator_eq_bot_rank_lt`.
  - Corollary `` (L650–667):
    `annihilator_eq_bot_of_isUnit_det_mStructMatrix`,
    `isEvolutionAlgebra_iff_of_isUnit_det_mStructMatrix`.
  - Block decomposition & Theorem `` (L668–708):
    `exists_basis_annihilator_block`, `mStructMatrix_eq_padZeroBlock_of_annihilator_span`,
    `isEvolutionAlgebra_iff_sdc_block`, `isEvolutionAlgebra_iff_of_annihilator_block`.
  - Remark `` (L710–729):
    `isEvolutionAlgebra_annihilatorQuotient_of_isEvolutionAlgebra`,
    `annihilatorQuotientBasis`, `mStructMatrix_annihilatorQuotientBasis`,
    `isEvolutionAlgebra_annihilatorQuotient_iff_sdc_first`.

## Formalization Notes

None.
-/

public section

namespace Matrix
export PaperLib.Matrix (IsDiagonalizable)
end Matrix

namespace Papers.arxiv_2102_04493

open Matrix PaperLib

private lemma isUnit_det_iff_ker_eq_bot {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (A : Matrix n n K) :
    IsUnit A.det ↔ LinearMap.ker A.mulVecLin = ⊥ := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  constructor
  · rintro ⟨u, rfl⟩
    rw [eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, mulVecLin_apply] at hx
    have h := congrArg ((↑u⁻¹ : Matrix n n K) *ᵥ ·) hx
    simpa [mulVec_mulVec] using h
  · intro hker
    have hinj : Function.Injective A.mulVecLin := LinearMap.ker_eq_bot.mp hker
    have hsurj : Function.Surjective A.mulVecLin :=
      LinearMap.injective_iff_surjective.mp hinj
    let e : (n → K) ≃ₗ[K] (n → K) := LinearEquiv.ofBijective A.mulVecLin ⟨hinj, hsurj⟩
    let B : Matrix n n K := LinearMap.toMatrix' e.symm.toLinearMap
    refine ⟨⟨A, B, ?_, ?_⟩, rfl⟩
    · apply toLin'.injective
      rw [toLin'_mul, toLin'_one, Matrix.toLin'_toMatrix']
      exact LinearMap.ext fun x ↦ e.apply_symm_apply x
    · apply toLin'.injective
      rw [toLin'_mul, toLin'_one, Matrix.toLin'_toMatrix']
      exact LinearMap.ext fun x ↦ e.symm_apply_apply x

private lemma rank_eq_card_iff_isUnit_det {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (A : Matrix n n K) :
    A.rank = Fintype.card n ↔ IsUnit A.det := by
  rw [isUnit_det_iff_ker_eq_bot, Matrix.rank]
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_pi] at h
  exact ⟨fun hr ↦ Submodule.finrank_eq_zero.mp (by omega),
    fun hk ↦ by rw [hk, finrank_bot, add_zero] at h; exact h⟩

/-! ### 1. Main SDC characterization and real-to-complex reduction -/

section MainSDC

variable {ι K A : Type*} [Fintype ι] [DecidableEq ι] [Field K]
variable [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]

/-- A changed basis `basisOfUnit b P` is a natural basis if and only if `Pᵀ * M_k * P` is diagonal
for every m-structure matrix `M_k` of `b`. -/
theorem isNaturalBasis_basisOfUnit_iff (b : Module.Basis ι K A) (P : (Matrix ι ι K)ˣ) :
    EvolutionAlgebra.IsNaturalBasis (basisOfUnit b P) ↔
      ∀ k, ((P : Matrix ι ι K)ᵀ * mStructMatrix b k * (P : Matrix ι ι K)).IsDiag := by
  simp only [EvolutionAlgebra.isNaturalBasis_iff, Matrix.IsDiag, Pairwise]
  constructor
  · intro hb k i j hij
    rw [← repr_mul_basisOfUnit b P i j k, hb i j hij, map_zero, Finsupp.zero_apply]
  · intro h i j hij
    apply b.repr.injective
    ext k
    rw [repr_mul_basisOfUnit b P i j k, map_zero, Finsupp.zero_apply]
    exact h k hij

/-- **Theorem ``**: a finite-dimensional commutative algebra `A` over a field `K`
with basis `b` is an evolution algebra if and only if its m-structure matrices with respect to `b`
are simultaneously diagonalizable via congruence (SDC). -/
theorem isEvolutionAlgebra_iff_sdc (b : Module.Basis ι K A) :
    EvolutionAlgebra.IsEvolutionAlgebra K A ↔
      Matrix.IsSimultaneouslyDiagonalizableByCongruence (mStructMatrices b) := by
  rw [isEvolutionAlgebra_iff_exists_basis_of_basis b,
    Matrix.isSimultaneouslyDiagonalizableByCongruence_iff]
  constructor
  · rintro ⟨b', hb'⟩
    obtain ⟨P, rfl⟩ := exists_basisOfUnit_eq b b'
    have hdiag := (isNaturalBasis_basisOfUnit_iff b P).mp hb'
    refine ⟨P, fun k i ↦ ((P : Matrix ι ι K)ᵀ * mStructMatrix b k * (P : Matrix ι ι K)) i i,
      fun k ↦ ?_⟩
    rw [mStructMatrices_apply]
    exact (hdiag k).diagonal_diag.symm
  · rintro ⟨P, d, hP⟩
    refine ⟨basisOfUnit b P, (isNaturalBasis_basisOfUnit_iff b P).mpr fun k ↦ ?_⟩
    rw [← mStructMatrices_apply b k, hP k]
    exact Matrix.isDiag_diagonal (d k)

end MainSDC

section RealComplexification

variable {A : Type*} [NonUnitalNonAssocRing A] [Module ℝ A]

/-- Every natural basis of a real algebra `A` remains a natural basis of its complexification
`AlgComplexification A` (Theorem ``, "Moreover" part). -/
theorem isNaturalBasis_complexifyBasis {ι : Type*} {b : Module.Basis ι ℝ A}
    (hb : EvolutionAlgebra.IsNaturalBasis b) :
    EvolutionAlgebra.IsNaturalBasis (complexifyBasis b) := by
  intro i j hij
  simp only [complexifyBasis_apply, ← AlgComplexification.ofReal_mul, hb i j hij,
    AlgComplexification.ofReal_zero]

/-- **Theorem ``**: a real algebra `A` is an evolution algebra if and only if its
complexification `AlgComplexification A` is an evolution algebra and admits a natural basis
consisting of real elements (`AlgComplexification.ofReal '' Set.univ`). -/
theorem isEvolutionAlgebra_iff_complexification :
    EvolutionAlgebra.IsEvolutionAlgebra ℝ A ↔
      EvolutionAlgebra.IsEvolutionAlgebra ℂ (AlgComplexification A) ∧
      ∃ (s : Set (AlgComplexification A)) (b : Module.Basis s ℂ (AlgComplexification A)),
        EvolutionAlgebra.IsNaturalBasis b ∧ ∀ i, ∃ a : A, b i = AlgComplexification.ofReal a := by
  constructor
  · rintro ⟨s, b, hb⟩
    have hbc : EvolutionAlgebra.IsNaturalBasis (complexifyBasis b) :=
      isNaturalBasis_complexifyBasis hb
    refine ⟨EvolutionAlgebra.IsEvolutionAlgebra.of_basis (complexifyBasis b) hbc, ?_⟩
    let e : s ≃ Set.range (complexifyBasis b) :=
      Equiv.ofInjective (complexifyBasis b) (complexifyBasis b).injective
    refine ⟨Set.range (complexifyBasis b), (complexifyBasis b).reindex e, ?_, ?_⟩
    · intro i j hij
      simp only [Module.Basis.reindex_apply]
      exact hbc _ _ fun h ↦ hij (e.symm.injective h)
    · intro i
      exact ⟨b (e.symm i), by simp [Module.Basis.reindex_apply]⟩
  · rintro ⟨_, s, b, hb, hreal⟩
    choose f hf using hreal
    have hli : LinearIndependent ℝ f := by
      rw [linearIndependent_iff']
      intro t c hc i hi
      have hc' : ∑ j ∈ t, (c j : ℂ) • b j = 0 := by
        have hsum : AlgComplexification.ofReal (∑ j ∈ t, c j • f j) = 0 := by
          rw [hc, AlgComplexification.ofReal_zero]
        have hmap : AlgComplexification.ofReal (∑ j ∈ t, c j • f j) =
            ∑ j ∈ t, (c j : ℂ) • b j := by
          calc
            AlgComplexification.ofReal (∑ j ∈ t, c j • f j) =
                AlgComplexification.ofRealHom (∑ j ∈ t, c j • f j) :=
              (AlgComplexification.ofRealHom_apply _).symm
            _ = ∑ j ∈ t, AlgComplexification.ofRealHom (c j • f j) := map_sum _ _ _
            _ = ∑ j ∈ t, (c j : ℂ) • b j := Finset.sum_congr rfl fun j _ ↦ by
                  rw [AlgComplexification.ofRealHom_apply, AlgComplexification.ofReal_smul, hf j]
        rwa [hmap] at hsum
      have h0 : (c i : ℂ) = 0 := linearIndependent_iff'.mp b.linearIndependent t (fun j ↦ c j)
        hc' i hi
      exact Complex.ofReal_eq_zero.mp h0
    have hspan : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
      intro x _
      have hx : AlgComplexification.ofReal x =
          ∑ i ∈ (b.repr (AlgComplexification.ofReal x)).support,
            b.repr (AlgComplexification.ofReal x) i • b i := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
          (b.linearCombination_repr (AlgComplexification.ofReal x)).symm
      have hre := congrArg AlgComplexification.re hx
      simp only [AlgComplexification.ofReal_re, AlgComplexification.sum_re,
        AlgComplexification.smul_re, hf, AlgComplexification.ofReal_im, smul_zero, sub_zero] at hre
      rw [hre]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    let bA : Module.Basis s ℝ A := Module.Basis.mk hli hspan
    refine EvolutionAlgebra.IsEvolutionAlgebra.of_basis bA fun i j hij ↦ ?_
    simp only [bA, Module.Basis.coe_mk]
    apply AlgComplexification.ofReal_injective
    rw [AlgComplexification.ofReal_mul, AlgComplexification.ofReal_zero, ← hf i, ← hf j]
    exact hb i j hij

/-- If a real algebra `A` is an evolution algebra, then its complexification `AlgComplexification A`
is a complex evolution algebra. -/
theorem isEvolutionAlgebra_complexification_of_real
    (hA : EvolutionAlgebra.IsEvolutionAlgebra ℝ A) :
    EvolutionAlgebra.IsEvolutionAlgebra ℂ (AlgComplexification A) :=
  (isEvolutionAlgebra_iff_complexification.mp hA).1

end RealComplexification

section RealCorollary

variable {ι A : Type*} [Fintype ι] [DecidableEq ι]
variable [NonUnitalNonAssocCommRing A] [Module ℝ A]
variable [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]

omit [DecidableEq ι] in
private lemma map_ofReal_congr (P M : Matrix ι ι ℝ) :
    (Pᵀ * M * P).map Complex.ofReal =
      (P.map Complex.ofReal)ᵀ * (M.map Complex.ofReal) * (P.map Complex.ofReal) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul]

/-- **Corollary ``**: a real commutative algebra `A` with finite basis `b` is an
evolution algebra if and only if its m-structure matrices (regarded as complex matrices) are
simultaneously diagonalizable via congruence by means of a real invertible matrix. -/
theorem isEvolutionAlgebra_real_iff_sdc_real_matrix (b : Module.Basis ι ℝ A) :
    EvolutionAlgebra.IsEvolutionAlgebra ℝ A ↔
      ∃ (P : (Matrix ι ι ℝ)ˣ) (d : ι → ι → ℂ), ∀ k,
        ((P : Matrix ι ι ℝ).map Complex.ofReal)ᵀ * (mStructMatrix b k).map Complex.ofReal *
          ((P : Matrix ι ι ℝ).map Complex.ofReal) = Matrix.diagonal (d k) := by
  rw [isEvolutionAlgebra_iff_sdc b, Matrix.isSimultaneouslyDiagonalizableByCongruence_iff]
  constructor
  · rintro ⟨P, d, hP⟩
    refine ⟨P, fun k i ↦ (d k i : ℂ), fun k ↦ ?_⟩
    rw [← map_ofReal_congr (P : Matrix ι ι ℝ) (mStructMatrix b k), ← mStructMatrices_apply b k,
      hP k]
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]
  · rintro ⟨P, d, hP⟩
    refine ⟨P, fun k i ↦ ((P : Matrix ι ι ℝ)ᵀ * mStructMatrix b k * (P : Matrix ι ι ℝ)) i i,
      fun k ↦ ?_⟩
    rw [mStructMatrices_apply]
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · rw [Matrix.diagonal_apply_ne _ hij]
      apply Complex.ofReal_injective
      have hent := congrFun (congrFun (hP k) i) j
      rw [← map_ofReal_congr (P : Matrix ι ι ℝ) (mStructMatrix b k)] at hent
      simpa [Matrix.diagonal_apply_ne _ hij] using hent

/-- There exist two real symmetric `2 × 2` matrices that are simultaneously diagonalizable via
congruence over `ℂ` but not over `ℝ` (Section 2, L434; Bustamante–Mellon–Velasco Example 16). -/
theorem exists_real_symm_sdc_complex_not_real :
    ∃ M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ j, (M j).IsSymm) ∧
      Matrix.IsSimultaneouslyDiagonalizableByCongruence
        (fun j ↦ (M j).map Complex.ofReal) ∧
      ¬Matrix.IsSimultaneouslyDiagonalizableByCongruence M := by
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun j ↦ if j = 0 then !![1, 0; 0, -1] else !![0, 1; 1, 0]
  have h := Matrix.isSimultaneouslyDiagonalizableByCongruence_complex_not_real_fin_two
  refine ⟨A, fun j ↦ ?_, h.1, h.2⟩
  fin_cases j <;> apply Matrix.IsSymm.ext <;> intro a b <;> fin_cases a <;> fin_cases b <;>
    simp [A]

end RealCorollary

/-! ### 2. Review of the complex SDC problem (Subsection 2.1) -/

section ReviewSDC

/-- **Proposition ``**: complex `n × n` matrices are simultaneously diagonalizable by
similarity (SDS) if and only if each is diagonalizable by similarity and they pairwise commute. -/
theorem sds_iff_diag_and_commute {ι n : Type*} [Fintype n] [DecidableEq n]
    (N : ι → Matrix n n ℂ) :
    Matrix.IsSimultaneouslyDiagonalizable N ↔
      (∀ j, (N j).IsDiagonalizable) ∧ ∀ i j, N i * N j = N j * N i :=
  Matrix.isSimultaneouslyDiagonalizable_iff_forall_isDiagonalizable_and_commute N

/-- **Remark ``**: pairwise commutativity of complex symmetric matrices does not
guarantee simultaneous diagonalizability by similarity unless each matrix is individually
diagonalizable. -/
theorem exists_commuting_symm_not_sds :
    ∃ N : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ j, (N j).IsSymm) ∧ (∀ i j, N i * N j = N j * N i) ∧
      ¬Matrix.IsSimultaneouslyDiagonalizable N :=
  ⟨fun _ ↦ !![2 * Complex.I, 2; 2, -2 * Complex.I],
    Matrix.not_isSimultaneouslyDiagonalizable_nilpotent_symm_fin_two_complex⟩

/-- **Theorem ``**: if complex symmetric matrices `M₁, …, M_m` have a full-rank linear
pencil `M(λ₀)` (rank `n`), then they are SDC if and only if `M(λ₀)⁻¹ M₁, …, M(λ₀)⁻¹ M_m` are SDS.
-/
theorem sdc_iff_sds_of_full_rank {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {M : ι → Matrix n n ℂ} (hSymm : ∀ j, (M j).IsSymm) {v₀ : ι → ℂ}
    (hrank : (Matrix.linearPencil M v₀).rank = Fintype.card n) :
    Matrix.IsSimultaneouslyDiagonalizableByCongruence M ↔
      Matrix.IsSimultaneouslyDiagonalizable (fun j ↦ (Matrix.linearPencil M v₀)⁻¹ * M j) :=
  Matrix.isSimultaneouslyDiagonalizableByCongruence_iff_sds_of_rank_eq hSymm hrank

/-- **Corollary ``**: if complex symmetric matrices `M₁, …, M_m` satisfy
`rank M(λ₀) = n`, then they are SDC if and only if `M(λ₀)⁻¹ M₁, …, M(λ₀)⁻¹ M_m` are each
diagonalizable by similarity and pairwise commute. -/
theorem sdc_iff_diag_commute_of_full_rank {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {M : ι → Matrix n n ℂ} (hSymm : ∀ j, (M j).IsSymm) {v₀ : ι → ℂ}
    (hrank : (Matrix.linearPencil M v₀).rank = Fintype.card n) :
    Matrix.IsSimultaneouslyDiagonalizableByCongruence M ↔
      (∀ j, ((Matrix.linearPencil M v₀)⁻¹ * M j).IsDiagonalizable) ∧
      ∀ i j, ((Matrix.linearPencil M v₀)⁻¹ * M i) * ((Matrix.linearPencil M v₀)⁻¹ * M j) =
        ((Matrix.linearPencil M v₀)⁻¹ * M j) * ((Matrix.linearPencil M v₀)⁻¹ * M i) :=
  Matrix.isSimultaneouslyDiagonalizableByCongruence_iff_diag_commute_of_rank_eq hSymm hrank

/-- Equivalence part of the rank-deficient SDC reduction: complex `n × n` matrices with maximum
pencil rank `r` are SDC if and only if their common kernel has dimension `n - r` and they are
simultaneously congruent to `D_j ⊕ 0_{n-r}` with `D_j` diagonal `r × r` (symmetry of each `M_j`
follows automatically from either side). -/
theorem sdc_iff_ker_and_padZeroBlock {ι : Type*} [Fintype ι] {n : ℕ}
    (M : ι → Matrix (Fin n) (Fin n) ℂ) :
    Matrix.IsSimultaneouslyDiagonalizableByCongruence M ↔
      Module.finrank ℂ ↥(⨅ j : ι, LinearMap.ker (M j).mulVecLin) = n - Matrix.maxPencilRank M ∧
      ∃ (P : (Matrix (Fin n) (Fin n) ℂ)ˣ)
        (D : ι → Matrix (Fin (Matrix.maxPencilRank M)) (Fin (Matrix.maxPencilRank M)) ℂ),
        (∀ j, (D j).IsDiag) ∧
        ∀ j, (P : Matrix (Fin n) (Fin n) ℂ)ᵀ * M j * (P : Matrix (Fin n) (Fin n) ℂ) =
          Matrix.padZeroBlock (Matrix.maxPencilRank_le_card_fin M) (D j) :=
  Matrix.isSimultaneouslyDiagonalizableByCongruence_iff_ker_and_padZeroBlock M

/-- **Theorem ``** ("Moreover" part): if `Pᵀ M_j P = D_j ⊕ 0_{n-r}` and
`rank M(λ₀) = r`, then the reduced `r × r` pencil `D(λ₀)` is nonsingular. -/
theorem isUnit_det_reduced_pencil_of_sdc {ι : Type*} [Fintype ι] {n r : ℕ} (hr : r ≤ n)
    {M : ι → Matrix (Fin n) (Fin n) ℂ} {P : (Matrix (Fin n) (Fin n) ℂ)ˣ}
    {D : ι → Matrix (Fin r) (Fin r) ℂ}
    (hP : ∀ j, (P : Matrix (Fin n) (Fin n) ℂ)ᵀ * M j * (P : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.padZeroBlock hr (D j))
    {v₀ : ι → ℂ} (hv₀ : (Matrix.linearPencil M v₀).rank = r) :
    IsUnit (Matrix.linearPencil D v₀).det :=
  Matrix.isUnit_det_linearPencil_of_padZeroBlock hr hP hv₀

end ReviewSDC

/-! ### 3. Checking when a complex algebra is an evolution algebra (Subsection 2.2) -/

section AnnihilatorLemma

variable {ι K A : Type*} [Fintype ι] [CommRing K]
variable [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]

/-- **Lemma ``** (membership form): an element of a commutative algebra with finite
basis `b` lies in `Ann(A)` if and only if its coordinate vector lies in `⋂_k ker M_k`. -/
theorem mem_annihilator_iff_mem_iInf_ker (b : Module.Basis ι K A) (x : A) :
    x ∈ NonAssocAlgebra.annihilator K A ↔
      (fun j ↦ b.repr x j) ∈ ⨅ k : ι, LinearMap.ker (mStructMatrix b k).mulVecLin := by
  classical
  rw [NonAssocAlgebra.mem_annihilator_iff, Submodule.mem_iInf]
  constructor
  · intro hx k
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext i
    have hmul : b i * x = 0 := (hx (b i)).2
    have hcoord := congrArg (fun z : A ↦ b.repr z k) hmul
    rw [repr_mul_eq_dotProduct_mulVec b (b i) x k, map_zero, Finsupp.zero_apply] at hcoord
    have hsingle : (fun r ↦ b.repr (b i) r) = Pi.single i (1 : K) := by
      ext r
      simp only [b.repr_self, Finsupp.single_apply, Pi.single_apply]
      by_cases h : i = r
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hsingle, single_dotProduct, one_mul] at hcoord
    exact hcoord
  · intro hker a
    have hax : a * x = 0 := by
      rw [mul_eq_sum_mStructMatrix b a x]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk : mStructMatrix b k *ᵥ (fun j ↦ b.repr x j) = 0 := by
        simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hker k
      rw [hk, dotProduct_zero, zero_smul]
    exact ⟨by rw [mul_comm]; exact hax, hax⟩

/-- **Lemma ``** (submodule equality): `Ann(A)` is the image of `⋂_k ker M_k` under
the coordinate isomorphism `b.equivFun.symm`. -/
theorem annihilator_eq_map_iInf_ker (b : Module.Basis ι K A) :
    NonAssocAlgebra.annihilator K A =
      (⨅ k : ι, LinearMap.ker (mStructMatrix b k).mulVecLin).map
        b.equivFun.symm.toLinearMap := by
  ext x
  rw [mem_annihilator_iff_mem_iInf_ker b x, Submodule.mem_map]
  constructor
  · intro hx
    exact ⟨fun j ↦ b.repr x j, hx, by simp⟩
  · rintro ⟨v, hv, rfl⟩
    have hrepr : (fun j ↦ b.repr (b.equivFun.symm v) j) = v := by
      ext j
      change b.equivFun (b.equivFun.symm v) j = v j
      exact congrFun (b.equivFun.apply_symm_apply v) j
    change (fun j ↦ b.repr (b.equivFun.symm v) j) ∈ _
    rwa [hrepr]

/-- Over a field `K`, the dimension of `Ann(A)` equals the dimension of `⋂_k ker M_k`. -/
theorem finrank_annihilator_eq_finrank_iInf_ker {F : Type*} [Field F] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (b : Module.Basis ι F A) :
    Module.finrank F ↥(NonAssocAlgebra.annihilator F A) =
      Module.finrank F ↥(⨅ k : ι, LinearMap.ker (mStructMatrix b k).mulVecLin) := by
  rw [annihilator_eq_map_iInf_ker b]
  exact LinearEquiv.finrank_map_eq b.equivFun.symm _

end AnnihilatorLemma

section ComplexCriteria

variable {ι A : Type*} [Fintype ι]
variable [NonUnitalNonAssocCommRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]

/-- Full-rank pencil criterion for a complex commutative algebra to be an evolution algebra: if a
vector `v₀` achieves full pencil rank `rank M(v₀) = n` (which automatically forces `Ann(A) = {0}`
and works without restricting `‖v₀‖ = 1`), then `A` is an evolution algebra if and only if each
`M(v₀)⁻¹ M_k` is diagonalizable by similarity and they pairwise commute. -/
theorem isEvolutionAlgebra_iff_of_full_rank_pencil [DecidableEq ι] (b : Module.Basis ι ℂ A)
    {v₀ : ι → ℂ} (hrank : (Matrix.linearPencil (mStructMatrices b) v₀).rank = Fintype.card ι) :
    EvolutionAlgebra.IsEvolutionAlgebra ℂ A ↔
      (∀ k, ((Matrix.linearPencil (mStructMatrices b) v₀)⁻¹ * mStructMatrix b k).IsDiagonalizable) ∧
      ∀ j k,
        ((Matrix.linearPencil (mStructMatrices b) v₀)⁻¹ * mStructMatrix b j) *
          ((Matrix.linearPencil (mStructMatrices b) v₀)⁻¹ * mStructMatrix b k) =
        ((Matrix.linearPencil (mStructMatrices b) v₀)⁻¹ * mStructMatrix b k) *
          ((Matrix.linearPencil (mStructMatrices b) v₀)⁻¹ * mStructMatrix b j) := by
  rw [isEvolutionAlgebra_iff_sdc b]
  have hsymm : ∀ k, (mStructMatrices b k).IsSymm := fun k ↦ by
    rw [mStructMatrices_apply]; exact mStructMatrix_isSymm b k
  simpa only [mStructMatrices_apply] using sdc_iff_diag_commute_of_full_rank hsymm hrank

/-- Rank-deficient obstruction for zero-annihilator algebras: if `Ann(A) = {0}` and the maximum
pencil rank of the m-structure matrices is strictly less than `n`, then `A` is not an evolution
algebra. -/
theorem not_isEvolutionAlgebra_of_annihilator_eq_bot_rank_lt (b : Module.Basis ι ℂ A)
    (hAnn : NonAssocAlgebra.annihilator ℂ A = ⊥)
    (hr : Matrix.maxPencilRank (mStructMatrices b) < Fintype.card ι) :
    ¬EvolutionAlgebra.IsEvolutionAlgebra ℂ A := by
  classical
  intro hA
  have hsdc : Matrix.IsSimultaneouslyDiagonalizableByCongruence (mStructMatrices b) :=
    (isEvolutionAlgebra_iff_sdc b).mp hA
  have hker : (⨅ k : ι, LinearMap.ker (mStructMatrices b k).mulVecLin) = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    have hv' : v ∈ ⨅ k : ι, LinearMap.ker (mStructMatrix b k).mulVecLin := by
      simpa only [mStructMatrices_apply] using hv
    have hx : b.equivFun.symm v ∈ NonAssocAlgebra.annihilator ℂ A := by
      rw [annihilator_eq_map_iInf_ker b]
      exact ⟨v, hv', rfl⟩
    rw [hAnn, Submodule.mem_bot] at hx
    rw [Submodule.mem_bot]
    exact b.equivFun.symm.injective (by simpa using hx)
  have hmax := Matrix.maxPencilRank_eq_of_sdc_of_iInf_ker_eq_bot hsdc hker
  omega

/-- **Corollary ``** (annihilator part): if some m-structure matrix `M_{i₀}` is
invertible, then `Ann(A) = {0}`. -/
theorem annihilator_eq_bot_of_isUnit_det_mStructMatrix [DecidableEq ι] (b : Module.Basis ι ℂ A)
    {i₀ : ι} (hdet : IsUnit (mStructMatrix b i₀).det) :
    NonAssocAlgebra.annihilator ℂ A = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hker := (mem_annihilator_iff_mem_iInf_ker b x).mp hx
  rw [Submodule.mem_iInf] at hker
  have hi₀ : mStructMatrix b i₀ *ᵥ (fun j ↦ b.repr x j) = 0 := by
    simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hker i₀
  have hcoord : (fun j ↦ b.repr x j) = 0 := by
    have hmul := congrArg ((mStructMatrix b i₀)⁻¹ *ᵥ ·) hi₀
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
    exact hmul
  rw [Submodule.mem_bot]
  exact b.repr.injective (Finsupp.ext fun j ↦ by simpa using congrFun hcoord j)

/-- **Corollary ``**: if some m-structure matrix `M_{i₀}` is invertible, then `A` is
an evolution algebra if and only if each `M_{i₀}⁻¹ M_k` is diagonalizable by similarity and they
pairwise commute. -/
theorem isEvolutionAlgebra_iff_of_isUnit_det_mStructMatrix [DecidableEq ι] (b : Module.Basis ι ℂ A)
    {i₀ : ι} (hdet : IsUnit (mStructMatrix b i₀).det) :
    EvolutionAlgebra.IsEvolutionAlgebra ℂ A ↔
      (∀ k, ((mStructMatrix b i₀)⁻¹ * mStructMatrix b k).IsDiagonalizable) ∧
      ∀ j k,
        ((mStructMatrix b i₀)⁻¹ * mStructMatrix b j) *
          ((mStructMatrix b i₀)⁻¹ * mStructMatrix b k) =
        ((mStructMatrix b i₀)⁻¹ * mStructMatrix b k) *
          ((mStructMatrix b i₀)⁻¹ * mStructMatrix b j) := by
  have hpen : Matrix.linearPencil (mStructMatrices b) (Pi.single i₀ (1 : ℂ)) =
      mStructMatrix b i₀ := by
    rw [Matrix.linearPencil_single (mStructMatrices b) i₀, mStructMatrices_apply]
  have hrank : (Matrix.linearPencil (mStructMatrices b) (Pi.single i₀ (1 : ℂ))).rank =
      Fintype.card ι := by
    rw [hpen]
    exact (rank_eq_card_iff_isUnit_det _).mpr hdet
  simpa only [hpen] using isEvolutionAlgebra_iff_of_full_rank_pencil b hrank

end ComplexCriteria

/-! ### 4. Nonzero annihilator: Theorem `` and Remark `` -/

section TopLeftBlock

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℂ A]

/-- The top-left `r × r` block of the `k`-th m-structure matrix of a basis `b` indexed by `Fin n`
(`r ≤ n`). -/
noncomputable def topLeftBlock {n r : ℕ} (b : Module.Basis (Fin n) ℂ A) (hr : r ≤ n) (k : Fin n) :
    Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j ↦ mStructMatrix b k (Fin.castLE hr i) (Fin.castLE hr j)

theorem topLeftBlock_def {n r : ℕ} (b : Module.Basis (Fin n) ℂ A) (hr : r ≤ n) (k : Fin n) :
    topLeftBlock b hr k =
      Matrix.of fun i j ↦ mStructMatrix b k (Fin.castLE hr i) (Fin.castLE hr j) := (rfl)

@[simp] theorem topLeftBlock_apply {n r : ℕ} (b : Module.Basis (Fin n) ℂ A) (hr : r ≤ n)
    (k : Fin n) (i j : Fin r) :
    topLeftBlock b hr k i j = mStructMatrix b k (Fin.castLE hr i) (Fin.castLE hr j) := (rfl)

/-- Every top-left block `topLeftBlock b hr k` of a commutative algebra is symmetric. -/
theorem topLeftBlock_isSymm {n r : ℕ} (b : Module.Basis (Fin n) ℂ A) (hr : r ≤ n) (k : Fin n) :
    (topLeftBlock b hr k).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ (mStructMatrix_isSymm b k).apply _ _

end TopLeftBlock

section NonzeroAnnihilator

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℂ A]
variable [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]

/-- Existence of a basis adapted to `Ann(A)`: for a finite-dimensional complex commutative algebra
`A` with `n = dim A` and `r = n - dim Ann(A)`, there exists a basis `b` of `A` indexed by `Fin n`
such that the last `n - r` basis vectors span `Ann(A)` (Section 2.2, L668–676). -/
theorem exists_basis_annihilator_block [FiniteDimensional ℂ A] :
    let n := Module.finrank ℂ A
    let r := n - Module.finrank ℂ ↥(NonAssocAlgebra.annihilator ℂ A)
    ∃ b : Module.Basis (Fin n) ℂ A,
      NonAssocAlgebra.annihilator ℂ A = Submodule.span ℂ {x | ∃ i : Fin n, r ≤ i.1 ∧ b i = x} := by
  classical
  intro n r
  set Ann : Submodule ℂ A := NonAssocAlgebra.annihilator ℂ A
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl Ann
  have hle : Module.finrank ℂ Ann ≤ n := Submodule.finrank_le Ann
  have hadd : Module.finrank ℂ Ann + Module.finrank ℂ W = n :=
    Submodule.finrank_add_eq_of_isCompl hW
  have hr_eq : r = n - Module.finrank ℂ Ann := rfl
  have hW_fin : Module.finrank ℂ W = r := by omega
  have hAnn_fin : Module.finrank ℂ Ann = n - r := by omega
  let bW : Module.Basis (Fin r) ℂ W :=
    (Module.finBasis ℂ W).reindex (finCongr hW_fin)
  let bAnn : Module.Basis (Fin (n - r)) ℂ Ann :=
    (Module.finBasis ℂ Ann).reindex (finCongr hAnn_fin)
  let eSum : (W × Ann) ≃ₗ[ℂ] A := Submodule.prodEquivOfIsCompl W Ann hW.symm
  let bProd : Module.Basis (Fin r ⊕ Fin (n - r)) ℂ A := (bW.prod bAnn).map eSum
  let eIdx : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (Nat.sub_le n _)))
  let b : Module.Basis (Fin n) ℂ A := bProd.reindex eIdx
  refine ⟨b, ?_⟩
  have hset : {x | ∃ i : Fin n, r ≤ i.1 ∧ b i = x} =
      Set.range (fun j : Fin (n - r) ↦ (bAnn j : A)) := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i.1 - r, by omega⟩, ?_⟩
      have he : eIdx (Sum.inr ⟨i.1 - r, by omega⟩) = i := by
        ext; simp [eIdx, Nat.add_sub_of_le hi]
      have hsym : eIdx.symm i = Sum.inr ⟨i.1 - r, by omega⟩ :=
        eIdx.injective (by rw [Equiv.apply_symm_apply, he])
      simp [b, bProd, eSum, hsym]
    · rintro ⟨j, rfl⟩
      refine ⟨eIdx (Sum.inr j), ?_, ?_⟩
      · simp [eIdx]
      · simp [b, bProd, eSum]
  rw [hset]
  have hmap : Submodule.span ℂ (Set.range (fun j : Fin (n - r) ↦ (bAnn j : A))) =
      (Submodule.span ℂ (Set.range bAnn)).map Ann.subtype := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  rw [hmap, bAnn.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- If `{b i | r ≤ i.1}` spans `Ann(A)`, then every m-structure matrix `M_k(b)` is zero outside its
top-left `r × r` block: `M_k(b) = topLeftBlock b hr k ⊕ 0_{n-r}`. -/
theorem mStructMatrix_eq_padZeroBlock_of_annihilator_span {n r : ℕ} (b : Module.Basis (Fin n) ℂ A)
    (hr : r ≤ n)
    (hAnn : NonAssocAlgebra.annihilator ℂ A =
      Submodule.span ℂ {x | ∃ i : Fin n, r ≤ i.1 ∧ b i = x})
    (k : Fin n) :
    mStructMatrix b k = Matrix.padZeroBlock hr (topLeftBlock b hr k) := by
  ext i j
  rw [Matrix.padZeroBlock_apply]
  split_ifs with hi hj
  · rfl
  · have hj_mem : b j ∈ NonAssocAlgebra.annihilator ℂ A := by
      rw [hAnn]; exact Submodule.subset_span ⟨j, Nat.le_of_not_lt hj, rfl⟩
    rw [mStructMatrix_apply, (NonAssocAlgebra.mem_annihilator_iff.mp hj_mem (b i)).2, map_zero,
      Finsupp.zero_apply]
  · have hi_mem : b i ∈ NonAssocAlgebra.annihilator ℂ A := by
      rw [hAnn]; exact Submodule.subset_span ⟨i, Nat.le_of_not_lt hi, rfl⟩
    rw [mStructMatrix_apply, (NonAssocAlgebra.mem_annihilator_iff.mp hi_mem (b j)).1, map_zero,
      Finsupp.zero_apply]

/-- When `{b i | r ≤ i.1}` spans `Ann(A)` and `M_k(b) = Mtilde k ⊕ 0_{n-r}`, the reduced `r × r`
matrices `Mtilde k` have trivial common kernel. -/
theorem iInf_ker_block_eq_bot {n r : ℕ} (b : Module.Basis (Fin n) ℂ A) (hr : r ≤ n)
    (hAnn : NonAssocAlgebra.annihilator ℂ A =
      Submodule.span ℂ {x | ∃ i : Fin n, r ≤ i.1 ∧ b i = x})
    {Mtilde : Fin n → Matrix (Fin r) (Fin r) ℂ}
    (hblock : ∀ k, mStructMatrix b k = Matrix.padZeroBlock hr (Mtilde k)) :
    (⨅ k : Fin n, LinearMap.ker (Mtilde k).mulVecLin) = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  let w : Fin n → ℂ := fun i ↦ if hi : i.1 < r then v ⟨i.1, hi⟩ else 0
  have hw_ker : w ∈ ⨅ k : Fin n, LinearMap.ker (mStructMatrix b k).mulVecLin := by
    rw [Submodule.mem_iInf]
    intro k
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hblock k]
    ext a
    simp only [Matrix.mulVec, dotProduct, Matrix.padZeroBlock_apply, Pi.zero_apply]
    by_cases ha : a.1 < r
    · rw [Submodule.mem_iInf] at hv
      have hk : Mtilde k *ᵥ v = 0 := by
        simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hv k
      have hka := congrFun hk ⟨a.1, ha⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hka
      calc
        ∑ j : Fin n, (if h : a.1 < r then if hj : j.1 < r then
            Mtilde k ⟨a.1, h⟩ ⟨j.1, hj⟩ else 0 else 0) * w j
            = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < r),
                (if h : a.1 < r then if hj : j.1 < r then
                  Mtilde k ⟨a.1, h⟩ ⟨j.1, hj⟩ else 0 else 0) * w j := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.1 < r)]
              have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬j.1 < r),
                  (if h : a.1 < r then if hj : j.1 < r then
                    Mtilde k ⟨a.1, h⟩ ⟨j.1, hj⟩ else 0 else 0) * w j = 0 := by
                refine Finset.sum_eq_zero fun j hj ↦ ?_
                have hnj : ¬j.1 < r := (Finset.mem_filter.mp hj).2
                simp [ha, hnj]
              rw [hzero, add_zero]
        _ = ∑ j : Fin r, Mtilde k ⟨a.1, ha⟩ j * v j := by
              refine Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
                (fun _ _ ↦ Finset.mem_univ _)
                (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
                (fun j _ ↦ ⟨Fin.castLE hr j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
                (fun j hj ↦ ?_)
              have hj' : j.1 < r := (Finset.mem_filter.mp hj).2
              simp [w, ha, hj']
        _ = 0 := hka
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [ha]
  have hx_ann : b.equivFun.symm w ∈ NonAssocAlgebra.annihilator ℂ A := by
    rw [annihilator_eq_map_iInf_ker b]
    exact ⟨w, hw_ker, rfl⟩
  rw [hAnn] at hx_ann
  have hcoord_zero : ∀ y ∈ Submodule.span ℂ {x | ∃ i : Fin n, r ≤ i.1 ∧ b i = x}, ∀ i : Fin r,
      b.repr y (Fin.castLE hr i) = 0 := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨j, hj, rfl⟩ i
      have hne : j ≠ Fin.castLE hr i := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [b.repr_self, hne]
    · intro i; simp
    · intro y₁ y₂ _ _ h₁ h₂ i; simp [h₁ i, h₂ i]
    · intro c y₁ _ h₁ i; simp [h₁ i]
  ext i
  have hi := hcoord_zero (b.equivFun.symm w) hx_ann i
  have hwi : b.repr (b.equivFun.symm w) (Fin.castLE hr i) = v i := by
    have h1 : b.equivFun (b.equivFun.symm w) (Fin.castLE hr i) = w (Fin.castLE hr i) :=
      congrFun (b.equivFun.apply_symm_apply w) (Fin.castLE hr i)
    simpa [w, i.2] using h1
  rwa [hwi] at hi

/-- **Theorem ``** (SDC block-reduction form, used also in Remark ``):
when `{b i | r ≤ i.1}` spans `Ann(A)` and `M_k(b) = Mtilde k ⊕ 0_{n-r}`, `A` is an evolution
algebra if and only if the `n` symmetric `r × r` matrices `Mtilde 0, …, Mtilde (n-1)` are SDC. -/
theorem isEvolutionAlgebra_iff_sdc_block {n r : ℕ} (b : Module.Basis (Fin n) ℂ A) (hr : r ≤ n)
    (hAnn : NonAssocAlgebra.annihilator ℂ A =
      Submodule.span ℂ {x | ∃ i : Fin n, r ≤ i.1 ∧ b i = x})
    {Mtilde : Fin n → Matrix (Fin r) (Fin r) ℂ}
    (hblock : ∀ k, mStructMatrix b k = Matrix.padZeroBlock hr (Mtilde k)) :
    EvolutionAlgebra.IsEvolutionAlgebra ℂ A ↔
      Matrix.IsSimultaneouslyDiagonalizableByCongruence Mtilde := by
  rw [isEvolutionAlgebra_iff_sdc b]
  have hfun : mStructMatrices b = fun k ↦ Matrix.padZeroBlock hr (Mtilde k) :=
    funext fun k ↦ by rw [mStructMatrices_apply, hblock k]
  rw [hfun]
  exact Matrix.isSimultaneouslyDiagonalizableByCongruence_padZeroBlock_iff hr
    (iInf_ker_block_eq_bot b hr hAnn hblock)

/-- **Theorem ``**: let `A` be a commutative complex algebra with `Ann(A) ≠ {0}` and
basis `b = {e₁, …, e_r, e_{r+1}, …, e_n}` where `{e_{r+1}, …, e_n}` spans `Ann(A)` and
`M_k(b) = Mtilde k ⊕ 0_{n-r}` with `Mtilde k` symmetric `r × r`. Then `A` is an evolution algebra
if and only if there exists a unit vector `λ₀` (`‖λ₀‖ = 1`) such that `Mtilde(λ₀)` is invertible,
each `Mtilde(λ₀)⁻¹ Mtilde k` is diagonalizable by similarity, and they pairwise commute. -/
theorem isEvolutionAlgebra_iff_of_annihilator_block {n r : ℕ} (b : Module.Basis (Fin n) ℂ A)
    (hr : r ≤ n) (hAnn_ne : NonAssocAlgebra.annihilator ℂ A ≠ ⊥)
    (hAnn : NonAssocAlgebra.annihilator ℂ A =
      Submodule.span ℂ {x | ∃ i : Fin n, r ≤ i.1 ∧ b i = x})
    {Mtilde : Fin n → Matrix (Fin r) (Fin r) ℂ}
    (hblock : ∀ k, mStructMatrix b k = Matrix.padZeroBlock hr (Mtilde k)) :
    EvolutionAlgebra.IsEvolutionAlgebra ℂ A ↔
      ∃ v₀ : EuclideanSpace ℂ (Fin n), ‖v₀‖ = 1 ∧
        IsUnit (Matrix.linearPencil Mtilde v₀.ofLp).det ∧
        (∀ k, ((Matrix.linearPencil Mtilde v₀.ofLp)⁻¹ * Mtilde k).IsDiagonalizable) ∧
        ∀ j k,
          ((Matrix.linearPencil Mtilde v₀.ofLp)⁻¹ * Mtilde j) *
            ((Matrix.linearPencil Mtilde v₀.ofLp)⁻¹ * Mtilde k) =
          ((Matrix.linearPencil Mtilde v₀.ofLp)⁻¹ * Mtilde k) *
            ((Matrix.linearPencil Mtilde v₀.ofLp)⁻¹ * Mtilde j) := by
  have hSymm : ∀ k, (Mtilde k).IsSymm := fun k ↦ by
    apply Matrix.IsSymm.ext
    intro i j
    have hs := (mStructMatrix_isSymm b k).apply (Fin.castLE hr i) (Fin.castLE hr j)
    rw [hblock k, Matrix.padZeroBlock_apply, Matrix.padZeroBlock_apply] at hs
    simpa [i.2, j.2] using hs
  have hker : (⨅ k : Fin n, LinearMap.ker (Mtilde k).mulVecLin) = ⊥ :=
    iInf_ker_block_eq_bot b hr hAnn hblock
  have hpos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    apply hAnn_ne
    rw [eq_bot_iff]
    intro x _
    rw [Submodule.mem_bot]
    exact b.repr.injective (Finsupp.ext fun i ↦ Fin.elim0 i)
  have : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
  rw [isEvolutionAlgebra_iff_sdc_block b hr hAnn hblock]
  constructor
  · intro hsdc
    have hmax : Matrix.maxPencilRank Mtilde = r := by
      simpa using Matrix.maxPencilRank_eq_of_sdc_of_iInf_ker_eq_bot hsdc hker
    obtain ⟨v₀, hnorm, hrank⟩ :=
      Matrix.exists_unit_euclideanSpace_rank_linearPencil_eq_maxPencilRank Mtilde
    rw [hmax] at hrank
    have hdet : IsUnit (Matrix.linearPencil Mtilde v₀.ofLp).det :=
      (rank_eq_card_iff_isUnit_det _).mp (by simpa using hrank)
    have hcond :=
      (Matrix.isSimultaneouslyDiagonalizableByCongruence_iff_diag_commute_of_isUnit_det
        hSymm hdet).mp hsdc
    exact ⟨v₀, hnorm, hdet, hcond.1, hcond.2⟩
  · rintro ⟨v₀, _, hdet, hdiag, hcomm⟩
    exact (Matrix.isSimultaneouslyDiagonalizableByCongruence_iff_diag_commute_of_isUnit_det
      hSymm hdet).mpr ⟨hdiag, hcomm⟩

/-- **Remark ``** (necessity): if `A` is an evolution algebra, then its annihilator
quotient `A / Ann(A)` is an evolution algebra. -/
theorem isEvolutionAlgebra_annihilatorQuotient_of_isEvolutionAlgebra
    (hA : EvolutionAlgebra.IsEvolutionAlgebra ℂ A) :
    EvolutionAlgebra.IsEvolutionAlgebra ℂ (AnnihilatorQuotient ℂ A) :=
  isEvolutionAlgebra_idealQuotient (annihilator_isTwoSidedIdealSubmodule ℂ A) hA

private lemma repr_sum_smul_fin {m : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis (Fin m) ℂ M) (c : Fin m → ℂ) (k : Fin m) :
    b.repr (∑ i : Fin m, c i • b i) k = c k := by
  change Finsupp.applyAddHom k (b.repr (∑ i : Fin m, c i • b i)) = c k
  rw [map_sum, map_sum, Finset.sum_eq_single k]
  · simp [Finsupp.applyAddHom_apply, b.repr_self]
  · intro i _ hik; simp [Finsupp.applyAddHom_apply, b.repr_self, hik]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- Basis `{e₁ + Ann(A), …, e_r + Ann(A)}` of `A / Ann(A)` induced by an annihilator-adapted basis
`b = {e₁, …, e_r, e_{r+1}, …, e_n}` of `A` (Remark ``). -/
noncomputable def annihilatorQuotientBasis {n r : ℕ} (b : Module.Basis (Fin n) ℂ A) (hr : r ≤ n)
    (hAnn : NonAssocAlgebra.annihilator ℂ A =
      Submodule.span ℂ {x | ∃ i : Fin n, r ≤ i.1 ∧ b i = x}) :
    Module.Basis (Fin r) ℂ (AnnihilatorQuotient ℂ A) := by
  let q : A →ₙₐ[ℂ] AnnihilatorQuotient ℂ A :=
    IdealQuotient.mk (NonAssocAlgebra.annihilator ℂ A) (annihilator_isTwoSidedIdealSubmodule ℂ A)
  have hli : LinearIndependent ℂ (fun i : Fin r ↦ q (b (Fin.castLE hr i))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hq0 : q (∑ j : Fin r, c j • b (Fin.castLE hr j)) = 0 := by
      simpa [map_sum, map_smul] using hc
    have hmem : (∑ j : Fin r, c j • b (Fin.castLE hr j)) ∈ NonAssocAlgebra.annihilator ℂ A :=
      (IdealQuotient.mk_eq_zero_iff _ _ _).mp hq0
    rw [hAnn] at hmem
    have hzero : ∀ y ∈ Submodule.span ℂ {x | ∃ k : Fin n, r ≤ k.1 ∧ b k = x},
        b.repr y (Fin.castLE hr i) = 0 := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨k, hk, rfl⟩
        have hne : k ≠ Fin.castLE hr i := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp [b.repr_self, hne]
      · simp
      · intro y₁ y₂ _ _ h₁ h₂; simp [h₁, h₂]
      · intro s y₁ _ h₁; simp [h₁]
    have hcoord := hzero _ hmem
    change Finsupp.applyAddHom (Fin.castLE hr i)
      (b.repr (∑ j : Fin r, c j • b (Fin.castLE hr j))) = 0 at hcoord
    rw [map_sum, map_sum, Finset.sum_eq_single i] at hcoord
    · simpa [Finsupp.applyAddHom_apply, b.repr_self] using hcoord
    · intro j _ hji
      have hne : Fin.castLE hr j ≠ Fin.castLE hr i :=
        fun h ↦ hji (Fin.ext (by simpa using congrArg Fin.val h))
      simp [Finsupp.applyAddHom_apply, b.repr_self, hne]
    · intro hi'; exact absurd (Finset.mem_univ i) hi'
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range fun i : Fin r ↦ q (b (Fin.castLE hr i))) := by
    intro y _
    refine IdealQuotient.inductionOn _ _ y fun x ↦ ?_
    have hx : x = ∑ k : Fin n, b.repr x k • b k := (b.sum_repr x).symm
    rw [hx, map_sum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [map_smul]
    by_cases hk : k.1 < r
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k.1, hk⟩, rfl⟩)
    · have hmem : b k ∈ NonAssocAlgebra.annihilator ℂ A := by
        rw [hAnn]; exact Submodule.subset_span ⟨k, Nat.le_of_not_lt hk, rfl⟩
      rw [(IdealQuotient.mk_eq_zero_iff _ _ _).mpr hmem, smul_zero]
      exact Submodule.zero_mem _
  exact Module.Basis.mk hli hspan

@[simp] theorem annihilatorQuotientBasis_apply {n r : ℕ} (b : Module.Basis (Fin n) ℂ A)
    (hr : r ≤ n)
    (hAnn : NonAssocAlgebra.annihilator ℂ A =
      Submodule.span ℂ {x | ∃ i : Fin n, r ≤ i.1 ∧ b i = x})
    (i : Fin r) :
    annihilatorQuotientBasis b hr hAnn i =
      IdealQuotient.mk (NonAssocAlgebra.annihilator ℂ A)
        (annihilator_isTwoSidedIdealSubmodule ℂ A) (b (Fin.castLE hr i)) := by
  simp [annihilatorQuotientBasis]

/-- **Remark ``** (quotient m-structure matrices): with respect to
`annihilatorQuotientBasis b hr hAnn`, the m-structure matrices of `A / Ann(A)` are precisely the
first `r` reduced blocks `Mtilde 0, …, Mtilde (r - 1)`. -/
theorem mStructMatrix_annihilatorQuotientBasis {n r : ℕ} (b : Module.Basis (Fin n) ℂ A)
    (hr : r ≤ n)
    (hAnn : NonAssocAlgebra.annihilator ℂ A =
      Submodule.span ℂ {x | ∃ i : Fin n, r ≤ i.1 ∧ b i = x})
    {Mtilde : Fin n → Matrix (Fin r) (Fin r) ℂ}
    (hblock : ∀ k, mStructMatrix b k = Matrix.padZeroBlock hr (Mtilde k)) (k : Fin r) :
    mStructMatrix (annihilatorQuotientBasis b hr hAnn) k = Mtilde (Fin.castLE hr k) := by
  let q : A →ₙₐ[ℂ] AnnihilatorQuotient ℂ A :=
    IdealQuotient.mk (NonAssocAlgebra.annihilator ℂ A) (annihilator_isTwoSidedIdealSubmodule ℂ A)
  let bq := annihilatorQuotientBasis b hr hAnn
  ext i j
  have hprod : bq i * bq j = ∑ l : Fin r, Mtilde (Fin.castLE hr l) i j • bq l := by
    have hmul : bq i * bq j = q (b (Fin.castLE hr i) * b (Fin.castLE hr j)) := by
      simp [bq, q]
    rw [hmul, ← b.sum_repr (b (Fin.castLE hr i) * b (Fin.castLE hr j)), map_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin n ↦ l.1 < r)]
    have htail : ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ ¬l.1 < r),
        q (b.repr (b (Fin.castLE hr i) * b (Fin.castLE hr j)) l • b l) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hnl : ¬l.1 < r := (Finset.mem_filter.mp hl).2
      have hmem : b l ∈ NonAssocAlgebra.annihilator ℂ A := by
        rw [hAnn]; exact Submodule.subset_span ⟨l, Nat.le_of_not_lt hnl, rfl⟩
      rw [map_smul, (IdealQuotient.mk_eq_zero_iff _ _ _).mpr hmem, smul_zero]
    rw [htail, add_zero]
    refine Finset.sum_bij (fun l hl ↦ ⟨l.1, (Finset.mem_filter.mp hl).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun l₁ _ l₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun l _ ↦ ⟨Fin.castLE hr l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩, rfl⟩)
      (fun l hl ↦ ?_)
    have hl' : l.1 < r := (Finset.mem_filter.mp hl).2
    have hcoeff : b.repr (b (Fin.castLE hr i) * b (Fin.castLE hr j)) l = Mtilde l i j := by
      have h := congrFun (congrFun (hblock l) (Fin.castLE hr i)) (Fin.castLE hr j)
      rw [mStructMatrix_apply, Matrix.padZeroBlock_apply] at h
      simpa [i.2, j.2] using h
    have hl_eq : Fin.castLE hr ⟨l.1, hl'⟩ = l := Fin.ext rfl
    rw [map_smul, hcoeff, show bq ⟨l.1, hl'⟩ = q (b (Fin.castLE hr ⟨l.1, hl'⟩)) from
      annihilatorQuotientBasis_apply b hr hAnn ⟨l.1, hl'⟩, hl_eq]
  rw [mStructMatrix_apply, hprod, repr_sum_smul_fin]

/-- **Remark ``** (quotient SDC criterion): `A / Ann(A)` is an evolution algebra if
and only if the first `r` reduced blocks `Mtilde 0, …, Mtilde (r - 1)` are SDC. -/
theorem isEvolutionAlgebra_annihilatorQuotient_iff_sdc_first {n r : ℕ}
    (b : Module.Basis (Fin n) ℂ A) (hr : r ≤ n)
    (hAnn : NonAssocAlgebra.annihilator ℂ A =
      Submodule.span ℂ {x | ∃ i : Fin n, r ≤ i.1 ∧ b i = x})
    {Mtilde : Fin n → Matrix (Fin r) (Fin r) ℂ}
    (hblock : ∀ k, mStructMatrix b k = Matrix.padZeroBlock hr (Mtilde k)) :
    EvolutionAlgebra.IsEvolutionAlgebra ℂ (AnnihilatorQuotient ℂ A) ↔
      Matrix.IsSimultaneouslyDiagonalizableByCongruence
        (fun k : Fin r ↦ Mtilde (Fin.castLE hr k)) := by
  rw [isEvolutionAlgebra_iff_sdc (annihilatorQuotientBasis b hr hAnn)]
  have hfun : mStructMatrices (annihilatorQuotientBasis b hr hAnn) =
      fun k : Fin r ↦ Mtilde (Fin.castLE hr k) :=
    funext fun k ↦ by
      rw [mStructMatrices_apply]
      exact mStructMatrix_annihilatorQuotientBasis b hr hAnn hblock k
  rw [hfun]

end NonzeroAnnihilator

end Papers.arxiv_2102_04493
