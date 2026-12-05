module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naomichi Hatano, "What is the resonant
   state in open quantum systems?", arXiv:2106.15068 (v1), https://arxiv.org/abs/2106.15068,
   DOI: https://doi.org/10.1088/1742-6596/2038/1/012013. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Biorthogonal Eigenstates, Probability Norm, and Exceptional Points

Formalization of Section 3.3 of Hatano (`arXiv:2106.15068v1`):

1. **Biorthogonality and resolution of the identity**: distinct-eigenvalue biorthogonality
   between right eigenstates of `J` and left eigenstates of `J†` (in operator, linear-map, and
   matrix settings), biorthonormal pairs, linear independence, resolution of the identity via
   rank-one operators, and the Hermitian self-adjoint reduction
   (`selfAdjoint_leftEigenstate_of_right`).
2. **Biorthogonal expansion and probability norm**: uniqueness of right-eigenstate expansion
   coefficients, the dual bra state `biorthogonalDualState`, the biorthogonal probability norm
   `⟪g, f⟫_ℂ = ∑ n, ‖f_n‖ ^ 2`, and its coincidence with `‖f‖ ^ 2` for orthonormal bases.
3. **Explicit `2 × 2` non-Hermitian witness**: a non-Hermitian upper-triangular operator on
   `EuclideanSpace ℂ (Fin 2)` with explicit biorthonormal eigenstates, `g ≠ f`, and
   `⟪f, f⟫_ℂ = 5 ≠ 2 = ⟪g, f⟫_ℂ`.
4. **Exceptional-point obstruction**: collinearity of eigenvectors of a `2 × 2` Jordan block,
   mutual orthogonality of left and right eigenvectors, and nonexistence of an eigenbasis or
   biorthonormal resolution of the identity.

## Source correspondence

Formalizes Section 3.3, Eqs. `(55)`–`(60)` (``, ``), of Naomichi Hatano,
*"What is the resonant state in open quantum systems?"*, `arXiv:2106.15068v1`
(`hatano_updated.tex`).

## Formalization Notes

None.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_15068

open Matrix Module
open scoped InnerProductSpace ComplexConjugate

section Biorthogonality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Biorthogonality of right and left eigenstates for an adjoint pair `(J, J')` on an arbitrary
complex inner product space when their eigenvalues `E` and `E'` are distinct. -/
theorem biorthogonal_inner_eq_zero_of_isAdjoint {J J' : H →ₗ[ℂ] H}
    (hAdj : ∀ x y : H, ⟪J' x, y⟫_ℂ = ⟪x, J y⟫_ℂ) {ψ φ : H} {E E' : ℂ}
    (hψ : J ψ = E • ψ) (hφ : J' φ = star E' • φ) (hne : E ≠ E') :
    ⟪φ, ψ⟫_ℂ = 0 := by
  have h1 : E * ⟪φ, ψ⟫_ℂ = ⟪φ, J ψ⟫_ℂ := by
    rw [hψ, inner_smul_right]
  have h2 : ⟪J' φ, ψ⟫_ℂ = E' * ⟪φ, ψ⟫_ℂ := by
    rw [hφ, inner_smul_left, starRingEnd_apply, star_star]
  have hdiff : (E - E') * ⟪φ, ψ⟫_ℂ = 0 := by
    calc
      (E - E') * ⟪φ, ψ⟫_ℂ = E * ⟪φ, ψ⟫_ℂ - E' * ⟪φ, ψ⟫_ℂ := sub_mul E E' ⟪φ, ψ⟫_ℂ
      _ = ⟪φ, J ψ⟫_ℂ - ⟪J' φ, ψ⟫_ℂ := by rw [h1, h2]
      _ = 0 := by rw [hAdj φ ψ, sub_self]
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)

/-- Biorthogonality of right eigenstates of a bounded operator `J : H →L[ℂ] H` and left
eigenstates of `J†` on a complex Hilbert space for distinct eigenvalues `E ≠ E'`. -/
theorem biorthogonal_inner_eq_zero [CompleteSpace H] (J : H →L[ℂ] H) {ψ φ : H} {E E' : ℂ}
    (hψ : J ψ = E • ψ) (hφ : J.adjoint φ = star E' • φ) (hne : E ≠ E') :
    ⟪φ, ψ⟫_ℂ = 0 :=
  biorthogonal_inner_eq_zero_of_isAdjoint (J := J.toLinearMap) (J' := J.adjoint.toLinearMap)
    (fun x y ↦ J.adjoint_inner_left y x) hψ hφ hne

/-- Finite-dimensional linear-map version of biorthogonality for `LinearMap.adjoint`. -/
theorem biorthogonal_inner_eq_zero_linearMap [FiniteDimensional ℂ H] (J : H →ₗ[ℂ] H)
    {ψ φ : H} {E E' : ℂ} (hψ : J ψ = E • ψ) (hφ : J.adjoint φ = star E' • φ) (hne : E ≠ E') :
    ⟪φ, ψ⟫_ℂ = 0 :=
  biorthogonal_inner_eq_zero_of_isAdjoint (J := J) (J' := J.adjoint)
    (fun x y ↦ J.adjoint_inner_left y x) hψ hφ hne

/-- Matrix version of biorthogonality for right eigenvectors of `J` and left-adjoint
eigenvectors of `Jᴴ` with distinct eigenvalues `E ≠ E'`. -/
theorem biorthogonal_dotProduct_eq_zero {n : Type*} [Fintype n] (J : Matrix n n ℂ)
    {ψ φ : n → ℂ} {E E' : ℂ} (hψ : J *ᵥ ψ = E • ψ) (hφ : Jᴴ *ᵥ φ = star E' • φ)
    (hne : E ≠ E') :
    star φ ⬝ᵥ ψ = 0 := by
  have h1 : E * (star φ ⬝ᵥ ψ) = star φ ⬝ᵥ (J *ᵥ ψ) := by
    rw [hψ, dotProduct_smul, smul_eq_mul]
  have h2 : star (Jᴴ *ᵥ φ) ⬝ᵥ ψ = E' * (star φ ⬝ᵥ ψ) := by
    rw [hφ, star_smul, star_star, smul_dotProduct, smul_eq_mul]
  have hadj : star (Jᴴ *ᵥ φ) ⬝ᵥ ψ = star φ ⬝ᵥ (J *ᵥ ψ) := by
    simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul',
      conjTranspose_apply, star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hdiff : (E - E') * (star φ ⬝ᵥ ψ) = 0 := by
    calc
      (E - E') * (star φ ⬝ᵥ ψ) = E * (star φ ⬝ᵥ ψ) - E' * (star φ ⬝ᵥ ψ) :=
        sub_mul E E' _
      _ = star φ ⬝ᵥ (J *ᵥ ψ) - star (Jᴴ *ᵥ φ) ⬝ᵥ ψ := by rw [h1, h2]
      _ = 0 := by rw [hadj, sub_self]
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)

/-- Matrix row-eigenvector version of biorthogonality for `φ ᵥ* J = E' • φ` and
`J *ᵥ ψ = E • ψ` with `E ≠ E'`. -/
theorem biorthogonal_vecMul_dotProduct_eq_zero {n : Type*} [Fintype n] (J : Matrix n n ℂ)
    {ψ φ : n → ℂ} {E E' : ℂ} (hψ : J *ᵥ ψ = E • ψ) (hφ : φ ᵥ* J = E' • φ)
    (hne : E ≠ E') :
    φ ⬝ᵥ ψ = 0 := by
  have h1 : E * (φ ⬝ᵥ ψ) = φ ⬝ᵥ (J *ᵥ ψ) := by
    rw [hψ, dotProduct_smul, smul_eq_mul]
  have h2 : (φ ᵥ* J) ⬝ᵥ ψ = E' * (φ ⬝ᵥ ψ) := by
    rw [hφ, smul_dotProduct, smul_eq_mul]
  have hdiff : (E - E') * (φ ⬝ᵥ ψ) = 0 := by
    calc
      (E - E') * (φ ⬝ᵥ ψ) = E * (φ ⬝ᵥ ψ) - E' * (φ ⬝ᵥ ψ) := sub_mul E E' _
      _ = φ ⬝ᵥ (J *ᵥ ψ) - (φ ᵥ* J) ⬝ᵥ ψ := by rw [h1, h2]
      _ = 0 := by rw [dotProduct_mulVec, sub_self]
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)

/-- Eigenvalues of a self-adjoint bounded operator on nonzero eigenvectors are real. -/
theorem selfAdjoint_eigenvalue_star_eq [CompleteSpace H] {J : H →L[ℂ] H}
    (hJ : IsSelfAdjoint J) {ψ : H} {E : ℂ} (hψ : J ψ = E • ψ) (hψ0 : ψ ≠ 0) :
    star E = E := by
  have hinner : E * ⟪ψ, ψ⟫_ℂ = star E * ⟪ψ, ψ⟫_ℂ := by
    calc
      E * ⟪ψ, ψ⟫_ℂ = ⟪ψ, E • ψ⟫_ℂ := by rw [inner_smul_right]
      _ = ⟪ψ, J ψ⟫_ℂ := by rw [hψ]
      _ = ⟪J.adjoint ψ, ψ⟫_ℂ := by rw [J.adjoint_inner_left]
      _ = ⟪J ψ, ψ⟫_ℂ := by rw [hJ.adjoint_eq]
      _ = star E * ⟪ψ, ψ⟫_ℂ := by rw [hψ, inner_smul_left, starRingEnd_apply]
  have hne : ⟪ψ, ψ⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hψ0
  exact (mul_right_cancel₀ hne hinner).symm

/-- For a self-adjoint operator, every nonzero right eigenstate is also a left eigenstate
with the same ket vector (`|φ_n⟩ = |ψ_n⟩`). -/
theorem selfAdjoint_leftEigenstate_of_right [CompleteSpace H] {J : H →L[ℂ] H}
    (hJ : IsSelfAdjoint J) {ψ : H} {E : ℂ} (hψ : J ψ = E • ψ) (hψ0 : ψ ≠ 0) :
    J.adjoint ψ = star E • ψ := by
  rw [hJ.adjoint_eq, selfAdjoint_eigenvalue_star_eq hJ hψ hψ0, hψ]

end Biorthogonality

section BiorthonormalSystem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A pair of families `(φ, ψ)` is biorthonormal if `⟪φ i, ψ j⟫_ℂ = δ_{ij}`. -/
def IsBiorthonormalPair {ι : Type*} [DecidableEq ι] (φ ψ : ι → H) : Prop :=
  ∀ i j, ⟪φ i, ψ j⟫_ℂ = if i = j then 1 else 0

/-- Definitional characterization of `IsBiorthonormalPair`. -/
theorem isBiorthonormalPair_def {ι : Type*} [DecidableEq ι] (φ ψ : ι → H) :
    IsBiorthonormalPair φ ψ ↔ ∀ i j, ⟪φ i, ψ j⟫_ℂ = if i = j then 1 else 0 := by
  rfl

/-- Simp characterization of `IsBiorthonormalPair`. -/
@[simp]
theorem isBiorthonormalPair_iff {ι : Type*} [DecidableEq ι] (φ ψ : ι → H) :
    IsBiorthonormalPair φ ψ ↔ ∀ i j, ⟪φ i, ψ j⟫_ℂ = if i = j then 1 else 0 := by
  rfl

/-- Diagonal normalization of a biorthonormal pair. -/
theorem isBiorthonormalPair_inner_self {ι : Type*} [DecidableEq ι] {φ ψ : ι → H}
    (h : IsBiorthonormalPair φ ψ) (i : ι) : ⟪φ i, ψ i⟫_ℂ = 1 := by
  simpa using (isBiorthonormalPair_iff φ ψ).mp h i i

/-- Off-diagonal orthogonality of a biorthonormal pair. -/
theorem isBiorthonormalPair_inner_ne {ι : Type*} [DecidableEq ι] {φ ψ : ι → H}
    (h : IsBiorthonormalPair φ ψ) {i j : ι} (hij : i ≠ j) : ⟪φ i, ψ j⟫_ℂ = 0 := by
  simpa [hij] using (isBiorthonormalPair_iff φ ψ).mp h i j

/-- Symmetry of biorthonormality under swapping left and right families. -/
theorem isBiorthonormalPair_symm {ι : Type*} [DecidableEq ι] {φ ψ : ι → H}
    (h : IsBiorthonormalPair φ ψ) : IsBiorthonormalPair ψ φ := by
  rw [isBiorthonormalPair_iff] at h ⊢
  intro i j
  rw [← inner_conj_symm, h j i]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, Ne.symm hij]

/-- A single family `b` is biorthonormal with itself if and only if it is orthonormal. -/
theorem isBiorthonormalPair_self_iff_orthonormal {ι : Type*} [DecidableEq ι] (b : ι → H) :
    IsBiorthonormalPair b b ↔ Orthonormal ℂ b := by
  rw [isBiorthonormalPair_iff, orthonormal_iff_ite]

/-- Every `OrthonormalBasis` forms a biorthonormal pair with itself. -/
theorem orthonormalBasis_isBiorthonormalPair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) : IsBiorthonormalPair b b :=
  (isBiorthonormalPair_self_iff_orthonormal b).mpr b.orthonormal

/-- A pair of families `(φ, ψ)` satisfies the biorthogonal resolution of the identity if
`∑ i, ⟪φ i, f⟫_ℂ • ψ i = f` for every `f : H`. -/
def HasBiorthogonalResolution {ι : Type*} [Fintype ι] (φ ψ : ι → H) : Prop :=
  ∀ f : H, (∑ i, ⟪φ i, f⟫_ℂ • ψ i) = f

/-- Definitional characterization of `HasBiorthogonalResolution`. -/
theorem hasBiorthogonalResolution_def {ι : Type*} [Fintype ι] (φ ψ : ι → H) :
    HasBiorthogonalResolution φ ψ ↔ ∀ f : H, (∑ i, ⟪φ i, f⟫_ℂ • ψ i) = f := by
  rfl

/-- Simp characterization of `HasBiorthogonalResolution`. -/
@[simp]
theorem hasBiorthogonalResolution_iff {ι : Type*} [Fintype ι] (φ ψ : ι → H) :
    HasBiorthogonalResolution φ ψ ↔ ∀ f : H, (∑ i, ⟪φ i, f⟫_ℂ • ψ i) = f := by
  rfl

/-- Operator-sum form of the biorthogonal resolution of the identity:
`∑ n, |ψ_n⟩⟨φ_n| = I`. -/
theorem hasBiorthogonalResolution_iff_sum_rankOne_eq_one {ι : Type*} [Fintype ι]
    (φ ψ : ι → H) :
    HasBiorthogonalResolution φ ψ ↔
      (∑ i : ι, InnerProductSpace.rankOne ℂ (ψ i) (φ i)) = 1 := by
  rw [hasBiorthogonalResolution_iff, ContinuousLinearMap.ext_iff]
  refine forall_congr' fun f ↦ ?_
  simp [InnerProductSpace.rankOne_apply]

/-- On a Hilbert space, the resolution of the identity is symmetric under swapping `φ` and `ψ`. -/
theorem hasBiorthogonalResolution_symm [CompleteSpace H] {ι : Type*} [Fintype ι]
    {φ ψ : ι → H} (h : HasBiorthogonalResolution φ ψ) :
    HasBiorthogonalResolution ψ φ := by
  rw [hasBiorthogonalResolution_iff_sum_rankOne_eq_one] at h ⊢
  have hadj := congrArg ContinuousLinearMap.adjoint h
  simpa [map_sum, InnerProductSpace.adjoint_rankOne, ContinuousLinearMap.adjoint_one] using hadj

/-- Every `OrthonormalBasis` satisfies the resolution of the identity. -/
theorem orthonormalBasis_hasBiorthogonalResolution {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) : HasBiorthogonalResolution b b :=
  (hasBiorthogonalResolution_iff b b).mpr b.sum_repr'

/-- The right family of a biorthonormal pair is linearly independent. -/
theorem IsBiorthonormalPair.linearIndependent_right {ι : Type*} [DecidableEq ι]
    {φ ψ : ι → H} (h : IsBiorthonormalPair φ ψ) : LinearIndependent ℂ ψ := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hinner : ⟪φ i, ∑ j ∈ s, g j • ψ j⟫_ℂ = ⟪φ i, 0⟫_ℂ := by rw [hg]
  rw [inner_zero_right, inner_sum] at hinner
  simp_rw [inner_smul_right, (isBiorthonormalPair_iff φ ψ).mp h] at hinner
  simpa [hi] using hinner

/-- The left family of a biorthonormal pair is linearly independent. -/
theorem IsBiorthonormalPair.linearIndependent_left {ι : Type*} [DecidableEq ι]
    {φ ψ : ι → H} (h : IsBiorthonormalPair φ ψ) : LinearIndependent ℂ φ :=
  (isBiorthonormalPair_symm h).linearIndependent_right

/-- Every right vector in a biorthonormal pair is nonzero. -/
theorem IsBiorthonormalPair.ne_zero_right {ι : Type*} [DecidableEq ι] {φ ψ : ι → H}
    (h : IsBiorthonormalPair φ ψ) (i : ι) : ψ i ≠ 0 :=
  h.linearIndependent_right.ne_zero i

/-- Every left vector in a biorthonormal pair is nonzero. -/
theorem IsBiorthonormalPair.ne_zero_left {ι : Type*} [DecidableEq ι] {φ ψ : ι → H}
    (h : IsBiorthonormalPair φ ψ) (i : ι) : φ i ≠ 0 :=
  h.linearIndependent_left.ne_zero i

/-- The vector-space basis formed by a complete biorthonormal pair. -/
def biorthogonalBasis {ι : Type*} [Fintype ι] [DecidableEq ι] {φ ψ : ι → H}
    (hpair : IsBiorthonormalPair φ ψ) (hres : HasBiorthogonalResolution φ ψ) :
    Basis ι ℂ H :=
  Basis.mk hpair.linearIndependent_right fun f _ ↦ by
    rw [← (hasBiorthogonalResolution_iff φ ψ).mp hres f]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The `i`-th vector of `biorthogonalBasis` is `ψ i`. -/
@[simp]
theorem biorthogonalBasis_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {φ ψ : ι → H}
    (hpair : IsBiorthonormalPair φ ψ) (hres : HasBiorthogonalResolution φ ψ) (i : ι) :
    biorthogonalBasis hpair hres i = ψ i := by
  change Basis.mk hpair.linearIndependent_right _ i = ψ i
  rw [Basis.mk_apply]

/-- The expansion of a linear combination of right eigenstates extracts the exact coefficient via
the paired left eigenstate. -/
theorem inner_left_sum_of_isBiorthonormalPair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ ψ : ι → H} (hpair : IsBiorthonormalPair φ ψ) (c : ι → ℂ) (i : ι) :
    ⟪φ i, ∑ j, c j • ψ j⟫_ℂ = c i := by
  rw [inner_sum]
  simp_rw [inner_smul_right, (isBiorthonormalPair_iff φ ψ).mp hpair]
  simp

/-- Uniqueness of expansion coefficients for a biorthonormal pair. -/
theorem biorthogonalCoeff_unique {ι : Type*} [Fintype ι] [DecidableEq ι] {φ ψ : ι → H}
    (hpair : IsBiorthonormalPair φ ψ) {c : ι → ℂ} {f : H} (hf : f = ∑ j, c j • ψ j)
    (i : ι) : c i = ⟪φ i, f⟫_ℂ := by
  rw [hf, inner_left_sum_of_isBiorthonormalPair hpair c i]

/-- Coordinates of a vector in `biorthogonalBasis` are given by `⟪φ i, f⟫_ℂ`. -/
@[simp]
theorem biorthogonalBasis_repr_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {φ ψ : ι → H}
    (hpair : IsBiorthonormalPair φ ψ) (hres : HasBiorthogonalResolution φ ψ)
    (f : H) (i : ι) :
    (biorthogonalBasis hpair hres).repr f i = ⟪φ i, f⟫_ℂ := by
  have hsum : f = ∑ j, (biorthogonalBasis hpair hres).repr f j • ψ j := by
    conv_lhs => rw [← (biorthogonalBasis hpair hres).sum_repr f]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [biorthogonalBasis_apply]
  exact biorthogonalCoeff_unique hpair hsum i

end BiorthonormalSystem

section BiorthogonalNorm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The dual ket vector `g = ∑ n, c_n • φ_n` whose associated bra `⟨g|` equals
`∑ n, c_n^* ⟨φ_n|`. -/
def biorthogonalDualState {ι : Type*} [Fintype ι] (φ : ι → H) (c : ι → ℂ) : H :=
  ∑ i, c i • φ i

/-- Definitional equation for `biorthogonalDualState`. -/
theorem biorthogonalDualState_def {ι : Type*} [Fintype ι] (φ : ι → H) (c : ι → ℂ) :
    biorthogonalDualState φ c = ∑ i, c i • φ i := by
  rfl

/-- Bra pairing of `biorthogonalDualState φ c` with an arbitrary ket `y`, corresponding to
`⟨g | y⟩ = ∑ n, c_n^* ⟨φ_n | y⟩`. -/
@[simp]
theorem inner_biorthogonalDualState_left {ι : Type*} [Fintype ι] (φ : ι → H) (c : ι → ℂ)
    (y : H) :
    ⟪biorthogonalDualState φ c, y⟫_ℂ = ∑ i, starRingEnd ℂ (c i) * ⟪φ i, y⟫_ℂ := by
  rw [biorthogonalDualState_def, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left]

/-- Ket pairing with `biorthogonalDualState φ c`. -/
theorem inner_biorthogonalDualState_right {ι : Type*} [Fintype ι] (φ : ι → H) (c : ι → ℂ)
    (x : H) :
    ⟪x, biorthogonalDualState φ c⟫_ℂ = ∑ i, c i * ⟪x, φ i⟫_ℂ := by
  rw [biorthogonalDualState_def, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right]

/-- The biorthogonal probability norm: if `f = ∑ n, c_n |ψ_n⟩` and
`⟨g| = ∑ n, c_n^* ⟨φ_n|`, then `⟨g | f⟩ = ∑ n, |c_n|^2`. -/
theorem biorthogonal_inner_eq_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι] {φ ψ : ι → H}
    (hpair : IsBiorthonormalPair φ ψ) (c : ι → ℂ) {f g : H} (hf : f = ∑ i, c i • ψ i)
    (hg : g = biorthogonalDualState φ c) :
    ⟪g, f⟫_ℂ = ∑ i, ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
  rw [hg, inner_biorthogonalDualState_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hf, inner_left_sum_of_isBiorthonormalPair hpair c i, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq]

/-- Real part of the biorthogonal probability norm `⟨g | f⟩`. -/
theorem biorthogonal_inner_re_eq_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι] {φ ψ : ι → H}
    (hpair : IsBiorthonormalPair φ ψ) (c : ι → ℂ) {f g : H} (hf : f = ∑ i, c i • ψ i)
    (hg : g = biorthogonalDualState φ c) :
    (⟪g, f⟫_ℂ).re = ∑ i, ‖c i‖ ^ 2 := by
  rw [biorthogonal_inner_eq_sum_sq hpair c hf hg]
  simp [-Complex.ofReal_pow]

/-- The biorthogonal probability norm `⟨g | f⟩` has zero imaginary part. -/
theorem biorthogonal_inner_im_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {φ ψ : ι → H}
    (hpair : IsBiorthonormalPair φ ψ) (c : ι → ℂ) {f g : H} (hf : f = ∑ i, c i • ψ i)
    (hg : g = biorthogonalDualState φ c) :
    (⟪g, f⟫_ℂ).im = 0 := by
  rw [biorthogonal_inner_eq_sum_sq hpair c hf hg]
  simp [-Complex.ofReal_pow]

/-- The real part of the biorthogonal probability norm `⟨g | f⟩` is nonnegative. -/
theorem biorthogonal_inner_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {φ ψ : ι → H}
    (hpair : IsBiorthonormalPair φ ψ) (c : ι → ℂ) {f g : H} (hf : f = ∑ i, c i • ψ i)
    (hg : g = biorthogonalDualState φ c) :
    0 ≤ (⟪g, f⟫_ℂ).re := by
  rw [biorthogonal_inner_re_eq_sum_sq hpair c hf hg]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Positive-definiteness in coefficients: `⟨g | f⟩ = 0 ↔ ∀ i, c i = 0`. -/
theorem biorthogonal_inner_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {φ ψ : ι → H}
    (hpair : IsBiorthonormalPair φ ψ) (c : ι → ℂ) {f g : H} (hf : f = ∑ i, c i • ψ i)
    (hg : g = biorthogonalDualState φ c) :
    ⟪g, f⟫_ℂ = 0 ↔ ∀ i, c i = 0 := by
  rw [biorthogonal_inner_eq_sum_sq hpair c hf hg, ← Complex.ofReal_sum, Complex.ofReal_eq_zero]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (‖c i‖)]
  simp

/-- Positive-definiteness in `f`: `⟨g | f⟩ = 0 ↔ f = 0`. -/
theorem biorthogonal_inner_eq_zero_iff_state {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ ψ : ι → H} (hpair : IsBiorthonormalPair φ ψ) (c : ι → ℂ) {f g : H}
    (hf : f = ∑ i, c i • ψ i) (hg : g = biorthogonalDualState φ c) :
    ⟪g, f⟫_ℂ = 0 ↔ f = 0 := by
  rw [biorthogonal_inner_eq_zero_iff hpair c hf hg]
  refine ⟨fun h ↦ by simp [hf, h], fun hf0 i ↦ ?_⟩
  rw [biorthogonalCoeff_unique hpair hf i, hf0, inner_zero_right]

/-- Biorthogonal probability norm for any `f : H` when `(φ, ψ)` satisfies both biorthonormality
and the resolution of the identity. -/
theorem biorthogonal_inner_eq_sum_sq_of_resolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ ψ : ι → H} (hpair : IsBiorthonormalPair φ ψ) (hres : HasBiorthogonalResolution φ ψ)
    (f : H) :
    ⟪biorthogonalDualState φ (fun i ↦ ⟪φ i, f⟫_ℂ), f⟫_ℂ =
      ∑ i, ((‖⟪φ i, f⟫_ℂ‖ ^ 2 : ℝ) : ℂ) :=
  biorthogonal_inner_eq_sum_sq hpair (fun i ↦ ⟪φ i, f⟫_ℂ)
    ((hasBiorthogonalResolution_iff φ ψ).mp hres f).symm rfl

/-- When the eigenbasis is orthonormal (`φ = ψ`), the biorthogonal dual state `g` equals `f` and
the biorthogonal norm `⟨g | f⟩` reduces to the standard Hilbert-space norm `⟨f | f⟩ = ‖f‖^2`. -/
theorem biorthogonal_eq_standard_of_orthonormal {ι : Type*} [Fintype ι] {b : ι → H}
    (hb : Orthonormal ℂ b) (c : ι → ℂ) {f : H} (hf : f = ∑ i, c i • b i) :
    biorthogonalDualState b c = f ∧
      ⟪biorthogonalDualState b c, f⟫_ℂ = ⟪f, f⟫_ℂ ∧
      ⟪f, f⟫_ℂ = ((‖f‖ ^ 2 : ℝ) : ℂ) ∧
      ⟪biorthogonalDualState b c, f⟫_ℂ = ∑ i, ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
  classical
  have hg : biorthogonalDualState b c = f := by
    rw [biorthogonalDualState_def, ← hf]
  refine ⟨hg, ?_, ?_, ?_⟩
  · rw [hg]
  · simp [Complex.ofReal_pow]
  · exact biorthogonal_inner_eq_sum_sq
      ((isBiorthonormalPair_self_iff_orthonormal b).mpr hb) c hf rfl

/-- `OrthonormalBasis` specialization of `biorthogonal_eq_standard_of_orthonormal`. -/
theorem biorthogonal_eq_standard_of_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) (f : H) :
    biorthogonalDualState b (fun i ↦ ⟪b i, f⟫_ℂ) = f ∧
      ⟪biorthogonalDualState b (fun i ↦ ⟪b i, f⟫_ℂ), f⟫_ℂ = ⟪f, f⟫_ℂ ∧
      ⟪f, f⟫_ℂ = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
  have h := biorthogonal_eq_standard_of_orthonormal b.orthonormal (fun i ↦ ⟪b i, f⟫_ℂ)
    (b.sum_repr' f).symm
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- For a self-adjoint operator diagonalized by an orthonormal basis `b`, left and right
eigenstates coincide, `b` is biorthonormal with resolution of the identity, and the biorthogonal
probability norm coincides with the standard squared norm `‖f‖^2`. -/
theorem biorthogonal_selfAdjoint_eigenbasis_standard [CompleteSpace H] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {J : H →L[ℂ] H} (hJ : IsSelfAdjoint J)
    (b : OrthonormalBasis ι ℂ H) {E : ι → ℂ} (hb : ∀ i, J (b i) = E i • b i) (f : H) :
    (∀ i, J.adjoint (b i) = star (E i) • b i) ∧
      IsBiorthonormalPair b b ∧
      HasBiorthogonalResolution b b ∧
      biorthogonalDualState b (fun i ↦ ⟪b i, f⟫_ℂ) = f ∧
      ⟪biorthogonalDualState b (fun i ↦ ⟪b i, f⟫_ℂ), f⟫_ℂ = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
  have hstd := biorthogonal_eq_standard_of_orthonormalBasis b f
  refine ⟨fun i ↦ selfAdjoint_leftEigenstate_of_right hJ (hb i) (b.orthonormal.ne_zero i),
    orthonormalBasis_isBiorthonormalPair b, orthonormalBasis_hasBiorthogonalResolution b,
    hstd.1, hstd.2.1.trans hstd.2.2⟩

end BiorthogonalNorm

section NonHermitianWitness

/-- Explicit `2 × 2` upper-triangular non-Hermitian matrix `[[1, 1], [0, 2]]`. -/
def nonHermitianWitnessMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 1 then 2 else 0

/-- Definitional equation for `nonHermitianWitnessMatrix`. -/
theorem nonHermitianWitnessMatrix_def :
    nonHermitianWitnessMatrix = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 1 then 2 else 0 := by
  rfl

/-- Entry evaluation of `nonHermitianWitnessMatrix`. -/
@[simp]
theorem nonHermitianWitnessMatrix_apply (i j : Fin 2) :
    nonHermitianWitnessMatrix i j =
      if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 1 then 2 else 0 := by
  rfl

/-- Continuous linear operator on `EuclideanSpace ℂ (Fin 2)` induced by
`nonHermitianWitnessMatrix`. -/
def nonHermitianWitnessOp :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  nonHermitianWitnessMatrix.toEuclideanLin.toContinuousLinearMap

/-- Definitional equation for `nonHermitianWitnessOp`. -/
theorem nonHermitianWitnessOp_def :
    nonHermitianWitnessOp = nonHermitianWitnessMatrix.toEuclideanLin.toContinuousLinearMap := by
  rfl

/-- Coordinate action of `nonHermitianWitnessOp`. -/
@[simp]
theorem nonHermitianWitnessOp_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    nonHermitianWitnessOp v i = if i = 0 then v 0 + v 1 else 2 * v 1 := by
  rw [nonHermitianWitnessOp_def]
  change (nonHermitianWitnessMatrix *ᵥ v.ofLp) i = _
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

private theorem nonHermitianWitnessOp_adjoint_apply (v : EuclideanSpace ℂ (Fin 2))
    (i : Fin 2) :
    nonHermitianWitnessOp.adjoint v i = if i = 0 then v 0 else v 0 + 2 * v 1 := by
  rw [nonHermitianWitnessOp_def, ← LinearMap.adjoint_toContinuousLinearMap,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  change (nonHermitianWitnessMatrixᴴ *ᵥ v.ofLp) i = _
  fin_cases i
  · simp [mulVec, dotProduct]
  · simp [mulVec, dotProduct, Fin.sum_univ_two, map_ofNat]

/-- The witness operator is genuinely non-Hermitian (`J† ≠ J`). -/
theorem nonHermitianWitnessOp_adjoint_ne_self :
    nonHermitianWitnessOp.adjoint ≠ nonHermitianWitnessOp := by
  intro h
  have h0 := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    T (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) 0) h
  rw [nonHermitianWitnessOp_adjoint_apply, nonHermitianWitnessOp_apply] at h0
  simp at h0

/-- The witness operator is not self-adjoint. -/
theorem nonHermitianWitnessOp_not_isSelfAdjoint :
    ¬ IsSelfAdjoint nonHermitianWitnessOp :=
  nonHermitianWitnessOp_adjoint_ne_self

/-- Eigenvalues `1` and `2` of the `2 × 2` witness operator. -/
def witnessEigenvalue (n : Fin 2) : ℂ := if n = 0 then 1 else 2

/-- Definitional equation for `witnessEigenvalue`. -/
theorem witnessEigenvalue_def (n : Fin 2) :
    witnessEigenvalue n = if n = 0 then 1 else 2 := by
  rfl

/-- Evaluation of `witnessEigenvalue`. -/
@[simp]
theorem witnessEigenvalue_apply (n : Fin 2) :
    witnessEigenvalue n = if n = 0 then 1 else 2 := by
  rfl

/-- Right eigenstates `ψ₀ = (1, 0)` and `ψ₁ = (1, 1)` of `nonHermitianWitnessOp`. -/
def witnessRightEigenstate (n : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ if n = 0 then (if i = 0 then 1 else 0) else 1

/-- Definitional equation for `witnessRightEigenstate`. -/
theorem witnessRightEigenstate_def (n : Fin 2) :
    witnessRightEigenstate n =
      WithLp.toLp 2 fun i ↦ if n = 0 then (if i = 0 then 1 else 0) else 1 := by
  rfl

/-- Coordinate evaluation of `witnessRightEigenstate`. -/
@[simp]
theorem witnessRightEigenstate_apply (n i : Fin 2) :
    witnessRightEigenstate n i = if n = 0 then (if i = 0 then 1 else 0) else 1 := by
  rfl

/-- Left eigenstates `φ₀ = (1, -1)` and `φ₁ = (0, 1)` of `nonHermitianWitnessOp.adjoint`. -/
def witnessLeftEigenstate (n : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun i ↦
    if n = 0 then (if i = 0 then 1 else -1) else (if i = 0 then 0 else 1)

/-- Definitional equation for `witnessLeftEigenstate`. -/
theorem witnessLeftEigenstate_def (n : Fin 2) :
    witnessLeftEigenstate n = WithLp.toLp 2 fun i ↦
      if n = 0 then (if i = 0 then 1 else -1) else (if i = 0 then 0 else 1) := by
  rfl

/-- Coordinate evaluation of `witnessLeftEigenstate`. -/
@[simp]
theorem witnessLeftEigenstate_apply (n i : Fin 2) :
    witnessLeftEigenstate n i =
      if n = 0 then (if i = 0 then 1 else -1) else (if i = 0 then 0 else 1) := by
  rfl

/-- Right eigenvalue equations `J ψ_n = E_n ψ_n` for the `2 × 2` witness. -/
theorem witnessRightEigenstate_eigenvector (n : Fin 2) :
    nonHermitianWitnessOp (witnessRightEigenstate n) =
      witnessEigenvalue n • witnessRightEigenstate n := by
  ext i
  fin_cases n <;> fin_cases i
  · simp
  · simp
  · simp; norm_num
  · simp

/-- Left eigenvalue equations `J† φ_n = E_n^* φ_n` for the `2 × 2` witness. -/
theorem witnessLeftEigenstate_eigenvector (n : Fin 2) :
    nonHermitianWitnessOp.adjoint (witnessLeftEigenstate n) =
      star (witnessEigenvalue n) • witnessLeftEigenstate n := by
  ext i
  fin_cases n <;> fin_cases i
  · simp [nonHermitianWitnessOp_adjoint_apply]
  · simp [nonHermitianWitnessOp_adjoint_apply]; norm_num
  · simp [nonHermitianWitnessOp_adjoint_apply]
  · simp [nonHermitianWitnessOp_adjoint_apply]

/-- Left and right eigenstates differ (`|ψ_n⟩ ≠ |φ_n⟩`) for both modes `n = 0, 1`. -/
theorem witnessLeftEigenstate_ne_right (n : Fin 2) :
    witnessLeftEigenstate n ≠ witnessRightEigenstate n := by
  fin_cases n
  · intro h
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h
    simp at h1
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h
    simp at h0

/-- The witness left and right eigenstates form a biorthonormal pair. -/
theorem witness_isBiorthonormalPair :
    IsBiorthonormalPair witnessLeftEigenstate witnessRightEigenstate := by
  rw [isBiorthonormalPair_iff]
  intro m n
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases m <;> fin_cases n <;> simp

/-- The witness left and right eigenstates satisfy the resolution of the identity. -/
theorem witness_hasBiorthogonalResolution :
    HasBiorthogonalResolution witnessLeftEigenstate witnessRightEigenstate := by
  rw [hasBiorthogonalResolution_iff]
  intro f
  ext i
  rw [Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases i
  · simp
  · simp

/-- Test state `|f⟩ = |ψ₀⟩ + |ψ₁⟩ = (2, 1)`. -/
def witnessState : EuclideanSpace ℂ (Fin 2) :=
  witnessRightEigenstate 0 + witnessRightEigenstate 1

/-- Definitional equation for `witnessState`. -/
theorem witnessState_def :
    witnessState = witnessRightEigenstate 0 + witnessRightEigenstate 1 := by
  rfl

/-- Coordinate evaluation of `witnessState`. -/
@[simp]
theorem witnessState_apply (i : Fin 2) :
    witnessState i = if i = 0 then 2 else 1 := by
  rw [witnessState_def]
  fin_cases i
  · simp; norm_num
  · simp

/-- Dual biorthogonal state `|g⟩ = |φ₀⟩ + |φ₁⟩ = (1, 0)` corresponding to `witnessState`. -/
def witnessDualState : EuclideanSpace ℂ (Fin 2) :=
  biorthogonalDualState witnessLeftEigenstate (fun _ ↦ 1)

/-- Definitional equation for `witnessDualState`. -/
theorem witnessDualState_def :
    witnessDualState = biorthogonalDualState witnessLeftEigenstate (fun _ ↦ 1) := by
  rfl

/-- Coordinate evaluation of `witnessDualState`. -/
@[simp]
theorem witnessDualState_apply (i : Fin 2) :
    witnessDualState i = if i = 0 then 1 else 0 := by
  rw [witnessDualState_def, biorthogonalDualState_def, Fin.sum_univ_two]
  fin_cases i <;> simp

/-- Expansion of `witnessState` in right eigenstates with unit coefficients `c = (1, 1)`. -/
theorem witnessState_eq_sum :
    witnessState = ∑ n : Fin 2, (1 : ℂ) • witnessRightEigenstate n := by
  rw [witnessState_def, Fin.sum_univ_two, one_smul, one_smul]

/-- The dual ket differs from `witnessState`: `|g⟩ ≠ |f⟩`. -/
theorem witnessDualState_ne_witnessState : witnessDualState ≠ witnessState := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h
  simp at h0

/-- The biorthogonal probability norm of `witnessState` equals `|1|^2 + |1|^2 = 2`. -/
theorem witness_inner_biorthogonal : ⟪witnessDualState, witnessState⟫_ℂ = 2 := by
  have h := biorthogonal_inner_eq_sum_sq witness_isBiorthonormalPair (fun _ : Fin 2 ↦ (1 : ℂ))
    witnessState_eq_sum witnessDualState_def
  simpa [Fin.sum_univ_two] using h

/-- The naive standard inner product `⟨f | f⟩` of `witnessState` equals `2^2 + 1^2 = 5`. -/
theorem witness_inner_standard : ⟪witnessState, witnessState⟫_ℂ = 5 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp
  norm_num

/-- For the non-Hermitian witness, `⟨f | f⟩ = 5 ≠ 2 = ⟨g | f⟩`. -/
theorem witness_standard_ne_biorthogonal :
    ⟪witnessState, witnessState⟫_ℂ ≠ ⟪witnessDualState, witnessState⟫_ℂ := by
  rw [witness_inner_standard, witness_inner_biorthogonal]
  norm_num

end NonHermitianWitness

section ExceptionalPoint

/-- The `2 × 2` upper-triangular Jordan block `[[μ, 1], [0, μ]]` modeling an exceptional point
where eigenvalues and eigenvectors coalesce. -/
def jordanExceptionalMatrix (μ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then μ else if i = 0 ∧ j = 1 then 1 else 0

/-- Definitional equation for `jordanExceptionalMatrix`. -/
theorem jordanExceptionalMatrix_def (μ : ℂ) :
    jordanExceptionalMatrix μ =
      Matrix.of fun i j : Fin 2 ↦ if i = j then μ else if i = 0 ∧ j = 1 then 1 else 0 := by
  rfl

/-- Entry evaluation of `jordanExceptionalMatrix`. -/
@[simp]
theorem jordanExceptionalMatrix_apply (μ : ℂ) (i j : Fin 2) :
    jordanExceptionalMatrix μ i j =
      if i = j then μ else if i = 0 ∧ j = 1 then 1 else 0 := by
  rfl

/-- Continuous linear operator on `EuclideanSpace ℂ (Fin 2)` induced by the Jordan block
`jordanExceptionalMatrix μ`. -/
def jordanExceptionalOp (μ : ℂ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (jordanExceptionalMatrix μ).toEuclideanLin.toContinuousLinearMap

/-- Definitional equation for `jordanExceptionalOp`. -/
theorem jordanExceptionalOp_def (μ : ℂ) :
    jordanExceptionalOp μ = (jordanExceptionalMatrix μ).toEuclideanLin.toContinuousLinearMap := by
  rfl

/-- Coordinate action of `jordanExceptionalOp`. -/
@[simp]
theorem jordanExceptionalOp_apply (μ : ℂ) (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    jordanExceptionalOp μ v i = if i = 0 then μ * v 0 + v 1 else μ * v 1 := by
  rw [jordanExceptionalOp_def]
  change (jordanExceptionalMatrix μ *ᵥ v.ofLp) i = _
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

private theorem jordanExceptionalOp_adjoint_apply (μ : ℂ) (v : EuclideanSpace ℂ (Fin 2))
    (i : Fin 2) :
    (jordanExceptionalOp μ).adjoint v i =
      if i = 0 then star μ * v 0 else v 0 + star μ * v 1 := by
  rw [jordanExceptionalOp_def, ← LinearMap.adjoint_toContinuousLinearMap,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  change ((jordanExceptionalMatrix μ)ᴴ *ᵥ v.ofLp) i = _
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- Every eigenvector of `jordanExceptionalMatrix μ` is a scalar multiple of `(1, 0)^T`. -/
theorem jordanExceptionalMatrix_eigenvector_collinear (μ E : ℂ) {v : Fin 2 → ℂ}
    (hv : jordanExceptionalMatrix μ *ᵥ v = E • v) :
    v 1 = 0 ∧ v = v 0 • fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else 0 := by
  have h0 : μ * v 0 + v 1 = E * v 0 := by
    have := congrFun hv 0
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using this
  have h1 : μ * v 1 = E * v 1 := by
    have := congrFun hv 1
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using this
  have hv1 : v 1 = 0 := by
    by_contra hv1_ne
    have hE : μ = E := mul_right_cancel₀ hv1_ne h1
    rw [← hE] at h0
    exact hv1_ne (by simpa using h0)
  refine ⟨hv1, ?_⟩
  ext i
  fin_cases i <;> simp [hv1]

/-- Every eigenvector of `jordanExceptionalOp μ` on `EuclideanSpace ℂ (Fin 2)` is a scalar
multiple of `e₀ = EuclideanSpace.single 0 1`. -/
theorem jordanExceptionalOp_eigenvector_collinear (μ E : ℂ) {v : EuclideanSpace ℂ (Fin 2)}
    (hv : jordanExceptionalOp μ v = E • v) :
    v 1 = 0 ∧ v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by
  have h0 : μ * v 0 + v 1 = E * v 0 := by
    have := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) hv
    simpa using this
  have h1 : μ * v 1 = E * v 1 := by
    have := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) hv
    simpa using this
  have hv1 : v 1 = 0 := by
    by_contra hv1_ne
    have hE : μ = E := mul_right_cancel₀ hv1_ne h1
    rw [← hE] at h0
    exact hv1_ne (by simpa using h0)
  refine ⟨hv1, ?_⟩
  ext i
  fin_cases i <;> simp [hv1, EuclideanSpace.single]

/-- Every left eigenvector (eigenvector of `(jordanExceptionalOp μ)†`) is a scalar multiple of
`e₁ = EuclideanSpace.single 1 1`. -/
theorem jordanExceptionalOp_adjoint_eigenvector_collinear (μ E : ℂ)
    {v : EuclideanSpace ℂ (Fin 2)} (hv : (jordanExceptionalOp μ).adjoint v = E • v) :
    v 0 = 0 ∧ v = v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
  have h0 : star μ * v 0 = E * v 0 := by
    have := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) hv
    simpa [jordanExceptionalOp_adjoint_apply] using this
  have h1 : v 0 + star μ * v 1 = E * v 1 := by
    have := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) hv
    simpa [jordanExceptionalOp_adjoint_apply] using this
  have hv0 : v 0 = 0 := by
    by_contra hv0_ne
    have hE : star μ = E := mul_right_cancel₀ hv0_ne h0
    rw [← hE] at h1
    exact hv0_ne (by simpa using h1)
  refine ⟨hv0, ?_⟩
  ext i
  fin_cases i <;> simp [hv0, EuclideanSpace.single]

/-- At an exceptional point, every left eigenvector is orthogonal to every right eigenvector
(self-orthogonality obstruction). -/
theorem jordanExceptionalOp_left_right_orthogonal (μ E E' : ℂ)
    {φ ψ : EuclideanSpace ℂ (Fin 2)} (hψ : jordanExceptionalOp μ ψ = E • ψ)
    (hφ : (jordanExceptionalOp μ).adjoint φ = E' • φ) :
    ⟪φ, ψ⟫_ℂ = 0 := by
  have hψ1 := (jordanExceptionalOp_eigenvector_collinear μ E hψ).1
  have hφ0 := (jordanExceptionalOp_adjoint_eigenvector_collinear μ E' hφ).1
  rw [PiLp.inner_apply, Fin.sum_univ_two, hψ1, hφ0]
  simp

/-- A `2 × 2` Jordan block admits no basis of eigenvectors on `Fin 2 → ℂ`. -/
theorem jordanExceptionalMatrix_no_eigenbasis (μ : ℂ) :
    ¬ ∃ (b : Basis (Fin 2) ℂ (Fin 2 → ℂ)) (E : Fin 2 → ℂ),
      ∀ i, jordanExceptionalMatrix μ *ᵥ b i = E i • b i := by
  rintro ⟨b, E, hb⟩
  have hc : ∀ i, b i 1 = 0 := fun i ↦
    (jordanExceptionalMatrix_eigenvector_collinear μ (E i) (hb i)).1
  let e1 : Fin 2 → ℂ := fun i ↦ if i = 1 then 1 else 0
  have hrepr := b.sum_repr e1
  have hcoord1 := congrFun hrepr 1
  simp [e1, hc] at hcoord1

/-- The Jordan operator `jordanExceptionalOp μ` admits no basis of eigenvectors on
`EuclideanSpace ℂ (Fin 2)`. -/
theorem jordanExceptionalOp_no_eigenbasis (μ : ℂ) :
    ¬ ∃ (b : Basis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2))) (E : Fin 2 → ℂ),
      ∀ i, jordanExceptionalOp μ (b i) = E i • b i := by
  rintro ⟨b, E, hb⟩
  have hc : ∀ i, b i 1 = 0 := fun i ↦
    (jordanExceptionalOp_eigenvector_collinear μ (E i) (hb i)).1
  let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
  have hzero : (∑ i : Fin 2, b.repr e1 i • b i) 1 = 0 := by
    rw [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      smul_eq_mul, smul_eq_mul, hc 0, hc 1, mul_zero, mul_zero, add_zero]
  have he1 : e1 1 = 1 := by
    simp [e1]
  have hcoord1 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) (b.sum_repr e1)
  rw [hzero, he1] at hcoord1
  exact zero_ne_one hcoord1

/-- At an exceptional point, no pair `(φ, ψ)` with `ψ` right eigenvectors can satisfy the
biorthogonal resolution of the identity. -/
theorem jordanExceptionalOp_no_biorthogonalResolution (μ : ℂ) :
    ¬ ∃ (φ ψ : Fin 2 → EuclideanSpace ℂ (Fin 2)) (E : Fin 2 → ℂ),
      (∀ i, jordanExceptionalOp μ (ψ i) = E i • ψ i) ∧ HasBiorthogonalResolution φ ψ := by
  rintro ⟨φ, ψ, E, hψ, hres⟩
  have hc : ∀ i, ψ i 1 = 0 := fun i ↦
    (jordanExceptionalOp_eigenvector_collinear μ (E i) (hψ i)).1
  let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
  have hsum := (hasBiorthogonalResolution_iff φ ψ).mp hres e1
  have hcoord1 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) hsum
  simp [e1, EuclideanSpace.single, Fin.sum_univ_two, hc] at hcoord1

/-- At an exceptional point, no right- and left-eigenstate families `(ψ, φ)` can be
biorthonormal. -/
theorem jordanExceptionalOp_no_biorthonormal_eigenpair (μ : ℂ) :
    ¬ ∃ (φ ψ : Fin 2 → EuclideanSpace ℂ (Fin 2)) (E E' : Fin 2 → ℂ),
      (∀ i, jordanExceptionalOp μ (ψ i) = E i • ψ i) ∧
      (∀ i, (jordanExceptionalOp μ).adjoint (φ i) = E' i • φ i) ∧
      IsBiorthonormalPair φ ψ := by
  rintro ⟨φ, ψ, E, E', hψ, hφ, hpair⟩
  have horth := jordanExceptionalOp_left_right_orthogonal μ (E 0) (E' 0) (hψ 0) (hφ 0)
  have hnorm := isBiorthonormalPair_inner_self hpair 0
  rw [horth] at hnorm
  exact zero_ne_one hnorm

end ExceptionalPoint

end Papers.arxiv_2106_15068
