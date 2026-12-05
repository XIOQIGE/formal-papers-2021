module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moon Duchin, James M. Murphy, Thomas
   Weighill, "Measuring Segregation via Analysis on Graphs", arXiv:2112.10708,
   https://arxiv.org/abs/2112.10708, DOI: https://doi.org/10.1137/21m1466773. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.MetropolisWalk
public import Papers.arxiv_2112_10708.MoranI

/-!
# Generalized Eigenvalue Theory, Achievable Moran Intervals, and Spectral Concentration

Centered generalized eigenpairs $(\Pi W \Pi, \Pi)$, $\Pi$-orthonormal generalized eigenbases,
modal expansions and spectral formulas for Moran's $\mathcal{I}$, convex-hull interval
characterizations of $\mathcal{I}(X; W)$ (including symmetrization for non-symmetric walk matrices),
and superlevel/sublevel spectral-gap localization and near-zero non-uniqueness, formalizing
Section 3 (intro and Section 3.2) and Section 4 of Moon Duchin, James M. Murphy, and Thomas
Weighill, *Measuring Segregation via Analysis on Graphs* (`arXiv:2112.10708`,
`arXiv.tex`) under standard Lean axioms.

## Main declarations

- **Centered generalized eigenpairs & $\Pi$-orthonormal eigenbases**:
  `IsCenteredGenEigenpair`, `isCenteredGenEigenpair_def`, `isCenteredGenEigenpair_iff`,
  `IsCenteredGenEigenpair.mulVec_centeringProj`, `IsCenteredGenEigenpair.centeringProj_mulVec`,
  `IsCenteredGenEigenpair.of_mulVec_eq_smul`, `isCenteredGenEigenpair_add_smul_one_iff`,
  `isCenteredGenEigenpair_centerVec_iff`, `isCenteredGenEigenpair_iff_of_mem_meanZeroSubspace`,
  `IsPiOrthonormalGenBasis`, `isPiOrthonormalGenBasis_def`, `isPiOrthonormalGenBasis_iff`,
  `IsPiOrthonormalGenBasis.centeringProj_dotProduct_centeringProj`,
  `IsPiOrthonormalGenBasis.centeringProj_ne_zero`, `IsPiOrthonormalGenBasis.neg`,
  `IsPiOrthonormalGenBasis.span_centeringProj_eq_meanZeroSubspace`,
  `exists_isPiOrthonormalGenBasis_of_isSymm`.
- **Modal decomposition & spectral formulas**: `piModalCoeff`, `piModalCoeff_def`,
  `piModalCoeff_apply`, `piModalCoeff_centerVec`, `piModalCoeff_one`,
  `IsPiOrthonormalGenBasis.centerVec_eq_sum`, `IsPiOrthonormalGenBasis.eq_sum_add_sampleMean`,
  `IsPiOrthonormalGenBasis.dotProduct_centerVec_self_eq_sum_sq`,
  `IsPiOrthonormalGenBasis.sum_sq_piModalCoeff_eq_zero_iff`,
  `IsPiOrthonormalGenBasis.sum_sq_piModalCoeff_ne_zero_iff`,
  `IsPiOrthonormalGenBasis.dotProduct_centerVec_mulVec_eq_sum`,
  `IsPiOrthonormalGenBasis.centeringProj_rayleigh_eq_sum_div`,
  `IsPiOrthonormalGenBasis.moranI_eq_card_div_moranTotalWeight_mul_sum`,
  `IsPiOrthonormalGenBasis.moranI_eq_sum_div_moranAvgDegree`,
  `IsPiOrthonormalGenBasis.moranI_eq_sum_div_of_moranTotalWeight_eq_card`,
  `IsPiOrthonormalGenBasis.moranI_eq_sum_div_of_mem_doublyStochastic`,
  `moranI_ne_centeredRayleigh_counterexample`, `exists_ne_zero_sum_sq_piModalCoeff_eq_zero`,
  `exists_isCenteredGenEigenpair_const_rowsum_not_eigenvector`.
- **Achievable intervals, constant rowsum & walk symmetrization**:
  `IsPiOrthonormalGenBasis.moranI_apply`, `IsPiOrthonormalGenBasis.moranI_centeringProj_apply`,
  `IsPiOrthonormalGenBasis.moranRange_eq_Icc`, `IsPiOrthonormalGenBasis.isGreatest_moranRange`,
  `IsPiOrthonormalGenBasis.isLeast_moranRange`, `centeringProj_mul_mul_centeringProj_mulVec_one`,
  `centeringProj_mul_comm_of_isSymm_mulVec_one`, `centeringProj_mul_mul_centeringProj_of_isSymm`,
  `mulVec_eq_smul_iff_isCenteredGenEigenpair`, `isSymm_symmPart`,
  `moranRange_eq_moranRange_symmPart`, `moranRange_walkMatrix_eq_symmPart`,
  `moranRange_walkMatrix_eq_Icc`, `moranRange_walkMatrix_eq_Icc_of_pos_degree`.
- **Superlevel/sublevel geometry, spectral gap & near-zero non-uniqueness**: `moranSuperlevel`,
  `moranSuperlevel_def`, `mem_moranSuperlevel_iff`, `moranSublevel`, `moranSublevel_def`,
  `mem_moranSublevel_iff`, `moranI_neg_right`, `neg_mem_moranSuperlevel_iff`,
  `neg_mem_moranSublevel_iff`, `moranSuperlevel_anti`, `moranSublevel_mono`,
  `IsPiOrthonormalGenBasis.moranSuperlevel_eq_empty_of_gt`,
  `IsPiOrthonormalGenBasis.moranSublevel_eq_empty_of_lt`,
  `IsPiOrthonormalGenBasis.moranSuperlevel_top_eq_pair`,
  `IsPiOrthonormalGenBasis.moranSuperlevel_top_eq_pair_of_lt`,
  `IsPiOrthonormalGenBasis.one_sub_sq_piModalCoeff_top_le`,
  `IsPiOrthonormalGenBasis.one_sub_sq_piModalCoeff_bot_le`,
  `IsPiOrthonormalGenBasis.exists_orthogonal_unit_moranI_eq_zero`,
  `exists_orthogonal_unit_moranI_cycleGraph_four_eq_zero`.

## Source correspondence

Corresponds to `arXiv.tex` (`arXiv:2112.10708`):
- Section 3 intro & 3.2 (`\label{sec:SpectralGraphTheoryAndI}`, `\label{subsec:IrregularGraphs}`,
  `\label{thm:GEV}`, `\label{cor:extremeI}`, `\label{rmk:lagrange}`, lines 288–302, 427–513):
  `IsCenteredGenEigenpair`, `IsPiOrthonormalGenBasis`, `exists_isPiOrthonormalGenBasis_of_isSymm`,
  `IsPiOrthonormalGenBasis.eq_sum_add_sampleMean`,
  `IsPiOrthonormalGenBasis.moranI_eq_card_div_moranTotalWeight_mul_sum`,
  `IsPiOrthonormalGenBasis.moranRange_eq_Icc`, `mulVec_eq_smul_iff_isCenteredGenEigenpair`,
  `moranRange_walkMatrix_eq_Icc`.
- Section 4 (`\label{sec:ComparingI}`, `\label{subsubsec:I_near0}`, lines 517–569):
  `moranSuperlevel`, `moranSublevel`, `IsPiOrthonormalGenBasis.moranSuperlevel_top_eq_pair`,
  `IsPiOrthonormalGenBasis.one_sub_sq_piModalCoeff_top_le`,
  `IsPiOrthonormalGenBasis.exists_orthogonal_unit_moranI_eq_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2112_10708

open Matrix SimpleGraph
open scoped Matrix InnerProductSpace

/-! ### 1. Centered Generalized Eigenpairs -/

section CenteredGenEigenpair
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- `IsCenteredGenEigenpair W μ Φ` states that `(μ, Φ)` is a generalized eigenpair of
`(Π W Π, Π)`, i.e., `(Π W Π) Φ = μ (Π Φ)` where `Π = Matrix.centeringProj V`. -/
def IsCenteredGenEigenpair (W : Matrix V V ℝ) (μ : ℝ) (Φ : V → ℝ) : Prop :=
  (centeringProj V * W * centeringProj V) *ᵥ Φ = μ • (centeringProj V *ᵥ Φ)
lemma isCenteredGenEigenpair_def (W : Matrix V V ℝ) (μ : ℝ) (Φ : V → ℝ) :
    IsCenteredGenEigenpair W μ Φ =
      ((centeringProj V * W * centeringProj V) *ᵥ Φ = μ • (centeringProj V *ᵥ Φ)) := rfl
@[simp, grind =] theorem isCenteredGenEigenpair_iff {W : Matrix V V ℝ} {μ : ℝ} {Φ : V → ℝ} :
    IsCenteredGenEigenpair W μ Φ ↔
      (centeringProj V * W * centeringProj V) *ᵥ Φ = μ • (centeringProj V *ᵥ Φ) := Iff.rfl
private lemma sandwich_centeringProj_mulVec_centeringProj (W : Matrix V V ℝ) (Φ : V → ℝ) :
    (centeringProj V * W * centeringProj V) *ᵥ (centeringProj V *ᵥ Φ) =
      (centeringProj V * W * centeringProj V) *ᵥ Φ := by
  rw [mulVec_mulVec, Matrix.mul_assoc (centeringProj V * W), centeringProj_mul_centeringProj]
private lemma centeringProj_mul_sandwich_centeringProj (W : Matrix V V ℝ) :
    centeringProj V * (centeringProj V * W * centeringProj V) =
      centeringProj V * W * centeringProj V := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, centeringProj_mul_centeringProj]
/-- If `(μ, Φ)` is a generalized eigenpair of `(Π W Π, Π)`, then `Π Φ` is an ordinary eigenvector
of `Π W Π` with eigenvalue `μ`. -/
theorem IsCenteredGenEigenpair.mulVec_centeringProj {W : Matrix V V ℝ} {μ : ℝ} {Φ : V → ℝ}
    (h : IsCenteredGenEigenpair W μ Φ) :
    (centeringProj V * W * centeringProj V) *ᵥ (centeringProj V *ᵥ Φ) =
      μ • (centeringProj V *ᵥ Φ) := by rwa [sandwich_centeringProj_mulVec_centeringProj]
/-- Projecting `Φ` onto the mean-zero subspace preserves `IsCenteredGenEigenpair`. -/
theorem IsCenteredGenEigenpair.centeringProj_mulVec {W : Matrix V V ℝ} {μ : ℝ} {Φ : V → ℝ}
    (h : IsCenteredGenEigenpair W μ Φ) :
    IsCenteredGenEigenpair W μ (centeringProj V *ᵥ Φ) := by
  rw [isCenteredGenEigenpair_iff, sandwich_centeringProj_mulVec_centeringProj, mulVec_mulVec,
    centeringProj_mul_centeringProj]; exact h
/-- Every ordinary eigenpair `(μ, Φ)` of `Π W Π` is a generalized eigenpair of `(Π W Π, Π)`. -/
theorem IsCenteredGenEigenpair.of_mulVec_eq_smul {W : Matrix V V ℝ} {μ : ℝ} {Φ : V → ℝ}
    (h : (centeringProj V * W * centeringProj V) *ᵥ Φ = μ • Φ) :
    IsCenteredGenEigenpair W μ Φ := by
  rw [isCenteredGenEigenpair_iff]
  have hproj := congrArg (centeringProj V *ᵥ ·) h
  rwa [mulVec_mulVec, centeringProj_mul_sandwich_centeringProj, mulVec_smul] at hproj
/-- Shift invariance of `IsCenteredGenEigenpair` along the all-ones vector `1`. -/
theorem isCenteredGenEigenpair_add_smul_one_iff (W : Matrix V V ℝ) (μ : ℝ) (Φ : V → ℝ) (c : ℝ) :
    IsCenteredGenEigenpair W μ (Φ + c • (1 : V → ℝ)) ↔ IsCenteredGenEigenpair W μ Φ := by
  have hc1 : centeringProj V *ᵥ (Φ + c • (1 : V → ℝ)) = centeringProj V *ᵥ Φ := by
    rw [mulVec_add, mulVec_smul, centeringProj_mulVec_one, smul_zero, add_zero]
  have hc2 : (centeringProj V * W * centeringProj V) *ᵥ (Φ + c • (1 : V → ℝ)) =
      (centeringProj V * W * centeringProj V) *ᵥ Φ := by
    rw [← sandwich_centeringProj_mulVec_centeringProj, hc1,
      sandwich_centeringProj_mulVec_centeringProj]
  rw [isCenteredGenEigenpair_iff, isCenteredGenEigenpair_iff, hc1, hc2]
/-- Replacing `Φ` by `ProbabilityTheory.centerVec Φ` preserves `IsCenteredGenEigenpair`. -/
theorem isCenteredGenEigenpair_centerVec_iff (W : Matrix V V ℝ) (μ : ℝ) (Φ : V → ℝ) :
    IsCenteredGenEigenpair W μ (ProbabilityTheory.centerVec Φ) ↔ IsCenteredGenEigenpair W μ Φ := by
  have heq : Φ = ProbabilityTheory.centerVec Φ + ProbabilityTheory.sampleMean Φ • (1 : V → ℝ) := by
    ext i; simp [ProbabilityTheory.centerVec_apply]
  conv_rhs => rw [heq]
  exact (isCenteredGenEigenpair_add_smul_one_iff W μ _ _).symm
/-- On `meanZeroSubspace V`, `IsCenteredGenEigenpair W μ x` simplifies to
`centeringProj V *ᵥ (W *ᵥ x) = μ • x`. -/
theorem isCenteredGenEigenpair_iff_of_mem_meanZeroSubspace (W : Matrix V V ℝ) (μ : ℝ) {x : V → ℝ}
    (hx : x ∈ meanZeroSubspace V) :
    IsCenteredGenEigenpair W μ x ↔ centeringProj V *ᵥ (W *ᵥ x) = μ • x := by
  have hproj : centeringProj V *ᵥ x = x :=
    centeringProj_mulVec_eq_self_of_sum_eq_zero V (mem_meanZeroSubspace_iff.mp hx)
  rw [isCenteredGenEigenpair_iff, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hproj]
end CenteredGenEigenpair

/-! ### 2. $\Pi$-Orthonormal Generalized Eigenbases and Existence for Symmetric $W$ -/
section PiOrthonormalBasisDef
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- `IsPiOrthonormalGenBasis W μ Φ` states that `(μ_i, Φ_i)` (`0 ≤ i < |V| - 1`) is a
$\Pi$-orthonormal generalized eigenbasis of `(Π W Π, Π)` ordered nonincreasingly (`Antitone μ`). -/
def IsPiOrthonormalGenBasis (W : Matrix V V ℝ)
    (μ : Fin (Fintype.card V - 1) → ℝ) (Φ : Fin (Fintype.card V - 1) → V → ℝ) : Prop :=
  (∀ i, IsCenteredGenEigenpair W (μ i) (Φ i)) ∧
    (∀ i j, Φ i ⬝ᵥ (centeringProj V *ᵥ Φ j) = if i = j then 1 else 0) ∧ Antitone μ
lemma isPiOrthonormalGenBasis_def (W : Matrix V V ℝ)
    (μ : Fin (Fintype.card V - 1) → ℝ) (Φ : Fin (Fintype.card V - 1) → V → ℝ) :
    IsPiOrthonormalGenBasis W μ Φ = ((∀ i, IsCenteredGenEigenpair W (μ i) (Φ i)) ∧
        (∀ i j, Φ i ⬝ᵥ (centeringProj V *ᵥ Φ j) = if i = j then 1 else 0) ∧ Antitone μ) := rfl
@[simp, grind =] theorem isPiOrthonormalGenBasis_iff {W : Matrix V V ℝ}
    {μ : Fin (Fintype.card V - 1) → ℝ} {Φ : Fin (Fintype.card V - 1) → V → ℝ} :
    IsPiOrthonormalGenBasis W μ Φ ↔ (∀ i, IsCenteredGenEigenpair W (μ i) (Φ i)) ∧
        (∀ i j, Φ i ⬝ᵥ (centeringProj V *ᵥ Φ j) = if i = j then 1 else 0) ∧ Antitone μ := Iff.rfl
private lemma centeringProj_mulVec_dotProduct (u w : V → ℝ) :
    (centeringProj V *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (centeringProj V *ᵥ w) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, (isSymm_centeringProj V).eq,
    dotProduct_comm]
private lemma dotProduct_centeringProj_left_right (u w : V → ℝ) :
    (centeringProj V *ᵥ u) ⬝ᵥ (centeringProj V *ᵥ w) = u ⬝ᵥ (centeringProj V *ᵥ w) := by
  rw [centeringProj_mulVec_dotProduct, mulVec_mulVec, centeringProj_mul_centeringProj]
end PiOrthonormalBasisDef

section PiOrthonormalBasisBasic
variable {V : Type*} [Fintype V] [DecidableEq V] {W : Matrix V V ℝ}
  {μ : Fin (Fintype.card V - 1) → ℝ} {Φ : Fin (Fintype.card V - 1) → V → ℝ}
/-- Mode `i` of `IsPiOrthonormalGenBasis W μ Φ` satisfies `IsCenteredGenEigenpair W (μ i) (Φ i)`. -/
theorem IsPiOrthonormalGenBasis.eigenpair (hB : IsPiOrthonormalGenBasis W μ Φ)
    (i : Fin (Fintype.card V - 1)) : IsCenteredGenEigenpair W (μ i) (Φ i) := hB.1 i
/-- $\Pi$-orthonormality condition `Φ i ⬝ᵥ (Π Φ j) = δ_{ij}`. -/
theorem IsPiOrthonormalGenBasis.dotProduct_centeringProj (hB : IsPiOrthonormalGenBasis W μ Φ)
    (i j : Fin (Fintype.card V - 1)) :
    Φ i ⬝ᵥ (centeringProj V *ᵥ Φ j) = if i = j then 1 else 0 := hB.2.1 i j
/-- Generalized eigenvalues in `IsPiOrthonormalGenBasis` are ordered nonincreasingly. -/
theorem IsPiOrthonormalGenBasis.antitone (hB : IsPiOrthonormalGenBasis W μ Φ) : Antitone μ := hB.2.2
/-- Orthonormality of the projected basis vectors `centeringProj V *ᵥ Φ i`. -/
theorem IsPiOrthonormalGenBasis.centeringProj_dotProduct_centeringProj
    (hB : IsPiOrthonormalGenBasis W μ Φ) (i j : Fin (Fintype.card V - 1)) :
    (centeringProj V *ᵥ Φ i) ⬝ᵥ (centeringProj V *ᵥ Φ j) = if i = j then 1 else 0 := by
  rw [dotProduct_centeringProj_left_right, hB.dotProduct_centeringProj]
/-- Every projected generalized basis vector `centeringProj V *ᵥ Φ i` is nonzero. -/
theorem IsPiOrthonormalGenBasis.centeringProj_ne_zero (hB : IsPiOrthonormalGenBasis W μ Φ)
    (i : Fin (Fintype.card V - 1)) : centeringProj V *ᵥ Φ i ≠ 0 := by
  intro h0; have h1 := hB.dotProduct_centeringProj i i; simp [h0] at h1
/-- Negating `W` reverses and negates any $\Pi$-orthonormal generalized eigenbasis `(μ, Φ)`. -/
theorem IsPiOrthonormalGenBasis.neg (hB : IsPiOrthonormalGenBasis W μ Φ) :
    IsPiOrthonormalGenBasis (-W) (fun i ↦ -μ i.rev) (fun i ↦ Φ i.rev) := by
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun _ _ hij ↦ neg_le_neg (hB.antitone (Fin.rev_le_rev.mpr hij))⟩
  · rw [isCenteredGenEigenpair_iff, Matrix.mul_neg, Matrix.neg_mul, neg_mulVec,
      isCenteredGenEigenpair_iff.mp (hB.eigenpair i.rev), neg_smul]
  · simpa [Fin.rev_inj] using hB.dotProduct_centeringProj i.rev j.rev
end PiOrthonormalBasisBasic

private def meanZeroEuclideanSubspace (V : Type*) [Fintype V] : Submodule ℝ (EuclideanSpace ℝ V) :=
  (meanZeroSubspace V).map (WithLp.linearEquiv 2 ℝ (V → ℝ)).symm.toLinearMap
section MeanZeroEuclideanAux
variable {V : Type*} [Fintype V]
private lemma mem_meanZeroEuclideanSubspace_iff (z : EuclideanSpace ℝ V) :
    z ∈ meanZeroEuclideanSubspace V ↔ WithLp.ofLp z ∈ meanZeroSubspace V :=
  ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hz ↦ ⟨WithLp.ofLp z, hz, rfl⟩⟩
private lemma finrank_meanZeroEuclideanSubspace :
    Module.finrank ℝ (meanZeroEuclideanSubspace V) = Fintype.card V - 1 := by
  rw [meanZeroEuclideanSubspace, LinearEquiv.finrank_map_eq]
  rcases isEmpty_or_nonempty V with hV | hV
  · have : Subsingleton (meanZeroSubspace V) := ⟨fun x y ↦ Subtype.ext (Subsingleton.elim x.1 y.1)⟩
    simp [Module.finrank_zero_of_subsingleton]
  · exact finrank_meanZeroSubspace V
end MeanZeroEuclideanAux

section PiOrthonormalBasisExists
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- Every real symmetric matrix `W : Matrix V V ℝ` admits a $\Pi$-orthonormal generalized
eigenbasis `(μ, Φ)` whose vectors `Φ i` already lie in `meanZeroSubspace V`. -/
theorem exists_isPiOrthonormalGenBasis_of_isSymm {W : Matrix V V ℝ} (hW : W.IsSymm) :
    ∃ (μ : Fin (Fintype.card V - 1) → ℝ) (Φ : Fin (Fintype.card V - 1) → V → ℝ),
      IsPiOrthonormalGenBasis W μ Φ ∧ ∀ i, Φ i ∈ meanZeroSubspace V := by
  let A : Matrix V V ℝ := centeringProj V * W * centeringProj V
  have hA_symm : A.IsSymm := by
    rw [IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, (isSymm_centeringProj V).eq, hW.eq,
      ← Matrix.mul_assoc]
  have hL_symm : (Matrix.toEuclideanLin A).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (by simpa [isHermitian_iff_isSymm] using hA_symm)
  have hinv : ∀ z ∈ meanZeroEuclideanSubspace V,
      Matrix.toEuclideanLin A z ∈ meanZeroEuclideanSubspace V := fun z _ ↦ by
    rw [mem_meanZeroEuclideanSubspace_iff]; change A *ᵥ WithLp.ofLp z ∈ meanZeroSubspace V
    dsimp [A]; rw [Matrix.mul_assoc, ← mulVec_mulVec]
    exact centeringProj_mulVec_mem_meanZeroSubspace _
  have hLX_symm : ((Matrix.toEuclideanLin A).restrict hinv).IsSymmetric :=
    hL_symm.restrict_invariant hinv
  have hfin := finrank_meanZeroEuclideanSubspace (V := V)
  let b := hLX_symm.eigenvectorBasis hfin
  let Φ : Fin (Fintype.card V - 1) → V → ℝ := fun i ↦ WithLp.ofLp (b i : EuclideanSpace ℝ V)
  have hΦ_mem : ∀ i, Φ i ∈ meanZeroSubspace V := fun i ↦
    (mem_meanZeroEuclideanSubspace_iff (b i).1).mp (b i).2
  refine ⟨hLX_symm.eigenvalues hfin, Φ,
    ⟨fun i ↦ IsCenteredGenEigenpair.of_mulVec_eq_smul
      (congrArg WithLp.ofLp (congrArg Subtype.val (hLX_symm.apply_eigenvectorBasis hfin i))),
      fun i j ↦ ?_, hLX_symm.eigenvalues_antitone hfin⟩, hΦ_mem⟩
  rw [centeringProj_mulVec_eq_self_of_sum_eq_zero V (mem_meanZeroSubspace_iff.mp (hΦ_mem j))]
  have hinner : ⟪(b i : EuclideanSpace ℝ V), (b j : EuclideanSpace ℝ V)⟫_ℝ = Φ i ⬝ᵥ Φ j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  exact hinner.symm.trans (orthonormal_iff_ite.mp b.orthonormal i j)
end PiOrthonormalBasisExists

/-! ### 3. Modal Decomposition, Spectral Formulas, and Counterexamples -/
section ModalDecomposition
variable {V : Type*} [Fintype V] [DecidableEq V] {W : Matrix V V ℝ}
  {μ : Fin (Fintype.card V - 1) → ℝ} {Φ : Fin (Fintype.card V - 1) → V → ℝ}
/-- Modal coefficient $\alpha_i(v) = v^\top \Pi \Phi_i$ of `v` along mode `i`. -/
noncomputable def piModalCoeff {ι : Type*} (Ψ : ι → V → ℝ) (v : V → ℝ) (i : ι) : ℝ :=
  v ⬝ᵥ (centeringProj V *ᵥ Ψ i)
lemma piModalCoeff_def {ι : Type*} (Ψ : ι → V → ℝ) (v : V → ℝ) (i : ι) :
    piModalCoeff Ψ v i = v ⬝ᵥ (centeringProj V *ᵥ Ψ i) := rfl
@[simp, grind =] lemma piModalCoeff_apply {ι : Type*} (Ψ : ι → V → ℝ) (v : V → ℝ) (i : ι) :
    piModalCoeff Ψ v i = v ⬝ᵥ (centeringProj V *ᵥ Ψ i) := rfl
/-- Centering `v` leaves every modal coefficient `piModalCoeff Ψ v i` unchanged. -/
theorem piModalCoeff_centerVec {ι : Type*} (Ψ : ι → V → ℝ) (v : V → ℝ) (i : ι) :
    piModalCoeff Ψ (ProbabilityTheory.centerVec v) i = piModalCoeff Ψ v i := by
  rw [piModalCoeff_def, piModalCoeff_def, ← centeringProj_mulVec_eq_centerVec,
    dotProduct_centeringProj_left_right]
/-- The all-ones vector has zero modal coefficient along every mode. -/
theorem piModalCoeff_one {ι : Type*} (Ψ : ι → V → ℝ) (i : ι) :
    piModalCoeff Ψ (1 : V → ℝ) i = 0 := by simp [dotProduct, sum_centeringProj_mulVec]
private noncomputable def centerVecEuclidean (v : V → ℝ) : meanZeroEuclideanSubspace V :=
  ⟨WithLp.toLp 2 (ProbabilityTheory.centerVec v),
    (mem_meanZeroEuclideanSubspace_iff _).mpr (centerVec_mem_meanZeroSubspace v)⟩
private noncomputable def IsPiOrthonormalGenBasis.toOrthonormalBasis
    (hB : IsPiOrthonormalGenBasis W μ Φ) :
    OrthonormalBasis (Fin (Fintype.card V - 1)) ℝ (meanZeroEuclideanSubspace V) := by
  let ψ : Fin (Fintype.card V - 1) → meanZeroEuclideanSubspace V := fun i ↦
    ⟨WithLp.toLp 2 (centeringProj V *ᵥ Φ i),
      (mem_meanZeroEuclideanSubspace_iff _).mpr (centeringProj_mulVec_mem_meanZeroSubspace (Φ i))⟩
  have horth : Orthonormal ℝ ψ := by
    rw [orthonormal_iff_ite]; intro i j
    change ⟪WithLp.toLp 2 (centeringProj V *ᵥ Φ i),
      WithLp.toLp 2 (centeringProj V *ᵥ Φ j)⟫_ℝ = if i = j then 1 else 0
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    exact hB.centeringProj_dotProduct_centeringProj i j
  exact OrthonormalBasis.mk horth (horth.linearIndependent.span_eq_top_of_card_eq_finrank'
    (by simp [finrank_meanZeroEuclideanSubspace])).ge
private lemma IsPiOrthonormalGenBasis.coe_toOrthonormalBasis (hB : IsPiOrthonormalGenBasis W μ Φ)
    (i : Fin (Fintype.card V - 1)) :
    (hB.toOrthonormalBasis i : EuclideanSpace ℝ V) = WithLp.toLp 2 (centeringProj V *ᵥ Φ i) := by
  dsimp [IsPiOrthonormalGenBasis.toOrthonormalBasis]; rw [OrthonormalBasis.coe_mk]
private lemma IsPiOrthonormalGenBasis.inner_toOrthonormalBasis (hB : IsPiOrthonormalGenBasis W μ Φ)
    (v : V → ℝ) (i : Fin (Fintype.card V - 1)) :
    ⟪hB.toOrthonormalBasis i, centerVecEuclidean v⟫_ℝ = piModalCoeff Φ v i := by
  change ⟪(hB.toOrthonormalBasis i : EuclideanSpace ℝ V),
    WithLp.toLp 2 (ProbabilityTheory.centerVec v)⟫_ℝ = piModalCoeff Φ v i
  rw [hB.coe_toOrthonormalBasis i, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    ← piModalCoeff_centerVec Φ v i, piModalCoeff_def]
/-- Centered modal expansion:
`centerVec v = ∑ i, piModalCoeff Φ v i • (centeringProj V *ᵥ Φ i)`. -/
theorem IsPiOrthonormalGenBasis.centerVec_eq_sum (hB : IsPiOrthonormalGenBasis W μ Φ) (v : V → ℝ) :
    ProbabilityTheory.centerVec v = ∑ i, piModalCoeff Φ v i • (centeringProj V *ᵥ Φ i) := by
  have hval := congrArg (fun z : meanZeroEuclideanSubspace V ↦ WithLp.ofLp z.1)
    (hB.toOrthonormalBasis.sum_repr' (centerVecEuclidean v))
  change _ = ProbabilityTheory.centerVec v at hval; rw [← hval]; ext u
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, hB.inner_toOrthonormalBasis v, hB.coe_toOrthonormalBasis]
/-- Every vector `v : V → ℝ` decomposes into its modal expansion in `centeringProj V *ᵥ Φ i` plus
its constant mean `sampleMean v • 1`. -/
theorem IsPiOrthonormalGenBasis.eq_sum_add_sampleMean (hB : IsPiOrthonormalGenBasis W μ Φ)
    (v : V → ℝ) :
    v = (∑ i, piModalCoeff Φ v i • (centeringProj V *ᵥ Φ i)) +
      ProbabilityTheory.sampleMean v • (1 : V → ℝ) := by
  rw [← hB.centerVec_eq_sum v]; ext u; simp [ProbabilityTheory.centerVec_apply]
/-- The projected generalized basis vectors `centeringProj V *ᵥ Φ i` span `meanZeroSubspace V`. -/
theorem IsPiOrthonormalGenBasis.span_centeringProj_eq_meanZeroSubspace
    (hB : IsPiOrthonormalGenBasis W μ Φ) :
    Submodule.span ℝ (Set.range fun i ↦ centeringProj V *ᵥ Φ i) = meanZeroSubspace V := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx ↦ ?_
  · rintro _ ⟨i, rfl⟩; exact centeringProj_mulVec_mem_meanZeroSubspace (Φ i)
  · rw [← centerVec_eq_self_of_mem_meanZeroSubspace hx, hB.centerVec_eq_sum x]
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
/-- Parseval identity: `centerVec v ⬝ᵥ centerVec v = ∑ i, piModalCoeff Φ v i ^ 2`. -/
theorem IsPiOrthonormalGenBasis.dotProduct_centerVec_self_eq_sum_sq
    (hB : IsPiOrthonormalGenBasis W μ Φ) (v : V → ℝ) :
    ProbabilityTheory.centerVec v ⬝ᵥ ProbabilityTheory.centerVec v =
      ∑ i, piModalCoeff Φ v i ^ 2 := by
  have hp := hB.toOrthonormalBasis.sum_sq_norm_inner_right (centerVecEuclidean v)
  simp only [Real.norm_eq_abs, sq_abs, hB.inner_toOrthonormalBasis v] at hp
  have hn : ‖centerVecEuclidean v‖ ^ 2 =
      ProbabilityTheory.centerVec v ⬝ᵥ ProbabilityTheory.centerVec v := by
    change ‖WithLp.toLp 2 (ProbabilityTheory.centerVec v)‖ ^ 2 = _
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  linarith
/-- `∑ i, piModalCoeff Φ v i ^ 2 = 0` holds if and only if `centerVec v = 0`. -/
theorem IsPiOrthonormalGenBasis.sum_sq_piModalCoeff_eq_zero_iff
    (hB : IsPiOrthonormalGenBasis W μ Φ) (v : V → ℝ) :
    (∑ i, piModalCoeff Φ v i ^ 2) = 0 ↔ ProbabilityTheory.centerVec v = 0 := by
  rw [← hB.dotProduct_centerVec_self_eq_sum_sq v]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hsq : ∑ u : V, ProbabilityTheory.centerVec v u ^ 2 = 0 := by simpa [dotProduct, sq] using h
  ext u
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
    hsq u (Finset.mem_univ u))
/-- `∑ i, piModalCoeff Φ v i ^ 2 ≠ 0` holds if and only if `centerVec v ≠ 0`. -/
theorem IsPiOrthonormalGenBasis.sum_sq_piModalCoeff_ne_zero_iff
    (hB : IsPiOrthonormalGenBasis W μ Φ) (v : V → ℝ) :
    (∑ i, piModalCoeff Φ v i ^ 2) ≠ 0 ↔ ProbabilityTheory.centerVec v ≠ 0 :=
  not_congr (hB.sum_sq_piModalCoeff_eq_zero_iff v)
/-- Spectral diagonalization of the centered quadratic form:
`centerVec v ⬝ᵥ (W *ᵥ centerVec v) = ∑ i, piModalCoeff Φ v i ^ 2 * μ i`. -/
theorem IsPiOrthonormalGenBasis.dotProduct_centerVec_mulVec_eq_sum
    (hB : IsPiOrthonormalGenBasis W μ Φ) (v : V → ℝ) :
    ProbabilityTheory.centerVec v ⬝ᵥ (W *ᵥ ProbabilityTheory.centerVec v) =
      ∑ i, piModalCoeff Φ v i ^ 2 * μ i := by
  let x := ProbabilityTheory.centerVec v
  have hx_proj : centeringProj V *ᵥ x = x :=
    centeringProj_mulVec_eq_self_of_sum_eq_zero V (ProbabilityTheory.sum_centerVec v)
  have hsand : x ⬝ᵥ (W *ᵥ x) = x ⬝ᵥ ((centeringProj V * W * centeringProj V) *ᵥ x) := by
    conv_lhs => rw [← hx_proj]
    rw [centeringProj_mulVec_dotProduct, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have hmul : (centeringProj V * W * centeringProj V) *ᵥ x =
      ∑ j, (piModalCoeff Φ v j * μ j) • (centeringProj V *ᵥ Φ j) := by
    change (centeringProj V * W * centeringProj V) *ᵥ ProbabilityTheory.centerVec v = _
    rw [hB.centerVec_eq_sum v, mulVec_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mulVec_smul, (hB.eigenpair j).mulVec_centeringProj, smul_smul]
  change x ⬝ᵥ (W *ᵥ x) = _; rw [hsand, hmul, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dotProduct_smul, smul_eq_mul, ← piModalCoeff_def, piModalCoeff_centerVec]; ring
/-- Spectral representation of the unnormalized centered Rayleigh quotient. -/
theorem IsPiOrthonormalGenBasis.centeringProj_rayleigh_eq_sum_div
    (hB : IsPiOrthonormalGenBasis W μ Φ) (v : V → ℝ) :
    ((centeringProj V *ᵥ v) ⬝ᵥ (W *ᵥ (centeringProj V *ᵥ v))) /
        ((centeringProj V *ᵥ v) ⬝ᵥ (centeringProj V *ᵥ v)) =
      (∑ i, piModalCoeff Φ v i ^ 2 * μ i) / ∑ i, piModalCoeff Φ v i ^ 2 := by
  rw [centeringProj_mulVec_eq_centerVec, hB.dotProduct_centerVec_mulVec_eq_sum v,
    hB.dotProduct_centerVec_self_eq_sum_sq v]
/-- Spectral formula for Moran's $\mathcal{I}$:
`moranI W v = (|V| / moranTotalWeight W) * ((∑ i, α_i^2 μ_i) / (∑ i, α_i^2))`. -/
theorem IsPiOrthonormalGenBasis.moranI_eq_card_div_moranTotalWeight_mul_sum
    (hB : IsPiOrthonormalGenBasis W μ Φ) (v : V → ℝ) :
    moranI W v = ((Fintype.card V : ℝ) / moranTotalWeight W) *
        ((∑ i, piModalCoeff Φ v i ^ 2 * μ i) / ∑ i, piModalCoeff Φ v i ^ 2) := by
  rw [moranI_eq_centeringProj, hB.centeringProj_rayleigh_eq_sum_div v]
/-- Equivalent average-degree spectral formula for Moran's $\mathcal{I}$. -/
theorem IsPiOrthonormalGenBasis.moranI_eq_sum_div_moranAvgDegree
    (hB : IsPiOrthonormalGenBasis W μ Φ) (v : V → ℝ) :
    moranI W v =
      ((∑ i, piModalCoeff Φ v i ^ 2 * μ i) / ∑ i, piModalCoeff Φ v i ^ 2) / moranAvgDegree W := by
  rw [moranI_eq_div_moranAvgDegree_mul_rayleighQuotient, rayleighQuotient_def,
    ← centeringProj_mulVec_eq_centerVec, hB.centeringProj_rayleigh_eq_sum_div v]
/-- When `moranTotalWeight W = Fintype.card V`, `moranI W v` equals the unprefactored modal
Rayleigh quotient. -/
theorem IsPiOrthonormalGenBasis.moranI_eq_sum_div_of_moranTotalWeight_eq_card [Nonempty V]
    (hB : IsPiOrthonormalGenBasis W μ Φ) (hw : moranTotalWeight W = (Fintype.card V : ℝ))
    (v : V → ℝ) :
    moranI W v = (∑ i, piModalCoeff Φ v i ^ 2 * μ i) / ∑ i, piModalCoeff Φ v i ^ 2 := by
  rw [hB.moranI_eq_card_div_moranTotalWeight_mul_sum v, hw,
    div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
/-- For any doubly stochastic matrix `W` on a nonempty vertex set, `moranI W v` equals the
unprefactored modal Rayleigh quotient. -/
theorem IsPiOrthonormalGenBasis.moranI_eq_sum_div_of_mem_doublyStochastic [Nonempty V]
    (hB : IsPiOrthonormalGenBasis W μ Φ) (hW : W ∈ doublyStochastic ℝ V) (v : V → ℝ) :
    moranI W v = (∑ i, piModalCoeff Φ v i ^ 2 * μ i) / ∑ i, piModalCoeff Φ v i ^ 2 :=
  hB.moranI_eq_sum_div_of_moranTotalWeight_eq_card (moranTotalWeight_of_mem_doublyStochastic hW) v
end ModalDecomposition

section ErratumFiveCounterexamples
/-- On `K₃` (`Fin 3`) with `v = ![1, -1, 0]`, `moranI W v = -1 / 2` whereas the unnormalized
centered Rayleigh quotient is `-1`. -/
theorem moranI_ne_centeredRayleigh_counterexample :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ),
      W.IsSymm ∧ W ≠ 0 ∧ ProbabilityTheory.centerVec v ≠ 0 ∧ moranI W v ≠
          ((centeringProj (Fin 3) *ᵥ v) ⬝ᵥ (W *ᵥ (centeringProj (Fin 3) *ᵥ v))) /
            ((centeringProj (Fin 3) *ᵥ v) ⬝ᵥ (centeringProj (Fin 3) *ᵥ v)) := by
  let W : Matrix (Fin 3) (Fin 3) ℝ := (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ
  let v : Fin 3 → ℝ := ![(1 : ℝ), -1, 0]
  have hv_mem : v ∈ meanZeroSubspace (Fin 3) := by
    rw [mem_meanZeroSubspace_iff, Fin.sum_univ_three]; norm_num [v]
  have hv_proj : centeringProj (Fin 3) *ᵥ v = v :=
    centeringProj_mulVec_eq_self_of_sum_eq_zero (Fin 3) (mem_meanZeroSubspace_iff.mp hv_mem)
  refine ⟨W, v, (⊤ : SimpleGraph (Fin 3)).isSymm_adjMatrix, ?_, ?_, ?_⟩
  · intro h0; have h := congr_fun (congr_fun h0 0) 1; simp [W] at h
  · rw [centerVec_eq_self_of_mem_meanZeroSubspace hv_mem]
    intro h0; have h := congr_fun h0 0; norm_num [v] at h
  · rw [hv_proj, moranI_of_mem_meanZeroSubspace W hv_mem,
      moranTotalWeight_adjMatrix (⊤ : SimpleGraph (Fin 3))]
    have hcard : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
    rw [hcard]
    simp only [W, v, dotProduct, mulVec, Fin.sum_univ_three, Fin.isValue,
      SimpleGraph.adjMatrix_apply, SimpleGraph.top_adj, ne_eq]; norm_num
/-- On `Fin 3`, the nonzero vector `v = 1` has vanishing modal denominator
`∑ i, (v ⬝ᵥ (centeringProj (Fin 3) *ᵥ Φ i)) ^ 2 = 0`. -/
theorem exists_ne_zero_sum_sq_piModalCoeff_eq_zero
    (Φ : Fin (Fintype.card (Fin 3) - 1) → Fin 3 → ℝ) :
    ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ ∑ i, (v ⬝ᵥ (centeringProj (Fin 3) *ᵥ Φ i)) ^ 2 = 0 := by
  refine ⟨1, fun h0 ↦ by have h := congr_fun h0 0; norm_num at h, ?_⟩
  simp_rw [← piModalCoeff_apply, piModalCoeff_one]; simp
/-- On `K₃` (symmetric with constant rowsum `2`), `Φ = ![2, 0, 1]` satisfies
`IsCenteredGenEigenpair W (-1) Φ` and `centeringProj (Fin 3) *ᵥ Φ ≠ 0`, yet
`W *ᵥ Φ ≠ (-1 : ℝ) • Φ`. -/
theorem exists_isCenteredGenEigenpair_const_rowsum_not_eigenvector :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℝ) (Φ : Fin 3 → ℝ),
      W.IsSymm ∧ W *ᵥ (1 : Fin 3 → ℝ) = (2 : ℝ) • (1 : Fin 3 → ℝ) ∧
        centeringProj (Fin 3) *ᵥ Φ ≠ 0 ∧ IsCenteredGenEigenpair W (-1) Φ ∧
        W *ᵥ Φ ≠ (-1 : ℝ) • Φ := by
  let W : Matrix (Fin 3) (Fin 3) ℝ := (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ
  let Φ : Fin 3 → ℝ := ![(2 : ℝ), 0, 1]
  have hproj : centeringProj (Fin 3) *ᵥ Φ = ![(1 : ℝ), -1, 0] := by
    ext i; fin_cases i <;>
      simp [Φ, centeringProj_mulVec_apply, Fin.sum_univ_three] <;> norm_num
  refine ⟨W, Φ, (⊤ : SimpleGraph (Fin 3)).isSymm_adjMatrix, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [W, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  · rw [hproj]; intro h0; have h := congr_fun h0 0; norm_num at h
  · rw [isCenteredGenEigenpair_iff, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hproj]
    have hW : W *ᵥ ![(1 : ℝ), -1, 0] = ![(-1 : ℝ), 1, 0] := by
      ext i; fin_cases i <;> simp [W, mulVec, dotProduct, Fin.sum_univ_three]
    rw [hW]; ext i; fin_cases i <;> simp [centeringProj_mulVec_apply, Fin.sum_univ_three]
  · intro heig; have h0 := congr_fun heig 0
    simp [W, Φ, mulVec, dotProduct, Fin.sum_univ_three] at h0; norm_num at h0
end ErratumFiveCounterexamples

/-! ### 4. Achievable Moran Intervals, Constant-Rowsum Reduction, and Walk Symmetrization -/
section AchievableIntervals
variable {V : Type*} [Fintype V] [DecidableEq V] {W : Matrix V V ℝ}
  {μ : Fin (Fintype.card V - 1) → ℝ} {Φ : Fin (Fintype.card V - 1) → V → ℝ}
/-- At each basis vector `Φ j`, `moranI W (Φ j) = (|V| / moranTotalWeight W) * μ j`. -/
theorem IsPiOrthonormalGenBasis.moranI_apply (hB : IsPiOrthonormalGenBasis W μ Φ)
    (j : Fin (Fintype.card V - 1)) :
    moranI W (Φ j) = ((Fintype.card V : ℝ) / moranTotalWeight W) * μ j := by
  rw [hB.moranI_eq_card_div_moranTotalWeight_mul_sum (Φ j)]
  simp_rw [piModalCoeff_apply, hB.dotProduct_centeringProj j]; simp
/-- At each projected basis vector `Π Φ j`, `moranI W (Π Φ j) = (|V| / moranTotalWeight W) * μ j`.
-/
theorem IsPiOrthonormalGenBasis.moranI_centeringProj_apply (hB : IsPiOrthonormalGenBasis W μ Φ)
    (j : Fin (Fintype.card V - 1)) :
    moranI W (centeringProj V *ᵥ Φ j) = ((Fintype.card V : ℝ) / moranTotalWeight W) * μ j := by
  rw [moranI_centeringProj, hB.moranI_apply j]
private lemma moranI_two_mode_combo (hB : IsPiOrthonormalGenBasis W μ Φ)
    {i j : Fin (Fintype.card V - 1)} (hij : i ≠ j) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : 0 ≤ 1 - t) :
    let x := Real.sqrt t • (centeringProj V *ᵥ Φ i) + Real.sqrt (1 - t) • (centeringProj V *ᵥ Φ j)
    x ∈ meanZeroSubspace V ∧ x ⬝ᵥ x = 1 ∧
      moranI W x = ((Fintype.card V : ℝ) / moranTotalWeight W) * (t * μ i + (1 - t) * μ j) := by
  intro x
  have hx_mem : x ∈ meanZeroSubspace V :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (centeringProj_mulVec_mem_meanZeroSubspace (Φ i)))
      (Submodule.smul_mem _ _ (centeringProj_mulVec_mem_meanZeroSubspace (Φ j)))
  have hα : ∀ k, piModalCoeff Φ x k =
      (if k = i then Real.sqrt t else 0) + (if k = j then Real.sqrt (1 - t) else 0) := fun k ↦ by
    rw [piModalCoeff_def]; dsimp only [x]
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      hB.centeringProj_dotProduct_centeringProj i k,
      hB.centeringProj_dotProduct_centeringProj j k]
    by_cases h1 : k = i
    · subst h1; simp [hij, hij.symm]
    · by_cases h2 : k = j
      · subst h2; simp [h1, Ne.symm h1]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  have hα_sq : ∀ k, piModalCoeff Φ x k ^ 2 =
      (if k = i then t else 0) + (if k = j then 1 - t else 0) := fun k ↦ by
    rw [hα k]; by_cases h1 : k = i
    · subst h1; simp [hij, Real.sq_sqrt ht0]
    · by_cases h2 : k = j
      · subst h2; simp [h1, Real.sq_sqrt ht1]
      · simp [h1, h2]
  have hsum_sq : ∑ k, piModalCoeff Φ x k ^ 2 = 1 := by
    simp_rw [hα_sq]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ i), ite_eq_left (Finset.mem_univ j)]; ring
  have hnorm : x ⬝ᵥ x = 1 := by
    have hc := hB.dotProduct_centerVec_self_eq_sum_sq x
    rwa [centerVec_eq_self_of_mem_meanZeroSubspace hx_mem, hsum_sq] at hc
  have hsum_μ : ∑ k, piModalCoeff Φ x k ^ 2 * μ k = t * μ i + (1 - t) * μ j := by
    have hterm : ∀ k, piModalCoeff Φ x k ^ 2 * μ k =
        (if k = i then t * μ i else 0) + (if k = j then (1 - t) * μ j else 0) := fun k ↦ by
      rw [hα_sq k]; by_cases h1 : k = i
      · subst h1; simp [hij]
      · by_cases h2 : k = j
        · subst h2; simp [h1]
        · simp [h1, h2]
    simp_rw [hterm]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ i), ite_eq_left (Finset.mem_univ j)]
  exact ⟨hx_mem, hnorm, by
    rw [hB.moranI_eq_card_div_moranTotalWeight_mul_sum x, hsum_sq, hsum_μ, div_one]⟩
/-- For `2 ≤ Fintype.card V` and any $\Pi$-orthonormal generalized eigenbasis `(μ, Φ)` of `W`,
`moranRange W` equals
`[(|V| / moranTotalWeight W) * μ_{n-2}, (|V| / moranTotalWeight W) * μ_0]`. -/
theorem IsPiOrthonormalGenBasis.moranRange_eq_Icc (hcard : 2 ≤ Fintype.card V)
    (hB : IsPiOrthonormalGenBasis W μ Φ) :
    moranRange W = Set.Icc
        (((Fintype.card V : ℝ) / moranTotalWeight W) * μ ⟨Fintype.card V - 2, by omega⟩)
        (((Fintype.card V : ℝ) / moranTotalWeight W) * μ ⟨0, by omega⟩) := by
  let i_max : Fin (Fintype.card V - 1) := ⟨0, by omega⟩
  let i_min : Fin (Fintype.card V - 1) := ⟨Fintype.card V - 2, by omega⟩
  set s : ℝ := (Fintype.card V : ℝ) / moranTotalWeight W
  have hs_nn : 0 ≤ s := div_nonneg (Nat.cast_nonneg _) (moranTotalWeight_nonneg W)
  have hμ_le : ∀ i, μ i ≤ μ i_max := fun i ↦ hB.antitone (by simp [i_max, Fin.le_def])
  have hμ_ge : ∀ i, μ i_min ≤ μ i := fun i ↦
    hB.antitone (by simp only [i_min, Fin.le_def]; have := i.2; omega)
  refine Set.Subset.antisymm ?_ ?_
  · rintro r ⟨x, hx_mem, hx_ne, rfl⟩
    have hcx_ne : ProbabilityTheory.centerVec x ≠ 0 := by
      rwa [centerVec_eq_self_of_mem_meanZeroSubspace hx_mem]
    have hD_pos : 0 < ∑ i, piModalCoeff Φ x i ^ 2 :=
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).lt_of_ne'
        ((hB.sum_sq_piModalCoeff_ne_zero_iff x).mpr hcx_ne)
    have hlow : μ i_min ≤ (∑ i, piModalCoeff Φ x i ^ 2 * μ i) / ∑ i, piModalCoeff Φ x i ^ 2 := by
      rw [le_div_iff₀ hD_pos, mul_comm, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hμ_ge i) (sq_nonneg _)
    have hup : (∑ i, piModalCoeff Φ x i ^ 2 * μ i) / ∑ i, piModalCoeff Φ x i ^ 2 ≤ μ i_max := by
      rw [div_le_iff₀ hD_pos, mul_comm (μ i_max), Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hμ_le i) (sq_nonneg _)
    rw [hB.moranI_eq_card_div_moranTotalWeight_mul_sum x]
    exact ⟨mul_le_mul_of_nonneg_left hlow hs_nn, mul_le_mul_of_nonneg_left hup hs_nn⟩
  · rintro r ⟨hr_lo, hr_hi⟩
    rcases eq_or_lt_of_le (hr_lo.trans hr_hi) with heq | hlt
    · have hr_eq : r = s * μ i_max := le_antisymm hr_hi (heq ▸ hr_lo)
      rw [hr_eq, ← hB.moranI_centeringProj_apply i_max]
      exact ⟨centeringProj V *ᵥ Φ i_max, centeringProj_mulVec_mem_meanZeroSubspace (Φ i_max),
        hB.centeringProj_ne_zero i_max, rfl⟩
    · have hs_pos : 0 < s := by by_contra hs0; simp [le_antisymm (not_lt.mp hs0) hs_nn] at hlt
      have hμ_lt : μ i_min < μ i_max := lt_of_mul_lt_mul_left hlt hs_nn
      let t : ℝ := (r / s - μ i_min) / (μ i_max - μ i_min)
      have ht0 : 0 ≤ t := div_nonneg (by rw [sub_nonneg, le_div_iff₀' hs_pos]; exact hr_lo)
        (sub_nonneg.mpr hμ_lt.le)
      have ht1 : 0 ≤ 1 - t := by
        have h1 : t ≤ 1 := by
          rw [div_le_one (sub_pos.mpr hμ_lt)]; linarith [(div_le_iff₀' hs_pos).mpr hr_hi]
        linarith
      obtain ⟨hx_mem, hx_norm, hx_I⟩ :=
        moranI_two_mode_combo hB (fun h : i_max = i_min ↦ (h ▸ hμ_lt).false) ht0 ht1
      refine ⟨_, hx_mem, fun h0 ↦ by simp [h0] at hx_norm, ?_⟩
      have hlin : t * μ i_max + (1 - t) * μ i_min = r / s := by
        dsimp [t]; field_simp [sub_ne_zero.mpr hμ_lt.ne']; ring
      rw [hx_I, hlin, mul_div_cancel₀ _ hs_pos.ne']
/-- Maximum of `moranRange W` is `(|V| / moranTotalWeight W) * μ_0`. -/
theorem IsPiOrthonormalGenBasis.isGreatest_moranRange (hcard : 2 ≤ Fintype.card V)
    (hB : IsPiOrthonormalGenBasis W μ Φ) :
    IsGreatest (moranRange W) (((Fintype.card V : ℝ) / moranTotalWeight W) * μ ⟨0, by omega⟩) := by
  rw [hB.moranRange_eq_Icc hcard]
  exact isGreatest_Icc (mul_le_mul_of_nonneg_left (hB.antitone (by simp [Fin.le_def]))
    (div_nonneg (Nat.cast_nonneg _) (moranTotalWeight_nonneg W)))
/-- Minimum of `moranRange W` is `(|V| / moranTotalWeight W) * μ_{n-2}`. -/
theorem IsPiOrthonormalGenBasis.isLeast_moranRange (hcard : 2 ≤ Fintype.card V)
    (hB : IsPiOrthonormalGenBasis W μ Φ) :
    IsLeast (moranRange W)
      (((Fintype.card V : ℝ) / moranTotalWeight W) * μ ⟨Fintype.card V - 2, by omega⟩) := by
  rw [hB.moranRange_eq_Icc hcard]
  exact isLeast_Icc (mul_le_mul_of_nonneg_left (hB.antitone (by simp [Fin.le_def]))
    (div_nonneg (Nat.cast_nonneg _) (moranTotalWeight_nonneg W)))
end AchievableIntervals

section RowsumAndSymmPart
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- The sandwiched operator `Π W Π` annihilates the all-ones vector `1` for any `W`. -/
theorem centeringProj_mul_mul_centeringProj_mulVec_one (W : Matrix V V ℝ) :
    (centeringProj V * W * centeringProj V) *ᵥ (1 : V → ℝ) = 0 := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, centeringProj_mulVec_one, mulVec_zero,
    mulVec_zero]
/-- When symmetric `W` has constant rowsum `W *ᵥ 1 = k • 1`, `centeringProj V` commutes with `W`. -/
theorem centeringProj_mul_comm_of_isSymm_mulVec_one {W : Matrix V V ℝ} {k : ℝ} (hW : W.IsSymm)
    (hrow : W *ᵥ (1 : V → ℝ) = k • (1 : V → ℝ)) :
    centeringProj V * W = W * centeringProj V := by
  have hsum_row : ∀ i : V, ∑ u : V, W i u = k := fun i ↦ by
    simpa [mulVec, dotProduct] using congr_fun hrow i
  have hsum_col : ∀ j : V, ∑ u : V, W u j = k := fun j ↦ by
    have htr : ∀ u : V, W u j = W j u := fun u ↦ hW.apply j u
    simp_rw [htr]; exact hsum_row j
  ext i j
  simp only [Matrix.mul_apply, centeringProj_apply, sub_mul, mul_sub, Finset.sum_sub_distrib,
    ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, ← Finset.sum_mul, hsum_col j, hsum_row i]
  ring
/-- When symmetric `W` has constant rowsum `k`, `Π W Π = W Π`. -/
theorem centeringProj_mul_mul_centeringProj_of_isSymm {W : Matrix V V ℝ} {k : ℝ} (hW : W.IsSymm)
    (hrow : W *ᵥ (1 : V → ℝ) = k • (1 : V → ℝ)) :
    centeringProj V * W * centeringProj V = W * centeringProj V := by
  rw [centeringProj_mul_comm_of_isSymm_mulVec_one hW hrow, Matrix.mul_assoc,
    centeringProj_mul_centeringProj]
/-- Constant-rowsum generalized-eigenvector reduction: for symmetric `W` with constant rowsum
`W *ᵥ 1 = k • 1` and `x ∈ meanZeroSubspace V`, `W *ᵥ x = μ • x ↔ IsCenteredGenEigenpair W μ x`. -/
theorem mulVec_eq_smul_iff_isCenteredGenEigenpair {W : Matrix V V ℝ} {k μ : ℝ} (hW : W.IsSymm)
    (hrow : W *ᵥ (1 : V → ℝ) = k • (1 : V → ℝ)) {x : V → ℝ} (hx : x ∈ meanZeroSubspace V) :
    W *ᵥ x = μ • x ↔ IsCenteredGenEigenpair W μ x := by
  have hproj : centeringProj V *ᵥ x = x :=
    centeringProj_mulVec_eq_self_of_sum_eq_zero V (mem_meanZeroSubspace_iff.mp hx)
  rw [isCenteredGenEigenpair_iff, centeringProj_mul_mul_centeringProj_of_isSymm hW hrow,
    ← mulVec_mulVec, hproj]
end RowsumAndSymmPart

/-- The symmetric part `(1 / 2) • (P + Pᵀ)` of any real square matrix is symmetric. -/
theorem isSymm_symmPart {U : Type*} (P : Matrix U U ℝ) : ((1 / 2 : ℝ) • (P + Pᵀ)).IsSymm := by
  rw [IsSymm, transpose_smul, transpose_add, transpose_transpose, add_comm]
/-- For any entrywise nonnegative matrix `P`, the achievable Moran range of `P` equals that of its
symmetric part `(1 / 2) • (P + Pᵀ)`. -/
theorem moranRange_eq_moranRange_symmPart {U : Type*} [Fintype U] {P : Matrix U U ℝ}
    (hP : ∀ i j, 0 ≤ P i j) :
    moranRange P = moranRange ((1 / 2 : ℝ) • (P + Pᵀ)) := by
  ext r; simp only [mem_moranRange_iff, moranI_symmPart_of_nonneg hP]

section WalkMatrixMoranRange
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
private lemma walkMatrix_nonneg (i j : V) : 0 ≤ G.walkMatrix i j := by
  rw [walkMatrix_apply, adjMatrix_apply]
  refine div_nonneg ?_ (Nat.cast_nonneg _); split_ifs <;> norm_num
/-- For any finite simple graph `G`, `moranRange G.walkMatrix` coincides with the Moran range of
`(1 / 2) • (G.walkMatrix + G.walkMatrixᵀ)`. -/
theorem moranRange_walkMatrix_eq_symmPart : moranRange G.walkMatrix =
      moranRange ((1 / 2 : ℝ) • (G.walkMatrix + G.walkMatrixᵀ)) :=
  moranRange_eq_moranRange_symmPart (walkMatrix_nonneg G)
/-- For any finite simple graph `G` with `2 ≤ |V|`, `moranRange G.walkMatrix` is the closed
generalized eigenvalue interval of `(1 / 2) • (G.walkMatrix + G.walkMatrixᵀ)`. -/
theorem moranRange_walkMatrix_eq_Icc [DecidableEq V]
    {μ : Fin (Fintype.card V - 1) → ℝ} {Φ : Fin (Fintype.card V - 1) → V → ℝ}
    (hcard : 2 ≤ Fintype.card V)
    (hB : IsPiOrthonormalGenBasis ((1 / 2 : ℝ) • (G.walkMatrix + G.walkMatrixᵀ)) μ Φ) :
    moranRange G.walkMatrix = Set.Icc
        (((Fintype.card V : ℝ) / moranTotalWeight G.walkMatrix) *
          μ ⟨Fintype.card V - 2, by omega⟩)
        (((Fintype.card V : ℝ) / moranTotalWeight G.walkMatrix) * μ ⟨0, by omega⟩) := by
  rw [moranRange_walkMatrix_eq_symmPart G, hB.moranRange_eq_Icc hcard,
    moranTotalWeight_symmPart_of_nonneg (walkMatrix_nonneg G)]
/-- When `G` has no isolated vertices (`∀ i, 0 < G.degree i`), `G.walkMatrix` is row-stochastic and
`moranRange G.walkMatrix = [μ_{n-2}, μ_0]` with unit prefactor. -/
theorem moranRange_walkMatrix_eq_Icc_of_pos_degree [DecidableEq V]
    {μ : Fin (Fintype.card V - 1) → ℝ} {Φ : Fin (Fintype.card V - 1) → V → ℝ}
    (hcard : 2 ≤ Fintype.card V) (hdeg : ∀ i, 0 < G.degree i)
    (hB : IsPiOrthonormalGenBasis ((1 / 2 : ℝ) • (G.walkMatrix + G.walkMatrixᵀ)) μ Φ) :
    moranRange G.walkMatrix =
      Set.Icc (μ ⟨Fintype.card V - 2, by omega⟩) (μ ⟨0, by omega⟩) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [moranRange_walkMatrix_eq_Icc G hcard hB,
    moranTotalWeight_of_mem_rowStochastic (G.walkMatrix_mem_rowStochastic hdeg),
    div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul, one_mul]
end WalkMatrixMoranRange

/-! ### 5. Superlevel/Sublevel Sets, Spectral-Gap Localization, and Near-Zero Non-Uniqueness -/

section LevelSetsBasic
variable {V : Type*} [Fintype V]
/-- Unit mean-zero superlevel set $X^+(c) = \{x \in X : x^\top x = 1 \text{ and } c \le
\mathcal{I}(x; W)\}$. -/
def moranSuperlevel (W : Matrix V V ℝ) (c : ℝ) : Set (V → ℝ) :=
  {x | x ∈ meanZeroSubspace V ∧ x ⬝ᵥ x = 1 ∧ c ≤ moranI W x}
lemma moranSuperlevel_def (W : Matrix V V ℝ) (c : ℝ) :
    moranSuperlevel W c = {x | x ∈ meanZeroSubspace V ∧ x ⬝ᵥ x = 1 ∧ c ≤ moranI W x} := rfl
@[simp, grind =] theorem mem_moranSuperlevel_iff {W : Matrix V V ℝ} {c : ℝ} {x : V → ℝ} :
    x ∈ moranSuperlevel W c ↔ x ∈ meanZeroSubspace V ∧ x ⬝ᵥ x = 1 ∧ c ≤ moranI W x := Iff.rfl
/-- Unit mean-zero sublevel set $X^-(c) = \{x \in X : x^\top x = 1 \text{ and }
\mathcal{I}(x; W) \le c\}$. -/
def moranSublevel (W : Matrix V V ℝ) (c : ℝ) : Set (V → ℝ) :=
  {x | x ∈ meanZeroSubspace V ∧ x ⬝ᵥ x = 1 ∧ moranI W x ≤ c}
lemma moranSublevel_def (W : Matrix V V ℝ) (c : ℝ) :
    moranSublevel W c = {x | x ∈ meanZeroSubspace V ∧ x ⬝ᵥ x = 1 ∧ moranI W x ≤ c} := rfl
@[simp, grind =] theorem mem_moranSublevel_iff {W : Matrix V V ℝ} {c : ℝ} {x : V → ℝ} :
    x ∈ moranSublevel W c ↔ x ∈ meanZeroSubspace V ∧ x ⬝ᵥ x = 1 ∧ moranI W x ≤ c := Iff.rfl
/-- Negating the feature vector leaves Moran's $\mathcal{I}$ invariant. -/
@[simp, grind =] theorem moranI_neg_right (W : Matrix V V ℝ) (x : V → ℝ) :
    moranI W (-x) = moranI W x := by
  simpa using moranI_smul_right W (by norm_num : (-1 : ℝ) ≠ 0) x
/-- Antipodal symmetry of `moranSuperlevel`. -/
theorem neg_mem_moranSuperlevel_iff {W : Matrix V V ℝ} {c : ℝ} {x : V → ℝ} :
    -x ∈ moranSuperlevel W c ↔ x ∈ moranSuperlevel W c := by simp
/-- Antipodal symmetry of `moranSublevel`. -/
theorem neg_mem_moranSublevel_iff {W : Matrix V V ℝ} {c : ℝ} {x : V → ℝ} :
    -x ∈ moranSublevel W c ↔ x ∈ moranSublevel W c := by simp
/-- Antitonicity of `moranSuperlevel` in the threshold `c`. -/
theorem moranSuperlevel_anti (W : Matrix V V ℝ) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    moranSuperlevel W c₂ ⊆ moranSuperlevel W c₁ :=
  fun _ ⟨hm, hn, hi⟩ ↦ ⟨hm, hn, hc.trans hi⟩
/-- Monotonicity of `moranSublevel` in the threshold `c`. -/
theorem moranSublevel_mono (W : Matrix V V ℝ) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    moranSublevel W c₁ ⊆ moranSublevel W c₂ :=
  fun _ ⟨hm, hn, hi⟩ ↦ ⟨hm, hn, hi.trans hc⟩
end LevelSetsBasic

section SpectralConcentration
variable {V : Type*} [Fintype V] [DecidableEq V] {W : Matrix V V ℝ}
  {μ : Fin (Fintype.card V - 1) → ℝ} {Φ : Fin (Fintype.card V - 1) → V → ℝ}
/-- Above the maximum achievable Moran value, `moranSuperlevel W c` is empty. -/
theorem IsPiOrthonormalGenBasis.moranSuperlevel_eq_empty_of_gt {c : ℝ}
    (hcard : 2 ≤ Fintype.card V) (hB : IsPiOrthonormalGenBasis W μ Φ)
    (hc : ((Fintype.card V : ℝ) / moranTotalWeight W) * μ ⟨0, by omega⟩ < c) :
    moranSuperlevel W c = ∅ := by
  ext x; simp only [mem_moranSuperlevel_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hx_mem, hx_norm, hle⟩
  have hmem : moranI W x ∈ moranRange W := ⟨x, hx_mem, fun h0 ↦ by simp [h0] at hx_norm, rfl⟩
  rw [hB.moranRange_eq_Icc hcard] at hmem; linarith [hmem.2]
/-- Below the minimum achievable Moran value, `moranSublevel W c` is empty. -/
theorem IsPiOrthonormalGenBasis.moranSublevel_eq_empty_of_lt {c : ℝ}
    (hcard : 2 ≤ Fintype.card V) (hB : IsPiOrthonormalGenBasis W μ Φ)
    (hc : c < ((Fintype.card V : ℝ) / moranTotalWeight W) * μ ⟨Fintype.card V - 2, by omega⟩) :
    moranSublevel W c = ∅ := by
  ext x; simp only [mem_moranSublevel_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hx_mem, hx_norm, hle⟩
  have hmem : moranI W x ∈ moranRange W := ⟨x, hx_mem, fun h0 ↦ by simp [h0] at hx_norm, rfl⟩
  rw [hB.moranRange_eq_Icc hcard] at hmem; linarith [hmem.1]
/-- When the top generalized eigenvalue `μ_0` is simple (`∀ i ≠ 0, μ i < μ_0`) and `W ≠ 0`, the top
superlevel set equals the antipodal pair `{Π Φ_0, -Π Φ_0}`. -/
theorem IsPiOrthonormalGenBasis.moranSuperlevel_top_eq_pair (hcard : 2 ≤ Fintype.card V)
    (hW0 : W ≠ 0) (hB : IsPiOrthonormalGenBasis W μ Φ)
    (hsimple : ∀ i : Fin (Fintype.card V - 1), i ≠ ⟨0, by omega⟩ → μ i < μ ⟨0, by omega⟩) :
    moranSuperlevel W (((Fintype.card V : ℝ) / moranTotalWeight W) * μ ⟨0, by omega⟩) =
      {centeringProj V *ᵥ Φ ⟨0, by omega⟩, -(centeringProj V *ᵥ Φ ⟨0, by omega⟩)} := by
  let i₀ : Fin (Fintype.card V - 1) := ⟨0, by omega⟩
  let u₀ := centeringProj V *ᵥ Φ i₀
  set s : ℝ := (Fintype.card V : ℝ) / moranTotalWeight W
  have hs_pos : 0 < s := div_pos (Nat.cast_pos.mpr (by omega))
    ((moranTotalWeight_pos_iff W).mpr hW0)
  have hu₀_mem : u₀ ∈ moranSuperlevel W (s * μ i₀) :=
    ⟨centeringProj_mulVec_mem_meanZeroSubspace (Φ i₀),
      by simpa [u₀] using hB.centeringProj_dotProduct_centeringProj i₀ i₀,
      by rw [hB.moranI_centeringProj_apply i₀]⟩
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx_mem, hx_norm, hle⟩ ↦ ?_, fun hx ↦ ?_⟩
  · have hcx : ProbabilityTheory.centerVec x = x :=
      centerVec_eq_self_of_mem_meanZeroSubspace hx_mem
    have hsum1 : ∑ i, piModalCoeff Φ x i ^ 2 = 1 := by
      rw [← hB.dotProduct_centerVec_self_eq_sum_sq x, hcx, hx_norm]
    rw [hB.moranI_eq_card_div_moranTotalWeight_mul_sum x, hsum1, div_one] at hle
    have hμ_le : μ i₀ ≤ ∑ i, piModalCoeff Φ x i ^ 2 * μ i := le_of_mul_le_mul_left hle hs_pos
    have hnn_term : ∀ j, 0 ≤ piModalCoeff Φ x j ^ 2 * (μ i₀ - μ j) := fun j ↦
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hB.antitone (by simp [i₀, Fin.le_def])))
    have hgap_sum : ∑ i, piModalCoeff Φ x i ^ 2 * (μ i₀ - μ i) = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun j _ ↦ hnn_term j)
      have hexpand : ∑ i, piModalCoeff Φ x i ^ 2 * (μ i₀ - μ i) =
          (∑ i, piModalCoeff Φ x i ^ 2) * μ i₀ - ∑ i, piModalCoeff Φ x i ^ 2 * μ i := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hsum1, one_mul] at hexpand; linarith
    have hzero_other : ∀ i, i ≠ i₀ → piModalCoeff Φ x i = 0 := fun i hi ↦ by
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn_term j).mp
        hgap_sum i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hi0).resolve_right (sub_pos.mpr (hsimple i hi)).ne')
    have hsq_i₀ : piModalCoeff Φ x i₀ ^ 2 = 1 := by
      rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), Finset.sum_eq_zero fun i hi ↦ by
        rw [hzero_other i (Finset.ne_of_mem_erase hi), zero_pow two_ne_zero], add_zero] at hsum1
    have hx_eq : x = piModalCoeff Φ x i₀ • u₀ := by
      conv_lhs => rw [← hcx, hB.centerVec_eq_sum x]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), Finset.sum_eq_zero fun i hi ↦ by
        rw [hzero_other i (Finset.ne_of_mem_erase hi), zero_smul], add_zero]
    rcases sq_eq_one_iff.mp hsq_i₀ with hc1 | hcm1
    · left; rw [hx_eq, hc1, one_smul]
    · right; rw [hx_eq, hcm1, neg_one_smul]
  · exact hx.elim (fun h ↦ h ▸ hu₀_mem) (fun h ↦ h ▸ neg_mem_moranSuperlevel_iff.mpr hu₀_mem)
/-- Specialization of `moranSuperlevel_top_eq_pair` under spectral gap `μ_1 < μ_0` (`|V| ≥ 3`). -/
theorem IsPiOrthonormalGenBasis.moranSuperlevel_top_eq_pair_of_lt (hcard : 3 ≤ Fintype.card V)
    (hW0 : W ≠ 0) (hB : IsPiOrthonormalGenBasis W μ Φ) (hgap : μ ⟨1, by omega⟩ < μ ⟨0, by omega⟩) :
    moranSuperlevel W (((Fintype.card V : ℝ) / moranTotalWeight W) * μ ⟨0, by omega⟩) =
      {centeringProj V *ᵥ Φ ⟨0, by omega⟩, -(centeringProj V *ᵥ Φ ⟨0, by omega⟩)} :=
  hB.moranSuperlevel_top_eq_pair (by omega) hW0 fun i hi ↦ by
    have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
    exact (hB.antitone (by simp only [Fin.le_def]; omega)).trans_lt hgap
/-- **Quantitative top spectral-gap localization**: if `μ_1 < μ_0` and
`x ∈ moranSuperlevel W ((|V| / moranTotalWeight W) * c)`, the energy of `x` orthogonal to `Π Φ_0`
is at most `(μ_0 - c) / (μ_0 - μ_1)`. -/
theorem IsPiOrthonormalGenBasis.one_sub_sq_piModalCoeff_top_le {c : ℝ} {x : V → ℝ}
    (hcard : 3 ≤ Fintype.card V) (hW0 : W ≠ 0) (hB : IsPiOrthonormalGenBasis W μ Φ)
    (hgap : μ ⟨1, by omega⟩ < μ ⟨0, by omega⟩)
    (hx : x ∈ moranSuperlevel W (((Fintype.card V : ℝ) / moranTotalWeight W) * c)) :
    1 - (x ⬝ᵥ (centeringProj V *ᵥ Φ ⟨0, by omega⟩)) ^ 2 ≤
      (μ ⟨0, by omega⟩ - c) / (μ ⟨0, by omega⟩ - μ ⟨1, by omega⟩) := by
  let i₀ : Fin (Fintype.card V - 1) := ⟨0, by omega⟩
  let i₁ : Fin (Fintype.card V - 1) := ⟨1, by omega⟩
  obtain ⟨hx_mem, hx_norm, hle⟩ := hx
  have hs_pos : 0 < (Fintype.card V : ℝ) / moranTotalWeight W :=
    div_pos (Nat.cast_pos.mpr (by omega)) ((moranTotalWeight_pos_iff W).mpr hW0)
  have hsum1 : ∑ i, piModalCoeff Φ x i ^ 2 = 1 := by
    rw [← hB.dotProduct_centerVec_self_eq_sum_sq x,
      centerVec_eq_self_of_mem_meanZeroSubspace hx_mem, hx_norm]
  rw [hB.moranI_eq_card_div_moranTotalWeight_mul_sum x, hsum1, div_one] at hle
  have hc_le : c ≤ ∑ i, piModalCoeff Φ x i ^ 2 * μ i := le_of_mul_le_mul_left hle hs_pos
  have hrest_sq : ∑ i ∈ Finset.univ.erase i₀, piModalCoeff Φ x i ^ 2 =
      1 - piModalCoeff Φ x i₀ ^ 2 := by
    linarith [Finset.add_sum_erase Finset.univ (fun i ↦ piModalCoeff Φ x i ^ 2)
      (Finset.mem_univ i₀)]
  have hrest_μ : ∑ i ∈ Finset.univ.erase i₀, piModalCoeff Φ x i ^ 2 * μ i ≤
      (1 - piModalCoeff Φ x i₀ ^ 2) * μ i₁ := by
    rw [← hrest_sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hi0 : i.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)
    exact hB.antitone (by simp only [i₁, Fin.le_def]; omega)
  have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ piModalCoeff Φ x i ^ 2 * μ i)
    (Finset.mem_univ i₀)
  rw [le_div_iff₀ (sub_pos.mpr hgap)]
  change (1 - piModalCoeff Φ x i₀ ^ 2) * (μ i₀ - μ i₁) ≤ μ i₀ - c; linarith
/-- **Quantitative bottom spectral-gap localization**: if `μ_{n-2} < μ_{n-3}` and
`x ∈ moranSublevel W ((|V| / moranTotalWeight W) * c)`, the energy of `x` orthogonal to
`Π Φ_{n-2}` is at most `(c - μ_{n-2}) / (μ_{n-3} - μ_{n-2})`. -/
theorem IsPiOrthonormalGenBasis.one_sub_sq_piModalCoeff_bot_le {c : ℝ} {x : V → ℝ}
    (hcard : 3 ≤ Fintype.card V) (hW0 : W ≠ 0) (hB : IsPiOrthonormalGenBasis W μ Φ)
    (hgap : μ ⟨Fintype.card V - 2, by omega⟩ < μ ⟨Fintype.card V - 3, by omega⟩)
    (hx : x ∈ moranSublevel W (((Fintype.card V : ℝ) / moranTotalWeight W) * c)) :
    1 - (x ⬝ᵥ (centeringProj V *ᵥ Φ ⟨Fintype.card V - 2, by omega⟩)) ^ 2 ≤
      (c - μ ⟨Fintype.card V - 2, by omega⟩) /
        (μ ⟨Fintype.card V - 3, by omega⟩ - μ ⟨Fintype.card V - 2, by omega⟩) := by
  have hrev0 : (⟨0, by omega⟩ : Fin (Fintype.card V - 1)).rev = ⟨Fintype.card V - 2, by omega⟩ :=
    Fin.ext (by simp [Fin.rev]; omega)
  have hrev1 : (⟨1, by omega⟩ : Fin (Fintype.card V - 1)).rev = ⟨Fintype.card V - 3, by omega⟩ :=
    Fin.ext (by simp [Fin.rev]; omega)
  have hx_neg : x ∈ moranSuperlevel (-W)
      (((Fintype.card V : ℝ) / moranTotalWeight (-W)) * (-c)) := by
    obtain ⟨hm, hn, hle⟩ := hx
    exact ⟨hm, hn, by rw [moranTotalWeight_neg, moranI_neg_left]; linarith⟩
  have h := hB.neg.one_sub_sq_piModalCoeff_top_le hcard (neg_ne_zero.mpr hW0)
    (by simp only [hrev0, hrev1, neg_lt_neg_iff]; exact hgap) hx_neg
  simpa only [hrev0, hrev1, sub_neg_eq_add, neg_add_eq_sub] using h
private lemma exists_unit_combo_moranI_eq_zero (hB : IsPiOrthonormalGenBasis W μ Φ)
    {i j : Fin (Fintype.card V - 1)} (hij : i ≠ j) (hj : μ j ≤ 0) (hi : 0 ≤ μ i) :
    ∃ a b : ℝ,
      let x := a • (centeringProj V *ᵥ Φ i) + b • (centeringProj V *ᵥ Φ j)
      x ∈ meanZeroSubspace V ∧ x ⬝ᵥ x = 1 ∧ moranI W x = 0 := by
  rcases eq_or_lt_of_le (hj.trans hi) with heq | hlt
  · have hμi0 : μ i = 0 := le_antisymm (heq ▸ hj) hi
    refine ⟨1, 0, ?_⟩; simp only [one_smul, zero_smul, add_zero]
    exact ⟨centeringProj_mulVec_mem_meanZeroSubspace (Φ i),
      by simpa using hB.centeringProj_dotProduct_centeringProj i i,
      by rw [hB.moranI_centeringProj_apply i, hμi0, mul_zero]⟩
  · let t : ℝ := (-μ j) / (μ i - μ j)
    have ht0 : 0 ≤ t := div_nonneg (neg_nonneg.mpr hj) (sub_nonneg.mpr hlt.le)
    have ht1 : 0 ≤ 1 - t := by
      have hle1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)
      linarith
    obtain ⟨hx_mem, hx_norm, hx_I⟩ := moranI_two_mode_combo hB hij ht0 ht1
    have hne : μ i - μ j ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hlin : t * μ i + (1 - t) * μ j = 0 := by dsimp [t]; field_simp [hne]; ring
    exact ⟨Real.sqrt t, Real.sqrt (1 - t), hx_mem, hx_norm, by rw [hx_I, hlin, mul_zero]⟩
/-- General modal non-uniqueness near zero: whenever `W` possesses two disjoint pairs of modes
`(i₁, j₁)` and `(i₂, j₂)` with opposite-sign generalized eigenvalues
(`μ j₁ ≤ 0 ≤ μ i₁`, `μ j₂ ≤ 0 ≤ μ i₂`), there exist two orthogonal unit vectors
`x₁, x₂ ∈ meanZeroSubspace V` both achieving `moranI W = 0`. -/
theorem IsPiOrthonormalGenBasis.exists_orthogonal_unit_moranI_eq_zero
    (hB : IsPiOrthonormalGenBasis W μ Φ) {i₁ j₁ i₂ j₂ : Fin (Fintype.card V - 1)}
    (h1 : i₁ ≠ j₁) (h2 : i₂ ≠ j₂)
    (hd11 : i₁ ≠ i₂) (hd12 : i₁ ≠ j₂) (hd21 : j₁ ≠ i₂) (hd22 : j₁ ≠ j₂)
    (hj₁ : μ j₁ ≤ 0) (hi₁ : 0 ≤ μ i₁) (hj₂ : μ j₂ ≤ 0) (hi₂ : 0 ≤ μ i₂) :
    ∃ x₁ x₂ : V → ℝ, x₁ ∈ meanZeroSubspace V ∧ x₂ ∈ meanZeroSubspace V ∧
        x₁ ⬝ᵥ x₁ = 1 ∧ x₂ ⬝ᵥ x₂ = 1 ∧ x₁ ⬝ᵥ x₂ = 0 ∧
        moranI W x₁ = 0 ∧ moranI W x₂ = 0 := by
  obtain ⟨a₁, b₁, hx₁_mem, hx₁_norm, hx₁_I⟩ := exists_unit_combo_moranI_eq_zero hB h1 hj₁ hi₁
  obtain ⟨a₂, b₂, hx₂_mem, hx₂_norm, hx₂_I⟩ := exists_unit_combo_moranI_eq_zero hB h2 hj₂ hi₂
  refine ⟨_, _, hx₁_mem, hx₂_mem, hx₁_norm, hx₂_norm, ?_, hx₁_I, hx₂_I⟩
  rw [add_dotProduct, dotProduct_add, dotProduct_add]
  simp [smul_dotProduct, dotProduct_smul, hB.centeringProj_dotProduct_centeringProj,
    hd11, hd12, hd21, hd22]
end SpectralConcentration

/-! ### 6. Concrete `[Nontrivial]` Witnesses -/

private lemma cycleGraph_four_adj_decide (i j : Fin 4) : (cycleGraph 4).Adj i j ↔
      (i = 0 ∧ (j = 1 ∨ j = 3)) ∨ (i = 1 ∧ (j = 0 ∨ j = 2)) ∨
        (i = 2 ∧ (j = 1 ∨ j = 3)) ∨ (i = 3 ∧ (j = 2 ∨ j = 0)) := by
  fin_cases i <;> fin_cases j <;> decide
/-- Concrete `moranI = 0` orthogonal non-uniqueness witness: on `cycleGraph 4`, the orthogonal
unit mean-zero vectors `![1/2, 1/2, -1/2, -1/2]` and `![1/2, -1/2, -1/2, 1/2]` both achieve
`moranI = 0`. -/
theorem exists_orthogonal_unit_moranI_cycleGraph_four_eq_zero : ∃ x₁ x₂ : Fin 4 → ℝ,
      x₁ ∈ meanZeroSubspace (Fin 4) ∧ x₂ ∈ meanZeroSubspace (Fin 4) ∧
        x₁ ⬝ᵥ x₁ = 1 ∧ x₂ ⬝ᵥ x₂ = 1 ∧ x₁ ⬝ᵥ x₂ = 0 ∧
        moranI ((cycleGraph 4).adjMatrix ℝ) x₁ = 0 ∧
        moranI ((cycleGraph 4).adjMatrix ℝ) x₂ = 0 := by
  let x₁ : Fin 4 → ℝ := ![(1 / 2 : ℝ), 1 / 2, -1 / 2, -1 / 2]
  let x₂ : Fin 4 → ℝ := ![(1 / 2 : ℝ), -1 / 2, -1 / 2, 1 / 2]
  have hx₁ : x₁ ∈ meanZeroSubspace (Fin 4) := by
    rw [mem_meanZeroSubspace_iff, Fin.sum_univ_four]; norm_num [x₁]
  have hx₂ : x₂ ∈ meanZeroSubspace (Fin 4) := by
    rw [mem_meanZeroSubspace_iff, Fin.sum_univ_four]; norm_num [x₂]
  have hc : (cycleGraph 4).edgeFinset.card = 4 := by decide
  refine ⟨x₁, x₂, hx₁, hx₂, by simp [x₁, dotProduct, Fin.sum_univ_four]; norm_num,
    by simp [x₂, dotProduct, Fin.sum_univ_four]; norm_num,
    by simp [x₁, x₂, dotProduct, Fin.sum_univ_four]; norm_num, ?_, ?_⟩
  · rw [moranI_of_mem_meanZeroSubspace _ hx₁, moranTotalWeight_adjMatrix (cycleGraph 4), hc]
    simp only [x₁, dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.isValue, adjMatrix_apply,
      cycleGraph_four_adj_decide]; norm_num
  · rw [moranI_of_mem_meanZeroSubspace _ hx₂, moranTotalWeight_adjMatrix (cycleGraph 4), hc]
    simp only [x₂, dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.isValue, adjMatrix_apply,
      cycleGraph_four_adj_decide]; norm_num

/-- Concrete `[Nontrivial]` positive witness for `IsCenteredGenEigenpair` on `Fin 2`. -/
theorem isCenteredGenEigenpair_top_fin_two :
    IsCenteredGenEigenpair ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) (-1) ![(-1 : ℝ), 1] := by
  rw [isCenteredGenEigenpair_iff_of_mem_meanZeroSubspace _ _ mem_meanZeroSubspace_fin_two]
  ext i; fin_cases i; · simp [mulVec, dotProduct, Fin.sum_univ_two]
  · simp [mulVec, dotProduct, Fin.sum_univ_two]; norm_num
/-- Concrete `[Nontrivial]` negative witness for `IsCenteredGenEigenpair` on `Fin 2`. -/
theorem not_isCenteredGenEigenpair_top_fin_two_one :
    ¬ IsCenteredGenEigenpair ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) 1 ![(-1 : ℝ), 1] := by
  rw [isCenteredGenEigenpair_iff_of_mem_meanZeroSubspace _ _ mem_meanZeroSubspace_fin_two]
  intro h; have h0 := congr_fun h 0
  simp [mulVec, dotProduct, Fin.sum_univ_two] at h0; norm_num at h0
/-- Concrete `[Nontrivial]` positive witness for `IsPiOrthonormalGenBasis` on `Fin 2`. -/
theorem exists_isPiOrthonormalGenBasis_top_fin_two :
    ∃ (μ : Fin (Fintype.card (Fin 2) - 1) → ℝ) (Φ : Fin (Fintype.card (Fin 2) - 1) → Fin 2 → ℝ),
      IsPiOrthonormalGenBasis ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) μ Φ := by
  obtain ⟨μ, Φ, hB, -⟩ :=
    exists_isPiOrthonormalGenBasis_of_isSymm (⊤ : SimpleGraph (Fin 2)).isSymm_adjMatrix
  exact ⟨μ, Φ, hB⟩
/-- Concrete `[Nontrivial]` negative witness for `IsPiOrthonormalGenBasis` on `Fin 2`. -/
theorem not_isPiOrthonormalGenBasis_zero_fin_two :
    ¬ IsPiOrthonormalGenBasis ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) (fun _ ↦ 0) (fun _ ↦ 0) := by
  intro hB; exact hB.centeringProj_ne_zero ⟨0, by decide⟩ (by simp)
private lemma moranI_cycleGraph_four_half_clustered :
    moranI ((SimpleGraph.cycleGraph 4).adjMatrix ℝ)
      ![(1 / 2 : ℝ), 1 / 2, -1 / 2, -1 / 2] = 0 := by
  have h : (![(1 / 2 : ℝ), 1 / 2, -1 / 2, -1 / 2] : Fin 4 → ℝ) =
      (1 / 2 : ℝ) • ![(1 : ℝ), 1, -1, -1] := by ext i; fin_cases i <;> norm_num
  rw [h, moranI_smul_right _ (by norm_num), moranI_cycleGraph_four_clustered]
private lemma moranI_cycleGraph_four_half_checkerboard :
    moranI ((SimpleGraph.cycleGraph 4).adjMatrix ℝ)
      ![(1 / 2 : ℝ), -1 / 2, 1 / 2, -1 / 2] = -1 := by
  have h : (![(1 / 2 : ℝ), -1 / 2, 1 / 2, -1 / 2] : Fin 4 → ℝ) =
      (1 / 2 : ℝ) • ![(1 : ℝ), -1, 1, -1] := by ext i; fin_cases i <;> norm_num
  rw [h, moranI_smul_right _ (by norm_num), moranI_cycleGraph_four_checkerboard]
/-- Concrete `[Nontrivial]` positive witness for `moranSuperlevel` on `Fin 4`. -/
theorem mem_moranSuperlevel_cycleGraph_four : (![(1 / 2 : ℝ), 1 / 2, -1 / 2, -1 / 2] : Fin 4 → ℝ) ∈
      moranSuperlevel ((SimpleGraph.cycleGraph 4).adjMatrix ℝ) 0 :=
  ⟨by rw [mem_meanZeroSubspace_iff, Fin.sum_univ_four]; norm_num,
    by simp [dotProduct, Fin.sum_univ_four]; norm_num,
    by rw [moranI_cycleGraph_four_half_clustered]⟩
/-- Concrete `[Nontrivial]` negative witness for `moranSuperlevel` on `Fin 4`. -/
theorem notMem_moranSuperlevel_cycleGraph_four :
    (![(1 / 2 : ℝ), -1 / 2, 1 / 2, -1 / 2] : Fin 4 → ℝ) ∉
      moranSuperlevel ((SimpleGraph.cycleGraph 4).adjMatrix ℝ) 0 := by
  rw [mem_moranSuperlevel_iff, moranI_cycleGraph_four_half_checkerboard]; norm_num
/-- Concrete `[Nontrivial]` positive witness for `moranSublevel` on `Fin 4`. -/
theorem mem_moranSublevel_cycleGraph_four : (![(1 / 2 : ℝ), -1 / 2, 1 / 2, -1 / 2] : Fin 4 → ℝ) ∈
      moranSublevel ((SimpleGraph.cycleGraph 4).adjMatrix ℝ) (-1) :=
  ⟨by rw [mem_meanZeroSubspace_iff, Fin.sum_univ_four]; norm_num,
    by simp [dotProduct, Fin.sum_univ_four]; norm_num,
    by rw [moranI_cycleGraph_four_half_checkerboard]⟩
/-- Concrete `[Nontrivial]` negative witness for `moranSublevel` on `Fin 4`. -/
theorem notMem_moranSublevel_cycleGraph_four : (![(1 / 2 : ℝ), 1 / 2, -1 / 2, -1 / 2] : Fin 4 → ℝ) ∉
      moranSublevel ((SimpleGraph.cycleGraph 4).adjMatrix ℝ) (-1 / 2) := by
  rw [mem_moranSublevel_iff, moranI_cycleGraph_four_half_clustered]; norm_num

end Papers.arxiv_2112_10708
