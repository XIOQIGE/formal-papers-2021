module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "Dilation of
   stochastic matrices by coarse graining", arXiv:2106.03513 (v1),
   https://arxiv.org/abs/2106.03513. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2106_03513.QuantumOperationsAndDilation
public import Papers.arxiv_2106_03513.UniformCoarseGraining

/-!
# Comparison of Dilations, Bi-Stochastic Entropy Monotonicity, and Entropy-Decreasing Sets

Formalization of general dilations by coarse graining (`T = X S Y` for an arbitrary affine right
inverse `Y` of `X`), the subsumption of both uniform coarse-graining dilations and environmental
dilations into general coarse-graining dilations, Shannon entropy monotonicity under bi-stochastic
maps (with Birkhoff–von Neumann convex combination decomposition), subadditivity and the second-law
entropy balance for environmental dilations, convexity of the entropy-decreasing set `D(T)`, and the
facial property of the fixed-point set `F(T)`.

## Main declarations

- `Papers.arxiv_2106_03513.IsCoarseGrainingDilation`,
  `Papers.arxiv_2106_03513.IsCoarseGrainingDilation.isLeftStochastic`,
  `Papers.arxiv_2106_03513.isCoarseGrainingDilation_iff_affineMap`,
  `Papers.arxiv_2106_03513.isCoarseGrainingDilation_of_uniform`,
  `Papers.arxiv_2106_03513.isCoarseGrainingDilation_of_envDilation`,
  `Papers.arxiv_2106_03513.exists_coarseGrainingDilation`: general coarse-graining dilations,
  containment of uniform and environmental dilations, and universal existence for left-stochastic
  matrices.
- `Papers.arxiv_2106_03513.simplexEntropy_permMatrix`,
  `Papers.arxiv_2106_03513.exists_eq_sum_perm_of_isBiStochastic`,
  `Papers.arxiv_2106_03513.simplexEntropy_le_apply_of_isBiStochastic`: permutation invariance of
  Shannon entropy, Birkhoff–von Neumann representation of bi-stochastic matrices, and monotonicity
  `H(p) ≤ H(S p)` for bi-stochastic matrices `S`.
- `Papers.arxiv_2106_03513.productSimplex`,
  `Papers.arxiv_2106_03513.firstMarginalSimplex`,
  `Papers.arxiv_2106_03513.secondMarginalSimplex`,
  `Papers.arxiv_2106_03513.simplexEntropy_productSimplex`,
  `Papers.arxiv_2106_03513.simplexEntropy_le_add_marginals`,
  `Papers.arxiv_2106_03513.entropy_balance_of_isEnvDilation`: product entropy additivity,
  joint-entropy subadditivity `H(P) ≤ H(M₁ P) + H(M₂ P)`, and the entropy balance chain
  `H(p) ≤ H(p ⊗ ρ) ≤ H(R(p ⊗ ρ)) ≤ H(T p) + H(M₂(R(p ⊗ ρ)))`.
- `Papers.arxiv_2106_03513.simplexVecSet`,
  `Papers.arxiv_2106_03513.entropyDecreaseVec`,
  `Papers.arxiv_2106_03513.fixedPointsVec`,
  `Papers.arxiv_2106_03513.entropyDecreaseSimplex`,
  `Papers.arxiv_2106_03513.fixedPointsSimplex`,
  `Papers.arxiv_2106_03513.barycenterSimplex_mem_entropyDecreaseSimplex`,
  `Papers.arxiv_2106_03513.concaveOn_entropySubVec`,
  `Papers.arxiv_2106_03513.convex_entropyDecreaseVec`,
  `Papers.arxiv_2106_03513.convex_entropyDecreaseSimplex`,
  `Papers.arxiv_2106_03513.isExtreme_fixedPointsVec_of_diag_pos`,
  `Papers.arxiv_2106_03513.isExtreme_fixedPointsSimplex_of_diag_pos`,
  `Papers.arxiv_2106_03513.counterexample_fixedPointsVec_face`: convexity of `D(T)`, membership
  of the barycenter, the repaired face theorem
  `IsExtreme ℝ (entropyDecreaseVec T) (fixedPointsVec T)` when all diagonal entries `T i i` are
  strictly positive, and the `2 × 2` swap counterexample showing `F(T)` need not be a face of
  `D(T)` in general.

## Source correspondence

In `DSM_6.tex` (`arXiv:2106.03513v1`, Section `\label{sec:C2D}`):
- Definition `\label{D1}`, Eq. `\ref{defdil}`: `IsCoarseGrainingDilation`,
  `IsCoarseGrainingDilation.isLeftStochastic`, `isCoarseGrainingDilation_iff_affineMap`,
  `isCoarseGrainingDilation_of_uniform`.
- Proposition `\label{P1}`, Eqs. `\ref{XP}`–`\ref{XRY1}`: `isCoarseGrainingDilation_of_envDilation`,
  `exists_coarseGrainingDilation`.
- Bi-stochastic entropy monotonicity & Birkhoff–von Neumann: `simplexEntropy_permMatrix`,
  `exists_eq_sum_perm_of_isBiStochastic`, `simplexEntropy_le_apply_of_isBiStochastic`.
- Product entropy & environmental dilation balance: `productSimplex`, `firstMarginalSimplex`,
  `secondMarginalSimplex`, `simplexEntropy_productSimplex`, `simplexEntropy_le_add_marginals`,
  `entropy_balance_of_isEnvDilation`.
- Entropy-decreasing set `D(T)` and fixed-point face `F(T)`: `simplexVecSet`, `entropyDecreaseVec`,
  `fixedPointsVec`, `entropyDecreaseSimplex`, `fixedPointsSimplex`,
  `barycenterSimplex_mem_entropyDecreaseSimplex`, `concaveOn_entropySubVec`,
  `convex_entropyDecreaseVec`, `convex_entropyDecreaseSimplex`,
  `isExtreme_fixedPointsVec_of_diag_pos`, `isExtreme_fixedPointsSimplex_of_diag_pos`,
  `counterexample_fixedPointsVec_face`.

## Formalization Notes

- Section `\label{sec:C2D}` (`DSM_6.tex`, `arXiv:2106.03513v1`, line 854) asserts that for a
  stochastic matrix `T`, the fixed-point set `F(T) = {p ∈ Δ(N) | T p = p}` is a face of
  `D(T) = {p ∈ Δ(N) | H(T p) ≤ H(p)}`. For the `2 × 2` swap matrix `T = [[0, 1], [1, 0]]`, every
  distribution preserves entropy so `D(T) = Δ(2)`, while `F(T) = {(1/2, 1/2)}` is the midpoint of
  `(1, 0), (0, 1) ∈ D(T)` (`counterexample_fixedPointsVec_face`). Adding strict diagonal positivity
  `∀ i, 0 < T i i` restores the face property (`isExtreme_fixedPointsVec_of_diag_pos`,
  `isExtreme_fixedPointsSimplex_of_diag_pos`).
-/

@[expose] public section

open Convexity Finset Matrix
open scoped BigOperators

namespace Papers.arxiv_2106_03513

/-! ### 1. General dilations by coarse graining (Definition 3 & Proposition 2) -/

section GeneralCoarseGrainingDilation

variable {ι κ : Type*}

/-- A square matrix `T : Matrix ι ι ℝ` admits a dilation by coarse graining if there exist a
finite microstate type `δ`, a partition map `π : δ → ι`, an affine right inverse
`Y : ConvexSpace.AffineMap ℝ (StdSimplex ℝ ι) (StdSimplex ℝ δ)` of `coarseProjMap π`, and a
bi-stochastic matrix `S : Matrix δ δ ℝ` such that `T = coarseProjMatrix π * S * M_Y`, where `M_Y`
is the left-stochastic matrix representing `Y`. -/
def IsCoarseGrainingDilation [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℝ) : Prop :=
  ∃ (δ : Type) (_ : Fintype δ) (_ : DecidableEq δ) (π : δ → ι)
    (Y : ConvexSpace.AffineMap ℝ (StdSimplex ℝ ι) (StdSimplex ℝ δ)) (S : Matrix δ δ ℝ),
    (∀ p : StdSimplex ℝ ι, coarseProjMap π (Y p) = p) ∧
    IsBiStochastic S ∧
    T = coarseProjMatrix π * S * (affineMapToMatrix Y).1

/-- Definitional unfolding of `IsCoarseGrainingDilation`. -/
lemma isCoarseGrainingDilation_def [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℝ) :
    IsCoarseGrainingDilation T ↔
      ∃ (δ : Type) (_ : Fintype δ) (_ : DecidableEq δ) (π : δ → ι)
        (Y : ConvexSpace.AffineMap ℝ (StdSimplex ℝ ι) (StdSimplex ℝ δ)) (S : Matrix δ δ ℝ),
        (∀ p : StdSimplex ℝ ι, coarseProjMap π (Y p) = p) ∧
        IsBiStochastic S ∧
        T = coarseProjMatrix π * S * (affineMapToMatrix Y).1 :=
  Iff.rfl

/-- Unfolding characterization of `IsCoarseGrainingDilation`. -/
lemma isCoarseGrainingDilation_iff [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℝ) :
    IsCoarseGrainingDilation T ↔
      ∃ (δ : Type) (_ : Fintype δ) (_ : DecidableEq δ) (π : δ → ι)
        (Y : ConvexSpace.AffineMap ℝ (StdSimplex ℝ ι) (StdSimplex ℝ δ)) (S : Matrix δ δ ℝ),
        (∀ p : StdSimplex ℝ ι, coarseProjMap π (Y p) = p) ∧
        IsBiStochastic S ∧
        T = coarseProjMatrix π * S * (affineMapToMatrix Y).1 :=
  Iff.rfl

/-- Any matrix admitting a dilation by coarse graining is left-stochastic. -/
theorem IsCoarseGrainingDilation.isLeftStochastic [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : IsCoarseGrainingDilation T) :
    IsLeftStochastic T := by
  obtain ⟨_, _, _, π, Y, S, _, hS, rfl⟩ := hT
  exact ((isLeftStochastic_coarseProjMatrix π).mul hS.left).mul (affineMapToMatrix Y).2

/-- Affine-map formulation of `IsCoarseGrainingDilation`: `T = X S Y` as matrices is equivalent to
the composition `toAffineMap T hT = (coarseProjMap π).comp ((toAffineMap S hS.left).comp Y)` on
`StdSimplex ℝ ι`. -/
theorem isCoarseGrainingDilation_iff_affineMap [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℝ) :
    IsCoarseGrainingDilation T ↔
      ∃ (δ : Type) (_ : Fintype δ) (_ : DecidableEq δ) (π : δ → ι)
        (Y : ConvexSpace.AffineMap ℝ (StdSimplex ℝ ι) (StdSimplex ℝ δ)) (S : Matrix δ δ ℝ),
        (∀ p : StdSimplex ℝ ι, coarseProjMap π (Y p) = p) ∧
        ∃ hS : IsBiStochastic S, ∃ hT : IsLeftStochastic T,
          toAffineMap T hT = (coarseProjMap π).comp ((toAffineMap S hS.left).comp Y) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨δ, _, _, π, Y, S, hXY, hS, rfl⟩ := h
    have hT : IsLeftStochastic (coarseProjMatrix π * S * (affineMapToMatrix Y).1) :=
      ((isLeftStochastic_coarseProjMatrix π).mul hS.left).mul (affineMapToMatrix Y).2
    refine ⟨δ, inferInstance, inferInstance, π, Y, S, hXY, hS, hT, ?_⟩
    refine StdSimplex.affineMap_ext fun j ↦ ?_
    simp only [ConvexSpace.AffineMap.coe_comp, Function.comp_apply, coarseProjMap_def,
      coe_toAffineMap]
    rw [applyStochastic_mul ((isLeftStochastic_coarseProjMatrix π).mul hS.left)
        (affineMapToMatrix Y).2,
      applyStochastic_mul (isLeftStochastic_coarseProjMatrix π) hS.left]
    have hY : applyStochastic (affineMapToMatrix Y).1 (affineMapToMatrix Y).2 (.single j) =
        Y (.single j) := by
      rw [← coe_toAffineMap]
      exact congrArg (fun f : ConvexSpace.AffineMap ℝ (StdSimplex ℝ ι) (StdSimplex ℝ δ) ↦
        f (.single j)) (leftStochasticEquivAffineMap.right_inv Y)
    rw [hY]
  · obtain ⟨δ, _, _, π, Y, S, hXY, hS, hT, hcomp⟩ := h
    refine ⟨δ, inferInstance, inferInstance, π, Y, S, hXY, hS, ?_⟩
    have hY_left : IsLeftStochastic (affineMapToMatrix Y).1 := (affineMapToMatrix Y).2
    have hRHS_left : IsLeftStochastic (coarseProjMatrix π * S * (affineMapToMatrix Y).1) :=
      ((isLeftStochastic_coarseProjMatrix π).mul hS.left).mul hY_left
    have hSub : (⟨T, hT⟩ : {M : Matrix ι ι ℝ // IsLeftStochastic M}) =
        ⟨coarseProjMatrix π * S * (affineMapToMatrix Y).1, hRHS_left⟩ := by
      apply leftStochasticEquivAffineMap.injective
      refine StdSimplex.affineMap_ext fun j ↦ ?_
      change toAffineMap T hT (.single j) =
        toAffineMap (coarseProjMatrix π * S * (affineMapToMatrix Y).1) hRHS_left (.single j)
      rw [hcomp]
      simp only [ConvexSpace.AffineMap.coe_comp, Function.comp_apply, coe_toAffineMap,
        coarseProjMap_def]
      rw [applyStochastic_mul ((isLeftStochastic_coarseProjMatrix π).mul hS.left) hY_left,
        applyStochastic_mul (isLeftStochastic_coarseProjMatrix π) hS.left]
      have hY : applyStochastic (affineMapToMatrix Y).1 hY_left (.single j) = Y (.single j) := by
        rw [← coe_toAffineMap]
        exact congrArg (fun f : ConvexSpace.AffineMap ℝ (StdSimplex ℝ ι) (StdSimplex ℝ δ) ↦
          f (.single j)) (leftStochasticEquivAffineMap.right_inv Y)
      rw [hY]
    exact congrArg Subtype.val hSub

/-- Every dilation by uniform coarse graining is a dilation by coarse graining. -/
theorem isCoarseGrainingDilation_of_uniform [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : IsUniformCoarseGrainingDilation T) :
    IsCoarseGrainingDilation T := by
  obtain ⟨δ, _, _, π, hπ, S, hS, rfl⟩ := hT
  refine ⟨δ, inferInstance, inferInstance, π, uniformSectionMap hπ, S,
    coarseProjMap_uniformSectionMap hπ, hS, ?_⟩
  rw [coarseGrainedMatrix_def]
  have hY : (affineMapToMatrix (uniformSectionMap hπ)).1 = uniformSectionMatrix π :=
    congrArg Subtype.val
      (leftStochasticEquivAffineMap.left_inv
        ⟨uniformSectionMatrix π, isLeftStochastic_uniformSectionMatrix hπ⟩)
  rw [hY]

/-- Proposition 2: every environmental dilation `(κ, ρ, R)` of a stochastic matrix
`T : Matrix ι ι ℝ` yields a dilation by coarse graining with microstate space `ι × κ`, projection
onto the first coordinate, affine right inverse `p ↦ p ⊗ ρ`, and bi-stochastic matrix `R`. -/
theorem isCoarseGrainingDilation_of_envDilation
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {T : Matrix ι ι ℝ} {ρ : StdSimplex ℝ κ} {R : Matrix (ι × κ) (ι × κ) ℝ}
    (hR : IsEnvDilation T ρ R) :
    IsCoarseGrainingDilation T := by
  classical
  let δ : Type := Fin (Fintype.card (ι × κ))
  let e : (ι × κ) ≃ δ := Fintype.equivFin (ι × κ)
  let π : δ → ι := fun d ↦ (e.symm d).1
  let Ymat : Matrix δ ι ℝ :=
    Matrix.of fun d k ↦ if (e.symm d).1 = k then ρ.weights (e.symm d).2 else 0
  have hYmat : IsLeftStochastic Ymat := by
    rw [isLeftStochastic_iff]
    refine ⟨fun d k ↦ ?_, fun k ↦ ?_⟩
    · dsimp [Ymat]
      split_ifs
      · exact ρ.weights_nonneg _
      · exact le_rfl
    · simp only [Ymat, Matrix.of_apply]
      rw [e.symm.sum_comp fun q : ι × κ ↦ if q.1 = k then ρ.weights q.2 else 0]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ m : ι,
          (∑ i : κ, if m = k then ρ.weights i else 0) = if m = k then 1 else 0 := fun m ↦ by
        by_cases hmk : m = k
        · subst hmk
          simp [ρ.total_of_fintype]
        · simp [hmk]
      simp_rw [hinner]
      simp
  let Y : ConvexSpace.AffineMap ℝ (StdSimplex ℝ ι) (StdSimplex ℝ δ) := toAffineMap Ymat hYmat
  have hY_eq : (affineMapToMatrix Y).1 = Ymat :=
    congrArg Subtype.val (leftStochasticEquivAffineMap.left_inv ⟨Ymat, hYmat⟩)
  have hXY : ∀ p : StdSimplex ℝ ι, coarseProjMap π (Y p) = p := fun p ↦ by
    ext n
    rw [coarseProjMap_def, coe_toAffineMap, applyStochastic_apply]
    simp_rw [coarseProjMatrix_apply, coarseChar_apply, Y, coe_toAffineMap, applyStochastic_apply,
      Ymat, Matrix.of_apply, π]
    rw [e.symm.sum_comp fun q : ι × κ ↦
      (if q.1 = n then (1 : ℝ) else 0) * ∑ k : ι, (if q.1 = k then ρ.weights q.2 else 0) *
        p.weights k]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ m : ι,
        (∑ i : κ, (if m = n then (1 : ℝ) else 0) *
          ∑ k : ι, (if m = k then ρ.weights i else 0) * p.weights k) =
          if m = n then p.weights n else 0 := fun m ↦ by
      by_cases hmn : m = n
      · subst hmn
        simp only [↓reduceIte, one_mul]
        have hsum_k : ∀ i : κ,
            (∑ k : ι, (if m = k then ρ.weights i else 0) * p.weights k) =
              ρ.weights i * p.weights m := fun i ↦ by
          have hterm : ∀ k : ι,
              (if m = k then ρ.weights i else 0) * p.weights k =
                if m = k then ρ.weights i * p.weights k else 0 := fun k ↦ by
            split_ifs <;> ring
          simp_rw [hterm]
          simp
        simp_rw [hsum_k, ← Finset.sum_mul, ρ.total_of_fintype, one_mul]
      · simp [hmn]
    simp_rw [hinner]
    simp
  let S : Matrix δ δ ℝ := R.reindex e e
  have hS_apply : ∀ a b : δ, S a b = R (e.symm a) (e.symm b) := fun _ _ ↦ rfl
  have hS : IsBiStochastic S :=
    (isBiStochastic_iff_mem_doublyStochastic S).2
      (reindex_mem_doublyStochastic ((isBiStochastic_iff_mem_doublyStochastic R).1 hR.1))
  refine ⟨δ, inferInstance, inferInstance, π, Y, S, hXY, hS, ?_⟩
  rw [hY_eq]
  ext m n
  rw [Matrix.mul_apply]
  have hmul : ∀ d₂ : δ,
      (coarseProjMatrix π * S) m d₂ = ∑ d₁ : δ, coarseProjMatrix π m d₁ * S d₁ d₂ :=
    fun d₂ ↦ Matrix.mul_apply (M := coarseProjMatrix π) (N := S) (i := m) (k := d₂)
  simp_rw [hmul, coarseProjMatrix_apply, coarseChar_apply, π, hS_apply, Ymat, Matrix.of_apply]
  rw [e.symm.sum_comp (fun q₂ : ι × κ ↦
    (∑ d₁ : δ, (if (e.symm d₁).1 = m then (1 : ℝ) else 0) * R (e.symm d₁) q₂) *
      if q₂.1 = n then ρ.weights q₂.2 else 0)]
  have hinner : ∀ q₂ : ι × κ,
      (∑ d₁ : δ, (if (e.symm d₁).1 = m then (1 : ℝ) else 0) * R (e.symm d₁) q₂) =
        ∑ i : κ, R (m, i) q₂ := fun q₂ ↦ by
    rw [e.symm.sum_comp fun q₁ : ι × κ ↦ (if q₁.1 = m then (1 : ℝ) else 0) * R q₁ q₂,
      Fintype.sum_prod_type]
    have hrow : ∀ r : ι,
        (∑ i : κ, (if r = m then (1 : ℝ) else 0) * R (r, i) q₂) =
          if r = m then ∑ i : κ, R (m, i) q₂ else 0 := fun r ↦ by
      by_cases hrm : r = m
      · subst hrm
        simp
      · simp [hrm]
    simp_rw [hrow]
    simp
  simp_rw [hinner, Fintype.sum_prod_type]
  have hcol : ∀ r : ι,
      (∑ j : κ, (∑ i : κ, R (m, i) (r, j)) * if r = n then ρ.weights j else 0) =
        if r = n then ∑ i : κ, ∑ j : κ, R (m, i) (n, j) * ρ.weights j else 0 := fun r ↦ by
    by_cases hrn : r = n
    · subst hrn
      simp only [↓reduceIte, Finset.sum_mul]
      exact Finset.sum_comm
    · simp [hrn]
  simp_rw [hcol]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hEnv := ((isEnvDilation_iff_forall T ρ R).1 hR).2 (.single n) m
  have hLHS : (∑ k : ι, T m k * (StdSimplex.single (R := ℝ) n).weights k) = T m n := by
    have hterm : ∀ k : ι,
        T m k * (StdSimplex.single (R := ℝ) n).weights k = if n = k then T m k else 0 := fun k ↦ by
      by_cases hnk : n = k
      · subst hnk
        simp
      · simp [hnk, Ne.symm hnk]
    simp_rw [hterm]
    simp
  have hRHS :
      (∑ i : κ, ∑ k : ι, ∑ j : κ,
        R (m, i) (k, j) * (StdSimplex.single (R := ℝ) n).weights k * ρ.weights j) =
        ∑ i : κ, ∑ j : κ, R (m, i) (n, j) * ρ.weights j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm : ∀ k : ι,
        (∑ j : κ, R (m, i) (k, j) * (StdSimplex.single (R := ℝ) n).weights k * ρ.weights j) =
          if n = k then ∑ j : κ, R (m, i) (k, j) * ρ.weights j else 0 := fun k ↦ by
      by_cases hnk : n = k
      · subst hnk
        simp
      · simp [hnk, Ne.symm hnk]
    simp_rw [hterm]
    simp
  rw [hLHS, hRHS] at hEnv
  exact hEnv

/-- Every square left-stochastic matrix on a nonempty finite index type admits a dilation by
coarse graining (combining Theorem 2 with Proposition 2). -/
theorem exists_coarseGrainingDilation [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Matrix ι ι ℝ} (hT : IsLeftStochastic T) :
    IsCoarseGrainingDilation T := by
  obtain ⟨R, hR_std, _⟩ := exists_standardDilation_unistochastic hT
  obtain ⟨ρ, hR_env⟩ := isEnvDilation_of_isStandardDilation hR_std
  exact isCoarseGrainingDilation_of_envDilation hR_env

/-- Concrete non-degenerate instantiation: the `2 × 2` matrix from `counterexample_theorem_T1`,
which admits no uniform coarse-graining dilation, nevertheless admits a general dilation by
coarse graining. -/
theorem isCoarseGrainingDilation_boundary_example :
    IsCoarseGrainingDilation
      (Matrix.of fun (i _j : Fin 2) ↦ if i = 0 then (1 : ℝ) else 0) :=
  exists_coarseGrainingDilation counterexample_theorem_T1.1

end GeneralCoarseGrainingDilation

/-! ### 2. Bi-stochastic entropy monotonicity and Birkhoff–von Neumann representation -/

section BiStochasticEntropy

variable {δ : Type*}

/-- Every permutation matrix is bi-stochastic. -/
lemma isBiStochastic_permMatrix [Fintype δ] [DecidableEq δ] (σ : Equiv.Perm δ) :
    IsBiStochastic (σ.permMatrix ℝ) :=
  (isBiStochastic_iff_mem_doublyStochastic (σ.permMatrix ℝ)).2 permMatrix_mem_doublyStochastic

/-- Shannon entropy is invariant under permutations of the state space. -/
theorem simplexEntropy_permMatrix [Fintype δ] [DecidableEq δ] (σ : Equiv.Perm δ)
    (p : StdSimplex ℝ δ) :
    simplexEntropy
        (applyStochastic (σ.permMatrix ℝ) (isBiStochastic_permMatrix σ).left p) =
      simplexEntropy p := by
  rw [simplexEntropy_eq_sum, simplexEntropy_eq_sum]
  have hwt : ∀ i : δ,
      (applyStochastic (σ.permMatrix ℝ) (isBiStochastic_permMatrix σ).left p).weights i =
        p.weights (σ i) := fun i ↦ by
    rw [coe_weights_applyStochastic, Matrix.permMatrix_mulVec]
    rfl
  simp_rw [hwt]
  exact Equiv.sum_comp σ fun i ↦ Real.negMulLog (p.weights i)

/-- Birkhoff–von Neumann theorem: every square bi-stochastic matrix is a convex combination of
permutation matrices. -/
theorem exists_eq_sum_perm_of_isBiStochastic [Fintype δ] [DecidableEq δ]
    {S : Matrix δ δ ℝ} (hS : IsBiStochastic S) :
    ∃ w : Equiv.Perm δ → ℝ,
      (∀ σ, 0 ≤ w σ) ∧ ∑ σ, w σ = 1 ∧ S = ∑ σ, w σ • σ.permMatrix ℝ := by
  obtain ⟨w, hw1, hw2, hw3⟩ :=
    exists_eq_sum_perm_of_mem_doublyStochastic ((isBiStochastic_iff_mem_doublyStochastic S).1 hS)
  exact ⟨w, hw1, hw2, hw3.symm⟩

/-- Shannon entropy is non-decreasing under multiplication by any bi-stochastic matrix:
`H(p) ≤ H(S p)`. -/
theorem simplexEntropy_le_apply_of_isBiStochastic [Fintype δ] {S : Matrix δ δ ℝ}
    (hS : IsBiStochastic S) (p : StdSimplex ℝ δ) :
    simplexEntropy p ≤ simplexEntropy (applyStochastic S hS.left p) := by
  rw [simplexEntropy_eq_sum, simplexEntropy_eq_sum]
  have hconc : ∀ i : δ,
      ∑ j : δ, S i j * Real.negMulLog (p.weights j) ≤
        Real.negMulLog ((applyStochastic S hS.left p).weights i) := fun i ↦ by
    rw [applyStochastic_apply]
    simpa [smul_eq_mul] using
      Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
        (fun j _ ↦ hS.nonneg i j) (hS.sum_row i)
        (fun j _ ↦ Set.mem_Ici.mpr (p.weights_nonneg j))
  calc ∑ j : δ, Real.negMulLog (p.weights j)
      = ∑ j : δ, (∑ i : δ, S i j) * Real.negMulLog (p.weights j) := by
          simp_rw [hS.sum_col, one_mul]
    _ = ∑ i : δ, ∑ j : δ, S i j * Real.negMulLog (p.weights j) := by
          simp_rw [Finset.sum_mul]
          exact Finset.sum_comm
    _ ≤ ∑ i : δ, Real.negMulLog ((applyStochastic S hS.left p).weights i) :=
          Finset.sum_le_sum fun i _ ↦ hconc i

end BiStochasticEntropy

/-! ### 3. Product distributions, marginals, subadditivity, and entropy balance -/

section ProductAndEntropyBalance

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Product probability distribution `p ⊗ ρ` on `ι × κ`. -/
noncomputable def productSimplex (p : StdSimplex ℝ ι) (ρ : StdSimplex ℝ κ) :
    StdSimplex ℝ (ι × κ) where
  weights := Finsupp.equivFunOnFinite.symm (productVec p.weights ρ.weights)
  nonneg x := mul_nonneg (p.weights_nonneg x.1) (ρ.weights_nonneg x.2)
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [Fintype.sum_prod_type, ← Finset.mul_sum, p.total_of_fintype, ρ.total_of_fintype]

/-- Definitional unfolding of `productSimplex`. -/
lemma productSimplex_def (p : StdSimplex ℝ ι) (ρ : StdSimplex ℝ κ) :
    productSimplex p ρ =
      { weights := Finsupp.equivFunOnFinite.symm (productVec p.weights ρ.weights)
        nonneg := fun x ↦ mul_nonneg (p.weights_nonneg x.1) (ρ.weights_nonneg x.2)
        total := by
          rw [Finsupp.sum_fintype _ _ (by simp)]
          simp [Fintype.sum_prod_type, ← Finset.mul_sum, p.total_of_fintype,
            ρ.total_of_fintype] } :=
  rfl

/-- Pointwise coordinate formula `(p ⊗ ρ)_{i, j} = p_i ρ_j`. -/
@[simp, grind =]
lemma productSimplex_apply (p : StdSimplex ℝ ι) (ρ : StdSimplex ℝ κ) (x : ι × κ) :
    (productSimplex p ρ).weights x = p.weights x.1 * ρ.weights x.2 :=
  rfl

/-- First marginal distribution `M₁ P` on `ι` of a joint distribution `P` on `ι × κ`. -/
noncomputable def firstMarginalSimplex (P : StdSimplex ℝ (ι × κ)) : StdSimplex ℝ ι where
  weights := Finsupp.equivFunOnFinite.symm (firstMarginalVec P.weights)
  nonneg i := Finset.sum_nonneg fun j _ ↦ P.weights_nonneg (i, j)
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, firstMarginalVec_apply,
      ← Fintype.sum_prod_type]
    exact P.total_of_fintype

/-- Definitional unfolding of `firstMarginalSimplex`. -/
lemma firstMarginalSimplex_def (P : StdSimplex ℝ (ι × κ)) :
    firstMarginalSimplex P =
      { weights := Finsupp.equivFunOnFinite.symm (firstMarginalVec P.weights)
        nonneg := fun i ↦ Finset.sum_nonneg fun j _ ↦ P.weights_nonneg (i, j)
        total := by
          rw [Finsupp.sum_fintype _ _ (by simp)]
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply, firstMarginalVec_apply,
            ← Fintype.sum_prod_type]
          exact P.total_of_fintype } :=
  rfl

/-- Pointwise coordinate formula `(M₁ P)_i = ∑ j, P_{i, j}`. -/
@[simp, grind =]
lemma firstMarginalSimplex_apply (P : StdSimplex ℝ (ι × κ)) (i : ι) :
    (firstMarginalSimplex P).weights i = ∑ j, P.weights (i, j) :=
  rfl

/-- Second marginal distribution `M₂ P` on `κ` of a joint distribution `P` on `ι × κ`. -/
noncomputable def secondMarginalSimplex (P : StdSimplex ℝ (ι × κ)) : StdSimplex ℝ κ where
  weights := Finsupp.equivFunOnFinite.symm (fun j ↦ ∑ i, P.weights (i, j))
  nonneg j := Finset.sum_nonneg fun i _ ↦ P.weights_nonneg (i, j)
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type]
    exact P.total_of_fintype

/-- Definitional unfolding of `secondMarginalSimplex`. -/
lemma secondMarginalSimplex_def (P : StdSimplex ℝ (ι × κ)) :
    secondMarginalSimplex P =
      { weights := Finsupp.equivFunOnFinite.symm (fun j ↦ ∑ i, P.weights (i, j))
        nonneg := fun j ↦ Finset.sum_nonneg fun i _ ↦ P.weights_nonneg (i, j)
        total := by
          rw [Finsupp.sum_fintype _ _ (by simp)]
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
          rw [Finset.sum_comm, ← Fintype.sum_prod_type]
          exact P.total_of_fintype } :=
  rfl

/-- Pointwise coordinate formula `(M₂ P)_j = ∑ i, P_{i, j}`. -/
@[simp, grind =]
lemma secondMarginalSimplex_apply (P : StdSimplex ℝ (ι × κ)) (j : κ) :
    (secondMarginalSimplex P).weights j = ∑ i, P.weights (i, j) :=
  rfl

/-- First marginal of a product distribution `p ⊗ ρ` equals `p`. -/
@[simp]
lemma firstMarginalSimplex_productSimplex (p : StdSimplex ℝ ι) (ρ : StdSimplex ℝ κ) :
    firstMarginalSimplex (productSimplex p ρ) = p := by
  ext i
  simp [← Finset.mul_sum, ρ.total_of_fintype]

/-- Second marginal of a product distribution `p ⊗ ρ` equals `ρ`. -/
@[simp]
lemma secondMarginalSimplex_productSimplex (p : StdSimplex ℝ ι) (ρ : StdSimplex ℝ κ) :
    secondMarginalSimplex (productSimplex p ρ) = ρ := by
  ext j
  simp [← Finset.sum_mul, p.total_of_fintype]

/-- Additivity of Shannon entropy on product distributions: `H(p ⊗ ρ) = H(p) + H(ρ)`. -/
theorem simplexEntropy_productSimplex (p : StdSimplex ℝ ι) (ρ : StdSimplex ℝ κ) :
    simplexEntropy (productSimplex p ρ) = simplexEntropy p + simplexEntropy ρ := by
  rw [simplexEntropy_eq_sum, simplexEntropy_eq_sum, simplexEntropy_eq_sum, Fintype.sum_prod_type]
  have hterm : ∀ (i : ι) (j : κ),
      Real.negMulLog ((productSimplex p ρ).weights (i, j)) =
        ρ.weights j * Real.negMulLog (p.weights i) +
          p.weights i * Real.negMulLog (ρ.weights j) := fun i j ↦ by
    rw [productSimplex_apply, Real.negMulLog_mul]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  simp_rw [← Finset.sum_mul, ρ.total_of_fintype, p.total_of_fintype, one_mul]

/-- Subadditivity of Shannon entropy under marginals: `H(P) ≤ H(M₁ P) + H(M₂ P)`. -/
theorem simplexEntropy_le_add_marginals (P : StdSimplex ℝ (ι × κ)) :
    simplexEntropy P ≤
      simplexEntropy (firstMarginalSimplex P) + simplexEntropy (secondMarginalSimplex P) := by
  let Q : StdSimplex ℝ (ι × κ) :=
    productSimplex (firstMarginalSimplex P) (secondMarginalSimplex P)
  have hsub : (simplexToPMF P).support ⊆ (simplexToPMF Q).support := by
    rintro ⟨i, j⟩ hij
    rw [PMF.mem_support_iff, simplexToPMF_apply] at hij ⊢
    have hP_pos : 0 < P.weights (i, j) := by
      by_contra hle
      push Not at hle
      exact hij (ENNReal.ofReal_eq_zero.mpr hle)
    have h1_pos : 0 < (firstMarginalSimplex P).weights i :=
      lt_of_lt_of_le hP_pos (Finset.single_le_sum (fun k _ ↦ P.weights_nonneg (i, k))
        (Finset.mem_univ j))
    have h2_pos : 0 < (secondMarginalSimplex P).weights j :=
      lt_of_lt_of_le hP_pos (Finset.single_le_sum (fun k _ ↦ P.weights_nonneg (k, j))
        (Finset.mem_univ i))
    have hQ_pos : 0 < Q.weights (i, j) := mul_pos h1_pos h2_pos
    exact (ENNReal.ofReal_pos.mpr hQ_pos).ne'
  have hgibbs := InformationTheory.pmfShannonEntropy_le_pmfCrossEntropy
    (simplexToPMF P) (simplexToPMF Q)
  rw [InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal,
    InformationTheory.pmfCrossEntropy_fintype hsub] at hgibbs
  simp only [toReal_simplexToPMF_apply] at hgibbs
  have hcross_eq :
      (∑ x : ι × κ, -P.weights x * Real.log (Q.weights x)) =
        simplexEntropy (firstMarginalSimplex P) + simplexEntropy (secondMarginalSimplex P) := by
    rw [Fintype.sum_prod_type, simplexEntropy_eq_sum, simplexEntropy_eq_sum]
    have hterm : ∀ (i : ι) (j : κ),
        -P.weights (i, j) * Real.log (Q.weights (i, j)) =
          -(P.weights (i, j) * Real.log ((firstMarginalSimplex P).weights i)) -
            P.weights (i, j) * Real.log ((secondMarginalSimplex P).weights j) := fun i j ↦ by
      by_cases hP0 : P.weights (i, j) = 0
      · simp [hP0]
      · have hP_pos : 0 < P.weights (i, j) :=
          lt_of_le_of_ne (P.weights_nonneg (i, j)) (Ne.symm hP0)
        have h1_pos : 0 < (firstMarginalSimplex P).weights i :=
          lt_of_lt_of_le hP_pos (Finset.single_le_sum (fun k _ ↦ P.weights_nonneg (i, k))
            (Finset.mem_univ j))
        have h2_pos : 0 < (secondMarginalSimplex P).weights j :=
          lt_of_lt_of_le hP_pos (Finset.single_le_sum (fun k _ ↦ P.weights_nonneg (k, j))
            (Finset.mem_univ i))
        have hQij : Q.weights (i, j) =
            (firstMarginalSimplex P).weights i * (secondMarginalSimplex P).weights j := rfl
        rw [hQij, Real.log_mul h1_pos.ne' h2_pos.ne']
        ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]
    rw [Finset.sum_comm (f := fun i j ↦ P.weights (i, j) *
      Real.log ((secondMarginalSimplex P).weights j))]
    simp_rw [← Finset.sum_mul]
    simp only [firstMarginalSimplex_apply, secondMarginalSimplex_apply, Real.negMulLog, neg_mul,
      Finset.sum_neg_distrib]
    ring
  have hnonneg : 0 ≤ ∑ x : ι × κ, -P.weights x * Real.log (Q.weights x) := by
    rw [hcross_eq]
    exact add_nonneg (simplexEntropy_nonneg _) (simplexEntropy_nonneg _)
  have hle : InformationTheory.pmfShannonEntropyReal (simplexToPMF P) ≤
      ∑ x : ι × κ, -P.weights x * Real.log (Q.weights x) :=
    (ENNReal.ofReal_le_ofReal_iff hnonneg).1 hgibbs
  rw [simplexEntropy_def]
  exact hle.trans_eq hcross_eq

/-- Every matrix admitting an environmental dilation is left-stochastic. -/
theorem isLeftStochastic_of_isEnvDilation {T : Matrix ι ι ℝ} {ρ : StdSimplex ℝ κ}
    {R : Matrix (ι × κ) (ι × κ) ℝ} (hR : IsEnvDilation T ρ R) :
    IsLeftStochastic T := by
  classical
  have hforall := (isEnvDilation_iff_forall T ρ R).1 hR
  rw [isLeftStochastic_iff]
  refine ⟨fun m n ↦ ?_, fun n ↦ ?_⟩
  · have h := hforall.2 (.single n) m
    have hLHS : (∑ k : ι, T m k * (StdSimplex.single (R := ℝ) n).weights k) = T m n := by
      have hterm : ∀ k : ι,
          T m k * (StdSimplex.single (R := ℝ) n).weights k = if n = k then T m k else 0 :=
        fun k ↦ by
          by_cases hnk : n = k
          · subst hnk; simp
          · simp [hnk]
      simp_rw [hterm]
      simp
    rw [hLHS] at h
    rw [h]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hR.1.nonneg (m, i) (k, j)) (StdSimplex.single n |>.weights_nonneg k))
        (ρ.weights_nonneg j)
  · have hsum := congrArg Finset.univ.sum (hR.2 (.single n))
    change ∑ m : ι, (T *ᵥ (StdSimplex.single (R := ℝ) n).weights) m =
      ∑ m : ι, firstMarginalVec (R *ᵥ productVec (StdSimplex.single (R := ℝ) n).weights ρ.weights) m
      at hsum
    have hLHS : (∑ m : ι, (T *ᵥ (StdSimplex.single (R := ℝ) n).weights) m) = ∑ m : ι, T m n := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      have hterm : ∀ k : ι,
          T m k * (StdSimplex.single (R := ℝ) n).weights k = if n = k then T m k else 0 :=
        fun k ↦ by
          by_cases hnk : n = k
          · subst hnk; simp
          · simp [hnk]
      simp_rw [hterm]
      simp
    have hRHS :
        (∑ m : ι, firstMarginalVec (R *ᵥ productVec (StdSimplex.single (R := ℝ) n).weights
          ρ.weights) m) = 1 := by
      simp_rw [firstMarginalVec_apply]
      rw [← Fintype.sum_prod_type (fun q : ι × κ ↦
        (R *ᵥ productVec (StdSimplex.single (R := ℝ) n).weights ρ.weights) q)]
      rw [sum_mulVec_of_isLeftStochastic hR.1.left]
      exact (productSimplex (.single n) ρ).total_of_fintype
    exact hLHS.symm.trans (hsum.trans hRHS)

/-- First marginal of the dilated evolution `R (p ⊗ ρ)` equals `T p` for any environmental
dilation `(κ, ρ, R)` of `T`. -/
theorem firstMarginalSimplex_applyStochastic_of_isEnvDilation
    {T : Matrix ι ι ℝ} {ρ : StdSimplex ℝ κ} {R : Matrix (ι × κ) (ι × κ) ℝ}
    (hR : IsEnvDilation T ρ R) (p : StdSimplex ℝ ι) :
    firstMarginalSimplex (applyStochastic R hR.1.left (productSimplex p ρ)) =
      applyStochastic T (isLeftStochastic_of_isEnvDilation hR) p := by
  ext m
  have h := congrFun (hR.2 p) m
  exact h.symm

/-- Second-law entropy balance for an environmental dilation `(κ, ρ, R)` of `T`:
`H(p) ≤ H(p) + H(ρ) = H(p ⊗ ρ) ≤ H(R(p ⊗ ρ)) ≤ H(T p) + H(M₂(R(p ⊗ ρ)))`. -/
theorem entropy_balance_of_isEnvDilation
    {T : Matrix ι ι ℝ} {ρ : StdSimplex ℝ κ} {R : Matrix (ι × κ) (ι × κ) ℝ}
    (hR : IsEnvDilation T ρ R) (p : StdSimplex ℝ ι) :
    let P := productSimplex p ρ
    let Q := applyStochastic R hR.1.left P
    let Q₁ := applyStochastic T (isLeftStochastic_of_isEnvDilation hR) p
    let Q₂ := secondMarginalSimplex Q
    simplexEntropy P = simplexEntropy p + simplexEntropy ρ ∧
    firstMarginalSimplex Q = Q₁ ∧
    simplexEntropy p ≤ simplexEntropy P ∧
    simplexEntropy P ≤ simplexEntropy Q ∧
    simplexEntropy Q ≤ simplexEntropy Q₁ + simplexEntropy Q₂ := by
  intro P Q Q₁ Q₂
  have hprod : simplexEntropy P = simplexEntropy p + simplexEntropy ρ :=
    simplexEntropy_productSimplex p ρ
  have hmarg : firstMarginalSimplex Q = Q₁ :=
    firstMarginalSimplex_applyStochastic_of_isEnvDilation hR p
  refine ⟨hprod, hmarg, ?_, ?_, ?_⟩
  · rw [hprod]
    linarith [simplexEntropy_nonneg ρ]
  · exact simplexEntropy_le_apply_of_isBiStochastic hR.1 P
  · rw [← hmarg]
    exact simplexEntropy_le_add_marginals Q

end ProductAndEntropyBalance

/-! ### 4. Entropy-decreasing set `D(T)`, convexity, and fixed-point face (Erratum 4) -/

section EntropyDecreasingSet

/-- Standard probability simplex embedded in `ι → ℝ`:
`{p : ι → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}`. -/
def simplexVecSet (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- Membership characterization for `simplexVecSet`. -/
@[simp, grind =]
lemma mem_simplexVecSet_iff {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    p ∈ simplexVecSet ι ↔ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 :=
  Iff.rfl

/-- `simplexVecSet ι` is a convex subset of `ι → ℝ`. -/
theorem convex_simplexVecSet (ι : Type*) [Fintype ι] : Convex ℝ (simplexVecSet ι) := by
  rintro x ⟨hx_nn, hx_sum⟩ y ⟨hy_nn, hy_sum⟩ a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx_nn i)) (mul_nonneg hb (hy_nn i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hx_sum, hy_sum]
  linarith

/-- Uniform barycenter vector `(|ι|)⁻¹ e` in `ι → ℝ`. -/
noncomputable def barycenterVec (ι : Type*) [Fintype ι] : ι → ℝ :=
  fun _ ↦ (Fintype.card ι : ℝ)⁻¹

/-- Pointwise evaluation of `barycenterVec`. -/
@[simp, grind =]
lemma barycenterVec_apply {ι : Type*} [Fintype ι] (i : ι) :
    barycenterVec ι i = (Fintype.card ι : ℝ)⁻¹ :=
  rfl

variable {ι : Type*} [Fintype ι]

/-- `barycenterVec ι` belongs to `simplexVecSet ι`. -/
lemma barycenterVec_mem_simplexVecSet [Nonempty ι] :
    barycenterVec ι ∈ simplexVecSet ι := by
  refine ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [hne]

/-- Entropy-decreasing subset `D(T) = {p ∈ simplexVecSet ι | H(T p) ≤ H(p)}` in `ι → ℝ`. -/
def entropyDecreaseVec (T : Matrix ι ι ℝ) : Set (ι → ℝ) :=
  {p ∈ simplexVecSet ι | vecEntropy (T *ᵥ p) ≤ vecEntropy p}

/-- Membership characterization for `entropyDecreaseVec`. -/
@[simp, grind =]
lemma mem_entropyDecreaseVec_iff (T : Matrix ι ι ℝ) (p : ι → ℝ) :
    p ∈ entropyDecreaseVec T ↔ p ∈ simplexVecSet ι ∧ vecEntropy (T *ᵥ p) ≤ vecEntropy p :=
  Iff.rfl

/-- Fixed-point subset `F(T) = {p ∈ simplexVecSet ι | T p = p}` in `ι → ℝ`. -/
def fixedPointsVec (T : Matrix ι ι ℝ) : Set (ι → ℝ) :=
  {p ∈ simplexVecSet ι | T *ᵥ p = p}

/-- Membership characterization for `fixedPointsVec`. -/
@[simp, grind =]
lemma mem_fixedPointsVec_iff (T : Matrix ι ι ℝ) (p : ι → ℝ) :
    p ∈ fixedPointsVec T ↔ p ∈ simplexVecSet ι ∧ T *ᵥ p = p :=
  Iff.rfl

/-- Every fixed point of `T` lies in `entropyDecreaseVec T`. -/
theorem fixedPointsVec_subset_entropyDecreaseVec (T : Matrix ι ι ℝ) :
    fixedPointsVec T ⊆ entropyDecreaseVec T := by
  rintro p ⟨hp_mem, hp_fix⟩
  refine ⟨hp_mem, ?_⟩
  rw [hp_fix]

/-- `fixedPointsVec T` is a convex subset of `ι → ℝ`. -/
theorem convex_fixedPointsVec (T : Matrix ι ι ℝ) : Convex ℝ (fixedPointsVec T) := by
  rintro x ⟨hx_mem, hx_fix⟩ y ⟨hy_mem, hy_fix⟩ a b ha hb hab
  refine ⟨convex_simplexVecSet ι hx_mem hy_mem ha hb hab, ?_⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hx_fix, hy_fix]

/-- Entropy-decreasing subset `D(T) = {p : StdSimplex ℝ ι | H(T p) ≤ H(p)}` of `StdSimplex ℝ ι`.
-/
def entropyDecreaseSimplex (T : Matrix ι ι ℝ) (hT : IsLeftStochastic T) : Set (StdSimplex ℝ ι) :=
  {p | simplexEntropy (applyStochastic T hT p) ≤ simplexEntropy p}

/-- Membership characterization for `entropyDecreaseSimplex`. -/
@[simp, grind =]
lemma mem_entropyDecreaseSimplex_iff (T : Matrix ι ι ℝ) (hT : IsLeftStochastic T)
    (p : StdSimplex ℝ ι) :
    p ∈ entropyDecreaseSimplex T hT ↔ simplexEntropy (applyStochastic T hT p) ≤ simplexEntropy p :=
  Iff.rfl

/-- Bridge between `entropyDecreaseSimplex` and `entropyDecreaseVec`. -/
lemma mem_entropyDecreaseSimplex_iff_weights (T : Matrix ι ι ℝ) (hT : IsLeftStochastic T)
    (p : StdSimplex ℝ ι) :
    p ∈ entropyDecreaseSimplex T hT ↔ (p.weights : ι → ℝ) ∈ entropyDecreaseVec T := by
  rw [mem_entropyDecreaseSimplex_iff, mem_entropyDecreaseVec_iff,
    and_iff_right ⟨p.weights_nonneg, p.total_of_fintype⟩, simplexEntropy_eq_vecEntropy,
    simplexEntropy_eq_vecEntropy, coe_weights_applyStochastic]

/-- Fixed-point subset `F(T) = {p : StdSimplex ℝ ι | IsFixedPoint T p}` of `StdSimplex ℝ ι`. -/
def fixedPointsSimplex (T : Matrix ι ι ℝ) : Set (StdSimplex ℝ ι) :=
  {p | IsFixedPoint T p}

/-- Membership characterization for `fixedPointsSimplex`. -/
@[simp, grind =]
lemma mem_fixedPointsSimplex_iff (T : Matrix ι ι ℝ) (p : StdSimplex ℝ ι) :
    p ∈ fixedPointsSimplex T ↔ IsFixedPoint T p :=
  Iff.rfl

/-- Bridge between `fixedPointsSimplex` and `fixedPointsVec`. -/
lemma mem_fixedPointsSimplex_iff_weights (T : Matrix ι ι ℝ) (p : StdSimplex ℝ ι) :
    p ∈ fixedPointsSimplex T ↔ (p.weights : ι → ℝ) ∈ fixedPointsVec T := by
  rw [mem_fixedPointsSimplex_iff, mem_fixedPointsVec_iff,
    and_iff_right ⟨p.weights_nonneg, p.total_of_fintype⟩, isFixedPoint_iff]

/-- Every fixed point of `T` lies in `entropyDecreaseSimplex T hT`. -/
theorem fixedPointsSimplex_subset_entropyDecreaseSimplex (T : Matrix ι ι ℝ)
    (hT : IsLeftStochastic T) :
    fixedPointsSimplex T ⊆ entropyDecreaseSimplex T hT := fun p hp ↦ by
  rw [mem_entropyDecreaseSimplex_iff, (isFixedPoint_iff_applyStochastic hT p).1 hp]

/-- The uniform barycenter always belongs to `entropyDecreaseSimplex T hT` because it maximizes
Shannon entropy on `StdSimplex ℝ ι`. -/
theorem barycenterSimplex_mem_entropyDecreaseSimplex [Nonempty ι] {T : Matrix ι ι ℝ}
    (hT : IsLeftStochastic T) :
    barycenterSimplex ι ∈ entropyDecreaseSimplex T hT := by
  rw [mem_entropyDecreaseSimplex_iff, simplexEntropy_barycenter]
  exact simplexEntropy_le_log_card _

private noncomputable def klProdTerm (T : Matrix ι ι ℝ) (q : ι → ℝ) (i j : ι) : ℝ :=
  T i j * q j * Real.log (q j / (T *ᵥ q) i)

private lemma klProdTerm_eq {T : Matrix ι ι ℝ} (hT_nn : ∀ i j, 0 ≤ T i j)
    {q : ι → ℝ} (hq_nn : ∀ j, 0 ≤ q j) (i j : ι) :
    klProdTerm T q i j =
      -(T i j * Real.negMulLog (q j)) - (T i j * q j) * Real.log ((T *ᵥ q) i) := by
  rw [klProdTerm, Real.negMulLog]
  by_cases hT0 : T i j = 0
  · simp [hT0]
  by_cases hq0 : q j = 0
  · simp [hq0]
  have hT_pos : 0 < T i j := lt_of_le_of_ne (hT_nn i j) (Ne.symm hT0)
  have hq_pos : 0 < q j := lt_of_le_of_ne (hq_nn j) (Ne.symm hq0)
  have hTq_pos : 0 < (T *ᵥ q) i := by
    change 0 < ∑ k : ι, T i k * q k
    exact lt_of_lt_of_le (mul_pos hT_pos hq_pos)
      (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hT_nn i k) (hq_nn k)) (Finset.mem_univ j))
  rw [Real.log_div hq_pos.ne' hTq_pos.ne']
  ring

private lemma sum_klProdTerm_eq {T : Matrix ι ι ℝ} (hT : IsLeftStochastic T)
    {q : ι → ℝ} (hq_nn : ∀ j, 0 ≤ q j) :
    ∑ i : ι, ∑ j : ι, klProdTerm T q i j = vecEntropy (T *ᵥ q) - vecEntropy q := by
  simp_rw [klProdTerm_eq hT.nonneg hq_nn, Finset.sum_sub_distrib]
  have h1 : (∑ i : ι, ∑ j : ι, -(T i j * Real.negMulLog (q j))) = -vecEntropy q := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hT.sum_col, one_mul, vecEntropy_def]
  have h2 : (∑ i : ι, ∑ j : ι, (T i j * q j) * Real.log ((T *ᵥ q) i)) =
      -vecEntropy (T *ᵥ q) := by
    rw [vecEntropy_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul]
    change (T *ᵥ q) i * Real.log ((T *ᵥ q) i) = -Real.negMulLog ((T *ᵥ q) i)
    rw [Real.negMulLog]
    ring
  rw [h1, h2]
  ring

private lemma pair_mul_log_div_le {a b u₁ u₂ v₁ v₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (h1 : u₁ ≠ 0 → 0 < v₁) (h2 : u₂ ≠ 0 → 0 < v₂) :
    (a * u₁ + b * u₂) * Real.log ((a * u₁ + b * u₂) / (a * v₁ + b * v₂)) ≤
      a * (u₁ * Real.log (u₁ / v₁)) + b * (u₂ * Real.log (u₂ / v₂)) := by
  by_cases hu1_0 : u₁ = 0
  · subst hu1_0
    simp only [mul_zero, zero_add]
    by_cases hu2_0 : u₂ = 0
    · subst hu2_0
      simp
    have hu2_pos : 0 < u₂ := lt_of_le_of_ne hu₂ (Ne.symm hu2_0)
    have hv2_pos : 0 < v₂ := h2 hu2_0
    have hden_pos : 0 < a * v₁ + b * v₂ :=
      add_pos_of_nonneg_of_pos (mul_nonneg ha.le hv₁) (mul_pos hb hv2_pos)
    have hdiv_le : (b * u₂) / (a * v₁ + b * v₂) ≤ u₂ / v₂ := by
      rw [div_le_div_iff₀ hden_pos hv2_pos]
      nlinarith [mul_nonneg ha.le (mul_nonneg hv₁ hu₂)]
    have hlog := Real.log_le_log (div_pos (mul_pos hb hu2_pos) hden_pos) hdiv_le
    nlinarith [mul_pos hb hu2_pos]
  by_cases hu2_0 : u₂ = 0
  · subst hu2_0
    simp only [mul_zero, add_zero]
    have hu1_pos : 0 < u₁ := lt_of_le_of_ne hu₁ (Ne.symm hu1_0)
    have hv1_pos : 0 < v₁ := h1 hu1_0
    have hden_pos : 0 < a * v₁ + b * v₂ :=
      add_pos_of_pos_of_nonneg (mul_pos ha hv1_pos) (mul_nonneg hb.le hv₂)
    have hdiv_le : (a * u₁) / (a * v₁ + b * v₂) ≤ u₁ / v₁ := by
      rw [div_le_div_iff₀ hden_pos hv1_pos]
      nlinarith [mul_nonneg hb.le (mul_nonneg hv₂ hu1_pos.le)]
    have hlog := Real.log_le_log (div_pos (mul_pos ha hu1_pos) hden_pos) hdiv_le
    nlinarith [mul_pos ha hu1_pos]
  have hu1_pos : 0 < u₁ := lt_of_le_of_ne hu₁ (Ne.symm hu1_0)
  have hu2_pos : 0 < u₂ := lt_of_le_of_ne hu₂ (Ne.symm hu2_0)
  have hv1_pos : 0 < v₁ := h1 hu1_0
  have hv2_pos : 0 < v₂ := h2 hu2_0
  let U : Fin 2 → ℝ := ![a * u₁, b * u₂]
  let V : Fin 2 → ℝ := ![a * v₁, b * v₂]
  have hls := InformationTheory.sum_mul_log_div_le
    (s := Finset.univ) ⟨0, Finset.mem_univ 0⟩ (a := U) (b := V)
    (fun k _ ↦ by fin_cases k <;> simp [U, mul_nonneg, ha.le, hb.le, hu₁, hu₂])
    (fun k _ ↦ by fin_cases k <;> simp [V, ha, hb, hv1_pos, hv2_pos])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, U, V] at hls
  rw [mul_div_mul_left _ _ ha.ne', mul_div_mul_left _ _ hb.ne'] at hls
  linarith

private lemma pair_mul_log_div_eq_imp {a b u₁ u₂ v₁ v₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (h1 : u₁ ≠ 0 → 0 < v₁) (h2 : u₂ ≠ 0 → 0 < v₂)
    (heq : (a * u₁ + b * u₂) * Real.log ((a * u₁ + b * u₂) / (a * v₁ + b * v₂)) =
      a * (u₁ * Real.log (u₁ / v₁)) + b * (u₂ * Real.log (u₂ / v₂))) :
    u₁ * (a * v₁ + b * v₂) = v₁ * (a * u₁ + b * u₂) := by
  by_cases hu1_0 : u₁ = 0
  · subst hu1_0
    simp only [mul_zero, zero_add] at heq ⊢
    by_cases hu2_0 : u₂ = 0
    · subst hu2_0
      simp
    have hu2_pos : 0 < u₂ := lt_of_le_of_ne hu₂ (Ne.symm hu2_0)
    have hv2_pos : 0 < v₂ := h2 hu2_0
    have hden_pos : 0 < a * v₁ + b * v₂ :=
      add_pos_of_nonneg_of_pos (mul_nonneg ha.le hv₁) (mul_pos hb hv2_pos)
    have hlog_eq : Real.log ((b * u₂) / (a * v₁ + b * v₂)) = Real.log (u₂ / v₂) := by
      have hne : b * u₂ ≠ 0 := (mul_pos hb hu2_pos).ne'
      apply mul_left_cancel₀ hne
      simpa [mul_assoc] using heq
    have harg_eq : (b * u₂) / (a * v₁ + b * v₂) = u₂ / v₂ :=
      (Real.log_injOn_pos (div_pos (mul_pos hb hu2_pos) hden_pos)
        (div_pos hu2_pos hv2_pos)) hlog_eq
    rw [div_eq_div_iff hden_pos.ne' hv2_pos.ne'] at harg_eq
    have hav1 : a * v₁ = 0 := by
      nlinarith [mul_pos hb hu2_pos]
    have hv1_0 : v₁ = 0 := (mul_eq_zero.mp hav1).resolve_left ha.ne'
    simp [hv1_0]
  by_cases hu2_0 : u₂ = 0
  · subst hu2_0
    simp only [mul_zero, add_zero] at heq ⊢
    have hu1_pos : 0 < u₁ := lt_of_le_of_ne hu₁ (Ne.symm hu1_0)
    have hv1_pos : 0 < v₁ := h1 hu1_0
    have hden_pos : 0 < a * v₁ + b * v₂ :=
      add_pos_of_pos_of_nonneg (mul_pos ha hv1_pos) (mul_nonneg hb.le hv₂)
    have hlog_eq : Real.log ((a * u₁) / (a * v₁ + b * v₂)) = Real.log (u₁ / v₁) := by
      have hne : a * u₁ ≠ 0 := (mul_pos ha hu1_pos).ne'
      apply mul_left_cancel₀ hne
      simpa [mul_assoc] using heq
    have harg_eq : (a * u₁) / (a * v₁ + b * v₂) = u₁ / v₁ :=
      (Real.log_injOn_pos (div_pos (mul_pos ha hu1_pos) hden_pos)
        (div_pos hu1_pos hv1_pos)) hlog_eq
    rw [div_eq_div_iff hden_pos.ne' hv1_pos.ne'] at harg_eq
    nlinarith
  have hu1_pos : 0 < u₁ := lt_of_le_of_ne hu₁ (Ne.symm hu1_0)
  have hu2_pos : 0 < u₂ := lt_of_le_of_ne hu₂ (Ne.symm hu2_0)
  have hv1_pos : 0 < v₁ := h1 hu1_0
  have hv2_pos : 0 < v₂ := h2 hu2_0
  let U : Fin 2 → ℝ := ![a * u₁, b * u₂]
  let V : Fin 2 → ℝ := ![a * v₁, b * v₂]
  have hiff := InformationTheory.sum_mul_log_div_eq_iff
    (s := Finset.univ) ⟨0, Finset.mem_univ 0⟩ (a := U) (b := V)
    (fun k _ ↦ by fin_cases k <;> simp [U, mul_nonneg, ha.le, hb.le, hu₁, hu₂])
    (fun k _ ↦ by fin_cases k <;> simp [V, ha, hb, hv1_pos, hv2_pos])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, U, V] at hiff
  rw [mul_div_mul_left _ _ ha.ne', mul_div_mul_left _ _ hb.ne'] at hiff
  have heq' : (a * u₁ + b * u₂) * Real.log ((a * u₁ + b * u₂) / (a * v₁ + b * v₂)) =
      a * u₁ * Real.log (u₁ / v₁) + b * u₂ * Real.log (u₂ / v₂) := by
    linarith
  have h0 := hiff.1 heq' 0 (Finset.mem_univ 0)
  simp only [Matrix.cons_val_zero] at h0
  nlinarith

private lemma klProdTerm_convex_comb_le {T : Matrix ι ι ℝ} (hT_nn : ∀ i j, 0 ≤ T i j)
    {x y : ι → ℝ} (hx_nn : ∀ j, 0 ≤ x j) (hy_nn : ∀ j, 0 ≤ y j)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i j : ι) :
    klProdTerm T (a • x + b • y) i j ≤ a * klProdTerm T x i j + b * klProdTerm T y i j := by
  by_cases hT0 : T i j = 0
  · simp [klProdTerm, hT0]
  have hT_pos : 0 < T i j := lt_of_le_of_ne (hT_nn i j) (Ne.symm hT0)
  have h1 : x j ≠ 0 → 0 < (T *ᵥ x) i := fun hxj ↦ by
    have hxj_pos : 0 < x j := lt_of_le_of_ne (hx_nn j) (Ne.symm hxj)
    change 0 < ∑ k : ι, T i k * x k
    exact lt_of_lt_of_le (mul_pos hT_pos hxj_pos)
      (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hT_nn i k) (hx_nn k)) (Finset.mem_univ j))
  have h2 : y j ≠ 0 → 0 < (T *ᵥ y) i := fun hyj ↦ by
    have hyj_pos : 0 < y j := lt_of_le_of_ne (hy_nn j) (Ne.symm hyj)
    change 0 < ∑ k : ι, T i k * y k
    exact lt_of_lt_of_le (mul_pos hT_pos hyj_pos)
      (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hT_nn i k) (hy_nn k)) (Finset.mem_univ j))
  have hTx_nn : 0 ≤ (T *ᵥ x) i :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hT_nn i k) (hx_nn k)
  have hTy_nn : 0 ≤ (T *ᵥ y) i :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hT_nn i k) (hy_nn k)
  have hp_j : (a • x + b • y) j = a * x j + b * y j := rfl
  have hTp_i : (T *ᵥ (a • x + b • y)) i = a * (T *ᵥ x) i + b * (T *ᵥ y) i := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    rfl
  simp only [klProdTerm, hp_j, hTp_i]
  have hpair := pair_mul_log_div_le ha hb (hx_nn j) (hy_nn j) hTx_nn hTy_nn h1 h2
  calc T i j * (a * x j + b * y j) *
        Real.log ((a * x j + b * y j) / (a * (T *ᵥ x) i + b * (T *ᵥ y) i))
      = T i j * ((a * x j + b * y j) *
          Real.log ((a * x j + b * y j) / (a * (T *ᵥ x) i + b * (T *ᵥ y) i))) := by ring
    _ ≤ T i j * (a * (x j * Real.log (x j / (T *ᵥ x) i)) +
          b * (y j * Real.log (y j / (T *ᵥ y) i))) :=
        mul_le_mul_of_nonneg_left hpair hT_pos.le
    _ = a * (T i j * x j * Real.log (x j / (T *ᵥ x) i)) +
          b * (T i j * y j * Real.log (y j / (T *ᵥ y) i)) := by ring

/-- Concavity of the entropy production difference `p ↦ H(p) - H(T p)` on `simplexVecSet ι` for
any square left-stochastic matrix `T`. -/
theorem concaveOn_entropySubVec {T : Matrix ι ι ℝ} (hT : IsLeftStochastic T) :
    ConcaveOn ℝ (simplexVecSet ι) (fun p ↦ vecEntropy p - vecEntropy (T *ᵥ p)) := by
  refine ⟨convex_simplexVecSet ι, ?_⟩
  rintro x ⟨hx_nn, _⟩ y ⟨hy_nn, _⟩ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simp
  have hp_nn : ∀ j, 0 ≤ (a • x + b • y) j := fun j ↦
    add_nonneg (mul_nonneg ha_pos.le (hx_nn j)) (mul_nonneg hb_pos.le (hy_nn j))
  have hsum_le :
      ∑ i : ι, ∑ j : ι, klProdTerm T (a • x + b • y) i j ≤
        ∑ i : ι, ∑ j : ι, (a * klProdTerm T x i j + b * klProdTerm T y i j) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      klProdTerm_convex_comb_le hT.nonneg hx_nn hy_nn ha_pos hb_pos i j
  rw [sum_klProdTerm_eq hT hp_nn] at hsum_le
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_klProdTerm_eq hT hx_nn,
    sum_klProdTerm_eq hT hy_nn] at hsum_le
  simp only [smul_eq_mul]
  linarith

/-- The entropy-decreasing subset `D(T)` is convex in `ι → ℝ`. -/
theorem convex_entropyDecreaseVec {T : Matrix ι ι ℝ} (hT : IsLeftStochastic T) :
    Convex ℝ (entropyDecreaseVec T) := by
  rintro x ⟨hx_mem, hx_le⟩ y ⟨hy_mem, hy_le⟩ a b ha hb hab
  refine ⟨convex_simplexVecSet ι hx_mem hy_mem ha hb hab, ?_⟩
  have hconc := (concaveOn_entropySubVec hT).2 hx_mem hy_mem ha hb hab
  simp only [smul_eq_mul] at hconc
  have hx_sub : 0 ≤ vecEntropy x - vecEntropy (T *ᵥ x) := sub_nonneg.mpr hx_le
  have hy_sub : 0 ≤ vecEntropy y - vecEntropy (T *ᵥ y) := sub_nonneg.mpr hy_le
  have hcomb : 0 ≤ a * (vecEntropy x - vecEntropy (T *ᵥ x)) +
      b * (vecEntropy y - vecEntropy (T *ᵥ y)) :=
    add_nonneg (mul_nonneg ha hx_sub) (mul_nonneg hb hy_sub)
  linarith

/-- The entropy-decreasing subset `D(T)` of `StdSimplex ℝ ι` is closed under convex combinations.
-/
theorem convex_entropyDecreaseSimplex {T : Matrix ι ι ℝ} (hT : IsLeftStochastic T)
    {x y : StdSimplex ℝ ι} (hx : x ∈ entropyDecreaseSimplex T hT)
    (hy : y ∈ entropyDecreaseSimplex T hT) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    convexCombPair a b ha hb hab x y ∈ entropyDecreaseSimplex T hT := by
  rw [mem_entropyDecreaseSimplex_iff_weights] at hx hy ⊢
  have hcomb := convex_entropyDecreaseVec hT hx hy ha hb hab
  have hwt : ((convexCombPair a b ha hb hab x y).weights : ι → ℝ) =
      a • (x.weights : ι → ℝ) + b • (y.weights : ι → ℝ) := by
    ext i
    simp
  rwa [hwt]

/-- Repaired face theorem: if `T` is left-stochastic and all diagonal entries `T i i` are
strictly positive, then the fixed-point set `F(T)` is a face (extreme subset) of `D(T)`. -/
theorem isExtreme_fixedPointsVec_of_diag_pos {T : Matrix ι ι ℝ} (hT : IsLeftStochastic T)
    (hdiag : ∀ i, 0 < T i i) :
    IsExtreme ℝ (entropyDecreaseVec T) (fixedPointsVec T) := by
  refine ⟨fixedPointsVec_subset_entropyDecreaseVec T, ?_⟩
  rintro x ⟨⟨hx_nn, hx_sum⟩, hx_dec⟩ y ⟨⟨hy_nn, hy_sum⟩, hy_dec⟩ p ⟨hp_mem, hp_fix⟩
    ⟨a, b, ha_pos, hb_pos, hab, rfl⟩
  refine ⟨⟨hx_nn, hx_sum⟩, ?_⟩
  have hp_nn : ∀ j, 0 ≤ (a • x + b • y) j := fun j ↦
    add_nonneg (mul_nonneg ha_pos.le (hx_nn j)) (mul_nonneg hb_pos.le (hy_nn j))
  have hterm_le : ∀ i j : ι,
      klProdTerm T (a • x + b • y) i j ≤ a * klProdTerm T x i j + b * klProdTerm T y i j :=
    fun i j ↦ klProdTerm_convex_comb_le hT.nonneg hx_nn hy_nn ha_pos hb_pos i j
  have hsum_le :
      (∑ i : ι, ∑ j : ι,
        (a * klProdTerm T x i j + b * klProdTerm T y i j - klProdTerm T (a • x + b • y) i j)) ≤
        0 := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_klProdTerm_eq hT hx_nn, sum_klProdTerm_eq hT hy_nn, sum_klProdTerm_eq hT hp_nn, hp_fix]
    have hx_nonpos : vecEntropy (T *ᵥ x) - vecEntropy x ≤ 0 := sub_nonpos.mpr hx_dec
    have hy_nonpos : vecEntropy (T *ᵥ y) - vecEntropy y ≤ 0 := sub_nonpos.mpr hy_dec
    nlinarith
  have hterm_eq : ∀ i j : ι,
      klProdTerm T (a • x + b • y) i j = a * klProdTerm T x i j + b * klProdTerm T y i j := by
    have hzero :
        (∑ i : ι, ∑ j : ι,
          (a * klProdTerm T x i j + b * klProdTerm T y i j - klProdTerm T (a • x + b • y) i j)) =
          0 :=
      le_antisymm hsum_le
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (hterm_le i j))
    have hall_i := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (hterm_le i j)).1 hzero
    intro i j
    have hall_j := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      sub_nonneg.mpr (hterm_le i k)).1 (hall_i i (Finset.mem_univ i)) j (Finset.mem_univ j)
    linarith
  have hdiag_rel : ∀ i : ι,
      x i * (a • x + b • y) i = (T *ᵥ x) i * (a • x + b • y) i := fun i ↦ by
    have heq_ii := hterm_eq i i
    have h1 : x i ≠ 0 → 0 < (T *ᵥ x) i := fun hxi ↦ by
      have hxi_pos : 0 < x i := lt_of_le_of_ne (hx_nn i) (Ne.symm hxi)
      change 0 < ∑ k : ι, T i k * x k
      exact lt_of_lt_of_le (mul_pos (hdiag i) hxi_pos)
        (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hT.nonneg i k) (hx_nn k)) (Finset.mem_univ i))
    have h2 : y i ≠ 0 → 0 < (T *ᵥ y) i := fun hyi ↦ by
      have hyi_pos : 0 < y i := lt_of_le_of_ne (hy_nn i) (Ne.symm hyi)
      change 0 < ∑ k : ι, T i k * y k
      exact lt_of_lt_of_le (mul_pos (hdiag i) hyi_pos)
        (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hT.nonneg i k) (hy_nn k)) (Finset.mem_univ i))
    have hTx_nn : 0 ≤ (T *ᵥ x) i :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hT.nonneg i k) (hx_nn k)
    have hTy_nn : 0 ≤ (T *ᵥ y) i :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hT.nonneg i k) (hy_nn k)
    have hp_i : (a • x + b • y) i = a * x i + b * y i := rfl
    have hTp_eq : (T *ᵥ (a • x + b • y)) i = a * (T *ᵥ x) i + b * (T *ᵥ y) i := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      rfl
    have hpair_eq :
        (a * x i + b * y i) *
            Real.log ((a * x i + b * y i) / (a * (T *ᵥ x) i + b * (T *ᵥ y) i)) =
          a * (x i * Real.log (x i / (T *ᵥ x) i)) +
            b * (y i * Real.log (y i / (T *ᵥ y) i)) := by
      rw [klProdTerm, klProdTerm, klProdTerm, hp_i, hTp_eq] at heq_ii
      apply mul_left_cancel₀ (hdiag i).ne'
      linear_combination heq_ii
    have himp := pair_mul_log_div_eq_imp ha_pos hb_pos (hx_nn i) (hy_nn i) hTx_nn hTy_nn h1 h2
      hpair_eq
    rw [← hTp_eq, hp_fix] at himp
    exact himp
  ext i
  by_cases hp0 : (a • x + b • y) i = 0
  · have hpi_eq : a * x i + b * y i = 0 := hp0
    have hax0 : a * x i = 0 := by
      nlinarith [mul_nonneg ha_pos.le (hx_nn i), mul_nonneg hb_pos.le (hy_nn i)]
    have hxi0 : x i = 0 := (mul_eq_zero.mp hax0).resolve_left ha_pos.ne'
    have hsum_p0 : ∑ k : ι, T i k * (a • x + b • y) k = 0 := by
      change (T *ᵥ (a • x + b • y)) i = 0
      rw [hp_fix, hp0]
    have hterm_p0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hT.nonneg i k) (hp_nn k)).1 hsum_p0
    change ∑ k : ι, T i k * x k = x i
    rw [hxi0]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases mul_eq_zero.mp (hterm_p0 k (Finset.mem_univ k)) with hTik | hpk
    · simp [hTik]
    · have haxk : a * x k = 0 := by
        have hpk' : a * x k + b * y k = 0 := hpk
        nlinarith [mul_nonneg ha_pos.le (hx_nn k), mul_nonneg hb_pos.le (hy_nn k)]
      have hxk : x k = 0 := (mul_eq_zero.mp haxk).resolve_left ha_pos.ne'
      simp [hxk]
  · exact mul_right_cancel₀ hp0 (hdiag_rel i).symm

/-- Simplex-level face property: if `T` is left-stochastic with strictly positive diagonal entries
`∀ i, 0 < T i i`, and a nontrivial convex combination `a • x + b • y` (`0 < a`, `0 < b`) of two
elements `x, y ∈ entropyDecreaseSimplex T hT` is a fixed point of `T`, then both `x` and `y` are
fixed points of `T`. -/
theorem isExtreme_fixedPointsSimplex_of_diag_pos {T : Matrix ι ι ℝ} (hT : IsLeftStochastic T)
    (hdiag : ∀ i, 0 < T i i) {x y : StdSimplex ℝ ι}
    (hx : x ∈ entropyDecreaseSimplex T hT) (hy : y ∈ entropyDecreaseSimplex T hT)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hfix : convexCombPair a b ha.le hb.le hab x y ∈ fixedPointsSimplex T) :
    x ∈ fixedPointsSimplex T ∧ y ∈ fixedPointsSimplex T := by
  have hext := isExtreme_fixedPointsVec_of_diag_pos hT hdiag
  simp only [mem_entropyDecreaseSimplex_iff_weights, mem_fixedPointsSimplex_iff_weights]
    at hx hy hfix ⊢
  have hseg : ((convexCombPair a b ha.le hb.le hab x y).weights : ι → ℝ) ∈
      openSegment ℝ (x.weights : ι → ℝ) (y.weights : ι → ℝ) := by
    refine ⟨a, b, ha, hb, hab, ?_⟩
    ext i
    simp
  exact ⟨hext.left_mem_of_mem_openSegment hx hy hfix hseg,
    hext.right_mem_of_mem_openSegment hx hy hfix hseg⟩

/-- Erratum 4 disproof: for the `2 × 2` swap matrix `T = [[0, 1], [1, 0]]`, `T` is bi-stochastic
(hence left-stochastic), every distribution in `Δ(2)` preserves Shannon entropy so `D(T) = Δ(2)`,
and the unique fixed point `(1/2, 1/2)` lies strictly between `(1, 0), (0, 1) ∈ D(T)`, so `F(T)`
is not a face (`IsExtreme ℝ`) of `D(T)`. -/
theorem counterexample_fixedPointsVec_face :
    let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    IsBiStochastic T ∧ ¬ IsExtreme ℝ (entropyDecreaseVec T) (fixedPointsVec T) := by
  intro T
  have hT_bi : IsBiStochastic T := by
    rw [isBiStochastic_iff]
    refine ⟨fun i j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [T]
    · fin_cases j <;> simp [T]
    · fin_cases i <;> simp [T]
  refine ⟨hT_bi, fun hext ↦ ?_⟩
  let x : Fin 2 → ℝ := ![1, 0]
  let y : Fin 2 → ℝ := ![0, 1]
  let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hx_mem : x ∈ entropyDecreaseVec T := by
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [x], by simp [x]⟩, ?_⟩
    have hTx : T *ᵥ x = y := by
      ext i
      fin_cases i <;> simp [T, x, y, Matrix.mulVec, dotProduct]
    rw [hTx, vecEntropy_def, vecEntropy_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [x, y]
  have hy_mem : y ∈ entropyDecreaseVec T := by
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [y], by simp [y]⟩, ?_⟩
    have hTy : T *ᵥ y = x := by
      ext i
      fin_cases i <;> simp [T, x, y, Matrix.mulVec, dotProduct]
    rw [hTy, vecEntropy_def, vecEntropy_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [x, y]
  have hp_mem : p ∈ fixedPointsVec T := by
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [p], by simp [p]; norm_num⟩, ?_⟩
    ext i
    fin_cases i <;> simp [T, p, Matrix.mulVec, dotProduct]
  have hp_seg : p ∈ openSegment ℝ x y := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    fin_cases i <;> simp [x, y, p]
  have hx_fix := hext.left_mem_of_mem_openSegment hx_mem hy_mem hp_mem hp_seg
  have hx0 : (T *ᵥ x) 0 = x 0 := congrFun hx_fix.2 0
  simp [T, x, Matrix.mulVec, dotProduct] at hx0

end EntropyDecreasingSet

end Papers.arxiv_2106_03513

end
