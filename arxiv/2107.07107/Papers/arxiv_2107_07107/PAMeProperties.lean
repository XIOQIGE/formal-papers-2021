/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Wang, Huikang Liu, Anthony Man-Cho So,
   "Linear Convergence of a Proximal Alternating Minimization Method with Extrapolation for
   $\ell_1$-Norm Principal Component Analysis", arXiv:2107.07107,
   https://arxiv.org/abs/2107.07107. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07107.Defs
public import PaperLib.Analysis.Matrix.StiefelNormalCone
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Optimization.VariationalAnalysis.PointwiseMinKL

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Properties of PAMe: Subproblem Equivalence, Subdifferentials, and Descent Bounds

This module formalizes the algorithmic and variational properties of PAMe (`arXiv:2107.07107`):

1. **Algorithm 1 equivalence**: exact equivalence between the closed-form updates (`IsPAMeSeq`)
   and the proximal alternating variational subproblems (`IsPAMeVarSeq`).
2. **Exact limiting subdifferentials**: characterizations of `limitingSubdiff` for both the
   two-block L1-PCA objective `l1PcaBlockObj` and the PAMe potential `pamePotential`.
3. **Proposition 6 (`lem:algo`) and subsequence continuity**: iterate boundedness, sufficient
   decrease of `pamePotential` (handling both `α_* * β_* < 2 * ‖X‖^2` and
   `2 * ‖X‖^2 ≤ α_* * β_*`), successor relative subgradient error, and continuity along
   convergent subsequences.
4. **Lemmas 2 and 3 (`lem:rela-H-Psi`, `lem:rela-PCA`)**: correspondence between limiting
   critical points of `pamePotential` and `l1PcaBlockObj`, and sequential stability of the sign
   inclusion.

All theorems are proved under the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

open Filter Set
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

namespace Papers.arxiv_2107_07107

/-! ### Private Frobenius, Dual, and Norm Helpers -/

section Helpers

private def frobEquiv (m r : Type*) [Fintype m] [Fintype r] :
    Matrix m r ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (m × r) where
  toLinearEquiv :=
    { toFun := fun A ↦ (EuclideanSpace.equiv (m × r) ℝ).symm (fun p ↦ A p.1 p.2)
      invFun := fun v ↦ Matrix.of fun i j ↦ v (i, j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  norm_map' A := by
    rw [EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1
    change (∑ p : m × r, ‖A p.1 p.2‖ ^ 2) = ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℝ)
    rw [Fintype.sum_prod_type]
    refine Fintype.sum_congr _ _ fun i ↦ Fintype.sum_congr _ _ fun j ↦ ?_
    exact (Real.rpow_natCast ‖A i j‖ 2).symm

private lemma frobenius_real_inner_smul_left {m r : Type*} [Fintype m] [Fintype r]
    (c : ℝ) (A B : Matrix m r ℝ) : ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  simpa [conj_trivial] using Matrix.frobenius_inner_smul_left c A B

private lemma frobenius_real_inner_smul_right {m r : Type*} [Fintype m] [Fintype r]
    (c : ℝ) (A B : Matrix m r ℝ) : ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frobenius_real_inner_smul_left, real_inner_comm]

private lemma frobEquiv_inner {m r : Type*} [Fintype m] [Fintype r] (A B : Matrix m r ℝ) :
    ⟪frobEquiv m r A, frobEquiv m r B⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [PiLp.inner_apply, Matrix.frobenius_real_inner_eq_sum_mul, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun i ↦ Fintype.sum_congr _ _ fun j ↦ ?_
  simp [frobEquiv, mul_comm]

private lemma inner_transpose_mul_eq_mul_inner {d n K : ℕ}
    (X : Matrix (Fin d) (Fin n) ℝ) (P : Matrix (Fin n) (Fin K) ℝ)
    (Q : Matrix (Fin d) (Fin K) ℝ) :
    ⟪P, Xᵀ * Q⟫_ℝ = ⟪X * P, Q⟫_ℝ := by
  have h1 : ⟪P, Xᵀ * Q⟫_ℝ = (Pᵀ * (Xᵀ * Q)).trace := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul P (Xᵀ * Q)
  have h2 : ⟪X * P, Q⟫_ℝ = ((X * P)ᵀ * Q).trace := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul (X * P) Q
  rw [h1, h2, Matrix.transpose_mul, Matrix.mul_assoc]

private lemma frobenius_norm_sq_stiefel {d K : ℕ} {Q : Matrix (Fin d) (Fin K) ℝ}
    (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)) :
    ‖Q‖ ^ 2 = (K : ℝ) := by
  simpa using Matrix.frobenius_norm_sq_of_mem_stiefelMatrixSet hQ

private lemma norm_sub_sq_stiefel {d K : ℕ} (A : Matrix (Fin d) (Fin K) ℝ)
    {Q : Matrix (Fin d) (Fin K) ℝ} (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)) :
    ‖A - Q‖ ^ 2 = ‖A‖ ^ 2 - 2 * ⟪A, Q⟫_ℝ + (K : ℝ) := by
  rw [norm_sub_sq_real, frobenius_norm_sq_stiefel hQ]

private lemma norm_add_three_sq_le {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)
  have h2 : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

end Helpers

/-! ### 1. Equivalence of Closed-Form and Variational PAMe Updates -/

section AlgEquivalence

/-- Exact equivalence between the closed-form sign update `(closed-form-P)` and the proximal
variational subproblem `(update-P)` over $\mathcal{B}(n, K)$ for $\alpha > 0$. -/
theorem closedFormP_iff_varP {d n K : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {P_cur P' : Matrix (Fin n) (Fin K) ℝ} {E : Matrix (Fin d) (Fin K) ℝ} {α : ℝ}
    (hα : 0 < α) :
    P' ∈ sgnMatrix (P_cur + (1 / α) • (Xᵀ * E)) ↔
      P' ∈ signMatrixSet (Fin n) (Fin K) ∧
      ∀ P'' ∈ signMatrixSet (Fin n) (Fin K),
        -⟪P', Xᵀ * E⟫_ℝ + (α / 2) * ‖P' - P_cur‖ ^ 2 ≤
          -⟪P'', Xᵀ * E⟫_ℝ + (α / 2) * ‖P'' - P_cur‖ ^ 2 := by
  classical
  let A : Matrix (Fin n) (Fin K) ℝ := P_cur + (1 / α) • (Xᵀ * E)
  have hobj : ∀ P₀ ∈ signMatrixSet (Fin n) (Fin K),
      -⟪P₀, Xᵀ * E⟫_ℝ + (α / 2) * ‖P₀ - P_cur‖ ^ 2 =
        α * (-⟪P₀, A⟫_ℝ) + (α / 2) * ((n : ℝ) * (K : ℝ) + ‖P_cur‖ ^ 2) := by
    intro P₀ hP₀
    have hnorm : ‖P₀‖ ^ 2 = (n : ℝ) * (K : ℝ) := by
      simpa using frobenius_norm_sq_of_mem_signMatrixSet hP₀
    have hsub : ‖P₀ - P_cur‖ ^ 2 = (n : ℝ) * (K : ℝ) - 2 * ⟪P₀, P_cur⟫_ℝ + ‖P_cur‖ ^ 2 := by
      rw [norm_sub_sq_real, hnorm]
    have hA : ⟪P₀, A⟫_ℝ = ⟪P₀, P_cur⟫_ℝ + (1 / α) * ⟪P₀, Xᵀ * E⟫_ℝ := by
      dsimp only [A]
      rw [inner_add_right, frobenius_real_inner_smul_right]
    rw [hsub, hA]
    field_simp [hα.ne']
    ring
  constructor
  · intro hP'
    have hP'_set : P' ∈ signMatrixSet (Fin n) (Fin K) := sgnMatrix_subset_signMatrixSet A hP'
    refine ⟨hP'_set, fun P'' hP'' ↦ ?_⟩
    rw [hobj P' hP'_set, hobj P'' hP'']
    have hle_inner : -⟪P', A⟫_ℝ ≤ -⟪P'', A⟫_ℝ := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
        ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hmin := (mem_sgnScalar_iff_isMinOn_pm_one (hP'_set i j)).1 (hP' i j) (P'' i j) (hP'' i j)
      linarith
    nlinarith [hα]
  · rintro ⟨hP'_set, hmin⟩ i j
    rw [mem_sgnScalar_iff_isMinOn_pm_one (hP'_set i j)]
    intro y hy
    let P'' : Matrix (Fin n) (Fin K) ℝ :=
      Matrix.of fun i' j' ↦ if i' = i ∧ j' = j then y else P' i' j'
    have hP''_set : P'' ∈ signMatrixSet (Fin n) (Fin K) := fun i' j' ↦ by
      by_cases hij : i' = i ∧ j' = j
      · simpa [P'', hij] using hy
      · simpa [P'', hij] using hP'_set i' j'
    have hle := hmin P'' hP''_set
    rw [hobj P' hP'_set, hobj P'' hP''_set] at hle
    have hinner : -⟪P', A⟫_ℝ ≤ -⟪P'', A⟫_ℝ :=
      le_of_mul_le_mul_left (by linarith) hα
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul] at hinner
    have hdiff : ∑ i' : Fin n, ∑ j' : Fin K, P'' i' j' * A i' j' -
        ∑ i' : Fin n, ∑ j' : Fin K, P' i' j' * A i' j' = (y - P' i j) * A i j := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
        · simp [P'']; ring
        · intro j' _ hj'
          simp [P'', hj']
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      · intro i' _ hi'
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun j' _ ↦ ?_
        simp [P'', hi']
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    linarith

/-- Variational Stiefel update equivalence with the Frobenius metric projection onto
$\mathrm{St}(d, K)$ for $\beta > 0$. -/
theorem varQ_iff_mem_metricProjSet {d n K : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {P_next : Matrix (Fin n) (Fin K) ℝ} {Q_cur Q' : Matrix (Fin d) (Fin K) ℝ} {β : ℝ}
    (hβ : 0 < β) :
    (Q' ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) ∧
      ∀ Q'' ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K),
        -⟪P_next, Xᵀ * Q'⟫_ℝ + (β / 2) * ‖Q' - Q_cur‖ ^ 2 ≤
          -⟪P_next, Xᵀ * Q''⟫_ℝ + (β / 2) * ‖Q'' - Q_cur‖ ^ 2) ↔
      Q' ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet (Fin d) (Fin K))
        (Q_cur + (1 / β) • (X * P_next)) := by
  let A : Matrix (Fin d) (Fin K) ℝ := Q_cur + (1 / β) • (X * P_next)
  have hobj : ∀ Q₀ ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K),
      -⟪P_next, Xᵀ * Q₀⟫_ℝ + (β / 2) * ‖Q₀ - Q_cur‖ ^ 2 =
        (β / 2) * ‖A - Q₀‖ ^ 2 + (β / 2) * (‖Q_cur‖ ^ 2 - ‖A‖ ^ 2) := by
    intro Q₀ hQ₀
    have h1 : ‖Q₀ - Q_cur‖ ^ 2 = (K : ℝ) - 2 * ⟪Q_cur, Q₀⟫_ℝ + ‖Q_cur‖ ^ 2 := by
      rw [norm_sub_sq_real, frobenius_norm_sq_stiefel hQ₀, real_inner_comm Q₀ Q_cur]
    have h2 : ‖A - Q₀‖ ^ 2 =
        ‖A‖ ^ 2 - 2 * (⟪Q_cur, Q₀⟫_ℝ + (1 / β) * ⟪X * P_next, Q₀⟫_ℝ) + (K : ℝ) := by
      rw [norm_sub_sq_stiefel A hQ₀]
      dsimp only [A]
      rw [inner_add_left, frobenius_real_inner_smul_left]
    rw [inner_transpose_mul_eq_mul_inner, h1, h2]
    field_simp [hβ.ne']
    ring
  constructor
  · rintro ⟨hQ', hmin⟩
    have hne : (Matrix.stiefelMatrixSet (Fin d) (Fin K)).Nonempty := ⟨Q', hQ'⟩
    rw [NormedSpace.mem_metricProjSet_iff_forall_dist_le hne]
    refine ⟨hQ', fun Q'' hQ'' ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hle := hmin Q'' hQ''
    rw [hobj Q' hQ', hobj Q'' hQ''] at hle
    exact le_of_mul_le_mul_left (by linarith) (half_pos hβ)
  · intro hmem
    have hQ' : Q' ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) :=
      NormedSpace.metricProjSet_subset _ _ hmem
    have hne : (Matrix.stiefelMatrixSet (Fin d) (Fin K)).Nonempty := ⟨Q', hQ'⟩
    rw [NormedSpace.mem_metricProjSet_iff_forall_dist_le hne] at hmem
    refine ⟨hQ', fun Q'' hQ'' ↦ ?_⟩
    rw [hobj Q' hQ', hobj Q'' hQ'']
    have hdist : ‖A - Q'‖ ≤ ‖A - Q''‖ := by
      have h := hmem.2 Q'' hQ''
      rwa [dist_eq_norm, dist_eq_norm] at h
    have hsq : ‖A - Q'‖ ^ 2 ≤ ‖A - Q''‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdist 2
    nlinarith [half_pos hβ]

/-- Any thin-SVD Procrustes update `(closed-form-Q)` solves the variational subproblem
`(update-Q)` for $\beta > 0$. -/
theorem closedFormQ_imp_varQ {d n K : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {P_next : Matrix (Fin n) (Fin K) ℝ} {Q_cur Q' : Matrix (Fin d) (Fin K) ℝ} {β : ℝ}
    (hβ : 0 < β)
    (hsvd : ∃ (U : Matrix (Fin d) (Fin K) ℝ) (V : Matrix (Fin K) (Fin K) ℝ) (σ : Fin K → ℝ),
      U.IsOrthonormalCols ∧ V.IsOrthonormalCols ∧ V * Vᵀ = 1 ∧ (∀ i, 0 ≤ σ i) ∧
      Q_cur + (1 / β) • (X * P_next) = U * Matrix.diagonal σ * Vᵀ ∧ Q' = U * Vᵀ) :
    Q' ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) ∧
      ∀ Q'' ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K),
        -⟪P_next, Xᵀ * Q'⟫_ℝ + (β / 2) * ‖Q' - Q_cur‖ ^ 2 ≤
          -⟪P_next, Xᵀ * Q''⟫_ℝ + (β / 2) * ‖Q'' - Q_cur‖ ^ 2 := by
  rcases hsvd with ⟨U, V, σ, hU, hV, hVVt, hσ, hA, rfl⟩
  exact (varQ_iff_mem_metricProjSet hβ).mpr
    (Matrix.mul_transpose_mem_metricProjSet_stiefelMatrixSet hU hV hVVt hσ hA)

/-- Conversely, when $K \le d$ and $\beta > 0$, any solution to `(update-Q)` admits a thin SVD
realization `(closed-form-Q)`. -/
theorem varQ_imp_closedFormQ {d n K : ℕ} (hKd : K ≤ d) {X : Matrix (Fin d) (Fin n) ℝ}
    {P_next : Matrix (Fin n) (Fin K) ℝ} {Q_cur Q' : Matrix (Fin d) (Fin K) ℝ} {β : ℝ}
    (hβ : 0 < β)
    (hvar : Q' ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) ∧
      ∀ Q'' ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K),
        -⟪P_next, Xᵀ * Q'⟫_ℝ + (β / 2) * ‖Q' - Q_cur‖ ^ 2 ≤
          -⟪P_next, Xᵀ * Q''⟫_ℝ + (β / 2) * ‖Q'' - Q_cur‖ ^ 2) :
    ∃ (U : Matrix (Fin d) (Fin K) ℝ) (V : Matrix (Fin K) (Fin K) ℝ) (σ : Fin K → ℝ),
      U.IsOrthonormalCols ∧ V.IsOrthonormalCols ∧ V * Vᵀ = 1 ∧ (∀ i, 0 ≤ σ i) ∧
      Q_cur + (1 / β) • (X * P_next) = U * Matrix.diagonal σ * Vᵀ ∧ Q' = U * Vᵀ := by
  let A : Matrix (Fin d) (Fin K) ℝ := Q_cur + (1 / β) • (X * P_next)
  have hproj : Q' ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet (Fin d) (Fin K)) A :=
    (varQ_iff_mem_metricProjSet hβ).mp hvar
  obtain ⟨U₀, V₀, hU₀, hV₀, hV₀Vt, hA₀, _⟩ :=
    Matrix.exists_thinSVD_of_card_le (by simpa using hKd) A
  let eK : Fin K ≃ Fin (Fintype.card (Fin K)) := (finCongr (Fintype.card_fin K)).symm
  let U₁ : Matrix (Fin d) (Fin K) ℝ := U₀.submatrix id eK
  let V₁ : Matrix (Fin K) (Fin K) ℝ := V₀.submatrix id eK
  let σ₁ : Fin K → ℝ := fun k ↦ A.toEuclideanLin.singularValues (eK k)
  have hU₁ : U₁.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext k₁ k₂
    have h := congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hU₀) (eK k₁)) (eK k₂)
    simpa [U₁, Matrix.mul_apply, Matrix.one_apply, eK.injective.eq_iff] using h
  have hV₁ : V₁.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext k₁ k₂
    have h := congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hV₀) (eK k₁)) (eK k₂)
    simpa [V₁, Matrix.mul_apply, Matrix.one_apply, eK.injective.eq_iff] using h
  have hV₁Vt : V₁ * V₁ᵀ = 1 := by
    ext j₁ j₂
    have h := congr_fun (congr_fun hV₀Vt j₁) j₂
    simpa [V₁, Matrix.mul_apply, Matrix.one_apply, ← Equiv.sum_comp eK] using h
  have hσ₁ : ∀ k, 0 ≤ σ₁ k := fun k ↦ A.toEuclideanLin.singularValues_nonneg (eK k)
  have hA₁ : A = U₁ * Matrix.diagonal σ₁ * V₁ᵀ := by
    ext i j
    have h := congr_fun (congr_fun hA₀ i) j
    simpa [U₁, V₁, σ₁, Matrix.mul_apply, Matrix.diagonal_apply, ← Equiv.sum_comp eK] using h
  have hact := (Matrix.mem_metricProjSet_stiefelMatrixSet_iff_of_thinSVD
    hU₁ hV₁ hV₁Vt hσ₁ hA₁).mp hproj
  let U : Matrix (Fin d) (Fin K) ℝ := Q' * V₁
  have hU : U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    have hQ'tQ' : Q'ᵀ * Q' = 1 :=
      Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hvar.1)
    have hV₁tV₁ : V₁ᵀ * V₁ = 1 := Matrix.isOrthonormalCols_iff.mp hV₁
    calc Uᵀ * U = V₁ᵀ * (Q'ᵀ * Q') * V₁ := by
          simp only [U, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = V₁ᵀ * V₁ := by rw [hQ'tQ', Matrix.mul_one]
      _ = 1 := hV₁tV₁
  have hQ'eq : Q' = U * V₁ᵀ := by
    calc Q' = Q' * 1 := (Matrix.mul_one Q').symm
      _ = Q' * (V₁ * V₁ᵀ) := by rw [hV₁Vt]
      _ = U * V₁ᵀ := by simp only [U, Matrix.mul_assoc]
  have hUD : U * Matrix.diagonal σ₁ = U₁ * Matrix.diagonal σ₁ := by
    ext i k
    simp only [Matrix.mul_diagonal]
    by_cases hk : 0 < σ₁ k
    · have hcol : (Q' * V₁) i k = U₁ i k := by
        have hcol' := congr_fun (hact.2 k hk) i
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col_apply] using hcol'
      simp [U, hcol]
    · have h0 : σ₁ k = 0 := le_antisymm (not_lt.mp hk) (hσ₁ k)
      simp [h0]
  refine ⟨U, V₁, σ₁, hU, hV₁, hV₁Vt, hσ₁, ?_, hQ'eq⟩
  rw [hUD]
  exact hA₁

/-- Complete equivalence between closed-form PAMe (`IsPAMeSeq`) and variational PAMe
(`IsPAMeVarSeq`). -/
theorem isPAMeSeq_iff_isPAMeVarSeq {d n K : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {α β γ : ℕ → ℝ} {P : ℕ → Matrix (Fin n) (Fin K) ℝ} {Q : ℕ → Matrix (Fin d) (Fin K) ℝ} :
    IsPAMeSeq X α β γ P Q ↔ IsPAMeVarSeq X α β γ P Q := by
  rw [isPAMeSeq_def, isPAMeVarSeq_def]
  refine and_congr_right fun _ ↦ and_congr_right fun hQ0 ↦ ?_
  have hKd : K ≤ d := by
    have hcard := (Matrix.mem_stiefelMatrixSet_iff.mp hQ0).card_le
    simpa using hcard
  refine forall_congr' fun k ↦
    and_congr_right fun hα ↦ and_congr_right fun hβ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  dsimp only
  rw [← and_assoc]
  exact and_congr (closedFormP_iff_varP hα) ⟨closedFormQ_imp_varQ hβ, varQ_imp_closedFormQ hKd hβ⟩

end AlgEquivalence

/-! ### 2. Exact Limiting Subdifferentials of `l1PcaBlockObj` and `pamePotential` -/

section Subdifferentials

private noncomputable def lpFstCLM (E₁ E₂ : Type*)
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] :
    WithLp 2 (E₁ × E₂) →L[ℝ] E₁ :=
  (ContinuousLinearMap.fst ℝ E₁ E₂).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂ : WithLp 2 (E₁ × E₂) →L[ℝ] E₁ × E₂)

private lemma lpFstCLM_apply {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (z : WithLp 2 (E₁ × E₂)) :
    lpFstCLM E₁ E₂ z = z.fst := rfl

private noncomputable def lpSndCLM (E₁ E₂ : Type*)
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] :
    WithLp 2 (E₁ × E₂) →L[ℝ] E₂ :=
  (ContinuousLinearMap.snd ℝ E₁ E₂).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂ : WithLp 2 (E₁ × E₂) →L[ℝ] E₁ × E₂)

private lemma lpSndCLM_apply {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (z : WithLp 2 (E₁ × E₂)) :
    lpSndCLM E₁ E₂ z = z.snd := rfl

private noncomputable def lpProdEquiv {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (e₁ : E₁ ≃ₗᵢ[ℝ] F₁) (e₂ : E₂ ≃ₗᵢ[ℝ] F₂) :
    WithLp 2 (E₁ × E₂) ≃L[ℝ] F₁ × F₂ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).trans
    (e₁.toContinuousLinearEquiv.prodCongr e₂.toContinuousLinearEquiv)

private lemma lpProdEquiv_apply {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (e₁ : E₁ ≃ₗᵢ[ℝ] F₁) (e₂ : E₂ ≃ₗᵢ[ℝ] F₂) (z : WithLp 2 (E₁ × E₂)) :
    lpProdEquiv e₁ e₂ z = (e₁ z.fst, e₂ z.snd) := rfl

private lemma lpProdEquiv_symm_apply {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (e₁ : E₁ ≃ₗᵢ[ℝ] F₁) (e₂ : E₂ ≃ₗᵢ[ℝ] F₂) (p : F₁ × F₂) :
    (lpProdEquiv e₁ e₂).symm p = WithLp.toLp 2 (e₁.symm p.1, e₂.symm p.2) := rfl

private noncomputable def lpDualCLM {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂]
    (e₁ : E₁ ≃ₗᵢ[ℝ] F₁) (e₂ : E₂ ≃ₗᵢ[ℝ] F₂) (a₁ : F₁) (a₂ : F₂) :
    WithLp 2 (E₁ × E₂) →L[ℝ] ℝ :=
  (innerSL ℝ a₁).comp ((e₁ : E₁ →L[ℝ] F₁).comp (lpFstCLM E₁ E₂)) +
    (innerSL ℝ a₂).comp ((e₂ : E₂ →L[ℝ] F₂).comp (lpSndCLM E₁ E₂))

private lemma lpDualCLM_apply {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂]
    (e₁ : E₁ ≃ₗᵢ[ℝ] F₁) (e₂ : E₂ ≃ₗᵢ[ℝ] F₂) (a₁ : F₁) (a₂ : F₂) (dx : E₁) (dy : E₂) :
    lpDualCLM e₁ e₂ a₁ a₂ (WithLp.toLp 2 (dx, dy)) = ⟪a₁, e₁ dx⟫_ℝ + ⟪a₂, e₂ dy⟫_ℝ := by
  change (innerSL ℝ a₁) (e₁ dx) + (innerSL ℝ a₂) (e₂ dy) = ⟪a₁, e₁ dx⟫_ℝ + ⟪a₂, e₂ dy⟫_ℝ
  simp

private noncomputable def euclCouplingCLM {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n × Fin K) →L[ℝ] EuclideanSpace ℝ (Fin d × Fin K) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦
            -⟪(frobEquiv (Fin n) (Fin K)).symm u,
              Xᵀ * (frobEquiv (Fin d) (Fin K)).symm v⟫_ℝ
          map_add' := fun v₁ v₂ ↦ by
            rw [map_add, Matrix.mul_add, inner_add_right]
            ring
          map_smul' := fun c v ↦ by
            rw [map_smul, Matrix.mul_smul, frobenius_real_inner_smul_right,
              RingHom.id_apply, smul_eq_mul]
            ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        rw [LinearMap.add_apply]
        change -⟪(frobEquiv (Fin n) (Fin K)).symm (u₁ + u₂), _⟫_ℝ =
          -⟪(frobEquiv (Fin n) (Fin K)).symm u₁, _⟫_ℝ +
          -⟪(frobEquiv (Fin n) (Fin K)).symm u₂, _⟫_ℝ
        rw [map_add, inner_add_left]
        ring
      map_smul' := fun c u ↦ by
        ext v
        rw [LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
        change -⟪(frobEquiv (Fin n) (Fin K)).symm (c • u), _⟫_ℝ =
          c * (-⟪(frobEquiv (Fin n) (Fin K)).symm u, _⟫_ℝ)
        rw [map_smul, frobenius_real_inner_smul_left]
        ring }
    (Matrix.spectralNorm X)
    fun u v ↦ by
      change ‖-⟪(frobEquiv (Fin n) (Fin K)).symm u,
          Xᵀ * (frobEquiv (Fin d) (Fin K)).symm v⟫_ℝ‖ ≤ Matrix.spectralNorm X * ‖u‖ * ‖v‖
      rw [Real.norm_eq_abs, abs_neg]
      calc |⟪(frobEquiv (Fin n) (Fin K)).symm u, Xᵀ * (frobEquiv (Fin d) (Fin K)).symm v⟫_ℝ|
          ≤ ‖(frobEquiv (Fin n) (Fin K)).symm u‖ *
              ‖Xᵀ * (frobEquiv (Fin d) (Fin K)).symm v‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖u‖ * (Matrix.spectralNorm Xᵀ * ‖(frobEquiv (Fin d) (Fin K)).symm v‖) := by
            rw [(frobEquiv (Fin n) (Fin K)).symm.norm_map]
            exact mul_le_mul_of_nonneg_left
              (Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _) (norm_nonneg u)
        _ = Matrix.spectralNorm X * ‖u‖ * ‖v‖ := by
            rw [(frobEquiv (Fin d) (Fin K)).symm.norm_map, Matrix.spectralNorm_transpose]
            ring

private lemma euclCouplingCLM_apply {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n × Fin K)) (v : EuclideanSpace ℝ (Fin d × Fin K)) :
    euclCouplingCLM X u v =
      -⟪(frobEquiv (Fin n) (Fin K)).symm u, Xᵀ * (frobEquiv (Fin d) (Fin K)).symm v⟫_ℝ := rfl

private lemma contDiff_euclCoupling {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n × Fin K) × EuclideanSpace ℝ (Fin d × Fin K) ↦
      euclCouplingCLM X p.1 p.2) :=
  (((euclCouplingCLM X).contDiff (n := 1)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n × Fin K))
        (EuclideanSpace ℝ (Fin d × Fin K))).contDiff).clm_apply
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n × Fin K))
      (EuclideanSpace ℝ (Fin d × Fin K))).contDiff

private lemma fderiv_euclCoupling {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin n × Fin K) × EuclideanSpace ℝ (Fin d × Fin K))
    (u : EuclideanSpace ℝ (Fin n × Fin K)) (v : EuclideanSpace ℝ (Fin d × Fin K)) :
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n × Fin K) × EuclideanSpace ℝ (Fin d × Fin K) ↦
        euclCouplingCLM X q.1 q.2) p (u, v) =
      ⟪-(Xᵀ * (frobEquiv (Fin d) (Fin K)).symm p.2), (frobEquiv (Fin n) (Fin K)).symm u⟫_ℝ +
      ⟪-(X * (frobEquiv (Fin n) (Fin K)).symm p.1), (frobEquiv (Fin d) (Fin K)).symm v⟫_ℝ := by
  have hdiff : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin n × Fin K) × EuclideanSpace ℝ (Fin d × Fin K) ↦
        euclCouplingCLM X q.1 q.2)
      ((euclCouplingCLM X p.1).comp (ContinuousLinearMap.snd ℝ _ _) +
        ((euclCouplingCLM X).flip p.2).comp (ContinuousLinearMap.fst ℝ _ _)) p :=
    ((euclCouplingCLM X).hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt).clm_apply
      (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt
  rw [hdiff.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    euclCouplingCLM_apply]
  change -⟪(frobEquiv (Fin n) (Fin K)).symm p.1,
        Xᵀ * (frobEquiv (Fin d) (Fin K)).symm v⟫_ℝ +
      -⟪(frobEquiv (Fin n) (Fin K)).symm u,
        Xᵀ * (frobEquiv (Fin d) (Fin K)).symm p.2⟫_ℝ = _
  rw [inner_transpose_mul_eq_mul_inner, real_inner_comm ((frobEquiv (Fin n) (Fin K)).symm u)]
  simp only [inner_neg_left, inner_neg_right]
  ring

private lemma isClosed_frobImage_stiefelMatrixSet (d K : ℕ) :
    IsClosed (frobEquiv (Fin d) (Fin K) '' Matrix.stiefelMatrixSet (Fin d) (Fin K)) := by
  let gram : EuclideanSpace ℝ (Fin d × Fin K) →L[ℝ]
      EuclideanSpace ℝ (Fin d × Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K × Fin K) :=
    LinearMap.mkContinuous₂
      { toFun := fun u ↦
          { toFun := fun v ↦
              frobEquiv (Fin K) (Fin K)
                (((frobEquiv (Fin d) (Fin K)).symm u)ᵀ * ((frobEquiv (Fin d) (Fin K)).symm v))
            map_add' := fun v₁ v₂ ↦ by simp [map_add, Matrix.mul_add]
            map_smul' := fun c v ↦ by simp [map_smul, Matrix.mul_smul] }
        map_add' := fun u₁ u₂ ↦ by
          ext v p
          simp [map_add, Matrix.transpose_add, Matrix.add_mul]
        map_smul' := fun c u ↦ by
          ext v p
          simp [map_smul, Matrix.transpose_smul, Matrix.smul_mul] }
      1
      fun u v ↦ by
        change ‖frobEquiv (Fin K) (Fin K) _‖ ≤ 1 * ‖u‖ * ‖v‖
        rw [one_mul, LinearIsometryEquiv.norm_map]
        have h1 : ‖((frobEquiv (Fin d) (Fin K)).symm u)ᵀ‖ = ‖u‖ := by
          have hsq : ‖((frobEquiv (Fin d) (Fin K)).symm u)ᵀ‖ ^ 2 = ‖u‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, ← (frobEquiv (Fin d) (Fin K)).symm.norm_map u,
              ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
              Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
            rfl
          exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
        calc ‖((frobEquiv (Fin d) (Fin K)).symm u)ᵀ * ((frobEquiv (Fin d) (Fin K)).symm v)‖
            ≤ ‖((frobEquiv (Fin d) (Fin K)).symm u)ᵀ‖ *
                ‖(frobEquiv (Fin d) (Fin K)).symm v‖ := Matrix.frobenius_norm_mul _ _
          _ = ‖u‖ * ‖v‖ := by rw [h1, (frobEquiv (Fin d) (Fin K)).symm.norm_map]
  have hpre :
      (fun x : EuclideanSpace ℝ (Fin d × Fin K) ↦ gram x x) ⁻¹'
        {frobEquiv (Fin K) (Fin K) (1 : Matrix (Fin K) (Fin K) ℝ)} =
      frobEquiv (Fin d) (Fin K) '' Matrix.stiefelMatrixSet (Fin d) (Fin K) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image]
    constructor
    · intro hx
      refine ⟨(frobEquiv (Fin d) (Fin K)).symm x, ?_, (frobEquiv _ _).apply_symm_apply x⟩
      rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
      exact (frobEquiv (Fin K) (Fin K)).injective hx
    · rintro ⟨Q, hQ, rfl⟩
      have hQtQ : Qᵀ * Q = 1 :=
        Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hQ)
      change frobEquiv (Fin K) (Fin K) (((frobEquiv (Fin d) (Fin K)).symm
        (frobEquiv (Fin d) (Fin K) Q))ᵀ * ((frobEquiv (Fin d) (Fin K)).symm
        (frobEquiv (Fin d) (Fin K) Q))) = frobEquiv (Fin K) (Fin K) 1
      rw [LinearIsometryEquiv.symm_apply_apply, hQtQ]
  rw [← hpre]
  exact isClosed_singleton.preimage (gram.continuous.clm_apply continuous_id)

private lemma mem_limitingSubdiff_withLp_fst_add_quad_iff
    {E₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂]
    {φ : E₁ → EReal} (L : E₁ →L[ℝ] E₂) (e₂ : E₂ ≃ₗᵢ[ℝ] F₂) (β : ℝ)
    {z : WithLp 2 (E₁ × E₂)} {ξ : WithLp 2 (E₁ × E₂) →L[ℝ] ℝ} :
    ξ ∈ VariationalAnalysis.limitingSubdiff
        (fun w : WithLp 2 (E₁ × E₂) ↦
          φ w.fst + (((β / 2) * ‖L w.fst - w.snd‖ ^ 2 : ℝ) : EReal)) z ↔
      ∃ η₁ ∈ VariationalAnalysis.limitingSubdiff φ z.fst,
        ∀ (dx : E₁) (dy : E₂),
          ξ (WithLp.toLp 2 (dx, dy)) =
            η₁ dx + ⟪β • e₂ (L z.fst - z.snd), e₂ (L dx)⟫_ℝ +
              ⟪β • e₂ (z.snd - L z.fst), e₂ dy⟫_ℝ := by
  let diffCLM : WithLp 2 (E₁ × E₂) →L[ℝ] F₂ :=
    (e₂ : E₂ →L[ℝ] F₂).comp (L.comp (lpFstCLM E₁ E₂) - lpSndCLM E₁ E₂)
  let q : WithLp 2 (E₁ × E₂) → ℝ := fun w ↦ (β / 2) * ‖L w.fst - w.snd‖ ^ 2
  have hq_eq : q = fun w ↦ (β / 2) * ‖diffCLM w‖ ^ 2 := by
    ext w
    dsimp only [q, diffCLM]
    change (β / 2) * ‖L w.fst - w.snd‖ ^ 2 = (β / 2) * ‖e₂ (L w.fst - w.snd)‖ ^ 2
    rw [e₂.norm_map]
  have hq_cd : ContDiffAt ℝ 1 q z := by
    rw [hq_eq]
    exact (contDiff_const.mul ((contDiff_norm_sq ℝ).comp diffCLM.contDiff)).contDiffAt
  have hq_fderiv : ∀ dx dy,
      fderiv ℝ q z (WithLp.toLp 2 (dx, dy)) =
        ⟪β • e₂ (L z.fst - z.snd), e₂ (L dx)⟫_ℝ + ⟪β • e₂ (z.snd - L z.fst), e₂ dy⟫_ℝ := by
    intro dx dy
    have hdiff : HasFDerivAt (fun w ↦ (β / 2) * ‖diffCLM w‖ ^ 2)
        ((β / 2) • ((2 : ℕ) • ((innerSL ℝ (diffCLM z)).comp diffCLM))) z :=
      (diffCLM.hasFDerivAt.norm_sq).const_mul (β / 2)
    rw [hq_eq, hdiff.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, nsmul_eq_mul,
      smul_eq_mul, Nat.cast_ofNat]
    have h1 : diffCLM z = e₂ (L z.fst - z.snd) := rfl
    have h2 : diffCLM (WithLp.toLp 2 (dx, dy)) = e₂ (L dx) - e₂ dy := by
      change e₂ (L dx - dy) = e₂ (L dx) - e₂ dy
      rw [map_sub]
    rw [h1, h2, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
      show e₂ (z.snd - L z.fst) = -e₂ (L z.fst - z.snd) by rw [← map_neg, neg_sub],
      inner_neg_left]
    ring
  let inlLp : E₁ →L[ℝ] WithLp 2 (E₁ × E₂) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm :
      E₁ × E₂ →L[ℝ] WithLp 2 (E₁ × E₂)).comp (ContinuousLinearMap.inl ℝ E₁ E₂)
  let inrLp : E₂ →L[ℝ] WithLp 2 (E₁ × E₂) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm :
      E₁ × E₂ →L[ℝ] WithLp 2 (E₁ × E₂)).comp (ContinuousLinearMap.inr ℝ E₁ E₂)
  change ξ ∈ VariationalAnalysis.limitingSubdiff (fun w ↦ φ w.fst + (q w : EReal)) z ↔ _
  rw [VariationalAnalysis.mem_limitingSubdiff_withLp_fst_add_coe_iff hq_cd]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(ξ - fderiv ℝ q z).comp inlLp, h1, fun dx dy ↦ ?_⟩
    have hsplit : WithLp.toLp 2 (dx, dy) = inlLp dx + inrLp dy := by
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).injective
      ext <;> simp [inlLp, inrLp]
    have h2' := congrArg (· dy) h2
    simp only [ContinuousLinearMap.comp_apply] at h2'
    change ξ (inrLp dy) = fderiv ℝ q z (inrLp dy) at h2'
    have h1' : ((ξ - fderiv ℝ q z).comp inlLp) dx = ξ (inlLp dx) - fderiv ℝ q z (inlLp dx) := rfl
    have hq_split : fderiv ℝ q z (WithLp.toLp 2 (dx, dy)) =
        fderiv ℝ q z (inlLp dx) + fderiv ℝ q z (inrLp dy) := by
      rw [hsplit, (fderiv ℝ q z).map_add]
    rw [hsplit, ξ.map_add, h1', h2']
    linarith [hq_split, hq_fderiv dx dy]
  · rintro ⟨η₁, hη₁, hξ_eq⟩
    refine ⟨?_, ?_⟩
    · have hsub : (ξ - fderiv ℝ q z).comp inlLp = η₁ := by
        ext dx
        change ξ (WithLp.toLp 2 (dx, 0)) - fderiv ℝ q z (WithLp.toLp 2 (dx, 0)) = η₁ dx
        rw [hξ_eq dx 0, hq_fderiv dx 0]
        ring
      rwa [hsub]
    · ext dy
      change ξ (WithLp.toLp 2 (0, dy)) = fderiv ℝ q z (WithLp.toLp 2 (0, dy))
      rw [hξ_eq 0 dy, hq_fderiv 0 dy, η₁.map_zero, map_zero, map_zero, inner_zero_right, add_zero,
        zero_add]

/-- Exact limiting subdifferential formula `(eq:h-subdiff)` for the two-block L1-PCA objective
`l1PcaBlockObj`. -/
theorem mem_limitingSubdiff_l1PcaBlockObj_iff {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {Z : l1PcaBlockSpace n d K} {ξ} :
    ξ ∈ VariationalAnalysis.limitingSubdiff (l1PcaBlockObj X) Z ↔
      Z.fst ∈ signMatrixSet (Fin n) (Fin K) ∧
      Z.snd ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) ∧
      ∃ (N_P : Matrix (Fin n) (Fin K) ℝ) (N_Q : Matrix (Fin d) (Fin K) ℝ),
        N_Q ∈ Matrix.stiefelNormalSubspace Z.snd ∧
        ∀ (dP : Matrix (Fin n) (Fin K) ℝ) (dQ : Matrix (Fin d) (Fin K) ℝ),
          ξ (WithLp.toLp 2 (dP, dQ)) =
            ⟪-(Xᵀ * Z.snd) + N_P, dP⟫_ℝ + ⟪-(X * Z.fst) + N_Q, dQ⟫_ℝ := by
  classical
  let e₁ := (frobEquiv (Fin n) (Fin K)).toContinuousLinearEquiv
  let e₂ := (frobEquiv (Fin d) (Fin K)).toContinuousLinearEquiv
  let e := lpProdEquiv (frobEquiv (Fin n) (Fin K)) (frobEquiv (Fin d) (Fin K))
  let S₁ : Set (EuclideanSpace ℝ (Fin n × Fin K)) :=
    frobEquiv (Fin n) (Fin K) '' signMatrixSet (Fin n) (Fin K)
  let S₂ : Set (EuclideanSpace ℝ (Fin d × Fin K)) :=
    frobEquiv (Fin d) (Fin K) '' Matrix.stiefelMatrixSet (Fin d) (Fin K)
  let S := S₁ ×ˢ S₂
  have hS_closed : IsClosed S :=
    ((finite_signMatrixSet (Fin n) (Fin K)).image (frobEquiv (Fin n) (Fin K))).isClosed.prod
      (isClosed_frobImage_stiefelMatrixSet d K)
  let ψ : EuclideanSpace ℝ (Fin n × Fin K) × EuclideanSpace ℝ (Fin d × Fin K) → EReal :=
    fun p ↦ VariationalAnalysis.charIndicator S p + ((euclCouplingCLM X p.1 p.2 : ℝ) : EReal)
  have hcomp : l1PcaBlockObj X = ψ ∘ e := by
    ext W
    have hP_iff : e₁ W.fst ∈ S₁ ↔ W.fst ∈ signMatrixSet (Fin n) (Fin K) :=
      (frobEquiv (Fin n) (Fin K)).injective.mem_set_image
    have hQ_iff : e₂ W.snd ∈ S₂ ↔ W.snd ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) :=
      (frobEquiv (Fin d) (Fin K)).injective.mem_set_image
    dsimp only [Function.comp_apply, ψ]
    rw [l1PcaBlockObj_def, lpProdEquiv_apply, add_comm ((-⟪W.fst, Xᵀ * W.snd⟫_ℝ : ℝ) : EReal),
      add_assoc]
    have hc : euclCouplingCLM X (frobEquiv (Fin n) (Fin K) W.fst)
        (frobEquiv (Fin d) (Fin K) W.snd) = -⟪W.fst, Xᵀ * W.snd⟫_ℝ := by
      simp [euclCouplingCLM_apply]
    rw [hc]
    have hS_iff : (frobEquiv (Fin n) (Fin K) W.fst, frobEquiv (Fin d) (Fin K) W.snd) ∈ S ↔
        W.fst ∈ signMatrixSet (Fin n) (Fin K) ∧ W.snd ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) :=
      and_congr hP_iff hQ_iff
    by_cases hP : W.fst ∈ signMatrixSet (Fin n) (Fin K) <;>
      by_cases hQ : W.snd ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)
    · have hS : (frobEquiv (Fin n) (Fin K) W.fst, frobEquiv (Fin d) (Fin K) W.snd) ∈ S :=
        hS_iff.2 ⟨hP, hQ⟩
      simp [hP, hQ, hS]
    · have hS : (frobEquiv (Fin n) (Fin K) W.fst, frobEquiv (Fin d) (Fin K) W.snd) ∉ S :=
        fun h ↦ hQ (hS_iff.1 h).2
      simp [hP, hQ, hS]
    · have hS : (frobEquiv (Fin n) (Fin K) W.fst, frobEquiv (Fin d) (Fin K) W.snd) ∉ S :=
        fun h ↦ hP (hS_iff.1 h).1
      simp [hP, hS]
    · have hS : (frobEquiv (Fin n) (Fin K) W.fst, frobEquiv (Fin d) (Fin K) W.snd) ∉ S :=
        fun h ↦ hP (hS_iff.1 h).1
      simp [hP, hQ, hS]
  let ζ := ξ.comp e.symm.toContinuousLinearMap
  have hξ_pull : ξ = ζ.comp e.toContinuousLinearMap := by ext W; simp [ζ]
  have hpre₁_set : e₁ ⁻¹' S₁ = signMatrixSet (Fin n) (Fin K) := by
    ext P; exact (frobEquiv (Fin n) (Fin K)).injective.mem_set_image
  have hpre₂_set : e₂ ⁻¹' S₂ = Matrix.stiefelMatrixSet (Fin d) (Fin K) := by
    ext Q; exact (frobEquiv (Fin d) (Fin K)).injective.mem_set_image
  have hζ_sub : ξ ∈ VariationalAnalysis.limitingSubdiff (l1PcaBlockObj X) Z ↔
      ((ζ - fderiv ℝ (fun q ↦ euclCouplingCLM X q.1 q.2) (e Z)).comp (.inl ℝ _ _)).comp
          e₁.toContinuousLinearMap ∈
        VariationalAnalysis.limitingNormalCone (signMatrixSet (Fin n) (Fin K)) Z.fst ∧
      ((ζ - fderiv ℝ (fun q ↦ euclCouplingCLM X q.1 q.2) (e Z)).comp (.inr ℝ _ _)).comp
          e₂.toContinuousLinearMap ∈
        VariationalAnalysis.limitingNormalCone (Matrix.stiefelMatrixSet (Fin d) (Fin K)) Z.snd := by
    conv_lhs => rw [hcomp, hξ_pull]
    rw [VariationalAnalysis.mem_limitingSubdiff_comp_continuousLinearEquiv e]
    dsimp only [ψ]
    rw [VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt
        (contDiff_euclCoupling X).contDiffAt,
      VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone_of_isClosed
        hS_closed,
      lpProdEquiv_apply, VariationalAnalysis.mem_limitingNormalCone_prod_iff]
    have hpre₁ := VariationalAnalysis.mem_limitingNormalCone_preimage_iff e₁ (S := S₁) (x := Z.fst)
      (ξ := ((ζ - fderiv ℝ (fun q ↦ euclCouplingCLM X q.1 q.2) (e Z)).comp (.inl ℝ _ _)).comp
        e₁.toContinuousLinearMap)
    have hpre₂ := VariationalAnalysis.mem_limitingNormalCone_preimage_iff e₂ (S := S₂) (x := Z.snd)
      (ξ := ((ζ - fderiv ℝ (fun q ↦ euclCouplingCLM X q.1 q.2) (e Z)).comp (.inr ℝ _ _)).comp
        e₂.toContinuousLinearMap)
    have hc₁ : (((ζ - fderiv ℝ (fun q ↦ euclCouplingCLM X q.1 q.2) (e Z)).comp (.inl ℝ _ _)).comp
        e₁.toContinuousLinearMap).comp e₁.symm.toContinuousLinearMap =
        (ζ - fderiv ℝ (fun q ↦ euclCouplingCLM X q.1 q.2) (e Z)).comp (.inl ℝ _ _) := by
      ext v; simp
    have hc₂ : (((ζ - fderiv ℝ (fun q ↦ euclCouplingCLM X q.1 q.2) (e Z)).comp (.inr ℝ _ _)).comp
        e₂.toContinuousLinearMap).comp e₂.symm.toContinuousLinearMap =
        (ζ - fderiv ℝ (fun q ↦ euclCouplingCLM X q.1 q.2) (e Z)).comp (.inr ℝ _ _) := by
      ext v; simp
    rw [hpre₁_set, hc₁] at hpre₁
    rw [hpre₂_set, hc₂] at hpre₂
    exact and_congr hpre₁.symm hpre₂.symm
  rw [hζ_sub]
  have heZ1 : (frobEquiv (Fin n) (Fin K)).symm (e Z).1 = Z.fst := by simp [e, lpProdEquiv_apply]
  have heZ2 : (frobEquiv (Fin d) (Fin K)).symm (e Z).2 = Z.snd := by simp [e, lpProdEquiv_apply]
  constructor
  · rintro ⟨hNP, hNQ⟩
    have hP : Z.fst ∈ signMatrixSet (Fin n) (Fin K) :=
      VariationalAnalysis.mem_of_isClosed_of_nonempty_limitingNormalCone
        (isClosed_signMatrixSet (Fin n) (Fin K)) ⟨_, hNP⟩
    have hQ : Z.snd ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) :=
      VariationalAnalysis.mem_of_isClosed_of_nonempty_limitingNormalCone
        (Matrix.isClosed_stiefelMatrixSet (Fin d) (Fin K)) ⟨_, hNQ⟩
    rw [Matrix.mem_limitingNormalCone_stiefelMatrixSet_iff hQ] at hNQ
    rcases hNQ with ⟨S_sym, hS_sym, hNQ_eq⟩
    let vP := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n × Fin K))).symm
      ((ζ - fderiv ℝ (fun q ↦ euclCouplingCLM X q.1 q.2) (e Z)).comp (.inl ℝ _ _))
    let N_P : Matrix (Fin n) (Fin K) ℝ := (frobEquiv (Fin n) (Fin K)).symm vP
    refine ⟨hP, hQ, N_P, Z.snd * S_sym,
      Matrix.mul_mem_stiefelNormalSubspace_of_isSymm Z.snd hS_sym, fun dP dQ ↦ ?_⟩
    have hpair : ξ (WithLp.toLp 2 (dP, dQ)) =
        ζ (frobEquiv (Fin n) (Fin K) dP, frobEquiv (Fin d) (Fin K) dQ) := by
      change ξ (WithLp.toLp 2 (dP, dQ)) = ξ (e.symm (e (WithLp.toLp 2 (dP, dQ))))
      simp [e]
    have hsplit : (frobEquiv (Fin n) (Fin K) dP, frobEquiv (Fin d) (Fin K) dQ) =
        ContinuousLinearMap.inl ℝ _ _ (frobEquiv (Fin n) (Fin K) dP) +
        ContinuousLinearMap.inr ℝ _ _ (frobEquiv (Fin d) (Fin K) dQ) := by ext <;> simp
    have hP_val :
        (ζ - fderiv ℝ (fun q ↦ euclCouplingCLM X q.1 q.2) (e Z))
            (ContinuousLinearMap.inl ℝ _ _ (frobEquiv (Fin n) (Fin K) dP)) =
          ⟪N_P, dP⟫_ℝ := by
      change ((ζ - fderiv ℝ (fun q ↦ euclCouplingCLM X q.1 q.2) (e Z)).comp (.inl ℝ _ _))
        (frobEquiv (Fin n) (Fin K) dP) = ⟪N_P, dP⟫_ℝ
      have hdual := DFunLike.congr_fun
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n × Fin K))).apply_symm_apply
          ((ζ - fderiv ℝ (fun q ↦ euclCouplingCLM X q.1 q.2) (e Z)).comp (.inl ℝ _ _)))
        (frobEquiv (Fin n) (Fin K) dP)
      rw [← hdual]
      change ⟪vP, frobEquiv (Fin n) (Fin K) dP⟫_ℝ = ⟪N_P, dP⟫_ℝ
      rw [show vP = frobEquiv (Fin n) (Fin K) N_P from
        ((frobEquiv (Fin n) (Fin K)).apply_symm_apply vP).symm, frobEquiv_inner]
    have hQ_val :
        (ζ - fderiv ℝ (fun q ↦ euclCouplingCLM X q.1 q.2) (e Z))
            (ContinuousLinearMap.inr ℝ _ _ (frobEquiv (Fin d) (Fin K) dQ)) =
          ⟪Z.snd * S_sym, dQ⟫_ℝ := hNQ_eq dQ
    have hf_val := fderiv_euclCoupling X (e Z)
      (frobEquiv (Fin n) (Fin K) dP) (frobEquiv (Fin d) (Fin K) dQ)
    simp only [heZ1, heZ2, LinearIsometryEquiv.symm_apply_apply] at hf_val
    have hsub :
        (ζ - fderiv ℝ (fun q ↦ euclCouplingCLM X q.1 q.2) (e Z))
            (frobEquiv (Fin n) (Fin K) dP, frobEquiv (Fin d) (Fin K) dQ) =
          ⟪N_P, dP⟫_ℝ + ⟪Z.snd * S_sym, dQ⟫_ℝ := by
      rw [hsplit, ContinuousLinearMap.map_add, hP_val, hQ_val]
    rw [sub_apply] at hsub
    rw [hpair, inner_add_left, inner_add_left]
    linarith
  · rintro ⟨hP, hQ, N_P, N_Q, hNQ_mem, hξ_eq⟩
    refine ⟨?_, ?_⟩
    · rw [limitingNormalCone_signMatrixSet hP]
      trivial
    · rw [Matrix.mem_limitingNormalCone_stiefelMatrixSet_iff hQ]
      rcases Matrix.mem_stiefelNormalSubspace_iff.mp hNQ_mem with ⟨S_sym, hS_sym, rfl⟩
      refine ⟨S_sym, hS_sym, fun H ↦ ?_⟩
      change ζ (0, frobEquiv (Fin d) (Fin K) H) -
          fderiv ℝ (fun q ↦ euclCouplingCLM X q.1 q.2) (e Z) (0, frobEquiv (Fin d) (Fin K) H) =
        ⟪Z.snd * S_sym, H⟫_ℝ
      have hζ_val : ζ (0, frobEquiv (Fin d) (Fin K) H) = ξ (WithLp.toLp 2 (0, H)) := by
        change ξ (e.symm (0, frobEquiv (Fin d) (Fin K) H)) = _
        have h0 : (0 : EuclideanSpace ℝ (Fin n × Fin K)) = frobEquiv (Fin n) (Fin K) 0 := by simp
        rw [h0, lpProdEquiv_symm_apply, LinearIsometryEquiv.symm_apply_apply,
          LinearIsometryEquiv.symm_apply_apply]
      have hf_val := fderiv_euclCoupling X (e Z) 0 (frobEquiv (Fin d) (Fin K) H)
      have h0 : (frobEquiv (Fin n) (Fin K)).symm 0 = 0 := map_zero _
      simp only [heZ1, h0, LinearIsometryEquiv.symm_apply_apply, inner_zero_right,
        zero_add] at hf_val
      rw [hζ_val, hξ_eq 0 H, hf_val, inner_zero_right, zero_add, inner_add_left]
      ring

/-- Criticality characterization for `l1PcaBlockObj`: `0 ∈ ∂h(P, Q)` iff `P ∈ B(n, K)`,
`Q ∈ St(d, K)`, and `X * P ∈ stiefelNormalSubspace Q`. -/
theorem zero_mem_limitingSubdiff_l1PcaBlockObj_iff {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {Z : l1PcaBlockSpace n d K} :
    0 ∈ VariationalAnalysis.limitingSubdiff (l1PcaBlockObj X) Z ↔
      Z.fst ∈ signMatrixSet (Fin n) (Fin K) ∧
      Z.snd ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) ∧
      X * Z.fst ∈ Matrix.stiefelNormalSubspace Z.snd := by
  rw [mem_limitingSubdiff_l1PcaBlockObj_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨N_P, N_Q, hNQ, h0⟩
    have hQ_zero : -(X * Z.fst) + N_Q = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ)]
      simpa using (h0 0 (-(X * Z.fst) + N_Q)).symm
    have hNeq : X * Z.fst = N_Q := by rw [← add_zero (X * Z.fst), ← hQ_zero]; abel
    exact hNeq ▸ hNQ
  · intro hXP
    refine ⟨Xᵀ * Z.snd, X * Z.fst, hXP, fun dP dQ ↦ ?_⟩
    simp

/-- Exact limiting subdifferential formula for the PAMe potential `pamePotential X β`. -/
theorem mem_limitingSubdiff_pamePotential_iff {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (β : ℝ) {C : pamePotentialSpace n d K} {ξ} :
    ξ ∈ VariationalAnalysis.limitingSubdiff (pamePotential X β) C ↔
      C.fst.fst ∈ signMatrixSet (Fin n) (Fin K) ∧
      C.fst.snd ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) ∧
      ∃ (N_P : Matrix (Fin n) (Fin K) ℝ) (N_Q : Matrix (Fin d) (Fin K) ℝ),
        N_Q ∈ Matrix.stiefelNormalSubspace C.fst.snd ∧
        ∀ (dP : Matrix (Fin n) (Fin K) ℝ) (dQ dQ' : Matrix (Fin d) (Fin K) ℝ),
          ξ (WithLp.toLp 2 (WithLp.toLp 2 (dP, dQ), dQ')) =
            ⟪-(Xᵀ * C.fst.snd) + N_P, dP⟫_ℝ +
            ⟪-(X * C.fst.fst) + β • (C.fst.snd - C.snd) + N_Q, dQ⟫_ℝ +
            ⟪β • (C.snd - C.fst.snd), dQ'⟫_ℝ := by
  let L := lpSndCLM (Matrix (Fin n) (Fin K) ℝ) (Matrix (Fin d) (Fin K) ℝ)
  have hpot : pamePotential X β = fun W : pamePotentialSpace n d K ↦
      l1PcaBlockObj X W.fst + (((β / 2) * ‖L W.fst - W.snd‖ ^ 2 : ℝ) : EReal) := rfl
  rw [hpot, mem_limitingSubdiff_withLp_fst_add_quad_iff L (frobEquiv (Fin d) (Fin K)) β]
  constructor
  · rintro ⟨η₁, hη₁, hξ_eq⟩
    rw [mem_limitingSubdiff_l1PcaBlockObj_iff] at hη₁
    rcases hη₁ with ⟨hP, hQ, N_P, N_Q, hNQ, hη₁_eq⟩
    refine ⟨hP, hQ, N_P, N_Q, hNQ, fun dP dQ dQ' ↦ ?_⟩
    rw [hξ_eq (WithLp.toLp 2 (dP, dQ)) dQ', hη₁_eq dP dQ]
    have hsnd : (WithLp.toLp 2 (dP, dQ) : l1PcaBlockSpace n d K).snd = dQ := rfl
    simp only [L, lpSndCLM_apply, hsnd, ← map_smul, frobEquiv_inner, inner_add_left]
    ring
  · rintro ⟨hP, hQ, N_P, N_Q, hNQ, hξ_eq⟩
    let η₁ := lpDualCLM (frobEquiv (Fin n) (Fin K)) (frobEquiv (Fin d) (Fin K))
      (frobEquiv (Fin n) (Fin K) (-(Xᵀ * C.fst.snd) + N_P))
      (frobEquiv (Fin d) (Fin K) (-(X * C.fst.fst) + N_Q))
    have hη₁_eval : ∀ (dP : Matrix (Fin n) (Fin K) ℝ) (dQ : Matrix (Fin d) (Fin K) ℝ),
        η₁ (WithLp.toLp 2 (dP, dQ)) =
          ⟪-(Xᵀ * C.fst.snd) + N_P, dP⟫_ℝ + ⟪-(X * C.fst.fst) + N_Q, dQ⟫_ℝ := by
      intro dP dQ; rw [lpDualCLM_apply, frobEquiv_inner, frobEquiv_inner]
    refine ⟨η₁, (mem_limitingSubdiff_l1PcaBlockObj_iff X).2
        ⟨hP, hQ, N_P, N_Q, hNQ, hη₁_eval⟩, fun dx dy ↦ ?_⟩
    have hdx : dx = WithLp.toLp 2 (dx.fst, dx.snd) := rfl
    rw [hdx, hξ_eq dx.fst dx.snd dy, hη₁_eval dx.fst dx.snd]
    have hsnd : (WithLp.toLp 2 (dx.fst, dx.snd) : l1PcaBlockSpace n d K).snd = dx.snd := rfl
    simp only [L, lpSndCLM_apply, hsnd, ← map_smul, frobEquiv_inner, inner_add_left]
    ring

/-- Criticality characterization for `pamePotential X β` when `0 < β`: `0 ∈ ∂Ψ_β(P, Q, Q')` iff
`P ∈ B(n, K)`, `Q ∈ St(d, K)`, `Q = Q'`, and `X * P ∈ stiefelNormalSubspace Q`. -/
theorem zero_mem_limitingSubdiff_pamePotential_iff {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {β : ℝ} (hβ : 0 < β) {C : pamePotentialSpace n d K} :
    0 ∈ VariationalAnalysis.limitingSubdiff (pamePotential X β) C ↔
      C.fst.fst ∈ signMatrixSet (Fin n) (Fin K) ∧
      C.fst.snd ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) ∧
      C.fst.snd = C.snd ∧
      X * C.fst.fst ∈ Matrix.stiefelNormalSubspace C.fst.snd := by
  rw [mem_limitingSubdiff_pamePotential_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨N_P, N_Q, hNQ, h0⟩
    have h3 : ⟪β • (C.snd - C.fst.snd), C.snd - C.fst.snd⟫_ℝ = 0 := by
      have h := (h0 0 0 (C.snd - C.fst.snd)).symm
      simpa using h
    rw [frobenius_real_inner_smul_left, real_inner_self_eq_norm_sq, mul_eq_zero] at h3
    have hnorm0 : ‖C.snd - C.fst.snd‖ = 0 :=
      sq_eq_zero_iff.mp (h3.resolve_left hβ.ne')
    have hQQ' : C.fst.snd = C.snd := (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
    have hQ_zero : -(X * C.fst.fst) + N_Q = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ)]
      have h := (h0 0 (-(X * C.fst.fst) + N_Q) 0).symm
      simpa [hQQ'] using h
    have hNeq : X * C.fst.fst = N_Q := by
      rw [← add_zero (X * C.fst.fst), ← hQ_zero]
      abel
    exact ⟨hQQ', hNeq ▸ hNQ⟩
  · rintro ⟨hQQ', hXP⟩
    refine ⟨Xᵀ * C.fst.snd, X * C.fst.fst, hXP, fun dP dQ dQ' ↦ ?_⟩
    simp [hQQ']

end Subdifferentials

/-! ### 3. Proposition 6 (`lem:algo`) and Subsequence Continuity -/

section Proposition6

private lemma mem_signMatrixSet_of_isPAMeSeq {d n K : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {α β γ : ℕ → ℝ} {P : ℕ → Matrix (Fin n) (Fin K) ℝ} {Q : ℕ → Matrix (Fin d) (Fin K) ℝ}
    (hseq : IsPAMeSeq X α β γ P Q) :
    ∀ k : ℕ, P k ∈ signMatrixSet (Fin n) (Fin K)
  | 0 => hseq.1
  | k + 1 => sgnMatrix_subset_signMatrixSet _ (hseq.2.2 k).2.2.2.2.1

private lemma mem_stiefelMatrixSet_of_isPAMeSeq {d n K : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {α β γ : ℕ → ℝ} {P : ℕ → Matrix (Fin n) (Fin K) ℝ} {Q : ℕ → Matrix (Fin d) (Fin K) ℝ}
    (hseq : IsPAMeSeq X α β γ P Q) :
    ∀ k : ℕ, Q k ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)
  | 0 => hseq.2.1
  | k + 1 => by
      rcases (hseq.2.2 k).2.2.2.2.2 with ⟨U, V, _, hU, _, hVVt, _, _, hQeq⟩
      rw [hQeq, Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Uᵀ, Matrix.isOrthonormalCols_iff.mp hU, Matrix.one_mul, hVVt]

private lemma pamePrevQ_mem_stiefelMatrixSet_of_isPAMeSeq {d n K : ℕ}
    {X : Matrix (Fin d) (Fin n) ℝ} {α β γ : ℕ → ℝ}
    {P : ℕ → Matrix (Fin n) (Fin K) ℝ} {Q : ℕ → Matrix (Fin d) (Fin K) ℝ}
    (hseq : IsPAMeSeq X α β γ P Q) :
    ∀ k : ℕ, pamePrevQ Q k ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)
  | 0 => mem_stiefelMatrixSet_of_isPAMeSeq hseq 0
  | k + 1 => mem_stiefelMatrixSet_of_isPAMeSeq hseq k

private lemma norm_sq_pameState_sub_succ {d n K : ℕ} (P : ℕ → Matrix (Fin n) (Fin K) ℝ)
    (Q : ℕ → Matrix (Fin d) (Fin K) ℝ) (k : ℕ) :
    ‖pameState P Q (k + 1) - pameState P Q k‖ ^ 2 =
      ‖P (k + 1) - P k‖ ^ 2 + ‖Q (k + 1) - Q k‖ ^ 2 + ‖Q k - pamePrevQ Q k‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(pameState P Q (k + 1)).fst - (pameState P Q k).fst‖ ^ 2 +
      ‖(pameState P Q (k + 1)).snd - (pameState P Q k).snd‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2]
  rfl

/-- **Proposition 6(a) (`lem:algo`)**: the PAMe state sequence `{C^k}_{k ≥ 0}` is bounded. -/
theorem pameState_isBounded {d n K : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {α β γ : ℕ → ℝ} {P : ℕ → Matrix (Fin n) (Fin K) ℝ} {Q : ℕ → Matrix (Fin d) (Fin K) ℝ}
    (hseq : IsPAMeSeq X α β γ P Q) :
    Bornology.IsBounded (Set.range (pameState P Q)) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨Real.sqrt ((n : ℝ) * (K : ℝ) + 2 * (K : ℝ)), ?_⟩
  rintro _ ⟨k, rfl⟩
  have hP := frobenius_norm_sq_of_mem_signMatrixSet (mem_signMatrixSet_of_isPAMeSeq hseq k)
  have hQ := frobenius_norm_sq_stiefel (mem_stiefelMatrixSet_of_isPAMeSeq hseq k)
  have hQp := frobenius_norm_sq_stiefel (pamePrevQ_mem_stiefelMatrixSet_of_isPAMeSeq hseq k)
  have hsq : ‖pameState P Q k‖ ^ 2 = (n : ℝ) * (K : ℝ) + 2 * (K : ℝ) := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(pameState P Q k).fst‖ ^ 2 + ‖pamePrevQ Q k‖ ^ 2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖P k‖ ^ 2 + ‖Q k‖ ^ 2 + ‖pamePrevQ Q k‖ ^ 2 = _
    simp only [Fintype.card_fin] at hP
    rw [hP, hQ, hQp]
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- **Proposition 6(b) (`lem:algo`)**: sufficient decrease of the potential sequence
`Ψ_{β_*}(C^k)`, covering both `α_* β_* < 2 ‖X‖^2` and `2 ‖X‖^2 ≤ α_* β_*` (`γ^* = 1`). -/
theorem pamePotential_sufficient_decrease {d n K : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {α β γ : ℕ → ℝ} {P : ℕ → Matrix (Fin n) (Fin K) ℝ} {Q : ℕ → Matrix (Fin d) (Fin K) ℝ}
    {α_star β_star : ℝ}
    (hseq : IsPAMeSeq X α β γ P Q)
    (hα_pos : 0 < α_star) (hα_lo : ∀ k, α_star ≤ α k)
    (hβ_pos : 0 < β_star) (hβ_lo : ∀ k, (3 / 2 : ℝ) * β_star ≤ β k)
    (hγ : ∀ k, 2 * Matrix.spectralNorm X ^ 2 * γ k < α_star * β_star) :
    ∃ κ₁ > (0 : ℝ), ∀ k : ℕ,
      pamePotential X β_star (pameState P Q (k + 1)) +
        ((κ₁ * ‖pameState P Q (k + 1) - pameState P Q k‖ ^ 2 : ℝ) : EReal) ≤
        pamePotential X β_star (pameState P Q k) := by
  have hvar := isPAMeSeq_iff_isPAMeVarSeq.mp hseq
  have hP_mem := mem_signMatrixSet_of_isPAMeSeq hseq
  have hQ_mem := mem_stiefelMatrixSet_of_isPAMeSeq hseq
  have hdiff_real : ∀ k : ℕ,
      (pamePotential X β_star (pameState P Q (k + 1))).toReal -
        (pamePotential X β_star (pameState P Q k)).toReal ≤
      -(α k / 2) * ‖P (k + 1) - P k‖ ^ 2 -
        ((β k - β_star) / 2) * ‖Q (k + 1) - Q k‖ ^ 2 -
        (β_star / 2) * ‖Q k - pamePrevQ Q k‖ ^ 2 +
        γ k * ⟪P (k + 1) - P k, Xᵀ * (Q k - pamePrevQ Q k)⟫_ℝ := by
    intro k
    have hk := hvar.2.2 k
    let E : Matrix (Fin d) (Fin K) ℝ := Q k + γ k • (Q k - pamePrevQ Q k)
    have hP_opt := hk.2.2.2.2.2.1 (P k) (hP_mem k)
    have hQ_opt := hk.2.2.2.2.2.2.2 (Q k) (hQ_mem k)
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hP_opt hQ_opt
    have hE_expand : ⟪P (k + 1), Xᵀ * E⟫_ℝ - ⟪P k, Xᵀ * E⟫_ℝ =
        (⟪P (k + 1), Xᵀ * Q k⟫_ℝ - ⟪P k, Xᵀ * Q k⟫_ℝ) +
        γ k * ⟪P (k + 1) - P k, Xᵀ * (Q k - pamePrevQ Q k)⟫_ℝ := by
      dsimp only [E]
      rw [Matrix.mul_add, Matrix.mul_smul, inner_add_right, inner_add_right,
        frobenius_real_inner_smul_right, frobenius_real_inner_smul_right, inner_sub_left]
      ring
    have hP_sub : -⟪P (k + 1), Xᵀ * Q k⟫_ℝ + ⟪P k, Xᵀ * Q k⟫_ℝ ≤
        -(α k / 2) * ‖P (k + 1) - P k‖ ^ 2 +
          γ k * ⟪P (k + 1) - P k, Xᵀ * (Q k - pamePrevQ Q k)⟫_ℝ := by
      have h0 : -⟪P (k + 1), Xᵀ * E⟫_ℝ + ⟪P k, Xᵀ * E⟫_ℝ ≤
          -(α k / 2) * ‖P (k + 1) - P k‖ ^ 2 := by
        linarith [hP_opt]
      linarith [h0, hE_expand]
    have hQ_sub : -⟪P (k + 1), Xᵀ * Q (k + 1)⟫_ℝ + ⟪P (k + 1), Xᵀ * Q k⟫_ℝ ≤
        -(β k / 2) * ‖Q (k + 1) - Q k‖ ^ 2 := by
      linarith [hQ_opt]
    rw [pamePotential_toReal_of_mem X β_star (hP_mem (k + 1)) (hQ_mem (k + 1)),
      pamePotential_toReal_of_mem X β_star (hP_mem k) (hQ_mem k)]
    change (-⟪P (k + 1), Xᵀ * Q (k + 1)⟫_ℝ + (β_star / 2) * ‖Q (k + 1) - Q k‖ ^ 2) -
        (-⟪P k, Xᵀ * Q k⟫_ℝ + (β_star / 2) * ‖Q k - pamePrevQ Q k‖ ^ 2) ≤ _
    linarith [hP_sub, hQ_sub]
  have hreal_to_ereal : ∀ κ₁ : ℝ,
      (∀ k : ℕ, (pamePotential X β_star (pameState P Q (k + 1))).toReal +
          κ₁ * ‖pameState P Q (k + 1) - pameState P Q k‖ ^ 2 ≤
          (pamePotential X β_star (pameState P Q k)).toReal) →
      ∀ k : ℕ, pamePotential X β_star (pameState P Q (k + 1)) +
          ((κ₁ * ‖pameState P Q (k + 1) - pameState P Q k‖ ^ 2 : ℝ) : EReal) ≤
          pamePotential X β_star (pameState P Q k) := by
    intro κ₁ hle k
    have htop1 : pamePotential X β_star (pameState P Q (k + 1)) ≠ ⊤ :=
      (pamePotential_ne_top_iff X β_star).2 ⟨hP_mem (k + 1), hQ_mem (k + 1)⟩
    have htop0 : pamePotential X β_star (pameState P Q k) ≠ ⊤ :=
      (pamePotential_ne_top_iff X β_star).2 ⟨hP_mem k, hQ_mem k⟩
    rw [← EReal.coe_toReal htop1 (pamePotential_ne_bot _ _ _),
      ← EReal.coe_toReal htop0 (pamePotential_ne_bot _ _ _),
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hle k
  have hcross_bound : ∀ k : ℕ,
      ⟪P (k + 1) - P k, Xᵀ * (Q k - pamePrevQ Q k)⟫_ℝ ≤
        Matrix.spectralNorm X * ‖P (k + 1) - P k‖ * ‖Q k - pamePrevQ Q k‖ := by
    intro k
    calc ⟪P (k + 1) - P k, Xᵀ * (Q k - pamePrevQ Q k)⟫_ℝ
        ≤ ‖P (k + 1) - P k‖ * ‖Xᵀ * (Q k - pamePrevQ Q k)‖ := real_inner_le_norm _ _
      _ ≤ ‖P (k + 1) - P k‖ * (Matrix.spectralNorm Xᵀ * ‖Q k - pamePrevQ Q k‖) :=
          mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _)
            (norm_nonneg _)
      _ = Matrix.spectralNorm X * ‖P (k + 1) - P k‖ * ‖Q k - pamePrevQ Q k‖ := by
          rw [Matrix.spectralNorm_transpose]
          ring
  by_cases hregime : α_star * β_star < 2 * Matrix.spectralNorm X ^ 2
  · have hden_pos : 0 < 2 * Matrix.spectralNorm X ^ 2 :=
      lt_trans (mul_pos hα_pos hβ_pos) hregime
    let γ_up : ℝ := (α_star * β_star) / (2 * Matrix.spectralNorm X ^ 2)
    have hγ_up_lt : γ_up < 1 := (div_lt_one hden_pos).2 hregime
    let κ₁ : ℝ := min ((α_star * (1 - γ_up)) / 2) (β_star / 4)
    have hκ₁_pos : 0 < κ₁ :=
      lt_min (div_pos (mul_pos hα_pos (sub_pos.2 hγ_up_lt)) two_pos) (by positivity)
    refine ⟨κ₁, hκ₁_pos, hreal_to_ereal κ₁ fun k ↦ ?_⟩
    have hk := hseq.2.2 k
    have hαk : α_star ≤ α k := hα_lo k
    have hαk_pos : 0 < α k := hk.1
    have hβk : (3 / 2 : ℝ) * β_star ≤ β k := hβ_lo k
    have hγk_nn : 0 ≤ γ k := hk.2.2.1
    have hγk_le_up : γ k ≤ γ_up := (le_div_iff₀ hden_pos).2 (by
      rw [mul_comm]
      exact (hγ k).le)
    have hcross_young : γ k * ⟪P (k + 1) - P k, Xᵀ * (Q k - pamePrevQ Q k)⟫_ℝ ≤
        (γ k * α k / 2) * ‖P (k + 1) - P k‖ ^ 2 +
          (γ k * Matrix.spectralNorm X ^ 2 / (2 * α k)) * ‖Q k - pamePrevQ Q k‖ ^ 2 := by
      let u := ‖P (k + 1) - P k‖
      let v := ‖Q k - pamePrevQ Q k‖
      have h1 : Matrix.spectralNorm X * u * v ≤
          (α k / 2) * u ^ 2 + (Matrix.spectralNorm X ^ 2 / (2 * α k)) * v ^ 2 := by
        have hsq : 0 ≤ (α k * u - Matrix.spectralNorm X * v) ^ 2 := sq_nonneg _
        have hmul : 2 * α k * (Matrix.spectralNorm X * u * v) ≤
            α k ^ 2 * u ^ 2 + Matrix.spectralNorm X ^ 2 * v ^ 2 := by linarith
        have hdiv : Matrix.spectralNorm X * u * v ≤
            (α k ^ 2 * u ^ 2 + Matrix.spectralNorm X ^ 2 * v ^ 2) / (2 * α k) :=
          (le_div_iff₀ (by positivity)).2 (by linarith)
        have heq : (α k ^ 2 * u ^ 2 + Matrix.spectralNorm X ^ 2 * v ^ 2) / (2 * α k) =
            (α k / 2) * u ^ 2 + (Matrix.spectralNorm X ^ 2 / (2 * α k)) * v ^ 2 := by
          field_simp [hαk_pos.ne']
        linarith
      have h2 : γ k * ⟪P (k + 1) - P k, Xᵀ * (Q k - pamePrevQ Q k)⟫_ℝ ≤
          γ k * ((α k / 2) * u ^ 2 + (Matrix.spectralNorm X ^ 2 / (2 * α k)) * v ^ 2) :=
        mul_le_mul_of_nonneg_left ((hcross_bound k).trans h1) hγk_nn
      dsimp only [u, v] at h2
      have heq : γ k * ((α k / 2) * ‖P (k + 1) - P k‖ ^ 2 +
            (Matrix.spectralNorm X ^ 2 / (2 * α k)) * ‖Q k - pamePrevQ Q k‖ ^ 2) =
          (γ k * α k / 2) * ‖P (k + 1) - P k‖ ^ 2 +
            (γ k * Matrix.spectralNorm X ^ 2 / (2 * α k)) * ‖Q k - pamePrevQ Q k‖ ^ 2 := by
        ring
      linarith [h2, heq]
    have hc1 : κ₁ ≤ (α k / 2) * (1 - γ k) := calc
      κ₁ ≤ (α_star * (1 - γ_up)) / 2 := min_le_left _ _
      _ ≤ (α k * (1 - γ k)) / 2 := by gcongr
      _ = (α k / 2) * (1 - γ k) := by ring
    have hc2 : κ₁ ≤ (β k - β_star) / 2 := (min_le_right _ _).trans (by linarith)
    have hc3 : κ₁ ≤ (β_star - γ k * Matrix.spectralNorm X ^ 2 / α k) / 2 := by
      have h1 : γ k * Matrix.spectralNorm X ^ 2 ≤ α_star * β_star / 2 := by linarith [hγ k]
      have hγX : γ k * Matrix.spectralNorm X ^ 2 / α k ≤ β_star / 2 := calc
        γ k * Matrix.spectralNorm X ^ 2 / α k ≤ (α_star * β_star / 2) / α k :=
          div_le_div_of_nonneg_right h1 hαk_pos.le
        _ ≤ (α_star * β_star / 2) / α_star := by gcongr
        _ = β_star / 2 := by field_simp [hα_pos.ne']
      exact (min_le_right _ _).trans (by linarith)
    have hd := hdiff_real k
    rw [norm_sq_pameState_sub_succ]
    have hterm1 := mul_le_mul_of_nonneg_right hc1 (sq_nonneg ‖P (k + 1) - P k‖)
    have hterm2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg ‖Q (k + 1) - Q k‖)
    have hterm3 := mul_le_mul_of_nonneg_right hc3 (sq_nonneg ‖Q k - pamePrevQ Q k‖)
    have hsplit_eq : (α k / 2) * (1 - γ k) * ‖P (k + 1) - P k‖ ^ 2 =
        (α k / 2) * ‖P (k + 1) - P k‖ ^ 2 - (γ k * α k / 2) * ‖P (k + 1) - P k‖ ^ 2 := by ring
    have hsplit3_eq : ((β_star - γ k * Matrix.spectralNorm X ^ 2 / α k) / 2) *
          ‖Q k - pamePrevQ Q k‖ ^ 2 =
        (β_star / 2) * ‖Q k - pamePrevQ Q k‖ ^ 2 -
          (γ k * Matrix.spectralNorm X ^ 2 / (2 * α k)) * ‖Q k - pamePrevQ Q k‖ ^ 2 := by ring
    linarith
  · have hX_le : 2 * Matrix.spectralNorm X ^ 2 ≤ α_star * β_star := not_lt.mp hregime
    let κ₁ : ℝ := min (α_star / 8) (β_star / 6)
    have hκ₁_pos : 0 < κ₁ := lt_min (by positivity) (by positivity)
    refine ⟨κ₁, hκ₁_pos, hreal_to_ereal κ₁ fun k ↦ ?_⟩
    have hk := hseq.2.2 k
    have hαk : α_star ≤ α k := hα_lo k
    have hβk : (3 / 2 : ℝ) * β_star ≤ β k := hβ_lo k
    let u := ‖P (k + 1) - P k‖
    let v := ‖Q k - pamePrevQ Q k‖
    have hcross_uv : γ k * ⟪P (k + 1) - P k, Xᵀ * (Q k - pamePrevQ Q k)⟫_ℝ ≤
        (3 * α_star / 8) * u ^ 2 + (β_star / 3) * v ^ 2 := by
      have hprod_nn : 0 ≤ Matrix.spectralNorm X * u * v :=
        mul_nonneg (mul_nonneg (Matrix.spectralNorm_nonneg X) (norm_nonneg _)) (norm_nonneg _)
      have hγ1 : γ k * ⟪P (k + 1) - P k, Xᵀ * (Q k - pamePrevQ Q k)⟫_ℝ ≤
          Matrix.spectralNorm X * u * v := by
        calc
          γ k * ⟪P (k + 1) - P k, Xᵀ * (Q k - pamePrevQ Q k)⟫_ℝ
              ≤ γ k * (Matrix.spectralNorm X * u * v) :=
                mul_le_mul_of_nonneg_left (hcross_bound k) hk.2.2.1
          _ ≤ 1 * (Matrix.spectralNorm X * u * v) :=
              mul_le_mul_of_nonneg_right hk.2.2.2.1.le hprod_nn
          _ = Matrix.spectralNorm X * u * v := one_mul _
      have hsq : 0 ≤ (3 * α_star * u - 4 * Matrix.spectralNorm X * v) ^ 2 := sq_nonneg _
      have h24 : 24 * α_star * (Matrix.spectralNorm X * u * v) ≤
          9 * α_star ^ 2 * u ^ 2 + 16 * Matrix.spectralNorm X ^ 2 * v ^ 2 := by linarith
      have hX2 : 16 * Matrix.spectralNorm X ^ 2 * v ^ 2 ≤ 8 * α_star * β_star * v ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have hdiv : Matrix.spectralNorm X * u * v ≤
          (9 * α_star ^ 2 * u ^ 2 + 8 * α_star * β_star * v ^ 2) / (24 * α_star) :=
        (le_div_iff₀ (by positivity)).2 (by linarith)
      have heq : (9 * α_star ^ 2 * u ^ 2 + 8 * α_star * β_star * v ^ 2) / (24 * α_star) =
          (3 * α_star / 8) * u ^ 2 + (β_star / 3) * v ^ 2 := by field_simp [hα_pos.ne']; ring
      linarith
    have hc1 : κ₁ ≤ α k / 2 - 3 * α_star / 8 := (min_le_left _ _).trans (by linarith)
    have hc2 : κ₁ ≤ (β k - β_star) / 2 := (min_le_right _ _).trans (by linarith)
    have hc3 : κ₁ ≤ β_star / 2 - β_star / 3 := (min_le_right _ _).trans (by linarith)
    have hd := hdiff_real k
    rw [norm_sq_pameState_sub_succ]
    have hterm1 := mul_le_mul_of_nonneg_right hc1 (sq_nonneg u)
    have hterm2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg ‖Q (k + 1) - Q k‖)
    have hterm3 := mul_le_mul_of_nonneg_right hc3 (sq_nonneg v)
    dsimp only [u, v] at hterm1 hterm3 hcross_uv
    linarith

/-- **Proposition 6(c) (`lem:algo`)**: successor relative subgradient error for `pamePotential`. -/
theorem pamePotential_relative_error {d n K : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {α β γ : ℕ → ℝ} {P : ℕ → Matrix (Fin n) (Fin K) ℝ} {Q : ℕ → Matrix (Fin d) (Fin K) ℝ}
    {α_up β_star β_up : ℝ}
    (hseq : IsPAMeSeq X α β γ P Q)
    (hα_hi : ∀ k, α k ≤ α_up)
    (hβ_pos : 0 < β_star) (hβ_lo : ∀ k, (3 / 2 : ℝ) * β_star ≤ β k)
    (hβ_hi : ∀ k, β k ≤ β_up) :
    ∃ κ₂ > (0 : ℝ), ∀ k : ℕ,
      ∃ w ∈ VariationalAnalysis.limitingSubdiff (pamePotential X β_star) (pameState P Q (k + 1)),
        ‖w‖ ≤ κ₂ * ‖pameState P Q (k + 1) - pameState P Q k‖ := by
  have hP_mem := mem_signMatrixSet_of_isPAMeSeq hseq
  have hQ_mem := mem_stiefelMatrixSet_of_isPAMeSeq hseq
  let κ₂ : ℝ := Real.sqrt (max (3 * α_up ^ 2)
    ((β_up - β_star) ^ 2 + β_star ^ 2 + 3 * Matrix.spectralNorm X ^ 2))
  have hκ₂_pos : 0 < κ₂ := Real.sqrt_pos.2 (lt_of_lt_of_le (by positivity) (le_max_right _ _))
  refine ⟨κ₂, hκ₂_pos, fun k ↦ ?_⟩
  have hk := hseq.2.2 k
  rcases hk.2.2.2.2.2 with ⟨U, V, σ, hU, hV, hVVt, _, hA, hQ_eq⟩
  let E : Matrix (Fin d) (Fin K) ℝ := Q k + γ k • (Q k - pamePrevQ Q k)
  let N_P : Matrix (Fin n) (Fin K) ℝ := Xᵀ * E - α k • (P (k + 1) - P k)
  let N_Q : Matrix (Fin d) (Fin K) ℝ := X * P (k + 1) - β k • (Q (k + 1) - Q k)
  have hNQ_mem : N_Q ∈ Matrix.stiefelNormalSubspace (Q (k + 1)) := by
    let S : Matrix (Fin K) (Fin K) ℝ := β k • (V * Matrix.diagonal σ * Vᵀ - 1)
    have hS_symm : S.IsSymm := by
      dsimp only [S]
      rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose]
      simp only [Matrix.mul_assoc]
    have hNQ_eq : N_Q = Q (k + 1) * S := by
      have hVtV : Vᵀ * V = 1 := Matrix.isOrthonormalCols_iff.mp hV
      calc N_Q = β k • ((Q k + (1 / β k) • (X * P (k + 1))) - Q (k + 1)) := by
            simp only [N_Q, smul_sub, smul_add, smul_smul]
            have hβk : β k ≠ 0 := hk.2.1.ne'
            simp [hβk]
            abel
        _ = β k • (U * Matrix.diagonal σ * Vᵀ - U * Vᵀ) := by rw [hA, hQ_eq]
        _ = (U * Vᵀ) * (β k • (V * Matrix.diagonal σ * Vᵀ - 1)) := by
            rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one,
              Matrix.mul_assoc U Vᵀ (V * Matrix.diagonal σ * Vᵀ),
              Matrix.mul_assoc V (Matrix.diagonal σ) Vᵀ,
              ← Matrix.mul_assoc Vᵀ V, hVtV, Matrix.one_mul, ← Matrix.mul_assoc]
        _ = Q (k + 1) * S := by rw [← hQ_eq]
    rw [Matrix.mem_stiefelNormalSubspace_iff]
    exact ⟨S, hS_symm, hNQ_eq⟩
  let A₁ : Matrix (Fin n) (Fin K) ℝ := -(Xᵀ * Q (k + 1)) + N_P
  let A₂ : Matrix (Fin d) (Fin K) ℝ :=
    -(X * P (k + 1)) + β_star • (Q (k + 1) - Q k) + N_Q
  let A₃ : Matrix (Fin d) (Fin K) ℝ := β_star • (Q k - Q (k + 1))
  let R : ℝ := Real.sqrt (‖A₁‖ ^ 2 + ‖A₂‖ ^ 2 + ‖A₃‖ ^ 2)
  let wLin : pamePotentialSpace n d K →ₗ[ℝ] ℝ :=
    { toFun := fun dC ↦ ⟪A₁, dC.fst.fst⟫_ℝ + ⟪A₂, dC.fst.snd⟫_ℝ + ⟪A₃, dC.snd⟫_ℝ
      map_add' := fun x y ↦ by
        have h1 : (x + y).fst.fst = x.fst.fst + y.fst.fst := rfl
        have h2 : (x + y).fst.snd = x.fst.snd + y.fst.snd := rfl
        have h3 : (x + y).snd = x.snd + y.snd := rfl
        rw [h1, h2, h3, inner_add_right, inner_add_right, inner_add_right]
        ring
      map_smul' := fun c x ↦ by
        have h1 : (c • x).fst.fst = c • x.fst.fst := rfl
        have h2 : (c • x).fst.snd = c • x.fst.snd := rfl
        have h3 : (c • x).snd = c • x.snd := rfl
        rw [h1, h2, h3, frobenius_real_inner_smul_right, frobenius_real_inner_smul_right,
          frobenius_real_inner_smul_right, RingHom.id_apply, smul_eq_mul]
        ring }
  have hw_bound : ∀ dC : pamePotentialSpace n d K, ‖wLin dC‖ ≤ R * ‖dC‖ := fun dC ↦ by
    have hdC_sq : ‖dC‖ ^ 2 = ‖dC.fst.fst‖ ^ 2 + ‖dC.fst.snd‖ ^ 2 + ‖dC.snd‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    have hcs1 : |⟪A₁, dC.fst.fst⟫_ℝ| ≤ ‖A₁‖ * ‖dC.fst.fst‖ := abs_real_inner_le_norm _ _
    have hcs2 : |⟪A₂, dC.fst.snd⟫_ℝ| ≤ ‖A₂‖ * ‖dC.fst.snd‖ := abs_real_inner_le_norm _ _
    have hcs3 : |⟪A₃, dC.snd⟫_ℝ| ≤ ‖A₃‖ * ‖dC.snd‖ := abs_real_inner_le_norm _ _
    have htri : |wLin dC| ≤ ‖A₁‖ * ‖dC.fst.fst‖ + ‖A₂‖ * ‖dC.fst.snd‖ + ‖A₃‖ * ‖dC.snd‖ := by
      have h12 : |⟪A₁, dC.fst.fst⟫_ℝ + ⟪A₂, dC.fst.snd⟫_ℝ + ⟪A₃, dC.snd⟫_ℝ| ≤
          |⟪A₁, dC.fst.fst⟫_ℝ| + |⟪A₂, dC.fst.snd⟫_ℝ| + |⟪A₃, dC.snd⟫_ℝ| :=
        (abs_add_le (⟪A₁, dC.fst.fst⟫_ℝ + ⟪A₂, dC.fst.snd⟫_ℝ) ⟪A₃, dC.snd⟫_ℝ).trans
          (add_le_add (abs_add_le ⟪A₁, dC.fst.fst⟫_ℝ ⟪A₂, dC.fst.snd⟫_ℝ) le_rfl)
      exact h12.trans (add_le_add (add_le_add hcs1 hcs2) hcs3)
    have hsq : (‖A₁‖ * ‖dC.fst.fst‖ + ‖A₂‖ * ‖dC.fst.snd‖ + ‖A₃‖ * ‖dC.snd‖) ^ 2 ≤
        R ^ 2 * ‖dC‖ ^ 2 := by
      rw [Real.sq_sqrt (by positivity), hdC_sq]
      nlinarith [sq_nonneg (‖A₁‖ * ‖dC.fst.snd‖ - ‖A₂‖ * ‖dC.fst.fst‖),
        sq_nonneg (‖A₁‖ * ‖dC.snd‖ - ‖A₃‖ * ‖dC.fst.fst‖),
        sq_nonneg (‖A₂‖ * ‖dC.snd‖ - ‖A₃‖ * ‖dC.fst.snd‖)]
    rw [Real.norm_eq_abs]
    exact htri.trans ((sq_le_sq₀ (by positivity) (mul_nonneg (Real.sqrt_nonneg _)
      (norm_nonneg _))).mp (by simpa [mul_pow] using hsq))
  let w := LinearMap.mkContinuous wLin R hw_bound
  have hw_mem : w ∈ VariationalAnalysis.limitingSubdiff
      (pamePotential X β_star) (pameState P Q (k + 1)) := by
    rw [mem_limitingSubdiff_pamePotential_iff]
    refine ⟨hP_mem (k + 1), hQ_mem (k + 1), N_P, N_Q, hNQ_mem, fun dP dQ dQ' ↦ rfl⟩
  have hA₁_sq : ‖A₁‖ ^ 2 ≤ 3 * α_up ^ 2 * ‖P (k + 1) - P k‖ ^ 2 +
      3 * Matrix.spectralNorm X ^ 2 * ‖Q (k + 1) - Q k‖ ^ 2 +
      3 * Matrix.spectralNorm X ^ 2 * ‖Q k - pamePrevQ Q k‖ ^ 2 := by
    have hA₁_eq : A₁ = γ k • (Xᵀ * (Q k - pamePrevQ Q k)) +
        (-(Xᵀ * (Q (k + 1) - Q k))) + (-(α k • (P (k + 1) - P k))) := by
      simp only [A₁, N_P, E, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub]
      abel
    rw [hA₁_eq]
    refine (norm_add_three_sq_le _ _ _).trans ?_
    have hn1 : ‖γ k • (Xᵀ * (Q k - pamePrevQ Q k))‖ ^ 2 ≤
        Matrix.spectralNorm X ^ 2 * ‖Q k - pamePrevQ Q k‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hk.2.2.1, mul_pow]
      have hmul : ‖Xᵀ * (Q k - pamePrevQ Q k)‖ ≤
          Matrix.spectralNorm X * ‖Q k - pamePrevQ Q k‖ := by
        simpa [Matrix.spectralNorm_transpose] using
          Matrix.frobenius_norm_mul_le_spectralNorm_mul Xᵀ (Q k - pamePrevQ Q k)
      have hγsq : γ k ^ 2 ≤ 1 := by nlinarith [hk.2.2.1, hk.2.2.2.1]
      calc γ k ^ 2 * ‖Xᵀ * (Q k - pamePrevQ Q k)‖ ^ 2
          ≤ 1 * (Matrix.spectralNorm X * ‖Q k - pamePrevQ Q k‖) ^ 2 :=
            mul_le_mul hγsq (pow_le_pow_left₀ (norm_nonneg _) hmul 2) (sq_nonneg _) zero_le_one
        _ = Matrix.spectralNorm X ^ 2 * ‖Q k - pamePrevQ Q k‖ ^ 2 := by ring
    have hn2 : ‖-(Xᵀ * (Q (k + 1) - Q k))‖ ^ 2 ≤
        Matrix.spectralNorm X ^ 2 * ‖Q (k + 1) - Q k‖ ^ 2 := by
      rw [norm_neg]
      have hmul : ‖Xᵀ * (Q (k + 1) - Q k)‖ ≤ Matrix.spectralNorm X * ‖Q (k + 1) - Q k‖ := by
        simpa [Matrix.spectralNorm_transpose] using
          Matrix.frobenius_norm_mul_le_spectralNorm_mul Xᵀ (Q (k + 1) - Q k)
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hmul 2
    have hn3 : ‖-(α k • (P (k + 1) - P k))‖ ^ 2 ≤ α_up ^ 2 * ‖P (k + 1) - P k‖ ^ 2 := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hk.1.le, mul_pow]
      have hαsq : α k ^ 2 ≤ α_up ^ 2 := pow_le_pow_left₀ hk.1.le (hα_hi k) 2
      exact mul_le_mul_of_nonneg_right hαsq (sq_nonneg _)
    linarith
  have hA₂_sq : ‖A₂‖ ^ 2 ≤ (β_up - β_star) ^ 2 * ‖Q (k + 1) - Q k‖ ^ 2 := by
    have hA₂_eq : A₂ = (β_star - β k) • (Q (k + 1) - Q k) := by
      simp only [A₂, N_Q, sub_smul]
      abel
    rw [hA₂_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hdiff_sq : (β_star - β k) ^ 2 ≤ (β_up - β_star) ^ 2 := by
      have hlo : β_star ≤ β k := by linarith [hβ_lo k]
      have hhi : β k ≤ β_up := hβ_hi k
      nlinarith
    exact mul_le_mul_of_nonneg_right hdiff_sq (sq_nonneg _)
  have hA₃_sq : ‖A₃‖ ^ 2 = β_star ^ 2 * ‖Q (k + 1) - Q k‖ ^ 2 := by
    have hA₃_eq : A₃ = -(β_star • (Q (k + 1) - Q k)) := by
      simp only [A₃, smul_sub]
      abel
    rw [hA₃_eq, norm_neg, norm_smul, Real.norm_of_nonneg hβ_pos.le, mul_pow]
  have hR_le : R ≤ κ₂ * ‖pameState P Q (k + 1) - pameState P Q k‖ := by
    have hκ₂_sq : κ₂ ^ 2 = max (3 * α_up ^ 2)
        ((β_up - β_star) ^ 2 + β_star ^ 2 + 3 * Matrix.spectralNorm X ^ 2) :=
      Real.sq_sqrt (le_trans (by positivity) (le_max_right _ _))
    have hm1 : 3 * α_up ^ 2 ≤ κ₂ ^ 2 := hκ₂_sq ▸ le_max_left _ _
    have hm2 : (β_up - β_star) ^ 2 + β_star ^ 2 + 3 * Matrix.spectralNorm X ^ 2 ≤ κ₂ ^ 2 :=
      hκ₂_sq ▸ le_max_right _ _
    have hm3 : 3 * Matrix.spectralNorm X ^ 2 ≤ κ₂ ^ 2 := by
      linarith [hm2, sq_nonneg (β_up - β_star), sq_nonneg β_star]
    have ht1 : 3 * α_up ^ 2 * ‖P (k + 1) - P k‖ ^ 2 ≤ κ₂ ^ 2 * ‖P (k + 1) - P k‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hm1 (sq_nonneg _)
    have ht2 : ((β_up - β_star) ^ 2 + β_star ^ 2 + 3 * Matrix.spectralNorm X ^ 2) *
          ‖Q (k + 1) - Q k‖ ^ 2 ≤
        κ₂ ^ 2 * ‖Q (k + 1) - Q k‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hm2 (sq_nonneg _)
    have ht3 : 3 * Matrix.spectralNorm X ^ 2 * ‖Q k - pamePrevQ Q k‖ ^ 2 ≤
        κ₂ ^ 2 * ‖Q k - pamePrevQ Q k‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hm3 (sq_nonneg _)
    have hsq : R ^ 2 ≤ (κ₂ * ‖pameState P Q (k + 1) - pameState P Q k‖) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), mul_pow, norm_sq_pameState_sub_succ]
      linarith
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hκ₂_pos.le (norm_nonneg _))).mp hsq
  exact ⟨w, hw_mem, (LinearMap.mkContinuous_norm_le wLin (Real.sqrt_nonneg _) hw_bound).trans hR_le⟩

/-- **Subsequence continuity (H3)** for `pamePotential X β_*` along the PAMe sequence. -/
theorem pamePotential_subseq_continuous {d n K : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {α β γ : ℕ → ℝ} {P : ℕ → Matrix (Fin n) (Fin K) ℝ} {Q : ℕ → Matrix (Fin d) (Fin K) ℝ}
    (hseq : IsPAMeSeq X α β γ P Q) (β_star : ℝ)
    (C_star : pamePotentialSpace n d K) {σ : ℕ → ℕ}
    (hlim : Tendsto (fun j ↦ pameState P Q (σ j)) atTop (𝓝 C_star)) :
    pamePotential X β_star C_star ≠ ⊤ ∧
    Tendsto (fun j ↦ (pamePotential X β_star (pameState P Q (σ j))).toReal) atTop
      (𝓝 (pamePotential X β_star C_star).toReal) := by
  have hP_mem := mem_signMatrixSet_of_isPAMeSeq hseq
  have hQ_mem := mem_stiefelMatrixSet_of_isPAMeSeq hseq
  let eC : pamePotentialSpace n d K ≃L[ℝ]
      l1PcaBlockSpace n d K × Matrix (Fin d) (Fin K) ℝ :=
    WithLp.prodContinuousLinearEquiv 2 ℝ (l1PcaBlockSpace n d K) (Matrix (Fin d) (Fin K) ℝ)
  let eZ : l1PcaBlockSpace n d K ≃L[ℝ]
      Matrix (Fin n) (Fin K) ℝ × Matrix (Fin d) (Fin K) ℝ :=
    WithLp.prodContinuousLinearEquiv 2 ℝ (Matrix (Fin n) (Fin K) ℝ) (Matrix (Fin d) (Fin K) ℝ)
  have hcont_P : Continuous (fun C : pamePotentialSpace n d K ↦ C.fst.fst) :=
    (continuous_fst.comp eZ.continuous).comp (continuous_fst.comp eC.continuous)
  have hcont_Q : Continuous (fun C : pamePotentialSpace n d K ↦ C.fst.snd) :=
    (continuous_snd.comp eZ.continuous).comp (continuous_fst.comp eC.continuous)
  have hcont_Qp : Continuous (fun C : pamePotentialSpace n d K ↦ C.snd) :=
    continuous_snd.comp eC.continuous
  have hP_star : C_star.fst.fst ∈ signMatrixSet (Fin n) (Fin K) :=
    (isClosed_signMatrixSet (Fin n) (Fin K)).mem_of_tendsto (hcont_P.continuousAt.tendsto.comp hlim)
      (Eventually.of_forall fun j ↦ hP_mem (σ j))
  have hQ_star : C_star.fst.snd ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) :=
    (Matrix.isClosed_stiefelMatrixSet (Fin d) (Fin K)).mem_of_tendsto
      (hcont_Q.continuousAt.tendsto.comp hlim) (Eventually.of_forall fun j ↦ hQ_mem (σ j))
  refine ⟨(pamePotential_ne_top_iff X β_star).2 ⟨hP_star, hQ_star⟩, ?_⟩
  let g : pamePotentialSpace n d K → ℝ := fun C ↦
    -⟪C.fst.fst, Xᵀ * C.fst.snd⟫_ℝ + (β_star / 2) * ‖C.fst.snd - C.snd‖ ^ 2
  have hcont_inner :
      Continuous (fun C : pamePotentialSpace n d K ↦ -⟪C.fst.fst, Xᵀ * C.fst.snd⟫_ℝ) := by
    have heq : (fun C : pamePotentialSpace n d K ↦ -⟪C.fst.fst, Xᵀ * C.fst.snd⟫_ℝ) =
        fun C ↦ -(∑ i : Fin n, ∑ j : Fin K, C.fst.fst i j * (Xᵀ * C.fst.snd) i j) := by
      ext C
      rw [Matrix.frobenius_real_inner_eq_sum_mul]
    rw [heq]
    refine Continuous.neg (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_)
    refine Continuous.mul ((continuous_apply j).comp ((continuous_apply i).comp hcont_P)) ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact continuous_finsetSum _ fun l _ ↦
      continuous_const.mul ((continuous_apply j).comp ((continuous_apply l).comp hcont_Q))
  have hcont_g : Continuous g :=
    hcont_inner.add (continuous_const.mul ((hcont_Q.sub hcont_Qp).norm.pow 2))
  have hg_lim : Tendsto (fun j ↦ g (pameState P Q (σ j))) atTop (𝓝 (g C_star)) :=
    (hcont_g.tendsto C_star).comp hlim
  rw [pamePotential_toReal_of_mem X β_star hP_star hQ_star]
  exact hg_lim.congr fun j ↦
    (pamePotential_toReal_of_mem X β_star (hP_mem (σ j)) (hQ_mem (σ j))).symm

end Proposition6

/-! ### 4. Lemmas 2 and 3 (`lem:rela-H-Psi`, `lem:rela-PCA`) -/

section LimitPointLemmas

/-- **Lemma 2 (`lem:rela-H-Psi`, part 1)**: any limiting critical point `(P, Q, Q')` of `Ψ_β`
with `β > 0` satisfies `Q = Q'`. -/
theorem pamePotential_crit_eq_snd {d n K : ℕ} {X : Matrix (Fin d) (Fin n) ℝ} {β : ℝ}
    (hβ : 0 < β) {C : pamePotentialSpace n d K}
    (hC : 0 ∈ VariationalAnalysis.limitingSubdiff (pamePotential X β) C) :
    C.fst.snd = C.snd :=
  ((zero_mem_limitingSubdiff_pamePotential_iff X hβ).mp hC).2.2.1

/-- **Lemma 2 (`lem:rela-H-Psi`, part 2)**: `((P, Q), Q)` is a limiting critical point of `Ψ_β`
iff `(P, Q)` is a limiting critical point of `h`. -/
theorem zero_mem_limitingSubdiff_pamePotential_self_iff {d n K : ℕ}
    (X : Matrix (Fin d) (Fin n) ℝ) (β : ℝ) (Z : l1PcaBlockSpace n d K) :
    0 ∈ VariationalAnalysis.limitingSubdiff (pamePotential X β) (WithLp.toLp 2 (Z, Z.snd)) ↔
      0 ∈ VariationalAnalysis.limitingSubdiff (l1PcaBlockObj X) Z := by
  rw [mem_limitingSubdiff_pamePotential_iff, zero_mem_limitingSubdiff_l1PcaBlockObj_iff]
  change Z.fst ∈ signMatrixSet (Fin n) (Fin K) ∧
      Z.snd ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) ∧
      (∃ N_P N_Q, N_Q ∈ Matrix.stiefelNormalSubspace Z.snd ∧
        ∀ dP dQ dQ', 0 = ⟪-(Xᵀ * Z.snd) + N_P, dP⟫_ℝ +
          ⟪-(X * Z.fst) + β • (Z.snd - Z.snd) + N_Q, dQ⟫_ℝ +
          ⟪β • (Z.snd - Z.snd), dQ'⟫_ℝ) ↔ _
  simp only [sub_self, smul_zero, add_zero, inner_zero_left]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨N_P, N_Q, hNQ, h0⟩
    have hQ_zero : -(X * Z.fst) + N_Q = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ)]
      have h := (h0 0 (-(X * Z.fst) + N_Q) 0).symm
      simpa using h
    have hNeq : X * Z.fst = N_Q := by
      rw [← add_zero (X * Z.fst), ← hQ_zero]
      abel
    exact hNeq ▸ hNQ
  · intro hXP
    refine ⟨Xᵀ * Z.snd, X * Z.fst, hXP, fun dP dQ _ ↦ ?_⟩
    simp

/-- **Lemma 3 (`lem:rela-PCA`, part 1)**: if `P^{k+1} ∈ sgn(P^k + Y^k / α)` (for any `α : ℝ`)
and `P^k → P^*`, `Y^k → Y^*`, then `P^* ∈ sgn(P^* + Y^* / α)`. -/
theorem mem_sgnMatrix_of_tendsto {m r : Type*} {α : ℝ}
    {P Y : ℕ → Matrix m r ℝ} {P_star Y_star : Matrix m r ℝ}
    (hstep : ∀ k : ℕ, P (k + 1) ∈ sgnMatrix (P k + (1 / α) • Y k))
    (hP_lim : Tendsto P atTop (𝓝 P_star))
    (hY_lim : Tendsto Y atTop (𝓝 Y_star)) :
    P_star ∈ sgnMatrix (P_star + (1 / α) • Y_star) := by
  intro i j
  have hP_ij : Tendsto (fun k ↦ P k i j) atTop (𝓝 (P_star i j)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hP_lim i) j
  have hY_ij : Tendsto (fun k ↦ Y k i j) atTop (𝓝 (Y_star i j)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hY_lim i) j
  have hP_succ : Tendsto (fun k ↦ P (k + 1) i j) atTop (𝓝 (P_star i j)) :=
    hP_ij.comp (tendsto_add_atTop_nat 1)
  have hP_pm : ∀ k, P (k + 1) i j = 1 ∨ P (k + 1) i j = -1 := fun k ↦
    mem_sgnScalar_pm_one (hstep k i j)
  have hev_eq : ∀ᶠ k in atTop, P (k + 1) i j = P_star i j := by
    have hball : ∀ᶠ k in atTop, dist (P (k + 1) i j) (P_star i j) < 1 :=
      hP_succ.eventually (Metric.ball_mem_nhds _ one_pos)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hball
    have hP_star_pm : P_star i j = 1 ∨ P_star i j = -1 := by
      have hcl : IsClosed ({(1 : ℝ), -1} : Set ℝ) :=
        isClosed_singleton.union isClosed_singleton
      exact hcl.mem_of_tendsto hP_succ (Eventually.of_forall fun k ↦ by
        rcases hP_pm k with h | h <;> simp [h])
    refine eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩
    have hd := hN k hk
    rw [Real.dist_eq] at hd
    rcases hP_pm k with h1 | h1 <;> rcases hP_star_pm with h2 | h2
    · rw [h1, h2]
    · rw [h1, h2] at hd; norm_num at hd
    · rw [h1, h2] at hd; norm_num at hd
    · rw [h1, h2]
  have hP_star_pm : P_star i j = 1 ∨ P_star i j = -1 := by
    obtain ⟨k, hk⟩ := hev_eq.exists
    exact hk ▸ hP_pm k
  have hZ_lim : Tendsto (fun k ↦ P k i j + (1 / α) * Y k i j) atTop
      (𝓝 (P_star i j + (1 / α) * Y_star i j)) :=
    hP_ij.add (tendsto_const_nhds.mul hY_ij)
  change P_star i j ∈ sgnScalar (P_star i j + (1 / α) * Y_star i j)
  rw [mem_sgnScalar_iff]
  refine ⟨fun _ ↦ hP_star_pm.symm, fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · have hev_pos : ∀ᶠ k in atTop, 0 < P k i j + (1 / α) * Y k i j :=
      hZ_lim.eventually (Ioi_mem_nhds hpos)
    obtain ⟨k, hkeq, hkpos⟩ := (hev_eq.and hev_pos).exists
    rw [← hkeq]
    exact (mem_sgnScalar_iff.1 (hstep k i j)).2.1 (by simpa using hkpos)
  · have hev_neg : ∀ᶠ k in atTop, P k i j + (1 / α) * Y k i j < 0 :=
      hZ_lim.eventually (Iio_mem_nhds hneg)
    obtain ⟨k, hkeq, hkneg⟩ := (hev_eq.and hev_neg).exists
    rw [← hkeq]
    exact (mem_sgnScalar_iff.1 (hstep k i j)).2.2 (by simpa using hkneg)

/-- **Lemma 3 (`lem:rela-PCA`, part 2)**: if `α > 0` and `P^* ∈ sgn(Y)`, then
`P^* ∈ sgn(P^* + Y / α)`. -/
theorem mem_sgnMatrix_add_smul_of_mem_sgnMatrix {m r : Type*} {P_star Y : Matrix m r ℝ} {α : ℝ}
    (hP : P_star ∈ sgnMatrix Y) (hα : 0 < α) :
    P_star ∈ sgnMatrix (P_star + (1 / α) • Y) :=
  mem_sgnMatrix_add_smul_of_mem hP hα

end LimitPointLemmas

end Papers.arxiv_2107_07107
