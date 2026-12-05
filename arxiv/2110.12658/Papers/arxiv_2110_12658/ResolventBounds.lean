module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Lexing Ying, Yuhua Zhu, "Operator
   Shifting for Model-based Policy Evaluation", arXiv:2110.12658 (v3),
   https://arxiv.org/abs/2110.12658. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12658.Defs

/-!
# Resolvent Bounds and Second-Order Optimal Parameter Bounds (`arXiv:2110.12658v3`)

This module formalizes the resolvent component bounds and the lower and upper bounds for the
second-order optimal shifting factor `ε^⋆` in the residual norm (`M = I`), proved under standard
Lean axioms.

## Main declarations

* Quadratic form decompositions (`sum_stateDiag_mulVec`, `b_dot_GMat_one`, `b_dot_HMat_one`,
  `isSymm_GMat_one`, `isSymm_HMat_one`, `posSemidef_GMat_one`).
* Matrix/reward norms (`maxTransEntry`, `maxAbsReward`, `l2NormSq`), entrywise resolvent and
  nonnegative-matrix bounds (`bellmanOp_inv_mulVec_bounds`, `abs_mulVec_le_of_nonneg`,
  `abs_bellmanOp_inv_mulVec_le`), and `ℓ₂` column-sum bounds (`norm_k_sq_eq`,
  `sum_bellmanOp_inv_mulVec_sq_le`, `coro_ineq_sol_l2`, `sum_stateDiag_bellmanOp_inv_sq_le`,
  `sum_sqrt_stateDiag_bellmanOp_inv_le`).
* Entry-maximum covariance and `ℓ₁` bounds (`dotProduct_multinomialRowCov_mulVec_le_maxEntry`,
  `sum_multinomialRowCov_mulVec_l1_le`,
  `abs_dotProduct_HMat_one_mulVec_half_le_of_maxTransEntry`) and the spread-dependent lower and
  upper bounds (`one_add_GMat_add_HMat_posDef_of_theorem_upper_bd_sharp`,
  `epsApprox_le_of_theorem_upper_bd_sharp`, `epsApprox_pos_of_theorem_upper_bd`,
  `epsApprox_bounds_of_theorem_upper_bd`).

## Source correspondence

* `doc_cms.tex` (`arXiv:2110.12658v3`):
  * Theorem 2.2 (`thm: upper bd`, lines 727–736, 1724–2028):
    `sum_multinomialRowCov_mulVec_l1_le`,
    `abs_dotProduct_HMat_one_mulVec_half_le_of_maxTransEntry`,
    `one_add_GMat_add_HMat_posDef_of_theorem_upper_bd_sharp`,
    `epsApprox_le_of_theorem_upper_bd_sharp`, `epsApprox_pos_of_theorem_upper_bd`,
    `epsApprox_bounds_of_theorem_upper_bd`.
  * Lemma 4.2 (`lemma: bd for x`, lines 1730–1780): `bellmanOp_inv_mulVec_bounds`.
  * Lemma 4.3 (`lemma: abs x`, lines 1784–1812): `abs_mulVec_le_of_nonneg`,
    `abs_bellmanOp_inv_mulVec_le`.
  * Corollary 4.1 (`coro: ineq`, lines 1816–1857): `norm_k_sq_eq`,
    `sum_bellmanOp_inv_mulVec_sq_le`, `coro_ineq_sol_l2`, `sum_stateDiag_bellmanOp_inv_sq_le`,
    `sum_sqrt_stateDiag_bellmanOp_inv_le`.
-/

public section

noncomputable section

open scoped BigOperators Matrix
open ProbabilityTheory

namespace Papers.arxiv_2110_12658

/-! ### 1. Quadratic Form Decomposition -/

section QuadraticForms

variable {S : Type*} [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
private lemma dotProduct_transpose_mulVec (A : Matrix S S ℝ) (x y : S → ℝ) :
    x ⬝ᵥ (Aᵀ *ᵥ y) = (A *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

omit [DecidableEq S] in
private lemma dotProduct_mulVec_comm_symm {M : Matrix S S ℝ} (hM : M.IsSymm) (x y : S → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_comm x (M *ᵥ y), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq]

private lemma stateDiag_mulVec_eq (i : S) (b : S → ℝ) :
    stateDiag i *ᵥ b = Pi.single i (b i) := by
  ext j
  rw [stateDiag_def, Matrix.mulVec_diagonal]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

omit [Fintype S] in
private lemma isSymm_stateDiag (i : S) : (stateDiag i : Matrix S S ℝ).IsSymm := by
  rw [stateDiag_def]
  exact Matrix.diagonal_transpose _

private lemma sum_stateDiag_mulVec_self (b : S → ℝ) :
    ∑ i : S, stateDiag i *ᵥ b = b := by
  ext j
  simp [stateDiag_mulVec_eq]

private lemma bellmanOp_inv_mulVec_stateDiag_mulVec (P : Matrix S S ℝ) (γ : ℝ)
    (b : S → ℝ) (i : S) :
    (bellmanOp P γ)⁻¹ *ᵥ (stateDiag i *ᵥ b) = b i • fun j ↦ (bellmanOp P γ)⁻¹ j i := by
  ext j
  rw [stateDiag_mulVec_eq]
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i (fun x _ hxi ↦ by simp [hxi]) (by simp)]
  simp [mul_comm]

omit [DecidableEq S] in
private lemma sum_sq_pos_of_ne_zero {x : S → ℝ} (hx : x ≠ 0) : 0 < ∑ i : S, x i ^ 2 := by
  have hex : ∃ i : S, x i ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  exact lt_of_lt_of_le (sq_pos_iff.mpr hi₀)
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i₀))

/-- Decomposition of `(bellmanOp P γ)⁻¹ *ᵥ b` into state-projected columns
`(bellmanOp P γ)⁻¹ *ᵥ (stateDiag i *ᵥ b)`. -/
theorem sum_stateDiag_mulVec (P : Matrix S S ℝ) (γ : ℝ) (b : S → ℝ) :
    ∑ i : S, (bellmanOp P γ)⁻¹ *ᵥ (stateDiag i *ᵥ b) = (bellmanOp P γ)⁻¹ *ᵥ b := by
  rw [← Matrix.mulVec_sum, sum_stateDiag_mulVec_self]

/-- Quadratic form of `GMat P γ 1 n` on `b` in terms of `d = (bellmanOp P γ)⁻¹ *ᵥ b`. -/
theorem b_dot_GMat_one (P : Matrix S S ℝ) (γ : ℝ) (n : ℕ) (b : S → ℝ) :
    b ⬝ᵥ (GMat P γ 1 n *ᵥ b) =
      γ ^ 2 * ∑ i : S,
        ((bellmanOp P γ)⁻¹ *ᵥ b) ⬝ᵥ (multinomialRowCov (P i) n *ᵥ ((bellmanOp P γ)⁻¹ *ᵥ b)) := by
  rw [GMat_def, GMatOfCov_def]
  have hsum : ∑ i : S, (1 : Matrix S S ℝ) i i • multinomialRowCov (P i) n =
      ∑ i : S, multinomialRowCov (P i) n := by
    refine Finset.sum_congr rfl fun i _ ↦ by simp
  rw [hsum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_transpose_mulVec, Matrix.sum_mulVec, dotProduct_sum]

/-- Quadratic form of `HMat P γ 1 n` on `b` in terms of `a_i` and `d`. -/
theorem b_dot_HMat_one (P : Matrix S S ℝ) (γ : ℝ) (n : ℕ) (b : S → ℝ) :
    b ⬝ᵥ (HMat P γ 1 n *ᵥ b) =
      2 * γ ^ 2 * ∑ i : S,
        ((bellmanOp P γ)⁻¹ *ᵥ (stateDiag i *ᵥ b)) ⬝ᵥ
          (multinomialRowCov (P i) n *ᵥ ((bellmanOp P γ)⁻¹ *ᵥ b)) := by
  rw [HMat_def, HMatOfCov_def]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.smul_mulVec, Matrix.add_mulVec,
    dotProduct_smul, dotProduct_add, smul_eq_mul]
  have ht1 : b ⬝ᵥ ((∑ i : S, ((bellmanOp P γ)⁻¹)ᵀ * multinomialRowCov (P i) n *
      (bellmanOp P γ)⁻¹ * stateDiag i) *ᵥ b) =
      ∑ i : S, ((bellmanOp P γ)⁻¹ *ᵥ (stateDiag i *ᵥ b)) ⬝ᵥ
        (multinomialRowCov (P i) n *ᵥ ((bellmanOp P γ)⁻¹ *ᵥ b)) := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      dotProduct_transpose_mulVec, ← Matrix.mulVec_mulVec]
    exact dotProduct_mulVec_comm_symm (isSymm_multinomialRowCov (P i) n) _ _
  have ht2 : b ⬝ᵥ ((∑ i : S, stateDiag i * ((bellmanOp P γ)⁻¹)ᵀ * multinomialRowCov (P i) n *
      (bellmanOp P γ)⁻¹) *ᵥ b) =
      ∑ i : S, ((bellmanOp P γ)⁻¹ *ᵥ (stateDiag i *ᵥ b)) ⬝ᵥ
        (multinomialRowCov (P i) n *ᵥ ((bellmanOp P γ)⁻¹ *ᵥ b)) := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hs1 : (stateDiag i : Matrix S S ℝ)ᵀ = stateDiag i := (isSymm_stateDiag i).eq
    conv_lhs => rhs; lhs; rw [← hs1]
    rw [dotProduct_transpose_mulVec, dotProduct_transpose_mulVec]
  rw [ht1, ht2]
  ring

/-- Symmetry of `GMat P γ 1 n`. -/
theorem isSymm_GMat_one (P : Matrix S S ℝ) (γ : ℝ) (n : ℕ) : (GMat P γ 1 n).IsSymm := by
  rw [GMat_def, GMatOfCov_def]
  refine Matrix.IsSymm.smul ?_ _
  have hsum : (∑ k : S, (1 : Matrix S S ℝ) k k • multinomialRowCov (P k) n).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [(isSymm_multinomialRowCov (P k) n).eq]
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hsum.eq, Matrix.mul_assoc]

/-- Symmetry of `HMat P γ 1 n`. -/
theorem isSymm_HMat_one (P : Matrix S S ℝ) (γ : ℝ) (n : ℕ) : (HMat P γ 1 n).IsSymm := by
  rw [HMat_def, HMatOfCov_def]
  refine Matrix.IsSymm.smul ?_ _
  simp only [Matrix.mul_one, Matrix.one_mul]
  have htr : (∑ i : S, ((bellmanOp P γ)⁻¹)ᵀ * multinomialRowCov (P i) n *
      (bellmanOp P γ)⁻¹ * stateDiag i)ᵀ =
      ∑ i : S, stateDiag i * ((bellmanOp P γ)⁻¹)ᵀ * multinomialRowCov (P i) n *
        (bellmanOp P γ)⁻¹ := by
    rw [Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
      (isSymm_stateDiag i).eq, (isSymm_multinomialRowCov (P i) n).eq, Matrix.mul_assoc]
  rw [Matrix.IsSymm, Matrix.transpose_add, htr]
  have htr2 : (∑ i : S, stateDiag i * ((bellmanOp P γ)⁻¹)ᵀ * multinomialRowCov (P i) n *
      (bellmanOp P γ)⁻¹)ᵀ =
      ∑ i : S, ((bellmanOp P γ)⁻¹)ᵀ * multinomialRowCov (P i) n *
        (bellmanOp P γ)⁻¹ * stateDiag i := by
    rw [← htr, Matrix.transpose_transpose]
  rw [htr2, add_comm]

/-- Positive semidefiniteness of `GMat P γ 1 n` for any row-stochastic matrix `P`. -/
theorem posSemidef_GMat_one {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (γ : ℝ) (n : ℕ) :
    (GMat P γ 1 n).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_GMat_one P γ n)) fun x ↦ ?_
  rw [star_trivial, b_dot_GMat_one]
  refine mul_nonneg (sq_nonneg γ) (Finset.sum_nonneg fun i _ ↦ ?_)
  have hB := posSemidef_multinomialRowCov (hP.nonneg i) (hP.row_sum i) n
  simpa using hB.dotProduct_mulVec_nonneg ((bellmanOp P γ)⁻¹ *ᵥ x)

private lemma one_add_GMat_add_HMat_quad_eq (P : Matrix S S ℝ) (γ : ℝ) (n : ℕ) (x : S → ℝ) :
    x ⬝ᵥ ((1 + GMat P γ 1 n + HMat P γ 1 n) *ᵥ x) =
      (∑ i : S, x i ^ 2) +
        γ ^ 2 * ∑ i : S,
          (((bellmanOp P γ)⁻¹ *ᵥ (stateDiag i *ᵥ x) + (bellmanOp P γ)⁻¹ *ᵥ x) ⬝ᵥ
              (multinomialRowCov (P i) n *ᵥ
                ((bellmanOp P γ)⁻¹ *ᵥ (stateDiag i *ᵥ x) + (bellmanOp P γ)⁻¹ *ᵥ x)) -
            ((bellmanOp P γ)⁻¹ *ᵥ (stateDiag i *ᵥ x)) ⬝ᵥ
              (multinomialRowCov (P i) n *ᵥ ((bellmanOp P γ)⁻¹ *ᵥ (stateDiag i *ᵥ x)))) := by
  set d := (bellmanOp P γ)⁻¹ *ᵥ x
  let a : S → S → ℝ := fun i ↦ (bellmanOp P γ)⁻¹ *ᵥ (stateDiag i *ᵥ x)
  rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_add, b_dot_GMat_one, b_dot_HMat_one]
  have hx2 : x ⬝ᵥ x = ∑ i : S, x i ^ 2 := by simp [dotProduct, sq]
  have hsplit : ∀ i : S,
      d ⬝ᵥ (multinomialRowCov (P i) n *ᵥ d) +
        2 * ((a i) ⬝ᵥ (multinomialRowCov (P i) n *ᵥ d)) =
        (a i + d) ⬝ᵥ (multinomialRowCov (P i) n *ᵥ (a i + d)) -
          (a i) ⬝ᵥ (multinomialRowCov (P i) n *ᵥ (a i)) := fun i ↦ by
    have hcomm : d ⬝ᵥ (multinomialRowCov (P i) n *ᵥ a i) =
        (a i) ⬝ᵥ (multinomialRowCov (P i) n *ᵥ d) :=
      dotProduct_mulVec_comm_symm (isSymm_multinomialRowCov (P i) n) d (a i)
    simp only [add_dotProduct, Matrix.mulVec_add, dotProduct_add]
    rw [hcomm]; ring
  rw [hx2, add_assoc]
  congr 1
  have hcomb : γ ^ 2 * ∑ i : S, d ⬝ᵥ (multinomialRowCov (P i) n *ᵥ d) +
      2 * γ ^ 2 * ∑ i : S, (a i) ⬝ᵥ (multinomialRowCov (P i) n *ᵥ d) =
      γ ^ 2 * ∑ i : S, (d ⬝ᵥ (multinomialRowCov (P i) n *ᵥ d) +
        2 * ((a i) ⬝ᵥ (multinomialRowCov (P i) n *ᵥ d))) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  rw [hcomb]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ hsplit i

end QuadraticForms

/-! ### 2. Entrywise Resolvent Bounds and `ℓ₂` Column-Sum Bounds -/

section NormsAndEntries

variable {S : Type*} [Fintype S]

/-- Maximum entry `p_M = max_{i,j} P i j` of a matrix on a nonempty finite state space. -/
def maxTransEntry [Nonempty S] (P : Matrix S S ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun ij : S × S ↦ P ij.1 ij.2)

/-- Definitional formula for `maxTransEntry`. -/
lemma maxTransEntry_def [Nonempty S] (P : Matrix S S ℝ) :
    maxTransEntry P = Finset.univ.sup' Finset.univ_nonempty (fun ij : S × S ↦ P ij.1 ij.2) :=
  (rfl)

/-- Every entry `P i j` is bounded above by `maxTransEntry P`. -/
theorem le_maxTransEntry [Nonempty S] (P : Matrix S S ℝ) (i j : S) :
    P i j ≤ maxTransEntry P :=
  Finset.le_sup' (fun ij : S × S ↦ P ij.1 ij.2) (Finset.mem_univ (i, j))

/-- For a row-stochastic matrix `P`, `0 ≤ maxTransEntry P`. -/
theorem maxTransEntry_nonneg [Nonempty S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    0 ≤ maxTransEntry P := by
  obtain ⟨i₀⟩ := ‹Nonempty S›
  exact (hP.nonneg i₀ i₀).trans (le_maxTransEntry P i₀ i₀)

/-- For a row-stochastic matrix `P`, `maxTransEntry P ≤ 1`. -/
theorem maxTransEntry_le_one [Nonempty S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    maxTransEntry P ≤ 1 := by
  rw [maxTransEntry_def, Finset.sup'_le_iff]
  intro ij _
  calc
    P ij.1 ij.2 ≤ ∑ k : S, P ij.1 k :=
      Finset.single_le_sum (fun k _ ↦ hP.nonneg ij.1 k) (Finset.mem_univ ij.2)
    _ = 1 := hP.row_sum ij.1

/-- Maximum absolute reward `b_M = max_s |b s|` on a nonempty finite state space. -/
def maxAbsReward [Nonempty S] (b : S → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun s : S ↦ |b s|)

/-- Definitional formula for `maxAbsReward`. -/
lemma maxAbsReward_def [Nonempty S] (b : S → ℝ) :
    maxAbsReward b = Finset.univ.sup' Finset.univ_nonempty (fun s : S ↦ |b s|) := (rfl)

/-- Every entry `|b s|` is bounded above by `maxAbsReward b`. -/
theorem abs_le_maxAbsReward [Nonempty S] (b : S → ℝ) (s : S) :
    |b s| ≤ maxAbsReward b :=
  Finset.le_sup' (fun t : S ↦ |b t|) (Finset.mem_univ s)

/-- `maxAbsReward b` is nonnegative. -/
theorem maxAbsReward_nonneg [Nonempty S] (b : S → ℝ) : 0 ≤ maxAbsReward b := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  exact (abs_nonneg (b s₀)).trans (abs_le_maxAbsReward b s₀)

/-- Squared `ℓ₂` norm `∑ s, b s ^ 2` on a finite state space. -/
def l2NormSq (b : S → ℝ) : ℝ := ∑ s : S, b s ^ 2

/-- Definitional formula for `l2NormSq`. -/
lemma l2NormSq_def (b : S → ℝ) : l2NormSq b = ∑ s : S, b s ^ 2 := (rfl)

/-- `l2NormSq b` is nonnegative. -/
theorem l2NormSq_nonneg (b : S → ℝ) : 0 ≤ l2NormSq b :=
  Finset.sum_nonneg fun s _ ↦ sq_nonneg (b s)

/-- `l2NormSq b` is strictly positive whenever `b ≠ 0`. -/
theorem l2NormSq_pos {b : S → ℝ} (hb : b ≠ 0) : 0 < l2NormSq b := by
  have hex : ∃ s : S, b s ≠ 0 := by
    by_contra hall; push Not at hall; exact hb (funext hall)
  obtain ⟨s₀, hs₀⟩ := hex
  exact lt_of_lt_of_le (sq_pos_iff.mpr hs₀)
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (b j)) (Finset.mem_univ s₀))

/-- Entrywise comparison `maxAbsReward b ^ 2 ≤ l2NormSq b`. -/
theorem sq_maxAbsReward_le_l2NormSq [Nonempty S] (b : S → ℝ) :
    maxAbsReward b ^ 2 ≤ l2NormSq b := by
  obtain ⟨s₀, _, hs₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun s : S ↦ |b s|)
  rw [maxAbsReward_def, hs₀, sq_abs, l2NormSq_def]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (b j)) (Finset.mem_univ s₀)

end NormsAndEntries

section ResolventEntryBounds

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Entrywise upper and lower bounds for `(I - γ P)⁻¹ b` in terms of `min_s b s` and
`max_s b s`. -/
theorem bellmanOp_inv_mulVec_bounds [Nonempty S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (b : S → ℝ) :
    let b_m := Finset.univ.inf' Finset.univ_nonempty b
    let b_M := Finset.univ.sup' Finset.univ_nonempty b
    ∀ i : S, b i + (γ / (1 - γ)) * b_m ≤ ((bellmanOp P γ)⁻¹ *ᵥ b) i ∧
      ((bellmanOp P γ)⁻¹ *ᵥ b) i ≤ b i + (γ / (1 - γ)) * b_M := by
  intro b_m b_M i
  set x := (bellmanOp P γ)⁻¹ *ᵥ b
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hAb : bellmanOp P γ *ᵥ x = b := by
    rw [Matrix.mulVec_mulVec, bellmanOp_mul_inv hP hγ₀ hγ₁, Matrix.one_mulVec]
  have hrow : x i - γ * (P *ᵥ x) i = b i := by
    have hi := congr_fun hAb i
    simpa [bellmanOp_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] using hi
  have hx_low : ∀ j : S, (1 - γ)⁻¹ * b_m ≤ x j := fun j ↦ by
    have h1 := bellmanOp_inv_mulVec_mono hP hγ₀ hγ₁
      (fun k ↦ Finset.inf'_le b (Finset.mem_univ k) : (fun _ ↦ b_m) ≤ b) j
    have hconst : ((bellmanOp P γ)⁻¹ *ᵥ fun _ ↦ b_m) j = (1 - γ)⁻¹ * b_m := by
      rw [show (fun _ : S ↦ b_m) = b_m • (1 : S → ℝ) from funext fun _ ↦ by simp,
        Matrix.mulVec_smul, bellmanOp_inv_mulVec_one hP hγ₀ hγ₁, Pi.smul_apply, Pi.smul_apply,
        Pi.one_apply, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
    linarith [h1, hconst]
  have hx_high : ∀ j : S, x j ≤ (1 - γ)⁻¹ * b_M := fun j ↦ by
    have h1 := bellmanOp_inv_mulVec_mono hP hγ₀ hγ₁
      (fun k ↦ Finset.le_sup' b (Finset.mem_univ k) : b ≤ fun _ ↦ b_M) j
    have hconst : ((bellmanOp P γ)⁻¹ *ᵥ fun _ ↦ b_M) j = (1 - γ)⁻¹ * b_M := by
      rw [show (fun _ : S ↦ b_M) = b_M • (1 : S → ℝ) from funext fun _ ↦ by simp,
        Matrix.mulVec_smul, bellmanOp_inv_mulVec_one hP hγ₀ hγ₁, Pi.smul_apply, Pi.smul_apply,
        Pi.one_apply, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
    linarith [h1, hconst]
  have hP_low : (1 - γ)⁻¹ * b_m ≤ (P *ᵥ x) i := by
    calc
      (1 - γ)⁻¹ * b_m = ∑ j : S, P i j * ((1 - γ)⁻¹ * b_m) := by
        rw [← Finset.sum_mul, hP.row_sum i, one_mul]
      _ ≤ ∑ j : S, P i j * x j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hx_low j) (hP.nonneg i j)
  have hP_high : (P *ᵥ x) i ≤ (1 - γ)⁻¹ * b_M := by
    calc
      ∑ j : S, P i j * x j ≤ ∑ j : S, P i j * ((1 - γ)⁻¹ * b_M) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hx_high j) (hP.nonneg i j)
      _ = (1 - γ)⁻¹ * b_M := by rw [← Finset.sum_mul, hP.row_sum i, one_mul]
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hP_low hγ₀
    rw [show γ * ((1 - γ)⁻¹ * b_m) = (γ / (1 - γ)) * b_m by ring] at hmul
    linarith
  · have hmul := mul_le_mul_of_nonneg_left hP_high hγ₀
    rw [show γ * ((1 - γ)⁻¹ * b_M) = (γ / (1 - γ)) * b_M by ring] at hmul
    linarith

omit [DecidableEq S] in
/-- Entrywise absolute comparison `|Q *ᵥ v| ≤ Q *ᵥ |v|` for any entrywise nonnegative matrix `Q`. -/
theorem abs_mulVec_le_of_nonneg {Q : Matrix S S ℝ} (hQ : ∀ i j, 0 ≤ Q i j) (v : S → ℝ) :
    ∀ i : S, |(Q *ᵥ v) i| ≤ (Q *ᵥ fun j ↦ |v j|) i := fun i ↦ by
  calc
    |∑ j : S, Q i j * v j| ≤ ∑ j : S, |Q i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : S, Q i j * |v j| :=
      Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hQ i j)]

/-- Entrywise absolute comparison `|(I - γ P)⁻¹ b| ≤ (I - γ P)⁻¹ |b|`. -/
theorem abs_bellmanOp_inv_mulVec_le {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (b : S → ℝ) :
    ∀ i : S, |((bellmanOp P γ)⁻¹ *ᵥ b) i| ≤ ((bellmanOp P γ)⁻¹ *ᵥ (fun s ↦ |b s|)) i :=
  abs_mulVec_le_of_nonneg (bellmanOp_inv_nonneg hP hγ₀ hγ₁) b

omit [DecidableEq S] in
/-- Closed-form identity for the `ℓ₂` norm squared of the envelope vector
`k s = (1 - γ)⁻¹ * ((1 - γ) * |b s| + γ * b_M)`. -/
theorem norm_k_sq_eq [Nonempty S] (γ : ℝ) (b : S → ℝ) :
    let b_M := maxAbsReward b
    let k : S → ℝ := fun s ↦ (1 - γ)⁻¹ * ((1 - γ) * |b s| + γ * b_M)
    ∑ s : S, k s ^ 2 = (1 - γ)⁻¹ ^ 2 *
      ((1 - γ) ^ 2 * ∑ s : S, b s ^ 2 + (Fintype.card S : ℝ) * γ ^ 2 * b_M ^ 2 +
        2 * γ * (1 - γ) * b_M * ∑ s : S, |b s|) := by
  intro b_M k
  have hterm : ∀ s : S, k s ^ 2 = (1 - γ)⁻¹ ^ 2 *
      ((1 - γ) ^ 2 * b s ^ 2 + γ ^ 2 * b_M ^ 2 + 2 * γ * (1 - γ) * b_M * |b s|) := fun s ↦ by
    simp only [k]
    rw [mul_pow, ← sq_abs (b s)]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum]
  ring

private lemma abs_bellmanOp_inv_mulVec_le_k [Nonempty S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (b : S → ℝ) (s : S) :
    ((bellmanOp P γ)⁻¹ *ᵥ (fun t ↦ |b t|)) s ≤
      (1 - γ)⁻¹ * ((1 - γ) * |b s| + γ * maxAbsReward b) := by
  have h1γ : (1 - γ : ℝ) ≠ 0 := (sub_pos.mpr hγ₁).ne'
  have hbd := (bellmanOp_inv_mulVec_bounds hP hγ₀ hγ₁ (fun t ↦ |b t|) s).2
  rw [show (1 - γ)⁻¹ * ((1 - γ) * |b s| + γ * maxAbsReward b) =
      |b s| + (γ / (1 - γ)) * maxAbsReward b by field_simp [h1γ]]
  exact hbd

/-- Squared `ℓ₂` bound `∑ s, ((I - γ P)⁻¹ b) s ^ 2 ≤ ∑ s, k s ^ 2`. -/
theorem sum_bellmanOp_inv_mulVec_sq_le [Nonempty S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (b : S → ℝ) :
    let b_M := maxAbsReward b
    let k : S → ℝ := fun s ↦ (1 - γ)⁻¹ * ((1 - γ) * |b s| + γ * b_M)
    ∑ s : S, ((bellmanOp P γ)⁻¹ *ᵥ b) s ^ 2 ≤ ∑ s : S, k s ^ 2 := by
  intro b_M k
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have h1 : |((bellmanOp P γ)⁻¹ *ᵥ b) s| ≤ k s :=
    (abs_bellmanOp_inv_mulVec_le hP hγ₀ hγ₁ b s).trans
      (abs_bellmanOp_inv_mulVec_le_k hP hγ₀ hγ₁ b s)
  have hkn : 0 ≤ k s := (abs_nonneg _).trans h1
  rw [← sq_abs (((bellmanOp P γ)⁻¹ *ᵥ b) s)]
  exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hkn]; exact h1)

/-- Euclidean `ℓ₂` bound `‖(I - γ P)⁻¹ b‖₂ ≤ ‖k‖₂`. -/
theorem coro_ineq_sol_l2 [Nonempty S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (b : S → ℝ) :
    let b_M := maxAbsReward b
    let k : S → ℝ := fun s ↦ (1 - γ)⁻¹ * ((1 - γ) * |b s| + γ * b_M)
    Real.sqrt (∑ s : S, ((bellmanOp P γ)⁻¹ *ᵥ b) s ^ 2) ≤ Real.sqrt (∑ s : S, k s ^ 2) :=
  Real.sqrt_le_sqrt (sum_bellmanOp_inv_mulVec_sq_le hP hγ₀ hγ₁ b)

/-- Column-squared `ℓ₂` sum bound `∑ i, ∑ s, ((I - γ P)⁻¹ diag(e_i) b) s ^ 2 ≤ ∑ s, k s ^ 2`. -/
theorem sum_stateDiag_bellmanOp_inv_sq_le [Nonempty S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (b : S → ℝ) :
    let b_M := maxAbsReward b
    let k : S → ℝ := fun s ↦ (1 - γ)⁻¹ * ((1 - γ) * |b s| + γ * b_M)
    ∑ i : S, ∑ s : S, ((bellmanOp P γ)⁻¹ *ᵥ (stateDiag i *ᵥ b)) s ^ 2 ≤ ∑ s : S, k s ^ 2 := by
  intro b_M k
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hrow : ∑ i : S, ((bellmanOp P γ)⁻¹ *ᵥ (stateDiag i *ᵥ b)) s ^ 2 =
      ∑ i : S, ((bellmanOp P γ)⁻¹ s i * |b i|) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [bellmanOp_inv_mulVec_stateDiag_mulVec, Pi.smul_apply, smul_eq_mul, mul_pow, mul_pow,
      sq_abs, mul_comm]
  have hsq : ∑ i : S, ((bellmanOp P γ)⁻¹ s i * |b i|) ^ 2 ≤
      (∑ i : S, (bellmanOp P γ)⁻¹ s i * |b i|) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦
      mul_nonneg (bellmanOp_inv_nonneg hP hγ₀ hγ₁ s i) (abs_nonneg (b i))
  have hle : ∑ i : S, (bellmanOp P γ)⁻¹ s i * |b i| ≤ k s :=
    abs_bellmanOp_inv_mulVec_le_k hP hγ₀ hγ₁ b s
  have hnn : 0 ≤ ∑ i : S, (bellmanOp P γ)⁻¹ s i * |b i| :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (bellmanOp_inv_nonneg hP hγ₀ hγ₁ s i) (abs_nonneg _)
  have hkn : 0 ≤ k s := hnn.trans hle
  rw [hrow]
  exact hsq.trans (sq_le_sq.mpr (by rw [abs_of_nonneg hnn, abs_of_nonneg hkn]; exact hle))

/-- Column `ℓ₂` sum bound `∑ i, ‖(I - γ P)⁻¹ diag(e_i) b‖₂ ≤ √|S| ‖k‖₂`. -/
theorem sum_sqrt_stateDiag_bellmanOp_inv_le [Nonempty S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (b : S → ℝ) :
    let b_M := maxAbsReward b
    let k : S → ℝ := fun s ↦ (1 - γ)⁻¹ * ((1 - γ) * |b s| + γ * b_M)
    ∑ i : S, Real.sqrt (∑ s : S, ((bellmanOp P γ)⁻¹ *ᵥ (stateDiag i *ᵥ b)) s ^ 2) ≤
      Real.sqrt (Fintype.card S) * Real.sqrt (∑ s : S, k s ^ 2) := by
  intro b_M k
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset S) (fun _ ↦ (1 : ℝ))
    (fun i ↦ Real.sqrt (∑ s : S, ((bellmanOp P γ)⁻¹ *ᵥ (stateDiag i *ᵥ b)) s ^ 2))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  have hsq : ∑ i : S, (Real.sqrt (∑ s : S, ((bellmanOp P γ)⁻¹ *ᵥ (stateDiag i *ᵥ b)) s ^ 2)) ^ 2 =
      ∑ i : S, ∑ s : S, ((bellmanOp P γ)⁻¹ *ᵥ (stateDiag i *ᵥ b)) s ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦
      Real.sq_sqrt (Finset.sum_nonneg fun s _ ↦ sq_nonneg _)
  rw [hsq] at hcs
  have hle : (∑ i : S, Real.sqrt (∑ s : S, ((bellmanOp P γ)⁻¹ *ᵥ (stateDiag i *ᵥ b)) s ^ 2)) ^ 2 ≤
      (Fintype.card S : ℝ) * ∑ s : S, k s ^ 2 :=
    hcs.trans (mul_le_mul_of_nonneg_left (sum_stateDiag_bellmanOp_inv_sq_le hP hγ₀ hγ₁ b)
      (Nat.cast_nonneg _))
  have hsqrt := Real.sqrt_le_sqrt hle
  rw [Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ Real.sqrt_nonneg _),
    Real.sqrt_mul (Nat.cast_nonneg _)] at hsqrt
  exact hsqrt

end ResolventEntryBounds

/-! ### 3. Spread-Dependent Upper Bound -/

section TheoremUpperBd

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Entry-maximum upper bound for the multinomial row covariance quadratic form. -/
theorem dotProduct_multinomialRowCov_mulVec_le_maxEntry [Nonempty S] (P : Matrix S S ℝ)
    (i : S) (n : ℕ) (v : S → ℝ) :
    v ⬝ᵥ (multinomialRowCov (P i) n *ᵥ v) ≤ (maxTransEntry P / (n : ℝ)) * ∑ j : S, v j ^ 2 := by
  rw [dotProduct_multinomialRowCov_mulVec, div_eq_mul_inv, mul_comm (maxTransEntry P), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsum : ∑ j : S, P i j * v j ^ 2 ≤ maxTransEntry P * ∑ j : S, v j ^ 2 := by
    calc
      ∑ j : S, P i j * v j ^ 2 ≤ ∑ j : S, maxTransEntry P * v j ^ 2 :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (le_maxTransEntry P i j) (sq_nonneg _)
      _ = maxTransEntry P * ∑ j : S, v j ^ 2 := by rw [← Finset.mul_sum]
  linarith [sq_nonneg (∑ j : S, P i j * v j)]

private lemma bellmanOp_inv_entry_le_of_maxTransEntry [Nonempty S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (j i : S) :
    (bellmanOp P γ)⁻¹ j i ≤
      (if j = i then 1 else 0) + maxTransEntry P * γ / (1 - γ) := by
  have hid : (bellmanOp P γ)⁻¹ = 1 + γ • ((bellmanOp P γ)⁻¹ * P) := by
    have hmul : (bellmanOp P γ)⁻¹ * bellmanOp P γ = 1 := bellmanOp_inv_mul hP hγ₀ hγ₁
    conv_lhs at hmul => rhs; rw [bellmanOp_def]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul] at hmul
    exact eq_add_of_sub_eq hmul
  have hent := congr_fun (congr_fun hid j) i
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply] at hent
  rw [hent]
  refine add_le_add le_rfl ?_
  calc
    γ * ∑ k : S, (bellmanOp P γ)⁻¹ j k * P k i
        ≤ γ * ∑ k : S, (bellmanOp P γ)⁻¹ j k * maxTransEntry P :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (le_maxTransEntry P k i)
              (bellmanOp_inv_nonneg hP hγ₀ hγ₁ j k)) hγ₀
    _ = γ * ((∑ k : S, (bellmanOp P γ)⁻¹ j k) * maxTransEntry P) := by rw [← Finset.sum_mul]
    _ = maxTransEntry P * γ / (1 - γ) := by
        rw [sum_bellmanOp_inv_row hP hγ₀ hγ₁ j, div_eq_mul_inv]; ring

/-- Positive definiteness of `1 + GMat P γ 1 n + HMat P γ 1 n` under the spread-dependent
step-size hypothesis of Theorem 2.2 (`thm: upper bd`). -/
theorem one_add_GMat_add_HMat_posDef_of_theorem_upper_bd_sharp [Nonempty S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {n : ℕ} (hn : 0 < n)
    {b : S → ℝ} (hb : b ≠ 0)
    (hbound : (maxTransEntry P / (n : ℝ)) * (γ ^ 2 / (1 - γ) ^ 2) *
      ((1 - γ) + γ * (Real.sqrt (Fintype.card S) * maxAbsReward b /
        Real.sqrt (∑ s : S, b s ^ 2))) ^ 2 ≤ 1 / 2) :
    (1 + GMat P γ 1 n + HMat P γ 1 n).PosDef := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hpM_nn : 0 ≤ maxTransEntry P := maxTransEntry_nonneg hP
  have hpM_le : maxTransEntry P ≤ 1 := maxTransEntry_le_one hP
  have hL2_pos : 0 < Real.sqrt (∑ s : S, b s ^ 2) := Real.sqrt_pos.mpr (sum_sq_pos_of_ne_zero hb)
  have hspread :
      1 ≤ Real.sqrt (Fintype.card S) * maxAbsReward b / Real.sqrt (∑ s : S, b s ^ 2) := by
    rw [one_le_div hL2_pos]
    calc
      Real.sqrt (∑ s : S, b s ^ 2) ≤ Real.sqrt ((Fintype.card S : ℝ) * maxAbsReward b ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        calc
          ∑ s : S, b s ^ 2 ≤ ∑ _s : S, maxAbsReward b ^ 2 :=
            Finset.sum_le_sum fun s _ ↦ by
              rw [← sq_abs (b s)]; exact sq_le_sq.mpr (by
                rw [abs_abs, abs_of_nonneg (maxAbsReward_nonneg b)]; exact abs_le_maxAbsReward b s)
          _ = (Fintype.card S : ℝ) * maxAbsReward b ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = Real.sqrt (Fintype.card S) * maxAbsReward b := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (maxAbsReward_nonneg b)]
  have hfactor : 1 ≤ (1 - γ) + γ * (Real.sqrt (Fintype.card S) * maxAbsReward b /
      Real.sqrt (∑ s : S, b s ^ 2)) := by
    nlinarith
  have hr_half : (maxTransEntry P / (n : ℝ)) * (γ ^ 2 / (1 - γ) ^ 2) ≤ 1 / 2 := by
    have hsq1 : (1 : ℝ) ≤ ((1 - γ) + γ * (Real.sqrt (Fintype.card S) * maxAbsReward b /
        Real.sqrt (∑ s : S, b s ^ 2))) ^ 2 := by nlinarith
    have hmul : (maxTransEntry P / (n : ℝ)) * (γ ^ 2 / (1 - γ) ^ 2) ≤
        (maxTransEntry P / (n : ℝ)) * (γ ^ 2 / (1 - γ) ^ 2) *
          ((1 - γ) + γ * (Real.sqrt (Fintype.card S) * maxAbsReward b /
            Real.sqrt (∑ s : S, b s ^ 2))) ^ 2 :=
      le_mul_of_one_le_right (by positivity) hsq1
    exact hmul.trans hbound
  have hcol_lt : ∀ i : S,
      γ ^ 2 * ((fun j ↦ (bellmanOp P γ)⁻¹ j i) ⬝ᵥ
        (multinomialRowCov (P i) n *ᵥ fun j ↦ (bellmanOp P γ)⁻¹ j i)) < 1 := fun i ↦ by
    set c : S → ℝ := fun j ↦ (bellmanOp P γ)⁻¹ j i
    set u := maxTransEntry P * γ / (1 - γ)
    have hdiag : c i ≤ 1 + u := by
      simpa [c, u] using bellmanOp_inv_entry_le_of_maxTransEntry hP hγ₀ hγ₁ i i
    have hoff : ∀ j : S, j ≠ i → c j ≤ u := fun j hji ↦ by
      simpa [c, u, hji] using bellmanOp_inv_entry_le_of_maxTransEntry hP hγ₀ hγ₁ j i
    have hc_nn : ∀ j : S, 0 ≤ c j := fun j ↦ bellmanOp_inv_nonneg hP hγ₀ hγ₁ j i
    have hu_nn : 0 ≤ u := by positivity
    have hsum_c : ∑ j : S, P i j * c j ^ 2 ≤ maxTransEntry P * (1 + u) ^ 2 + u ^ 2 := by
      have hsplit : ∑ j : S, P i j * c j ^ 2 =
          P i i * c i ^ 2 + ∑ j ∈ Finset.univ.erase i, P i j * c j ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ P i j * c j ^ 2) (Finset.mem_univ i)]
      have hterm1 : P i i * c i ^ 2 ≤ maxTransEntry P * (1 + u) ^ 2 :=
        mul_le_mul (le_maxTransEntry P i i)
          (sq_le_sq.mpr (by rw [abs_of_nonneg (hc_nn i), abs_of_nonneg (by linarith)]; exact hdiag))
          (sq_nonneg _) hpM_nn
      have hterm2 : ∑ j ∈ Finset.univ.erase i, P i j * c j ^ 2 ≤ u ^ 2 := by
        calc
          ∑ j ∈ Finset.univ.erase i, P i j * c j ^ 2
              ≤ ∑ j ∈ Finset.univ.erase i, P i j * u ^ 2 :=
                Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
                  (sq_le_sq.mpr (by rw [abs_of_nonneg (hc_nn j), abs_of_nonneg hu_nn]
                                    exact hoff j (Finset.ne_of_mem_erase hj))) (hP.nonneg i j)
          _ = (∑ j ∈ Finset.univ.erase i, P i j) * u ^ 2 := by rw [← Finset.sum_mul]
          _ ≤ (∑ j : S, P i j) * u ^ 2 :=
              mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.erase_subset i Finset.univ) fun j _ _ ↦ hP.nonneg i j) (sq_nonneg _)
          _ = u ^ 2 := by rw [hP.row_sum i, one_mul]
      linarith
    have hquad_c : c ⬝ᵥ (multinomialRowCov (P i) n *ᵥ c) ≤
        (n : ℝ)⁻¹ * (maxTransEntry P * (1 + u) ^ 2 + u ^ 2) := by
      rw [dotProduct_multinomialRowCov_mulVec]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [sq_nonneg (∑ j : S, P i j * c j)]
    have hpoly : γ ^ 2 * ((n : ℝ)⁻¹ * (maxTransEntry P * (1 + u) ^ 2 + u ^ 2)) =
        (maxTransEntry P / (n : ℝ)) * (γ ^ 2 / (1 - γ) ^ 2) *
          ((1 - γ + maxTransEntry P * γ) ^ 2 + maxTransEntry P * γ ^ 2) := by
      simp only [u]; field_simp [hn_pos.ne', h1γ.ne']
    have hlt2 : (1 - γ + maxTransEntry P * γ) ^ 2 + maxTransEntry P * γ ^ 2 < 2 := by
      have h1 : 0 ≤ 1 - γ + maxTransEntry P * γ := by positivity
      have h2 : 1 - γ + maxTransEntry P * γ ≤ 1 := by nlinarith
      have hsq : (1 - γ + maxTransEntry P * γ) ^ 2 ≤ 1 := by nlinarith
      have hγ2 : maxTransEntry P * γ ^ 2 < 1 := by
        have hγ_lt : γ ^ 2 < 1 := by nlinarith
        nlinarith
      linarith
    have hprod_lt : (maxTransEntry P / (n : ℝ)) * (γ ^ 2 / (1 - γ) ^ 2) *
        ((1 - γ + maxTransEntry P * γ) ^ 2 + maxTransEntry P * γ ^ 2) < 1 := by
      have hpoly_nn : 0 ≤ (1 - γ + maxTransEntry P * γ) ^ 2 + maxTransEntry P * γ ^ 2 := by
        positivity
      calc
        (maxTransEntry P / (n : ℝ)) * (γ ^ 2 / (1 - γ) ^ 2) *
            ((1 - γ + maxTransEntry P * γ) ^ 2 + maxTransEntry P * γ ^ 2)
            ≤ (1 / 2 : ℝ) * ((1 - γ + maxTransEntry P * γ) ^ 2 + maxTransEntry P * γ ^ 2) :=
              mul_le_mul_of_nonneg_right hr_half hpoly_nn
        _ < (1 / 2 : ℝ) * 2 := mul_lt_mul_of_pos_left hlt2 (by norm_num)
        _ = 1 := by ring
    exact (mul_le_mul_of_nonneg_left hquad_c (sq_nonneg γ)).trans_lt (by rwa [hpoly])
  have hsymm : (1 + GMat P γ 1 n + HMat P γ 1 n).IsSymm :=
    (Matrix.isSymm_one.add (isSymm_GMat_one P γ n)).add (isSymm_HMat_one P γ n)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun x hx ↦ ?_
  rw [star_trivial, one_add_GMat_add_HMat_quad_eq]
  set d := (bellmanOp P γ)⁻¹ *ᵥ x
  let a : S → S → ℝ := fun i ↦ (bellmanOp P γ)⁻¹ *ᵥ (stateDiag i *ᵥ x)
  have hB_nn : ∀ i : S, 0 ≤ (a i + d) ⬝ᵥ (multinomialRowCov (P i) n *ᵥ (a i + d)) := fun i ↦ by
    have hB := posSemidef_multinomialRowCov (hP.nonneg i) (hP.row_sum i) n
    simpa using hB.dotProduct_mulVec_nonneg (a i + d)
  have hcol_term : ∀ i : S,
      γ ^ 2 * ((a i) ⬝ᵥ (multinomialRowCov (P i) n *ᵥ (a i))) =
        x i ^ 2 * (γ ^ 2 * ((fun j ↦ (bellmanOp P γ)⁻¹ j i) ⬝ᵥ
          (multinomialRowCov (P i) n *ᵥ fun j ↦ (bellmanOp P γ)⁻¹ j i))) := fun i ↦ by
    simp only [a, bellmanOp_inv_mulVec_stateDiag_mulVec, Matrix.mulVec_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring
  have hpos_sum : 0 < ∑ i : S, x i ^ 2 *
      (1 - γ ^ 2 * ((fun j ↦ (bellmanOp P γ)⁻¹ j i) ⬝ᵥ
        (multinomialRowCov (P i) n *ᵥ fun j ↦ (bellmanOp P γ)⁻¹ j i))) := by
    have hex : ∃ i : S, x i ≠ 0 := by
      by_contra hall; push Not at hall; exact hx (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hterm_pos : 0 < x i₀ ^ 2 *
        (1 - γ ^ 2 * ((fun j ↦ (bellmanOp P γ)⁻¹ j i₀) ⬝ᵥ
          (multinomialRowCov (P i₀) n *ᵥ fun j ↦ (bellmanOp P γ)⁻¹ j i₀))) :=
      mul_pos (sq_pos_iff.mpr hi₀) (sub_pos.mpr (hcol_lt i₀))
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum (fun i _ ↦
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hcol_lt i).le)) (Finset.mem_univ i₀))
  have hrew : ∑ i : S, x i ^ 2 *
      (1 - γ ^ 2 * ((fun j ↦ (bellmanOp P γ)⁻¹ j i) ⬝ᵥ
        (multinomialRowCov (P i) n *ᵥ fun j ↦ (bellmanOp P γ)⁻¹ j i))) =
      (∑ i : S, x i ^ 2) - γ ^ 2 * ∑ i : S, (a i) ⬝ᵥ (multinomialRowCov (P i) n *ᵥ (a i)) := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, ← hcol_term, ← Finset.mul_sum]
  have hnn_ad : 0 ≤ γ ^ 2 * ∑ i : S, (a i + d) ⬝ᵥ (multinomialRowCov (P i) n *ᵥ (a i + d)) :=
    mul_nonneg (sq_nonneg γ) (Finset.sum_nonneg fun i _ ↦ hB_nn i)
  rw [Finset.sum_sub_distrib, mul_sub]
  linarith

private lemma epsApprox_one_le_of_sa_bound {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (γ : ℝ) (n : ℕ) {b : S → ℝ} (hb : b ≠ 0) {covB : Matrix S S ℝ}
    (htrace : 0 ≤ (covB * (1 + GMat P γ 1 n + HMat P γ 1 n)).trace) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ_half : β ≤ 1 / 2)
    (hSa : γ ^ 2 * ∑ i : S, ((bellmanOp P γ)⁻¹ *ᵥ (stateDiag i *ᵥ b)) ⬝ᵥ
      (multinomialRowCov (P i) n *ᵥ ((bellmanOp P γ)⁻¹ *ᵥ (stateDiag i *ᵥ b))) ≤
      β * ∑ i : S, b i ^ 2) :
    epsApprox P b γ 1 covB n ≤ 1 + β := by
  set d := (bellmanOp P γ)⁻¹ *ᵥ b
  let a : S → S → ℝ := fun i ↦ (bellmanOp P γ)⁻¹ *ᵥ (stateDiag i *ᵥ b)
  set B2 : ℝ := ∑ i : S, b i ^ 2
  set Sa : ℝ := γ ^ 2 * ∑ i : S, (a i) ⬝ᵥ (multinomialRowCov (P i) n *ᵥ (a i))
  set Sd : ℝ := γ ^ 2 * ∑ i : S, d ⬝ᵥ (multinomialRowCov (P i) n *ᵥ d)
  set Sad : ℝ := γ ^ 2 * ∑ i : S, (a i + d) ⬝ᵥ (multinomialRowCov (P i) n *ᵥ (a i + d))
  have hB2_pos : 0 < B2 := sum_sq_pos_of_ne_zero hb
  have hSd_nn : 0 ≤ Sd := mul_nonneg (sq_nonneg γ) (Finset.sum_nonneg fun i _ ↦ by
    have hB := posSemidef_multinomialRowCov (hP.nonneg i) (hP.row_sum i) n
    simpa using hB.dotProduct_mulVec_nonneg d)
  have hSad_nn : 0 ≤ Sad := mul_nonneg (sq_nonneg γ) (Finset.sum_nonneg fun i _ ↦ by
    have hB := posSemidef_multinomialRowCov (hP.nonneg i) (hP.row_sum i) n
    simpa using hB.dotProduct_mulVec_nonneg (a i + d))
  have hSa_nn : 0 ≤ Sa := mul_nonneg (sq_nonneg γ) (Finset.sum_nonneg fun i _ ↦ by
    have hB := posSemidef_multinomialRowCov (hP.nonneg i) (hP.row_sum i) n
    simpa using hB.dotProduct_mulVec_nonneg (a i))
  have hb2 : b ⬝ᵥ b = B2 := by simp [B2, dotProduct, sq]
  have hquad : b ⬝ᵥ ((1 + GMat P γ 1 n + HMat P γ 1 n) *ᵥ b) = B2 + Sad - Sa := by
    rw [one_add_GMat_add_HMat_quad_eq]
    dsimp only [B2, Sad, Sa]
    simp only [Finset.sum_sub_distrib, mul_sub]; ring
  have hH_eq : b ⬝ᵥ (HMat P γ 1 n *ᵥ b) = Sad - Sa - Sd := by
    have hG_eq : b ⬝ᵥ (GMat P γ 1 n *ᵥ b) = Sd := b_dot_GMat_one P γ n b
    have h1GH : b ⬝ᵥ ((1 + GMat P γ 1 n + HMat P γ 1 n) *ᵥ b) =
        B2 + b ⬝ᵥ (GMat P γ 1 n *ᵥ b) + b ⬝ᵥ (HMat P γ 1 n *ᵥ b) := by
      rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_add, hb2]
    linarith
  set num := b ⬝ᵥ ((1 + (1 / 2 : ℝ) • HMat P γ 1 n) *ᵥ b)
  set den := b ⬝ᵥ ((1 + GMat P γ 1 n + HMat P γ 1 n) *ᵥ b) +
    (covB * (1 + GMat P γ 1 n + HMat P γ 1 n)).trace
  have hnum_eq : num = B2 + (1 / 2 : ℝ) * (Sad - Sa - Sd) := by
    simp only [num, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hb2, hH_eq]
  have hden_eq : den = B2 + Sad - Sa + (covB * (1 + GMat P γ 1 n + HMat P γ 1 n)).trace := by
    simp only [den, hquad]
  have hdiff_le : num - den ≤ (β / 2) * B2 := by linarith
  have hden_low : (1 - β) * B2 ≤ den := by linarith
  have hden_pos : 0 < (1 - β) * B2 := mul_pos (by linarith) hB2_pos
  have hden_real_pos : 0 < den := lt_of_lt_of_le hden_pos hden_low
  rw [epsApprox_def]
  change num / den ≤ 1 + β
  have hdiv : num / den = 1 + (num - den) / den := by field_simp [hden_real_pos.ne']; ring
  rw [hdiv]
  refine add_le_add_right ?_ 1
  calc
    (num - den) / den ≤ ((β / 2) * B2) / den :=
      div_le_div_of_nonneg_right hdiff_le hden_real_pos.le
    _ ≤ ((β / 2) * B2) / ((1 - β) * B2) :=
      div_le_div_of_nonneg_left (mul_nonneg (div_nonneg hβ₀ (by norm_num)) hB2_pos.le)
        hden_pos hden_low
    _ = (β / 2) / (1 - β) := by field_simp [hB2_pos.ne']
    _ ≤ (β / 2) / (1 / 2 : ℝ) :=
      div_le_div_of_nonneg_left (div_nonneg hβ₀ (by norm_num)) (by norm_num) (by linarith)
    _ = β := by ring

/-- Spread-dependent upper bound of Theorem 2.2 (`thm: upper bd`) on `ε^⋆`: if `bound ≤ 1 / 2`,
then `ε^⋆ ≤ 1 + bound`. -/
theorem epsApprox_le_of_theorem_upper_bd_sharp [Nonempty S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {n : ℕ} (hn : 0 < n)
    {b : S → ℝ} (hb : b ≠ 0) {covB : Matrix S S ℝ} (hcov : covB.PosSemidef)
    (hbound : (maxTransEntry P / (n : ℝ)) * (γ ^ 2 / (1 - γ) ^ 2) *
      ((1 - γ) + γ * (Real.sqrt (Fintype.card S) * maxAbsReward b /
        Real.sqrt (∑ s : S, b s ^ 2))) ^ 2 ≤ 1 / 2) :
    epsApprox P b γ 1 covB n ≤
      1 + (maxTransEntry P / (n : ℝ)) * (γ ^ 2 / (1 - γ) ^ 2) *
        ((1 - γ) + γ * (Real.sqrt (Fintype.card S) * maxAbsReward b /
          Real.sqrt (∑ s : S, b s ^ 2))) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hpM_nn : 0 ≤ maxTransEntry P := maxTransEntry_nonneg hP
  have hpd := one_add_GMat_add_HMat_posDef_of_theorem_upper_bd_sharp hP hγ₀ hγ₁ hn hb hbound
  have htrace := hcov.trace_mul_nonneg hpd.posSemidef
  set B2 : ℝ := ∑ s : S, b s ^ 2
  set L2 : ℝ := Real.sqrt B2
  have hB2_pos : 0 < B2 := sum_sq_pos_of_ne_zero hb
  have hL2_pos : 0 < L2 := Real.sqrt_pos.mpr hB2_pos
  have hL2_sq : L2 ^ 2 = B2 := Real.sq_sqrt hB2_pos.le
  set b_M := maxAbsReward b
  set k : S → ℝ := fun s ↦ (1 - γ)⁻¹ * ((1 - γ) * |b s| + γ * b_M)
  have hsum_abs : ∑ s : S, |b s| ≤ Real.sqrt (Fintype.card S) * L2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset S)
      (fun _ ↦ (1 : ℝ)) (fun s ↦ |b s|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      sq_abs] at hcs
    have hsqrt := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq (Finset.sum_nonneg fun s _ ↦ abs_nonneg (b s)),
      Real.sqrt_mul (Nat.cast_nonneg _)] at hsqrt
    exact hsqrt
  have hk_le : ∑ s : S, k s ^ 2 ≤
      (B2 / (1 - γ) ^ 2) * ((1 - γ) + γ * (Real.sqrt (Fintype.card S) * b_M / L2)) ^ 2 := by
    rw [norm_k_sq_eq γ b]
    have hinner : (1 - γ) ^ 2 * B2 + (Fintype.card S : ℝ) * γ ^ 2 * b_M ^ 2 +
        2 * γ * (1 - γ) * b_M * ∑ s : S, |b s| ≤
        (1 - γ) ^ 2 * B2 + (Fintype.card S : ℝ) * γ ^ 2 * b_M ^ 2 +
          2 * γ * (1 - γ) * b_M * (Real.sqrt (Fintype.card S) * L2) := by
      have hc_nn : 0 ≤ 2 * γ * (1 - γ) * b_M := mul_nonneg (by positivity) (maxAbsReward_nonneg b)
      linarith [mul_le_mul_of_nonneg_left hsum_abs hc_nn]
    have hsq_eq : (1 - γ) ^ 2 * B2 + (Fintype.card S : ℝ) * γ ^ 2 * b_M ^ 2 +
        2 * γ * (1 - γ) * b_M * (Real.sqrt (Fintype.card S) * L2) =
        B2 * ((1 - γ) + γ * (Real.sqrt (Fintype.card S) * b_M / L2)) ^ 2 := by
      rw [← hL2_sq]; field_simp [hL2_pos.ne']
      ring_nf; rw [Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    rw [hsq_eq] at hinner
    calc
      (1 - γ)⁻¹ ^ 2 * ((1 - γ) ^ 2 * B2 + (Fintype.card S : ℝ) * γ ^ 2 * b_M ^ 2 +
          2 * γ * (1 - γ) * b_M * ∑ s : S, |b s|)
          ≤ (1 - γ)⁻¹ ^ 2 * (B2 * ((1 - γ) + γ * (Real.sqrt (Fintype.card S) * b_M / L2)) ^ 2) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = (B2 / (1 - γ) ^ 2) * ((1 - γ) + γ * (Real.sqrt (Fintype.card S) * b_M / L2)) ^ 2 := by
          rw [inv_pow, div_eq_mul_inv]; ring
  set β := (maxTransEntry P / (n : ℝ)) * (γ ^ 2 / (1 - γ) ^ 2) *
    ((1 - γ) + γ * (Real.sqrt (Fintype.card S) * b_M / L2)) ^ 2
  have hSa : γ ^ 2 * ∑ i : S, ((bellmanOp P γ)⁻¹ *ᵥ (stateDiag i *ᵥ b)) ⬝ᵥ
      (multinomialRowCov (P i) n *ᵥ ((bellmanOp P γ)⁻¹ *ᵥ (stateDiag i *ᵥ b))) ≤ β * B2 := by
    calc
      γ ^ 2 * ∑ i : S, ((bellmanOp P γ)⁻¹ *ᵥ (stateDiag i *ᵥ b)) ⬝ᵥ
          (multinomialRowCov (P i) n *ᵥ ((bellmanOp P γ)⁻¹ *ᵥ (stateDiag i *ᵥ b)))
          ≤ γ ^ 2 * ∑ i : S, (maxTransEntry P / (n : ℝ)) *
              ∑ s : S, ((bellmanOp P γ)⁻¹ *ᵥ (stateDiag i *ᵥ b)) s ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
              dotProduct_multinomialRowCov_mulVec_le_maxEntry P i n _) (sq_nonneg γ)
      _ = γ ^ 2 * (maxTransEntry P / (n : ℝ)) *
            ∑ i : S, ∑ s : S, ((bellmanOp P γ)⁻¹ *ᵥ (stateDiag i *ᵥ b)) s ^ 2 := by
          rw [← Finset.mul_sum]; ring
      _ ≤ γ ^ 2 * (maxTransEntry P / (n : ℝ)) * ∑ s : S, k s ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_stateDiag_bellmanOp_inv_sq_le hP hγ₀ hγ₁ b) (by positivity)
      _ ≤ γ ^ 2 * (maxTransEntry P / (n : ℝ)) *
            ((B2 / (1 - γ) ^ 2) * ((1 - γ) + γ * (Real.sqrt (Fintype.card S) * b_M / L2)) ^ 2) :=
          mul_le_mul_of_nonneg_left hk_le (by positivity)
      _ = β * B2 := by simp only [β]; ring
  exact epsApprox_one_le_of_sa_bound hP γ n hb htrace (by positivity) hbound hSa

/-- `ℓ₁` bound `‖∑ i, B_i a_i‖₁ ≤ 2 * (p_M / n) * |S| * b_M / (1 - γ)` for the multinomial row
covariance matrices `B_i = multinomialRowCov (P i) n` and state-projected resolvent vectors
`a_i = (I - γ P)⁻¹ diag(e_i) b`. -/
theorem sum_multinomialRowCov_mulVec_l1_le [Nonempty S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (n : ℕ) (b : S → ℝ) :
    ∑ j : S, |(∑ i : S, multinomialRowCov (P i) n *ᵥ
        ((bellmanOp P γ)⁻¹ *ᵥ (stateDiag i *ᵥ b))) j| ≤
      2 * (maxTransEntry P / (n : ℝ)) * (Fintype.card S : ℝ) * maxAbsReward b / (1 - γ) := by
  let a : S → S → ℝ := fun i ↦ (bellmanOp P γ)⁻¹ *ᵥ (stateDiag i *ᵥ b)
  have ha_abs : ∀ i j : S, |a i j| = (bellmanOp P γ)⁻¹ j i * |b i| := fun i j ↦ by
    simp only [a, bellmanOp_inv_mulVec_stateDiag_mulVec, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (bellmanOp_inv_nonneg hP hγ₀ hγ₁ j i), mul_comm]
  have hsum_inv_b : ∑ j : S, ∑ i : S, (bellmanOp P γ)⁻¹ j i * |b i| ≤
      (Fintype.card S : ℝ) * (maxAbsReward b / (1 - γ)) := by
    calc
      ∑ j : S, ∑ i : S, (bellmanOp P γ)⁻¹ j i * |b i|
          ≤ ∑ j : S, ∑ i : S, (bellmanOp P γ)⁻¹ j i * maxAbsReward b :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (abs_le_maxAbsReward b i)
                (bellmanOp_inv_nonneg hP hγ₀ hγ₁ j i)
      _ = ∑ j : S, (∑ i : S, (bellmanOp P γ)⁻¹ j i) * maxAbsReward b :=
            Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul ..).symm
      _ = ∑ _j : S, (1 - γ)⁻¹ * maxAbsReward b :=
            Finset.sum_congr rfl fun j _ ↦ by rw [sum_bellmanOp_inv_row hP hγ₀ hγ₁ j]
      _ = (Fintype.card S : ℝ) * (maxAbsReward b / (1 - γ)) := by
            simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_comm]
  have hentry : ∀ i j : S, (multinomialRowCov (P i) n *ᵥ a i) j =
      (n : ℝ)⁻¹ * (P i j * a i j) - (n : ℝ)⁻¹ * (P i j * ∑ k : S, P i k * a i k) := fun i j ↦ by
    rw [multinomialRowCov_def, Matrix.smul_mulVec, Matrix.sub_mulVec, Pi.smul_apply, Pi.sub_apply,
      Matrix.mulVec_diagonal, smul_eq_mul, mul_sub]
    congr 2
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum]
  have hpt : ∀ j : S, |(∑ i : S, multinomialRowCov (P i) n *ᵥ a i) j| ≤
      (n : ℝ)⁻¹ * ∑ i : S, P i j * |a i j| +
        (n : ℝ)⁻¹ * ∑ i : S, P i j * ∑ k : S, P i k * |a i k| := fun j ↦ by
    rw [Finset.sum_apply]
    calc
      |∑ i : S, (multinomialRowCov (P i) n *ᵥ a i) j|
          ≤ ∑ i : S, |(multinomialRowCov (P i) n *ᵥ a i) j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : S, ((n : ℝ)⁻¹ * (P i j * |a i j|) +
            (n : ℝ)⁻¹ * (P i j * ∑ k : S, P i k * |a i k|)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [hentry i j]
          refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (hP.nonneg i j)]
          · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (hP.nonneg i j)]
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hP.nonneg i j))
              (by positivity)
            exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ by
              rw [abs_mul, abs_of_nonneg (hP.nonneg i k)])
      _ = (n : ℝ)⁻¹ * ∑ i : S, P i j * |a i j| +
            (n : ℝ)⁻¹ * ∑ i : S, P i j * ∑ k : S, P i k * |a i k| := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hterm1 : ∑ j : S, (n : ℝ)⁻¹ * ∑ i : S, P i j * |a i j| ≤
      (maxTransEntry P / (n : ℝ)) * ((Fintype.card S : ℝ) * (maxAbsReward b / (1 - γ))) := by
    calc
      ∑ j : S, (n : ℝ)⁻¹ * ∑ i : S, P i j * |a i j|
          ≤ ∑ j : S, (n : ℝ)⁻¹ * ∑ i : S, maxTransEntry P * |a i j| :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (le_maxTransEntry P i j) (abs_nonneg _)) (by positivity)
      _ = (maxTransEntry P / (n : ℝ)) * ∑ j : S, ∑ i : S, (bellmanOp P γ)⁻¹ j i * |b i| := by
            simp_rw [ha_abs, ← Finset.mul_sum, div_eq_mul_inv]; ring
      _ ≤ (maxTransEntry P / (n : ℝ)) * ((Fintype.card S : ℝ) * (maxAbsReward b / (1 - γ))) :=
            mul_le_mul_of_nonneg_left hsum_inv_b
              (div_nonneg (maxTransEntry_nonneg hP) (Nat.cast_nonneg n))
  have hterm2 : ∑ j : S, (n : ℝ)⁻¹ * ∑ i : S, P i j * ∑ k : S, P i k * |a i k| ≤
      (maxTransEntry P / (n : ℝ)) * ((Fintype.card S : ℝ) * (maxAbsReward b / (1 - γ))) := by
    have hswap : ∑ j : S, ∑ i : S, P i j * ∑ k : S, P i k * |a i k| =
        ∑ i : S, ∑ k : S, P i k * |a i k| := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, hP.row_sum i, one_mul]
    calc
      ∑ j : S, (n : ℝ)⁻¹ * ∑ i : S, P i j * ∑ k : S, P i k * |a i k|
          = (n : ℝ)⁻¹ * ∑ i : S, ∑ k : S, P i k * |a i k| := by rw [← Finset.mul_sum, hswap]
      _ ≤ (n : ℝ)⁻¹ * ∑ i : S, ∑ k : S, maxTransEntry P * |a i k| :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_right (le_maxTransEntry P i k) (abs_nonneg _)) (by positivity)
      _ = (maxTransEntry P / (n : ℝ)) * ∑ k : S, ∑ i : S, (bellmanOp P γ)⁻¹ k i * |b i| := by
            rw [Finset.sum_comm]
            simp_rw [ha_abs, ← Finset.mul_sum, div_eq_mul_inv]; ring
      _ ≤ (maxTransEntry P / (n : ℝ)) * ((Fintype.card S : ℝ) * (maxAbsReward b / (1 - γ))) :=
            mul_le_mul_of_nonneg_left hsum_inv_b
              (div_nonneg (maxTransEntry_nonneg hP) (Nat.cast_nonneg n))
  calc
    ∑ j : S, |(∑ i : S, multinomialRowCov (P i) n *ᵥ a i) j|
        ≤ ∑ j : S, ((n : ℝ)⁻¹ * ∑ i : S, P i j * |a i j| +
            (n : ℝ)⁻¹ * ∑ i : S, P i j * ∑ k : S, P i k * |a i k|) :=
          Finset.sum_le_sum fun j _ ↦ hpt j
    _ = (∑ j : S, (n : ℝ)⁻¹ * ∑ i : S, P i j * |a i j|) +
          ∑ j : S, (n : ℝ)⁻¹ * ∑ i : S, P i j * ∑ k : S, P i k * |a i k| :=
          Finset.sum_add_distrib
    _ ≤ 2 * (maxTransEntry P / (n : ℝ)) * (Fintype.card S : ℝ) * maxAbsReward b / (1 - γ) := by
          have heq : 2 * ((maxTransEntry P / (n : ℝ)) *
              ((Fintype.card S : ℝ) * (maxAbsReward b / (1 - γ)))) =
              2 * (maxTransEntry P / (n : ℝ)) * (Fintype.card S : ℝ) * maxAbsReward b / (1 - γ) :=
            by ring
          linarith only [hterm1, hterm2, heq]

/-- Spread-dependent upper bound on `(1 / 2) * |bᵀ H b|` for `M = I` obtained via Hölder's
inequality and the `ℓ₁` bound on `∑ i, B_i a_i`. -/
theorem abs_dotProduct_HMat_one_mulVec_half_le_of_maxTransEntry [Nonempty S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (n : ℕ) (b : S → ℝ) :
    (1 / 2 : ℝ) * |b ⬝ᵥ (HMat P γ 1 n *ᵥ b)| ≤
      2 * (maxTransEntry P / (n : ℝ)) * (γ ^ 2 / (1 - γ) ^ 2) *
        (Fintype.card S : ℝ) * maxAbsReward b ^ 2 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  set d := (bellmanOp P γ)⁻¹ *ᵥ b
  let a : S → S → ℝ := fun i ↦ (bellmanOp P γ)⁻¹ *ᵥ (stateDiag i *ᵥ b)
  set v : S → ℝ := ∑ i : S, multinomialRowCov (P i) n *ᵥ a i
  have hdot : ∑ i : S, (a i) ⬝ᵥ (multinomialRowCov (P i) n *ᵥ d) = v ⬝ᵥ d := by
    have hcomm : ∀ i : S, (a i) ⬝ᵥ (multinomialRowCov (P i) n *ᵥ d) =
        (multinomialRowCov (P i) n *ᵥ a i) ⬝ᵥ d := fun i ↦ by
      rw [dotProduct_comm _ d]
      exact dotProduct_mulVec_comm_symm (isSymm_multinomialRowCov (P i) n) (a i) d
    simp_rw [hcomm, ← sum_dotProduct, v]
  have hd_abs : ∀ j : S, |d j| ≤ maxAbsReward b / (1 - γ) := fun j ↦ by
    have h := abs_mulVec_le_matrixLinftyNorm (bellmanOp P γ)⁻¹ b j
    rw [matrixLinftyNorm_bellmanOp_inv hP hγ₀ hγ₁] at h
    rw [div_eq_mul_inv, mul_comm, maxAbsReward_def]
    exact h
  have hholder : |v ⬝ᵥ d| ≤ (∑ j : S, |v j|) * (maxAbsReward b / (1 - γ)) := by
    calc
      |∑ j : S, v j * d j| ≤ ∑ j : S, |v j * d j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : S, |v j| * (maxAbsReward b / (1 - γ)) :=
            Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hd_abs j) (abs_nonneg _)
      _ = (∑ j : S, |v j|) * (maxAbsReward b / (1 - γ)) := (Finset.sum_mul ..).symm
  have hl1 := sum_multinomialRowCov_mulVec_l1_le hP hγ₀ hγ₁ n b
  rw [b_dot_HMat_one, abs_mul, abs_of_nonneg (by positivity), hdot]
  calc
    (1 / 2 : ℝ) * (2 * γ ^ 2 * |v ⬝ᵥ d|) = γ ^ 2 * |v ⬝ᵥ d| := by ring
    _ ≤ γ ^ 2 * ((∑ j : S, |v j|) * (maxAbsReward b / (1 - γ))) :=
          mul_le_mul_of_nonneg_left hholder (sq_nonneg γ)
    _ ≤ γ ^ 2 * ((2 * (maxTransEntry P / (n : ℝ)) * (Fintype.card S : ℝ) *
          maxAbsReward b / (1 - γ)) * (maxAbsReward b / (1 - γ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl1
            (div_nonneg (maxAbsReward_nonneg b) h1γ.le)) (sq_nonneg γ)
    _ = 2 * (maxTransEntry P / (n : ℝ)) * (γ ^ 2 / (1 - γ) ^ 2) *
          (Fintype.card S : ℝ) * maxAbsReward b ^ 2 := by
          simp only [div_eq_mul_inv, ← inv_pow]; ring

omit [DecidableEq S] in
private lemma hbound_scaled_of_upper_bd [Nonempty S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (n : ℕ) (b : S → ℝ)
    (hbound : (maxTransEntry P / (n : ℝ)) * (γ ^ 2 / (1 - γ) ^ 2) *
      ((1 - γ) / γ + Real.sqrt (Fintype.card S) * maxAbsReward b /
        Real.sqrt (∑ s : S, b s ^ 2)) ^ 2 ≤ 1 / 2) :
    (maxTransEntry P / (n : ℝ)) * (γ ^ 2 / (1 - γ) ^ 2) *
      ((1 - γ) + γ * (Real.sqrt (Fintype.card S) * maxAbsReward b /
        Real.sqrt (∑ s : S, b s ^ 2))) ^ 2 ≤ 1 / 2 := by
  have hpM_nn : 0 ≤ maxTransEntry P := maxTransEntry_nonneg hP
  set R := Real.sqrt (Fintype.card S) * maxAbsReward b / Real.sqrt (∑ s : S, b s ^ 2)
  have hrew : (1 - γ) + γ * R = γ * ((1 - γ) / γ + R) := by field_simp [hγ₀.ne']
  have hγ2_le : γ ^ 2 ≤ 1 := by nlinarith only [hγ₀, hγ₁]
  calc
    (maxTransEntry P / (n : ℝ)) * (γ ^ 2 / (1 - γ) ^ 2) * ((1 - γ) + γ * R) ^ 2
        = γ ^ 2 * ((maxTransEntry P / (n : ℝ)) * (γ ^ 2 / (1 - γ) ^ 2) *
            ((1 - γ) / γ + R) ^ 2) := by rw [hrew, mul_pow]; ring
    _ ≤ 1 * ((maxTransEntry P / (n : ℝ)) * (γ ^ 2 / (1 - γ) ^ 2) * ((1 - γ) / γ + R) ^ 2) :=
          mul_le_mul_of_nonneg_right hγ2_le (by positivity)
    _ ≤ 1 / 2 := by simpa using hbound

/-- Spread-dependent positivity bound on `ε^⋆`: when `0 < γ < 1` and
`(p_M / n) * (γ² / (1 - γ)²) * ((1 - γ) / γ + √|S| b_M / ‖b‖₂)² ≤ 1 / 2`, we have `0 < ε^⋆`. -/
theorem epsApprox_pos_of_theorem_upper_bd [Nonempty S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {n : ℕ} (hn : 0 < n)
    {b : S → ℝ} (hb : b ≠ 0) {covB : Matrix S S ℝ} (hcov : covB.PosSemidef)
    (hbound : (maxTransEntry P / (n : ℝ)) * (γ ^ 2 / (1 - γ) ^ 2) *
      ((1 - γ) / γ + Real.sqrt (Fintype.card S) * maxAbsReward b /
        Real.sqrt (∑ s : S, b s ^ 2)) ^ 2 ≤ 1 / 2) :
    0 < epsApprox P b γ 1 covB n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hpM_nn : 0 ≤ maxTransEntry P := maxTransEntry_nonneg hP
  have hscaled := hbound_scaled_of_upper_bd hP hγ₀ hγ₁ n b hbound
  have hpd := one_add_GMat_add_HMat_posDef_of_theorem_upper_bd_sharp hP hγ₀.le hγ₁ hn hb hscaled
  have hden_pos : 0 < b ⬝ᵥ ((1 + GMat P γ 1 n + HMat P γ 1 n) *ᵥ b) +
      (covB * (1 + GMat P γ 1 n + HMat P γ 1 n)).trace := by
    have hq : 0 < b ⬝ᵥ ((1 + GMat P γ 1 n + HMat P γ 1 n) *ᵥ b) := by
      simpa using hpd.dotProduct_mulVec_pos hb
    exact add_pos_of_pos_of_nonneg hq (hcov.trace_mul_nonneg hpd.posSemidef)
  set B2 : ℝ := ∑ s : S, b s ^ 2
  set R := Real.sqrt (Fintype.card S) * maxAbsReward b / Real.sqrt B2
  have hB2_pos : 0 < B2 := sum_sq_pos_of_ne_zero hb
  have hR_nn : 0 ≤ R := div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (maxAbsReward_nonneg b))
    (Real.sqrt_nonneg _)
  have hstrict : (maxTransEntry P / (n : ℝ)) * (γ ^ 2 / (1 - γ) ^ 2) * R ^ 2 < 1 / 2 := by
    rcases eq_or_lt_of_le hpM_nn with hpM0 | hpM_pos
    · rw [← hpM0]; norm_num
    · have hlt : R < (1 - γ) / γ + R := lt_add_of_pos_left R (div_pos h1γ hγ₀)
      have hsq_lt : R ^ 2 < ((1 - γ) / γ + R) ^ 2 := by nlinarith only [hlt, hR_nn]
      exact (mul_lt_mul_of_pos_left hsq_lt (by positivity)).trans_le hbound
  have hR2_eq : R ^ 2 * B2 = (Fintype.card S : ℝ) * maxAbsReward b ^ 2 := by
    simp only [R, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hB2_pos.le]
    field_simp [hB2_pos.ne']
  have hH_lt : (1 / 2 : ℝ) * |b ⬝ᵥ (HMat P γ 1 n *ᵥ b)| < B2 := by
    have hH := abs_dotProduct_HMat_one_mulVec_half_le_of_maxTransEntry hP hγ₀.le hγ₁ n b
    have hrew : 2 * (maxTransEntry P / (n : ℝ)) * (γ ^ 2 / (1 - γ) ^ 2) *
        (Fintype.card S : ℝ) * maxAbsReward b ^ 2 =
        2 * ((maxTransEntry P / (n : ℝ)) * (γ ^ 2 / (1 - γ) ^ 2) * R ^ 2) * B2 := by
      rw [mul_assoc _ (Fintype.card S : ℝ), ← hR2_eq]; ring
    calc
      (1 / 2 : ℝ) * |b ⬝ᵥ (HMat P γ 1 n *ᵥ b)|
          ≤ 2 * ((maxTransEntry P / (n : ℝ)) * (γ ^ 2 / (1 - γ) ^ 2) * R ^ 2) * B2 := by
            rwa [hrew] at hH
      _ < 2 * (1 / 2 : ℝ) * B2 :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hstrict (by norm_num)) hB2_pos
      _ = B2 := by ring
  have hnum_pos : 0 < b ⬝ᵥ ((1 + (1 / 2 : ℝ) • HMat P γ 1 n) *ᵥ b) := by
    have hb2 : b ⬝ᵥ b = B2 := by simp [B2, dotProduct, sq]
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hb2]
    linarith only [hH_lt, neg_abs_le (b ⬝ᵥ (HMat P γ 1 n *ᵥ b))]
  rw [epsApprox_def]
  exact div_pos hnum_pos hden_pos

/-- Spread-dependent lower and upper bounds on `ε^⋆`: when `0 < γ < 1` and
`(p_M / n) * (γ² / (1 - γ)²) * ((1 - γ) / γ + √|S| b_M / ‖b‖₂)² ≤ 1 / 2`, we have
`0 < ε^⋆ ≤ 1 + (p_M / n) * (γ² / (1 - γ)²) * ((1 - γ) + γ √|S| b_M / ‖b‖₂)²`. -/
theorem epsApprox_bounds_of_theorem_upper_bd [Nonempty S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {n : ℕ} (hn : 0 < n)
    {b : S → ℝ} (hb : b ≠ 0) {covB : Matrix S S ℝ} (hcov : covB.PosSemidef)
    (hbound : (maxTransEntry P / (n : ℝ)) * (γ ^ 2 / (1 - γ) ^ 2) *
      ((1 - γ) / γ + Real.sqrt (Fintype.card S) * maxAbsReward b /
        Real.sqrt (∑ s : S, b s ^ 2)) ^ 2 ≤ 1 / 2) :
    0 < epsApprox P b γ 1 covB n ∧
      epsApprox P b γ 1 covB n ≤
        1 + (maxTransEntry P / (n : ℝ)) * (γ ^ 2 / (1 - γ) ^ 2) *
          ((1 - γ) + γ * (Real.sqrt (Fintype.card S) * maxAbsReward b /
            Real.sqrt (∑ s : S, b s ^ 2))) ^ 2 :=
  ⟨epsApprox_pos_of_theorem_upper_bd hP hγ₀ hγ₁ hn hb hcov hbound,
   epsApprox_le_of_theorem_upper_bd_sharp hP hγ₀.le hγ₁ hn hb hcov
     (hbound_scaled_of_upper_bd hP hγ₀ hγ₁ n b hbound)⟩

end TheoremUpperBd

end Papers.arxiv_2110_12658
