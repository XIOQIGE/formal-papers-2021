module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clark Alexander, "An Optimal Constraint for
   QUBO Models", arXiv:2101.02730 (v1), https://arxiv.org/abs/2101.02730. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_02730.Defs

import Mathlib.Tactic.FinCases

/-!
# Symmetrized Cardinality Penalization and $30 \times 30$ Portfolio Benchmark

Formalization under standard Lean axioms of the symmetrized single-parameter penalized QUBO
objective (Section 4, Algorithm 1, p. 4, lines 201–203) and the $30 \times 30$ positive-definite
portfolio return covariance benchmark selecting $M = 8$ assets (Section 4, Example 5, pp. 6–7,
lines 247–290) from Clark Alexander, *An Optimal Constraint for QUBO Models* (`arXiv:2101.02730v1`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2101_02730

private lemma homQuboObjective_add {N : ℕ} (A₁ A₂ : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    homQuboObjective (A₁ + A₂) x = homQuboObjective A₁ x + homQuboObjective A₂ x := by
  rw [homQuboObjective_apply, homQuboObjective_apply, homQuboObjective_apply,
    Matrix.add_mulVec, dotProduct_add]

private lemma homQuboObjective_smul {N : ℕ} (c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    homQuboObjective (c • A) x = c * homQuboObjective A x := by
  rw [homQuboObjective_apply, homQuboObjective_apply, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]

private lemma homQuboObjective_symmetrizeMatrix {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    homQuboObjective (symmetrizeMatrix A) x = homQuboObjective A x := by
  have htr : x ⬝ᵥ Aᵀ *ᵥ x = x ⬝ᵥ A *ᵥ x := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [homQuboObjective_apply, homQuboObjective_apply, symmetrizeMatrix_def, Matrix.smul_mulVec,
    dotProduct_smul, Matrix.add_mulVec, dotProduct_add, htr, smul_eq_mul]
  ring

private lemma l1Norm_eq_sum_of_isBinaryVec {N : ℕ} {x : Fin N → ℝ}
    (hx : IsBinaryVec x) : ‖WithLp.toLp 1 x‖ = ∑ i, x i := by
  rw [PiLp.norm_eq_of_L1]
  exact Finset.sum_congr rfl fun i _ ↦ Real.norm_of_nonneg (hx.nonneg i)

private lemma homQuboObjective_allOnesMatrix {N : ℕ} (x : Fin N → ℝ) :
    homQuboObjective (allOnesMatrix N) x = (∑ i, x i) ^ 2 := by
  rw [homQuboObjective_apply]
  simp only [dotProduct, Matrix.mulVec, allOnesMatrix_apply,
    one_mul, ← Finset.sum_mul, ← sq]

private lemma homQuboObjective_allOnesMatrix_of_isBinaryVec {N : ℕ} {x : Fin N → ℝ}
    (hx : IsBinaryVec x) :
    homQuboObjective (allOnesMatrix N) x = ‖WithLp.toLp 1 x‖ ^ 2 := by
  rw [homQuboObjective_allOnesMatrix, l1Norm_eq_sum_of_isBinaryVec hx]

private lemma homQuboObjective_one_of_isBinaryVec {N : ℕ} {x : Fin N → ℝ}
    (hx : IsBinaryVec x) :
    homQuboObjective (1 : Matrix (Fin N) (Fin N) ℝ) x = ‖WithLp.toLp 1 x‖ := by
  rw [homQuboObjective_apply, Matrix.one_mulVec, l1Norm_eq_sum_of_isBinaryVec hx]
  simp only [dotProduct, ← sq]
  exact Finset.sum_congr rfl fun i _ ↦ hx.sq_eq i

private lemma homQuboObjective_singleParamConstraintMatrix_of_isBinaryVec {N : ℕ} (M α : ℝ)
    {x : Fin N → ℝ} (hx : IsBinaryVec x) :
    homQuboObjective (singleParamConstraintMatrix N M α) x =
      α * ((‖WithLp.toLp 1 x‖ - M) ^ 2 - M ^ 2) := by
  have hsub :
      homQuboObjective (allOnesMatrix N - (2 * M) • (1 : Matrix (Fin N) (Fin N) ℝ)) x =
        homQuboObjective (allOnesMatrix N) x -
          homQuboObjective ((2 * M) • (1 : Matrix (Fin N) (Fin N) ℝ)) x := by
    rw [homQuboObjective_apply, homQuboObjective_apply, homQuboObjective_apply,
      Matrix.sub_mulVec, dotProduct_sub]
  rw [singleParamConstraintMatrix_def, homQuboObjective_smul, hsub, homQuboObjective_smul,
    homQuboObjective_allOnesMatrix_of_isBinaryVec hx, homQuboObjective_one_of_isBinaryVec hx]
  ring

private lemma isSymm_allOnesMatrix (N : ℕ) : (allOnesMatrix N).IsSymm := by
  rw [Matrix.IsSymm]; ext i j; simp

private lemma isHomQuboOptimal_iff_eq_zero_of_posDef {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosDef) (x : Fin N → ℝ) : IsHomQuboOptimal A x ↔ x = 0 := by
  rw [isHomQuboOptimal_iff]
  refine ⟨fun ⟨_, hmin⟩ ↦ ?_, fun h ↦ h ▸ ⟨isBinaryVec_zero, fun y _ ↦ ?_⟩⟩
  · by_contra hne
    have hpos : 0 < x ⬝ᵥ A *ᵥ x := hA.dotProduct_mulVec_pos hne
    have hle := hmin 0 isBinaryVec_zero
    rw [homQuboObjective_apply, homQuboObjective_apply, Matrix.mulVec_zero, dotProduct_zero] at hle
    linarith
  · rw [homQuboObjective_apply]
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg y

private lemma exists_nat_le_l1Norm_eq_of_isBinaryVec {N : ℕ} {x : Fin N → ℝ}
    (hx : IsBinaryVec x) : ∃ k ≤ N, ‖WithLp.toLp 1 x‖ = (k : ℝ) := by
  refine ⟨(Finset.univ.filter fun i ↦ x i = 1).card,
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin N), ?_⟩
  rw [l1Norm_eq_sum_of_isBinaryVec hx, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases (isBinaryVec_iff x).mp hx i with h | h <;> simp [h]

private lemma isBinaryVec_firstMVec (N M : ℕ) : IsBinaryVec (firstMVec N M) :=
  (isBinaryVec_iff _).mpr fun i ↦ by
    simp only [firstMVec_apply]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

private lemma l1Norm_firstMVec {N M : ℕ} (hM : M ≤ N) :
    ‖WithLp.toLp 1 (firstMVec N M)‖ = (M : ℝ) := by
  rw [l1Norm_eq_sum_of_isBinaryVec (isBinaryVec_firstMVec N M)]
  have hsum : (∑ i : Fin N, firstMVec N M i) =
      ((Finset.univ.filter fun i : Fin N ↦ i.1 < M).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [firstMVec_apply]; split_ifs <;> simp
  rw [hsum]; norm_cast
  have hmap : Finset.map ⟨Fin.val, Fin.val_injective⟩
      (Finset.univ.filter fun i : Fin N ↦ i.1 < M) = Finset.range M := by
    ext k
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_range]
    exact ⟨fun ⟨i, hi, hik⟩ ↦ hik ▸ hi, fun hk ↦ ⟨⟨k, lt_of_lt_of_le hk hM⟩, hk, rfl⟩⟩
  simpa using congrArg Finset.card hmap

/-! ### 1. Symmetrized Single-Parameter Cardinality Penalization -/

section SymmetrizedPenalty

/-- For any $N \times N$ real matrix $A$, target cardinality $M \in \mathbb{R}$, penalty weight
$\alpha \in \mathbb{R}$, and binary vector $x \in \{0, 1\}^N$, evaluating the quadratic form of
$\frac{1}{2}(A + A^T) + \alpha(J_N - 2 M I_N)$ at $x$ yields
$x^T A x + \alpha ((\|x\|_1 - M)^2 - M^2)$. -/
theorem homQuboObjective_symmetrizeMatrix_add_singleParamConstraintMatrix {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (M α : ℝ) {x : Fin N → ℝ}
    (hx : IsBinaryVec x) :
    homQuboObjective (symmetrizeMatrix A + singleParamConstraintMatrix N M α) x =
      homQuboObjective A x + α * ((‖WithLp.toLp 1 x‖ - M) ^ 2 - M ^ 2) := by
  rw [homQuboObjective_add, homQuboObjective_symmetrizeMatrix,
    homQuboObjective_singleParamConstraintMatrix_of_isBinaryVec M α hx]

/-- Specialization of `homQuboObjective_symmetrizeMatrix_add_singleParamConstraintMatrix` to the
default penalty weight $\alpha = 1 / 2$ in $\frac{1}{2}(A + A^T) + C(1 / 2)$. -/
theorem homQuboObjective_algorithm1_half {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (M : ℝ) {x : Fin N → ℝ}
    (hx : IsBinaryVec x) :
    homQuboObjective (symmetrizeMatrix A + singleParamConstraintMatrix N M (1 / 2)) x =
      homQuboObjective A x + (1 / 2) * ((‖WithLp.toLp 1 x‖ - M) ^ 2 - M ^ 2) :=
  homQuboObjective_symmetrizeMatrix_add_singleParamConstraintMatrix A M (1 / 2) hx

end SymmetrizedPenalty

/-! ### 2. Positive-Definite $30 \times 30$ Portfolio Covariance Benchmark ($M = 8$) -/

section PortfolioCovarianceBenchmark

/-- Diagonal entries of `exampleCovariance30` equal $11 / 100$. -/
theorem exampleCovariance30_diag (i : Fin 30) :
    exampleCovariance30 i i = 11 / 100 := by
  simp only [exampleCovariance30_apply, Matrix.one_apply_eq]
  norm_num

/-- Off-diagonal entries of `exampleCovariance30` equal $1 / 100$ (strictly nonzero off-diagonal
covariance coupling). -/
theorem exampleCovariance30_offDiag {i j : Fin 30} (hij : i ≠ j) :
    exampleCovariance30 i j = 1 / 100 := by
  simp only [exampleCovariance30_apply, Matrix.one_apply_ne hij]
  norm_num

/-- `exampleCovariance30` is symmetric. -/
theorem isSymm_exampleCovariance30 :
    exampleCovariance30.IsSymm :=
  (Matrix.isSymm_one.add ((isSymm_allOnesMatrix 30).smul 10⁻¹)).smul 10⁻¹

/-- The all-ones matrix $J_N$ is positive semidefinite for every $N \in \mathbb{N}$. -/
theorem posSemidef_allOnesMatrix (N : ℕ) :
    (allOnesMatrix N).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_allOnesMatrix N), fun x ↦ ?_⟩
  rw [star_trivial, ← homQuboObjective_apply, homQuboObjective_allOnesMatrix]
  exact sq_nonneg _

/-- `exampleCovariance30` is strictly positive definite on $\mathbb{R}^{30}$. -/
theorem posDef_exampleCovariance30 :
    exampleCovariance30.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr isSymm_exampleCovariance30, fun x hx ↦ ?_⟩
  obtain ⟨i, hxi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  have hsq : 0 < ∑ j : Fin 30, x j ^ 2 :=
    Finset.sum_pos' (fun j _ ↦ sq_nonneg (x j))
      ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hxi⟩
  have hall : 0 ≤ (∑ j : Fin 30, x j) ^ 2 := sq_nonneg _
  rw [star_trivial, ← homQuboObjective_apply, exampleCovariance30_def, homQuboObjective_smul,
    homQuboObjective_add, homQuboObjective_smul, homQuboObjective_allOnesMatrix,
    homQuboObjective_apply, Matrix.one_mulVec]
  simp only [dotProduct, ← sq]
  linarith

/-- On any binary vector $x \in \{0, 1\}^{30}$, the portfolio variance objective $x^T \Sigma x$
equals $\frac{1}{10} \|x\|_1 + \frac{1}{100} \|x\|_1^2$. -/
theorem homQuboObjective_exampleCovariance30_of_isBinaryVec {x : Fin 30 → ℝ}
    (hx : IsBinaryVec x) :
    homQuboObjective exampleCovariance30 x =
      10⁻¹ * ‖WithLp.toLp 1 x‖ + 100⁻¹ * ‖WithLp.toLp 1 x‖ ^ 2 := by
  rw [exampleCovariance30_def, homQuboObjective_smul, homQuboObjective_add,
    homQuboObjective_one_of_isBinaryVec hx, homQuboObjective_smul,
    homQuboObjective_allOnesMatrix_of_isBinaryVec hx]
  ring

/-- In the unconstrained $30$-asset model ($\alpha = 0$), the unique global QUBO minimizer of
`exampleCovariance30` over $\{0, 1\}^{30}$ is $x = 0$ (selecting $0$ assets). -/
theorem isHomQuboOptimal_exampleCovariance30_iff (x : Fin 30 → ℝ) :
    IsHomQuboOptimal exampleCovariance30 x ↔ x = 0 :=
  isHomQuboOptimal_iff_eq_zero_of_posDef posDef_exampleCovariance30 x

/-- At small penalty weight $\alpha = 1 / 10$, no binary vector selecting $8$ assets is globally
optimal for `exampleCovariance30 + singleParamConstraintMatrix 30 8 (1 / 10)`, because selecting
$7$ assets (`firstMVec 30 7`) achieves a strictly smaller penalized objective. -/
theorem not_optimal_size_eight_exampleCovariance30_alpha_tenth {x : Fin 30 → ℝ}
    (hopt : IsHomQuboOptimal
      (exampleCovariance30 + singleParamConstraintMatrix 30 8 (1 / 10)) x) :
    ‖WithLp.toLp 1 x‖ ≠ 8 := by
  intro hx8
  have hle := hopt.2 (firstMVec 30 7) (isBinaryVec_firstMVec 30 7)
  rw [homQuboObjective_add, homQuboObjective_add,
    homQuboObjective_exampleCovariance30_of_isBinaryVec hopt.1,
    homQuboObjective_singleParamConstraintMatrix_of_isBinaryVec 8 (1 / 10) hopt.1,
    homQuboObjective_exampleCovariance30_of_isBinaryVec (isBinaryVec_firstMVec 30 7),
    homQuboObjective_singleParamConstraintMatrix_of_isBinaryVec 8 (1 / 10)
      (isBinaryVec_firstMVec 30 7),
    hx8, l1Norm_firstMVec (by omega : 7 ≤ 30)] at hle
  norm_num at hle

/-- Exact quadratic gap for `exampleCovariance30 + singleParamConstraintMatrix 30 8 α`: for any
natural number $k \ne 8$ and $\alpha > 1 / 4$, the penalized value at cardinality $k$ strictly
exceeds the penalized value at cardinality $8$. -/
private lemma exampleCovariance30_penalized_gap_of_ne_eight {k : ℕ} (hk : k ≠ 8) {α : ℝ}
    (hα : 1 / 4 < α) :
    10⁻¹ * (8 : ℝ) + 100⁻¹ * (8 : ℝ) ^ 2 + α * (((8 : ℝ) - 8) ^ 2 - 8 ^ 2) <
      10⁻¹ * (k : ℝ) + 100⁻¹ * (k : ℝ) ^ 2 + α * (((k : ℝ) - 8) ^ 2 - 8 ^ 2) := by
  rcases lt_trichotomy k 8 with hlt | rfl | hgt
  · have hk7 : k ≤ 7 := by omega
    have hk7r : (k : ℝ) ≤ 7 := by exact_mod_cast hk7
    have hid :
        (10⁻¹ * (k : ℝ) + 100⁻¹ * (k : ℝ) ^ 2 + α * (((k : ℝ) - 8) ^ 2 - 8 ^ 2)) -
          (10⁻¹ * (8 : ℝ) + 100⁻¹ * (8 : ℝ) ^ 2 + α * (((8 : ℝ) - 8) ^ 2 - 8 ^ 2)) =
        (8 - (k : ℝ)) * ((α + 100⁻¹) * (8 - (k : ℝ)) - 26 / 100) := by
      ring
    have hfactor : 0 < (α + 100⁻¹) * (8 - (k : ℝ)) - 26 / 100 := by nlinarith
    have hprod : 0 < (8 - (k : ℝ)) * ((α + 100⁻¹) * (8 - (k : ℝ)) - 26 / 100) :=
      mul_pos (by linarith) hfactor
    linarith
  · exact absurd rfl hk
  · have hk9 : 9 ≤ k := by omega
    have hk9r : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk9
    have hα_pos : 0 < α := by linarith
    have hsq : (1 : ℝ) ≤ ((k : ℝ) - 8) ^ 2 := by nlinarith
    nlinarith

/-- **$30 \times 30$ Portfolio Selection Theorem ($\alpha > 1 / 4$)**: for every penalty parameter
$\alpha > 1 / 4$ (covering $\alpha \in \{0.5, 1, 2, 10\}$), the global QUBO minimizers of
`exampleCovariance30 + singleParamConstraintMatrix 30 8 α` over $\{0, 1\}^{30}$ are precisely the
binary vectors selecting $M = 8$ assets (`‖WithLp.toLp 1 x‖ = 8`). -/
theorem isHomQuboOptimal_exampleCovariance30_add_constraint_iff {α : ℝ} (hα : 1 / 4 < α)
    (x : Fin 30 → ℝ) :
    IsHomQuboOptimal (exampleCovariance30 + singleParamConstraintMatrix 30 8 α) x ↔
      IsBinaryVec x ∧ ‖WithLp.toLp 1 x‖ = 8 := by
  rw [isHomQuboOptimal_iff]
  refine and_congr_right fun hx ↦ ⟨fun hmin ↦ ?_, fun hx8 y hy ↦ ?_⟩
  · obtain ⟨k, -, hxk⟩ := exists_nat_le_l1Norm_eq_of_isBinaryVec hx
    by_contra hne8
    have hk8 : k ≠ 8 := by
      rintro rfl
      exact hne8 (by simpa using hxk)
    have hle := hmin (firstMVec 30 8) (isBinaryVec_firstMVec 30 8)
    rw [homQuboObjective_add, homQuboObjective_add,
      homQuboObjective_exampleCovariance30_of_isBinaryVec hx,
      homQuboObjective_singleParamConstraintMatrix_of_isBinaryVec 8 α hx,
      homQuboObjective_exampleCovariance30_of_isBinaryVec (isBinaryVec_firstMVec 30 8),
      homQuboObjective_singleParamConstraintMatrix_of_isBinaryVec 8 α (isBinaryVec_firstMVec 30 8),
      hxk, l1Norm_firstMVec (by omega : 8 ≤ 30)] at hle
    have hlt := exampleCovariance30_penalized_gap_of_ne_eight hk8 hα
    linarith
  · obtain ⟨k, -, hyk⟩ := exists_nat_le_l1Norm_eq_of_isBinaryVec hy
    rw [homQuboObjective_add, homQuboObjective_add,
      homQuboObjective_exampleCovariance30_of_isBinaryVec hx,
      homQuboObjective_singleParamConstraintMatrix_of_isBinaryVec 8 α hx,
      homQuboObjective_exampleCovariance30_of_isBinaryVec hy,
      homQuboObjective_singleParamConstraintMatrix_of_isBinaryVec 8 α hy, hx8, hyk]
    by_cases hk8 : k = 8
    · subst hk8
      norm_num
    · exact (exampleCovariance30_penalized_gap_of_ne_eight hk8 hα).le

/-- Specialization of `isHomQuboOptimal_exampleCovariance30_add_constraint_iff` to all
$\alpha \ge 2$: at $\alpha = 2$ and above, global QUBO minimization of
`exampleCovariance30 + singleParamConstraintMatrix 30 8 α` selects $8$ assets without fail. -/
theorem isHomQuboOptimal_exampleCovariance30_add_constraint_of_two_le {α : ℝ} (hα : 2 ≤ α)
    (x : Fin 30 → ℝ) :
    IsHomQuboOptimal (exampleCovariance30 + singleParamConstraintMatrix 30 8 α) x ↔
      IsBinaryVec x ∧ ‖WithLp.toLp 1 x‖ = 8 :=
  isHomQuboOptimal_exampleCovariance30_add_constraint_iff (by linarith) x

/-- Sharpness of the threshold $\alpha > 1 / 4$: at the exact boundary $\alpha = 1 / 4$, the
$7$-asset vector `firstMVec 30 7` ties the $8$-asset minimum and is therefore globally optimal for
`exampleCovariance30 + singleParamConstraintMatrix 30 8 (1 / 4)`, even though
`‖WithLp.toLp 1 (firstMVec 30 7)‖ ≠ 8`. -/
theorem not_optimal_size_eight_only_exampleCovariance30_alpha_quarter :
    IsHomQuboOptimal (exampleCovariance30 + singleParamConstraintMatrix 30 8 (1 / 4))
      (firstMVec 30 7) ∧
    ‖WithLp.toLp 1 (firstMVec 30 7)‖ ≠ 8 := by
  refine ⟨(isHomQuboOptimal_iff _ _).mpr ⟨isBinaryVec_firstMVec 30 7, fun y hy ↦ ?_⟩, ?_⟩
  · obtain ⟨k, -, hyk⟩ := exists_nat_le_l1Norm_eq_of_isBinaryVec hy
    rw [homQuboObjective_add, homQuboObjective_add,
      homQuboObjective_exampleCovariance30_of_isBinaryVec (isBinaryVec_firstMVec 30 7),
      homQuboObjective_singleParamConstraintMatrix_of_isBinaryVec 8 (1 / 4)
        (isBinaryVec_firstMVec 30 7),
      homQuboObjective_exampleCovariance30_of_isBinaryVec hy,
      homQuboObjective_singleParamConstraintMatrix_of_isBinaryVec 8 (1 / 4) hy,
      l1Norm_firstMVec (by omega : 7 ≤ 30), hyk]
    have hid :
        (10⁻¹ * (k : ℝ) + 100⁻¹ * (k : ℝ) ^ 2 + (1 / 4) * (((k : ℝ) - 8) ^ 2 - 8 ^ 2)) -
          (10⁻¹ * (7 : ℝ) + 100⁻¹ * (7 : ℝ) ^ 2 + (1 / 4) * (((7 : ℝ) - 8) ^ 2 - 8 ^ 2)) =
        (26 / 100) * ((k : ℝ) - 7) * ((k : ℝ) - 8) := by
      ring
    have hnonneg : 0 ≤ (26 / 100 : ℝ) * ((k : ℝ) - 7) * ((k : ℝ) - 8) := by
      by_cases hk7 : k ≤ 7
      · have hk7r : (k : ℝ) ≤ 7 := by exact_mod_cast hk7
        nlinarith
      · have hk8r : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 8 ≤ k by omega)
        nlinarith
    linarith
  · rw [l1Norm_firstMVec (by omega : 7 ≤ 30)]
    norm_num

end PortfolioCovarianceBenchmark

end Papers.arxiv_2101_02730
