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
# The Cardinality Constraint Matrix for QUBO Models

Formalization under standard Lean axioms of Section 3 of Clark Alexander, *An Optimal Constraint
for QUBO Models* (`arXiv:2101.02730v1`, pp. 3–4, lines 123–186): constraint matrices
$C = \alpha J_N + \beta I_N$ and $C(\alpha) = \alpha (J_N - 2 M I_N)$, parameter line
`optimalParamLine_iff`, constant-cardinality slice equivalence, pure constraint minimization
($\alpha > 0$) and maximization ($\alpha < 0$), penalty pull monotonicity, small-$\alpha$
counterexamples (`not_forall_small_alpha_optimal_l1Norm_eq`,
`not_forall_small_alpha_exists_optimal_l1Norm_eq`), repaired exact penalty threshold theorems
(`isHomQuboOptimal_add_constraintMatrix_iff_of_gt_entrySum`,
`isHomQuboMax_add_constraintMatrix_iff_of_lt_neg_entrySum`,
`exists_alpha_threshold_optimal_constrained_size`,
`exists_alpha_threshold_posDef_optimal_nonzero_size`), and non-vacuity witnesses.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2101_02730

/-! ### Private Helpers on Shared Definitions -/

private lemma homQuboObjective_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    homQuboObjective A 0 = 0 := by
  rw [homQuboObjective_apply, Matrix.mulVec_zero, dotProduct_zero]

private lemma homQuboObjective_add {N : ℕ} (A₁ A₂ : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    homQuboObjective (A₁ + A₂) x = homQuboObjective A₁ x + homQuboObjective A₂ x := by
  rw [homQuboObjective_apply, homQuboObjective_apply, homQuboObjective_apply,
    Matrix.add_mulVec, dotProduct_add]

private lemma homQuboObjective_neg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    homQuboObjective (-A) x = -homQuboObjective A x := by
  rw [homQuboObjective_apply, homQuboObjective_apply, Matrix.neg_mulVec, dotProduct_neg]

private lemma homQuboObjective_smul {N : ℕ} (c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) : homQuboObjective (c • A) x = c * homQuboObjective A x := by
  rw [homQuboObjective_apply, homQuboObjective_apply, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]

private lemma isHomQuboOptimal_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {x y : Fin N → ℝ}
    (h : IsHomQuboOptimal A x) (hy : IsBinaryVec y) :
    homQuboObjective A x ≤ homQuboObjective A y := ((isHomQuboOptimal_iff A x).mp h).2 y hy

private lemma isHomQuboOptimal_iff_eq_zero_of_posDef {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosDef) (x : Fin N → ℝ) : IsHomQuboOptimal A x ↔ x = 0 := by
  rw [isHomQuboOptimal_iff]
  refine ⟨fun ⟨_, hmin⟩ ↦ by_contra fun hne ↦ ?_, ?_⟩
  · have hpos : 0 < homQuboObjective A x := by simpa using hA.dotProduct_mulVec_pos hne
    have hle := hmin 0 isBinaryVec_zero
    rw [homQuboObjective_zero] at hle; linarith
  · rintro rfl
    exact ⟨isBinaryVec_zero, fun y _ ↦ by
      rw [homQuboObjective_zero]; simpa using hA.posSemidef.dotProduct_mulVec_nonneg y⟩

private lemma l1Norm_eq_sum_of_isBinaryVec {N : ℕ} {x : Fin N → ℝ}
    (hx : IsBinaryVec x) : ‖WithLp.toLp 1 x‖ = ∑ i, x i := by
  rw [PiLp.norm_eq_of_L1]
  exact Finset.sum_congr rfl fun i _ ↦ Real.norm_of_nonneg (hx.nonneg i)

private lemma exists_nat_le_l1Norm_eq_of_isBinaryVec {N : ℕ} {x : Fin N → ℝ}
    (hx : IsBinaryVec x) : ∃ k ≤ N, ‖WithLp.toLp 1 x‖ = (k : ℝ) := by
  refine ⟨(Finset.univ.filter fun i ↦ x i = 1).card,
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin N), ?_⟩
  rw [l1Norm_eq_sum_of_isBinaryVec hx, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rcases (isBinaryVec_iff x).mp hx i with h | h <;> simp [h]

private lemma isBinaryVec_firstMVec (N M : ℕ) : IsBinaryVec (firstMVec N M) :=
  (isBinaryVec_iff _).mpr fun i ↦ by
    simp only [firstMVec_apply]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

private lemma l1Norm_firstMVec {N M : ℕ} (hM : M ≤ N) :
    ‖WithLp.toLp 1 (firstMVec N M)‖ = (M : ℝ) := by
  rw [l1Norm_eq_sum_of_isBinaryVec (isBinaryVec_firstMVec N M)]
  simp_rw [firstMVec_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k < M then (1 : ℝ) else 0) N, Finset.sum_boole]
  have hflt : (Finset.range N).filter (· < M) = Finset.range M := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hflt, Finset.card_range]

/-! ### 1. Constraint Matrix Families, Block Entries, and Reparameterization -/

section ConstraintMatrixDefs

/-- The all-ones matrix $J_N$ is symmetric for every $N \in \mathbb{N}$. -/
theorem isSymm_allOnesMatrix (N : ℕ) : (allOnesMatrix N).IsSymm := by
  rw [Matrix.IsSymm]; ext i j; simp

/-- The quadratic form $x^T J_N x$ on $\mathbb{R}^N$ equals $(\sum_i x_i)^2$. -/
theorem homQuboObjective_allOnesMatrix {N : ℕ} (x : Fin N → ℝ) :
    homQuboObjective (allOnesMatrix N) x = (∑ i, x i) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, allOnesMatrix_apply, one_mul, ← Finset.sum_mul, sq]

/-- On any binary vector $x \in \{0, 1\}^N$, $x^T J_N x = \|x\|_1^2$. -/
theorem homQuboObjective_allOnesMatrix_of_isBinaryVec {N : ℕ} {x : Fin N → ℝ}
    (hx : IsBinaryVec x) :
    homQuboObjective (allOnesMatrix N) x = ‖WithLp.toLp 1 x‖ ^ 2 := by
  rw [homQuboObjective_allOnesMatrix, l1Norm_eq_sum_of_isBinaryVec hx]

/-- The quadratic form $x^T I_N x$ on $\mathbb{R}^N$ equals $\sum_i x_i^2$. -/
theorem homQuboObjective_one {N : ℕ} (x : Fin N → ℝ) :
    homQuboObjective (1 : Matrix (Fin N) (Fin N) ℝ) x = ∑ i, x i ^ 2 := by
  simp only [Matrix.one_mulVec, dotProduct, sq]

/-- On any binary vector $x \in \{0, 1\}^N$, $x^T I_N x = \|x\|_1$. -/
theorem homQuboObjective_one_of_isBinaryVec {N : ℕ} {x : Fin N → ℝ}
    (hx : IsBinaryVec x) :
    homQuboObjective (1 : Matrix (Fin N) (Fin N) ℝ) x = ‖WithLp.toLp 1 x‖ := by
  rw [homQuboObjective_one, l1Norm_eq_sum_of_isBinaryVec hx]
  exact Finset.sum_congr rfl fun i _ ↦ hx.sq_eq i

/-- The two-parameter constraint matrix $C = \alpha J_N + \beta I_N$ is symmetric. -/
theorem isSymm_constraintMatrix (N : ℕ) (α β : ℝ) : (constraintMatrix N α β).IsSymm := by
  rw [constraintMatrix_def]; exact ((isSymm_allOnesMatrix N).smul α).add (Matrix.isSymm_one.smul β)

/-- Diagonal entries of $C = \alpha J_N + \beta I_N$ equal $\alpha + \beta$. -/
theorem constraintMatrix_diag (N : ℕ) (α β : ℝ) (i : Fin N) :
    constraintMatrix N α β i i = α + β := by simp

/-- Off-diagonal entries of $C = \alpha J_N + \beta I_N$ equal $\alpha$. -/
theorem constraintMatrix_offDiag {N : ℕ} (α β : ℝ) {i j : Fin N} (hij : i ≠ j) :
    constraintMatrix N α β i j = α := by simp [Matrix.one_apply_ne hij]

/-- On $x \in \{0, 1\}^N$, $x^T (\alpha J_N + \beta I_N) x = \alpha \|x\|_1^2 + \beta \|x\|_1$. -/
theorem homQuboObjective_constraintMatrix_of_isBinaryVec {N : ℕ} (α β : ℝ) {x : Fin N → ℝ}
    (hx : IsBinaryVec x) :
    homQuboObjective (constraintMatrix N α β) x =
      α * ‖WithLp.toLp 1 x‖ ^ 2 + β * ‖WithLp.toLp 1 x‖ := by
  rw [constraintMatrix_def, homQuboObjective_add, homQuboObjective_smul, homQuboObjective_smul,
    homQuboObjective_allOnesMatrix_of_isBinaryVec hx, homQuboObjective_one_of_isBinaryVec hx]

/-- Evaluation of $x^T C x$ on binary vectors with $\|x\|_1 = M$. -/
theorem homQuboObjective_constraintMatrix_of_l1Norm_eq {N : ℕ} (α β M : ℝ) {x : Fin N → ℝ}
    (hx : IsBinaryVec x) (hM : ‖WithLp.toLp 1 x‖ = M) :
    homQuboObjective (constraintMatrix N α β) x = α * M ^ 2 + β * M := by
  rw [homQuboObjective_constraintMatrix_of_isBinaryVec α β hx, hM]

/-- The single-parameter constraint matrix $C(\alpha) = \alpha (J_N - 2 M I_N)$ is symmetric. -/
theorem isSymm_singleParamConstraintMatrix (N : ℕ) (M α : ℝ) :
    (singleParamConstraintMatrix N M α).IsSymm := by
  rw [singleParamConstraintMatrix_def]
  exact ((isSymm_allOnesMatrix N).sub (Matrix.isSymm_one.smul (2 * M))).smul α

/-- At $\alpha = 0$, the single-parameter constraint matrix vanishes identically. -/
@[simp] theorem singleParamConstraintMatrix_zero_right (N : ℕ) (M : ℝ) :
    singleParamConstraintMatrix N M 0 = 0 := by
  rw [singleParamConstraintMatrix_def, zero_smul]

/-- Diagonal entries of $C(\alpha) = \alpha (J_N - 2 M I_N)$ equal $\alpha (1 - 2 M)$. -/
theorem singleParamConstraintMatrix_diag (N : ℕ) (M α : ℝ) (i : Fin N) :
    singleParamConstraintMatrix N M α i i = α * (1 - 2 * M) := by simp

/-- Off-diagonal entries of $C(\alpha) = \alpha (J_N - 2 M I_N)$ equal $\alpha$. -/
theorem singleParamConstraintMatrix_offDiag {N : ℕ} (M α : ℝ) {i j : Fin N} (hij : i ≠ j) :
    singleParamConstraintMatrix N M α i j = α := by simp [Matrix.one_apply_ne hij]

/-- `singleParamConstraintMatrix N M α` equals `constraintMatrix N α (-2 * α * M)`. -/
theorem singleParamConstraintMatrix_eq_constraintMatrix (N : ℕ) (M α : ℝ) :
    singleParamConstraintMatrix N M α = constraintMatrix N α (-2 * α * M) := by
  ext i j; simp only [singleParamConstraintMatrix_apply, constraintMatrix_apply]; ring

/-- For $\alpha \ne 0$, $M = -\beta / (2 \alpha)$ holds if and only if $\beta = -2 \alpha M$. -/
theorem optimalParamLine_iff {α β M : ℝ} (hα : α ≠ 0) :
    M = -β / (2 * α) ↔ β = -2 * α * M := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero hα)]; constructor <;> intro h <;> linarith

/-- Along $M = -\beta / (2 \alpha)$ with $\alpha \ne 0$, $\alpha J_N + \beta I_N = C(\alpha)$. -/
theorem constraintMatrix_eq_singleParamConstraintMatrix {N : ℕ} {α β M : ℝ}
    (hα : α ≠ 0) (hM : M = -β / (2 * α)) :
    constraintMatrix N α β = singleParamConstraintMatrix N M α := by
  rw [(optimalParamLine_iff hα).mp hM, singleParamConstraintMatrix_eq_constraintMatrix]

/-- On $x \in \{0, 1\}^N$, $x^T C(\alpha) x = \alpha ((\|x\|_1 - M)^2 - M^2)$. -/
theorem homQuboObjective_singleParamConstraintMatrix_of_isBinaryVec {N : ℕ} (M α : ℝ)
    {x : Fin N → ℝ} (hx : IsBinaryVec x) :
    homQuboObjective (singleParamConstraintMatrix N M α) x =
      α * ((‖WithLp.toLp 1 x‖ - M) ^ 2 - M ^ 2) := by
  rw [singleParamConstraintMatrix_eq_constraintMatrix,
    homQuboObjective_constraintMatrix_of_isBinaryVec _ _ hx]
  ring

/-- Comparison of $x^T C(\alpha) x$ with `directCardinalityPenalty α M x - α * M^2`. -/
theorem homQuboObjective_singleParamConstraintMatrix_eq_penalty {N : ℕ} (M α : ℝ)
    {x : Fin N → ℝ} (hx : IsBinaryVec x) :
    homQuboObjective (singleParamConstraintMatrix N M α) x =
      Optimization.Qubo.directCardinalityPenalty α M x - α * M ^ 2 := by
  rw [homQuboObjective_singleParamConstraintMatrix_of_isBinaryVec M α hx,
    Optimization.Qubo.directCardinalityPenalty_apply, l1Norm_eq_sum_of_isBinaryVec hx]
  ring

end ConstraintMatrixDefs

/-! ### 2. Constrained Slice Equivalence, Pure Constraint Optima, and Pull Monotonicity -/

section SliceAndPureOptima

/-- Every constrained QUBO minimizer is binary. -/
theorem IsConstrainedQuboOptimal.isBinaryVec {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {M : ℝ}
    {x : Fin N → ℝ} (h : IsConstrainedQuboOptimal A M x) : IsBinaryVec x := h.1

/-- Every constrained QUBO minimizer has $\ell^1$ norm equal to $M$. -/
theorem IsConstrainedQuboOptimal.l1Norm_eq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {M : ℝ}
    {x : Fin N → ℝ} (h : IsConstrainedQuboOptimal A M x) : ‖WithLp.toLp 1 x‖ = M := h.2.1

/-- Every constrained QUBO minimizer achieves at most the objective of any slice vector. -/
theorem IsConstrainedQuboOptimal.le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {M : ℝ}
    {x y : Fin N → ℝ} (h : IsConstrainedQuboOptimal A M x)
    (hy : IsBinaryVec y) (hMy : ‖WithLp.toLp 1 y‖ = M) :
    homQuboObjective A x ≤ homQuboObjective A y := h.2.2 y hy hMy

/-- Existence of a global minimizer on $\{x \in \{0, 1\}^N \mid \|x\|_1 = M\}$ for $M \le N$. -/
theorem exists_isConstrainedQuboOptimal {N M : ℕ} (hM : M ≤ N) (A : Matrix (Fin N) (Fin N) ℝ) :
    ∃ x, IsConstrainedQuboOptimal A (M : ℝ) x := by
  have hfin :
      {x : Fin N → ℝ | IsBinaryVec x ∧ ‖WithLp.toLp 1 x‖ = (M : ℝ)}.Finite :=
    finite_isBinaryVec.subset fun _ hx ↦ hx.1
  have hne : hfin.toFinset.Nonempty :=
    hfin.toFinset_nonempty.mpr ⟨firstMVec N M, isBinaryVec_firstMVec N M, l1Norm_firstMVec hM⟩
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image hfin.toFinset (homQuboObjective A) hne
  obtain ⟨hxbin, hxnorm⟩ := hfin.mem_toFinset.mp hx
  exact ⟨x, hxbin, hxnorm, fun y hy hynorm ↦ hmin y (hfin.mem_toFinset.mpr ⟨hy, hynorm⟩)⟩

/-- Adding $C$ shifts $x^T A x$ by $\alpha M^2 + \beta M$ on $\|x\|_1 = M$. -/
theorem homQuboObjective_add_constraintMatrix_of_l1Norm_eq {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (α β M : ℝ) {x : Fin N → ℝ}
    (hx : IsBinaryVec x) (hM : ‖WithLp.toLp 1 x‖ = M) :
    homQuboObjective (A + constraintMatrix N α β) x =
      homQuboObjective A x + (α * M ^ 2 + β * M) := by
  rw [homQuboObjective_add, homQuboObjective_constraintMatrix_of_l1Norm_eq α β M hx hM]

/-- **Constrained Slice Equivalence**: on $\|x\|_1 = M$, minimizing $x^T (A + C) x$ is equivalent
to minimizing $x^T A x$ for all $\alpha, \beta \in \mathbb{R}$. -/
theorem isConstrainedSliceMin_add_constraintMatrix_iff {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (α β M : ℝ) (x : Fin N → ℝ) :
    IsConstrainedQuboOptimal (A + constraintMatrix N α β) M x ↔
      IsConstrainedQuboOptimal A M x := by
  rw [isConstrainedQuboOptimal_iff, isConstrainedQuboOptimal_iff]
  refine and_congr_right fun hx ↦ and_congr_right fun hxM ↦
    forall_congr' fun y ↦ imp_congr_right fun hy ↦ imp_congr_right fun hyM ↦ ?_
  rw [homQuboObjective_add_constraintMatrix_of_l1Norm_eq A α β M hx hxM,
    homQuboObjective_add_constraintMatrix_of_l1Norm_eq A α β M hy hyM]
  exact add_le_add_iff_right (α * M ^ 2 + β * M)

/-- **Pure Constraint Minimization ($\alpha > 0$)**: for $M \le N$, $\alpha > 0$, and
$M = -\beta / (2 \alpha)$, $x$ minimizes $y^T C y$ over $\{0, 1\}^N$ iff $\|x\|_1 = M$. -/
theorem isHomQuboOptimal_constraintMatrix_iff {N M : ℕ} (hM : M ≤ N) {α β : ℝ}
    (hα : 0 < α) (hparam : (M : ℝ) = -β / (2 * α)) (x : Fin N → ℝ) :
    IsHomQuboOptimal (constraintMatrix N α β) x ↔
      IsBinaryVec x ∧ ‖WithLp.toLp 1 x‖ = (M : ℝ) := by
  rw [constraintMatrix_eq_singleParamConstraintMatrix hα.ne' hparam, isHomQuboOptimal_iff]
  refine and_congr_right fun hx ↦ ⟨fun hmin ↦ ?_, fun hxM y hy ↦ ?_⟩
  · have hle := hmin (firstMVec N M) (isBinaryVec_firstMVec N M)
    rw [homQuboObjective_singleParamConstraintMatrix_of_isBinaryVec (M : ℝ) α hx,
      homQuboObjective_singleParamConstraintMatrix_of_isBinaryVec (M : ℝ) α
        (isBinaryVec_firstMVec N M),
      l1Norm_firstMVec hM, sub_self, zero_pow two_ne_zero] at hle
    have hsq : (‖WithLp.toLp 1 x‖ - (M : ℝ)) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rw [homQuboObjective_singleParamConstraintMatrix_of_isBinaryVec (M : ℝ) α hx,
      homQuboObjective_singleParamConstraintMatrix_of_isBinaryVec (M : ℝ) α hy, hxM,
      sub_self, zero_pow two_ne_zero]
    have hsq : 0 ≤ (‖WithLp.toLp 1 y‖ - (M : ℝ)) ^ 2 := sq_nonneg _
    nlinarith

private lemma isHomQuboMax_iff_isHomQuboOptimal_neg {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    IsHomQuboMax A x ↔ IsHomQuboOptimal (-A) x := by
  simp_rw [isHomQuboMax_iff, isHomQuboOptimal_iff, homQuboObjective_neg, neg_le_neg_iff]

private lemma neg_constraintMatrix (N : ℕ) (α β : ℝ) :
    -constraintMatrix N α β = constraintMatrix N (-α) (-β) := by
  ext i j; simp only [Matrix.neg_apply, constraintMatrix_apply]; ring

/-- **Pure Constraint Maximization ($\alpha < 0$)**: for $M \le N$, $\alpha < 0$, and
$M = -\beta / (2 \alpha)$, $x$ maximizes $y^T C y$ over $\{0, 1\}^N$ iff $\|x\|_1 = M$. -/
theorem isHomQuboMax_constraintMatrix_iff {N M : ℕ} (hM : M ≤ N) {α β : ℝ}
    (hα : α < 0) (hparam : (M : ℝ) = -β / (2 * α)) (x : Fin N → ℝ) :
    IsHomQuboMax (constraintMatrix N α β) x ↔
      IsBinaryVec x ∧ ‖WithLp.toLp 1 x‖ = (M : ℝ) := by
  rw [isHomQuboMax_iff_isHomQuboOptimal_neg, neg_constraintMatrix]
  exact isHomQuboOptimal_constraintMatrix_iff hM (neg_pos.mpr hα) (by rw [hparam]; ring) x

/-- On $\{0, 1\}^N$ with $\|y\|_1 = M$, `constraintViolationPenalty M α x y` equals
$\alpha (\|x\|_1 - M)^2$. -/
theorem constraintViolationPenalty_of_isBinaryVec {N : ℕ} (M α : ℝ) {x y : Fin N → ℝ}
    (hx : IsBinaryVec x) (hy : IsBinaryVec y)
    (hyM : ‖WithLp.toLp 1 y‖ = M) :
    constraintViolationPenalty M α x y = α * (‖WithLp.toLp 1 x‖ - M) ^ 2 := by
  rw [constraintViolationPenalty_def,
    homQuboObjective_singleParamConstraintMatrix_of_isBinaryVec M α hx,
    homQuboObjective_singleParamConstraintMatrix_of_isBinaryVec M α hy, hyM]
  ring

/-- **Monotonicity of Penalty Pull**: for $\|x\|_1 \ne M$ and $\|y\|_1 = M$ in $\{0, 1\}^N$,
`constraintViolationPenalty M α x y` is strictly increasing in $\alpha$. -/
theorem constraintViolationPenalty_strictMono_alpha {N : ℕ} (M : ℝ) {x y : Fin N → ℝ}
    (hx : IsBinaryVec x) (hy : IsBinaryVec y)
    (hyM : ‖WithLp.toLp 1 y‖ = M) (hxM : ‖WithLp.toLp 1 x‖ ≠ M) :
    StrictMono fun α ↦ constraintViolationPenalty M α x y := by
  intro α₁ α₂ hlt; dsimp only
  rw [constraintViolationPenalty_of_isBinaryVec M α₁ hx hy hyM,
    constraintViolationPenalty_of_isBinaryVec M α₂ hx hy hyM]
  exact mul_lt_mul_of_pos_right hlt (sq_pos_of_ne_zero (sub_ne_zero.mpr hxM))

private lemma one_le_sq_l1Norm_sub_nat_of_ne {N M : ℕ} {x : Fin N → ℝ}
    (hx : IsBinaryVec x) (hxM : ‖WithLp.toLp 1 x‖ ≠ (M : ℝ)) :
    1 ≤ (‖WithLp.toLp 1 x‖ - (M : ℝ)) ^ 2 := by
  obtain ⟨k, -, hxk⟩ := exists_nat_le_l1Norm_eq_of_isBinaryVec hx
  have hkM : (k : ℤ) ≠ (M : ℤ) := fun heq ↦ hxM (by rw [hxk]; exact_mod_cast heq)
  have hdiff : (1 : ℤ) ≤ ((k : ℤ) - (M : ℤ)) ^ 2 := by
    have habs : (1 : ℤ) ≤ |(k : ℤ) - (M : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hkM)
    nlinarith [sq_abs ((k : ℤ) - (M : ℤ))]
  have hreal : (1 : ℝ) ≤ ((k : ℝ) - (M : ℝ)) ^ 2 := by exact_mod_cast hdiff
  rwa [hxk]

/-- For $M \in \mathbb{N}$ and $\alpha \ge 0$, $\|x\|_1 \ne M$ implies penalty $\ge \alpha$
relative to $\|y\|_1 = M$. -/
theorem le_constraintViolationPenalty_of_l1Norm_ne_nat {N M : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {x y : Fin N → ℝ} (hx : IsBinaryVec x) (hy : IsBinaryVec y)
    (hyM : ‖WithLp.toLp 1 y‖ = (M : ℝ)) (hxM : ‖WithLp.toLp 1 x‖ ≠ (M : ℝ)) :
    α ≤ constraintViolationPenalty (M : ℝ) α x y := by
  rw [constraintViolationPenalty_of_isBinaryVec (M : ℝ) α hx hy hyM]
  calc
    α = α * 1 := (mul_one α).symm
    _ ≤ α * (‖WithLp.toLp 1 x‖ - (M : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left (one_le_sq_l1Norm_sub_nat_of_ne hx hxM) hα

end SliceAndPureOptima

/-! ### 3. Small-$\alpha$ Counterexamples, Non-Vacuity Witnesses, and Exact Threshold Theorems -/

section CounterexampleAndRepairedTheorem

private lemma posDef_diagonal_fin2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Matrix.diagonal ![a, b]).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal _), fun x hx ↦ ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases Function.ne_iff.mp hx with ⟨i, hi⟩
  fin_cases i
  · have h0 : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hi
    nlinarith [sq_nonneg (x 1)]
  · have h1 : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hi
    nlinarith [sq_nonneg (x 0)]

private lemma posDef_four_smul_one_fin2 :
    ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
  have heq : (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![4, 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [heq]; exact posDef_diagonal_fin2 (by norm_num) (by norm_num)

/-- **Small-$\alpha$ Counterexample under Standing Assumptions**: for $N = 2$, $M = 1$,
$A = 4 I_2$, $\alpha = 1 > 0$, and $\beta = -2$, $M = -\beta / (2 \alpha)$ holds yet the unique
global binary minimizer of $A + \alpha J_2 + \beta I_2$ is $x = 0$ with $\|x\|_1 = 0 \ne 1$. -/
theorem exists_posDef_symm_not_optimal_size_for_small_alpha :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    A.IsSymm ∧ A.PosDef ∧ (0 : ℝ) < 1 ∧ ((1 : ℕ) : ℝ) = -(-2 : ℝ) / (2 * (1 : ℝ)) ∧
      (∀ x : Fin 2 → ℝ, IsHomQuboOptimal (A + constraintMatrix 2 1 (-2)) x ↔ x = 0) ∧
      (∀ x : Fin 2 → ℝ,
        IsHomQuboOptimal (A + constraintMatrix 2 1 (-2)) x →
          ‖WithLp.toLp 1 x‖ ≠ ((1 : ℕ) : ℝ)) := by
  have hobj : ∀ y : Fin 2 → ℝ, IsBinaryVec y →
      homQuboObjective ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        constraintMatrix 2 1 (-2)) y =
        ‖WithLp.toLp 1 y‖ ^ 2 + 2 * ‖WithLp.toLp 1 y‖ := fun y hy ↦ by
    rw [homQuboObjective_add, homQuboObjective_smul, homQuboObjective_one_of_isBinaryVec hy,
      homQuboObjective_constraintMatrix_of_isBinaryVec 1 (-2) hy]
    ring
  have hiff : ∀ x : Fin 2 → ℝ,
      IsHomQuboOptimal
        ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + constraintMatrix 2 1 (-2)) x ↔ x = 0 := by
    intro x; constructor
    · intro hx
      have hle := isHomQuboOptimal_le hx isBinaryVec_zero
      rw [hobj x hx.1, homQuboObjective_zero] at hle
      have hnorm_zero : ‖WithLp.toLp 1 x‖ = 0 := by nlinarith [norm_nonneg (WithLp.toLp 1 x)]
      have hsum : ∑ i : Fin 2, x i = 0 := by
        rw [← l1Norm_eq_sum_of_isBinaryVec hx.1, hnorm_zero]
      ext i; rw [Fin.sum_univ_two] at hsum
      fin_cases i <;> simp <;> linarith [hx.1.nonneg 0, hx.1.nonneg 1]
    · rintro rfl
      refine (isHomQuboOptimal_iff _ _).mpr ⟨isBinaryVec_zero, fun y hy ↦ ?_⟩
      rw [homQuboObjective_zero, hobj y hy]; nlinarith [norm_nonneg (WithLp.toLp 1 y)]
  refine ⟨Matrix.isSymm_one.smul 4, posDef_four_smul_one_fin2, by norm_num, by norm_num,
    hiff, fun x hx ↦ ?_⟩
  rw [(hiff x).mp hx]; norm_num

/-- Direct refutation of the universal unbounded-$\alpha$ reading of Theorem 3. -/
theorem not_forall_small_alpha_optimal_l1Norm_eq :
    ¬ (∀ (N M : ℕ), 1 ≤ M → M ≤ N →
        ∀ (A : Matrix (Fin N) (Fin N) ℝ), A.IsSymm →
          ∀ (α β : ℝ), 0 < α → (M : ℝ) = -β / (2 * α) →
            ∀ x : Fin N → ℝ,
              IsHomQuboOptimal (A + constraintMatrix N α β) x →
                ‖WithLp.toLp 1 x‖ = (M : ℝ)) := by
  intro hall
  obtain ⟨hSymm, -, hα, hparam, hopt0, hne⟩ := exists_posDef_symm_not_optimal_size_for_small_alpha
  have h0 : IsHomQuboOptimal
      ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + constraintMatrix 2 1 (-2)) 0 :=
    (hopt0 0).mpr rfl
  exact hne 0 h0 (hall 2 1 (by omega) (by omega) _ hSymm 1 (-2) hα hparam 0 h0)

/-- Direct refutation of the existential unbounded-$\alpha$ reading of Theorem 3. -/
theorem not_forall_small_alpha_exists_optimal_l1Norm_eq :
    ¬ (∀ (N M : ℕ), 1 ≤ M → M ≤ N →
        ∀ (A : Matrix (Fin N) (Fin N) ℝ), A.IsSymm →
          ∀ (α β : ℝ), 0 < α → (M : ℝ) = -β / (2 * α) →
            ∃ x : Fin N → ℝ,
              IsHomQuboOptimal (A + constraintMatrix N α β) x ∧
                ‖WithLp.toLp 1 x‖ = (M : ℝ)) := by
  intro hall
  obtain ⟨hSymm, -, hα, hparam, -, hne⟩ := exists_posDef_symm_not_optimal_size_for_small_alpha
  obtain ⟨x, hxopt, hxnorm⟩ := hall 2 1 (by omega) (by omega) _ hSymm 1 (-2) hα hparam
  exact hne x hxopt hxnorm

/-- `absEntrySum A` is nonnegative for every $A \in \mathbb{R}^{N \times N}$. -/
theorem absEntrySum_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : 0 ≤ absEntrySum A := by
  rw [absEntrySum_def]; exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- On any binary vector $x \in \{0, 1\}^N$, $|x^T A x| \le \sum_{i, j} |A_{i j}|$. -/
theorem abs_homQuboObjective_le_absEntrySum_of_isBinaryVec {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) {x : Fin N → ℝ} (hx : IsBinaryVec x) :
    |homQuboObjective A x| ≤ absEntrySum A := by
  have hsum : homQuboObjective A x = ∑ i, ∑ j, A i j * x i * x j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, absEntrySum_def]
  calc
    |∑ i, ∑ j, A i j * x i * x j|
        ≤ ∑ i, |∑ j, A i j * x i * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |A i j * x i * x j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |A i j| := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have hxi : |x i| ≤ 1 := (abs_of_nonneg (hx.nonneg i)).symm ▸ hx.le_one i
        have hxj : |x j| ≤ 1 := (abs_of_nonneg (hx.nonneg j)).symm ▸ hx.le_one j
        rw [abs_mul, abs_mul]
        calc
          |A i j| * |x i| * |x j| ≤ |A i j| * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hxi (abs_nonneg _)) hxj
              (abs_nonneg _) (mul_nonneg (abs_nonneg _) zero_le_one)
          _ = |A i j| := by ring

private lemma homQuboObjective_add_constraint_lt_of_ne {N M : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) {α : ℝ} (hα : 2 * absEntrySum A < α)
    {u v : Fin N → ℝ} (hu : IsBinaryVec u)
    (hv : IsBinaryVec v) (hvM : ‖WithLp.toLp 1 v‖ = (M : ℝ))
    (huM : ‖WithLp.toLp 1 u‖ ≠ (M : ℝ)) :
    homQuboObjective (A + singleParamConstraintMatrix N (M : ℝ) α) v <
      homQuboObjective (A + singleParamConstraintMatrix N (M : ℝ) α) u := by
  have hα_pos : 0 < α := lt_of_le_of_lt (mul_nonneg zero_le_two (absEntrySum_nonneg A)) hα
  have hpen : α ≤ constraintViolationPenalty (M : ℝ) α u v :=
    le_constraintViolationPenalty_of_l1Norm_ne_nat hα_pos.le hu hv hvM huM
  rw [constraintViolationPenalty_def] at hpen
  have habs_u := neg_le_neg (abs_homQuboObjective_le_absEntrySum_of_isBinaryVec A hu)
  have habs_v := abs_homQuboObjective_le_absEntrySum_of_isBinaryVec A hv
  rw [homQuboObjective_add, homQuboObjective_add]
  linarith [neg_abs_le (homQuboObjective A u), le_abs_self (homQuboObjective A v)]

/-- **Explicit Closed-Form Exact Penalty Theorem (Minimization)**: for $M \le N$,
$\alpha > 2 \sum_{i, j} |A_{i j}|$, and $M = -\beta / (2 \alpha)$, global QUBO minimizers of
$A + C$ coincide with constrained slice minimizers of $y^T A y$ on $\|y\|_1 = M$. -/
theorem isHomQuboOptimal_add_constraintMatrix_iff_of_gt_entrySum {N M : ℕ} (hM : M ≤ N)
    (A : Matrix (Fin N) (Fin N) ℝ) {α β : ℝ}
    (hα : 2 * absEntrySum A < α) (hparam : (M : ℝ) = -β / (2 * α)) (x : Fin N → ℝ) :
    IsHomQuboOptimal (A + constraintMatrix N α β) x ↔
      IsConstrainedQuboOptimal A (M : ℝ) x := by
  have hα_pos : 0 < α := lt_of_le_of_lt (mul_nonneg zero_le_two (absEntrySum_nonneg A)) hα
  have hCeq : constraintMatrix N α β = singleParamConstraintMatrix N (M : ℝ) α :=
    constraintMatrix_eq_singleParamConstraintMatrix hα_pos.ne' hparam
  constructor
  · intro hxopt
    have hxbin : IsBinaryVec x := hxopt.1
    have hxM : ‖WithLp.toLp 1 x‖ = (M : ℝ) := by
      by_contra hne
      obtain ⟨xStar, hxStar⟩ := exists_isConstrainedQuboOptimal hM A
      have hle := isHomQuboOptimal_le hxopt hxStar.isBinaryVec
      rw [hCeq] at hle
      have hlt := homQuboObjective_add_constraint_lt_of_ne A hα hxbin
        hxStar.isBinaryVec hxStar.l1Norm_eq hne
      linarith
    refine (isConstrainedQuboOptimal_iff A (M : ℝ) x).mpr ⟨hxbin, hxM, fun y hy hyM ↦ ?_⟩
    have hle := isHomQuboOptimal_le hxopt hy
    rw [homQuboObjective_add_constraintMatrix_of_l1Norm_eq A α β (M : ℝ) hxbin hxM,
      homQuboObjective_add_constraintMatrix_of_l1Norm_eq A α β (M : ℝ) hy hyM] at hle
    linarith
  · intro hxslice
    refine (isHomQuboOptimal_iff _ x).mpr ⟨hxslice.isBinaryVec, fun y hy ↦ ?_⟩
    by_cases hyM : ‖WithLp.toLp 1 y‖ = (M : ℝ)
    · rw [homQuboObjective_add_constraintMatrix_of_l1Norm_eq A α β (M : ℝ)
          hxslice.isBinaryVec hxslice.l1Norm_eq,
        homQuboObjective_add_constraintMatrix_of_l1Norm_eq A α β (M : ℝ) hy hyM]
      exact add_le_add_left (hxslice.le hy hyM) _
    · rw [hCeq]
      exact (homQuboObjective_add_constraint_lt_of_ne A hα hy
        hxslice.isBinaryVec hxslice.l1Norm_eq hyM).le

/-- **Explicit Closed-Form Exact Penalty Theorem (Maximization)**: for $M \le N$,
$\alpha < -2 \sum_{i, j} |A_{i j}|$, and $M = -\beta / (2 \alpha)$, global QUBO maximizers of
$A + C$ coincide with constrained slice maximizers of $y^T A y$ on $\|y\|_1 = M$. -/
theorem isHomQuboMax_add_constraintMatrix_iff_of_lt_neg_entrySum {N M : ℕ} (hM : M ≤ N)
    (A : Matrix (Fin N) (Fin N) ℝ) {α β : ℝ}
    (hα : α < -2 * absEntrySum A) (hparam : (M : ℝ) = -β / (2 * α)) (x : Fin N → ℝ) :
    IsHomQuboMax (A + constraintMatrix N α β) x ↔
      IsBinaryVec x ∧ ‖WithLp.toLp 1 x‖ = (M : ℝ) ∧
        ∀ y, IsBinaryVec y → ‖WithLp.toLp 1 y‖ = (M : ℝ) →
          homQuboObjective A y ≤ homQuboObjective A x := by
  have habs_neg : absEntrySum (-A) = absEntrySum A := by
    rw [absEntrySum_def, absEntrySum_def]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ abs_neg (A i j)
  have hα' : 2 * absEntrySum (-A) < -α := by linarith
  have hparam' : (M : ℝ) = -(-β) / (2 * (-α)) := by rw [hparam]; ring
  rw [isHomQuboMax_iff_isHomQuboOptimal_neg, neg_add, neg_constraintMatrix,
    isHomQuboOptimal_add_constraintMatrix_iff_of_gt_entrySum hM (-A) hα' hparam' x,
    isConstrainedQuboOptimal_iff]
  simp_rw [homQuboObjective_neg, neg_le_neg_iff]

/-- **Repaired Cardinality-Constraint Theorem (Symmetric Threshold Form)**: for symmetric $A$ and
$M \le N$, above $\alpha_0 \ge 0$ along $M = -\beta / (2 \alpha)$, global QUBO minimizers of
$A + C$ coincide with constrained slice minimizers on $\|y\|_1 = M$. -/
theorem exists_alpha_threshold_optimal_constrained_size {N M : ℕ} (hM : M ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) :
    ∃ α₀ : ℝ, 0 ≤ α₀ ∧
      ∀ (α β : ℝ), α₀ < α → (M : ℝ) = -β / (2 * α) →
        (A + constraintMatrix N α β).IsSymm ∧
          (∀ x : Fin N → ℝ,
            IsHomQuboOptimal (A + constraintMatrix N α β) x ↔
              IsConstrainedQuboOptimal A (M : ℝ) x) ∧
          (∃ x : Fin N → ℝ,
            IsHomQuboOptimal (A + constraintMatrix N α β) x ∧
              ‖WithLp.toLp 1 x‖ = (M : ℝ)) := by
  refine ⟨2 * absEntrySum A, mul_nonneg zero_le_two (absEntrySum_nonneg A),
    fun α β hα hparam ↦ ⟨hA.add (isSymm_constraintMatrix N α β),
      isHomQuboOptimal_add_constraintMatrix_iff_of_gt_entrySum hM A hα hparam, ?_⟩⟩
  obtain ⟨x, hx⟩ := exists_isConstrainedQuboOptimal hM A
  exact ⟨x, (isHomQuboOptimal_add_constraintMatrix_iff_of_gt_entrySum hM A hα hparam x).mpr hx,
    hx.l1Norm_eq⟩

private lemma ne_zero_of_l1Norm_eq_nat {N M : ℕ} (hM1 : 1 ≤ M) {x : Fin N → ℝ}
    (hxM : ‖WithLp.toLp 1 x‖ = (M : ℝ)) : x ≠ 0 := by
  rintro rfl
  have hnorm : (0 : ℝ) = (M : ℝ) := by simpa using hxM
  have hMpos : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  linarith

/-- **Positive-Definite Nonzero Cardinality Selection Theorem**: for positive-definite $A$ and
$1 \le M \le N$, the unconstrained minimizer is uniquely $0$, while above $\alpha_0 \ge 0$ along
$M = -\beta / (2 \alpha)$, every global QUBO minimizer of $A + C$ is nonzero with
$\|x\|_1 = M$. -/
theorem exists_alpha_threshold_posDef_optimal_nonzero_size {N M : ℕ}
    (hM1 : 1 ≤ M) (hMN : M ≤ N) {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) :
    (∀ x : Fin N → ℝ, IsHomQuboOptimal A x ↔ x = 0) ∧
      ∃ α₀ : ℝ, 0 ≤ α₀ ∧
        ∀ (α β : ℝ), α₀ < α → (M : ℝ) = -β / (2 * α) →
          (A + constraintMatrix N α β).IsSymm ∧
            (∃ x : Fin N → ℝ,
              IsHomQuboOptimal (A + constraintMatrix N α β) x ∧
                x ≠ 0 ∧ ‖WithLp.toLp 1 x‖ = (M : ℝ)) ∧
            (∀ x : Fin N → ℝ,
              IsHomQuboOptimal (A + constraintMatrix N α β) x →
                x ≠ 0 ∧ ‖WithLp.toLp 1 x‖ = (M : ℝ)) := by
  refine ⟨isHomQuboOptimal_iff_eq_zero_of_posDef hA,
    2 * absEntrySum A, mul_nonneg zero_le_two (absEntrySum_nonneg A),
    fun α β hα hparam ↦ ⟨hA.isHermitian.isSymm.add (isSymm_constraintMatrix N α β), ?_, ?_⟩⟩
  · obtain ⟨x, hx⟩ := exists_isConstrainedQuboOptimal hMN A
    exact ⟨x, (isHomQuboOptimal_add_constraintMatrix_iff_of_gt_entrySum hMN A hα hparam x).mpr hx,
      ne_zero_of_l1Norm_eq_nat hM1 hx.l1Norm_eq, hx.l1Norm_eq⟩
  · intro x hopt
    have hx := (isHomQuboOptimal_add_constraintMatrix_iff_of_gt_entrySum hMN A hα hparam x).mp hopt
    exact ⟨ne_zero_of_l1Norm_eq_nat hM1 hx.l1Norm_eq, hx.l1Norm_eq⟩

/-- Joint-hypothesis witness for `isHomQuboOptimal_add_constraintMatrix_iff_of_gt_entrySum`. -/
theorem nonvacuity_constrained_qubo_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let x : Fin 2 → ℝ := ![1, 0]
    (1 : ℕ) ≤ 2 ∧ 2 * absEntrySum A < (7 : ℝ) ∧
      ((1 : ℕ) : ℝ) = -(-14 : ℝ) / (2 * (7 : ℝ)) ∧ x ≠ 0 ∧
      IsHomQuboOptimal (A + constraintMatrix 2 7 (-14)) x ∧
      IsConstrainedQuboOptimal A ((1 : ℕ) : ℝ) x := by
  have habs : absEntrySum (Matrix.diagonal ![(1 : ℝ), 2]) = 3 := by
    rw [absEntrySum_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hα : 2 * absEntrySum (Matrix.diagonal ![(1 : ℝ), 2]) < (7 : ℝ) := by rw [habs]; norm_num
  have hparam : ((1 : ℕ) : ℝ) = -(-14 : ℝ) / (2 * (7 : ℝ)) := by norm_num
  have hxbin : IsBinaryVec (![(1 : ℝ), 0]) :=
    (isBinaryVec_iff _).mpr fun i ↦ by
      fin_cases i <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hxnorm : ‖WithLp.toLp 1 (![(1 : ℝ), 0])‖ = ((1 : ℕ) : ℝ) := by
    rw [l1Norm_eq_sum_of_isBinaryVec hxbin, Fin.sum_univ_two]; norm_num
  have hxslice :
      IsConstrainedQuboOptimal (Matrix.diagonal ![(1 : ℝ), 2]) ((1 : ℕ) : ℝ) ![1, 0] := by
    refine (isConstrainedQuboOptimal_iff _ _ _).mpr ⟨hxbin, hxnorm, fun y hy hy1 ↦ ?_⟩
    rw [l1Norm_eq_sum_of_isBinaryVec hy, Fin.sum_univ_two] at hy1
    push_cast at hy1
    simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : y 0 * (1 * y 0) = y 0 := by linear_combination hy.sq_eq 0
    have h1 : y 1 * (2 * y 1) = 2 * y 1 := by linear_combination 2 * hy.sq_eq 1
    linarith [hy.nonneg 1]
  refine ⟨by omega, hα, hparam, fun h ↦ by have h0 := congrFun h 0; norm_num at h0,
    (isHomQuboOptimal_add_constraintMatrix_iff_of_gt_entrySum
      (by omega : 1 ≤ 2) _ hα hparam _).mpr hxslice, hxslice⟩

/-- Joint-hypothesis witness for `exists_alpha_threshold_posDef_optimal_nonzero_size`. -/
theorem nonvacuity_posDef_threshold_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    (1 : ℕ) ≤ 1 ∧ (1 : ℕ) ≤ 2 ∧ A.PosDef ∧
      (∀ x : Fin 2 → ℝ, IsHomQuboOptimal A x ↔ x = 0) ∧
      ∃ α₀ : ℝ, 0 ≤ α₀ ∧
        ∀ (α β : ℝ), α₀ < α → ((1 : ℕ) : ℝ) = -β / (2 * α) →
          (A + constraintMatrix 2 α β).IsSymm ∧
            (∃ x : Fin 2 → ℝ,
              IsHomQuboOptimal (A + constraintMatrix 2 α β) x ∧
                x ≠ 0 ∧ ‖WithLp.toLp 1 x‖ = ((1 : ℕ) : ℝ)) ∧
            (∀ x : Fin 2 → ℝ,
              IsHomQuboOptimal (A + constraintMatrix 2 α β) x →
                x ≠ 0 ∧ ‖WithLp.toLp 1 x‖ = ((1 : ℕ) : ℝ)) := by
  have hA : (Matrix.diagonal ![(1 : ℝ), 2]).PosDef :=
    posDef_diagonal_fin2 (by norm_num) (by norm_num)
  exact ⟨by omega, by omega, hA,
    exists_alpha_threshold_posDef_optimal_nonzero_size (by omega) (by omega) hA⟩

end CounterexampleAndRepairedTheorem

end Papers.arxiv_2101_02730
