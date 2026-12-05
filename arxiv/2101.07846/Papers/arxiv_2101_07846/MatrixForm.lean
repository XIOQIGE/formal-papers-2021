module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jochen Schütz, David C. Seal, Jonas
   Zeifang, "Parallel-in-time high-order multiderivative IMEX solvers", arXiv:2101.07846 (v1),
   https://arxiv.org/abs/2101.07846, DOI: https://doi.org/10.1007/s10915-021-01733-3.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2101_07846.Algorithm

/-!
# General-Linear-Method Matrix Formulation and Power-Boundedness

Butcher-style one-step matrix reformulation of Algorithm 1 (`sec_convergence_analysis.tex:6-81,
230-274`), operator infinity-norm power bound `‖A^n‖ ≤ 1`, Corollary ``,
asymptotic stabilization `A^j = A^∞`, exact equivalence `isHBPCStep_iff_matrix_eq`, and block
supremum error norms from Schütz–Seal–Zeifang (*Parallel-in-time high-order multiderivative IMEX
solvers*, `arXiv:2101.07846v1`).

## Main declarations

- `stateVec`, `stateBlock`, `blockError`, `blockE`, `matASrcIdx`, `iterSrcIdx`, `matA`,
  `matAInf`, `matBE`, `matBI`, `matTildeBE`, `matTildeBI`: flattened block state vectors, block
  norms `\eps_k`, and `(kmax + 1) × (M + 1)` block matrices `A`, `A^∞`, `B_E`, `B_I`, `\tilde B_E`,
  `\tilde B_I`.
- `norm_matA_pow_mulVec_le`, `norm_matA_pow_le`, `exists_norm_matA_pow_mul_matB_le`: stability
  bounds `‖A^n v‖ ≤ ‖v‖`, `‖A^n‖ ≤ 1`, and Corollary ``.
- `matA_pow_eq_matAInf`: exact stabilization `A^j = A^∞` for `j ≥ max 1 (kmax - 1)`.
- `isHBPCStep_iff_matrix_eq`: exact equivalence between `IsHBPCStep` and the one-step matrix
  equation (`sec_convergence_analysis.tex:30-33`) when `T.nodes 0 = 0`.

## Source correspondence

- `sec_convergence_analysis.tex`:
  - State vectors & one-step matrix form (`L6-33`): `stateVec`, `matA`, `matBE`, `matBI`,
    `matTildeBE`, `matTildeBI`, `isHBPCStep_iff_matrix_eq`.
  - Power bound `‖A^n‖ ≤ 1`, `\eqref{eq:A}`, Corollary `` (`L40-81`):
    `norm_matA_pow_le`, `matA_block_eq_ite`, `exists_norm_matA_pow_mul_matB_le`.
  - Limit matrix `A^∞` (`L230-274`): `matAInf`, `matA_pow_eq_matAInf`.

## Formalization Notes

See `Papers/arxiv_2101_07846/Errata.lean` and `README.md#formalization-notes`:
`sec_convergence_analysis.tex:273` states `A^j = A^∞` for `j ≥ kmax - 1`, which fails at
`(kmax, j) = (1, 0)`; the sharp threshold `max 1 (kmax - 1) ≤ j` is proved in
`matA_pow_eq_matAInf`.
-/

public section

open scoped NNReal Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2101_07846

open NumericalAnalysis

/-! ### Flattened Block State Vectors and Block Matrices -/

section StateAndMatrices

/-- Flatten a block-stage array `v : Fin (kmax + 1) → Fin (M + 1) → E` into a vector indexed by
`Fin (kmax + 1) × Fin (M + 1)`. -/
def stateVec {kmax M : ℕ} {E : Type*} (v : Fin (kmax + 1) → Fin (M + 1) → E) :
    Fin (kmax + 1) × Fin (M + 1) → E :=
  fun p ↦ v p.1 p.2

/-- Definitional unfolding of `stateVec`. -/
lemma stateVec_def {kmax M : ℕ} {E : Type*} (v : Fin (kmax + 1) → Fin (M + 1) → E) :
    stateVec v = fun p ↦ v p.1 p.2 := by rfl

@[simp, grind =] lemma stateVec_apply {kmax M : ℕ} {E : Type*}
    (v : Fin (kmax + 1) → Fin (M + 1) → E) (k : Fin (kmax + 1)) (l : Fin (M + 1)) :
    stateVec v (k, l) = v k l := by rfl

/-- Extract block-stage component `(k, l)` from a flattened state vector `v`. -/
def stateBlock {kmax M : ℕ} {E : Type*} (v : Fin (kmax + 1) × Fin (M + 1) → E)
    (k : Fin (kmax + 1)) (l : Fin (M + 1)) : E :=
  v (k, l)

/-- Definitional unfolding of `stateBlock`. -/
lemma stateBlock_def {kmax M : ℕ} {E : Type*} (v : Fin (kmax + 1) × Fin (M + 1) → E)
    (k : Fin (kmax + 1)) (l : Fin (M + 1)) :
    stateBlock v k l = v (k, l) := by rfl

@[simp, grind =] lemma stateBlock_apply {kmax M : ℕ} {E : Type*}
    (v : Fin (kmax + 1) × Fin (M + 1) → E) (k : Fin (kmax + 1)) (l : Fin (M + 1)) :
    stateBlock v k l = v (k, l) := by rfl

/-- Rank-one final-stage selector block `\EE ∈ ℝ^{(M + 1) × (M + 1)}` having `1` in column
`Fin.last M` and `0` elsewhere. -/
def blockE (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of fun _ j ↦ if j = Fin.last M then 1 else 0

/-- Definitional unfolding of `blockE`. -/
lemma blockE_def (M : ℕ) :
    blockE M = Matrix.of fun _ j ↦ if j = Fin.last M then 1 else 0 := by rfl

@[simp, grind =] lemma blockE_apply (M : ℕ) (i j : Fin (M + 1)) :
    blockE M i j = if j = Fin.last M then 1 else 0 := by rfl

/-- Multiplication of a stage vector by `blockE M` selects its final entry `v (Fin.last M)`. -/
theorem blockE_mulVec (M : ℕ) (v : Fin (M + 1) → ℝ) (i : Fin (M + 1)) :
    (blockE M *ᵥ v) i = v (Fin.last M) := by
  simp [Matrix.mulVec, dotProduct]

/-- Previous-step block source index read by iterate `k` in `matA`. -/
def matASrcIdx (kmax : ℕ) (k : Fin (kmax + 1)) : Fin (kmax + 1) :=
  if k.1 = 0 then 0 else ⟨min (k.1 + 1) kmax, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- Definitional unfolding of `matASrcIdx`. -/
lemma matASrcIdx_def (kmax : ℕ) (k : Fin (kmax + 1)) :
    matASrcIdx kmax k =
      if k.1 = 0 then 0 else ⟨min (k.1 + 1) kmax, Nat.lt_succ_of_le (min_le_right _ _)⟩ := by rfl

@[simp, grind =] lemma matASrcIdx_zero (kmax : ℕ) : matASrcIdx kmax 0 = 0 := by
  simp [matASrcIdx]

@[simp, grind =] lemma matASrcIdx_succ (kmax : ℕ) (m : Fin kmax) :
    matASrcIdx kmax m.succ = hbpcPrevIdx kmax m := by
  ext
  simp [matASrcIdx, hbpcPrevIdx_val]

@[simp, grind =] lemma matASrcIdx_last (kmax : ℕ) :
    matASrcIdx kmax (Fin.last kmax) = Fin.last kmax := by
  by_cases hk : kmax = 0
  · subst hk
    simp [matASrcIdx]
  · ext
    simp [matASrcIdx, hk]

/-- Iterated previous-step block index for `matA ^ n`. -/
def iterSrcIdx (kmax : ℕ) (n : ℕ) (k : Fin (kmax + 1)) : Fin (kmax + 1) :=
  (matASrcIdx kmax)^[n] k

/-- Definitional unfolding of `iterSrcIdx`. -/
lemma iterSrcIdx_def (kmax n : ℕ) (k : Fin (kmax + 1)) :
    iterSrcIdx kmax n k = (matASrcIdx kmax)^[n] k := by rfl

@[simp, grind =] lemma iterSrcIdx_zero (kmax : ℕ) (k : Fin (kmax + 1)) :
    iterSrcIdx kmax 0 k = k := by rfl

lemma iterSrcIdx_succ (kmax n : ℕ) (k : Fin (kmax + 1)) :
    iterSrcIdx kmax (n + 1) k = matASrcIdx kmax (iterSrcIdx kmax n k) :=
  Function.iterate_succ_apply' (matASrcIdx kmax) n k

@[simp, grind =] lemma iterSrcIdx_apply_zero (kmax n : ℕ) :
    iterSrcIdx kmax n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterSrcIdx_succ, ih, matASrcIdx_zero]

/-- Explicit value formula `(iterSrcIdx kmax n k).1 = min (k.1 + n) kmax` for `k ≠ 0`. -/
theorem iterSrcIdx_val_of_ne_zero {kmax : ℕ} (n : ℕ) {k : Fin (kmax + 1)} (hk : k.1 ≠ 0) :
    (iterSrcIdx kmax n k).1 = min (k.1 + n) kmax := by
  induction n with
  | zero =>
    have hle : k.1 ≤ kmax := Nat.lt_succ_iff.mp k.2
    simp [min_eq_left hle]
  | succ n ih =>
    rw [iterSrcIdx_succ]
    have hpos : (iterSrcIdx kmax n k).1 ≠ 0 := by
      rw [ih]
      have : k.1 ≤ kmax := Nat.lt_succ_iff.mp k.2
      omega
    rw [matASrcIdx, ite_eq_right fun h ↦ absurd h hpos]
    dsimp only
    rw [ih]
    omega

/-- Block propagation matrix `A` from `\eqref{eq:A}`. -/
def matA (kmax M : ℕ) :
    Matrix (Fin (kmax + 1) × Fin (M + 1)) (Fin (kmax + 1) × Fin (M + 1)) ℝ :=
  Matrix.of fun p q ↦ if q.1 = matASrcIdx kmax p.1 ∧ q.2 = Fin.last M then 1 else 0

/-- Definitional unfolding of `matA`. -/
lemma matA_def (kmax M : ℕ) :
    matA kmax M =
      Matrix.of fun p q ↦ if q.1 = matASrcIdx kmax p.1 ∧ q.2 = Fin.last M then 1 else 0 := by rfl

@[simp, grind =] lemma matA_apply (kmax M : ℕ) (k k' : Fin (kmax + 1)) (l j : Fin (M + 1)) :
    matA kmax M (k, l) (k', j) =
      if k' = matASrcIdx kmax k ∧ j = Fin.last M then 1 else 0 := by rfl

/-- Block `(k, k')` of `matA kmax M` equals `blockE M` when `k' = matASrcIdx kmax k` and `0`
otherwise (`\eqref{eq:A}`). -/
theorem matA_block_eq_ite (kmax M : ℕ) (k k' : Fin (kmax + 1)) (l j : Fin (M + 1)) :
    matA kmax M (k, l) (k', j) = if k' = matASrcIdx kmax k then blockE M l j else 0 := by
  by_cases h : k' = matASrcIdx kmax k <;> simp [h]

/-- Action of `matA` on a state vector `v`. -/
@[simp, grind =] theorem matA_mulVec_apply (kmax M : ℕ)
    (v : Fin (kmax + 1) × Fin (M + 1) → ℝ) (k : Fin (kmax + 1)) (l : Fin (M + 1)) :
    (matA kmax M *ᵥ v) (k, l) = v (matASrcIdx kmax k, Fin.last M) := by
  change ∑ q : Fin (kmax + 1) × Fin (M + 1), matA kmax M (k, l) q * v q = _
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single (matASrcIdx kmax k) fun k' hk' ↦
    Finset.sum_eq_zero fun j _ ↦ by simp [hk']]
  rw [Fintype.sum_eq_single (Fin.last M) fun j hj ↦ by simp [hj]]
  simp

/-- Action of `matA ^ n` (`1 ≤ n`) on a state vector `v`. -/
theorem matA_pow_mulVec_apply_of_pos (kmax M : ℕ) {n : ℕ} (hn : 0 < n)
    (v : Fin (kmax + 1) × Fin (M + 1) → ℝ) (k : Fin (kmax + 1)) (l : Fin (M + 1)) :
    (matA kmax M ^ n *ᵥ v) (k, l) = v (iterSrcIdx kmax n k, Fin.last M) := by
  induction n generalizing v with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
    · simp [iterSrcIdx_succ]
    · rw [pow_succ, ← Matrix.mulVec_mulVec, ih hn_pos, matA_mulVec_apply, iterSrcIdx_succ]

/-- Explicit matrix entries of `matA ^ n` for `0 < n`. -/
theorem matA_pow_apply_of_pos (kmax M : ℕ) {n : ℕ} (hn : 0 < n)
    (k k' : Fin (kmax + 1)) (l j : Fin (M + 1)) :
    (matA kmax M ^ n) (k, l) (k', j) =
      if k' = iterSrcIdx kmax n k ∧ j = Fin.last M then 1 else 0 := by
  have hcol : (matA kmax M ^ n *ᵥ Pi.single (k', j) (1 : ℝ)) (k, l) =
      (matA kmax M ^ n) (k, l) (k', j) := by
    simp [Matrix.mulVec_single]
  rw [← hcol, matA_pow_mulVec_apply_of_pos kmax M hn]
  by_cases h : k' = iterSrcIdx kmax n k ∧ j = Fin.last M
  · rcases h with ⟨rfl, rfl⟩
    simp
  · have hne : (iterSrcIdx kmax n k, Fin.last M) ≠ (k', j) := by
      intro heq
      apply h
      rcases Prod.ext_iff.mp heq with ⟨h1, h2⟩
      exact ⟨h1.symm, h2.symm⟩
    simp [h, hne]

/-- Stability bound `‖A^n v‖ ≤ ‖v‖` for all `n : ℕ`. -/
theorem norm_matA_pow_mulVec_le (kmax M n : ℕ) (v : Fin (kmax + 1) × Fin (M + 1) → ℝ) :
    ‖matA kmax M ^ n *ᵥ v‖ ≤ ‖v‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun p ↦ ?_
    rw [matA_pow_mulVec_apply_of_pos kmax M hn]
    exact norm_le_pi_norm v (iterSrcIdx kmax n p.1, Fin.last M)

/-- Operator `∞`-norm power bound `‖A^n‖ ≤ 1` for all `n : ℕ`
(`sec_convergence_analysis.tex:40-46`). -/
theorem norm_matA_pow_le (kmax M n : ℕ) : ‖matA kmax M ^ n‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Matrix.linfty_opNorm_def]
    norm_cast
    refine Finset.sup_le fun p _ ↦ ?_
    have hrow : ∑ q : Fin (kmax + 1) × Fin (M + 1), ‖(matA kmax M ^ n) p q‖₊ = 1 := by
      rw [Fintype.sum_prod_type]
      rw [Fintype.sum_eq_single (iterSrcIdx kmax n p.1) fun k' hk' ↦
        Finset.sum_eq_zero fun j _ ↦ by simp [matA_pow_apply_of_pos kmax M hn, hk']]
      rw [Fintype.sum_eq_single (Fin.last M) fun j hj ↦ by
        simp [matA_pow_apply_of_pos kmax M hn, hj]]
      simp [matA_pow_apply_of_pos kmax M hn]
    exact hrow.le

/-- Asymptotic limit matrix `A^∞` from `sec_convergence_analysis.tex:258-272`. -/
def matAInf (kmax M : ℕ) :
    Matrix (Fin (kmax + 1) × Fin (M + 1)) (Fin (kmax + 1) × Fin (M + 1)) ℝ :=
  Matrix.of fun p q ↦
    if q.1 = (if p.1.1 = 0 then 0 else Fin.last kmax) ∧ q.2 = Fin.last M then 1 else 0

/-- Definitional unfolding of `matAInf`. -/
lemma matAInf_def (kmax M : ℕ) :
    matAInf kmax M =
      Matrix.of fun p q ↦
        if q.1 = (if p.1.1 = 0 then 0 else Fin.last kmax) ∧ q.2 = Fin.last M then 1 else 0 := by rfl

@[simp, grind =] lemma matAInf_apply (kmax M : ℕ) (k k' : Fin (kmax + 1)) (l j : Fin (M + 1)) :
    matAInf kmax M (k, l) (k', j) =
      if k' = (if k.1 = 0 then 0 else Fin.last kmax) ∧ j = Fin.last M then 1 else 0 := by rfl

/-- Exact stabilization `A^j = A^∞` for all `j ≥ max 1 (kmax - 1)` (with sharp threshold guarding
the boundary `(kmax, j) = (1, 0)` noted in `README.md#formalization-notes`). -/
theorem matA_pow_eq_matAInf (kmax M j : ℕ) (hj : max 1 (kmax - 1) ≤ j) :
    matA kmax M ^ j = matAInf kmax M := by
  have hjpos : 0 < j := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left _ _) hj)
  have hjk : kmax - 1 ≤ j := le_trans (le_max_right _ _) hj
  ext ⟨k, l⟩ ⟨k', m⟩
  rw [matA_pow_apply_of_pos kmax M hjpos, matAInf_apply]
  have hidx : iterSrcIdx kmax j k = if k.1 = 0 then 0 else Fin.last kmax := by
    by_cases hk0 : k.1 = 0
    · have hkzero : k = 0 := Fin.ext hk0
      subst hkzero
      simp
    · rw [ite_eq_right fun h ↦ absurd h hk0]
      ext
      rw [iterSrcIdx_val_of_ne_zero j hk0]
      simp [Fin.val_last]
      omega
  rw [hidx]

/-- Block explicit-flux matrix `B_E` in `sec_convergence_analysis.tex:30-33`. -/
def matBE {M : ℕ} (T : TwoDerivativeButcherTableau (M + 1)) (kmax : ℕ) :
    Matrix (Fin (kmax + 1) × Fin (M + 1)) (Fin (kmax + 1) × Fin (M + 1)) ℝ :=
  Matrix.of fun (k, l) (k', j) ↦
    if k.1 = 0 then (if k'.1 = 0 ∧ j = 0 then T.nodes l else 0)
    else if l = 0 then 0
    else if k'.1 + 1 = k.1 then T.matrix1 l j
    else 0

/-- Definitional unfolding of `matBE`. -/
lemma matBE_def {M : ℕ} (T : TwoDerivativeButcherTableau (M + 1)) (kmax : ℕ) :
    matBE T kmax =
      Matrix.of fun (k, l) (k', j) ↦
        if k.1 = 0 then (if k'.1 = 0 ∧ j = 0 then T.nodes l else 0)
        else if l = 0 then 0
        else if k'.1 + 1 = k.1 then T.matrix1 l j
        else 0 := by rfl

@[simp, grind =] lemma matBE_apply {M : ℕ} (T : TwoDerivativeButcherTableau (M + 1)) (kmax : ℕ)
    (k k' : Fin (kmax + 1)) (l j : Fin (M + 1)) :
    matBE T kmax (k, l) (k', j) =
      if k.1 = 0 then (if k'.1 = 0 ∧ j = 0 then T.nodes l else 0)
      else if l = 0 then 0
      else if k'.1 + 1 = k.1 then T.matrix1 l j
      else 0 := by rfl

/-- Block implicit-flux matrix `B_I` in `sec_convergence_analysis.tex:30-33`. -/
def matBI {M : ℕ} (T : TwoDerivativeButcherTableau (M + 1)) (kmax : ℕ) :
    Matrix (Fin (kmax + 1) × Fin (M + 1)) (Fin (kmax + 1) × Fin (M + 1)) ℝ :=
  Matrix.of fun (k, l) (k', j) ↦
    if k.1 = 0 then (if k'.1 = 0 ∧ j = l then T.nodes l else 0)
    else if l = 0 then 0
    else if k' = k ∧ j = l then 1
    else if k'.1 + 1 = k.1 then T.matrix1 l j - (if j = l then 1 else 0)
    else 0

/-- Definitional unfolding of `matBI`. -/
lemma matBI_def {M : ℕ} (T : TwoDerivativeButcherTableau (M + 1)) (kmax : ℕ) :
    matBI T kmax =
      Matrix.of fun (k, l) (k', j) ↦
        if k.1 = 0 then (if k'.1 = 0 ∧ j = l then T.nodes l else 0)
        else if l = 0 then 0
        else if k' = k ∧ j = l then 1
        else if k'.1 + 1 = k.1 then T.matrix1 l j - (if j = l then 1 else 0)
        else 0 := by rfl

@[simp, grind =] lemma matBI_apply {M : ℕ} (T : TwoDerivativeButcherTableau (M + 1)) (kmax : ℕ)
    (k k' : Fin (kmax + 1)) (l j : Fin (M + 1)) :
    matBI T kmax (k, l) (k', j) =
      if k.1 = 0 then (if k'.1 = 0 ∧ j = l then T.nodes l else 0)
      else if l = 0 then 0
      else if k' = k ∧ j = l then 1
      else if k'.1 + 1 = k.1 then T.matrix1 l j - (if j = l then 1 else 0)
      else 0 := by rfl

/-- Block second-derivative explicit-flux matrix `\tilde B_E` in
`sec_convergence_analysis.tex:30-33`. -/
def matTildeBE {M : ℕ} (T : TwoDerivativeButcherTableau (M + 1)) (kmax : ℕ) :
    Matrix (Fin (kmax + 1) × Fin (M + 1)) (Fin (kmax + 1) × Fin (M + 1)) ℝ :=
  Matrix.of fun (k, l) (k', j) ↦
    if k.1 = 0 then (if k'.1 = 0 ∧ j = 0 then T.nodes l ^ 2 else 0)
    else if l = 0 then 0
    else if k'.1 + 1 = k.1 then 2 * T.matrix2 l j
    else 0

/-- Definitional unfolding of `matTildeBE`. -/
lemma matTildeBE_def {M : ℕ} (T : TwoDerivativeButcherTableau (M + 1)) (kmax : ℕ) :
    matTildeBE T kmax =
      Matrix.of fun (k, l) (k', j) ↦
        if k.1 = 0 then (if k'.1 = 0 ∧ j = 0 then T.nodes l ^ 2 else 0)
        else if l = 0 then 0
        else if k'.1 + 1 = k.1 then 2 * T.matrix2 l j
        else 0 := by rfl

@[simp, grind =] lemma matTildeBE_apply {M : ℕ} (T : TwoDerivativeButcherTableau (M + 1))
    (kmax : ℕ) (k k' : Fin (kmax + 1)) (l j : Fin (M + 1)) :
    matTildeBE T kmax (k, l) (k', j) =
      if k.1 = 0 then (if k'.1 = 0 ∧ j = 0 then T.nodes l ^ 2 else 0)
      else if l = 0 then 0
      else if k'.1 + 1 = k.1 then 2 * T.matrix2 l j
      else 0 := by rfl

/-- Block second-derivative implicit-flux matrix `\tilde B_I` in
`sec_convergence_analysis.tex:30-33`. -/
def matTildeBI {M : ℕ} (T : TwoDerivativeButcherTableau (M + 1)) (kmax : ℕ) :
    Matrix (Fin (kmax + 1) × Fin (M + 1)) (Fin (kmax + 1) × Fin (M + 1)) ℝ :=
  Matrix.of fun (k, l) (k', j) ↦
    if k.1 = 0 then (if k'.1 = 0 ∧ j = l then -(T.nodes l ^ 2) else 0)
    else if l = 0 then 0
    else if k' = k ∧ j = l then -1
    else if k'.1 + 1 = k.1 then 2 * T.matrix2 l j + (if j = l then 1 else 0)
    else 0

/-- Definitional unfolding of `matTildeBI`. -/
lemma matTildeBI_def {M : ℕ} (T : TwoDerivativeButcherTableau (M + 1)) (kmax : ℕ) :
    matTildeBI T kmax =
      Matrix.of fun (k, l) (k', j) ↦
        if k.1 = 0 then (if k'.1 = 0 ∧ j = l then -(T.nodes l ^ 2) else 0)
        else if l = 0 then 0
        else if k' = k ∧ j = l then -1
        else if k'.1 + 1 = k.1 then 2 * T.matrix2 l j + (if j = l then 1 else 0)
        else 0 := by rfl

@[simp, grind =] lemma matTildeBI_apply {M : ℕ} (T : TwoDerivativeButcherTableau (M + 1))
    (kmax : ℕ) (k k' : Fin (kmax + 1)) (l j : Fin (M + 1)) :
    matTildeBI T kmax (k, l) (k', j) =
      if k.1 = 0 then (if k'.1 = 0 ∧ j = l then -(T.nodes l ^ 2) else 0)
      else if l = 0 then 0
      else if k' = k ∧ j = l then -1
      else if k'.1 + 1 = k.1 then 2 * T.matrix2 l j + (if j = l then 1 else 0)
      else 0 := by rfl

/-- Row `(0, l)` evaluation of `matBE *ᵥ v`. -/
@[simp, grind =] theorem matBE_mulVec_zero {M : ℕ} (T : TwoDerivativeButcherTableau (M + 1))
    (kmax : ℕ) (v : Fin (kmax + 1) × Fin (M + 1) → ℝ) (l : Fin (M + 1)) :
    (matBE T kmax *ᵥ v) (0, l) = T.nodes l * v (0, 0) := by
  change ∑ q : Fin (kmax + 1) × Fin (M + 1), matBE T kmax (0, l) q * v q = _
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single (0 : Fin (kmax + 1)) fun k' hk' ↦ Finset.sum_eq_zero fun j _ ↦ by
    have hk1 : k'.1 ≠ 0 := fun h ↦ hk' (Fin.ext h)
    simp [hk1]]
  rw [Fintype.sum_eq_single (0 : Fin (M + 1)) fun j hj ↦ by simp [hj]]
  simp

/-- Row `(m.succ, 0)` evaluation of `matBE *ᵥ v`. -/
@[simp, grind =] theorem matBE_mulVec_succ_zero {M : ℕ} (T : TwoDerivativeButcherTableau (M + 1))
    (kmax : ℕ) (v : Fin (kmax + 1) × Fin (M + 1) → ℝ) (m : Fin kmax) :
    (matBE T kmax *ᵥ v) (m.succ, 0) = 0 := by
  change ∑ q : Fin (kmax + 1) × Fin (M + 1), matBE T kmax (m.succ, 0) q * v q = 0
  exact Finset.sum_eq_zero fun ⟨k', j⟩ _ ↦ by simp

/-- Row `(m.succ, l)` (`l ≠ 0`) evaluation of `matBE *ᵥ v`. -/
@[simp, grind =] theorem matBE_mulVec_succ_ne_zero {M : ℕ} (T : TwoDerivativeButcherTableau (M + 1))
    (kmax : ℕ) (v : Fin (kmax + 1) × Fin (M + 1) → ℝ) (m : Fin kmax) {l : Fin (M + 1)}
    (hl : l ≠ 0) :
    (matBE T kmax *ᵥ v) (m.succ, l) = ∑ j : Fin (M + 1), T.matrix1 l j * v (m.castSucc, j) := by
  change ∑ q : Fin (kmax + 1) × Fin (M + 1), matBE T kmax (m.succ, l) q * v q = _
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single m.castSucc fun k' hk' ↦ Finset.sum_eq_zero fun j _ ↦ by
    have hne : k'.1 ≠ m.1 := fun h ↦ hk' (Fin.ext (by simpa using h))
    simp [hl, hne]]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [hl]

/-- Row `(0, l)` evaluation of `matBI *ᵥ v`. -/
@[simp, grind =] theorem matBI_mulVec_zero {M : ℕ} (T : TwoDerivativeButcherTableau (M + 1))
    (kmax : ℕ) (v : Fin (kmax + 1) × Fin (M + 1) → ℝ) (l : Fin (M + 1)) :
    (matBI T kmax *ᵥ v) (0, l) = T.nodes l * v (0, l) := by
  change ∑ q : Fin (kmax + 1) × Fin (M + 1), matBI T kmax (0, l) q * v q = _
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single (0 : Fin (kmax + 1)) fun k' hk' ↦ Finset.sum_eq_zero fun j _ ↦ by
    have hk1 : k'.1 ≠ 0 := fun h ↦ hk' (Fin.ext h)
    simp [hk1]]
  rw [Fintype.sum_eq_single l fun j hj ↦ by simp [hj]]
  simp

/-- Row `(m.succ, 0)` evaluation of `matBI *ᵥ v`. -/
@[simp, grind =] theorem matBI_mulVec_succ_zero {M : ℕ} (T : TwoDerivativeButcherTableau (M + 1))
    (kmax : ℕ) (v : Fin (kmax + 1) × Fin (M + 1) → ℝ) (m : Fin kmax) :
    (matBI T kmax *ᵥ v) (m.succ, 0) = 0 := by
  change ∑ q : Fin (kmax + 1) × Fin (M + 1), matBI T kmax (m.succ, 0) q * v q = 0
  exact Finset.sum_eq_zero fun ⟨k', j⟩ _ ↦ by simp

/-- Row `(m.succ, l)` (`l ≠ 0`) evaluation of `matBI *ᵥ v`. -/
@[simp, grind =] theorem matBI_mulVec_succ_ne_zero {M : ℕ} (T : TwoDerivativeButcherTableau (M + 1))
    (kmax : ℕ) (v : Fin (kmax + 1) × Fin (M + 1) → ℝ) (m : Fin kmax) {l : Fin (M + 1)}
    (hl : l ≠ 0) :
    (matBI T kmax *ᵥ v) (m.succ, l) =
      v (m.succ, l) - v (m.castSucc, l) +
        ∑ j : Fin (M + 1), T.matrix1 l j * v (m.castSucc, j) := by
  change ∑ q : Fin (kmax + 1) × Fin (M + 1), matBI T kmax (m.succ, l) q * v q = _
  rw [Fintype.sum_prod_type]
  have hcast_ne_succ : m.castSucc ≠ m.succ := Fin.ne_of_lt Fin.castSucc_lt_succ
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m.succ),
    ← Finset.add_sum_erase (Finset.univ.erase m.succ) _
      (Finset.mem_erase.mpr ⟨hcast_ne_succ, Finset.mem_univ _⟩)]
  have hsucc : ∑ j : Fin (M + 1), matBI T kmax (m.succ, l) (m.succ, j) * v (m.succ, j) =
      v (m.succ, l) := by
    rw [Fintype.sum_eq_single l fun j hj ↦ by simp [hl, hj]]
    simp [hl]
  have hcast : ∑ j : Fin (M + 1), matBI T kmax (m.succ, l) (m.castSucc, j) * v (m.castSucc, j) =
      -v (m.castSucc, l) + ∑ j : Fin (M + 1), T.matrix1 l j * v (m.castSucc, j) := by
    have hterm : ∀ j : Fin (M + 1),
        matBI T kmax (m.succ, l) (m.castSucc, j) * v (m.castSucc, j) =
          T.matrix1 l j * v (m.castSucc, j) -
            (if j = l then v (m.castSucc, l) else 0) := fun j ↦ by
      rw [matBI_apply]
      have hm0 : (m.succ).1 ≠ 0 := Nat.succ_ne_zero m.1
      have hm1 : (m.castSucc).1 + 1 = (m.succ).1 := by simp
      simp only [hm0, ite_false, hl, hcast_ne_succ, false_and, hm1, ite_true]
      split_ifs with hjl <;> [subst hjl; skip] <;> ring
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    ring
  have hrest : ∑ k' ∈ (Finset.univ.erase m.succ).erase m.castSucc,
      ∑ j : Fin (M + 1), matBI T kmax (m.succ, l) (k', j) * v (k', j) = 0 := by
    refine Finset.sum_eq_zero fun k' hk' ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hk'
    have h1 : k' ≠ m.castSucc := hk'.1
    have h2 : k' ≠ m.succ := hk'.2.1
    have hne : k'.1 ≠ m.1 := fun h ↦ h1 (Fin.ext (by simpa using h))
    simp [hl, h2, hne]
  rw [hsucc, hcast, hrest]
  ring

/-- Row `(0, l)` evaluation of `matTildeBE *ᵥ v`. -/
@[simp, grind =] theorem matTildeBE_mulVec_zero {M : ℕ}
    (T : TwoDerivativeButcherTableau (M + 1)) (kmax : ℕ)
    (v : Fin (kmax + 1) × Fin (M + 1) → ℝ) (l : Fin (M + 1)) :
    (matTildeBE T kmax *ᵥ v) (0, l) = T.nodes l ^ 2 * v (0, 0) := by
  change ∑ q : Fin (kmax + 1) × Fin (M + 1), matTildeBE T kmax (0, l) q * v q = _
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single (0 : Fin (kmax + 1)) fun k' hk' ↦ Finset.sum_eq_zero fun j _ ↦ by
    have hk1 : k'.1 ≠ 0 := fun h ↦ hk' (Fin.ext h)
    simp [hk1]]
  rw [Fintype.sum_eq_single (0 : Fin (M + 1)) fun j hj ↦ by simp [hj]]
  simp

/-- Row `(m.succ, 0)` evaluation of `matTildeBE *ᵥ v`. -/
@[simp, grind =] theorem matTildeBE_mulVec_succ_zero {M : ℕ}
    (T : TwoDerivativeButcherTableau (M + 1)) (kmax : ℕ)
    (v : Fin (kmax + 1) × Fin (M + 1) → ℝ) (m : Fin kmax) :
    (matTildeBE T kmax *ᵥ v) (m.succ, 0) = 0 := by
  change ∑ q : Fin (kmax + 1) × Fin (M + 1), matTildeBE T kmax (m.succ, 0) q * v q = 0
  exact Finset.sum_eq_zero fun ⟨k', j⟩ _ ↦ by simp

/-- Row `(m.succ, l)` (`l ≠ 0`) evaluation of `matTildeBE *ᵥ v`. -/
@[simp, grind =] theorem matTildeBE_mulVec_succ_ne_zero {M : ℕ}
    (T : TwoDerivativeButcherTableau (M + 1)) (kmax : ℕ)
    (v : Fin (kmax + 1) × Fin (M + 1) → ℝ) (m : Fin kmax) {l : Fin (M + 1)} (hl : l ≠ 0) :
    (matTildeBE T kmax *ᵥ v) (m.succ, l) =
      2 * ∑ j : Fin (M + 1), T.matrix2 l j * v (m.castSucc, j) := by
  change ∑ q : Fin (kmax + 1) × Fin (M + 1), matTildeBE T kmax (m.succ, l) q * v q = _
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single m.castSucc fun k' hk' ↦ Finset.sum_eq_zero fun j _ ↦ by
    have hne : k'.1 ≠ m.1 := fun h ↦ hk' (Fin.ext (by simpa using h))
    simp [hl, hne]]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [hl, mul_assoc]

/-- Row `(0, l)` evaluation of `matTildeBI *ᵥ v`. -/
@[simp, grind =] theorem matTildeBI_mulVec_zero {M : ℕ}
    (T : TwoDerivativeButcherTableau (M + 1)) (kmax : ℕ)
    (v : Fin (kmax + 1) × Fin (M + 1) → ℝ) (l : Fin (M + 1)) :
    (matTildeBI T kmax *ᵥ v) (0, l) = -(T.nodes l ^ 2 * v (0, l)) := by
  change ∑ q : Fin (kmax + 1) × Fin (M + 1), matTildeBI T kmax (0, l) q * v q = _
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single (0 : Fin (kmax + 1)) fun k' hk' ↦ Finset.sum_eq_zero fun j _ ↦ by
    have hk1 : k'.1 ≠ 0 := fun h ↦ hk' (Fin.ext h)
    simp [hk1]]
  rw [Fintype.sum_eq_single l fun j hj ↦ by simp [hj]]
  simp

/-- Row `(m.succ, 0)` evaluation of `matTildeBI *ᵥ v`. -/
@[simp, grind =] theorem matTildeBI_mulVec_succ_zero {M : ℕ}
    (T : TwoDerivativeButcherTableau (M + 1)) (kmax : ℕ)
    (v : Fin (kmax + 1) × Fin (M + 1) → ℝ) (m : Fin kmax) :
    (matTildeBI T kmax *ᵥ v) (m.succ, 0) = 0 := by
  change ∑ q : Fin (kmax + 1) × Fin (M + 1), matTildeBI T kmax (m.succ, 0) q * v q = 0
  exact Finset.sum_eq_zero fun ⟨k', j⟩ _ ↦ by simp

/-- Row `(m.succ, l)` (`l ≠ 0`) evaluation of `matTildeBI *ᵥ v`. -/
@[simp, grind =] theorem matTildeBI_mulVec_succ_ne_zero {M : ℕ}
    (T : TwoDerivativeButcherTableau (M + 1)) (kmax : ℕ)
    (v : Fin (kmax + 1) × Fin (M + 1) → ℝ) (m : Fin kmax) {l : Fin (M + 1)} (hl : l ≠ 0) :
    (matTildeBI T kmax *ᵥ v) (m.succ, l) =
      -(v (m.succ, l) - v (m.castSucc, l)) +
        2 * ∑ j : Fin (M + 1), T.matrix2 l j * v (m.castSucc, j) := by
  change ∑ q : Fin (kmax + 1) × Fin (M + 1), matTildeBI T kmax (m.succ, l) q * v q = _
  rw [Fintype.sum_prod_type]
  have hcast_ne_succ : m.castSucc ≠ m.succ := Fin.ne_of_lt Fin.castSucc_lt_succ
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m.succ),
    ← Finset.add_sum_erase (Finset.univ.erase m.succ) _
      (Finset.mem_erase.mpr ⟨hcast_ne_succ, Finset.mem_univ _⟩)]
  have hsucc :
      ∑ j : Fin (M + 1), matTildeBI T kmax (m.succ, l) (m.succ, j) * v (m.succ, j) =
        -v (m.succ, l) := by
    rw [Fintype.sum_eq_single l fun j hj ↦ by simp [hl, hj]]
    simp [hl]
  have hcast :
      ∑ j : Fin (M + 1), matTildeBI T kmax (m.succ, l) (m.castSucc, j) * v (m.castSucc, j) =
        v (m.castSucc, l) + 2 * ∑ j : Fin (M + 1), T.matrix2 l j * v (m.castSucc, j) := by
    have hterm : ∀ j : Fin (M + 1),
        matTildeBI T kmax (m.succ, l) (m.castSucc, j) * v (m.castSucc, j) =
          2 * (T.matrix2 l j * v (m.castSucc, j)) +
            (if j = l then v (m.castSucc, l) else 0) := fun j ↦ by
      rw [matTildeBI_apply]
      have hm0 : (m.succ).1 ≠ 0 := Nat.succ_ne_zero m.1
      have hm1 : (m.castSucc).1 + 1 = (m.succ).1 := by simp
      simp only [hm0, ite_false, hl, hcast_ne_succ, false_and, hm1, ite_true]
      split_ifs with hjl <;> [subst hjl; skip] <;> ring
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true, ← Finset.mul_sum]
    ring
  have hrest : ∑ k' ∈ (Finset.univ.erase m.succ).erase m.castSucc,
      ∑ j : Fin (M + 1), matTildeBI T kmax (m.succ, l) (k', j) * v (k', j) = 0 := by
    refine Finset.sum_eq_zero fun k' hk' ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hk'
    have h1 : k' ≠ m.castSucc := hk'.1
    have h2 : k' ≠ m.succ := hk'.2.1
    have hne : k'.1 ≠ m.1 := fun h ↦ h1 (Fin.ext (by simpa using h))
    simp [hl, h2, hne]
  rw [hsucc, hcast, hrest]
  ring

/-- Corollary `` (`sec_convergence_analysis.tex:76-81`): uniform boundedness
of `‖A^j B_E‖`, `‖A^j B_I‖`, `‖A^j \tilde B_E‖`, `‖A^j \tilde B_I‖` for all `j : ℕ`. -/
theorem exists_norm_matA_pow_mul_matB_le {M : ℕ} (T : TwoDerivativeButcherTableau (M + 1))
    (kmax : ℕ) :
    ∃ C : ℝ, ∀ j : ℕ,
      ‖matA kmax M ^ j * matBE T kmax‖ ≤ C ∧
      ‖matA kmax M ^ j * matBI T kmax‖ ≤ C ∧
      ‖matA kmax M ^ j * matTildeBE T kmax‖ ≤ C ∧
      ‖matA kmax M ^ j * matTildeBI T kmax‖ ≤ C := by
  refine ⟨max ‖matBE T kmax‖ (max ‖matBI T kmax‖
    (max ‖matTildeBE T kmax‖ ‖matTildeBI T kmax‖)), fun j ↦ ?_⟩
  have hA := norm_matA_pow_le kmax M j
  have hbnd (X : Matrix (Fin (kmax + 1) × Fin (M + 1)) (Fin (kmax + 1) × Fin (M + 1)) ℝ) :
      ‖matA kmax M ^ j * X‖ ≤ ‖X‖ :=
    (Matrix.linfty_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hA)
  exact ⟨(hbnd _).trans (le_max_left _ _),
    (hbnd _).trans (le_trans (le_max_left _ _) (le_max_right _ _)),
    (hbnd _).trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))),
    (hbnd _).trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))⟩

private lemma sum_mul_add {n : ℕ} (c f g : Fin n → ℝ) :
    ∑ j : Fin n, c j * (f j + g j) =
      (∑ j : Fin n, c j * f j) + ∑ j : Fin n, c j * g j := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ mul_add (c j) (f j) (g j)

/-- Equivalence (`sec_convergence_analysis.tex:30-33`) between `IsHBPCStep` and the one-step
general-linear matrix system when `T.nodes 0 = 0`. -/
theorem isHBPCStep_iff_matrix_eq {M : ℕ} {ode : SplitODE ℝ}
    {T : TwoDerivativeButcherTableau (M + 1)} (hc0 : T.nodes 0 = 0) {kmax : ℕ} {dt : ℝ}
    {wPrevLast : Fin (kmax + 1) → ℝ} {W : Fin (kmax + 1) → Fin (M + 1) → ℝ} :
    IsHBPCStep ode T kmax dt wPrevLast W ↔
      stateVec W =
        matA kmax M *ᵥ stateVec (fun k _ ↦ wPrevLast k) +
          dt • (matBE T kmax *ᵥ (ode.phiE ∘ stateVec W) +
            matBI T kmax *ᵥ (ode.phiI ∘ stateVec W)) +
          (dt ^ 2 / 2) • (matTildeBE T kmax *ᵥ (ode.dPhie ∘ stateVec W) +
            matTildeBI T kmax *ᵥ (ode.dPhii ∘ stateVec W)) := by
  constructor
  · intro hstep
    rw [isHBPCStep_iff] at hstep
    rcases hstep with ⟨hpred, hcorr⟩
    rw [isHBPCPredict_iff] at hpred
    have hy00 : W 0 0 = wPrevLast 0 := by
      have h0 := hpred 0
      simpa [hbpcPredictMap_apply, hc0] using h0.symm
    ext ⟨k, l⟩
    induction k using Fin.cases with
    | zero =>
      have hl := hpred l
      simp only [stateVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, matA_mulVec_apply,
        matASrcIdx_zero, matBE_mulVec_zero, matBI_mulVec_zero, matTildeBE_mulVec_zero,
        matTildeBI_mulVec_zero, Function.comp_apply, hy00]
      conv_lhs => rw [← hl, hbpcPredictMap_apply]
      simp only [smul_eq_mul]
      ring
    | succ m =>
      by_cases hl : l = 0
      · subst hl
        simp only [stateVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          matA_mulVec_apply, matASrcIdx_succ, matBE_mulVec_succ_zero, matBI_mulVec_succ_zero,
          matTildeBE_mulVec_succ_zero, matTildeBI_mulVec_succ_zero]
        have h0 := isHBPCCorrect_iff.mp (hcorr m) 0
        rw [hbpcCorrectMap_apply_zero] at h0
        linarith
      · simp only [stateVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          matA_mulVec_apply, matASrcIdx_succ, matBE_mulVec_succ_ne_zero _ _ _ _ hl,
          matBI_mulVec_succ_ne_zero _ _ _ _ hl, matTildeBE_mulVec_succ_ne_zero _ _ _ _ hl,
          matTildeBI_mulVec_succ_ne_zero _ _ _ _ hl, Function.comp_apply]
        have hml := isHBPCCorrect_iff.mp (hcorr m) l
        rw [hbpcCorrectMap_apply_ne_zero _ _ _ _ _ hl, rkQuad_apply] at hml
        simp only [SplitODE.phi_apply, SplitODE.dotPhi_apply, smul_eq_mul] at hml
        rw [sum_mul_add (fun j ↦ T.matrix1 l j), sum_mul_add (fun j ↦ T.matrix2 l j)] at hml
        conv_lhs => rw [← hml]
        ring
  · intro hmat
    have hy00 : W 0 0 = wPrevLast 0 := by
      have h00 := congr_fun hmat (0, 0)
      simpa [hc0] using h00
    rw [isHBPCStep_iff]
    refine ⟨?_, fun m ↦ isHBPCCorrect_iff.mpr fun l ↦ ?_⟩
    · rw [isHBPCPredict_iff]
      intro l
      have h0l := congr_fun hmat (0, l)
      simp only [stateVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        matA_mulVec_apply, matASrcIdx_zero, matBE_mulVec_zero, matBI_mulVec_zero,
        matTildeBE_mulVec_zero, matTildeBI_mulVec_zero, Function.comp_apply, hy00] at h0l
      rw [hbpcPredictMap_apply]
      simp only [smul_eq_mul]
      conv_rhs => rw [h0l]
      ring
    · by_cases hl : l = 0
      · subst hl
        have hm0 := congr_fun hmat (m.succ, 0)
        simp only [stateVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          matA_mulVec_apply, matASrcIdx_succ, matBE_mulVec_succ_zero, matBI_mulVec_succ_zero,
          matTildeBE_mulVec_succ_zero, matTildeBI_mulVec_succ_zero] at hm0
        rw [hbpcCorrectMap_apply_zero]
        linarith
      · have hml := congr_fun hmat (m.succ, l)
        simp only [stateVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          matA_mulVec_apply, matASrcIdx_succ, matBE_mulVec_succ_ne_zero _ _ _ _ hl,
          matBI_mulVec_succ_ne_zero _ _ _ _ hl, matTildeBE_mulVec_succ_ne_zero _ _ _ _ hl,
          matTildeBI_mulVec_succ_ne_zero _ _ _ _ hl, Function.comp_apply] at hml
        rw [hbpcCorrectMap_apply_ne_zero _ _ _ _ _ hl, rkQuad_apply]
        simp only [SplitODE.phi_apply, SplitODE.dotPhi_apply, smul_eq_mul]
        rw [sum_mul_add (fun j ↦ T.matrix1 l j), sum_mul_add (fun j ↦ T.matrix2 l j)]
        conv_rhs => rw [hml]
        ring

end StateAndMatrices

/-! ### Blockwise Error Norms and Shifted Matrix Action -/

section BlockErrorHelpers

/-- Blockwise supremum norm `\eps_k := ‖v(k, ·)‖_∞` of block `k` in a state vector `v`. -/
noncomputable def blockError {kmax M : ℕ} (v : Fin (kmax + 1) × Fin (M + 1) → ℝ)
    (k : Fin (kmax + 1)) : ℝ :=
  ‖fun l : Fin (M + 1) ↦ v (k, l)‖

/-- Definitional unfolding of `blockError`. -/
lemma blockError_def {kmax M : ℕ} (v : Fin (kmax + 1) × Fin (M + 1) → ℝ) (k : Fin (kmax + 1)) :
    blockError v k = ‖fun l : Fin (M + 1) ↦ v (k, l)‖ := by rfl

@[simp, grind =] lemma blockError_apply {kmax M : ℕ}
    (v : Fin (kmax + 1) × Fin (M + 1) → ℝ) (k : Fin (kmax + 1)) :
    blockError v k = ‖fun l : Fin (M + 1) ↦ v (k, l)‖ := by rfl

/-- Nonnegativity of `blockError`. -/
theorem blockError_nonneg {kmax M : ℕ} (v : Fin (kmax + 1) × Fin (M + 1) → ℝ)
    (k : Fin (kmax + 1)) : 0 ≤ blockError v k :=
  norm_nonneg _

/-- Entry bound `|v (k, l)| ≤ blockError v k`. -/
theorem abs_le_blockError {kmax M : ℕ} (v : Fin (kmax + 1) × Fin (M + 1) → ℝ)
    (k : Fin (kmax + 1)) (l : Fin (M + 1)) :
    |v (k, l)| ≤ blockError v k := by
  simpa [blockError_apply, Real.norm_eq_abs] using norm_le_pi_norm (fun j ↦ v (k, j)) l

/-- Block error is bounded by the full vector norm. -/
theorem blockError_le_norm {kmax M : ℕ} (v : Fin (kmax + 1) × Fin (M + 1) → ℝ)
    (k : Fin (kmax + 1)) :
    blockError v k ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun l ↦ ?_
  exact norm_le_pi_norm v (k, l)

/-- Full vector norm bounded by a uniform bound on all `blockError`s. -/
theorem norm_le_of_forall_blockError_le {kmax M : ℕ} (v : Fin (kmax + 1) × Fin (M + 1) → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ k : Fin (kmax + 1), blockError v k ≤ B) :
    ‖v‖ ≤ B := by
  refine (pi_norm_le_iff_of_nonneg hB).2 fun ⟨k, l⟩ ↦ ?_
  simpa only [Real.norm_eq_abs] using (abs_le_blockError v k l).trans (h k)

/-- Row `(k, l)` of `(matA ^ j * X) *ᵥ v` reads row `(k, l)` of `X *ᵥ v` when `j = 0`, and
row `(iterSrcIdx kmax j k, Fin.last M)` of `X *ᵥ v` when `0 < j`. -/
theorem matA_pow_mul_mulVec_apply {kmax M : ℕ} (j : ℕ)
    (X : Matrix (Fin (kmax + 1) × Fin (M + 1)) (Fin (kmax + 1) × Fin (M + 1)) ℝ)
    (v : Fin (kmax + 1) × Fin (M + 1) → ℝ) (k : Fin (kmax + 1)) (l : Fin (M + 1)) :
    ((matA kmax M ^ j * X) *ᵥ v) (k, l) =
      if j = 0 then (X *ᵥ v) (k, l) else (X *ᵥ v) (iterSrcIdx kmax j k, Fin.last M) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · rw [← Matrix.mulVec_mulVec, matA_pow_mulVec_apply_of_pos kmax M hj]
    simp [hj.ne']

end BlockErrorHelpers

end Papers.arxiv_2101_07846
