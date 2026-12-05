module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
D. Maran, "A note on the article 'On Exploiting Spectral Properties for Solving MDP with Large
State Space'", arXiv:2107.08488 (v1), https://arxiv.org/abs/2107.08488. Original paper copyright
(c) 2021 D. Maran, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import «Papers».arxiv_2107_08488.SpectralValueIteration

/-!
# Refutations of False Paper Claims and Standing-Hypothesis Non-Vacuity

Formal standard-Lean-axioms refutations of the three broken
statements in D. Maran, *"A note on the article 'On Exploiting Spectral Properties for Solving MDP
with Large State Space'"* (`arXiv:2107.08488v1`), on genuine `Matrix`, `Matrix.rowStochastic`,
`Matrix.IsOrthonormalCols`, `Matrix.orthogonalGroup`, and `ProbabilityTheory.MarkovDecisionProcess`
carriers, together with standing-hypothesis non-vacuity proofs.

## Main declarations

- **Refutation of Section 2, Proposition 2.2 (`main.tex`, lines 143–146)**:
  `Papers.arxiv_2107_08488.counterexampleBaseDecreaseP`,
  `Papers.arxiv_2107_08488.counterexampleBaseDecreaseU`,
  `Papers.arxiv_2107_08488.counterexampleBaseDecrease_spec`,
  `Papers.arxiv_2107_08488.counterexampleBaseIncreaseA`,
  `Papers.arxiv_2107_08488.counterexampleBaseIncreaseU`,
  `Papers.arxiv_2107_08488.counterexampleBaseIncrease_spec`,
  `Papers.arxiv_2107_08488.not_prop_base`,
  `Papers.arxiv_2107_08488.not_prop_base_rowStochastic`,
  `Papers.arxiv_2107_08488.exists_perronRoot_compression_lt`,
  `Papers.arxiv_2107_08488.exists_perronRoot_compression_gt`.
- **Refutation of Section 3, Proposition 3.1 (`main.tex`, lines 171–173) and concluding asymptotic
  rate claim (`main.tex`, line 204)**:
  `Papers.arxiv_2107_08488.counterexampleProp3P`,
  `Papers.arxiv_2107_08488.counterexampleProp3U`,
  `Papers.arxiv_2107_08488.counterexampleProp3c`,
  `Papers.arxiv_2107_08488.counterexampleProp3_perronRoot_gt_one`,
  `Papers.arxiv_2107_08488.counterexampleProp3_not_tendsto`,
  `Papers.arxiv_2107_08488.counterexampleMdp`,
  `Papers.arxiv_2107_08488.counterexampleMdp_spec`,
  `Papers.arxiv_2107_08488.counterexampleMdp_asymptotic_rate_ne`,
  `Papers.arxiv_2107_08488.not_prop_3_1_mdp`,
  `Papers.arxiv_2107_08488.not_prop_3_1_on_Ico`,
  `Papers.arxiv_2107_08488.not_prop_3_1_of_lt_one`,
  `Papers.arxiv_2107_08488.not_asymptotic_rate_eq`.
- **Standing-hypothesis non-vacuity**:
  `Papers.arxiv_2107_08488.prop_3_1_hypotheses_nonvacuous`,
  `Papers.arxiv_2107_08488.prop_3_1_counterexample_hypotheses_nonvacuous`.

## Source correspondence

- `arXiv:2107.08488v1`, Section 2, Proposition 2.2 (`main.tex`, lines 143–146).
- `arXiv:2107.08488v1`, Section 3, Proposition 3.1 (`main.tex`, lines 171–173) and concluding
  asymptotic rate equality (`main.tex`, line 204).
- See `README.md#formalization-notes` for mathematical details and repaired special-case
  theorems in `SpectralRadius.lean` and `SpectralValueIteration.lean`.
-/

public section

open Filter Finset Matrix ProbabilityTheory
open scoped Matrix Topology

namespace Papers.arxiv_2107_08488

/-! ### 1. Refutations of Rectangular Spectral-Radius Invariance (Proposition 2.2) -/

section BaseCounterexamples

/-- `2 × 2` row-stochastic transition matrix `[[1, 0], [1, 0]]` with spectral radius `1`. -/
@[expose] def counterexampleBaseDecreaseP : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

/-- Definitional expansion of `counterexampleBaseDecreaseP`. -/
theorem counterexampleBaseDecreaseP_def :
    counterexampleBaseDecreaseP = Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0 := rfl

@[simp, grind =]
theorem counterexampleBaseDecreaseP_apply (i j : Fin 2) :
    counterexampleBaseDecreaseP i j = if j = 0 then 1 else 0 := rfl

/-- `2 × 1` orthonormal column matrix `[[0], [1]]`. -/
@[expose] def counterexampleBaseDecreaseU : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 0 else 1

/-- Definitional expansion of `counterexampleBaseDecreaseU`. -/
theorem counterexampleBaseDecreaseU_def :
    counterexampleBaseDecreaseU = Matrix.of fun i _ ↦ if i = 0 then (0 : ℝ) else 1 := rfl

@[simp, grind =]
theorem counterexampleBaseDecreaseU_apply (i : Fin 2) (j : Fin 1) :
    counterexampleBaseDecreaseU i j = if i = 0 then 0 else 1 := rfl

/-- **Counterexample to `ρ(A) ≤ ρ(Uᵀ A U)` for rectangular `U`**:
`counterexampleBaseDecreaseP` is row-stochastic (`‖P‖_∞ = 1`) and `counterexampleBaseDecreaseU`
has orthonormal columns, yet `Matrix.perronRoot (Uᵀ * P * U) = 0 < 1 = Matrix.perronRoot P`. -/
theorem counterexampleBaseDecrease_spec :
    counterexampleBaseDecreaseP ∈ Matrix.rowStochastic ℝ (Fin 2) ∧
    Matrix.linftyOpNorm counterexampleBaseDecreaseP = 1 ∧
    counterexampleBaseDecreaseU.IsOrthonormalCols ∧
    Matrix.perronRoot
        (counterexampleBaseDecreaseUᵀ * counterexampleBaseDecreaseP *
          counterexampleBaseDecreaseU) = 0 ∧
    Matrix.perronRoot counterexampleBaseDecreaseP = 1 := by
  have hsto : counterexampleBaseDecreaseP ∈ Matrix.rowStochastic ℝ (Fin 2) := by
    refine Matrix.mem_rowStochastic.mpr ⟨fun i j ↦ ?_, ?_⟩
    · fin_cases j <;> simp
    · ext i
      fin_cases i <;> simp [mulVec, dotProduct]
  have hinf : Matrix.linftyOpNorm counterexampleBaseDecreaseP = 1 :=
    linftyOpNorm_eq_one_of_rowStochastic hsto
  have hU : counterexampleBaseDecreaseU.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hcomp0 :
      counterexampleBaseDecreaseUᵀ * counterexampleBaseDecreaseP *
        counterexampleBaseDecreaseU = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hrho0 :
      Matrix.perronRoot
        (counterexampleBaseDecreaseUᵀ * counterexampleBaseDecreaseP *
          counterexampleBaseDecreaseU) = 0 := by
    rw [hcomp0, perronRoot_zero_mat]
  exact ⟨hsto, hinf, hU, hrho0, Matrix.perronRoot_eq_one_of_mem_rowStochastic hsto⟩

/-- Nilpotent `2 × 2` real matrix `[[0, 4], [0, 0]]` with spectral radius `0`. -/
@[expose] def counterexampleBaseIncreaseA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 4 else 0

/-- Definitional expansion of `counterexampleBaseIncreaseA`. -/
theorem counterexampleBaseIncreaseA_def :
    counterexampleBaseIncreaseA = Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (4 : ℝ) else 0 := rfl

@[simp, grind =]
theorem counterexampleBaseIncreaseA_apply (i j : Fin 2) :
    counterexampleBaseIncreaseA i j = if i = 0 ∧ j = 1 then 4 else 0 := rfl

/-- `2 × 1` orthonormal column matrix `[[3/5], [4/5]]`. -/
@[expose] noncomputable def counterexampleBaseIncreaseU : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 3 / 5 else 4 / 5

/-- Definitional expansion of `counterexampleBaseIncreaseU`. -/
theorem counterexampleBaseIncreaseU_def :
    counterexampleBaseIncreaseU = Matrix.of fun i _ ↦ if i = 0 then (3 / 5 : ℝ) else 4 / 5 := rfl

@[simp, grind =]
theorem counterexampleBaseIncreaseU_apply (i : Fin 2) (j : Fin 1) :
    counterexampleBaseIncreaseU i j = if i = 0 then 3 / 5 else 4 / 5 := rfl

/-- **Counterexample to `ρ(Uᵀ A U) ≤ ρ(A)` for rectangular `U`**:
`counterexampleBaseIncreaseA` is nilpotent (`Matrix.perronRoot A = 0`) and
`counterexampleBaseIncreaseU` has orthonormal columns (`Uᵀ * U = 1`), yet
`Matrix.perronRoot (Uᵀ * A * U) = 48 / 25 > 0 = Matrix.perronRoot A`. -/
theorem counterexampleBaseIncrease_spec :
    counterexampleBaseIncreaseU.IsOrthonormalCols ∧
    Matrix.perronRoot counterexampleBaseIncreaseA = 0 ∧
    Matrix.perronRoot
        (counterexampleBaseIncreaseUᵀ * counterexampleBaseIncreaseA *
          counterexampleBaseIncreaseU) = 48 / 25 := by
  have hU : counterexampleBaseIncreaseU.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hA2 : counterexampleBaseIncreaseA ^ 2 = 0 := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hAk : ∀ k : ℕ, counterexampleBaseIncreaseA ^ (k + 2) = 0 := by
    intro k
    induction k with
    | zero => exact hA2
    | succ k ih => rw [pow_succ, ih, Matrix.zero_mul]
  have hev0 :
      (fun k : ℕ ↦ (Matrix.l2OpNorm (counterexampleBaseIncreaseA ^ k)) ^ (1 / (k : ℝ))) =ᶠ[atTop]
        fun _ : ℕ ↦ (0 : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [hAk m, Matrix.l2OpNorm_zero, Real.zero_rpow (by positivity)]
  have hrhoA : Matrix.perronRoot counterexampleBaseIncreaseA = 0 :=
    tendsto_nhds_unique (tendsto_l2OpNorm_pow_one_div counterexampleBaseIncreaseA)
      (tendsto_const_nhds.congr' hev0.symm)
  have hcomp :
      counterexampleBaseIncreaseUᵀ * counterexampleBaseIncreaseA * counterexampleBaseIncreaseU =
        (48 / 25 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hsymm :
      (counterexampleBaseIncreaseUᵀ * counterexampleBaseIncreaseA *
        counterexampleBaseIncreaseU).IsSymm := by
    rw [hcomp]
    ext i j
    fin_cases i
    fin_cases j
    rfl
  have hrhoComp :
      Matrix.perronRoot
        (counterexampleBaseIncreaseUᵀ * counterexampleBaseIncreaseA *
          counterexampleBaseIncreaseU) = 48 / 25 := by
    rw [perronRoot_eq_l2OpNorm_of_isSymm hsymm, hcomp, Matrix.l2OpNorm_smul, Matrix.l2OpNorm_one,
      mul_one, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  exact ⟨hU, hrhoA, hrhoComp⟩

/-- **Refutation of Section 2, Proposition 2.2 (`main.tex`, lines 143–146)**:
it is false that `ρ(A) = ρ(Uᵀ * A * U)` for all `n × n` real matrices `A` and `n × k`
matrices `U` with orthonormal columns (`1 ≤ k ≤ n`). -/
theorem not_prop_base :
    ¬ (∀ (n k : ℕ), 1 ≤ k → k ≤ n →
      ∀ (A : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin k) ℝ),
        U.IsOrthonormalCols →
        Matrix.perronRoot A = Matrix.perronRoot (Uᵀ * A * U)) := by
  intro h
  obtain ⟨_, _, hU, h0, h1⟩ := counterexampleBaseDecrease_spec
  have heq := h 2 1 (by norm_num) (by norm_num)
    counterexampleBaseDecreaseP counterexampleBaseDecreaseU hU
  linarith

/-- **Refutation of Proposition 2.2 even restricted to row-stochastic matrices**:
`ρ(P) = ρ(Uᵀ * P * U)` still fails for `P ∈ Matrix.rowStochastic ℝ (Fin n)` and
`U : Matrix (Fin n) (Fin k) ℝ` with orthonormal columns (`1 ≤ k ≤ n`). -/
theorem not_prop_base_rowStochastic :
    ¬ (∀ (n k : ℕ), 1 ≤ k → k ≤ n →
      ∀ (P : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin k) ℝ),
        P ∈ Matrix.rowStochastic ℝ (Fin n) →
        U.IsOrthonormalCols →
        Matrix.perronRoot P = Matrix.perronRoot (Uᵀ * P * U)) := by
  intro h
  obtain ⟨hsto, _, hU, h0, h1⟩ := counterexampleBaseDecrease_spec
  have heq := h 2 1 (by norm_num) (by norm_num)
    counterexampleBaseDecreaseP counterexampleBaseDecreaseU hsto hU
  linarith

private lemma sum_fin_split2 {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℝ)
    (hf : ∀ i : Fin n, 2 ≤ (i : ℕ) → f i = 0) :
    ∑ i : Fin n, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ (⟨0, by omega⟩ : Fin n))
  have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := fun h ↦ by
    have hv := congrArg Fin.val h
    simp at hv
  have hmem : (⟨1, by omega⟩ : Fin n) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  have h2 := Finset.add_sum_erase (Finset.univ.erase ⟨0, by omega⟩) f hmem
  have hzero : ∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, f i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hi
    apply hf i
    have hne1 : (i : ℕ) ≠ 1 := fun h ↦ hi.1 (Fin.ext h)
    have hne0 : (i : ℕ) ≠ 0 := fun h ↦ hi.2.1 (Fin.ext h)
    omega
  linarith

/-- For **every** `1 ≤ k < n`, there exists a row-stochastic matrix `P` (`‖P‖_∞ = 1`) and an
`n × k` matrix `U` with orthonormal columns such that `ρ(Uᵀ P U) < ρ(P)`. -/
theorem exists_perronRoot_compression_lt (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    ∃ (P : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin k) ℝ),
      P ∈ Matrix.rowStochastic ℝ (Fin n) ∧
      Matrix.linftyOpNorm P = 1 ∧
      U.IsOrthonormalCols ∧
      Matrix.perronRoot (Uᵀ * P * U) < Matrix.perronRoot P := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ j ↦ if (j : ℕ) = 0 then 1 else 0
  let U : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) + 1 then 1 else 0
  have hsto : P ∈ Matrix.rowStochastic ℝ (Fin n) := by
    refine Matrix.mem_rowStochastic.mpr ⟨fun i j ↦ ?_, ?_⟩
    · simp only [P, Matrix.of_apply]
      split_ifs <;> norm_num
    · ext i
      simp only [P, mulVec, dotProduct, Matrix.of_apply, Pi.one_apply, mul_one]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
      · simp
      · intro j _ hj
        have hj0 : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [hj0]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
  have hinf : Matrix.linftyOpNorm P = 1 := linftyOpNorm_eq_one_of_rowStochastic hsto
  have hU : U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, U, Matrix.of_apply]
    rw [Finset.sum_eq_single (⟨(a : ℕ) + 1, by omega⟩ : Fin n)]
    · by_cases hab : a = b
      · subst hab
        simp
      · have hne : (a : ℕ) ≠ (b : ℕ) := fun h ↦ hab (Fin.ext h)
        simp [hab, hne]
    · intro i _ hi
      have hia : (i : ℕ) ≠ (a : ℕ) + 1 := fun h ↦ hi (Fin.ext h)
      simp [hia]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hPU : P * U = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [P, U, Matrix.of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hl : (l : ℕ) = 0
    · simp [hl]
    · simp [hl]
  have hcomp : Uᵀ * P * U = 0 := by
    rw [Matrix.mul_assoc, hPU, Matrix.mul_zero]
  refine ⟨P, U, hsto, hinf, hU, ?_⟩
  rw [hcomp, perronRoot_zero_mat, Matrix.perronRoot_eq_one_of_mem_rowStochastic hsto]
  exact zero_lt_one

/-- For **every** `1 ≤ k < n`, there exists a row-stochastic matrix `P` (`‖P‖_∞ = 1`) and an
`n × k` matrix `U` with orthonormal columns such that `ρ(P) < ρ(Uᵀ P U)`. -/
theorem exists_perronRoot_compression_gt (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    ∃ (P : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin k) ℝ),
      P ∈ Matrix.rowStochastic ℝ (Fin n) ∧
      Matrix.linftyOpNorm P = 1 ∧
      U.IsOrthonormalCols ∧
      Matrix.perronRoot P < Matrix.perronRoot (Uᵀ * P * U) := by
  have hn2 : 2 ≤ n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let j0 : Fin k := ⟨0, hk⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ j ↦ if (j : ℕ) = 1 then 1 else 0
  let U : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦
    if (j : ℕ) = 0 then (if (i : ℕ) = 0 then 3 / 5 else if (i : ℕ) = 1 then 4 / 5 else 0)
    else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0
  have hsto : P ∈ Matrix.rowStochastic ℝ (Fin n) := by
    refine Matrix.mem_rowStochastic.mpr ⟨fun i j ↦ ?_, ?_⟩
    · simp only [P, Matrix.of_apply]
      split_ifs <;> norm_num
    · ext i
      simp only [P, mulVec, dotProduct, Matrix.of_apply, Pi.one_apply, mul_one]
      rw [Finset.sum_eq_single i1]
      · simp [i1]
      · intro j _ hj
        have hj1 : (j : ℕ) ≠ 1 := fun h ↦ hj (Fin.ext h)
        simp [hj1]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
  have hinf : Matrix.linftyOpNorm P = 1 := linftyOpNorm_eq_one_of_rowStochastic hsto
  have hU : U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, U, Matrix.of_apply]
    by_cases ha : (a : ℕ) = 0 <;> by_cases hb : (b : ℕ) = 0
    · have hab : a = b := Fin.ext (by omega)
      simp only [hb, hab, ↓reduceIte]
      rw [sum_fin_split2 hn2]
      · norm_num
      · intro i hi
        have hi0 : (i : ℕ) ≠ 0 := by omega
        have hi1 : (i : ℕ) ≠ 1 := by omega
        simp [hi0, hi1]
    · have hab : a ≠ b := fun h ↦ hb (by rw [← h]; exact ha)
      simp only [ha, hb, hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : (i : ℕ) = (b : ℕ) + 1
      · have hi0 : (i : ℕ) ≠ 0 := by omega
        have hi1 : (i : ℕ) ≠ 1 := by omega
        simp [hi0, hi1]
      · simp [hi]
    · have hab : a ≠ b := fun h ↦ ha (by rw [h]; exact hb)
      simp only [ha, hb, hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : (i : ℕ) = (a : ℕ) + 1
      · have hi0 : (i : ℕ) ≠ 0 := by omega
        have hi1 : (i : ℕ) ≠ 1 := by omega
        simp [hi0, hi1]
      · simp [hi]
    · rw [Finset.sum_eq_single (⟨(a : ℕ) + 1, by omega⟩ : Fin n)]
      · by_cases hab : a = b
        · subst hab
          simp [ha]
        · have hne : (a : ℕ) ≠ (b : ℕ) := fun h ↦ hab (Fin.ext h)
          simp [ha, hb, hab, hne]
      · intro i _ hi
        have hia : (i : ℕ) ≠ (a : ℕ) + 1 := fun h ↦ hi (Fin.ext h)
        simp [ha, hia]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
  let B := Uᵀ * P * U
  have hPU_apply : ∀ (i : Fin n) (c : Fin k), (P * U) i c = if (c : ℕ) = 0 then 4 / 5 else 0 := by
    intro i c
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single i1]
    · by_cases hc : (c : ℕ) = 0
      · simp [P, U, i1, hc]
      · simp [P, U, i1, hc]
    · intro l _ hl
      have hl1 : (l : ℕ) ≠ 1 := fun h ↦ hl (Fin.ext h)
      simp [P, hl1]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hB_col_zero : ∀ (r c : Fin k), c ≠ j0 → B r c = 0 := by
    intro r c hc
    have hc0 : (c : ℕ) ≠ 0 := fun h ↦ hc (Fin.ext h)
    dsimp [B]
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hPU_apply i c]
    simp [hc0]
  have hB00 : B j0 j0 = 28 / 25 := by
    dsimp [B]
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [hPU_apply _ j0, Matrix.transpose_apply]
    have hj0v : (j0 : ℕ) = 0 := rfl
    simp only [hj0v, ↓reduceIte]
    rw [sum_fin_split2 hn2]
    · simp only [U, Matrix.of_apply, hj0v, ↓reduceIte]
      norm_num
    · intro i hi
      have hi0 : (i : ℕ) ≠ 0 := by omega
      have hi1 : (i : ℕ) ≠ 1 := by omega
      simp [U, hj0v, hi0, hi1]
  let w : Fin k → ℂ := fun r ↦ (B r j0 : ℂ)
  have hw_ne : w ≠ 0 := by
    intro h0
    have hval := congr_fun h0 j0
    simp only [w, hB00, Pi.zero_apply] at hval
    norm_num at hval
  have hBw : B.map Complex.ofReal *ᵥ w = ((28 / 25 : ℝ) : ℂ) • w := by
    ext r
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, w]
    rw [Finset.sum_eq_single j0]
    · rw [hB00, mul_comm]
    · intro c _ hc
      simp [hB_col_zero r c hc]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hperrB : 28 / 25 ≤ Matrix.perronRoot B := by
    have hnorm := norm_le_perronRoot_of_mulVec_eq hw_ne hBw
    simpa [Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 28 / 25)] using hnorm
  refine ⟨P, U, hsto, hinf, hU, ?_⟩
  rw [Matrix.perronRoot_eq_one_of_mem_rowStochastic hsto]
  linarith

end BaseCounterexamples

/-! ### 2. Refutations of Proposition 3.1, Concluding Rate Claim, and Standing Non-Vacuity -/

section Proposition3Counterexamples

/-- `2 × 2` row-stochastic transition matrix `[[0, 1], [0, 1]]` with `‖P‖_∞ = 1`. -/
@[expose] def counterexampleProp3P : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 0 else 1

/-- Definitional expansion of `counterexampleProp3P`. -/
theorem counterexampleProp3P_def :
    counterexampleProp3P = Matrix.of fun _ j ↦ if j = 0 then (0 : ℝ) else 1 := rfl

@[simp, grind =]
theorem counterexampleProp3P_apply (i j : Fin 2) :
    counterexampleProp3P i j = if j = 0 then 0 else 1 := rfl

/-- `2 × 1` orthonormal projection matrix `[[3/5], [4/5]]`. -/
@[expose] noncomputable def counterexampleProp3U : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 3 / 5 else 4 / 5

/-- Definitional expansion of `counterexampleProp3U`. -/
theorem counterexampleProp3U_def :
    counterexampleProp3U = Matrix.of fun i _ ↦ if i = 0 then (3 / 5 : ℝ) else 4 / 5 := rfl

@[simp, grind =]
theorem counterexampleProp3U_apply (i : Fin 2) (j : Fin 1) :
    counterexampleProp3U i j = if i = 0 then 3 / 5 else 4 / 5 := rfl

/-- Constant state-cost vector `c = (1, 1)ᵀ` on `Fin 2`. -/
@[expose] def counterexampleProp3c : Fin 2 → ℝ := fun _ ↦ 1

/-- Definitional expansion of `counterexampleProp3c`. -/
theorem counterexampleProp3c_def : counterexampleProp3c = (fun _ : Fin 2 ↦ (1 : ℝ)) := rfl

/-- `counterexampleProp3P` is row-stochastic (`∈ Matrix.rowStochastic ℝ (Fin 2)`). -/
theorem counterexampleProp3P_mem_rowStochastic :
    counterexampleProp3P ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  refine Matrix.mem_rowStochastic.mpr ⟨fun i j ↦ ?_, ?_⟩
  · fin_cases j <;> simp
  · ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- `counterexampleProp3P` has row-sum operator norm
`Matrix.linftyOpNorm counterexampleProp3P = 1`. -/
theorem counterexampleProp3P_linftyOpNorm : Matrix.linftyOpNorm counterexampleProp3P = 1 :=
  linftyOpNorm_eq_one_of_rowStochastic counterexampleProp3P_mem_rowStochastic

/-- `counterexampleProp3U` has orthonormal columns (`Uᵀ * U = 1`). -/
theorem counterexampleProp3U_isOrthonormalCols : counterexampleProp3U.IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

/-- The compressed matrix `counterexampleProp3Uᵀ * counterexampleProp3P * counterexampleProp3U`
equals `(28 / 25) • 1` and therefore has spectral radius `28 / 25 > 1`. -/
theorem counterexampleProp3_perronRoot_gt_one :
    Matrix.perronRoot
        (counterexampleProp3Uᵀ * counterexampleProp3P * counterexampleProp3U) = 28 / 25 ∧
      (1 : ℝ) <
        Matrix.perronRoot
          (counterexampleProp3Uᵀ * counterexampleProp3P * counterexampleProp3U) := by
  have hcomp :
      counterexampleProp3Uᵀ * counterexampleProp3P * counterexampleProp3U =
        (28 / 25 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hsymm :
      (counterexampleProp3Uᵀ * counterexampleProp3P * counterexampleProp3U).IsSymm := by
    rw [hcomp]
    ext i j
    fin_cases i
    fin_cases j
    rfl
  have hrho :
      Matrix.perronRoot
        (counterexampleProp3Uᵀ * counterexampleProp3P * counterexampleProp3U) = 28 / 25 := by
    rw [perronRoot_eq_l2OpNorm_of_isSymm hsymm, hcomp, Matrix.l2OpNorm_smul, Matrix.l2OpNorm_one,
      mul_one, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  exact ⟨hrho, by linarith⟩

/-- **Divergence of Algorithm (2) on `[0, 1)`**: for any `α > 25 / 28` (in particular for
`α = 19 / 20 = 0.95 ∈ [0, 1)`), the transform-domain iteration
`spectralValueIter counterexampleProp3P counterexampleProp3U counterexampleProp3c α` diverges. -/
theorem counterexampleProp3_not_tendsto {α : ℝ} (hα : 25 / 28 < α) :
    ¬ ∃ V : Fin 1 → ℝ,
      Tendsto (spectralValueIter counterexampleProp3P counterexampleProp3U counterexampleProp3c α)
        atTop (𝓝 V) := by
  rintro ⟨V, hV⟩
  have hcoord :
      Tendsto
        (fun k : ℕ ↦
          spectralValueIter counterexampleProp3P counterexampleProp3U counterexampleProp3c α k 0)
        atTop (𝓝 (V 0)) := (continuous_apply 0).tendsto V |>.comp hV
  have hstep : ∀ k : ℕ,
      spectralValueIter counterexampleProp3P counterexampleProp3U counterexampleProp3c α (k + 1)
        0 = 7 / 5 + (28 / 25 * α) *
          spectralValueIter counterexampleProp3P counterexampleProp3U counterexampleProp3c α k
            0 := by
    intro k
    rw [spectralValueIter_succ]
    simp [mulVec, dotProduct, Matrix.mul_apply, counterexampleProp3c]
    ring
  have hr : 1 < 28 / 25 * α := by linarith
  have hlower : ∀ k : ℕ,
      (7 / 5 : ℝ) * (k : ℝ) ≤
        spectralValueIter counterexampleProp3P counterexampleProp3U counterexampleProp3c α k 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hstep k, Nat.cast_succ]
      have hk0 : (0 : ℝ) ≤ (7 / 5 : ℝ) * (k : ℝ) := by positivity
      have hmul : (7 / 5 : ℝ) * (k : ℝ) ≤ (28 / 25 * α) *
          spectralValueIter counterexampleProp3P counterexampleProp3U counterexampleProp3c α k
            0 := by
        calc (7 / 5 : ℝ) * (k : ℝ)
            = 1 * ((7 / 5 : ℝ) * (k : ℝ)) := (one_mul _).symm
          _ ≤ (28 / 25 * α) * ((7 / 5 : ℝ) * (k : ℝ)) := mul_le_mul_of_nonneg_right hr.le hk0
          _ ≤ (28 / 25 * α) *
              spectralValueIter counterexampleProp3P counterexampleProp3U
                counterexampleProp3c α k 0 :=
              mul_le_mul_of_nonneg_left ih (by linarith)
      linarith
  have hev : ∀ᶠ k : ℕ in atTop,
      spectralValueIter counterexampleProp3P counterexampleProp3U counterexampleProp3c α k 0 <
        V 0 + 1 :=
    hcoord.eventually (gt_mem_nhds (by linarith : V 0 < V 0 + 1))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (|V 0| + 1)
  set k : ℕ := max N k₀
  have h1 :
      (7 / 5 : ℝ) * (k : ℝ) < V 0 + 1 :=
    (hlower k).trans_lt (hN k (le_max_left N k₀))
  have h2 : |V 0| + 1 < (k : ℝ) := hk₀.trans_le (Nat.cast_le.mpr (le_max_right N k₀))
  have hV0 : V 0 ≤ |V 0| := le_abs_self (V 0)
  linarith

/-- Genuine `ProbabilityTheory.MarkovDecisionProcess (Fin 2) Unit` realizing
`counterexampleProp3P`, unit state cost `counterexampleProp3c`, and discount factor
`19 / 20 ∈ [0.95, 1)`. -/
@[expose] noncomputable def counterexampleMdp : MarkovDecisionProcess (Fin 2) Unit :=
  { kernel := fun _ ↦ PMF.pure 1
    reward := fun p ↦ -(counterexampleProp3c p.1)
    discount := 19 / 20
    discount_nonneg := by norm_num
    discount_lt_one := by norm_num }

@[simp]
theorem counterexampleMdp_stateMatrix (μ : MarkovDecisionProcess.Policy (Fin 2) Unit) :
    MarkovDecisionProcess.stateMatrix counterexampleMdp.kernel μ = counterexampleProp3P := by
  ext i j
  rw [MarkovDecisionProcess.stateMatrix_apply]
  dsimp only [counterexampleMdp]
  rw [PMF.pure_apply]
  fin_cases j <;> simp

@[simp]
theorem counterexampleMdp_discount : counterexampleMdp.discount = 19 / 20 := rfl

@[simp]
theorem counterexampleMdp_policyCost (μ : MarkovDecisionProcess.Policy (Fin 2) Unit) :
    MarkovDecisionProcess.policyReward (fun p ↦ -counterexampleMdp.reward p) μ =
      counterexampleProp3c := by
  ext i
  change -(-(counterexampleProp3c i)) = counterexampleProp3c i
  ring

/-- Complete counterexample specification on `counterexampleMdp` (`2` states, rank `1 < 2`,
`α = 19 / 20 ∈ [0.95, 1)`). -/
theorem counterexampleMdp_spec (μ : MarkovDecisionProcess.Policy (Fin 2) Unit) :
    MarkovDecisionProcess.stateMatrix counterexampleMdp.kernel μ ∈ Matrix.rowStochastic ℝ (Fin 2) ∧
    Matrix.linftyOpNorm (MarkovDecisionProcess.stateMatrix counterexampleMdp.kernel μ) = 1 ∧
    counterexampleProp3U.IsOrthonormalCols ∧
    Matrix.perronRoot
        (counterexampleProp3Uᵀ * MarkovDecisionProcess.stateMatrix counterexampleMdp.kernel μ *
          counterexampleProp3U) = 28 / 25 ∧
    Matrix.perronRoot (MarkovDecisionProcess.stateMatrix counterexampleMdp.kernel μ) = 1 ∧
    ¬ ∃ V : Fin 1 → ℝ,
      Tendsto
        (spectralValueIter (MarkovDecisionProcess.stateMatrix counterexampleMdp.kernel μ)
          counterexampleProp3U
          (MarkovDecisionProcess.policyReward (fun p ↦ -counterexampleMdp.reward p) μ)
          counterexampleMdp.discount)
        atTop (𝓝 V) := by
  rw [counterexampleMdp_stateMatrix, counterexampleMdp_policyCost, counterexampleMdp_discount]
  exact ⟨counterexampleProp3P_mem_rowStochastic,
    counterexampleProp3P_linftyOpNorm,
    counterexampleProp3U_isOrthonormalCols,
    counterexampleProp3_perronRoot_gt_one.1,
    Matrix.perronRoot_eq_one_of_mem_rowStochastic counterexampleProp3P_mem_rowStochastic,
    counterexampleProp3_not_tendsto (α := 19 / 20) (by norm_num)⟩

/-- On `counterexampleMdp`, the compressed and full asymptotic contraction rates differ:
`(19 / 20) * ρ(Uᵀ P U) = 133 / 125 ≠ 19 / 20 = (19 / 20) * ρ(P)`. -/
theorem counterexampleMdp_asymptotic_rate_ne (μ : MarkovDecisionProcess.Policy (Fin 2) Unit) :
    Tendsto
        (fun k : ℕ ↦
          (Matrix.l2OpNorm
            ((counterexampleMdp.discount •
              (counterexampleProp3Uᵀ *
                MarkovDecisionProcess.stateMatrix counterexampleMdp.kernel μ *
                counterexampleProp3U)) ^ k)) ^ (1 / (k : ℝ)))
        atTop (𝓝 (133 / 125 : ℝ)) ∧
      Tendsto
        (fun k : ℕ ↦
          (Matrix.l2OpNorm
            ((counterexampleMdp.discount •
              MarkovDecisionProcess.stateMatrix counterexampleMdp.kernel μ) ^ k)) ^
                (1 / (k : ℝ)))
        atTop (𝓝 (19 / 20 : ℝ)) ∧
      (133 / 125 : ℝ) ≠ 19 / 20 := by
  rw [counterexampleMdp_stateMatrix, counterexampleMdp_discount]
  have h1 :
      Matrix.perronRoot
          ((19 / 20 : ℝ) •
            (counterexampleProp3Uᵀ * counterexampleProp3P * counterexampleProp3U)) = 133 / 125 := by
    rw [perronRoot_smul, counterexampleProp3_perronRoot_gt_one.1,
      abs_of_nonneg (by norm_num)]
    norm_num
  have h2 : Matrix.perronRoot ((19 / 20 : ℝ) • counterexampleProp3P) = 19 / 20 := by
    rw [perronRoot_smul,
      Matrix.perronRoot_eq_one_of_mem_rowStochastic counterexampleProp3P_mem_rowStochastic,
      abs_of_nonneg (by norm_num)]
    norm_num
  refine ⟨?_, ?_, by norm_num⟩
  · simpa only [h1] using
      tendsto_l2OpNorm_pow_one_div
        ((19 / 20 : ℝ) • (counterexampleProp3Uᵀ * counterexampleProp3P * counterexampleProp3U))
  · simpa only [h2] using tendsto_l2OpNorm_pow_one_div ((19 / 20 : ℝ) • counterexampleProp3P)

private lemma isOrthonormalCols_ulift.{u} {m n : Type*} [Fintype m] [DecidableEq n]
    {U₀ : Matrix m n ℝ} (hU₀ : U₀.IsOrthonormalCols) :
    (Matrix.of fun (i : ULift.{u} m) (j : n) ↦ U₀ i.down j).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      (∑ j : ULift.{u} m, (Matrix.of fun (i : ULift.{u} m) (k : n) ↦ U₀ i.down k)ᵀ a j *
        (Matrix.of fun (i : ULift.{u} m) (k : n) ↦ U₀ i.down k) j b) =
        ∑ j : m, U₀ᵀ a j * U₀ j b :=
    Fintype.sum_equiv Equiv.ulift _ _ fun _ ↦ rfl
  rw [hsum]
  exact congrFun (congrFun ((Matrix.isOrthonormalCols_iff).mp hU₀) a) b

/-- **Refutation of Section 3, Proposition 3.1 on `ProbabilityTheory.MarkovDecisionProcess`
(`main.tex`, lines 171–173)**: even for `1 ≤ K < |S|`, `‖P_μ‖_∞ = 1`, `U.IsOrthonormalCols`, and
`α = M.discount ∈ [0.95, 1)`, Algorithm (2) can diverge. -/
theorem not_prop_3_1_mdp.{u, v} :
    ¬ (∀ (S : Type u) (A : Type v) [Fintype S] [Fintype A] [Nonempty S] (K : ℕ)
        (M : MarkovDecisionProcess S A) (μ : MarkovDecisionProcess.Policy S A)
        (c : S → A → ℝ) (U : Matrix S (Fin K) ℝ),
        1 ≤ K →
        K < Fintype.card S →
        Matrix.linftyOpNorm (MarkovDecisionProcess.stateMatrix M.kernel μ) = 1 →
        0 ≤ M.discount →
        19 / 20 ≤ M.discount →
        U.IsOrthonormalCols →
        ∃ V : Fin K → ℝ,
          Tendsto
            (spectralValueIter (MarkovDecisionProcess.stateMatrix M.kernel μ) U
              (MarkovDecisionProcess.policyReward (fun p : S × A ↦ c p.1 p.2) μ) M.discount)
            atTop (𝓝 V)) := by
  intro h
  let M : MarkovDecisionProcess (ULift.{u} (Fin 2)) (ULift.{v} Unit) :=
    { kernel := fun _ ↦ PMF.pure (ULift.up 1)
      reward := fun _ ↦ -1
      discount := 19 / 20
      discount_nonneg := by norm_num
      discount_lt_one := by norm_num }
  let μ : MarkovDecisionProcess.Policy (ULift.{u} (Fin 2)) (ULift.{v} Unit) :=
    fun _ ↦ ULift.up ()
  let c : ULift.{u} (Fin 2) → ULift.{v} Unit → ℝ := fun _ _ ↦ 1
  let U : Matrix (ULift.{u} (Fin 2)) (Fin 1) ℝ :=
    Matrix.of fun i j ↦ counterexampleProp3U i.down j
  have hPeq :
      MarkovDecisionProcess.stateMatrix M.kernel μ =
        Matrix.of fun i j : ULift.{u} (Fin 2) ↦ counterexampleProp3P i.down j.down := by
    ext i j
    rw [MarkovDecisionProcess.stateMatrix_apply]
    dsimp only [M]
    rw [PMF.pure_apply, Matrix.of_apply, counterexampleProp3P_apply]
    rcases j with ⟨j⟩
    fin_cases j <;> simp
  have hinf : Matrix.linftyOpNorm (MarkovDecisionProcess.stateMatrix M.kernel μ) = 1 :=
    linftyOpNorm_stateMatrix M.kernel μ
  have hU : U.IsOrthonormalCols :=
    isOrthonormalCols_ulift counterexampleProp3U_isOrthonormalCols
  have hcard : 1 < Fintype.card (ULift.{u} (Fin 2)) := by
    rw [Fintype.card_ulift, Fintype.card_fin]
    norm_num
  obtain ⟨V, hV⟩ := h (ULift.{u} (Fin 2)) (ULift.{v} Unit) 1 M μ c U
    le_rfl hcard hinf M.discount_nonneg le_rfl hU
  have hUtPU :
      Uᵀ * MarkovDecisionProcess.stateMatrix M.kernel μ * U =
        counterexampleProp3Uᵀ * counterexampleProp3P * counterexampleProp3U := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc counterexampleProp3Uᵀ, hPeq]
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply]
    refine Fintype.sum_equiv Equiv.ulift _ _ fun i ↦ ?_
    exact congrArg (counterexampleProp3U i.down a * ·)
      (Fintype.sum_equiv Equiv.ulift _ _ fun _ ↦ rfl)
  have hUtc :
      Uᵀ *ᵥ MarkovDecisionProcess.policyReward (fun p : ULift.{u} (Fin 2) × ULift.{v} Unit ↦
          c p.1 p.2) μ =
        counterexampleProp3Uᵀ *ᵥ counterexampleProp3c := by
    ext a
    simp only [mulVec, dotProduct, Matrix.transpose_apply, U, Matrix.of_apply,
      MarkovDecisionProcess.policyReward_apply, c, counterexampleProp3c]
    exact Fintype.sum_equiv Equiv.ulift _ _ fun _ ↦ rfl
  have hiter :
      spectralValueIter (MarkovDecisionProcess.stateMatrix M.kernel μ) U
          (MarkovDecisionProcess.policyReward (fun p : ULift.{u} (Fin 2) × ULift.{v} Unit ↦
            c p.1 p.2) μ) M.discount =
        spectralValueIter counterexampleProp3P counterexampleProp3U counterexampleProp3c
          (19 / 20) := by
    ext k a
    suffices hfun :
        spectralValueIter (MarkovDecisionProcess.stateMatrix M.kernel μ) U
            (MarkovDecisionProcess.policyReward (fun p : ULift.{u} (Fin 2) × ULift.{v} Unit ↦
              c p.1 p.2) μ) M.discount k =
          spectralValueIter counterexampleProp3P counterexampleProp3U counterexampleProp3c
            (19 / 20) k by
      exact congrFun hfun a
    induction k with
    | zero => simp
    | succ k ih =>
      rw [spectralValueIter_succ, spectralValueIter_succ, hUtPU, hUtc,
        show M.discount = (19 / 20 : ℝ) from rfl, ih]
  rw [hiter] at hV
  exact counterexampleProp3_not_tendsto (α := 19 / 20) (by norm_num) ⟨V, hV⟩

/-- **Refutation of Proposition 3.1 (`main.tex`, lines 171–173) on `α ∈ [0, 1)`**:
even when `P ∈ Matrix.rowStochastic ℝ (Fin 2)` (`‖P‖_∞ = 1`), `U.IsOrthonormalCols`, and
`α = 19 / 20 ∈ [0, 1)`, Algorithm (2) can fail to converge. -/
theorem not_prop_3_1_on_Ico :
    ¬ (∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (U : Matrix (Fin 2) (Fin 1) ℝ) (c : Fin 2 → ℝ) (α : ℝ),
        P ∈ Matrix.rowStochastic ℝ (Fin 2) →
        Matrix.linftyOpNorm P = 1 →
        U.IsOrthonormalCols →
        0 ≤ α →
        α < 1 →
        ∃ V : Fin 1 → ℝ, Tendsto (spectralValueIter P U c α) atTop (𝓝 V)) := by
  intro h
  exact counterexampleProp3_not_tendsto (α := 19 / 20) (by norm_num)
    (h counterexampleProp3P counterexampleProp3U counterexampleProp3c (19 / 20)
      counterexampleProp3P_mem_rowStochastic counterexampleProp3P_linftyOpNorm
      counterexampleProp3U_isOrthonormalCols (by norm_num) (by norm_num))

/-- **Refutation of literal `α < 1` hypothesis in Proposition 3.1 (`main.tex`, line 172)**:
even for `n = K = 1`, `P = 1`, and square orthogonal `U = 1`, taking `α = -2 < 1` produces
divergent iterates `spectralValueIter 1 1 1 (-2) k = ∑ i ∈ range k, (-2) ^ i`. -/
theorem not_prop_3_1_of_lt_one :
    ¬ (∀ (P : Matrix (Fin 1) (Fin 1) ℝ) (U : Matrix (Fin 1) (Fin 1) ℝ) (c : Fin 1 → ℝ) (α : ℝ),
        P ∈ Matrix.rowStochastic ℝ (Fin 1) →
        Matrix.linftyOpNorm P = 1 →
        U ∈ Matrix.orthogonalGroup (Fin 1) ℝ →
        α < 1 →
        ∃ V : Fin 1 → ℝ, Tendsto (spectralValueIter P U c α) atTop (𝓝 V)) := by
  intro h
  let P1 : Matrix (Fin 1) (Fin 1) ℝ := 1
  let c1 : Fin 1 → ℝ := fun _ ↦ 1
  have h1sto : P1 ∈ Matrix.rowStochastic ℝ (Fin 1) := by
    refine Matrix.mem_rowStochastic.mpr ⟨fun i j ↦ ?_, ?_⟩
    · fin_cases i; fin_cases j; simp [P1]
    · ext i
      fin_cases i
      simp [P1]
  have h1inf : Matrix.linftyOpNorm P1 = 1 :=
    linftyOpNorm_eq_one_of_rowStochastic h1sto
  have h1orth : P1 ∈ Matrix.orthogonalGroup (Fin 1) ℝ :=
    Submonoid.one_mem _
  obtain ⟨V, hV⟩ := h P1 P1 c1 (-2) h1sto h1inf h1orth (by norm_num)
  have hcoord :
      Tendsto (fun k : ℕ ↦ spectralValueIter P1 P1 c1 (-2) k 0) atTop (𝓝 (V 0)) :=
    (continuous_apply 0).tendsto V |>.comp hV
  have hdiff_tendsto :
      Tendsto
        (fun k : ℕ ↦
          spectralValueIter P1 P1 c1 (-2) (k + 1) 0 - spectralValueIter P1 P1 c1 (-2) k 0)
        atTop (𝓝 (0 : ℝ)) := by
    have hshift :
        Tendsto (fun k : ℕ ↦ spectralValueIter P1 P1 c1 (-2) (k + 1) 0) atTop (𝓝 (V 0)) :=
      hcoord.comp (tendsto_add_atTop_nat 1)
    simpa only [sub_self] using hshift.sub hcoord
  have hdiff_eq : ∀ k : ℕ,
      spectralValueIter P1 P1 c1 (-2) (k + 1) 0 - spectralValueIter P1 P1 c1 (-2) k 0 =
        (-2 : ℝ) ^ k := by
    intro k
    rw [spectralValueIter_eq_sum, spectralValueIter_eq_sum, Finset.sum_range_succ,
      Matrix.add_mulVec, Pi.add_apply, add_sub_cancel_left]
    simp only [P1, transpose_one, Matrix.mul_one, smul_pow, one_pow, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    simp [c1]
  have hev : ∀ᶠ k : ℕ in atTop,
      spectralValueIter P1 P1 c1 (-2) (k + 1) 0 -
        spectralValueIter P1 P1 c1 (-2) k 0 ∈ Metric.ball (0 : ℝ) 1 :=
    hdiff_tendsto (Metric.ball_mem_nhds 0 zero_lt_one)
  obtain ⟨k, hk⟩ := hev.exists
  rw [mem_ball_zero_iff, Real.norm_eq_abs, hdiff_eq k, abs_pow, abs_neg,
    abs_of_nonneg zero_le_two] at hk
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
  linarith

/-- **Refutation of the concluding asymptotic convergence rate claim (`main.tex`, line 204)**:
even for genuine `ProbabilityTheory.MarkovDecisionProcess` with `1 ≤ K < |S|`,
`‖P_μ‖_∞ = 1`, and `U.IsOrthonormalCols`, equality of the asymptotic contraction rates fails. -/
theorem not_asymptotic_rate_eq.{u, v} :
    ¬ (∀ (S : Type u) (A : Type v) [Fintype S] [Fintype A] [DecidableEq S] [Nonempty S] (K : ℕ)
        (M : MarkovDecisionProcess S A) (μ : MarkovDecisionProcess.Policy S A)
        (U : Matrix S (Fin K) ℝ),
        1 ≤ K →
        K < Fintype.card S →
        Matrix.linftyOpNorm (MarkovDecisionProcess.stateMatrix M.kernel μ) = 1 →
        U.IsOrthonormalCols →
        ∃ L : ℝ,
          Tendsto
            (fun k : ℕ ↦
              (Matrix.l2OpNorm
                ((M.discount • (Uᵀ * MarkovDecisionProcess.stateMatrix M.kernel μ * U)) ^ k)) ^
                  (1 / (k : ℝ)))
            atTop (𝓝 L) ∧
          Tendsto
            (fun k : ℕ ↦
              (Matrix.l2OpNorm
                ((M.discount • MarkovDecisionProcess.stateMatrix M.kernel μ) ^ k)) ^
                  (1 / (k : ℝ)))
            atTop (𝓝 L)) := by
  intro h
  let M : MarkovDecisionProcess (ULift.{u} (Fin 2)) (ULift.{v} Unit) :=
    { kernel := fun _ ↦ PMF.pure (ULift.up 1)
      reward := fun _ ↦ -1
      discount := 19 / 20
      discount_nonneg := by norm_num
      discount_lt_one := by norm_num }
  let μ : MarkovDecisionProcess.Policy (ULift.{u} (Fin 2)) (ULift.{v} Unit) :=
    fun _ ↦ ULift.up ()
  let U : Matrix (ULift.{u} (Fin 2)) (Fin 1) ℝ :=
    Matrix.of fun i j ↦ counterexampleProp3U i.down j
  have hPeq :
      MarkovDecisionProcess.stateMatrix M.kernel μ =
        Matrix.of fun i j : ULift.{u} (Fin 2) ↦ counterexampleProp3P i.down j.down := by
    ext i j
    rw [MarkovDecisionProcess.stateMatrix_apply]
    dsimp only [M]
    rw [PMF.pure_apply, Matrix.of_apply, counterexampleProp3P_apply]
    rcases j with ⟨j⟩
    fin_cases j <;> simp
  have hsto :
      MarkovDecisionProcess.stateMatrix M.kernel μ ∈ Matrix.rowStochastic ℝ (ULift.{u} (Fin 2)) :=
    stateMatrix_mem_rowStochastic M.kernel μ
  have hinf : Matrix.linftyOpNorm (MarkovDecisionProcess.stateMatrix M.kernel μ) = 1 :=
    linftyOpNorm_stateMatrix M.kernel μ
  have hU : U.IsOrthonormalCols :=
    isOrthonormalCols_ulift counterexampleProp3U_isOrthonormalCols
  have hcard : 1 < Fintype.card (ULift.{u} (Fin 2)) := by
    rw [Fintype.card_ulift, Fintype.card_fin]
    norm_num
  obtain ⟨L, hL1, hL2⟩ :=
    h (ULift.{u} (Fin 2)) (ULift.{v} Unit) 1 M μ U le_rfl hcard hinf hU
  have hUtPU :
      Uᵀ * MarkovDecisionProcess.stateMatrix M.kernel μ * U =
        counterexampleProp3Uᵀ * counterexampleProp3P * counterexampleProp3U := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc counterexampleProp3Uᵀ, hPeq]
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply]
    refine Fintype.sum_equiv Equiv.ulift _ _ fun i ↦ ?_
    exact congrArg (counterexampleProp3U i.down a * ·)
      (Fintype.sum_equiv Equiv.ulift _ _ fun _ ↦ rfl)
  have ht1 :
      Matrix.perronRoot
          (M.discount • (Uᵀ * MarkovDecisionProcess.stateMatrix M.kernel μ * U)) = 133 / 125 := by
    rw [perronRoot_smul, hUtPU, counterexampleProp3_perronRoot_gt_one.1,
      show M.discount = (19 / 20 : ℝ) from rfl, abs_of_nonneg (by norm_num)]
    norm_num
  have ht2 :
      Matrix.perronRoot (M.discount • MarkovDecisionProcess.stateMatrix M.kernel μ) = 19 / 20 := by
    rw [perronRoot_smul, Matrix.perronRoot_eq_one_of_mem_rowStochastic hsto,
      show M.discount = (19 / 20 : ℝ) from rfl, abs_of_nonneg (by norm_num)]
    norm_num
  have hlim1 : L = 133 / 125 :=
    tendsto_nhds_unique hL1 (ht1 ▸ tendsto_l2OpNorm_pow_one_div _)
  have hlim2 : L = 19 / 20 :=
    tendsto_nhds_unique hL2 (ht2 ▸ tendsto_l2OpNorm_pow_one_div _)
  linarith

/-- **Standing-hypothesis non-vacuity**: the standing hypotheses of `arXiv:2107.08488v1` (Section
3: finite MDP, `1 ≤ K < |S|`, `‖P_μ‖_∞ = 1`, `0 ≤ α < 1`, `α ∈ [0.95, 1)`, `U.IsOrthonormalCols`,
non-symmetric `P_μ`, nonzero cost `c_μ`) hold jointly on the `3`-state `witnessMdp`
(`K = 2`). -/
theorem prop_3_1_hypotheses_nonvacuous.{u, v} :
    ∃ (S : Type u) (A : Type v) (_ : Fintype S) (_ : Fintype A) (_ : Nonempty S) (K : ℕ)
      (M : MarkovDecisionProcess S A) (μ : MarkovDecisionProcess.Policy S A)
      (c : S → A → ℝ) (U : Matrix S (Fin K) ℝ),
      2 ≤ Fintype.card S ∧
      1 ≤ K ∧
      K < Fintype.card S ∧
      ¬ (MarkovDecisionProcess.stateMatrix M.kernel μ).IsSymm ∧
      Matrix.linftyOpNorm (MarkovDecisionProcess.stateMatrix M.kernel μ) = 1 ∧
      19 / 20 ≤ M.discount ∧
      M.discount < 1 ∧
      U.IsOrthonormalCols ∧
      MarkovDecisionProcess.policyReward (fun p : S × A ↦ c p.1 p.2) μ ≠ 0 := by
  let M : MarkovDecisionProcess (ULift.{u} (Fin 3)) (ULift.{v} Unit) :=
    { kernel := fun p ↦ (witnessMdp.kernel (p.1.down, p.2.down)).map ULift.up
      reward := fun p ↦ witnessMdp.reward (p.1.down, p.2.down)
      discount := 19 / 20
      discount_nonneg := by norm_num
      discount_lt_one := by norm_num }
  let μ : MarkovDecisionProcess.Policy (ULift.{u} (Fin 3)) (ULift.{v} Unit) :=
    fun _ ↦ ULift.up ()
  let μ₀ : MarkovDecisionProcess.Policy (Fin 3) Unit := fun _ ↦ ()
  let c : ULift.{u} (Fin 3) → ULift.{v} Unit → ℝ := fun s _ ↦ witnessMdpCost s.down
  let U : Matrix (ULift.{u} (Fin 3)) (Fin 2) ℝ := Matrix.of fun i j ↦ witnessMdpU i.down j
  obtain ⟨_, hnsymm₀, _, hU₀, _, _, _, _⟩ := witnessMdp_spec μ₀
  rw [witnessMdp_stateMatrix] at hnsymm₀
  have hPeq : ∀ i j : ULift.{u} (Fin 3),
      MarkovDecisionProcess.stateMatrix M.kernel μ i j = witnessMdpP i.down j.down := by
    intro i j
    rw [MarkovDecisionProcess.stateMatrix_apply]
    dsimp only [M, μ]
    rw [PMF.map_apply]
    have hst := congrFun (congrFun (witnessMdp_stateMatrix μ₀) i.down) j.down
    rw [MarkovDecisionProcess.stateMatrix_apply] at hst
    rw [← hst]
    congr 1
    rw [tsum_eq_single j.down]
    · simp
    · intro a ha
      have hne : j ≠ ULift.up a := fun h ↦ ha (congrArg ULift.down h).symm
      simp [hne]
  have hnsymm : ¬ (MarkovDecisionProcess.stateMatrix M.kernel μ).IsSymm := by
    intro hsym
    apply hnsymm₀
    ext i j
    have hij := congrFun (congrFun hsym.eq (ULift.up i)) (ULift.up j)
    simp only [Matrix.transpose_apply, hPeq] at hij ⊢
    exact hij
  have hinf : Matrix.linftyOpNorm (MarkovDecisionProcess.stateMatrix M.kernel μ) = 1 :=
    linftyOpNorm_stateMatrix M.kernel μ
  have hU : U.IsOrthonormalCols := isOrthonormalCols_ulift hU₀
  have hcne : MarkovDecisionProcess.policyReward
      (fun p : ULift.{u} (Fin 3) × ULift.{v} Unit ↦ c p.1 p.2) μ ≠ 0 := by
    intro h0
    have hval := congrFun h0 (ULift.up 0)
    simp [MarkovDecisionProcess.policyReward_apply, c, witnessMdpCost] at hval
  refine ⟨ULift.{u} (Fin 3), ULift.{v} Unit, inferInstance, inferInstance, ⟨ULift.up 0⟩, 2,
    M, μ, c, U, ?_, by norm_num, ?_, hnsymm, hinf, le_rfl, by norm_num, hU, hcne⟩
  · rw [Fintype.card_ulift, Fintype.card_fin]
    norm_num
  · rw [Fintype.card_ulift, Fintype.card_fin]
    norm_num

/-- **Counterexample standing-hypothesis non-vacuity**: the exact same standing hypotheses also
hold jointly on the divergent `2`-state `counterexampleMdp` (`K = 1`, `α = 19 / 20`). -/
theorem prop_3_1_counterexample_hypotheses_nonvacuous :
    ∃ (μ : MarkovDecisionProcess.Policy (Fin 2) Unit),
      1 ≤ (1 : ℕ) ∧
      1 < Fintype.card (Fin 2) ∧
      Matrix.linftyOpNorm (MarkovDecisionProcess.stateMatrix counterexampleMdp.kernel μ) = 1 ∧
      0 ≤ counterexampleMdp.discount ∧
      19 / 20 ≤ counterexampleMdp.discount ∧
      counterexampleMdp.discount < 1 ∧
      counterexampleProp3U.IsOrthonormalCols := by
  let μ : MarkovDecisionProcess.Policy (Fin 2) Unit := fun _ ↦ ()
  obtain ⟨_, hinf, hU, _, _, _⟩ := counterexampleMdp_spec μ
  exact ⟨μ, le_rfl, by simp, hinf, counterexampleMdp.discount_nonneg, le_rfl,
    counterexampleMdp.discount_lt_one, hU⟩

end Proposition3Counterexamples

end Papers.arxiv_2107_08488
