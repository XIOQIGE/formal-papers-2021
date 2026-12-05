module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Morris, Lukas J. Fiderer, Ben
   Lang, Daniel Goldwater, "Witnessing Bell violations through probabilistic negativity",
   arXiv:2105.01685 (v1), https://arxiv.org/abs/2105.01685, DOI:
   https://doi.org/10.1103/PhysRevA.105.032202. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01685.QuasiprobabilityBell

/-!
# $n$-Setting Quasiprobabilistic Chained Bell Inequality

Chained Bell negativity witnesses $\mathcal{N}^{(x)}_\pm$, $\mathcal{N}^{(x)}$, $\mathcal{N}_n$,
inductive proof of the $n$-setting quasiprobabilistic chained Bell inequality, the classical
Braunstein--Caves bound $2n - 2$, the observable-validity cap $2n$, the faithful $n$-setting
witness, and an all-$n \ge 2$ counterexample to the misprinted branch condition in the source.

## Main declarations

* `chainedStepWitnessBranch`, `chainedStepWitness`, `chainedWitness`: step branch witnesses
  $\mathcal{N}^{(x)}_\pm$, repaired step witnesses $\mathcal{N}^{(x)}$, and total witness
  $\mathcal{N}_n = \sum_{x=1}^{n-1} \mathcal{N}^{(x)}$.
* `chainedWitness_two`, `chainedWitness_succ`, `chainedWitness_nonneg`,
  `isNegativityWitness_chainedWitness`: $n = 2$ reduction, inductive split, nonnegativity, and
  witness validity.
* `abs_chainedBellScore_le_two_mul_sub_two_add_chainedWitness`,
  `abs_chainedBellScore_le_two_mul_sub_two_of_isProbDist`,
  `abs_chainedBellScore_le_two_mul_of_isCondProbDist`: repaired chained Bell inequality,
  classical Braunstein--Caves bound $2n - 2$, and observable-validity cap $2n$.
* `faithfulChainedWitness`, `isFaithfulNegativityWitness_faithfulChainedWitness`,
  `abs_chainedBellScore_le_two_mul_sub_two_add_faithfulChainedWitness`: faithful $n$-setting
  witness $(n - 1)\mathcal{N}'(\tilde{P}_\Lambda)$ and its bound.
* `printedChainedStepWitness`, `printedChainedWitness`,
  `exists_counterexample_printedChainedWitness`: transcription of the printed branch rule and
  explicit counterexample for every $n \ge 2$ (all inside `Papers.arxiv_2105_01685`).

## Source correspondence

Corresponds to Section 3 Theorem 2 (``), Equations
`\eqref{eq:CHSH_break_N}` and `\eqref{eq:neg_cases_n}`, the faithful $n$-setting witness, and
Appendix B (``) of `arXiv:2105.01685v1`, verified under standard Lean
axioms.

## Formalization Notes

Equation `\eqref{eq:neg_cases_n}` (repeated in Appendix B and Appendix C) prints the branch
condition $E(0_A, x_B) + E(0_A, (x-1)_B) < 0$ in place of $E(x_A, x_B) + E(x_A, (x-1)_B) < 0$,
which does not match the measurement-setting substitution $(a_0, a_1, b_0, b_1) =
(0_A, k_A, (k-1)_B, k_B)$ in Appendix B and fails for every $n \ge 2$
(`exists_counterexample_printedChainedWitness`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2105_01685

open ProbabilityTheory
open scoped BigOperators

/-! ### Repaired $n$-Setting Chained Negativity Witnesses -/

/-- Branch step negativity witness $\mathcal{N}^{(x)}_s(\tilde{P}_\Lambda)$ for step
$x = i + 1 \in \{1, \dots, n - 1\}$ and sign parameter $s \in \{-1, +1\}$:
$\sum_{\lambda_A, \lambda_B} [2 + s(\langle A \rangle_{\lambda_A}^{x_A}
\langle B \rangle_{\lambda_B}^{x_B} + \langle A \rangle_{\lambda_A}^{x_A}
\langle B \rangle_{\lambda_B}^{(x-1)_B})]
(\lvert \tilde{P}_\Lambda(\lambda_A, \lambda_B) \rvert - \tilde{P}_\Lambda(\lambda_A,
\lambda_B))$. -/
def chainedStepWitnessBranch (n : ℕ) {ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    (PA : Fin n → ΛA → Bool → ℝ) (PB : Fin n → ΛB → Bool → ℝ)
    (i : Fin (n - 1)) (sgn : ℝ) (pΛ : ΛA × ΛB → ℝ) : ℝ :=
  chshWitnessBranch PA PB ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ sgn pΛ

/-- Definitional unfolding of `chainedStepWitnessBranch`. -/
lemma chainedStepWitnessBranch_def (n : ℕ) {ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    (PA : Fin n → ΛA → Bool → ℝ) (PB : Fin n → ΛB → Bool → ℝ)
    (i : Fin (n - 1)) (sgn : ℝ) (pΛ : ΛA × ΛB → ℝ) :
    chainedStepWitnessBranch n PA PB i sgn pΛ =
      chshWitnessBranch PA PB ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩
        sgn pΛ := by rfl

/-- Repaired adaptive step witness $\mathcal{N}^{(x)}(\tilde{P}_\Lambda)$ for $x = i + 1$,
selecting $\mathcal{N}^{(x)}_+$ when $E(x_A, x_B) + E(x_A, (x-1)_B) < 0$ and
$\mathcal{N}^{(x)}_-$ otherwise. -/
noncomputable def chainedStepWitness (n : ℕ) {ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    (PA : Fin n → ΛA → Bool → ℝ) (PB : Fin n → ΛB → Bool → ℝ)
    (i : Fin (n - 1)) (pΛ : ΛA × ΛB → ℝ) : ℝ :=
  if bellCorrelation (quasiHVProb PA PB pΛ) ⟨i.1 + 1, by omega⟩ ⟨i.1 + 1, by omega⟩ +
      bellCorrelation (quasiHVProb PA PB pΛ) ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ < 0 then
    chainedStepWitnessBranch n PA PB i 1 pΛ
  else
    chainedStepWitnessBranch n PA PB i (-1) pΛ

/-- Definitional unfolding of `chainedStepWitness`. -/
lemma chainedStepWitness_def (n : ℕ) {ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    (PA : Fin n → ΛA → Bool → ℝ) (PB : Fin n → ΛB → Bool → ℝ)
    (i : Fin (n - 1)) (pΛ : ΛA × ΛB → ℝ) :
    chainedStepWitness n PA PB i pΛ =
      if bellCorrelation (quasiHVProb PA PB pΛ) ⟨i.1 + 1, by omega⟩ ⟨i.1 + 1, by omega⟩ +
          bellCorrelation (quasiHVProb PA PB pΛ) ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ < 0 then
        chainedStepWitnessBranch n PA PB i 1 pΛ
      else
        chainedStepWitnessBranch n PA PB i (-1) pΛ := by rfl

/-- Identification of the step witness `chainedStepWitness` with the four-setting adaptive CHSH
witness on settings $x_A = (i+1)_A$, $(x-1)_B = i_B$, and $x_B = (i+1)_B$. -/
theorem chainedStepWitness_eq_chshWitness {n : ℕ} {ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    (PA : Fin n → ΛA → Bool → ℝ) (PB : Fin n → ΛB → Bool → ℝ)
    (i : Fin (n - 1)) (pΛ : ΛA × ΛB → ℝ) :
    chainedStepWitness n PA PB i pΛ =
      chshWitness PA PB ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ pΛ := by
  rw [chainedStepWitness_def, chshWitness_def, add_comm]
  simp_rw [chainedStepWitnessBranch_def]

/-- Total $n$-setting chained negativity witness
$\mathcal{N}_n(\tilde{P}_\Lambda) := \sum_{i=0}^{n-2} \mathcal{N}^{(i+1)}(\tilde{P}_\Lambda)$. -/
noncomputable def chainedWitness (n : ℕ) {ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    (PA : Fin n → ΛA → Bool → ℝ) (PB : Fin n → ΛB → Bool → ℝ)
    (pΛ : ΛA × ΛB → ℝ) : ℝ :=
  ∑ i : Fin (n - 1), chainedStepWitness n PA PB i pΛ

/-- Definitional unfolding of `chainedWitness`. -/
lemma chainedWitness_def (n : ℕ) {ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    (PA : Fin n → ΛA → Bool → ℝ) (PB : Fin n → ΛB → Bool → ℝ)
    (pΛ : ΛA × ΛB → ℝ) :
    chainedWitness n PA PB pΛ = ∑ i : Fin (n - 1), chainedStepWitness n PA PB i pΛ := by rfl

private lemma bellCorrelation_quasiHVProb_castSucc {k : ℕ} {ΛA ΛB : Type*}
    [Fintype ΛA] [Fintype ΛB] (PA : Fin (k + 1) → ΛA → Bool → ℝ)
    (PB : Fin (k + 1) → ΛB → Bool → ℝ) (pΛ : ΛA × ΛB → ℝ) (a b : Fin k) :
    bellCorrelation (quasiHVProb (fun x ↦ PA x.castSucc) (fun x ↦ PB x.castSucc) pΛ) a b =
      bellCorrelation (quasiHVProb PA PB pΛ) a.castSucc b.castSucc := by
  simp_rw [bellCorrelation_def, quasiHVProb_apply]

private lemma chshWitness_comp_castSucc {k : ℕ} {ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    (PA : Fin (k + 1) → ΛA → Bool → ℝ) (PB : Fin (k + 1) → ΛB → Bool → ℝ)
    (a₁ : Fin k) (b₀ b₁ : Fin k) (pΛ : ΛA × ΛB → ℝ) :
    chshWitness (fun x ↦ PA x.castSucc) (fun x ↦ PB x.castSucc) a₁ b₀ b₁ pΛ =
      chshWitness PA PB a₁.castSucc b₀.castSucc b₁.castSucc pΛ := by
  rw [chshWitness_def, chshWitness_def,
    bellCorrelation_quasiHVProb_castSucc, bellCorrelation_quasiHVProb_castSucc]
  simp_rw [chshWitnessBranch_def, localExpectation_def]

/-- For $n = 2$, the chained witness $\mathcal{N}_2$ reduces to the standard two-setting CHSH
witness $\mathcal{N}$. -/
theorem chainedWitness_two {ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    (PA : Fin 2 → ΛA → Bool → ℝ) (PB : Fin 2 → ΛB → Bool → ℝ) (pΛ : ΛA × ΛB → ℝ) :
    chainedWitness 2 PA PB pΛ = chshWitnessStd PA PB pΛ := by
  rw [chainedWitness_def, Fin.sum_univ_one, chainedStepWitness_eq_chshWitness, chshWitnessStd_def]
  rfl

/-- Inductive splitting of the $(k+1)$-setting chained witness into the $k$-setting chained
witness on the first $k$ settings plus the $k$-th step CHSH witness. -/
theorem chainedWitness_succ {k : ℕ} (hk : 1 ≤ k) {ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    (PA : Fin (k + 1) → ΛA → Bool → ℝ) (PB : Fin (k + 1) → ΛB → Bool → ℝ)
    (pΛ : ΛA × ΛB → ℝ) :
    chainedWitness (k + 1) PA PB pΛ =
      chainedWitness k (fun x ↦ PA x.castSucc) (fun x ↦ PB x.castSucc) pΛ +
        chshWitness PA PB ⟨k, by omega⟩ ⟨k - 1, by omega⟩ ⟨k, by omega⟩ pΛ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  rw [chainedWitness_def, chainedWitness_def]
  change (∑ i : Fin (m + 1), chainedStepWitness (m + 1 + 1) PA PB i pΛ) = _
  rw [Fin.sum_univ_castSucc]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_
  · rw [chainedStepWitness_eq_chshWitness, chainedStepWitness_eq_chshWitness,
      chshWitness_comp_castSucc]; rfl
  · rw [chainedStepWitness_eq_chshWitness]; rfl

/-- Every step branch witness $\mathcal{N}^{(x)}_s$ is nonnegative whenever $\lvert s \rvert
\le 1$. -/
theorem chainedStepWitnessBranch_nonneg {n : ℕ} {ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    {PA : Fin n → ΛA → Bool → ℝ} {PB : Fin n → ΛB → Bool → ℝ}
    (hPA : ∀ xA lA, IsProbDist (PA xA lA)) (hPB : ∀ xB lB, IsProbDist (PB xB lB))
    (i : Fin (n - 1)) {sgn : ℝ} (hsgn : |sgn| ≤ 1) (pΛ : ΛA × ΛB → ℝ) :
    0 ≤ chainedStepWitnessBranch n PA PB i sgn pΛ := by
  rw [chainedStepWitnessBranch_def]
  exact chshWitnessBranch_nonneg hPA hPB _ _ _ hsgn pΛ

/-- Every repaired step witness $\mathcal{N}^{(x)}$ is nonnegative. -/
theorem chainedStepWitness_nonneg {n : ℕ} {ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    {PA : Fin n → ΛA → Bool → ℝ} {PB : Fin n → ΛB → Bool → ℝ}
    (hPA : ∀ xA lA, IsProbDist (PA xA lA)) (hPB : ∀ xB lB, IsProbDist (PB xB lB))
    (i : Fin (n - 1)) (pΛ : ΛA × ΛB → ℝ) :
    0 ≤ chainedStepWitness n PA PB i pΛ := by
  rw [chainedStepWitness_eq_chshWitness]
  exact chshWitness_nonneg hPA hPB _ _ _ pΛ

/-- The total $n$-setting chained witness $\mathcal{N}_n(\tilde{P}_\Lambda)$ is nonnegative. -/
theorem chainedWitness_nonneg {n : ℕ} {ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    {PA : Fin n → ΛA → Bool → ℝ} {PB : Fin n → ΛB → Bool → ℝ}
    (hPA : ∀ xA lA, IsProbDist (PA xA lA)) (hPB : ∀ xB lB, IsProbDist (PB xB lB))
    (pΛ : ΛA × ΛB → ℝ) :
    0 ≤ chainedWitness n PA PB pΛ := by
  rw [chainedWitness_def]
  exact Finset.sum_nonneg fun i _ ↦ chainedStepWitness_nonneg hPA hPB i pΛ

/-- Each step branch witness $\mathcal{N}^{(x)}_s$ vanishes on all classical probability
distributions. -/
theorem isNegativityWitness_chainedStepWitnessBranch {n : ℕ} {ΛA ΛB : Type*}
    [Fintype ΛA] [Fintype ΛB] (PA : Fin n → ΛA → Bool → ℝ) (PB : Fin n → ΛB → Bool → ℝ)
    (i : Fin (n - 1)) (sgn : ℝ) :
    IsNegativityWitness (chainedStepWitnessBranch n PA PB i sgn) := by
  rw [isNegativityWitness_iff]; intro p hp; rw [chainedStepWitnessBranch_def]
  exact (isNegativityWitness_iff _).mp (isNegativityWitness_chshWitnessBranch PA PB _ _ _ sgn)
    p hp

/-- Each repaired step witness $\mathcal{N}^{(x)}$ is a valid negativity witness. -/
theorem isNegativityWitness_chainedStepWitness {n : ℕ} {ΛA ΛB : Type*}
    [Fintype ΛA] [Fintype ΛB] (PA : Fin n → ΛA → Bool → ℝ) (PB : Fin n → ΛB → Bool → ℝ)
    (i : Fin (n - 1)) :
    IsNegativityWitness (chainedStepWitness n PA PB i) := by
  rw [isNegativityWitness_iff]; intro p hp; rw [chainedStepWitness_eq_chshWitness]
  exact (isNegativityWitness_iff _).mp (isNegativityWitness_chshWitness PA PB _ _ _) p hp

/-- The $n$-setting chained witness $\mathcal{N}_n$ vanishes on every classical probability
distribution and is therefore a negativity witness. -/
theorem isNegativityWitness_chainedWitness {n : ℕ} {ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    (PA : Fin n → ΛA → Bool → ℝ) (PB : Fin n → ΛB → Bool → ℝ) :
    IsNegativityWitness (chainedWitness n PA PB) := by
  rw [isNegativityWitness_iff]; intro p hp; rw [chainedWitness_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  exact (isNegativityWitness_iff _).mp (isNegativityWitness_chainedStepWitness PA PB i) p hp

/-! ### Quasiprobabilistic Chained Bell Inequality and Bounds -/

/-- Repaired $n$-setting quasiprobabilistic chained Bell inequality: for all $n \ge 2$,
$\lambda$-local probability distributions $P_A, P_B$, and quasiprobability distribution
$\tilde{P}_\Lambda$,
$\lvert \mathrm{chainedBellScore}_n(E) \rvert \le 2n - 2 + \mathcal{N}_n(\tilde{P}_\Lambda)$. -/
theorem abs_chainedBellScore_le_two_mul_sub_two_add_chainedWitness {n : ℕ} (hn : 2 ≤ n)
    {ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    {PA : Fin n → ΛA → Bool → ℝ} {PB : Fin n → ΛB → Bool → ℝ} {pΛ : ΛA × ΛB → ℝ}
    (hPA : ∀ xA lA, IsProbDist (PA xA lA)) (hPB : ∀ xB lB, IsProbDist (PB xB lB))
    (hpΛ : IsQuasiprobability pΛ) :
    |chainedBellScore n (bellCorrelation (quasiHVProb PA PB pΛ))| ≤
      2 * (n : ℝ) - 2 + chainedWitness n PA PB pΛ := by
  revert PA PB hPA hPB
  induction n, hn using Nat.le_induction with
  | base =>
      intro PA PB hPA hPB
      rw [chainedBellScore_two, chainedWitness_two]
      have h := abs_chshScore_le_two_add_chshWitnessStd hPA hPB hpΛ
      norm_num at h ⊢; exact h
  | succ k hk ih =>
      intro PA PB hPA hPB
      let PA' : Fin k → ΛA → Bool → ℝ := fun x ↦ PA x.castSucc
      let PB' : Fin k → ΛB → Bool → ℝ := fun x ↦ PB x.castSucc
      have hih := ih (fun xA lA ↦ hPA xA.castSucc lA) (fun xB lB ↦ hPB xB.castSucc lB)
      have hcorr : (fun i j : Fin k ↦ bellCorrelation (quasiHVProb PA PB pΛ)
          i.castSucc j.castSucc) = bellCorrelation (quasiHVProb PA' PB' pΛ) := by
        ext i j; exact (bellCorrelation_quasiHVProb_castSucc PA PB pΛ i j).symm
      have hdecomp := chainedBellScore_succ (by omega : 1 ≤ k)
        (bellCorrelation (quasiHVProb PA PB pΛ))
      rw [hcorr] at hdecomp
      have htri : |chainedBellScore (k + 1) (bellCorrelation (quasiHVProb PA PB pΛ))| ≤
          |chainedBellScore k (bellCorrelation (quasiHVProb PA' PB' pΛ))| +
            |chshExpr (bellCorrelation (quasiHVProb PA PB pΛ))
              ⟨0, by omega⟩ ⟨k, by omega⟩ ⟨k - 1, by omega⟩ ⟨k, by omega⟩| := by
        rw [hdecomp]; exact abs_add_le _ _
      have hstep := abs_chshExpr_le_two_add_chshWitness hPA hPB hpΛ
        ⟨0, by omega⟩ ⟨k, by omega⟩ ⟨k - 1, by omega⟩ ⟨k, by omega⟩
      have hw := chainedWitness_succ (by omega : 1 ≤ k) PA PB pΛ
      push_cast; linarith

/-- Classical $n$-setting Braunstein--Caves Bell inequality: for every nonnegative hidden-variable
probability distribution $P_\Lambda$, $\lvert \mathrm{chainedBellScore}_n(E) \rvert \le 2n - 2$. -/
theorem abs_chainedBellScore_le_two_mul_sub_two_of_isProbDist {n : ℕ} (hn : 2 ≤ n)
    {ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    {PA : Fin n → ΛA → Bool → ℝ} {PB : Fin n → ΛB → Bool → ℝ} {pΛ : ΛA × ΛB → ℝ}
    (hPA : ∀ xA lA, IsProbDist (PA xA lA)) (hPB : ∀ xB lB, IsProbDist (PB xB lB))
    (hpΛ : IsProbDist pΛ) :
    |chainedBellScore n (bellCorrelation (quasiHVProb PA PB pΛ))| ≤ 2 * (n : ℝ) - 2 := by
  have h1 := abs_chainedBellScore_le_two_mul_sub_two_add_chainedWitness hn hPA hPB
    (isQuasiprobability_of_isProbDist hpΛ)
  have h2 : chainedWitness n PA PB pΛ = 0 :=
    (isNegativityWitness_iff _).mp (isNegativityWitness_chainedWitness PA PB) pΛ hpΛ
  linarith

/-- Observable-validity $n$-setting algebraic cap: any valid conditional probability distribution
$P(y_A, y_B \mid x_A, x_B)$ satisfies $\lvert \mathrm{chainedBellScore}_n(E) \rvert \le 2n$. -/
theorem abs_chainedBellScore_le_two_mul_of_isCondProbDist {n : ℕ} (hn : 2 ≤ n)
    {P : Fin n → Fin n → Bool → Bool → ℝ} (hvalid : IsCondProbDist P) :
    |chainedBellScore n (bellCorrelation P)| ≤ 2 * (n : ℝ) := by
  rw [chainedBellScore_def (by omega : 0 < n)]
  have htri1 := abs_sub ((∑ i : Fin n, bellCorrelation P i i) +
      ∑ i : Fin (n - 1), bellCorrelation P ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩)
    (bellCorrelation P ⟨0, by omega⟩ ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩)
  have htri2 := abs_add_le (∑ i : Fin n, bellCorrelation P i i)
    (∑ i : Fin (n - 1), bellCorrelation P ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩)
  have hsum1 : |∑ i : Fin n, bellCorrelation P i i| ≤ (n : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ abs_bellCorrelation_le_one hvalid i i).trans (by simp))
  have hsum2 : |∑ i : Fin (n - 1), bellCorrelation P ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩| ≤
      ((n - 1 : ℕ) : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ abs_bellCorrelation_le_one hvalid _ _).trans (by simp))
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hlast := abs_bellCorrelation_le_one hvalid
    ⟨0, by omega⟩ ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
  linarith

/-- Whenever a quasiprobabilistic hidden-variable model induces a valid observable conditional
probability table $P(y_A, y_B \mid x_A, x_B) \in [0, 1]$, its $n$-setting chained Bell score is
capped by $2n$. -/
theorem abs_chainedBellScore_le_two_mul_of_isCondProbDist_quasiHVProb {n : ℕ} (hn : 2 ≤ n)
    {ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    {PA : Fin n → ΛA → Bool → ℝ} {PB : Fin n → ΛB → Bool → ℝ} {pΛ : ΛA × ΛB → ℝ}
    (hvalid : IsCondProbDist (quasiHVProb PA PB pΛ)) :
    |chainedBellScore n (bellCorrelation (quasiHVProb PA PB pΛ))| ≤ 2 * (n : ℝ) :=
  abs_chainedBellScore_le_two_mul_of_isCondProbDist hn hvalid

/-! ### Faithful $n$-Setting Witness -/

/-- Faithful $n$-setting negativity witness obtained by summing $n - 1$ copies of the faithful
two-setting witness $\mathcal{N}'$. -/
def faithfulChainedWitness (n : ℕ) {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) : ℝ :=
  ∑ _i : Fin (n - 1), faithfulNegativityWitness p

/-- Definitional unfolding of `faithfulChainedWitness`. -/
lemma faithfulChainedWitness_def (n : ℕ) {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) :
    faithfulChainedWitness n p = ∑ _i : Fin (n - 1), faithfulNegativityWitness p := by rfl

/-- Closed-form evaluation `faithfulChainedWitness n p = (n - 1) * faithfulNegativityWitness p`. -/
theorem faithfulChainedWitness_eq (n : ℕ) {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) :
    faithfulChainedWitness n p = ((n - 1 : ℕ) : ℝ) * faithfulNegativityWitness p := by
  rw [faithfulChainedWitness_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- The faithful $n$-setting witness is always nonnegative. -/
theorem faithfulChainedWitness_nonneg (n : ℕ) {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) :
    0 ≤ faithfulChainedWitness n p := by
  rw [faithfulChainedWitness_eq]
  exact mul_nonneg (Nat.cast_nonneg _) (faithfulNegativityWitness_nonneg p)

/-- For every $n \ge 2$, `faithfulChainedWitness n` is a faithful negativity witness. -/
theorem isFaithfulNegativityWitness_faithfulChainedWitness {n : ℕ} (hn : 2 ≤ n)
    (Ω : Type*) [Fintype Ω] :
    IsFaithfulNegativityWitness (faithfulChainedWitness n (Ω := Ω)) := by
  have hwf := isFaithfulNegativityWitness_faithfulNegativityWitness Ω
  rw [isFaithfulNegativityWitness_iff, isNegativityWitness_iff] at hwf ⊢
  refine ⟨fun p hp ↦ ?_, fun p hp hnot ↦ ?_⟩
  · rw [faithfulChainedWitness_eq, hwf.1 p hp, mul_zero]
  · rw [faithfulChainedWitness_eq]
    exact mul_pos (Nat.cast_pos.mpr (by omega)) (hwf.2 p hp hnot)

/-- The adaptive $n$-setting witness is bounded above by the faithful $n$-setting witness. -/
theorem chainedWitness_le_faithfulChainedWitness {n : ℕ} {ΛA ΛB : Type*}
    [Fintype ΛA] [Fintype ΛB] {PA : Fin n → ΛA → Bool → ℝ} {PB : Fin n → ΛB → Bool → ℝ}
    (hPA : ∀ xA lA, IsProbDist (PA xA lA)) (hPB : ∀ xB lB, IsProbDist (PB xB lB))
    (pΛ : ΛA × ΛB → ℝ) :
    chainedWitness n PA PB pΛ ≤ faithfulChainedWitness n pΛ := by
  rw [chainedWitness_def, faithfulChainedWitness_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [chainedStepWitness_eq_chshWitness]
  exact chshWitness_le_faithfulNegativityWitness hPA hPB _ _ _ pΛ

/-- Faithful-witness $n$-setting chained Bell inequality:
$\lvert \mathrm{chainedBellScore}_n(E) \rvert \le 2n - 2 + (n - 1)\mathcal{N}'(\tilde{P}_\Lambda)$.
-/
theorem abs_chainedBellScore_le_two_mul_sub_two_add_faithfulChainedWitness {n : ℕ} (hn : 2 ≤ n)
    {ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    {PA : Fin n → ΛA → Bool → ℝ} {PB : Fin n → ΛB → Bool → ℝ} {pΛ : ΛA × ΛB → ℝ}
    (hPA : ∀ xA lA, IsProbDist (PA xA lA)) (hPB : ∀ xB lB, IsProbDist (PB xB lB))
    (hpΛ : IsQuasiprobability pΛ) :
    |chainedBellScore n (bellCorrelation (quasiHVProb PA PB pΛ))| ≤
      2 * (n : ℝ) - 2 + faithfulChainedWitness n pΛ := by
  have h1 := abs_chainedBellScore_le_two_mul_sub_two_add_chainedWitness hn hPA hPB hpΛ
  have h2 := chainedWitness_le_faithfulChainedWitness hPA hPB pΛ
  linarith

/-! ### Printed Branch Condition and Uniform $n \ge 2$ Counterexample -/

/-- Literal transcription of the misprinted step witness selecting $\mathcal{N}^{(x)}_+$ when
$E(0_A, x_B) + E(0_A, (x-1)_B) < 0$ and $\mathcal{N}^{(x)}_-$ otherwise. -/
noncomputable def printedChainedStepWitness (n : ℕ) {ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    (PA : Fin n → ΛA → Bool → ℝ) (PB : Fin n → ΛB → Bool → ℝ)
    (i : Fin (n - 1)) (pΛ : ΛA × ΛB → ℝ) : ℝ :=
  if bellCorrelation (quasiHVProb PA PB pΛ) ⟨0, by have := i.isLt; omega⟩
        ⟨i.1 + 1, by omega⟩ +
      bellCorrelation (quasiHVProb PA PB pΛ) ⟨0, by have := i.isLt; omega⟩
        ⟨i.1, by omega⟩ < 0 then
    chainedStepWitnessBranch n PA PB i 1 pΛ
  else
    chainedStepWitnessBranch n PA PB i (-1) pΛ

/-- Definitional unfolding of `printedChainedStepWitness`. -/
lemma printedChainedStepWitness_def (n : ℕ) {ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    (PA : Fin n → ΛA → Bool → ℝ) (PB : Fin n → ΛB → Bool → ℝ)
    (i : Fin (n - 1)) (pΛ : ΛA × ΛB → ℝ) :
    printedChainedStepWitness n PA PB i pΛ =
      if bellCorrelation (quasiHVProb PA PB pΛ) ⟨0, by have := i.isLt; omega⟩
            ⟨i.1 + 1, by omega⟩ +
          bellCorrelation (quasiHVProb PA PB pΛ) ⟨0, by have := i.isLt; omega⟩
            ⟨i.1, by omega⟩ < 0 then
        chainedStepWitnessBranch n PA PB i 1 pΛ
      else
        chainedStepWitnessBranch n PA PB i (-1) pΛ := by rfl

/-- Literal transcription of the misprinted total $n$-setting witness
$\sum_{i=0}^{n-2} \mathrm{printedChainedStepWitness}_n$. -/
noncomputable def printedChainedWitness (n : ℕ) {ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    (PA : Fin n → ΛA → Bool → ℝ) (PB : Fin n → ΛB → Bool → ℝ)
    (pΛ : ΛA × ΛB → ℝ) : ℝ :=
  ∑ i : Fin (n - 1), printedChainedStepWitness n PA PB i pΛ

/-- Definitional unfolding of `printedChainedWitness`. -/
lemma printedChainedWitness_def (n : ℕ) {ΛA ΛB : Type*} [Fintype ΛA] [Fintype ΛB]
    (PA : Fin n → ΛA → Bool → ℝ) (PB : Fin n → ΛB → Bool → ℝ)
    (pΛ : ΛA × ΛB → ℝ) :
    printedChainedWitness n PA PB pΛ =
      ∑ i : Fin (n - 1), printedChainedStepWitness n PA PB i pΛ := by rfl

/-- The misprinted $n$-setting witness still vanishes on every classical probability distribution.
-/
theorem isNegativityWitness_printedChainedWitness {n : ℕ} {ΛA ΛB : Type*}
    [Fintype ΛA] [Fintype ΛB] (PA : Fin n → ΛA → Bool → ℝ) (PB : Fin n → ΛB → Bool → ℝ) :
    IsNegativityWitness (printedChainedWitness n PA PB) := by
  rw [isNegativityWitness_iff]; intro p hp; rw [printedChainedWitness_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [printedChainedStepWitness_def]
  split_ifs
  · exact (isNegativityWitness_iff _).mp (isNegativityWitness_chainedStepWitnessBranch PA PB i 1)
      p hp
  · exact (isNegativityWitness_iff _).mp
      (isNegativityWitness_chainedStepWitnessBranch PA PB i (-1)) p hp

private def cexDetDist (s y : Bool) : ℝ := if y = s then 1 else 0

private lemma cexDetDist_isProbDist (s : Bool) : IsProbDist (cexDetDist s) := by
  simpa [cexDetDist] using (isProbDist_ite_eq s)

private lemma localExpectation_cexDetDist {X Λ : Type*} (S : X → Λ → Bool) (x : X) (l : Λ) :
    localExpectation (fun x' l' ↦ cexDetDist (S x' l')) x l = spinVal (S x l) := by
  rw [localExpectation_apply]; cases S x l <;> simp [cexDetDist]

private def cexSA (n : ℕ) (i : Fin n) (l : Fin 4) : Bool :=
  match l with
  | 0 => false
  | 1 => decide (0 < i.1)
  | 2 => decide (i.1 < n - 1)
  | 3 => decide (0 < i.1 ∧ i.1 < n - 1)

private def cexSB (n : ℕ) (j : Fin n) (l : Fin 4) : Bool :=
  match l with
  | 0 => decide (j.1 < n - 1)
  | 1 => false
  | 2 => decide (j.1 = n - 1)
  | 3 => false

private noncomputable def cexWeights : Fin 4 → ℝ
  | 0 => 5 / 12
  | 1 => 5 / 12
  | 2 => 5 / 12
  | 3 => -1 / 4

private noncomputable def cexE (m : ℕ) (l : Fin 4) (i j : Fin (m + 2)) : ℝ :=
  spinVal (cexSA (m + 2) i l) * spinVal (cexSB (m + 2) j l)

private noncomputable def cexTerm (m : ℕ) (xA xB : Fin (m + 2)) (yA yB : Bool)
    (l : Fin 4) : ℝ :=
  cexDetDist (cexSA (m + 2) xA l) yA * cexDetDist (cexSB (m + 2) xB l) yB * cexWeights l

private lemma cexTerm_nonneg (m : ℕ) (xA xB : Fin (m + 2)) (yA yB : Bool)
    {l : Fin 4} (hl : 0 ≤ cexWeights l) : 0 ≤ cexTerm m xA xB yA yB l :=
  mul_nonneg (mul_nonneg ((cexDetDist_isProbDist _).nonneg _)
    ((cexDetDist_isProbDist _).nonneg _)) hl

private lemma cex_quasiHVProb_nonneg (m : ℕ) (xA xB : Fin (m + 2)) (yA yB : Bool) :
    0 ≤ quasiHVProb (fun x l ↦ cexDetDist (cexSA (m + 2) x l))
      (fun x l ↦ cexDetDist (cexSB (m + 2) x l)) (diagQuasiHV cexWeights) xA xB yA yB := by
  rw [quasiHVProb_diagQuasiHV_apply, Fin.sum_univ_four]
  change 0 ≤ cexTerm m xA xB yA yB 0 + cexTerm m xA xB yA yB 1 + cexTerm m xA xB yA yB 2 +
    cexTerm m xA xB yA yB 3
  have h0 := cexTerm_nonneg m xA xB yA yB (l := 0) (by norm_num [cexWeights])
  have h1 := cexTerm_nonneg m xA xB yA yB (l := 1) (by norm_num [cexWeights])
  have h2 := cexTerm_nonneg m xA xB yA yB (l := 2) (by norm_num [cexWeights])
  by_cases h3 : yA = cexSA (m + 2) xA 3 ∧ yB = cexSB (m + 2) xB 3
  · rcases h3 with ⟨rfl, rfl⟩
    have hterm3 : cexTerm m xA xB (cexSA (m + 2) xA 3) (cexSB (m + 2) xB 3) 3 = -1 / 4 := by
      simp [cexTerm, cexDetDist, cexWeights]
    rcases (by omega : xA.1 = 0 ∨ (0 < xA.1 ∧ xA.1 < m + 1) ∨ xA.1 = m + 1) with
      hA0 | ⟨hpos, hlt⟩ | hlast
    · have : cexTerm m xA xB (cexSA (m + 2) xA 3) (cexSB (m + 2) xB 3) 1 = 5 / 12 := by
        simp [cexTerm, cexDetDist, cexSA, cexSB, hA0, cexWeights]
      linarith
    · have : cexTerm m xA xB (cexSA (m + 2) xA 3) (cexSB (m + 2) xB 3) 1 = 5 / 12 := by
        simp [cexTerm, cexDetDist, cexSA, cexSB, hpos, hlt, cexWeights]
      linarith
    · by_cases hxB : xB.1 = m + 1
      · have : cexTerm m xA xB (cexSA (m + 2) xA 3) (cexSB (m + 2) xB 3) 0 = 5 / 12 := by
          simp [cexTerm, cexDetDist, cexSA, cexSB, hlast, hxB, cexWeights]
        linarith
      · have : cexTerm m xA xB (cexSA (m + 2) xA 3) (cexSB (m + 2) xB 3) 2 = 5 / 12 := by
          simp [cexTerm, cexDetDist, cexSA, cexSB, hlast, hxB, cexWeights]
        linarith
  · have hterm3 : cexTerm m xA xB yA yB 3 = 0 := by
      by_cases hA : yA = cexSA (m + 2) xA 3
      · have hB : yB ≠ cexSB (m + 2) xB 3 := fun hb ↦ h3 ⟨hA, hb⟩
        simp [cexTerm, cexDetDist, hB]
      · simp [cexTerm, cexDetDist, hA]
    linarith

private lemma chainedBellScore_sum_mul {n : ℕ} (hn : 0 < n) {Λ : Type*} [Fintype Λ]
    (E : Λ → Fin n → Fin n → ℝ) (w : Λ → ℝ) :
    chainedBellScore n (fun i j ↦ ∑ l : Λ, E l i j * w l) =
      ∑ l : Λ, chainedBellScore n (E l) * w l := by
  simp only [chainedBellScore_def hn]
  have h1 : (∑ i : Fin n, ∑ l : Λ, E l i i * w l) = ∑ l : Λ, (∑ i : Fin n, E l i i) * w l := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  have h2 : (∑ i : Fin (n - 1), ∑ l : Λ, E l ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ * w l) =
      ∑ l : Λ, (∑ i : Fin (n - 1), E l ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩) * w l := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; ring

private lemma cex_sum_neg {k : ℕ} (f : Fin k → ℝ) (hf : ∀ i, f i = -1) :
    (∑ i : Fin k, f i) = -(k : ℝ) := by simp [hf]

private lemma cex_local_score (m : ℕ) (l : Fin 4) :
    chainedBellScore (m + 2) (cexE m l) =
      if l = 3 then 2 - 2 * (m : ℝ) else -(2 * (m : ℝ) + 2) := by
  fin_cases l
  · change chainedBellScore (m + 2) (cexE m 0) = if (0 : Fin 4) = 3 then 2 - 2 * (m : ℝ) else
      -(2 * (m : ℝ) + 2)
    rw [chainedBellScore_def (by omega : 0 < m + 2), Fin.sum_univ_castSucc]
    have h1 := cex_sum_neg (fun i : Fin (m + 1) ↦ cexE m 0 i.castSucc i.castSucc) fun i ↦ by
      simp [cexE, cexSA, cexSB, i.isLt]
    have h2 : (∑ i : Fin (m + 2 - 1), cexE m 0 ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩) =
        -((m + 1 : ℕ) : ℝ) :=
      cex_sum_neg (fun i : Fin (m + 1) ↦ cexE m 0 ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩) fun i ↦ by
        simp [cexE, cexSA, cexSB, (by have := i.isLt; omega : i.1 < m + 1)]
    have h3 : cexE m 0 (Fin.last (m + 1)) (Fin.last (m + 1)) = 1 := by simp [cexE, cexSA, cexSB]
    have h4 : cexE m 0 ⟨0, by omega⟩ ⟨m + 2 - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ = 1 := by
      simp [cexE, cexSA, cexSB]
    rw [h1, h2, h3, h4]; simp; ring
  · change chainedBellScore (m + 2) (cexE m 1) = if (1 : Fin 4) = 3 then 2 - 2 * (m : ℝ) else
      -(2 * (m : ℝ) + 2)
    rw [chainedBellScore_def (by omega : 0 < m + 2), Fin.sum_univ_succ]
    have h1 := cex_sum_neg (fun i : Fin (m + 1) ↦ cexE m 1 i.succ i.succ) fun _ ↦ by
      simp [cexE, cexSA, cexSB]
    have h2 : (∑ i : Fin (m + 2 - 1), cexE m 1 ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩) =
        -((m + 1 : ℕ) : ℝ) :=
      cex_sum_neg (fun i : Fin (m + 1) ↦ cexE m 1 ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩) fun _ ↦ by
        simp [cexE, cexSA, cexSB]
    have h3 : cexE m 1 0 0 = 1 := by simp [cexE, cexSA, cexSB]
    have h4 : cexE m 1 ⟨0, by omega⟩ ⟨m + 2 - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ = 1 := by
      simp [cexE, cexSA, cexSB]
    rw [h1, h2, h3, h4]; simp; ring
  · change chainedBellScore (m + 2) (cexE m 2) = if (2 : Fin 4) = 3 then 2 - 2 * (m : ℝ) else
      -(2 * (m : ℝ) + 2)
    rw [chainedBellScore_def (by omega : 0 < m + 2)]
    have h1 := cex_sum_neg (fun i : Fin (m + 2) ↦ cexE m 2 i i) fun i ↦ by
      by_cases hi : i.1 < m + 1
      · simp [cexE, cexSA, cexSB, hi, Nat.ne_of_lt hi]
      · simp [cexE, cexSA, cexSB, (by omega : i.1 = m + 1)]
    have h2 : (∑ i : Fin (m + 2 - 1), cexE m 2 ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩) =
        -(m : ℝ) + 1 := by
      change (∑ i : Fin (m + 1), cexE m 2 ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩) = -(m : ℝ) + 1
      rw [Fin.sum_univ_castSucc]
      rw [cex_sum_neg (fun i : Fin m ↦
        cexE m 2 ⟨i.castSucc.1 + 1, by omega⟩ ⟨i.castSucc.1, by omega⟩) fun i ↦ by
          have ha : i.1 + 1 < m + 1 := by omega
          have hb : ¬((i : ℕ) = m + 1) := by omega
          simp [cexE, cexSA, cexSB, ha, hb]]
      simp [cexE, cexSA, cexSB]
    have h3 : cexE m 2 ⟨0, by omega⟩ ⟨m + 2 - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ = 1 := by
      simp [cexE, cexSA, cexSB]
    rw [h1, h2, h3]; push_cast; simp; ring
  · change chainedBellScore (m + 2) (cexE m 3) = if (3 : Fin 4) = 3 then 2 - 2 * (m : ℝ) else
      -(2 * (m : ℝ) + 2)
    rw [chainedBellScore_def (by omega : 0 < m + 2), Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h1 := cex_sum_neg (fun i : Fin m ↦ cexE m 3 i.castSucc.succ i.castSucc.succ) fun i ↦ by
      simp [cexE, cexSA, cexSB, (by omega : i.1 + 1 < m + 1)]
    have h2 : (∑ i : Fin (m + 2 - 1), cexE m 3 ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩) =
        -(m : ℝ) + 1 := by
      change (∑ i : Fin (m + 1), cexE m 3 ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩) = -(m : ℝ) + 1
      rw [Fin.sum_univ_castSucc]
      rw [cex_sum_neg (fun i : Fin m ↦
        cexE m 3 ⟨i.castSucc.1 + 1, by omega⟩ ⟨i.castSucc.1, by omega⟩) fun i ↦ by
          simp [cexE, cexSA, cexSB, (by omega : i.1 + 1 < m + 1)]]
      simp [cexE, cexSA, cexSB]
    have h3 : cexE m 3 0 0 = 1 := by simp [cexE, cexSA, cexSB]
    have h4 : cexE m 3 (Fin.last m).succ (Fin.last m).succ = 1 := by simp [cexE, cexSA, cexSB]
    have h5 : cexE m 3 ⟨0, by omega⟩ ⟨m + 2 - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ = 1 := by
      simp [cexE, cexSA, cexSB]
    rw [h1, h2, h3, h4, h5]; simp; ring

private lemma cex_bellCorrelation_zero_eq (m : ℕ) (j : Fin (m + 2)) :
    bellCorrelation (quasiHVProb (fun x l ↦ cexDetDist (cexSA (m + 2) x l))
        (fun x l ↦ cexDetDist (cexSB (m + 2) x l)) (diagQuasiHV cexWeights))
      ⟨0, by omega⟩ j = if j.1 < m + 1 then (-2 / 3 : ℝ) else 1 := by
  rw [bellCorrelation_quasiHVProb, sum_mul_diagQuasiHV, Fin.sum_univ_four]
  simp_rw [localExpectation_cexDetDist]
  by_cases hj : j.1 < m + 1
  · simp [cexSA, cexSB, hj, Nat.ne_of_lt hj, cexWeights]; norm_num
  · simp [cexSA, cexSB, (by omega : j.1 = m + 1), cexWeights]; norm_num

private lemma cex_bellCorrelation_zero_step (m : ℕ) (i : Fin (m + 2 - 1)) :
    bellCorrelation (quasiHVProb (fun x l ↦ cexDetDist (cexSA (m + 2) x l))
        (fun x l ↦ cexDetDist (cexSB (m + 2) x l)) (diagQuasiHV cexWeights))
      ⟨0, by omega⟩ ⟨i.1 + 1, by omega⟩ +
      bellCorrelation (quasiHVProb (fun x l ↦ cexDetDist (cexSA (m + 2) x l))
        (fun x l ↦ cexDetDist (cexSB (m + 2) x l)) (diagQuasiHV cexWeights))
      ⟨0, by omega⟩ ⟨i.1, by omega⟩ =
      if i.1 + 1 < m + 1 then (-4 / 3 : ℝ) else 1 / 3 := by
  rw [cex_bellCorrelation_zero_eq m ⟨i.1 + 1, by omega⟩,
    cex_bellCorrelation_zero_eq m ⟨i.1, by omega⟩]
  have hi : i.1 < m + 1 := i.isLt
  split_ifs with h1 <;> first | omega | norm_num

private lemma cex_printedStep_eq_zero (m : ℕ) (i : Fin (m + 2 - 1)) :
    printedChainedStepWitness (m + 2) (fun x l ↦ cexDetDist (cexSA (m + 2) x l))
      (fun x l ↦ cexDetDist (cexSB (m + 2) x l)) i (diagQuasiHV cexWeights) = 0 := by
  rw [printedChainedStepWitness_def, cex_bellCorrelation_zero_step m i]
  have hw : ∀ k ∈ ({0, 1, 2} : Finset (Fin 4)), |cexWeights k| - cexWeights k = 0 := by
    intro k hk; fin_cases hk <;> norm_num [cexWeights]
  by_cases hlt : i.1 + 1 < m + 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by norm_num))),
      chainedStepWitnessBranch_def, chshWitnessBranch_def]
    simp_rw [sum_mul_abs_sub_diagQuasiHV, localExpectation_cexDetDist, Fin.sum_univ_four]
    have h3 : 2 + 1 * (spinVal (cexSA (m + 2) ⟨i.1 + 1, by omega⟩ 3) *
        spinVal (cexSB (m + 2) ⟨i.1 + 1, by omega⟩ 3) +
        spinVal (cexSA (m + 2) ⟨i.1 + 1, by omega⟩ 3) *
        spinVal (cexSB (m + 2) ⟨i.1, by omega⟩ 3)) = 0 := by simp [cexSA, cexSB, hlt]; norm_num
    rw [hw 0 (by decide), hw 1 (by decide), hw 2 (by decide), h3]; ring
  · have heq : i.1 + 1 = m + 1 := by have := i.isLt; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hlt h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (by norm_num at h)),
      chainedStepWitnessBranch_def, chshWitnessBranch_def]
    simp_rw [sum_mul_abs_sub_diagQuasiHV, localExpectation_cexDetDist, Fin.sum_univ_four]
    have h3 : 2 + (-1) * (spinVal (cexSA (m + 2) ⟨i.1 + 1, by omega⟩ 3) *
        spinVal (cexSB (m + 2) ⟨i.1 + 1, by omega⟩ 3) +
        spinVal (cexSA (m + 2) ⟨i.1 + 1, by omega⟩ 3) *
        spinVal (cexSB (m + 2) ⟨i.1, by omega⟩ 3)) = 0 := by simp [cexSA, cexSB, heq]; norm_num
    rw [hw 0 (by decide), hw 1 (by decide), hw 2 (by decide), h3]; ring

/-- Uniform all-$n \ge 2$ counterexample to the misprinted branch condition in
`printedChainedWitness`: for every $n \ge 2$, there exist valid $\lambda$-local probability
distributions $P_A, P_B$ and a quasiprobability distribution $\tilde{P}_\Lambda$ inducing a valid
observable conditional probability table $P \in \mathcal{P}$ such that every step sum
$E(0_A, x_B) + E(0_A, (x-1)_B)$ is strictly nonzero, `printedChainedWitness n PA PB pΛ = 0`, yet
$\lvert \mathrm{chainedBellScore}_n(E) \rvert = 2n - 1 > 2n - 2 + \mathrm{printedChainedWitness}_n$.
-/
theorem exists_counterexample_printedChainedWitness {n : ℕ} (hn : 2 ≤ n) :
    ∃ (PA : Fin n → Fin 4 → Bool → ℝ) (PB : Fin n → Fin 4 → Bool → ℝ)
      (pΛ : Fin 4 × Fin 4 → ℝ),
      (∀ xA lA, IsProbDist (PA xA lA)) ∧ (∀ xB lB, IsProbDist (PB xB lB)) ∧
      IsQuasiprobability pΛ ∧ IsCondProbDist (quasiHVProb PA PB pΛ) ∧
      (∀ i : Fin (n - 1),
        bellCorrelation (quasiHVProb PA PB pΛ) ⟨0, by omega⟩ ⟨i.1 + 1, by omega⟩ +
          bellCorrelation (quasiHVProb PA PB pΛ) ⟨0, by omega⟩ ⟨i.1, by omega⟩ ≠ 0) ∧
      printedChainedWitness n PA PB pΛ = 0 ∧
      2 * (n : ℝ) - 2 + printedChainedWitness n PA PB pΛ <
        |chainedBellScore n (bellCorrelation (quasiHVProb PA PB pΛ))| := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let PA : Fin (m + 2) → Fin 4 → Bool → ℝ := fun x l ↦ cexDetDist (cexSA (m + 2) x l)
  let PB : Fin (m + 2) → Fin 4 → Bool → ℝ := fun x l ↦ cexDetDist (cexSB (m + 2) x l)
  let pΛ : Fin 4 × Fin 4 → ℝ := diagQuasiHV cexWeights
  have hPA : ∀ xA lA, IsProbDist (PA xA lA) := fun xA lA ↦ cexDetDist_isProbDist _
  have hPB : ∀ xB lB, IsProbDist (PB xB lB) := fun xB lB ↦ cexDetDist_isProbDist _
  have hpΛ : IsQuasiprobability pΛ := isQuasiprobability_diagQuasiHV_iff.mpr (by
    rw [isQuasiprobability_iff, Fin.sum_univ_four]; norm_num [cexWeights])
  have hvalid : IsCondProbDist (quasiHVProb PA PB pΛ) := by
    rw [quasiHVProb_isCondProbDist_iff hPA hPB hpΛ]; exact cex_quasiHVProb_nonneg m
  have hcond : ∀ i : Fin (m + 2 - 1),
      bellCorrelation (quasiHVProb PA PB pΛ) ⟨0, by omega⟩ ⟨i.1 + 1, by omega⟩ +
        bellCorrelation (quasiHVProb PA PB pΛ) ⟨0, by omega⟩ ⟨i.1, by omega⟩ ≠ 0 := by
    intro i; dsimp only [PA, PB, pΛ]; rw [cex_bellCorrelation_zero_step m i]
    split_ifs <;> norm_num
  have hw0 : printedChainedWitness (m + 2) PA PB pΛ = 0 := by
    rw [printedChainedWitness_def]; exact Finset.sum_eq_zero fun i _ ↦ cex_printedStep_eq_zero m i
  have hscore : chainedBellScore (m + 2) (bellCorrelation (quasiHVProb PA PB pΛ)) =
      -(2 * ((m + 2 : ℕ) : ℝ) - 1) := by
    have hE : bellCorrelation (quasiHVProb PA PB pΛ) =
        fun i j ↦ ∑ l : Fin 4, cexE m l i j * cexWeights l := by
      ext i j; dsimp only [PA, PB, pΛ, cexE]
      rw [bellCorrelation_quasiHVProb, sum_mul_diagQuasiHV]; simp_rw [localExpectation_cexDetDist]
    rw [hE, chainedBellScore_sum_mul (by omega : 0 < m + 2) (cexE m) cexWeights, Fin.sum_univ_four,
      cex_local_score m 0, cex_local_score m 1, cex_local_score m 2, cex_local_score m 3]
    simp [cexWeights]; ring
  have hpos : (0 : ℝ) < 2 * ((m + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
  refine ⟨PA, PB, pΛ, hPA, hPB, hpΛ, hvalid, hcond, hw0, ?_⟩
  rw [hw0, hscore, abs_neg, abs_of_pos hpos]; linarith

end Papers.arxiv_2105_01685
