module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanchun Liu, Daniel E. Quevedo, Karl H.
   Johansson, Branka Vucetic, Yonghui Li, "Stability Conditions for Remote State Estimation of
   Multiple Systems over Multiple Markov Fading Channels", arXiv:2104.04181 (v3),
   https://arxiv.org/abs/2104.04181. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04181.SpecialCases

/-!
# Source Discrepancy Counterexamples and Joint Intended-Domain Witnesses

Constructs concrete counterexamples on canonical system and channel carriers satisfying all
standing hypotheses of `arXiv:2104.04181v1` (`DiscreteLTI` with $\mathbf{W} \succ 0$,
$\mathbf{V} \succ 0$, $\bar{\mathbf{P}} \succeq 0$, and `MarkovFadingChannel` with row-stochastic,
irreducible, aperiodic transition matrix $\mathbf{M}$), paired with sharp repaired statements and
multi-sensor, multi-channel, multi-dimensional intended-domain non-vacuity witnesses for Theorem 1.

## Main declarations

- `Papers.«arxiv-2104.04181».errata1Process`,
  `Papers.«arxiv-2104.04181».isSteadyStateKalman_errata1Process`,
  `Papers.«arxiv-2104.04181».counterexample_lemma_c_upper`: stable two-dimensional LTI process with
  $\rho(\mathbf{A}) = 1 / 2 \in (0, 1)$, steady-state local Kalman covariance
  $\bar{\mathbf{P}} = \frac{1}{2}\mathbf{I}_2$, and $c(i) \ge 2$ for $i \ge 1$, refuting the
  literal upper bound of `\ref{lem:c}` at $\varepsilon = 1 / 4$ (paired with
  `lemma_c_upper_repaired` in `SystemModel`).
- `Papers.«arxiv-2104.04181».errata2Channel`,
  `Papers.«arxiv-2104.04181».errata2Policy`,
  `Papers.«arxiv-2104.04181».counterexample_lemma_G_reducible`: primitive binary two-state,
  two-channel model and Type-II selection rule yielding $\mathbf{G} = \mathbf{I}_2$, which is
  reducible and admits distinct positive stationary probability vectors in the null space of
  $(\mathbf{I} - \mathbf{G})^\top$ (`\ref{lem:G}`, paired with `lemma_G_unichain_repaired` in
  `Necessity`).
- `Papers.«arxiv-2104.04181».errata3Channel`,
  `Papers.«arxiv-2104.04181».errata3Seq`,
  `Papers.«arxiv-2104.04181».errata3ClosedLoopPolicy`,
  `Papers.«arxiv-2104.04181».errata3Dist`,
  `Papers.«arxiv-2104.04181».counterexample_lemma_C_only`: primitive binary two-state, two-channel
  model and dyadic Type-II policy on `errata1Process` whose pre-cycle chain $\mathbf{G}$ is
  unichain with unique pre-cycle state $1$ and almost-sure cycle termination, satisfying
  `IsStableUnder` ($J < \infty$) and `cycleRenewalRatio < ⊤` while $\mathsf{E}[T] = \infty$ and
  $\mathsf{E}[C] = \infty$ (`\ref{lem:C_only}`, paired with `lemma_C_only` and
  `lemma_C_only_of_one_le_perronRoot` in `Necessity`).
- `Papers.«arxiv-2104.04181».swapMat`,
  `Papers.«arxiv-2104.04181».counterexample_lemma_tech_swap`,
  `Papers.«arxiv-2104.04181».lambdaStateL`,
  `Papers.«arxiv-2104.04181».lambdaStateInf`,
  `Papers.«arxiv-2104.04181».lambdaStateInf_le_lambdaInf`,
  `Papers.«arxiv-2104.04181».counterexample_lambda_m_inf_ne_lambdaInf`: permutation-matrix
  counterexample ($0 \neq 1$) to `\ref{lem:tech}`, repaired per-state inequality
  $\lambda_{m, \infty} \le \lambda_\infty$, and primitive binary Markov-channel counterexample
  ($0 \neq 1 / 2$) to $\max_m \lambda_{m, \infty} = \lambda_\infty$.
- `Papers.«arxiv-2104.04181».errata4Channel`,
  `Papers.«arxiv-2104.04181».counterexample_remark_4_elementwise`,
  `Papers.«arxiv-2104.04181».remark_4_repaired_right_mul`: primitive binary Markov-channel
  counterexample to the elementwise inequality $\min_{\mathbf{v}'} \mathbf{V}(\mathbf{v}')\mathbf{M}
  \le \mathbf{E}(\mathbf{v})$ in Remark 4 (`\ref{coro:compare}`), together with the repaired
  right-multiplied domination $\mathbf{M}\mathbf{V}(\mathbf{v}^\star) \le \mathbf{E}(\mathbf{v})$
  and cyclic spectral-radius identity.
- `Papers.«arxiv-2104.04181».intendedDomainChannel`,
  `Papers.«arxiv-2104.04181».intendedDomainProc`,
  `Papers.«arxiv-2104.04181».unstableDomainProc`,
  `Papers.«arxiv-2104.04181».intended_domain_stabilizable`,
  `Papers.«arxiv-2104.04181».intended_domain_not_stabilizable`,
  `Papers.«arxiv-2104.04181».intended_domain_nonvacuity`: concrete $N = 2$, $M = 2$, two-dimensional
  correlated steady-state Kalman witnesses verifying both directions of `theorem_1_iff`.

## Source correspondence

- `\label{lem:c}` (`draft_v1.tex` L304–308): `errata1Process`,
  `isSteadyStateKalman_errata1Process`, `perronRoot_errata1Process`,
  `two_le_traceErr_errata1Process`, `counterexample_lemma_c_upper`.
- `\label{lem:G}` (`draft_v1.tex` L511–536): `errata2Channel`, `errata2Policy`,
  `preCycleMat_errata2`, `counterexample_lemma_G_reducible`.
- `\label{lem:C_only}` (`draft_v1.tex` L579–583): `errata3Channel`, `errata3Seq`,
  `errata3ClosedLoopPolicy`, `errata3Dist`, `counterexample_lemma_C_only`.
- `\label{eq:lambda_m}`, `\label{lem:tech}` (`draft_v1.tex` L611–617, L737, L740–749): `swapMat`,
  `counterexample_lemma_tech_swap`, `lambdaStateL`, `lambdaStateInf`,
  `lambdaStateInf_le_lambdaInf`, `counterexample_lambda_m_inf_ne_lambdaInf`.
- `\label{coro:compare}`, `Remark 4` (`draft_v1.tex` L962–979): `errata4Channel`,
  `counterexample_remark_4_elementwise`, `remark_4_repaired_right_mul`.
- `\label{theo:main}` (intended-domain non-vacuity): `intendedDomainChannel`,
  `intendedDomainProc`, `unstableDomainProc`, `intended_domain_stabilizable`,
  `intended_domain_not_stabilizable`, `intended_domain_nonvacuity`.

## Source notes

Documents and machine-checks the four statement discrepancies of `arXiv:2104.04181v3` recorded in
`README.md#formalization-notes` (Lemma 1, Lemma 2, Lemma 3, and Lemma 5 / Eq. (39)), together
with the Remark 4 counterexample from `arXiv:2104.04181v1` (omitted in `v3`).
-/

public section

namespace Papers.arxiv_2104_04181

open Matrix ProbabilityTheory Finset
open scoped ENNReal

/-! ### 1. Counterexample to the literal upper bound in Lemma 1 (`\ref{lem:c}`) -/

section CounterexampleLemma1

/-- Two-dimensional stable `DiscreteLTI` process with $\mathbf{A} = \frac{1}{2}\mathbf{I}_2$,
$\mathbf{C} = \mathbf{I}_2$, $\mathbf{W} = \mathbf{I}_2 \succ 0$,
$\mathbf{V} = \frac{9}{10}\mathbf{I}_2 \succ 0$, and $\bar{\mathbf{P}} = \frac{1}{2}\mathbf{I}_2
\succ 0$, satisfying the steady-state local Kalman filter fixed-point equation (`\ref{sub:1}`). -/
noncomputable def errata1Process : DiscreteLTI (Fin 2) (Fin 2) where
  matA := (1 / 2 : ℝ) • 1
  matC := 1
  covW := 1
  covV := (9 / 10 : ℝ) • 1
  covPbar := (1 / 2 : ℝ) • 1
  cov_w_pos_def := Matrix.PosDef.one
  cov_v_pos_def := Matrix.PosDef.smul Matrix.PosDef.one (by norm_num)
  cov_pbar_pos_semidef := (Matrix.PosDef.smul Matrix.PosDef.one (by norm_num)).posSemidef

/-- `errata1Process` satisfies the steady-state local Kalman filter fixed-point condition
`DiscreteLTI.IsSteadyStateKalman` (`draft_v1.tex` L215–228). -/
theorem isSteadyStateKalman_errata1Process : errata1Process.IsSteadyStateKalman := by
  refine DiscreteLTI.isSteadyStateKalman_of_matC_one errata1Process rfl
    (Matrix.PosDef.smul Matrix.PosDef.one (by norm_num)) ?_
  have hVinv : errata1Process.covV⁻¹ = (10 / 9 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp [errata1Process])
  have hZ : zeta errata1Process.matA errata1Process.covW errata1Process.covPbar =
      (9 / 8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [zeta_def, errata1Process] <;> norm_num
  have hZinv : (zeta errata1Process.matA errata1Process.covW errata1Process.covPbar)⁻¹ =
      (8 / 9 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hZ]
    exact Matrix.inv_eq_right_inv
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  have hPinv : errata1Process.covPbar⁻¹ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp [errata1Process])
  rw [hVinv, hPinv, hZinv]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- The state transition matrix of `errata1Process` has spectral radius $1 / 2 \in (0, 1)$. -/
theorem perronRoot_errata1Process : Matrix.perronRoot errata1Process.matA = 1 / 2 := by
  refine perronRoot_eq_of_constant_rowSum ?_ (by norm_num) fun i ↦ ?_
  · intro a b; by_cases h : a = b <;> simp [errata1Process, h]
  · fin_cases i <;> simp [errata1Process, Fin.sum_univ_two]

/-- For every $i \ge 1$, the estimation error trace of `errata1Process` satisfies
$c(i) \ge \mathrm{Tr}(\mathbf{W}) = 2$. -/
theorem two_le_traceErr_errata1Process {i : ℕ} (hi : 1 ≤ i) : 2 ≤ traceErr errata1Process i := by
  have htr : errata1Process.covW.trace = 2 := by simp [errata1Process, Matrix.trace]
  linarith [trace_covW_le_traceErr errata1Process hi]

private lemma nat_cast_lt_two_pow (n : ℕ) : (n : ℝ) < (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    push_cast; rw [pow_succ]; linarith

/-- On the steady-state Kalman process `errata1Process` ($\rho(\mathbf{A}) = 1 / 2 \in (0, 1)$,
$\mathbf{W} = \mathbf{I}_2 \succ 0$), the literal upper bound
$c(i) < \kappa(\rho(\mathbf{A})^2 + \varepsilon)^i$ of `\ref{lem:c}` (`draft_v1.tex` L306) fails
at $\varepsilon = 1 / 4$, since $(\rho(\mathbf{A})^2 + 1 / 4)^i = (1 / 2)^i \to 0$ whereas
$c(i) \ge 2$ for all $i \ge 1$. (See `lemma_c_upper_repaired` for the valid bound with
$\max(\rho(\mathbf{A})^2, 1) + \varepsilon$.) -/
theorem counterexample_lemma_c_upper :
    errata1Process.IsSteadyStateKalman ∧
    0 < Matrix.perronRoot errata1Process.matA ∧
    Matrix.perronRoot errata1Process.matA < 1 ∧
    ¬ ∃ (N' : ℕ) (κ : ℝ), 0 < κ ∧ ∀ i > N',
      traceErr errata1Process i <
        κ * (Matrix.perronRoot errata1Process.matA ^ 2 + 1 / 4) ^ i := by
  refine ⟨isSteadyStateKalman_errata1Process, ?_, ?_, ?_⟩
  · rw [perronRoot_errata1Process]; norm_num
  · rw [perronRoot_errata1Process]; norm_num
  · rintro ⟨N', κ, hκ, hbound⟩
    let i : ℕ := max (N' + 1) (Nat.ceil κ + 1)
    have hi_gt : N' < i := lt_of_lt_of_le (Nat.lt_succ_self N') (le_max_left _ _)
    have hi_ge_one : 1 ≤ i := by omega
    have hκ_lt_i : κ < (i : ℝ) := by
      have hceil : κ ≤ (Nat.ceil κ : ℝ) := Nat.le_ceil κ
      have hle_cast : ((Nat.ceil κ + 1 : ℕ) : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      push_cast at hle_cast; linarith
    have hpow_gt : κ < (2 : ℝ) ^ i := hκ_lt_i.trans (nat_cast_lt_two_pow i)
    have htwo_pos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
    have hprod_lt_one : κ * (1 / 2 : ℝ) ^ i < 1 := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one htwo_pos]; exact hpow_gt
    have hupper := hbound i hi_gt
    have hbase : Matrix.perronRoot errata1Process.matA ^ 2 + (1 / 4 : ℝ) = 1 / 2 := by
      rw [perronRoot_errata1Process]; norm_num
    rw [hbase] at hupper
    linarith [two_le_traceErr_errata1Process hi_ge_one]

end CounterexampleLemma1

/-! ### 2. Counterexample to irreducibility and stationary uniqueness in Lemma 2 (`\ref{lem:G}`) -/

section CounterexampleLemma2

/-- $2 \times 2$ off-diagonal permutation (swap) matrix on `Fin 2`. -/
@[expose]
def swapMat : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ if i ≠ j then 1 else 0

@[simp]
lemma swapMat_apply (i j : Fin 2) : swapMat i j = if i ≠ j then 1 else 0 := rfl

private lemma swapMat_mul_self : swapMat * swapMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private noncomputable def uniformHalfMat : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1 / 2

private lemma uniformHalfMat_isStochastic :
    ProbabilityTheory.IsStochasticMatrix uniformHalfMat := by
  rw [ProbabilityTheory.isStochasticMatrix_iff]
  exact ⟨fun _ _ ↦ by norm_num [uniformHalfMat], fun _ ↦ by simp [uniformHalfMat]⟩

private lemma uniformHalfMat_isPrimitive : uniformHalfMat.IsPrimitive :=
  ⟨fun _ _ ↦ by norm_num [uniformHalfMat], 1, Nat.one_pos,
    fun _ _ ↦ by simp [pow_one, uniformHalfMat]⟩

private lemma uniformHalfMat_isIrreducible : uniformHalfMat.IsIrreducible :=
  ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic uniformHalfMat).mp
    uniformHalfMat_isPrimitive).1

private lemma uniformHalfMat_isAperiodic : uniformHalfMat.IsAperiodic :=
  ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic uniformHalfMat).mp
    uniformHalfMat_isPrimitive).2

/-- Two-state, two-channel binary Markov fading channel with uniform transition probabilities
$p_{i,j} = 1 / 2$ (row-stochastic, irreducible, and aperiodic) in which channel $m$ is reliable
precisely in channel state $s = m$. -/
noncomputable def errata2Channel : MarkovFadingChannel (Fin 2) 2 :=
  MarkovFadingChannel.ofBinary uniformHalfMat (fun s m ↦ decide (s = m))
    uniformHalfMat_isStochastic uniformHalfMat_isIrreducible uniformHalfMat_isAperiodic

private def flipFin2 (s : Fin 2) : Fin 2 := if s = 0 then 1 else 0

/-- AoI-indexed channel-selection sequence on `errata2Channel`: selects $v_0(s) = s$ on the first
attempt ($j = 0$) and $v_j(s) = 1 - s$ (`flipFin2`) for every $j \ge 1$. -/
def errata2Policy : ℕ → (Fin 2 → Fin 2)
  | 0 => id
  | _ + 1 => flipFin2

private lemma errMatrix_errata2_zero :
    errMatrix errata2Channel (errata2Policy 0) = (1 / 2 : ℝ) • swapMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [errata2Channel, errata2Policy, uniformHalfMat]

private lemma succMatrix_errata2_zero :
    succMatrix errata2Channel (errata2Policy 0) =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [errata2Channel, errata2Policy, uniformHalfMat]

private lemma errMatrix_errata2_succ (m : ℕ) :
    errMatrix errata2Channel (errata2Policy (m + 1)) =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [errata2Channel, errata2Policy, flipFin2, uniformHalfMat]

private lemma succMatrix_errata2_succ (m : ℕ) :
    succMatrix errata2Channel (errata2Policy (m + 1)) = (1 / 2 : ℝ) • swapMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [errata2Channel, errata2Policy, flipFin2, uniformHalfMat]

private lemma xiMat_errata2_succ (m : ℕ) :
    xiMat errata2Channel errata2Policy (m + 1) = ((1 / 2 : ℝ) ^ (m + 1)) • swapMat := by
  induction m with
  | zero => rw [xiMat_succ, xiMat_zero, Matrix.one_mul, errMatrix_errata2_zero, pow_one]
  | succ m ih =>
    rw [xiMat_succ, ih, errMatrix_errata2_succ, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, ← pow_succ]

private lemma tildeXiMat_errata2 (k : ℕ) :
    tildeXiMat errata2Channel errata2Policy k =
      ((1 / 2 : ℝ) ^ (k + 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  cases k with
  | zero => rw [tildeXiMat_def, xiMat_zero, Matrix.one_mul, succMatrix_errata2_zero, pow_one]
  | succ m =>
    rw [tildeXiMat_def, xiMat_errata2_succ, succMatrix_errata2_succ, Matrix.smul_mul,
      Matrix.mul_smul, swapMat_mul_self, smul_smul, ← pow_succ]

/-- `errata2Policy` is a genuine Type-II channel-selection rule (`Definition 2`). -/
theorem isTypeIIPolicy_errata2Policy : IsTypeIIPolicy errata2Channel errata2Policy := by
  rw [isTypeIIPolicy_iff]
  intro φ
  refine ⟨φ + 1, Nat.lt_succ_self φ, fun hzero ↦ ?_⟩
  rw [succMatrix_errata2_succ] at hzero
  have h01 := congr_fun (congr_fun hzero 0) 1
  simp at h01

/-- Under `errata2Channel` and `errata2Policy`, the pre-cycle transition matrix $\mathbf{G}$
equals the $2 \times 2$ identity matrix $\mathbf{I}_2$. -/
theorem preCycleMat_errata2 : preCycleMat errata2Channel errata2Policy = 1 := by
  ext i j
  rw [preCycleMat_apply]
  have hentry : ∀ k : ℕ, tildeXiMat errata2Channel errata2Policy k i j =
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := fun k ↦ by
    rw [tildeXiMat_errata2, Matrix.smul_apply, smul_eq_mul, pow_succ']
  simp_rw [hentry]
  by_cases hij : i = j
  · subst hij; simp only [Matrix.one_apply_eq, mul_one]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  · simp [Matrix.one_apply_ne hij]

/-- On the primitive Markov fading channel `errata2Channel` under the Type-II rule `errata2Policy`,
both channel states have positive pre-cycle self-transition probability ($\bar{M}_1 = \bar{M} = 2$,
so $\mathbf{G}' = \mathbf{G} = \mathbf{I}_2$), yet $\mathbf{G}$ is reducible and
$(\mathbf{I} - \mathbf{G})^\top$ admits distinct strictly positive probability vectors in its null
space (`\ref{lem:G}`, `draft_v1.tex` L513–536). -/
theorem counterexample_lemma_G_reducible :
    IsTypeIIPolicy errata2Channel errata2Policy ∧
    preCycleMat errata2Channel errata2Policy = 1 ∧
    (∀ j : Fin 2, 0 < preCycleMat errata2Channel errata2Policy j j) ∧
    ¬ (preCycleMat errata2Channel errata2Policy).IsIrreducible ∧
    ∃ β₁ β₂ : Fin 2 → ℝ,
      β₁ ≠ β₂ ∧
      (∀ i, 0 < β₁ i) ∧ ∑ i, β₁ i = 1 ∧
      (∀ i, 0 < β₂ i) ∧ ∑ i, β₂ i = 1 ∧
      (1 - preCycleMat errata2Channel errata2Policy)ᵀ *ᵥ β₁ = 0 ∧
      (1 - preCycleMat errata2Channel errata2Policy)ᵀ *ᵥ β₂ = 0 := by
  refine ⟨isTypeIIPolicy_errata2Policy, preCycleMat_errata2, ?_, ?_, ?_⟩
  · intro j; rw [preCycleMat_errata2, Matrix.one_apply_eq]; exact zero_lt_one
  · rw [preCycleMat_errata2]; intro hIrr
    obtain ⟨m, _, hm⟩ := hIrr.hasAccess 0 1
    rw [one_pow] at hm; simp at hm
  · let β₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 3 else 2 / 3
    let β₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 / 3 else 1 / 3
    refine ⟨β₁, β₂, fun heq ↦ ?_, fun i ↦ ?_, ?_, fun i ↦ ?_, ?_, ?_, ?_⟩
    · have h0 := congr_fun heq 0; dsimp only [β₁, β₂] at h0; norm_num at h0
    · fin_cases i <;> dsimp only [β₁] <;> norm_num
    · simp [β₁, Fin.sum_univ_two]; norm_num
    · fin_cases i <;> dsimp only [β₂] <;> norm_num
    · simp [β₂, Fin.sum_univ_two]; norm_num
    · rw [preCycleMat_errata2, sub_self, Matrix.transpose_zero, Matrix.zero_mulVec]
    · rw [preCycleMat_errata2, sub_self, Matrix.transpose_zero, Matrix.zero_mulVec]

end CounterexampleLemma2

/-! ### 3. Counterexample to Lemma 3 (`\ref{lem:C_only}`) under infinite mean cycle length -/

section CounterexampleLemma3

/-- Two-state, two-channel binary Markov fading channel with uniform transition matrix
$p_{i,j} = 1 / 2$ in which channel `0` is always unreliable and channel `1` succeeds precisely at
channel state $s = 1$ ($\mathbf{h}_0 = (0, 0)$, $\mathbf{h}_1 = (0, 1)$). -/
noncomputable def errata3Channel : MarkovFadingChannel (Fin 2) 2 :=
  MarkovFadingChannel.ofBinary uniformHalfMat (fun s m ↦ decide (s = 1 ∧ m = 1))
    uniformHalfMat_isStochastic uniformHalfMat_isIrreducible uniformHalfMat_isAperiodic

/-- Dyadic Type-II single-sensor channel-selection sequence (`\ref{lem:C_only}` counterexample):
selects the active channel `1` precisely at even dyadic cycle steps $k + 1 = 2^{r+1}$ ($r \ge 0$,
i.e., $\phi = 2^{r+1}$) and the always-off channel `0` otherwise. -/
def errata3Seq : ℕ → (Fin 2 → Fin 2) :=
  fun k _ ↦ if ∃ r < k + 2, k + 1 = 2 ^ (r + 1) then 1 else 0

/-- Stationary single-sensor closed-loop `Policy 1 2 (Fin 2)` realizing `errata3Seq`: at AoI
$\phi_0(t) = \phi$, schedules sensor `0` on channel `errata3Seq (φ - 1) s`. -/
def errata3ClosedLoopPolicy : Policy 1 2 (Fin 2) :=
  fun φ s ↦ AdmissibleAction.single 1 2 0 (errata3Seq (φ 0 - 1) s)

/-- Pre-cycle absorption-length distribution
$p(k) = \vartheta(\mathbf{L}_1 \tilde{\mathbf{\Xi}}(k))$ from the unique recurrent pre-cycle
state $1$ (`\ref{prob}`, `\ref{T}`, `\ref{C}`). -/
noncomputable def errata3Dist (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (matSum (rowProjMat (1 : Fin 2) * tildeXiMat errata3Channel errata3Seq k))

private noncomputable def col1HalfMat : Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ j ↦ if j = 1 then 1 / 2 else 0

private noncomputable def col1OneMat : Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ j ↦ if j = 1 then 1 else 0

private lemma uniformHalf_mul_uniformHalf : uniformHalfMat * uniformHalfMat = uniformHalfMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, uniformHalfMat]

private lemma uniformHalf_mul_col1Half : uniformHalfMat * col1HalfMat = col1HalfMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, uniformHalfMat, col1HalfMat]

private lemma errMatrix_errata3_zero : errMatrix errata3Channel (fun _ ↦ 0) = uniformHalfMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [errata3Channel, uniformHalfMat]

private lemma succMatrix_errata3_zero : succMatrix errata3Channel (fun _ ↦ 0) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [errata3Channel, uniformHalfMat]

private lemma succMatrix_errata3_one : succMatrix errata3Channel (fun _ ↦ 1) = col1HalfMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [errata3Channel, uniformHalfMat, col1HalfMat]

private lemma uniformHalf_mul_errOne_mul_uniformHalf :
    uniformHalfMat * errMatrix errata3Channel (fun _ ↦ 1) * uniformHalfMat =
      (1 / 2 : ℝ) • uniformHalfMat := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [errata3Channel, uniformHalfMat] <;> norm_num

private lemma not_exists_dyadic_between {r m : ℕ} (hgt : 2 ^ (r + 1) < m + 1)
    (hlt : m + 1 < 2 ^ (r + 2)) : ¬ ∃ s < m + 2, m + 1 = 2 ^ (s + 1) := by
  rintro ⟨s, _, hs⟩
  rcases lt_or_ge s (r + 1) with hslt | hsge
  · have hle : 2 ^ (s + 1) ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right Nat.two_pos (by omega)
    omega
  · have hge : 2 ^ (r + 2) ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right Nat.two_pos (by omega)
    omega

private lemma errata3Seq_dyadic (r : ℕ) : errata3Seq (2 ^ (r + 1) - 1) = fun _ ↦ 1 := by
  have hpos : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow (r + 1) 2 Nat.two_pos
  have hlt : r + 1 < 2 ^ (r + 1) := Nat.lt_pow_self (by norm_num : 1 < 2)
  have hex : ∃ s < 2 ^ (r + 1) - 1 + 2, 2 ^ (r + 1) - 1 + 1 = 2 ^ (s + 1) :=
    ⟨r, by omega, by omega⟩
  ext _; simp [errata3Seq, hex]

private lemma errata3Seq_non_dyadic {k : ℕ} (hk : ¬ ∃ r < k + 2, k + 1 = 2 ^ (r + 1)) :
    errata3Seq k = fun _ ↦ 0 := by
  ext _; simp [errata3Seq, hk]

private lemma xiMat_errata3_non_dyadic {r d : ℕ} (hd_ge : 2 ≤ d) (hd_lt : d ≤ 2 ^ (r + 1))
    (hprev : xiMat errata3Channel errata3Seq (2 ^ (r + 1) - 1) =
      ((1 / 2 : ℝ) ^ r) • uniformHalfMat) :
    xiMat errata3Channel errata3Seq (2 ^ (r + 1) - 1 + d) =
      ((1 / 2 : ℝ) ^ (r + 1)) • uniformHalfMat := by
  have hbase : 2 ≤ 2 ^ (r + 1) :=
    Nat.pow_le_pow_right Nat.two_pos (Nat.succ_le_succ (Nat.zero_le r))
  have hpow2 : 2 ^ (r + 2) = 2 ^ (r + 1) * 2 := pow_succ 2 (r + 1)
  obtain ⟨u, rfl⟩ : ∃ u : ℕ, d = u + 2 := ⟨d - 2, by omega⟩
  induction u with
  | zero =>
    have hidx1 : 2 ^ (r + 1) - 1 + 1 = 2 ^ (r + 1) := by omega
    have hidx2 : 2 ^ (r + 1) - 1 + (0 + 2) = 2 ^ (r + 1) + 1 := by omega
    have hnon : errata3Seq (2 ^ (r + 1)) = fun _ ↦ 0 :=
      errata3Seq_non_dyadic (not_exists_dyadic_between (r := r) (m := 2 ^ (r + 1))
        (by omega) (by omega))
    rw [hidx2, xiMat_succ, ← hidx1, xiMat_succ, hidx1, hprev, errata3Seq_dyadic r, hnon,
      errMatrix_errata3_zero, Matrix.smul_mul, Matrix.smul_mul,
      uniformHalf_mul_errOne_mul_uniformHalf, smul_smul, ← pow_succ]
  | succ u ih =>
    have hprev_u := ih (by omega) (by omega)
    have hidx : 2 ^ (r + 1) - 1 + (u + 1 + 2) = (2 ^ (r + 1) - 1 + (u + 2)) + 1 := by omega
    have hnon : errata3Seq (2 ^ (r + 1) - 1 + (u + 2)) = fun _ ↦ 0 :=
      errata3Seq_non_dyadic (not_exists_dyadic_between (r := r)
        (m := 2 ^ (r + 1) - 1 + (u + 2)) (by omega) (by omega))
    rw [hidx, xiMat_succ, hprev_u, hnon, errMatrix_errata3_zero, Matrix.smul_mul,
      uniformHalf_mul_uniformHalf]

private lemma xiMat_errata3_dyadic (r : ℕ) :
    xiMat errata3Channel errata3Seq (2 ^ (r + 1) - 1) = ((1 / 2 : ℝ) ^ r) • uniformHalfMat := by
  induction r with
  | zero =>
    have hnon0 : errata3Seq 0 = fun _ ↦ 0 := errata3Seq_non_dyadic fun ⟨s, _, hs⟩ ↦ by
      have : 2 ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right Nat.two_pos (Nat.succ_le_succ (Nat.zero_le s))
      omega
    change xiMat errata3Channel errata3Seq 1 = (1 : ℝ) • uniformHalfMat
    rw [one_smul, xiMat_succ, xiMat_zero, Matrix.one_mul, hnon0, errMatrix_errata3_zero]
  | succ r ih =>
    have hbase : 2 ≤ 2 ^ (r + 1) :=
      Nat.pow_le_pow_right Nat.two_pos (Nat.succ_le_succ (Nat.zero_le r))
    have hpow2 : 2 ^ (r + 2) = 2 ^ (r + 1) * 2 := pow_succ 2 (r + 1)
    have hsplit : 2 ^ (r + 2) - 1 = 2 ^ (r + 1) - 1 + 2 ^ (r + 1) := by omega
    rw [hsplit]
    exact xiMat_errata3_non_dyadic hbase le_rfl ih

private lemma tildeXiMat_errata3_dyadic (r : ℕ) :
    tildeXiMat errata3Channel errata3Seq (2 ^ (r + 1) - 1) = ((1 / 2 : ℝ) ^ r) • col1HalfMat := by
  rw [tildeXiMat_def, xiMat_errata3_dyadic r, errata3Seq_dyadic r, succMatrix_errata3_one,
    Matrix.smul_mul, uniformHalf_mul_col1Half]

private lemma tildeXiMat_errata3_non_dyadic {k : ℕ} (hk : ¬ ∃ r < k + 2, k + 1 = 2 ^ (r + 1)) :
    tildeXiMat errata3Channel errata3Seq k = 0 := by
  rw [tildeXiMat_def, errata3Seq_non_dyadic hk, succMatrix_errata3_zero, Matrix.mul_zero]

/-- `errata3Seq` is a genuine Type-II channel-selection rule (`Definition 2`). -/
theorem isTypeIIPolicy_errata3Seq : IsTypeIIPolicy errata3Channel errata3Seq := by
  rw [isTypeIIPolicy_iff]
  intro φ
  have hgt : φ + 2 < 2 ^ (φ + 2) := Nat.lt_pow_self (by norm_num : 1 < 2)
  refine ⟨2 ^ (φ + 2) - 1, by omega, ?_⟩
  rw [errata3Seq_dyadic (φ + 1), succMatrix_errata3_one]
  intro hzero
  have h01 := congr_fun (congr_fun hzero 0) 1
  simp [col1HalfMat] at h01

private lemma preCycleMat_errata3 : preCycleMat errata3Channel errata3Seq = col1OneMat := by
  have hStoch := isTypeIIPolicy_errata3Seq.isStochasticMatrix_preCycleMat errata3Channel
  have hcol0 : ∀ i : Fin 2, preCycleMat errata3Channel errata3Seq i 0 = 0 := fun i ↦ by
    rw [preCycleMat_apply]
    have hz : ∀ k : ℕ, tildeXiMat errata3Channel errata3Seq k i 0 = 0 := fun k ↦ by
      by_cases hk : ∃ r < k + 2, k + 1 = 2 ^ (r + 1)
      · obtain ⟨r, _, hr⟩ := hk
        have hk_eq : k = 2 ^ (r + 1) - 1 := by omega
        rw [hk_eq, tildeXiMat_errata3_dyadic]; simp [col1HalfMat]
      · rw [tildeXiMat_errata3_non_dyadic hk]; rfl
    simp_rw [hz, tsum_zero]
  ext i j
  fin_cases j
  · simp [hcol0 i, col1OneMat]
  · have hrow := hStoch.row_sum i
    rw [Fin.sum_univ_two, hcol0 i, zero_add] at hrow
    simpa [col1OneMat] using hrow

/-- `preCycleMat errata3Channel errata3Seq` is unichain with unique closed communicating class
`{1}` and column `0` identically zero. -/
theorem isUnichain_preCycleMat_errata3 : (preCycleMat errata3Channel errata3Seq).IsUnichain := by
  have hStoch := isTypeIIPolicy_errata3Seq.isStochasticMatrix_preCycleMat errata3Channel
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hStoch]
  refine ⟨1, fun x ↦ ⟨1, ?_⟩⟩
  rw [pow_one, preCycleMat_errata3]; simp [col1OneMat]

private lemma errata3Dist_dyadic (r : ℕ) :
    errata3Dist (2 ^ (r + 1) - 1) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (r + 1)) := by
  dsimp only [errata3Dist]
  rw [matSum_rowProjMat_mul, tildeXiMat_errata3_dyadic r]
  simp only [Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, col1HalfMat,
    Fin.isValue, zero_ne_one, ↓reduceIte, mul_zero, zero_add]
  rw [pow_succ]

private lemma tsum_errata3Dist : (∑' k : ℕ, errata3Dist k) = 1 := by
  have hStoch := isTypeIIPolicy_errata3Seq.isStochasticMatrix_preCycleMat errata3Channel
  have hrow := hStoch.row_sum 1
  have hsum_real : (∑' k : ℕ,
      matSum (rowProjMat (1 : Fin 2) * tildeXiMat errata3Channel errata3Seq k)) = 1 := by
    have hswap : ∑ j : Fin 2, preCycleMat errata3Channel errata3Seq 1 j =
        ∑' k : ℕ, matSum (rowProjMat (1 : Fin 2) * tildeXiMat errata3Channel errata3Seq k) := by
      rw [Fin.sum_univ_two, preCycleMat_apply, preCycleMat_apply,
        ← (summable_matSum_tildeXiMat errata3Channel errata3Seq 1).of_nonneg_of_le
          (fun k ↦ tildeXiMat_nonneg errata3Channel errata3Seq k 1 0)
          (fun k ↦ by rw [matSum_rowProjMat_mul, Fin.sum_univ_two]; linarith
            [tildeXiMat_nonneg errata3Channel errata3Seq k 1 1]) |>.tsum_add
          ((summable_matSum_tildeXiMat errata3Channel errata3Seq 1).of_nonneg_of_le
            (fun k ↦ tildeXiMat_nonneg errata3Channel errata3Seq k 1 1)
            (fun k ↦ by rw [matSum_rowProjMat_mul, Fin.sum_univ_two]; linarith
              [tildeXiMat_nonneg errata3Channel errata3Seq k 1 0]))]
      exact tsum_congr fun k ↦ by rw [matSum_rowProjMat_mul, Fin.sum_univ_two]
    linarith
  dsimp only [errata3Dist]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun k ↦ by
      rw [matSum_rowProjMat_mul]
      exact Finset.sum_nonneg fun j _ ↦ tildeXiMat_nonneg errata3Channel errata3Seq k 1 j)
    (summable_matSum_tildeXiMat errata3Channel errata3Seq 1), hsum_real, ENNReal.ofReal_one]

private lemma avgCycleLen_errata3Dist : avgCycleLen errata3Dist = ⊤ := by
  rw [avgCycleLen_def, eq_top_iff]
  refine le_of_forall_lt fun a ha ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt a.toReal
  have ha_lt_N : a < (N : ℝ≥0∞) := by
    calc a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal (ne_top_of_lt ha)).symm
      _ < ENNReal.ofReal (N : ℝ) := (ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr
          (lt_of_le_of_lt ENNReal.toReal_nonneg hN |> fun h ↦
            Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h))).mpr hN
      _ = (N : ℝ≥0∞) := ENNReal.ofReal_natCast N
  let f : ℕ → ℕ := fun r ↦ 2 ^ (r + 1) - 1
  have hinj : Set.InjOn f (Finset.range N : Set ℕ) := fun r₁ _ r₂ _ heq ↦ by
    dsimp only [f] at heq
    have h1 : 1 ≤ 2 ^ (r₁ + 1) := Nat.one_le_pow (r₁ + 1) 2 Nat.two_pos
    have h2 : 1 ≤ 2 ^ (r₂ + 1) := Nat.one_le_pow (r₂ + 1) 2 Nat.two_pos
    have hsucc := Nat.pow_right_injective (by norm_num : 2 ≤ 2)
      (by omega : 2 ^ (r₁ + 1) = 2 ^ (r₂ + 1))
    omega
  have hterm : ∀ r : ℕ, ((f r + 1 : ℕ) : ℝ≥0∞) * errata3Dist (f r) = 1 := fun r ↦ by
    dsimp only [f]
    have h1 : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow (r + 1) 2 (by norm_num)
    have hsub : 2 ^ (r + 1) - 1 + 1 = 2 ^ (r + 1) := by omega
    rw [errata3Dist_dyadic r, hsub, ← ENNReal.ofReal_natCast (2 ^ (r + 1)),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hprod : ((2 ^ (r + 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (r + 1) = 1 := by
      push_cast; rw [← mul_pow]; norm_num
    rw [hprod, ENNReal.ofReal_one]
  have hge_N : (N : ℝ≥0∞) ≤ ∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * errata3Dist k := by
    calc (N : ℝ≥0∞) = ∑ _r ∈ Finset.range N, (1 : ℝ≥0∞) := by simp
      _ = ∑ r ∈ Finset.range N, ((f r + 1 : ℕ) : ℝ≥0∞) * errata3Dist (f r) :=
          Finset.sum_congr rfl fun r _ ↦ (hterm r).symm
      _ = ∑ k ∈ (Finset.range N).image f, ((k + 1 : ℕ) : ℝ≥0∞) * errata3Dist k :=
          (Finset.sum_image (f := fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ≥0∞) * errata3Dist k)
            fun r₁ h₁ r₂ h₂ ↦ hinj h₁ h₂).symm
      _ ≤ ∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * errata3Dist k :=
          CompleteLattice.summable.sum_le_tsum _ (fun _ _ ↦ zero_le)
  exact ha_lt_N.trans_le hge_N

private lemma isStableUnder_errata3 :
    IsStableUnder errata3Channel (fun _ : Fin 1 ↦ errata1Process) errata3ClosedLoopPolicy
      (PMF.pure (fun _ ↦ 1, (1 : Fin 2))) := by
  have hlt : Matrix.perronRoot errata1Process.matA < 1 := by
    rw [perronRoot_errata1Process]; norm_num
  obtain ⟨B, _, hB⟩ := traceErr_uniform_bound_of_perronRoot_lt_one errata1Process hlt
  rw [isStableUnder_iff]
  refine ENNReal.sum_lt_top.mpr fun n _ ↦ ?_
  have hstep : ∀ t : ℕ, stepTraceMSE errata3Channel errata3ClosedLoopPolicy
      (PMF.pure (fun _ ↦ 1, (1 : Fin 2))) errata1Process n t ≤ ENNReal.ofReal B := fun t ↦ by
    rw [stepTraceMSE_eq_lintegral_dist, lintegral_toMeasure_eq_tsum]
    let μ_t := closedLoopDist errata3Channel errata3ClosedLoopPolicy
      (PMF.pure (fun _ ↦ 1, (1 : Fin 2))) t
    calc ∑' st : (Fin 1 → ℕ) × Fin 2, μ_t st * ENNReal.ofReal (traceErr errata1Process (st.1 n))
        ≤ ∑' st : (Fin 1 → ℕ) × Fin 2, μ_t st * ENNReal.ofReal B :=
          tsum_le_tsum fun st ↦
            mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hB (st.1 n))) zero_le
      _ = (∑' st : (Fin 1 → ℕ) × Fin 2, μ_t st) * ENNReal.ofReal B := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal B := by rw [μ_t.tsum_coe, one_mul]
  exact lt_of_le_of_lt
    (avgMSE_le_of_stepTraceMSE_le errata3Channel errata3ClosedLoopPolicy
      (PMF.pure (fun _ ↦ 1, (1 : Fin 2))) errata1Process n B 0
      (fun _ ht ↦ absurd ht (Nat.not_lt_zero _)) (fun t _ ↦ hstep t))
    ENNReal.ofReal_lt_top

/-- **Counterexample to the literal statement of Lemma 3 (`\ref{lem:C_only}`, `draft_v1.tex`
L579–583)**: on the steady-state Kalman process `errata1Process` ($\rho(\mathbf{A}) = 1 / 2 < 1$)
and primitive binary Markov fading channel `errata3Channel` under the dyadic Type-II policy
`errata3Seq` / `errata3ClosedLoopPolicy`:
1. `errata1Process` satisfies `IsSteadyStateKalman` with $0 < \rho(\mathbf{A}) < 1$;
2. `errata3Seq` is a Type-II policy whose pre-cycle chain `preCycleMat` is unichain with unique
   recurrent pre-cycle state $1$, and `errata3Dist` is a proper cycle-length probability
   distribution ($\sum_{k=0}^\infty p(k) = 1$);
3. Both the closed-loop time-average MSE $J$ (`IsStableUnder`, i.e., `avgMSE < ⊤`) and the
   renewal-reward cost rate `cycleRenewalRatio` are finite;
4. Yet $\mathsf{E}[T] = \infty$ (`avgCycleLen errata3Dist = ⊤`) and $\mathsf{E}[C] = \infty$
   (`avgCycleCost errata1Process errata3Dist = ⊤`), refuting the literal claim
   "$J < \infty \iff \mathsf{E}[C] < \infty$" without `avgCycleLen < ⊤` or $1 \le \rho(\mathbf{A})$
   (paired with `lemma_C_only` and `lemma_C_only_of_one_le_perronRoot` in `Necessity`). -/
theorem counterexample_lemma_C_only :
    errata1Process.IsSteadyStateKalman ∧
    IsTypeIIPolicy errata3Channel errata3Seq ∧
    (preCycleMat errata3Channel errata3Seq).IsUnichain ∧
    (∀ i j, preCycleMat errata3Channel errata3Seq i j = if j = 1 then 1 else 0) ∧
    (∑' k : ℕ, errata3Dist k) = 1 ∧
    IsStableUnder errata3Channel (fun _ : Fin 1 ↦ errata1Process) errata3ClosedLoopPolicy
      (PMF.pure (fun _ ↦ 1, (1 : Fin 2))) ∧
    cycleRenewalRatio errata1Process errata3Dist < ⊤ ∧
    avgCycleLen errata3Dist = ⊤ ∧
    avgCycleCost errata1Process errata3Dist = ⊤ := by
  have hsum := tsum_errata3Dist
  have hT := avgCycleLen_errata3Dist
  have hlt : Matrix.perronRoot errata1Process.matA < 1 := by
    rw [perronRoot_errata1Process]; norm_num
  exact ⟨isSteadyStateKalman_errata1Process, isTypeIIPolicy_errata3Seq,
    isUnichain_preCycleMat_errata3, fun i j ↦ by rw [preCycleMat_errata3]; rfl,
    hsum, isStableUnder_errata3,
    cycleRenewalRatio_lt_top_of_perronRoot_lt_one errata1Process hsum hlt,
    hT, avgCycleCost_eq_top_of_avgCycleLen_eq_top errata1Process hT⟩

end CounterexampleLemma3

/-! ### 4. Counterexamples to Lemma 5 and per-state spectral equality -/

section CounterexampleLemma5

private lemma liminf_atTop_eq_zero_of_subseq {u : ℕ → ℝ} (hnn : ∀ L, 0 ≤ u L)
    (hsub : ∀ N₀ : ℕ, ∃ L ≥ N₀, u L = 0) :
    Filter.liminf u Filter.atTop = 0 := by
  rw [Filter.liminf_eq]
  have h0_mem : (0 : ℝ) ∈ {a : ℝ | ∀ᶠ L in Filter.atTop, a ≤ u L} := by
    rw [Set.mem_ofPred_eq, Filter.eventually_atTop]
    exact ⟨0, fun L _ ↦ hnn L⟩
  have hub : ∀ a ∈ {a : ℝ | ∀ᶠ L in Filter.atTop, a ≤ u L}, a ≤ 0 := by
    intro a ha
    rw [Set.mem_ofPred_eq, Filter.eventually_atTop] at ha
    obtain ⟨N₀, hN₀⟩ := ha
    obtain ⟨L, hL_ge, hL_zero⟩ := hsub N₀
    exact (hN₀ L hL_ge).trans_eq hL_zero
  exact le_antisymm (csSup_le ⟨0, h0_mem⟩ hub) (le_csSup ⟨0, hub⟩ h0_mem)

private lemma liminf_atTop_const_one :
    Filter.liminf (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop = 1 := by
  rw [Filter.liminf_eq]
  have h1_mem : (1 : ℝ) ∈ {a : ℝ | ∀ᶠ _ : ℕ in Filter.atTop, a ≤ (1 : ℝ)} := by
    rw [Set.mem_ofPred_eq, Filter.eventually_atTop]
    exact ⟨0, fun _ _ ↦ le_rfl⟩
  have hub : ∀ a ∈ {a : ℝ | ∀ᶠ _ : ℕ in Filter.atTop, a ≤ (1 : ℝ)}, a ≤ 1 := by
    intro a ha
    rw [Set.mem_ofPred_eq, Filter.eventually_atTop] at ha
    obtain ⟨N₀, hN₀⟩ := ha
    exact hN₀ N₀ le_rfl
  exact le_antisymm (csSup_le ⟨1, h1_mem⟩ hub) (le_csSup ⟨1, hub⟩ h1_mem)

private lemma list_ofFn_const_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (L : ℕ) :
    (List.ofFn fun _ : Fin L ↦ A).prod = A ^ L := by
  induction L with
  | zero => simp
  | succ L ih => rw [List.ofFn_succ, List.prod_cons, ih, pow_succ']

private lemma perronRoot_zero_mat {ι : Type*} [Fintype ι] [Nonempty ι] :
    Matrix.perronRoot (0 : Matrix ι ι ℝ) = 0 :=
  perronRoot_eq_of_constant_rowSum (fun _ _ ↦ le_rfl) le_rfl fun _ ↦ by simp

private lemma perronRoot_eq_zero_of_sq_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hsq : A ^ 2 = 0) : Matrix.perronRoot A = 0 := by
  have hpow : Matrix.perronRoot A ^ 2 = 0 := by
    rw [← perronRoot_pow A (by norm_num : 0 < 2), hsq, perronRoot_zero_mat]
  exact sq_eq_zero_iff.mp hpow

private lemma swapMat_pow_odd (k : ℕ) : swapMat ^ (2 * k + 1) = swapMat := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hexp : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hexp, pow_add, ih, sq, swapMat_mul_self, Matrix.mul_one]

private lemma rowProjMat_mul_swapMat_sq (i : Fin 2) : (rowProjMat i * swapMat) ^ 2 = 0 := by
  ext a b
  rw [sq, Matrix.mul_apply]
  simp only [rowProjMat_mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hri : r = i
  · subst hri
    simp [swapMat]
  · simp [hri]

private lemma perronRoot_swapMat : Matrix.perronRoot swapMat = 1 :=
  perronRoot_eq_of_constant_rowSum
    (fun i j ↦ by by_cases h : i ≠ j <;> simp [swapMat, h])
    zero_le_one
    (fun i ↦ by fin_cases i <;> simp [swapMat, Fin.sum_univ_two])

/-- Counterexample to Lemma 5 (`\ref{lem:tech}`, `draft_v1.tex` L740–749): for the constant
permutation-matrix sequence $\mathbf{M}_k = \mathtt{swapMat}$, every coordinate projection
$\mathbf{L}_i \mathbf{M}_1 \cdots \mathbf{M}_L$ is nilpotent at odd $L$, giving
$\max_i \liminf_{L \to \infty} \rho(\mathbf{L}_i \mathbf{M}_1 \cdots \mathbf{M}_L)^{1/L} = 0$,
whereas $\liminf_{L \to \infty} \rho(\mathbf{M}_1 \cdots \mathbf{M}_L)^{1/L} = 1$. -/
theorem counterexample_lemma_tech_swap :
    (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 2 ↦
      Filter.liminf
        (fun L : ℕ ↦
          Matrix.perronRoot (rowProjMat i * (List.ofFn fun _ : Fin L ↦ swapMat).prod) ^
            (1 / (L : ℝ)))
        Filter.atTop) = 0 ∧
    Filter.liminf
        (fun L : ℕ ↦
          Matrix.perronRoot ((List.ofFn fun _ : Fin L ↦ swapMat).prod) ^ (1 / (L : ℝ)))
        Filter.atTop = 1 ∧
    (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 2 ↦
      Filter.liminf
        (fun L : ℕ ↦
          Matrix.perronRoot (rowProjMat i * (List.ofFn fun _ : Fin L ↦ swapMat).prod) ^
            (1 / (L : ℝ)))
        Filter.atTop) ≠
      Filter.liminf
        (fun L : ℕ ↦
          Matrix.perronRoot ((List.ofFn fun _ : Fin L ↦ swapMat).prod) ^ (1 / (L : ℝ)))
        Filter.atTop := by
  have hlhs_each : ∀ i : Fin 2,
      Filter.liminf
        (fun L : ℕ ↦
          Matrix.perronRoot (rowProjMat i * (List.ofFn fun _ : Fin L ↦ swapMat).prod) ^
            (1 / (L : ℝ)))
        Filter.atTop = 0 := by
    intro i
    refine liminf_atTop_eq_zero_of_subseq
      (fun L ↦ Real.rpow_nonneg (Matrix.perronRoot_nonneg _) _) fun N₀ ↦ ?_
    refine ⟨2 * N₀ + 1, by omega, ?_⟩
    rw [list_ofFn_const_prod, swapMat_pow_odd,
      perronRoot_eq_zero_of_sq_eq_zero (rowProjMat_mul_swapMat_sq i)]
    have hexp_ne : (1 / ((2 * N₀ + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    exact Real.zero_rpow hexp_ne
  have hlhs : (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 2 ↦
      Filter.liminf
        (fun L : ℕ ↦
          Matrix.perronRoot (rowProjMat i * (List.ofFn fun _ : Fin L ↦ swapMat).prod) ^
            (1 / (L : ℝ)))
        Filter.atTop) = 0 := by
    simp_rw [hlhs_each]
    exact Finset.sup'_const Finset.univ_nonempty 0
  have hrhs_fn : (fun L : ℕ ↦
      Matrix.perronRoot ((List.ofFn fun _ : Fin L ↦ swapMat).prod) ^ (1 / (L : ℝ))) =
      fun _ : ℕ ↦ (1 : ℝ) := by
    ext L
    rw [list_ofFn_const_prod, perronRoot_pow_nonempty, perronRoot_swapMat, one_pow, Real.one_rpow]
  have hrhs : Filter.liminf
      (fun L : ℕ ↦
        Matrix.perronRoot ((List.ofFn fun _ : Fin L ↦ swapMat).prod) ^ (1 / (L : ℝ)))
      Filter.atTop = 1 := by
    rw [hrhs_fn]
    exact liminf_atTop_const_one
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

/-- Per-state length-`L` spectral indicator
$\lambda_{m, L} = \min_{\mathbf{v}_1,\dots,\mathbf{v}_L}
\rho(\mathbf{L}_m \mathbf{E}(\mathbf{v}_1)\cdots\mathbf{E}(\mathbf{v}_L))^{1/L}$
(`draft_v1.tex` L615–617). -/
@[expose]
noncomputable def lambdaStateL {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) (m : S) (L : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun vSeq : Fin L → (S → Fin M) ↦
    (Matrix.perronRoot (rowProjMat m * wordProduct ch vSeq)) ^ (1 / (L : ℝ))

lemma lambdaStateL_def {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) (m : S) (L : ℕ) :
    lambdaStateL ch m L =
      Finset.univ.inf' Finset.univ_nonempty fun vSeq : Fin L → (S → Fin M) ↦
        (Matrix.perronRoot (rowProjMat m * wordProduct ch vSeq)) ^ (1 / (L : ℝ)) := rfl

/-- Per-state asymptotic spectral indicator
$\lambda_{m, \infty} = \liminf_{L \to \infty} \lambda_{m, L}$ (`\ref{eq:lambda_m}`). -/
@[expose]
noncomputable def lambdaStateInf {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) (m : S) : ℝ :=
  Filter.liminf (lambdaStateL ch m) Filter.atTop

lemma lambdaStateInf_def {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) (m : S) :
    lambdaStateInf ch m = Filter.liminf (lambdaStateL ch m) Filter.atTop := rfl

/-- Repaired spectral inequality (`\ref{lem:tech}` / `\ref{eq:lambda_m}`): the per-state
indicator $\lambda_{m, \infty}$ never exceeds $\lambda_\infty$, even though equality can fail. -/
theorem lambdaStateInf_le_lambdaInf {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {M : ℕ} [NeZero M] (ch : MarkovFadingChannel S M) (m : S) :
    lambdaStateInf ch m ≤ lambdaInf ch := by
  have hrow_le_prod : ∀ A : Matrix S S ℝ, (∀ i j, 0 ≤ A i j) →
      ∀ i j, (rowProjMat m * A) i j ≤ A i j := by
    intro A hA i j
    rw [rowProjMat_mul_apply]
    split_ifs with h
    · subst h; exact le_rfl
    · exact hA i j
  have hle_L : ∀ L : ℕ, 1 ≤ L → lambdaStateL ch m L ≤ lambdaL ch L := by
    intro L hL
    rw [lambdaStateL_def, lambdaL_def, Finset.le_inf'_iff]
    intro vSeq _
    refine (Finset.inf'_le _ (Finset.mem_univ vSeq)).trans ?_
    have hnn : ∀ i j, 0 ≤ (rowProjMat m * wordProduct ch vSeq) i j := by
      intro i j
      rw [rowProjMat_mul_apply]
      split_ifs
      · exact wordProduct_nonneg ch vSeq m j
      · exact le_rfl
    exact Real.rpow_le_rpow (Matrix.perronRoot_nonneg _)
      (perronRoot_le_of_entrywise_le hnn (hrow_le_prod _ (wordProduct_nonneg ch vSeq)))
      (by positivity)
  rw [lambdaStateInf_def, lambdaInf_def]
  have hbdd1 : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (lambdaStateL ch m) :=
    ⟨0, Filter.eventually_atTop.mpr ⟨1, fun L _ ↦ by
      change (0 : ℝ) ≤ lambdaStateL ch m L
      rw [lambdaStateL_def, Finset.le_inf'_iff]
      intro vSeq _
      exact Real.rpow_nonneg (Matrix.perronRoot_nonneg _) _⟩⟩
  have hbdd2 : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (lambdaL ch) :=
    ⟨1, Filter.eventually_atTop.mpr ⟨1, fun L _ ↦ lambdaL_le_one ch L⟩⟩
  exact Filter.liminf_le_liminf (Filter.eventually_atTop.mpr ⟨1, hle_L⟩)
    (hv := hbdd1) (hu := hbdd2.isCoboundedUnder_ge)

private lemma errMatrix_errata2Channel_rowSum (v : Fin 2 → Fin 2) (i : Fin 2) :
    ∑ j : Fin 2, errMatrix errata2Channel v i j = 1 / 2 := by
  have hv : v i = 0 ∨ v i = 1 := by omega
  rcases hv with h | h <;> simp [errata2Channel, uniformHalfMat, Fin.sum_univ_two, h]

private lemma wordProduct_errata2Channel_rowSum {L : ℕ}
    (vSeq : Fin L → (Fin 2 → Fin 2)) (i : Fin 2) :
    ∑ j : Fin 2, wordProduct errata2Channel vSeq i j = (1 / 2 : ℝ) ^ L := by
  induction L generalizing i with
  | zero =>
    rw [wordProduct_zero]
    simp [Matrix.one_apply]
  | succ L ih =>
    rw [wordProduct_snoc]
    calc ∑ j : Fin 2, (wordProduct errata2Channel (fun r : Fin L ↦ vSeq r.castSucc) *
            errMatrix errata2Channel (vSeq (Fin.last L))) i j
        = ∑ j : Fin 2, ∑ k : Fin 2,
            wordProduct errata2Channel (fun r : Fin L ↦ vSeq r.castSucc) i k *
              errMatrix errata2Channel (vSeq (Fin.last L)) k j := by
          simp [Matrix.mul_apply]
      _ = ∑ k : Fin 2, ∑ j : Fin 2,
            wordProduct errata2Channel (fun r : Fin L ↦ vSeq r.castSucc) i k *
              errMatrix errata2Channel (vSeq (Fin.last L)) k j := Finset.sum_comm
      _ = ∑ k : Fin 2, wordProduct errata2Channel (fun r : Fin L ↦ vSeq r.castSucc) i k *
            (∑ j : Fin 2, errMatrix errata2Channel (vSeq (Fin.last L)) k j) := by
          refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
      _ = (∑ k : Fin 2, wordProduct errata2Channel (fun r : Fin L ↦ vSeq r.castSucc) i k) *
            (1 / 2) := by
          simp_rw [errMatrix_errata2Channel_rowSum]
          exact (Finset.sum_mul _ _ _).symm
      _ = (1 / 2 : ℝ) ^ (L + 1) := by
          rw [ih, pow_succ]

private lemma rpow_pow_inv_nat {c : ℝ} (hc : 0 ≤ c) {L : ℕ} (hL : 1 ≤ L) :
    (c ^ L) ^ (1 / (L : ℝ)) = c := by
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast c L, ← Real.rpow_mul hc, mul_one_div_cancel hL_ne, Real.rpow_one]

/-- On `errata2Channel`, every length-$L$ word product ($L \ge 1$) has constant row sum
$(1 / 2)^L$, so $\lambda_L = 1 / 2$ for all $L \ge 1$ and $\lambda_\infty = 1 / 2$. -/
theorem lambdaInf_errata2Channel : lambdaInf errata2Channel = 1 / 2 := by
  have hL_eq : ∀ L : ℕ, 1 ≤ L → lambdaL errata2Channel L = 1 / 2 := by
    intro L hL
    have hv : ∀ vSeq : Fin L → (Fin 2 → Fin 2),
        (Matrix.perronRoot (wordProduct errata2Channel vSeq)) ^ (1 / (L : ℝ)) = 1 / 2 := by
      intro vSeq
      have hpr : Matrix.perronRoot (wordProduct errata2Channel vSeq) = (1 / 2 : ℝ) ^ L :=
        perronRoot_eq_of_constant_rowSum (wordProduct_nonneg errata2Channel vSeq)
          (by positivity) (wordProduct_errata2Channel_rowSum vSeq)
      rw [hpr]
      exact rpow_pow_inv_nat (by norm_num) hL
    rw [lambdaL_def]
    simp_rw [hv]
    exact Finset.inf'_const Finset.univ_nonempty (1 / 2)
  rw [lambdaInf_eq_iInf]
  have hconst : (fun L : {L : ℕ // 1 ≤ L} ↦ lambdaL errata2Channel L.1) = fun _ ↦ 1 / 2 := by
    ext L
    exact hL_eq L.1 L.2
  rw [hconst]
  have _ : Nonempty {L : ℕ // 1 ≤ L} := ⟨⟨1, le_rfl⟩⟩
  exact ciInf_const

/-- On `errata2Channel`, for every state $m$ and every $L \ge 1$, choosing channel $m$ on the
final step zeroes column $m$ of the word product, making
$\mathbf{L}_m \mathbf{E}(\mathbf{v}_1)\cdots\mathbf{E}(\mathbf{v}_L)$ nilpotent of index $2$ and
yielding $\lambda_{m, L} = 0$. -/
theorem lambdaStateL_errata2Channel (m : Fin 2) {L : ℕ} (hL : 1 ≤ L) :
    lambdaStateL errata2Channel m L = 0 := by
  have hnn : 0 ≤ lambdaStateL errata2Channel m L := by
    rw [lambdaStateL_def, Finset.le_inf'_iff]
    intro vSeq _
    exact Real.rpow_nonneg (Matrix.perronRoot_nonneg _) _
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, L = k + 1 := ⟨L - 1, by omega⟩
  let vKill : Fin (k + 1) → (Fin 2 → Fin 2) := fun _ _ ↦ m
  have hcol_zero : ∀ r : Fin 2, wordProduct errata2Channel vKill r m = 0 := by
    intro r
    rw [wordProduct_snoc, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have herr : errMatrix errata2Channel (vKill (Fin.last k)) s m = 0 := by
      simp [vKill, errata2Channel]
    rw [herr, mul_zero]
  have hsq_zero : (rowProjMat m * wordProduct errata2Channel vKill) ^ 2 = 0 := by
    ext a b
    rw [sq, Matrix.mul_apply]
    simp only [rowProjMat_mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hrm : r = m
    · rw [hrm]
      simp [hcol_zero m]
    · simp [hrm]
  have hle : lambdaStateL errata2Channel m (k + 1) ≤ 0 := by
    calc lambdaStateL errata2Channel m (k + 1)
        ≤ (Matrix.perronRoot (rowProjMat m * wordProduct errata2Channel vKill)) ^
            (1 / ((k + 1 : ℕ) : ℝ)) :=
          Finset.inf'_le _ (Finset.mem_univ vKill)
      _ = 0 := by
          rw [perronRoot_eq_zero_of_sq_eq_zero hsq_zero]
          exact Real.zero_rpow (by positivity)
  exact le_antisymm hle hnn

/-- Counterexample to $\max_{m \in \bar{\mathcal{M}}} \lambda_{m, \infty} = \lambda_\infty$
(`draft_v1.tex` L737) on the genuine irreducible aperiodic binary channel `errata2Channel`:
$\lambda_{m, \infty} = 0$ for every state $m$, whereas $\lambda_\infty = 1 / 2$. -/
theorem counterexample_lambda_m_inf_ne_lambdaInf :
    Finset.univ.sup' Finset.univ_nonempty (lambdaStateInf errata2Channel) = 0 ∧
    lambdaInf errata2Channel = 1 / 2 ∧
    Finset.univ.sup' Finset.univ_nonempty (lambdaStateInf errata2Channel) ≠
      lambdaInf errata2Channel := by
  have hstate : ∀ m : Fin 2, lambdaStateInf errata2Channel m = 0 := by
    intro m
    rw [lambdaStateInf_def]
    refine liminf_atTop_eq_zero_of_subseq ?_ fun N₀ ↦ ?_
    · intro L
      rw [lambdaStateL_def, Finset.le_inf'_iff]
      intro vSeq _
      exact Real.rpow_nonneg (Matrix.perronRoot_nonneg _) _
    · refine ⟨max N₀ 1, le_max_left N₀ 1, ?_⟩
      exact lambdaStateL_errata2Channel m (le_max_right N₀ 1)
  have hmax : Finset.univ.sup' Finset.univ_nonempty (lambdaStateInf errata2Channel) = 0 := by
    simp_rw [hstate]
    exact Finset.sup'_const Finset.univ_nonempty 0
  refine ⟨hmax, lambdaInf_errata2Channel, ?_⟩
  rw [hmax, lambdaInf_errata2Channel]
  norm_num

end CounterexampleLemma5

/-! ### 5. Counterexample and repaired domination for Remark 4 (`\ref{coro:compare}`) -/

section CounterexampleRemark4

/-- Two-state, two-channel binary Markov fading channel with uniform transition matrix
$p_{i,j} = 1 / 2$ in which both channels are `off` at state $0$ and `on` at state $1$. -/
noncomputable def errata4Channel : MarkovFadingChannel (Fin 2) 2 :=
  MarkovFadingChannel.ofBinary uniformHalfMat (fun s _ ↦ decide (s = 1))
    uniformHalfMat_isStochastic uniformHalfMat_isIrreducible uniformHalfMat_isAperiodic

/-- Counterexample to the literal elementwise inequality
$\min_{\mathbf{v}'} \mathbf{V}(\mathbf{v}')\mathbf{M} \le \mathbf{E}(\mathbf{v})$ in Remark 4
(`\ref{coro:compare}`, `draft_v1.tex` L972–978): on `errata4Channel`, for $\mathbf{v} \equiv 0$ and
every $\mathbf{v}'$, $[\mathbf{V}(\mathbf{v}')\mathbf{M}]_{0, 1} = 1 / 2 > 0 =
[\mathbf{E}(\mathbf{v})]_{0, 1}$. -/
theorem counterexample_remark_4_elementwise :
    ∃ v : Fin 2 → Fin 2, ∀ v' : Fin 2 → Fin 2,
      ¬ (((Matrix.diagonal fun s ↦ errata4Channel.dropProb s (v' s)) *
          errata4Channel.transMat) 0 1 ≤
        errMatrix errata4Channel v 0 1) := by
  refine ⟨fun _ ↦ 0, fun v' ↦ ?_⟩
  rw [Matrix.diagonal_mul]
  simp [errata4Channel, uniformHalfMat]

/-- Repaired domination for Remark 4 (`\ref{coro:compare}`): choosing at each state $s$ a channel
$v^\star(s) \in \arg\min_m d_{s, m}$ gives the entrywise bound
$\mathbf{M}\mathbf{V}(\mathbf{v}^\star) \le \mathbf{E}(\mathbf{v})$ for every $\mathbf{v}$, and
$\rho(\mathbf{V}(\mathbf{v}^\star)\mathbf{M}) = \rho(\mathbf{M}\mathbf{V}(\mathbf{v}^\star))$ by
cyclic commutativity of `perronRoot`. -/
theorem remark_4_repaired_right_mul {S : Type*} [Fintype S] [DecidableEq S]
    {M : ℕ} [NeZero M] (ch : MarkovFadingChannel S M) :
    ∃ vStar : S → Fin M,
      (∀ (v : S → Fin M) (i j : S),
        (ch.transMat * Matrix.diagonal (fun s ↦ ch.dropProb s (vStar s))) i j ≤
          errMatrix ch v i j) ∧
      Matrix.perronRoot
        (Matrix.diagonal (fun s ↦ ch.dropProb s (vStar s)) * ch.transMat) =
        Matrix.perronRoot
          (ch.transMat * Matrix.diagonal (fun s ↦ ch.dropProb s (vStar s))) := by
  have hmin : ∀ s : S, ∃ mStar : Fin M, ∀ m : Fin M, ch.dropProb s mStar ≤ ch.dropProb s m := by
    intro s
    obtain ⟨mStar, _, hmStar⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun m : Fin M ↦ ch.dropProb s m)
    exact ⟨mStar, fun m ↦ hmStar ▸ Finset.inf'_le _ (Finset.mem_univ m)⟩
  choose vStar hvStar using hmin
  refine ⟨vStar, fun v i j ↦ ?_, perronRoot_mul_comm _ _⟩
  rw [Matrix.mul_diagonal, errMatrix_apply]
  exact mul_le_mul_of_nonneg_left (hvStar j (v i)) (ch.trans_stoch.nonneg i j)

end CounterexampleRemark4

/-! ### 6. Joint intended-domain non-vacuity witnesses for Theorem 1 (`\ref{theo:main}`) -/

section IntendedDomainWitnesses

private def symmMat2 (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ if i = j then a else b

private lemma posDef_symmMat2 {a b : ℝ} (h1 : -a < b) (h2 : b < a) :
    (symmMat2 a b).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [symmMat2]
  · have hnz : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! hzero
      apply hx
      ext i
      fin_cases i <;> simp [hzero]
    have hsq_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      rcases hnz with h0 | h1_ne
      · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
        linarith [sq_nonneg (x 1)]
      · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1_ne
        linarith [sq_nonneg (x 0)]
    have hquad : star x ⬝ᵥ (symmMat2 a b *ᵥ x) =
        a * x 0 ^ 2 + 2 * b * x 0 * x 1 + a * x 1 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, symmMat2]
      simp only [↓reduceIte, Fin.isValue, one_ne_zero, zero_ne_one]
      ring
    rw [hquad]
    have hapb : 0 < a + b := by linarith
    have hamb : 0 < a - b := by linarith
    have htwo : (x 0 + x 1) ^ 2 + (x 0 - x 1) ^ 2 = 2 * (x 0 ^ 2 + x 1 ^ 2) := by ring
    have hid : 2 * (a * x 0 ^ 2 + 2 * b * x 0 * x 1 + a * x 1 ^ 2) =
        (a + b) * (x 0 + x 1) ^ 2 + (a - b) * (x 0 - x 1) ^ 2 := by ring
    rcases eq_or_lt_of_le (sq_nonneg (x 0 + x 1)) with hsq1 | hsq1
    · have hsq2 : 0 < (x 0 - x 1) ^ 2 := by linarith
      have hp2 : 0 < (a - b) * (x 0 - x 1) ^ 2 := mul_pos hamb hsq2
      have hnn1 : 0 ≤ (a + b) * (x 0 + x 1) ^ 2 := mul_nonneg hapb.le (sq_nonneg _)
      linarith
    · have hp1 : 0 < (a + b) * (x 0 + x 1) ^ 2 := mul_pos hapb hsq1
      have hnn2 : 0 ≤ (a - b) * (x 0 - x 1) ^ 2 := mul_nonneg hamb.le (sq_nonneg _)
      linarith

private lemma posDef_of_diag_pos_det_pos {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : M.IsSymm) (h00 : 0 < M 0 0) (hdet : 0 < M 0 0 * M 1 1 - M 0 1 * M 0 1) :
    M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun x hx ↦ ?_
  have h01 : M 1 0 = M 0 1 := by simpa using congrFun (congrFun hsym 0) 1
  have hnz : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! hzero
    apply hx
    ext i
    fin_cases i <;> simp [hzero]
  have hquad : star x ⬝ᵥ (M *ᵥ x) =
      M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, h01]
    ring
  rw [hquad]
  have hcomp : M 0 0 * (M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2) =
      (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 * M 0 1) * x 1 ^ 2 := by
    ring
  have hpos_prod : 0 < M 0 0 *
      (M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2) := by
    rw [hcomp]
    rcases hnz with h0 | h1
    · by_cases hx1 : x 1 = 0
      · have : 0 < (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 := by
          rw [hx1, mul_zero, add_zero]
          exact sq_pos_of_ne_zero (mul_ne_zero h00.ne' h0)
        linarith [mul_nonneg hdet.le (sq_nonneg (x 1))]
      · have : 0 < (M 0 0 * M 1 1 - M 0 1 * M 0 1) * x 1 ^ 2 :=
          mul_pos hdet (sq_pos_of_ne_zero hx1)
        linarith [sq_nonneg (M 0 0 * x 0 + M 0 1 * x 1)]
    · have : 0 < (M 0 0 * M 1 1 - M 0 1 * M 0 1) * x 1 ^ 2 :=
        mul_pos hdet (sq_pos_of_ne_zero h1)
      linarith [sq_nonneg (M 0 0 * x 0 + M 0 1 * x 1)]
  exact (mul_pos_iff_of_pos_left h00).mp hpos_prod

private noncomputable def witnessTransMat : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ if i = 0 then (if j = 0 then 3 / 5 else 2 / 5) else (if j = 0 then 1 / 4 else 3 / 4)

private lemma witnessTransMat_pos (i j : Fin 2) : 0 < witnessTransMat i j := by
  fin_cases i <;> fin_cases j <;> simp [witnessTransMat]

private lemma witnessTransMat_isStochastic :
    ProbabilityTheory.IsStochasticMatrix witnessTransMat := by
  rw [ProbabilityTheory.isStochasticMatrix_iff]
  refine ⟨fun i j ↦ (witnessTransMat_pos i j).le, fun i ↦ ?_⟩
  fin_cases i <;> simp [witnessTransMat, Fin.sum_univ_two] <;> norm_num

private lemma witnessTransMat_isPrimitive : witnessTransMat.IsPrimitive :=
  ⟨fun i j ↦ (witnessTransMat_pos i j).le, 1, Nat.one_pos,
    fun i j ↦ by simpa only [pow_one] using witnessTransMat_pos i j⟩

/-- Non-uniform correlated two-state, two-channel `MarkovFadingChannel` with transition matrix
$\begin{bmatrix} 3/5 & 2/5 \\ 1/4 & 3/4 \end{bmatrix}$ and state-correlated dropout probabilities
$(d_{0,0}, d_{0,1}) = (1/5, 2/5)$, $(d_{1,0}, d_{1,1}) = (1/2, 3/10)$. -/
noncomputable def intendedDomainChannel : MarkovFadingChannel (Fin 2) 2 where
  transMat := witnessTransMat
  dropProb := fun s m ↦
    if s = 0 then (if m = 0 then 1 / 5 else 2 / 5) else (if m = 0 then 1 / 2 else 3 / 10)
  trans_stoch := witnessTransMat_isStochastic
  trans_irr := ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic witnessTransMat).mp
    witnessTransMat_isPrimitive).1
  trans_ap := ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic witnessTransMat).mp
    witnessTransMat_isPrimitive).2
  drop_mem_icc := fun s m ↦ by
    fin_cases s <;> fin_cases m <;> simp <;> norm_num

private noncomputable def upperTriUnstableA : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ if i = 0 then (if j = 0 then 6 / 5 else 1 / 5) else (if j = 0 then 0 else 1)

private lemma perronRoot_upperTriUnstableA :
    Matrix.perronRoot upperTriUnstableA = 6 / 5 := by
  let e : Fin 2 ≃ Unit ⊕ Unit :=
    { toFun := fun i ↦ if i = 0 then Sum.inl () else Sum.inr ()
      invFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by rcases x with ⟨⟩ | ⟨⟩ <;> rfl }
  let B00 : Matrix Unit Unit ℝ := fun _ _ ↦ 6 / 5
  let B10 : Matrix Unit Unit ℝ := fun _ _ ↦ 1 / 5
  let B11 : Matrix Unit Unit ℝ := fun _ _ ↦ 1
  have hreind : Matrix.reindex e e upperTriUnstableAᵀ =
      Matrix.fromBlocks B00 0 B10 B11 := by
    ext x y
    rcases x with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rcases y with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rfl
  have h1 : Matrix.perronRoot B00 = 6 / 5 :=
    perronRoot_eq_of_constant_rowSum (fun _ _ ↦ by norm_num [B00]) (by norm_num)
      (fun _ ↦ by simp [B00])
  have h2 : Matrix.perronRoot B11 = 1 :=
    perronRoot_eq_of_constant_rowSum (fun _ _ ↦ by norm_num [B11]) (by norm_num)
      (fun _ ↦ by simp [B11])
  rw [← Matrix.perronRoot_transpose upperTriUnstableA, ← perronRoot_reindex e, hreind,
    perronRoot_fromBlocks_zero₁₂, h1, h2]
  norm_num

private noncomputable def intendedCovV0 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![506 / 131, 133 / 262], ![133 / 262, 866 / 131]]

private noncomputable def unstableCovV0 : Matrix (Fin 2) (Fin 2) ℝ :=
  symmMat2 (38 / 17) (19 / 34)

/-- Multi-sensor ($N = 2$), two-dimensional ($l_n = r_n = \mathrm{Fin}\,2$) LTI family in which
sensor $0$ has non-diagonal unstable dynamics $\mathbf{A}_0 = \begin{bmatrix} 6/5 & 1/5 \\ 0 & 1
\end{bmatrix}$ ($\rho(\mathbf{A}_0) = 6/5 > 1$) with non-diagonal positive-definite covariances
$\mathbf{W}_0, \mathbf{V}_0, \bar{\mathbf{P}}_0$, and sensor $1$ is marginally unstable
($\rho(\mathbf{A}_1) = 1$, $\mathbf{V}_1 = 2 \mathbf{I}_2$), both satisfying the steady-state
local Kalman filter fixed-point condition (`DiscreteLTI.IsSteadyStateKalman`). -/
noncomputable def intendedDomainProc : Fin 2 → DiscreteLTI (Fin 2) (Fin 2)
  | 0 =>
    { matA := upperTriUnstableA
      matC := 1
      covW := symmMat2 1 (1 / 4)
      covV := intendedCovV0
      covPbar := symmMat2 2 (1 / 2)
      cov_w_pos_def := posDef_symmMat2 (by norm_num) (by norm_num)
      cov_v_pos_def := posDef_of_diag_pos_det_pos
        (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
        (by norm_num [intendedCovV0]) (by norm_num [intendedCovV0])
      cov_pbar_pos_semidef := (posDef_symmMat2 (by norm_num) (by norm_num)).posSemidef }
  | 1 =>
    { matA := 1
      matC := 1
      covW := 1
      covV := (2 : ℝ) • 1
      covPbar := 1
      cov_w_pos_def := Matrix.PosDef.one
      cov_v_pos_def := Matrix.PosDef.smul Matrix.PosDef.one (by norm_num)
      cov_pbar_pos_semidef := Matrix.PosSemidef.one }

/-- Companion multi-sensor ($N = 2$) two-dimensional LTI family with unstable spectral radius
$\rho_{\max} = 3$ ($\mathbf{A}_0 = 3 \mathbf{I}_2$) exceeding the capacity of
`intendedDomainChannel`, while satisfying `DiscreteLTI.IsSteadyStateKalman` at both sensors. -/
noncomputable def unstableDomainProc : Fin 2 → DiscreteLTI (Fin 2) (Fin 2)
  | 0 =>
    { matA := (3 : ℝ) • 1
      matC := 1
      covW := symmMat2 1 (1 / 4)
      covV := unstableCovV0
      covPbar := symmMat2 2 (1 / 2)
      cov_w_pos_def := posDef_symmMat2 (by norm_num) (by norm_num)
      cov_v_pos_def := posDef_symmMat2 (by norm_num) (by norm_num)
      cov_pbar_pos_semidef := (posDef_symmMat2 (by norm_num) (by norm_num)).posSemidef }
  | 1 => intendedDomainProc 1

/-- Both sensors of `intendedDomainProc` satisfy `DiscreteLTI.IsSteadyStateKalman`. -/
theorem isSteadyStateKalman_intendedDomainProc (n : Fin 2) :
    (intendedDomainProc n).IsSteadyStateKalman := by
  fin_cases n
  · refine DiscreteLTI.isSteadyStateKalman_of_matC_one (intendedDomainProc 0) rfl
      (posDef_symmMat2 (by norm_num) (by norm_num)) ?_
    have hVinv : (intendedDomainProc 0).covV⁻¹ =
        Matrix.of ![![3464 / 13245, -266 / 13245], ![-266 / 13245, 2024 / 13245]] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [intendedDomainProc, intendedCovV0, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hZ : zeta (intendedDomainProc 0).matA (intendedDomainProc 0).covW
        (intendedDomainProc 0).covPbar =
        Matrix.of ![![21 / 5, 5 / 4], ![5 / 4, 3]] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [zeta_def, intendedDomainProc, upperTriUnstableA, symmMat2,
          Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hZinv : (zeta (intendedDomainProc 0).matA (intendedDomainProc 0).covW
        (intendedDomainProc 0).covPbar)⁻¹ =
        Matrix.of ![![240 / 883, -100 / 883], ![-100 / 883, 336 / 883]] := by
      rw [hZ]
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hPinv : (intendedDomainProc 0).covPbar⁻¹ =
        symmMat2 (8 / 15) (-2 / 15) := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [intendedDomainProc, symmMat2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [hVinv, hPinv, hZinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [symmMat2] <;> norm_num
  · refine DiscreteLTI.isSteadyStateKalman_of_matC_one (intendedDomainProc 1) rfl
      Matrix.PosDef.one ?_
    have hVinv : (intendedDomainProc 1).covV⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [intendedDomainProc]
    have hZ : zeta (intendedDomainProc 1).matA (intendedDomainProc 1).covW
        (intendedDomainProc 1).covPbar = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [zeta_def, intendedDomainProc] <;> norm_num
    have hZinv : (zeta (intendedDomainProc 1).matA (intendedDomainProc 1).covW
        (intendedDomainProc 1).covPbar)⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hZ]
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have hPinv : (intendedDomainProc 1).covPbar⁻¹ = (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      Matrix.inv_eq_right_inv (Matrix.mul_one 1)
    rw [hVinv, hPinv, hZinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Both sensors of `unstableDomainProc` satisfy `DiscreteLTI.IsSteadyStateKalman`. -/
theorem isSteadyStateKalman_unstableDomainProc (n : Fin 2) :
    (unstableDomainProc n).IsSteadyStateKalman := by
  fin_cases n
  · refine DiscreteLTI.isSteadyStateKalman_of_matC_one (unstableDomainProc 0) rfl
      (posDef_symmMat2 (by norm_num) (by norm_num)) ?_
    have hVinv : (unstableDomainProc 0).covV⁻¹ = symmMat2 (136 / 285) (-34 / 285) := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [unstableDomainProc, unstableCovV0, symmMat2,
          Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hZ : zeta (unstableDomainProc 0).matA (unstableDomainProc 0).covW
        (unstableDomainProc 0).covPbar = symmMat2 19 (19 / 4) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [zeta_def, unstableDomainProc, symmMat2] <;> norm_num
    have hZinv : (zeta (unstableDomainProc 0).matA (unstableDomainProc 0).covW
        (unstableDomainProc 0).covPbar)⁻¹ = symmMat2 (16 / 285) (-4 / 285) := by
      rw [hZ]
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [symmMat2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hPinv : (unstableDomainProc 0).covPbar⁻¹ = symmMat2 (8 / 15) (-2 / 15) := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [unstableDomainProc, symmMat2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [hVinv, hPinv, hZinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [symmMat2] <;> norm_num
  · exact isSteadyStateKalman_intendedDomainProc 1

/-- `intendedDomainProc` has maximum spectral radius $\rho_{\max} = 6 / 5$. -/
theorem rhoMax_intendedDomainProc : rhoMax intendedDomainProc = 6 / 5 := by
  rw [rhoMax_def]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    intro n _
    fin_cases n
    · simp only [intendedDomainProc, perronRoot_upperTriUnstableA, le_rfl]
    · simp only [intendedDomainProc, perronRoot_one']
      norm_num
  · have h0 := Finset.le_sup'
      (fun n : Fin 2 ↦ Matrix.perronRoot (intendedDomainProc n).matA) (Finset.mem_univ 0)
    simpa only [intendedDomainProc, perronRoot_upperTriUnstableA] using h0

/-- `unstableDomainProc` has maximum spectral radius $\rho_{\max} = 3$. -/
theorem rhoMax_unstableDomainProc : rhoMax unstableDomainProc = 3 := by
  have hpr3 : Matrix.perronRoot ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 3 :=
    perronRoot_eq_of_constant_rowSum
      (fun i j ↦ by by_cases h : i = j <;> simp [h])
      (by norm_num)
      (fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two])
  rw [rhoMax_def]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    intro n _
    fin_cases n
    · simp only [unstableDomainProc, hpr3, le_rfl]
    · simp only [unstableDomainProc, intendedDomainProc, perronRoot_one']
      norm_num
  · have h0 := Finset.le_sup'
      (fun n : Fin 2 ↦ Matrix.perronRoot (unstableDomainProc n).matA) (Finset.mem_univ 0)
    simpa only [unstableDomainProc, hpr3] using h0

private lemma errMatrix_intendedDomain_rowSum_ge (v : Fin 2 → Fin 2) (i : Fin 2) :
    (1 / 5 : ℝ) ≤ ∑ j : Fin 2, errMatrix intendedDomainChannel v i j := by
  have hdrop : ∀ j m : Fin 2, (1 / 5 : ℝ) ≤ intendedDomainChannel.dropProb j m := by
    intro j m
    fin_cases j <;> fin_cases m <;> simp [intendedDomainChannel] <;> norm_num
  calc (1 / 5 : ℝ)
      = (∑ j : Fin 2, intendedDomainChannel.transMat i j) * (1 / 5) := by
        rw [intendedDomainChannel.trans_stoch.row_sum i, one_mul]
    _ = ∑ j : Fin 2, intendedDomainChannel.transMat i j * (1 / 5) := Finset.sum_mul _ _ _
    _ ≤ ∑ j : Fin 2, errMatrix intendedDomainChannel v i j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [errMatrix_apply]
        exact mul_le_mul_of_nonneg_left (hdrop j (v i))
          (intendedDomainChannel.trans_stoch.nonneg i j)

private lemma wordProduct_intendedDomain_rowSum_ge {L : ℕ}
    (vSeq : Fin L → (Fin 2 → Fin 2)) (i : Fin 2) :
    (1 / 5 : ℝ) ^ L ≤ ∑ j : Fin 2, wordProduct intendedDomainChannel vSeq i j := by
  induction L generalizing i with
  | zero =>
    rw [wordProduct_zero]
    simp [Matrix.one_apply]
  | succ L ih =>
    rw [wordProduct_snoc]
    have hstep : ∑ j : Fin 2,
        (wordProduct intendedDomainChannel (fun r : Fin L ↦ vSeq r.castSucc) *
          errMatrix intendedDomainChannel (vSeq (Fin.last L))) i j =
        ∑ k : Fin 2, wordProduct intendedDomainChannel (fun r : Fin L ↦ vSeq r.castSucc) i k *
          (∑ j : Fin 2, errMatrix intendedDomainChannel (vSeq (Fin.last L)) k j) := by
      calc ∑ j : Fin 2, (wordProduct intendedDomainChannel (fun r : Fin L ↦ vSeq r.castSucc) *
              errMatrix intendedDomainChannel (vSeq (Fin.last L))) i j
          = ∑ j : Fin 2, ∑ k : Fin 2,
              wordProduct intendedDomainChannel (fun r : Fin L ↦ vSeq r.castSucc) i k *
                errMatrix intendedDomainChannel (vSeq (Fin.last L)) k j := by
            simp [Matrix.mul_apply]
        _ = ∑ k : Fin 2, ∑ j : Fin 2,
              wordProduct intendedDomainChannel (fun r : Fin L ↦ vSeq r.castSucc) i k *
                errMatrix intendedDomainChannel (vSeq (Fin.last L)) k j := Finset.sum_comm
        _ = ∑ k : Fin 2,
              wordProduct intendedDomainChannel (fun r : Fin L ↦ vSeq r.castSucc) i k *
                (∑ j : Fin 2, errMatrix intendedDomainChannel (vSeq (Fin.last L)) k j) := by
            refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hstep, pow_succ]
    calc (1 / 5 : ℝ) ^ L * (1 / 5)
        ≤ (∑ k : Fin 2,
            wordProduct intendedDomainChannel (fun r : Fin L ↦ vSeq r.castSucc) i k) *
          (1 / 5) := by
          gcongr
          exact ih (fun r : Fin L ↦ vSeq r.castSucc) i
      _ = ∑ k : Fin 2,
            wordProduct intendedDomainChannel (fun r : Fin L ↦ vSeq r.castSucc) i k * (1 / 5) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ k : Fin 2,
            wordProduct intendedDomainChannel (fun r : Fin L ↦ vSeq r.castSucc) i k *
              (∑ j : Fin 2, errMatrix intendedDomainChannel (vSeq (Fin.last L)) k j) := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (errMatrix_intendedDomain_rowSum_ge (vSeq (Fin.last L)) k)
            (wordProduct_nonneg intendedDomainChannel _ i k)

/-- Tight two-sided enclosure $1 / 5 \le \lambda_\infty < 1 / 2$ for `intendedDomainChannel`. -/
theorem lambdaInf_intendedDomainChannel_bounds :
    1 / 5 ≤ lambdaInf intendedDomainChannel ∧ lambdaInf intendedDomainChannel < 1 / 2 := by
  constructor
  · rw [lambdaInf_eq_iInf]
    refine le_ciInf fun L ↦ ?_
    rw [lambdaL_def, Finset.le_inf'_iff]
    intro vSeq _
    have hpr : (1 / 5 : ℝ) ^ L.1 ≤ Matrix.perronRoot (wordProduct intendedDomainChannel vSeq) :=
      Matrix.le_perronRoot_of_le_rowSum (wordProduct_nonneg intendedDomainChannel vSeq)
        (by positivity) (wordProduct_intendedDomain_rowSum_ge vSeq)
    have hrpow := Real.rpow_le_rpow (by positivity) hpr
      (by positivity : (0 : ℝ) ≤ 1 / (L.1 : ℝ))
    rwa [rpow_pow_inv_nat (by norm_num) L.2] at hrpow
  · have hrow_lt : ∀ i : Fin 2,
        ∑ j : Fin 2, (errMatrix intendedDomainChannel id ^ 1) i j < 1 / 2 := by
      intro i
      rw [pow_one]
      fin_cases i <;>
        simp [errMatrix_apply, intendedDomainChannel, witnessTransMat, Fin.sum_univ_two] <;>
        norm_num
    have hpr_lt : Matrix.perronRoot (errMatrix intendedDomainChannel id) < 1 / 2 := by
      simpa only [pow_one] using Matrix.perronRoot_lt_of_pow_rowSum_lt
        (errMatrix_nonneg intendedDomainChannel id) Nat.one_pos hrow_lt
    have hword1 : wordProduct intendedDomainChannel (fun _ : Fin 1 ↦ id) =
        errMatrix intendedDomainChannel id := by
      rw [wordProduct_snoc, wordProduct_zero, Matrix.one_mul]
    have hle1 : lambdaInf intendedDomainChannel ≤
        Matrix.perronRoot (errMatrix intendedDomainChannel id) := by
      calc lambdaInf intendedDomainChannel
          ≤ lambdaL intendedDomainChannel 1 := lambdaInf_le_lambdaL intendedDomainChannel le_rfl
        _ ≤ (Matrix.perronRoot
              (wordProduct intendedDomainChannel (fun _ : Fin 1 ↦ id))) ^ (1 / ((1 : ℕ) : ℝ)) :=
            lambdaL_le_perronRoot_rpow intendedDomainChannel (fun _ : Fin 1 ↦ id)
        _ = Matrix.perronRoot (errMatrix intendedDomainChannel id) := by simp [hword1]
    exact hle1.trans_lt hpr_lt

/-- **Positive intended-domain witness (`theorem_1_iff`)**: the non-degenerate $N = 2$, $M = 2$,
two-dimensional unstable LTI family `intendedDomainProc` over `intendedDomainChannel` satisfies
$\rho_{\max}^2 \lambda_\infty < 1$ and is uniformly mean-square stabilizable. -/
theorem intended_domain_stabilizable :
    rhoMax intendedDomainProc ^ 2 * lambdaInf intendedDomainChannel < 1 ∧
    IsStabilizable intendedDomainChannel intendedDomainProc := by
  have hprod : rhoMax intendedDomainProc ^ 2 * lambdaInf intendedDomainChannel < 1 := by
    rw [rhoMax_intendedDomainProc]
    have hlt := lambdaInf_intendedDomainChannel_bounds.2
    have hnn := lambdaInf_nonneg intendedDomainChannel
    nlinarith
  exact ⟨hprod, (theorem_1_iff intendedDomainChannel intendedDomainProc).mpr hprod⟩

/-- **Negative intended-domain witness (`theorem_1_iff`)**: on the same correlated channel
`intendedDomainChannel`, the more unstable $N = 2$, two-dimensional family `unstableDomainProc`
($\rho_{\max} = 3$) violates $\rho_{\max}^2 \lambda_\infty < 1$ and is not mean-square
stabilizable. -/
theorem intended_domain_not_stabilizable :
    ¬ (rhoMax unstableDomainProc ^ 2 * lambdaInf intendedDomainChannel < 1) ∧
    ¬ IsStabilizable intendedDomainChannel unstableDomainProc := by
  have hnot : ¬ (rhoMax unstableDomainProc ^ 2 * lambdaInf intendedDomainChannel < 1) := by
    rw [rhoMax_unstableDomainProc]
    have hge := lambdaInf_intendedDomainChannel_bounds.1
    nlinarith
  exact ⟨hnot, mt (theorem_1_iff intendedDomainChannel unstableDomainProc).mp hnot⟩

/-- Combined non-vacuity certificate verifying that `intendedDomainChannel`, `intendedDomainProc`,
and `unstableDomainProc` inhabit the non-degenerate multi-sensor, multi-channel, multi-dimensional,
steady-state Kalman regime of `arXiv:2104.04181v1` and exercise both directions of
`theorem_1_iff`. -/
theorem intended_domain_nonvacuity :
    (∀ n, (intendedDomainProc n).IsSteadyStateKalman) ∧
    (∀ n, (unstableDomainProc n).IsSteadyStateKalman) ∧
    1 < Matrix.perronRoot (intendedDomainProc 0).matA ∧
    Matrix.perronRoot (intendedDomainProc 1).matA = 1 ∧
    (intendedDomainProc 0).matA 0 1 ≠ 0 ∧
    (intendedDomainProc 0).covW 0 1 ≠ 0 ∧
    (intendedDomainProc 0).covPbar 0 1 ≠ 0 ∧
    IsStabilizable intendedDomainChannel intendedDomainProc ∧
    ¬ IsStabilizable intendedDomainChannel unstableDomainProc := by
  refine ⟨isSteadyStateKalman_intendedDomainProc, isSteadyStateKalman_unstableDomainProc,
    ?_, ?_, ?_, ?_, ?_, intended_domain_stabilizable.2, intended_domain_not_stabilizable.2⟩
  · simp only [intendedDomainProc, perronRoot_upperTriUnstableA]
    norm_num
  · simp only [intendedDomainProc, perronRoot_one']
  · simp [intendedDomainProc, upperTriUnstableA]
  · simp [intendedDomainProc, symmMat2]
  · simp [intendedDomainProc, symmMat2]

end IntendedDomainWitnesses

end Papers.arxiv_2104_04181
