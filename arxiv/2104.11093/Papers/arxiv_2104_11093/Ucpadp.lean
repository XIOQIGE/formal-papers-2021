module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Lock and Tomas McKelvey,
   "Undiscounted Control Policy Generation for Continuous-Valued Optimal Control by Approximate
   Dynamic Programming", arXiv:2104.11093 (v1), https://arxiv.org/abs/2104.11093. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2104_11093.DeviationHorizon
public import Papers.arxiv_2104_11093.FiniteHorizon

/-!
# The UCPADP Method, Horizon-Doubling Schedule, and Termination Guarantees

This module formalizes Section IV of Lock and
McKelvey (`arXiv:2104.11093v1`) on `Fin n → ℝ`, `Fin m → ℝ`, and `Fin l → ℝ`.

## Main declarations

- **Reverse-indexed backward policies & forward DP propagation**:
  `reversePolicyFamily`, `reversePolicyFamily_zero`, `reversePolicyFamily_sub_one`,
  `reversePolicyFamily_optimal_of_bellman`, `dpForwardStep`, `dpForwardStep_griddedFeasibleSet`,
  `alg_termination_iff_passesTerminationTest`.
- **UCPADP batch-doubling schedule & Bellman resumption**:
  `ucpadpBatchSize`, `ucpadpHorizon`, `ucpadpHorizon_zero`,
  `ucpadpHorizon_succ_eq_add_batch`, `ucpadpHorizon_succ_eq_two_mul_add`,
  `ucpadpHorizon_strictMono`, `tendsto_ucpadpHorizon_atTop`, `ucpadp_bellman_resumption`.
- **Stopping round, safety termination `N_max`, and horizon bracket `N_M ≤ N_M' ≤ 2 N_M`**:
  `UcpadpStopsAt`, `ucpadpStopRound`, `ucpadpOutputHorizon`, `ucpadpOutputPolicy`,
  `exists_ucpadpStopRound_of_pos`, `ucpadpStopRound_le_div_add_one`,
  `ucpadpOutputHorizon_spec`, `minHorizon_le_ucpadpOutputHorizon`,
  `ucpadpOutputHorizon_le_two_mul_minHorizon_add`, `ucpadpOutputHorizon_le_two_mul_minHorizon`,
  `ucpadpHorizon_exceeds_two_mul_witness`.
- **Grid-scaled tolerances & closed-loop approximation bounds**:
  `gridScaledTol`, `ucpadp_terminates_with_gridScaledTol`.

## Source correspondence

In `paper_rev_arxiv.tex` (`arXiv:2104.11093v1`, lines 506–568):
- `\label{sec:The-ucpadp-method}`, `\label{alg:ucpadp}` caption (reverse indexing
  `\mu_1 = \mu_{N-1}^{*N}` through `\mu_N = \mu_0^{*N}`), and line 551 `\mathrm{DP_{1-fw}}`:
  `reversePolicyFamily`, `reversePolicyFamily_optimal_of_bellman`, `dpForwardStep`,
  `dpForwardStep_griddedFeasibleSet`, `alg_termination_iff_passesTerminationTest`.
- Batch-doubling schedule (`N_b \leftarrow 2 N_b`, `N \leftarrow N + N_b`, lines 530, 541–555)
  and Bellman resumption across batches: `ucpadpBatchSize`, `ucpadpHorizon`,
  `ucpadpHorizon_succ_eq_add_batch`, `ucpadpHorizon_succ_eq_two_mul_add`,
  `ucpadp_bellman_resumption`.
- Safety bound `N_{\max}` (lines 534, 555) and horizon bracket `\label{eq:ucpadp-approx}`,
  `\label{eq:ucpadp-approx-horzlen}` (`N_M \le N_M' \le 2 N_M`):
  `UcpadpStopsAt`, `ucpadpStopRound`, `ucpadpOutputHorizon`, `ucpadpOutputPolicy`,
  `exists_ucpadpStopRound_of_pos`, `ucpadpOutputHorizon_le_two_mul_minHorizon`,
  `ucpadpHorizon_exceeds_two_mul_witness`.
- Practical grid-scaled tolerances `\varepsilon_\mu = 2 d_u`, `\varepsilon_x = 2 d_x` (line 563):
  `gridScaledTol`, `ucpadp_terminates_with_gridScaledTol`.

## Formalization Notes

- **Batch-doubling schedule (`N_b \leftarrow 2 N_b`) vs. tripling prose (`N, 3N, 9N, 27N, ...`) and
  `N_M' \le 2 N_M` (`\label{eq:ucpadp-approx-horzlen}`, lines 512, 530, 553)**: Doubling the batch
  size `N_b \leftarrow 2 N_b` in `\label{alg:ucpadp}` produces cumulative horizons
  `H_r = (2^{r+1} - 1) N_{\mathrm{init}} = N_{\mathrm{init}}, 3 N_{\mathrm{init}},
  7 N_{\mathrm{init}}, 15 N_{\mathrm{init}}, \dots` satisfying `H_{r+1} = 2 H_r + N_{\mathrm{init}}`
  (not `3^r N_{\mathrm{init}}`). When `H_{r-1} < N_M \le H_r`,
  `H_r \le 2 N_M + (N_{\mathrm{init}} - 2)`, so `N_M' \le 2 N_M` holds for
  `N_{\mathrm{init}} \in \{1, 2\}` (with `N_{\mathrm{init}} \le 2 N_M`), whereas
  `N_{\mathrm{init}} \ge 3` (e.g. `N_{\mathrm{init}} = 3`, `N_M = 4`, `H_1 = 9 > 8`) or
  `3^r N_{\mathrm{init}}` (e.g. `N_{\mathrm{init}} = 1`, `N_M = 4`, `3^2 = 9 > 8`) can exceed
  `2 N_M` (`ucpadpHorizon_exceeds_two_mul_witness`).
- **Reverse-indexing endpoint in `\label{lst:line_epstest}` (line 555)**: Under the caption's
  reverse indexing `\mu_{N - j} = \mu_{R, j}^{*N}`, the condition `0 \le j \le \lceil N/2 \rceil` in
  `\label{eq:cond-mu-test}` corresponds to `k = N - j \in [N - \lceil N/2 \rceil, N]` (which equals
  `[\lceil N/2 \rceil, N]` for even `N` and `[\lfloor N/2 \rfloor, N]` for odd `N`).
-/

@[expose] public section

namespace Papers.arxiv_2104_11093

/-! ### Reverse-indexed backward policies and forward ADP propagation -/

section AlgorithmPrimitives
variable {n m l : ℕ}

/-- Reverse-indexed `N`-horizon policy sequence `k ↦ μBack (N - k)` aligning the forward time index
`k` (`0 ≤ k < N`) with backward dynamic-programming iteration `N - k` (`μ_N = μ_{R,0}^{*N}` down to
`μ_1 = μ_{R,N-1}^{*N}`). -/
def reversePolicyFamily (μBack : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (N k : ℕ) :
    (Fin n → ℝ) → (Fin m → ℝ) :=
  μBack (N - k)

lemma reversePolicyFamily_def (μBack : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (N k : ℕ) :
    reversePolicyFamily μBack N k = μBack (N - k) := rfl

@[simp, grind =] lemma reversePolicyFamily_zero
    (μBack : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (N : ℕ) :
    reversePolicyFamily μBack N 0 = μBack N := by
  simp [reversePolicyFamily_def]

/-- At the final forward stage `k = N - 1` (`1 ≤ N`), `reversePolicyFamily μBack N (N - 1)`
equals the first backward-calculation policy `μBack 1`. -/
theorem reversePolicyFamily_sub_one
    (μBack : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) {N : ℕ} (hN : 1 ≤ N) :
    reversePolicyFamily μBack N (N - 1) = μBack 1 := by
  rw [reversePolicyFamily_def, show N - (N - 1) = 1 by omega]

/-- Backward Bellman verification phrased directly for `reversePolicyFamily μBack N`: over a
forward-invariant domain `D`, `reversePolicyFamily μBack N` is `N`-horizon optimal and its
initial feedback law `reversePolicyFamily μBack N 0 = μBack N` attains the optimal `N`-horizon
relaxed cost `(N : ℝ)⁻¹ * C N x₀`. -/
theorem reversePolicyFamily_optimal_of_bellman
    {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {lam : ℝ}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {D : Set (Fin n → ℝ)} {C : ℕ → (Fin n → ℝ) → ℝ}
    {μBack : ℕ → (Fin n → ℝ) → (Fin m → ℝ)} {N : ℕ}
    (hinv : ∀ x ∈ D, ∀ u, g x u ≤ 0 → fd x u ∈ D)
    (hC0 : ∀ x ∈ D, C 0 x = 0)
    (hstep : ∀ t < N, IsBellmanStepOn D D
      (relaxedStageCost fc fa lam) fd g (C t) (μBack (t + 1)) (C (t + 1))) :
    IsFiniteHorizonOptimalPolicySeq fc fd g fa lam N D (reversePolicyFamily μBack N) ∧
    ∀ x₀ ∈ D, IsFiniteRelaxedOptimal fc fd g fa lam N x₀
      (policySeqState fd (reversePolicyFamily μBack N) x₀)
      (fun k ↦ reversePolicyFamily μBack N k
        (policySeqState fd (reversePolicyFamily μBack N) x₀ k))
      ((N : ℝ)⁻¹ * C N x₀) := by
  have hver := bellman_verification_invariant hinv hC0 hstep
  exact ⟨hver.2, hver.1⟩

/-- One-step feasible forward-propagation filter (`\mathrm{DP_{1-fw}}` on initial states): retains
those `x₀ ∈ S` whose `(k + 1)`-st closed-loop state under `μ` satisfies `g ≤ 0`. -/
noncomputable def dpForwardStep
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (μ : (Fin n → ℝ) → (Fin m → ℝ)) (k : ℕ) (S : Finset (Fin n → ℝ)) :
    Finset (Fin n → ℝ) :=
  @Finset.filter _ (fun x₀ ↦
    g (closedLoopState fd μ x₀ (k + 1)) (μ (closedLoopState fd μ x₀ (k + 1))) ≤ 0)
    (Classical.decPred _) S

lemma dpForwardStep_def
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (μ : (Fin n → ℝ) → (Fin m → ℝ)) (k : ℕ) (S : Finset (Fin n → ℝ)) :
    dpForwardStep fd g μ k S =
      @Finset.filter _ (fun x₀ ↦
        g (closedLoopState fd μ x₀ (k + 1)) (μ (closedLoopState fd μ x₀ (k + 1))) ≤ 0)
        (Classical.decPred _) S := rfl

/-- Applying `dpForwardStep` at step `k` to `griddedFeasibleSet X fd g μ k` yields
`griddedFeasibleSet X fd g μ (k + 1)`. -/
theorem dpForwardStep_griddedFeasibleSet (X : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (μ : (Fin n → ℝ) → (Fin m → ℝ)) (k : ℕ) :
    dpForwardStep fd g μ k (griddedFeasibleSet X fd g μ k) =
      griddedFeasibleSet X fd g μ (k + 1) :=
  (griddedFeasibleSet_succ X fd g μ k).symm

/-- Equivalence between the reverse-indexed termination check (`k ∈ [N - ⌈N/2⌉, N]` for
`μ_k = μR N (N - k)`) with nonempty gridded feasible set and `PassesTerminationTest`. -/
theorem alg_termination_iff_passesTerminationTest {X : Finset (Fin n → ℝ)}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)} {εμ : Fin m → ℝ} {εx : Fin n → ℝ} {N : ℕ} :
    (0 < N ∧
      (griddedFeasibleSet X fd g (μR N 0) (halfHorizonCeil N)).Nonempty ∧
      (∀ i, ∀ x ∈ griddedFeasibleSet X fd g (μR N 0) (halfHorizonCeil N),
        ∀ k ∈ Finset.Icc (N - halfHorizonCeil N) N, |μR N 0 x i - μR N (N - k) x i| < εμ i) ∧
      (∀ i, ∀ x ∈ griddedFeasibleSet X fd g (μR N 0) (halfHorizonCeil N),
        |closedLoopState fd (μR N 0) x (halfHorizonCeil N) i -
          meanClosedLoopState (griddedFeasibleSet X fd g (μR N 0) (halfHorizonCeil N))
            fd (μR N 0) (halfHorizonCeil N) i| < εx i)) ↔
      PassesTerminationTest X fd g μR εμ εx N := by
  rw [passesTerminationTest_iff_pointwise]
  refine and_congr_right' (and_congr_right'
    (and_congr_left' (forall_congr' fun i ↦ forall₂_congr fun x _ ↦ ?_)))
  have hhalf := halfHorizonCeil_le N
  refine ⟨fun h k' hk' ↦ ?_, fun h k hk ↦ ?_⟩
  · have hmem : N - k' ∈ Finset.Icc (N - halfHorizonCeil N) N :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    simpa [show N - (N - k') = k' by omega] using h (N - k') hmem
  · rw [Finset.mem_Icc] at hk
    exact h (N - k) (by omega)

end AlgorithmPrimitives

/-! ### UCPADP batch-doubling schedule and Bellman resumption -/

section HorizonSchedule

/-- Number of backward dynamic-programming steps `N_b(r) = 2 ^ r * nInit` executed during outer
round `r : ℕ` of UCPADP. -/
def ucpadpBatchSize (nInit r : ℕ) : ℕ := 2 ^ r * nInit

lemma ucpadpBatchSize_def (nInit r : ℕ) : ucpadpBatchSize nInit r = 2 ^ r * nInit := rfl

@[simp, grind =] lemma ucpadpBatchSize_zero (nInit : ℕ) : ucpadpBatchSize nInit 0 = nInit := by
  simp [ucpadpBatchSize_def]

@[simp, grind =] lemma ucpadpBatchSize_succ (nInit r : ℕ) :
    ucpadpBatchSize nInit (r + 1) = 2 * ucpadpBatchSize nInit r := by
  rw [ucpadpBatchSize_def, ucpadpBatchSize_def, pow_succ']; ring

/-- Cumulative problem horizon `H_r = (2 ^ (r + 1) - 1) * nInit` tested at the end of outer round
`r : ℕ` in UCPADP (`nInit, 3 * nInit, 7 * nInit, 15 * nInit, ...`). -/
def ucpadpHorizon (nInit r : ℕ) : ℕ := (2 ^ (r + 1) - 1) * nInit

lemma ucpadpHorizon_def (nInit r : ℕ) : ucpadpHorizon nInit r = (2 ^ (r + 1) - 1) * nInit := rfl

@[simp, grind =] lemma ucpadpHorizon_zero (nInit : ℕ) : ucpadpHorizon nInit 0 = nInit := by
  simp [ucpadpHorizon_def]

/-- Cumulative horizon update `N ← N + N_b` across outer round `r + 1` of UCPADP. -/
theorem ucpadpHorizon_succ_eq_add_batch (nInit r : ℕ) :
    ucpadpHorizon nInit (r + 1) = ucpadpHorizon nInit r + ucpadpBatchSize nInit (r + 1) := by
  rw [ucpadpHorizon_def, ucpadpHorizon_def, ucpadpBatchSize_def, ← Nat.add_mul]
  congr 1
  have h1 : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
  have h2 : 2 ^ (r + 1 + 1) = 2 ^ (r + 1) + 2 ^ (r + 1) := by rw [pow_succ']; omega
  omega

/-- Exact horizon-doubling recurrence `H_{r + 1} = 2 * H_r + nInit` for UCPADP. -/
theorem ucpadpHorizon_succ_eq_two_mul_add (nInit r : ℕ) :
    ucpadpHorizon nInit (r + 1) = 2 * ucpadpHorizon nInit r + nInit := by
  rw [ucpadpHorizon_succ_eq_add_batch, ucpadpBatchSize_def, ucpadpHorizon_def]
  have h1 : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
  zify [h1]
  ring

/-- Positivity of `ucpadpHorizon nInit r` whenever `0 < nInit`. -/
theorem ucpadpHorizon_pos {nInit : ℕ} (hn : 0 < nInit) (r : ℕ) : 0 < ucpadpHorizon nInit r := by
  rw [ucpadpHorizon_def]
  have h1 : 1 ≤ 2 ^ (r + 1) - 1 := by
    have : 2 ≤ 2 ^ (r + 1) := Nat.le_self_pow (Nat.succ_ne_zero r) 2
    omega
  exact Nat.mul_pos h1 hn

/-- Strict monotonicity of `ucpadpHorizon nInit` in the round index `r` when `0 < nInit`. -/
theorem ucpadpHorizon_strictMono {nInit : ℕ} (hn : 0 < nInit) :
    StrictMono (ucpadpHorizon nInit) :=
  strictMono_nat_of_lt_succ fun r ↦ by
    rw [ucpadpHorizon_succ_eq_two_mul_add]
    have hp := ucpadpHorizon_pos hn r
    omega

/-- Monotonicity of `ucpadpHorizon nInit` in `r` for every `nInit : ℕ`. -/
theorem ucpadpHorizon_mono (nInit : ℕ) : Monotone (ucpadpHorizon nInit) := by
  rcases Nat.eq_zero_or_pos nInit with rfl | hn
  · intro a b _; simp [ucpadpHorizon_def]
  · exact (ucpadpHorizon_strictMono hn).monotone

/-- Linear lower bound `(r + 1) * nInit ≤ ucpadpHorizon nInit r`. -/
theorem le_ucpadpHorizon (nInit r : ℕ) : (r + 1) * nInit ≤ ucpadpHorizon nInit r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [ucpadpHorizon_succ_eq_two_mul_add]
    have h1 : nInit ≤ ucpadpHorizon nInit r := by
      simpa using ucpadpHorizon_mono nInit (Nat.zero_le r)
    calc (r + 1 + 1) * nInit = (r + 1) * nInit + nInit := by ring
      _ ≤ ucpadpHorizon nInit r + ucpadpHorizon nInit r := Nat.add_le_add ih h1
      _ ≤ 2 * ucpadpHorizon nInit r + nInit := by omega

/-- Unbounded growth `ucpadpHorizon nInit r → ∞` as `r → ∞` when `0 < nInit`. -/
theorem tendsto_ucpadpHorizon_atTop {nInit : ℕ} (hn : 0 < nInit) :
    Filter.Tendsto (ucpadpHorizon nInit) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun r hr ↦ by
    have hlin := le_ucpadpHorizon nInit r
    nlinarith⟩

/-- Backward Bellman resumption across UCPADP outer rounds: resuming `ucpadpBatchSize nInit (r + 1)`
backward Bellman steps from `C₁ (ucpadpHorizon nInit r)` produces an exact optimal policy sequence
at cumulative horizon `ucpadpHorizon nInit (r + 1)`. -/
theorem ucpadp_bellman_resumption {n m l : ℕ}
    {fc fa : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {lam : ℝ}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {D : Set (Fin n → ℝ)} {C₁ C₂ : ℕ → (Fin n → ℝ) → ℝ}
    {μ₁ μ₂ : ℕ → (Fin n → ℝ) → (Fin m → ℝ)} {nInit r : ℕ}
    (hinv : ∀ x ∈ D, ∀ u, g x u ≤ 0 → fd x u ∈ D)
    (hC0 : ∀ x ∈ D, C₁ 0 x = 0)
    (hresume : ∀ x ∈ D, C₂ 0 x = C₁ (ucpadpHorizon nInit r) x)
    (hstep₁ : ∀ t < ucpadpHorizon nInit r, IsBellmanStepOn D D
      (relaxedStageCost fc fa lam) fd g (C₁ t) (μ₁ (t + 1)) (C₁ (t + 1)))
    (hstep₂ : ∀ t < ucpadpBatchSize nInit (r + 1), IsBellmanStepOn D D
      (relaxedStageCost fc fa lam) fd g (C₂ t) (μ₂ (t + 1)) (C₂ (t + 1))) :
    let HPrev := ucpadpHorizon nInit r
    let HNext := ucpadpHorizon nInit (r + 1)
    IsFiniteHorizonOptimalPolicySeq fc fd g fa lam HNext D
      (fun k ↦ if HNext - k ≤ HPrev then μ₁ (HNext - k) else μ₂ (HNext - k - HPrev)) := by
  intro HPrev HNext
  have hsum : HPrev + ucpadpBatchSize nInit (r + 1) = HNext :=
    (ucpadpHorizon_succ_eq_add_batch nInit r).symm
  have hres := (bellman_resumption_invariant hinv hC0 hresume hstep₁ hstep₂).1
  rwa [hsum] at hres

end HorizonSchedule

/-! ### Stopping criterion, safety termination, and horizon bracket `N_M ≤ N_M' ≤ 2 N_M` -/

section TerminationAndHorizonBound
variable {n m l : ℕ}

/-- Stopping condition at outer round `r` of UCPADP: either the cumulative horizon
`ucpadpHorizon nInit r` exceeds the safety limit `nMax`, or `PassesTerminationTest` holds at
`ucpadpHorizon nInit r`. -/
def UcpadpStopsAt (X : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ))
    (εμ : Fin m → ℝ) (εx : Fin n → ℝ) (nMax nInit r : ℕ) : Prop :=
  nMax < ucpadpHorizon nInit r ∨
    PassesTerminationTest X fd g μR εμ εx (ucpadpHorizon nInit r)

lemma ucpadpStopsAt_def (X : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ))
    (εμ : Fin m → ℝ) (εx : Fin n → ℝ) (nMax nInit r : ℕ) :
    UcpadpStopsAt X fd g μR εμ εx nMax nInit r =
      (nMax < ucpadpHorizon nInit r ∨
        PassesTerminationTest X fd g μR εμ εx (ucpadpHorizon nInit r)) := rfl

/-- First outer round `r : ℕ` at which UCPADP terminates (`N_M'` is the corresponding horizon). -/
noncomputable def ucpadpStopRound (X : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ))
    (εμ : Fin m → ℝ) (εx : Fin n → ℝ) (nMax nInit : ℕ) : ℕ :=
  sInf { r : ℕ | UcpadpStopsAt X fd g μR εμ εx nMax nInit r }

lemma ucpadpStopRound_def (X : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ))
    (εμ : Fin m → ℝ) (εx : Fin n → ℝ) (nMax nInit : ℕ) :
    ucpadpStopRound X fd g μR εμ εx nMax nInit =
      sInf { r : ℕ | UcpadpStopsAt X fd g μR εμ εx nMax nInit r } := rfl

/-- Output horizon `N_M'` returned by UCPADP upon termination. -/
noncomputable def ucpadpOutputHorizon (X : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ))
    (εμ : Fin m → ℝ) (εx : Fin n → ℝ) (nMax nInit : ℕ) : ℕ :=
  ucpadpHorizon nInit (ucpadpStopRound X fd g μR εμ εx nMax nInit)

lemma ucpadpOutputHorizon_def (X : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ))
    (εμ : Fin m → ℝ) (εx : Fin n → ℝ) (nMax nInit : ℕ) :
    ucpadpOutputHorizon X fd g μR εμ εx nMax nInit =
      ucpadpHorizon nInit (ucpadpStopRound X fd g μR εμ εx nMax nInit) := rfl

/-- Approximate stationary control policy `\mu_{R, 0}^{*N_M'}` returned by UCPADP upon
termination. -/
noncomputable def ucpadpOutputPolicy (X : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ))
    (εμ : Fin m → ℝ) (εx : Fin n → ℝ) (nMax nInit : ℕ) : (Fin n → ℝ) → (Fin m → ℝ) :=
  μR (ucpadpOutputHorizon X fd g μR εμ εx nMax nInit) 0

lemma ucpadpOutputPolicy_def (X : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ))
    (εμ : Fin m → ℝ) (εx : Fin n → ℝ) (nMax nInit : ℕ) :
    ucpadpOutputPolicy X fd g μR εμ εx nMax nInit =
      μR (ucpadpOutputHorizon X fd g μR εμ εx nMax nInit) 0 := rfl

/-- Guaranteed finite-time termination under the safety bound `nMax` whenever `0 < nInit`:
round `nMax / nInit + 1` always triggers `nMax < ucpadpHorizon nInit r`. -/
theorem exists_ucpadpStopRound_of_pos (X : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ))
    (εμ : Fin m → ℝ) (εx : Fin n → ℝ) (nMax : ℕ) {nInit : ℕ} (hn : 0 < nInit) :
    ∃ r, UcpadpStopsAt X fd g μR εμ εx nMax nInit r := by
  refine ⟨nMax / nInit + 1, Or.inl ?_⟩
  have hlin := le_ucpadpHorizon nInit (nMax / nInit + 1)
  have hdiv : nMax < (nMax / nInit + 1) * nInit := by
    have := Nat.lt_mul_div_succ nMax hn
    linarith [show (nMax / nInit + 1) * nInit = nInit * (nMax / nInit + 1) by ring]
  exact lt_of_lt_of_le (lt_of_lt_of_le hdiv (Nat.mul_le_mul_right nInit (by omega))) hlin

/-- Explicit upper bound `ucpadpStopRound ≤ nMax / nInit + 1` for `0 < nInit`. -/
theorem ucpadpStopRound_le_div_add_one (X : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ))
    (εμ : Fin m → ℝ) (εx : Fin n → ℝ) (nMax : ℕ) {nInit : ℕ} (hn : 0 < nInit) :
    ucpadpStopRound X fd g μR εμ εx nMax nInit ≤ nMax / nInit + 1 := by
  refine Nat.sInf_le (Or.inl ?_)
  have hlin := le_ucpadpHorizon nInit (nMax / nInit + 1)
  have hdiv : nMax < (nMax / nInit + 1) * nInit := by
    have := Nat.lt_mul_div_succ nMax hn
    linarith [show (nMax / nInit + 1) * nInit = nInit * (nMax / nInit + 1) by ring]
  exact lt_of_lt_of_le (lt_of_lt_of_le hdiv (Nat.mul_le_mul_right nInit (by omega))) hlin

/-- At termination (`0 < nInit`), `ucpadpOutputHorizon` satisfies either `nMax < N_M'` or
`PassesTerminationTest X fd g μR εμ εx N_M'`. -/
theorem ucpadpOutputHorizon_spec (X : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ))
    (εμ : Fin m → ℝ) (εx : Fin n → ℝ) (nMax : ℕ) {nInit : ℕ} (hn : 0 < nInit) :
    nMax < ucpadpOutputHorizon X fd g μR εμ εx nMax nInit ∨
      PassesTerminationTest X fd g μR εμ εx (ucpadpOutputHorizon X fd g μR εμ εx nMax nInit) :=
  Nat.sInf_mem (show {r : ℕ | UcpadpStopsAt X fd g μR εμ εx nMax nInit r}.Nonempty from
    exists_ucpadpStopRound_of_pos X fd g μR εμ εx nMax hn)

/-- Whenever UCPADP terminates before exceeding `nMax` (`0 < nInit`), the returned horizon
`N_M' = ucpadpOutputHorizon` dominates the minimum passing horizon `N_M = minHorizon`. -/
theorem minHorizon_le_ucpadpOutputHorizon {X : Finset (Fin n → ℝ)}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)}
    {εμ : Fin m → ℝ} {εx : Fin n → ℝ} {nMax nInit : ℕ} (hn : 0 < nInit)
    (hle : ucpadpOutputHorizon X fd g μR εμ εx nMax nInit ≤ nMax) :
    minHorizon X fd g μR εμ εx ≤ ucpadpOutputHorizon X fd g μR εμ εx nMax nInit := by
  have hpass := (ucpadpOutputHorizon_spec X fd g μR εμ εx nMax hn).resolve_left (Nat.not_lt.mpr hle)
  exact minHorizon_le hpass

/-- Sharp horizon bracket for UCPADP's batch-doubling schedule: when `0 < nInit`,
`nInit ≤ 2 * N_M + (nInit - 2)`, `N_M ≤ nMax`, and `PassesTerminationTest` holds at every horizon
`k ≥ N_M`, UCPADP terminates via the tolerance test with
`N_M ≤ N_M' ≤ 2 * N_M + (nInit - 2)`. -/
theorem ucpadpOutputHorizon_le_two_mul_minHorizon_add {X : Finset (Fin n → ℝ)}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)}
    {εμ : Fin m → ℝ} {εx : Fin n → ℝ} {nMax nInit : ℕ} (hn : 0 < nInit)
    (hex : ∃ k, PassesTerminationTest X fd g μR εμ εx k)
    (hmono : ∀ k ≥ minHorizon X fd g μR εμ εx, PassesTerminationTest X fd g μR εμ εx k)
    (hinit : nInit ≤ 2 * minHorizon X fd g μR εμ εx + (nInit - 2))
    (hmax : 2 * minHorizon X fd g μR εμ εx + (nInit - 2) ≤ nMax) :
    minHorizon X fd g μR εμ εx ≤ ucpadpOutputHorizon X fd g μR εμ εx nMax nInit ∧
    ucpadpOutputHorizon X fd g μR εμ εx nMax nInit ≤
      2 * minHorizon X fd g μR εμ εx + (nInit - 2) := by
  set NM := minHorizon X fd g μR εμ εx
  set rStop := ucpadpStopRound X fd g μR εμ εx nMax nInit
  set NM' := ucpadpOutputHorizon X fd g μR εμ εx nMax nInit
  have hNM_pos : 0 < NM := minHorizon_pos hex
  have hub : NM' ≤ 2 * NM + (nInit - 2) := by
    cases h0 : rStop with
    | zero =>
      have hNM'_eq : NM' = nInit := by
        dsimp only [NM']
        rw [ucpadpOutputHorizon_def]; change ucpadpHorizon nInit rStop = nInit; rw [h0]; simp
      linarith
    | succ r =>
      have hnot : ¬ UcpadpStopsAt X fd g μR εμ εx nMax nInit r := by
        intro hstop
        have hle : rStop ≤ r := Nat.sInf_le hstop
        omega
      have hprev_lt_NM : ucpadpHorizon nInit r < NM := by
        by_contra hge
        exact hnot (Or.inr (hmono (ucpadpHorizon nInit r) (Nat.not_lt.mp hge)))
      have hNM'_eq : NM' = 2 * ucpadpHorizon nInit r + nInit := by
        dsimp only [NM']
        rw [ucpadpOutputHorizon_def]; change ucpadpHorizon nInit rStop = _
        rw [h0, ucpadpHorizon_succ_eq_two_mul_add]
      omega
  exact ⟨minHorizon_le_ucpadpOutputHorizon hn (hub.trans hmax), hub⟩

/-- Exact `N_M ≤ N_M' ≤ 2 * N_M` horizon bound for initial batch size `nInit = 1` or `nInit = 2`
(with `nInit ≤ 2 * N_M` and `2 * N_M ≤ nMax`). -/
theorem ucpadpOutputHorizon_le_two_mul_minHorizon {X : Finset (Fin n → ℝ)}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)}
    {εμ : Fin m → ℝ} {εx : Fin n → ℝ} {nMax nInit : ℕ}
    (hn12 : nInit = 1 ∨ nInit = 2)
    (hex : ∃ k, PassesTerminationTest X fd g μR εμ εx k)
    (hmono : ∀ k ≥ minHorizon X fd g μR εμ εx, PassesTerminationTest X fd g μR εμ εx k)
    (hinit : nInit ≤ 2 * minHorizon X fd g μR εμ εx)
    (hmax : 2 * minHorizon X fd g μR εμ εx ≤ nMax) :
    minHorizon X fd g μR εμ εx ≤ ucpadpOutputHorizon X fd g μR εμ εx nMax nInit ∧
    ucpadpOutputHorizon X fd g μR εμ εx nMax nInit ≤ 2 * minHorizon X fd g μR εμ εx := by
  have hn_pos : 0 < nInit := by rcases hn12 with rfl | rfl <;> norm_num
  have hsub : nInit - 2 = 0 := by rcases hn12 with rfl | rfl <;> norm_num
  have hinit' : nInit ≤ 2 * minHorizon X fd g μR εμ εx + (nInit - 2) := by omega
  have hmax' : 2 * minHorizon X fd g μR εμ εx + (nInit - 2) ≤ nMax := by omega
  have hres := ucpadpOutputHorizon_le_two_mul_minHorizon_add hn_pos hex hmono hinit' hmax'
  omega

/-- Sharpness witness for the `2 * N_M` upper bound: for `nInit = 3` and `N_M = 4`, round `0` tests
horizon `3 < 4` and round `1` jumps to horizon `9 > 8 = 2 * 4`; similarly, the geometric tripling
sequence `3 ^ r` (`1, 3, 9, ...`) jumps from `3 < 4` to `9 > 8 = 2 * 4`. -/
theorem ucpadpHorizon_exceeds_two_mul_witness :
    let nM := 4
    ucpadpHorizon 3 0 < nM ∧ nM ≤ ucpadpHorizon 3 1 ∧ 2 * nM < ucpadpHorizon 3 1 ∧
      (3 : ℕ) ^ 1 < nM ∧ nM ≤ (3 : ℕ) ^ 2 ∧ 2 * nM < (3 : ℕ) ^ 2 := by
  norm_num [ucpadpHorizon_def]

/-- Eventual minimum horizon `N_E`: the least positive horizon `N` such that every horizon `k ≥ N`
satisfies `PassesTerminationTest`. -/
noncomputable def eventualMinHorizon (X : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (εμ : Fin m → ℝ) (εx : Fin n → ℝ) : ℕ :=
  sInf { N : ℕ | 0 < N ∧ ∀ k ≥ N, PassesTerminationTest X fd g μR εμ εx k }

lemma eventualMinHorizon_def (X : Finset (Fin n → ℝ))
    (fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ))
    (μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (εμ : Fin m → ℝ) (εx : Fin n → ℝ) :
    eventualMinHorizon X fd g μR εμ εx =
      sInf { N : ℕ | 0 < N ∧ ∀ k ≥ N, PassesTerminationTest X fd g μR εμ εx k } := rfl

/-- When the gridded feasible set is eventually nonempty, `policyDeviation → 0` and
`stateDeviation → 0` as `k → ∞`, and tolerances are strictly positive, there exists a finite
threshold `N > 0` after which every horizon `k ≥ N` passes `PassesTerminationTest`. -/
theorem exists_eventualMinHorizon_of_tendsto_zero {X : Finset (Fin n → ℝ)}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)} {εμ : Fin m → ℝ} {εx : Fin n → ℝ}
    (hne : ∀ᶠ k in Filter.atTop,
      (griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k)).Nonempty)
    (hμ : Filter.Tendsto (policyDeviation X fd g μR) Filter.atTop (nhds 0))
    (hx : Filter.Tendsto (stateDeviation X fd g μR) Filter.atTop (nhds 0))
    (hεμ : ∀ i, 0 < εμ i) (hεx : ∀ i, 0 < εx i) :
    ∃ N, 0 < N ∧ ∀ k ≥ N, PassesTerminationTest X fd g μR εμ εx k := by
  have hevμ : ∀ᶠ k in Filter.atTop, ∀ i, policyDeviation X fd g μR k i < εμ i :=
    Filter.eventually_all.mpr fun i ↦
      (tendsto_order.mp (((continuous_apply i).tendsto 0).comp hμ)).2 (εμ i) (hεμ i)
  have hevx : ∀ᶠ k in Filter.atTop, ∀ i, stateDeviation X fd g μR k i < εx i :=
    Filter.eventually_all.mpr fun i ↦
      (tendsto_order.mp (((continuous_apply i).tendsto 0).comp hx)).2 (εx i) (hεx i)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hne.and (hevμ.and hevx))
  refine ⟨N₀ + 1, Nat.succ_pos N₀, fun k hk ↦
    ⟨by omega, (hN₀ k (by omega)).1, (hN₀ k (by omega)).2.1, (hN₀ k (by omega)).2.2⟩⟩

/-- Whenever an eventual passing threshold exists, `eventualMinHorizon` is positive and every
horizon `k ≥ eventualMinHorizon` passes `PassesTerminationTest`. -/
theorem eventualMinHorizon_spec {X : Finset (Fin n → ℝ)}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)} {εμ : Fin m → ℝ} {εx : Fin n → ℝ}
    (hexEv : ∃ N, 0 < N ∧ ∀ k ≥ N, PassesTerminationTest X fd g μR εμ εx k) :
    0 < eventualMinHorizon X fd g μR εμ εx ∧
      ∀ k ≥ eventualMinHorizon X fd g μR εμ εx, PassesTerminationTest X fd g μR εμ εx k :=
  Nat.sInf_mem (s := { N : ℕ | 0 < N ∧ ∀ k ≥ N, PassesTerminationTest X fd g μR εμ εx k }) hexEv

/-- `minHorizon` always precedes or equals `eventualMinHorizon`. -/
theorem minHorizon_le_eventualMinHorizon {X : Finset (Fin n → ℝ)}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)} {εμ : Fin m → ℝ} {εx : Fin n → ℝ}
    (hexEv : ∃ N, 0 < N ∧ ∀ k ≥ N, PassesTerminationTest X fd g μR εμ εx k) :
    minHorizon X fd g μR εμ εx ≤ eventualMinHorizon X fd g μR εμ εx :=
  minHorizon_le ((eventualMinHorizon_spec hexEv).2 _ le_rfl)

/-- `eventualMinHorizon` coincides with `minHorizon` if and only if `PassesTerminationTest` is
upward-closed above `minHorizon`. -/
theorem eventualMinHorizon_eq_minHorizon_iff {X : Finset (Fin n → ℝ)}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)} {εμ : Fin m → ℝ} {εx : Fin n → ℝ}
    (hexEv : ∃ N, 0 < N ∧ ∀ k ≥ N, PassesTerminationTest X fd g μR εμ εx k) :
    eventualMinHorizon X fd g μR εμ εx = minHorizon X fd g μR εμ εx ↔
      ∀ k ≥ minHorizon X fd g μR εμ εx, PassesTerminationTest X fd g μR εμ εx k := by
  refine ⟨fun heq k hk ↦ (eventualMinHorizon_spec hexEv).2 k (heq ▸ hk), fun hmono ↦ ?_⟩
  have hex : ∃ k, PassesTerminationTest X fd g μR εμ εx k :=
    ⟨_, (eventualMinHorizon_spec hexEv).2 _ le_rfl⟩
  exact le_antisymm (Nat.sInf_le ⟨minHorizon_pos hex, hmono⟩)
    (minHorizon_le_eventualMinHorizon hexEv)

/-- Monotonicity-free horizon bracket in terms of `eventualMinHorizon`: for `nInit = 1` or
`nInit = 2` (with `nInit ≤ 2 * N_E` and `2 * N_E ≤ nMax`), UCPADP terminates via the tolerance
test with `N_M ≤ N_M' ≤ 2 * N_E`, requiring no upward-closure hypothesis above `N_M`. -/
theorem ucpadpOutputHorizon_le_two_mul_eventualMinHorizon {X : Finset (Fin n → ℝ)}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)}
    {εμ : Fin m → ℝ} {εx : Fin n → ℝ} {nMax nInit : ℕ}
    (hn12 : nInit = 1 ∨ nInit = 2)
    (hexEv : ∃ N, 0 < N ∧ ∀ k ≥ N, PassesTerminationTest X fd g μR εμ εx k)
    (hinit : nInit ≤ 2 * eventualMinHorizon X fd g μR εμ εx)
    (hmax : 2 * eventualMinHorizon X fd g μR εμ εx ≤ nMax) :
    minHorizon X fd g μR εμ εx ≤ ucpadpOutputHorizon X fd g μR εμ εx nMax nInit ∧
    ucpadpOutputHorizon X fd g μR εμ εx nMax nInit ≤
      2 * eventualMinHorizon X fd g μR εμ εx := by
  have hn_pos : 0 < nInit := by rcases hn12 with rfl | rfl <;> norm_num
  set NE := eventualMinHorizon X fd g μR εμ εx
  set rStop := ucpadpStopRound X fd g μR εμ εx nMax nInit
  set NM' := ucpadpOutputHorizon X fd g μR εμ εx nMax nInit
  have hub : NM' ≤ 2 * NE := by
    cases h0 : rStop with
    | zero =>
      have hNM'_eq : NM' = nInit := by
        dsimp only [NM']; rw [ucpadpOutputHorizon_def]; change ucpadpHorizon nInit rStop = _
        rw [h0]; simp
      omega
    | succ r =>
      have hnot : ¬ UcpadpStopsAt X fd g μR εμ εx nMax nInit r := fun hstop ↦ by
        have hle : rStop ≤ r := Nat.sInf_le hstop; omega
      have hprev_lt_NE : ucpadpHorizon nInit r < NE := by
        by_contra hge
        exact hnot (Or.inr ((eventualMinHorizon_spec hexEv).2 _ (Nat.not_lt.mp hge)))
      have hNM'_eq : NM' = 2 * ucpadpHorizon nInit r + nInit := by
        dsimp only [NM']; rw [ucpadpOutputHorizon_def]; change ucpadpHorizon nInit rStop = _
        rw [h0, ucpadpHorizon_succ_eq_two_mul_add]
      rcases hn12 with rfl | rfl <;> omega
  exact ⟨minHorizon_le_ucpadpOutputHorizon hn_pos (hub.trans hmax), hub⟩

/-- Counterexample showing that `ucpadpOutputHorizon ≤ 2 * minHorizon` can fail even for
`nInit = 1` on a genuine continuous bounded control system satisfying all standing assumptions,
vanishing deviations, and finite-horizon policy optimality when `PassesTerminationTest` fails at
`k = 1`, holds at `k = 2` (`minHorizon = 2`), fails at `k ∈ {3, 4, 5}`, and holds for all
`k ≥ 6` (`eventualMinHorizon = 6`): UCPADP tests `H_0 = 1` (fails), `H_1 = 3` (fails), and
terminates at `H_2 = 7 > 4 = 2 * minHorizon`. -/
private def unitClampUcp (t : ℝ) : ℝ := min 1 (max 0 t)

private lemma unitClampUcp_nonpos_iff {t : ℝ} : unitClampUcp t ≤ 0 ↔ t ≤ 0 := by
  simp only [unitClampUcp, min_le_iff, max_le_iff]
  constructor
  · rintro (h | ⟨_, ht⟩)
    · linarith
    · exact ht
  · intro ht
    exact Or.inr ⟨le_rfl, ht⟩

private lemma abs_unitClampUcp_le_one (t : ℝ) : |unitClampUcp t| ≤ 1 := by
  have h0 : 0 ≤ unitClampUcp t := le_min zero_le_one (le_max_left 0 t)
  have h1 : unitClampUcp t ≤ 1 := min_le_left 1 _
  rw [abs_of_nonneg h0]
  exact h1

private lemma continuous_unitClampUcp : Continuous unitClampUcp :=
  continuous_const.min (continuous_const.max continuous_id)

private def nonMonoFc (x u : Fin 1 → ℝ) : ℝ :=
  -(unitClampUcp (max 0 (1 - x 0)) * unitClampUcp (u 0))

private def nonMonoFa (x _ : Fin 1 → ℝ) : ℝ :=
  unitClampUcp |x 0|

private def nonMonoFd (x u : Fin 1 → ℝ) : Fin 1 → ℝ :=
  ![unitClampUcp (x 0 + u 0 + min 1 (max 0 (x 0)))]

private def nonMonoG (x u : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![unitClampUcp (min |x 0| |x 0 - 1|),
    unitClampUcp (min |u 0| (|x 0| + |u 0 - 1|))]

private noncomputable def nonMonoMuR (k t : ℕ) (x : Fin 1 → ℝ) : Fin 1 → ℝ :=
  if x = 0 ∧ 1 ≤ k - t ∧ k - t ≤ 2 then ![1] else 0

theorem exists_counterexample_ucpadpOutputHorizon_gt_two_mul_minHorizon :
    ∃ (fc fa : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (fd : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (g : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ))
      (μStar : (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (μR : ℕ → ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (X : Finset (Fin 1 → ℝ)),
      X = {0} ∧
      IsContBoundedProblem fc fd g fa ∧
      feasibleInitSet fd g fa 0 = {0} ∧
      HasUniqueOptimalTraj fc fd g fa 0 ∧
      IsStationaryOptimalPolicy fc fd g fa 0 μStar ∧
      HasEquilibriumConvergence fc fd g fa 0 0 0 ∧
      (∀ k ≥ 1, IsFiniteHorizonOptimalPolicySeq fc fd g fa 0 k {0} (μR k)) ∧
      Filter.Tendsto (policyDeviation X fd g μR) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (stateDeviation X fd g μR) Filter.atTop (nhds 0) ∧
      minHorizon X fd g μR ![1 / 2] ![1 / 2] = 2 ∧
      eventualMinHorizon X fd g μR ![1 / 2] ![1 / 2] = 6 ∧
      2 * minHorizon X fd g μR ![1 / 2] ![1 / 2] ≤ 10 ∧
      ucpadpOutputHorizon X fd g μR ![1 / 2] ![1 / 2] 10 1 = 7 ∧
      2 * minHorizon X fd g μR ![1 / 2] ![1 / 2] <
        ucpadpOutputHorizon X fd g μR ![1 / 2] ![1 / 2] 10 1 := by
  let xOne : Fin 1 → ℝ := ![1]
  let μStar : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ ↦ 0
  let X : Finset (Fin 1 → ℝ) := {0}
  have hg_iff : ∀ x u, nonMonoG x u ≤ 0 ↔
      (x = 0 ∧ (u = 0 ∨ u = xOne)) ∨ (x = xOne ∧ u = 0) := by
    intro x u; constructor
    · intro hle
      have hx : min |x 0| |x 0 - 1| ≤ 0 :=
        unitClampUcp_nonpos_iff.mp (by simpa [nonMonoG] using hle 0)
      have hu : min |u 0| (|x 0| + |u 0 - 1|) ≤ 0 :=
        unitClampUcp_nonpos_iff.mp (by simpa [nonMonoG] using hle 1)
      have hxc : x = 0 ∨ x = xOne := by
        rcases min_le_iff.mp hx with h0 | h1
        · exact Or.inl (funext fun j ↦ by fin_cases j; exact abs_nonpos_iff.mp h0)
        · refine Or.inr (funext fun j ↦ ?_)
          fin_cases j; exact sub_eq_zero.mp (abs_nonpos_iff.mp h1)
      rcases min_le_iff.mp hu with hu0 | hxu1
      · have hur : u = 0 := funext fun j ↦ by fin_cases j; exact abs_nonpos_iff.mp hu0
        rcases hxc with rfl | h1
        · exact Or.inl ⟨rfl, Or.inl hur⟩
        · exact Or.inr ⟨h1, hur⟩
      · have hx0 : x = 0 := funext fun j ↦ by
          fin_cases j
          have h1 : |x 0| ≤ 0 := by linarith [abs_nonneg (u 0 - 1)]
          exact abs_nonpos_iff.mp h1
        have hu1 : u = xOne := funext fun j ↦ by
          fin_cases j
          have h1 : |u 0 - 1| ≤ 0 := by linarith [abs_nonneg (x 0)]
          exact sub_eq_zero.mp (abs_nonpos_iff.mp h1)
        exact Or.inl ⟨hx0, Or.inr hu1⟩
    · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩) j <;>
        (fin_cases j <;> simp [nonMonoG, xOne, unitClampUcp])
  have hfd_vals : nonMonoFd 0 0 = 0 ∧ nonMonoFd 0 xOne = xOne ∧ nonMonoFd xOne 0 = xOne := by
    refine ⟨?_, ?_, ?_⟩ <;> (ext j; fin_cases j; norm_num [nonMonoFd, xOne, unitClampUcp])
  have hfc_vals : nonMonoFc 0 0 = 0 ∧ nonMonoFc 0 xOne = -1 ∧ nonMonoFc xOne 0 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [nonMonoFc, xOne, unitClampUcp]
  have hfa_vals : nonMonoFa 0 0 = 0 ∧ nonMonoFa 0 xOne = 0 ∧ nonMonoFa xOne 0 = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [nonMonoFa, xOne, unitClampUcp]
  have hfa_nonneg : ∀ x u, 0 ≤ nonMonoFa x u := fun x _ ↦ by
    change 0 ≤ unitClampUcp |x 0|
    exact le_min zero_le_one (le_trans (abs_nonneg _) (le_max_right 0 |x 0|))
  have hcb : IsContBoundedProblem nonMonoFc nonMonoFd nonMonoG nonMonoFa := by
    refine isContBoundedProblem_iff.mpr ⟨?_, ?_, ?_, ?_⟩
    · refine isContBoundedFun2_iff.mpr ⟨?_, ⟨1, fun x u ↦ ?_⟩⟩
      · exact ((continuous_unitClampUcp.comp (continuous_const.max
            (continuous_const.sub ((continuous_apply 0).comp continuous_fst)))).mul
          (continuous_unitClampUcp.comp ((continuous_apply 0).comp continuous_snd))).neg
      · change |-(unitClampUcp (max 0 (1 - x 0)) * unitClampUcp (u 0))| ≤ 1
        rw [abs_neg, abs_mul]
        have ha1 := abs_unitClampUcp_le_one (max 0 (1 - x 0))
        have hb1 := abs_unitClampUcp_le_one (u 0)
        have ha0 := abs_nonneg (unitClampUcp (max 0 (1 - x 0)))
        have hb0 := abs_nonneg (unitClampUcp (u 0))
        nlinarith
    · refine isContBoundedFun2_iff.mpr ⟨continuous_pi fun j ↦ ?_,
        ⟨1, fun _ _ ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
          fin_cases j; simp [nonMonoFd, Real.norm_eq_abs, abs_unitClampUcp_le_one]⟩⟩
      fin_cases j
      exact continuous_unitClampUcp.comp
        ((((continuous_apply 0).comp continuous_fst).add
          ((continuous_apply 0).comp continuous_snd)).add
          (continuous_const.min (continuous_const.max ((continuous_apply 0).comp continuous_fst))))
    · refine isContBoundedFun2_iff.mpr ⟨continuous_pi fun j ↦ ?_,
        ⟨1, fun _ _ ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
          fin_cases j <;> simp [nonMonoG, Real.norm_eq_abs, abs_unitClampUcp_le_one]⟩⟩
      fin_cases j
      · exact continuous_unitClampUcp.comp (((continuous_apply 0).comp continuous_fst).abs.min
          (((continuous_apply 0).comp continuous_fst).sub continuous_const).abs)
      · exact continuous_unitClampUcp.comp (((continuous_apply 0).comp continuous_snd).abs.min
          (((continuous_apply 0).comp continuous_fst).abs.add
            (((continuous_apply 0).comp continuous_snd).sub continuous_const).abs))
    · exact isContBoundedFun2_iff.mpr
        ⟨continuous_unitClampUcp.comp ((continuous_apply 0).comp continuous_fst).abs,
          ⟨1, fun _ _ ↦ by simpa [nonMonoFa, Real.norm_eq_abs] using abs_unitClampUcp_le_one _⟩⟩
  have hS_from_one : ∀ {x u} {t₀ : ℕ}, (x, u) ∈ trajSetS nonMonoFd nonMonoG →
      x t₀ = xOne → ∀ t ≥ t₀,
        x t = xOne ∧ u t = 0 ∧ nonMonoFa (x t) (u t) = 1 := by
    intro x u t₀ hS ht₀ t ht
    obtain ⟨hg_all, hdyn⟩ := mem_trajSetS_iff.mp hS
    rw [isDynamicsTrajectory_iff] at hdyn
    dsimp only at hg_all hdyn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction d with
    | zero =>
      simp only [add_zero]
      have hu : u t₀ = 0 := by
        rcases (hg_iff (x t₀) (u t₀)).mp (hg_all t₀) with ⟨hx0, _⟩ | ⟨_, hu0⟩
        · exfalso; rw [ht₀] at hx0; have := congr_fun hx0 0; norm_num [xOne] at this
        · exact hu0
      exact ⟨ht₀, hu, by rw [ht₀, hu]; exact hfa_vals.2.2⟩
    | succ d ih =>
      obtain ⟨hx_d, hu_d, _⟩ := ih (Nat.le_add_right t₀ d)
      have hx_s : x (t₀ + (d + 1)) = xOne := by
        rw [show t₀ + (d + 1) = (t₀ + d) + 1 by omega, hdyn (t₀ + d), hx_d, hu_d, hfd_vals.2.2]
      have hu_s : u (t₀ + (d + 1)) = 0 := by
        rcases (hg_iff _ _).mp (hg_all (t₀ + (d + 1))) with ⟨hx0, _⟩ | ⟨_, hu0⟩
        · exfalso; rw [hx_s] at hx0; have := congr_fun hx0 0; norm_num [xOne] at this
        · exact hu0
      exact ⟨hx_s, hu_s, by rw [hx_s, hu_s]; exact hfa_vals.2.2⟩
  have huniq_inf : ∀ x u, IsFeasibleTrajFrom nonMonoFd nonMonoG nonMonoFa 0 0 x u →
      x = (fun _ ↦ 0) ∧ u = (fun _ ↦ 0) := by
    rintro x u ⟨hx0, hS, havg⟩
    rw [mem_avgConstraintSet_iff] at havg
    dsimp only at havg
    obtain ⟨hg_all, hdyn⟩ := mem_trajSetS_iff.mp hS
    rw [isDynamicsTrajectory_iff] at hdyn
    dsimp only at hg_all hdyn
    have hu_zero : ∀ t, u t = 0 := by
      intro t; by_contra hne
      have hex : ∃ s, u s ≠ 0 := ⟨t, hne⟩
      let s := Nat.find hex
      have hs_ne : u s ≠ 0 := Nat.find_spec hex
      have hxs_all : ∀ m ≤ s, x m = 0 := by
        intro m; induction m with
        | zero => intro _; exact hx0
        | succ m ihm =>
          intro hms
          have hum : u m = 0 := by
            by_contra hum_ne
            have hltf : m < Nat.find hex := by change m < s; omega
            exact Nat.find_min hex hltf hum_ne
          rw [hdyn m, ihm (by omega), hum, hfd_vals.1]
      have hxs : x s = 0 := hxs_all s le_rfl
      have hus : u s = xOne := by
        rcases (hg_iff (x s) (u s)).mp (hg_all s) with ⟨_, h0 | h1⟩ | ⟨_, h0⟩
        · exact False.elim (hs_ne h0)
        · exact h1
        · exact False.elim (hs_ne h0)
      have hxs1 : x (s + 1) = xOne := by rw [hdyn s, hxs, hus, hfd_vals.2.1]
      have htail : ∀ j : ℕ, nonMonoFa (x (s + 1 + j)) (u (s + 1 + j)) = 1 :=
        fun j ↦ (hS_from_one hS hxs1 (s + 1 + j) (by omega)).2.2
      have hlim_lhs : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * ((N + (s + 1) : ℕ) : ℝ)⁻¹)
          Filter.atTop (nhds 1) := by
        have hinv : Filter.Tendsto (fun N : ℕ ↦ ((N + (s + 1) : ℕ) : ℝ)⁻¹)
            Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat (s + 1)))
        have hsub : Filter.Tendsto (fun N : ℕ ↦ 1 - (s + 1 : ℝ) * ((N + (s + 1) : ℕ) : ℝ)⁻¹)
            Filter.atTop (nhds 1) := by
          simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
        refine hsub.congr fun N ↦ ?_
        have hpos : ((N + (s + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp; push_cast; ring
      have hle : (1 : ℝ) ≤ 0 := tendsto_le_of_eventuallyLE hlim_lhs
        ((hasLongRunAvg_iff.mp havg).comp (Filter.tendsto_add_atTop_nat (s + 1)))
        (Filter.Eventually.of_forall fun N ↦ by
          dsimp only [Function.comp_apply]
          rw [finiteAvg_def]
          have hsum : (N : ℝ) ≤ ∑ k ∈ Finset.range (N + (s + 1)), nonMonoFa (x k) (u k) := by
            rw [add_comm N (s + 1), Finset.sum_range_add]
            have h1 : (0 : ℝ) ≤ ∑ k ∈ Finset.range (s + 1), nonMonoFa (x k) (u k) :=
              Finset.sum_nonneg fun k _ ↦ hfa_nonneg _ _
            have h2 :
                ∑ j ∈ Finset.range N, nonMonoFa (x (s + 1 + j)) (u (s + 1 + j)) = (N : ℝ) := by
              simp [htail]
            linarith
          rw [mul_comm (N : ℝ)]
          exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _)))
      linarith
    have hx_zero : ∀ t, x t = 0 := by
      intro t; induction t with
      | zero => exact hx0
      | succ t ih => rw [hdyn t, ih, hu_zero t, hfd_vals.1]
    exact ⟨funext hx_zero, funext hu_zero⟩
  have hF_set : feasibleInitSet nonMonoFd nonMonoG nonMonoFa 0 = {0} := by
    ext x₀; change x₀ ∈ feasibleInitSet nonMonoFd nonMonoG nonMonoFa 0 ↔ x₀ = 0
    rw [mem_feasibleInitSet_iff]
    refine ⟨?_, fun hx₀ ↦ ⟨fun _ ↦ 0, fun _ ↦ 0, hx₀.symm,
      mem_trajSetS_iff.mpr ⟨fun _ ↦ (hg_iff 0 0).mpr (Or.inl ⟨rfl, Or.inl rfl⟩),
        isDynamicsTrajectory_iff.mpr fun _ ↦ hfd_vals.1.symm⟩,
      mem_avgConstraintSet_iff.mpr (hasLongRunAvg_of_tendsto_stage
        (tendsto_const_nhds.congr fun _ ↦ hfa_vals.1.symm))⟩⟩
    intro ⟨x, u, hx₀, hS, havg⟩
    rcases (hg_iff (x 0) (u 0)).mp ((mem_trajSetS_iff.mp hS).1 0) with ⟨hx0, _⟩ | ⟨hx1, _⟩
    · exact hx₀.symm.trans hx0
    · exfalso
      have htail : ∀ t : ℕ, nonMonoFa (x t) (u t) = 1 :=
        fun t ↦ (hS_from_one hS hx1 t (Nat.zero_le t)).2.2
      rw [mem_avgConstraintSet_iff] at havg; dsimp only at havg
      have hle : (1 : ℝ) ≤ 0 := tendsto_le_of_eventuallyLE tendsto_const_nhds
        (hasLongRunAvg_iff.mp havg) (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ by
          rw [finiteAvg_def]
          have hsum : ∑ t ∈ Finset.range N, nonMonoFa (x t) (u t) = (N : ℝ) := by simp [htail]
          rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]⟩)
      linarith
  have hopt0 : IsOptimalTrajFrom nonMonoFc nonMonoFd nonMonoG nonMonoFa 0 0
      (fun _ ↦ 0) (fun _ ↦ 0) 0 := by
    have hfc0 : HasLongRunAvg nonMonoFc (fun _ ↦ 0) (fun _ ↦ 0) 0 :=
      hasLongRunAvg_of_tendsto_stage (tendsto_const_nhds.congr fun _ ↦ hfc_vals.1.symm)
    refine ⟨⟨rfl, mem_trajSetS_iff.mpr ⟨fun _ ↦ (hg_iff 0 0).mpr (Or.inl ⟨rfl, Or.inl rfl⟩),
        isDynamicsTrajectory_iff.mpr fun _ ↦ hfd_vals.1.symm⟩,
      mem_avgConstraintSet_iff.mpr (hasLongRunAvg_of_tendsto_stage
        (tendsto_const_nhds.congr fun _ ↦ hfa_vals.1.symm))⟩,
      hfc0, fun x' u' c' hfeas' hc' ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := huniq_inf x' u' hfeas'
    exact (hc'.unique hfc0).ge
  have hfin_opt : ∀ k ≥ 1, IsFiniteHorizonOptimalPolicySeq nonMonoFc nonMonoFd nonMonoG
      nonMonoFa 0 k {0} (nonMonoMuR k) := by
    intro k hk x₀ hx₀
    have hx₀0 : x₀ = 0 := by simpa using hx₀
    subst hx₀0
    refine ⟨-(k : ℝ)⁻¹, ?_, ?_, ?_⟩
    · refine isFiniteRelaxedFeasible_iff.mpr ⟨rfl, fun t ht ↦ ?_, fun _ _ ↦ rfl⟩
      let s₀ := if k = 1 then 0 else k - 2
      have hs₀_lt : s₀ < k := by dsimp [s₀]; split_ifs <;> omega
      have hs₀_win : 1 ≤ k - s₀ ∧ k - s₀ ≤ 2 := by dsimp [s₀]; split_ifs <;> omega
      have hpre : ∀ t ≤ s₀, policySeqState nonMonoFd (nonMonoMuR k) 0 t = 0 ∧
          (t < s₀ → nonMonoMuR k t (policySeqState nonMonoFd (nonMonoMuR k) 0 t) = 0) := by
        intro t; induction t with
        | zero =>
          intro _; refine ⟨rfl, fun h0 ↦ ?_⟩
          have hgt : 2 < k - 0 := by
            by_cases hk1 : k = 1
            · simp [s₀, hk1] at h0
            · simp only [s₀, hk1, ↓reduceIte] at h0; omega
          simp only [Nat.sub_zero] at hgt
          simp [nonMonoMuR, show ¬ k ≤ 2 by omega]
        | succ t ih =>
          intro hts
          obtain ⟨hxt, hut⟩ := ih (by omega)
          have hut0 : nonMonoMuR k t 0 = 0 := by simpa [hxt] using hut (by omega)
          have hxt1 : policySeqState nonMonoFd (nonMonoMuR k) 0 (t + 1) = 0 := by
            rw [policySeqState_succ, hxt, hut0, hfd_vals.1]
          refine ⟨hxt1, fun hts' ↦ ?_⟩
          have hgt : 2 < k - (t + 1) := by
            by_cases hk1 : k = 1
            · simp [s₀, hk1] at hts'
            · simp only [s₀, hk1, ↓reduceIte] at hts'; omega
          simp [nonMonoMuR, hgt.not_ge]
      have hxs₀ : policySeqState nonMonoFd (nonMonoMuR k) 0 s₀ = 0 := (hpre s₀ le_rfl).1
      have hus₀ : nonMonoMuR k s₀ (policySeqState nonMonoFd (nonMonoMuR k) 0 s₀) = xOne := by
        rw [hxs₀]; simp [nonMonoMuR, hs₀_win.1, hs₀_win.2, xOne]
      have hpost : ∀ d, policySeqState nonMonoFd (nonMonoMuR k) 0 (s₀ + 1 + d) = xOne := by
        intro d; induction d with
        | zero =>
          rw [add_zero, policySeqState_succ, hus₀, hxs₀, hfd_vals.2.1]
        | succ d ih =>
          have hne0 : policySeqState nonMonoFd (nonMonoMuR k) 0 (s₀ + 1 + d) ≠ 0 := by
            rw [ih]; intro h0; have := congr_fun h0 0; norm_num [xOne] at this
          have hud : nonMonoMuR k (s₀ + 1 + d)
              (policySeqState nonMonoFd (nonMonoMuR k) 0 (s₀ + 1 + d)) = 0 := by
            simp [nonMonoMuR, hne0]
          rw [show s₀ + 1 + (d + 1) = (s₀ + 1 + d) + 1 by omega, policySeqState_succ,
            hud, ih, hfd_vals.2.2]
      rcases lt_trichotomy t s₀ with hlt | rfl | hgt
      · have hxt := (hpre t (le_of_lt hlt)).1
        have hut : nonMonoMuR k t 0 = 0 := by simpa [hxt] using (hpre t (le_of_lt hlt)).2 hlt
        rw [hxt, hut]
        exact (hg_iff 0 0).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
      · rw [hus₀, hxs₀]; exact (hg_iff 0 xOne).mpr (Or.inl ⟨rfl, Or.inr rfl⟩)
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hgt)
        have h1 := hpost d
        have hne0 : policySeqState nonMonoFd (nonMonoMuR k) 0 (s₀ + 1 + d) ≠ 0 := by
          rw [h1]; intro h0; have := congr_fun h0 0; norm_num [xOne] at this
        have hu0 : nonMonoMuR k (s₀ + 1 + d)
            (policySeqState nonMonoFd (nonMonoMuR k) 0 (s₀ + 1 + d)) = 0 := by
          simp [nonMonoMuR, hne0]
        rw [hu0, h1]; exact (hg_iff xOne 0).mpr (Or.inr ⟨rfl, rfl⟩)
    · rw [finiteRelaxedCost_apply, finiteAvg_def]
      let s₀ := if k = 1 then 0 else k - 2
      have hs₀_lt : s₀ < k := by dsimp [s₀]; split_ifs <;> omega
      have hs₀_win : 1 ≤ k - s₀ ∧ k - s₀ ≤ 2 := by dsimp [s₀]; split_ifs <;> omega
      have hpre : ∀ t ≤ s₀, policySeqState nonMonoFd (nonMonoMuR k) 0 t = 0 ∧
          (t < s₀ → nonMonoMuR k t (policySeqState nonMonoFd (nonMonoMuR k) 0 t) = 0) := by
        intro t; induction t with
        | zero =>
          intro _; refine ⟨rfl, fun h0 ↦ ?_⟩
          have hgt : 2 < k - 0 := by
            by_cases hk1 : k = 1
            · simp [s₀, hk1] at h0
            · simp only [s₀, hk1, ↓reduceIte] at h0; omega
          simp only [Nat.sub_zero] at hgt
          simp [nonMonoMuR, show ¬ k ≤ 2 by omega]
        | succ t ih =>
          intro hts
          obtain ⟨hxt, hut⟩ := ih (by omega)
          have hut0 : nonMonoMuR k t 0 = 0 := by simpa [hxt] using hut (by omega)
          have hxt1 : policySeqState nonMonoFd (nonMonoMuR k) 0 (t + 1) = 0 := by
            rw [policySeqState_succ, hxt, hut0, hfd_vals.1]
          refine ⟨hxt1, fun hts' ↦ ?_⟩
          have hgt : 2 < k - (t + 1) := by
            by_cases hk1 : k = 1
            · simp [s₀, hk1] at hts'
            · simp only [s₀, hk1, ↓reduceIte] at hts'; omega
          simp [nonMonoMuR, hgt.not_ge]
      have hxs₀ : policySeqState nonMonoFd (nonMonoMuR k) 0 s₀ = 0 := (hpre s₀ le_rfl).1
      have hus₀ : nonMonoMuR k s₀ (policySeqState nonMonoFd (nonMonoMuR k) 0 s₀) = xOne := by
        rw [hxs₀]; simp [nonMonoMuR, hs₀_win.1, hs₀_win.2, xOne]
      have hpost : ∀ d, policySeqState nonMonoFd (nonMonoMuR k) 0 (s₀ + 1 + d) = xOne := by
        intro d; induction d with
        | zero =>
          rw [add_zero, policySeqState_succ, hus₀, hxs₀, hfd_vals.2.1]
        | succ d ih =>
          have hne0 : policySeqState nonMonoFd (nonMonoMuR k) 0 (s₀ + 1 + d) ≠ 0 := by
            rw [ih]; intro h0; have := congr_fun h0 0; norm_num [xOne] at this
          have hud : nonMonoMuR k (s₀ + 1 + d)
              (policySeqState nonMonoFd (nonMonoMuR k) 0 (s₀ + 1 + d)) = 0 := by
            simp [nonMonoMuR, hne0]
          rw [show s₀ + 1 + (d + 1) = (s₀ + 1 + d) + 1 by omega, policySeqState_succ,
            hud, ih, hfd_vals.2.2]
      have hterm : ∀ t ∈ Finset.range k,
          relaxedStageCost nonMonoFc nonMonoFa 0
            (policySeqState nonMonoFd (nonMonoMuR k) 0 t)
            (nonMonoMuR k t (policySeqState nonMonoFd (nonMonoMuR k) 0 t)) =
          if t = s₀ then (-1 : ℝ) else 0 := by
        intro t ht; simp only [relaxedStageCost_apply, zero_mul, add_zero]
        rcases lt_trichotomy t s₀ with hlt | rfl | hgt
        · have hxt := (hpre t (le_of_lt hlt)).1
          have hut : nonMonoMuR k t 0 = 0 := by simpa [hxt] using (hpre t (le_of_lt hlt)).2 hlt
          simp only [hlt.ne, ↓reduceIte, hxt, hut, hfc_vals.1]
        · simp only [↓reduceIte]; rw [hus₀, hxs₀]; exact hfc_vals.2.1
        · simp only [Nat.ne_of_gt hgt, ↓reduceIte]
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hgt)
          have h1 := hpost d
          have hne0 : policySeqState nonMonoFd (nonMonoMuR k) 0 (s₀ + 1 + d) ≠ 0 := by
            rw [h1]; intro h0; have := congr_fun h0 0; norm_num [xOne] at this
          have hu0 : nonMonoMuR k (s₀ + 1 + d)
              (policySeqState nonMonoFd (nonMonoMuR k) 0 (s₀ + 1 + d)) = 0 := by
            simp [nonMonoMuR, hne0]
          rw [hu0, h1]; exact hfc_vals.2.2
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range k) s₀]
      simp [Finset.mem_range.mpr hs₀_lt]
    · intro x' u' hfeas'
      rw [isFiniteRelaxedFeasible_iff] at hfeas'
      obtain ⟨hx'0, hg', hfd'⟩ := hfeas'
      rw [finiteRelaxedCost_apply, finiteAvg_def]
      have hkpos : (0 : ℝ) ≤ (k : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      by_cases hall0 : ∀ t < k, u' t = 0
      · have hx'0_all : ∀ t < k, x' t = 0 := by
          intro t; induction t with
          | zero => intro _; exact hx'0
          | succ m ihm =>
            intro hmk
            rw [hfd' m hmk, ihm (by omega), hall0 m (by omega), hfd_vals.1]
        have hsum0 : ∑ t ∈ Finset.range k,
            relaxedStageCost nonMonoFc nonMonoFa 0 (x' t) (u' t) = 0 := by
          refine Finset.sum_eq_zero fun t ht ↦ ?_
          have htk := Finset.mem_range.mp ht
          simp [relaxedStageCost_apply, hx'0_all t htk, hall0 t htk, hfc_vals.1]
        rw [hsum0, mul_zero]; linarith
      · push Not at hall0
        let s := Nat.find hall0
        have hspec := Nat.find_spec hall0
        have hs_lt : s < k := hspec.1
        have hs_ne : u' s ≠ 0 := hspec.2
        have hpre_x : ∀ m ≤ s, x' m = 0 := by
          intro m; induction m with
          | zero => intro _; exact hx'0
          | succ m ihm =>
            intro hms
            have hum : u' m = 0 := by
              by_contra hne
              have hltf : m < Nat.find hall0 := by change m < s; omega
              exact Nat.find_min hall0 hltf ⟨by omega, hne⟩
            rw [hfd' m (by omega), ihm (by omega), hum, hfd_vals.1]
        have hxs : x' s = 0 := hpre_x s le_rfl
        have hus : u' s = xOne := by
          rcases (hg_iff (x' s) (u' s)).mp (hg' s hs_lt) with ⟨_, h0 | h1⟩ | ⟨_, h0⟩
          · exact False.elim (hs_ne h0)
          · exact h1
          · exact False.elim (hs_ne h0)
        have hpost' : ∀ d, s + 1 + d < k →
            x' (s + 1 + d) = xOne ∧ u' (s + 1 + d) = 0 := by
          intro d; induction d with
          | zero =>
            intro hlt
            have hx1 : x' (s + 1) = xOne := by rw [hfd' s (by omega), hxs, hus, hfd_vals.2.1]
            have hu1 : u' (s + 1) = 0 := by
              rcases (hg_iff (x' (s + 1)) (u' (s + 1))).mp (hg' (s + 1) (by omega)) with
                ⟨hx0, _⟩ | ⟨_, hu0⟩
              · exfalso; rw [hx1] at hx0; have := congr_fun hx0 0; norm_num [xOne] at this
              · exact hu0
            exact ⟨hx1, hu1⟩
          | succ d ih =>
            intro hlt
            obtain ⟨hxd, hud⟩ := ih (by omega)
            have hx2 : x' (s + 1 + (d + 1)) = xOne := by
              rw [show s + 1 + (d + 1) = (s + 1 + d) + 1 by omega,
                hfd' (s + 1 + d) (by omega), hxd, hud, hfd_vals.2.2]
            have hu2 : u' (s + 1 + (d + 1)) = 0 := by
              rcases (hg_iff (x' (s + 1 + (d + 1))) (u' (s + 1 + (d + 1)))).mp
                (hg' (s + 1 + (d + 1)) (by omega)) with ⟨hx0, _⟩ | ⟨_, hu0⟩
              · exfalso; rw [hx2] at hx0; have := congr_fun hx0 0; norm_num [xOne] at this
              · exact hu0
            exact ⟨hx2, hu2⟩
        have hterm' : ∀ t ∈ Finset.range k,
            relaxedStageCost nonMonoFc nonMonoFa 0 (x' t) (u' t) =
            if t = s then (-1 : ℝ) else 0 := by
          intro t ht; have htk := Finset.mem_range.mp ht
          simp only [relaxedStageCost_apply, zero_mul, add_zero]
          rcases lt_trichotomy t s with hlt | rfl | hgt
          · have hut : u' t = 0 := by
              by_contra hne
              have hltf : t < Nat.find hall0 := by change t < s; omega
              exact Nat.find_min hall0 hltf ⟨htk, hne⟩
            simp only [hlt.ne, ↓reduceIte, hpre_x t (le_of_lt hlt), hut, hfc_vals.1]
          · simp only [↓reduceIte, hxs, hus, hfc_vals.2.1]
          · simp only [Nat.ne_of_gt hgt, ↓reduceIte]
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hgt)
            obtain ⟨hxd, hud⟩ := hpost' d htk
            rw [hud, hxd]; exact hfc_vals.2.2
        rw [Finset.sum_congr rfl hterm', Finset.sum_ite_eq' (Finset.range k) s]
        simp [Finset.mem_range.mpr hs_lt]
  have hdev_ge1 : ∀ k k', 3 ≤ k → k' ≤ halfHorizonCeil k → 1 ≤ k - k' → k - k' ≤ 2 →
      0 ∈ griddedFeasibleSet X nonMonoFd nonMonoG (nonMonoMuR k 0) (halfHorizonCeil k) →
      1 ≤ policyDeviation X nonMonoFd nonMonoG nonMonoMuR k 0 := by
    intro k k' hk3 hk' hlo hhi h0mem
    have hmu0' : nonMonoMuR k 0 0 = 0 := by
      simp [nonMonoMuR, show ¬ k ≤ 2 by omega]
    have hmuk' : nonMonoMuR k k' 0 = xOne := by
      simp [nonMonoMuR, hlo, hhi, xOne]
    have hle := abs_policy_sub_le_policyDeviation h0mem hk' (0 : Fin 1)
    rw [hmu0', hmuk'] at hle
    norm_num [xOne] at hle
    exact hle
  have h0_mem_const0 : ∀ k, nonMonoMuR k 0 = (fun _ ↦ 0) →
      0 ∈ griddedFeasibleSet X nonMonoFd nonMonoG (nonMonoMuR k 0) (halfHorizonCeil k) := by
    intro k hk0
    rw [mem_griddedFeasibleSet_iff]
    refine ⟨Finset.mem_singleton_self 0, fun t _ ↦ ?_⟩
    have hcl0 : ∀ s, closedLoopState nonMonoFd (nonMonoMuR k 0) 0 s = 0 := by
      intro s; induction s with
      | zero => rfl
      | succ s ih => rw [closedLoopState_succ, ih, hk0, hfd_vals.1]
    rw [hcl0 t, hk0]
    exact (hg_iff 0 0).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
  have hfail1 : ¬ PassesTerminationTest X nonMonoFd nonMonoG nonMonoMuR ![1 / 2] ![1 / 2] 1 := by
    rintro ⟨_, _, hμ1, _⟩
    have h0mem :
        0 ∈ griddedFeasibleSet X nonMonoFd nonMonoG (nonMonoMuR 1 0) (halfHorizonCeil 1) := by
      rw [mem_griddedFeasibleSet_iff]
      refine ⟨Finset.mem_singleton_self 0, fun t ht ↦ ?_⟩
      have ht1 : t ≤ 1 := by simpa [halfHorizonCeil_def] using ht
      have hmu10 : nonMonoMuR 1 0 0 = xOne := by simp [nonMonoMuR, xOne]
      have hmu10_1 : nonMonoMuR 1 0 xOne = 0 := by
        simp only [nonMonoMuR, ite_eq_right_iff]; intro ⟨h, _⟩
        have := congr_fun h 0; norm_num [xOne] at this
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · rw [closedLoopState_zero, hmu10]; exact (hg_iff 0 xOne).mpr (Or.inl ⟨rfl, Or.inr rfl⟩)
      · have ht_eq : t = 1 := by omega
        subst ht_eq
        have hcl1 : closedLoopState nonMonoFd (nonMonoMuR 1 0) 0 1 = xOne := by
          rw [closedLoopState_succ, closedLoopState_zero, hmu10, hfd_vals.2.1]
        rw [hcl1, hmu10_1]; exact (hg_iff xOne 0).mpr (Or.inr ⟨rfl, rfl⟩)
    have hle := abs_policy_sub_le_policyDeviation h0mem
      (show 1 ≤ halfHorizonCeil 1 by simp [halfHorizonCeil_def]) (0 : Fin 1)
    have h0 : nonMonoMuR 1 0 0 = xOne := by simp [nonMonoMuR, xOne]
    have h1 : nonMonoMuR 1 1 0 = 0 := by simp [nonMonoMuR]
    rw [h0, h1] at hle; norm_num [xOne] at hle
    have hlt := hμ1 0; simp only [Matrix.cons_val_zero] at hlt; linarith
  have hfail3 : ¬ PassesTerminationTest X nonMonoFd nonMonoG nonMonoMuR ![1 / 2] ![1 / 2] 3 := by
    rintro ⟨_, _, hμ3, _⟩
    have hk0 : nonMonoMuR 3 0 = fun _ ↦ 0 := funext fun x ↦ by simp [nonMonoMuR]
    have hle := hdev_ge1 3 2 (by omega) (by simp [halfHorizonCeil_def]) (by omega) (by omega)
      (h0_mem_const0 3 hk0)
    have hlt := hμ3 0; simp only [Matrix.cons_val_zero] at hlt; linarith
  have hfail4 : ¬ PassesTerminationTest X nonMonoFd nonMonoG nonMonoMuR ![1 / 2] ![1 / 2] 4 := by
    rintro ⟨_, _, hμ4, _⟩
    have hk0 : nonMonoMuR 4 0 = fun _ ↦ 0 := funext fun x ↦ by simp [nonMonoMuR]
    have hle := hdev_ge1 4 2 (by omega) (by simp [halfHorizonCeil_def]) (by omega) (by omega)
      (h0_mem_const0 4 hk0)
    have hlt := hμ4 0; simp only [Matrix.cons_val_zero] at hlt; linarith
  have hfail5 : ¬ PassesTerminationTest X nonMonoFd nonMonoG nonMonoMuR ![1 / 2] ![1 / 2] 5 := by
    rintro ⟨_, _, hμ5, _⟩
    have hk0 : nonMonoMuR 5 0 = fun _ ↦ 0 := funext fun x ↦ by simp [nonMonoMuR]
    have hle := hdev_ge1 5 3 (by omega) (by simp [halfHorizonCeil_def]) (by omega) (by omega)
      (h0_mem_const0 5 hk0)
    have hlt := hμ5 0; simp only [Matrix.cons_val_zero] at hlt; linarith
  have h0mem2 :
      0 ∈ griddedFeasibleSet X nonMonoFd nonMonoG (nonMonoMuR 2 0) (halfHorizonCeil 2) := by
    rw [mem_griddedFeasibleSet_iff]
    refine ⟨Finset.mem_singleton_self 0, fun t ht ↦ ?_⟩
    have ht1 : t ≤ 1 := by simpa [halfHorizonCeil_def] using ht
    have hmu20 : nonMonoMuR 2 0 0 = xOne := by simp [nonMonoMuR, xOne]
    have hmu20_1 : nonMonoMuR 2 0 xOne = 0 := by
      simp only [nonMonoMuR, ite_eq_right_iff]; intro ⟨h, _⟩
      have := congr_fun h 0; norm_num [xOne] at this
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · rw [closedLoopState_zero, hmu20]; exact (hg_iff 0 xOne).mpr (Or.inl ⟨rfl, Or.inr rfl⟩)
    · have ht_eq : t = 1 := by omega
      subst ht_eq
      have hcl1 : closedLoopState nonMonoFd (nonMonoMuR 2 0) 0 1 = xOne := by
        rw [closedLoopState_succ, closedLoopState_zero, hmu20, hfd_vals.2.1]
      rw [hcl1, hmu20_1]; exact (hg_iff xOne 0).mpr (Or.inr ⟨rfl, rfl⟩)
  have hpass2 : PassesTerminationTest X nonMonoFd nonMonoG nonMonoMuR ![1 / 2] ![1 / 2] 2 := by
    refine ⟨by norm_num, ⟨0, h0mem2⟩, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      change policyDeviation X nonMonoFd nonMonoG nonMonoMuR 2 0 < (![1 / 2] : Fin 1 → ℝ) 0
      have hconst : ∀ k' ≤ halfHorizonCeil 2, nonMonoMuR 2 k' = nonMonoMuR 2 0 := by
        intro k' hk'; have hk'1 : k' ≤ 1 := by simpa [halfHorizonCeil_def] using hk'
        ext x j; fin_cases j
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk'1 with rfl | rfl <;> simp [nonMonoMuR]
      rw [policyDeviation_const_policy X nonMonoFd nonMonoG nonMonoMuR hconst]
      norm_num
    · fin_cases i
      change stateDeviation X nonMonoFd nonMonoG nonMonoMuR 2 0 < (![1 / 2] : Fin 1 → ℝ) 0
      have heq :
          griddedFeasibleSet X nonMonoFd nonMonoG (nonMonoMuR 2 0) (halfHorizonCeil 2) = {0} :=
        Finset.Subset.antisymm (griddedFeasibleSet_subset X nonMonoFd nonMonoG _ _)
          (Finset.singleton_subset_iff.mpr h0mem2)
      rw [stateDeviation_apply_of_nonempty ⟨0, h0mem2⟩]
      simp [heq, meanClosedLoopState_apply]
  have h0mem_ge3 : ∀ k ≥ 3,
      0 ∈ griddedFeasibleSet X nonMonoFd nonMonoG (nonMonoMuR k 0) (halfHorizonCeil k) := by
    intro k hk
    exact h0_mem_const0 k (funext fun x ↦ by simp [nonMonoMuR, show ¬ k ≤ 2 by omega])
  have hdev_zero_ge6 : ∀ k ≥ 6,
      policyDeviation X nonMonoFd nonMonoG nonMonoMuR k = 0 ∧
      stateDeviation X nonMonoFd nonMonoG nonMonoMuR k = 0 := by
    intro k hk
    have hconst : ∀ k' ≤ halfHorizonCeil k, nonMonoMuR k k' = (fun _ ↦ 0) := by
      intro k' hk'
      have hge3 : 3 ≤ k - k' := by rw [halfHorizonCeil_def] at hk'; omega
      ext x j; fin_cases j; simp [nonMonoMuR, show ¬ k - k' ≤ 2 by omega]
    refine ⟨policyDeviation_const_policy X nonMonoFd nonMonoG nonMonoMuR hconst, ?_⟩
    ext i; fin_cases i
    have h0mem := h0mem_ge3 k (by omega)
    have heq :
        griddedFeasibleSet X nonMonoFd nonMonoG (nonMonoMuR k 0) (halfHorizonCeil k) = {0} :=
      Finset.Subset.antisymm (griddedFeasibleSet_subset X nonMonoFd nonMonoG _ _)
        (Finset.singleton_subset_iff.mpr h0mem)
    rw [stateDeviation_apply_of_nonempty ⟨0, h0mem⟩]
    simp [heq, meanClosedLoopState_apply]
  have hpass_ge6 : ∀ k ≥ 6,
      PassesTerminationTest X nonMonoFd nonMonoG nonMonoMuR ![1 / 2] ![1 / 2] k := by
    intro k hk
    refine ⟨by omega, ⟨0, h0mem_ge3 k (by omega)⟩, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i; rw [(hdev_zero_ge6 k hk).1]; norm_num
    · fin_cases i; rw [(hdev_zero_ge6 k hk).2]; norm_num
  have hmin2 : minHorizon X nonMonoFd nonMonoG nonMonoMuR ![1 / 2] ![1 / 2] = 2 := by
    apply le_antisymm (minHorizon_le hpass2)
    by_contra hlt; push Not at hlt
    have hspec := minHorizon_spec ⟨2, hpass2⟩
    have hm_le1 : minHorizon X nonMonoFd nonMonoG nonMonoMuR ![1 / 2] ![1 / 2] ≤ 1 := by omega
    have hm_pos := hspec.1
    have hm_eq1 : minHorizon X nonMonoFd nonMonoG nonMonoMuR ![1 / 2] ![1 / 2] = 1 := by omega
    rw [hm_eq1] at hspec; exact hfail1 hspec
  have hev6 : eventualMinHorizon X nonMonoFd nonMonoG nonMonoMuR ![1 / 2] ![1 / 2] = 6 := by
    have hexEv : ∃ N, 0 < N ∧ ∀ k ≥ N,
        PassesTerminationTest X nonMonoFd nonMonoG nonMonoMuR ![1 / 2] ![1 / 2] k :=
      ⟨6, by omega, hpass_ge6⟩
    apply le_antisymm
      (Nat.sInf_le (s := { N : ℕ | 0 < N ∧
        ∀ k ≥ N, PassesTerminationTest X nonMonoFd nonMonoG nonMonoMuR ![1 / 2] ![1 / 2] k })
        ⟨by omega, hpass_ge6⟩)
    by_contra hlt; push Not at hlt
    have h5 := (eventualMinHorizon_spec hexEv).2 5 (Nat.le_of_lt_succ hlt)
    exact hfail5 h5
  have hstop2 : ucpadpStopRound X nonMonoFd nonMonoG nonMonoMuR ![1 / 2] ![1 / 2] 10 1 = 2 := by
    apply le_antisymm
    · refine Nat.sInf_le (Or.inr ?_)
      have hh2 : ucpadpHorizon 1 2 = 7 := by norm_num [ucpadpHorizon_def]
      rw [hh2]; exact hpass_ge6 7 (by omega)
    · by_contra hlt; push Not at hlt
      have hspec := Nat.sInf_mem
        (s := { r : ℕ | UcpadpStopsAt X nonMonoFd nonMonoG nonMonoMuR ![1 / 2] ![1 / 2] 10 1 r })
        (exists_ucpadpStopRound_of_pos X nonMonoFd nonMonoG nonMonoMuR ![1 / 2] ![1 / 2] 10
          (by omega))
      change UcpadpStopsAt X nonMonoFd nonMonoG nonMonoMuR ![1 / 2] ![1 / 2] 10 1
        (ucpadpStopRound X nonMonoFd nonMonoG nonMonoMuR ![1 / 2] ![1 / 2] 10 1) at hspec
      have hr_le1 : ucpadpStopRound X nonMonoFd nonMonoG nonMonoMuR ![1 / 2] ![1 / 2] 10 1 ≤ 1 :=
        Nat.le_of_lt_succ hlt
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr_le1 with h_r | h_r <;> rw [h_r] at hspec
      · have h0 : ucpadpHorizon 1 0 = 1 := by norm_num [ucpadpHorizon_def]
        simp only [UcpadpStopsAt, h0, show ¬ (10 : ℕ) < 1 by omega, false_or] at hspec
        exact hfail1 hspec
      · have h1 : ucpadpHorizon 1 1 = 3 := by norm_num [ucpadpHorizon_def]
        simp only [UcpadpStopsAt, h1, show ¬ (10 : ℕ) < 3 by omega, false_or] at hspec
        exact hfail3 hspec
  have hout7 : ucpadpOutputHorizon X nonMonoFd nonMonoG nonMonoMuR ![1 / 2] ![1 / 2] 10 1 = 7 := by
    rw [ucpadpOutputHorizon_def, hstop2]; norm_num [ucpadpHorizon_def]
  have hcl0 : closedLoopState nonMonoFd μStar 0 = fun _ ↦ 0 :=
    funext fun t ↦ by
      induction t with
      | zero => rfl
      | succ t ih => rw [closedLoopState_succ, ih]; exact hfd_vals.1
  refine ⟨nonMonoFc, nonMonoFa, nonMonoFd, nonMonoG, μStar, nonMonoMuR, X, rfl, hcb, hF_set,
    hasUniqueOptimalTraj_iff.mpr fun x₀ hx₀ ↦ ?_,
    isStationaryOptimalPolicy_iff.mpr fun x₀ hx₀ ↦ ?_,
    hasEquilibriumConvergence_iff.mpr ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 0,
      ⟨0, by rw [hF_set]; simp⟩, fun x₀ hx₀ ↦ ?_, ?_⟩,
    hfin_opt,
    tendsto_const_nhds.congr'
      (Filter.eventually_atTop.mpr ⟨6, fun k hk ↦ (hdev_zero_ge6 k hk).1.symm⟩),
    tendsto_const_nhds.congr'
      (Filter.eventually_atTop.mpr ⟨6, fun k hk ↦ (hdev_zero_ge6 k hk).2.symm⟩),
    hmin2, hev6, by omega, hout7, by omega⟩
  · have hx₀0 : x₀ = 0 := by rwa [hF_set, Set.mem_singleton_iff] at hx₀
    subst hx₀0; exact ⟨fun _ ↦ 0, fun _ ↦ 0, 0, hopt0, fun x' u' _ h' ↦ huniq_inf x' u' h'.1⟩
  · have hx₀0 : x₀ = 0 := by rwa [hF_set, Set.mem_singleton_iff] at hx₀
    subst hx₀0; rw [hcl0]; exact ⟨0, hopt0⟩
  · have hx₀0 : x₀ = 0 := by rwa [hF_set, Set.mem_singleton_iff] at hx₀
    subst hx₀0; exact ⟨hopt0, tendsto_const_nhds, tendsto_const_nhds⟩
  · rw [isLyapunovStableOn_def]
    refine fun U hU ↦ ⟨Set.univ, Filter.univ_mem, fun _ _ _ ↦ mem_of_mem_nhds hU⟩

end TerminationAndHorizonBound

/-! ### Practical grid-scaled tolerances and closed-loop approximation bounds -/

section GridScaledTolerances
variable {n m l : ℕ}

/-- Recommended tolerance vector `2 • d` scaled to twice the grid spacing `d`
(`ε_μ = 2 * d_u`, `ε_x = 2 * d_x`). -/
def gridScaledTol {k : ℕ} (d : Fin k → ℝ) : Fin k → ℝ := fun i ↦ 2 * d i

lemma gridScaledTol_def {k : ℕ} (d : Fin k → ℝ) : gridScaledTol d = fun i ↦ 2 * d i := rfl

@[simp, grind =] lemma gridScaledTol_apply {k : ℕ} (d : Fin k → ℝ) (i : Fin k) :
    gridScaledTol d i = 2 * d i := rfl

/-- End-to-end UCPADP termination and closed-loop approximation theorem under recommended
grid-scaled tolerances `ε_μ = gridScaledTol du` and `ε_x = gridScaledTol dx`: when grid spacings
are positive, the gridded feasible set is eventually nonempty, `policyDeviation` and
`stateDeviation` vanish as `k → ∞`, `nInit ∈ {1, 2}`, and `nMax ≥ 2 * N_M`, UCPADP terminates before
`nMax` at a horizon `N_M'` with `N_M ≤ N_M' ≤ 2 * N_M`, the output feasible grid
`F'_{⌈N_M'/2⌉}(μOut)` is nonempty, and its returned policy `μOut = μR N_M' 0` satisfies both the
`< 2 * du` policy-variation bound and the `< 2 * dx` closed-loop state-concentration bound across
`F'_{⌈N_M'/2⌉}(μOut)`. -/
theorem ucpadp_terminates_with_gridScaledTol {X : Finset (Fin n → ℝ)}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)}
    {du : Fin m → ℝ} {dx : Fin n → ℝ} {nMax nInit : ℕ}
    (hdu : ∀ i, 0 < du i) (hdx : ∀ j, 0 < dx j)
    (hne : ∀ᶠ k in Filter.atTop,
      (griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k)).Nonempty)
    (hμ : Filter.Tendsto (policyDeviation X fd g μR) Filter.atTop (nhds 0))
    (hx : Filter.Tendsto (stateDeviation X fd g μR) Filter.atTop (nhds 0))
    (hn12 : nInit = 1 ∨ nInit = 2)
    (hmono : ∀ k ≥ minHorizon X fd g μR (gridScaledTol du) (gridScaledTol dx),
      PassesTerminationTest X fd g μR (gridScaledTol du) (gridScaledTol dx) k)
    (hinit : nInit ≤ 2 * minHorizon X fd g μR (gridScaledTol du) (gridScaledTol dx))
    (hmax : 2 * minHorizon X fd g μR (gridScaledTol du) (gridScaledTol dx) ≤ nMax) :
    let εμ := gridScaledTol du
    let εx := gridScaledTol dx
    let nM := minHorizon X fd g μR εμ εx
    let nM' := ucpadpOutputHorizon X fd g μR εμ εx nMax nInit
    let μOut := ucpadpOutputPolicy X fd g μR εμ εx nMax nInit
    (0 < nM ∧ nM ≤ nM' ∧ nM' ≤ 2 * nM) ∧
    (griddedFeasibleSet X fd g μOut (halfHorizonCeil nM')).Nonempty ∧
    (∀ i, ∀ x ∈ griddedFeasibleSet X fd g μOut (halfHorizonCeil nM'),
      ∀ k' ≤ halfHorizonCeil nM', |μOut x i - μR nM' k' x i| < 2 * du i) ∧
    (∀ j, ∀ x ∈ griddedFeasibleSet X fd g μOut (halfHorizonCeil nM'),
      |closedLoopState fd μOut x (halfHorizonCeil nM') j -
        meanClosedLoopState (griddedFeasibleSet X fd g μOut (halfHorizonCeil nM'))
          fd μOut (halfHorizonCeil nM') j| < 2 * dx j) := by
  intro εμ εx nM nM' μOut
  have hεμ : ∀ i, 0 < εμ i := fun i ↦ by simp [εμ, hdu i]
  have hεx : ∀ j, 0 < εx j := fun j ↦ by simp [εx, hdx j]
  have hex : ∃ k, PassesTerminationTest X fd g μR εμ εx k :=
    exists_passesTerminationTest_of_tendsto_zero hne hμ hx hεμ hεx
  have hbracket := ucpadpOutputHorizon_le_two_mul_minHorizon hn12 hex hmono hinit hmax
  have hpass : PassesTerminationTest X fd g μR εμ εx nM' := hmono nM' hbracket.1
  have hpt := passesTerminationTest_iff_pointwise.mp hpass
  refine ⟨⟨minHorizon_pos hex, hbracket.1, hbracket.2⟩,
    by simpa [μOut, ucpadpOutputPolicy_def] using hpt.2.1,
    fun i x hx k' hk' ↦ ?_, fun j x hx ↦ ?_⟩
  · simpa [μOut, ucpadpOutputPolicy_def, εμ] using hpt.2.2.1 i x hx k' hk'
  · simpa [μOut, ucpadpOutputPolicy_def, εx] using hpt.2.2.2 j x hx

/-- Monotonicity-free end-to-end UCPADP termination theorem using `eventualMinHorizon`: when the
gridded feasible set is eventually nonempty, `nInit ∈ {1, 2}`, and `nMax ≥ 2 * N_E`, UCPADP
terminates via the tolerance test at a horizon `N_M'` satisfying `N_M ≤ N_M' ≤ 2 * N_E` with
nonempty output feasible grid, without requiring upward closure above `N_M`. -/
theorem ucpadp_terminates_with_gridScaledTol_of_eventualMinHorizon {X : Finset (Fin n → ℝ)}
    {fd : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → (Fin l → ℝ)}
    {μR : ℕ → ℕ → (Fin n → ℝ) → (Fin m → ℝ)}
    {du : Fin m → ℝ} {dx : Fin n → ℝ} {nMax nInit : ℕ}
    (hdu : ∀ i, 0 < du i) (hdx : ∀ j, 0 < dx j)
    (hne : ∀ᶠ k in Filter.atTop,
      (griddedFeasibleSet X fd g (μR k 0) (halfHorizonCeil k)).Nonempty)
    (hμ : Filter.Tendsto (policyDeviation X fd g μR) Filter.atTop (nhds 0))
    (hx : Filter.Tendsto (stateDeviation X fd g μR) Filter.atTop (nhds 0))
    (hn12 : nInit = 1 ∨ nInit = 2)
    (hinit : nInit ≤ 2 * eventualMinHorizon X fd g μR (gridScaledTol du) (gridScaledTol dx))
    (hmax : 2 * eventualMinHorizon X fd g μR (gridScaledTol du) (gridScaledTol dx) ≤ nMax) :
    let εμ := gridScaledTol du
    let εx := gridScaledTol dx
    let nM := minHorizon X fd g μR εμ εx
    let nE := eventualMinHorizon X fd g μR εμ εx
    let nM' := ucpadpOutputHorizon X fd g μR εμ εx nMax nInit
    let μOut := ucpadpOutputPolicy X fd g μR εμ εx nMax nInit
    (0 < nM ∧ nM ≤ nM' ∧ nM' ≤ 2 * nE) ∧
    (griddedFeasibleSet X fd g μOut (halfHorizonCeil nM')).Nonempty ∧
    (∀ i, ∀ x ∈ griddedFeasibleSet X fd g μOut (halfHorizonCeil nM'),
      ∀ k' ≤ halfHorizonCeil nM', |μOut x i - μR nM' k' x i| < 2 * du i) ∧
    (∀ j, ∀ x ∈ griddedFeasibleSet X fd g μOut (halfHorizonCeil nM'),
      |closedLoopState fd μOut x (halfHorizonCeil nM') j -
        meanClosedLoopState (griddedFeasibleSet X fd g μOut (halfHorizonCeil nM'))
          fd μOut (halfHorizonCeil nM') j| < 2 * dx j) := by
  intro εμ εx nM nE nM' μOut
  have hεμ : ∀ i, 0 < εμ i := fun i ↦ by simp [εμ, hdu i]
  have hεx : ∀ j, 0 < εx j := fun j ↦ by simp [εx, hdx j]
  have hexEv : ∃ N, 0 < N ∧ ∀ k ≥ N, PassesTerminationTest X fd g μR εμ εx k :=
    exists_eventualMinHorizon_of_tendsto_zero hne hμ hx hεμ hεx
  have hbracket := ucpadpOutputHorizon_le_two_mul_eventualMinHorizon hn12 hexEv hinit hmax
  have hn_pos : 0 < nInit := by rcases hn12 with rfl | rfl <;> norm_num
  have hpass : PassesTerminationTest X fd g μR εμ εx nM' :=
    (ucpadpOutputHorizon_spec X fd g μR εμ εx nMax hn_pos).resolve_left
      (Nat.not_lt.mpr (hbracket.2.trans hmax))
  have hpt := passesTerminationTest_iff_pointwise.mp hpass
  refine ⟨⟨minHorizon_pos ⟨_, (eventualMinHorizon_spec hexEv).2 _ le_rfl⟩,
    hbracket.1, hbracket.2⟩,
    by simpa [μOut, ucpadpOutputPolicy_def] using hpt.2.1,
    fun i x hx k' hk' ↦ ?_, fun j x hx ↦ ?_⟩
  · simpa [μOut, ucpadpOutputPolicy_def, εμ] using hpt.2.2.1 i x hx k' hk'
  · simpa [μOut, ucpadpOutputPolicy_def, εx] using hpt.2.2.2 j x hx

end GridScaledTolerances

end Papers.arxiv_2104_11093
