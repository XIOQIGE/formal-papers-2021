module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianrui Qin, Wanchun Liu, Branka Vucetic,
   Yonghui Li, "Over-the-Air Computation via Broadband Channels", arXiv:2106.02243 (v1),
   https://arxiv.org/abs/2106.02243. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Order.MonotoneConvergence
public import Papers.arxiv_2106_02243.RxOptimization
public import Papers.arxiv_2106_02243.TxOptimization

/-!
# AirComp Alternating Minimization Algorithm and Monotone Convergence

This module formalizes the alternating minimization algorithm for joint receive (Rx) and transmit
(Tx) scaling design in Section III of arXiv:2106.02243v1 under standard Lean axioms: feasibility
preservation of every iterate, monotonic decrease of the computation MSE at each step and relative
to any feasible initialization, boundedness below by zero, and convergence of the computation MSE
sequence to a nonnegative limit.

## Main declarations

* `Papers.arxiv_2106_02243.altMinStep`, `Papers.arxiv_2106_02243.altMinStep_def`:
  one full alternating minimization step updating the Rx and Tx scaling factors in sequence.
* `Papers.arxiv_2106_02243.altMinIter`, `Papers.arxiv_2106_02243.altMinIter_zero`,
  `Papers.arxiv_2106_02243.altMinIter_succ`: the sequence of alternating minimization iterates.
* `Papers.arxiv_2106_02243.isFeasibleTx_altMinIter`: transmit power feasibility of every
  iterate.
* `Papers.arxiv_2106_02243.cmse_altMinStep_le`,
  `Papers.arxiv_2106_02243.cmse_altMinIter_succ_le`,
  `Papers.arxiv_2106_02243.antitone_cmse_altMinIter`,
  `Papers.arxiv_2106_02243.cmse_altMinIter_zero_le`,
  `Papers.arxiv_2106_02243.cmse_altMinIter_le_initial`: monotonic decrease of the computation MSE
  along the alternating minimization iterates and improvement over any feasible initialization.
* `Papers.arxiv_2106_02243.bddBelow_range_cmse_altMinIter`,
  `Papers.arxiv_2106_02243.exists_tendsto_cmse_altMinIter`: lower boundedness and convergence of
  the computation MSE sequence to a nonnegative limit.

## Source correspondence

* Section III opening (`\label{optimal computation}`, lines 247–252): `altMinStep`, `altMinIter`,
  `isFeasibleTx_altMinIter`, `cmse_altMinStep_le`, `cmse_altMinIter_succ_le`,
  `antitone_cmse_altMinIter`, `cmse_altMinIter_zero_le`, `cmse_altMinIter_le_initial`,
  `bddBelow_range_cmse_altMinIter`, `exists_tendsto_cmse_altMinIter`.
-/

public section

namespace Papers.arxiv_2106_02243

/-! ### Alternating Minimization Algorithm and Monotone Convergence -/

/-- One full iteration of the alternating minimization algorithm updating the receive scaling
factor to `g' = optimalRx h σ gb.2` and the transmit scaling factors to `optimalTx h g' P`. -/
noncomputable def altMinStep {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ P : ℝ)
    (gb : (Fin M → Fin 2 → ℝ) × (Fin K → Fin M → Fin 2 → ℝ)) :
    (Fin M → Fin 2 → ℝ) × (Fin K → Fin M → Fin 2 → ℝ) :=
  let g' := optimalRx h σ gb.2
  (g', optimalTx h g' P)

/-- Unfolding lemma for `altMinStep`. -/
theorem altMinStep_def {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ P : ℝ)
    (gb : (Fin M → Fin 2 → ℝ) × (Fin K → Fin M → Fin 2 → ℝ)) :
    altMinStep h σ P gb = (optimalRx h σ gb.2, optimalTx h (optimalRx h σ gb.2) P) := by
  rfl

/-- Sequence of receive and transmit scaling factor iterates produced by alternating minimization
starting from initial transmit scaling factors $b_0$. -/
noncomputable def altMinIter {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ P : ℝ)
    (b₀ : Fin K → Fin M → Fin 2 → ℝ) :
    ℕ → (Fin M → Fin 2 → ℝ) × (Fin K → Fin M → Fin 2 → ℝ)
  | 0 => (optimalRx h σ b₀, optimalTx h (optimalRx h σ b₀) P)
  | t + 1 => altMinStep h σ P (altMinIter h σ P b₀ t)

/-- Initial iterate of `altMinIter`. -/
@[simp, grind =]
theorem altMinIter_zero {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ P : ℝ)
    (b₀ : Fin K → Fin M → Fin 2 → ℝ) :
    altMinIter h σ P b₀ 0 = (optimalRx h σ b₀, optimalTx h (optimalRx h σ b₀) P) := by
  rfl

/-- Successor step of `altMinIter`. -/
@[simp, grind =]
theorem altMinIter_succ {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ P : ℝ)
    (b₀ : Fin K → Fin M → Fin 2 → ℝ) (t : ℕ) :
    altMinIter h σ P b₀ (t + 1) = altMinStep h σ P (altMinIter h σ P b₀ t) := by
  rfl

/-- Every iterate of the alternating minimization sequence satisfies the joint transmit power
constraint `IsFeasibleTx P` for $P > 0$. -/
theorem isFeasibleTx_altMinIter {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    {P : ℝ} (hP : 0 < P) (b₀ : Fin K → Fin M → Fin 2 → ℝ) (t : ℕ) :
    IsFeasibleTx P (altMinIter h σ P b₀ t).2 := by
  cases t with
  | zero => exact isFeasibleTx_optimalTx h (optimalRx h σ b₀) hP
  | succ t => exact isFeasibleTx_optimalTx h (optimalRx h σ (altMinIter h σ P b₀ t).2) hP

/-- Each alternating minimization step monotonically decreases the computation MSE when
$\sigma \ne 0$ and $P > 0$. -/
theorem cmse_altMinStep_le {K M : ℕ} (h : Fin K → Fin M → ℂ)
    {σ P : ℝ} (hσ : σ ≠ 0) (hP : 0 < P)
    (gb : (Fin M → Fin 2 → ℝ) × (Fin K → Fin M → Fin 2 → ℝ))
    (hgb : IsFeasibleTx P gb.2) :
    cmse h σ (altMinStep h σ P gb).1 (altMinStep h σ P gb).2 ≤ cmse h σ gb.1 gb.2 := by
  rw [altMinStep_def]
  calc cmse h σ (optimalRx h σ gb.2) (optimalTx h (optimalRx h σ gb.2) P)
      ≤ cmse h σ (optimalRx h σ gb.2) gb.2 :=
        cmse_optimalTx_le h σ (optimalRx h σ gb.2) hP hgb
    _ ≤ cmse h σ gb.1 gb.2 := cmse_optimalRx_le h hσ gb.2 gb.1

/-- The computation MSE decreases monotonically from iteration $t$ to iteration $t + 1$ of
`altMinIter` when $\sigma \ne 0$ and $P > 0$. -/
theorem cmse_altMinIter_succ_le {K M : ℕ} (h : Fin K → Fin M → ℂ)
    {σ P : ℝ} (hσ : σ ≠ 0) (hP : 0 < P)
    (b₀ : Fin K → Fin M → Fin 2 → ℝ) (t : ℕ) :
    cmse h σ (altMinIter h σ P b₀ (t + 1)).1 (altMinIter h σ P b₀ (t + 1)).2 ≤
      cmse h σ (altMinIter h σ P b₀ t).1 (altMinIter h σ P b₀ t).2 :=
  cmse_altMinStep_le h hσ hP (altMinIter h σ P b₀ t) (isFeasibleTx_altMinIter h σ hP b₀ t)

/-- The sequence of computation MSE values along `altMinIter` is antitone when $\sigma \ne 0$ and
$P > 0$. -/
theorem antitone_cmse_altMinIter {K M : ℕ} (h : Fin K → Fin M → ℂ)
    {σ P : ℝ} (hσ : σ ≠ 0) (hP : 0 < P) (b₀ : Fin K → Fin M → Fin 2 → ℝ) :
    Antitone (fun t ↦ cmse h σ (altMinIter h σ P b₀ t).1 (altMinIter h σ P b₀ t).2) :=
  antitone_nat_of_succ_le (cmse_altMinIter_succ_le h hσ hP b₀)

/-- Starting from any receive scaling factor $g_0$ and feasible transmit scaling factors $b_0$,
the initial alternating minimization iterate achieves a computation MSE no larger than
`cmse h σ g₀ b₀` when $\sigma \ne 0$ and $P > 0$. -/
theorem cmse_altMinIter_zero_le {K M : ℕ} (h : Fin K → Fin M → ℂ)
    {σ P : ℝ} (hσ : σ ≠ 0) (hP : 0 < P)
    (g₀ : Fin M → Fin 2 → ℝ) {b₀ : Fin K → Fin M → Fin 2 → ℝ}
    (hb₀ : IsFeasibleTx P b₀) :
    cmse h σ (altMinIter h σ P b₀ 0).1 (altMinIter h σ P b₀ 0).2 ≤ cmse h σ g₀ b₀ := by
  have hstep := cmse_altMinStep_le h hσ hP (g₀, b₀) hb₀
  rw [altMinStep_def] at hstep
  rw [altMinIter_zero]
  exact hstep

/-- Every iterate $t$ of `altMinIter` achieves a computation MSE no larger than that of any
initial pair $(g_0, b_0)$ with feasible transmit scaling factors $b_0$ when $\sigma \ne 0$ and
$P > 0$. -/
theorem cmse_altMinIter_le_initial {K M : ℕ} (h : Fin K → Fin M → ℂ)
    {σ P : ℝ} (hσ : σ ≠ 0) (hP : 0 < P)
    (g₀ : Fin M → Fin 2 → ℝ) {b₀ : Fin K → Fin M → Fin 2 → ℝ}
    (hb₀ : IsFeasibleTx P b₀) (t : ℕ) :
    cmse h σ (altMinIter h σ P b₀ t).1 (altMinIter h σ P b₀ t).2 ≤ cmse h σ g₀ b₀ :=
  (antitone_cmse_altMinIter h hσ hP b₀ (Nat.zero_le t)).trans
    (cmse_altMinIter_zero_le h hσ hP g₀ hb₀)

/-- The range of computation MSE values along `altMinIter` is bounded below by $0$. -/
theorem bddBelow_range_cmse_altMinIter {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ P : ℝ)
    (b₀ : Fin K → Fin M → Fin 2 → ℝ) :
    BddBelow
      (Set.range (fun t ↦ cmse h σ (altMinIter h σ P b₀ t).1 (altMinIter h σ P b₀ t).2)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact cmse_nonneg h σ (altMinIter h σ P b₀ t).1 (altMinIter h σ P b₀ t).2

/-- The computation MSE sequence generated by the alternating minimization algorithm `altMinIter`
converges to a nonnegative limit $L \ge 0$ when $\sigma \ne 0$ and $P > 0$. -/
theorem exists_tendsto_cmse_altMinIter {K M : ℕ} (h : Fin K → Fin M → ℂ)
    {σ P : ℝ} (hσ : σ ≠ 0) (hP : 0 < P) (b₀ : Fin K → Fin M → Fin 2 → ℝ) :
    ∃ L ≥ 0,
      Filter.Tendsto
        (fun t ↦ cmse h σ (altMinIter h σ P b₀ t).1 (altMinIter h σ P b₀ t).2)
        Filter.atTop (nhds L) := by
  refine ⟨⨅ t, cmse h σ (altMinIter h σ P b₀ t).1 (altMinIter h σ P b₀ t).2, ?_, ?_⟩
  · exact Real.iInf_nonneg fun t ↦
      cmse_nonneg h σ (altMinIter h σ P b₀ t).1 (altMinIter h σ P b₀ t).2
  · exact tendsto_atTop_ciInf (antitone_cmse_altMinIter h hσ hP b₀)
      (bddBelow_range_cmse_altMinIter h σ P b₀)

end Papers.arxiv_2106_02243
