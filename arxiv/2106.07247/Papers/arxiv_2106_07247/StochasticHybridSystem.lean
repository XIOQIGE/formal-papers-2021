module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Javani, Marwen Zorgui, Zhiying
   Wang, "Age of Information for Multiple-Source Multiple-Server Networks", arXiv:2106.07247
   (v1), https://arxiv.org/abs/2106.07247. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import «Papers».arxiv_2106_07247.Preliminaries
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Stochastic Hybrid Systems and Yates's Average AoI Theorem

This module formalizes probability-space discrete-state probabilities and state-age correlations
(Equations (1)-(2)), linear Stochastic Hybrid Systems (`SHS`), Example 1, and Yates's SHS average
Age of Information theorem (Lemma 1, Equations (3)-(4)) from Section II of
Alireza Javani, Marwen Zorgui, and Zhiying Wang, *Age of Information for Multiple-Source
Multiple-Server Networks* (`arXiv:2106.07247v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_07247.shsStateProb`, `Papers.arxiv_2106_07247.shsStateAgeCorr`, and
  `Papers.arxiv_2106_07247.integral_monitor_age_eq_shsAverageAoI`: probability-space state
  probabilities `\pi_q(t) = P[q(t) = q]` and state-age correlation vectors
  `\mathbf{v}_q(t) = \mathbb{E}[\mathbf{x}(t)\delta_{q, q(t)}]` decomposing `\mathbb{E}[x_0(t)]`.
* `Papers.arxiv_2106_07247.SHS`, `Papers.arxiv_2106_07247.SHS.IsStationaryDist`,
  `Papers.arxiv_2106_07247.SHS.IsYatesBalance`, `Papers.arxiv_2106_07247.SHS.IsYatesSolution`,
  `Papers.arxiv_2106_07247.SHS.IsSHSMomentODE`, and `Papers.arxiv_2106_07247.shsAverageAoI`:
  linear Stochastic Hybrid System model, stationary distributions, Yates correlation balance
  equations, first-moment differential equations, and average monitor Age of Information.
* `Papers.arxiv_2106_07247.SHS.tendsto_of_isYatesSolution`,
  `Papers.arxiv_2106_07247.SHS.yates_shs_average_aoi`,
  `Papers.arxiv_2106_07247.SHS.yates_shs_average_aoi_prob`, and
  `Papers.arxiv_2106_07247.example1SHS`: forward convergence of the SHS moment ODE to a
  non-negative Yates balance solution, ensemble-average and time-average Age of Information
  convergence, probability-space correlation convergence, and the two-server reset transition
  example.

## Source correspondence

* Section II, paragraphs 6-9, Equations (1)-(2), and Example 1 (lines 240-277): `shsStateProb`,
  `sum_shsStateProb_eq_one`, `shsStateAgeCorr`, `integral_monitor_age_eq_sum_shsStateAgeCorr`,
  `SHS`, `SHS.incoming`, `SHS.outgoing`, `SHS.IsStationaryDist`,
  `SHS.isStationaryDist_nonLoop_balance`, `example1ResetMatrix`, `vecMul_example1ResetMatrix`,
  `example1SHS`.
* Section II, Lemma 1 and Equations (3)-(4) (`\label{lem:yates}`,
  lines 278-291): `SHS.IsYatesBalance`, `SHS.IsYatesSolution`, `SHS.IsSHSMomentODE`,
  `SHS.isYatesBalance_iff_isSHSMomentODE_const`, `shsAverageAoI`,
  `integral_monitor_age_eq_shsAverageAoI`, `SHS.tendsto_of_isYatesSolution`,
  `SHS.yates_shs_average_aoi`, `SHS.yates_shs_average_aoi_prob`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open Filter Topology MeasureTheory

namespace Papers.arxiv_2106_07247

/-! ### Probability-Space State Probabilities and State-Age Correlations -/

/-- Discrete-state probability `\pi_{\hat{q}}(t) = P[q(t) = \hat{q}]` at time `t` on a measure
space `(\Omega, P)`. -/
noncomputable def shsStateProb {Ω Q : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (qProc : ℝ → Ω → Q) (t : ℝ) (q : Q) : ℝ :=
  P.real {ω | qProc t ω = q}

@[simp]
theorem shsStateProb_def {Ω Q : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (qProc : ℝ → Ω → Q) (t : ℝ) (q : Q) :
    shsStateProb P qProc t q = P.real {ω | qProc t ω = q} := by
  unfold shsStateProb; rfl

theorem shsStateProb_nonneg {Ω Q : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (qProc : ℝ → Ω → Q) (t : ℝ) (q : Q) :
    0 ≤ shsStateProb P qProc t q :=
  measureReal_nonneg

/-- On a probability space, the discrete-state probabilities `\pi_q(t) = P[q(t) = q]` sum to `1`
across `q \in \mathcal{Q}`. -/
theorem sum_shsStateProb_eq_one {Ω Q : Type*} [MeasurableSpace Ω] [Fintype Q]
    (P : Measure Ω) [IsProbabilityMeasure P] {qProc : ℝ → Ω → Q} {t : ℝ}
    (hmeas : ∀ q : Q, MeasurableSet {ω | qProc t ω = q}) :
    ∑ q : Q, shsStateProb P qProc t q = 1 := by
  classical
  unfold shsStateProb
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset Q))
      (fun q : Q ↦ {ω : Ω | qProc t ω = q}) := by
    intro q₁ _ q₂ _ hne
    exact Set.disjoint_left.mpr fun ω h1 h2 ↦
      hne ((Set.mem_ofPred.mp h1).symm.trans (Set.mem_ofPred.mp h2))
  rw [← measureReal_biUnion_finset hdisj (fun q _ ↦ hmeas q)]
  have hunion : (⋃ q ∈ (Finset.univ : Finset Q), {ω | qProc t ω = q}) = Set.univ := by
    ext ω; simp
  rw [hunion, probReal_univ]

/-- State-age correlation `\mathbf{v}_{\hat{q}}(t)_i = \mathbb{E}[x_i(t)\delta_{\hat{q}, q(t)}]`
between the continuous age vector `x(t)` and discrete state indicator `\delta_{\hat{q}, q(t)}` on
`(\Omega, P)`. -/
noncomputable def shsStateAgeCorr {n : ℕ} {Ω Q : Type*} [MeasurableSpace Ω] [DecidableEq Q]
    (P : Measure Ω) (qProc : ℝ → Ω → Q) (xProc : ℝ → Ω → Fin (n + 1) → ℝ)
    (t : ℝ) (q : Q) (i : Fin (n + 1)) : ℝ :=
  ∫ ω, (if qProc t ω = q then xProc t ω i else 0) ∂P

@[simp]
theorem shsStateAgeCorr_def {n : ℕ} {Ω Q : Type*} [MeasurableSpace Ω] [DecidableEq Q]
    (P : Measure Ω) (qProc : ℝ → Ω → Q) (xProc : ℝ → Ω → Fin (n + 1) → ℝ)
    (t : ℝ) (q : Q) (i : Fin (n + 1)) :
    shsStateAgeCorr P qProc xProc t q i =
      ∫ ω, (if qProc t ω = q then xProc t ω i else 0) ∂P := by
  unfold shsStateAgeCorr; rfl

theorem shsStateAgeCorr_nonneg {n : ℕ} {Ω Q : Type*} [MeasurableSpace Ω] [DecidableEq Q]
    (P : Measure Ω) (qProc : ℝ → Ω → Q) {xProc : ℝ → Ω → Fin (n + 1) → ℝ}
    {t : ℝ} {i : Fin (n + 1)} (hx : ∀ ω, 0 ≤ xProc t ω i) (q : Q) :
    0 ≤ shsStateAgeCorr P qProc xProc t q i :=
  integral_nonneg fun ω ↦ by split_ifs <;> [exact hx ω; exact le_rfl]

private theorem integrable_and_integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (s : Finset ι) {g : ι → Ω → ℝ}
    (hg : ∀ i ∈ s, Integrable (g i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) P ∧
      (∫ ω, (∑ i ∈ s, g i ω) ∂P) = ∑ i ∈ s, ∫ ω, g i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hj_int := hg j (Finset.mem_insert_self j s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hj]
    exact ⟨hj_int.add hs_int, (integral_add hj_int hs_int).trans (congrArg _ hs_eq)⟩

/-- Total-expectation decomposition of the expected monitor age:
`\mathbb{E}[x_0(t)] = \sum_{q \in \mathcal{Q}} v_{q, 0}(t)`. -/
theorem integral_monitor_age_eq_sum_shsStateAgeCorr {n : ℕ} {Ω Q : Type*}
    [MeasurableSpace Ω] [Fintype Q] [DecidableEq Q]
    (P : Measure Ω) {qProc : ℝ → Ω → Q} {xProc : ℝ → Ω → Fin (n + 1) → ℝ} {t : ℝ}
    (hmeas : ∀ q : Q, MeasurableSet {ω | qProc t ω = q})
    (hint : Integrable (fun ω ↦ xProc t ω 0) P) :
    (∫ ω, xProc t ω 0 ∂P) = ∑ q : Q, shsStateAgeCorr P qProc xProc t q 0 := by
  have hpart : (fun ω : Ω ↦ xProc t ω 0) =
      fun ω : Ω ↦ ∑ q : Q, (if qProc t ω = q then xProc t ω 0 else 0) := by
    ext ω; simp
  have hint_q : ∀ q ∈ (Finset.univ : Finset Q),
      Integrable (fun ω ↦ if qProc t ω = q then xProc t ω 0 else 0) P := by
    intro q _
    have heq : (fun ω ↦ if qProc t ω = q then xProc t ω 0 else 0) =
        Set.indicator {ω | qProc t ω = q} (fun ω ↦ xProc t ω 0) := by
      ext ω; simp [Set.indicator]
    rw [heq]
    exact hint.indicator (hmeas q)
  rw [hpart]
  exact (integrable_and_integral_sum_finset P Finset.univ hint_q).2

/-! ### Stochastic Hybrid Systems (SHS) and Yates's Lemma -/

/-- A linear Stochastic Hybrid System (SHS) for an `n`-server status updating network with
discrete Markov state space `Q`, transition index type `L`, and `(n + 1)`-dimensional continuous
age state `\mathbf{x}(t) = (x_0(t), x_1(t), \dots, x_n(t)) \in \mathbb{R}^{n+1}`. Each directed
transition `l : L` leads from discrete state `src l` (`q_l`) to `dst l` (`q'_l`) at exponential
rate `rate l` (`\lambda(l)`) and resets the continuous age state via the linear map
`\mathbf{x}' = \mathbf{x} A_l`. Within discrete state `q : Q`, the continuous state evolves at
constant slope `\frac{\partial \mathbf{x}(t)}{\partial t} = \mathbf{b}_q`. -/
structure SHS (n : ℕ) (Q L : Type*) where
  /-- Source discrete state `q_l` of transition `l`. -/
  src : L → Q
  /-- Destination discrete state `q'_l` of transition `l`. -/
  dst : L → Q
  /-- Exponential transition rate `\lambda(l)` of transition `l`. -/
  rate : L → ℝ
  /-- Continuous-state linear reset matrix `A_l \in \mathbb{R}^{(n+1)\times(n+1)}`, acting on row
  vectors via `\mathbf{x}' = \mathbf{x} A_l` (`Matrix.vecMul x (A l)`). -/
  A : L → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ
  /-- Differential growth-rate vector `\mathbf{b}_q \in \mathbb{R}^{n+1}` in discrete state `q`. -/
  b : Q → Fin (n + 1) → ℝ

namespace SHS

variable {n : ℕ} {Q L : Type*}

/-- The set `L'_q` of incoming transitions into discrete state `q` (`q'_l = q`). -/
def incoming [Fintype L] [DecidableEq Q] (S : SHS n Q L) (q : Q) : Finset L :=
  Finset.univ.filter (fun l ↦ S.dst l = q)

/-- The set `L_q` of outgoing transitions from discrete state `q` (`q_l = q`). -/
def outgoing [Fintype L] [DecidableEq Q] (S : SHS n Q L) (q : Q) : Finset L :=
  Finset.univ.filter (fun l ↦ S.src l = q)

@[simp]
theorem mem_incoming [Fintype L] [DecidableEq Q] (S : SHS n Q L) (q : Q) (l : L) :
    l ∈ S.incoming q ↔ S.dst l = q := by simp [incoming]

@[simp]
theorem mem_outgoing [Fintype L] [DecidableEq Q] (S : SHS n Q L) (q : Q) (l : L) :
    l ∈ S.outgoing q ↔ S.src l = q := by simp [outgoing]

@[simp]
theorem incoming_eq_univ_of_subsingleton [Fintype L] [DecidableEq Q] [Subsingleton Q]
    (S : SHS n Q L) (q : Q) :
    S.incoming q = Finset.univ := by ext l; simp [Subsingleton.elim (S.dst l) q]

@[simp]
theorem outgoing_eq_univ_of_subsingleton [Fintype L] [DecidableEq Q] [Subsingleton Q]
    (S : SHS n Q L) (q : Q) :
    S.outgoing q = Finset.univ := by ext l; simp [Subsingleton.elim (S.src l) q]

/-- A probability vector `\pi : Q \to \mathbb{R}` is a stationary distribution of the discrete
Markov chain of `S` if `\pi_q \ge 0` for all `q`, `\sum_{q \in \mathcal{Q}} \pi_q = 1`, and the
global balance equation `\pi_q \sum_{l \in L_q} \lambda(l) = \sum_{l \in L'_q} \lambda(l)\pi_{q_l}`
holds for every `q \in \mathcal{Q}`. -/
def IsStationaryDist [Fintype Q] [Fintype L] [DecidableEq Q]
    (S : SHS n Q L) (π : Q → ℝ) : Prop :=
  (∀ q, 0 ≤ π q) ∧
  (∑ q : Q, π q = 1) ∧
  (∀ q, π q * (∑ l ∈ S.outgoing q, S.rate l) = ∑ l ∈ S.incoming q, S.rate l * π (S.src l))

@[simp]
theorem isStationaryDist_def [Fintype Q] [Fintype L] [DecidableEq Q]
    (S : SHS n Q L) (π : Q → ℝ) :
    S.IsStationaryDist π ↔
      (∀ q, 0 ≤ π q) ∧
      (∑ q : Q, π q = 1) ∧
      (∀ q, π q * (∑ l ∈ S.outgoing q, S.rate l) = ∑ l ∈ S.incoming q, S.rate l * π (S.src l)) :=
  Iff.rfl

/-- Self-loop transitions (`q_l = q'_l = q`) contribute identically to both sides of the Markov
chain balance equation, so stationarity implies equality of non-self-loop outgoing and incoming
probability fluxes. -/
theorem isStationaryDist_nonLoop_balance [Fintype Q] [Fintype L] [DecidableEq Q]
    {S : SHS n Q L} {π : Q → ℝ} (hπ : S.IsStationaryDist π) (q : Q) :
    π q * (∑ l ∈ (S.outgoing q).filter (fun l ↦ S.dst l ≠ q), S.rate l) =
      ∑ l ∈ (S.incoming q).filter (fun l ↦ S.src l ≠ q), S.rate l * π (S.src l) := by
  have hbal := hπ.2.2 q
  have hout :
      ∑ l ∈ S.outgoing q, S.rate l =
        (∑ l ∈ (S.outgoing q).filter (fun l ↦ S.dst l = q), S.rate l) +
        (∑ l ∈ (S.outgoing q).filter (fun l ↦ S.dst l ≠ q), S.rate l) := by
    simpa using
      (Finset.sum_filter_add_sum_filter_not (S.outgoing q) (fun l ↦ S.dst l = q) S.rate).symm
  have hin :
      ∑ l ∈ S.incoming q, S.rate l * π (S.src l) =
        (∑ l ∈ (S.incoming q).filter (fun l ↦ S.src l = q), S.rate l * π (S.src l)) +
        (∑ l ∈ (S.incoming q).filter (fun l ↦ S.src l ≠ q), S.rate l * π (S.src l)) := by
    simpa using
      (Finset.sum_filter_add_sum_filter_not (S.incoming q) (fun l ↦ S.src l = q)
        (fun l ↦ S.rate l * π (S.src l))).symm
  have hfilter_eq :
      (S.outgoing q).filter (fun l ↦ S.dst l = q) =
        (S.incoming q).filter (fun l ↦ S.src l = q) := by ext l; simp [and_comm]
  have hloop :
      π q * (∑ l ∈ (S.outgoing q).filter (fun l ↦ S.dst l = q), S.rate l) =
        ∑ l ∈ (S.incoming q).filter (fun l ↦ S.src l = q), S.rate l * π (S.src l) := by
    rw [hfilter_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [(Finset.mem_filter.mp hl).2, mul_comm]
  rw [hout, mul_add, hin, hloop] at hbal
  linarith

/-- On a single-state discrete space `Unit`, the constant distribution `\pi_0 = 1` is always a
stationary distribution of any SHS. -/
theorem isStationaryDist_unit [Fintype L] (S : SHS n Unit L) :
    S.IsStationaryDist (fun _ : Unit ↦ (1 : ℝ)) :=
  ⟨fun _ ↦ zero_le_one, by simp, fun _ ↦ by simp⟩

/-- Yates's SHS steady-state correlation balance equation:
`\mathbf{v}_q \sum_{l \in L_q} \lambda(l) = \mathbf{b}_q \pi_q +
\sum_{l \in L'_q} \lambda(l) \mathbf{v}_{q_l} A_l` for all `q \in \mathcal{Q}`. -/
def IsYatesBalance [Fintype L] [DecidableEq Q]
    (S : SHS n Q L) (π : Q → ℝ) (v : Q → Fin (n + 1) → ℝ) : Prop :=
  ∀ q i,
    v q i * (∑ l ∈ S.outgoing q, S.rate l) =
      S.b q i * π q + ∑ l ∈ S.incoming q, S.rate l * Matrix.vecMul (v (S.src l)) (S.A l) i

@[simp]
theorem isYatesBalance_def [Fintype L] [DecidableEq Q]
    (S : SHS n Q L) (π : Q → ℝ) (v : Q → Fin (n + 1) → ℝ) :
    S.IsYatesBalance π v ↔
      ∀ q i,
        v q i * (∑ l ∈ S.outgoing q, S.rate l) =
          S.b q i * π q + ∑ l ∈ S.incoming q, S.rate l * Matrix.vecMul (v (S.src l)) (S.A l) i :=
  Iff.rfl

/-- A family of correlation vectors `\{\mathbf{v}_q\}_{q \in \mathcal{Q}}` is a non-negative
solution to Yates's SHS balance equations if `v_{q, i} \ge 0` for all `q, i` and `IsYatesBalance`
holds. -/
def IsYatesSolution [Fintype L] [DecidableEq Q]
    (S : SHS n Q L) (π : Q → ℝ) (v : Q → Fin (n + 1) → ℝ) : Prop :=
  (∀ q i, 0 ≤ v q i) ∧ S.IsYatesBalance π v

@[simp]
theorem isYatesSolution_def [Fintype L] [DecidableEq Q]
    (S : SHS n Q L) (π : Q → ℝ) (v : Q → Fin (n + 1) → ℝ) :
    S.IsYatesSolution π v ↔ (∀ q i, 0 ≤ v q i) ∧ S.IsYatesBalance π v :=
  Iff.rfl

/-- First-moment differential equation `\dot{\mathbf{v}}_q(t) = \mathbf{b}_q \pi_q(t) +
\sum_{l \in L'_q} \lambda(l) \mathbf{v}_{q_l}(t) A_l -
\mathbf{v}_q(t) \sum_{l \in L_q} \lambda(l)` governing the evolution of the state-age correlation
vectors `\mathbf{v}_q(t) = \mathbb{E}[\mathbf{x}(t)\delta_{q, q(t)}]` in a linear SHS. -/
def IsSHSMomentODE [Fintype L] [DecidableEq Q]
    (S : SHS n Q L) (π : ℝ → Q → ℝ) (v : ℝ → Q → Fin (n + 1) → ℝ) : Prop :=
  ∀ t q i,
    HasDerivAt (fun s ↦ v s q i)
      (S.b q i * π t q +
        (∑ l ∈ S.incoming q, S.rate l * Matrix.vecMul (v t (S.src l)) (S.A l) i) -
        v t q i * (∑ l ∈ S.outgoing q, S.rate l))
      t

/-- A time-invariant pair `(\pi, \mathbf{v})` is a stationary equilibrium of the SHS first-moment
differential equation if and only if it satisfies Yates's algebraic balance equation. -/
theorem isYatesBalance_iff_isSHSMomentODE_const [Fintype L] [DecidableEq Q]
    (S : SHS n Q L) (π : Q → ℝ) (v : Q → Fin (n + 1) → ℝ) :
    S.IsYatesBalance π v ↔ S.IsSHSMomentODE (fun _ ↦ π) (fun _ ↦ v) := by
  constructor
  · intro h t q i
    have hzero :
        S.b q i * π q +
          (∑ l ∈ S.incoming q, S.rate l * Matrix.vecMul (v (S.src l)) (S.A l) i) -
          v q i * (∑ l ∈ S.outgoing q, S.rate l) = 0 := by linarith [h q i]
    rw [hzero]
    exact hasDerivAt_const t (v q i)
  · intro h q i
    have heq := (h 0 q i).unique (hasDerivAt_const (0 : ℝ) (v q i))
    linarith

end SHS

/-- The average Age of Information at the monitor (`0`-th coordinate of the continuous state) given
by Yates's SHS formula `\Delta = \sum_{q \in \mathcal{Q}} v_{q, 0}`. -/
def shsAverageAoI {n : ℕ} {Q : Type*} [Fintype Q] (v : Q → Fin (n + 1) → ℝ) : ℝ :=
  ∑ q : Q, v q 0

@[simp]
theorem shsAverageAoI_def {n : ℕ} {Q : Type*} [Fintype Q] (v : Q → Fin (n + 1) → ℝ) :
    shsAverageAoI v = ∑ q : Q, v q 0 := by
  unfold shsAverageAoI; rfl

theorem shsAverageAoI_unit {n : ℕ} (v : Unit → Fin (n + 1) → ℝ) :
    shsAverageAoI v = v () 0 := by simp [shsAverageAoI]

theorem shsAverageAoI_nonneg {n : ℕ} {Q L : Type*} [Fintype Q] [Fintype L] [DecidableEq Q]
    {S : SHS n Q L} {π : Q → ℝ} {v : Q → Fin (n + 1) → ℝ}
    (hv : S.IsYatesSolution π v) :
    0 ≤ shsAverageAoI v :=
  Finset.sum_nonneg fun q _ ↦ hv.1 q 0

/-- Total-expectation identity in `shsAverageAoI` form:
`\mathbb{E}[x_0(t)] = \mathrm{shsAverageAoI}(\mathbf{v}(t))`. -/
theorem integral_monitor_age_eq_shsAverageAoI {n : ℕ} {Ω Q : Type*}
    [MeasurableSpace Ω] [Fintype Q] [DecidableEq Q]
    (P : Measure Ω) {qProc : ℝ → Ω → Q} {xProc : ℝ → Ω → Fin (n + 1) → ℝ} {t : ℝ}
    (hmeas : ∀ q : Q, MeasurableSet {ω | qProc t ω = q})
    (hint : Integrable (fun ω ↦ xProc t ω 0) P) :
    (∫ ω, xProc t ω 0 ∂P) = shsAverageAoI (shsStateAgeCorr P qProc xProc t) :=
  integral_monitor_age_eq_sum_shsStateAgeCorr P hmeas hint

namespace SHS

variable {n : ℕ} {Q L : Type*}

private theorem tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (a i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem barrier_lt_of_deriv_le {ι : Type*} [Finite ι]
    {g g' f : ℝ → ι → ℝ} {γ ε t₀ M₀ : ℝ}
    (hγ : 0 < γ) (hε : 0 < ε) (hM₀_nn : 0 ≤ M₀) (hM₀ : ∀ p, g t₀ p ≤ M₀)
    (hg_deriv : ∀ t p, HasDerivAt (fun s ↦ g s p) (g' t p) t)
    (hbar : ∀ t p (φ : ℝ), 0 < φ → (∀ κ, g t κ ≤ φ) → g t p = φ → g' t p ≤ |f t p| - γ * φ)
    (hf_small : ∀ t, t₀ ≤ t → ∀ p, |f t p| ≤ γ * ε / 4) :
    ∀ t, t₀ ≤ t → ∀ p, g t p < ε / 2 + (M₀ + 1) * Real.exp (-(γ / 2) * (t - t₀)) := by
  let φ : ℝ → ℝ := fun t ↦ ε / 2 + (M₀ + 1) * Real.exp (-(γ / 2) * (t - t₀))
  let φ' : ℝ → ℝ := fun t ↦ -(γ / 2) * (M₀ + 1) * Real.exp (-(γ / 2) * (t - t₀))
  have hφ_deriv : ∀ t, HasDerivAt φ (φ' t) t := fun t ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (-(γ / 2) * (s - t₀)))
        (Real.exp (-(γ / 2) * (t - t₀)) * (-(γ / 2) * 1)) t :=
      (((hasDerivAt_id' t).sub_const t₀).const_mul (-(γ / 2))).exp
    simpa only [φ, φ'] using
      ((hexp.const_mul (M₀ + 1)).const_add (ε / 2)).congr_deriv (by ring)
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun t ↦ (hφ_deriv t).continuousAt
  have hg_cont : ∀ p, Continuous (fun s ↦ g s p) := fun p ↦
    continuous_iff_continuousAt.mpr fun t ↦ (hg_deriv t p).continuousAt
  have hinit : ∀ p, g t₀ p < φ t₀ := fun p ↦ by
    have hp := hM₀ p; simp only [φ, sub_self, mul_zero, Real.exp_zero, mul_one]; linarith
  by_contra hnot; push Not at hnot
  obtain ⟨T, hT, p₀, hgp₀⟩ := hnot
  let Bad : Set ℝ := Set.Icc t₀ T ∩ ⋃ p : ι, {s : ℝ | φ s ≤ g s p}
  have hBad_closed : IsClosed Bad :=
    isClosed_Icc.inter (isClosed_iUnion_of_finite fun p ↦ isClosed_le hφ_cont (hg_cont p))
  have hBad_bdd : BddBelow Bad := ⟨t₀, fun s hs ↦ hs.1.1⟩
  let tStar : ℝ := sInf Bad
  have htStar_mem : tStar ∈ Bad :=
    hBad_closed.csInf_mem ⟨T, ⟨hT, le_rfl⟩, Set.mem_iUnion.mpr ⟨p₀, hgp₀⟩⟩ hBad_bdd
  obtain ⟨⟨ht₀_le, htStar_le⟩, hmem_u⟩ := htStar_mem
  obtain ⟨pStar, hpStar_ge⟩ := Set.mem_iUnion.mp hmem_u
  have ht₀_lt : t₀ < tStar := lt_of_le_of_ne ht₀_le fun heq ↦
    not_lt_of_ge hpStar_ge (heq ▸ hinit pStar)
  have hbefore : ∀ s, t₀ ≤ s → s < tStar → ∀ κ, g s κ < φ s := fun s hs₀ hs₁ κ ↦ by
    by_contra hge
    exact not_le_of_gt hs₁ (csInf_le hBad_bdd
      ⟨⟨hs₀, le_trans (le_of_lt hs₁) htStar_le⟩, Set.mem_iUnion.mpr ⟨κ, not_lt.mp hge⟩⟩)
  let δ : ℝ := tStar - t₀
  have hδ : 0 < δ := sub_pos.mpr ht₀_lt
  let uSeq : ℕ → ℝ := fun k ↦ -(δ / ((k : ℝ) + 2))
  have hu_lim : Tendsto uSeq atTop (nhds 0) := by
    have hden : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
    simpa [uSeq] using ((tendsto_const_nhds (x := δ)).div_atTop hden).neg
  have hu_neg : ∀ k : ℕ, uSeq k < 0 := fun k ↦ neg_lt_zero.mpr (div_pos hδ (by positivity))
  have hu_gt : ∀ k : ℕ, t₀ ≤ tStar + uSeq k := fun k ↦ by
    have hlt : δ / ((k : ℝ) + 2) ≤ δ :=
      div_le_self (le_of_lt hδ) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    dsimp [uSeq, δ] at hlt ⊢; linarith
  have hle_all : ∀ κ, g tStar κ ≤ φ tStar := fun κ ↦ by
    have ht_lim : Tendsto (fun k : ℕ ↦ tStar + uSeq k) atTop (nhds tStar) := by
      simpa using hu_lim.const_add tStar
    have hdiff_cont : Continuous (fun s ↦ g s κ - φ s) := (hg_cont κ).sub hφ_cont
    have hseq_lim : Tendsto (fun k : ℕ ↦ g (tStar + uSeq k) κ - φ (tStar + uSeq k))
        atTop (nhds (g tStar κ - φ tStar)) := hdiff_cont.continuousAt.tendsto.comp ht_lim
    have hseq_le : ∀ k : ℕ, g (tStar + uSeq k) κ - φ (tStar + uSeq k) ≤ 0 := fun k ↦
      sub_nonpos.mpr (le_of_lt (hbefore (tStar + uSeq k) (hu_gt k) (by linarith [hu_neg k]) κ))
    linarith [le_of_tendsto hseq_lim (Filter.Eventually.of_forall hseq_le)]
  have hpStar_eq : g tStar pStar = φ tStar := le_antisymm (hle_all pStar) hpStar_ge
  have hderiv_nonneg : 0 ≤ g' tStar pStar - φ' tStar := by
    have hd : HasDerivAt (fun s ↦ g s pStar - φ s) (g' tStar pStar - φ' tStar) tStar :=
      (hg_deriv tStar pStar).sub (hφ_deriv tStar)
    have hu_nhds : Tendsto uSeq atTop (nhdsWithin 0 {0}ᶜ) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Filter.Eventually.of_forall fun k ↦ ne_of_lt (hu_neg k)⟩
    refine ge_of_tendsto (hd.tendsto_slope_zero.comp hu_nhds)
      (Filter.Eventually.of_forall fun k ↦ ?_)
    simp only [hpStar_eq, sub_self, sub_zero, smul_eq_mul]
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (le_of_lt (hu_neg k)))
      (sub_nonpos.mpr
        (le_of_lt (hbefore (tStar + uSeq k) (hu_gt k) (by linarith [hu_neg k]) pStar)))
  let E : ℝ := (M₀ + 1) * Real.exp (-(γ / 2) * (tStar - t₀))
  have hE_pos : 0 < E := mul_pos (by linarith) (Real.exp_pos _)
  have hφ_pos : 0 < φ tStar := by change 0 < ε / 2 + E; linarith
  have hg'_le := hbar tStar pStar (φ tStar) hφ_pos hle_all hpStar_eq
  have hf_le := hf_small tStar ht₀_le pStar
  have hφ_eq : φ tStar = ε / 2 + E := rfl
  have hφ'_eq : φ' tStar = -(γ / 2) * E := by dsimp [φ', E]; ring
  rw [hφ_eq] at hg'_le; rw [hφ'_eq] at hderiv_nonneg
  nlinarith

/-- Forward convergence of the SHS first-moment differential equation: in a finite-state linear
SHS with non-negative transition rates `S.rate l \ge 0`, entrywise non-negative reset matrices
`S.A l r c \ge 0`, and strictly positive steady-state drift forcing `S.b q i * \pi_\infty(q) > 0`,
if `\mathbf{v}_{\mathrm{bar}}` is a non-negative solution to Yates's steady-state correlation
balance equations for `\pi_\infty`, then every component of `\mathbf{v}_{\mathrm{bar}}` is strictly
positive and any moment trajectory `(\pi(t), \mathbf{v}(t))` satisfying `S.IsSHSMomentODE \pi
\mathbf{v}` with `\pi(t) \to \pi_\infty` satisfies `\mathbf{v}_q(t) \to \mathbf{v}_{\mathrm{bar},
q}` as `t \to \infty`. -/
theorem tendsto_of_isYatesSolution [Finite Q] [Fintype L] [DecidableEq Q]
    (S : SHS n Q L) {π : ℝ → Q → ℝ} {v : ℝ → Q → Fin (n + 1) → ℝ}
    {π_inf : Q → ℝ} {v_bar : Q → Fin (n + 1) → ℝ}
    (hrate : ∀ l, 0 ≤ S.rate l)
    (hA : ∀ l r c, 0 ≤ S.A l r c)
    (hbπ : ∀ q i, 0 < S.b q i * π_inf q)
    (hv_sol : S.IsYatesSolution π_inf v_bar)
    (hODE : S.IsSHSMomentODE π v)
    (hπ_lim : ∀ q, Tendsto (fun t ↦ π t q) atTop (nhds (π_inf q))) :
    (∀ q i, 0 < v_bar q i) ∧
    (∀ q i, Tendsto (fun t ↦ v t q i) atTop (nhds (v_bar q i))) := by
  let _ : Fintype Q := Fintype.ofFinite Q
  have hv_pos : ∀ q i, 0 < v_bar q i := fun q i ↦ by
    have hbal := hv_sol.2 q i
    have hin_nn : 0 ≤ ∑ l ∈ S.incoming q, S.rate l * Matrix.vecMul (v_bar (S.src l)) (S.A l) i := by
      simp only [Matrix.vecMul, dotProduct]
      exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hrate l)
        (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hv_sol.1 (S.src l) r) (hA l r i))
    have hprod_pos : 0 < v_bar q i * ∑ l ∈ S.outgoing q, S.rate l := by linarith [hbπ q i]
    by_contra hle
    have hv0 : v_bar q i = 0 := le_antisymm (not_lt.mp hle) (hv_sol.1 q i)
    rw [hv0, zero_mul] at hprod_pos
    exact lt_irrefl 0 hprod_pos
  refine ⟨hv_pos, ?_⟩
  rcases isEmpty_or_nonempty Q with hEmpty | hNonempty
  · exact fun q ↦ isEmptyElim q
  · let ι := Q × Fin (n + 1)
    let z : ℝ → ι → ℝ := fun t p ↦ (v t p.1 p.2 - v_bar p.1 p.2) / v_bar p.1 p.2
    let z' : ℝ → ι → ℝ := fun t p ↦
      (S.b p.1 p.2 * π t p.1 +
        (∑ l ∈ S.incoming p.1, S.rate l * Matrix.vecMul (v t (S.src l)) (S.A l) p.2) -
        v t p.1 p.2 * (∑ l ∈ S.outgoing p.1, S.rate l)) / v_bar p.1 p.2
    let f : ℝ → ι → ℝ := fun t p ↦ S.b p.1 p.2 * (π t p.1 - π_inf p.1) / v_bar p.1 p.2
    let γ_p : ι → ℝ := fun p ↦ S.b p.1 p.2 * π_inf p.1 / v_bar p.1 p.2
    have hγ_p_pos : ∀ p : ι, 0 < γ_p p := fun p ↦ div_pos (hbπ p.1 p.2) (hv_pos p.1 p.2)
    let γ : ℝ := Finset.univ.inf' Finset.univ_nonempty γ_p
    have hγ_pos : 0 < γ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ hγ_p_pos p
    have hγ_le : ∀ p : ι, γ ≤ γ_p p := fun p ↦ Finset.inf'_le γ_p (Finset.mem_univ p)
    have hz_deriv : ∀ t p, HasDerivAt (fun s ↦ z s p) (z' t p) t := fun t p ↦
      ((hODE t p.1 p.2).sub_const (v_bar p.1 p.2)).div_const (v_bar p.1 p.2)
    have hv_decomp : ∀ t q r, v t q r = v_bar q r * (1 + z t (q, r)) := fun t q r ↦ by
      have hne : v_bar q r ≠ 0 := ne_of_gt (hv_pos q r)
      dsimp [z]; field_simp [hne]; ring
    have hbar_pos : ∀ t p (φ : ℝ), 0 < φ → (∀ κ, z t κ ≤ φ) → z t p = φ →
        z' t p ≤ |f t p| - γ * φ := by
      intro t p φ hφ hle hzp
      have hin_le : ∑ l ∈ S.incoming p.1, S.rate l * Matrix.vecMul (v t (S.src l)) (S.A l) p.2 ≤
          (1 + φ) * ∑ l ∈ S.incoming p.1,
            S.rate l * Matrix.vecMul (v_bar (S.src l)) (S.A l) p.2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l _ ↦ ?_
        rw [← mul_assoc, mul_comm (1 + φ), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (hrate l)
        simp only [Matrix.vecMul, dotProduct, Finset.mul_sum]; refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [hv_decomp t (S.src l) r]
        have hzr : 1 + z t (S.src l, r) ≤ 1 + φ := by linarith [hle (S.src l, r)]
        calc
          v_bar (S.src l) r * (1 + z t (S.src l, r)) * S.A l r p.2
            ≤ v_bar (S.src l) r * (1 + φ) * S.A l r p.2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hzr (hv_sol.1 (S.src l) r)) (hA l r p.2)
          _ = (1 + φ) * (v_bar (S.src l) r * S.A l r p.2) := by ring
      have hbal := hv_sol.2 p.1 p.2
      have hvt_eq : v t p.1 p.2 = v_bar p.1 p.2 * (1 + φ) := by rw [hv_decomp t p.1 p.2, hzp]
      have hnum_le : S.b p.1 p.2 * π t p.1 +
            (∑ l ∈ S.incoming p.1, S.rate l * Matrix.vecMul (v t (S.src l)) (S.A l) p.2) -
            v t p.1 p.2 * (∑ l ∈ S.outgoing p.1, S.rate l) ≤
          S.b p.1 p.2 * (π t p.1 - π_inf p.1) - (S.b p.1 p.2 * π_inf p.1) * φ := by
        rw [hvt_eq]; nlinarith
      have hdiv_le := div_le_div_of_nonneg_right hnum_le (le_of_lt (hv_pos p.1 p.2))
      have hsplit : (S.b p.1 p.2 * (π t p.1 - π_inf p.1) - (S.b p.1 p.2 * π_inf p.1) * φ) /
          v_bar p.1 p.2 = f t p - γ_p p * φ := by dsimp [f, γ_p]; ring
      rw [hsplit] at hdiv_le
      have hγφ : γ * φ ≤ γ_p p * φ := mul_le_mul_of_nonneg_right (hγ_le p) (le_of_lt hφ)
      dsimp [z']; linarith [le_abs_self (f t p)]
    have hbar_neg : ∀ t p (φ : ℝ), 0 < φ → (∀ κ, -z t κ ≤ φ) → -z t p = φ →
        -z' t p ≤ |f t p| - γ * φ := by
      intro t p φ hφ hle hzp
      have hin_ge : (1 - φ) * ∑ l ∈ S.incoming p.1,
            S.rate l * Matrix.vecMul (v_bar (S.src l)) (S.A l) p.2 ≤
          ∑ l ∈ S.incoming p.1, S.rate l * Matrix.vecMul (v t (S.src l)) (S.A l) p.2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l _ ↦ ?_
        rw [← mul_assoc, mul_comm (1 - φ), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (hrate l)
        simp only [Matrix.vecMul, dotProduct, Finset.mul_sum]; refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [hv_decomp t (S.src l) r]
        have hzr : 1 - φ ≤ 1 + z t (S.src l, r) := by linarith [hle (S.src l, r)]
        calc
          (1 - φ) * (v_bar (S.src l) r * S.A l r p.2)
            = v_bar (S.src l) r * (1 - φ) * S.A l r p.2 := by ring
          _ ≤ v_bar (S.src l) r * (1 + z t (S.src l, r)) * S.A l r p.2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hzr (hv_sol.1 (S.src l) r)) (hA l r p.2)
      have hbal := hv_sol.2 p.1 p.2
      have hvt_eq : v t p.1 p.2 = v_bar p.1 p.2 * (1 - φ) := by
        rw [hv_decomp t p.1 p.2, show z t p = -φ by linarith]; ring
      have hnum_le : -(S.b p.1 p.2 * π t p.1 +
            (∑ l ∈ S.incoming p.1, S.rate l * Matrix.vecMul (v t (S.src l)) (S.A l) p.2) -
            v t p.1 p.2 * (∑ l ∈ S.outgoing p.1, S.rate l)) ≤
          -S.b p.1 p.2 * (π t p.1 - π_inf p.1) - (S.b p.1 p.2 * π_inf p.1) * φ := by
        rw [hvt_eq]; nlinarith
      have hdiv_le := div_le_div_of_nonneg_right hnum_le (le_of_lt (hv_pos p.1 p.2))
      have hsplit : (-S.b p.1 p.2 * (π t p.1 - π_inf p.1) - (S.b p.1 p.2 * π_inf p.1) * φ) /
          v_bar p.1 p.2 = -f t p - γ_p p * φ := by dsimp [f, γ_p]; ring
      rw [hsplit] at hdiv_le
      have hγφ : γ * φ ≤ γ_p p * φ := mul_le_mul_of_nonneg_right (hγ_le p) (le_of_lt hφ)
      have hneg_div : -z' t p = -(S.b p.1 p.2 * π t p.1 +
            (∑ l ∈ S.incoming p.1, S.rate l * Matrix.vecMul (v t (S.src l)) (S.A l) p.2) -
            v t p.1 p.2 * (∑ l ∈ S.outgoing p.1, S.rate l)) / v_bar p.1 p.2 := by dsimp [z']; ring
      rw [hneg_div]; linarith [neg_le_abs (f t p)]
    have hf_lim : ∀ p : ι, Tendsto (fun t ↦ f t p) atTop (nhds 0) := fun p ↦ by
      have hsub : Tendsto (fun t ↦ π t p.1 - π_inf p.1) atTop (nhds 0) := by
        simpa using (hπ_lim p.1).sub_const (π_inf p.1)
      simpa [f] using (hsub.const_mul (S.b p.1 p.2)).div_const (v_bar p.1 p.2)
    have hz_lim : ∀ p : ι, Tendsto (fun t ↦ z t p) atTop (nhds 0) := fun p₀ ↦ by
      rw [Metric.tendsto_atTop]; intro ε hε
      have hγε4 : 0 < γ * ε / 4 := by positivity
      have hev_f : ∀ᶠ t in atTop, ∀ p : ι, |f t p| ≤ γ * ε / 4 :=
        Filter.eventually_all.mpr fun p ↦ by
          have habs : Tendsto (fun t ↦ |f t p|) atTop (nhds 0) := by simpa using (hf_lim p).abs
          filter_upwards [habs.eventually (gt_mem_nhds hγε4)] with t ht using le_of_lt ht
      obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp hev_f
      let M₀ : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty fun p ↦ |z t₀ p|)
      have hM₀_nn : 0 ≤ M₀ := le_max_left _ _
      have hM₀_abs : ∀ p : ι, |z t₀ p| ≤ M₀ := fun p ↦
        le_trans (Finset.le_sup' (fun κ ↦ |z t₀ κ|) (Finset.mem_univ p)) (le_max_right _ _)
      have hup := barrier_lt_of_deriv_le hγ_pos hε hM₀_nn
        (fun p ↦ le_trans (le_abs_self _) (hM₀_abs p)) hz_deriv hbar_pos ht₀
      have hdn := barrier_lt_of_deriv_le (g := fun t p ↦ -z t p) (g' := fun t p ↦ -z' t p)
        hγ_pos hε hM₀_nn (fun p ↦ le_trans (neg_le_abs _) (hM₀_abs p))
        (fun t p ↦ (hz_deriv t p).neg) hbar_neg ht₀
      have hφ_lim : Tendsto
          (fun t ↦ ε / 2 + (M₀ + 1) * Real.exp (-(γ / 2) * (t - t₀))) atTop (nhds (ε / 2)) := by
        have hlin : Tendsto (fun t ↦ (t - t₀) * (-(γ / 2))) atTop atBot :=
          (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id).atTop_mul_const_of_neg
            (by linarith)
        have hexp_lim : Tendsto (fun t ↦ Real.exp (-(γ / 2) * (t - t₀))) atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp (hlin.congr fun t ↦ by ring)
        simpa using (hexp_lim.const_mul (M₀ + 1)).const_add (ε / 2)
      obtain ⟨t₁, ht₁⟩ := Filter.eventually_atTop.mp
        (hφ_lim.eventually (gt_mem_nhds (half_lt_self hε)))
      refine ⟨max t₀ t₁, fun t ht ↦ ?_⟩
      have ht0 : t₀ ≤ t := le_trans (le_max_left _ _) ht
      have ht1 : t₁ ≤ t := le_trans (le_max_right _ _) ht
      have hlt_up := hup t ht0 p₀; have hlt_dn := hdn t ht0 p₀
      have hφ_lt := ht₁ t ht1
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith, lt_trans hlt_up hφ_lt⟩
    intro q i
    have hlim := ((hz_lim (q, i)).const_mul (v_bar q i)).const_add (v_bar q i)
    simp only [mul_zero, add_zero] at hlim
    exact hlim.congr fun t ↦ by rw [hv_decomp t q i]; ring

/-- Yates's SHS average Age of Information theorem for moment trajectories: if `\pi_\infty` is a
stationary distribution of the finite-state discrete Markov chain of `S`, transition rates and
reset matrices are entrywise non-negative, `S.b q i * \pi_\infty(q) > 0` for all `q, i`, and
`\mathbf{v}_{\mathrm{bar}}` is a non-negative solution to Yates's steady-state correlation balance
equations, then for any moment trajectory `(\pi(t), \mathbf{v}(t))` satisfying
`S.IsSHSMomentODE \pi \mathbf{v}` with `\pi(t) \to \pi_\infty`, `\pi_\infty` sums to `1`,
`\mathbf{v}_{\mathrm{bar}}` is strictly positive, `\mathbf{v}_q(t) \to \mathbf{v}_{\mathrm{bar},
q}` for every `q`, and the expected monitor age trajectory `t \mapsto \sum_q v_{q, 0}(t)` has both
ensemble-average and time-average Age of Information equal to
`\mathrm{shsAverageAoI}(\mathbf{v}_{\mathrm{bar}}) = \sum_{q \in \mathcal{Q}}
v_{\mathrm{bar}, q, 0}`. -/
theorem yates_shs_average_aoi [Fintype Q] [Fintype L] [DecidableEq Q]
    (S : SHS n Q L) {π : ℝ → Q → ℝ} {v : ℝ → Q → Fin (n + 1) → ℝ}
    {π_inf : Q → ℝ} {v_bar : Q → Fin (n + 1) → ℝ}
    (hrate : ∀ l, 0 ≤ S.rate l)
    (hA : ∀ l r c, 0 ≤ S.A l r c)
    (hbπ : ∀ q i, 0 < S.b q i * π_inf q)
    (hπ_stat : S.IsStationaryDist π_inf)
    (hv_sol : S.IsYatesSolution π_inf v_bar)
    (hODE : S.IsSHSMomentODE π v)
    (hπ_lim : ∀ q, Tendsto (fun t ↦ π t q) atTop (nhds (π_inf q))) :
    (∑ q : Q, π_inf q = 1) ∧
    (∀ q i, 0 < v_bar q i) ∧
    (∀ q i, Tendsto (fun t ↦ v t q i) atTop (nhds (v_bar q i))) ∧
    HasEnsembleAverageAoI (fun t ↦ ∑ q : Q, v t q 0) (shsAverageAoI v_bar) ∧
    HasTimeAverageAoI (fun t ↦ ∑ q : Q, v t q 0) (shsAverageAoI v_bar) := by
  obtain ⟨hv_pos, hv_lim⟩ := S.tendsto_of_isYatesSolution hrate hA hbπ hv_sol hODE hπ_lim
  have hens : HasEnsembleAverageAoI (fun t ↦ ∑ q : Q, v t q 0) (shsAverageAoI v_bar) := by
    rw [hasEnsembleAverageAoI_def, shsAverageAoI_def]
    exact tendsto_sum_finset Finset.univ fun q _ ↦ hv_lim q 0
  have hcont_sum : Continuous (fun t ↦ ∑ q : Q, v t q 0) :=
    continuous_sum_finset Finset.univ fun q _ ↦
      continuous_iff_continuousAt.mpr fun t ↦ (hODE t q 0).continuousAt
  exact ⟨hπ_stat.2.1, hv_pos, hv_lim, hens,
    hasTimeAverageAoI_of_hasEnsembleAverageAoI hcont_sum hens⟩

/-- Probability-space formulation of Yates's SHS average Age of Information theorem: for a hybrid
stochastic process `(q(t), \mathbf{x}(t))` on a probability space `(\Omega, P)` in a finite-state
linear SHS with non-negative transition rates and reset matrices, strictly positive steady-state
drift forcing `S.b q i * \pi_\infty(q) > 0`, and non-negative Yates balance solution
`\mathbf{v}_{\mathrm{bar}}`, if the state probabilities `\pi_q(t) = P[q(t) = q]` and state-age
correlations `v_{q, i}(t) = \mathbb{E}[x_i(t)\delta_{q, q(t)}]` satisfy the SHS first-moment ODE
and `\pi_q(t) \to \pi_\infty(q)`, then `\pi_\infty` sums to `1`, `\mathbf{v}_{\mathrm{bar}} > 0`,
`v_{q, i}(t) \to v_{\mathrm{bar}, q, i}` for all `q, i`, and the expected monitor age
`t \mapsto \mathbb{E}[x_0(t)]` has both ensemble-average and time-average Age of Information equal
to `\mathrm{shsAverageAoI}(\mathbf{v}_{\mathrm{bar}}) = \sum_{q \in \mathcal{Q}}
v_{\mathrm{bar}, q, 0}`. -/
theorem yates_shs_average_aoi_prob {Ω : Type*} [MeasurableSpace Ω]
    [Fintype Q] [Fintype L] [DecidableEq Q]
    (S : SHS n Q L) (P : Measure Ω) [IsProbabilityMeasure P]
    {qProc : ℝ → Ω → Q} {xProc : ℝ → Ω → Fin (n + 1) → ℝ}
    {π_inf : Q → ℝ} {v_bar : Q → Fin (n + 1) → ℝ}
    (hrate : ∀ l, 0 ≤ S.rate l)
    (hA : ∀ l r c, 0 ≤ S.A l r c)
    (hbπ : ∀ q i, 0 < S.b q i * π_inf q)
    (hmeas : ∀ t q, MeasurableSet {ω | qProc t ω = q})
    (hint : ∀ t, Integrable (fun ω ↦ xProc t ω 0) P)
    (hv_sol : S.IsYatesSolution π_inf v_bar)
    (hODE : S.IsSHSMomentODE (shsStateProb P qProc) (shsStateAgeCorr P qProc xProc))
    (hπ_lim : ∀ q, Tendsto (fun t ↦ shsStateProb P qProc t q) atTop (nhds (π_inf q))) :
    (∑ q : Q, π_inf q = 1) ∧
    (∀ q i, 0 < v_bar q i) ∧
    (∀ q i, Tendsto (fun t ↦ shsStateAgeCorr P qProc xProc t q i) atTop (nhds (v_bar q i))) ∧
    HasEnsembleAverageAoI (fun t ↦ ∫ ω, xProc t ω 0 ∂P) (shsAverageAoI v_bar) ∧
    HasTimeAverageAoI (fun t ↦ ∫ ω, xProc t ω 0 ∂P) (shsAverageAoI v_bar) := by
  have hsum_one : ∑ q : Q, π_inf q = 1 := by
    have h1 := tendsto_sum_finset Finset.univ fun q _ ↦ hπ_lim q
    have h2 : (fun t ↦ ∑ q : Q, shsStateProb P qProc t q) = fun _ ↦ (1 : ℝ) :=
      funext fun t ↦ sum_shsStateProb_eq_one P (hmeas t)
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  obtain ⟨hv_pos, hv_lim⟩ := S.tendsto_of_isYatesSolution hrate hA hbπ hv_sol hODE hπ_lim
  have hens : HasEnsembleAverageAoI
      (fun t ↦ ∑ q : Q, shsStateAgeCorr P qProc xProc t q 0) (shsAverageAoI v_bar) := by
    rw [hasEnsembleAverageAoI_def, shsAverageAoI_def]
    exact tendsto_sum_finset Finset.univ fun q _ ↦ hv_lim q 0
  have hcont_sum : Continuous (fun t ↦ ∑ q : Q, shsStateAgeCorr P qProc xProc t q 0) :=
    continuous_sum_finset Finset.univ fun q _ ↦
      continuous_iff_continuousAt.mpr fun t ↦ (hODE t q 0).continuousAt
  have htime := hasTimeAverageAoI_of_hasEnsembleAverageAoI hcont_sum hens
  have hexp_eq : (fun t ↦ ∫ ω, xProc t ω 0 ∂P) =
      fun t ↦ ∑ q : Q, shsStateAgeCorr P qProc xProc t q 0 :=
    funext fun t ↦ integral_monitor_age_eq_sum_shsStateAgeCorr P (hmeas t) (hint t)
  rw [hexp_eq]
  exact ⟨hsum_one, hv_pos, hv_lim, hens, htime⟩

end SHS

/-! ### Two-Server Single-Source Reset Transition Example -/

/-- The reset matrix `A_l = \mathrm{diag}(1, 1, 0)` for the arrival transition from state `0 :
\mathrm{Fin}\ 2` (first server freshest) to state `1 : \mathrm{Fin}\ 2` (second server freshest)
upon arrival of a new update at the second server in a two-server single-source network. -/
def example1ResetMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![(1 : ℝ), 1, 0]

/-- The post-transition continuous age vector `\mathbf{x}' = (x_0, x_1, 0)` when a fresh update
arrives at the second server in a two-server single-source network. -/
def example1ResetMap (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0, x 1, 0]

@[simp]
theorem example1ResetMap_zero (x : Fin 3 → ℝ) : example1ResetMap x 0 = x 0 := by
  unfold example1ResetMap; rfl

@[simp]
theorem example1ResetMap_one (x : Fin 3 → ℝ) : example1ResetMap x 1 = x 1 := by
  unfold example1ResetMap; rfl

@[simp]
theorem example1ResetMap_two (x : Fin 3 → ℝ) : example1ResetMap x 2 = 0 := by
  unfold example1ResetMap; rfl

/-- Right-multiplying `\mathbf{x} = (x_0, x_1, x_2)` by `example1ResetMatrix` resets the second
server's age coordinate `x_2` to `0` while preserving `x_0` and `x_1`:
`(x_0, x_1, x_2) A_l = (x_0, x_1, 0)`. -/
@[simp]
theorem vecMul_example1ResetMatrix (x : Fin 3 → ℝ) :
    Matrix.vecMul x example1ResetMatrix = example1ResetMap x := by
  ext i
  fin_cases i <;>
    simp [example1ResetMatrix, example1ResetMap, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

/-- Single-transition two-server single-source SHS fragment representing the arrival transition
from state `0 : \mathrm{Fin}\ 2` to state `1 : \mathrm{Fin}\ 2` at rate `\lambda_2` with unit age
growth `\mathbf{b}_q = (1, 1, 1)` in both states. -/
def example1SHS (lam₂ : ℝ) : SHS 2 (Fin 2) Unit where
  src _ := 0
  dst _ := 1
  rate _ := lam₂
  A _ := example1ResetMatrix
  b _ _ := 1

@[simp]
theorem example1SHS_outgoing_state1 (lam₂ : ℝ) :
    (example1SHS lam₂).outgoing 0 = {()} := by ext l; simp [example1SHS]

@[simp]
theorem example1SHS_incoming_state2 (lam₂ : ℝ) :
    (example1SHS lam₂).incoming 1 = {()} := by ext l; simp [example1SHS]

end Papers.arxiv_2106_07247

end
