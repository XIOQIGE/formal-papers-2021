module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh Jalota, Dario Paccagnan, Maximilian
   Schiffer, Marco Pavone, "Online Traffic Routing: Deterministic Limits and Data-driven
   Enhancements", arXiv:2109.08706 (v1), https://arxiv.org/abs/2109.08706. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Bounds.Basic
public import Papers.arxiv_2109_08706.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Offline Parameter Learning, Quantile Rounding, and Time-Dependent Routing Policies

This module formalizes under standard Lean axioms the robust and scenario-sampled offline
parameter learning formulations, time-independent and time-dependent parametric routing classes,
quantile discrete rounding, and finite combinatorial constraint structure from Sections 4.2, 4.3,
4.4, 5.1, 5.2, and 5.3 of Devansh Jalota, Dario Paccagnan, Maximilian Schiffer, and Marco Pavone,
*Online Traffic Routing: Deterministic Limits and Data-driven Enhancements*
(`arXiv:2109.08706v1`).

## Main declarations

- `Papers.arxiv_2109_08706.IsRobustEpigraphFeasible`,
  `Papers.arxiv_2109_08706.worstCaseRatioOnSet`,
  `Papers.arxiv_2109_08706.epigraph_optimal_iff_minmax`, and
  `Papers.arxiv_2109_08706.sInf_isSampleFractionalPolicyFeasible_eq_sup'`: epigraph vs. min-max
  robust routing equivalence and `K`-sample fractional surrogate objective.
- `Papers.arxiv_2109_08706.VotMenu`, `Papers.arxiv_2109_08706.TypedInputSequence`,
  `Papers.arxiv_2109_08706.TimeIndepPolicy`, `Papers.arxiv_2109_08706.IsTimeIndepLPFeasible`,
  `Papers.arxiv_2109_08706.timeIndepOptAlpha`, and
  `Papers.arxiv_2109_08706.exists_opt_timeIndepLP`: finite value-of-time menu, time-independent
  offline LP (7a)–(7e), slack-capacity feasibility, and compact attainment.
- `Papers.arxiv_2109_08706.cumProb`, `Papers.arxiv_2109_08706.quantileRoute`,
  `Papers.arxiv_2109_08706.measureReal_quantileRoute_eq`, and
  `Papers.arxiv_2109_08706.quantileRoute_half_example`: Algorithm 2 Phase II quantile discrete
  rounding and exact marginal law under Lebesgue measure on `[0, 1]`.
- `Papers.arxiv_2109_08706.TimePartition`, `Papers.arxiv_2109_08706.TimeDepPolicy`,
  `Papers.arxiv_2109_08706.timeDepOptAlpha_le_timeIndepOptAlpha`, and
  `Papers.arxiv_2109_08706.exists_timeDepOptAlpha_lt_timeIndepOptAlpha`: piecewise-constant
  time-dependent routing policies, Remark 2 dominance, and strict improvement.
- `Papers.arxiv_2109_08706.otrConstraintProfile`,
  `Papers.arxiv_2109_08706.isTimeIndepInstanceFeasible_iff_of_otrConstraintProfile_eq`,
  `Papers.arxiv_2109_08706.bayAreaVotMenu`, and
  `Papers.arxiv_2109_08706.bayAreaTimePartition`: finite combinatorial constraint factorization
  and San Francisco Bay Area parameters.
-/

public section

open Finset

namespace Papers.arxiv_2109_08706

/-! ### Section 4.2: Epigraph vs. min-max robust formulation and `K`-sample surrogate -/

/-- Epigraph feasibility of `(A, α)` across uncertainty set `Δ`
(Equations `\label{eq:OPT-Obj-Full-Data}`–`\label{eq:OPTcon2-Full-Data}`). -/
def IsRobustEpigraphFeasible {M n : ℕ} (S : ParallelNetwork M) (Δ : Set (InputSequence n))
    (A : OnlineRoutingAlg M) (α : ℝ) : Prop :=
  (∀ I ∈ Δ, IsFeasibleAssignment S I (A.route I)) ∧ ∀ I ∈ Δ, algCost S A I ≤ α * optCost S I

theorem isRobustEpigraphFeasible_def {M n : ℕ} (S : ParallelNetwork M) (Δ : Set (InputSequence n))
    (A : OnlineRoutingAlg M) (α : ℝ) :
    IsRobustEpigraphFeasible S Δ A α =
      ((∀ I ∈ Δ, IsFeasibleAssignment S I (A.route I)) ∧
        ∀ I ∈ Δ, algCost S A I ≤ α * optCost S I) := by rfl

@[simp, grind =]
theorem isRobustEpigraphFeasible_iff {M n : ℕ} {S : ParallelNetwork M} {Δ : Set (InputSequence n)}
    {A : OnlineRoutingAlg M} {α : ℝ} :
    IsRobustEpigraphFeasible S Δ A α ↔
      (∀ I ∈ Δ, IsFeasibleAssignment S I (A.route I)) ∧
        ∀ I ∈ Δ, algCost S A I ≤ α * optCost S I := by rfl

/-- Worst-case competitive ratio of online algorithm `A` on `Δ`
(Equation `\label{eq:min-max}`). -/
noncomputable def worstCaseRatioOnSet {M n : ℕ} (S : ParallelNetwork M)
    (Δ : Set (InputSequence n)) (A : OnlineRoutingAlg M) : ℝ :=
  sSup ((fun I ↦ algCost S A I / optCost S I) '' Δ)

theorem worstCaseRatioOnSet_def {M n : ℕ} (S : ParallelNetwork M) (Δ : Set (InputSequence n))
    (A : OnlineRoutingAlg M) :
    worstCaseRatioOnSet S Δ A = sSup ((fun I ↦ algCost S A I / optCost S I) '' Δ) := by rfl

/-- Epigraph feasibility on `0 < n` implies boundedness above of single-instance cost ratios. -/
theorem IsRobustEpigraphFeasible.bddAbove_ratio {M n : ℕ} {S : ParallelNetwork M}
    {Δ : Set (InputSequence n)} {A : OnlineRoutingAlg M} {α : ℝ} (hn : 0 < n)
    (h : IsRobustEpigraphFeasible S Δ A α) :
    BddAbove ((fun I ↦ algCost S A I / optCost S I) '' Δ) := by
  rw [isRobustEpigraphFeasible_iff] at h
  refine ⟨α, ?_⟩
  rintro _ ⟨I, hI, rfl⟩
  exact (div_le_iff₀ (optCost_pos hn ((isOfflineFeasible_iff S I).mpr ⟨_, h.1 I hI⟩))).mpr
    (h.2 I hI)

/-- Equivalence between epigraph feasibility of `(A, α)` and `worstCaseRatioOnSet S Δ A ≤ α`. -/
theorem isRobustEpigraphFeasible_iff_worstCaseRatio_le {M n : ℕ} {S : ParallelNetwork M}
    {Δ : Set (InputSequence n)} {A : OnlineRoutingAlg M} {α : ℝ} (hn : 0 < n) (hΔ : Δ.Nonempty)
    (hbdd : BddAbove ((fun I ↦ algCost S A I / optCost S I) '' Δ)) :
    IsRobustEpigraphFeasible S Δ A α ↔
      (∀ I ∈ Δ, IsFeasibleAssignment S I (A.route I)) ∧ worstCaseRatioOnSet S Δ A ≤ α := by
  rw [isRobustEpigraphFeasible_iff, worstCaseRatioOnSet_def, csSup_le_iff hbdd (hΔ.image _),
    Set.forall_mem_image]
  refine and_congr_right fun hA ↦ forall₂_congr fun I hI ↦ ?_
  exact (div_le_iff₀ (optCost_pos hn ((isOfflineFeasible_iff S I).mpr ⟨_, hA I hI⟩))).symm

/-- Equivalence between optimality in the epigraph formulation and optimality in the min-max
robust formulation (Equations `\label{eq:OPT-Obj-Full-Data}`–`\label{eq:min-max}`). -/
theorem epigraph_optimal_iff_minmax {M n : ℕ} {S : ParallelNetwork M} {Δ : Set (InputSequence n)}
    {A : OnlineRoutingAlg M} {α : ℝ} (hn : 0 < n) (hΔ : Δ.Nonempty)
    (hbdd : BddAbove ((fun I ↦ algCost S A I / optCost S I) '' Δ)) :
    (IsRobustEpigraphFeasible S Δ A α ∧
        ∀ (A' : OnlineRoutingAlg M) (α' : ℝ), IsRobustEpigraphFeasible S Δ A' α' → α ≤ α') ↔
      (∀ I ∈ Δ, IsFeasibleAssignment S I (A.route I)) ∧
        (∀ A' : OnlineRoutingAlg M, (∀ I ∈ Δ, IsFeasibleAssignment S I (A'.route I)) →
          BddAbove ((fun I ↦ algCost S A' I / optCost S I) '' Δ) →
          worstCaseRatioOnSet S Δ A ≤ worstCaseRatioOnSet S Δ A') ∧
        α = worstCaseRatioOnSet S Δ A := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    rcases (isRobustEpigraphFeasible_iff_worstCaseRatio_le hn hΔ hbdd).mp hfeas with ⟨hA, hw_le⟩
    have hself := (isRobustEpigraphFeasible_iff_worstCaseRatio_le hn hΔ hbdd).mpr ⟨hA, le_rfl⟩
    have hα_eq : α = worstCaseRatioOnSet S Δ A := le_antisymm (hmin A _ hself) hw_le
    refine ⟨hA, fun A' hA' hbdd' ↦ ?_, hα_eq⟩
    exact hα_eq ▸ hmin A' _
      ((isRobustEpigraphFeasible_iff_worstCaseRatio_le hn hΔ hbdd').mpr ⟨hA', le_rfl⟩)
  · rintro ⟨hA, hmin, rfl⟩
    refine ⟨(isRobustEpigraphFeasible_iff_worstCaseRatio_le hn hΔ hbdd).mpr ⟨hA, le_rfl⟩,
      fun A' α' h' ↦ ?_⟩
    have hbdd' := h'.bddAbove_ratio hn
    rcases (isRobustEpigraphFeasible_iff_worstCaseRatio_le hn hΔ hbdd').mp h' with ⟨hA', hw'_le⟩
    exact (hmin A' hA' hbdd').trans hw'_le

/-- Fractional routing policy feasibility across `Δ`
(Equations `\label{eq:OPT-Obj-large-Data}`–`\label{eq:OPTcon3-large-Data}`). -/
def IsFractionalPolicyFeasibleOn {M n : ℕ} (S : ParallelNetwork M) (Δ : Set (InputSequence n))
    (X : InputSequence n → Fin n → Fin M → ℝ) (α : ℝ) : Prop :=
  ∀ I ∈ Δ, IsFeasibleFractional S I (X I) ∧ matrixCost S I (X I) ≤ α * optFracCost S I

theorem isFractionalPolicyFeasibleOn_def {M n : ℕ} (S : ParallelNetwork M)
    (Δ : Set (InputSequence n)) (X : InputSequence n → Fin n → Fin M → ℝ) (α : ℝ) :
    IsFractionalPolicyFeasibleOn S Δ X α =
      ∀ I ∈ Δ, IsFeasibleFractional S I (X I) ∧
        matrixCost S I (X I) ≤ α * optFracCost S I := by rfl

@[simp, grind =]
theorem isFractionalPolicyFeasibleOn_iff {M n : ℕ} {S : ParallelNetwork M}
    {Δ : Set (InputSequence n)} {X : InputSequence n → Fin n → Fin M → ℝ} {α : ℝ} :
    IsFractionalPolicyFeasibleOn S Δ X α ↔
      ∀ I ∈ Δ, IsFeasibleFractional S I (X I) ∧
        matrixCost S I (X I) ≤ α * optFracCost S I := by rfl

/-- Fractional routing policy feasibility across `K` sampled sequences
(Equations `\label{eq:OPT-Obj-K-Data}`–`\label{eq:OPTcon2-K-Data}`). -/
def IsSampleFractionalPolicyFeasible {M n K : ℕ} (S : ParallelNetwork M)
    (ω : Fin K → InputSequence n) (X : InputSequence n → Fin n → Fin M → ℝ) (α : ℝ) : Prop :=
  ∀ k : Fin K, IsFeasibleFractional S (ω k) (X (ω k)) ∧
    matrixCost S (ω k) (X (ω k)) ≤ α * optFracCost S (ω k)

theorem isSampleFractionalPolicyFeasible_def {M n K : ℕ} (S : ParallelNetwork M)
    (ω : Fin K → InputSequence n) (X : InputSequence n → Fin n → Fin M → ℝ) (α : ℝ) :
    IsSampleFractionalPolicyFeasible S ω X α =
      ∀ k : Fin K, IsFeasibleFractional S (ω k) (X (ω k)) ∧
        matrixCost S (ω k) (X (ω k)) ≤ α * optFracCost S (ω k) := by rfl

@[simp, grind =]
theorem isSampleFractionalPolicyFeasible_iff {M n K : ℕ} {S : ParallelNetwork M}
    {ω : Fin K → InputSequence n} {X : InputSequence n → Fin n → Fin M → ℝ} {α : ℝ} :
    IsSampleFractionalPolicyFeasible S ω X α ↔
      ∀ k : Fin K, IsFeasibleFractional S (ω k) (X (ω k)) ∧
        matrixCost S (ω k) (X (ω k)) ≤ α * optFracCost S (ω k) := by rfl

/-- Sample feasibility of `α` is equivalent to bounding the `Finset.sup'` of cost ratios. -/
theorem isSampleFractionalPolicyFeasible_iff_sup'_le {M n K : ℕ} {S : ParallelNetwork M}
    {ω : Fin K → InputSequence n} {X : InputSequence n → Fin n → Fin M → ℝ} {α : ℝ}
    (hK : 0 < K) (hn : 0 < n) (hX : ∀ k, IsFeasibleFractional S (ω k) (X (ω k))) :
    IsSampleFractionalPolicyFeasible S ω X α ↔
      Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
        (fun k ↦ matrixCost S (ω k) (X (ω k)) / optFracCost S (ω k)) ≤ α := by
  rw [isSampleFractionalPolicyFeasible_iff]
  have hpos : ∀ k, 0 < optFracCost S (ω k) := fun k ↦
    optFracCost_pos hn ((isFractionalFeasible_iff S (ω k)).mpr ⟨_, hX k⟩)
  refine ⟨fun h ↦ Finset.sup'_le _ _ fun k _ ↦ (div_le_iff₀ (hpos k)).mpr (h k).2, fun h k ↦
    ⟨hX k, (div_le_iff₀ (hpos k)).mp ((Finset.le_sup' _ (Finset.mem_univ k)).trans h)⟩⟩

/-- Least feasible `α` in the `K`-sample fractional problem equals the maximum cost ratio. -/
theorem isLeast_isSampleFractionalPolicyFeasible {M n K : ℕ} {S : ParallelNetwork M}
    {ω : Fin K → InputSequence n} {X : InputSequence n → Fin n → Fin M → ℝ}
    (hK : 0 < K) (hn : 0 < n) (hX : ∀ k, IsFeasibleFractional S (ω k) (X (ω k))) :
    IsLeast {α : ℝ | IsSampleFractionalPolicyFeasible S ω X α}
      (Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
        (fun k ↦ matrixCost S (ω k) (X (ω k)) / optFracCost S (ω k))) :=
  ⟨(isSampleFractionalPolicyFeasible_iff_sup'_le hK hn hX).mpr le_rfl, fun _ hα ↦
    (isSampleFractionalPolicyFeasible_iff_sup'_le hK hn hX).mp hα⟩

/-- Infimum formulation of the `K`-sample objective identity (Section 4.2, line 368). -/
theorem sInf_isSampleFractionalPolicyFeasible_eq_sup' {M n K : ℕ} {S : ParallelNetwork M}
    {ω : Fin K → InputSequence n} {X : InputSequence n → Fin n → Fin M → ℝ}
    (hK : 0 < K) (hn : 0 < n) (hX : ∀ k, IsFeasibleFractional S (ω k) (X (ω k))) :
    sInf {α : ℝ | IsSampleFractionalPolicyFeasible S ω X α} =
      Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
        (fun k ↦ matrixCost S (ω k) (X (ω k)) / optFracCost S (ω k)) :=
  (isLeast_isSampleFractionalPolicyFeasible hK hn hX).csInf_eq

/-! ### Section 4.3: Value-of-time menu, time-independent class `\mathcal{A}`, and LP (7a)–(7e) -/

/-- A finite menu `Θ` of `T` distinct, strictly positive user values of time. -/
@[ext]
structure VotMenu (T : ℕ) where
  /-- Value of time associated with each discrete user type `t : Fin T`. -/
  vot : Fin T → ℝ
  /-- Every user type in the menu has a strictly positive value of time. -/
  vot_pos : ∀ t, 0 < vot t
  /-- Distinct user types have distinct values of time. -/
  vot_injective : Function.Injective vot

/-- Every user type in a value-of-time menu has nonnegative value of time. -/
theorem VotMenu.vot_nonneg {T : ℕ} (Θ : VotMenu T) (t : Fin T) : 0 ≤ Θ.vot t := (Θ.vot_pos t).le

@[simp, grind =]
theorem VotMenu.vot_eq_iff {T : ℕ} (Θ : VotMenu T) {t₁ t₂ : Fin T} :
    Θ.vot t₁ = Θ.vot t₂ ↔ t₁ = t₂ := Θ.vot_injective.eq_iff

/-- An `n`-user arrival sequence whose values of time are indexed by discrete types in `Fin T`. -/
@[ext]
structure TypedInputSequence (T n : ℕ) where
  /-- User type index in `Fin T` of each arriving user. -/
  typeIdx : Fin n → Fin T
  /-- Arrival time of each user into the network. -/
  arrivalTime : Fin n → ℝ
  /-- Users arrive at strictly increasing points in time. -/
  arrivalTime_strictMono : StrictMono arrivalTime
  /-- When at least one user arrives, the first user arrives at time zero. -/
  arrivalTime_zero : ∀ h : 0 < n, arrivalTime ⟨0, h⟩ = 0

/-- Every user in a typed arrival sequence arrives at a nonnegative time `0 ≤ τ_i`. -/
theorem TypedInputSequence.arrivalTime_nonneg {T n : ℕ} (I : TypedInputSequence T n) (i : Fin n) :
    0 ≤ I.arrivalTime i := by
  rw [← I.arrivalTime_zero (Nat.zero_lt_of_lt i.isLt)]
  exact I.arrivalTime_strictMono.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le i.val))

/-- Canonical projection realizing a `TypedInputSequence T n` as an `InputSequence n` via `Θ`. -/
def TypedInputSequence.toInputSequence {T n : ℕ} (Θ : VotMenu T)
    (I : TypedInputSequence T n) : InputSequence n where
  valueOfTime i := Θ.vot (I.typeIdx i)
  arrivalTime := I.arrivalTime
  valueOfTime_pos i := Θ.vot_pos (I.typeIdx i)
  arrivalTime_strictMono := I.arrivalTime_strictMono
  arrivalTime_zero := I.arrivalTime_zero

theorem TypedInputSequence.toInputSequence_def {T n : ℕ} (Θ : VotMenu T)
    (I : TypedInputSequence T n) :
    I.toInputSequence Θ = ⟨fun i ↦ Θ.vot (I.typeIdx i), I.arrivalTime,
      fun i ↦ Θ.vot_pos (I.typeIdx i), I.arrivalTime_strictMono, I.arrivalTime_zero⟩ := by rfl

@[simp, grind =]
theorem TypedInputSequence.toInputSequence_valueOfTime {T n : ℕ} (Θ : VotMenu T)
    (I : TypedInputSequence T n) (i : Fin n) :
    (I.toInputSequence Θ).valueOfTime i = Θ.vot (I.typeIdx i) := by rfl

@[simp, grind =]
theorem TypedInputSequence.toInputSequence_arrivalTime {T n : ℕ} (Θ : VotMenu T)
    (I : TypedInputSequence T n) : (I.toInputSequence Θ).arrivalTime = I.arrivalTime := by rfl

/-- Time-independent parametric routing policy `p_{t, a}` indexed by user type `t : Fin T`. -/
abbrev TimeIndepPolicy (T M : ℕ) := Fin T → Fin M → ℝ

/-- Simplex feasibility of a time-independent routing policy
(Equations `\label{eq:OPTcon2-offline}`–`\label{eq:OPTcon3-offline}`). -/
def IsSimplexPolicy {T M : ℕ} (p : TimeIndepPolicy T M) : Prop :=
  (∀ t a, 0 ≤ p t a) ∧ ∀ t, ∑ a, p t a = 1

theorem isSimplexPolicy_def {T M : ℕ} (p : TimeIndepPolicy T M) :
    IsSimplexPolicy p = ((∀ t a, 0 ≤ p t a) ∧ ∀ t, ∑ a, p t a = 1) := by rfl

theorem isSimplexPolicy_iff {T M : ℕ} {p : TimeIndepPolicy T M} :
    IsSimplexPolicy p ↔ (∀ t a, 0 ≤ p t a) ∧ ∀ t, ∑ a, p t a = 1 := by rfl

/-- Every coordinate of a simplex policy lies in `[0, 1]`. -/
theorem IsSimplexPolicy.le_one {T M : ℕ} {p : TimeIndepPolicy T M} (hp : IsSimplexPolicy p)
    (t : Fin T) (a : Fin M) : p t a ≤ 1 :=
  (hp.2 t) ▸ Finset.single_le_sum (fun b _ ↦ hp.1 t b) (Finset.mem_univ a)

/-- Fractional allocation matrix induced by time-independent policy `p` on `I`. -/
def timeIndepMatrix {T M n : ℕ} (p : TimeIndepPolicy T M) (I : TypedInputSequence T n) :
    Fin n → Fin M → ℝ := fun i a ↦ p (I.typeIdx i) a

theorem timeIndepMatrix_def {T M n : ℕ} (p : TimeIndepPolicy T M) (I : TypedInputSequence T n) :
    timeIndepMatrix p I = fun i a ↦ p (I.typeIdx i) a := by rfl

@[simp, grind =]
theorem timeIndepMatrix_apply {T M n : ℕ} (p : TimeIndepPolicy T M) (I : TypedInputSequence T n)
    (i : Fin n) (a : Fin M) : timeIndepMatrix p I i a = p (I.typeIdx i) a := by rfl

/-- Expected travel cost of time-independent policy `p` on `I`
(Equation `\label{eq:OPTcon1-offline}`). -/
noncomputable def timeIndepCost {M T n : ℕ} (S : ParallelNetwork M) (Θ : VotMenu T)
    (p : TimeIndepPolicy T M) (I : TypedInputSequence T n) : ℝ :=
  ∑ i, ∑ a, p (I.typeIdx i) a * Θ.vot (I.typeIdx i) * S.travelTime a

theorem timeIndepCost_def {M T n : ℕ} (S : ParallelNetwork M) (Θ : VotMenu T)
    (p : TimeIndepPolicy T M) (I : TypedInputSequence T n) :
    timeIndepCost S Θ p I =
      ∑ i, ∑ a, p (I.typeIdx i) a * Θ.vot (I.typeIdx i) * S.travelTime a := by rfl

/-- `timeIndepCost` equals `matrixCost` of `timeIndepMatrix p I`. -/
theorem timeIndepCost_eq_matrixCost {M T n : ℕ} (S : ParallelNetwork M) (Θ : VotMenu T)
    (p : TimeIndepPolicy T M) (I : TypedInputSequence T n) :
    timeIndepCost S Θ p I = matrixCost S (I.toInputSequence Θ) (timeIndepMatrix p I) := by
  rw [timeIndepCost_def, matrixCost_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [timeIndepMatrix_apply, TypedInputSequence.toInputSequence_valueOfTime]; ring

/-- Single-instance competitive-ratio and capacity constraints of the time-independent offline LP
(Equations `\label{eq:OPTcon1-offline}` and `\label{eq:OPTcon4-offline}`). -/
def IsTimeIndepInstanceFeasible {M T n : ℕ} (S : ParallelNetwork M) (Θ : VotMenu T)
    (I : TypedInputSequence T n) (p : TimeIndepPolicy T M) (α : ℝ) : Prop :=
  timeIndepCost S Θ p I ≤ α * optFracCost S (I.toInputSequence Θ) ∧
    ∀ a (l : Fin n),
      (∑ i, if I.arrivalTime l ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a)
        then p (I.typeIdx i) a else 0) ≤ S.capacity a

theorem isTimeIndepInstanceFeasible_def {M T n : ℕ} (S : ParallelNetwork M) (Θ : VotMenu T)
    (I : TypedInputSequence T n) (p : TimeIndepPolicy T M) (α : ℝ) :
    IsTimeIndepInstanceFeasible S Θ I p α =
      (timeIndepCost S Θ p I ≤ α * optFracCost S (I.toInputSequence Θ) ∧
        ∀ a (l : Fin n),
          (∑ i, if I.arrivalTime l ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a)
            then p (I.typeIdx i) a else 0) ≤ S.capacity a) := by rfl

theorem isTimeIndepInstanceFeasible_iff {M T n : ℕ} {S : ParallelNetwork M} {Θ : VotMenu T}
    {I : TypedInputSequence T n} {p : TimeIndepPolicy T M} {α : ℝ} :
    IsTimeIndepInstanceFeasible S Θ I p α ↔
      timeIndepCost S Θ p I ≤ α * optFracCost S (I.toInputSequence Θ) ∧
        ∀ a (l : Fin n),
          (∑ i, if I.arrivalTime l ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a)
            then p (I.typeIdx i) a else 0) ≤ S.capacity a := by rfl

/-- Any simplex policy satisfying `IsTimeIndepInstanceFeasible` induces a feasible fractional
allocation matrix. -/
theorem isFeasibleFractional_timeIndepMatrix {M T n : ℕ} {S : ParallelNetwork M} {Θ : VotMenu T}
    {I : TypedInputSequence T n} {p : TimeIndepPolicy T M} {α : ℝ}
    (hp : IsSimplexPolicy p) (hfeas : IsTimeIndepInstanceFeasible S Θ I p α) :
    IsFeasibleFractional S (I.toInputSequence Θ) (timeIndepMatrix p I) := by
  rw [isFeasibleFractional_iff]
  exact ⟨fun i ↦ hp.2 (I.typeIdx i), fun i a ↦ hp.1 (I.typeIdx i) a, fun a k ↦ by
    simpa using hfeas.2 a k⟩

/-- On any nonempty arrival sequence (`0 < n`), single-instance LP feasibility forces `1 ≤ α`. -/
theorem one_le_of_isTimeIndepInstanceFeasible {M T n : ℕ} {S : ParallelNetwork M} {Θ : VotMenu T}
    {I : TypedInputSequence T n} {p : TimeIndepPolicy T M} {α : ℝ} (hn : 0 < n)
    (hp : IsSimplexPolicy p) (hfeas : IsTimeIndepInstanceFeasible S Θ I p α) : 1 ≤ α := by
  have hx := isFeasibleFractional_timeIndepMatrix hp hfeas
  have hpos := optFracCost_pos hn ((isFractionalFeasible_iff _ _).mpr ⟨_, hx⟩)
  have hle :
      1 * optFracCost S (I.toInputSequence Θ) ≤ α * optFracCost S (I.toInputSequence Θ) := by
    rw [one_mul]
    exact (optFracCost_le_matrixCost hx).trans
      ((timeIndepCost_eq_matrixCost S Θ p I).symm.trans_le hfeas.1)
  exact le_of_mul_le_mul_right hle hpos

/-- Feasibility of `(p, α)` for the `K`-sample time-independent offline LP. -/
def IsTimeIndepLPFeasible {M T n K : ℕ} (S : ParallelNetwork M) (Θ : VotMenu T)
    (ω : Fin K → TypedInputSequence T n) (p : TimeIndepPolicy T M) (α : ℝ) : Prop :=
  IsSimplexPolicy p ∧ ∀ k : Fin K, IsTimeIndepInstanceFeasible S Θ (ω k) p α

theorem isTimeIndepLPFeasible_def {M T n K : ℕ} (S : ParallelNetwork M) (Θ : VotMenu T)
    (ω : Fin K → TypedInputSequence T n) (p : TimeIndepPolicy T M) (α : ℝ) :
    IsTimeIndepLPFeasible S Θ ω p α =
      (IsSimplexPolicy p ∧ ∀ k : Fin K, IsTimeIndepInstanceFeasible S Θ (ω k) p α) := by rfl

theorem isTimeIndepLPFeasible_iff {M T n K : ℕ} {S : ParallelNetwork M} {Θ : VotMenu T}
    {ω : Fin K → TypedInputSequence T n} {p : TimeIndepPolicy T M} {α : ℝ} :
    IsTimeIndepLPFeasible S Θ ω p α ↔
      IsSimplexPolicy p ∧ ∀ k : Fin K, IsTimeIndepInstanceFeasible S Θ (ω k) p α := by rfl

/-- Policy routing all probability mass of every user type to a fixed arc `a`. -/
def constArcPolicy {T M : ℕ} (a : Fin M) : TimeIndepPolicy T M := fun _ b ↦ if b = a then 1 else 0

theorem constArcPolicy_def {T M : ℕ} (a : Fin M) :
    (constArcPolicy a : TimeIndepPolicy T M) = fun _ b ↦ if b = a then 1 else 0 := by rfl

@[simp, grind =]
theorem constArcPolicy_apply {T M : ℕ} (a : Fin M) (t : Fin T) (b : Fin M) :
    constArcPolicy a t b = if b = a then 1 else 0 := by rfl

/-- Routing all probability mass to arc `a` forms a valid simplex policy. -/
theorem isSimplexPolicy_constArcPolicy {T M : ℕ} (a : Fin M) :
    IsSimplexPolicy (constArcPolicy a : TimeIndepPolicy T M) := by
  rw [isSimplexPolicy_iff]
  refine ⟨fun t b ↦ ?_, fun t ↦ by simp⟩
  simp only [constArcPolicy_apply]; split_ifs <;> norm_num

/-- Slack-capacity feasibility: if `n ≤ S.capacity a`, routing all probability mass to `a` is
LP-feasible with ratio `t_a / t_0`. -/
theorem exists_timeIndepLPFeasible_of_slack {M T n K : ℕ} [NeZero M] (S : ParallelNetwork M)
    (Θ : VotMenu T) (ω : Fin K → TypedInputSequence T n)
    (hslack : ∃ a : Fin M, n ≤ S.capacity a) :
    ∃ a : Fin M, IsTimeIndepLPFeasible S Θ ω (constArcPolicy a)
      (S.travelTime a / S.travelTime ⟨0, NeZero.pos M⟩) := by
  rcases hslack with ⟨a, ha⟩
  refine ⟨a, isSimplexPolicy_constArcPolicy a, fun k ↦ ?_⟩
  have hcap : ∀ (b : Fin M) (l : Fin n),
      (∑ i, if (ω k).arrivalTime l ∈
          Set.Icc ((ω k).arrivalTime i) ((ω k).arrivalTime i + S.travelTime b)
        then constArcPolicy a ((ω k).typeIdx i) b else 0) ≤ S.capacity b := by
    intro b l
    by_cases hba : b = a
    · subst hba
      simp only [constArcPolicy_apply, ↓reduceIte]
      refine (Finset.sum_le_sum (g := fun _ : Fin n ↦ (1 : ℝ)) fun i _ ↦ ?_).trans
        (by simpa using (Nat.cast_le.mpr ha : (n : ℝ) ≤ S.capacity b))
      split_ifs <;> norm_num
    · simp [hba]
  refine ⟨?_, hcap⟩
  have hx : IsFeasibleFractional S ((ω k).toInputSequence Θ)
      (timeIndepMatrix (constArcPolicy a) (ω k)) := by
    rw [isFeasibleFractional_iff]
    exact ⟨fun _ ↦ (isSimplexPolicy_constArcPolicy a).2 _,
      fun _ _ ↦ (isSimplexPolicy_constArcPolicy a).1 _ _, fun b l ↦ by simpa using hcap b l⟩
  have hm : 0 < M := NeZero.pos M
  have hlow : S.travelTime ⟨0, hm⟩ * ∑ i, ((ω k).toInputSequence Θ).valueOfTime i ≤
      optFracCost S ((ω k).toInputSequence Θ) :=
    (le_optFracCost_iff ((isFractionalFeasible_iff _ _).mpr ⟨_, hx⟩)).mpr fun _ hx' ↦
      hx'.travelTime_zero_mul_sum_le_matrixCost hm
  have hcost : timeIndepCost S Θ (constArcPolicy a) (ω k) =
      S.travelTime a * ∑ i, ((ω k).toInputSequence Θ).valueOfTime i := by
    rw [timeIndepCost_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [constArcPolicy_apply, TypedInputSequence.toInputSequence_valueOfTime]
    have hinner : (∑ b : Fin M, (if b = a then (1 : ℝ) else 0) * Θ.vot ((ω k).typeIdx i) *
        S.travelTime b) = ∑ b : Fin M, if b = a then S.travelTime a * Θ.vot ((ω k).typeIdx i)
        else 0 := Finset.sum_congr rfl fun b _ ↦ by
      split_ifs with hb <;> [subst hb; skip] <;> ring
    rw [hinner, Finset.sum_ite_eq']; simp
  have ht0 : 0 < S.travelTime ⟨0, hm⟩ := S.travelTime_pos ⟨0, hm⟩
  have hmul : timeIndepCost S Θ (constArcPolicy a) (ω k) =
      (S.travelTime a / S.travelTime ⟨0, hm⟩) *
        (S.travelTime ⟨0, hm⟩ * ∑ i, ((ω k).toInputSequence Θ).valueOfTime i) := by
    rw [hcost]; field_simp [ht0.ne']
  rw [hmul]
  exact mul_le_mul_of_nonneg_left hlow (div_nonneg (S.travelTime_nonneg a) ht0.le)

/-- Optimal objective value `α*` of the `K`-sample time-independent offline LP. -/
noncomputable def timeIndepOptAlpha {M T n K : ℕ} (S : ParallelNetwork M) (Θ : VotMenu T)
    (ω : Fin K → TypedInputSequence T n) : ℝ :=
  sInf {α : ℝ | ∃ p, IsTimeIndepLPFeasible S Θ ω p α}

theorem timeIndepOptAlpha_def {M T n K : ℕ} (S : ParallelNetwork M) (Θ : VotMenu T)
    (ω : Fin K → TypedInputSequence T n) :
    timeIndepOptAlpha S Θ ω = sInf {α : ℝ | ∃ p, IsTimeIndepLPFeasible S Θ ω p α} := by rfl

private lemma continuous_sum_finset' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : X ↦ (0 : ℝ))
  | insert a s ha ih =>
    have hadd : Continuous (fun x ↦ f a x + ∑ i ∈ s, f i x) :=
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using hadd

private lemma continuous_sup'_finset {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    have hmax : Continuous (fun x ↦ f a x ⊔ t.sup' hne (fun i ↦ f i x)) :=
      (hf a (Finset.mem_cons_self a t)).max (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
    simpa only [Finset.sup'_cons hne] using hmax

private lemma optFracCost_zero_users {M T : ℕ} (S : ParallelNetwork M) (Θ : VotMenu T)
    (I : TypedInputSequence T 0) : optFracCost S (I.toInputSequence Θ) = 0 := by
  have hx : IsFeasibleFractional S (I.toInputSequence Θ) (fun i ↦ Fin.elim0 i) :=
    (isFeasibleFractional_iff _ _ _).mpr ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun _ l ↦ Fin.elim0 l⟩
  exact le_antisymm ((optFracCost_le_matrixCost hx).trans_eq (by simp [matrixCost_def]))
    (optFracCost_nonneg _ _)

/-- Shared compactness attainment engine for indexed simplex policies `ι → Fin M → ℝ`. -/
private lemma exists_opt_indexedSimplexLP {ι : Type*} {M T n K : ℕ}
    (S : ParallelNetwork M) (Θ : VotMenu T) (ω : Fin K → TypedInputSequence T n)
    (idx : Fin K → Fin n → ι)
    (hne : ∃ (π : ι → Fin M → ℝ) (α : ℝ), ((∀ u a, 0 ≤ π u a) ∧ ∀ u, ∑ a, π u a = 1) ∧
      ∀ k : Fin K, (∑ i, ∑ a, π (idx k i) a * Θ.vot ((ω k).typeIdx i) * S.travelTime a) ≤
          α * optFracCost S ((ω k).toInputSequence Θ) ∧
        ∀ a (l : Fin n), (∑ i, if (ω k).arrivalTime l ∈
            Set.Icc ((ω k).arrivalTime i) ((ω k).arrivalTime i + S.travelTime a)
          then π (idx k i) a else 0) ≤ S.capacity a) :
    let Feas (π : ι → Fin M → ℝ) (α : ℝ) : Prop :=
      ((∀ u a, 0 ≤ π u a) ∧ ∀ u, ∑ a, π u a = 1) ∧
      ∀ k : Fin K, (∑ i, ∑ a, π (idx k i) a * Θ.vot ((ω k).typeIdx i) * S.travelTime a) ≤
          α * optFracCost S ((ω k).toInputSequence Θ) ∧
        ∀ a (l : Fin n), (∑ i, if (ω k).arrivalTime l ∈
            Set.Icc ((ω k).arrivalTime i) ((ω k).arrivalTime i + S.travelTime a)
          then π (idx k i) a else 0) ≤ S.capacity a
    ∃ πStar, Feas πStar (sInf {α : ℝ | ∃ π, Feas π α}) := by
  intro Feas
  rcases hne with ⟨π₀, _, hπ₀_simp, hπ₀_k⟩
  by_cases hKn : 0 < K ∧ 0 < n
  · rcases hKn with ⟨hK, hn⟩
    let Pol : Set (ι → Fin M → ℝ) :=
      {π | ((∀ u a, 0 ≤ π u a) ∧ ∀ u, ∑ a, π u a = 1) ∧ ∀ (k : Fin K) (a : Fin M) (l : Fin n),
        (∑ i, if (ω k).arrivalTime l ∈
            Set.Icc ((ω k).arrivalTime i) ((ω k).arrivalTime i + S.travelTime a)
          then π (idx k i) a else 0) ≤ (S.capacity a : ℝ)}
    have hbox : IsCompact (Set.pi Set.univ fun _ : ι ↦ Set.pi Set.univ fun _ : Fin M ↦
        Set.Icc (0 : ℝ) 1) := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hsub : Pol ⊆ Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 :=
      fun π hπ u _ a _ ↦ ⟨hπ.1.1 u a,
        (hπ.1.2 u) ▸ Finset.single_le_sum (fun b _ ↦ hπ.1.1 u b) (Finset.mem_univ a)⟩
    have heval : ∀ (u : ι) (a : Fin M), Continuous (fun π : ι → Fin M → ℝ ↦ π u a) :=
      fun u a ↦ (continuous_apply a).comp (continuous_apply u)
    have hcl1 : IsClosed {π : ι → Fin M → ℝ | ∀ u a, 0 ≤ π u a} := by
      simpa [Set.ofPred_forall] using isClosed_iInter fun u ↦ isClosed_iInter fun a ↦
        isClosed_le continuous_const (heval u a)
    have hcl2 : IsClosed {π : ι → Fin M → ℝ | ∀ u, ∑ a, π u a = 1} := by
      simpa [Set.ofPred_forall] using isClosed_iInter fun u ↦
        isClosed_eq (continuous_sum_finset' _ _ fun a _ ↦ heval u a) continuous_const
    have hterm : ∀ (k : Fin K) (a : Fin M) (l i : Fin n), Continuous (fun π : ι → Fin M → ℝ ↦
        if (ω k).arrivalTime l ∈
            Set.Icc ((ω k).arrivalTime i) ((ω k).arrivalTime i + S.travelTime a)
          then π (idx k i) a else 0) := fun k a l i ↦ by
      by_cases hi : (ω k).arrivalTime l ∈
          Set.Icc ((ω k).arrivalTime i) ((ω k).arrivalTime i + S.travelTime a)
      · convert heval (idx k i) a using 1; funext π; simp [hi]
      · convert (continuous_const : Continuous fun _ : ι → Fin M → ℝ ↦ (0 : ℝ)) using 1
        funext π; simp [hi]
    have hcl3 : IsClosed {π : ι → Fin M → ℝ | ∀ (k : Fin K) (a : Fin M) (l : Fin n),
        (∑ i, if (ω k).arrivalTime l ∈
            Set.Icc ((ω k).arrivalTime i) ((ω k).arrivalTime i + S.travelTime a)
          then π (idx k i) a else 0) ≤ (S.capacity a : ℝ)} := by
      simpa [Set.ofPred_forall] using isClosed_iInter fun k ↦ isClosed_iInter fun a ↦
        isClosed_iInter fun l ↦
          isClosed_le (continuous_sum_finset' _ _ fun i _ ↦ hterm k a l i) continuous_const
    have hPol_compact : IsCompact Pol :=
      hbox.of_isClosed_subset ((hcl1.inter hcl2).inter hcl3) hsub
    have hopt_pos : ∀ k : Fin K, 0 < optFracCost S ((ω k).toInputSequence Θ) := fun k ↦ by
      have hx : IsFeasibleFractional S ((ω k).toInputSequence Θ) (fun i a ↦ π₀ (idx k i) a) :=
        (isFeasibleFractional_iff _ _ _).mpr
          ⟨fun _ ↦ hπ₀_simp.2 _, fun _ _ ↦ hπ₀_simp.1 _ _, fun a l ↦ (hπ₀_k k).2 a l⟩
      exact optFracCost_pos hn ((isFractionalFeasible_iff _ _).mpr ⟨_, hx⟩)
    let hK_ne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    let obj (π : ι → Fin M → ℝ) : ℝ := Finset.univ.sup' hK_ne fun k ↦
      (∑ i, ∑ a, π (idx k i) a * Θ.vot ((ω k).typeIdx i) * S.travelTime a) /
        optFracCost S ((ω k).toInputSequence Θ)
    have hobj_cont : Continuous obj := continuous_sup'_finset _ hK_ne _ fun k _ ↦
      Continuous.div_const (continuous_sum_finset' _ _ fun i _ ↦ continuous_sum_finset' _ _
        fun a _ ↦ ((heval (idx k i) a).mul continuous_const).mul continuous_const) _
    rcases hPol_compact.exists_isMinOn ⟨π₀, hπ₀_simp, fun k a l ↦ (hπ₀_k k).2 a l⟩
        hobj_cont.continuousOn with ⟨πStar, hπStar, hmin⟩
    have hFeas_iff : ∀ (π : ι → Fin M → ℝ) (α : ℝ), Feas π α ↔ π ∈ Pol ∧ obj π ≤ α := fun π α ↦
      ⟨fun ⟨hs, hk⟩ ↦ ⟨⟨hs, fun k a l ↦ (hk k).2 a l⟩,
        Finset.sup'_le _ _ fun k _ ↦ (div_le_iff₀ (hopt_pos k)).mpr (hk k).1⟩,
      fun ⟨hm, hle⟩ ↦ ⟨hm.1, fun k ↦ ⟨(div_le_iff₀ (hopt_pos k)).mp
        ((Finset.le_sup' _ (Finset.mem_univ k)).trans hle), hm.2 k⟩⟩⟩
    have hSet_eq : {α : ℝ | ∃ π, Feas π α} = Set.Ici (obj πStar) := by
      ext α; simp only [Set.mem_ofPred_eq, Set.mem_Ici, hFeas_iff]
      exact ⟨fun ⟨π, hπ, hle⟩ ↦ (hmin hπ).trans hle, fun hle ↦ ⟨πStar, hπStar, hle⟩⟩
    refine ⟨πStar, ?_⟩
    rw [hSet_eq, csInf_Ici]
    exact (hFeas_iff πStar (obj πStar)).mpr ⟨hπStar, le_rfl⟩
  · refine ⟨π₀, hπ₀_simp, fun k ↦ ?_⟩
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos fun hn ↦ hKn ⟨Nat.zero_lt_of_lt k.isLt, hn⟩
    subst hn0
    exact ⟨by simp [optFracCost_zero_users S Θ (ω k)], fun _ l ↦ Fin.elim0 l⟩

/-- Compactness attainment for the time-independent offline LP: whenever the feasible policy set
is nonempty, there exists `pStar` attaining `timeIndepOptAlpha S Θ ω`. -/
theorem exists_opt_timeIndepLP {M T n K : ℕ} {S : ParallelNetwork M} {Θ : VotMenu T}
    {ω : Fin K → TypedInputSequence T n}
    (hfeas : ({p : TimeIndepPolicy T M | ∃ α, IsTimeIndepLPFeasible S Θ ω p α}).Nonempty) :
    ∃ pStar, IsTimeIndepLPFeasible S Θ ω pStar (timeIndepOptAlpha S Θ ω) := by
  rcases hfeas with ⟨p₀, α₀, h₀⟩
  exact exists_opt_indexedSimplexLP S Θ ω (fun k i ↦ (ω k).typeIdx i) ⟨p₀, α₀, h₀⟩

/-! ### Section 5.3: Algorithm 2 Phase II quantile discrete rounding -/

/-- Cumulative probability mass `∑_{b < a} p_b` strictly preceding arc `a`. -/
def cumProb {M : ℕ} (p : Fin M → ℝ) (a : Fin M) : ℝ := ∑ b with b < a, p b

theorem cumProb_def {M : ℕ} (p : Fin M → ℝ) (a : Fin M) : cumProb p a = ∑ b with b < a, p b := by
  rfl

@[simp, grind =]
theorem cumProb_zero {M : ℕ} [NeZero M] (p : Fin M → ℝ) : cumProb p 0 = 0 := by
  rw [cumProb_def]
  exact Finset.sum_eq_zero fun b hb ↦
    False.elim (Nat.not_lt_zero b.val (Fin.lt_def.mp (Finset.mem_filter.mp hb).2))

/-- Stepping `cumProb` by one arc adds `p a`. -/
theorem cumProb_succ {M : ℕ} (p : Fin M → ℝ) (a : Fin M) (h : a.val + 1 < M) :
    cumProb p ⟨a.val + 1, h⟩ = cumProb p a + p a := by
  rw [cumProb_def, cumProb_def]
  have hset : (Finset.univ.filter fun b : Fin M ↦ b < ⟨a.val + 1, h⟩) =
      insert a (Finset.univ.filter fun b : Fin M ↦ b < a) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff]; omega
  rw [hset, Finset.sum_insert (by simp), add_comm]

/-- On the last arc `M - 1`, `cumProb p last + p last = ∑ b, p b`. -/
theorem cumProb_last_add {M : ℕ} [NeZero M] (p : Fin M → ℝ) :
    let last : Fin M := ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩
    cumProb p last + p last = ∑ b, p b := by
  intro last
  rw [cumProb_def]
  have hset : insert last (Finset.univ.filter fun b : Fin M ↦ b < last) = Finset.univ := by
    ext b
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      Fin.lt_def, Fin.ext_iff, last]
    have hb := b.isLt; have hm := NeZero.pos M; omega
  rw [add_comm, ← Finset.sum_insert (by simp), hset]

private lemma cumProb_add_le_of_lt {M : ℕ} {p : Fin M → ℝ} (hp : ∀ b, 0 ≤ p b) {a₁ a₂ : Fin M}
    (hlt : a₁ < a₂) : cumProb p a₁ + p a₁ ≤ cumProb p a₂ := by
  rw [cumProb_def, cumProb_def, add_comm, ← Finset.sum_insert (a := a₁) (by simp)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun b hb ↦ ?_) fun b _ _ ↦ hp b
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  rcases hb with rfl | hb_lt <;> [exact hlt; exact hb_lt.trans hlt]

/-- Quantile discrete rounding map (Section 5.3): selects the unique arc `a` with
`cumProb p a ≤ u < cumProb p a + p a` on `[0, 1)`, falling back to `M - 1` outside. -/
noncomputable def quantileRoute {M : ℕ} [NeZero M] (p : Fin M → ℝ) (u : ℝ) : Fin M :=
  let matchArcs : Finset (Fin M) :=
    Finset.univ.filter fun a ↦ cumProb p a ≤ u ∧ u < cumProb p a + p a
  if h : matchArcs.Nonempty then matchArcs.min' h
  else ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩

theorem quantileRoute_def {M : ℕ} [NeZero M] (p : Fin M → ℝ) (u : ℝ) :
    quantileRoute p u =
      let matchArcs : Finset (Fin M) :=
        Finset.univ.filter fun a ↦ cumProb p a ≤ u ∧ u < cumProb p a + p a
      if h : matchArcs.Nonempty then matchArcs.min' h
      else ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩ := by rfl

/-- When `p ≥ 0` and `u ∈ [cumProb p a, cumProb p a + p a)`, `quantileRoute p u = a`. -/
theorem quantileRoute_eq_of_mem_Ico {M : ℕ} [NeZero M] {p : Fin M → ℝ} (hp : ∀ b, 0 ≤ p b)
    {a : Fin M} {u : ℝ} (hu : u ∈ Set.Ico (cumProb p a) (cumProb p a + p a)) :
    quantileRoute p u = a := by
  have hsingle : (Finset.univ.filter fun b ↦ cumProb p b ≤ u ∧ u < cumProb p b + p b) = {a} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hb ↦ ?_, fun hba ↦ hba ▸ ⟨hu.1, hu.2⟩⟩
    rcases lt_trichotomy b a with hlt | rfl | hgt
    · linarith [cumProb_add_le_of_lt hp hlt, hb.2, hu.1]
    · rfl
    · linarith [cumProb_add_le_of_lt hp hgt, hu.2, hb.1]
  rw [quantileRoute_def]; dsimp only
  simp [hsingle]

private lemma exists_mem_Ico_cumProb {M : ℕ} [NeZero M] {p : Fin M → ℝ}
    (hp_sum : ∑ b, p b = 1) {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    ∃ a : Fin M, u ∈ Set.Ico (cumProb p a) (cumProb p a + p a) := by
  let below : Finset (Fin M) := Finset.univ.filter fun a ↦ cumProb p a ≤ u
  have hne : below.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, (cumProb_zero p).trans_le hu.1⟩⟩
  let a : Fin M := below.max' hne
  refine ⟨a, (Finset.mem_filter.mp (Finset.max'_mem below hne)).2, ?_⟩
  by_cases hsucc : a.val + 1 < M
  · have ha'_not : (⟨a.val + 1, hsucc⟩ : Fin M) ∉ below := fun hm ↦
      Nat.lt_irrefl a.val (Nat.lt_of_lt_of_le (Nat.lt_succ_self a.val)
        (Fin.le_iff_val_le_val.mp (Finset.le_max' below _ hm)))
    simp only [below, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ha'_not
    rwa [cumProb_succ p a hsucc] at ha'_not
  · have hlast : a = ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩ := by
      ext; dsimp only; have := a.isLt; have := NeZero.pos M; omega
    rw [hlast, cumProb_last_add p, hp_sum]; exact hu.2

/-- Exact marginal law of `quantileRoute` under uniform draws on `[0, 1]` (Section 5.3). -/
theorem measureReal_quantileRoute_eq {M : ℕ} [NeZero M] {p : Fin M → ℝ}
    (hp : (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1) (a : Fin M) :
    (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)).real
      {u : ℝ | quantileRoute p u = a} = p a := by
  rcases hp with ⟨hp_nonneg, hp_sum⟩
  rw [MeasureTheory.measureReal_restrict_apply' measurableSet_Icc]
  let last : Fin M := ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩
  have hcum_nonneg : ∀ b : Fin M, 0 ≤ cumProb p b := fun b ↦ by
    rw [cumProb_def]; exact Finset.sum_nonneg fun c _ ↦ hp_nonneg c
  have hcum_add_le_one : ∀ b : Fin M, cumProb p b + p b ≤ 1 := fun b ↦ by
    rcases eq_or_lt_of_le (show b ≤ last from Fin.le_iff_val_le_val.mpr (by
        dsimp only [last]; have := b.isLt; omega)) with rfl | hlt
    · exact (cumProb_last_add p).trans_le hp_sum.le
    · exact (cumProb_add_le_of_lt hp_nonneg hlt).trans
        ((le_add_of_nonneg_right (hp_nonneg last)).trans
          ((cumProb_last_add p).trans_le hp_sum.le))
  have h1_route : quantileRoute p 1 = last := by
    rw [quantileRoute_def]
    have hemp : (Finset.univ.filter fun b : Fin M ↦ cumProb p b ≤ 1 ∧ 1 < cumProb p b + p b) =
        ∅ := Finset.filter_eq_empty_iff.mpr fun b _ hb ↦ by linarith [hcum_add_le_one b, hb.2]
    simp [hemp, last]
  by_cases ha_last : a = last
  · subst ha_last
    have hle : cumProb p last ≤ 1 :=
      (le_add_of_nonneg_right (hp_nonneg last)).trans ((cumProb_last_add p).trans_le hp_sum.le)
    have hset : {u : ℝ | quantileRoute p u = last} ∩ Set.Icc (0 : ℝ) 1 =
        Set.Icc (cumProb p last) 1 := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
      refine ⟨fun ⟨hq, hu0, hu1⟩ ↦ ?_,
        fun ⟨hlow, hhigh⟩ ↦ ⟨?_, (hcum_nonneg last).trans hlow, hhigh⟩⟩
      · rcases eq_or_lt_of_le hu1 with rfl | hlt1
        · exact ⟨hle, le_rfl⟩
        · rcases exists_mem_Ico_cumProb hp_sum ⟨hu0, hlt1⟩ with ⟨b, hb⟩
          exact ((quantileRoute_eq_of_mem_Ico hp_nonneg hb).symm.trans hq) ▸ ⟨hb.1, hlt1.le⟩
      · rcases eq_or_lt_of_le hhigh with rfl | hlt1
        · exact h1_route
        · exact quantileRoute_eq_of_mem_Ico hp_nonneg
            ⟨hlow, hlt1.trans_eq ((cumProb_last_add p).trans hp_sum).symm⟩
    rw [hset, Real.volume_real_Icc_of_le hle]; linarith [cumProb_last_add p]
  · have hset : {u : ℝ | quantileRoute p u = a} ∩ Set.Icc (0 : ℝ) 1 =
        Set.Ico (cumProb p a) (cumProb p a + p a) := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ico]
      refine ⟨fun ⟨hq, hu0, hu1⟩ ↦ ?_, fun hm ↦
        ⟨quantileRoute_eq_of_mem_Ico hp_nonneg hm, (hcum_nonneg a).trans hm.1,
          hm.2.le.trans (hcum_add_le_one a)⟩⟩
      rcases eq_or_lt_of_le hu1 with rfl | hlt1
      · exact False.elim (ha_last (hq.symm.trans h1_route))
      · rcases exists_mem_Ico_cumProb hp_sum ⟨hu0, hlt1⟩ with ⟨b, hb⟩
        exact ((quantileRoute_eq_of_mem_Ico hp_nonneg hb).symm.trans hq) ▸ hb
    rw [hset, Real.volume_real_Ico_of_le (le_add_of_nonneg_right (hp_nonneg a))]; ring

/-- Explicit two-arc example from Section 5.3 line 658: for `p = (1/2, 1/2)` and `u = 3/5`,
`quantileRoute` routes to arc `1`. -/
theorem quantileRoute_half_example : quantileRoute ![(1 : ℝ) / 2, 1 / 2] (3 / 5) = 1 := by
  apply quantileRoute_eq_of_mem_Ico (fun b ↦ by fin_cases b <;> norm_num)
  have hcum : cumProb ![(1 : ℝ) / 2, 1 / 2] 1 = 1 / 2 := by
    rw [cumProb_def, Finset.sum_filter, Fin.sum_univ_two]; norm_num
  rw [Set.mem_Ico, hcum]; norm_num

/-! ### Section 4.4 & Remark 2: Time-dependent class `\mathcal{A}'` and LP comparison -/

/-- Partition of `[0, ∞)` into `q` intervals `[μ_0, μ_1), …, [μ_{q-1}, ∞)` with `μ_0 = 0`
(Section 5.1, line 485). -/
@[ext]
structure TimePartition (q : ℕ) where
  /-- Left endpoint `μ_j` of each time interval `j : Fin q`. -/
  breakpoint : Fin q → ℝ
  /-- Breakpoints are strictly increasing. -/
  breakpoint_strictMono : StrictMono breakpoint
  /-- When `0 < q`, the first interval starts at `μ_0 = 0`. -/
  breakpoint_zero : ∀ h : 0 < q, breakpoint ⟨0, h⟩ = 0

/-- Every breakpoint of a `TimePartition` is nonnegative. -/
theorem TimePartition.breakpoint_nonneg {q : ℕ} (P : TimePartition q) (j : Fin q) :
    0 ≤ P.breakpoint j := by
  rw [← P.breakpoint_zero (Nat.zero_lt_of_lt j.isLt)]
  exact P.breakpoint_strictMono.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le j.val))

/-- Maps `τ : ℝ` to the largest interval index `j : Fin q` with `μ_j ≤ τ`, defaulting to `0`. -/
noncomputable def TimePartition.intervalOf {q : ℕ} [NeZero q] (P : TimePartition q) (τ : ℝ) :
    Fin q :=
  let below : Finset (Fin q) := Finset.univ.filter fun j ↦ P.breakpoint j ≤ τ
  if h : below.Nonempty then below.max' h else ⟨0, NeZero.pos q⟩

theorem TimePartition.intervalOf_def {q : ℕ} [NeZero q] (P : TimePartition q) (τ : ℝ) :
    P.intervalOf τ =
      let below : Finset (Fin q) := Finset.univ.filter fun j ↦ P.breakpoint j ≤ τ
      if h : below.Nonempty then below.max' h else ⟨0, NeZero.pos q⟩ := by rfl

/-- For `0 ≤ τ`, `P.breakpoint (P.intervalOf τ) ≤ τ`. -/
theorem TimePartition.breakpoint_intervalOf_le {q : ℕ} [NeZero q] (P : TimePartition q) {τ : ℝ}
    (hτ : 0 ≤ τ) : P.breakpoint (P.intervalOf τ) ≤ τ := by
  let below : Finset (Fin q) := Finset.univ.filter fun j ↦ P.breakpoint j ≤ τ
  have hne : below.Nonempty := ⟨⟨0, NeZero.pos q⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (P.breakpoint_zero (NeZero.pos q)).trans_le hτ⟩⟩
  have heq : P.intervalOf τ = below.max' hne := by simp [TimePartition.intervalOf_def, below, hne]
  rw [heq]; exact (Finset.mem_filter.mp (Finset.max'_mem below hne)).2

/-- For `0 ≤ τ` on any non-terminal interval `j.val + 1 < q`, `τ ∈ [μ_j, μ_{j+1})`. -/
theorem TimePartition.mem_Ico_of_intervalOf {q : ℕ} [NeZero q] (P : TimePartition q) {τ : ℝ}
    (hτ : 0 ≤ τ) (hsucc : (P.intervalOf τ).val + 1 < q) :
    τ ∈ Set.Ico (P.breakpoint (P.intervalOf τ))
      (P.breakpoint ⟨(P.intervalOf τ).val + 1, hsucc⟩) := by
  refine ⟨P.breakpoint_intervalOf_le hτ, ?_⟩
  let below : Finset (Fin q) := Finset.univ.filter fun j ↦ P.breakpoint j ≤ τ
  have hne : below.Nonempty := ⟨⟨0, NeZero.pos q⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (P.breakpoint_zero (NeZero.pos q)).trans_le hτ⟩⟩
  have heq : P.intervalOf τ = below.max' hne := by simp [TimePartition.intervalOf_def, below, hne]
  by_contra! hle
  have hmax : (⟨(P.intervalOf τ).val + 1, hsucc⟩ : Fin q) ≤ below.max' hne :=
    Finset.le_max' below _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
  rw [← heq] at hmax
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Fin.le_iff_val_le_val.mp hmax))

/-- Direct evaluation of `P.intervalOf τ` on `[μ_j, μ_{j+1})`. -/
theorem TimePartition.intervalOf_eq_of_mem_Ico {q : ℕ} [NeZero q] (P : TimePartition q)
    {j : Fin q} (hsucc : j.val + 1 < q) {τ : ℝ}
    (hτ : τ ∈ Set.Ico (P.breakpoint j) (P.breakpoint ⟨j.val + 1, hsucc⟩)) :
    P.intervalOf τ = j := by
  let below : Finset (Fin q) := Finset.univ.filter fun k ↦ P.breakpoint k ≤ τ
  have hj_mem : j ∈ below := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hτ.1⟩
  have hne : below.Nonempty := ⟨j, hj_mem⟩
  rw [TimePartition.intervalOf_def]; simp only [below, hne, ↓reduceDIte]
  refine le_antisymm (Finset.max'_le below hne j fun k hk ↦ ?_) (Finset.le_max' below j hj_mem)
  have hk_lt : k < ⟨j.val + 1, hsucc⟩ :=
    P.breakpoint_strictMono.lt_iff_lt.mp (((Finset.mem_filter.mp hk).2).trans_lt hτ.2)
  exact Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp (Fin.lt_def.mp hk_lt))

/-- Direct evaluation of `P.intervalOf τ` on the final interval `[μ_{q-1}, ∞)`. -/
theorem TimePartition.intervalOf_eq_last_of_le {q : ℕ} [NeZero q] (P : TimePartition q) {τ : ℝ}
    (hτ : P.breakpoint ⟨q - 1, Nat.sub_lt (NeZero.pos q) Nat.one_pos⟩ ≤ τ) :
    P.intervalOf τ = ⟨q - 1, Nat.sub_lt (NeZero.pos q) Nat.one_pos⟩ := by
  let last : Fin q := ⟨q - 1, Nat.sub_lt (NeZero.pos q) Nat.one_pos⟩
  let below : Finset (Fin q) := Finset.univ.filter fun k ↦ P.breakpoint k ≤ τ
  have hmem : last ∈ below := Finset.mem_filter.mpr ⟨Finset.mem_univ last, hτ⟩
  have hne : below.Nonempty := ⟨last, hmem⟩
  rw [TimePartition.intervalOf_def]; simp only [below, hne, ↓reduceDIte]
  refine le_antisymm (Finset.max'_le below hne last fun k _ ↦ ?_) (Finset.le_max' below last hmem)
  exact Fin.le_iff_val_le_val.mpr (by dsimp only [last]; have := k.isLt; omega)

/-- Time-dependent parametric routing policy indexed by interval `j` and type `t`. -/
abbrev TimeDepPolicy (q T M : ℕ) := Fin q → Fin T → Fin M → ℝ

/-- Simplex feasibility of a time-dependent routing policy across all intervals and types. -/
def IsTimeDepSimplexPolicy {q T M : ℕ} (P : TimeDepPolicy q T M) : Prop :=
  (∀ j t a, 0 ≤ P j t a) ∧ ∀ j t, ∑ a, P j t a = 1

theorem isTimeDepSimplexPolicy_def {q T M : ℕ} (P : TimeDepPolicy q T M) :
    IsTimeDepSimplexPolicy P = ((∀ j t a, 0 ≤ P j t a) ∧ ∀ j t, ∑ a, P j t a = 1) := by rfl

theorem isTimeDepSimplexPolicy_iff {q T M : ℕ} {P : TimeDepPolicy q T M} :
    IsTimeDepSimplexPolicy P ↔ (∀ j t a, 0 ≤ P j t a) ∧ ∀ j t, ∑ a, P j t a = 1 := by rfl

/-- `IsTimeDepSimplexPolicy P` holds iff each interval slice `P j` is a `IsSimplexPolicy`. -/
theorem isTimeDepSimplexPolicy_iff_forall {q T M : ℕ} {P : TimeDepPolicy q T M} :
    IsTimeDepSimplexPolicy P ↔ ∀ j, IsSimplexPolicy (P j) := by
  simp [isTimeDepSimplexPolicy_iff, isSimplexPolicy_iff, forall_and]

/-- Fractional allocation matrix induced by time-dependent policy `P` on `I`. -/
noncomputable def timeDepMatrix {q T M n : ℕ} [NeZero q] (P_time : TimePartition q)
    (P : TimeDepPolicy q T M) (I : TypedInputSequence T n) : Fin n → Fin M → ℝ :=
  fun i a ↦ P (P_time.intervalOf (I.arrivalTime i)) (I.typeIdx i) a

theorem timeDepMatrix_def {q T M n : ℕ} [NeZero q] (P_time : TimePartition q)
    (P : TimeDepPolicy q T M) (I : TypedInputSequence T n) :
    timeDepMatrix P_time P I =
      fun i a ↦ P (P_time.intervalOf (I.arrivalTime i)) (I.typeIdx i) a := by rfl

@[simp, grind =]
theorem timeDepMatrix_apply {q T M n : ℕ} [NeZero q] (P_time : TimePartition q)
    (P : TimeDepPolicy q T M) (I : TypedInputSequence T n) (i : Fin n) (a : Fin M) :
    timeDepMatrix P_time P I i a =
      P (P_time.intervalOf (I.arrivalTime i)) (I.typeIdx i) a := by rfl

/-- Expected travel cost of time-dependent policy `P` on `I`. -/
noncomputable def timeDepCost {M q T n : ℕ} [NeZero q] (S : ParallelNetwork M) (Θ : VotMenu T)
    (P_time : TimePartition q) (P : TimeDepPolicy q T M) (I : TypedInputSequence T n) : ℝ :=
  ∑ i, ∑ a,
    P (P_time.intervalOf (I.arrivalTime i)) (I.typeIdx i) a * Θ.vot (I.typeIdx i) * S.travelTime a

theorem timeDepCost_def {M q T n : ℕ} [NeZero q] (S : ParallelNetwork M) (Θ : VotMenu T)
    (P_time : TimePartition q) (P : TimeDepPolicy q T M) (I : TypedInputSequence T n) :
    timeDepCost S Θ P_time P I = ∑ i, ∑ a,
      P (P_time.intervalOf (I.arrivalTime i)) (I.typeIdx i) a *
        Θ.vot (I.typeIdx i) * S.travelTime a := by rfl

/-- `timeDepCost` equals `matrixCost` of `timeDepMatrix P_time P I`. -/
theorem timeDepCost_eq_matrixCost {M q T n : ℕ} [NeZero q] (S : ParallelNetwork M) (Θ : VotMenu T)
    (P_time : TimePartition q) (P : TimeDepPolicy q T M) (I : TypedInputSequence T n) :
    timeDepCost S Θ P_time P I =
      matrixCost S (I.toInputSequence Θ) (timeDepMatrix P_time P I) := by
  rw [timeDepCost_def, matrixCost_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [timeDepMatrix_apply, TypedInputSequence.toInputSequence_valueOfTime]; ring

/-- Single-instance competitive-ratio and capacity feasibility for time-dependent policy `P`. -/
def IsTimeDepInstanceFeasible {M q T n : ℕ} [NeZero q] (S : ParallelNetwork M) (Θ : VotMenu T)
    (P_time : TimePartition q) (I : TypedInputSequence T n) (P : TimeDepPolicy q T M)
    (α : ℝ) : Prop :=
  timeDepCost S Θ P_time P I ≤ α * optFracCost S (I.toInputSequence Θ) ∧
    ∀ a (l : Fin n),
      (∑ i, if I.arrivalTime l ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a)
        then P (P_time.intervalOf (I.arrivalTime i)) (I.typeIdx i) a else 0) ≤ S.capacity a

theorem isTimeDepInstanceFeasible_def {M q T n : ℕ} [NeZero q] (S : ParallelNetwork M)
    (Θ : VotMenu T) (P_time : TimePartition q) (I : TypedInputSequence T n)
    (P : TimeDepPolicy q T M) (α : ℝ) :
    IsTimeDepInstanceFeasible S Θ P_time I P α =
      (timeDepCost S Θ P_time P I ≤ α * optFracCost S (I.toInputSequence Θ) ∧
        ∀ a (l : Fin n),
          (∑ i, if I.arrivalTime l ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a)
            then P (P_time.intervalOf (I.arrivalTime i)) (I.typeIdx i) a else 0) ≤
            S.capacity a) := by rfl

theorem isTimeDepInstanceFeasible_iff {M q T n : ℕ} [NeZero q] {S : ParallelNetwork M}
    {Θ : VotMenu T} {P_time : TimePartition q} {I : TypedInputSequence T n}
    {P : TimeDepPolicy q T M} {α : ℝ} :
    IsTimeDepInstanceFeasible S Θ P_time I P α ↔
      timeDepCost S Θ P_time P I ≤ α * optFracCost S (I.toInputSequence Θ) ∧
        ∀ a (l : Fin n),
          (∑ i, if I.arrivalTime l ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a)
            then P (P_time.intervalOf (I.arrivalTime i)) (I.typeIdx i) a else 0) ≤
            S.capacity a := by rfl

/-- Any time-dependent simplex policy satisfying `IsTimeDepInstanceFeasible` induces a feasible
fractional allocation matrix. -/
theorem isFeasibleFractional_timeDepMatrix {M q T n : ℕ} [NeZero q] {S : ParallelNetwork M}
    {Θ : VotMenu T} {P_time : TimePartition q} {I : TypedInputSequence T n}
    {P : TimeDepPolicy q T M} {α : ℝ}
    (hP : IsTimeDepSimplexPolicy P) (hfeas : IsTimeDepInstanceFeasible S Θ P_time I P α) :
    IsFeasibleFractional S (I.toInputSequence Θ) (timeDepMatrix P_time P I) := by
  rw [isFeasibleFractional_iff]
  exact ⟨fun _ ↦ hP.2 _ _, fun _ a ↦ hP.1 _ _ a, fun a k ↦ by simpa using hfeas.2 a k⟩

/-- On any nonempty arrival sequence (`0 < n`), time-dependent LP feasibility forces `1 ≤ α`. -/
theorem one_le_of_isTimeDepInstanceFeasible {M q T n : ℕ} [NeZero q] {S : ParallelNetwork M}
    {Θ : VotMenu T} {P_time : TimePartition q} {I : TypedInputSequence T n}
    {P : TimeDepPolicy q T M} {α : ℝ} (hn : 0 < n)
    (hP : IsTimeDepSimplexPolicy P) (hfeas : IsTimeDepInstanceFeasible S Θ P_time I P α) :
    1 ≤ α := by
  have hx := isFeasibleFractional_timeDepMatrix hP hfeas
  have hpos := optFracCost_pos hn ((isFractionalFeasible_iff _ _).mpr ⟨_, hx⟩)
  have hle :
      1 * optFracCost S (I.toInputSequence Θ) ≤ α * optFracCost S (I.toInputSequence Θ) := by
    rw [one_mul]
    exact (optFracCost_le_matrixCost hx).trans
      ((timeDepCost_eq_matrixCost S Θ P_time P I).symm.trans_le hfeas.1)
  exact le_of_mul_le_mul_right hle hpos

/-- Feasibility of `(P, α)` for the `K`-sample time-dependent offline LP. -/
def IsTimeDepLPFeasible {M q T n K : ℕ} [NeZero q] (S : ParallelNetwork M) (Θ : VotMenu T)
    (P_time : TimePartition q) (ω : Fin K → TypedInputSequence T n)
    (P : TimeDepPolicy q T M) (α : ℝ) : Prop :=
  IsTimeDepSimplexPolicy P ∧ ∀ k : Fin K, IsTimeDepInstanceFeasible S Θ P_time (ω k) P α

theorem isTimeDepLPFeasible_def {M q T n K : ℕ} [NeZero q] (S : ParallelNetwork M) (Θ : VotMenu T)
    (P_time : TimePartition q) (ω : Fin K → TypedInputSequence T n)
    (P : TimeDepPolicy q T M) (α : ℝ) :
    IsTimeDepLPFeasible S Θ P_time ω P α =
      (IsTimeDepSimplexPolicy P ∧
        ∀ k : Fin K, IsTimeDepInstanceFeasible S Θ P_time (ω k) P α) := by rfl

theorem isTimeDepLPFeasible_iff {M q T n K : ℕ} [NeZero q] {S : ParallelNetwork M} {Θ : VotMenu T}
    {P_time : TimePartition q} {ω : Fin K → TypedInputSequence T n}
    {P : TimeDepPolicy q T M} {α : ℝ} :
    IsTimeDepLPFeasible S Θ P_time ω P α ↔
      IsTimeDepSimplexPolicy P ∧
        ∀ k : Fin K, IsTimeDepInstanceFeasible S Θ P_time (ω k) P α := by rfl

/-- Optimal objective value `α*_T` of the `K`-sample time-dependent offline LP. -/
noncomputable def timeDepOptAlpha {M q T n K : ℕ} [NeZero q] (S : ParallelNetwork M)
    (Θ : VotMenu T) (P_time : TimePartition q) (ω : Fin K → TypedInputSequence T n) : ℝ :=
  sInf {α : ℝ | ∃ P, IsTimeDepLPFeasible S Θ P_time ω P α}

theorem timeDepOptAlpha_def {M q T n K : ℕ} [NeZero q] (S : ParallelNetwork M) (Θ : VotMenu T)
    (P_time : TimePartition q) (ω : Fin K → TypedInputSequence T n) :
    timeDepOptAlpha S Θ P_time ω =
      sInf {α : ℝ | ∃ P, IsTimeDepLPFeasible S Θ P_time ω P α} := by rfl

/-- Constant-in-time embedding of a time-independent policy into `TimeDepPolicy q T M`
(Remark 2, `p_θ^j = p_θ` for all `j : Fin q`). -/
def embedTimeIndep (q : ℕ) {T M : ℕ} (p : TimeIndepPolicy T M) : TimeDepPolicy q T M := fun _ ↦ p

theorem embedTimeIndep_def (q : ℕ) {T M : ℕ} (p : TimeIndepPolicy T M) :
    embedTimeIndep q p = fun _ ↦ p := by rfl

@[simp, grind =]
theorem embedTimeIndep_apply (q : ℕ) {T M : ℕ} (p : TimeIndepPolicy T M) (j : Fin q) :
    embedTimeIndep q p j = p := by rfl

@[simp, grind =]
theorem isTimeDepSimplexPolicy_embedTimeIndep {q T M : ℕ} [NeZero q] (p : TimeIndepPolicy T M) :
    IsTimeDepSimplexPolicy (embedTimeIndep q p) ↔ IsSimplexPolicy p := by
  rw [isTimeDepSimplexPolicy_iff_forall]
  exact ⟨fun h ↦ h ⟨0, NeZero.pos q⟩, fun h _ ↦ h⟩

@[simp, grind =]
theorem timeDepCost_embedTimeIndep {M q T n : ℕ} [NeZero q] (S : ParallelNetwork M)
    (Θ : VotMenu T) (P_time : TimePartition q) (p : TimeIndepPolicy T M)
    (I : TypedInputSequence T n) :
    timeDepCost S Θ P_time (embedTimeIndep q p) I = timeIndepCost S Θ p I := by
  simp [timeDepCost_def, timeIndepCost_def]

@[simp, grind =]
theorem isTimeDepInstanceFeasible_embedTimeIndep_iff {M q T n : ℕ} [NeZero q]
    (S : ParallelNetwork M) (Θ : VotMenu T) (P_time : TimePartition q)
    (I : TypedInputSequence T n) (p : TimeIndepPolicy T M) (α : ℝ) :
    IsTimeDepInstanceFeasible S Θ P_time I (embedTimeIndep q p) α ↔
      IsTimeIndepInstanceFeasible S Θ I p α := by
  simp [isTimeDepInstanceFeasible_iff, isTimeIndepInstanceFeasible_iff]

@[simp, grind =]
theorem isTimeDepLPFeasible_embedTimeIndep_iff {M q T n K : ℕ} [NeZero q]
    (S : ParallelNetwork M) (Θ : VotMenu T) (P_time : TimePartition q)
    (ω : Fin K → TypedInputSequence T n) (p : TimeIndepPolicy T M) (α : ℝ) :
    IsTimeDepLPFeasible S Θ P_time ω (embedTimeIndep q p) α ↔
      IsTimeIndepLPFeasible S Θ ω p α := by
  simp [isTimeDepLPFeasible_iff, isTimeIndepLPFeasible_iff]

/-- Compactness attainment for the time-dependent offline LP: whenever the feasible policy set is
nonempty, there exists `PStar` attaining `timeDepOptAlpha S Θ P_time ω`. -/
theorem exists_opt_timeDepLP {M q T n K : ℕ} [NeZero q] {S : ParallelNetwork M} {Θ : VotMenu T}
    {P_time : TimePartition q} {ω : Fin K → TypedInputSequence T n}
    (hfeas : ({P : TimeDepPolicy q T M | ∃ α, IsTimeDepLPFeasible S Θ P_time ω P α}).Nonempty) :
    ∃ PStar, IsTimeDepLPFeasible S Θ P_time ω PStar (timeDepOptAlpha S Θ P_time ω) := by
  rcases hfeas with ⟨P₀, α₀, hP₀⟩
  have hcurried : ∀ (P : TimeDepPolicy q T M) (α : ℝ),
      IsTimeDepLPFeasible S Θ P_time ω P α ↔
        (((∀ u : Fin q × Fin T, ∀ a, 0 ≤ P u.1 u.2 a) ∧
            ∀ u : Fin q × Fin T, ∑ a, P u.1 u.2 a = 1) ∧
          ∀ k : Fin K,
            (∑ i, ∑ a, P (P_time.intervalOf ((ω k).arrivalTime i)) ((ω k).typeIdx i) a *
                Θ.vot ((ω k).typeIdx i) * S.travelTime a) ≤
              α * optFracCost S ((ω k).toInputSequence Θ) ∧
            ∀ a (l : Fin n),
              (∑ i, if (ω k).arrivalTime l ∈
                  Set.Icc ((ω k).arrivalTime i) ((ω k).arrivalTime i + S.travelTime a)
                then P (P_time.intervalOf ((ω k).arrivalTime i)) ((ω k).typeIdx i) a else 0) ≤
                S.capacity a) := fun P α ↦ by
    simp [isTimeDepLPFeasible_iff, isTimeDepSimplexPolicy_iff, isTimeDepInstanceFeasible_iff,
      timeDepCost_def, Prod.forall]
  have hset_eq : {α : ℝ | ∃ P, IsTimeDepLPFeasible S Θ P_time ω P α} =
      {α : ℝ | ∃ π : Fin q × Fin T → Fin M → ℝ, ((∀ u a, 0 ≤ π u a) ∧ ∀ u, ∑ a, π u a = 1) ∧
        ∀ k : Fin K,
          (∑ i, ∑ a, π (P_time.intervalOf ((ω k).arrivalTime i), (ω k).typeIdx i) a *
              Θ.vot ((ω k).typeIdx i) * S.travelTime a) ≤
            α * optFracCost S ((ω k).toInputSequence Θ) ∧
          ∀ a (l : Fin n),
            (∑ i, if (ω k).arrivalTime l ∈
                Set.Icc ((ω k).arrivalTime i) ((ω k).arrivalTime i + S.travelTime a)
              then π (P_time.intervalOf ((ω k).arrivalTime i), (ω k).typeIdx i) a else 0) ≤
              S.capacity a} := by
    ext α; simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨P, hP⟩ ↦ ⟨fun u ↦ P u.1 u.2, (hcurried P α).mp hP⟩,
      fun ⟨π, hπ⟩ ↦ ⟨fun j t ↦ π (j, t), (hcurried (fun j t ↦ π (j, t)) α).mpr hπ⟩⟩
  rcases exists_opt_indexedSimplexLP (ι := Fin q × Fin T) S Θ ω
      (fun k i ↦ (P_time.intervalOf ((ω k).arrivalTime i), (ω k).typeIdx i))
      ⟨fun u ↦ P₀ u.1 u.2, α₀, (hcurried P₀ α₀).mp hP₀⟩ with ⟨πStar, hπStar⟩
  refine ⟨fun j t ↦ πStar (j, t), ?_⟩
  rw [timeDepOptAlpha_def, hset_eq]
  exact (hcurried (fun j t ↦ πStar (j, t)) _).mpr hπStar

/-- **Remark 2**: whenever the time-independent offline LP is
feasible on `ω`, `timeDepOptAlpha S Θ P_time ω ≤ timeIndepOptAlpha S Θ ω`. -/
theorem timeDepOptAlpha_le_timeIndepOptAlpha {M q T n K : ℕ} [NeZero q] (S : ParallelNetwork M)
    (Θ : VotMenu T) (P_time : TimePartition q) (ω : Fin K → TypedInputSequence T n)
    (hfeas : ({p : TimeIndepPolicy T M | ∃ α, IsTimeIndepLPFeasible S Θ ω p α}).Nonempty) :
    timeDepOptAlpha S Θ P_time ω ≤ timeIndepOptAlpha S Θ ω := by
  rcases exists_opt_timeIndepLP hfeas with ⟨pStar, hpStar⟩
  have hTD := (isTimeDepLPFeasible_embedTimeIndep_iff S Θ P_time ω pStar _).mpr hpStar
  by_cases hKn : 0 < K ∧ 0 < n
  · rw [timeDepOptAlpha_def]
    exact csInf_le ⟨1, fun _ ⟨_, hPs, hPk⟩ ↦
      one_le_of_isTimeDepInstanceFeasible hKn.2 hPs (hPk ⟨0, hKn.1⟩)⟩
      ⟨embedTimeIndep q pStar, hTD⟩
  · have huniv_TI : {α : ℝ | ∃ p, IsTimeIndepLPFeasible S Θ ω p α} = Set.univ :=
      Set.eq_univ_of_forall fun α ↦ ⟨pStar, hpStar.1, fun k ↦ by
        have hn0 : n = 0 := Nat.eq_zero_of_not_pos fun hn ↦ hKn ⟨Nat.zero_lt_of_lt k.isLt, hn⟩
        subst hn0
        exact ⟨by simp [timeIndepCost_def, optFracCost_zero_users S Θ (ω k)],
          fun _ l ↦ Fin.elim0 l⟩⟩
    have huniv_TD : {α : ℝ | ∃ P, IsTimeDepLPFeasible S Θ P_time ω P α} = Set.univ :=
      Set.eq_univ_of_forall fun α ↦ by
        rcases Set.eq_univ_iff_forall.mp huniv_TI α with ⟨p, hp⟩
        exact ⟨embedTimeIndep q p, (isTimeDepLPFeasible_embedTimeIndep_iff _ _ _ _ _ _).mpr hp⟩
    rw [timeDepOptAlpha_def, timeIndepOptAlpha_def, huniv_TD, huniv_TI]

/-- Under slack capacity (`∃ a, n ≤ S.capacity a`), Remark 2 holds unconditionally. -/
theorem timeDepOptAlpha_le_timeIndepOptAlpha_of_slack {M q T n K : ℕ} [NeZero M] [NeZero q]
    (S : ParallelNetwork M) (Θ : VotMenu T) (P_time : TimePartition q)
    (ω : Fin K → TypedInputSequence T n) (hslack : ∃ a : Fin M, n ≤ S.capacity a) :
    timeDepOptAlpha S Θ P_time ω ≤ timeIndepOptAlpha S Θ ω := by
  rcases exists_timeIndepLPFeasible_of_slack S Θ ω hslack with ⟨a, ha⟩
  exact timeDepOptAlpha_le_timeIndepOptAlpha S Θ P_time ω ⟨constArcPolicy a, _, ha⟩

/-- Strict improvement of the time-dependent offline LP over the time-independent offline LP on a
2-arc, 1-type, 2-interval (`[0, 10)` congested, `[10, ∞)` uncongested) training sample. -/
theorem exists_timeDepOptAlpha_lt_timeIndepOptAlpha :
    ∃ (S : ParallelNetwork 2) (Θ : VotMenu 1) (P_time : TimePartition 2)
      (ω : Fin 1 → TypedInputSequence 1 3),
      P_time.breakpoint = ![0, 10] ∧
        ({p : TimeIndepPolicy 1 2 | ∃ α, IsTimeIndepLPFeasible S Θ ω p α}).Nonempty ∧
        timeDepOptAlpha S Θ P_time ω < timeIndepOptAlpha S Θ ω := by
  let S : ParallelNetwork 2 :=
    { capacity := ![1, 3], travelTime := ![1, 2]
      travelTime_pos := fun a ↦ by fin_cases a <;> norm_num
      travelTime_mono := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢ }
  let Θ : VotMenu 1 :=
    { vot := ![1], vot_pos := fun t ↦ by fin_cases t; norm_num
      vot_injective := fun t₁ t₂ _ ↦ Subsingleton.elim t₁ t₂ }
  let P_time : TimePartition 2 :=
    { breakpoint := ![0, 10]
      breakpoint_strictMono := fun j₁ j₂ h ↦ by fin_cases j₁ <;> fin_cases j₂ <;> simp at h ⊢
      breakpoint_zero := fun _ ↦ rfl }
  let I : TypedInputSequence 1 3 :=
    { typeIdx := fun _ ↦ 0, arrivalTime := ![0, 1 / 2, 10]
      arrivalTime_strictMono := fun i₁ i₂ h ↦ by
        (fin_cases i₁ <;> fin_cases i₂ <;> simp [Fin.lt_def] at h ⊢); norm_num
      arrivalTime_zero := fun _ ↦ rfl }
  let ω : Fin 1 → TypedInputSequence 1 3 := fun _ ↦ I
  rcases exists_timeIndepLPFeasible_of_slack S Θ ω ⟨1, by simp [S]⟩ with ⟨a₀, ha₀⟩
  have hTI_ne : ({p : TimeIndepPolicy 1 2 | ∃ α, IsTimeIndepLPFeasible S Θ ω p α}).Nonempty :=
    ⟨constArcPolicy a₀, _, ha₀⟩
  have hj0 : P_time.intervalOf 0 = 0 :=
    P_time.intervalOf_eq_of_mem_Ico (by decide) (by simp [P_time])
  have hj1 : P_time.intervalOf 2⁻¹ = 0 :=
    P_time.intervalOf_eq_of_mem_Ico (by decide) (by simp [P_time]; norm_num)
  have hj2 : P_time.intervalOf 10 = 1 := P_time.intervalOf_eq_last_of_le (by simp [P_time])
  let P_good : TimeDepPolicy 2 1 2 :=
    fun j _ a ↦ if j = 0 then (1 : ℝ) / 2 else if a = 0 then 1 else 0
  have hP_simp : IsTimeDepSimplexPolicy P_good := ⟨fun j t a ↦ by
    fin_cases j <;> fin_cases t <;> fin_cases a <;> norm_num [P_good], fun j t ↦ by
    fin_cases j <;> fin_cases t <;> norm_num [P_good, Fin.sum_univ_two]⟩
  have hP_cap : ∀ (a : Fin 2) (l : Fin 3),
      (∑ i : Fin 3,
        if I.arrivalTime l ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a)
        then P_good (P_time.intervalOf (I.arrivalTime i)) (I.typeIdx i) a else 0) ≤
        S.capacity a := fun a l ↦ by
    fin_cases a <;> fin_cases l <;>
      simp [Fin.sum_univ_three, P_good, I, S, hj0, hj1, hj2] <;> norm_num
  have hx_good : IsFeasibleFractional S (I.toInputSequence Θ) (timeDepMatrix P_time P_good I) := by
    rw [isFeasibleFractional_iff]
    refine ⟨fun i ↦ ?_, fun i a ↦ ?_, fun a l ↦ by simpa using hP_cap a l⟩
    · simpa using hP_simp.2 (P_time.intervalOf (I.arrivalTime i)) (I.typeIdx i)
    · simpa using hP_simp.1 (P_time.intervalOf (I.arrivalTime i)) (I.typeIdx i) a
  have hgood_cost : timeDepCost S Θ P_time P_good I = 4 := by
    rw [timeDepCost_def]
    simp [Fin.sum_univ_three, Fin.sum_univ_two, P_good, I, Θ, S, hj0, hj1, hj2]; norm_num
  have hopt_eq : optFracCost S (I.toInputSequence Θ) = 4 := by
    refine le_antisymm ((optFracCost_le_matrixCost hx_good).trans_eq
      ((timeDepCost_eq_matrixCost S Θ P_time P_good I).symm.trans hgood_cost)) ?_
    rw [le_optFracCost_iff ((isFractionalFeasible_iff _ _).mpr ⟨_, hx_good⟩)]
    intro x hx; rw [isFeasibleFractional_iff] at hx; rcases hx with ⟨hsum, _, hcap⟩
    have hs0 := hsum 0; have hs1 := hsum 1; have hs2 := hsum 2
    simp only [Fin.sum_univ_two] at hs0 hs1 hs2
    have hc01 := hcap 0 1; have hc02 := hcap 0 2
    simp only [Fin.sum_univ_three, TypedInputSequence.toInputSequence_arrivalTime, I, S,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Set.mem_Icc] at hc01 hc02
    norm_num at hc01 hc02
    rw [matrixCost_def]
    simp only [Fin.sum_univ_three, Fin.sum_univ_two,
      TypedInputSequence.toInputSequence_valueOfTime, I, Θ, S, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linarith
  have hTD_le : timeDepOptAlpha S Θ P_time ω ≤ 1 := by
    rw [timeDepOptAlpha_def]
    refine csInf_le ⟨1, fun _ ⟨_, hPs, hPk⟩ ↦
      one_le_of_isTimeDepInstanceFeasible (by decide) hPs (hPk 0)⟩ ⟨P_good, hP_simp, fun k ↦ ?_⟩
    fin_cases k; exact ⟨by dsimp only [ω]; linarith [hgood_cost, hopt_eq], hP_cap⟩
  have hTI_ge : (9 : ℝ) / 8 ≤ timeIndepOptAlpha S Θ ω := by
    rw [timeIndepOptAlpha_def]
    refine le_csInf (by rcases hTI_ne with ⟨p, α, h⟩; exact ⟨α, p, h⟩) ?_
    rintro α ⟨p, hp_simp, hp_k⟩
    have hp_sum := hp_simp.2 0; simp only [Fin.sum_univ_two] at hp_sum
    have h0 := hp_k 0; dsimp only [ω] at h0
    have hc01 := h0.2 0 1
    simp only [Fin.sum_univ_three, I, S, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Set.mem_Icc] at hc01
    norm_num at hc01
    have hcost := h0.1; rw [hopt_eq, timeIndepCost_def] at hcost
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, I, Θ, S, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hcost
    linarith
  exact ⟨S, Θ, P_time, ω, rfl, hTI_ne, by linarith⟩

/-! ### Finite combinatorial constraint menu (`otrConstraintProfile`) & Bay Area parameters -/

/-- Finite combinatorial profile `(typeIdx, overlapBool)` of a typed arrival sequence `I`. -/
noncomputable def otrConstraintProfile {M : ℕ} (S : ParallelNetwork M) {T n : ℕ}
    (I : TypedInputSequence T n) : (Fin n → Fin T) × (Fin M → Fin n → Fin n → Bool) :=
  (I.typeIdx, fun a l i ↦
    decide (I.arrivalTime l ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a)))

theorem otrConstraintProfile_def {M : ℕ} (S : ParallelNetwork M) {T n : ℕ}
    (I : TypedInputSequence T n) :
    otrConstraintProfile S I = (I.typeIdx, fun a l i ↦ decide
      (I.arrivalTime l ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a))) := by
  rfl

@[simp, grind =]
theorem otrConstraintProfile_fst {M : ℕ} (S : ParallelNetwork M) {T n : ℕ}
    (I : TypedInputSequence T n) : (otrConstraintProfile S I).1 = I.typeIdx := by rfl

@[simp, grind =]
theorem otrConstraintProfile_snd {M : ℕ} (S : ParallelNetwork M) {T n : ℕ}
    (I : TypedInputSequence T n) (a : Fin M) (l i : Fin n) :
    (otrConstraintProfile S I).2 a l i = decide
      (I.arrivalTime l ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime a)) := by
  rfl

private lemma otrConstraintProfile_eq_unpack {M T n : ℕ} {S : ParallelNetwork M}
    {I₁ I₂ : TypedInputSequence T n} (h : otrConstraintProfile S I₁ = otrConstraintProfile S I₂) :
    I₁.typeIdx = I₂.typeIdx ∧ ∀ (a : Fin M) (l i : Fin n),
      (I₁.arrivalTime l ∈ Set.Icc (I₁.arrivalTime i) (I₁.arrivalTime i + S.travelTime a) ↔
        I₂.arrivalTime l ∈ Set.Icc (I₂.arrivalTime i) (I₂.arrivalTime i + S.travelTime a)) := by
  refine ⟨by rw [← otrConstraintProfile_fst S I₁, h, otrConstraintProfile_fst], fun a l i ↦ ?_⟩
  have hbool := congr_fun (congr_fun (congr_fun (congr_arg Prod.snd h) a) l) i
  rw [otrConstraintProfile_snd, otrConstraintProfile_snd, decide_eq_decide] at hbool
  exact hbool

/-- Equal combinatorial constraint profiles induce identical fractional LP feasibility sets. -/
theorem isFeasibleFractional_iff_of_otrConstraintProfile_eq {M T n : ℕ} {S : ParallelNetwork M}
    (Θ : VotMenu T) {I₁ I₂ : TypedInputSequence T n}
    (h : otrConstraintProfile S I₁ = otrConstraintProfile S I₂) (x : Fin n → Fin M → ℝ) :
    IsFeasibleFractional S (I₁.toInputSequence Θ) x ↔
      IsFeasibleFractional S (I₂.toInputSequence Θ) x := by
  rcases otrConstraintProfile_eq_unpack h with ⟨_, hwin⟩
  rw [isFeasibleFractional_iff, isFeasibleFractional_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun a k ↦ ?_
  simp only [TypedInputSequence.toInputSequence_arrivalTime]
  have hsum :
      (∑ i, if I₁.arrivalTime k ∈ Set.Icc (I₁.arrivalTime i) (I₁.arrivalTime i + S.travelTime a)
        then x i a else 0) =
      (∑ i, if I₂.arrivalTime k ∈ Set.Icc (I₂.arrivalTime i) (I₂.arrivalTime i + S.travelTime a)
        then x i a else 0) :=
    Finset.sum_congr rfl fun i _ ↦ if_congr (hwin a k i) rfl rfl
  rw [hsum]

/-- Equal combinatorial constraint profiles induce equal optimal fractional LP costs. -/
theorem optFracCost_eq_of_otrConstraintProfile_eq {M T n : ℕ} {S : ParallelNetwork M}
    (Θ : VotMenu T) {I₁ I₂ : TypedInputSequence T n}
    (h : otrConstraintProfile S I₁ = otrConstraintProfile S I₂) :
    optFracCost S (I₁.toInputSequence Θ) = optFracCost S (I₂.toInputSequence Θ) := by
  rcases otrConstraintProfile_eq_unpack h with ⟨htype, _⟩
  have hmat : matrixCost S (I₁.toInputSequence Θ) = matrixCost S (I₂.toInputSequence Θ) := by
    funext x; rw [matrixCost_def, matrixCost_def]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ by simp [htype]
  have hset : {x | IsFeasibleFractional S (I₁.toInputSequence Θ) x} =
      {x | IsFeasibleFractional S (I₂.toInputSequence Θ) x} :=
    Set.ext fun x ↦ isFeasibleFractional_iff_of_otrConstraintProfile_eq Θ h x
  rw [optFracCost_def, optFracCost_def, hmat, hset]

/-- Equal combinatorial constraint profiles induce equal time-independent policy travel costs. -/
theorem timeIndepCost_eq_of_otrConstraintProfile_eq {M T n : ℕ} {S : ParallelNetwork M}
    (Θ : VotMenu T) (p : TimeIndepPolicy T M) {I₁ I₂ : TypedInputSequence T n}
    (h : otrConstraintProfile S I₁ = otrConstraintProfile S I₂) :
    timeIndepCost S Θ p I₁ = timeIndepCost S Θ p I₂ := by
  simp [timeIndepCost_def, (otrConstraintProfile_eq_unpack h).1]

/-- Across all continuous arrival sequences `I`, `IsTimeIndepInstanceFeasible S Θ I p α` factors
through the finite combinatorial type `(Fin n → Fin T) × (Fin M → Fin n → Fin n → Bool)`. -/
theorem isTimeIndepInstanceFeasible_iff_of_otrConstraintProfile_eq {M T n : ℕ}
    {S : ParallelNetwork M} (Θ : VotMenu T) {I₁ I₂ : TypedInputSequence T n}
    (h : otrConstraintProfile S I₁ = otrConstraintProfile S I₂) (p : TimeIndepPolicy T M)
    (α : ℝ) :
    IsTimeIndepInstanceFeasible S Θ I₁ p α ↔ IsTimeIndepInstanceFeasible S Θ I₂ p α := by
  rcases otrConstraintProfile_eq_unpack h with ⟨htype, hwin⟩
  rw [isTimeIndepInstanceFeasible_iff, isTimeIndepInstanceFeasible_iff,
    timeIndepCost_eq_of_otrConstraintProfile_eq Θ p h,
    optFracCost_eq_of_otrConstraintProfile_eq Θ h]
  refine and_congr_right fun _ ↦ forall₂_congr fun a l ↦ ?_
  have hsum :
      (∑ i, if I₁.arrivalTime l ∈ Set.Icc (I₁.arrivalTime i) (I₁.arrivalTime i + S.travelTime a)
        then p (I₁.typeIdx i) a else 0) =
      (∑ i, if I₂.arrivalTime l ∈ Set.Icc (I₂.arrivalTime i) (I₂.arrivalTime i + S.travelTime a)
        then p (I₂.typeIdx i) a else 0) :=
    Finset.sum_congr rfl fun i _ ↦ if_congr (hwin a l i) (by rw [htype]) rfl
  rw [hsum]

/-- Three-type San Francisco Bay Area value-of-time menu `(1, 9, 20)` from Table 1. -/
noncomputable def bayAreaVotMenu : VotMenu 3 where
  vot := ![1, 9, 20]
  vot_pos t := by fin_cases t <;> norm_num
  vot_injective t₁ t₂ h := by fin_cases t₁ <;> fin_cases t₂ <;> simp at h ⊢

theorem bayAreaVotMenu_def : bayAreaVotMenu.vot = ![1, 9, 20] := by rfl

@[simp, grind =]
theorem bayAreaVotMenu_vot : bayAreaVotMenu.vot = ![1, 9, 20] := by rfl

/-- Five-interval San Francisco Bay Area time partition `[0, 14), [14, 28), [28, 42), [42, 56),
[56, ∞)` from Table 3. -/
noncomputable def bayAreaTimePartition : TimePartition 5 where
  breakpoint := ![0, 14, 28, 42, 56]
  breakpoint_strictMono j₁ j₂ h := by
    fin_cases j₁ <;> fin_cases j₂ <;> simp [Fin.lt_def] at h ⊢ <;> norm_num
  breakpoint_zero _ := rfl

theorem bayAreaTimePartition_def :
    bayAreaTimePartition.breakpoint = ![0, 14, 28, 42, 56] := by rfl

@[simp, grind =]
theorem bayAreaTimePartition_breakpoint :
    bayAreaTimePartition.breakpoint = ![0, 14, 28, 42, 56] := by rfl

end Papers.arxiv_2109_08706
