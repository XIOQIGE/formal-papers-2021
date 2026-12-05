module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Li, Mohamad Assaad, "Distributed
   Zeroth-Order Stochastic Optimization in Time-varying Networks", arXiv:2105.12597 (v1),
   https://arxiv.org/abs/2105.12597. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Papers.arxiv_2105_12597.Defs
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.Probability.Independence.Basic

/-!
# Distributed Zeroth-Order Stochastic Optimization: Iteration, Averages, and Filtration

Formalization of Algorithm 1 (`dzoscoIter`, `dzoscoBoxIter`, `dzoscoBallIter`), node and
temporal-node averages (`nodeAvg`, `timeNodeAvg`), feasibility and query-safety invariants, and
the natural history filtration (`iterHistorySigma`) for Wenjie Li and Mohamad Assaad,
*Distributed Zeroth-Order Stochastic Optimization in Time-varying Networks* (`arXiv:2105.12597v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_12597.dzoscoIter`, `Papers.arxiv_2105_12597.dzoscoBoxIter`,
  `Papers.arxiv_2105_12597.dzoscoBallIter`
* `Papers.arxiv_2105_12597.dzoscoIter_mem`,
  `Papers.arxiv_2105_12597.dzoscoBoxIter_mem_and_query_mem`,
  `Papers.arxiv_2105_12597.dzoscoBallIter_mem_and_query_mem`
* `Papers.arxiv_2105_12597.nodeAvg`, `Papers.arxiv_2105_12597.timeNodeAvg`,
  `Papers.arxiv_2105_12597.norm_nodeAvg_sub_sq_le`
* `Papers.arxiv_2105_12597.iterHistorySigma`,
  `Papers.arxiv_2105_12597.measurable_dzoscoIter_iterHistorySigma`,
  `Papers.arxiv_2105_12597.indep_step_iterHistorySigma_of_iIndepFun`

## Source correspondence

* Section III.B, Algorithm 1 (`arxiv_siam.tex`, lines 406–447):
  `dzoscoIter`, `dzoscoBoxIter`, `dzoscoBallIter`, `nodeAvg`.
* Section IV.A & Appendices C, G (`arxiv_siam.tex`, lines 479, 907, 916, 1150):
  `timeNodeAvg`, `norm_nodeAvg_sub_sq_le`.

## Formalization notes

* In Section IV.A (`arxiv_siam.tex`, line 479), the inline shorthand omits `1 / N` in `θ̄^(T)`,
  whereas Appendices C and G (`arxiv_siam.tex`, lines 907, 1150) use the normalized node-and-time
  average `(N * T)⁻¹ • ∑_{t=1}^T ∑_{i=1}^N θ_i(t)`, formalized as `timeNodeAvg`.
-/

public section
noncomputable section

open Finset Filter MeasureTheory Metric Module ProbabilityTheory Set Topology
open scoped ENNReal NNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2105_12597

/-! ### D-ZOSCO Iteration, Averages, and Natural History Filtration -/

section AlgorithmAndFiltration

/-- 1-based D-ZOSCO distributed projected trajectory (`arxiv_siam.tex`, lines 409–436):
initialized at `0` at `t = 1` (and `t = 0`), and updated for `t ≥ 1` via
`θ_i(t + 1) = metricProj (Kseq (t + 1)) (∑_j A_{i,j}(t) θ_j(t) - α_t ĝ_i(t))`. -/
def dzoscoIter {N M : ℕ} {Ω Ξ : Type*}
    (Kseq : ℕ → Set (EuclideanSpace ℝ (Fin M)))
    (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ)
    (α β : ℕ → ℝ)
    (ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M))
    (ξ : Fin N → ℕ → Ω → Ξ) :
    ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin M)
  | 0, _, _ => 0
  | 1, _, _ => 0
  | t + 2, ω, i =>
      let θt := dzoscoIter Kseq A F α β ν ξ (t + 1) ω
      Optimization.metricProj (Kseq (t + 2))
        (∑ j : Fin N, A (t + 1) i j • θt j -
          α (t + 1) • singlePointGradEst (F i) (β (t + 1)) (θt i)
            (ν i (t + 1) ω) (ξ i (t + 1) ω))

@[simp, grind =]
theorem dzoscoIter_zero {N M : ℕ} {Ω Ξ : Type*}
    (Kseq : ℕ → Set (EuclideanSpace ℝ (Fin M)))
    (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ)
    (α β : ℕ → ℝ)
    (ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M))
    (ξ : Fin N → ℕ → Ω → Ξ) (ω : Ω) (i : Fin N) :
    dzoscoIter Kseq A F α β ν ξ 0 ω i = 0 := by rfl

/-- Initialization `dzoscoIter ... 1 ω i = 0` at `t = 1` (`arxiv_siam.tex`, line 424). -/
@[simp, grind =]
theorem dzoscoIter_one {N M : ℕ} {Ω Ξ : Type*}
    (Kseq : ℕ → Set (EuclideanSpace ℝ (Fin M)))
    (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ)
    (α β : ℕ → ℝ)
    (ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M))
    (ξ : Fin N → ℕ → Ω → Ξ) (ω : Ω) (i : Fin N) :
    dzoscoIter Kseq A F α β ν ξ 1 ω i = 0 := by rfl

/-- Step recurrence of `dzoscoIter` for every `t ≥ 1` (`arxiv_siam.tex`, line 409). -/
theorem dzoscoIter_succ_of_one_le {N M : ℕ} {Ω Ξ : Type*}
    (Kseq : ℕ → Set (EuclideanSpace ℝ (Fin M)))
    (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ)
    (α β : ℕ → ℝ)
    (ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M))
    (ξ : Fin N → ℕ → Ω → Ξ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) (i : Fin N) :
    dzoscoIter Kseq A F α β ν ξ (t + 1) ω i =
      Optimization.metricProj (Kseq (t + 1))
        (∑ j : Fin N, A t i j • dzoscoIter Kseq A F α β ν ξ t ω j -
          α t • singlePointGradEst (F i) (β t) (dzoscoIter Kseq A F α β ν ξ t ω i)
            (ν i t ω) (ξ i t ω)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

/-- Specialization of `dzoscoIter` to the Minkowski box-eroded sets `t ↦ erodedSet K V (β t)`. -/
def dzoscoBoxIter {N M : ℕ} {Ω Ξ : Type*}
    (K : Set (EuclideanSpace ℝ (Fin M))) (V : ℝ)
    (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ)
    (α β : ℕ → ℝ)
    (ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M))
    (ξ : Fin N → ℕ → Ω → Ξ) :
    ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin M) :=
  dzoscoIter (fun t ↦ erodedSet K V (β t)) A F α β ν ξ

/-- Definitional unfolding of `dzoscoBoxIter`. -/
theorem dzoscoBoxIter_def {N M : ℕ} {Ω Ξ : Type*}
    (K : Set (EuclideanSpace ℝ (Fin M))) (V : ℝ)
    (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ)
    (α β : ℕ → ℝ)
    (ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M))
    (ξ : Fin N → ℕ → Ω → Ξ) :
    dzoscoBoxIter K V A F α β ν ξ =
      dzoscoIter (fun t ↦ erodedSet K V (β t)) A F α β ν ξ := by rfl

/-- Specialization of `dzoscoIter` to constant step-sizes `α₀, β₀` and unit-sphere eroded set
`ballErodedSet K β₀`. -/
def dzoscoBallIter {N M : ℕ} {Ω Ξ : Type*}
    (K : Set (EuclideanSpace ℝ (Fin M)))
    (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ)
    (α₀ β₀ : ℝ)
    (ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M))
    (ξ : Fin N → ℕ → Ω → Ξ) :
    ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin M) :=
  dzoscoIter (fun _ ↦ ballErodedSet K β₀) A F (fun _ ↦ α₀) (fun _ ↦ β₀) ν ξ

/-- Definitional unfolding of `dzoscoBallIter`. -/
theorem dzoscoBallIter_def {N M : ℕ} {Ω Ξ : Type*}
    (K : Set (EuclideanSpace ℝ (Fin M)))
    (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ)
    (α₀ β₀ : ℝ)
    (ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M))
    (ξ : Fin N → ℕ → Ω → Ξ) :
    dzoscoBallIter K A F α₀ β₀ ν ξ =
      dzoscoIter (fun _ ↦ ballErodedSet K β₀) A F (fun _ ↦ α₀) (fun _ ↦ β₀) ν ξ := by rfl

/-- Feasibility of `dzoscoIter`: if `0 ∈ Kseq 1` and `(Kseq t)` is nonempty, closed, and convex for
all `t ≥ 2`, then `dzoscoIter Kseq A F α β ν ξ t ω i ∈ Kseq t` for every `t ≥ 1`. -/
theorem dzoscoIter_mem {N M : ℕ} {Ω Ξ : Type*}
    {Kseq : ℕ → Set (EuclideanSpace ℝ (Fin M))}
    (h0 : (0 : EuclideanSpace ℝ (Fin M)) ∈ Kseq 1)
    (hKseq : ∀ t, 2 ≤ t → (Kseq t).Nonempty ∧ IsClosed (Kseq t) ∧ Convex ℝ (Kseq t))
    (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ)
    (α β : ℕ → ℝ)
    (ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M))
    (ξ : Fin N → ℕ → Ω → Ξ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) (i : Fin N) :
    dzoscoIter Kseq A F α β ν ξ t ω i ∈ Kseq t := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · simpa using h0
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ t by omega)
    rw [show m + 2 = (m + 1) + 1 by omega, dzoscoIter_succ_of_one_le _ _ _ _ _ _ _ (by omega)]
    obtain ⟨hne, hcl, hcv⟩ := hKseq ((m + 1) + 1) (by omega)
    exact Optimization.metricProj_mem hne hcl hcv _

/-- Feasibility and query safety of `dzoscoBoxIter` for nonincreasing nonnegative `β`. -/
theorem dzoscoBoxIter_mem_and_query_mem {N M : ℕ} {Ω Ξ : Type*}
    {K : Set (EuclideanSpace ℝ (Fin M))} {V : ℝ}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {β : ℕ → ℝ} (h0 : (0 : EuclideanSpace ℝ (Fin M)) ∈ erodedSet K V (β 1))
    (hβ_anti : ∀ s, 1 ≤ s → 0 ≤ β (s + 1) ∧ β (s + 1) ≤ β s)
    (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ)
    (α : ℕ → ℝ)
    (ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M))
    (ξ : Fin N → ℕ → Ω → Ξ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) (i : Fin N) :
    dzoscoBoxIter K V A F α β ν ξ t ω i ∈ erodedSet K V (β t) ∧
      (ν i t ω ∈ perturbationBox M V →
        dzoscoBoxIter K V A F α β ν ξ t ω i + β t • ν i t ω ∈ K) := by
  have h0_all : ∀ s, 1 ≤ s → (0 : EuclideanSpace ℝ (Fin M)) ∈ erodedSet K V (β s) := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact h0
    | succ s hs ih =>
      exact erodedSet_antitone_beta (hβ_anti s hs).1 (hβ_anti s hs).2 ih
  have hmem : dzoscoBoxIter K V A F α β ν ξ t ω i ∈ erodedSet K V (β t) := by
    rw [dzoscoBoxIter_def]
    exact dzoscoIter_mem h0 (fun s hs ↦ ⟨⟨0, h0_all s (by omega)⟩,
      isClosed_erodedSet hK_closed V (β s), convex_erodedSet hK_conv V (β s)⟩)
      A F α β ν ξ ht ω i
  exact ⟨hmem, fun hν ↦ add_smul_mem_of_mem_erodedSet hmem hν⟩

/-- Feasibility and query safety of `dzoscoBallIter` on `ballErodedSet K β₀`. -/
theorem dzoscoBallIter_mem_and_query_mem {N M : ℕ} {Ω Ξ : Type*}
    {K : Set (EuclideanSpace ℝ (Fin M))} {β₀ : ℝ}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (h0 : (0 : EuclideanSpace ℝ (Fin M)) ∈ ballErodedSet K β₀)
    (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ)
    (α₀ : ℝ)
    (ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M))
    (ξ : Fin N → ℕ → Ω → Ξ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) (i : Fin N) :
    dzoscoBallIter K A F α₀ β₀ ν ξ t ω i ∈ ballErodedSet K β₀ ∧
      (‖ν i t ω‖ = 1 → dzoscoBallIter K A F α₀ β₀ ν ξ t ω i + β₀ • ν i t ω ∈ K) := by
  have hmem : dzoscoBallIter K A F α₀ β₀ ν ξ t ω i ∈ ballErodedSet K β₀ := by
    rw [dzoscoBallIter_def]
    exact dzoscoIter_mem h0 (fun _ _ ↦ ⟨⟨0, h0⟩, isClosed_ballErodedSet hK_closed β₀,
      convex_ballErodedSet hK_conv β₀⟩) A F (fun _ ↦ α₀) (fun _ ↦ β₀) ν ξ ht ω i
  exact ⟨hmem, fun hν ↦ add_smul_mem_of_mem_ballErodedSet hmem hν⟩

/-- Node-averaged iterate `θ̄(t) = N⁻¹ • ∑ i, θ_i(t)` (`arxiv_siam.tex`, line 440). -/
def nodeAvg {N M : ℕ} {Ω : Type*} (θ : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin M))
    (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin M) :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, θ t ω i

/-- Definitional unfolding of `nodeAvg`. -/
theorem nodeAvg_def {N M : ℕ} {Ω : Type*} (θ : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin M)) :
    nodeAvg θ = fun t ω ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, θ t ω i := by rfl

@[simp, grind =]
theorem nodeAvg_apply {N M : ℕ} {Ω : Type*} (θ : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin M))
    (t : ℕ) (ω : Ω) :
    nodeAvg θ t ω = (N : ℝ)⁻¹ • ∑ i : Fin N, θ t ω i := by rfl

/-- Convexity preservation of `nodeAvg` for `1 ≤ N`. -/
theorem nodeAvg_mem_convex {N M : ℕ} {Ω : Type*} {K : Set (EuclideanSpace ℝ (Fin M))}
    (hN : 1 ≤ N) (hK : Convex ℝ K) {θ : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin M)}
    {t : ℕ} {ω : Ω} (hmem : ∀ i : Fin N, θ t ω i ∈ K) :
    nodeAvg θ t ω ∈ K := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [nodeAvg_apply, Finset.smul_sum]
  refine hK.sum_mem (fun _ _ ↦ by positivity) ?_ fun i _ ↦ hmem i
  simp [Finset.sum_const, nsmul_eq_mul, hN_ne]

/-- Squared norm convexity inequality `‖nodeAvg θ t ω - z‖ ^ 2 ≤ N⁻¹ * ∑ i, ‖θ t ω i - z‖ ^ 2`
for `1 ≤ N` (`arxiv_siam.tex`, line 916). -/
theorem norm_nodeAvg_sub_sq_le {N M : ℕ} {Ω : Type*} (hN : 1 ≤ N)
    (θ : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin M)) (t : ℕ) (ω : Ω)
    (z : EuclideanSpace ℝ (Fin M)) :
    ‖nodeAvg θ t ω - z‖ ^ 2 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖θ t ω i - z‖ ^ 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : nodeAvg θ t ω - z = (N : ℝ)⁻¹ • ∑ i : Fin N, (θ t ω i - z) := by
    rw [nodeAvg_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hN_ne,
      one_smul]
  rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
  have htri : ‖∑ i : Fin N, (θ t ω i - z)‖ ≤ ∑ i : Fin N, ‖θ t ω i - z‖ := norm_sum_le _ _
  have hcs : (∑ i : Fin N, ‖θ t ω i - z‖) ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, ‖θ t ω i - z‖ ^ 2 := by
    simpa [one_pow, one_mul, Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
        (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖θ t ω i - z‖)
  have hsq : ‖∑ i : Fin N, (θ t ω i - z)‖ ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, ‖θ t ω i - z‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
  calc ((N : ℝ)⁻¹ * ‖∑ i : Fin N, (θ t ω i - z)‖) ^ 2
      = (N : ℝ)⁻¹ ^ 2 * ‖∑ i : Fin N, (θ t ω i - z)‖ ^ 2 := by ring
    _ ≤ (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * ∑ i : Fin N, ‖θ t ω i - z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = (N : ℝ)⁻¹ * ∑ i : Fin N, ‖θ t ω i - z‖ ^ 2 := by field_simp [hN_ne]

/-- Time-and-node averaged iterate
`θ̄^(T) = (N * T)⁻¹ • ∑ t ∈ Icc 1 T, ∑ i, θ_i(t)` (`arxiv_siam.tex`, lines 907, 1150). -/
def timeNodeAvg {N M : ℕ} {Ω : Type*} (θ : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin M))
    (T : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin M) :=
  ((N : ℝ) * (T : ℝ))⁻¹ • ∑ t ∈ Finset.Icc (1 : ℕ) T, ∑ i : Fin N, θ t ω i

/-- Definitional unfolding of `timeNodeAvg`. -/
theorem timeNodeAvg_def {N M : ℕ} {Ω : Type*} (θ : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin M)) :
    timeNodeAvg θ =
      fun (T : ℕ) ω ↦ ((N : ℝ) * (T : ℝ))⁻¹ • ∑ t ∈ Finset.Icc (1 : ℕ) T, ∑ i : Fin N, θ t ω i := by
  rfl

@[simp, grind =]
theorem timeNodeAvg_apply {N M : ℕ} {Ω : Type*} (θ : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin M))
    (T : ℕ) (ω : Ω) :
    timeNodeAvg θ T ω =
      ((N : ℝ) * (T : ℝ))⁻¹ • ∑ t ∈ Finset.Icc (1 : ℕ) T, ∑ i : Fin N, θ t ω i := by rfl

/-- `timeNodeAvg` equals the temporal average of `nodeAvg` over `t ∈ Icc 1 T`. -/
theorem timeNodeAvg_eq_avg_nodeAvg {N M : ℕ} {Ω : Type*}
    (θ : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin M)) (T : ℕ) (ω : Ω) :
    timeNodeAvg θ T ω = (T : ℝ)⁻¹ • ∑ t ∈ Finset.Icc (1 : ℕ) T, nodeAvg θ t ω := by
  simp only [timeNodeAvg_apply, nodeAvg_apply, ← Finset.smul_sum, smul_smul, mul_inv_rev]

/-- Convexity preservation of `timeNodeAvg` for `1 ≤ N` and `1 ≤ T`. -/
theorem timeNodeAvg_mem_convex {N M : ℕ} {Ω : Type*} {K : Set (EuclideanSpace ℝ (Fin M))}
    (hN : 1 ≤ N) {T : ℕ} (hT : 1 ≤ T) (hK : Convex ℝ K)
    {θ : ℕ → Ω → Fin N → EuclideanSpace ℝ (Fin M)} {ω : Ω}
    (hmem : ∀ t ∈ Finset.Icc (1 : ℕ) T, ∀ i : Fin N, θ t ω i ∈ K) :
    timeNodeAvg θ T ω ∈ K := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [timeNodeAvg_eq_avg_nodeAvg, Finset.smul_sum]
  refine hK.sum_mem (fun _ _ ↦ by positivity) ?_
    fun t ht ↦ nodeAvg_mem_convex hN hK (hmem t ht)
  simp [Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul, hT_ne]

/-- History σ-algebra up to iteration `t`, generated by `{(ν j s, ξ j s) : 1 ≤ s < t}` via
`TauCeti.Probability.blockSigma`. -/
@[instance_reducible]
def iterHistorySigma {N M : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M))
    (ξ : Fin N → ℕ → Ω → Ξ) (t : ℕ) : MeasurableSpace Ω :=
  TauCeti.Probability.blockSigma
    (fun p : Fin N × ℕ ↦ fun ω ↦ (ν p.1 p.2 ω, ξ p.1 p.2 ω))
    {p : Fin N × ℕ | 1 ≤ p.2 ∧ p.2 < t}

/-- Definitional unfolding of `iterHistorySigma`. -/
theorem iterHistorySigma_def {N M : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M))
    (ξ : Fin N → ℕ → Ω → Ξ) (t : ℕ) :
    iterHistorySigma ν ξ t =
      TauCeti.Probability.blockSigma
        (fun p : Fin N × ℕ ↦ fun ω ↦ (ν p.1 p.2 ω, ξ p.1 p.2 ω))
        {p : Fin N × ℕ | 1 ≤ p.2 ∧ p.2 < t} := by rfl

/-- Monotonicity `iterHistorySigma ν ξ s ≤ iterHistorySigma ν ξ t` for `s ≤ t`. -/
theorem iterHistorySigma_mono {N M : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M))
    (ξ : Fin N → ℕ → Ω → Ξ) {s t : ℕ} (hst : s ≤ t) :
    iterHistorySigma ν ξ s ≤ iterHistorySigma ν ξ t := by
  rw [iterHistorySigma_def, iterHistorySigma_def]
  exact TauCeti.Probability.blockSigma_mono fun _ hp ↦ ⟨hp.1, hp.2.trans_le hst⟩

/-- `iterHistorySigma ν ξ t` is a sub-σ-algebra of the ambient measurable space when `ν` and `ξ`
are step-wise measurable. -/
theorem iterHistorySigma_le {N M : ℕ} {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M)}
    {ξ : Fin N → ℕ → Ω → Ξ} {t : ℕ}
    (hν : ∀ i s, 1 ≤ s → s < t → Measurable (ν i s))
    (hξ : ∀ i s, 1 ≤ s → s < t → Measurable (ξ i s)) :
    iterHistorySigma ν ξ t ≤ mΩ := by
  rw [iterHistorySigma_def]
  exact TauCeti.Probability.blockSigma_le _ fun p hp ↦
    (hν p.1 p.2 hp.1 hp.2).prodMk (hξ p.1 p.2 hp.1 hp.2)

/-- `dzoscoIter ... t · i` is measurable with respect to `iterHistorySigma ν ξ t`. -/
theorem measurable_dzoscoIter_iterHistorySigma {N M : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ]
    (Kseq : ℕ → Set (EuclideanSpace ℝ (Fin M)))
    (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    {F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ}
    (hF : ∀ i, Measurable (Function.uncurry (F i)))
    (α β : ℕ → ℝ)
    (ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M))
    (ξ : Fin N → ℕ → Ω → Ξ) (t : ℕ) (i : Fin N) :
    Measurable[iterHistorySigma ν ξ t] (fun ω ↦ dzoscoIter Kseq A F α β ν ξ t ω i) := by
  induction t generalizing i with
  | zero =>
    let _ : MeasurableSpace Ω := iterHistorySigma ν ξ 0
    simp only [dzoscoIter_zero]
    exact measurable_const
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · let _ : MeasurableSpace Ω := iterHistorySigma ν ξ 1
      simp only [Nat.zero_add, dzoscoIter_one]
      exact measurable_const
    · let _ : MeasurableSpace Ω := iterHistorySigma ν ξ (t + 1)
      have hθ : ∀ j : Fin N, Measurable (fun ω ↦ dzoscoIter Kseq A F α β ν ξ t ω j) :=
        fun j ↦ (ih j).mono (iterHistorySigma_mono ν ξ (Nat.le_succ t)) le_rfl
      let Z : Fin N × ℕ → Ω → EuclideanSpace ℝ (Fin M) × Ξ :=
        fun p ω ↦ (ν p.1 p.2 ω, ξ p.1 p.2 ω)
      have hpair : Measurable (Z (i, t)) := by
        change Measurable[iterHistorySigma ν ξ (t + 1)] (Z (i, t))
        rw [iterHistorySigma_def]
        exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z)
          (i := (i, t)) ⟨ht_pos, Nat.lt_succ_self t⟩
      have hνt : Measurable (ν i t) := hpair.fst
      have hξt : Measurable (ξ i t) := hpair.snd
      have hquery : Measurable
          (fun ω ↦ dzoscoIter Kseq A F α β ν ξ t ω i + β t • ν i t ω) :=
        (hθ i).add (hνt.const_smul (β t))
      have hFval : Measurable
          (fun ω ↦ F i (dzoscoIter Kseq A F α β ν ξ t ω i + β t • ν i t ω) (ξ i t ω)) :=
        (hF i).comp (hquery.prodMk hξt)
      have hgest : Measurable (fun ω ↦
          singlePointGradEst (F i) (β t) (dzoscoIter Kseq A F α β ν ξ t ω i)
            (ν i t ω) (ξ i t ω)) := by
        simp_rw [singlePointGradEst_def]
        exact (hFval.div_const (β t)).smul hνt
      have hsum : Measurable
          (fun ω ↦ ∑ j : Fin N, A t i j • dzoscoIter Kseq A F α β ν ξ t ω j) :=
        Finset.measurable_sum Finset.univ fun j _ ↦ (hθ j).const_smul (A t i j)
      simp_rw [dzoscoIter_succ_of_one_le Kseq A F α β ν ξ ht_pos _ i]
      exact (Optimization.continuous_metricProj (Kseq (t + 1))).measurable.comp
        (hsum.sub (hgest.const_smul (α t)))

/-- `dzoscoIter ... t · i` is strongly measurable with respect to `iterHistorySigma ν ξ t`. -/
theorem stronglyMeasurable_dzoscoIter_iterHistorySigma {N M : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ]
    (Kseq : ℕ → Set (EuclideanSpace ℝ (Fin M)))
    (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    {F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ}
    (hF : ∀ i, Measurable (Function.uncurry (F i)))
    (α β : ℕ → ℝ)
    (ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M))
    (ξ : Fin N → ℕ → Ω → Ξ) (t : ℕ) (i : Fin N) :
    StronglyMeasurable[iterHistorySigma ν ξ t]
      (fun ω ↦ dzoscoIter Kseq A F α β ν ξ t ω i) := by
  let _ : MeasurableSpace Ω := iterHistorySigma ν ξ t
  exact (measurable_dzoscoIter_iterHistorySigma Kseq A hF α β ν ξ t i).stronglyMeasurable

/-- `nodeAvg (dzoscoIter ...) t` is strongly measurable with respect to `iterHistorySigma ν ξ t`. -/
theorem stronglyMeasurable_nodeAvg_iterHistorySigma {N M : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ]
    (Kseq : ℕ → Set (EuclideanSpace ℝ (Fin M)))
    (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    {F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ}
    (hF : ∀ i, Measurable (Function.uncurry (F i)))
    (α β : ℕ → ℝ)
    (ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M))
    (ξ : Fin N → ℕ → Ω → Ξ) (t : ℕ) :
    StronglyMeasurable[iterHistorySigma ν ξ t]
      (nodeAvg (dzoscoIter Kseq A F α β ν ξ) t) := by
  let _ : MeasurableSpace Ω := iterHistorySigma ν ξ t
  have hsum : Measurable (fun ω ↦ ∑ i : Fin N, dzoscoIter Kseq A F α β ν ξ t ω i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_dzoscoIter_iterHistorySigma Kseq A hF α β ν ξ t i
  rw [nodeAvg_def]
  exact (hsum.const_smul (N : ℝ)⁻¹).stronglyMeasurable

/-- Ambient measurability of `dzoscoIter` when `ν` and `ξ` are measurable. -/
theorem measurable_dzoscoIter {N M : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (Kseq : ℕ → Set (EuclideanSpace ℝ (Fin M)))
    (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    {F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ}
    (hF : ∀ i, Measurable (Function.uncurry (F i)))
    (α β : ℕ → ℝ)
    {ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M)}
    {ξ : Fin N → ℕ → Ω → Ξ} {t : ℕ}
    (hν : ∀ j s, 1 ≤ s → s < t → Measurable (ν j s))
    (hξ : ∀ j s, 1 ≤ s → s < t → Measurable (ξ j s)) (i : Fin N) :
    Measurable (fun ω ↦ dzoscoIter Kseq A F α β ν ξ t ω i) :=
  (measurable_dzoscoIter_iterHistorySigma Kseq A hF α β ν ξ t i).mono
    (iterHistorySigma_le hν hξ) le_rfl

/-- Ambient measurability of `timeNodeAvg (dzoscoIter ...) T` when `ν` and `ξ` are measurable. -/
theorem measurable_timeNodeAvg_dzoscoIter {N M : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (Kseq : ℕ → Set (EuclideanSpace ℝ (Fin M)))
    (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
    {F : Fin N → EuclideanSpace ℝ (Fin M) → Ξ → ℝ}
    (hF : ∀ i, Measurable (Function.uncurry (F i)))
    (α β : ℕ → ℝ)
    {ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M)}
    {ξ : Fin N → ℕ → Ω → Ξ} (T : ℕ)
    (hν : ∀ j s, 1 ≤ s → s < T → Measurable (ν j s))
    (hξ : ∀ j s, 1 ≤ s → s < T → Measurable (ξ j s)) :
    Measurable (timeNodeAvg (dzoscoIter Kseq A F α β ν ξ) T) := by
  have heq : timeNodeAvg (dzoscoIter Kseq A F α β ν ξ) T =
      fun ω ↦ ((N : ℝ) * (T : ℝ))⁻¹ •
        ∑ t ∈ Finset.Icc (1 : ℕ) T, ∑ i : Fin N, dzoscoIter Kseq A F α β ν ξ t ω i :=
    funext fun ω ↦ timeNodeAvg_apply _ T ω
  rw [heq]
  refine (Finset.measurable_sum (Finset.Icc (1 : ℕ) T) fun t ht ↦ ?_).const_smul
    (((N : ℝ) * (T : ℝ))⁻¹)
  have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_dzoscoIter Kseq A hF α β
      (fun j s hs1 hst ↦ hν j s hs1 (hst.trans_le htT))
      (fun j s hs1 hst ↦ hξ j s hs1 (hst.trans_le htT)) i

/-- Mutual independence of step-wise pairs `p ↦ (ν p.1 p.2, ξ p.1 p.2)` implies independence of
`(ν i t, ξ i t)` from `iterHistorySigma ν ξ t`. -/
theorem indep_step_iterHistorySigma_of_iIndepFun {N M : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {μ : Measure Ω}
    {ν : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin M)} {ξ : Fin N → ℕ → Ω → Ξ}
    (hind : ProbabilityTheory.iIndepFun
      (fun p : Fin N × ℕ ↦ fun ω ↦ (ν p.1 p.2 ω, ξ p.1 p.2 ω)) μ)
    (hmeas : ∀ i s, Measurable (ν i s) ∧ Measurable (ξ i s)) (i : Fin N) (t : ℕ) :
    ProbabilityTheory.Indep
      (MeasurableSpace.comap (fun ω ↦ (ν i t ω, ξ i t ω)) inferInstance)
      (iterHistorySigma ν ξ t) μ := by
  rw [iterHistorySigma_def]
  have hdisj : Disjoint ({(i, t)} : Set (Fin N × ℕ)) {p : Fin N × ℕ | 1 ≤ p.2 ∧ p.2 < t} := by
    rw [Set.disjoint_singleton_left]
    intro hp; exact lt_irrefl t hp.2
  have hblk := TauCeti.Probability.indep_blockSigma_of_disjoint hind
    (fun p ↦ (hmeas p.1 p.2).1.prodMk (hmeas p.1 p.2).2) hdisj
  let Z : Fin N × ℕ → Ω → EuclideanSpace ℝ (Fin M) × Ξ :=
    fun p ω ↦ (ν p.1 p.2 ω, ξ p.1 p.2 ω)
  have hmem : Measurable[TauCeti.Probability.blockSigma Z {(i, t)}] (Z (i, t)) :=
    TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (Set.mem_singleton (i, t))
  have hle : MeasurableSpace.comap (fun ω ↦ (ν i t ω, ξ i t ω)) inferInstance ≤
      TauCeti.Probability.blockSigma Z {(i, t)} := hmem.comap_le
  exact ProbabilityTheory.indep_of_indep_of_le_left hblk hle

end AlgorithmAndFiltration

end Papers.arxiv_2105_12597
