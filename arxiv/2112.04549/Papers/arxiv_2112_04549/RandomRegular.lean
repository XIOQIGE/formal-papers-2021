module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "A Simple
   Algorithm for Graph Reconstruction", arXiv:2112.04549, https://arxiv.org/abs/2112.04549, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2021.68. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04549.Defs
public import Papers.arxiv_2112_04549.DispensableSeq
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2112_04549.ConfigurationModel
import Papers.arxiv_2112_04549.SimplicitySwitching
import Papers.arxiv_2112_04549.StructuralLemma
import Papers.arxiv_2112_04549.TwoRegular
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Reconstruction and Metric Dimension of Random Regular Graphs

Formalizes Sections 3.3, 4.1 (Lemma 6), and 5 of Mathieu and Zhou (`arXiv:2112.04549`), proving
all main theorems on uniformly random connected `Δ`-regular graphs (`Δ ≥ 2`) unconditionally under
standard Lean axioms:

* `lemma_random` (`\label{lem:random}`, `main.tex:319-325, 641-675`):
  `E_{G, S}[|\hat E \ E|] = o(1)` for `s = ⌊(log₂ n)^2⌋` (and `lemma_random_of_ge_log2_sq` for any
  `s ≥ (log₂ n)^2`), plus Remark 1 (`lemma_random_remark`) for
  `s = ⌊log₂ n · (log₂ log₂ n)^(2 + ε)⌋`.
* `simpleAlgo_randomRegular_queryComplexity` (`\label{thm:random}`, `main.tex:171-176, 327-333`):
  `SIMPLE` reconstructs every connected `Δ`-regular graph in 2 parallel rounds using `Õ(n)`
  expected distance queries on uniformly random `Δ`-regular graphs (with Remark 1 improvement
  `simpleAlgo_randomRegular_remark`).
* `lemma_single_iteration` (`\label{lem:single-iteration}`, `main.tex:693-708`):
  `|\hat E| = Δ n / 2 ↔ \hat E = E`, and `P_{G, S}[|\hat E| = Δ n / 2] = 1 - o(1)`.
* `lemma_metric_dimension` (`\label{lem:metric-dimension}`, `main.tex:771-798`):
  with probability `1 - o(1)`, every edge `(a, b)` has a vertex `c ∉ {a, b}` adjacent to `b` and
  not adjacent to `a`.
* `lemma_landmarks` (`\label{lem:landmarks}`, `main.tex:808-842`):
  with probability `1 - o(1)`, a random sample `S` of `⌊(log₂ n)^2⌋` vertices is a resolving set.
* `corollary_metric_dimension` (`\label{cor:metric_dimention}`, `main.tex:203-207, 844-845`):
  with probability `1 - o(1)`, `metricDimension G ≤ (log₂ n)^2` (and Remark 1 improvement
  `corollary_metric_dimension_remark`: `≤ log₂ n · (log₂ log₂ n)^(2 + ε)`).

## Main definitions

* `paperSampleSize`, `paperSampleSizeCeil`, `remarkSampleSize`: integer sample-size schedules for
  `log₂^2 n` and `log₂ n · (log₂ log₂ n)^(2 + ε)`.
* `expectedRandomRegularQueries`: expected query count of `simpleAlgo` on uniformly random
  connected `Δ`-regular graphs.
* `HasNoncommonNeighbor`: the local edge-witness property of Lemma 8.

## Main results

* `nonempty_connectedRegular_of_ge_two`: connected `Δ`-regular graphs exist for all `Δ ≥ 2` and
  sufficiently large `n` with `Even (Δ * n)`.
* `lemma_random`, `lemma_random_of_ge_log2_sq`, `lemma_random_remark`: `\label{lem:random}` and
  Remark 1.
* `simpleAlgo_randomRegular_queryComplexity`, `simpleAlgo_randomRegular_remark`:
  `\label{thm:random}` and Remark 1.
* `candidateEdges_eq_edgeFinset_iff_card_eq`, `lemma_single_iteration`,
  `lemma_single_iteration_remark`: `\label{lem:single-iteration}`.
* `lemma_metric_dimension`: `\label{lem:metric-dimension}`.
* `lemma_landmarks`, `lemma_landmarks_remark`: `\label{lem:landmarks}`.
* `corollary_metric_dimension`, `corollary_metric_dimension_remark`:
  `\label{cor:metric_dimention}` and Remark 1.
-/

public section

open Finset Filter Asymptotics
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2112_04549

/-! ### Existence of connected `Δ`-regular graphs for `Δ ≥ 2` -/

section ConnectedRegularExistence

/-- `SimpleGraph.cycleGraph n` (`n ≥ 3`) packaged as a `ConnectedRegularGraph n 2`. -/
def cycleConnectedRegularGraph {n : ℕ} (hn : 3 ≤ n) : ConnectedRegularGraph n 2 where
  graph := SimpleGraph.cycleGraph n
  connected := by
    have : NeZero n := ⟨by omega⟩
    have hreach0 : ∀ k : ℕ, (SimpleGraph.cycleGraph n).Reachable 0 (Fin.ofNat n k) := by
      intro k
      induction k with
      | zero => exact SimpleGraph.Reachable.refl 0
      | succ k ih =>
        have hstep : (SimpleGraph.cycleGraph n).Adj (Fin.ofNat n k) (Fin.ofNat n k + 1) :=
          TauCeti.cycleGraph_adj_add_one hn (Fin.ofNat n k)
        have heq : Fin.ofNat n k + (1 : Fin n) = Fin.ofNat n (k + 1) := by
          apply Fin.ext
          have h1 : (1 : Fin n).1 = 1 := by
            rw [Fin.val_one']
            exact Nat.mod_eq_of_lt (by omega)
          simp only [Fin.val_add, Fin.val_ofNat, h1]
          rw [Nat.mod_add_mod]
        exact ih.trans (heq ▸ hstep.reachable)
    have hpre : (SimpleGraph.cycleGraph n).Preconnected := fun u v ↦ by
      have hu : Fin.ofNat n u.1 = u := by
        apply Fin.ext
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt u.2]
      have hv : Fin.ofNat n v.1 = v := by
        apply Fin.ext
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt v.2]
      exact (hu ▸ hreach0 u.1).symm.trans (hv ▸ hreach0 v.1)
    exact ⟨hpre⟩
  regular := by
    intro v
    have : NeZero n := ⟨by omega⟩
    have hset : (SimpleGraph.cycleGraph n).neighborSet v = {v + 1, v - 1} := by
      ext u
      simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hadj
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | h
        · exact Or.inl rfl
        · right
          have := congrArg (· - 1) h
          simpa using this.symm
      · rintro (rfl | rfl)
        · exact TauCeti.cycleGraph_adj_add_one hn v
        · have h := TauCeti.cycleGraph_adj_add_one hn (v - 1)
          have heq : v - 1 + 1 = v := by abel
          rw [heq] at h
          exact h.symm
    have hne : v + 1 ≠ v - 1 := by
      intro h
      have h2 : (1 : Fin n) + 1 = 0 := by
        have := congrArg (· - (v - 1)) h
        have hL : v + 1 - (v - 1) = (1 : Fin n) + 1 := by abel
        have hR : v - 1 - (v - 1) = 0 := sub_self _
        exact hL.symm.trans (this.trans hR)
      have hval := congrArg Fin.val h2
      have h1v : (1 : Fin n).1 = 1 := by
        rw [Fin.val_one']
        exact Nat.mod_eq_of_lt (by omega)
      simp only [Fin.val_add, h1v, Fin.val_zero] at hval
      rw [Nat.mod_eq_of_lt (by omega)] at hval
      omega
    rw [hset, Set.ncard_pair hne]

/-- For every `Δ ≥ 2`, connected `Δ`-regular simple graphs on `Fin n` exist for all sufficiently
large `n` with `Even (Δ * n)`. -/
theorem nonempty_connectedRegular_of_ge_two {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n → Even (Δ * n) → Nonempty (ConnectedRegularGraph n Δ) := by
  by_cases h2 : Δ = 2
  · subst h2
    exact ⟨3, fun hn _ ↦ ⟨cycleConnectedRegularGraph hn⟩⟩
  · exact nonempty_connectedRegular_of_ge (by omega)

end ConnectedRegularExistence

/-! ### Finite uniform probability and expectation helpers -/

section UniformHelpers

private theorem sum_uniformOfFintype_toReal (α : Type*) [Fintype α] [Nonempty α] :
    ∑ a : α, (Cslib.Probability.PMF.uniformOfFintype α a).toReal = 1 := by
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private theorem expect_prod_uniform {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (f : α → β → ℝ) :
    ∑ p : α × β,
      (Cslib.Probability.PMF.uniformOfFintype (α × β) p).toReal * f p.1 p.2 =
    ∑ a : α, (Cslib.Probability.PMF.uniformOfFintype α a).toReal *
      ∑ b : β, (Cslib.Probability.PMF.uniformOfFintype β b).toReal * f a b := by
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    Fintype.card_prod, Nat.cast_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_inv_rev,
    ← Finset.mul_sum, Fintype.sum_prod_type]
  ring

private theorem prob_ge_one_le_expect_nat {α : Type*} [Fintype α] [Nonempty α] (f : α → ℕ) :
    ((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure {a | 1 ≤ f a}).toReal ≤
      ∑ a : α, (Cslib.Probability.PMF.uniformOfFintype α a).toReal * (f a : ℝ) := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, div_eq_inv_mul]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← Finset.mul_sum, Set.mem_ofPred_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : ((Finset.univ.filter fun a : α ↦ 1 ≤ f a).card : ℝ) =
      ∑ a : α, if 1 ≤ f a then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
  rw [h1]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  split_ifs with h
  · exact_mod_cast h
  · exact Nat.cast_nonneg (f a)

private theorem prob_compl_eq_one_sub {α : Type*} [Fintype α] [Nonempty α] (P : α → Prop) :
    ((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure {a | P a}).toReal =
      1 - ((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure {a | ¬ P a}).toReal := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hadd : (Finset.univ.filter fun a : α ↦ a ∈ {a | P a}).card +
      (Finset.univ.filter fun a : α ↦ a ∈ {a | ¬ P a}).card = Fintype.card α := by
    have hdisj : Disjoint (Finset.univ.filter fun a : α ↦ a ∈ {a | P a})
        (Finset.univ.filter fun a : α ↦ a ∈ {a | ¬ P a}) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion : (Finset.univ.filter fun a : α ↦ a ∈ {a | P a}) ∪
        (Finset.univ.filter fun a : α ↦ a ∈ {a | ¬ P a}) = Finset.univ := by
      ext a
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq, iff_true]
      exact em (P a)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hpos : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have haddR : ((Finset.univ.filter fun a : α ↦ a ∈ {a | P a}).card : ℝ) +
      ((Finset.univ.filter fun a : α ↦ a ∈ {a | ¬ P a}).card : ℝ) = (Fintype.card α : ℝ) := by
    exact_mod_cast hadd
  rw [eq_sub_iff_add_eq, ← add_div, haddR, div_self hpos]

private theorem prob_union_le {α : Type*} [Fintype α] [Nonempty α] (P Q : α → Prop) :
    ((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure {a | P a ∨ Q a}).toReal ≤
      ((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure {a | P a}).toReal +
        ((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure {a | Q a}).toReal := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : (Finset.univ.filter fun a : α ↦ a ∈ {a | P a ∨ Q a}) ⊆
      (Finset.univ.filter fun a : α ↦ a ∈ {a | P a}) ∪
        (Finset.univ.filter fun a : α ↦ a ∈ {a | Q a}) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Finset.mem_union] at ha ⊢
    exact ha
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private theorem prob_mono {α : Type*} [Fintype α] [Nonempty α] {P Q : α → Prop}
    (hPQ : ∀ a, P a → Q a) :
    ((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure {a | P a}).toReal ≤
      ((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure {a | Q a}).toReal := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun a ha ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
    exact hPQ a ha

private theorem prob_prod_fst {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (P : α → Prop) :
    ((Cslib.Probability.PMF.uniformOfFintype (α × β)).toOuterMeasure {p | P p.1}).toReal =
      ((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure {a | P a}).toReal := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hfilt : (Finset.univ.filter fun p : α × β ↦ p ∈ {p | P p.1}) =
      (Finset.univ.filter fun a : α ↦ a ∈ {a | P a}) ×ˢ (Finset.univ : Finset β) := by
    ext ⟨a, b⟩
    simp [Set.mem_ofPred_eq]
  rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private theorem tendsto_log2_rpow_div_self (p : ℝ) :
    Tendsto (fun x : ℝ ↦ (log2 x) ^ p / x) atTop (𝓝 0) := by
  let k : ℕ := ⌈max p 0⌉₊
  have hpk : p ≤ (k : ℝ) := (le_max_left p 0).trans (Nat.le_ceil _)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbase : Tendsto (fun x : ℝ ↦ (Real.log x) ^ k / (1 * x + 0)) atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero
  have hscaled : Tendsto (fun x : ℝ ↦ ((Real.log 2)⁻¹ ^ k) * ((Real.log x) ^ k / x)) atTop
      (𝓝 (((Real.log 2)⁻¹ ^ k) * 0)) := by
    refine Tendsto.const_mul _ ?_
    simpa using hbase
  rw [mul_zero] at hscaled
  refine squeeze_zero' ?_ ?_ hscaled
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have h1 : 0 ≤ log2 x := log2_nonneg (by linarith)
    exact div_nonneg (Real.rpow_nonneg h1 p) (by linarith)
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hlog2_ge1 : (1 : ℝ) ≤ log2 x := by
      rw [← log2_two_rpow 1, Real.rpow_one]
      exact log2_le_log2 (by norm_num) hx
    have hrpow_le : (log2 x) ^ p ≤ (log2 x) ^ k := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hlog2_ge1 hpk
    have hrew : (log2 x) ^ k / x = ((Real.log 2)⁻¹ ^ k) * ((Real.log x) ^ k / x) := by
      rw [log2_eq_div_log, div_pow, div_eq_mul_inv (Real.log x ^ k), inv_pow]
      ring
    rw [← hrew]
    exact div_le_div_of_nonneg_right hrpow_le (by linarith)

end UniformHelpers

/-! ### Sample-size schedules (`log₂² n` and Remark 1) -/

section SampleSizes

/-- Standard integer sample-size schedule `s(n) = ⌊(log₂ n)^2⌋`. -/
noncomputable def paperSampleSize (n : ℕ) : ℕ :=
  ⌊(log2 (n : ℝ)) ^ 2⌋₊

/-- Ceiling integer sample-size schedule `s(n) = ⌈(log₂ n)^2⌉`. -/
noncomputable def paperSampleSizeCeil (n : ℕ) : ℕ :=
  ⌈(log2 (n : ℝ)) ^ 2⌉₊

/-- Remark 1 integer sample-size schedule `s(n) = ⌊log₂ n · (log₂ log₂ n)^(2 + ε)⌋`
(`\label{remark:extra-work}`, `main.tex:683-684`). -/
noncomputable def remarkSampleSize (ε : ℝ) (n : ℕ) : ℕ :=
  ⌊log2 (n : ℝ) * (log2 (log2 (n : ℝ))) ^ (2 + ε)⌋₊

theorem paperSampleSize_le_log2_sq (n : ℕ) :
    (paperSampleSize n : ℝ) ≤ (log2 (n : ℝ)) ^ 2 :=
  Nat.floor_le (sq_nonneg _)

theorem log2_sq_le_paperSampleSizeCeil (n : ℕ) :
    (log2 (n : ℝ)) ^ 2 ≤ (paperSampleSizeCeil n : ℝ) :=
  Nat.le_ceil _

theorem remarkSampleSize_le {ε : ℝ} {n : ℕ} (hn : 4 ≤ n) :
    (remarkSampleSize ε n : ℝ) ≤ log2 (n : ℝ) * (log2 (log2 (n : ℝ))) ^ (2 + ε) := by
  refine Nat.floor_le ?_
  have h1 : (2 : ℝ) ≤ log2 (n : ℝ) := by
    have h4 : (2 : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) := by norm_num; exact_mod_cast hn
    have hle := log2_le_log2 (by positivity) h4
    rwa [log2_two_rpow] at hle
  have h2 : 0 ≤ log2 (log2 (n : ℝ)) := log2_nonneg (by linarith)
  exact mul_nonneg (by linarith) (Real.rpow_nonneg h2 _)

theorem isOmegaLog_paperSampleSize : IsOmegaLog paperSampleSize := by
  rw [isOmegaLog_iff]
  have hsub : Tendsto (fun n : ℕ ↦ log2 (n : ℝ) - 1) atTop atTop :=
    tendsto_log2_nat.atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hsub
  filter_upwards [tendsto_log2_nat.eventually (eventually_ge_atTop (2 : ℝ))] with n hn
  have hpos : 0 < log2 (n : ℝ) := by linarith
  rw [le_div_iff₀ hpos]
  have hfl : (log2 (n : ℝ)) ^ 2 - 1 ≤ (paperSampleSize n : ℝ) :=
    (Nat.sub_one_lt_floor _).le
  nlinarith

theorem isOmegaLog_of_eventually_ge_log2_sq {s : ℕ → ℕ}
    (hs : ∀ᶠ n : ℕ in atTop, (log2 (n : ℝ)) ^ 2 ≤ (s n : ℝ)) : IsOmegaLog s := by
  rw [isOmegaLog_iff]
  refine tendsto_atTop_mono' atTop ?_ tendsto_log2_nat
  filter_upwards [hs, tendsto_log2_nat.eventually (eventually_ge_atTop (1 : ℝ))] with n hsn hn
  rw [le_div_iff₀ (by linarith)]
  simpa [sq] using hsn

theorem isOmegaLog_remarkSampleSize {ε : ℝ} (hε : 0 < ε) :
    IsOmegaLog (remarkSampleSize ε) := by
  rw [isOmegaLog_iff]
  have hll := tendsto_log2_log2_nat
  have hrpow : Tendsto (fun n : ℕ ↦ (log2 (log2 (n : ℝ))) ^ (2 + ε)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < 2 + ε)).comp hll
  have hsub : Tendsto (fun n : ℕ ↦ (log2 (log2 (n : ℝ))) ^ (2 + ε) - 1) atTop atTop :=
    hrpow.atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hsub
  filter_upwards [tendsto_log2_nat.eventually (eventually_ge_atTop (2 : ℝ))] with n hn
  have hpos : 0 < log2 (n : ℝ) := by linarith
  rw [le_div_iff₀ hpos]
  have hfl : log2 (n : ℝ) * (log2 (log2 (n : ℝ))) ^ (2 + ε) - 1 ≤
      (remarkSampleSize ε n : ℝ) := (Nat.sub_one_lt_floor _).le
  nlinarith

private theorem paperSampleSize_ge_remarkSpec :
    ∀ᶠ n : ℕ in atTop,
      log2 (n : ℝ) * (remarkDispSpec (show (0 : ℝ) < 1 by norm_num)).B n ≤
        (paperSampleSize n : ℝ) := by
  have hzero : Tendsto (fun n : ℕ ↦ (log2 (log2 (n : ℝ))) ^ (2 + (1 : ℝ)) / log2 (n : ℝ))
      atTop (𝓝 0) :=
    (tendsto_log2_rpow_div_self (2 + (1 : ℝ))).comp tendsto_log2_nat
  filter_upwards [hzero.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      tendsto_log2_nat.eventually (eventually_ge_atTop (2 : ℝ))] with n hratio hlog
  rw [remarkDispSpec_B (show (0 : ℝ) < 1 by norm_num)]
  have hpos : 0 < log2 (n : ℝ) := by linarith
  have hle : (log2 (log2 (n : ℝ))) ^ (2 + (1 : ℝ)) ≤ log2 (n : ℝ) / 2 := by
    have h1 := (div_le_iff₀ hpos).mp hratio
    linarith
  have hfl : (log2 (n : ℝ)) ^ 2 - 1 ≤ (paperSampleSize n : ℝ) := (Nat.sub_one_lt_floor _).le
  have hmul : log2 (n : ℝ) * (log2 (log2 (n : ℝ))) ^ (2 + (1 : ℝ)) ≤ (log2 (n : ℝ)) ^ 2 / 2 := by
    nlinarith
  have hsq : (4 : ℝ) ≤ (log2 (n : ℝ)) ^ 2 := by nlinarith
  calc log2 (n : ℝ) * (log2 (log2 (n : ℝ))) ^ (2 + (1 : ℝ))
      ≤ (log2 (n : ℝ)) ^ 2 / 2 := hmul
    _ ≤ (log2 (n : ℝ)) ^ 2 - 1 := by linarith
    _ ≤ (paperSampleSize n : ℝ) := hfl

private theorem remarkSampleSize_ge_halfSpec {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      log2 (n : ℝ) * (remarkDispSpec (show (0 : ℝ) < ε / 2 by linarith)).B n ≤
        (remarkSampleSize ε n : ℝ) := by
  have hll := tendsto_log2_log2_nat
  have hrpow : Tendsto (fun n : ℕ ↦ (log2 (log2 (n : ℝ))) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < ε / 2)).comp hll
  filter_upwards [hrpow.eventually (eventually_ge_atTop (2 : ℝ)),
      hll.eventually (eventually_ge_atTop (1 : ℝ)),
      tendsto_log2_nat.eventually (eventually_ge_atTop (2 : ℝ))] with n hre hll1 hlog
  rw [remarkDispSpec_B (show (0 : ℝ) < ε / 2 by linarith)]
  have hll_pos : 0 < log2 (log2 (n : ℝ)) := by linarith
  have hpow_split : (log2 (log2 (n : ℝ))) ^ (2 + ε) =
      (log2 (log2 (n : ℝ))) ^ (2 + ε / 2) * (log2 (log2 (n : ℝ))) ^ (ε / 2) := by
    rw [← Real.rpow_add hll_pos]
    ring_nf
  have hge1 : (1 : ℝ) ≤ (log2 (log2 (n : ℝ))) ^ (2 + ε / 2) :=
    Real.one_le_rpow hll1 (by linarith)
  have hfl : log2 (n : ℝ) * (log2 (log2 (n : ℝ))) ^ (2 + ε) - 1 ≤
      (remarkSampleSize ε n : ℝ) := (Nat.sub_one_lt_floor _).le
  rw [hpow_split] at hfl
  have hprod : 2 * (log2 (n : ℝ) * (log2 (log2 (n : ℝ))) ^ (2 + ε / 2)) ≤
      log2 (n : ℝ) * ((log2 (log2 (n : ℝ))) ^ (2 + ε / 2) * (log2 (log2 (n : ℝ))) ^ (ε / 2)) := by
    have : 0 ≤ log2 (n : ℝ) * (log2 (log2 (n : ℝ))) ^ (2 + ε / 2) := by positivity
    nlinarith
  have hge2 : (2 : ℝ) ≤ log2 (n : ℝ) * (log2 (log2 (n : ℝ))) ^ (2 + ε / 2) := by nlinarith
  linarith

end SampleSizes

/-! ### Lemma 3 and Theorem 2 -/

section RandomRegularReconstruction

/-- Parameterized `E_G[|B|] = o(1)` on uniformly random connected `Δ`-regular graphs (`Δ ≥ 2`)
for any sample-size schedule `s = ω(log₂ n)` dominating `log₂ n · S.B n`. -/
theorem expect_badPairs_randomRegular_param {Δ : ℕ} (hΔ : 2 ≤ Δ) (S : DispParamSpec)
    (s : ℕ → ℕ) (hs_omega : IsOmegaLog s)
    (hs_dom : ∀ᶠ n : ℕ in atTop, log2 (n : ℝ) * S.B n ≤ (s n : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even (Δ * n) → ∀ [Nonempty (ConnectedRegularGraph n Δ)],
      ∑ G : ConnectedRegularGraph n Δ,
        (Cslib.Probability.PMF.uniformOfFintype (ConnectedRegularGraph n Δ) G).toReal *
          ((badPairs G.graph (s n)).card : ℝ) ≤ ε := by
  by_cases h2 : Δ = 2
  · subst h2
    have hgt4 : ∀ᶠ n : ℕ in atTop, (4 : ℝ) < (s n : ℝ) / log2 (n : ℝ) :=
      (isOmegaLog_iff.mp hs_omega).eventually (eventually_gt_atTop 4)
    filter_upwards [hgt4, eventually_ge_atTop (16 : ℕ),
        tendsto_log2_nat.eventually (eventually_gt_atTop (0 : ℝ))] with n h4 hn16 hlog _ _
    have hzero : ∀ G : ConnectedRegularGraph n 2, badPairs G.graph (s n) = ∅ := by
      intro G
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ v w =>
        rw [mem_badPairs_mk] at he
        obtain ⟨_, hed, hD_le⟩ := he
        rw [Fintype.card_fin] at hD_le
        have hdist : 2 ≤ G.graph.dist v w := by
          rw [← (G.connected v w).coe_dist_eq_edist] at hed
          exact_mod_cast hed
        have hD_ge := card_distinguishers_twoRegular_ge (by omega) G hdist
        have hD_geR : (n : ℝ) - 4 ≤ ((distinguishers G.graph v w).card : ℝ) := by
          have : ((n - 4 : ℕ) : ℝ) ≤ ((distinguishers G.graph v w).card : ℝ) := by
            exact_mod_cast hD_ge
          rw [Nat.cast_sub (by omega)] at this
          simpa using this
        have hs_pos : (0 : ℝ) < (s n : ℝ) := by
          have := (lt_div_iff₀ hlog).mp h4
          linarith
        have hthresh : 3 * (n : ℝ) * log2 (n : ℝ) / (s n : ℝ) < (n : ℝ) - 4 := by
          rw [div_lt_iff₀ hs_pos]
          have h4' : 4 * log2 (n : ℝ) < (s n : ℝ) := (lt_div_iff₀ hlog).mp h4
          have hnR : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
          have h34 : 3 * (n : ℝ) ≤ 4 * ((n : ℝ) - 4) := by linarith
          nlinarith
        linarith
    simp only [hzero, Finset.card_empty, Nat.cast_zero, mul_zero, Finset.sum_const_zero]
    exact hε.le
  · have hΔ3 : 3 ≤ Δ := by omega
    obtain ⟨c, hc, N₀, hprob_sc⟩ := prob_config_simple_and_connected_ge hΔ3
    have hstruct := structural_lemma_param hΔ3 S (ε := ε * c) (mul_pos hε hc)
    filter_upwards [hstruct, hs_dom, S.hB_pos, eventually_ge_atTop (max N₀ 2),
        tendsto_log2_nat.eventually (eventually_gt_atTop (0 : ℝ))] with
        n hst hdom hBp hn hlog heven _
    have hN₀ : N₀ ≤ n := le_trans (le_max_left N₀ 2) hn
    have hn2 : 2 ≤ n := le_trans (le_max_right N₀ 2) hn
    have : Nonempty (Config n Δ) :=
      Fintype.card_pos_iff.mp (by rw [card_config heven]; exact Nat.doubleFactorial_pos _)
    have hsc : c ≤ ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
        {C | C.IsSimple ∧ C.toSimpleGraph.Connected}).toReal := hprob_sc hN₀ heven
    have htrans := expect_connectedRegular_le_div_prob_config (n := n) (Δ := Δ)
      (fun G ↦ ((badPairs G (s n)).card : ℝ)) (fun _ ↦ Nat.cast_nonneg _)
    refine htrans.trans ?_
    have hcfg_le : ∑ C : Config n Δ,
        (Cslib.Probability.PMF.uniformOfFintype (Config n Δ) C).toReal *
          ((badPairs C.toSimpleGraph (s n)).card : ℝ) ≤ ε * c := by
      classical
      have hs_pos : (0 : ℝ) < (s n : ℝ) := by
        have : 0 < log2 (n : ℝ) * S.B n := mul_pos hlog hBp
        linarith
      have htau_le : 3 * (n : ℝ) * log2 (n : ℝ) / (s n : ℝ) ≤ 3 * (n : ℝ) / S.B n := by
        rw [div_le_div_iff₀ hs_pos hBp]
        have hn_nn : (0 : ℝ) ≤ 3 * (n : ℝ) := by positivity
        calc 3 * (n : ℝ) * log2 (n : ℝ) * S.B n
            = (3 * (n : ℝ)) * (log2 (n : ℝ) * S.B n) := by ring
          _ ≤ (3 * (n : ℝ)) * (s n : ℝ) := mul_le_mul_of_nonneg_left hdom hn_nn
      have hlin : ∑ C : Config n Δ,
          (Cslib.Probability.PMF.uniformOfFintype (Config n Δ) C).toReal *
            ((badPairs C.toSimpleGraph (s n)).card : ℝ) =
          ∑ e ∈ vertexPairs (Fin n),
            ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
              {C | e ∈ badPairs C.toSimpleGraph (s n)}).toReal := by
        have hcard : ∀ C : Config n Δ, ((badPairs C.toSimpleGraph (s n)).card : ℝ) =
            ∑ e ∈ vertexPairs (Fin n),
              if e ∈ badPairs C.toSimpleGraph (s n) then (1 : ℝ) else 0 := by
          intro C
          have hsub : badPairs C.toSimpleGraph (s n) ⊆ vertexPairs (Fin n) := by
            intro e he
            induction e using Sym2.ind with
            | _ a b =>
              exact mem_vertexPairs.mpr (Sym2.mk_isDiag_iff.not.mpr (mem_badPairs_mk.mp he).1)
          rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
        simp_rw [hcard, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, div_eq_inv_mul]
        simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, ← Finset.mul_sum, Finset.sum_boole, Set.mem_ofPred_eq]
      rw [hlin]
      have hpair : ∀ e ∈ vertexPairs (Fin n),
          ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
            {C | e ∈ badPairs C.toSimpleGraph (s n)}).toReal ≤ ε * c / (n : ℝ) ^ 2 := by
        intro e _
        induction e using Sym2.ind with
        | _ v w =>
          refine (prob_mono fun C hC ↦ ?_).trans (hst heven v w)
          rw [mem_badPairs_mk, Fintype.card_fin] at hC
          exact ⟨hC.2.1, hC.2.2.trans htau_le⟩
      have hchoose_le : ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hmul : 2 * n.choose 2 = n * (n - 1) := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
        have hle : n.choose 2 ≤ n * n := by
          have : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
          omega
        exact_mod_cast (by simpa [sq] using hle : n.choose 2 ≤ n ^ 2)
      have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      calc ∑ e ∈ vertexPairs (Fin n),
            ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
              {C | e ∈ badPairs C.toSimpleGraph (s n)}).toReal
          ≤ ∑ _e ∈ vertexPairs (Fin n), (ε * c / (n : ℝ) ^ 2) := Finset.sum_le_sum hpair
        _ = ((n.choose 2 : ℕ) : ℝ) * (ε * c / (n : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul, card_vertexPairs, Fintype.card_fin]
        _ ≤ (n : ℝ) ^ 2 * (ε * c / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hchoose_le (by positivity)
        _ = ε * c := mul_div_cancel₀ _ hn2_pos.ne'
    have hprob_pos : 0 < ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
        {C | C.IsSimple ∧ C.toSimpleGraph.Connected}).toReal := lt_of_lt_of_le hc hsc
    rw [div_le_iff₀ hprob_pos]
    exact hcfg_le.trans (mul_le_mul_of_nonneg_left hsc hε.le)

/-- Parameterized **Lemma 3**: `E_{G, S}[|\hat E \ E|] = o(1)`. -/
theorem expect_falsePositives_randomRegular_param {Δ : ℕ} (hΔ : 2 ≤ Δ) (S : DispParamSpec)
    (s : ℕ → ℕ) (hs_omega : IsOmegaLog s)
    (hs_dom : ∀ᶠ n : ℕ in atTop, log2 (n : ℝ) * S.B n ≤ (s n : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even (Δ * n) →
      ∀ [Nonempty (ConnectedRegularGraph n Δ)] [Nonempty (Fin n)],
        ∑ p : ConnectedRegularGraph n Δ × (Fin (s n) → Fin n),
          (Cslib.Probability.PMF.uniformOfFintype _ p).toReal *
            ((candidateEdges p.1.graph p.2 \ p.1.edges).card : ℝ) ≤ ε := by
  classical
  have hB := expect_badPairs_randomRegular_param hΔ S s hs_omega hs_dom (ε := ε / 2) (by linarith)
  obtain ⟨err, herr_tend, herr_ev⟩ := expect_candidateEdges_sdiff_le_add_littleO s hs_omega
  have herr_small := herr_tend.eventually (eventually_le_nhds (show (0 : ℝ) < ε / 2 by linarith))
  filter_upwards [hB, herr_ev, herr_small] with n hBn hlemB herr heven _ _
  simp_rw [ConnectedRegularGraph.edges_eq_edgeFinset]
  rw [expect_prod_uniform
    (f := fun (G : ConnectedRegularGraph n Δ) (samp : Fin (s n) → Fin n) ↦
      ((candidateEdges G.graph samp \ G.graph.edgeFinset).card : ℝ))]
  have hstep : ∑ G : ConnectedRegularGraph n Δ,
      (Cslib.Probability.PMF.uniformOfFintype (ConnectedRegularGraph n Δ) G).toReal *
        ∑ samp : Fin (s n) → Fin n,
          (Cslib.Probability.PMF.uniformOfFintype (Fin (s n) → Fin n) samp).toReal *
            ((candidateEdges G.graph samp \ G.graph.edgeFinset).card : ℝ) ≤
      ∑ G : ConnectedRegularGraph n Δ,
        (Cslib.Probability.PMF.uniformOfFintype (ConnectedRegularGraph n Δ) G).toReal *
          (((badPairs G.graph (s n)).card : ℝ) + err n) := by
    refine Finset.sum_le_sum fun G _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    exact hlemB G.graph G.connected
  refine hstep.trans ?_
  have hsplit : ∑ G : ConnectedRegularGraph n Δ,
      (Cslib.Probability.PMF.uniformOfFintype (ConnectedRegularGraph n Δ) G).toReal *
        (((badPairs G.graph (s n)).card : ℝ) + err n) =
      (∑ G : ConnectedRegularGraph n Δ,
        (Cslib.Probability.PMF.uniformOfFintype (ConnectedRegularGraph n Δ) G).toReal *
          ((badPairs G.graph (s n)).card : ℝ)) + err n := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_mul, sum_uniformOfFintype_toReal, one_mul]
  rw [hsplit]
  linarith [hBn heven]

/-- **Lemma 3 (`\label{lem:random}`, `main.tex:319-325`)** for `s = ⌊(log₂ n)^2⌋`:
on a uniformly random connected `Δ`-regular graph `G` (`Δ ≥ 2`) and i.i.d. uniform sample `S` of
`s = ⌊(log₂ n)^2⌋` vertices, `E_{G, S}[|\hat E \ E|] = o(1)`. -/
theorem lemma_random {Δ : ℕ} (hΔ : 2 ≤ Δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even (Δ * n) →
      ∀ [Nonempty (ConnectedRegularGraph n Δ)] [Nonempty (Fin n)],
        ∑ p : ConnectedRegularGraph n Δ × (Fin (paperSampleSize n) → Fin n),
          (Cslib.Probability.PMF.uniformOfFintype _ p).toReal *
            ((candidateEdges p.1.graph p.2 \ p.1.edges).card : ℝ) ≤ ε :=
  expect_falsePositives_randomRegular_param hΔ
    (remarkDispSpec (show (0 : ℝ) < 1 by norm_num))
    paperSampleSize isOmegaLog_paperSampleSize paperSampleSize_ge_remarkSpec hε

/-- **Lemma 3** for any sample schedule `s` with `(log₂ n)^2 ≤ s n`
(in particular `s n = ⌈(log₂ n)^2⌉`), proved directly from `paperDispSpec` (`structural_lemma`). -/
theorem lemma_random_of_ge_log2_sq {Δ : ℕ} (hΔ : 2 ≤ Δ) (s : ℕ → ℕ)
    (hs : ∀ᶠ n : ℕ in atTop, (log2 (n : ℝ)) ^ 2 ≤ (s n : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even (Δ * n) →
      ∀ [Nonempty (ConnectedRegularGraph n Δ)] [Nonempty (Fin n)],
        ∑ p : ConnectedRegularGraph n Δ × (Fin (s n) → Fin n),
          (Cslib.Probability.PMF.uniformOfFintype _ p).toReal *
            ((candidateEdges p.1.graph p.2 \ p.1.edges).card : ℝ) ≤ ε := by
  refine expect_falsePositives_randomRegular_param hΔ paperDispSpec s
    (isOmegaLog_of_eventually_ge_log2_sq hs) ?_ hε
  filter_upwards [hs] with n hsn
  rw [paperDispSpec_B, ← sq]
  exact hsn

/-- **Remark 1 Lemma 3 (`\label{remark:extra-work}`, `main.tex:683`)**: for every `ε > 0`,
`E_{G, S}[|\hat E \ E|] = o(1)` holds already with `s = ⌊log₂ n · (log₂ log₂ n)^(2 + ε)⌋`. -/
theorem lemma_random_remark {Δ : ℕ} (hΔ : 2 ≤ Δ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Even (Δ * n) →
      ∀ [Nonempty (ConnectedRegularGraph n Δ)] [Nonempty (Fin n)],
        ∑ p : ConnectedRegularGraph n Δ × (Fin (remarkSampleSize ε n) → Fin n),
          (Cslib.Probability.PMF.uniformOfFintype _ p).toReal *
            ((candidateEdges p.1.graph p.2 \ p.1.edges).card : ℝ) ≤ δ :=
  expect_falsePositives_randomRegular_param hΔ
    (remarkDispSpec (show (0 : ℝ) < ε / 2 by linarith))
    (remarkSampleSize ε) (isOmegaLog_remarkSampleSize hε) (remarkSampleSize_ge_halfSpec hε) hδ

/-- Expected distance-query count of `simpleAlgo n (s n) S` over uniformly random connected
`Δ`-regular graphs `G` and i.i.d. uniform samples `S : Fin (s n) → Fin n` (defined as `0` at
invalid `(n, Δ)` where no connected `Δ`-regular graph exists). -/
noncomputable def expectedRandomRegularQueries (Δ : ℕ) (s : ℕ → ℕ) (n : ℕ) : ℝ := by
  classical
  exact if h : Nonempty (ConnectedRegularGraph n Δ) ∧ 0 < n then
    have : Nonempty (ConnectedRegularGraph n Δ) := h.1
    have : Nonempty (Fin n) := ⟨⟨0, h.2⟩⟩
    ∑ p : ConnectedRegularGraph n Δ × (Fin (s n) → Fin n),
      (Cslib.Probability.PMF.uniformOfFintype _ p).toReal *
        ((simpleAlgo n (s n) p.2).countQueries (DistanceQuery.oracleOf p.1.graph) : ℝ)
  else 0

theorem expectedRandomRegularQueries_eq_of_nonempty {Δ : ℕ} {s : ℕ → ℕ} {n : ℕ}
    (hn : 0 < n) [hG : Nonempty (ConnectedRegularGraph n Δ)] :
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    expectedRandomRegularQueries Δ s n =
      ∑ p : ConnectedRegularGraph n Δ × (Fin (s n) → Fin n),
        (Cslib.Probability.PMF.uniformOfFintype _ p).toReal *
          ((simpleAlgo n (s n) p.2).countQueries (DistanceQuery.oracleOf p.1.graph) : ℝ) := by
  have h : Nonempty (ConnectedRegularGraph n Δ) ∧ 0 < n := ⟨hG, hn⟩
  simp only [expectedRandomRegularQueries, h, and_self, ↓reduceDIte]

theorem expectedRandomRegularQueries_eq_zero_of_not {Δ : ℕ} {s : ℕ → ℕ} {n : ℕ}
    (h : ¬ (Nonempty (ConnectedRegularGraph n Δ) ∧ 0 < n)) :
    expectedRandomRegularQueries Δ s n = 0 := by
  simp only [expectedRandomRegularQueries, h, ↓reduceDIte]

theorem expectedRandomRegularQueries_nonneg (Δ : ℕ) (s : ℕ → ℕ) (n : ℕ) :
    0 ≤ expectedRandomRegularQueries Δ s n := by
  unfold expectedRandomRegularQueries
  split_ifs
  · exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  · exact le_rfl

private theorem expect_simpleAlgo_queries_eq_add_falsePositives {n Δ s : ℕ}
    [Nonempty (ConnectedRegularGraph n Δ)] [Nonempty (Fin n)] :
    ∑ p : ConnectedRegularGraph n Δ × (Fin s → Fin n),
      (Cslib.Probability.PMF.uniformOfFintype _ p).toReal *
        ((simpleAlgo n s p.2).countQueries (DistanceQuery.oracleOf p.1.graph) : ℝ) =
    (n : ℝ) * (s : ℝ) + ((Δ * n / 2 : ℕ) : ℝ) +
      ∑ p : ConnectedRegularGraph n Δ × (Fin s → Fin n),
        (Cslib.Probability.PMF.uniformOfFintype _ p).toReal *
          ((candidateEdges p.1.graph p.2 \ p.1.edges).card : ℝ) := by
  classical
  simp_rw [ConnectedRegularGraph.edges_eq_edgeFinset]
  have hterm : ∀ p : ConnectedRegularGraph n Δ × (Fin s → Fin n),
      ((simpleAlgo n s p.2).countQueries (DistanceQuery.oracleOf p.1.graph) : ℝ) =
        ((n : ℝ) * (s : ℝ) + ((Δ * n / 2 : ℕ) : ℝ)) +
          ((candidateEdges p.1.graph p.2 \ p.1.graph.edgeFinset).card : ℝ) := by
    intro ⟨G, S⟩
    rw [simpleAlgo_countQueries_eq G.connected S]
    have hsub : G.graph.edgeFinset ⊆ candidateEdges G.graph S :=
      edgeFinset_subset_candidateEdges G.graph S
    have hcard : (candidateEdges G.graph S).card =
        G.graph.edgeFinset.card + (candidateEdges G.graph S \ G.graph.edgeFinset).card := by
      have h := Finset.card_sdiff_add_card_eq_card hsub
      omega
    rw [hcard, G.card_edgeFinset]
    push_cast
    ring
  simp_rw [hterm]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_uniformOfFintype_toReal,
    one_mul]

/-- **Theorem 2 (`\label{thm:random}`, `main.tex:171-176, 327-333`)**:
on uniformly random connected `Δ`-regular graphs (`Δ ≥ 2`) with `s = ⌊(log₂ n)^2⌋`,
1. `simpleAlgo` reconstructs every connected `Δ`-regular graph exactly (and `simpleParallelAlgo`
   parallelizes it in `2` rounds),
2. for every `ε > 0` and all sufficiently large `n` with `Even (Δ * n)`, the exact expected
   number of distance queries is at most `n · ⌊(log₂ n)^2⌋ + Δ n / 2 + ε`, and
3. the expected query complexity is `Õ(n)` (`IsTildeO ... (fun n ↦ (n : ℝ))`). -/
theorem simpleAlgo_randomRegular_queryComplexity {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    (∀ {n s : ℕ} (G : ConnectedRegularGraph n Δ) [DecidableRel G.graph.Adj] (S : Fin s → Fin n),
      (simpleAlgo n s S).eval (DistanceQuery.oracleOf G.graph) = G.graph.edgeFinset ∧
        (simpleParallelAlgo n s S).eval G.graph.dist = G.graph.edgeFinset ∧
        (simpleParallelAlgo n s S).rounds G.graph.dist = 2) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, Even (Δ * n) →
      ∀ [Nonempty (ConnectedRegularGraph n Δ)] [Nonempty (Fin n)],
        ∑ p : ConnectedRegularGraph n Δ × (Fin (paperSampleSize n) → Fin n),
          (Cslib.Probability.PMF.uniformOfFintype _ p).toReal *
            ((simpleAlgo n (paperSampleSize n) p.2).countQueries
              (DistanceQuery.oracleOf p.1.graph) : ℝ) ≤
          (n : ℝ) * (paperSampleSize n : ℝ) + ((Δ * n / 2 : ℕ) : ℝ) + ε) ∧
    IsTildeO (expectedRandomRegularQueries Δ paperSampleSize) (fun n ↦ (n : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n s G _ S
    have hpar := simpleParallelAlgo_spec G.connected S
    exact ⟨simpleAlgo_eval_eq G.connected S, hpar.1, hpar.2.1⟩
  · intro ε hε
    filter_upwards [lemma_random hΔ hε] with n hn heven _ _
    rw [expect_simpleAlgo_queries_eq_add_falsePositives]
    linarith [hn heven]
  · rw [isTildeO_iff]
    refine ⟨2, ?_⟩
    rw [Asymptotics.isBigO_iff]
    refine ⟨(Δ : ℝ) + 2, ?_⟩
    filter_upwards [lemma_random hΔ (show (0 : ℝ) < 1 by norm_num),
        tendsto_log2_nat.eventually (eventually_ge_atTop (1 : ℝ)),
        eventually_ge_atTop (1 : ℕ)] with n hrand hlog hn1
    have hnn : 0 ≤ expectedRandomRegularQueries Δ paperSampleSize n := by
      unfold expectedRandomRegularQueries
      split_ifs
      · exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
      · exact le_rfl
    have hRHS_nn : 0 ≤ (n : ℝ) * (log2 (n : ℝ)) ^ 2 := by positivity
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hRHS_nn]
    by_cases hne : Nonempty (ConnectedRegularGraph n Δ) ∧ 0 < n
    · have : Nonempty (ConnectedRegularGraph n Δ) := hne.1
      have : Nonempty (Fin n) := ⟨⟨0, hne.2⟩⟩
      have heven : Even (Δ * n) := by
        classical
        obtain ⟨G⟩ := hne.1
        exact ⟨G.graph.edgeFinset.card, by have := G.two_mul_card_edgeFinset; omega⟩
      rw [expectedRandomRegularQueries_eq_of_nonempty hne.2,
        expect_simpleAlgo_queries_eq_add_falsePositives]
      have hfp := hrand heven
      have hfl : (paperSampleSize n : ℝ) ≤ (log2 (n : ℝ)) ^ 2 := paperSampleSize_le_log2_sq n
      have hhalf : ((Δ * n / 2 : ℕ) : ℝ) ≤ (Δ : ℝ) * (n : ℝ) := by
        have : Δ * n / 2 ≤ Δ * n := Nat.div_le_self _ 2
        exact_mod_cast this
      have h1_le : (1 : ℝ) ≤ (n : ℝ) * (log2 (n : ℝ)) ^ 2 := by
        have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        nlinarith [sq_nonneg (log2 (n : ℝ) - 1)]
      have hlogsq : (1 : ℝ) ≤ (log2 (n : ℝ)) ^ 2 := by nlinarith
      have hΔn_le : (Δ : ℝ) * (n : ℝ) ≤ (Δ : ℝ) * ((n : ℝ) * (log2 (n : ℝ)) ^ 2) := by
        have hn_nn : (0 : ℝ) ≤ (Δ : ℝ) * (n : ℝ) := by positivity
        nlinarith
      nlinarith
    · simp only [expectedRandomRegularQueries, hne, ↓reduceDIte]
      positivity

/-- **Remark 1 Theorem 2 (`\label{remark:extra-work}`, `main.tex:209, 684`)**: for every `ε > 0`,
reducing `s` to `⌊log₂ n · (log₂ log₂ n)^(2 + ε)⌋` yields expected distance queries
`≤ n · log₂ n · (log₂ log₂ n)^(2 + ε) + Δ n / 2 + o(1)`. -/
theorem simpleAlgo_randomRegular_remark {Δ : ℕ} (hΔ : 2 ≤ Δ) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Even (Δ * n) →
      ∀ [Nonempty (ConnectedRegularGraph n Δ)] [Nonempty (Fin n)],
        ∑ p : ConnectedRegularGraph n Δ × (Fin (remarkSampleSize ε n) → Fin n),
          (Cslib.Probability.PMF.uniformOfFintype _ p).toReal *
            ((simpleAlgo n (remarkSampleSize ε n) p.2).countQueries
              (DistanceQuery.oracleOf p.1.graph) : ℝ) ≤
          (n : ℝ) * (log2 (n : ℝ) * (log2 (log2 (n : ℝ))) ^ (2 + ε)) +
            ((Δ * n / 2 : ℕ) : ℝ) + δ := by
  filter_upwards [lemma_random_remark hΔ hε hδ, eventually_ge_atTop (4 : ℕ)] with n hrand hn4
      heven _ _
  rw [expect_simpleAlgo_queries_eq_add_falsePositives]
  have hfl : (remarkSampleSize ε n : ℝ) ≤ log2 (n : ℝ) * (log2 (log2 (n : ℝ))) ^ (2 + ε) :=
    remarkSampleSize_le hn4
  have hmul : (n : ℝ) * (remarkSampleSize ε n : ℝ) ≤
      (n : ℝ) * (log2 (n : ℝ) * (log2 (log2 (n : ℝ))) ^ (2 + ε)) :=
    mul_le_mul_of_nonneg_left hfl (Nat.cast_nonneg n)
  linarith [hrand heven]

end RandomRegularReconstruction

/-! ### Lemma 6 (`\label{lem:single-iteration}`, `main.tex:693-708`) -/

section SingleIteration

/-- Deterministic equivalence (`\label{lem:single-iteration}`, second assertion):
for any connected `Δ`-regular graph `G` and sample `S`, `|\hat E| = Δ n / 2 ↔ \hat E = E`. -/
theorem candidateEdges_eq_edgeFinset_iff_card_eq {n Δ s : ℕ} (G : ConnectedRegularGraph n Δ)
    [DecidableRel G.graph.Adj] (S : Fin s → Fin n) :
    candidateEdges G.graph S = G.graph.edgeFinset ↔
      (candidateEdges G.graph S).card = Δ * n / 2 := by
  have hsub : G.graph.edgeFinset ⊆ candidateEdges G.graph S :=
    edgeFinset_subset_candidateEdges G.graph S
  have hcardE : G.graph.edgeFinset.card = Δ * n / 2 := G.card_edgeFinset
  constructor
  · intro h; rw [h, hcardE]
  · intro h
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [h, hcardE])).symm

/-- Parameterized **Lemma 6**:
`P_{G, S}[|\hat E| ≠ Δ n / 2] ≤ ε` and `1 - ε ≤ P_{G, S}[|\hat E| = Δ n / 2]`. -/
theorem lemma_single_iteration_param {Δ : ℕ} (hΔ : 2 ≤ Δ) (S_spec : DispParamSpec)
    (s : ℕ → ℕ) (hs_omega : IsOmegaLog s)
    (hs_dom : ∀ᶠ n : ℕ in atTop, log2 (n : ℝ) * S_spec.B n ≤ (s n : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even (Δ * n) →
      ∀ [Nonempty (ConnectedRegularGraph n Δ)] [Nonempty (Fin n)],
        1 - ε ≤ ((Cslib.Probability.PMF.uniformOfFintype
          (ConnectedRegularGraph n Δ × (Fin (s n) → Fin n))).toOuterMeasure
            {p | (candidateEdges p.1.graph p.2).card = Δ * n / 2}).toReal := by
  classical
  filter_upwards [expect_falsePositives_randomRegular_param hΔ S_spec s hs_omega hs_dom hε] with
      n hexp heven _ _
  rw [prob_compl_eq_one_sub]
  have hle : ((Cslib.Probability.PMF.uniformOfFintype
      (ConnectedRegularGraph n Δ × (Fin (s n) → Fin n))).toOuterMeasure
        {p | ¬ (candidateEdges p.1.graph p.2).card = Δ * n / 2}).toReal ≤ ε := by
    have hmono := prob_mono (α := ConnectedRegularGraph n Δ × (Fin (s n) → Fin n))
      (P := fun p ↦ ¬ (candidateEdges p.1.graph p.2).card = Δ * n / 2)
      (Q := fun p ↦ 1 ≤ (candidateEdges p.1.graph p.2 \ p.1.edges).card)
      (fun ⟨G, samp⟩ hne ↦ by
        dsimp only at hne ⊢
        rw [ConnectedRegularGraph.edges_eq_edgeFinset]
        by_contra h0
        have hzero : (candidateEdges G.graph samp \ G.graph.edgeFinset).card = 0 := by omega
        have hsub : candidateEdges G.graph samp ⊆ G.graph.edgeFinset :=
          Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hzero)
        have heq : candidateEdges G.graph samp = G.graph.edgeFinset :=
          Finset.Subset.antisymm hsub (edgeFinset_subset_candidateEdges G.graph samp)
        exact hne ((candidateEdges_eq_edgeFinset_iff_card_eq G samp).mp heq))
    exact hmono.trans ((prob_ge_one_le_expect_nat _).trans (hexp heven))
  linarith

/-- **Lemma 6 (`\label{lem:single-iteration}`, `main.tex:693-700`)**: for `Δ ≥ 2` and
`s = ⌊(log₂ n)^2⌋`, with probability `1 - o(1)` over `(G, S)`, `|\hat E| = Δ n / 2` (equivalently
`\hat E = E`). -/
theorem lemma_single_iteration {Δ : ℕ} (hΔ : 2 ≤ Δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even (Δ * n) →
      ∀ [Nonempty (ConnectedRegularGraph n Δ)] [Nonempty (Fin n)],
        1 - ε ≤ ((Cslib.Probability.PMF.uniformOfFintype
          (ConnectedRegularGraph n Δ × (Fin (paperSampleSize n) → Fin n))).toOuterMeasure
            {p | (candidateEdges p.1.graph p.2).card = Δ * n / 2}).toReal :=
  lemma_single_iteration_param hΔ (remarkDispSpec (show (0 : ℝ) < 1 by norm_num))
    paperSampleSize isOmegaLog_paperSampleSize paperSampleSize_ge_remarkSpec hε

/-- **Remark 1 Lemma 6**: `P_{G, S}[|\hat E| = Δ n / 2] = 1 - o(1)` for
`s = ⌊log₂ n · (log₂ log₂ n)^(2 + ε)⌋`. -/
theorem lemma_single_iteration_remark {Δ : ℕ} (hΔ : 2 ≤ Δ) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Even (Δ * n) →
      ∀ [Nonempty (ConnectedRegularGraph n Δ)] [Nonempty (Fin n)],
        1 - δ ≤ ((Cslib.Probability.PMF.uniformOfFintype
          (ConnectedRegularGraph n Δ × (Fin (remarkSampleSize ε n) → Fin n))).toOuterMeasure
            {p | (candidateEdges p.1.graph p.2).card = Δ * n / 2}).toReal :=
  lemma_single_iteration_param hΔ (remarkDispSpec (show (0 : ℝ) < ε / 2 by linarith))
    (remarkSampleSize ε) (isOmegaLog_remarkSampleSize hε) (remarkSampleSize_ge_halfSpec hε) hδ

end SingleIteration

/-! ### Metric Dimension (`Section 5`: Lemmas 8–9 and Corollary 6) -/

section MetricDimensionResults

/-- Edge-witness property of Lemma 8: for every edge `(a, b)`,
there is a vertex `c ∉ {a, b}` adjacent to `b` and not adjacent to `a`. -/
def HasNoncommonNeighbor {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b : V, G.Adj a b → ∃ c : V, c ≠ a ∧ c ≠ b ∧ G.Adj b c ∧ ¬ G.Adj a c

theorem hasNoncommonNeighbor_iff {V : Type*} (G : SimpleGraph V) :
    HasNoncommonNeighbor G ↔
      ∀ a b : V, G.Adj a b → ∃ c : V, c ≠ a ∧ c ≠ b ∧ G.Adj b c ∧ ¬ G.Adj a c := by
  rfl

/-- If a `Δ`-regular graph (`Δ ≥ 3`) violates `HasNoncommonNeighbor`, then some 4-vertex subset
spans at least `5` edges (`main.tex:788-796`). -/
private theorem exists_four_vert_five_edges_of_not_hasNoncommonNeighbor {n Δ : ℕ} (hΔ : 3 ≤ Δ)
    (G : ConnectedRegularGraph n Δ) (hnot : ¬ HasNoncommonNeighbor G.graph) :
    ∃ S : Finset (Fin n), S.card = 4 ∧
      5 ≤ @inducedEdgeCount (Fin n) _ _ G.graph (Classical.decRel _) S := by
  classical
  rw [hasNoncommonNeighbor_iff] at hnot
  push Not at hnot
  obtain ⟨a, b, hab, hfor⟩ := hnot
  let Nb : Finset (Fin n) := (G.graph.neighborFinset b).erase a
  have ha_mem : a ∈ G.graph.neighborFinset b := (G.graph.mem_neighborFinset b a).mpr hab.symm
  have hNb_card : Nb.card = Δ - 1 := by
    rw [Finset.card_erase_of_mem ha_mem, G.graph.card_neighborFinset_eq_degree,
      G.isRegularOfDegree.degree_eq b]
  have htwo : 1 < Nb.card := by omega
  obtain ⟨c₁, hc₁, c₂, hc₂, hc12⟩ := Finset.one_lt_card.mp htwo
  have hc₁_ne_a : c₁ ≠ a := (Finset.mem_erase.mp hc₁).1
  have hc₂_ne_a : c₂ ≠ a := (Finset.mem_erase.mp hc₂).1
  have hbc₁ : G.graph.Adj b c₁ := (G.graph.mem_neighborFinset b c₁).mp (Finset.mem_of_mem_erase hc₁)
  have hbc₂ : G.graph.Adj b c₂ := (G.graph.mem_neighborFinset b c₂).mp (Finset.mem_of_mem_erase hc₂)
  have hc₁_ne_b : c₁ ≠ b := hbc₁.ne'
  have hc₂_ne_b : c₂ ≠ b := hbc₂.ne'
  have hac₁ : G.graph.Adj a c₁ := hfor c₁ hc₁_ne_a hc₁_ne_b hbc₁
  have hac₂ : G.graph.Adj a c₂ := hfor c₂ hc₂_ne_a hc₂_ne_b hbc₂
  let S : Finset (Fin n) := {a, b, c₁, c₂}
  have hS_card : S.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hc12]
    · simp [hc₁_ne_b.symm, hc₂_ne_b.symm]
    · simp [hab.ne, hc₁_ne_a.symm, hc₂_ne_a.symm]
  let E5 : Finset (Sym2 (Fin n)) := {s(a, b), s(a, c₁), s(a, c₂), s(b, c₁), s(b, c₂)}
  have hE5_card : E5.card = 5 := by
    have hneL : ∀ {x y u v : Fin n}, x ≠ u → x ≠ v → s(x, y) ≠ s(u, v) := by
      intro x y u v h1 h2 heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1 rfl
      · exact h2 rfl
    have hneR : ∀ {x y u v : Fin n}, y ≠ u → y ≠ v → s(x, y) ≠ s(u, v) := by
      intro x y u v h1 h2 heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h2 rfl
      · exact h1 rfl
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      exact hneR hc₁_ne_b hc12
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hneL hab.ne hc₁_ne_a.symm, hneL hab.ne hc₂_ne_a.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hneR hc₁_ne_a hc12, hneL hab.ne hc₁_ne_a.symm, hneL hab.ne hc₂_ne_a.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hneR hab.ne' hc₁_ne_b.symm, hneR hab.ne' hc₂_ne_b.symm,
        hneL hab.ne hc₁_ne_a.symm, hneL hab.ne hc₂_ne_a.symm⟩
  have hE5_sub : E5 ⊆ (G.graph.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ S) := by
    intro e he
    simp only [E5, Finset.mem_insert, Finset.mem_singleton] at he
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    rcases he with rfl | rfl | rfl | rfl | rfl
    · refine ⟨hab, fun x hx ↦ ?_⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp [S]
    · refine ⟨hac₁, fun x hx ↦ ?_⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp [S]
    · refine ⟨hac₂, fun x hx ↦ ?_⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp [S]
    · refine ⟨hbc₁, fun x hx ↦ ?_⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp [S]
    · refine ⟨hbc₂, fun x hx ↦ ?_⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp [S]
  refine ⟨S, hS_card, ?_⟩
  rw [inducedEdgeCount_eq, ← hE5_card]
  refine Finset.card_le_card fun e he ↦ ?_
  have h := hE5_sub he
  simpa [Finset.mem_filter, SimpleGraph.mem_edgeFinset] using h

/-- **Lemma 8 (`\label{lem:metric-dimension}`, `main.tex:771-798`)**:
for every `Δ ≥ 2`, with probability `1 - o(1)` over uniformly random connected `Δ`-regular graphs
`G`, every edge `(a, b)` has a vertex `c ∉ {a, b}` adjacent to `b` and not adjacent to `a`. -/
theorem lemma_metric_dimension {Δ : ℕ} (hΔ : 2 ≤ Δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even (Δ * n) → ∀ [Nonempty (ConnectedRegularGraph n Δ)],
      1 - ε ≤ ((Cslib.Probability.PMF.uniformOfFintype (ConnectedRegularGraph n Δ)).toOuterMeasure
        {G | HasNoncommonNeighbor G.graph}).toReal := by
  classical
  by_cases h2 : Δ = 2
  · subst h2
    filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn4 _ _
    rw [prob_compl_eq_one_sub]
    have hzero : ((Cslib.Probability.PMF.uniformOfFintype
        (ConnectedRegularGraph n 2)).toOuterMeasure
        {G | ¬ HasNoncommonNeighbor G.graph}).toReal = 0 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
      have hemp : (Finset.univ.filter fun G : ConnectedRegularGraph n 2 ↦
          G ∈ {G | ¬ HasNoncommonNeighbor G.graph}) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro G _ hnot
        exact hnot fun a b hab ↦ twoRegular_exists_noncommon_neighbor hn4 G hab
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    linarith
  · have hΔ3 : 3 ≤ Δ := by omega
    obtain ⟨c, hc, N₀, hprob_sc⟩ := prob_config_simple_and_connected_ge hΔ3
    obtain ⟨C₀, hC₀, hdense⟩ := prob_config_exists_dense_subgraph_le (k := 4) (by omega) hΔ3
    have htend : Tendsto (fun n : ℕ ↦ (C₀ / (n : ℝ)) / c) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ C₀ * ((n : ℝ)⁻¹)) atTop (𝓝 (C₀ * 0)) :=
        Tendsto.const_mul C₀ tendsto_natCast_atTop_atTop.inv_tendsto_atTop
      rw [mul_zero] at h1
      have h2 := h1.div_const c
      rw [zero_div] at h2
      simpa [div_eq_mul_inv] using h2
    filter_upwards [htend.eventually (eventually_le_nhds hε),
        eventually_ge_atTop (max N₀ 7)] with n hsmall hn heven _
    have hN₀ : N₀ ≤ n := le_trans (le_max_left N₀ 7) hn
    have hn7 : 7 ≤ n := le_trans (le_max_right N₀ 7) hn
    have : Nonempty (Config n Δ) :=
      Fintype.card_pos_iff.mp (by rw [card_config heven]; exact Nat.doubleFactorial_pos _)
    rw [prob_compl_eq_one_sub]
    have hsc : c ≤ ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
        {C | C.IsSimple ∧ C.toSimpleGraph.Connected}).toReal := hprob_sc hN₀ heven
    have hprob_pos : 0 < ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
        {C | C.IsSimple ∧ C.toSimpleGraph.Connected}).toReal := lt_of_lt_of_le hc hsc
    have hsub : ((Cslib.Probability.PMF.uniformOfFintype
        (ConnectedRegularGraph n Δ)).toOuterMeasure
          {G | ¬ HasNoncommonNeighbor G.graph}).toReal ≤
        ((Cslib.Probability.PMF.uniformOfFintype (ConnectedRegularGraph n Δ)).toOuterMeasure
          {G | ∃ S : Finset (Fin n), S.card = 4 ∧
            5 ≤ @inducedEdgeCount (Fin n) _ _ G.graph (Classical.decRel _) S}).toReal :=
      prob_mono fun G hnot ↦ exists_four_vert_five_edges_of_not_hasNoncommonNeighbor hΔ3 G hnot
    have htrans := prob_connectedRegular_le_div_prob_config (n := n) (Δ := Δ)
      (fun G ↦ ∃ S : Finset (Fin n), S.card = 4 ∧
        5 ≤ @inducedEdgeCount (Fin n) _ _ G (Classical.decRel _) S)
    have hdense_n : ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
        {C | ∃ S : Finset (Fin n), S.card = 4 ∧
          5 ≤ @inducedEdgeCount (Fin n) _ _ C.toSimpleGraph (Classical.decRel _) S}).toReal ≤
        C₀ / (n : ℝ) := by
      have h4 : 4 * (4 + 1) ≤ Δ * n := by nlinarith
      refine (prob_mono fun C hC ↦ ?_).trans (hdense h4 heven)
      obtain ⟨S, hS4, hge⟩ := hC
      refine ⟨S, hS4, ?_⟩
      rwa [inducedEdgeCount_congr_dec C.toSimpleGraph (instDecidableRelConfigAdj C)
        (Classical.decRel _)]
    have hdiv : ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
        {C | ∃ S : Finset (Fin n), S.card = 4 ∧
          5 ≤ @inducedEdgeCount (Fin n) _ _ C.toSimpleGraph (Classical.decRel _) S}).toReal /
        ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
          {C | C.IsSimple ∧ C.toSimpleGraph.Connected}).toReal ≤ (C₀ / (n : ℝ)) / c := by
      calc _ ≤ (C₀ / (n : ℝ)) /
            ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
              {C | C.IsSimple ∧ C.toSimpleGraph.Connected}).toReal :=
            div_le_div_of_nonneg_right hdense_n hprob_pos.le
        _ ≤ (C₀ / (n : ℝ)) / c :=
            div_le_div_of_nonneg_left (by positivity) hc hsc
    linarith [hsub.trans (htrans.trans hdiv)]

/-- Deterministic heart of Lemma 9 (`\label{lem:landmarks}`, `main.tex:823-839`):
if `G` is connected, satisfies `HasNoncommonNeighbor G`, and `candidateEdges G S = G.edgeFinset`,
then `Set.range S` is a resolving set (`IsResolvingSet`) for `G`. -/
theorem isResolvingSet_of_hasNoncommonNeighbor_and_candidateEdges_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hE1 : HasNoncommonNeighbor G) {s : ℕ} {S : Fin s → V}
    (hE2 : candidateEdges G S = G.edgeFinset) :
    IsResolvingSet G (Set.range S) := by
  refine (SimpleGraph.Connected.isMetricGenerator_iff_dist hconn (Set.range S)).mpr fun a b hab ↦ ?_
  by_cases hadj : G.Adj a b
  · obtain ⟨c, hca, hcb, hbc, hnac⟩ := hE1 a b hadj
    have hnot_mem : s(a, c) ∉ candidateEdges G S := by
      rw [hE2, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact hnac
    have hdist : ∃ i : Fin s, Distinguishes G (S i) a c := by
      by_contra hno
      push Not at hno
      exact hnot_mem (mem_candidateEdges_mk.mpr ⟨hca.symm, hno⟩)
    obtain ⟨i, hi⟩ := hdist
    rw [distinguishes_iff_dist_add_two_of_connected hconn] at hi
    have hbc_nd := not_distinguishes_of_adj hbc (S i)
    rw [distinguishes_iff_dist_add_two_of_connected hconn] at hbc_nd
    refine ⟨S i, ⟨i, rfl⟩, ?_⟩
    omega
  · have hnot_mem : s(a, b) ∉ candidateEdges G S := by
      rw [hE2, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact hadj
    have hdist : ∃ i : Fin s, Distinguishes G (S i) a b := by
      by_contra hno
      push Not at hno
      exact hnot_mem (mem_candidateEdges_mk.mpr ⟨hab, hno⟩)
    obtain ⟨i, hi⟩ := hdist
    rw [distinguishes_iff_dist_add_two_of_connected hconn] at hi
    refine ⟨S i, ⟨i, rfl⟩, ?_⟩
    omega

/-- Parameterized **Lemma 9**: with probability `1 - o(1)`, `Set.range S`
is a resolving set for a uniformly random connected `Δ`-regular graph `G`. -/
theorem lemma_landmarks_param {Δ : ℕ} (hΔ : 2 ≤ Δ) (S_spec : DispParamSpec)
    (s : ℕ → ℕ) (hs_omega : IsOmegaLog s)
    (hs_dom : ∀ᶠ n : ℕ in atTop, log2 (n : ℝ) * S_spec.B n ≤ (s n : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even (Δ * n) →
      ∀ [Nonempty (ConnectedRegularGraph n Δ)] [Nonempty (Fin n)],
        1 - ε ≤ ((Cslib.Probability.PMF.uniformOfFintype
          (ConnectedRegularGraph n Δ × (Fin (s n) → Fin n))).toOuterMeasure
            {p | IsResolvingSet p.1.graph (Set.range p.2)}).toReal := by
  classical
  have h1 := lemma_metric_dimension hΔ (ε := ε / 2) (by linarith)
  have h2 := lemma_single_iteration_param hΔ S_spec s hs_omega hs_dom (ε := ε / 2) (by linarith)
  filter_upwards [h1, h2] with n h1n h2n heven _ _
  rw [prob_compl_eq_one_sub]
  have hnot_le : ((Cslib.Probability.PMF.uniformOfFintype
      (ConnectedRegularGraph n Δ × (Fin (s n) → Fin n))).toOuterMeasure
        {p | ¬ IsResolvingSet p.1.graph (Set.range p.2)}).toReal ≤ ε := by
    have hmono : ((Cslib.Probability.PMF.uniformOfFintype
        (ConnectedRegularGraph n Δ × (Fin (s n) → Fin n))).toOuterMeasure
          {p | ¬ IsResolvingSet p.1.graph (Set.range p.2)}).toReal ≤
        ((Cslib.Probability.PMF.uniformOfFintype
          (ConnectedRegularGraph n Δ × (Fin (s n) → Fin n))).toOuterMeasure
            {p | ¬ HasNoncommonNeighbor p.1.graph ∨
              ¬ (candidateEdges p.1.graph p.2).card = Δ * n / 2}).toReal := by
      refine prob_mono fun ⟨G, samp⟩ hnr ↦ ?_
      by_contra hboth
      push Not at hboth
      have heq := (candidateEdges_eq_edgeFinset_iff_card_eq G samp).mpr hboth.2
      exact hnr (isResolvingSet_of_hasNoncommonNeighbor_and_candidateEdges_eq
        G.connected hboth.1 heq)
    have hunion := prob_union_le
      (α := ConnectedRegularGraph n Δ × (Fin (s n) → Fin n))
      (fun p ↦ ¬ HasNoncommonNeighbor p.1.graph)
      (fun p ↦ ¬ (candidateEdges p.1.graph p.2).card = Δ * n / 2)
    have hfst : ((Cslib.Probability.PMF.uniformOfFintype
        (ConnectedRegularGraph n Δ × (Fin (s n) → Fin n))).toOuterMeasure
          {p | ¬ HasNoncommonNeighbor p.1.graph}).toReal ≤ ε / 2 := by
      rw [prob_prod_fst (fun G : ConnectedRegularGraph n Δ ↦ ¬ HasNoncommonNeighbor G.graph)]
      have h := h1n heven
      rw [prob_compl_eq_one_sub] at h
      linarith
    have hsnd : ((Cslib.Probability.PMF.uniformOfFintype
        (ConnectedRegularGraph n Δ × (Fin (s n) → Fin n))).toOuterMeasure
          {p | ¬ (candidateEdges p.1.graph p.2).card = Δ * n / 2}).toReal ≤ ε / 2 := by
      have h := h2n heven
      rw [prob_compl_eq_one_sub] at h
      linarith
    linarith [hmono.trans hunion]
  linarith

/-- **Lemma 9 (`\label{lem:landmarks}`, `main.tex:808-842`)**: for `Δ ≥ 2`, with probability
`1 - o(1)` over uniformly random `(G, S)` with `s = ⌊(log₂ n)^2⌋`, `Set.range S` is a resolving
set for `G`. -/
theorem lemma_landmarks {Δ : ℕ} (hΔ : 2 ≤ Δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even (Δ * n) →
      ∀ [Nonempty (ConnectedRegularGraph n Δ)] [Nonempty (Fin n)],
        1 - ε ≤ ((Cslib.Probability.PMF.uniformOfFintype
          (ConnectedRegularGraph n Δ × (Fin (paperSampleSize n) → Fin n))).toOuterMeasure
            {p | IsResolvingSet p.1.graph (Set.range p.2)}).toReal :=
  lemma_landmarks_param hΔ (remarkDispSpec (show (0 : ℝ) < 1 by norm_num))
    paperSampleSize isOmegaLog_paperSampleSize paperSampleSize_ge_remarkSpec hε

/-- **Remark 1 Lemma 9**: `Set.range S` is a resolving set with probability `1 - o(1)` for
`s = ⌊log₂ n · (log₂ log₂ n)^(2 + ε)⌋`. -/
theorem lemma_landmarks_remark {Δ : ℕ} (hΔ : 2 ≤ Δ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Even (Δ * n) →
      ∀ [Nonempty (ConnectedRegularGraph n Δ)] [Nonempty (Fin n)],
        1 - δ ≤ ((Cslib.Probability.PMF.uniformOfFintype
          (ConnectedRegularGraph n Δ × (Fin (remarkSampleSize ε n) → Fin n))).toOuterMeasure
            {p | IsResolvingSet p.1.graph (Set.range p.2)}).toReal :=
  lemma_landmarks_param hΔ (remarkDispSpec (show (0 : ℝ) < ε / 2 by linarith))
    (remarkSampleSize ε) (isOmegaLog_remarkSampleSize hε) (remarkSampleSize_ge_halfSpec hε) hδ

/-- If a sample `S : Fin s → V` yields a resolving set, then `metricDimension G ≤ s`. -/
theorem metricDimension_le_of_isResolvingSet_range {V : Type*}
    {G : SimpleGraph V} {s : ℕ} {S : Fin s → V} (hS : IsResolvingSet G (Set.range S)) :
    metricDimension G ≤ s := by
  classical
  let T : Finset V := Finset.univ.image S
  have hT_coe : (T : Set V) = Set.range S := by
    ext v
    simp [T]
  have hle : G.metricDim ≤ T.card :=
    SimpleGraph.metricDim_le_of_isMetricGenerator (hT_coe.symm ▸ hS)
  exact hle.trans (Finset.card_image_le.trans (by simp))

/-- Parameterized **Corollary 6**:
`P_G[metricDimension G ≤ s n] ≥ 1 - ε`. -/
theorem corollary_metric_dimension_param {Δ : ℕ} (hΔ : 2 ≤ Δ) (S_spec : DispParamSpec)
    (s : ℕ → ℕ) (hs_omega : IsOmegaLog s)
    (hs_dom : ∀ᶠ n : ℕ in atTop, log2 (n : ℝ) * S_spec.B n ≤ (s n : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even (Δ * n) →
      ∀ [Nonempty (ConnectedRegularGraph n Δ)] [Nonempty (Fin n)],
        1 - ε ≤ ((Cslib.Probability.PMF.uniformOfFintype
          (ConnectedRegularGraph n Δ)).toOuterMeasure
            {G | metricDimension G.graph ≤ s n}).toReal := by
  classical
  filter_upwards [lemma_landmarks_param hΔ S_spec s hs_omega hs_dom hε] with n hland heven _ _
  rw [prob_compl_eq_one_sub]
  have hle : ((Cslib.Probability.PMF.uniformOfFintype
      (ConnectedRegularGraph n Δ)).toOuterMeasure
        {G | ¬ metricDimension G.graph ≤ s n}).toReal ≤ ε := by
    rw [← prob_prod_fst (β := Fin (s n) → Fin n)
      (fun G : ConnectedRegularGraph n Δ ↦ ¬ metricDimension G.graph ≤ s n)]
    have hmono : ((Cslib.Probability.PMF.uniformOfFintype
        (ConnectedRegularGraph n Δ × (Fin (s n) → Fin n))).toOuterMeasure
          {p | ¬ metricDimension p.1.graph ≤ s n}).toReal ≤
        ((Cslib.Probability.PMF.uniformOfFintype
          (ConnectedRegularGraph n Δ × (Fin (s n) → Fin n))).toOuterMeasure
            {p | ¬ IsResolvingSet p.1.graph (Set.range p.2)}).toReal :=
      prob_mono fun ⟨G, samp⟩ hgt hres ↦ hgt (metricDimension_le_of_isResolvingSet_range hres)
    have h := hland heven
    rw [prob_compl_eq_one_sub] at h
    linarith
  linarith

/-- **Corollary 6 (`\label{cor:metric_dimention}`, `main.tex:203-207, 844-845`)**:
for every `Δ ≥ 2`, with probability `1 - o(1)`, the metric dimension of a uniformly random
connected `Δ`-regular graph on `n` vertices is at most `(log₂ n)^2`. -/
theorem corollary_metric_dimension {Δ : ℕ} (hΔ : 2 ≤ Δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even (Δ * n) →
      ∀ [Nonempty (ConnectedRegularGraph n Δ)] [Nonempty (Fin n)],
        1 - ε ≤ ((Cslib.Probability.PMF.uniformOfFintype
          (ConnectedRegularGraph n Δ)).toOuterMeasure
            {G | (metricDimension G.graph : ℝ) ≤ (log2 (n : ℝ)) ^ 2}).toReal := by
  filter_upwards [corollary_metric_dimension_param hΔ
    (remarkDispSpec (show (0 : ℝ) < 1 by norm_num))
    paperSampleSize isOmegaLog_paperSampleSize paperSampleSize_ge_remarkSpec hε] with n hn heven _ _
  refine (hn heven).trans (prob_mono fun G hle ↦ ?_)
  exact (Nat.cast_le.mpr hle).trans (paperSampleSize_le_log2_sq n)

/-- **Remark 1 Corollary 6 (`\label{remark:extra-work}`, `main.tex:210`)**:
for every `Δ ≥ 2` and `ε > 0`, with probability `1 - o(1)`, the metric dimension of a uniformly
random connected `Δ`-regular graph on `n` vertices is at most
`log₂ n · (log₂ log₂ n)^(2 + ε)`. -/
theorem corollary_metric_dimension_remark {Δ : ℕ} (hΔ : 2 ≤ Δ) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Even (Δ * n) →
      ∀ [Nonempty (ConnectedRegularGraph n Δ)] [Nonempty (Fin n)],
        1 - δ ≤ ((Cslib.Probability.PMF.uniformOfFintype
          (ConnectedRegularGraph n Δ)).toOuterMeasure
            {G | (metricDimension G.graph : ℝ) ≤
              log2 (n : ℝ) * (log2 (log2 (n : ℝ))) ^ (2 + ε)}).toReal := by
  filter_upwards [corollary_metric_dimension_param hΔ
    (remarkDispSpec (show (0 : ℝ) < ε / 2 by linarith))
    (remarkSampleSize ε) (isOmegaLog_remarkSampleSize hε) (remarkSampleSize_ge_halfSpec hε) hδ,
    eventually_ge_atTop (4 : ℕ)] with n hn hn4 heven _ _
  refine (hn heven).trans (prob_mono fun G hle ↦ ?_)
  exact (Nat.cast_le.mpr hle).trans (remarkSampleSize_le hn4)

end MetricDimensionResults

end Papers.arxiv_2112_04549
