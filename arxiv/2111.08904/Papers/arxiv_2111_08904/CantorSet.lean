module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimberly Ayers, Dmitry Dmitrishin, Ami
   Radunskaya, Alexander Stokolos, Constantine Stokolos, "Search for Invariant Sets of the
   Generalized Tent Map", arXiv:2111.08904, https://arxiv.org/abs/2111.08904. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IntervalMap.AffineCantorSet
public import Papers.arxiv_2111_08904.Subcycles

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Invariant Cantor Set, Ternary Shift Dynamics, and Density of Periodic Points

This module formalizes the repelling invariant Cantor set of the generalized tent map
`Papers.arxiv_2111_08904.genTentMap`, its symbolic ternary shift dynamics at $H = 3$, the
partition into first- and second-type Cantor points, and the density of periodic points
(`arXiv:2111.08904`, Sections 1 and 6):

1. **Invariant repeller $\Gamma_H$ (`Papers.arxiv_2111_08904.tentInvariantSet`)**:
   closedness of $\Gamma_H = \{x \in \mathbb{R} \mid \forall n \in \mathbb{N},\; f_H^n(x) \in
   [0, 1]\}$ and divergence $f_H^k(x_0) \to -\infty$ whenever $H > 2$ and $x_0 \notin \Gamma_H$.
2. **Middle-third Cantor set at $H = 3$ (`Papers.arxiv_2111_08904.cantorTernaryMap`)**:
   characterization of `tentInvariantSet 3` as the ternary Cantor series image
   `Set.range cantorTernaryMap` and via `Dynamics.middleThirdIFS`, exact Hausdorff dimension
   $\log 2 / \log 3$, zero Lebesgue measure, and uncountability.
3. **Symbolic shift dynamics and first/second type points**:
   topological semi-conjugacy `genTentMap 3 ∘ cantorTernaryMap = cantorTernaryMap ∘ cantorTentShift`
   (`Papers.arxiv_2111_08904.cantorTentShift`), countable first-type endpoints
   (`Papers.arxiv_2111_08904.cantorFirstTypeSet`), second-type points
   (`Papers.arxiv_2111_08904.cantorSecondTypeSet`) containing all periodic points, exact
   equivalence between `genTentMap 3`-periodicity and `cantorTentShift`-periodicity (together with
   preperiodicity and explicit counterexamples for periodic ternary sequences of odd flip parity),
   and density of periodic points in `tentInvariantSet 3` and `cantorFirstTypeSet`.

## Main declarations

* `Papers.arxiv_2111_08904.tentInvariantSet`,
  `Papers.arxiv_2111_08904.tentInvariantSet_def`,
  `Papers.arxiv_2111_08904.mem_tentInvariantSet_iff`,
  `Papers.arxiv_2111_08904.isClosed_tentInvariantSet`,
  `Papers.arxiv_2111_08904.tendsto_iterate_genTentMap_atBot_of_not_mem_tentInvariantSet`.
* `Papers.arxiv_2111_08904.cantorTernaryMap`,
  `Papers.arxiv_2111_08904.cantorTernaryMap_def`,
  `Papers.arxiv_2111_08904.cantorTernaryMap_apply`,
  `Papers.arxiv_2111_08904.tentInvariantSet_three_eq_range_cantorTernaryMap`,
  `Papers.arxiv_2111_08904.tentInvariantSet_three_eq_middleThirdIFS`,
  `Papers.arxiv_2111_08904.isClosed_tentInvariantSet_three`,
  `Papers.arxiv_2111_08904.dimH_tentInvariantSet_three`,
  `Papers.arxiv_2111_08904.volume_tentInvariantSet_three`,
  `Papers.arxiv_2111_08904.uncountable_tentInvariantSet_three`.
* `Papers.arxiv_2111_08904.cantorTentShift`,
  `Papers.arxiv_2111_08904.cantorTentShift_def`,
  `Papers.arxiv_2111_08904.cantorTentShift_apply`,
  `Papers.arxiv_2111_08904.genTentMap_three_cantorTernaryMap`,
  `Papers.arxiv_2111_08904.cantorFirstTypeSet`,
  `Papers.arxiv_2111_08904.cantorFirstTypeSet_def`,
  `Papers.arxiv_2111_08904.cantorSecondTypeSet`,
  `Papers.arxiv_2111_08904.cantorSecondTypeSet_def`,
  `Papers.arxiv_2111_08904.cantorFirstTypeSet_subset_tentInvariantSet_three`,
  `Papers.arxiv_2111_08904.countable_cantorFirstTypeSet`,
  `Papers.arxiv_2111_08904.periodicPts_genTentMap_three_subset_cantorSecondTypeSet`,
  `Papers.arxiv_2111_08904.countable_periodicPts_genTentMap_three`,
  `Papers.arxiv_2111_08904.mem_periodicPts_genTentMap_three_iff`,
  `Papers.arxiv_2111_08904.exists_periodic_ternary_of_mem_periodicPts_genTentMap_three`,
  `Papers.arxiv_2111_08904.periodic_ternary_preperiodic_genTentMap_three`,
  `Papers.arxiv_2111_08904.periodic_ternary_not_periodicPt_counterexample`,
  `Papers.arxiv_2111_08904.exists_periodicPt_dist_lt_of_mem_tentInvariantSet_three`,
  `Papers.arxiv_2111_08904.exists_periodicPt_dist_lt_of_mem_cantorFirstTypeSet`.

## Source correspondence

Corresponds to `Tent.tex` (`arXiv:2111.08904`):
* Section `\label{sec:background}` (invariant set and escape to $-\infty$):
  `Papers.arxiv_2111_08904.tentInvariantSet`,
  `Papers.arxiv_2111_08904.isClosed_tentInvariantSet`,
  `Papers.arxiv_2111_08904.tendsto_iterate_genTentMap_atBot_of_not_mem_tentInvariantSet`.
* Section `\label{sec:DistributionCyclicPoints}` (middle-third Cantor set at $H = 3$, shift
  dynamics, first/second type points, and density of periodic points):
  `Papers.arxiv_2111_08904.cantorTernaryMap`,
  `Papers.arxiv_2111_08904.tentInvariantSet_three_eq_range_cantorTernaryMap`,
  `Papers.arxiv_2111_08904.tentInvariantSet_three_eq_middleThirdIFS`,
  `Papers.arxiv_2111_08904.dimH_tentInvariantSet_three`,
  `Papers.arxiv_2111_08904.isClosed_tentInvariantSet_three`,
  `Papers.arxiv_2111_08904.uncountable_tentInvariantSet_three`,
  `Papers.arxiv_2111_08904.volume_tentInvariantSet_three`,
  `Papers.arxiv_2111_08904.cantorTentShift`,
  `Papers.arxiv_2111_08904.genTentMap_three_cantorTernaryMap`,
  `Papers.arxiv_2111_08904.cantorFirstTypeSet`,
  `Papers.arxiv_2111_08904.cantorSecondTypeSet`,
  `Papers.arxiv_2111_08904.cantorFirstTypeSet_subset_tentInvariantSet_three`,
  `Papers.arxiv_2111_08904.countable_cantorFirstTypeSet`,
  `Papers.arxiv_2111_08904.periodicPts_genTentMap_three_subset_cantorSecondTypeSet`,
  `Papers.arxiv_2111_08904.countable_periodicPts_genTentMap_three`,
  `Papers.arxiv_2111_08904.mem_periodicPts_genTentMap_three_iff`,
  `Papers.arxiv_2111_08904.exists_periodic_ternary_of_mem_periodicPts_genTentMap_three`,
  `Papers.arxiv_2111_08904.periodic_ternary_preperiodic_genTentMap_three`,
  `Papers.arxiv_2111_08904.periodic_ternary_not_periodicPt_counterexample`,
  `Papers.arxiv_2111_08904.exists_periodicPt_dist_lt_of_mem_tentInvariantSet_three`,
  `Papers.arxiv_2111_08904.exists_periodicPt_dist_lt_of_mem_cantorFirstTypeSet`.

## Formalization Notes

* In Section `\label{sec:DistributionCyclicPoints}`, the text states that points whose ternary
  expansion is periodic are themselves periodic points of `genTentMap 3`. Because `genTentMap 3`
  acts on ternary sequences via `cantorTentShift` (which flips digits $0 \leftrightarrow 2$
  after each digit $2$), a purely periodic ternary expansion is always preperiodic under
  `genTentMap 3` (`Papers.arxiv_2111_08904.periodic_ternary_preperiodic_genTentMap_three`), but
  is a periodic point of `genTentMap 3` if and only if the sequence is periodic under
  `cantorTentShift` (`Papers.arxiv_2111_08904.mem_periodicPts_genTentMap_three_iff`), i.e. the
  flip parity over one period is even. For example, $(2, 2, 2, \dots)$ represents $x = 1$ (orbit
  $1 \mapsto 0 \mapsto 0 \mapsto \dots$) and $(0, 2, 0, 2, \dots)$ represents $x = 1/4$ in the
  second-type set (orbit $1/4 \mapsto 3/4 \mapsto 3/4 \mapsto \dots$), neither of which is
  periodic (`Papers.arxiv_2111_08904.periodic_ternary_not_periodicPt_counterexample`).
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2111_08904

/-! ### Section 1: Maximal bounded invariant set and escape to $-\infty$ -/

section GeneralInvariantSet

/-- Maximal bounded invariant set $\Gamma_H = \{x \in \mathbb{R} \mid \forall n \in \mathbb{N},\;
f_H^n(x) \in [0, 1]\}$ of the generalized tent map `genTentMap H`. -/
def tentInvariantSet (H : ℝ) : Set ℝ :=
  {x : ℝ | ∀ n : ℕ, (genTentMap H)^[n] x ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional equality for `tentInvariantSet`. -/
theorem tentInvariantSet_def (H : ℝ) :
    tentInvariantSet H = {x : ℝ | ∀ n : ℕ, (genTentMap H)^[n] x ∈ Set.Icc (0 : ℝ) 1} := rfl

/-- Membership characterization for `tentInvariantSet`. -/
@[simp, grind =]
theorem mem_tentInvariantSet_iff {H : ℝ} {x : ℝ} :
    x ∈ tentInvariantSet H ↔ ∀ n : ℕ, (genTentMap H)^[n] x ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- Closedness of `tentInvariantSet H` for every $H \in \mathbb{R}$. -/
theorem isClosed_tentInvariantSet (H : ℝ) : IsClosed (tentInvariantSet H) := by
  rw [show tentInvariantSet H = ⋂ n : ℕ, ((genTentMap H)^[n]) ⁻¹' Set.Icc 0 1 by ext x; simp]
  exact isClosed_iInter fun n ↦ isClosed_Icc.preimage ((continuous_genTentMap H).iterate n)

/-- Whenever $H > 2$ and $x_0 \notin \mathrm{tentInvariantSet}\ H$, the forward orbit
$(f_H)^k(x_0)$ diverges to $-\infty$ as $k \to \infty$. -/
theorem tendsto_iterate_genTentMap_atBot_of_not_mem_tentInvariantSet
    {H : ℝ} (hH : 2 < H) {x₀ : ℝ} (hx₀ : x₀ ∉ tentInvariantSet H) :
    Tendsto (fun k : ℕ ↦ (genTentMap H)^[k] x₀) atTop atBot := by
  rw [mem_tentInvariantSet_iff] at hx₀
  push Not at hx₀
  obtain ⟨n₀, hn₀⟩ := hx₀
  have hneg_after : ∀ y : ℝ, y < 0 →
      Tendsto (fun k : ℕ ↦ (genTentMap H)^[k] y) atTop atBot := by
    intro y hy
    have hpow : Tendsto (fun k : ℕ ↦ H ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by linarith)
    refine (hpow.atTop_mul_const_of_neg hy).congr fun k ↦ ?_
    exact (iterate_genTentMap_of_nonpos (by linarith) hy.le k).symm
  rcases not_and_or.mp hn₀ with hlt0 | hgt1
  · rw [← tendsto_add_atTop_iff_nat n₀]
    simpa only [Function.iterate_add_apply] using hneg_after _ (not_le.mp hlt0)
  · have h1_neg : genTentMap H ((genTentMap H)^[n₀] x₀) < 0 := by
      rw [genTentMap_of_half_le (by linarith [not_le.mp hgt1])]
      exact mul_neg_of_pos_of_neg (by linarith) (by linarith [not_le.mp hgt1])
    rw [← tendsto_add_atTop_iff_nat (n₀ + 1)]
    simpa only [Function.iterate_add_apply, Function.iterate_succ_apply'] using
      hneg_after _ h1_neg

end GeneralInvariantSet

/-! ### Section 2: Middle-third Cantor set at $H = 3$ and symbolic shift dynamics -/

section TernaryCantorSet

/-- Ternary Cantor series map $\Phi(\alpha) = \sum_{n=0}^{\infty} \frac{2 \alpha_n}{3^{n+1}}$
mapping binary sequences $\alpha : \mathbb{N} \to \mathrm{Fin}\,2$ into $[0, 1]$. -/
noncomputable def cantorTernaryMap (α : ℕ → Fin 2) : ℝ :=
  ∑' n : ℕ, (2 * ((α n).1 : ℝ)) * (3 : ℝ)⁻¹ ^ (n + 1)

/-- Definitional equality for `cantorTernaryMap`. -/
theorem cantorTernaryMap_def (α : ℕ → Fin 2) :
    cantorTernaryMap α = ∑' n : ℕ, (2 * ((α n).1 : ℝ)) * (3 : ℝ)⁻¹ ^ (n + 1) := rfl

/-- Pointwise evaluation formula for `cantorTernaryMap`. -/
@[simp, grind =]
theorem cantorTernaryMap_apply (α : ℕ → Fin 2) :
    cantorTernaryMap α = ∑' n : ℕ, (2 * ((α n).1 : ℝ)) * (3 : ℝ)⁻¹ ^ (n + 1) := rfl

private lemma summable_cantorTernaryMap (α : ℕ → Fin 2) :
    Summable fun n : ℕ ↦ (2 * ((α n).1 : ℝ)) * (3 : ℝ)⁻¹ ^ (n + 1) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (Summable.mul_left 2 ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3⁻¹)
      (by norm_num : (3 : ℝ)⁻¹ < 1)).comp_injective Nat.succ_injective))
  have hle : ((α n).1 : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (α n).isLt
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private lemma cantorTernaryMap_one : cantorTernaryMap (fun _ ↦ 1) = 1 := by
  rw [cantorTernaryMap_apply, show (fun n : ℕ ↦ (2 * (((1 : Fin 2).1 : ℝ))) * (3 : ℝ)⁻¹ ^ (n + 1)) =
      fun n : ℕ ↦ (2 / 3 : ℝ) * (3 : ℝ)⁻¹ ^ n from by
    ext n; simp only [Fin.val_one, Nat.cast_one, mul_one, pow_succ']; ring,
    tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

private lemma cantorTernaryMap_mem_Icc (α : ℕ → Fin 2) :
    cantorTernaryMap α ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨tsum_nonneg fun _ ↦ by positivity, ?_⟩
  rw [← cantorTernaryMap_one]
  refine (summable_cantorTernaryMap α).tsum_le_tsum (fun n ↦ ?_) (summable_cantorTernaryMap _)
  have hle : ((α n).1 : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (α n).isLt
  have h1 : ((1 : Fin 2).1 : ℝ) = 1 := by simp
  rw [h1]; gcongr

private lemma cantorTernaryMap_succ_decomp (α : ℕ → Fin 2) :
    cantorTernaryMap α =
      (2 * ((α 0).1 : ℝ)) / 3 + (1 / 3) * cantorTernaryMap (fun n ↦ α (n + 1)) := by
  rw [cantorTernaryMap_apply α, (summable_cantorTernaryMap α).tsum_eq_zero_add, pow_one,
    cantorTernaryMap_apply (fun n ↦ α (n + 1)), ← tsum_mul_left, one_div, div_eq_mul_inv]
  congr 1; refine tsum_congr fun n ↦ ?_; rw [pow_succ']; ring

private lemma cantorTernaryMap_eq_sum_add_pow (n : ℕ) (α : ℕ → Fin 2) :
    cantorTernaryMap α =
      (∑ j : Fin n, (2 * ((α j.1).1 : ℝ)) * (3 : ℝ)⁻¹ ^ (j.1 + 1)) +
        (3 : ℝ)⁻¹ ^ n * cantorTernaryMap (fun k ↦ α (n + k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, ih, cantorTernaryMap_succ_decomp (fun k ↦ α (n + k))]
    simp only [Fin.val_castSucc, Fin.val_last, add_zero]
    rw [show (fun k ↦ α (n + (k + 1))) = fun k ↦ α (n + 1 + k) from
      funext fun k ↦ congrArg α (by omega), pow_succ']; ring

private lemma cantorTernaryMap_head_eq_of_eq {α β : ℕ → Fin 2}
    (hab : cantorTernaryMap α = cantorTernaryMap β) : α 0 = β 0 := by
  by_contra hne
  have hα := cantorTernaryMap_succ_decomp α; have hβ := cantorTernaryMap_succ_decomp β
  have hmemα := cantorTernaryMap_mem_Icc (fun k ↦ α (k + 1))
  have hmemβ := cantorTernaryMap_mem_Icc (fun k ↦ β (k + 1))
  rcases (by omega : (α 0).1 = 0 ∨ (α 0).1 = 1) with h0 | h1 <;>
    rcases (by omega : (β 0).1 = 0 ∨ (β 0).1 = 1) with g0 | g1
  · exact hne (Fin.ext (h0.trans g0.symm))
  · rw [h0] at hα; rw [g1] at hβ; simp only [Nat.cast_zero, mul_zero, zero_div, zero_add] at hα
    simp only [Nat.cast_one, mul_one] at hβ; linarith [hmemα.2, hmemβ.1]
  · rw [h1] at hα; rw [g0] at hβ; simp only [Nat.cast_one, mul_one] at hα
    simp only [Nat.cast_zero, mul_zero, zero_div, zero_add] at hβ; linarith [hmemα.1, hmemβ.2]
  · exact hne (Fin.ext (h1.trans g1.symm))

private lemma injective_cantorTernaryMap : Function.Injective cantorTernaryMap := by
  intro α β hab; ext n
  induction n generalizing α β with
  | zero => exact congrArg Fin.val (cantorTernaryMap_head_eq_of_eq hab)
  | succ n ih =>
    have h0 := cantorTernaryMap_head_eq_of_eq hab
    have htail :
        cantorTernaryMap (fun k ↦ α (k + 1)) = cantorTernaryMap (fun k ↦ β (k + 1)) := by
      have hα := cantorTernaryMap_succ_decomp α; have hβ := cantorTernaryMap_succ_decomp β
      rw [h0] at hα; linarith
    exact ih htail

/-- Symbolic shift map on $\mathbb{N} \to \mathrm{Fin}\,2$ induced by `genTentMap 3` under
`cantorTernaryMap`: shifts left and flips digits $0 \leftrightarrow 1$ when the leading digit
is $1$. -/
def cantorTentShift (α : ℕ → Fin 2) : ℕ → Fin 2 :=
  fun n ↦ if (α 0).1 = 0 then α (n + 1) else ⟨1 - (α (n + 1)).1, by omega⟩

/-- Definitional equality for `cantorTentShift`. -/
theorem cantorTentShift_def (α : ℕ → Fin 2) :
    cantorTentShift α =
      fun n ↦ if (α 0).1 = 0 then α (n + 1) else ⟨1 - (α (n + 1)).1, by omega⟩ := rfl

/-- Pointwise evaluation formula for `cantorTentShift`. -/
@[simp, grind =]
theorem cantorTentShift_apply (α : ℕ → Fin 2) (n : ℕ) :
    cantorTentShift α n =
      if (α 0).1 = 0 then α (n + 1) else ⟨1 - (α (n + 1)).1, by omega⟩ := rfl

private lemma cantorTernaryMap_flip (β : ℕ → Fin 2) :
    cantorTernaryMap β + cantorTernaryMap (fun n ↦ ⟨1 - (β n).1, by omega⟩) = 1 := by
  rw [← cantorTernaryMap_one, cantorTernaryMap_apply, cantorTernaryMap_apply,
    ← (summable_cantorTernaryMap β).tsum_add (summable_cantorTernaryMap _)]
  refine tsum_congr fun n ↦ ?_
  have hcast : ((1 - (β n).1 : ℕ) : ℝ) = 1 - ((β n).1 : ℝ) := by
    exact_mod_cast Nat.cast_sub (Nat.le_of_lt_succ (β n).isLt)
  simp only [Fin.val_one, Nat.cast_one, mul_one]; rw [hcast]; ring

/-- Topological semi-conjugacy
`genTentMap 3 ∘ cantorTernaryMap = cantorTernaryMap ∘ cantorTentShift`. -/
theorem genTentMap_three_cantorTernaryMap (α : ℕ → Fin 2) :
    genTentMap 3 (cantorTernaryMap α) = cantorTernaryMap (cantorTentShift α) := by
  let β : ℕ → Fin 2 := fun n ↦ α (n + 1)
  have hmem := cantorTernaryMap_mem_Icc β; have hdecomp := cantorTernaryMap_succ_decomp α
  rcases (by omega : (α 0).1 = 0 ∨ (α 0).1 = 1) with h0 | h1
  · have hle : cantorTernaryMap α ≤ 1 / 2 := by
      rw [hdecomp, h0]; simp only [Nat.cast_zero, mul_zero, zero_div, zero_add]; linarith [hmem.2]
    rw [genTentMap_of_le_half hle, hdecomp, h0,
      show cantorTentShift α = β from funext fun n ↦ by simp [cantorTentShift_apply, h0, β]]
    simp only [Nat.cast_zero, mul_zero, zero_div, zero_add]; ring
  · have hge : 1 / 2 ≤ cantorTernaryMap α := by
      rw [hdecomp, h1]; simp only [Nat.cast_one, mul_one]; linarith [hmem.1]
    rw [genTentMap_of_half_le hge, hdecomp, h1,
      show cantorTentShift α = fun n ↦ ⟨1 - (β n).1, by omega⟩ from
        funext fun n ↦ by simp [cantorTentShift_apply, h1, β]]
    have hsum := cantorTernaryMap_flip β
    simp only [Nat.cast_one, mul_one]; linarith

private lemma iterate_genTentMap_three_cantorTernaryMap (k : ℕ) (α : ℕ → Fin 2) :
    (genTentMap 3)^[k] (cantorTernaryMap α) = cantorTernaryMap ((cantorTentShift)^[k] α) := by
  induction k generalizing α with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, genTentMap_three_cantorTernaryMap,
      ih]

private def uncodeTernary : ℕ → (ℕ → Fin 2) → Fin 2
  | 0, γ => γ 0
  | n + 1, γ =>
    if (γ 0).1 = 0 then uncodeTernary n (fun k ↦ γ (k + 1))
    else ⟨1 - (uncodeTernary n (fun k ↦ γ (k + 1))).1, by omega⟩

private lemma abs_sub_cantorTernaryMap_uncode_le (N : ℕ) :
    ∀ x ∈ tentInvariantSet 3,
      |x - cantorTernaryMap (fun n ↦
        uncodeTernary n (fun k ↦ if (genTentMap 3)^[k] x < 1 / 2 then 0 else 1))| ≤
        (3 : ℝ)⁻¹ ^ N := by
  induction N with
  | zero =>
    intro x hx; have hx0 : x ∈ Set.Icc (0 : ℝ) 1 := hx 0
    have hc := cantorTernaryMap_mem_Icc
      (fun n ↦ uncodeTernary n (fun k ↦ if (genTentMap 3)^[k] x < 1 / 2 then 0 else 1))
    rw [pow_zero, abs_le]; exact ⟨by linarith [hx0.1, hc.2], by linarith [hx0.2, hc.1]⟩
  | succ N ih =>
    intro x hx
    let γ : ℕ → Fin 2 := fun k ↦ if (genTentMap 3)^[k] x < 1 / 2 then 0 else 1
    have hih := ih (genTentMap 3 x)
      (fun m ↦ by rw [← Function.iterate_succ_apply]; exact hx (m + 1))
    rw [show (fun k ↦ if (genTentMap 3)^[k] (genTentMap 3 x) < 1 / 2 then (0 : Fin 2) else 1) =
        fun k ↦ γ (k + 1) by ext k; simp [γ, Function.iterate_succ_apply]] at hih
    have hdecomp := cantorTernaryMap_succ_decomp (fun n ↦ uncodeTernary n γ)
    change cantorTernaryMap (fun n ↦ uncodeTernary n γ) =
      2 * ((γ 0).1 : ℝ) / 3 + 1 / 3 * cantorTernaryMap (fun n ↦ uncodeTernary (n + 1) γ)
      at hdecomp
    by_cases hx_half : x < 1 / 2
    · have hγ0 : γ 0 = 0 := ite_eq_left hx_half
      rw [hγ0, show (fun n ↦ uncodeTernary (n + 1) γ) =
        fun n ↦ uncodeTernary n (fun k ↦ γ (k + 1)) by ext n; simp [uncodeTernary, hγ0]] at hdecomp
      have hsub : x - cantorTernaryMap (fun n ↦ uncodeTernary n γ) =
          (3 : ℝ)⁻¹ * (genTentMap 3 x -
            cantorTernaryMap (fun n ↦ uncodeTernary n (fun k ↦ γ (k + 1)))) := by
        rw [genTentMap_of_le_half hx_half.le, hdecomp]
        simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, zero_add]; ring
      rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3⁻¹), pow_succ']
      exact mul_le_mul_of_nonneg_left hih (by norm_num)
    · have hγ0 : γ 0 = 1 := ite_eq_right hx_half
      rw [hγ0, show (fun n ↦ uncodeTernary (n + 1) γ) =
        fun n ↦ ⟨1 - (uncodeTernary n (fun k ↦ γ (k + 1))).1, by omega⟩ by
          ext n; simp [uncodeTernary, hγ0]] at hdecomp
      have hflip := cantorTernaryMap_flip (fun n ↦ uncodeTernary n (fun k ↦ γ (k + 1)))
      have h1val : ((1 : Fin 2).1 : ℝ) = 1 := by simp
      have hsub : x - cantorTernaryMap (fun n ↦ uncodeTernary n γ) =
          -(3 : ℝ)⁻¹ * (genTentMap 3 x -
            cantorTernaryMap (fun n ↦ uncodeTernary n (fun k ↦ γ (k + 1)))) := by
        rw [genTentMap_of_half_le (not_lt.mp hx_half), hdecomp, h1val]; linarith
      rw [hsub, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3⁻¹), pow_succ']
      exact mul_le_mul_of_nonneg_left hih (by norm_num)

/-- At $H = 3$, the maximal bounded invariant set `tentInvariantSet 3` equals the image of
`cantorTernaryMap`. -/
theorem tentInvariantSet_three_eq_range_cantorTernaryMap :
    tentInvariantSet 3 = Set.range cantorTernaryMap := by
  ext x; constructor
  · intro hx
    let α : ℕ → Fin 2 :=
      fun n ↦ uncodeTernary n (fun k ↦ if (genTentMap 3)^[k] x < 1 / 2 then 0 else 1)
    refine ⟨α, (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto
      tendsto_const_nhds (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      (Eventually.of_forall fun N ↦ abs_sub_cantorTernaryMap_uncode_le N x hx))
      (abs_nonneg _)))).symm⟩
  · rintro ⟨α, rfl⟩ n
    rw [iterate_genTentMap_three_cantorTernaryMap]; exact cantorTernaryMap_mem_Icc _

private lemma ifsEval_middleThirdIFS_zero (n : ℕ) (α : ℕ → Fin 2) :
    Dynamics.ifsEval Dynamics.middleThirdIFS n α 0 =
      ∑ j : Fin n, (2 * ((α j.1).1 : ℝ)) * (3 : ℝ)⁻¹ ^ (j.1 + 1) := by
  induction n generalizing α with
  | zero => simp
  | succ n ih =>
    rw [Dynamics.ifsEval_succ_left, Fin.sum_univ_succ, ih (fun k ↦ α (k + 1))]
    simp only [Dynamics.middleThirdIFS_apply, Fin.val_zero, Fin.val_succ]
    have hsum : (∑ x : Fin n, (2 * ((α (x.1 + 1)).1 : ℝ)) * (3 : ℝ)⁻¹ ^ (x.1 + 1)) / 3 =
        ∑ x : Fin n, (2 * ((α (x.1 + 1)).1 : ℝ)) * (3 : ℝ)⁻¹ ^ (x.1 + 1 + 1) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pow_succ']; ring
    rcases (by omega : (α 0).1 = 0 ∨ (α 0).1 = 1) with h0 | h1
    · rw [ite_eq_left h0, h0, Nat.cast_zero, hsum]; ring
    · rw [ite_eq_right (by omega : (α 0).1 ≠ 0), h1, Nat.cast_one, hsum]; ring

private lemma ifsEval_middleThirdIFS_one (n : ℕ) (α : ℕ → Fin 2) :
    Dynamics.ifsEval Dynamics.middleThirdIFS n α 1 =
      Dynamics.ifsEval Dynamics.middleThirdIFS n α 0 + (3 : ℝ)⁻¹ ^ n := by
  have h := Dynamics.ifsEval_sub (T := Dynamics.middleThirdIFS) (r := 1 / 3)
    (fun i u v ↦ by simp only [Dynamics.middleThirdIFS_apply]; split_ifs <;> ring) n α 1 0
  rw [one_div] at h; linarith

/-- At $H = 3$, `tentInvariantSet 3` coincides with the middle-third Cantor set defined by
`Dynamics.middleThirdIFS`. -/
theorem tentInvariantSet_three_eq_middleThirdIFS :
    tentInvariantSet 3 = {x : ℝ | ∃ α : ℕ → Fin 2,
      ∀ n : ℕ, x ∈ Set.Icc (Dynamics.ifsEval Dynamics.middleThirdIFS n α 0)
        (Dynamics.ifsEval Dynamics.middleThirdIFS n α 1)} := by
  rw [tentInvariantSet_three_eq_range_cantorTernaryMap]
  ext x; constructor
  · rintro ⟨α, rfl⟩; refine ⟨α, fun n ↦ ?_⟩
    rw [ifsEval_middleThirdIFS_zero, ifsEval_middleThirdIFS_one, ifsEval_middleThirdIFS_zero,
      cantorTernaryMap_eq_sum_add_pow n α]
    have hmem := cantorTernaryMap_mem_Icc (fun k ↦ α (n + k))
    have hpow : (0 : ℝ) ≤ (3 : ℝ)⁻¹ ^ n := by positivity
    exact ⟨by nlinarith [hmem.1], by nlinarith [hmem.2]⟩
  · rintro ⟨α, hx⟩
    have hle : ∀ n : ℕ, |x - cantorTernaryMap α| ≤ (3 : ℝ)⁻¹ ^ n := fun n ↦ by
      have hxn := hx n
      rw [ifsEval_middleThirdIFS_zero, ifsEval_middleThirdIFS_one,
        ifsEval_middleThirdIFS_zero] at hxn
      rw [cantorTernaryMap_eq_sum_add_pow n α, abs_le]
      have hmem := cantorTernaryMap_mem_Icc (fun k ↦ α (n + k))
      have hpow : (0 : ℝ) ≤ (3 : ℝ)⁻¹ ^ n := by positivity
      exact ⟨by nlinarith [hxn.1, hmem.2], by nlinarith [hxn.2, hmem.1]⟩
    exact ⟨α, (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto
      tendsto_const_nhds (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      (Eventually.of_forall hle)) (abs_nonneg _)))).symm⟩

/-- Closedness of the invariant Cantor set `tentInvariantSet 3`. -/
theorem isClosed_tentInvariantSet_three : IsClosed (tentInvariantSet 3) :=
  isClosed_tentInvariantSet 3

/-- Exact Hausdorff dimension $\dim_H(\Gamma_3) = \frac{\log 2}{\log 3}$ of the invariant Cantor
set at $H = 3$. -/
theorem dimH_tentInvariantSet_three :
    dimH (tentInvariantSet 3) = ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  refine le_antisymm ?_ ?_
  · let d : ℝ := Real.log 2 / Real.log 3
    have hd : 0 ≤ d := div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
    let t : ∀ n : ℕ, (Fin n → Fin 2) → Set ℝ := fun n w ↦
      Set.Icc (∑ j : Fin n, (2 * ((w j).1 : ℝ)) * (3 : ℝ)⁻¹ ^ (j.1 + 1))
        ((∑ j : Fin n, (2 * ((w j).1 : ℝ)) * (3 : ℝ)⁻¹ ^ (j.1 + 1)) + (3 : ℝ)⁻¹ ^ n)
    have hdiam : ∀ n w, Metric.ediam (t n w) = ENNReal.ofReal ((3 : ℝ)⁻¹ ^ n) := fun n w ↦ by
      simp [t, Real.ediam_Icc]
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((3 : ℝ)⁻¹ ^ n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.continuousAt (x := 0)).tendsto.comp
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    refine Dynamics.dimH_le_of_forall_ediam_le_tsum hd htend t ENNReal.one_ne_top
      (fun n w ↦ (hdiam n w).le) (fun n x hx ↦ ?_) (fun n ↦ ?_)
    · rw [tentInvariantSet_three_eq_range_cantorTernaryMap] at hx; rcases hx with ⟨α, rfl⟩
      refine Set.mem_iUnion.mpr ⟨fun j ↦ α j.1, ?_⟩
      rw [cantorTernaryMap_eq_sum_add_pow n α]
      have hmem := cantorTernaryMap_mem_Icc (fun k ↦ α (n + k))
      have hpow : (0 : ℝ) ≤ (3 : ℝ)⁻¹ ^ n := by positivity
      exact ⟨by nlinarith [hmem.1], by nlinarith [hmem.2]⟩
    · simp_rw [hdiam, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul]
      rw [ENNReal.ofReal_rpow_of_pos (pow_pos (by norm_num : (0 : ℝ) < 3⁻¹) n)]
      have hbase : (3 : ℝ)⁻¹ ^ d = (2 : ℝ)⁻¹ := by
        dsimp only [d]
        rw [Real.inv_rpow (by norm_num), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
          mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne', Real.exp_log (by norm_num)]
      have hrpow : ((3 : ℝ)⁻¹ ^ n) ^ d = ((2 : ℝ) ^ n)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
          Real.rpow_mul (by norm_num), Real.rpow_natCast, hbase, inv_pow]
      rw [hrpow, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      have hmul : (((2 ^ n : ℕ) : ℝ)) * ((2 : ℝ) ^ n)⁻¹ = 1 := by
        push_cast; exact mul_inv_cancel₀ (by positivity)
      rw [hmul, ENNReal.ofReal_one]
  · refine Dynamics.le_dimH_of_middleThirdIFS fun α x hx ↦ ?_
    rw [tentInvariantSet_three_eq_middleThirdIFS]; exact ⟨α, hx⟩

/-- Zero Lebesgue outer measure $\mathrm{volume}(\Gamma_3) = 0$ of the invariant Cantor set at
$H = 3$. -/
theorem volume_tentInvariantSet_three : volume (tentInvariantSet 3) = 0 := by
  by_contra hne
  have h1 := Dynamics.dimH_eq_one_of_volume_ne_zero hne
  rw [dimH_tentInvariantSet_three] at h1
  have hlt : Real.log 2 / Real.log 3 < 1 :=
    (div_lt_one (Real.log_pos (by norm_num))).mpr (Real.log_lt_log (by norm_num) (by norm_num))
  exact ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hlt).ne (h1.trans ENNReal.ofReal_one.symm)

/-- Uncountability of the invariant Cantor set `tentInvariantSet 3`. -/
theorem uncountable_tentInvariantSet_three : ¬ (tentInvariantSet 3).Countable := by
  intro hc; have h0 := hc.dimH_zero; rw [dimH_tentInvariantSet_three] at h0
  exact (ENNReal.ofReal_pos.mpr
    (div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num)))).ne' h0

/-- Points of the first type of `tentInvariantSet 3`: endpoints of the removed open middle-third
intervals in $[0, 1]$, characterized dynamically as preimages of $1$ under positive iterates of
`genTentMap 3`. -/
def cantorFirstTypeSet : Set ℝ :=
  {x ∈ tentInvariantSet 3 | ∃ k ≥ 1, (genTentMap 3)^[k] x = 1}

/-- Definitional equality for `cantorFirstTypeSet`. -/
theorem cantorFirstTypeSet_def :
    cantorFirstTypeSet = {x ∈ tentInvariantSet 3 | ∃ k ≥ 1, (genTentMap 3)^[k] x = 1} := rfl

/-- Points of the second type of `tentInvariantSet 3`: all points of the invariant Cantor set that
are not of the first type. -/
def cantorSecondTypeSet : Set ℝ :=
  tentInvariantSet 3 \ cantorFirstTypeSet

/-- Definitional equality for `cantorSecondTypeSet`. -/
theorem cantorSecondTypeSet_def :
    cantorSecondTypeSet = tentInvariantSet 3 \ cantorFirstTypeSet := rfl

/-- Every point of the first type belongs to `tentInvariantSet 3`. -/
theorem cantorFirstTypeSet_subset_tentInvariantSet_three :
    cantorFirstTypeSet ⊆ tentInvariantSet 3 :=
  fun _ hx ↦ hx.1

private lemma iterate_succ_cantorTentShift (m : ℕ) (α : ℕ → Fin 2) :
    ∀ n : ℕ, ((cantorTentShift)^[m + 1] α n).1 =
      if (α m).1 = 0 then (α (n + m + 1)).1 else 1 - (α (n + m + 1)).1 := by
  induction m generalizing α with
  | zero => intro n; rw [Function.iterate_one, cantorTentShift_apply]; split_ifs <;> rfl
  | succ m ih =>
    intro n; rw [Function.iterate_succ_apply']
    have hshift : ∀ y : ℕ → Fin 2, (cantorTentShift y n).1 =
        if (y 0).1 = 0 then (y (n + 1)).1 else 1 - (y (n + 1)).1 := fun y ↦ by
      rw [cantorTentShift_apply]; split_ifs <;> rfl
    rw [hshift, ih α 0, ih α (n + 1)]
    have hle : (α (n + 1 + m + 1)).1 ≤ 1 := Nat.le_of_lt_succ (α _).isLt
    have hle0 : (α (0 + m + 1)).1 ≤ 1 := Nat.le_of_lt_succ (α _).isLt
    simp only [add_assoc, add_comm 1 m, zero_add] at hle hle0 ⊢
    split_ifs <;> omega

/-- Countability of the set of first-type Cantor points `cantorFirstTypeSet`. -/
theorem countable_cantorFirstTypeSet : cantorFirstTypeSet.Countable := by
  refine (Set.countable_range (fun q : ℕ × ℕ ↦ (q.1 : ℝ) * (3 : ℝ)⁻¹ ^ q.2)).mono ?_
  rintro x ⟨hx_inv, k, hk, hiter⟩
  rw [tentInvariantSet_three_eq_range_cantorTernaryMap] at hx_inv; rcases hx_inv with ⟨α, rfl⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [iterate_genTentMap_three_cantorTernaryMap, ← cantorTernaryMap_one] at hiter
  have hshift := injective_cantorTernaryMap hiter
  have htail : ∃ d : Fin 2, ∀ j : ℕ, α (j + m + 1) = d := by
    have hfun : ∀ j : ℕ, ((cantorTentShift)^[m + 1] α j).1 = 1 :=
      fun j ↦ congrArg Fin.val (congrFun hshift j)
    rcases (by omega : (α m).1 = 0 ∨ (α m).1 = 1) with hm0 | hm1
    · refine ⟨1, fun j ↦ Fin.ext ?_⟩
      have hj := hfun j; rwa [iterate_succ_cantorTentShift, ite_eq_left hm0] at hj
    · refine ⟨0, fun j ↦ Fin.ext ?_⟩
      have hj := hfun j
      rw [iterate_succ_cantorTentShift, ite_eq_right (by omega : (α m).1 ≠ 0)] at hj
      have hle : (α (j + m + 1)).1 ≤ 1 := Nat.le_of_lt_succ (α (j + m + 1)).isLt
      change (α (j + m + 1)).1 = 0; omega
  rcases htail with ⟨d, hd⟩
  obtain ⟨N, _⟩ : ∃ N : ℕ, N = m + 1 := ⟨m + 1, rfl⟩
  let p : ℕ := (∑ j : Fin N, 2 * (α j.1).1 * 3 ^ (N - 1 - j.1)) + d.1
  refine ⟨(p, N), ?_⟩
  rw [cantorTernaryMap_eq_sum_add_pow N α]
  have htail_val : cantorTernaryMap (fun j ↦ α (N + j)) = (d.1 : ℝ) := by
    rw [show (fun j ↦ α (N + j)) = fun _ ↦ d from funext fun j ↦ by rw [← hd j]; congr 1; omega,
      cantorTernaryMap_apply, show (fun j : ℕ ↦ (2 * (d.1 : ℝ)) * (3 : ℝ)⁻¹ ^ (j + 1)) =
        fun j : ℕ ↦ (2 * (d.1 : ℝ) * (3 : ℝ)⁻¹) * (3 : ℝ)⁻¹ ^ j from by ext j; rw [pow_succ']; ring,
      tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
      show (1 - (3 : ℝ)⁻¹)⁻¹ = 3 / 2 by norm_num]; ring
  have hpref_val : (∑ j : Fin N, (2 * ((α j.1).1 : ℝ)) * (3 : ℝ)⁻¹ ^ (j.1 + 1)) =
      ((∑ j : Fin N, 2 * (α j.1).1 * 3 ^ (N - 1 - j.1) : ℕ) : ℝ) * (3 : ℝ)⁻¹ ^ N := by
    push_cast; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow : (3 : ℝ) ^ (N - 1 - j.1) * (3 : ℝ)⁻¹ ^ N = (3 : ℝ)⁻¹ ^ (j.1 + 1) := by
      rw [show (3 : ℝ)⁻¹ ^ N = (3 : ℝ)⁻¹ ^ ((N - 1 - j.1) + (j.1 + 1)) by congr 1; omega,
        pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
    rw [← hpow]; ring
  rw [htail_val, hpref_val]; dsimp only [p]; push_cast; ring

/-- Every periodic point of `genTentMap 3` belongs to the second-type Cantor set
`cantorSecondTypeSet`. -/
theorem periodicPts_genTentMap_three_subset_cantorSecondTypeSet :
    {x : ℝ | ∃ T > 0, Function.IsPeriodicPt (genTentMap 3) T x} ⊆ cantorSecondTypeSet := by
  rintro x ⟨T, hT, hx⟩
  refine ⟨fun n ↦ ?_, ?_⟩
  · have hmod := Function.iterate_mod_minimalPeriod_eq (f := genTentMap 3) (x := x) (n := n)
    have hpos := Function.minimalPeriod_pos_iff_mem_periodicPts.mpr ⟨T, hT, hx⟩
    have hper_m := Function.isPeriodicPt_minimalPeriod (genTentMap 3) x
    have hper_mod : Function.IsPeriodicPt (genTentMap 3) (Function.minimalPeriod (genTentMap 3) x)
        ((genTentMap 3)^[n % Function.minimalPeriod (genTentMap 3) x] x) := by
      change (genTentMap 3)^[Function.minimalPeriod (genTentMap 3) x]
        ((genTentMap 3)^[n % Function.minimalPeriod (genTentMap 3) x] x) =
        (genTentMap 3)^[n % Function.minimalPeriod (genTentMap 3) x] x
      rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper_m]
    rw [hmod] at hper_mod
    exact isPeriodicPt_genTentMap_mem_Icc (by norm_num : (2 : ℝ) ≤ 3) hpos hper_mod
  · rintro ⟨_, k, _, hiter⟩
    have h1 : genTentMap 3 1 = 0 := by
      rw [genTentMap_of_half_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]; norm_num
    have h0 : genTentMap 3 0 = 0 := by
      rw [genTentMap_of_le_half (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
    have hzero : ∀ m : ℕ, (genTentMap 3)^[k + m + 1] x = 0 := fun m ↦ by
      induction m with
      | zero => rw [Function.iterate_succ_apply', hiter, h1]
      | succ m ih =>
        rw [show k + (m + 1) + 1 = (k + m + 1) + 1 by omega, Function.iterate_succ_apply', ih, h0]
    have hper_k : (genTentMap 3)^[((k + 1) * T)] x = x := by
      rw [mul_comm]; exact hx.mul_const (k + 1)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_right (k + 1) hT)
    have hx0 : x = 0 := by rw [← hper_k, hm, add_right_comm]; exact hzero m
    rw [hx0] at hiter
    have h0k : (genTentMap 3)^[k] 0 = 0 := Function.IsFixedPt.iterate h0 k
    linarith

/-- Countability of the set of all periodic points of `genTentMap 3`. -/
theorem countable_periodicPts_genTentMap_three :
    {x : ℝ | ∃ T > 0, Function.IsPeriodicPt (genTentMap 3) T x}.Countable :=
  (Set.countable_iUnion fun T : {n : ℕ // 0 < n} ↦
    (finite_periodicPts_genTentMap (by norm_num) T.2).countable).mono
    fun x ⟨T, hT, hx⟩ ↦ Set.mem_iUnion.mpr ⟨⟨T, hT⟩, hx⟩

/-- Characterization of periodic points of `genTentMap 3` via `cantorTentShift`:
`cantorTernaryMap α` is $T$-periodic for `genTentMap 3` iff `α` is $T$-periodic for
`cantorTentShift`. -/
theorem mem_periodicPts_genTentMap_three_iff (α : ℕ → Fin 2) (T : ℕ) :
    Function.IsPeriodicPt (genTentMap 3) T (cantorTernaryMap α) ↔
      Function.IsPeriodicPt cantorTentShift T α := by
  change (genTentMap 3)^[T] (cantorTernaryMap α) = cantorTernaryMap α ↔
    (cantorTentShift)^[T] α = α
  rw [iterate_genTentMap_three_cantorTernaryMap]; exact injective_cantorTernaryMap.eq_iff

/-- Every $T$-periodic point ($T > 0$) of `genTentMap 3` has a purely periodic ternary sequence
`α` (of period $T$ or $2T$). -/
theorem exists_periodic_ternary_of_mem_periodicPts_genTentMap_three
    {x : ℝ} {T : ℕ} (hT : 0 < T) (hx : Function.IsPeriodicPt (genTentMap 3) T x) :
    ∃ α : ℕ → Fin 2, (∃ P > 0, ∀ n : ℕ, α (n + P) = α n) ∧ x = cantorTernaryMap α := by
  have hx_inv := (periodicPts_genTentMap_three_subset_cantorSecondTypeSet ⟨T, hT, hx⟩).1
  rw [tentInvariantSet_three_eq_range_cantorTernaryMap] at hx_inv; rcases hx_inv with ⟨α, rfl⟩
  have hshift := (mem_periodicPts_genTentMap_three_iff α T).mp hx
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  refine ⟨α, ⟨2 * (m + 1), by omega, fun n ↦ ?_⟩, rfl⟩
  have hfun : ∀ k : ℕ, ((cantorTentShift)^[m + 1] α k).1 = (α k).1 :=
    fun k ↦ congrArg Fin.val (congrFun hshift k)
  ext; rcases (by omega : (α m).1 = 0 ∨ (α m).1 = 1) with hm0 | hm1
  · have hstep : ∀ k : ℕ, (α (k + (m + 1))).1 = (α k).1 := fun k ↦ by
      have hk := hfun k; rw [iterate_succ_cantorTentShift, ite_eq_left hm0] at hk
      simpa only [add_assoc] using hk
    rw [two_mul, ← add_assoc, hstep, hstep]
  · have hstep : ∀ k : ℕ, (α k).1 = 1 - (α (k + (m + 1))).1 := fun k ↦ by
      have hk := hfun k
      rw [iterate_succ_cantorTentShift, ite_eq_right (by omega : (α m).1 ≠ 0)] at hk
      simpa only [add_assoc] using hk.symm
    have h1 := hstep (n + (m + 1)); have h2 := hstep n
    have hle : (α (n + 2 * (m + 1))).1 ≤ 1 := Nat.le_of_lt_succ (α _).isLt
    rw [two_mul, ← add_assoc]; omega

/-- Every purely periodic ternary sequence $\alpha$ produces a preperiodic point
`cantorTernaryMap α` under `genTentMap 3`. -/
theorem periodic_ternary_preperiodic_genTentMap_three
    (α : ℕ → Fin 2) {P : ℕ} (hP : 0 < P) (hper : ∀ n : ℕ, α (n + P) = α n) :
    ∃ m T : ℕ, 0 < T ∧
      (genTentMap 3)^[m + T] (cantorTernaryMap α) =
        (genTentMap 3)^[m] (cantorTernaryMap α) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hP.ne'
  refine ⟨P, P, hP, ?_⟩
  rw [iterate_genTentMap_three_cantorTernaryMap, iterate_genTentMap_three_cantorTernaryMap]
  congr 1; ext n
  rw [show P + P = (2 * k + 1) + 1 by omega, hk, iterate_succ_cantorTentShift,
    iterate_succ_cantorTentShift,
    show α (2 * k + 1) = α k by rw [show 2 * k + 1 = k + P by omega, hper],
    show α (n + (2 * k + 1) + 1) = α (n + k + 1) by
      rw [show n + (2 * k + 1) + 1 = (n + k + 1) + P by omega, hper]]

/-- Counterexamples to the claim that every periodic ternary expansion yields a periodic point of
`genTentMap 3`:
1. $(2, 2, 2, \dots)$ has period $1$ and value $1$, whose orbit
   $1 \mapsto 0 \mapsto 0 \mapsto \dots$ is not periodic.
2. $(0, 2, 0, 2, \dots)$ has period $2$ and value $1 / 4 \in \mathrm{cantorSecondTypeSet}$, whose
   orbit $1/4 \mapsto 3/4 \mapsto 3/4 \mapsto \dots$ is not periodic. -/
theorem periodic_ternary_not_periodicPt_counterexample :
    let α₁ : ℕ → Fin 2 := fun _ ↦ 1
    let α₂ : ℕ → Fin 2 := fun n ↦ ⟨n % 2, Nat.mod_lt _ (by omega)⟩
    (∀ n : ℕ, α₁ (n + 1) = α₁ n) ∧ cantorTernaryMap α₁ = 1 ∧
      (∀ T > 0, ¬ Function.IsPeriodicPt (genTentMap 3) T (cantorTernaryMap α₁)) ∧
    (∀ n : ℕ, α₂ (n + 2) = α₂ n) ∧ cantorTernaryMap α₂ = 1 / 4 ∧
      cantorTernaryMap α₂ ∈ cantorSecondTypeSet ∧
      (∀ T > 0, ¬ Function.IsPeriodicPt (genTentMap 3) T (cantorTernaryMap α₂)) := by
  intro α₁ α₂
  have h1 : genTentMap 3 1 = 0 := by
    rw [genTentMap_of_half_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]; norm_num
  have h0 : genTentMap 3 0 = 0 := by
    rw [genTentMap_of_le_half (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
  have hnot₁ : ∀ T > 0, ¬ Function.IsPeriodicPt (genTentMap 3) T (cantorTernaryMap α₁) := by
    intro T hT hper; rw [cantorTernaryMap_one] at hper
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hT
    change (genTentMap 3)^[m + 1] 1 = 1 at hper
    rw [Function.iterate_succ_apply, h1, Function.IsFixedPt.iterate h0 m] at hper; linarith
  have hper₂ : ∀ n : ℕ, α₂ (n + 2) = α₂ n := fun n ↦ Fin.ext (by simp [α₂])
  have hval₂ : cantorTernaryMap α₂ = 1 / 4 := by
    have h1' := cantorTernaryMap_succ_decomp α₂
    have h2' := cantorTernaryMap_succ_decomp (fun n ↦ α₂ (n + 1))
    rw [show (fun n ↦ α₂ (n + 1 + 1)) = α₂ from funext hper₂] at h2'
    rw [show ((α₂ 0).1 : ℝ) = 0 by simp [α₂]] at h1'
    rw [show ((α₂ (0 + 1)).1 : ℝ) = 1 by simp [α₂]] at h2'; linarith
  have horb₂ : ∀ m : ℕ, (genTentMap 3)^[m + 1] (1 / 4) = 3 / 4 := fun m ↦ by
    rw [Function.iterate_succ_apply,
      show genTentMap 3 (1 / 4) = 3 / 4 by
        rw [genTentMap_of_le_half (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)]; norm_num,
      Function.IsFixedPt.iterate (by
        change genTentMap 3 (3 / 4) = 3 / 4
        rw [genTentMap_of_half_le (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)]; norm_num) m]
  have hnot₂ : ∀ T > 0, ¬ Function.IsPeriodicPt (genTentMap 3) T (cantorTernaryMap α₂) := by
    intro T hT hper; rw [hval₂] at hper
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hT
    change (genTentMap 3)^[m + 1] (1 / 4) = 1 / 4 at hper
    rw [horb₂ m] at hper; norm_num at hper
  have hsec₂ : cantorTernaryMap α₂ ∈ cantorSecondTypeSet := by
    refine ⟨(tentInvariantSet_three_eq_range_cantorTernaryMap ▸ ⟨α₂, rfl⟩), ?_⟩
    rintro ⟨_, k, hk, hiter⟩; rw [hval₂] at hiter
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [horb₂ m] at hiter; norm_num at hiter
  exact ⟨fun _ ↦ rfl, cantorTernaryMap_one, hnot₁, hper₂, hval₂, hsec₂, hnot₂⟩

/-- Density of periodic points of `genTentMap 3` in `tentInvariantSet 3`: every point of
`tentInvariantSet 3` is arbitrarily close to a periodic point of `genTentMap 3`. -/
theorem exists_periodicPt_dist_lt_of_mem_tentInvariantSet_three
    {x : ℝ} (hx : x ∈ tentInvariantSet 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ, (∃ T > 0, Function.IsPeriodicPt (genTentMap 3) T p) ∧ dist p x < ε := by
  rw [tentInvariantSet_three_eq_range_cantorTernaryMap] at hx; rcases hx with ⟨α, rfl⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (3 : ℝ)⁻¹ < 1)
  let β : ℕ → Fin 2 := fun n ↦ if n % (N + 1) < N then α (n % (N + 1)) else 0
  have hper_β : ∀ n : ℕ, β (n + (N + 1)) = β n := fun n ↦ by simp [β]
  have hshift_β : Function.IsPeriodicPt cantorTentShift (N + 1) β := by
    change (cantorTentShift)^[N + 1] β = β; ext n; rw [iterate_succ_cantorTentShift]
    rw [ite_eq_left (by simp [β, Nat.mod_eq_of_lt (Nat.lt_succ_self N)] : (β N).1 = 0), add_assoc]
    exact congrArg Fin.val (hper_β n)
  refine ⟨cantorTernaryMap β, ⟨N + 1, Nat.succ_pos N,
    (mem_periodicPts_genTentMap_three_iff β (N + 1)).mpr hshift_β⟩, ?_⟩
  rw [Real.dist_eq, cantorTernaryMap_eq_sum_add_pow N β, cantorTernaryMap_eq_sum_add_pow N α,
    Finset.sum_congr rfl (fun j _ ↦ by
      rw [show β j.1 = α j.1 by simp [β, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt j.isLt), j.isLt]]),
    add_sub_add_left_eq_sub]
  have hmemβ := cantorTernaryMap_mem_Icc (fun k ↦ β (N + k))
  have hmemα := cantorTernaryMap_mem_Icc (fun k ↦ α (N + k))
  have hpow : (0 : ℝ) ≤ (3 : ℝ)⁻¹ ^ N := by positivity
  have habs :
      |(3 : ℝ)⁻¹ ^ N * cantorTernaryMap (fun k ↦ β (N + k)) -
        (3 : ℝ)⁻¹ ^ N * cantorTernaryMap (fun k ↦ α (N + k))| ≤ (3 : ℝ)⁻¹ ^ N := by
    rw [abs_le]; exact ⟨by nlinarith [hmemβ.1, hmemα.2], by nlinarith [hmemβ.2, hmemα.1]⟩
  linarith

/-- Density of periodic points of `genTentMap 3` at points of the first type: every point of
`cantorFirstTypeSet` is arbitrarily close to a periodic point of `genTentMap 3`. -/
theorem exists_periodicPt_dist_lt_of_mem_cantorFirstTypeSet
    {x : ℝ} (hx : x ∈ cantorFirstTypeSet) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ, (∃ T > 0, Function.IsPeriodicPt (genTentMap 3) T p) ∧ dist p x < ε :=
  exists_periodicPt_dist_lt_of_mem_tentInvariantSet_three
    (cantorFirstTypeSet_subset_tentInvariantSet_three hx) hε

end TernaryCantorSet

end Papers.arxiv_2111_08904
