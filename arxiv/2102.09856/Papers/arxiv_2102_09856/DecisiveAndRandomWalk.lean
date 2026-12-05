module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bläsius, Tobias Friedrich, Martin S.
   Krejca, Louise Molitor, "The Flip Schelling Process on Random Geometric and Erd\"os-R\'enyi
   Graphs", arXiv:2102.09856, https://arxiv.org/abs/2102.09856. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2102_09856.Defs
public import TauCeti.Probability.Distributions.Rademacher.Basic
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Decisive Neighborhoods and Symmetric Random Walk Bounds

This module formalizes the monochrome-edge decisiveness inequality and the symmetric 1D random walk
comparison bounds for the Flip-Schelling-Process (FSP), verified under standard Lean axioms.

## Main declarations

- `decisiveEvent_subset_monochromeEvent`: decisive neighborhoods force the edge to be monochrome.
- `monochrome_prob_ge_of_decisive`: for any edge `{u, v}`, the post-FSP monochrome probability is
  at least `1 / 2 + Pr[D] / 2`, where `D` is the decisive-common-neighborhood event.
- `monochrome_prob_eq_half_of_commonNeighborCard_zero`: when an edge `{u, v}` has no common
  neighbors, it is monochrome after one FSP round with exact probability `1 / 2`.
- `rademacher_abs_diff_ge_neg`: for independent Rademacher sums `A` (of length `a`) and `B` (of
  length `b`) with `a ≤ b`, `Pr[|B| - |A| = -k] ≤ Pr[|B| - |A| = k]` for all `k : ℕ`.
- `rademacher_abs_lt_ge_abs_gt`: `Pr[|B| < |A|] ≤ Pr[|A| < |B|]` whenever `a ≤ b`.
- `rademacher_abs_lt_ge_binomial`: binomial lower bound on `Pr[|A| < |B|]`.
- `rademacher_abs_lt_eq_zero_of_eq_zero_or_one`, `rademacher_abs_lt_ge_three_sixteenths`,
  `rademacher_abs_lt_three_three_eq`: exact vanishing at `(0, 0)` and `(1, 1)`, the universal
  `3 / 16` lower bound otherwise, and tightness at `(3, 3)`.
- `decisive_prob_ge_of_large_commonNeighbor`: when the common neighborhood of `u` and `v` has size
  at least `2` and is at least as large as both exclusive neighborhoods, `Pr[D] ≥ (3 / 16) ^ 2`.

## Source correspondence

- `arxiv_random_schelling.tex` (arXiv:2102.09856), Section 3.1
  (Monochrome Edges via Decisive Neighborhoods) and Section 3.2 (Large Neighborhoods are More
  Decisive).
-/

public section

namespace Papers.arxiv_2102_09856

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory

/-! ### Part A: Monochrome Edges via Decisive Neighborhoods -/

section DecisiveMonochrome

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma fspMeasure_real_finset (s : Finset ((V → Bool) × (V → Bool))) :
    (fspMeasure V).real (s : Set ((V → Bool) × (V → Bool))) =
      (s.card : ℝ) * (1 / 2 : ℝ) ^ (2 * Fintype.card V) := by
  have hunion : (s : Set ((V → Bool) × (V → Bool))) = ⋃ x ∈ s, ({x} : Set _) := by
    ext x; simp
  have hmeas : fspMeasure V (s : Set ((V → Bool) × (V → Bool))) =
      (s.card : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (2 * Fintype.card V) := by
    rw [hunion, measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun _ _ ↦ MeasurableSet.singleton _)]
    simp only [fspMeasure_singleton, Finset.sum_const, nsmul_eq_mul]
  rw [Measure.real, hmeas, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow]
  norm_num

private lemma typeBalance_neighborFinset_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V → Bool) (u v : V) :
    typeBalance σ (G.neighborFinset u) =
      typeBalance σ (commonNeighborFinset G u v) + typeBalance σ (exclNeighborFinset G u v) := by
  rw [← commonNeighborFinset_union_exclNeighborFinset G u v,
    typeBalance_union_disjoint (disjoint_commonNeighborFinset_exclNeighborFinset G u v)]

private def flipExcl (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (ω : (V → Bool) × (V → Bool)) : (V → Bool) × (V → Bool) :=
  (fun w ↦ if w ∈ exclNeighborFinset G u v then !(ω.1 w) else ω.1 w,
   fun w ↦ if w = v then !(ω.2 w) else ω.2 w)

private lemma flipExcl_invol (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (ω : (V → Bool) × (V → Bool)) : flipExcl G u v (flipExcl G u v ω) = ω := by
  rcases ω with ⟨σ, τ⟩
  ext w <;> simp only [flipExcl] <;> split_ifs <;> simp

private lemma typeBalance_flipExcl_disjoint (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    {S : Finset V} (hdisj : Disjoint S (exclNeighborFinset G u v))
    (ω : (V → Bool) × (V → Bool)) :
    typeBalance (flipExcl G u v ω).1 S = typeBalance ω.1 S := by
  rw [typeBalance_def, typeBalance_def]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hnot : w ∉ exclNeighborFinset G u v := Finset.disjoint_left.mp hdisj hw
  simp only [flipExcl, hnot, ↓reduceIte]

private lemma typeBalance_flipExcl_self (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (ω : (V → Bool) × (V → Bool)) :
    typeBalance (flipExcl G u v ω).1 (exclNeighborFinset G u v) =
      -typeBalance ω.1 (exclNeighborFinset G u v) := by
  rw [typeBalance_def, typeBalance_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  simp only [flipExcl, hw, ↓reduceIte]
  cases ω.1 w <;> rfl

private lemma fspStep_flipExcl_right (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) (ω : (V → Bool) × (V → Bool)) :
    fspStep G (flipExcl G u v ω).1 (flipExcl G u v ω).2 v = fspStep G ω.1 ω.2 v := by
  rw [fspStep_eq_of_typeBalance, fspStep_eq_of_typeBalance]
  have hbal : typeBalance (flipExcl G u v ω).1 (G.neighborFinset v) =
      typeBalance ω.1 (G.neighborFinset v) := by
    rw [typeBalance_neighborFinset_eq G _ v u, typeBalance_neighborFinset_eq G _ v u,
      commonNeighborFinset_comm G v u,
      typeBalance_flipExcl_disjoint G u v
        (disjoint_commonNeighborFinset_exclNeighborFinset G u v),
      typeBalance_flipExcl_disjoint G u v (disjoint_exclNeighborFinset_comm G u v).symm]
  have hxor : xor ((flipExcl G u v ω).1 v) ((flipExcl G u v ω).2 v) = xor (ω.1 v) (ω.2 v) := by
    have hv : v ∈ exclNeighborFinset G u v := mem_exclNeighborFinset_of_adj huv
    simp only [flipExcl, hv, ↓reduceIte]
    cases ω.1 v <;> cases ω.2 v <;> rfl
  rw [hbal, hxor]

private lemma fspStep_flipExcl_left_of_lt (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (ω : (V → Bool) × (V → Bool))
    (hlt : (typeBalance ω.1 (commonNeighborFinset G u v)).natAbs <
      (typeBalance ω.1 (exclNeighborFinset G u v)).natAbs) :
    fspStep G (flipExcl G u v ω).1 (flipExcl G u v ω).2 u = !(fspStep G ω.1 ω.2 u) := by
  rw [fspStep_eq_of_typeBalance, fspStep_eq_of_typeBalance,
    typeBalance_neighborFinset_eq G _ u v, typeBalance_neighborFinset_eq G _ u v,
    typeBalance_flipExcl_disjoint G u v (disjoint_commonNeighborFinset_exclNeighborFinset G u v),
    typeBalance_flipExcl_self G u v]
  set b0 := typeBalance ω.1 (commonNeighborFinset G u v)
  set b1 := typeBalance ω.1 (exclNeighborFinset G u v)
  rcases (by omega : (0 < b0 + b1 ∧ b0 + -b1 < 0) ∨ (b0 + b1 < 0 ∧ 0 < b0 + -b1)) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h1, h2, show ¬ 0 < b0 + -b1 by omega]
  · simp [h1, h2, show ¬ 0 < b0 + b1 by omega]

private def flipCoin (x : V) (ω : (V → Bool) × (V → Bool)) : (V → Bool) × (V → Bool) :=
  (ω.1, fun w ↦ if w = x then !(ω.2 w) else ω.2 w)

omit [Fintype V] in
private lemma flipCoin_invol (x : V) (ω : (V → Bool) × (V → Bool)) :
    flipCoin x (flipCoin x ω) = ω := by
  rcases ω with ⟨σ, τ⟩
  refine Prod.ext rfl ?_
  ext w; simp only [flipCoin]; split_ifs <;> simp

private lemma fspStep_flipCoin_ne (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V}
    (hxy : y ≠ x) (ω : (V → Bool) × (V → Bool)) :
    fspStep G (flipCoin x ω).1 (flipCoin x ω).2 y = fspStep G ω.1 ω.2 y := by
  rw [fspStep_eq_of_typeBalance, fspStep_eq_of_typeBalance]; simp [flipCoin, hxy]

private lemma fspStep_flipCoin_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj] (x : V)
    (ω : (V → Bool) × (V → Bool)) (h0 : typeBalance ω.1 (G.neighborFinset x) = 0) :
    fspStep G (flipCoin x ω).1 (flipCoin x ω).2 x = !(fspStep G ω.1 ω.2 x) := by
  rw [fspStep_eq_of_typeBalance, fspStep_eq_of_typeBalance]
  simp only [flipCoin, h0, lt_self_iff_false, ↓reduceIte]
  cases ω.1 x <;> cases ω.2 x <;> rfl

/-- Global piecewise involution preserving `(D₀, D₁, D₂)` and flipping monochrome status on every
non-decisive non-monochrome outcome (and on every outcome when `N_{u ∩ v} = 0`). -/
private def flipNonDecisive (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (ω : (V → Bool) × (V → Bool)) : (V → Bool) × (V → Bool) :=
  let b0 := (typeBalance ω.1 (commonNeighborFinset G u v)).natAbs
  let b1 := (typeBalance ω.1 (exclNeighborFinset G u v)).natAbs
  let b2 := (typeBalance ω.1 (exclNeighborFinset G v u)).natAbs
  if b0 < b1 then flipExcl G u v ω
  else if b0 < b2 then flipExcl G v u ω
  else if typeBalance ω.1 (G.neighborFinset u) = 0 then flipCoin u ω
  else flipCoin v ω

private lemma flipNonDecisive_natAbs (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (ω : (V → Bool) × (V → Bool)) :
    (typeBalance (flipNonDecisive G u v ω).1 (commonNeighborFinset G u v)).natAbs =
      (typeBalance ω.1 (commonNeighborFinset G u v)).natAbs ∧
    (typeBalance (flipNonDecisive G u v ω).1 (exclNeighborFinset G u v)).natAbs =
      (typeBalance ω.1 (exclNeighborFinset G u v)).natAbs ∧
    (typeBalance (flipNonDecisive G u v ω).1 (exclNeighborFinset G v u)).natAbs =
      (typeBalance ω.1 (exclNeighborFinset G v u)).natAbs := by
  have hd02 : Disjoint (commonNeighborFinset G u v) (exclNeighborFinset G v u) := by
    rw [commonNeighborFinset_comm G u v]
    exact disjoint_commonNeighborFinset_exclNeighborFinset G v u
  simp only [flipNonDecisive]
  split_ifs
  · rw [typeBalance_flipExcl_disjoint G u v
        (disjoint_commonNeighborFinset_exclNeighborFinset G u v),
      typeBalance_flipExcl_self G u v,
      typeBalance_flipExcl_disjoint G u v (disjoint_exclNeighborFinset_comm G u v).symm,
      Int.natAbs_neg]
    exact ⟨rfl, rfl, rfl⟩
  · rw [typeBalance_flipExcl_disjoint G v u hd02,
      typeBalance_flipExcl_disjoint G v u (disjoint_exclNeighborFinset_comm G u v),
      typeBalance_flipExcl_self G v u, Int.natAbs_neg]
    exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

private lemma flipNonDecisive_invol (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (ω : (V → Bool) × (V → Bool)) :
    flipNonDecisive G u v (flipNonDecisive G u v ω) = ω := by
  have hna := flipNonDecisive_natAbs G u v ω
  set ψω := flipNonDecisive G u v ω
  change (if (typeBalance ψω.1 (commonNeighborFinset G u v)).natAbs <
        (typeBalance ψω.1 (exclNeighborFinset G u v)).natAbs then flipExcl G u v ψω
      else if (typeBalance ψω.1 (commonNeighborFinset G u v)).natAbs <
        (typeBalance ψω.1 (exclNeighborFinset G v u)).natAbs then flipExcl G v u ψω
      else if typeBalance ψω.1 (G.neighborFinset u) = 0 then flipCoin u ψω
      else flipCoin v ψω) = ω
  rw [hna.1, hna.2.1, hna.2.2]
  by_cases h1 : (typeBalance ω.1 (commonNeighborFinset G u v)).natAbs <
      (typeBalance ω.1 (exclNeighborFinset G u v)).natAbs
  · have hψ : ψω = flipExcl G u v ω := by simp [ψω, flipNonDecisive, h1]
    simp only [h1, ↓reduceIte, hψ, flipExcl_invol]
  · by_cases h2 : (typeBalance ω.1 (commonNeighborFinset G u v)).natAbs <
        (typeBalance ω.1 (exclNeighborFinset G v u)).natAbs
    · have hψ : ψω = flipExcl G v u ω := by simp [ψω, flipNonDecisive, h1, h2]
      simp only [h1, h2, ↓reduceIte, hψ, flipExcl_invol]
    · by_cases h3 : typeBalance ω.1 (G.neighborFinset u) = 0
      · have hψ : ψω = flipCoin u ω := by simp [ψω, flipNonDecisive, h1, h2, h3]
        simp only [h1, h2, hψ, flipCoin, h3, ↓reduceIte]; exact flipCoin_invol u ω
      · have hψ : ψω = flipCoin v ω := by simp [ψω, flipNonDecisive, h1, h2, h3]
        simp only [h1, h2, hψ, flipCoin, h3, ↓reduceIte]; exact flipCoin_invol v ω

private lemma monochrome_of_balances (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    {ω : (V → Bool) × (V → Bool)}
    (h1 : (typeBalance ω.1 (exclNeighborFinset G u v)).natAbs ≤
      (typeBalance ω.1 (commonNeighborFinset G u v)).natAbs)
    (h2 : (typeBalance ω.1 (exclNeighborFinset G v u)).natAbs ≤
      (typeBalance ω.1 (commonNeighborFinset G u v)).natAbs)
    (hnu : typeBalance ω.1 (G.neighborFinset u) ≠ 0)
    (hnv : typeBalance ω.1 (G.neighborFinset v) ≠ 0) :
    ω ∈ monochromeEvent G u v := by
  rw [mem_monochromeEvent_iff, fspStep_eq_of_typeBalance, fspStep_eq_of_typeBalance]
  rw [typeBalance_neighborFinset_eq G _ u v] at hnu ⊢
  rw [typeBalance_neighborFinset_eq G _ v u, commonNeighborFinset_comm G v u] at hnv ⊢
  set b0 := typeBalance ω.1 (commonNeighborFinset G u v)
  set b1 := typeBalance ω.1 (exclNeighborFinset G u v)
  set b2 := typeBalance ω.1 (exclNeighborFinset G v u)
  rcases (by omega : (0 < b0 + b1 ∧ 0 < b0 + b2) ∨ (b0 + b1 < 0 ∧ b0 + b2 < 0)) with
    ⟨hu, hv⟩ | ⟨hu, hv⟩
  · simp [hu, hv]
  · simp [hu, hv, show ¬ 0 < b0 + b1 by omega, show ¬ 0 < b0 + b2 by omega]

/-- If the common neighborhood of an edge `{u, v}` is strictly more decisive than both exclusive
neighborhoods, the edge is monochrome after one FSP round. -/
theorem decisiveEvent_subset_monochromeEvent (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    decisiveEvent G u v ⊆ monochromeEvent G u v := by
  intro ω hω
  rw [mem_decisiveEvent_iff, exclDecisiveness_def, exclDecisiveness_def, commonDecisiveness_def,
    setDecisiveness_def, setDecisiveness_def, setDecisiveness_def] at hω
  refine monochrome_of_balances G (le_of_lt hω.1) (le_of_lt hω.2) ?_ ?_
  · rw [typeBalance_neighborFinset_eq G _ u v]; omega
  · rw [typeBalance_neighborFinset_eq G _ v u, commonNeighborFinset_comm G v u]; omega

private lemma flipNonDecisive_monochrome_iff (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) {ω : (V → Bool) × (V → Bool)}
    (h : ω ∉ monochromeEvent G u v ∨ commonNeighborFinset G u v = ∅) :
    flipNonDecisive G u v ω ∈ monochromeEvent G u v ↔ ω ∉ monochromeEvent G u v := by
  rw [mem_monochromeEvent_iff, mem_monochromeEvent_iff]
  simp only [flipNonDecisive]
  split_ifs with h1 h2 h3
  · rw [fspStep_flipExcl_left_of_lt G ω h1, fspStep_flipExcl_right G huv ω]
    cases fspStep G ω.1 ω.2 u <;> cases fspStep G ω.1 ω.2 v <;> simp
  · have h2' : (typeBalance ω.1 (commonNeighborFinset G v u)).natAbs <
        (typeBalance ω.1 (exclNeighborFinset G v u)).natAbs := by
      rwa [commonNeighborFinset_comm G v u]
    rw [fspStep_flipExcl_right G huv.symm ω, fspStep_flipExcl_left_of_lt G ω h2']
    cases fspStep G ω.1 ω.2 u <;> cases fspStep G ω.1 ω.2 v <;> simp
  · rw [fspStep_flipCoin_eq_zero G u ω h3, fspStep_flipCoin_ne G huv.ne.symm ω]
    cases fspStep G ω.1 ω.2 u <;> cases fspStep G ω.1 ω.2 v <;> simp
  · rcases h with hnotM | hS0
    · have hv0 : typeBalance ω.1 (G.neighborFinset v) = 0 := by
        by_contra hnv
        exact hnotM (monochrome_of_balances G (Nat.le_of_not_lt h1) (Nat.le_of_not_lt h2) h3 hnv)
      rw [fspStep_flipCoin_ne G huv.ne ω, fspStep_flipCoin_eq_zero G v ω hv0]
      cases fspStep G ω.1 ω.2 u <;> cases fspStep G ω.1 ω.2 v <;> simp
    · exfalso; rw [hS0, typeBalance_empty] at h1
      exact h3 (by rw [typeBalance_neighborFinset_eq G _ u v, hS0, typeBalance_empty]; omega)

/-- For any edge `{u, v}` of a finite simple graph `G`, the probability that `{u, v}` is monochrome
after one round of the Flip-Schelling-Process is at least `1 / 2 + Pr[decisiveEvent G u v] / 2`. -/
theorem monochrome_prob_ge_of_decisive (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) :
    1 / 2 + (fspMeasure V).real (decisiveEvent G u v) / 2 ≤
      (fspMeasure V).real (monochromeEvent G u v) := by
  classical
  let U : Finset ((V → Bool) × (V → Bool)) := Finset.univ
  let D : Finset ((V → Bool) × (V → Bool)) := U.filter fun ω ↦ ω ∈ decisiveEvent G u v
  let M : Finset ((V → Bool) × (V → Bool)) := U.filter fun ω ↦ ω ∈ monochromeEvent G u v
  let N : Finset ((V → Bool) × (V → Bool)) := U \ D
  have hDM : D ⊆ M := fun ω hω ↦ by
    rw [Finset.mem_filter] at hω ⊢
    exact ⟨hω.1, decisiveEvent_subset_monochromeEvent G u v hω.2⟩
  have hN_ineq : (N.filter fun ω ↦ ω ∉ monochromeEvent G u v).card ≤
      (N.filter fun ω ↦ ω ∈ monochromeEvent G u v).card := by
    refine Finset.card_le_card_of_injOn (flipNonDecisive G u v) ?_ fun ω1 _ ω2 _ h ↦ by
      simpa only [flipNonDecisive_invol] using congrArg (flipNonDecisive G u v) h
    intro ω hω
    simp only [Finset.mem_coe, Finset.mem_filter, N, D, U, Finset.mem_sdiff, Finset.mem_univ,
      true_and] at hω ⊢
    refine ⟨?_, (flipNonDecisive_monochrome_iff G huv (Or.inl hω.2)).mpr hω.2⟩
    have hna := flipNonDecisive_natAbs G u v ω
    simp only [mem_decisiveEvent_iff, exclDecisiveness_def, commonDecisiveness_def,
      setDecisiveness_def, hna.1, hna.2.1, hna.2.2]
    simpa only [mem_decisiveEvent_iff, exclDecisiveness_def, commonDecisiveness_def,
      setDecisiveness_def] using hω.1
  have hU_split : N.card + D.card = U.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hN_split := Finset.card_filter_add_card_filter_not (s := N)
    (p := fun ω ↦ ω ∈ monochromeEvent G u v)
  have hM_split : (N.filter fun ω ↦ ω ∈ monochromeEvent G u v).card + D.card = M.card := by
    rw [show N.filter (fun ω ↦ ω ∈ monochromeEvent G u v) = M \ D by
      ext ω; simp only [Finset.mem_sdiff, Finset.mem_filter, M, N, D, U, Finset.mem_univ, true_and]
      tauto]
    exact Finset.card_sdiff_add_card_eq_card hDM
  have hcardR : (U.card : ℝ) + (D.card : ℝ) ≤ 2 * (M.card : ℝ) := by
    exact_mod_cast (by omega : U.card + D.card ≤ 2 * M.card)
  have hmul := mul_le_mul_of_nonneg_right hcardR (by positivity :
    (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * Fintype.card V))
  rw [add_mul, mul_assoc, ← fspMeasure_real_finset U, ← fspMeasure_real_finset D,
    ← fspMeasure_real_finset M, show (fspMeasure V).real (U : Set _) = 1 by simp [U],
    show (D : Set _) = decisiveEvent G u v by ext ω; simp [D, U],
    show (M : Set _) = monochromeEvent G u v by ext ω; simp [M, U]] at hmul
  linarith

/-- If an edge `{u, v}` has no common neighbors in `G`, then it is monochrome after one round of
the Flip-Schelling-Process with exact probability `1 / 2`. -/
theorem monochrome_prob_eq_half_of_commonNeighborCard_zero (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) (h0 : commonNeighborCard G u v = 0) :
    (fspMeasure V).real (monochromeEvent G u v) = 1 / 2 := by
  classical
  have hS0 : commonNeighborFinset G u v = ∅ := by
    rwa [commonNeighborCard_def, Finset.card_eq_zero] at h0
  have hflip := fun ω ↦ flipNonDecisive_monochrome_iff G huv (ω := ω) (Or.inr hS0)
  let U : Finset ((V → Bool) × (V → Bool)) := Finset.univ
  have heq : (U.filter fun ω ↦ ω ∉ monochromeEvent G u v).card =
      (U.filter fun ω ↦ ω ∈ monochromeEvent G u v).card :=
    Finset.card_bij (fun ω _ ↦ flipNonDecisive G u v ω)
      (fun ω hω ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hflip ω).mpr (Finset.mem_filter.mp hω).2⟩)
      (fun _ _ _ _ h ↦ by
        simpa only [flipNonDecisive_invol] using congrArg (flipNonDecisive G u v) h)
      (fun ω hω ↦ ⟨flipNonDecisive G u v ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hM ↦
        ((hflip (flipNonDecisive G u v ω)).mp (by
          rw [flipNonDecisive_invol]; exact (Finset.mem_filter.mp hω).2)) hM⟩,
        flipNonDecisive_invol G u v ω⟩)
  have hsplit := Finset.card_filter_add_card_filter_not (s := U)
    (p := fun ω ↦ ω ∈ monochromeEvent G u v)
  have hcardR : (U.card : ℝ) = 2 * ((U.filter fun ω ↦ ω ∈ monochromeEvent G u v).card : ℝ) := by
    exact_mod_cast (by omega : U.card = 2 * (U.filter fun ω ↦ ω ∈ monochromeEvent G u v).card)
  have hmul := congrArg (· * (1 / 2 : ℝ) ^ (2 * Fintype.card V)) hcardR
  simp only [mul_assoc, ← fspMeasure_real_finset] at hmul
  rw [show (fspMeasure V).real (U : Set _) = 1 by simp [U],
    show ((U.filter fun ω ↦ ω ∈ monochromeEvent G u v) : Set _) = monochromeEvent G u v by
      ext ω; simp [U]] at hmul
  linarith

end DecisiveMonochrome

/-! ### Part B: Symmetric Random Walk Combinatorics -/

section RademacherWalkCombinatorics

private noncomputable def wBinom (n x : ℕ) : ℝ :=
  (n.choose x : ℝ) * (1 / 2 : ℝ) ^ n

private noncomputable def radAbsMass (m r : ℕ) : ℝ :=
  ∑ x ∈ Finset.Iic m, if (2 * (x : ℤ) - (m : ℤ)).natAbs = r then wBinom m x else 0

private noncomputable def radAbsDiffProb (a b : ℕ) (d : ℤ) : ℝ :=
  ∑ x ∈ Finset.Iic a, wBinom a x *
    ∑ y ∈ Finset.Iic b, wBinom b y *
      (if ((2 * (y : ℤ) - (b : ℤ)).natAbs : ℤ) - ((2 * (x : ℤ) - (a : ℤ)).natAbs : ℤ) = d then 1
       else 0)

private noncomputable def radAbsLtProb (a b : ℕ) : ℝ :=
  ∑ x ∈ Finset.Iic a, wBinom a x *
    ∑ y ∈ Finset.Iic b, wBinom b y *
      (if (2 * (x : ℤ) - (a : ℤ)).natAbs < (2 * (y : ℤ) - (b : ℤ)).natAbs then 1 else 0)

private noncomputable def halfBinomMidProb (n : ℕ) : ℝ :=
  if Even n then wBinom n (n / 2) else 0

private lemma Iic_eq_range (n : ℕ) : Finset.Iic n = Finset.range (n + 1) := by ext k; simp

private lemma wBinom_nonneg (n x : ℕ) : 0 ≤ wBinom n x := by rw [wBinom]; positivity

private lemma radAbsMass_nonneg (m r : ℕ) : 0 ≤ radAbsMass m r :=
  Finset.sum_nonneg fun x _ ↦ by split_ifs <;> [exact wBinom_nonneg m x; exact le_rfl]

private lemma halfBinomMidProb_nonneg (n : ℕ) : 0 ≤ halfBinomMidProb n := by
  rw [halfBinomMidProb]; split_ifs <;> [exact wBinom_nonneg n (n / 2); exact le_rfl]

private lemma sum_wBinom (n : ℕ) : ∑ x ∈ Finset.Iic n, wBinom n x = 1 := by
  simp only [wBinom, ← Finset.sum_mul, Iic_eq_range]
  have hs : (∑ x ∈ Finset.range (n + 1), (n.choose x : ℝ)) = (2 : ℝ) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [hs, one_div, inv_pow, mul_inv_cancel₀ (by positivity)]

private lemma sum_radAbsMass_mul (m : ℕ) (g : ℕ → ℝ) :
    ∑ r ∈ Finset.Iic m, radAbsMass m r * g r =
      ∑ x ∈ Finset.Iic m, wBinom m x * g (2 * (x : ℤ) - (m : ℤ)).natAbs := by
  simp only [radAbsMass, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.mem_Iic] at hx
  have hmem : (2 * (x : ℤ) - (m : ℤ)).natAbs ∈ Finset.Iic m := Finset.mem_Iic.mpr (by omega)
  rw [Finset.sum_eq_single ((2 * (x : ℤ) - (m : ℤ)).natAbs)]
  · simp
  · intro r _ hr; simp [hr.symm]
  · intro h; exact absurd hmem h

private lemma sum_radAbsMass (m : ℕ) : ∑ r ∈ Finset.Iic m, radAbsMass m r = 1 := by
  simpa only [mul_one, sum_wBinom] using sum_radAbsMass_mul m (fun _ ↦ 1)

private lemma sum_wBinom_succ (m : ℕ) (g : ℤ → ℝ) :
    ∑ x ∈ Finset.Iic (m + 1), wBinom (m + 1) x * g (2 * (x : ℤ) - ((m + 1 : ℕ) : ℤ)) =
      (∑ x ∈ Finset.Iic m, wBinom m x *
        (g (2 * (x : ℤ) - (m : ℤ) - 1) + g (2 * (x : ℤ) - (m : ℤ) + 1))) / 2 := by
  have hchoose :
      ∑ x ∈ Finset.range (m + 2),
          ((m + 1).choose x : ℝ) * g (2 * (x : ℤ) - ((m + 1 : ℕ) : ℤ)) =
        ∑ x ∈ Finset.range (m + 1), (m.choose x : ℝ) *
          (g (2 * (x : ℤ) - (m : ℤ) - 1) + g (2 * (x : ℤ) - (m : ℤ) + 1)) := by
    rw [Finset.sum_range_succ']
    have hsplit : ∀ k ∈ Finset.range (m + 1),
        ((m + 1).choose (k + 1) : ℝ) * g (2 * ((k + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ)) =
          (m.choose k : ℝ) * g (2 * (k : ℤ) - (m : ℤ) + 1) +
          (m.choose (k + 1) : ℝ) * g (2 * ((k + 1 : ℕ) : ℤ) - (m : ℤ) - 1) := by
      intro k _
      rw [Nat.choose_succ_succ, Nat.cast_add, add_mul,
        show 2 * ((k + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) = 2 * (k : ℤ) - (m : ℤ) + 1 by
          push_cast; ring,
        show 2 * ((k + 1 : ℕ) : ℤ) - (m : ℤ) - 1 = 2 * (k : ℤ) - (m : ℤ) + 1 by push_cast; ring]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have h0 : ((m + 1).choose 0 : ℝ) * g (2 * ((0 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ)) =
        (m.choose 0 : ℝ) * g (2 * ((0 : ℕ) : ℤ) - (m : ℤ) - 1) := by
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]; congr 1; push_cast; ring
    have hshift :
        (∑ k ∈ Finset.range (m + 1),
            (m.choose (k + 1) : ℝ) * g (2 * ((k + 1 : ℕ) : ℤ) - (m : ℤ) - 1)) +
          (m.choose 0 : ℝ) * g (2 * ((0 : ℕ) : ℤ) - (m : ℤ) - 1) =
        ∑ x ∈ Finset.range (m + 1), (m.choose x : ℝ) * g (2 * (x : ℤ) - (m : ℤ) - 1) := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), Nat.cast_zero,
        zero_mul, add_zero]
      exact (Finset.sum_range_succ' (fun x ↦ (m.choose x : ℝ) * g (2 * (x : ℤ) - (m : ℤ) - 1))
        m).symm
    rw [h0]; simp_rw [mul_add, Finset.sum_add_distrib]; linarith
  simp only [wBinom, Iic_eq_range]
  calc ∑ x ∈ Finset.range (m + 2),
        ((m + 1).choose x : ℝ) * (1 / 2 : ℝ) ^ (m + 1) * g (2 * (x : ℤ) - ((m + 1 : ℕ) : ℤ))
      = ((1 / 2 : ℝ) ^ m / 2) * ∑ x ∈ Finset.range (m + 2),
          ((m + 1).choose x : ℝ) * g (2 * (x : ℤ) - ((m + 1 : ℕ) : ℤ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by rw [pow_succ]; ring
    _ = ((1 / 2 : ℝ) ^ m / 2) * ∑ x ∈ Finset.range (m + 1),
          (m.choose x : ℝ) * (g (2 * (x : ℤ) - (m : ℤ) - 1) + g (2 * (x : ℤ) - (m : ℤ) + 1)) := by
        rw [hchoose]
    _ = (∑ x ∈ Finset.range (m + 1), (m.choose x : ℝ) * (1 / 2 : ℝ) ^ m *
          (g (2 * (x : ℤ) - (m : ℤ) - 1) + g (2 * (x : ℤ) - (m : ℤ) + 1))) / 2 := by
        rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun x _ ↦ by ring

private lemma choose_succ_le_of_le_two_mul {a j : ℕ} (h : a ≤ 2 * j) :
    a.choose (j + 1) ≤ a.choose j := by
  have heq := Nat.choose_succ_right_eq a j
  have hle : (j + 1) * a.choose (j + 1) ≤ (j + 1) * a.choose j := by
    have := Nat.mul_le_mul_left (a.choose j) (by omega : a - j ≤ j + 1)
    linarith
  exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos j)

private lemma radAbsMass_zero_eq (a : ℕ) : radAbsMass a 0 = halfBinomMidProb a := by
  simp only [radAbsMass, halfBinomMidProb]
  by_cases hE : Even a
  · simp only [hE, ↓reduceIte]
    obtain ⟨m, rfl⟩ := hE
    rw [Finset.sum_eq_single m]
    · simp only [show (2 * (m : ℤ) - ((m + m : ℕ) : ℤ)).natAbs = 0 by omega, ↓reduceIte,
        show (m + m) / 2 = m by omega]
    · intro x _ hxm; simp only [show (2 * (x : ℤ) - ((m + m : ℕ) : ℤ)).natAbs ≠ 0 by omega,
        ↓reduceIte]
    · intro habs; exact absurd (Finset.mem_Iic.mpr (by omega)) habs
  · simp only [hE, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hne : (2 * (x : ℤ) - (a : ℤ)).natAbs ≠ 0 := fun h0 ↦ hE ⟨x, by omega⟩
    simp only [hne, ↓reduceIte]

private lemma radAbsMass_pos_eq (a r : ℕ) (hr : 0 < r) :
    radAbsMass a r = if r ≤ a ∧ Even (a + r) then 2 * wBinom a ((a + r) / 2) else 0 := by
  simp only [radAbsMass]
  by_cases hcond : r ≤ a ∧ Even (a + r)
  · simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
    rcases hcond with ⟨hra, ⟨k, hk⟩⟩
    let x1 : ℕ := (a + r) / 2
    let x2 : ℕ := (a - r) / 2
    have hsub : ({x1, x2} : Finset ℕ) ⊆ Finset.Iic a := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_Iic]; rcases hx with rfl | rfl <;> omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (by omega : x1 ≠ x2)]
      have hsym : wBinom a x2 = wBinom a x1 := by
        simp only [wBinom]
        rw [← Nat.choose_symm (by omega : x1 ≤ a), show a - x1 = x2 by omega]
      simp only [show (2 * (x1 : ℤ) - (a : ℤ)).natAbs = r by omega,
        show (2 * (x2 : ℤ) - (a : ℤ)).natAbs = r by omega, ↓reduceIte, hsym]
      ring
    · intro x _ hxnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot
      simp only [show (2 * (x : ℤ) - (a : ℤ)).natAbs ≠ r by omega, ↓reduceIte]
  · simp only [hcond, ↓reduceIte]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_Iic] at hx
    have hne_abs : (2 * (x : ℤ) - (a : ℤ)).natAbs ≠ r := fun habs ↦ hcond
      ⟨by omega, ⟨if (a : ℤ) ≤ 2 * (x : ℤ) then x else x + r, by split_ifs <;> omega⟩⟩
    simp only [hne_abs, ↓reduceIte]

private lemma radAbsMass_step_le (a k : ℕ) (hk : 1 ≤ k) :
    radAbsMass a (k + 1) ≤
      (if k = 1 then radAbsMass a 0 else 0) + radAbsMass a (k - 1) := by
  rw [radAbsMass_pos_eq a (k + 1) (by omega)]
  by_cases hcond : k + 1 ≤ a ∧ Even (a + (k + 1))
  · simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
    rcases hcond with ⟨hle, ⟨m, hm⟩⟩
    by_cases hk1 : k = 1
    · subst hk1
      have hEa : Even a := ⟨m - 1, by omega⟩
      simp only [↓reduceIte, Nat.sub_self, radAbsMass_zero_eq, halfBinomMidProb, hEa, wBinom,
        show (a + 2) / 2 = a / 2 + 1 by omega]
      have hch : (a.choose (a / 2 + 1) : ℝ) ≤ (a.choose (a / 2) : ℝ) := by
        exact_mod_cast choose_succ_le_of_le_two_mul (by omega : a ≤ 2 * (a / 2))
      have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ a := by positivity
      nlinarith
    · have hcond' : k - 1 ≤ a ∧ Even (a + (k - 1)) := ⟨by omega, ⟨m - 1, by omega⟩⟩
      simp only [hk1, ↓reduceIte, zero_add, radAbsMass_pos_eq a (k - 1) (by omega),
        hcond'.1, hcond'.2, and_self, wBinom, show (a + (k + 1)) / 2 = (a + (k - 1)) / 2 + 1 by
          omega]
      have hch : (a.choose ((a + (k - 1)) / 2 + 1) : ℝ) ≤
          (a.choose ((a + (k - 1)) / 2) : ℝ) := by
        exact_mod_cast choose_succ_le_of_le_two_mul (by omega : a ≤ 2 * ((a + (k - 1)) / 2))
      have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ a := by positivity
      nlinarith
  · simp only [hcond, ↓reduceIte]
    have h0 := radAbsMass_nonneg a 0
    have h1 := radAbsMass_nonneg a (k - 1)
    split_ifs <;> linarith

private lemma radAbsDiffProb_succ_diff (a b k : ℕ) (hk : 1 ≤ k) :
    radAbsDiffProb a (b + 1) (k : ℤ) - radAbsDiffProb a (b + 1) (-(k : ℤ)) =
      (radAbsDiffProb a b ((k + 1 : ℕ) : ℤ) - radAbsDiffProb a b (-((k + 1 : ℕ) : ℤ))) / 2 +
      (radAbsDiffProb a b ((k - 1 : ℕ) : ℤ) - radAbsDiffProb a b (-((k - 1 : ℕ) : ℤ))) / 2 +
      radAbsMass b 0 / 2 *
        ((if k = 1 then radAbsMass a 0 else 0) + radAbsMass a (k - 1) - radAbsMass a (k + 1)) := by
  have hind : ∀ (p q : Prop) [Decidable p] [Decidable q], (p ↔ q) →
      (if p then (1 : ℝ) else 0) = (if q then 1 else 0) := fun _ _ _ _ h ↦ by simp [h]
  have hterm : ∀ (r : ℕ) (z : ℤ),
      (((if ((z - 1).natAbs : ℤ) - r = k then (1 : ℝ) else 0) +
        (if ((z + 1).natAbs : ℤ) - r = k then 1 else 0)) -
       ((if ((z - 1).natAbs : ℤ) - r = -(k : ℤ) then 1 else 0) +
        (if ((z + 1).natAbs : ℤ) - r = -(k : ℤ) then 1 else 0))) =
      ((if (z.natAbs : ℤ) - r = ((k + 1 : ℕ) : ℤ) then (1 : ℝ) else 0) -
       (if (z.natAbs : ℤ) - r = -((k + 1 : ℕ) : ℤ) then 1 else 0)) +
      ((if (z.natAbs : ℤ) - r = ((k - 1 : ℕ) : ℤ) then 1 else 0) -
       (if (z.natAbs : ℤ) - r = -((k - 1 : ℕ) : ℤ) then 1 else 0)) +
      (if z.natAbs = 0 then (1 : ℝ) else 0) *
        ((if k = 1 ∧ r = 0 then (1 : ℝ) else 0) +
         (if r = k - 1 then 1 else 0) - (if r = k + 1 then 1 else 0)) := fun r z ↦ by
    by_cases hz : z = 0
    · subst hz
      simp only [zero_sub, zero_add, Int.natAbs_neg, Int.natAbs_one, Nat.cast_one,
        Int.natAbs_zero, Nat.cast_zero, ↓reduceIte, one_mul]
      rw [hind ((1 : ℤ) - r = k) (k = 1 ∧ r = 0) (by omega),
        hind ((1 : ℤ) - r = -(k : ℤ)) (r = k + 1) (by omega),
        hind (-(r : ℤ) = ((k + 1 : ℕ) : ℤ)) False ⟨fun h ↦ by omega, False.elim⟩,
        hind (-(r : ℤ) = -((k + 1 : ℕ) : ℤ)) (r = k + 1) (by omega),
        hind (-(r : ℤ) = ((k - 1 : ℕ) : ℤ)) (k = 1 ∧ r = 0) (by omega),
        hind (-(r : ℤ) = -((k - 1 : ℕ) : ℤ)) (r = k - 1) (by omega)]
      simp only [↓reduceIte]; ring
    · simp only [Int.natAbs_ne_zero.mpr hz, ↓reduceIte, zero_mul, add_zero]
      have hnz : ∀ (m : ℕ),
          ((if (m : ℤ) - 1 - r = k then (1 : ℝ) else 0) +
           (if (m : ℤ) + 1 - r = k then 1 else 0)) -
          ((if (m : ℤ) - 1 - r = -(k : ℤ) then 1 else 0) +
           (if (m : ℤ) + 1 - r = -(k : ℤ) then 1 else 0)) =
          ((if (m : ℤ) - r = ((k + 1 : ℕ) : ℤ) then (1 : ℝ) else 0) -
           (if (m : ℤ) - r = -((k + 1 : ℕ) : ℤ) then 1 else 0)) +
          ((if (m : ℤ) - r = ((k - 1 : ℕ) : ℤ) then 1 else 0) -
           (if (m : ℤ) - r = -((k - 1 : ℕ) : ℤ) then 1 else 0)) := fun m ↦ by
        rw [hind ((m : ℤ) - 1 - r = k) ((m : ℤ) - r = ((k + 1 : ℕ) : ℤ)) (by omega),
          hind ((m : ℤ) + 1 - r = k) ((m : ℤ) - r = ((k - 1 : ℕ) : ℤ)) (by omega),
          hind ((m : ℤ) - 1 - r = -(k : ℤ)) ((m : ℤ) - r = -((k - 1 : ℕ) : ℤ)) (by omega),
          hind ((m : ℤ) + 1 - r = -(k : ℤ)) ((m : ℤ) - r = -((k + 1 : ℕ) : ℤ)) (by omega)]
        ring
      by_cases hzp : 0 < z
      · rw [show ((z - 1).natAbs : ℤ) = (z.natAbs : ℤ) - 1 by omega,
          show ((z + 1).natAbs : ℤ) = (z.natAbs : ℤ) + 1 by omega]
        exact hnz z.natAbs
      · rw [show ((z - 1).natAbs : ℤ) = (z.natAbs : ℤ) + 1 by omega,
          show ((z + 1).natAbs : ℤ) = (z.natAbs : ℤ) - 1 by omega,
          add_comm (if (z.natAbs : ℤ) + 1 - r = k then _ else _),
          add_comm (if (z.natAbs : ℤ) + 1 - r = -(k : ℤ) then _ else _)]
        exact hnz z.natAbs
  have hmass_prod :
      radAbsMass b 0 *
        ((if k = 1 then radAbsMass a 0 else 0) + radAbsMass a (k - 1) - radAbsMass a (k + 1)) =
      ∑ x ∈ Finset.Iic a, wBinom a x *
        ∑ y ∈ Finset.Iic b, wBinom b y *
          ((if (2 * (y : ℤ) - (b : ℤ)).natAbs = 0 then (1 : ℝ) else 0) *
            ((if k = 1 ∧ (2 * (x : ℤ) - (a : ℤ)).natAbs = 0 then (1 : ℝ) else 0) +
             (if (2 * (x : ℤ) - (a : ℤ)).natAbs = k - 1 then 1 else 0) -
             (if (2 * (x : ℤ) - (a : ℤ)).natAbs = k + 1 then 1 else 0))) := by
    have hb0 : radAbsMass b 0 =
        ∑ y ∈ Finset.Iic b, wBinom b y *
          (if (2 * (y : ℤ) - (b : ℤ)).natAbs = 0 then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
    have ha : (if k = 1 then radAbsMass a 0 else 0) + radAbsMass a (k - 1) - radAbsMass a (k + 1) =
        ∑ x ∈ Finset.Iic a, wBinom a x *
          ((if k = 1 ∧ (2 * (x : ℤ) - (a : ℤ)).natAbs = 0 then (1 : ℝ) else 0) +
           (if (2 * (x : ℤ) - (a : ℤ)).natAbs = k - 1 then 1 else 0) -
           (if (2 * (x : ℤ) - (a : ℤ)).natAbs = k + 1 then 1 else 0)) := by
      simp only [radAbsMass]
      rw [show (if k = 1 then ∑ x ∈ Finset.Iic a, if (2 * (x : ℤ) - (a : ℤ)).natAbs = 0
            then wBinom a x else 0 else 0) =
          ∑ x ∈ Finset.Iic a, if k = 1 ∧ (2 * (x : ℤ) - (a : ℤ)).natAbs = 0 then wBinom a x else 0
          by by_cases hk1 : k = 1 <;> simp [hk1],
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
    rw [hb0, ha, mul_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  have hstep_b : ∀ d : ℤ,
      radAbsDiffProb a (b + 1) d =
        (∑ x ∈ Finset.Iic a, wBinom a x *
          ∑ y ∈ Finset.Iic b, wBinom b y *
            ((if ((2 * (y : ℤ) - (b : ℤ) - 1).natAbs : ℤ) -
                  ((2 * (x : ℤ) - (a : ℤ)).natAbs : ℤ) = d then (1 : ℝ) else 0) +
             (if ((2 * (y : ℤ) - (b : ℤ) + 1).natAbs : ℤ) -
                  ((2 * (x : ℤ) - (a : ℤ)).natAbs : ℤ) = d then 1 else 0))) / 2 := fun d ↦ by
    rw [radAbsDiffProb, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [sum_wBinom_succ b (fun z ↦ if (z.natAbs : ℤ) - ((2 * (x : ℤ) - (a : ℤ)).natAbs : ℤ) = d
        then 1 else 0), mul_div_assoc]
  rw [hstep_b (k : ℤ), hstep_b (-(k : ℤ)), div_mul_eq_mul_div, hmass_prod,
    radAbsDiffProb, radAbsDiffProb, radAbsDiffProb, radAbsDiffProb]
  simp_rw [← sub_div, ← add_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine congrArg (· / 2) (Finset.sum_congr rfl fun x _ ↦ ?_)
  simp only [← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun y _ ↦ congrArg _
    (hterm ((2 * (x : ℤ) - (a : ℤ)).natAbs) (2 * (y : ℤ) - (b : ℤ))))

private lemma radAbsDiffProb_neg_le {a b : ℕ} (hab : a ≤ b) (k : ℕ) :
    radAbsDiffProb a b (-(k : ℤ)) ≤ radAbsDiffProb a b (k : ℤ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d generalizing k with
  | zero =>
    simp only [add_zero]
    refine le_of_eq ?_
    simp only [radAbsDiffProb, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hiff : ((2 * (x : ℤ) - (a : ℤ)).natAbs : ℤ) - ((2 * (y : ℤ) - (a : ℤ)).natAbs : ℤ) =
        -(k : ℤ) ↔
        ((2 * (y : ℤ) - (a : ℤ)).natAbs : ℤ) - ((2 * (x : ℤ) - (a : ℤ)).natAbs : ℤ) = k := by omega
    by_cases h : ((2 * (y : ℤ) - (a : ℤ)).natAbs : ℤ) - ((2 * (x : ℤ) - (a : ℤ)).natAbs : ℤ) = k
    · simp only [hiff.mpr h, h, ↓reduceIte]; ring
    · simp only [mt hiff.mp h, h, ↓reduceIte, mul_zero]
  | succ d ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hrec := radAbsDiffProb_succ_diff a (a + d) k hk
      have h1 : 0 ≤ radAbsDiffProb a (a + d) ((k + 1 : ℕ) : ℤ) -
          radAbsDiffProb a (a + d) (-((k + 1 : ℕ) : ℤ)) := sub_nonneg.mpr (ih (k + 1))
      have h2 : 0 ≤ radAbsDiffProb a (a + d) ((k - 1 : ℕ) : ℤ) -
          radAbsDiffProb a (a + d) (-((k - 1 : ℕ) : ℤ)) := sub_nonneg.mpr (ih (k - 1))
      have h3 := radAbsMass_nonneg (a + d) 0
      have h4 : 0 ≤ (if k = 1 then radAbsMass a 0 else 0) +
          radAbsMass a (k - 1) - radAbsMass a (k + 1) :=
        sub_nonneg.mpr (radAbsMass_step_le a k hk)
      rw [← add_assoc]
      nlinarith

private lemma radAbsLtProb_ge_gt {a b : ℕ} (hab : a ≤ b) :
    (∑ x ∈ Finset.Iic a, wBinom a x *
      ∑ y ∈ Finset.Iic b, wBinom b y *
        (if (2 * (y : ℤ) - (b : ℤ)).natAbs < (2 * (x : ℤ) - (a : ℤ)).natAbs then 1 else 0)) ≤
      radAbsLtProb a b := by
  have hsum_dir : ∀ (s : ℤ), (s = 1 ∨ s = -1) →
      (∑ x ∈ Finset.Iic a, wBinom a x *
        ∑ y ∈ Finset.Iic b, wBinom b y *
          (if 0 < s * (((2 * (y : ℤ) - (b : ℤ)).natAbs : ℤ) -
              ((2 * (x : ℤ) - (a : ℤ)).natAbs : ℤ)) then (1 : ℝ) else 0)) =
      ∑ k ∈ Finset.Icc 1 b, radAbsDiffProb a b (s * (k : ℤ)) := by
    intro s hs
    simp only [radAbsDiffProb]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun y hy ↦ ?_)
    rw [← Finset.mul_sum]
    refine congrArg _ ?_
    rw [Finset.mem_Iic] at hx hy
    set r : ℕ := (2 * (x : ℤ) - (a : ℤ)).natAbs
    set t : ℕ := (2 * (y : ℤ) - (b : ℤ)).natAbs
    by_cases hpos : 0 < s * ((t : ℤ) - (r : ℤ))
    · simp only [hpos, ↓reduceIte]
      let k0 : ℕ := ((t : ℤ) - (r : ℤ)).natAbs
      rw [Finset.sum_eq_single k0]
      · have heq : (t : ℤ) - (r : ℤ) = s * (k0 : ℤ) := by rcases hs with rfl | rfl <;> omega
        simp only [heq, ↓reduceIte]
      · intro k _ hkne
        simp only [show (t : ℤ) - (r : ℤ) ≠ s * (k : ℤ) by rcases hs with rfl | rfl <;> omega,
          ↓reduceIte]
      · intro h; exact absurd (Finset.mem_Icc.mpr (by rcases hs with rfl | rfl <;> omega)) h
    · simp only [hpos, ↓reduceIte]
      exact (Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        simp only [show (t : ℤ) - (r : ℤ) ≠ s * (k : ℤ) by rcases hs with rfl | rfl <;> omega,
          ↓reduceIte]).symm
  have hlt : radAbsLtProb a b = ∑ k ∈ Finset.Icc 1 b, radAbsDiffProb a b (k : ℤ) := by
    rw [radAbsLtProb]; simpa only [one_mul, sub_pos, Int.ofNat_lt] using hsum_dir 1 (Or.inl rfl)
  have hgt :
      (∑ x ∈ Finset.Iic a, wBinom a x *
        ∑ y ∈ Finset.Iic b, wBinom b y *
          (if (2 * (y : ℤ) - (b : ℤ)).natAbs < (2 * (x : ℤ) - (a : ℤ)).natAbs then 1 else 0)) =
      ∑ k ∈ Finset.Icc 1 b, radAbsDiffProb a b (-(k : ℤ)) := by
    simpa only [show ∀ x y : ℕ, (2 * (y : ℤ) - (b : ℤ)).natAbs < (2 * (x : ℤ) - (a : ℤ)).natAbs ↔
        0 < (-1 : ℤ) * (((2 * (y : ℤ) - (b : ℤ)).natAbs : ℤ) -
          ((2 * (x : ℤ) - (a : ℤ)).natAbs : ℤ)) by intro x y; omega, neg_one_mul] using
      hsum_dir (-1) (Or.inr rfl)
  rw [hgt, hlt]
  exact Finset.sum_le_sum fun k _ ↦ radAbsDiffProb_neg_le hab k

private lemma radAbsDiffProb_zero_eq (a b : ℕ) :
    radAbsDiffProb a b 0 =
      2 * halfBinomMidProb (a + b) - halfBinomMidProb a * halfBinomMidProb b := by
  have hsum_add :
      (∑ x ∈ Finset.Iic a, wBinom a x *
        ∑ y ∈ Finset.Iic b, wBinom b y *
          (if 2 * (x : ℤ) - (a : ℤ) = -(2 * (y : ℤ) - (b : ℤ)) then 1 else 0)) =
      halfBinomMidProb (a + b) := by
    simp only [halfBinomMidProb]
    by_cases hE : Even (a + b)
    · simp only [hE, ↓reduceIte]
      let m : ℕ := (a + b) / 2
      have hm2 : 2 * m = a + b := by obtain ⟨k, hk⟩ := hE; omega
      have hinner : ∀ x ∈ Finset.Iic a,
          (∑ y ∈ Finset.Iic b, wBinom b y *
            (if 2 * (x : ℤ) - (a : ℤ) = -(2 * (y : ℤ) - (b : ℤ)) then 1 else 0)) =
          (if x ≤ m then (b.choose (m - x) : ℝ) else 0) * (1 / 2 : ℝ) ^ b := fun x _ ↦ by
        by_cases h : x ≤ m ∧ m - x ≤ b
        · rw [Finset.sum_eq_single (m - x)]
          · simp only [show 2 * (x : ℤ) - (a : ℤ) = -(2 * ((m - x : ℕ) : ℤ) - (b : ℤ)) by omega,
              ↓reduceIte, mul_one, h.1, wBinom]
          · intro y _ hy
            simp only [show 2 * (x : ℤ) - (a : ℤ) ≠ -(2 * (y : ℤ) - (b : ℤ)) by omega,
              ↓reduceIte, mul_zero]
          · intro habs; exact absurd (Finset.mem_Iic.mpr h.2) habs
        · rw [Finset.sum_eq_zero fun y hy ↦ by
            rw [Finset.mem_Iic] at hy
            simp only [show 2 * (x : ℤ) - (a : ℤ) ≠ -(2 * (y : ℤ) - (b : ℤ)) by omega,
              ↓reduceIte, mul_zero]]
          by_cases hxm : x ≤ m
          · simp [hxm, Nat.choose_eq_zero_of_lt (by omega : b < m - x)]
          · simp [hxm]
      have hV :
          (∑ x ∈ Finset.Iic a, if x ≤ m then (a.choose x : ℝ) * (b.choose (m - x) : ℝ) else 0) =
            ((a + b).choose m : ℝ) := by
        rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ a.choose i * b.choose j), ← Iic_eq_range, Nat.cast_sum]
        simp_rw [Nat.cast_mul]
        trans ∑ x ∈ Finset.Iic (max a m),
            if x ≤ m then (a.choose x : ℝ) * (b.choose (m - x) : ℝ) else 0
        · refine Finset.sum_subset (Finset.Iic_subset_Iic.mpr (le_max_left a m)) fun x _ hx ↦ ?_
          rw [Finset.mem_Iic, not_le] at hx; simp [Nat.choose_eq_zero_of_lt hx]
        · symm
          rw [Finset.sum_congr rfl fun x hx ↦ show (a.choose x : ℝ) * (b.choose (m - x) : ℝ) =
              if x ≤ m then (a.choose x : ℝ) * (b.choose (m - x) : ℝ) else 0 by
                simp [Finset.mem_Iic.mp hx]]
          exact Finset.sum_subset (Finset.Iic_subset_Iic.mpr (le_max_right a m)) fun x _ hx ↦ by
            rw [Finset.mem_Iic] at hx; simp [hx]
      rw [Finset.sum_congr rfl fun x hx ↦ by rw [hinner x hx]]
      calc ∑ x ∈ Finset.Iic a, wBinom a x *
            ((if x ≤ m then (b.choose (m - x) : ℝ) else 0) * (1 / 2 : ℝ) ^ b)
          = (∑ x ∈ Finset.Iic a, if x ≤ m then (a.choose x : ℝ) * (b.choose (m - x) : ℝ) else 0) *
              (1 / 2 : ℝ) ^ (a + b) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun x _ ↦ by rw [wBinom, pow_add]; split_ifs <;> ring
        _ = wBinom (a + b) m := by rw [hV, wBinom]
    · simp only [hE, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [Finset.sum_eq_zero fun y _ ↦ ?_, mul_zero]
      have hne : 2 * (x : ℤ) - (a : ℤ) ≠ -(2 * (y : ℤ) - (b : ℤ)) := fun h ↦ hE ⟨x + y, by omega⟩
      simp only [hne, ↓reduceIte, mul_zero]
  have hsum_eq :
      (∑ x ∈ Finset.Iic a, wBinom a x *
        ∑ y ∈ Finset.Iic b, wBinom b y *
          (if 2 * (x : ℤ) - (a : ℤ) = 2 * (y : ℤ) - (b : ℤ) then 1 else 0)) =
      halfBinomMidProb (a + b) := by
    rw [← hsum_add]
    refine Finset.sum_congr rfl fun x _ ↦ congrArg _ (Finset.sum_bij (fun y _ ↦ b - y)
      (fun y hy ↦ Finset.mem_Iic.mpr (by rw [Finset.mem_Iic] at hy; omega))
      (fun y1 hy1 y2 hy2 h ↦ by rw [Finset.mem_Iic] at hy1 hy2; omega)
      (fun y hy ↦ ⟨b - y, Finset.mem_Iic.mpr (by rw [Finset.mem_Iic] at hy; omega),
        by rw [Finset.mem_Iic] at hy; omega⟩) fun y hy ↦ ?_)
    rw [Finset.mem_Iic] at hy
    rw [show wBinom b (b - y) = wBinom b y by simp only [wBinom, Nat.choose_symm hy]]
    simp only [show 2 * (x : ℤ) - (a : ℤ) = 2 * (y : ℤ) - (b : ℤ) ↔
      2 * (x : ℤ) - (a : ℤ) = -(2 * ((b - y : ℕ) : ℤ) - (b : ℤ)) by omega]
  have hsum_zero :
      (∑ x ∈ Finset.Iic a, wBinom a x *
        ∑ y ∈ Finset.Iic b, wBinom b y *
          (if 2 * (x : ℤ) - (a : ℤ) = 0 ∧ 2 * (y : ℤ) - (b : ℤ) = 0 then 1 else 0)) =
      halfBinomMidProb a * halfBinomMidProb b := by
    rw [← radAbsMass_zero_eq a, ← radAbsMass_zero_eq b]
    simp only [radAbsMass, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [Int.natAbs_eq_zero]; split_ifs <;> simp_all
  rw [two_mul]
  nth_rw 1 [← hsum_eq]
  rw [← hsum_add, ← hsum_zero, radAbsDiffProb]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun y _ ↦ congrArg _ ?_)
  set u : ℤ := 2 * (x : ℤ) - (a : ℤ)
  set v : ℤ := 2 * (y : ℤ) - (b : ℤ)
  simp only [show ((v.natAbs : ℤ) - (u.natAbs : ℤ) = 0) ↔ (u = v ∨ u = -v) by omega,
    show (u = 0 ∧ v = 0) ↔ (u = v ∧ u = -v) by omega]
  by_cases h1 : u = v <;> by_cases h2 : u = -v <;> simp [h1, h2]

private lemma radAbsLtProb_ge_halfBinomMidProb {a b : ℕ} (hab : a ≤ b) :
    1 / 2 - halfBinomMidProb (a + b) + halfBinomMidProb a * halfBinomMidProb b / 2 ≤
      radAbsLtProb a b := by
  have htot :
      radAbsLtProb a b +
        (∑ x ∈ Finset.Iic a, wBinom a x *
          ∑ y ∈ Finset.Iic b, wBinom b y *
            (if (2 * (y : ℤ) - (b : ℤ)).natAbs < (2 * (x : ℤ) - (a : ℤ)).natAbs then 1 else 0)) +
        radAbsDiffProb a b 0 = 1 := by
    simp only [radAbsLtProb, radAbsDiffProb, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans (sum_wBinom a)
    simp only [← mul_add, ← Finset.sum_add_distrib]
    refine (congrArg (wBinom a x * ·) ((Finset.sum_congr rfl fun y _ ↦ ?_).trans
      (sum_wBinom b))).trans (mul_one _)
    set r := (2 * (x : ℤ) - (a : ℤ)).natAbs
    set s := (2 * (y : ℤ) - (b : ℤ)).natAbs
    rcases lt_trichotomy r s with h | h | h
    · simp [h, not_lt.mpr (le_of_lt h), show (s : ℤ) - (r : ℤ) ≠ 0 by omega]
    · simp [h]
    · simp [h, not_lt.mpr (le_of_lt h), show (s : ℤ) - (r : ℤ) ≠ 0 by omega]
  have hge := radAbsLtProb_ge_gt hab
  rw [radAbsDiffProb_zero_eq] at htot
  linarith

private lemma halfBinomMidProb_two_mul_le_five_sixteenths {m : ℕ} (hm : 3 ≤ m) :
    halfBinomMidProb (2 * m) ≤ 5 / 16 := by
  have hstep : ∀ n : ℕ, halfBinomMidProb (2 * (n + 1)) ≤ halfBinomMidProb (2 * n) := by
    intro n
    simp only [halfBinomMidProb, even_two_mul, ↓reduceIte, wBinom,
      show 2 * (n + 1) / 2 = n + 1 by omega, show 2 * n / 2 = n by omega]
    have hch : (2 * (n + 1)).choose (n + 1) ≤ 4 * (2 * n).choose n := by
      have h1 := Nat.choose_succ_succ (2 * n + 1) n
      have hsym : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
        rw [← Nat.choose_symm (by omega : n ≤ 2 * n + 1), show 2 * n + 1 - n = n + 1 by omega]
      simp only [Nat.succ_eq_add_one] at h1
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, h1, hsym]
      cases n with
      | zero => decide
      | succ k =>
        have h2 := Nat.choose_succ_succ (2 * (k + 1)) k
        simp only [Nat.succ_eq_add_one] at h2
        have hle := Nat.choose_le_middle k (2 * (k + 1))
        rw [show 2 * (k + 1) / 2 = k + 1 by omega] at hle
        omega
    have hchR : ((2 * (n + 1)).choose (n + 1) : ℝ) ≤ 4 * ((2 * n).choose n : ℝ) := by
      exact_mod_cast hch
    rw [show (1 / 2 : ℝ) ^ (2 * (n + 1)) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * n) by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; ring]
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * n) := by positivity
    nlinarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero =>
    simp only [add_zero, halfBinomMidProb, even_two_mul, ↓reduceIte, wBinom]; norm_num [Nat.choose]
  | succ k ih =>
    rw [show 2 * (3 + (k + 1)) = 2 * (3 + k + 1) by omega]
    exact le_trans (hstep (3 + k)) ih

private lemma radAbsLtProb_eq_zero_of_eq_zero_or_one {a b : ℕ}
    (h : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1)) : radAbsLtProb a b = 0 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [radAbsLtProb, wBinom, Iic_eq_range, Finset.sum_range_succ]

private lemma radAbsLtProb_three_three : radAbsLtProb 3 3 = 3 / 16 := by
  simp only [radAbsLtProb, wBinom, Iic_eq_range, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose]

private lemma radAbsLtProb_ge_three_sixteenths {a b : ℕ} (hab : a ≤ b)
    (h0 : ¬(a = 0 ∧ b = 0)) (h1 : ¬(a = 1 ∧ b = 1)) :
    3 / 16 ≤ radAbsLtProb a b := by
  by_cases hE : Even (a + b)
  · by_cases h6 : 6 ≤ a + b
    · obtain ⟨m, hm⟩ := hE
      have hge := radAbsLtProb_ge_halfBinomMidProb hab
      have hmid : halfBinomMidProb (a + b) ≤ 5 / 16 := by
        rw [show a + b = 2 * m by omega]
        exact halfBinomMidProb_two_mul_le_five_sixteenths (by omega)
      have hprod := mul_nonneg (halfBinomMidProb_nonneg a) (halfBinomMidProb_nonneg b)
      linarith
    · have hcases : (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 4) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 2) := by
        obtain ⟨m, hm⟩ := hE; omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (simp only [radAbsLtProb, wBinom, Iic_eq_range, Finset.sum_range_succ,
          Finset.sum_range_zero]; norm_num [Nat.choose])
  · have hge := radAbsLtProb_ge_halfBinomMidProb hab
    have hmid : halfBinomMidProb (a + b) = 0 := by simp [halfBinomMidProb, hE]
    have hprod := mul_nonneg (halfBinomMidProb_nonneg a) (halfBinomMidProb_nonneg b)
    linarith

end RademacherWalkCombinatorics

/-! ### Lifting Combinatorial Bounds to Canonical Rademacher and Binomial Laws -/

section RademacherProbabilistic

private def boolToRad (b : Bool) : ℝ := if b then 1 else -1

private lemma uniformBoolMeasure_map_boolToRad :
    uniformBoolMeasure.map boolToRad = TauCeti.Probability.rademacherMeasure := by
  ext s hs
  have hm : Measurable boolToRad := measurable_of_finite _
  rw [Measure.map_apply hm hs, uniformBoolMeasure_def, TauCeti.Probability.rademacherMeasure_eq]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ (hs.preimage hm),
    Measure.dirac_apply' _ hs, Set.indicator, Set.mem_preimage, boolToRad, ↓reduceIte,
    Bool.false_eq_true, smul_eq_mul]
  by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h2 : (-1 : ℝ) ∈ s <;>
    simp [boolToRad, h1, h2, add_comm]

private lemma card_filter_countTrue (m k : ℕ) :
    (Finset.univ.filter fun σ : Fin m → Bool ↦
      (Finset.univ.filter fun i ↦ σ i = true).card = k).card = m.choose k := by
  have hpow : (Finset.powersetCard k (Finset.univ : Finset (Fin m))).card = m.choose k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hpow]
  refine Finset.card_bij (fun σ _ ↦ Finset.univ.filter fun i ↦ σ i = true) ?_ ?_ ?_
  · intro σ hσ; rw [Finset.mem_filter] at hσ
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hσ.2⟩
  · intro σ1 _ σ2 _ h
    ext i
    have hi : i ∈ Finset.univ.filter (fun j ↦ σ1 j = true) ↔
        i ∈ Finset.univ.filter (fun j ↦ σ2 j = true) := by rw [h]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases h1 : σ1 i <;> cases h2 : σ2 i <;> simp_all
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    refine ⟨fun i ↦ decide (i ∈ s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext i; simp⟩
    convert hs.2 using 2; ext i; simp

private lemma sum_boolFun_countTrue (m : ℕ) (g : ℕ → ℝ) :
    (∑ σ : Fin m → Bool, g (Finset.univ.filter fun i ↦ σ i = true).card) =
      ∑ x ∈ Finset.Iic m, (m.choose x : ℝ) * g x := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Fin m → Bool ↦
      (Finset.univ.filter fun i ↦ σ i = true).card) (t := Finset.Iic m)
    (fun σ _ ↦ Finset.mem_Iic.mpr ((Finset.card_filter_le (Finset.univ : Finset (Fin m)) _).trans
      (by simp)))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_congr rfl (fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]),
    Finset.sum_const, nsmul_eq_mul, card_filter_countTrue]

private lemma sum_boolToRad_eq (m : ℕ) (σ : Fin m → Bool) :
    (∑ i : Fin m, boolToRad (σ i)) =
      2 * ((Finset.univ.filter fun i ↦ σ i = true).card : ℝ) - (m : ℝ) := by
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (p := fun i ↦ σ i = true)
  simp only [Finset.card_univ, Fintype.card_fin] at hpart
  have hsum : (∑ i : Fin m, boolToRad (σ i)) =
      ((Finset.univ.filter fun i ↦ σ i = true).card : ℝ) -
      ((Finset.univ.filter fun i ↦ ¬ σ i = true).card : ℝ) := by
    simp only [boolToRad, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]; ring
  have hpartR : ((Finset.univ.filter fun i ↦ σ i = true).card : ℝ) +
      ((Finset.univ.filter fun i ↦ ¬ σ i = true).card : ℝ) = (m : ℝ) := by exact_mod_cast hpart
  linarith

private lemma rademacherSum_pair_prob_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b : ℕ} {A : Fin a → Ω → ℝ} {B : Fin b → Ω → ℝ}
    (hA : ∀ i, HasLaw (A i) TauCeti.Probability.rademacherMeasure P)
    (hB : ∀ j, HasLaw (B j) TauCeti.Probability.rademacherMeasure P)
    (hind : iIndepFun (Sum.elim A B) P) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    P.real {ω | (∑ i, A i ω, ∑ j, B j ω) ∈ S} =
      ∑ x ∈ Finset.Iic a, wBinom a x *
        ∑ y ∈ Finset.Iic b, wBinom b y *
          S.indicator (fun _ ↦ (1 : ℝ)) (2 * (x : ℝ) - (a : ℝ), 2 * (y : ℝ) - (b : ℝ)) := by
  classical
  have hlaw_each : ∀ k : Fin a ⊕ Fin b,
      HasLaw (Sum.elim A B k) TauCeti.Probability.rademacherMeasure P :=
    fun k ↦ Sum.casesOn k hA hB
  let ψ : (Fin a ⊕ Fin b → ℝ) → ℝ × ℝ :=
    fun v ↦ (∑ i : Fin a, v (Sum.inl i), ∑ j : Fin b, v (Sum.inr j))
  have hψ : Measurable ψ :=
    Measurable.prodMk
      (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply (Sum.inl i))
      (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply (Sum.inr j))
  have hlaw_pair : HasLaw (fun ω ↦ (∑ i, A i ω, ∑ j, B j ω))
      ((Measure.pi fun _ : Fin a ⊕ Fin b ↦ TauCeti.Probability.rademacherMeasure).map ψ) P :=
    (hasLaw_map hψ.aemeasurable).fun_comp (hind.hasLaw_pi hlaw_each)
  rw [hlaw_pair.measureReal_eq (p := (· ∈ S)) hS]
  let φ : (Fin a → Bool) × (Fin b → Bool) → (Fin a ⊕ Fin b → ℝ) :=
    fun p ↦ Sum.elim (fun i ↦ boolToRad (p.1 i)) (fun j ↦ boolToRad (p.2 j))
  have hφ : Measurable φ := measurable_of_finite _
  have hmap_φ :
      ((fspConfigMeasure (Fin a)).prod (fspConfigMeasure (Fin b))).map φ =
        Measure.pi fun _ : Fin a ⊕ Fin b ↦ TauCeti.Probability.rademacherMeasure := by
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hφ (MeasurableSet.univ_pi hs)]
    have hpre : φ ⁻¹' Set.univ.pi s =
        (Set.univ.pi fun i : Fin a ↦ boolToRad ⁻¹' s (Sum.inl i)) ×ˢ
        (Set.univ.pi fun j : Fin b ↦ boolToRad ⁻¹' s (Sum.inr j)) := by
      ext ⟨σ, τ⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, φ]
      exact ⟨fun h ↦ ⟨fun i ↦ h (Sum.inl i), fun j ↦ h (Sum.inr j)⟩,
        fun ⟨h1, h2⟩ k ↦ Sum.casesOn k h1 h2⟩
    rw [hpre, Measure.prod_prod, fspConfigMeasure_def, fspConfigMeasure_def,
      Measure.pi_pi, Measure.pi_pi, Fintype.prod_sum_type]
    congr 1 <;> refine Finset.prod_congr rfl fun _ _ ↦ ?_ <;>
      rw [← uniformBoolMeasure_map_boolToRad, Measure.map_apply (measurable_of_finite _) (hs _)]
  rw [← hmap_φ, Measure.map_map hψ hφ, Measure.real,
    show {x | x ∈ S} = S by rfl, Measure.map_apply (hψ.comp hφ) hS]
  let F := Finset.univ.filter fun p : (Fin a → Bool) × (Fin b → Bool) ↦ ψ (φ p) ∈ S
  have hfin : ((fspConfigMeasure (Fin a)).prod (fspConfigMeasure (Fin b))) ((ψ ∘ φ) ⁻¹' S) =
      (F.card : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (a + b) := by
    have hset : (ψ ∘ φ) ⁻¹' S = ⋃ p ∈ F, ({p} : Set _) := by ext p; simp [F]
    rw [hset, measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun _ _ ↦ MeasurableSet.singleton _)]
    have hpt : ∀ p ∈ F, ((fspConfigMeasure (Fin a)).prod (fspConfigMeasure (Fin b))) {p} =
        (1 / 2 : ℝ≥0∞) ^ (a + b) := fun p _ ↦ by
      rw [show ({p} : Set _) = {p.1} ×ˢ {p.2} by ext q; simp [Prod.ext_iff],
        Measure.prod_prod, fspConfigMeasure_singleton, fspConfigMeasure_singleton,
        Fintype.card_fin, Fintype.card_fin, ← pow_add]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
  rw [hfin, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow]
  norm_num
  have hF_real : (F.card : ℝ) = ∑ x ∈ Finset.Iic a, (a.choose x : ℝ) *
      ∑ y ∈ Finset.Iic b, (b.choose y : ℝ) *
        S.indicator (fun _ ↦ (1 : ℝ)) (2 * (x : ℝ) - (a : ℝ), 2 * (y : ℝ) - (b : ℝ)) := by
    rw [Finset.card_filter, Nat.cast_sum]
    simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Fintype.sum_prod_type]
    have hpt : ∀ (σ : Fin a → Bool) (τ : Fin b → Bool),
        (if ψ (φ (σ, τ)) ∈ S then (1 : ℝ) else 0) =
        S.indicator (fun _ ↦ (1 : ℝ))
          (2 * ((Finset.univ.filter fun i ↦ σ i = true).card : ℝ) - (a : ℝ),
           2 * ((Finset.univ.filter fun j ↦ τ j = true).card : ℝ) - (b : ℝ)) := fun σ τ ↦ by
      have hψφ : ψ (φ (σ, τ)) =
          (2 * ((Finset.univ.filter fun i ↦ σ i = true).card : ℝ) - (a : ℝ),
           2 * ((Finset.univ.filter fun j ↦ τ j = true).card : ℝ) - (b : ℝ)) := by
        simp only [ψ, φ, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq]
        exact ⟨sum_boolToRad_eq a σ, sum_boolToRad_eq b τ⟩
      rw [hψφ, Set.indicator]
    have hb_sum : ∀ x : ℕ,
        (∑ τ : Fin b → Bool, S.indicator (fun _ ↦ (1 : ℝ))
          (2 * (x : ℝ) - (a : ℝ),
           2 * ((Finset.univ.filter fun j ↦ τ j = true).card : ℝ) - (b : ℝ))) =
        ∑ y ∈ Finset.Iic b, (b.choose y : ℝ) *
          S.indicator (fun _ ↦ (1 : ℝ)) (2 * (x : ℝ) - (a : ℝ), 2 * (y : ℝ) - (b : ℝ)) :=
      fun x ↦ sum_boolFun_countTrue b fun y ↦
        S.indicator (fun _ ↦ (1 : ℝ)) (2 * (x : ℝ) - (a : ℝ), 2 * (y : ℝ) - (b : ℝ))
    simp_rw [hpt, hb_sum]
    exact sum_boolFun_countTrue a fun x ↦ ∑ y ∈ Finset.Iic b, (b.choose y : ℝ) *
      S.indicator (fun _ ↦ (1 : ℝ)) (2 * (x : ℝ) - (a : ℝ), 2 * (y : ℝ) - (b : ℝ))
  rw [hF_real, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [wBinom, pow_add]; ring

private lemma binomial_mid_prob_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Ω → ℕ} (hX : HasLaw X (binomial n ⟨1 / 2, by norm_num, by norm_num⟩) P) :
    P.real {ω | (X ω : ℝ) = (n : ℝ) / 2} = halfBinomMidProb n := by
  have hm : MeasurableSet {k : ℕ | (k : ℝ) = (n : ℝ) / 2} := trivial
  rw [hX.measureReal_eq hm]
  simp only [halfBinomMidProb, wBinom]
  by_cases hE : Even n
  · simp only [hE, ↓reduceIte]
    have hset : {k : ℕ | (k : ℝ) = (n : ℝ) / 2} = {n / 2} := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      obtain ⟨m, rfl⟩ := hE
      constructor
      · intro h
        have hk : k = m := by exact_mod_cast (by push_cast at h; linarith : (k : ℝ) = (m : ℝ))
        omega
      · intro h; subst h; rw [show (m + m) / 2 = m by omega]; push_cast; ring
    rw [hset, binomial_real_singleton]
    dsimp only
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, mul_assoc, ← pow_add,
      show n / 2 + (n - n / 2) = n by omega]
  · simp only [hE, ↓reduceIte]
    have hset : {k : ℕ | (k : ℝ) = (n : ℝ) / 2} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hE ⟨k, by exact_mod_cast (by push_cast; linarith : (n : ℝ) = (k + k : ℕ))⟩
    simp [hset]

private lemma abs_two_mul_sub_eq (n x : ℕ) :
    |2 * (x : ℝ) - (n : ℝ)| = (((2 * (x : ℤ) - (n : ℤ)).natAbs : ℕ) : ℝ) := by
  have : 2 * (x : ℝ) - (n : ℝ) = ((2 * (x : ℤ) - (n : ℤ) : ℤ) : ℝ) := by push_cast; ring
  rw [this, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma rademacher_abs_diff_prob_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b : ℕ} {A : Fin a → Ω → ℝ} {B : Fin b → Ω → ℝ}
    (hA : ∀ i, HasLaw (A i) TauCeti.Probability.rademacherMeasure P)
    (hB : ∀ j, HasLaw (B j) TauCeti.Probability.rademacherMeasure P)
    (hind : iIndepFun (Sum.elim A B) P) (d : ℤ) :
    P.real {ω | |∑ j, B j ω| - |∑ i, A i ω| = (d : ℝ)} = radAbsDiffProb a b d := by
  have hS : MeasurableSet {p : ℝ × ℝ | |p.2| - |p.1| = (d : ℝ)} :=
    (isClosed_eq ((continuous_abs.comp continuous_snd).sub (continuous_abs.comp continuous_fst))
      continuous_const).measurableSet
  rw [show {ω | |∑ j, B j ω| - |∑ i, A i ω| = (d : ℝ)} =
      {ω | (∑ i, A i ω, ∑ j, B j ω) ∈ {p : ℝ × ℝ | |p.2| - |p.1| = (d : ℝ)}} by rfl,
    rademacherSum_pair_prob_eq hA hB hind hS]
  simp only [radAbsDiffProb, Set.indicator, Set.mem_ofPred_eq]
  refine Finset.sum_congr rfl fun x _ ↦ congrArg _ (Finset.sum_congr rfl fun y _ ↦ congrArg _ ?_)
  have hiff : |2 * (y : ℝ) - (b : ℝ)| - |2 * (x : ℝ) - (a : ℝ)| = (d : ℝ) ↔
      ((2 * (y : ℤ) - (b : ℤ)).natAbs : ℤ) - ((2 * (x : ℤ) - (a : ℤ)).natAbs : ℤ) = d := by
    rw [abs_two_mul_sub_eq b y, abs_two_mul_sub_eq a x]; exact_mod_cast Iff.rfl
  simp only [hiff]

private lemma rademacher_abs_lt_prob_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b : ℕ} {A : Fin a → Ω → ℝ} {B : Fin b → Ω → ℝ}
    (hA : ∀ i, HasLaw (A i) TauCeti.Probability.rademacherMeasure P)
    (hB : ∀ j, HasLaw (B j) TauCeti.Probability.rademacherMeasure P)
    (hind : iIndepFun (Sum.elim A B) P) :
    P.real {ω | |∑ i, A i ω| < |∑ j, B j ω|} = radAbsLtProb a b := by
  have hS : MeasurableSet {p : ℝ × ℝ | |p.1| < |p.2|} :=
    (isOpen_lt (continuous_abs.comp continuous_fst)
      (continuous_abs.comp continuous_snd)).measurableSet
  rw [show {ω | |∑ i, A i ω| < |∑ j, B j ω|} =
      {ω | (∑ i, A i ω, ∑ j, B j ω) ∈ {p : ℝ × ℝ | |p.1| < |p.2|}} by rfl,
    rademacherSum_pair_prob_eq hA hB hind hS]
  simp only [radAbsLtProb, Set.indicator, Set.mem_ofPred_eq]
  refine Finset.sum_congr rfl fun x _ ↦ congrArg _ (Finset.sum_congr rfl fun y _ ↦ congrArg _ ?_)
  have hiff : |2 * (x : ℝ) - (a : ℝ)| < |2 * (y : ℝ) - (b : ℝ)| ↔
      (2 * (x : ℤ) - (a : ℤ)).natAbs < (2 * (y : ℤ) - (b : ℤ)).natAbs := by
    rw [abs_two_mul_sub_eq a x, abs_two_mul_sub_eq b y]; exact_mod_cast Iff.rfl
  simp only [hiff]

/-- For independent Rademacher sums of lengths `a ≤ b` and any `k : ℕ`, the event
`|B| - |A| = k` is at least as likely as `|B| - |A| = -k`. -/
theorem rademacher_abs_diff_ge_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b : ℕ} (hab : a ≤ b)
    {A : Fin a → Ω → ℝ} {B : Fin b → Ω → ℝ}
    (hA : ∀ i, HasLaw (A i) TauCeti.Probability.rademacherMeasure P)
    (hB : ∀ j, HasLaw (B j) TauCeti.Probability.rademacherMeasure P)
    (hind : iIndepFun (Sum.elim A B) P) (k : ℕ) :
    P.real {ω | |∑ j, B j ω| - |∑ i, A i ω| = -(k : ℝ)} ≤
      P.real {ω | |∑ j, B j ω| - |∑ i, A i ω| = (k : ℝ)} := by
  have hneg := rademacher_abs_diff_prob_eq hA hB hind (-(k : ℤ))
  have hpos := rademacher_abs_diff_prob_eq hA hB hind (k : ℤ)
  push_cast at hneg hpos; rw [hneg, hpos]; exact radAbsDiffProb_neg_le hab k

/-- For independent Rademacher sums of lengths `a ≤ b`, a longer walk is at least as likely to
finish farther from the origin: `Pr[|B| < |A|] ≤ Pr[|A| < |B|]`. -/
theorem rademacher_abs_lt_ge_abs_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b : ℕ} (hab : a ≤ b)
    {A : Fin a → Ω → ℝ} {B : Fin b → Ω → ℝ}
    (hA : ∀ i, HasLaw (A i) TauCeti.Probability.rademacherMeasure P)
    (hB : ∀ j, HasLaw (B j) TauCeti.Probability.rademacherMeasure P)
    (hind : iIndepFun (Sum.elim A B) P) :
    P.real {ω | |∑ j, B j ω| < |∑ i, A i ω|} ≤
      P.real {ω | |∑ i, A i ω| < |∑ j, B j ω|} := by
  have hind' : iIndepFun (Sum.elim B A) P := by
    have hswap : Function.Injective (Sum.swap : Fin b ⊕ Fin a → Fin a ⊕ Fin b) := by
      rintro (j1 | i1) (j2 | i2) h <;> simp_all
    convert hind.precomp hswap using 1
    funext k; rcases k with j | i <;> rfl
  rw [rademacher_abs_lt_prob_eq hB hA hind', rademacher_abs_lt_prob_eq hA hB hind]
  have hcomm : radAbsLtProb b a =
      ∑ x ∈ Finset.Iic a, wBinom a x * ∑ y ∈ Finset.Iic b, wBinom b y *
        (if (2 * (y : ℤ) - (b : ℤ)).natAbs < (2 * (x : ℤ) - (a : ℤ)).natAbs then 1 else 0) := by
    simp only [radAbsLtProb, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcomm]; exact radAbsLtProb_ge_gt hab

/-- General binomial lower bound on `Pr[|A| < |B|]` for independent Rademacher sums of lengths
`a ≤ b` in terms of `X ~ Bin(a, 1/2)`, `Y ~ Bin(b, 1/2)`, and `Z ~ Bin(a + b, 1/2)`. -/
theorem rademacher_abs_lt_ge_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b : ℕ} (hab : a ≤ b)
    {A : Fin a → Ω → ℝ} {B : Fin b → Ω → ℝ}
    (hA : ∀ i, HasLaw (A i) TauCeti.Probability.rademacherMeasure P)
    (hB : ∀ j, HasLaw (B j) TauCeti.Probability.rademacherMeasure P)
    (hind : iIndepFun (Sum.elim A B) P)
    {X Y Z : Ω → ℕ}
    (hX : HasLaw X (binomial a ⟨1 / 2, by norm_num, by norm_num⟩) P)
    (hY : HasLaw Y (binomial b ⟨1 / 2, by norm_num, by norm_num⟩) P)
    (hZ : HasLaw Z (binomial (a + b) ⟨1 / 2, by norm_num, by norm_num⟩) P) :
    1 / 2 - P.real {ω | (Z ω : ℝ) = ((a + b : ℕ) : ℝ) / 2} +
      P.real {ω | (X ω : ℝ) = (a : ℝ) / 2} * P.real {ω | (Y ω : ℝ) = (b : ℝ) / 2} / 2 ≤
      P.real {ω | |∑ i, A i ω| < |∑ j, B j ω|} := by
  rw [binomial_mid_prob_eq hX, binomial_mid_prob_eq hY, binomial_mid_prob_eq hZ,
    rademacher_abs_lt_prob_eq hA hB hind]
  exact radAbsLtProb_ge_halfBinomMidProb hab

/-- For equal walk lengths `0` or `1`, the event `|A| < |B|` has probability `0`. -/
theorem rademacher_abs_lt_eq_zero_of_eq_zero_or_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {a b : ℕ}
    (h : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1))
    {A : Fin a → Ω → ℝ} {B : Fin b → Ω → ℝ}
    (hA : ∀ i, HasLaw (A i) TauCeti.Probability.rademacherMeasure P)
    (hB : ∀ j, HasLaw (B j) TauCeti.Probability.rademacherMeasure P)
    (hind : iIndepFun (Sum.elim A B) P) :
    P.real {ω | |∑ i, A i ω| < |∑ j, B j ω|} = 0 := by
  rw [rademacher_abs_lt_prob_eq hA hB hind]; exact radAbsLtProb_eq_zero_of_eq_zero_or_one h

/-- For independent Rademacher sums of lengths `a ≤ b` outside the degenerate pairs `(0, 0)` and
`(1, 1)`, `Pr[|A| < |B|] ≥ 3 / 16`. -/
theorem rademacher_abs_lt_ge_three_sixteenths {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {a b : ℕ} (hab : a ≤ b)
    (h0 : ¬(a = 0 ∧ b = 0)) (h1 : ¬(a = 1 ∧ b = 1))
    {A : Fin a → Ω → ℝ} {B : Fin b → Ω → ℝ}
    (hA : ∀ i, HasLaw (A i) TauCeti.Probability.rademacherMeasure P)
    (hB : ∀ j, HasLaw (B j) TauCeti.Probability.rademacherMeasure P)
    (hind : iIndepFun (Sum.elim A B) P) :
    3 / 16 ≤ P.real {ω | |∑ i, A i ω| < |∑ j, B j ω|} := by
  rw [rademacher_abs_lt_prob_eq hA hB hind]; exact radAbsLtProb_ge_three_sixteenths hab h0 h1

/-- Tightness of the `3 / 16` bound at walk lengths `a = 3` and `b = 3`. -/
theorem rademacher_abs_lt_three_three_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {A : Fin 3 → Ω → ℝ} {B : Fin 3 → Ω → ℝ}
    (hA : ∀ i, HasLaw (A i) TauCeti.Probability.rademacherMeasure P)
    (hB : ∀ j, HasLaw (B j) TauCeti.Probability.rademacherMeasure P)
    (hind : iIndepFun (Sum.elim A B) P) :
    P.real {ω | |∑ i, A i ω| < |∑ j, B j ω|} = 3 / 16 := by
  rw [rademacher_abs_lt_prob_eq hA hB hind]; exact radAbsLtProb_three_three

end RademacherProbabilistic

/-! ### Part C: Bridge to Graph Decisiveness -/

section GraphDecisivenessBridge

private lemma weighted_chebyshev_monotone {ι : Type*} (s : Finset ι) [LinearOrder ι]
    (w f g : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hf : Monotone f) (hg : Monotone g) :
    (∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i) ≤ ∑ i ∈ s, w i * (f i * g i) := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * (f i - f j) * (g i - g j) := by
    refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ?_
    have hprod : 0 ≤ (f i - f j) * (g i - g j) := by
      rcases le_total i j with hij | hji
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf hij)) (sub_nonpos.mpr (hg hij))
      · exact mul_nonneg (sub_nonneg.mpr (hf hji)) (sub_nonneg.mpr (hg hji))
    rw [show w i * w j * (f i - f j) * (g i - g j) =
        (w i * w j) * ((f i - f j) * (g i - g j)) by ring]
    exact mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) hprod
  have hexpand :
      (∑ i ∈ s, ∑ j ∈ s, w i * w j * (f i - f j) * (g i - g j)) =
        2 * (∑ i ∈ s, w i * (f i * g i)) -
          2 * ((∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i)) := by
    have hpt : ∀ i j, w i * w j * (f i - f j) * (g i - g j) =
        w i * (f i * g i) * w j + w i * (w j * (f j * g j)) -
          (w i * f i) * (w j * g j) - (w i * g i) * (w j * f j) := fun _ _ ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hsum, mul_one, one_mul]; ring
  linarith

private lemma sum_radAbsMass_lt (m r : ℕ) :
    (∑ s ∈ Finset.Iic m, if s < r then radAbsMass m s else 0) =
      ∑ x ∈ Finset.Iic m, wBinom m x * (if (2 * (x : ℤ) - (m : ℤ)).natAbs < r then 1 else 0) := by
  rw [← sum_radAbsMass_mul m (fun s ↦ if s < r then (1 : ℝ) else 0)]
  exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> simp

private lemma radAbsLtProb_eq_sum_radAbsMass (a b : ℕ) :
    radAbsLtProb a b =
      ∑ r ∈ Finset.Iic b, radAbsMass b r *
        (∑ s ∈ Finset.Iic a, if s < r then radAbsMass a s else 0) := by
  rw [sum_radAbsMass_mul]
  simp_rw [sum_radAbsMass_lt]
  simp only [radAbsLtProb, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma setDecisiveness_eq_of_equiv {V : Type*} (σ : V → Bool) (S : Finset V)
    (e : S ≃ Fin S.card) :
    setDecisiveness σ S =
      (2 * ((Finset.univ.filter fun i : Fin S.card ↦ σ (e.symm i).1 = true).card : ℤ) -
        (S.card : ℤ)).natAbs := by
  rw [setDecisiveness_def, typeBalance_eq_sub_card]
  have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := fun w ↦ σ w = true)
  rw [show S.filter (fun w ↦ σ w = false) = S.filter (fun w ↦ ¬ σ w = true) by ext w; simp]
  have hbij : (S.filter fun w ↦ σ w = true).card =
      (Finset.univ.filter fun i : Fin S.card ↦ σ (e.symm i).1 = true).card := by
    refine Finset.card_bij (fun w hw ↦ e ⟨w, (Finset.mem_filter.mp hw).1⟩) ?_ ?_ ?_
    · intro w hw; rw [Finset.mem_filter] at hw ⊢; simp [hw.2]
    · intro w1 _ w2 _ h; exact congrArg Subtype.val (e.injective h)
    · intro i hi; rw [Finset.mem_filter] at hi
      exact ⟨(e.symm i).1, Finset.mem_filter.mpr ⟨(e.symm i).2, hi.2⟩, by simp⟩
  rw [hbij]; congr 1; omega

/-- If the common neighborhood of `u` and `v` has cardinality at least `2` and is at least as large
as both exclusive neighborhoods, then `decisiveEvent G u v` occurs with probability at least
`(3 / 16) ^ 2`. -/
theorem decisive_prob_ge_of_large_commonNeighbor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (h1 : exclNeighborCard G u v ≤ commonNeighborCard G u v)
    (h2 : exclNeighborCard G v u ≤ commonNeighborCard G u v)
    (hgt : 1 < commonNeighborCard G u v) :
    (3 / 16 : ℝ) ^ 2 ≤ (fspMeasure V).real (decisiveEvent G u v) := by
  classical
  let S0 : Finset V := commonNeighborFinset G u v
  let S1 : Finset V := exclNeighborFinset G u v
  let S2 : Finset V := exclNeighborFinset G v u
  let S3 : Finset V := Finset.univ \ (S0 ∪ S1 ∪ S2)
  have hd01 : Disjoint S0 S1 := disjoint_commonNeighborFinset_exclNeighborFinset G u v
  have hd12 : Disjoint S1 S2 := disjoint_exclNeighborFinset_comm G u v
  have hd02 : Disjoint S0 S2 := by
    change Disjoint (commonNeighborFinset G u v) (exclNeighborFinset G v u)
    rw [commonNeighborFinset_comm G u v]
    exact disjoint_commonNeighborFinset_exclNeighborFinset G v u
  let b : ℕ := S0.card
  let a1 : ℕ := S1.card
  let a2 : ℕ := S2.card
  have hb_eq : b = commonNeighborCard G u v := by rw [commonNeighborCard_def]
  have ha1_eq : a1 = exclNeighborCard G u v := by rw [exclNeighborCard_def]
  have ha2_eq : a2 = exclNeighborCard G v u := by rw [exclNeighborCard_def]
  let E : Set (V → Bool) :=
    {σ | setDecisiveness σ S1 < setDecisiveness σ S0 ∧
         setDecisiveness σ S2 < setDecisiveness σ S0}
  have hprod : (fspMeasure V).real (decisiveEvent G u v) = (fspConfigMeasure V).real E := by
    have hset : decisiveEvent G u v = E ×ˢ Set.univ := by
      ext ⟨σ, τ⟩
      simp [mem_decisiveEvent_iff, commonDecisiveness_def, exclDecisiveness_def, E, S0, S1, S2]
    rw [Measure.real, Measure.real, hset, fspMeasure_def, Measure.prod_prod, measure_univ, mul_one]
  rw [hprod]
  let e0 : S0 ≃ Fin b := S0.equivFin
  let e1 : S1 ≃ Fin a1 := S1.equivFin
  let e2 : S2 ≃ Fin a2 := S2.equivFin
  let toPart : (V → Bool) → (Fin b → Bool) × (Fin a1 → Bool) × (Fin a2 → Bool) × (S3 → Bool) :=
    fun σ ↦ (fun i ↦ σ (e0.symm i).1, fun j ↦ σ (e1.symm j).1,
             fun k ↦ σ (e2.symm k).1, fun w ↦ σ w.1)
  have hbij : Function.Bijective toPart := by
    constructor
    · intro σ1 σ2 h
      ext w
      by_cases hw0 : w ∈ S0
      · simpa [toPart] using congrFun (congrArg Prod.fst h) (e0 ⟨w, hw0⟩)
      · by_cases hw1 : w ∈ S1
        · simpa [toPart] using congrFun (congrArg (fun p ↦ p.2.1) h) (e1 ⟨w, hw1⟩)
        · by_cases hw2 : w ∈ S2
          · simpa [toPart] using congrFun (congrArg (fun p ↦ p.2.2.1) h) (e2 ⟨w, hw2⟩)
          · exact congrFun (congrArg (fun p ↦ p.2.2.2) h) ⟨w, by simp [S3, hw0, hw1, hw2]⟩
    · rintro ⟨σ0, σ1, σ2, σ3⟩
      refine ⟨fun w ↦
        if hw0 : w ∈ S0 then σ0 (e0 ⟨w, hw0⟩)
        else if hw1 : w ∈ S1 then σ1 (e1 ⟨w, hw1⟩)
        else if hw2 : w ∈ S2 then σ2 (e2 ⟨w, hw2⟩)
        else if hw3 : w ∈ S3 then σ3 ⟨w, hw3⟩ else false, ?_⟩
      refine Prod.ext (by ext i; simp [toPart, (e0.symm i).2])
        (Prod.ext (by ext j; simp [toPart, Finset.disjoint_right.mp hd01 (e1.symm j).2,
          (e1.symm j).2])
        (Prod.ext (by ext k; simp [toPart, Finset.disjoint_right.mp hd02 (e2.symm k).2,
          Finset.disjoint_right.mp hd12 (e2.symm k).2, (e2.symm k).2])
        (by ext ⟨w, hw3⟩
            have hnot : w ∉ S0 ∧ w ∉ S1 ∧ w ∉ S2 := by
              simp only [S3, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
                not_or] at hw3
              exact ⟨hw3.1.1, hw3.1.2, hw3.2⟩
            simp [toPart, hnot.1, hnot.2.1, hnot.2.2, hw3])))
  have hcardV : Fintype.card V = b + a1 + a2 + S3.card := by
    have hu : (S0 ∪ S1 ∪ S2) ∪ S3 = Finset.univ := by
      ext w; simp only [S3, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    have hcard := congrArg Finset.card hu
    rw [Finset.card_union_of_disjoint disjoint_sdiff_self_right,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
      Finset.card_union_of_disjoint hd01, Finset.card_univ] at hcard
    exact hcard.symm
  let c0 : (Fin b → Bool) → ℕ := fun σ ↦ (Finset.univ.filter fun i ↦ σ i = true).card
  let c1 : (Fin a1 → Bool) → ℕ := fun σ ↦ (Finset.univ.filter fun j ↦ σ j = true).card
  let c2 : (Fin a2 → Bool) → ℕ := fun σ ↦ (Finset.univ.filter fun k ↦ σ k = true).card
  let Q := Finset.univ.filter fun q :
      (Fin b → Bool) × (Fin a1 → Bool) × (Fin a2 → Bool) × (S3 → Bool) ↦
    (2 * (c1 q.2.1 : ℤ) - (a1 : ℤ)).natAbs < (2 * (c0 q.1 : ℤ) - (b : ℤ)).natAbs ∧
    (2 * (c2 q.2.2.1 : ℤ) - (a2 : ℤ)).natAbs < (2 * (c0 q.1 : ℤ) - (b : ℤ)).natAbs
  have hmeas_E : (fspConfigMeasure V).real E = (Q.card : ℝ) * (1 / 2 : ℝ) ^ Fintype.card V := by
    have hmem : ∀ σ, σ ∈ E ↔ toPart σ ∈ Q := fun σ ↦ by
      simp only [E, Q, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and,
        setDecisiveness_eq_of_equiv σ S0 e0, setDecisiveness_eq_of_equiv σ S1 e1,
        setDecisiveness_eq_of_equiv σ S2 e2, toPart, c0, c1, c2]; rfl
    have hbij_card : (Finset.univ.filter fun σ : V → Bool ↦ σ ∈ E).card = Q.card :=
      Finset.card_bij (fun σ _ ↦ toPart σ)
        (fun σ hσ ↦ (hmem σ).mp (Finset.mem_filter.mp hσ).2)
        (fun _ _ _ _ h ↦ hbij.1 h)
        (fun q hq ↦ let ⟨σ, hσ⟩ := hbij.2 q
          ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem σ).mpr (hσ ▸ hq)⟩, hσ⟩)
    have hset : E = ⋃ σ ∈ Finset.univ.filter (fun σ : V → Bool ↦ σ ∈ E), ({σ} : Set _) := by
      ext σ; simp
    rw [Measure.real, hset, measure_biUnion_finset
      (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy) (fun _ _ ↦ MeasurableSet.singleton _)]
    simp only [fspConfigMeasure_singleton, Finset.sum_const, nsmul_eq_mul, hbij_card,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow]
    norm_num
  have hQ_real : (Q.card : ℝ) =
      (∑ y ∈ Finset.Iic b, (b.choose y : ℝ) *
        ((∑ x1 ∈ Finset.Iic a1, (a1.choose x1 : ℝ) *
          (if (2 * (x1 : ℤ) - (a1 : ℤ)).natAbs < (2 * (y : ℤ) - (b : ℤ)).natAbs then 1 else 0)) *
         (∑ x2 ∈ Finset.Iic a2, (a2.choose x2 : ℝ) *
          (if (2 * (x2 : ℤ) - (a2 : ℤ)).natAbs < (2 * (y : ℤ) - (b : ℤ)).natAbs then 1 else 0)))) *
        (2 : ℝ) ^ S3.card := by
    rw [Finset.card_filter, Nat.cast_sum]
    simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Fintype.sum_prod_type]
    have hconst : ∀ (σ0 : Fin b → Bool) (σ1 : Fin a1 → Bool) (σ2 : Fin a2 → Bool),
        (∑ _σ3 : S3 → Bool,
          if (2 * (c1 σ1 : ℤ) - (a1 : ℤ)).natAbs < (2 * (c0 σ0 : ℤ) - (b : ℤ)).natAbs ∧
             (2 * (c2 σ2 : ℤ) - (a2 : ℤ)).natAbs < (2 * (c0 σ0 : ℤ) - (b : ℤ)).natAbs then (1 : ℝ)
          else 0) =
        ((if (2 * (c1 σ1 : ℤ) - (a1 : ℤ)).natAbs < (2 * (c0 σ0 : ℤ) - (b : ℤ)).natAbs then (1 : ℝ)
          else 0) *
         (if (2 * (c2 σ2 : ℤ) - (a2 : ℤ)).natAbs < (2 * (c0 σ0 : ℤ) - (b : ℤ)).natAbs then 1
          else 0)) * (2 : ℝ) ^ S3.card := fun σ0 σ1 σ2 ↦ by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
        nsmul_eq_mul, mul_comm, Nat.cast_pow, Nat.cast_ofNat]
      congr 1; split_ifs <;> first | tauto | norm_num
    have hsum_ind : ∀ (m r : ℕ),
        (∑ σ : Fin m → Bool,
          if (2 * ((Finset.univ.filter fun i ↦ σ i = true).card : ℤ) - (m : ℤ)).natAbs < r
          then (1 : ℝ) else 0) =
        ∑ x ∈ Finset.Iic m, (m.choose x : ℝ) *
          (if (2 * (x : ℤ) - (m : ℤ)).natAbs < r then 1 else 0) :=
      fun m r ↦ sum_boolFun_countTrue m fun x ↦
        if (2 * (x : ℤ) - (m : ℤ)).natAbs < r then 1 else 0
    simp_rw [hconst, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    congr 1
    dsimp only [c0, c1, c2]
    simp_rw [hsum_ind]
    exact sum_boolFun_countTrue b fun y ↦
      (∑ x1 ∈ Finset.Iic a1, (a1.choose x1 : ℝ) *
        (if (2 * (x1 : ℤ) - (a1 : ℤ)).natAbs < (2 * (y : ℤ) - (b : ℤ)).natAbs then 1 else 0)) *
      (∑ x2 ∈ Finset.Iic a2, (a2.choose x2 : ℝ) *
        (if (2 * (x2 : ℤ) - (a2 : ℤ)).natAbs < (2 * (y : ℤ) - (b : ℤ)).natAbs then 1 else 0))
  let f1 : ℕ → ℝ := fun r ↦ ∑ s ∈ Finset.Iic a1, if s < r then radAbsMass a1 s else 0
  let f2 : ℕ → ℝ := fun r ↦ ∑ s ∈ Finset.Iic a2, if s < r then radAbsMass a2 s else 0
  have hE_eq : (fspConfigMeasure V).real E =
      ∑ r ∈ Finset.Iic b, radAbsMass b r * (f1 r * f2 r) := by
    rw [hmeas_E, hQ_real, hcardV, pow_add, pow_add, pow_add, mul_assoc]
    have hcancel : (2 : ℝ) ^ S3.card * ((1 / 2 : ℝ) ^ b * (1 / 2 : ℝ) ^ a1 * (1 / 2 : ℝ) ^ a2 *
        (1 / 2 : ℝ) ^ S3.card) = (1 / 2 : ℝ) ^ b * (1 / 2 : ℝ) ^ a1 * (1 / 2 : ℝ) ^ a2 := by
      have h1 : (2 : ℝ) ^ S3.card * (1 / 2 : ℝ) ^ S3.card = 1 := by rw [← mul_pow]; norm_num
      linear_combination ((1 / 2 : ℝ) ^ b * (1 / 2 : ℝ) ^ a1 * (1 / 2 : ℝ) ^ a2) * h1
    have hscale : ∀ (m r : ℕ),
        (∑ x ∈ Finset.Iic m, wBinom m x *
          (if (2 * (x : ℤ) - (m : ℤ)).natAbs < r then 1 else 0)) =
        (∑ x ∈ Finset.Iic m, (m.choose x : ℝ) *
          (if (2 * (x : ℤ) - (m : ℤ)).natAbs < r then 1 else 0)) * (1 / 2 : ℝ) ^ m := fun m r ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by rw [wBinom]; ring
    rw [hcancel, sum_radAbsMass_mul, Finset.sum_mul]
    simp_rw [f1, f2, sum_radAbsMass_lt, hscale, wBinom]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hE_eq]
  have hf_mono : ∀ (m : ℕ), Monotone (fun r ↦ ∑ s ∈ Finset.Iic m, if s < r then radAbsMass m s
      else 0) := fun m r1 r2 hr ↦ Finset.sum_le_sum fun s _ ↦ by
    by_cases h : s < r1
    · simp only [h, lt_of_lt_of_le h hr, ↓reduceIte, le_rfl]
    · simp only [h, ↓reduceIte]; split_ifs <;> [exact radAbsMass_nonneg m s; exact le_rfl]
  have hcheb := weighted_chebyshev_monotone (Finset.Iic b) (radAbsMass b) f1 f2
    (fun r _ ↦ radAbsMass_nonneg b r) (sum_radAbsMass b) (hf_mono a1) (hf_mono a2)
  have h1_lt : 3 / 16 ≤ ∑ r ∈ Finset.Iic b, radAbsMass b r * f1 r := by
    rw [← radAbsLtProb_eq_sum_radAbsMass]; exact radAbsLtProb_ge_three_sixteenths (by omega)
      (by omega) (by omega)
  have h2_lt : 3 / 16 ≤ ∑ r ∈ Finset.Iic b, radAbsMass b r * f2 r := by
    rw [← radAbsLtProb_eq_sum_radAbsMass]; exact radAbsLtProb_ge_three_sixteenths (by omega)
      (by omega) (by omega)
  exact le_trans (by rw [sq]; exact mul_le_mul h1_lt h2_lt (by norm_num) (by linarith)) hcheb

end GraphDecisivenessBridge

end Papers.arxiv_2102_09856
