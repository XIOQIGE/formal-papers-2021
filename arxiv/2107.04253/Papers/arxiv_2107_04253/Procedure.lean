module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jurgen Aliaj, Michael Molloy, "Adaptable
   and conflict colouring multigraphs with no cycles of length three or four", arXiv:2107.04253
   (v1), https://arxiv.org/abs/2107.04253, DOI: https://doi.org/10.1002/jgt.22956. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.LovaszLocalLemma
public import Papers.arxiv_2107_04253.ConflictConcentration

import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Inductive Preservation of Property `P(i)` Along the Wasteful Colouring Procedure

Formalizes Lemma 3.11 (``) for Aliaj and Molloy (`arXiv:2107.04253v1`),
combining Lemma 3.9 (`expectationlem`), Lemma 3.10 (`concentrationlem`), two-hop neighborhood
support localization, and the symmetric Lovász Local Lemma (`4 p d ≤ 1`) to prove that Property
`P(i)` propagates with positive probability across all valid iterations up to `iAst`.

## Main declarations

- **Sequence & truncation bounds**: `LSeq_le_L₀_of_thresh_le`, `truncSize_add_one_le_of_LSeq_le_L₀`.
- **Single-step LLL propagation**: `step_satisfiesPropertyP_prob_pos`.
- **Multi-step Lemma 3.11 (``)**: `propertyPProbFrom`,
  `propertyPProbFrom_pos`, `exists_partialConflictColoring_satisfiesPropertyP`.

## Source correspondence

- `arXiv:2107.04253v1`, ``: `step_satisfiesPropertyP_prob_pos`,
  `propertyPProbFrom`, `propertyPProbFrom_pos`, `exists_partialConflictColoring_satisfiesPropertyP`.

## Source notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2107_04253

open Set Finset Graph MeasureTheory ProbabilityTheory
open scoped Graph ENNReal

section Procedure

variable {α β : Type*} {G : Graph α β}

private lemma log_nat_pos_proc {Δ : ℕ} (hΔ : 2 ≤ Δ) : 0 < Real.log (Δ : ℝ) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < Δ))

private lemma keepSeq_le_one_of_thresh_le {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ}
    (hΔ : deltaThreshold ε < Δ) (hL : thresh ε Δ ≤ LSeq ε Δ i) (hT : 0 ≤ TSeq ε Δ i) :
    keepSeq ε Δ i ≤ 1 := by
  have h2 := two_le_of_deltaThreshold_lt hε hΔ
  have hLpos : 0 < LSeq ε Δ i := lt_of_lt_of_le (thresh_pos ε h2) hL
  have hv := keepStep_valid_of_thresh_le hε hΔ hL
  rw [keepSeq_eq_of_nonneg ε Δ i (by linarith [hv.2])]
  have hnn : 0 ≤ constK ε * (1 + ε * Real.exp (-ε) / 30) /
      (LSeq ε Δ i * Real.log (Δ : ℝ)) := by
    have := (constK_pos hε).le
    have := mul_nonneg hε.le (Real.exp_pos (-ε)).le
    have := (log_nat_pos_proc h2).le
    positivity
  exact Real.rpow_le_one (by linarith [hv.2]) (by linarith) hT

private lemma two_thousand_lt_of_deltaThreshold_lt {ε : ℝ} (hε : 0 < ε) {Δ : ℕ}
    (hΔ : deltaThreshold ε < Δ) : 2000 < Δ := by
  have hth := one_thousand_le_thresh_of_deltaThreshold_lt hε hΔ
  have hthL := (thresh_lt_L₀_and_T₀_of_deltaThreshold_lt hε hΔ).1
  have hL0_lt : L₀ ε Δ < (Δ : ℝ) / 2 := by
    rw [L₀_def]; linarith [(deltaThreshold_procedure_bounds hε hΔ).1]
  have hR : (2000 : ℝ) < (Δ : ℝ) := by linarith
  exact_mod_cast hR

/-- Along any prefix of iterations staying above `thresh ε Δ`, `LSeq ε Δ i ≤ L₀ ε Δ`. -/
theorem LSeq_le_L₀_of_thresh_le {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ} (hΔ : deltaThreshold ε < Δ)
    (h : ∀ j < i, thresh ε Δ ≤ LSeq ε Δ j ∧ thresh ε Δ ≤ TSeq ε Δ j) :
    LSeq ε Δ i ≤ L₀ ε Δ := by
  induction i with
  | zero => rw [LSeq_zero]
  | succ m ih =>
    have hm := h m (Nat.lt_succ_self m)
    have h2 := two_le_of_deltaThreshold_lt hε hΔ
    have hLpos : 0 < LSeq ε Δ m := lt_of_lt_of_le (thresh_pos ε h2) hm.1
    have hTpos : 0 < TSeq ε Δ m := lt_of_lt_of_le (thresh_pos ε h2) hm.2
    have hk1 := keepSeq_le_one_of_thresh_le hε hΔ hm.1 hTpos.le
    rw [LSeq_succ_eq_of_nonneg hLpos.le]
    have hmul := mul_le_of_le_one_right hLpos.le hk1
    have hrp := Real.rpow_nonneg hLpos.le (1 - beta ε / 2)
    have him := ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    linarith

/-- Under `LSeq ε Δ i ≤ L₀ ε Δ` above `deltaThreshold ε`, `1 + truncSize ε Δ i ≤ Δ`. -/
theorem truncSize_add_one_le_of_LSeq_le_L₀ {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ}
    (hΔ : deltaThreshold ε < Δ) (hL_le : LSeq ε Δ i ≤ L₀ ε Δ) :
    1 + truncSize ε Δ i ≤ Δ := by
  have h2000 := two_thousand_lt_of_deltaThreshold_lt hε hΔ
  have hL0_lt : L₀ ε Δ < (Δ : ℝ) / 2 := by
    rw [L₀_def]; linarith [(deltaThreshold_procedure_bounds hε hΔ).1]
  rw [truncSize_def]
  rcases le_or_gt (LSeq ε Δ i) 0 with hle0 | hgt0
  · rw [Nat.ceil_eq_zero.mpr hle0]
    have hmax : max 1 0 = 1 := rfl
    rw [hmax]; omega
  · rw [max_eq_right (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hgt0).ne')]
    have hceil_lt : (Nat.ceil (LSeq ε Δ i) : ℝ) < LSeq ε Δ i + 1 := Nat.ceil_lt_add_one hgt0.le
    have hltR : ((1 + Nat.ceil (LSeq ε Δ i) : ℕ) : ℝ) < (Δ : ℝ) := by
      have h8 : (8 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (by omega : 8 ≤ Δ)
      push_cast; linarith
    exact (by exact_mod_cast hltR.le : 1 + Nat.ceil (LSeq ε Δ i) ≤ Δ)

private noncomputable def ball2 (G : Graph α β) [Finite V(G)] [DecidableEq V(G)]
    (v : V(G)) : Finset V(G) :=
  insert v (neighborFinset G v ∪ (neighborFinset G v).biUnion (neighborFinset G))

private lemma mem_ball2_iff [Finite V(G)] [DecidableEq V(G)] {v x : V(G)} :
    x ∈ ball2 G v ↔ x = v ∨ G.Adj v.1 x.1 ∨ ∃ u : V(G), G.Adj v.1 u.1 ∧ G.Adj u.1 x.1 := by
  simp only [ball2, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, mem_neighborFinset]

private lemma mem_ball2_self [Finite V(G)] [DecidableEq V(G)] (v : V(G)) : v ∈ ball2 G v :=
  mem_ball2_iff.mpr (.inl rfl)

private lemma mem_ball2_of_adj [Finite V(G)] [DecidableEq V(G)] {v u : V(G)}
    (h : G.Adj v.1 u.1) : u ∈ ball2 G v :=
  mem_ball2_iff.mpr (.inr (.inl h))

private lemma mem_ball2_of_adj_adj [Finite V(G)] [DecidableEq V(G)] {v u w : V(G)}
    (h₁ : G.Adj v.1 u.1) (h₂ : G.Adj u.1 w.1) : w ∈ ball2 G v :=
  mem_ball2_iff.mpr (.inr (.inr ⟨u, h₁, h₂⟩))

private lemma mem_ball2_comm [Finite V(G)] [DecidableEq V(G)] {v x : V(G)} :
    x ∈ ball2 G v ↔ v ∈ ball2 G x := by
  simp only [mem_ball2_iff, eq_comm (a := x) (b := v), G.adj_comm]
  constructor
  · rintro (rfl | h | ⟨u, h1, h2⟩)
    · exact .inl rfl
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨u, h2, h1⟩)
  · rintro (rfl | h | ⟨u, h1, h2⟩)
    · exact .inl rfl
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨u, h2, h1⟩)

private lemma card_ball2_le [G.Loopless] [Finite V(G)] [Finite E(G)] [DecidableEq V(G)] {Δ : ℕ}
    (h2 : 2 ≤ Δ) (hdeg : G.maxDegree ≤ Δ) (v : V(G)) : (ball2 G v).card ≤ 2 * Δ ^ 2 := by
  have hv_le : (neighborFinset G v).card ≤ Δ := (card_neighborFinset_le_maxDegree v).trans hdeg
  have hbi_le : ((neighborFinset G v).biUnion (neighborFinset G)).card ≤ Δ * Δ := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_sum fun u _ ↦ (card_neighborFinset_le_maxDegree u).trans hdeg).trans ?_
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right Δ hv_le
  have h1 : (ball2 G v).card ≤ 1 + ((neighborFinset G v).card +
      ((neighborFinset G v).biUnion (neighborFinset G)).card) := by
    have hins := Finset.card_insert_le v
      (neighborFinset G v ∪ (neighborFinset G v).biUnion (neighborFinset G))
    have hun := Finset.card_union_le (neighborFinset G v)
      ((neighborFinset G v).biUnion (neighborFinset G))
    dsimp only [ball2]
    omega
  calc (ball2 G v).card
      ≤ 1 + ((neighborFinset G v).card +
          ((neighborFinset G v).biUnion (neighborFinset G)).card) := h1
    _ ≤ 1 + (Δ + Δ * Δ) := by omega
    _ ≤ 2 * Δ ^ 2 := by nlinarith

private noncomputable def suppTrials (G : Graph α β) [Finite V(G)] [DecidableEq V(G)]
    (m : ℕ) (v : V(G)) : Finset (TrialIdx V(G) m) :=
  (ball2 G v).image Sum.inl ∪
    (ball2 G v).biUnion fun u ↦ (Finset.univ : Finset (Fin m)).image fun k ↦ Sum.inr (u, k)

private lemma inl_mem_suppTrials [Finite V(G)] [DecidableEq V(G)] {m : ℕ} {v u : V(G)}
    (hu : u ∈ ball2 G v) : (Sum.inl u : TrialIdx V(G) m) ∈ suppTrials G m v :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)

private lemma inr_mem_suppTrials [Finite V(G)] [DecidableEq V(G)] {m : ℕ} {v u : V(G)}
    (hu : u ∈ ball2 G v) (k : Fin m) : (Sum.inr (u, k) : TrialIdx V(G) m) ∈ suppTrials G m v :=
  Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)

private lemma mem_ball2_biUnion_of_not_disjoint_suppTrials [Finite V(G)] [DecidableEq V(G)]
    {m : ℕ} {v₁ v₂ : V(G)}
    (hnd : ¬ Disjoint (suppTrials G m v₁ : Set (TrialIdx V(G) m))
      (suppTrials G m v₂ : Set (TrialIdx V(G) m))) :
    v₂ ∈ (ball2 G v₁).biUnion (ball2 G) := by
  obtain ⟨idx, h1, h2⟩ := Set.not_disjoint_iff.mp hnd
  simp only [Finset.mem_coe, suppTrials, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
    Finset.mem_univ, true_and] at h1 h2
  rcases h1 with ⟨x, hx1, rfl⟩ | ⟨x, hx1, k, rfl⟩ <;>
    rcases h2 with ⟨y, hy2, heq⟩ | ⟨y, hy2, k', heq⟩
  · rcases Sum.inl.inj heq with rfl
    exact Finset.mem_biUnion.mpr ⟨y, hx1, mem_ball2_comm.mp hy2⟩
  · cases heq
  · cases heq
  · obtain ⟨rfl, _⟩ := Prod.mk.inj (Sum.inr.inj heq)
    exact Finset.mem_biUnion.mpr ⟨y, hx1, mem_ball2_comm.mp hy2⟩

private def badEvent [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (e : V(G) × Option (Fin (truncSize ε Δ i))) :
    Set (∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx) :=
  match e with
  | (v, none) =>
    {ω | S.color v = none ∧ (((nextState ε Δ i S o τ ω).lists v).card : ℝ) < LSeq ε Δ (i + 1)}
  | (v, some k) =>
    {ω | S.color v = none ∧
      TSeq ε Δ (i + 1) < (tPrimeTotal ε Δ i S o τ ω v (slotColor ε Δ i S v k) : ℝ)}

private lemma badEvent_measurableSet_blockSigma [Finite V(G)] [DecidableEq V(G)] (ε : ℝ) (Δ i : ℕ)
    (S : PartialListColoring V(G)) (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (e : V(G) × Option (Fin (truncSize ε Δ i))) :
    MeasurableSet[TauCeti.Probability.blockSigma (fun idx ω ↦ ω idx)
      (suppTrials G (truncSize ε Δ i) e.1 : Set _)] (badEvent ε Δ i S o τ e) := by
  rcases e with ⟨v, opt⟩
  refine measurableSet_blockSigma_of_finset_congr ε Δ i
      (suppTrials G (truncSize ε Δ i) v) (badEvent ε Δ i S o τ (v, opt)) fun ω₁ ω₂ h ↦ ?_
  cases opt with
  | none =>
    have hu : ∀ u ∈ uncolNeighbors G S v, ω₁ (.inl u) = ω₂ (.inl u) := fun u hu ↦
      h (.inl u) (inl_mem_suppTrials (mem_ball2_of_adj (mem_uncolNeighbors.mp hu).1))
    have hk : ∀ k : Fin (truncSize ε Δ i), ω₁ (.inr (v, k)) = ω₂ (.inr (v, k)) := fun k ↦
      h (.inr (v, k)) (inr_mem_suppTrials (mem_ball2_self v) k)
    have hL_eq := nextLists_congr ε Δ i S o τ hu hk
    dsimp [badEvent]
    rw [hL_eq]
  | some k =>
    have hu_inl : ∀ u ∈ uncolNeighbors G S v, ω₁ (.inl u) = ω₂ (.inl u) := fun u hu ↦
      h (.inl u) (inl_mem_suppTrials (mem_ball2_of_adj (mem_uncolNeighbors.mp hu).1))
    have hu_inr : ∀ u ∈ uncolNeighbors G S v,
        ∀ k' : Fin (truncSize ε Δ i), ω₁ (.inr (u, k')) = ω₂ (.inr (u, k')) := fun u hu k' ↦
      h (.inr (u, k')) (inr_mem_suppTrials (mem_ball2_of_adj (mem_uncolNeighbors.mp hu).1) k')
    have hw_inl : ∀ u ∈ uncolNeighbors G S v,
        ∀ w ∈ uncolNeighbors G S u, ω₁ (.inl w) = ω₂ (.inl w) := fun u hu w hw ↦
      h (.inl w) (inl_mem_suppTrials
        (mem_ball2_of_adj_adj (mem_uncolNeighbors.mp hu).1 (mem_uncolNeighbors.mp hw).1))
    have ht_eq := tPrimeTotal_congr ε Δ i S o τ (c := slotColor ε Δ i S v k) hu_inl hu_inr hw_inl
    dsimp [badEvent]
    rw [ht_eq]

private lemma badEvent_measureReal_le [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hcyc : G.NoCycleOfLengthThreeOrFour) {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ}
    (hΔ : deltaThreshold ε < Δ) {o : G.Orientation} {τ : E(G) → ℕ × ℕ}
    (hD : (o.conflictDegree τ : ℝ) ≤ dBound ε Δ) {S : PartialListColoring V(G)}
    (hP : SatisfiesPropertyP ε Δ i o τ S) (hL : thresh ε Δ ≤ LSeq ε Δ i)
    (hT : thresh ε Δ ≤ TSeq ε Δ i) (e : V(G) × Option (Fin (truncSize ε Δ i))) :
    (stepMeasure ε Δ i S o τ).real (badEvent ε Δ i S o τ e) ≤
      (Δ : ℝ) ^ (-Real.log (Δ : ℝ)) := by
  have h2 := two_le_of_deltaThreshold_lt hε hΔ
  have hΔp : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hLpos : 0 < LSeq ε Δ i := lt_of_lt_of_le (thresh_pos ε h2) hL
  have hTpos : 0 < TSeq ε Δ i := lt_of_lt_of_le (thresh_pos ε h2) hT
  rcases e with ⟨v, opt⟩
  by_cases hv : S.color v = none
  · cases opt with
    | none =>
      have hexp := integral_card_nextLists hε hΔ hD hP hL hv
      have hsub : badEvent ε Δ i S o τ (v, none) ⊆ {ω | LSeq ε Δ i ^ (1 - beta ε / 2) <
          |(((nextState ε Δ i S o τ ω).lists v).card : ℝ) -
            ∫ ω', (((nextState ε Δ i S o τ ω').lists v).card : ℝ)
              ∂(stepMeasure ε Δ i S o τ)|} := by
        intro ω hω
        dsimp [badEvent] at hω
        rw [Set.mem_ofPred_eq]
        rw [LSeq_succ_eq_of_nonneg hLpos.le] at hω
        rw [nextState_lists, hexp, abs_sub_comm]
        exact lt_of_lt_of_le (by linarith [hω.2]) (le_abs_self _)
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans
        (measureReal_abs_card_nextLists_sub_gt_le hε hΔ hD hP hL hv).le
    | some k =>
      have hcv := truncSize_le_card_lists_of_propertyP hP hLpos hv
      have hc := slotColor_mem_lists ε Δ i S hv hcv k
      have hexp := integral_tPrimeTotal_le hε hΔ hD hP hL hT hv hc
      have hKlog := constK_div_log_le_of_deltaThreshold_lt hε hΔ
      have hk1 := keepSeq_le_one_of_thresh_le hε hΔ hL hTpos.le
      have hk0 := keepSeq_nonneg ε Δ i
      have hKlog_nn : 0 ≤ constK ε / Real.log (Δ : ℝ) :=
        div_nonneg (constK_pos hε).le (log_nat_pos_proc h2).le
      have hKlog_prod : constK ε / Real.log (Δ : ℝ) * keepSeq ε Δ i ≤ 1 / 10 :=
        (mul_le_mul_of_nonneg_right hKlog hk0).trans (by linarith)
      have hfac_nn : 0 ≤ (1 - constK ε / Real.log (Δ : ℝ) * keepSeq ε Δ i) * keepSeq ε Δ i :=
        mul_nonneg (by linarith) hk0
      have ht_le_T : (tTotal S o τ v (slotColor ε Δ i S v k) : ℝ) ≤ TSeq ε Δ i := hP.tTotal_le hv hc
      have hT34 := (thresh_downstream_bounds hε hΔ hT).2.2.1
      have hsub : badEvent ε Δ i S o τ (v, some k) ⊆ {ω |
          (1 / 2 : ℝ) * TSeq ε Δ i ^ (1 - beta ε / 2) <
            |(tPrimeTotal ε Δ i S o τ ω v (slotColor ε Δ i S v k) : ℝ) -
              ∫ ω', (tPrimeTotal ε Δ i S o τ ω' v (slotColor ε Δ i S v k) : ℝ)
                ∂(stepMeasure ε Δ i S o τ)|} := by
        intro ω hω
        dsimp [badEvent] at hω
        rw [Set.mem_ofPred_eq]
        rw [TSeq_succ_eq_of_nonneg hTpos.le] at hω
        have hmul : (tTotal S o τ v (slotColor ε Δ i S v k) : ℝ) *
              (1 - constK ε / Real.log (Δ : ℝ) * keepSeq ε Δ i) * keepSeq ε Δ i ≤
            TSeq ε Δ i * (1 - constK ε / Real.log (Δ : ℝ) * keepSeq ε Δ i) * keepSeq ε Δ i := by
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_right ht_le_T hfac_nn
        have hE_ub : ∫ ω', (tPrimeTotal ε Δ i S o τ ω' v (slotColor ε Δ i S v k) : ℝ)
              ∂(stepMeasure ε Δ i S o τ) ≤
            TSeq ε Δ i * (1 - constK ε / Real.log (Δ : ℝ) * keepSeq ε Δ i) * keepSeq ε Δ i +
              (1 / 2 : ℝ) * TSeq ε Δ i ^ (1 - beta ε / 2) := by
          linarith
        exact lt_of_lt_of_le (by linarith [hω.2]) (le_abs_self _)
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans
        (measureReal_abs_tPrimeTotal_sub_gt_le hcyc hε hΔ hD hP hL hT hv hc).le
  · have hemp : badEvent ε Δ i S o τ (v, opt) = ∅ := by
      ext ω; cases opt <;> simp [badEvent, hv]
    rw [hemp, measureReal_empty]
    exact Real.rpow_nonneg hΔp.le _

/-- Single-step Lovász Local Lemma propagation of Property `P(i)` to `P(i + 1)`: when
`S` satisfies `P(i)` and `thresh ε Δ ≤ LSeq ε Δ i, TSeq ε Δ i` with `LSeq ε Δ i ≤ L₀ ε Δ`,
`nextState ε Δ i S o τ ω` satisfies `P(i + 1)` with strictly positive probability. -/
theorem step_satisfiesPropertyP_prob_pos [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hcyc : G.NoCycleOfLengthThreeOrFour) {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ}
    (hΔ : deltaThreshold ε < Δ) (hdeg : G.maxDegree ≤ Δ)
    {o : G.Orientation} {τ : E(G) → ℕ × ℕ} (hD : (o.conflictDegree τ : ℝ) ≤ dBound ε Δ)
    {S : PartialListColoring V(G)} (hP : SatisfiesPropertyP ε Δ i o τ S)
    (hL : thresh ε Δ ≤ LSeq ε Δ i) (hT : thresh ε Δ ≤ TSeq ε Δ i)
    (hL_ub : LSeq ε Δ i ≤ L₀ ε Δ) :
    0 < (stepMeasure ε Δ i S o τ).real
      {ω | SatisfiesPropertyP ε Δ (i + 1) o τ (nextState ε Δ i S o τ ω)} := by
  classical
  let μ := stepMeasure ε Δ i S o τ
  have _ := isProbabilityMeasure_stepMeasure ε Δ i S o τ
  let _ : Fintype V(G) := Fintype.ofFinite _
  let D : Digraph (V(G) × Option (Fin (truncSize ε Δ i))) :=
    ⟨fun e₁ e₂ ↦ ¬ Disjoint
      (suppTrials G (truncSize ε Δ i) e₁.1 : Set (TrialIdx V(G) (truncSize ε Δ i)))
      (suppTrials G (truncSize ε Δ i) e₂.1 : Set (TrialIdx V(G) (truncSize ε Δ i)))⟩
  have hD_ev : IsEventDependencyDigraph D (badEvent ε Δ i S o τ) μ :=
    isEventDependencyDigraph_of_blockSigma (fun idx ↦ measurable_pi_apply idx)
      (stepMeasure_iIndepFun_eval ε Δ i S o τ)
      (fun e ↦ (suppTrials G (truncSize ε Δ i) e.1 : Set _))
      (fun e ↦ badEvent_measurableSet_blockSigma ε Δ i S o τ e) fun _ _ _ hnd ↦ hnd
  let m := truncSize ε Δ i
  have h2 := two_le_of_deltaThreshold_lt hε hΔ
  have h2000 := two_thousand_lt_of_deltaThreshold_lt hε hΔ
  have hm1_le : 1 + m ≤ Δ := truncSize_add_one_le_of_LSeq_le_L₀ hε hΔ hL_ub
  have hd_pos : 1 ≤ Δ ^ 6 := one_le_pow₀ (by omega)
  have hdeg_D : ∀ e ∈ (Finset.univ : Finset (V(G) × Option (Fin m))),
      (D.outNeighborFinsetIn Finset.univ e).card ≤ Δ ^ 6 := by
    intro e _
    let B2 := (ball2 G e.1).biUnion (ball2 G)
    have hsub : D.outNeighborFinsetIn Finset.univ e ⊆
        B2 ×ˢ (Finset.univ : Finset (Option (Fin m))) := by
      intro e' he'
      rw [Digraph.mem_outNeighborFinsetIn] at he'
      exact Finset.mem_product.mpr ⟨mem_ball2_biUnion_of_not_disjoint_suppTrials he'.2.2,
        Finset.mem_univ _⟩
    have hB2_card : B2.card ≤ 4 * Δ ^ 4 := by
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_sum fun u _ ↦ card_ball2_le h2 hdeg u).trans ?_
      rw [Finset.sum_const, smul_eq_mul]
      exact (Nat.mul_le_mul_right _ (card_ball2_le h2 hdeg e.1)).trans_eq (by ring)
    have hopt_card : (Finset.univ : Finset (Option (Fin m))).card = 1 + m := by
      rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]; omega
    calc (D.outNeighborFinsetIn Finset.univ e).card
        ≤ (B2 ×ˢ (Finset.univ : Finset (Option (Fin m)))).card := Finset.card_le_card hsub
      _ = B2.card * (1 + m) := by rw [Finset.card_product, hopt_card]
      _ ≤ (4 * Δ ^ 4) * Δ := Nat.mul_le_mul hB2_card hm1_le
      _ ≤ Δ ^ 6 := by nlinarith [show 4 ≤ Δ by omega]
  have hcrit : 4 * (Δ : ℝ) ^ (-Real.log (Δ : ℝ)) * ((Δ ^ 6 : ℕ) : ℝ) ≤ 1 := by
    have hb := (deltaThreshold_procedure_bounds hε hΔ).2
    push_cast at hb ⊢
    linarith
  have hpos_lll : 0 < μ.real (⋂ e ∈ (Finset.univ : Finset (V(G) × Option (Fin m))),
      (badEvent ε Δ i S o τ e)ᶜ) :=
    symmetric_lovasz_local_lemma_four_mul_pos hD_ev hd_pos
      (fun e _ ↦ badEvent_measureReal_le hcyc hε hΔ hD hP hL hT e) hdeg_D hcrit
  have hLpos : 0 < LSeq ε Δ i := lt_of_lt_of_le (thresh_pos ε h2) hL
  have hsub_P : (⋂ e ∈ (Finset.univ : Finset (V(G) × Option (Fin m))),
        (badEvent ε Δ i S o τ e)ᶜ) ⊆
      {ω | SatisfiesPropertyP ε Δ (i + 1) o τ (nextState ε Δ i S o τ ω)} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, satisfiesPropertyP_iff]
    intro v hv_next
    have hv_S : S.color v = none := color_eq_none_of_nextColor_eq_none hv_next
    have hnone := Set.mem_iInter₂.mp hω (v, none) (Finset.mem_univ _)
    have hL_ge : LSeq ε Δ (i + 1) ≤ (((nextState ε Δ i S o τ ω).lists v).card : ℝ) := by
      by_contra hlt; push Not at hlt
      exact hnone ⟨hv_S, hlt⟩
    refine ⟨hL_ge, fun c hc ↦ ?_⟩
    have hcv := truncSize_le_card_lists_of_propertyP hP hLpos hv_S
    have hc_trunc : c ∈ truncLists ε Δ i S v :=
      nextLists_subset_truncLists ε Δ i S o τ ω v hc
    rw [← image_univ_slotColor ε Δ i S hv_S hcv, Finset.mem_image] at hc_trunc
    obtain ⟨k, _, rfl⟩ := hc_trunc
    have hsome := Set.mem_iInter₂.mp hω (v, some k) (Finset.mem_univ _)
    have ht_le : (tPrimeTotal ε Δ i S o τ ω v (slotColor ε Δ i S v k) : ℝ) ≤
        TSeq ε Δ (i + 1) := by
      by_contra hlt; push Not at hlt
      exact hsome ⟨hv_S, hlt⟩
    have htot_le : (tTotal (nextState ε Δ i S o τ ω) o τ v (slotColor ε Δ i S v k) : ℝ) ≤
        (tPrimeTotal ε Δ i S o τ ω v (slotColor ε Δ i S v k) : ℝ) := by
      exact_mod_cast tTotal_nextState_le_tPrimeTotal ε Δ i S o τ ω v (slotColor ε Δ i S v k)
    exact htot_le.trans ht_le
  exact hpos_lll.trans_le (measureReal_mono hsub_P (measure_ne_top μ _))

/-- Multi-step trajectory probability that Property `P` persists for `n` additional steps
starting from step `k` and state `S`. -/
def propertyPProbFrom [Finite V(G)] (ε : ℝ) (Δ : ℕ) (o : G.Orientation) (τ : E(G) → ℕ × ℕ) :
    ℕ → ℕ → PartialListColoring V(G) → ℝ
  | 0, k, S => @ite ℝ (SatisfiesPropertyP ε Δ k o τ S) (Classical.propDecidable _) 1 0
  | n + 1, k, S =>
    @ite ℝ (SatisfiesPropertyP ε Δ k o τ S) (Classical.propDecidable _)
      (∫ ω, propertyPProbFrom ε Δ o τ n (k + 1) (nextState ε Δ k S o τ ω)
        ∂(stepMeasure ε Δ k S o τ))
      0

/-- Nonnegativity of `propertyPProbFrom ε Δ o τ n k S`. -/
lemma propertyPProbFrom_nonneg [Finite V(G)] (ε : ℝ) (Δ : ℕ) (o : G.Orientation)
    (τ : E(G) → ℕ × ℕ) (n k : ℕ) (S : PartialListColoring V(G)) :
    0 ≤ propertyPProbFrom ε Δ o τ n k S := by
  induction n generalizing k S with
  | zero => dsimp [propertyPProbFrom]; split_ifs <;> norm_num
  | succ n ih =>
    dsimp [propertyPProbFrom]; split_ifs
    · exact integral_nonneg fun ω ↦ ih (k + 1) (nextState ε Δ k S o τ ω)
    · exact le_rfl

private lemma integral_pos_of_pos_on_measureReal_pos {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Finite Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} {A : Set Ω} (hf_nn : ∀ ω, 0 ≤ f ω) (hA : 0 < μ.real A)
    (hf_pos : ∀ ω ∈ A, 0 < f ω) : 0 < ∫ ω, f ω ∂μ := by
  by_contra hle; push Not at hle
  have h0 : ∫ ω, f ω ∂μ = 0 := le_antisymm hle (integral_nonneg hf_nn)
  have hae : f =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hf_nn .of_finite).mp h0
  have hsub : A ⊆ {ω | f ω ≠ (0 : Ω → ℝ) ω} := fun ω hω ↦ (hf_pos ω hω).ne'
  have hreal : μ.real A ≤ 0 := by
    refine (measureReal_mono hsub (measure_ne_top μ _)).trans_eq ?_
    rw [Measure.real_def, ae_iff.mp hae, ENNReal.toReal_zero]
  linarith

private lemma propertyPProbFrom_pos_aux [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hcyc : G.NoCycleOfLengthThreeOrFour) {ε : ℝ} (hε : 0 < ε) {Δ : ℕ}
    (hΔ : deltaThreshold ε < Δ) (hdeg : G.maxDegree ≤ Δ) {o : G.Orientation}
    {τ : E(G) → ℕ × ℕ} (hD : (o.conflictDegree τ : ℝ) ≤ dBound ε Δ) :
    ∀ n k : ℕ, (∀ j < k + n, thresh ε Δ ≤ LSeq ε Δ j ∧ thresh ε Δ ≤ TSeq ε Δ j) →
      ∀ S : PartialListColoring V(G), SatisfiesPropertyP ε Δ k o τ S →
        0 < propertyPProbFrom ε Δ o τ n k S
  | 0, k, _, S, hP => by
    dsimp [propertyPProbFrom]
    rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (h hP).elim]
    norm_num
  | n + 1, k, h, S, hP => by
    dsimp [propertyPProbFrom]
    rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (h hP).elim]
    have hL_ub : LSeq ε Δ k ≤ L₀ ε Δ :=
      LSeq_le_L₀_of_thresh_le hε hΔ fun j hj ↦ h j (by omega)
    have hk := h k (by omega)
    have hstep := step_satisfiesPropertyP_prob_pos hcyc hε hΔ hdeg hD hP hk.1 hk.2 hL_ub
    exact integral_pos_of_pos_on_measureReal_pos
      (fun ω ↦ propertyPProbFrom_nonneg ε Δ o τ n (k + 1) (nextState ε Δ k S o τ ω))
      hstep fun ω hω ↦ propertyPProbFrom_pos_aux hcyc hε hΔ hdeg hD n (k + 1)
        (fun j hj ↦ h j (by omega)) (nextState ε Δ k S o τ ω) hω

/-- Under the initial list-size lower bound, Property `P` persists with positive probability for
every iteration `i` whose predecessors satisfy `thresh ε Δ ≤ LSeq ε Δ j, TSeq ε Δ j` and
`(1 / 8) * LSeq ε Δ j ≤ TSeq ε Δ j`. -/
theorem propertyPProbFrom_pos [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hcyc : G.NoCycleOfLengthThreeOrFour) {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ}
    (hΔ : deltaThreshold ε < Δ) (hdeg : G.maxDegree ≤ Δ)
    {o : G.Orientation} {τ : E(G) → ℕ × ℕ} (hD : (o.conflictDegree τ : ℝ) ≤ dBound ε Δ)
    (Linit : V(G) → Finset ℕ)
    (hLinit : ∀ v : V(G),
      (2 * Real.sqrt 2 + ε) * Real.sqrt ((Δ : ℝ) / Real.log (Δ : ℝ)) ≤ ((Linit v).card : ℝ))
    (h : ∀ j < i, thresh ε Δ ≤ LSeq ε Δ j ∧ thresh ε Δ ≤ TSeq ε Δ j ∧
      (1 / 8 : ℝ) * LSeq ε Δ j ≤ TSeq ε Δ j) :
    0 < propertyPProbFrom ε Δ o τ i 0 (modifiedState ε Δ o τ Linit) :=
  propertyPProbFrom_pos_aux hcyc hε hΔ hdeg hD i 0
    (fun j hj ↦ ⟨(h j (by omega)).1, (h j (by omega)).2.1⟩) (modifiedState ε Δ o τ Linit)
    (satisfiesPropertyP_zero_modifiedState hε (two_le_of_deltaThreshold_lt hε hΔ) hdeg
      o τ Linit hLinit)

/-- Deterministic partial conflict coloring witness at iteration `i` satisfying Property `P(i)`. -/
theorem exists_partialConflictColoring_satisfiesPropertyP [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hcyc : G.NoCycleOfLengthThreeOrFour) {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ}
    (hΔ : deltaThreshold ε < Δ) (hdeg : G.maxDegree ≤ Δ)
    {o : G.Orientation} {τ : E(G) → ℕ × ℕ} (hD : (o.conflictDegree τ : ℝ) ≤ dBound ε Δ)
    (Linit : V(G) → Finset ℕ)
    (hLinit : ∀ v : V(G),
      (2 * Real.sqrt 2 + ε) * Real.sqrt ((Δ : ℝ) / Real.log (Δ : ℝ)) ≤ ((Linit v).card : ℝ))
    (h : ∀ j < i, thresh ε Δ ≤ LSeq ε Δ j ∧ thresh ε Δ ≤ TSeq ε Δ j ∧
      (1 / 8 : ℝ) * LSeq ε Δ j ≤ TSeq ε Δ j) :
    ∃ S : PartialListColoring V(G),
      IsPartialConflictColoring o τ Linit S ∧ SatisfiesPropertyP ε Δ i o τ S := by
  have h2 := two_le_of_deltaThreshold_lt hε hΔ
  have hall : ∀ m : ℕ, (∀ j < m, thresh ε Δ ≤ LSeq ε Δ j ∧ thresh ε Δ ≤ TSeq ε Δ j) →
      ∃ S : PartialListColoring V(G),
        IsPartialConflictColoring o τ Linit S ∧ SatisfiesPropertyP ε Δ m o τ S := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨modifiedState ε Δ o τ Linit,
        isPartialConflictColoring_modifiedState ε Δ o τ Linit,
        satisfiesPropertyP_zero_modifiedState hε h2 hdeg o τ Linit hLinit⟩
    | succ k ih =>
      obtain ⟨S, hSc, hSP⟩ := ih fun j hj ↦ hm j (Nat.lt_succ_of_lt hj)
      have hk := hm k (Nat.lt_succ_self k)
      have hL_ub := LSeq_le_L₀_of_thresh_le hε hΔ fun j hj ↦ hm j (Nat.lt_succ_of_lt hj)
      have hpos := step_satisfiesPropertyP_prob_pos hcyc hε hΔ hdeg hD hSP hk.1 hk.2 hL_ub
      have hne : {ω | SatisfiesPropertyP ε Δ (k + 1) o τ (nextState ε Δ k S o τ ω)}.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty.mp hempty, measureReal_empty] at hpos
        exact lt_irrefl 0 hpos
      obtain ⟨ω, hω⟩ := hne
      have hLpos : 0 < LSeq ε Δ k := lt_of_lt_of_le (thresh_pos ε h2) hk.1
      exact ⟨nextState ε Δ k S o τ ω,
        isPartialConflictColoring_nextState hSc
          (fun _ hv ↦ truncSize_le_card_lists_of_propertyP hSP hLpos hv) ω, hω⟩
  exact hall i fun j hj ↦ ⟨(h j hj).1, (h j hj).2.1⟩

end Procedure

end Papers.arxiv_2107_04253
