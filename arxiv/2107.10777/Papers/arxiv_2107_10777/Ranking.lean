module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay V. Vazirani, "Towards a Practical,
   Budget-Oblivious Algorithm for the Adwords Problem under Small Bids", arXiv:2107.10777,
   https://arxiv.org/abs/2107.10777, DOI: https://doi.org/10.1007/s00453-026-01369-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10777.RankingThreshold

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Online Bipartite Matching: Competitive Ratio of RANKING and KVV Optimality

Formalization of the edge expectation bound, the main
$(1 - 1/e)$ competitive-ratio theorem for RANKING (`\label{thm.ranking}`,
including `SimpleGraph.Subgraph.IsPerfectMatching` bridges), the Karp–Vazirani–Vazirani online
optimality upper bound (`Online.tex`, line 6) proving under standard Lean axioms that no causal
randomized online OBM algorithm exceeds $1 - 1/e + o(1)$, and a `Fin 3` Z-graph witness:

## Main declarations

- `obm_edge_integral_ge`, `rankingEconRun_matching_lower_bound`,
  `rankingPermRun_matching_lower_bound`, `rankingEconRun_perfectMatching_lower_bound`,
  `rankingPermRun_perfectMatching_lower_bound`, `rankingEconRun_isPerfectMatching_lower_bound`,
  `rankingPermRun_isPerfectMatching_lower_bound`, `rankingEconRun_competitiveRatio_ge`,
  `rankingPermRun_competitiveRatio_ge`.
- `obmCompetitiveRatio_le_harmonic`, `obmCompetitiveRatio_eventually_le_one_sub_inv_exp`.
- `obmZGraphEdges`, `obmZGraphEdges_hasPerfectMatching`, `obmZGraphEdges_unique_perfectMatching`,
  `rankingPermRun_obmZGraphEdges_bad_card`, `rankingPermRun_obmZGraphEdges_good_card`,
  `obmZGraphEdges_rankingEcon_lower_bound`, `obmZGraphEdges_rankingPerm_lower_bound`.

## Source correspondence

- `\label{lem.edge}`, `\label{fig.Revenue}` (`Online.tex`, lines 185–224; `Revenue.pdf`):
  `obm_edge_integral_ge`.
- `\label{thm.ranking}`, `\label{rem.not-perfect}` (`Online.tex`, lines 227–242):
  `rankingEconRun_matching_lower_bound`, `rankingPermRun_matching_lower_bound`,
  `rankingEconRun_perfectMatching_lower_bound`, `rankingPermRun_perfectMatching_lower_bound`,
  `rankingEconRun_isPerfectMatching_lower_bound`, `rankingPermRun_isPerfectMatching_lower_bound`,
  `rankingEconRun_competitiveRatio_ge`, `rankingPermRun_competitiveRatio_ge`.
- `\label{sec.bipartite}` (`Online.tex`, line 6, citing Karp–Vazirani–Vazirani):
  `obmCompetitiveRatio_le_harmonic`, `obmCompetitiveRatio_eventually_le_one_sub_inv_exp`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_10777

open MeasureTheory ProbabilityTheory Set Finset

/-! ### Edge Integral Lower Bound and Main Theorem -/

section MainTheorems

variable {B S : Type*} [Fintype B] [Fintype S]

/-- Crucial edge bound: for `(i, j) ∈ E`, the expected
sum `obmUtility tie w E ρ i + obmRevenue tie w E ρ j` is at least `1 - (Real.exp 1)⁻¹`. -/
theorem obm_edge_integral_ge (tie : S → ℕ) {E : Set (B × S)} {i : B} {j : S}
    (hij : (i, j) ∈ E) (ρ : Fin (Fintype.card B) ≃ B) :
    1 - (Real.exp 1)⁻¹ ≤
      ∫ w, (obmUtility tie w E ρ i + obmRevenue tie w E ρ j) ∂rankMeasure S := by
  classical
  have hUint := obmUtility_integrable tie E ρ i; have hRint := obmRevenue_integrable tie E ρ j
  have hTint := obmThreshold_integrable tie j E ρ i; rw [integral_add hUint hRint]
  have hU_ge_T : ∫ w, obmThreshold tie j w E ρ i ∂rankMeasure S ≤
      ∫ w, obmUtility tie w E ρ i ∂rankMeasure S := integral_mono_ae hTint hUint <| by
    filter_upwards [ae_rankMeasure_injective, ae_rankMeasure_mem_Ioc] with w hw_inj hw_ioc
    exact obmThreshold_le_obmUtility tie j hw_inj (fun k ↦ Set.Ioc_subset_Icc_self (hw_ioc k))
      E ρ i
  have hT_const : ∀ (wRest : {k : S // k ≠ j} → ℝ) (x : ℝ),
      obmThreshold tie j (mergeRankCoord j x wRest) E ρ i =
        obmThreshold tie j (mergeRankCoord j 1 wRest) E ρ i := fun _ _ ↦
    obmThreshold_eq_of_forall_ne tie j (fun k hk ↦ by
      rw [mergeRankCoord_of_ne hk, mergeRankCoord_of_ne hk]) E ρ i
  have hsplit : ∀ {f : (S → ℝ) → ℝ}, Integrable f (rankMeasure S) →
      Integrable (fun p : ℝ × ({k : S // k ≠ j} → ℝ) ↦ f (mergeRankCoord j p.1 p.2))
        ((TauCeti.Probability.uniformMeasure 0 1).prod (rankMeasure {k : S // k ≠ j})) := fun hf ↦
    (((measurePreserving_splitRankCoord j).symm.integrable_comp_emb
      (splitRankCoordEquiv j).symm.measurableEmbedding).mpr hf).congr
      (Filter.Eventually.of_forall fun p ↦ by
        dsimp only [Function.comp_apply]; rw [← Prod.eta p, splitRankCoordEquiv_symm_apply])
  have hR_split := integral_rankMeasure_split j hRint
  have hT_split : ∫ w, obmThreshold tie j w E ρ i ∂rankMeasure S =
      ∫ wRest, obmThreshold tie j (mergeRankCoord j 1 wRest) E ρ i
        ∂rankMeasure {k : S // k ≠ j} := by
    rw [integral_rankMeasure_split j hTint]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp_rw [hT_const]; simp)
  have hprod_R := hsplit hRint
  have hR_inner_int : Integrable (fun wRest : {k : S // k ≠ j} → ℝ ↦
      ∫ x in (0 : ℝ)..1, obmRevenue tie (mergeRankCoord j x wRest) E ρ j)
      (rankMeasure {k : S // k ≠ j}) := hprod_R.integral_prod_right.congr
    (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only
      rw [TauCeti.Probability.integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul])
  have hT_rest_int : Integrable (fun wRest : {k : S // k ≠ j} → ℝ ↦
      obmThreshold tie j (mergeRankCoord j 1 wRest) E ρ i)
      (rankMeasure {k : S // k ≠ j}) := (hsplit hTint).integral_prod_right.congr
    (Filter.Eventually.of_forall fun _ ↦ by dsimp only; simp_rw [hT_const]; simp)
  have hsub_int : Integrable (fun wRest : {k : S // k ≠ j} → ℝ ↦
      1 - (Real.exp 1)⁻¹ - obmThreshold tie j (mergeRankCoord j 1 wRest) E ρ i)
      (rankMeasure {k : S // k ≠ j}) := (integrable_const _).sub hT_rest_int
  have hinner_bound : ∀ᵐ wRest ∂rankMeasure {k : S // k ≠ j},
      1 - (Real.exp 1)⁻¹ - obmThreshold tie j (mergeRankCoord j 1 wRest) E ρ i ≤
        ∫ x in (0 : ℝ)..1, obmRevenue tie (mergeRankCoord j x wRest) E ρ j := by
    filter_upwards [ae_rankMeasure_mem_Ioc, ae_rankMeasure_injective, hprod_R.prod_left_ae]
      with wRest hw_ioc hw_inj hx_int
    let z : ℝ := obmThreshold tie j (mergeRankCoord j 1 wRest) E ρ i
    have hz_mem : z ∈ Set.Icc (0 : ℝ) (1 - (Real.exp 1)⁻¹) := obmThreshold_mem_Icc tie j
      (fun k hk ↦ by
        rw [mergeRankCoord_of_ne hk]; exact Set.Ioc_subset_Icc_self (hw_ioc ⟨k, hk⟩)) E ρ i
    let t : ℝ := 1 + Real.log (1 - z)
    have h1mz_pos : 0 < 1 - z := by have := inv_pos.mpr (Real.exp_pos 1); linarith [hz_mem.2]
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by
        have : -1 ≤ Real.log (1 - z) := by
          rw [← Real.log_exp (-1), Real.exp_neg]
          exact Real.log_le_log (inv_pos.mpr (Real.exp_pos 1)) (by linarith [hz_mem.2])
        linarith, by
        have : Real.log (1 - z) ≤ 0 :=
          Real.log_one ▸ Real.log_le_log h1mz_pos (by linarith [hz_mem.1])
        linarith⟩
    have hexp_t : Real.exp (t - 1) = 1 - z := by
      rw [show t - 1 = Real.log (1 - z) by dsimp [t]; ring, Real.exp_log h1mz_pos]
    have hLHS_int : Integrable (fun x : ℝ ↦ if x < t then Real.exp (x - 1) else 0)
        (TauCeti.Probability.uniformMeasure 0 1) := by
      refine Integrable.of_bound ((Real.continuous_exp.comp
        (continuous_id.sub continuous_const)).measurable.ite measurableSet_Iio
        measurable_const).aestronglyMeasurable 1 ?_
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
      split_ifs <;> [simp [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, hx.2];
        simp]
    have hmono_ae : ∀ᵐ x ∂TauCeti.Probability.uniformMeasure 0 1,
        (if x < t then Real.exp (x - 1) else 0) ≤
          obmRevenue tie (mergeRankCoord j x wRest) E ρ j := by
      filter_upwards [ae_uniformMeasure_mul_one_sub_exp_ne (Q := Unit) (A := S) j
        (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_lt_one) wRest] with x hx_ne
      split_ifs with hx_lt
      · have hmerge_inj : Function.Injective (mergeRankCoord j x wRest) := by
          intro a b hab; by_cases ha : a = j <;> by_cases hb : b = j
          · exact ha.trans hb.symm
          · rw [ha, mergeRankCoord_self, mergeRankCoord_of_ne hb] at hab
            exact absurd (by simp [hab]) (hx_ne () ⟨b, hb⟩)
          · rw [hb, mergeRankCoord_self, mergeRankCoord_of_ne ha] at hab
            exact absurd (by simp [hab]) (hx_ne () ⟨a, ha⟩)
          · rw [mergeRankCoord_of_ne ha, mergeRankCoord_of_ne hb] at hab
            exact congrArg Subtype.val (hw_inj hab)
        have hp_lt : rankPrice (mergeRankCoord j x wRest) j <
            1 - obmThreshold tie j (mergeRankCoord j x wRest) E ρ i := by
          rw [hT_const wRest x, rankPrice_def, mergeRankCoord_self]
          exact (Real.exp_lt_exp.mpr (by linarith)).trans_eq hexp_t
        rw [(obmRevenue_eq_rankPrice_of_rankPrice_lt tie hij hmerge_inj ρ hp_lt).2,
          rankPrice_def, mergeRankCoord_self]
      · exact obmRevenue_nonneg tie (mergeRankCoord j x wRest) E ρ j
    have hint_le := integral_mono_ae hLHS_int hx_int hmono_ae
    rw [TauCeti.Probability.integral_uniformMeasure zero_le_one,
      TauCeti.Probability.integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul,
      integral_exp_sub_one_indicator_Iio ht_mem, hexp_t] at hint_le
    dsimp [z] at hint_le; linarith
  have houter := integral_mono_ae hsub_int hR_inner_int hinner_bound
  rw [integral_sub (integrable_const _) hT_rest_int, integral_const, probReal_univ, one_smul,
    ← hR_split, ← hT_split] at houter; linarith

/-- Generalized lower bound for economic RANKING. -/
theorem rankingEconRun_matching_lower_bound (tie : S → ℕ) {E : Set (B × S)}
    {P : Finset (B × S)} (hP : IsBipartiteMatching E P) (ρ : Fin (Fintype.card B) ≃ B) :
    (P.card : ℝ) * (1 - (Real.exp 1)⁻¹) ≤
      ∫ w, ((rankingEconRun tie w E ρ).card : ℝ) ∂rankMeasure S := by
  classical
  obtain ⟨hPE, hP1, hP2⟩ := isBipartiteMatching_iff.mp hP
  have hsum : (P.card : ℝ) * (1 - (Real.exp 1)⁻¹) ≤
      ∑ e ∈ P, (∫ w, obmUtility tie w E ρ e.1 ∂rankMeasure S +
        ∫ w, obmRevenue tie w E ρ e.2 ∂rankMeasure S) := calc
    (P.card : ℝ) * (1 - (Real.exp 1)⁻¹) = ∑ _e ∈ P, (1 - (Real.exp 1)⁻¹) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ e ∈ P, ∫ w, (obmUtility tie w E ρ e.1 + obmRevenue tie w E ρ e.2) ∂rankMeasure S :=
        Finset.sum_le_sum fun e he ↦ obm_edge_integral_ge tie (hPE e he) ρ
    _ = _ := Finset.sum_congr rfl fun e _ ↦
        integral_add (obmUtility_integrable tie E ρ e.1) (obmRevenue_integrable tie E ρ e.2)
  have hU : (∑ e ∈ P, ∫ w, obmUtility tie w E ρ e.1 ∂rankMeasure S) ≤
      ∑ i : B, ∫ w, obmUtility tie w E ρ i ∂rankMeasure S := by
    rw [← Finset.sum_image (f := fun i : B ↦ ∫ w, obmUtility tie w E ρ i ∂rankMeasure S) hP1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ ↦ obmUtility_integral_nonneg tie E ρ i
  have hR : (∑ e ∈ P, ∫ w, obmRevenue tie w E ρ e.2 ∂rankMeasure S) ≤
      ∑ j : S, ∫ w, obmRevenue tie w E ρ j ∂rankMeasure S := by
    rw [← Finset.sum_image (f := fun j : S ↦ ∫ w, obmRevenue tie w E ρ j ∂rankMeasure S) hP2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun j _ _ ↦ obmRevenue_integral_nonneg tie E ρ j
  rw [Finset.sum_add_distrib] at hsum
  rw [rankingEconRun_integral_card_eq_sum_utility_add_revenue tie E ρ]; linarith

/-- Expected matching size bound for `rankingEconRun`. -/
theorem rankingEconRun_perfectMatching_lower_bound (tie : S → ℕ) {E : Set (B × S)}
    (hE : HasPerfectMatching E) (ρ : Fin (Fintype.card B) ≃ B) :
    (Fintype.card B : ℝ) * (1 - (Real.exp 1)⁻¹) ≤
      ∫ w, ((rankingEconRun tie w E ρ).card : ℝ) ∂rankMeasure S := by
  obtain ⟨_, P, hP, hcard⟩ := hasPerfectMatching_iff_exists_isBipartiteMatching_card_eq.mp hE
  have h := rankingEconRun_matching_lower_bound tie hP ρ; rwa [hcard] at h

/-- `SimpleGraph` perfect-matching bridge for `rankingEconRun`. -/
theorem rankingEconRun_isPerfectMatching_lower_bound (tie : S → ℕ) {E : Set (B × S)}
    (hE : ∃ M : (bipartiteSimpleGraph E).Subgraph, M.IsPerfectMatching)
    (ρ : Fin (Fintype.card B) ≃ B) : (Fintype.card B : ℝ) * (1 - (Real.exp 1)⁻¹) ≤
      ∫ w, ((rankingEconRun tie w E ρ).card : ℝ) ∂rankMeasure S :=
  rankingEconRun_perfectMatching_lower_bound tie
    (hasPerfectMatching_iff_exists_isPerfectMatching.mpr hE) ρ

/-- Main competitive ratio theorem for economic
RANKING (in particular for `tie = canonicalTie S`). -/
theorem rankingEconRun_competitiveRatio_ge [Nonempty B] (tie : S → ℕ)
    (hcard : Fintype.card B = Fintype.card S) :
    1 - (Real.exp 1)⁻¹ ≤ obmCompetitiveRatio (rankMeasure S) (fun (w : S → ℝ) (E : Set (B × S))
      (ρ : Fin (Fintype.card B) ≃ B) ↦ rankingEconRun tie w E ρ) := by
  rw [le_obmCompetitiveRatio_iff _ _ hcard]; exact fun _ hE ρ ↦ by
    rw [le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), mul_comm]
    exact rankingEconRun_perfectMatching_lower_bound tie hE ρ

section PermBounds

variable [LinearOrder S]

/-- Generalized lower bound for permutation RANKING. -/
theorem rankingPermRun_matching_lower_bound {E : Set (B × S)} {P : Finset (B × S)}
    (hP : IsBipartiteMatching E P) (ρ : Fin (Fintype.card B) ≃ B) :
    (P.card : ℝ) * (1 - (Real.exp 1)⁻¹) ≤
      @MeasureTheory.integral (Equiv.Perm S) ℝ _ _ _ (@uniformOn (Equiv.Perm S) ⊤ Set.univ)
        (fun π ↦ ((rankingPermRun π E ρ).card : ℝ)) :=
  rankingEconRun_integral_card_eq_rankingPermRun (orderTie S) E ρ ▸
    rankingEconRun_matching_lower_bound (orderTie S) hP ρ

/-- Expected matching size bound for `rankingPermRun`. -/
theorem rankingPermRun_perfectMatching_lower_bound {E : Set (B × S)}
    (hE : HasPerfectMatching E) (ρ : Fin (Fintype.card B) ≃ B) :
    (Fintype.card B : ℝ) * (1 - (Real.exp 1)⁻¹) ≤
      @MeasureTheory.integral (Equiv.Perm S) ℝ _ _ _ (@uniformOn (Equiv.Perm S) ⊤ Set.univ)
        (fun π ↦ ((rankingPermRun π E ρ).card : ℝ)) :=
  rankingEconRun_integral_card_eq_rankingPermRun (orderTie S) E ρ ▸
    rankingEconRun_perfectMatching_lower_bound (orderTie S) hE ρ

/-- `SimpleGraph` perfect-matching bridge for `rankingPermRun`. -/
theorem rankingPermRun_isPerfectMatching_lower_bound {E : Set (B × S)}
    (hE : ∃ M : (bipartiteSimpleGraph E).Subgraph, M.IsPerfectMatching)
    (ρ : Fin (Fintype.card B) ≃ B) : (Fintype.card B : ℝ) * (1 - (Real.exp 1)⁻¹) ≤
      @MeasureTheory.integral (Equiv.Perm S) ℝ _ _ _ (@uniformOn (Equiv.Perm S) ⊤ Set.univ)
        (fun π ↦ ((rankingPermRun π E ρ).card : ℝ)) :=
  rankingPermRun_perfectMatching_lower_bound
    (hasPerfectMatching_iff_exists_isPerfectMatching.mpr hE) ρ

/-- Main competitive ratio theorem for permutation
RANKING. -/
theorem rankingPermRun_competitiveRatio_ge [Nonempty B] (hcard : Fintype.card B = Fintype.card S) :
    1 - (Real.exp 1)⁻¹ ≤ @obmCompetitiveRatio B S (Equiv.Perm S) _ ⊤
      (@uniformOn (Equiv.Perm S) ⊤ Set.univ)
      (fun (π : Equiv.Perm S) (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B) ↦
        rankingPermRun π E ρ) := by
  let _ : MeasurableSpace (Equiv.Perm S) := ⊤
  rw [le_obmCompetitiveRatio_iff _ _ hcard]; exact fun _ hE ρ ↦ by
    rw [le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), mul_comm]
    exact rankingPermRun_perfectMatching_lower_bound hE ρ

end PermBounds

end MainTheorems

/-! ### KVV Online Optimality Upper Bound (`Online.tex`, line 6) -/

section KVVUpperBound

private def kvvUpperGraph {m : ℕ} (σ : Equiv.Perm (Fin m)) : Set (Fin m × Fin m) :=
  {e | e.1.val ≤ (σ e.2).val}

private lemma kvvUpperGraph_hasPerfectMatching {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    HasPerfectMatching (kvvUpperGraph σ) :=
  hasPerfectMatching_iff.mpr ⟨σ.symm, fun i ↦ by simp [kvvUpperGraph]⟩

private def kvvTailGoods {m : ℕ} (σ : Equiv.Perm (Fin m)) (r : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m ↦ r ≤ (σ j).val

private lemma card_kvvTailGoods {m : ℕ} (σ : Equiv.Perm (Fin m)) (r : ℕ) :
    (kvvTailGoods σ r).card = m - r := by
  dsimp only [kvvTailGoods]
  rw [Finset.card_bij (fun j _ ↦ (σ j).val)
    (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, (σ j).isLt⟩)
    (fun _ _ _ _ h ↦ σ.injective (Fin.ext h))
    (fun q hq ↦ ⟨σ.symm ⟨q, (Finset.mem_Ico.mp hq).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [(Finset.mem_Ico.mp hq).1]⟩, by simp⟩),
    Nat.card_Ico]

private lemma kvvTailGoods_succ {m : ℕ} (σ : Equiv.Perm (Fin m)) {r : ℕ} (hr : r < m) :
    kvvTailGoods σ (r + 1) = (kvvTailGoods σ r).erase (σ.symm ⟨r, hr⟩) := by
  ext j; simp only [kvvTailGoods, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    ne_eq]
  refine ⟨fun h ↦ ⟨fun heq ↦ by subst heq; simp at h, Nat.le_of_succ_le h⟩, fun ⟨hne, hle⟩ ↦
    Nat.succ_le_of_lt (lt_of_le_of_ne hle fun heq ↦
      hne (σ.eq_symm_apply.mpr (Fin.ext heq.symm)))⟩

private def kvvStepGoods {m : ℕ} (M : Equiv.Perm (Fin m) → Finset (Fin m × Fin m))
    (σ : Equiv.Perm (Fin m)) (r : ℕ) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun j ↦ ∃ i : Fin m, i.val = r ∧ (i, j) ∈ M σ)
    (Classical.decPred _) Finset.univ

private def kvvPrefixGoods {m : ℕ} (M : Equiv.Perm (Fin m) → Finset (Fin m × Fin m))
    (σ : Equiv.Perm (Fin m)) (r : ℕ) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun j ↦ ∃ i : Fin m, i.val < r ∧ (i, j) ∈ M σ)
    (Classical.decPred _) Finset.univ

private lemma kvvPrefixGoods_disjoint_stepGoods {m : ℕ}
    {M : Equiv.Perm (Fin m) → Finset (Fin m × Fin m)}
    (hM : ∀ σ, IsBipartiteMatching (kvvUpperGraph σ) (M σ)) (σ : Equiv.Perm (Fin m)) (r : ℕ) :
    Disjoint (kvvPrefixGoods M σ r) (kvvStepGoods M σ r) ∧
      kvvPrefixGoods M σ (r + 1) = kvvPrefixGoods M σ r ∪ kvvStepGoods M σ r ∧
      (kvvStepGoods M σ r).card ≤ 1 ∧ ∀ k ≤ r, kvvStepGoods M σ r ⊆ kvvTailGoods σ k := by
  obtain ⟨hME, hM1, hM2⟩ := isBipartiteMatching_iff.mp (hM σ)
  refine ⟨Finset.disjoint_left.mpr fun j hj1 hj2 ↦ ?_, ?_,
    Finset.card_le_one.mpr fun j₁ h₁ j₂ h₂ ↦ ?_, fun k hkr j hj ↦ ?_⟩
  · rw [kvvPrefixGoods, @Finset.mem_filter] at hj1; rw [kvvStepGoods, @Finset.mem_filter] at hj2
    obtain ⟨_, i₁, hi₁, hm₁⟩ := hj1; obtain ⟨_, i₂, hi₂, hm₂⟩ := hj2
    have heq := (Prod.mk.inj (hM2 (i₁, j) hm₁ (i₂, j) hm₂ rfl)).1; omega
  · ext j; simp only [kvvPrefixGoods, kvvStepGoods, Finset.mem_union, @Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi, hm⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).imp (fun h ↦ ⟨i, h, hm⟩)
        (fun h ↦ ⟨i, h, hm⟩), fun h ↦ h.elim (fun ⟨i, hi, hm⟩ ↦ ⟨i, Nat.lt_succ_of_lt hi, hm⟩)
        (fun ⟨i, hi, hm⟩ ↦ ⟨i, hi ▸ Nat.lt_succ_self r, hm⟩)⟩
  · rw [kvvStepGoods, @Finset.mem_filter] at h₁ h₂
    obtain ⟨_, i₁, hi₁, hm₁⟩ := h₁; obtain ⟨_, i₂, hi₂, hm₂⟩ := h₂
    exact (Prod.mk.inj (hM1 (i₁, j₁) hm₁ (i₂, j₂) hm₂ (Fin.ext (hi₁.trans hi₂.symm)))).2
  · rw [kvvStepGoods, @Finset.mem_filter] at hj; obtain ⟨_, i, rfl, hm⟩ := hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hkr.trans (hME (i, j) hm)⟩

private lemma sum_card_kvvStepGoods_eq_card {m : ℕ}
    {M : Equiv.Perm (Fin m) → Finset (Fin m × Fin m)}
    (hM : ∀ σ, IsBipartiteMatching (kvvUpperGraph σ) (M σ)) (σ : Equiv.Perm (Fin m)) :
    ∑ r ∈ Finset.range m, (kvvStepGoods M σ r).card = (M σ).card := by
  classical
  have hpre : ∀ k : ℕ, (kvvPrefixGoods M σ k).card =
      ∑ r ∈ Finset.range k, (kvvStepGoods M σ r).card := fun k ↦ by
    induction k with
    | zero => simp [kvvPrefixGoods]
    | succ r ih =>
        obtain ⟨hdisj, hunion, _, _⟩ := kvvPrefixGoods_disjoint_stepGoods hM σ r
        rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.sum_range_succ, ih]
  rw [← hpre m]; obtain ⟨_, _, hM2⟩ := isBipartiteMatching_iff.mp (hM σ)
  have himg : kvvPrefixGoods M σ m = (M σ).image Prod.snd := by
    ext j; simp only [kvvPrefixGoods, @Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.exists]
    exact ⟨fun ⟨i, _, hm⟩ ↦ ⟨i, j, hm, rfl⟩, fun ⟨i, _, hm, rfl⟩ ↦ ⟨i, i.isLt, hm⟩⟩
  rw [himg, Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ h ↦ hM2 e₁ h₁ e₂ h₂ h]

private lemma kvvActive_add_tail_steps_le {m : ℕ}
    {M : Equiv.Perm (Fin m) → Finset (Fin m × Fin m)}
    (hM : ∀ σ, IsBipartiteMatching (kvvUpperGraph σ) (M σ))
    (σ : Equiv.Perm (Fin m)) {k : ℕ} (hk : k ≤ m) :
    (kvvPrefixGoods M σ k ∩ kvvTailGoods σ k).card +
      ∑ r ∈ Finset.Ico k m, (kvvStepGoods M σ r).card ≤ m - k := by
  have hstep : ∀ n : ℕ, k ≤ n → (kvvPrefixGoods M σ k ∩ kvvTailGoods σ k).card +
      ∑ r ∈ Finset.Ico k n, (kvvStepGoods M σ r).card =
      (kvvPrefixGoods M σ n ∩ kvvTailGoods σ k).card := fun n hkn ↦ by
    induction n with
    | zero => obtain rfl := Nat.le_zero.mp hkn; simp
    | succ r ih =>
        rcases Nat.lt_or_eq_of_le hkn with hlt | rfl
        · have hkr : k ≤ r := Nat.le_of_lt_succ hlt
          obtain ⟨hdisj, hunion, _, hsub⟩ := kvvPrefixGoods_disjoint_stepGoods hM σ r
          rw [Finset.sum_Ico_succ_top hkr, ← add_assoc, ih hkr, hunion,
            Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr (hsub k hkr),
            Finset.card_union_of_disjoint
              (Finset.disjoint_of_subset_left Finset.inter_subset_left hdisj)]
        · simp
  rw [hstep m hk, ← card_kvvTailGoods σ k]; exact Finset.card_le_card Finset.inter_subset_right

private lemma kvvDeterministic_sum_le {m s : ℕ} (hs_pos : 0 < s) (hsm : s ≤ m)
    {M : Equiv.Perm (Fin m) → Finset (Fin m × Fin m)}
    (hM : ∀ σ, IsBipartiteMatching (kvvUpperGraph σ) (M σ))
    (hcausal : ∀ σ₁ σ₂ (k : ℕ),
      (∀ i : Fin m, i.val < k → ∀ j : Fin m,
        ((i, j) ∈ kvvUpperGraph σ₁ ↔ (i, j) ∈ kvvUpperGraph σ₂)) →
      ∀ i : Fin m, i.val < k → ∀ j : Fin m, ((i, j) ∈ M σ₁ ↔ (i, j) ∈ M σ₂)) :
    (∑ σ : Equiv.Perm (Fin m), ((M σ).card : ℝ)) ≤ (m.factorial : ℝ) *
      ((m : ℝ) - (s : ℝ) * ∑ r ∈ Finset.range (m - s), (1 : ℝ) / ((m - r : ℕ) : ℝ)) := by
  classical
  let U : ℕ → ℝ := fun r ↦
    ∑ σ : Equiv.Perm (Fin m), ((kvvPrefixGoods M σ r ∩ kvvTailGoods σ r).card : ℝ)
  let X : ℕ → ℝ := fun r ↦ ∑ σ : Equiv.Perm (Fin m), ((kvvStepGoods M σ r).card : ℝ)
  have hU0 : U 0 = 0 := by simp [U, kvvPrefixGoods]
  have hrec : ∀ r : ℕ, r < m →
      ((m - r : ℕ) : ℝ) * U (r + 1) = ((m - (r + 1) : ℕ) : ℝ) * (U r + X r) := by
    intro r hr
    let H : Equiv.Perm (Fin m) → Finset (Fin m) :=
      fun σ ↦ kvvPrefixGoods M σ (r + 1) ∩ kvvTailGoods σ r
    have hH_card : ∀ σ, ((H σ).card : ℝ) = ((kvvPrefixGoods M σ r ∩ kvvTailGoods σ r).card : ℝ) +
        ((kvvStepGoods M σ r).card : ℝ) := fun σ ↦ by
      obtain ⟨hdisj, hunion, _, hsub⟩ := kvvPrefixGoods_disjoint_stepGoods hM σ r
      have heq : H σ = (kvvPrefixGoods M σ r ∩ kvvTailGoods σ r) ∪ kvvStepGoods M σ r := by
        dsimp [H]; rw [hunion, Finset.union_inter_distrib_right,
          Finset.inter_eq_left.mpr (hsub r le_rfl)]
      exact_mod_cast congrArg Nat.cast (heq ▸ Finset.card_union_of_disjoint
        (Finset.disjoint_of_subset_left Finset.inter_subset_left hdisj))
    have hsum_H : ∑ σ : Equiv.Perm (Fin m), ((H σ).card : ℝ) = U r + X r := by
      simp_rw [hH_card, Finset.sum_add_distrib]; rfl
    have herase : ∀ σ, ((kvvPrefixGoods M σ (r + 1) ∩ kvvTailGoods σ (r + 1)).card : ℝ) +
        (if σ.symm ⟨r, hr⟩ ∈ H σ then (1 : ℝ) else 0) = ((H σ).card : ℝ) := fun σ ↦ by
      have heq : kvvPrefixGoods M σ (r + 1) ∩ kvvTailGoods σ (r + 1) =
          (H σ).erase (σ.symm ⟨r, hr⟩) := by rw [kvvTailGoods_succ σ hr, Finset.inter_erase]
      rw [heq]; by_cases hmem : σ.symm ⟨r, hr⟩ ∈ H σ
      · simp only [hmem, ↓reduceIte]; exact_mod_cast Finset.card_erase_add_one hmem
      · simp [hmem]
    have hswap_inv : ∀ (q : ℕ) (hq : q ∈ Finset.Ico r m),
        (∑ σ : Equiv.Perm (Fin m), if σ.symm ⟨r, hr⟩ ∈ H σ then (1 : ℝ) else 0) =
          ∑ σ : Equiv.Perm (Fin m),
            if σ.symm ⟨q, (Finset.mem_Ico.mp hq).2⟩ ∈ H σ then (1 : ℝ) else 0 := by
      intro q hq; obtain ⟨hrq, hqm⟩ := Finset.mem_Ico.mp hq
      let τ : Equiv.Perm (Fin m) := Equiv.swap ⟨r, hr⟩ ⟨q, hqm⟩
      let ePerm : Equiv.Perm (Equiv.Perm (Fin m)) :=
        { toFun := fun σ ↦ σ.trans τ, invFun := fun σ ↦ σ.trans τ
          left_inv := fun σ ↦ by ext x; simp [τ], right_inv := fun σ ↦ by ext x; simp [τ] }
      have hτ_le : ∀ (t : ℕ) (_ : t ≤ r) (x : Fin m), t ≤ (τ x).val ↔ t ≤ x.val := fun t htr x ↦ by
        by_cases hxr : x = ⟨r, hr⟩
        · subst hxr; simp [τ, Equiv.swap_apply_left, htr, htr.trans hrq]
        · by_cases hxq : x = ⟨q, hqm⟩
          · subst hxq; simp [τ, Equiv.swap_apply_right, htr, htr.trans hrq]
          · simp [τ, Equiv.swap_apply_of_ne_of_ne hxr hxq]
      have hH_eq : ∀ σ, H (ePerm σ) = H σ := fun σ ↦ by
        have hM_eq := hcausal (ePerm σ) σ (r + 1) (fun i hi j ↦ by
          dsimp [kvvUpperGraph, ePerm]; exact hτ_le i.val (Nat.le_of_lt_succ hi) (σ j))
        have hP_eq : kvvPrefixGoods M (ePerm σ) (r + 1) = kvvPrefixGoods M σ (r + 1) := by
          ext j; simp only [kvvPrefixGoods, @Finset.mem_filter, Finset.mem_univ, true_and]
          exact exists_congr fun i ↦ and_congr_right fun hi ↦ hM_eq i hi j
        have hT_eq : kvvTailGoods (ePerm σ) r = kvvTailGoods σ r := by
          ext j; simp only [kvvTailGoods, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hτ_le r le_rfl (σ j)
        dsimp [H]; rw [hP_eq, hT_eq]
      rw [← Equiv.sum_comp ePerm (fun σ ↦ if σ.symm ⟨r, hr⟩ ∈ H σ then (1 : ℝ) else 0)]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [hH_eq σ, show (ePerm σ).symm ⟨r, hr⟩ = σ.symm ⟨q, hqm⟩ by
        simp [ePerm, τ, Equiv.swap_apply_left]]
    have hhit_sum : ((m - r : ℕ) : ℝ) *
        (∑ σ : Equiv.Perm (Fin m), if σ.symm ⟨r, hr⟩ ∈ H σ then (1 : ℝ) else 0) = U r + X r := calc
      ((m - r : ℕ) : ℝ) * (∑ σ : Equiv.Perm (Fin m), if σ.symm ⟨r, hr⟩ ∈ H σ then (1 : ℝ) else 0)
          = ∑ _q ∈ (Finset.Ico r m).attach,
              (∑ σ : Equiv.Perm (Fin m), if σ.symm ⟨r, hr⟩ ∈ H σ then (1 : ℝ) else 0) := by
            rw [Finset.sum_const, Finset.card_attach, Nat.card_Ico, nsmul_eq_mul]
      _ = ∑ q ∈ (Finset.Ico r m).attach, ∑ σ : Equiv.Perm (Fin m),
            if σ.symm ⟨q.1, (Finset.mem_Ico.mp q.2).2⟩ ∈ H σ then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun q _ ↦ hswap_inv q.1 q.2
      _ = ∑ σ : Equiv.Perm (Fin m), ∑ q ∈ (Finset.Ico r m).attach,
            if σ.symm ⟨q.1, (Finset.mem_Ico.mp q.2).2⟩ ∈ H σ then (1 : ℝ) else 0 := Finset.sum_comm
      _ = ∑ σ : Equiv.Perm (Fin m), ((H σ).card : ℝ) := by
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            have hsub : H σ ⊆ kvvTailGoods σ r := Finset.inter_subset_right
            rw [Finset.sum_boole]
            exact_mod_cast Finset.card_bij (fun q _ ↦ σ.symm ⟨q.1, (Finset.mem_Ico.mp q.2).2⟩)
              (fun _ hq ↦ (Finset.mem_filter.mp hq).2)
              (fun _ _ _ _ h ↦ Subtype.ext (Fin.mk.inj (σ.symm.injective h)))
              (fun j hj ↦ ⟨⟨(σ j).val, Finset.mem_Ico.mpr
                ⟨(Finset.mem_filter.mp (hsub hj)).2, (σ j).isLt⟩⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, by simp [hj]⟩, by simp⟩)
      _ = U r + X r := hsum_H
    have hU_succ : U (r + 1) +
        (∑ σ : Equiv.Perm (Fin m), if σ.symm ⟨r, hr⟩ ∈ H σ then (1 : ℝ) else 0) = U r + X r := by
      dsimp [U]; rw [← Finset.sum_add_distrib, ← hsum_H]
      exact Finset.sum_congr rfl fun σ _ ↦ herase σ
    have hcast : ((m - (r + 1) : ℕ) : ℝ) = ((m - r : ℕ) : ℝ) - 1 := by
      have : m - r = (m - (r + 1)) + 1 := by omega
      push_cast [this]; ring
    rw [hcast]; nlinarith [hhit_sum, hU_succ]
  let k : ℕ := m - s
  have htele : ∀ n : ℕ, n ≤ k →
      U n / ((m - n : ℕ) : ℝ) = ∑ r ∈ Finset.range n, X r / ((m - r : ℕ) : ℝ) := by
    intro n hnk; induction n with
    | zero => simp [hU0]
    | succ r ih =>
        have hrk : r < k := Nat.lt_of_succ_le hnk; have hrm : r < m := by omega
        have hpos1 : (0 : ℝ) < ((m - r : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - r by omega)
        have hpos2 : (0 : ℝ) < ((m - (r + 1) : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < m - (r + 1) by omega)
        rw [Finset.sum_range_succ, ← ih (Nat.le_of_lt hrk), show U (r + 1) / ((m - (r + 1) : ℕ) : ℝ)
          = U r / ((m - r : ℕ) : ℝ) + X r / ((m - r : ℕ) : ℝ) by
            rw [← add_div, div_eq_div_iff hpos2.ne' hpos1.ne']; linarith [hrec r hrm]]
  have hmk : m - k = s := by omega
  have hUk : U k = (s : ℝ) * ∑ r ∈ Finset.range k, X r / ((m - r : ℕ) : ℝ) := by
    have ht := htele k le_rfl; rw [hmk, div_eq_iff (Nat.cast_ne_zero.mpr hs_pos.ne')] at ht
    linarith
  have htail_bound : U k + ∑ r ∈ Finset.Ico k m, X r ≤ (m.factorial : ℝ) * (s : ℝ) := by
    dsimp [U, X]; rw [← Finset.sum_comm, ← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum (g := fun _ : Equiv.Perm (Fin m) ↦ (s : ℝ)) fun σ _ ↦ ?_).trans_eq ?_
    · exact_mod_cast (hmk ▸ kvvActive_add_tail_steps_le hM σ (Nat.sub_le m s))
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hX_le : ∀ r : ℕ, X r ≤ (m.factorial : ℝ) := fun r ↦
    (Finset.sum_le_sum (g := fun _ : Equiv.Perm (Fin m) ↦ (1 : ℝ)) fun σ _ ↦ by
      exact_mod_cast (kvvPrefixGoods_disjoint_stepGoods hM σ r).2.2.1).trans_eq <| by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
  have hpre_bound : ∑ r ∈ Finset.range k, (1 - (s : ℝ) / ((m - r : ℕ) : ℝ)) * X r ≤
      (m.factorial : ℝ) *
        ((k : ℝ) - (s : ℝ) * ∑ r ∈ Finset.range k, (1 : ℝ) / ((m - r : ℕ) : ℝ)) := calc
    ∑ r ∈ Finset.range k, (1 - (s : ℝ) / ((m - r : ℕ) : ℝ)) * X r
        ≤ ∑ r ∈ Finset.range k, (1 - (s : ℝ) / ((m - r : ℕ) : ℝ)) * (m.factorial : ℝ) := by
          refine Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left (hX_le r) ?_
          have hrk : r < k := Finset.mem_range.mp hr
          have hpos : (0 : ℝ) < ((m - r : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - r by omega)
          rw [sub_nonneg, div_le_one hpos]; exact_mod_cast (show s ≤ m - r by omega)
    _ = ∑ r ∈ Finset.range k,
          ((m.factorial : ℝ) - (m.factorial : ℝ) * ((s : ℝ) * ((1 : ℝ) / ((m - r : ℕ) : ℝ)))) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (m.factorial : ℝ) *
          ((k : ℝ) - (s : ℝ) * ∑ r ∈ Finset.range k, (1 : ℝ) / ((m - r : ℕ) : ℝ)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.mul_sum, ← Finset.mul_sum]; ring
  have hcombine : ∑ r ∈ Finset.range k, X r =
      U k + ∑ r ∈ Finset.range k, (1 - (s : ℝ) / ((m - r : ℕ) : ℝ)) * X r := by
    rw [hUk, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have htotal : (∑ σ : Equiv.Perm (Fin m), ((M σ).card : ℝ)) =
      ∑ r ∈ Finset.range k, X r + ∑ r ∈ Finset.Ico k m, X r := by
    rw [Finset.sum_range_add_sum_Ico X (Nat.sub_le m s)]; dsimp [X]; rw [← Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ _ ↦ by exact_mod_cast (sum_card_kvvStepGoods_eq_card hM σ).symm
  have hk_add_s : (k : ℝ) + (s : ℝ) = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hsm
  dsimp only [k] at hpre_bound hcombine htotal htail_bound hk_add_s; nlinarith

/-- Finite-`m` Karp–Vazirani–Vazirani online optimality bound (`Online.tex`, line 6): for any
`0 < m`, `0 < s ≤ m`, probability space `(Ω, μ)`, and causal randomized online OBM algorithm `alg`
on `Fin m × Fin m` (`IsOnlineOBMAlg alg`), the competitive ratio satisfies
`obmCompetitiveRatio μ alg ≤ 1 - (s / m) * ∑ r ∈ Finset.range (m - s), 1 / (m - r)`. -/
theorem obmCompetitiveRatio_le_harmonic {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m s : ℕ} (hm : 0 < m) (hs_pos : 0 < s) (hsm : s ≤ m)
    {alg : Ω → Set (Fin m × Fin m) → (Fin (Fintype.card (Fin m)) ≃ Fin m) →
      Finset (Fin m × Fin m)} (halg : IsOnlineOBMAlg alg) :
    obmCompetitiveRatio μ alg ≤ 1 - ((s : ℝ) / (m : ℝ)) *
      ∑ r ∈ Finset.range (m - s), (1 : ℝ) / ((m - r : ℕ) : ℝ) := by
  let ρ₀ : Fin (Fintype.card (Fin m)) ≃ Fin m := finCongr (Fintype.card_fin m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  obtain ⟨hMatch, hcausal, _⟩ := isOnlineOBMAlg_iff.mp halg
  have hle_each : ∀ σ : Equiv.Perm (Fin m), (m : ℝ) * obmCompetitiveRatio μ alg ≤
      ∫ ω, ((alg ω (kvvUpperGraph σ) ρ₀).card : ℝ) ∂μ := fun σ ↦ by
    have h := obmCompetitiveRatio_le μ alg (kvvUpperGraph_hasPerfectMatching σ) ρ₀
    rw [Fintype.card_fin, le_div_iff₀ hm_pos, mul_comm] at h; exact h
  have hsum_int : (m.factorial : ℝ) * ((m : ℝ) * obmCompetitiveRatio μ alg) ≤
      ∫ ω, (∑ σ : Equiv.Perm (Fin m), ((alg ω (kvvUpperGraph σ) ρ₀).card : ℝ)) ∂μ := calc
    (m.factorial : ℝ) * ((m : ℝ) * obmCompetitiveRatio μ alg)
        = ∑ _σ : Equiv.Perm (Fin m), (m : ℝ) * obmCompetitiveRatio μ alg := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ σ : Equiv.Perm (Fin m), ∫ ω, ((alg ω (kvvUpperGraph σ) ρ₀).card : ℝ) ∂μ :=
          Finset.sum_le_sum fun σ _ ↦ hle_each σ
    _ = ∫ ω, (∑ σ : Equiv.Perm (Fin m), ((alg ω (kvvUpperGraph σ) ρ₀).card : ℝ)) ∂μ :=
          (integral_finsetSum Finset.univ fun σ _ ↦
            halg.integrable_card μ (kvvUpperGraph σ) ρ₀).symm
  have hpoint : ∀ ω : Ω,
      (∑ σ : Equiv.Perm (Fin m), ((alg ω (kvvUpperGraph σ) ρ₀).card : ℝ)) ≤ (m.factorial : ℝ) *
        ((m : ℝ) - (s : ℝ) * ∑ r ∈ Finset.range (m - s), (1 : ℝ) / ((m - r : ℕ) : ℝ)) :=
    fun ω ↦ kvvDeterministic_sum_le hs_pos hsm (fun σ ↦ hMatch ω (kvvUpperGraph σ) ρ₀)
      fun σ₁ σ₂ k hpref i hi j ↦ by
        let t : Fin (Fintype.card (Fin m)) := ρ₀.symm i
        simpa [t] using hcausal ω (kvvUpperGraph σ₁) (kvvUpperGraph σ₂) ρ₀ ρ₀ k
          (fun u hu ↦ ⟨rfl, fun j' ↦ hpref (ρ₀ u) (by simpa [ρ₀] using hu) j'⟩)
          t (by simpa [t, ρ₀] using hi) j
  have hint_le := integral_mono
    (integrable_finsetSum Finset.univ fun σ _ ↦ halg.integrable_card μ (kvvUpperGraph σ) ρ₀)
    (integrable_const _) hpoint
  rw [integral_const, probReal_univ, one_smul] at hint_le
  have hprod := le_of_mul_le_mul_left (hsum_int.trans hint_le) hfac_pos
  have htarget : 1 - ((s : ℝ) / (m : ℝ)) *
      (∑ r ∈ Finset.range (m - s), (1 : ℝ) / ((m - r : ℕ) : ℝ)) =
      ((m : ℝ) - (s : ℝ) * ∑ r ∈ Finset.range (m - s), (1 : ℝ) / ((m - r : ℕ) : ℝ)) /
        (m : ℝ) := by field_simp [hm_pos.ne']
  rw [htarget, le_div_iff₀ hm_pos, mul_comm]; exact hprod

private lemma harmonic_tail_ge_log {m s : ℕ} (hs_pos : 0 < s) (hsm : s ≤ m) :
    Real.log (((m : ℝ) + 1) / ((s : ℝ) + 1)) ≤
      ∑ r ∈ Finset.range (m - s), (1 : ℝ) / ((m - r : ℕ) : ℝ) := by
  let g : ℕ → ℝ := fun r ↦ -Real.log (((m + 1 - r : ℕ) : ℝ))
  have hstep : ∀ r ∈ Finset.range (m - s), g (r + 1) - g r ≤ (1 : ℝ) / ((m - r : ℕ) : ℝ) := by
    intro r hr; have hr_lt : r < m - s := Finset.mem_range.mp hr
    let d : ℕ := m - r
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hdiff : g (r + 1) - g r = Real.log (((d : ℝ) + 1) / (d : ℝ)) := by
      dsimp [g]
      rw [show m + 1 - r = d + 1 by omega, show m + 1 - (r + 1) = d by omega, Nat.cast_add,
        Nat.cast_one, Real.log_div (by positivity) hd_pos.ne']; ring
    have hexp : ((d : ℝ) + 1) / (d : ℝ) ≤ Real.exp ((1 : ℝ) / (d : ℝ)) := by
      rw [show ((d : ℝ) + 1) / (d : ℝ) = (1 : ℝ) / (d : ℝ) + 1 by field_simp [hd_pos.ne']; ring]
      exact Real.add_one_le_exp _
    rw [hdiff, ← Real.log_exp ((1 : ℝ) / (d : ℝ))]
    exact Real.log_le_log (by positivity) hexp
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_range_sub g (m - s)] at hsum
  have hend : g (m - s) - g 0 = Real.log (((m : ℝ) + 1) / ((s : ℝ) + 1)) := by
    dsimp [g]
    rw [show m + 1 - (m - s) = s + 1 by omega, Nat.cast_add, Nat.cast_add, Nat.cast_one,
      Real.log_div (by positivity) (by positivity)]; ring
  linarith

/-- Asymptotic Karp–Vazirani–Vazirani optimality of RANKING (`Online.tex`, line 6): for every
`ε > 0`, eventually for all sufficiently large `m : ℕ`, no causal randomized online OBM
algorithm `alg` (`IsOnlineOBMAlg alg`) on `Fin m × Fin m` achieves competitive ratio exceeding
`1 - e⁻¹ + ε`. -/
theorem obmCompetitiveRatio_eventually_le_one_sub_inv_exp.{u} {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (alg : Ω → Set (Fin m × Fin m) → (Fin (Fintype.card (Fin m)) ≃ Fin m) →
          Finset (Fin m × Fin m)),
        IsOnlineOBMAlg alg → obmCompetitiveRatio μ alg ≤ 1 - (Real.exp 1)⁻¹ + ε := by
  have he_ge_two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he_le_four : Real.exp 1 ≤ 4 := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have hsq : Real.exp (-1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) = (Real.exp 1)⁻¹ := by
      rw [← Real.exp_add, show (-1 / 2 : ℝ) + (-1 / 2) = -1 by ring, Real.exp_neg]
    have hinv := mul_inv_cancel₀ he_pos.ne'; have hq : (1 / 4 : ℝ) ≤ (Real.exp 1)⁻¹ := by nlinarith
    nlinarith
  rw [Filter.eventually_atTop]; refine ⟨max 8 (Nat.ceil (8 / ε)), fun m hm Ω _ μ _ alg halg ↦ ?_⟩
  have hm8 : 8 ≤ m := le_trans (le_max_left _ _) hm
  have hm_ceil : Nat.ceil (8 / ε) ≤ m := le_trans (le_max_right _ _) hm
  have hm_pos : 0 < m := by omega
  have hm_cast_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  let s : ℕ := Nat.ceil ((m : ℝ) / Real.exp 1)
  have hs_pos : 0 < s := Nat.ceil_pos.mpr (div_pos hm_cast_pos he_pos)
  have hsm : s ≤ m := Nat.ceil_le.mpr <| by
    linarith [div_le_div_of_nonneg_left hm_cast_pos.le (by norm_num : (0 : ℝ) < 2) he_ge_two]
  have hs_ge : (m : ℝ) / Real.exp 1 ≤ (s : ℝ) := Nat.le_ceil _
  have hs_lt : (s : ℝ) < (m : ℝ) / Real.exp 1 + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hm_cast_pos.le he_pos.le)
  have hratio_ge : (Real.exp 1)⁻¹ ≤ (s : ℝ) / (m : ℝ) := by
    rw [inv_eq_one_div, div_le_div_iff₀ he_pos hm_cast_pos, one_mul]
    exact (div_le_iff₀ he_pos).mp hs_ge
  let δ : ℝ := (2 * Real.exp 1 - 1) / ((m : ℝ) + 1)
  have hs1_le : (s : ℝ) + 1 ≤ ((m : ℝ) + 1) * Real.exp (δ - 1) := calc
    (s : ℝ) + 1 ≤ (m : ℝ) / Real.exp 1 + 2 := by linarith
    _ = (((m : ℝ) + 1) / Real.exp 1) * (1 + δ) := by dsimp [δ]; field_simp [he_pos.ne']; ring
    _ ≤ (((m : ℝ) + 1) / Real.exp 1) * Real.exp δ :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp δ]) (by positivity)
    _ = ((m : ℝ) + 1) * Real.exp (δ - 1) := by rw [Real.exp_sub]; ring
  have hquot_ge : Real.exp (1 - δ) ≤ ((m : ℝ) + 1) / ((s : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hs1_le (Real.exp_pos (1 - δ)).le
    rwa [← mul_assoc, mul_comm (Real.exp (1 - δ)) ((m : ℝ) + 1), mul_assoc, ← Real.exp_add,
      show 1 - δ + (δ - 1) = 0 by ring, Real.exp_zero, mul_one] at hmul
  have hlog_ge : 1 - δ ≤ Real.log (((m : ℝ) + 1) / ((s : ℝ) + 1)) := by
    rw [← Real.log_exp (1 - δ)]; exact Real.log_le_log (Real.exp_pos _) hquot_ge
  have hH_ge := hlog_ge.trans (harmonic_tail_ge_log hs_pos hsm)
  have hm8_cast : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8
  have hδ_nonneg : 0 ≤ δ := div_nonneg (by linarith) (by positivity)
  have hδ_le_one : δ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hδ_le_eps : δ ≤ ε := by
    have h1 : δ ≤ 8 / (m : ℝ) := by
      dsimp [δ]; rw [div_le_div_iff₀ (by positivity) hm_cast_pos]; nlinarith
    have hc : 8 / ε ≤ (m : ℝ) := (Nat.le_ceil (8 / ε)).trans (by exact_mod_cast hm_ceil)
    exact h1.trans ((div_le_iff₀ hm_cast_pos).mpr (by linarith [(div_le_iff₀ hε).mp hc]))
  have hinv_le_one : (Real.exp 1)⁻¹ ≤ 1 := by have := mul_inv_cancel₀ he_pos.ne'; nlinarith
  have hprod_ge := mul_le_mul hratio_ge hH_ge (by linarith) (by positivity)
  nlinarith [obmCompetitiveRatio_le_harmonic μ hm_pos hs_pos hsm halg]

end KVVUpperBound

/-! ### Non-Degenerate `Fin 3` Z-Graph Witness -/

section ZGraphWitness

/-- Edge set of the `Fin 3 × Fin 3` Z-graph `{(0, 0), (0, 1), (1, 1), (1, 2), (2, 2)}`. -/
def obmZGraphEdges : Set (Fin 3 × Fin 3) := {e | (e.1 = 0 ∧ (e.2 = 0 ∨ e.2 = 1)) ∨
  (e.1 = 1 ∧ (e.2 = 1 ∨ e.2 = 2)) ∨ (e.1 = 2 ∧ e.2 = 2)}

/-- Definitional unfolding of `obmZGraphEdges`. -/
theorem obmZGraphEdges_def : obmZGraphEdges = {e : Fin 3 × Fin 3 |
    (e.1 = 0 ∧ (e.2 = 0 ∨ e.2 = 1)) ∨ (e.1 = 1 ∧ (e.2 = 1 ∨ e.2 = 2)) ∨ (e.1 = 2 ∧ e.2 = 2)} := by
  rfl

/-- Membership characterization for `obmZGraphEdges`. -/
@[simp, grind =]
theorem mem_obmZGraphEdges_iff {e : Fin 3 × Fin 3} : e ∈ obmZGraphEdges ↔
    (e.1 = 0 ∧ (e.2 = 0 ∨ e.2 = 1)) ∨ (e.1 = 1 ∧ (e.2 = 1 ∨ e.2 = 2)) ∨ (e.1 = 2 ∧ e.2 = 2) := by
  rfl

/-- `obmZGraphEdges` admits a perfect matching (the identity bijection). -/
theorem obmZGraphEdges_hasPerfectMatching : HasPerfectMatching obmZGraphEdges := by
  rw [hasPerfectMatching_iff]; refine ⟨Equiv.refl (Fin 3), fun i ↦ ?_⟩; fin_cases i <;> simp

/-- The identity bijection is the unique perfect matching in `obmZGraphEdges`. -/
theorem obmZGraphEdges_unique_perfectMatching {m : Fin 3 ≃ Fin 3}
    (hm : ∀ i : Fin 3, (i, m i) ∈ obmZGraphEdges) : m = Equiv.refl (Fin 3) := by
  have hm2 : m 2 = 2 := by
    rcases hm 2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h2⟩ <;> [cases h; cases h; exact h2]
  have hm1 : m 1 = 1 := by
    rcases hm 1 with ⟨h, _⟩ | ⟨_, h11 | h12⟩ | ⟨h, _⟩ <;>
      [cases h; exact h11; exact absurd (m.injective (h12.trans hm2.symm)) (by decide); cases h]
  have hm0 : m 0 = 0 := by
    rcases hm 0 with ⟨_, h00 | h01⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      [exact h00; exact absurd (m.injective (h01.trans hm1.symm)) (by decide); cases h; cases h]
  ext i; fin_cases i <;> simp [hm0, hm1, hm2]

private lemma rankingPrefixState_permStep_cons (π : Equiv.Perm (Fin 3))
    (ρ : Fin (Fintype.card (Fin 3)) ≃ Fin 3) {k : ℕ} (hk : k + 1 ≤ Fintype.card (Fin 3))
    {j : Fin 3} : let tie := fun s ↦ orderTie (Fin 3) (π s)
    let st := fun m hm ↦ rankingPrefixState tie (fun _ ↦ 0) obmZGraphEdges ρ (∅, Finset.univ) m hm
    chooseBest tie {m : Fin 3 | (ρ ⟨k, hk⟩, m) ∈ obmZGraphEdges ∧
      m ∈ (st k (Nat.le_of_succ_le hk)).2} (fun _ ↦ 0) = some j →
      (st (k + 1) hk).1.card = (st k (Nat.le_of_succ_le hk)).1.card + 1 ∧
        j ∉ (st (k + 1) hk).2 ∧ ∀ m : Fin 3, m ≠ j →
          (m ∈ (st (k + 1) hk).2 ↔ m ∈ (st k (Nat.le_of_succ_le hk)).2) := by
  intro tie st hcb; dsimp only [st] at hcb ⊢
  rw [rankingPrefixState_succ, rankingStep_def, hcb]; dsimp only; split_ifs with hmem
  · obtain ⟨t, ht, hfst⟩ := (rankingPrefixState_invariant tie (fun _ ↦ 0) obmZGraphEdges ρ k
      (Nat.le_of_succ_le hk)).2.1 (ρ ⟨k, hk⟩, j) hmem
    have : t = ⟨k, hk⟩ := ρ.injective hfst.symm; rw [this] at ht; exact absurd ht (Nat.lt_irrefl k)
  · exact ⟨Finset.card_cons _, by rw [@Finset.mem_filter]; simp,
      fun m hm ↦ by rw [@Finset.mem_filter]; simp [hm]⟩

/-- On `obmZGraphEdges` under identity arrival order, `Equiv.swap 0 1` matches only 2 edges. -/
theorem rankingPermRun_obmZGraphEdges_bad_card : (rankingPermRun (Equiv.swap (0 : Fin 3) 1)
    obmZGraphEdges (finCongr (Fintype.card_fin 3))).card = 2 := by
  let π := Equiv.swap (0 : Fin 3) 1; let tie : Fin 3 → ℕ := fun j ↦ orderTie (Fin 3) (π j)
  let ρ : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := finCongr (Fintype.card_fin 3)
  let st := fun k hk ↦ rankingPrefixState tie (fun _ ↦ 0) obmZGraphEdges ρ (∅, Finset.univ) k hk
  have h1 := rankingPrefixState_permStep_cons π ρ (k := 0) (by decide) (j := 1) (by
    rw [rankingPermChoice_eq_some_iff]
    refine ⟨by dsimp only; rw [rankingPrefixState_zero]; simp [ρ], fun k hk ↦ ?_⟩
    dsimp only at hk; rw [rankingPrefixState_zero] at hk
    simp only [Set.mem_ofPred_eq, Finset.mem_univ, and_true, ρ, finCongr_apply,
      mem_obmZGraphEdges_iff] at hk
    rcases hk with ⟨_, rfl | rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [simp [π]; exact le_rfl; cases h; cases h])
  have h2 := rankingPrefixState_permStep_cons π ρ (k := 1) (by decide) (j := 2) (by
    rw [rankingPermChoice_eq_some_iff]; refine ⟨⟨by simp [ρ], (h1.2.2 2 (by decide)).mpr (by
      dsimp only; rw [rankingPrefixState_zero]; exact Finset.mem_univ 2)⟩, fun k hk ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, ρ, finCongr_apply, mem_obmZGraphEdges_iff] at hk
    rcases hk.1 with ⟨h, _⟩ | ⟨_, rfl | rfl⟩ | ⟨h, _⟩ <;>
      [cases h; exact absurd hk.2 h1.2.1; exact le_rfl; cases h])
  have hcb3 : chooseBest tie {k : Fin 3 | (ρ ⟨2, by decide⟩, k) ∈ obmZGraphEdges ∧
      k ∈ (st 2 (by decide)).2} (fun _ ↦ 0) = none := by
    rw [chooseBest_eq_none_iff]; intro k hk
    simp only [Set.mem_ofPred_eq, ρ, finCongr_apply, mem_obmZGraphEdges_iff] at hk
    rcases hk.1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ <;> [cases h; cases h; exact h2.2.1 hk.2]
  rw [rankingPermRun_eq_rankingPrefixState]
  have h3 : (st (2 + 1) (by decide)).1 = (st 2 (by decide)).1 := by
    dsimp only [st]; rw [rankingPrefixState_succ, rankingStep_def, hcb3]
  change (st (2 + 1) (by decide)).1.card = 2; rw [h3, h2.1, h1.1]; dsimp only
  rw [rankingPrefixState_zero]; simp

/-- On `obmZGraphEdges` under identity arrival order, `Equiv.refl (Fin 3)` matches all 3 edges. -/
theorem rankingPermRun_obmZGraphEdges_good_card : (rankingPermRun (Equiv.refl (Fin 3))
    obmZGraphEdges (finCongr (Fintype.card_fin 3))).card = 3 := by
  let π := Equiv.refl (Fin 3); let tie : Fin 3 → ℕ := fun j ↦ orderTie (Fin 3) (π j)
  let ρ : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := finCongr (Fintype.card_fin 3)
  let st := fun k hk ↦ rankingPrefixState tie (fun _ ↦ 0) obmZGraphEdges ρ (∅, Finset.univ) k hk
  have h1 := rankingPrefixState_permStep_cons π ρ (k := 0) (by decide) (j := 0) (by
    rw [rankingPermChoice_eq_some_iff]
    refine ⟨by dsimp only; rw [rankingPrefixState_zero]; simp [ρ], fun k hk ↦ ?_⟩
    dsimp only at hk; rw [rankingPrefixState_zero] at hk
    simp only [Set.mem_ofPred_eq, Finset.mem_univ, and_true, ρ, finCongr_apply,
      mem_obmZGraphEdges_iff] at hk
    rcases hk with ⟨_, rfl | rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [exact le_rfl; simp [π]; cases h; cases h])
  have h2 := rankingPrefixState_permStep_cons π ρ (k := 1) (by decide) (j := 1) (by
    rw [rankingPermChoice_eq_some_iff]; refine ⟨⟨by simp [ρ], (h1.2.2 1 (by decide)).mpr (by
      dsimp only; rw [rankingPrefixState_zero]; exact Finset.mem_univ 1)⟩, fun k hk ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, ρ, finCongr_apply, mem_obmZGraphEdges_iff] at hk
    rcases hk.1 with ⟨h, _⟩ | ⟨_, rfl | rfl⟩ | ⟨h, _⟩ <;>
      [cases h; exact le_rfl; simp [π]; cases h])
  have hρ2 : ρ ⟨2, by decide⟩ = 2 := by decide
  have h3 := rankingPrefixState_permStep_cons π ρ (k := 2) le_rfl (j := 2) (by
    rw [rankingPermChoice_eq_some_iff]
    refine ⟨⟨by rw [hρ2]; simp, (h2.2.2 2 (by decide)).mpr ((h1.2.2 2 (by decide)).mpr (by
      dsimp only; rw [rankingPrefixState_zero]; exact Finset.mem_univ 2))⟩, fun k hk ↦ ?_⟩
    rw [hρ2] at hk; simp only [Set.mem_ofPred_eq, mem_obmZGraphEdges_iff] at hk
    rcases hk.1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ <;> [cases h; cases h; exact le_rfl])
  rw [rankingPermRun_eq_rankingPrefixState]; change (st 3 le_rfl).1.card = 3
  rw [h3.1, h2.1, h1.1]; dsimp only; rw [rankingPrefixState_zero]; simp

/-- Instantiation of the economic RANKING expected-size bound on `obmZGraphEdges`. -/
theorem obmZGraphEdges_rankingEcon_lower_bound (ρ : Fin (Fintype.card (Fin 3)) ≃ Fin 3) :
    (3 : ℝ) * (1 - (Real.exp 1)⁻¹) ≤ ∫ w, ((rankingEconRun (canonicalTie (Fin 3)) w
      obmZGraphEdges ρ).card : ℝ) ∂rankMeasure (Fin 3) := by
  simpa using rankingEconRun_perfectMatching_lower_bound (canonicalTie (Fin 3))
    obmZGraphEdges_hasPerfectMatching ρ

/-- Instantiation of the permutation RANKING expected-size bound on `obmZGraphEdges`. -/
theorem obmZGraphEdges_rankingPerm_lower_bound (ρ : Fin (Fintype.card (Fin 3)) ≃ Fin 3) :
    (3 : ℝ) * (1 - (Real.exp 1)⁻¹) ≤ @MeasureTheory.integral (Equiv.Perm (Fin 3)) ℝ _ _ _
      (@uniformOn (Equiv.Perm (Fin 3)) ⊤ Set.univ)
      (fun π ↦ ((rankingPermRun π obmZGraphEdges ρ).card : ℝ)) := by
  simpa using rankingPermRun_perfectMatching_lower_bound obmZGraphEdges_hasPerfectMatching ρ

end ZGraphWitness

end Papers.arxiv_2107_10777
