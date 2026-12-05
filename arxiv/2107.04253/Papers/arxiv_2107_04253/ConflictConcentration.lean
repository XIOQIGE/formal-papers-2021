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

public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Papers.arxiv_2107_04253.ConflictDecomp

import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Wasteful Colouring Conflict-Count Concentration (`arXiv:2107.04253v1`)

Formalizes Lemma 3.10(b) (``) for Aliaj and Molloy (`arXiv:2107.04253v1`),
bounding the `v`-mediated component `conflictX₂` via conditioning on `v`'s trial and the
multiplicative Chernoff bound, then combining with Talagrand concentration for `conflictX₁` and
`conflictY₁` to prove concentration of `tPrimeTotal ε Δ i S o τ ω v c`.

## Main declarations

- `measureReal_abs_tPrimeTotal_sub_gt_le`: Lemma 3.10(b), concentration of the auxiliary conflict
  total `tPrimeTotal` around its expectation within `(1 / 2) * TSeq ε Δ i ^ (1 - beta ε / 2)`.

## Source correspondence

- `arXiv:2107.04253v1`, `` (part `b)`):
  `measureReal_abs_tPrimeTotal_sub_gt_le`.

## Source notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2107_04253

open Set Finset Graph MeasureTheory ProbabilityTheory
open scoped Graph ENNReal

section ConflictConcentration

variable {α β : Type*} {G : Graph α β}

private def bvSet {V : Type*} (ε : ℝ) (Δ i : ℕ) (v : V) (kv : Fin (truncSize ε Δ i)) :
    Set (∀ idx : TrialIdx V (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx) :=
  {ω | ω (.inl v) = (true, kv)}

private lemma bvSet_measurableSet [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (v : V(G))
    (kv : Fin (truncSize ε Δ i)) :
    MeasurableSet[TauCeti.Probability.blockSigma (fun idx ω ↦ ω idx)
      (↑({.inl v} : Finset (TrialIdx V(G) (truncSize ε Δ i))) : Set _)]
      (bvSet ε Δ i v kv) :=
  measurableSet_blockSigma_of_finset_congr ε Δ i {.inl v} _ fun ω₁ ω₂ h ↦ by
    have heq := h (.inl v) (Finset.mem_singleton_self _)
    simp [bvSet, heq]

private lemma bvSet_measureReal [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G)) (kv : Fin (truncSize ε Δ i)) :
    (stepMeasure ε Δ i S o τ).real (bvSet ε Δ i v kv) =
      pAct ε Δ / (truncSize ε Δ i : ℝ) := by
  let B : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), Set (TrialCoord (truncSize ε Δ i) idx) :=
    fun idx ↦ match idx with
    | .inl _ => {(true, kv)}
    | .inr _ => Set.univ
  have hset : bvSet ε Δ i v kv =
      (({.inl v} : Finset (TrialIdx V(G) (truncSize ε Δ i))) :
        Set (TrialIdx V(G) (truncSize ε Δ i))).pi B := by
    ext ω; simp [bvSet, B]
  rw [hset, stepMeasure_real_pi_finset, Finset.prod_singleton]
  exact stepCoordMeasure_inl_real_singleton_true ε Δ i S o τ v kv

private lemma sum_bvSet_measureReal [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G)) :
    ∑ kv : Fin (truncSize ε Δ i), (stepMeasure ε Δ i S o τ).real (bvSet ε Δ i v kv) = pAct ε Δ := by
  simp_rw [bvSet_measureReal]; rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hm0 : (truncSize ε Δ i : ℝ) ≠ 0 := by exact_mod_cast (truncSize_pos ε Δ i).ne'
  field_simp [hm0]

private def fvFun [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G)) (c : ℕ)
    (kv : Fin (truncSize ε Δ i))
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx) : ℝ :=
  let _ := Classical.propDecidable
  ∑ u ∈ uncolNeighbors G S v,
    if isActivated ω u ∧
        hasConstraint o τ u v (tentativeColor ε Δ i S ω u) (slotColor ε Δ i S v kv) then
      ((cSlotsFinset ε Δ i S o τ v u c).card : ℝ)
    else 0

private lemma conflictX₂_decomp [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G)) (c : ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx) :
    (conflictX₂ ε Δ i S o τ v c ω : ℝ) =
      ∑ kv : Fin (truncSize ε Δ i),
        (bvSet ε Δ i v kv).indicator (fvFun ε Δ i S o τ v c kv) ω := by
  classical
  rcases hv_val : ω (.inl v) with ⟨b, s⟩
  cases b with
  | false =>
    have h0 : conflictX₂ ε Δ i S o τ v c ω = 0 :=
      conflictX₂_eq_zero_of_not_isActivated ε Δ i S o τ v c (by simp [isActivated_iff, hv_val])
    rw [h0, Nat.cast_zero, Eq.comm]
    exact Finset.sum_eq_zero fun kv _ ↦ Set.indicator_of_notMem
      (fun hmem ↦ by simp only [bvSet, Set.mem_ofPred_eq, hv_val] at hmem; cases hmem)
      (fvFun ε Δ i S o τ v c kv)
  | true =>
    have hsingle : ∑ kv : Fin (truncSize ε Δ i),
          (bvSet ε Δ i v kv).indicator (fvFun ε Δ i S o τ v c kv) ω =
        (bvSet ε Δ i v s).indicator (fvFun ε Δ i S o τ v c s) ω :=
      Finset.sum_eq_single s
        (fun kv _ hne ↦ Set.indicator_of_notMem
          (fun hmem ↦ hne.symm (by
            simp only [bvSet, Set.mem_ofPred_eq, hv_val] at hmem
            exact (Prod.mk.inj hmem).2))
          (fvFun ε Δ i S o τ v c kv))
        (fun h ↦ absurd (Finset.mem_univ s) h)
    rw [hsingle, Set.indicator_of_mem (by simp only [bvSet, Set.mem_ofPred_eq, hv_val])]
    exact conflictX₂_eq_sum_of_inl_true ε Δ i S o τ v c hv_val

private lemma fvFun_integral_le [Finite V(G)] [Finite E(G)] {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ}
    (hΔ : deltaThreshold ε < Δ) {o : G.Orientation} {τ : E(G) → ℕ × ℕ}
    (hD : (o.conflictDegree τ : ℝ) ≤ dBound ε Δ) {S : PartialListColoring V(G)}
    (hP : SatisfiesPropertyP ε Δ i o τ S) (hL : thresh ε Δ ≤ LSeq ε Δ i)
    (hT : thresh ε Δ ≤ TSeq ε Δ i) {v : V(G)} (hv : S.color v = none)
    {c : ℕ} (hc : c ∈ S.lists v) (kv : Fin (truncSize ε Δ i)) :
    ∫ ω, fvFun ε Δ i S o τ v c kv ω ∂(stepMeasure ε Δ i S o τ) ≤
      constK ε * TSeq ε Δ i ^ (1 / 2 - beta ε) := by
  classical
  let m := truncSize ε Δ i
  let μ := stepMeasure ε Δ i S o τ
  let _ : Fintype (TrialIdx V(G) m) := Fintype.ofFinite _
  have _ := isProbabilityMeasure_stepMeasure ε Δ i S o τ
  have h2 := two_le_of_deltaThreshold_lt hε hΔ
  have hLpos : 0 < LSeq ε Δ i := lt_of_lt_of_le (thresh_pos ε h2) hL
  have hTpos : 0 < TSeq ε Δ i := lt_of_lt_of_le (thresh_pos ε h2) hT
  have hsum_CSlots := sum_cSlotsFinset_card_le hε hΔ hP hL hv hc
  dsimp [fvFun]
  rw [MeasureTheory.integral_finsetSum _ fun u _ ↦ .of_finite]
  have hterm : ∀ u ∈ uncolNeighbors G S v,
      (∫ ω, (@ite ℝ (isActivated ω u ∧
          hasConstraint o τ u v (tentativeColor ε Δ i S ω u) (slotColor ε Δ i S v kv))
          (Classical.propDecidable _) ((cSlotsFinset ε Δ i S o τ v u c).card : ℝ) 0) ∂μ) ≤
        ((cSlotsFinset ε Δ i S o τ v u c).card : ℝ) *
          (constK ε * TSeq ε Δ i ^ (-1 / 2 - beta ε)) := by
    intro u hu
    obtain ⟨hadj_vu, hu_col⟩ := mem_uncolNeighbors.mp hu
    have hadj_uv : G.Adj u.1 v.1 := (G.adj_comm v.1 u.1).1 hadj_vu
    have hcu := truncSize_le_card_lists_of_propertyP hP hLpos hu_col
    let Au : Set (∀ idx : TrialIdx V(G) m, TrialCoord m idx) := {ω | isActivated ω u ∧
      hasConstraint o τ u v (tentativeColor ε Δ i S ω u) (slotColor ε Δ i S v kv)}
    have hfun : (fun ω ↦ @ite ℝ (isActivated ω u ∧
        hasConstraint o τ u v (tentativeColor ε Δ i S ω u) (slotColor ε Δ i S v kv))
        (Classical.propDecidable _) ((cSlotsFinset ε Δ i S o τ v u c).card : ℝ) 0) =
        Au.indicator (fun _ ↦ ((cSlotsFinset ε Δ i S o τ v u c).card : ℝ)) := by
      ext ω; simp [Au, Set.indicator_apply]
    rw [hfun, integral_indicator_const _ .of_discrete, smul_eq_mul, mul_comm]
    let A : ∀ idx : TrialIdx V(G) m, Set (TrialCoord m idx) := fun idx ↦ match idx with
      | .inl u' => {y | y.1 = true ∧ hasConstraint o τ u v (slotColor ε Δ i S u' y.2)
          (slotColor ε Δ i S v kv)}
      | .inr _ => Set.univ
    have hAu_pi : Au = (({.inl u} : Finset (TrialIdx V(G) m)) : Set _).pi A := by
      ext ω; simp [Au, A, isActivated_iff, tentativeColor_def]
    have hAu_val : μ.real Au = pAct ε Δ *
        (tParam (truncState ε Δ i S) o τ v u (slotColor ε Δ i S v kv) : ℝ) / (m : ℝ) := by
      rw [hAu_pi, stepMeasure_real_pi_finset, Finset.prod_singleton]
      dsimp [A]
      simp_rw [hasConstraint_comm (o := o) (τ := τ) (v := u) (u := v)]
      rw [stepCoordMeasure_inl_real_fst_true_and ε Δ i S o τ u
          (fun s ↦ hasConstraint o τ v u (slotColor ε Δ i S v kv) (slotColor ε Δ i S u s)),
        ← tParam_truncState_eq_card_filter ε Δ i S o τ v u _ hadj_vu hu_col hcu]
    have hAu_le : μ.real Au ≤ constK ε * TSeq ε Δ i ^ (-1 / 2 - beta ε) := by
      rw [hAu_val, pAct_eq_of_deltaThreshold_lt hε hΔ]
      have ht_le : (tParam (truncState ε Δ i S) o τ v u (slotColor ε Δ i S v kv) : ℝ) ≤
          TSeq ε Δ i ^ (1 / 2 - beta ε) :=
        (by exact_mod_cast tParam_truncState_le ε Δ i S o τ v u _ :
          (tParam (truncState ε Δ i S) o τ v u _ : ℝ) ≤ (tParam S o τ v u _ : ℝ)).trans
          (tParam_le_rpow_half_sub_beta hε h2 hD S v u _ hT)
      have hrat := (TSeq_div_LSeq_lt_log_of_thresh_le hε hΔ hL).le
      have hlog_pos : 0 < Real.log (Δ : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < Δ))
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast truncSize_pos ε Δ i
      have hm_ge := LSeq_le_truncSize ε Δ i
      have hcK := (constK_pos hε).le
      calc constK ε / Real.log (Δ : ℝ) *
            (tParam (truncState ε Δ i S) o τ v u (slotColor ε Δ i S v kv) : ℝ) / (m : ℝ)
          ≤ constK ε / Real.log (Δ : ℝ) * TSeq ε Δ i ^ (1 / 2 - beta ε) / LSeq ε Δ i := by gcongr
        _ = constK ε * ((TSeq ε Δ i / LSeq ε Δ i) / Real.log (Δ : ℝ)) *
              (TSeq ε Δ i ^ (1 / 2 - beta ε) / TSeq ε Δ i) := by
            field_simp [hlog_pos.ne', hLpos.ne', hTpos.ne']
        _ ≤ constK ε * 1 * TSeq ε Δ i ^ (-1 / 2 - beta ε) := by
            have hdiv1 : (TSeq ε Δ i / LSeq ε Δ i) / Real.log (Δ : ℝ) ≤ 1 :=
              (div_le_one hlog_pos).2 hrat
            have hpow_eq : TSeq ε Δ i ^ (1 / 2 - beta ε) / TSeq ε Δ i =
                TSeq ε Δ i ^ (-1 / 2 - beta ε) := by
              conv_lhs => rhs; rw [← Real.rpow_one (TSeq ε Δ i)]
              rw [← Real.rpow_sub hTpos]; congr 1; ring
            rw [hpow_eq]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdiv1 hcK) (Real.rpow_nonneg hTpos.le _)
        _ = _ := by ring
    exact mul_le_mul_of_nonneg_left hAu_le (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum fun u hu ↦ by
    simpa only using hterm u hu).trans ?_
  calc (∑ u ∈ uncolNeighbors G S v, ((cSlotsFinset ε Δ i S o τ v u c).card : ℝ) *
          (constK ε * TSeq ε Δ i ^ (-1 / 2 - beta ε)))
      = (∑ u ∈ uncolNeighbors G S v, ((cSlotsFinset ε Δ i S o τ v u c).card : ℝ)) *
          (constK ε * TSeq ε Δ i ^ (-1 / 2 - beta ε)) := (Finset.sum_mul _ _ _).symm
    _ ≤ TSeq ε Δ i * (constK ε * TSeq ε Δ i ^ (-1 / 2 - beta ε)) :=
        mul_le_mul_of_nonneg_right hsum_CSlots (by have := (constK_pos hε).le; positivity)
    _ = constK ε * TSeq ε Δ i ^ (1 / 2 - beta ε) := by
        have : TSeq ε Δ i * TSeq ε Δ i ^ (-1 / 2 - beta ε) = TSeq ε Δ i ^ (1 / 2 - beta ε) := by
          conv_lhs => lhs; rw [← Real.rpow_one (TSeq ε Δ i)]
          rw [← Real.rpow_add hTpos]; congr 1; ring
        calc TSeq ε Δ i * (constK ε * TSeq ε Δ i ^ (-1 / 2 - beta ε))
            = constK ε * (TSeq ε Δ i * TSeq ε Δ i ^ (-1 / 2 - beta ε)) := by ring
          _ = _ := by rw [this]

private lemma conflictX₂_integral_le [G.Loopless] [Finite V(G)] [Finite E(G)]
    {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ} (hΔ : deltaThreshold ε < Δ)
    {o : G.Orientation} {τ : E(G) → ℕ × ℕ} (hD : (o.conflictDegree τ : ℝ) ≤ dBound ε Δ)
    {S : PartialListColoring V(G)} (hP : SatisfiesPropertyP ε Δ i o τ S)
    (hL : thresh ε Δ ≤ LSeq ε Δ i) (hT : thresh ε Δ ≤ TSeq ε Δ i)
    {v : V(G)} (hv : S.color v = none) {c : ℕ} (hc : c ∈ S.lists v) :
    ∫ ω, (conflictX₂ ε Δ i S o τ v c ω : ℝ) ∂(stepMeasure ε Δ i S o τ) ≤
      (1 / 24 : ℝ) * TSeq ε Δ i ^ (1 - beta ε / 2) := by
  classical
  let m := truncSize ε Δ i
  have _ := isProbabilityMeasure_stepMeasure ε Δ i S o τ
  have hTpos : 0 < TSeq ε Δ i :=
    lt_of_lt_of_le (thresh_pos ε (two_le_of_deltaThreshold_lt hε hΔ)) hT
  have hv_not_U : v ∉ uncolNeighbors G S v :=
    fun h ↦ not_mem_neighborFinset_self v (uncolNeighbors_subset_neighborFinset S v h)
  have hdisj_v : Disjoint (({.inl v} : Finset (TrialIdx V(G) m)) : Set (TrialIdx V(G) m))
      (((uncolNeighbors G S v).image (Sum.inl : V(G) → TrialIdx V(G) m) :
          Finset (TrialIdx V(G) m)) : Set (TrialIdx V(G) m)) := by
    rw [Finset.disjoint_coe, Finset.disjoint_singleton_left]
    simp only [Finset.mem_image, Sum.inl.injEq, exists_eq_right, hv_not_U, not_false_eq_true]
  have hBv_meas : ∀ kv : Fin m,
      Measurable[TauCeti.Probability.blockSigma (fun idx ω ↦ ω idx)
        (↑({.inl v} : Finset (TrialIdx V(G) m)) : Set _)]
        ((bvSet ε Δ i v kv).indicator (fun _ ↦ (1 : ℝ))) := fun kv ↦
    measurable_const.indicator (bvSet_measurableSet ε Δ i v kv)
  have hFv_meas : ∀ kv : Fin m,
      Measurable[TauCeti.Probability.blockSigma (fun idx ω ↦ ω idx)
        (↑((uncolNeighbors G S v).image (Sum.inl : V(G) → TrialIdx V(G) m)) : Set _)]
        (fvFun ε Δ i S o τ v c kv) := fun kv ↦ by
    refine measurable_blockSigma_of_finset_congr ε Δ i
        ((uncolNeighbors G S v).image Sum.inl) _ fun ω₁ ω₂ h ↦ ?_
    dsimp [fvFun]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu_eq := h (.inl u) (Finset.mem_image_of_mem _ hu)
    rw [isActivated_congr hu_eq, tentativeColor_congr ε Δ i S hu_eq]
  have hfun : (fun ω ↦ (conflictX₂ ε Δ i S o τ v c ω : ℝ)) =
      fun ω ↦ ∑ kv : Fin m, (bvSet ε Δ i v kv).indicator (fvFun ε Δ i S o τ v c kv) ω :=
    funext (conflictX₂_decomp ε Δ i S o τ v c)
  rw [hfun, MeasureTheory.integral_finsetSum _ fun kv _ ↦ .of_finite]
  have h_pi := stepMeasure_iIndepFun_eval ε Δ i S o τ
  have hterm : ∀ kv : Fin m,
      ∫ ω, (bvSet ε Δ i v kv).indicator (fvFun ε Δ i S o τ v c kv) ω
          ∂(stepMeasure ε Δ i S o τ) ≤
        (stepMeasure ε Δ i S o τ).real (bvSet ε Δ i v kv) *
          (constK ε * TSeq ε Δ i ^ (1 / 2 - beta ε)) := fun kv ↦ by
    have hind : IndepFun ((bvSet ε Δ i v kv).indicator (fun _ ↦ (1 : ℝ)))
        (fvFun ε Δ i S o τ v c kv) (stepMeasure ε Δ i S o τ) :=
      TauCeti.Probability.indepFun_of_measurable_blockSigma
        (h_pi.precomp Subtype.val_injective) (fun _ _ ↦ .of_discrete) hdisj_v
        (hBv_meas kv) (hFv_meas kv)
    have hmul_eq : ∫ ω, (bvSet ε Δ i v kv).indicator (fvFun ε Δ i S o τ v c kv) ω
          ∂(stepMeasure ε Δ i S o τ) =
        (stepMeasure ε Δ i S o τ).real (bvSet ε Δ i v kv) *
          ∫ ω, fvFun ε Δ i S o τ v c kv ω ∂(stepMeasure ε Δ i S o τ) := by
      calc ∫ ω, (bvSet ε Δ i v kv).indicator (fvFun ε Δ i S o τ v c kv) ω
              ∂(stepMeasure ε Δ i S o τ)
          = ∫ ω, ((bvSet ε Δ i v kv).indicator (fun _ ↦ (1 : ℝ))) ω *
              fvFun ε Δ i S o τ v c kv ω ∂(stepMeasure ε Δ i S o τ) := by
            congr 1; ext ω; simp [Set.indicator_apply]
        _ = (∫ ω, (bvSet ε Δ i v kv).indicator (fun _ ↦ (1 : ℝ)) ω
                ∂(stepMeasure ε Δ i S o τ)) *
              ∫ ω, fvFun ε Δ i S o τ v c kv ω ∂(stepMeasure ε Δ i S o τ) :=
            hind.integral_fun_mul_eq_mul_integral .of_discrete .of_discrete
        _ = (stepMeasure ε Δ i S o τ).real (bvSet ε Δ i v kv) *
              ∫ ω, fvFun ε Δ i S o τ v c kv ω ∂(stepMeasure ε Δ i S o τ) := by
            rw [integral_indicator_const _ .of_discrete, smul_eq_mul, mul_one]
    rw [hmul_eq]
    exact mul_le_mul_of_nonneg_left
      (fvFun_integral_le hε hΔ hD hP hL hT hv hc kv) measureReal_nonneg
  calc ∑ kv : Fin m, ∫ ω, (bvSet ε Δ i v kv).indicator (fvFun ε Δ i S o τ v c kv) ω
          ∂(stepMeasure ε Δ i S o τ)
      ≤ ∑ kv : Fin m, (stepMeasure ε Δ i S o τ).real (bvSet ε Δ i v kv) *
          (constK ε * TSeq ε Δ i ^ (1 / 2 - beta ε)) := Finset.sum_le_sum fun kv _ ↦ hterm kv
    _ = (∑ kv : Fin m, (stepMeasure ε Δ i S o τ).real (bvSet ε Δ i v kv)) *
          (constK ε * TSeq ε Δ i ^ (1 / 2 - beta ε)) := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * (constK ε * TSeq ε Δ i ^ (1 / 2 - beta ε)) :=
        mul_le_mul_of_nonneg_right
          (sum_bvSet_measureReal ε Δ i S o τ v ▸ pAct_le_one ε Δ)
          (mul_nonneg (constK_pos hε).le (Real.rpow_nonneg hTpos.le _))
    _ ≤ (1 / 24 : ℝ) * TSeq ε Δ i ^ (1 - beta ε / 2) := by
        rw [one_mul]; exact (thresh_concentration_bounds hε hΔ hT).2.2.2

private lemma fvFun_tail_prob_lt [Finite V(G)] [Finite E(G)] {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ}
    (hΔ : deltaThreshold ε < Δ) {o : G.Orientation} {τ : E(G) → ℕ × ℕ}
    (hD : (o.conflictDegree τ : ℝ) ≤ dBound ε Δ) {S : PartialListColoring V(G)}
    (hP : SatisfiesPropertyP ε Δ i o τ S) (hL : thresh ε Δ ≤ LSeq ε Δ i)
    (hT : thresh ε Δ ≤ TSeq ε Δ i) {v : V(G)} (hv : S.color v = none)
    {c : ℕ} (hc : c ∈ S.lists v) (kv : Fin (truncSize ε Δ i)) :
    (stepMeasure ε Δ i S o τ).real
        {ω | (1 / 12 : ℝ) * TSeq ε Δ i ^ (1 - beta ε / 2) < fvFun ε Δ i S o τ v c kv ω} <
      (1 / 4 : ℝ) * (Δ : ℝ) ^ (-Real.log (Δ : ℝ)) := by
  classical
  let m := truncSize ε Δ i
  let μ := stepMeasure ε Δ i S o τ
  let _ : Fintype (TrialIdx V(G) m) := Fintype.ofFinite _
  have _ := isProbabilityMeasure_stepMeasure ε Δ i S o τ
  have h2 := two_le_of_deltaThreshold_lt hε hΔ
  have hth1000 := one_thousand_le_thresh_of_deltaThreshold_lt hε hΔ
  have hTpos : 0 < TSeq ε Δ i := lt_of_lt_of_le (thresh_pos ε h2) hT
  have hT1 : 1 ≤ TSeq ε Δ i := by linarith
  have hβ0 := beta_pos hε; have hβ2 := beta_lt_half hε
  set qT := TSeq ε Δ i ^ (1 / 2 - beta ε)
  have hqT1 : 1 ≤ qT := Real.one_le_rpow hT1 (by linarith)
  have hqT_pos : 0 < qT := lt_of_lt_of_le zero_lt_one hqT1
  let Z : V(G) → (∀ idx : TrialIdx V(G) m, TrialCoord m idx) → ℝ := fun u ω ↦
    if isActivated ω u ∧
        hasConstraint o τ u v (tentativeColor ε Δ i S ω u) (slotColor ε Δ i S v kv) then
      ((cSlotsFinset ε Δ i S o τ v u c).card : ℝ) / qT else 0
  have hZ01 : ∀ u ∈ uncolNeighbors G S v, ∀ ω, Z u ω ∈ Set.Icc (0 : ℝ) 1 := fun u hu ω ↦ by
    dsimp [Z]; split_ifs
    · exact ⟨div_nonneg (Nat.cast_nonneg _) hqT_pos.le,
        (div_le_one hqT_pos).2 ((cSlotsFinset_card_le hε hΔ hP hL c hu).trans
          (tParam_le_rpow_half_sub_beta hε h2 hD S v u c hT))⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hZ_indep : iIndepFun Z μ := by
    let Xcoord : (idx : TrialIdx V(G) m) → TrialCoord m idx → ℝ := fun idx y ↦ match idx with
      | .inl u => if y.1 = true ∧
            hasConstraint o τ u v (slotColor ε Δ i S u y.2) (slotColor ε Δ i S v kv) then
          ((cSlotsFinset ε Δ i S o τ v u c).card : ℝ) / qT else 0
      | .inr _ => 0
    have hpi : iIndepFun (fun idx ω ↦ Xcoord idx (ω idx)) μ := by
      rw [show μ = stepMeasure ε Δ i S o τ from rfl, stepMeasure_eq_pi]
      exact iIndepFun_pi (X := Xcoord) (fun _ ↦ .of_discrete)
    have hZX : (fun u ω ↦ Xcoord (.inl u) (ω (.inl u))) = Z := by
      ext u ω; dsimp only [Xcoord, Z]
      have hiff : ((ω (.inl u)).1 = true ∧
            hasConstraint o τ u v (slotColor ε Δ i S u (ω (.inl u)).2)
              (slotColor ε Δ i S v kv)) ↔
          (isActivated ω u ∧ hasConstraint o τ u v (tentativeColor ε Δ i S ω u)
            (slotColor ε Δ i S v kv)) := by
        simp [isActivated_iff, tentativeColor_def]
      by_cases h1 : (ω (.inl u)).1 = true ∧
          hasConstraint o τ u v (slotColor ε Δ i S u (ω (.inl u)).2)
            (slotColor ε Δ i S v kv)
      · simp only [h1, hiff.mp h1]
      · have h2' : ¬ (isActivated ω u ∧
            hasConstraint o τ u v (tentativeColor ε Δ i S ω u) (slotColor ε Δ i S v kv)) :=
          fun h ↦ h1 (hiff.mpr h)
        simp only [h1, ↓reduceIte, h2']
    rw [← hZX]
    exact hpi.precomp Sum.inl_injective
  have hZ_sum : ∀ ω, ∑ u ∈ uncolNeighbors G S v, Z u ω = fvFun ε Δ i S o τ v c kv ω / qT := by
    intro ω
    simp only [Z, fvFun]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs
    · rfl
    · simp
  set M := ∑ u ∈ uncolNeighbors G S v, ∫ ω, Z u ω ∂μ
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun u hu ↦ integral_nonneg fun ω ↦ (hZ01 u hu ω).1
  have hM_le : M ≤ constK ε := by
    have hM_eq : M = (∫ ω, fvFun ε Δ i S o τ v c kv ω ∂μ) / qT := by
      dsimp [M]; rw [← MeasureTheory.integral_finsetSum _ fun u _ ↦ .of_finite]
      have hpt : (fun ω ↦ ∑ u ∈ uncolNeighbors G S v, Z u ω) =
          fun ω ↦ fvFun ε Δ i S o τ v c kv ω / qT := funext hZ_sum
      rw [hpt, integral_div]
    rw [hM_eq, div_le_iff₀ hqT_pos]
    exact fvFun_integral_le hε hΔ hD hP hL hT hv hc kv
  set R := (1 / 12 : ℝ) * TSeq ε Δ i ^ (1 / 2 + beta ε / 2)
  have hR_sub : TSeq ε Δ i ^ (1 / 2 : ℝ) ≤ R - constK ε := by
    have hc3 := (thresh_concentration_bounds hε hΔ hT).2.2.1
    have hcK_le : constK ε ≤ constK ε * qT := le_mul_of_one_le_right (constK_pos hε).le hqT1
    dsimp [R, qT] at hc3 hcK_le ⊢; linarith
  have hR_pos : 0 < R := by linarith [Real.rpow_pos_of_pos hTpos (1 / 2 : ℝ), (constK_pos hε).le]
  let Ev := {ω | (1 / 12 : ℝ) * TSeq ε Δ i ^ (1 - beta ε / 2) < fvFun ε Δ i S o τ v c kv ω}
  rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
  · have hu0 : ∀ u ∈ uncolNeighbors G S v, ∫ ω, Z u ω ∂μ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u hu ↦
        integral_nonneg fun ω ↦ (hZ01 u hu ω).1).mp hM0.symm
    have hsub0 : Ev ⊆ ⋃ u ∈ uncolNeighbors G S v, {ω | Z u ω ≠ 0} := fun ω hω ↦ by
      simp only [Ev, Set.mem_ofPred_eq] at hω
      have hpos_sum : 0 < ∑ u ∈ uncolNeighbors G S v, Z u ω := by
        rw [hZ_sum]; exact div_pos (lt_trans (by positivity) hω) hqT_pos
      obtain ⟨u, huU, hu_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos_sum.ne'
      exact Set.mem_biUnion huU hu_ne
    have hreal0 : μ.real Ev ≤ 0 := by
      refine (measureReal_mono (μ := μ) hsub0 (measure_ne_top μ _)).trans ?_
      refine (measureReal_biUnion_finset_le (uncolNeighbors G S v) _).trans ?_
      refine (Finset.sum_le_sum fun u hu ↦ ?_).trans_eq Finset.sum_const_zero
      have hae : Z u =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun ω ↦ (hZ01 u hu ω).1) .of_finite).mp (hu0 u hu)
      have hset : {ω | Z u ω ≠ 0} =
          {a | Z u a ≠ (0 : (∀ idx : TrialIdx V(G) m, TrialCoord m idx) → ℝ) a} := rfl
      rw [Measure.real_def, hset, ae_iff.mp hae, ENNReal.toReal_zero]
    exact hreal0.trans_lt (by positivity)
  · set δ := (R - M) / M
    have hRM_ge : TSeq ε Δ i ^ (1 / 2 : ℝ) ≤ R - M := by linarith
    have hδ_pos : 0 < δ := div_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos hTpos _) hRM_ge) hMpos
    have h1δ_eq : (1 + δ) * M = R := by dsimp [δ]; field_simp [hMpos.ne']; ring
    have hEv_sub : Ev ⊆ {ω | (1 + δ) * M ≤ ∑ u ∈ uncolNeighbors G S v, Z u ω} := fun ω hω ↦ by
      simp only [Ev, Set.mem_ofPred_eq] at hω ⊢
      rw [h1δ_eq, hZ_sum, le_div_iff₀ hqT_pos]
      exact (calc R * qT = (1 / 12 : ℝ) * (TSeq ε Δ i ^ (1 / 2 + beta ε / 2) *
            TSeq ε Δ i ^ (1 / 2 - beta ε)) := by dsimp [R, qT]; ring
        _ = (1 / 12 : ℝ) * TSeq ε Δ i ^ (1 - beta ε / 2) := by
            rw [← Real.rpow_add hTpos]; congr 2; ring
        _ < fvFun ε Δ i S o τ v c kv ω := hω).le
    have hchern := hZ_indep.measureReal_sum_ge_one_add_mul_le_exp_bennettRate
      (s := uncolNeighbors G S v) (fun _ _ ↦ .of_discrete)
      (fun u hu ↦ Filter.Eventually.of_forall (hZ01 u hu)) hδ_pos.le
    set M₀ := max 1 (constK ε)
    have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hM_le_M₀ : M ≤ M₀ := hM_le.trans (le_max_right _ _)
    have hlog_ge2 : 2 ≤ Real.log (1 + δ) := by
      have h1δ_ge : Real.exp 2 ≤ 1 + δ := by
        have h1 : 1 + δ = R / M := by rw [← h1δ_eq, mul_div_cancel_right₀ _ hMpos.ne']
        rw [h1]
        have hTβ_le : TSeq ε Δ i ^ beta ε ≤ TSeq ε Δ i ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
        have hexp_le_R : M₀ * Real.exp 2 ≤ R :=
          (thresh_downstream_bounds hε hΔ hT).2.2.2.2.2.2.1.trans
            (hTβ_le.trans (by linarith [hR_sub, (constK_pos hε).le]))
        calc Real.exp 2 = (M₀ * Real.exp 2) / M₀ := by field_simp [hM₀_pos.ne']
          _ ≤ R / M₀ := div_le_div_of_nonneg_right hexp_le_R hM₀_pos.le
          _ ≤ R / M := div_le_div_of_nonneg_left hR_pos.le hMpos hM_le_M₀
      calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ ≤ Real.log (1 + δ) := Real.log_le_log (Real.exp_pos 2) h1δ_ge
    have hrate_ge : TSeq ε Δ i ^ (1 / 2 : ℝ) ≤ M * bennettRate δ := by
      rw [bennettRate_def]
      have hmul_eq : M * ((1 + δ) * Real.log (1 + δ) - δ) = R * Real.log (1 + δ) - (R - M) := by
        have hδM : M * δ = R - M := by dsimp [δ]; field_simp [hMpos.ne']
        calc M * ((1 + δ) * Real.log (1 + δ) - δ)
            = ((1 + δ) * M) * Real.log (1 + δ) - M * δ := by ring
          _ = R * Real.log (1 + δ) - (R - M) := by rw [h1δ_eq, hδM]
      rw [hmul_eq]
      have hR_log : 2 * R ≤ R * Real.log (1 + δ) := by
        nlinarith [mul_le_mul_of_nonneg_left hlog_ge2 hR_pos.le]
      linarith
    have hexp_chern : Real.exp (-M * bennettRate δ) ≤ Real.exp (-TSeq ε Δ i ^ (1 / 2 : ℝ)) :=
      Real.exp_le_exp.2 (by linarith [show -M * bennettRate δ = -(M * bennettRate δ) by ring])
    have hexp_pos := Real.exp_pos (-TSeq ε Δ i ^ (1 / 2 : ℝ))
    have hd8 := (thresh_downstream_bounds hε hΔ hT).2.2.2.2.2.2.2
    exact ((measureReal_mono (μ := μ) hEv_sub (measure_ne_top μ _)).trans hchern).trans_lt
      (hexp_chern.trans_lt (by linarith))

private lemma conflictX₂_prob_lt [G.Loopless] [Finite V(G)] [Finite E(G)]
    {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ} (hΔ : deltaThreshold ε < Δ)
    {o : G.Orientation} {τ : E(G) → ℕ × ℕ} (hD : (o.conflictDegree τ : ℝ) ≤ dBound ε Δ)
    {S : PartialListColoring V(G)} (hP : SatisfiesPropertyP ε Δ i o τ S)
    (hL : thresh ε Δ ≤ LSeq ε Δ i) (hT : thresh ε Δ ≤ TSeq ε Δ i)
    {v : V(G)} (hv : S.color v = none) {c : ℕ} (hc : c ∈ S.lists v) :
    (stepMeasure ε Δ i S o τ).real
        {ω | (1 / 12 : ℝ) * TSeq ε Δ i ^ (1 - beta ε / 2) <
          (conflictX₂ ε Δ i S o τ v c ω : ℝ)} <
      (1 / 4 : ℝ) * (Δ : ℝ) ^ (-Real.log (Δ : ℝ)) := by
  classical
  let m := truncSize ε Δ i
  let μ := stepMeasure ε Δ i S o τ
  have _ := isProbabilityMeasure_stepMeasure ε Δ i S o τ
  have h2 := two_le_of_deltaThreshold_lt hε hΔ
  have hTpos : 0 < TSeq ε Δ i := lt_of_lt_of_le (thresh_pos ε h2) hT
  let Ev : Fin m → Set (∀ idx : TrialIdx V(G) m, TrialCoord m idx) :=
    fun kv ↦ {ω | (1 / 12 : ℝ) * TSeq ε Δ i ^ (1 - beta ε / 2) < fvFun ε Δ i S o τ v c kv ω}
  have hX2_sub : {ω | (1 / 12 : ℝ) * TSeq ε Δ i ^ (1 - beta ε / 2) <
        (conflictX₂ ε Δ i S o τ v c ω : ℝ)} ⊆
      ⋃ kv ∈ (Finset.univ : Finset (Fin m)), (bvSet ε Δ i v kv ∩ Ev kv) := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω
    rcases hv_val : ω (.inl v) with ⟨b, kv⟩
    cases b with
    | false =>
      exfalso
      have h0 : conflictX₂ ε Δ i S o τ v c ω = 0 :=
        conflictX₂_eq_zero_of_not_isActivated ε Δ i S o τ v c (by simp [isActivated_iff, hv_val])
      rw [h0, Nat.cast_zero] at hω
      linarith [show (0 : ℝ) < (1 / 12 : ℝ) * TSeq ε Δ i ^ (1 - beta ε / 2) by positivity]
    | true =>
      refine Set.mem_biUnion (Finset.mem_univ kv) ⟨by simp [bvSet, hv_val], ?_⟩
      dsimp only [Ev]
      change (1 / 12 : ℝ) * TSeq ε Δ i ^ (1 - beta ε / 2) < fvFun ε Δ i S o τ v c kv ω
      have hX2_eq : (conflictX₂ ε Δ i S o τ v c ω : ℝ) = fvFun ε Δ i S o τ v c kv ω := by
        rw [conflictX₂_decomp ε Δ i S o τ v c ω]
        have hsingle : ∑ kv' : Fin m,
              (bvSet ε Δ i v kv').indicator (fvFun ε Δ i S o τ v c kv') ω =
            (bvSet ε Δ i v kv).indicator (fvFun ε Δ i S o τ v c kv) ω :=
          Finset.sum_eq_single kv
            (fun kv' _ hne ↦ Set.indicator_of_notMem (by simp [bvSet, hv_val, hne.symm]) _)
            (fun h ↦ absurd (Finset.mem_univ kv) h)
        rw [hsingle, Set.indicator_of_mem (by simp [bvSet, hv_val])]
      rw [← hX2_eq]
      exact hω
  have hv_not_U : v ∉ uncolNeighbors G S v :=
    fun h ↦ not_mem_neighborFinset_self v (uncolNeighbors_subset_neighborFinset S v h)
  have hdisj_v : Disjoint (({.inl v} : Finset (TrialIdx V(G) m)) : Set (TrialIdx V(G) m))
      (((uncolNeighbors G S v).image (Sum.inl : V(G) → TrialIdx V(G) m) :
          Finset (TrialIdx V(G) m)) : Set (TrialIdx V(G) m)) := by
    rw [Finset.disjoint_coe, Finset.disjoint_singleton_left]
    simp only [Finset.mem_image, Sum.inl.injEq, exists_eq_right, hv_not_U, not_false_eq_true]
  have hind_block := TauCeti.Probability.indep_blockSigma_of_disjoint
    (stepMeasure_iIndepFun_eval ε Δ i S o τ) (fun _ ↦ .of_discrete) hdisj_v
  have hEv_meas : ∀ kv : Fin m,
      MeasurableSet[TauCeti.Probability.blockSigma (fun idx ω ↦ ω idx)
        (↑((uncolNeighbors G S v).image (Sum.inl : V(G) → TrialIdx V(G) m)) : Set _)]
        (Ev kv) := fun kv ↦ by
    refine measurableSet_blockSigma_of_finset_congr ε Δ i
        ((uncolNeighbors G S v).image Sum.inl) _ fun ω₁ ω₂ h ↦ ?_
    have hFv_eq : fvFun ε Δ i S o τ v c kv ω₁ = fvFun ε Δ i S o τ v c kv ω₂ := by
      dsimp [fvFun]; refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu_eq := h (.inl u) (Finset.mem_image_of_mem _ hu)
      rw [isActivated_congr hu_eq, tentativeColor_congr ε Δ i S hu_eq]
    dsimp only [Ev]; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hFv_eq]
  have hinter_eq : ∀ kv : Fin m,
      μ.real (bvSet ε Δ i v kv ∩ Ev kv) = μ.real (bvSet ε Δ i v kv) * μ.real (Ev kv) := fun kv ↦ by
    have hind_set := hind_block.indepSet_of_measurableSet
      (bvSet_measurableSet ε Δ i v kv) (hEv_meas kv)
    rw [Measure.real_def, hind_set.measure_inter_eq_mul, ENNReal.toReal_mul]; rfl
  have hΔp : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hΔ_pow_pos : 0 < (1 / 4 : ℝ) * (Δ : ℝ) ^ (-Real.log (Δ : ℝ)) := by positivity
  calc μ.real {ω | (1 / 12 : ℝ) * TSeq ε Δ i ^ (1 - beta ε / 2) <
          (conflictX₂ ε Δ i S o τ v c ω : ℝ)}
      ≤ μ.real (⋃ kv ∈ (Finset.univ : Finset (Fin m)), (bvSet ε Δ i v kv ∩ Ev kv)) :=
        measureReal_mono (μ := μ) hX2_sub (measure_ne_top μ _)
    _ ≤ ∑ kv : Fin m, μ.real (bvSet ε Δ i v kv ∩ Ev kv) := measureReal_biUnion_finset_le _ _
    _ = ∑ kv : Fin m, μ.real (bvSet ε Δ i v kv) * μ.real (Ev kv) :=
        Finset.sum_congr rfl fun kv _ ↦ hinter_eq kv
    _ ≤ ∑ kv : Fin m, μ.real (bvSet ε Δ i v kv) * ((1 / 4 : ℝ) * (Δ : ℝ) ^ (-Real.log (Δ : ℝ))) :=
        Finset.sum_le_sum fun kv _ ↦ mul_le_mul_of_nonneg_left
          (fvFun_tail_prob_lt hε hΔ hD hP hL hT hv hc kv).le measureReal_nonneg
    _ = pAct ε Δ * ((1 / 4 : ℝ) * (Δ : ℝ) ^ (-Real.log (Δ : ℝ))) := by
        rw [← Finset.sum_mul, sum_bvSet_measureReal]
    _ < 1 * ((1 / 4 : ℝ) * (Δ : ℝ) ^ (-Real.log (Δ : ℝ))) := by
        have hp10 : pAct ε Δ ≤ 1 / 10 := by
          rw [pAct_eq_of_deltaThreshold_lt hε hΔ]
          exact constK_div_log_le_of_deltaThreshold_lt hε hΔ
        exact mul_lt_mul_of_pos_right (by linarith) hΔ_pow_pos
    _ = (1 / 4 : ℝ) * (Δ : ℝ) ^ (-Real.log (Δ : ℝ)) := one_mul _

/-- For an uncolored vertex `v` and `c ∈ S.lists v` under `P(i)` and
`thresh ε Δ ≤ LSeq ε Δ i, TSeq ε Δ i`, the auxiliary conflict count `tPrimeTotal` concentrates
around its expectation within `(1 / 2) * TSeq ε Δ i ^ (1 - beta ε / 2)` with failure probability
`< Δ ^ (-Real.log Δ)`. -/
theorem measureReal_abs_tPrimeTotal_sub_gt_le [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hcyc : G.NoCycleOfLengthThreeOrFour) {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ}
    (hΔ : deltaThreshold ε < Δ) {o : G.Orientation} {τ : E(G) → ℕ × ℕ}
    (hD : (o.conflictDegree τ : ℝ) ≤ dBound ε Δ) {S : PartialListColoring V(G)}
    (hP : SatisfiesPropertyP ε Δ i o τ S) (hL : thresh ε Δ ≤ LSeq ε Δ i)
    (hT : thresh ε Δ ≤ TSeq ε Δ i) {v : V(G)} (hv : S.color v = none)
    {c : ℕ} (hc : c ∈ S.lists v) :
    (stepMeasure ε Δ i S o τ).real {ω |
      (1 / 2 : ℝ) * TSeq ε Δ i ^ (1 - beta ε / 2) <
        |(tPrimeTotal ε Δ i S o τ ω v c : ℝ) -
          ∫ ω', (tPrimeTotal ε Δ i S o τ ω' v c : ℝ)
            ∂(stepMeasure ε Δ i S o τ)|} <
      (Δ : ℝ) ^ (-Real.log (Δ : ℝ)) := by
  classical
  let μ := stepMeasure ε Δ i S o τ
  have _ := isProbabilityMeasure_stepMeasure ε Δ i S o τ
  have h2 := two_le_of_deltaThreshold_lt hε hΔ
  have hTpos : 0 < TSeq ε Δ i := lt_of_lt_of_le (thresh_pos ε h2) hT
  have hX1_prob := measureReal_abs_conflictX₁_sub_gt_le hcyc hε hΔ hD hP hL hT hv hc
  have hY1_prob := measureReal_abs_conflictY₁_sub_gt_le hcyc hε hΔ hD hP hL hT hv hc
  have hX2_prob := conflictX₂_prob_lt hε hΔ hD hP hL hT hv hc
  have hEX2_le := conflictX₂_integral_le hε hΔ hD hP hL hT hv hc
  have hEX_sandwich : ∫ ω, (conflictX₁ ε Δ i S o τ v c ω : ℝ) ∂μ ≤
        ∫ ω, conflictXReal ε Δ i S o τ v c ω ∂μ ∧
      ∫ ω, conflictXReal ε Δ i S o τ v c ω ∂μ ≤
        (∫ ω, (conflictX₁ ε Δ i S o τ v c ω : ℝ) ∂μ) +
          (∫ ω, (conflictX₂ ε Δ i S o τ v c ω : ℝ) ∂μ) := by
    refine ⟨integral_mono .of_finite .of_finite fun ω ↦ (conflictXReal_sandwich hv c ω).1, ?_⟩
    calc ∫ ω, conflictXReal ε Δ i S o τ v c ω ∂μ
        ≤ ∫ ω, ((conflictX₁ ε Δ i S o τ v c ω : ℝ) + (conflictX₂ ε Δ i S o τ v c ω : ℝ)) ∂μ :=
          integral_mono .of_finite .of_finite fun ω ↦ (conflictXReal_sandwich hv c ω).2
      _ = _ := integral_add .of_finite .of_finite
  have hEY_sandwich : ∫ ω, (conflictY₁ ε Δ i S o τ v c ω : ℝ) ∂μ ≤
        ∫ ω, conflictYReal ε Δ i S o τ v c ω ∂μ ∧
      ∫ ω, conflictYReal ε Δ i S o τ v c ω ∂μ ≤
        (∫ ω, (conflictY₁ ε Δ i S o τ v c ω : ℝ) ∂μ) +
          (∫ ω, (conflictY₂ ε Δ i S o τ v c ω : ℝ) ∂μ) := by
    refine ⟨integral_mono .of_finite .of_finite fun ω ↦ (conflictYReal_sandwich hv c ω).1, ?_⟩
    calc ∫ ω, conflictYReal ε Δ i S o τ v c ω ∂μ
        ≤ ∫ ω, ((conflictY₁ ε Δ i S o τ v c ω : ℝ) + (conflictY₂ ε Δ i S o τ v c ω : ℝ)) ∂μ :=
          integral_mono .of_finite .of_finite fun ω ↦ (conflictYReal_sandwich hv c ω).2
      _ = _ := integral_add .of_finite .of_finite
  have hEY2_le_EX2 : ∫ ω, (conflictY₂ ε Δ i S o τ v c ω : ℝ) ∂μ ≤
      ∫ ω, (conflictX₂ ε Δ i S o τ v c ω : ℝ) ∂μ :=
    integral_mono .of_finite .of_finite (conflictY₂_le_conflictX₂ ε Δ i S o τ v c)
  have hEtPrime : ∫ ω, (tPrimeTotal ε Δ i S o τ ω v c : ℝ) ∂μ =
      (∫ ω, conflictXReal ε Δ i S o τ v c ω ∂μ) - (∫ ω, conflictYReal ε Δ i S o τ v c ω ∂μ) := by
    have hfun : (fun ω ↦ (tPrimeTotal ε Δ i S o τ ω v c : ℝ)) =
        fun ω ↦ conflictXReal ε Δ i S o τ v c ω - conflictYReal ε Δ i S o τ v c ω :=
      funext (tPrimeTotal_eq_conflictXReal_sub_conflictYReal ε Δ i S o τ v c)
    rw [hfun, integral_sub .of_finite .of_finite]
  let Bad₁ := {ω | (1 / 8 : ℝ) * TSeq ε Δ i ^ (1 - beta ε / 2) <
    |(conflictX₁ ε Δ i S o τ v c ω : ℝ) - ∫ ω', (conflictX₁ ε Δ i S o τ v c ω' : ℝ) ∂μ|}
  let Bad₂ := {ω | (1 / 8 : ℝ) * TSeq ε Δ i ^ (1 - beta ε / 2) <
    |(conflictY₁ ε Δ i S o τ v c ω : ℝ) - ∫ ω', (conflictY₁ ε Δ i S o τ v c ω' : ℝ) ∂μ|}
  let Bad₃ := {ω | (1 / 12 : ℝ) * TSeq ε Δ i ^ (1 - beta ε / 2) <
    (conflictX₂ ε Δ i S o τ v c ω : ℝ)}
  have hmain_sub : {ω | (1 / 2 : ℝ) * TSeq ε Δ i ^ (1 - beta ε / 2) <
      |(tPrimeTotal ε Δ i S o τ ω v c : ℝ) -
        ∫ ω', (tPrimeTotal ε Δ i S o τ ω' v c : ℝ) ∂μ|} ⊆ Bad₁ ∪ Bad₂ ∪ Bad₃ := by
    intro ω hω; by_contra hnot
    have h1 : |(conflictX₁ ε Δ i S o τ v c ω : ℝ) -
        ∫ ω', (conflictX₁ ε Δ i S o τ v c ω' : ℝ) ∂μ| ≤
        (1 / 8 : ℝ) * TSeq ε Δ i ^ (1 - beta ε / 2) := le_of_not_gt fun hlt ↦ hnot (.inl (.inl hlt))
    have h2' : |(conflictY₁ ε Δ i S o τ v c ω : ℝ) -
        ∫ ω', (conflictY₁ ε Δ i S o τ v c ω' : ℝ) ∂μ| ≤
        (1 / 8 : ℝ) * TSeq ε Δ i ^ (1 - beta ε / 2) := le_of_not_gt fun hlt ↦ hnot (.inl (.inr hlt))
    have h3 : (conflictX₂ ε Δ i S o τ v c ω : ℝ) ≤
        (1 / 12 : ℝ) * TSeq ε Δ i ^ (1 - beta ε / 2) := le_of_not_gt fun hlt ↦ hnot (.inr hlt)
    have h1_pair := abs_sub_le_iff.mp h1; have h2_pair := abs_sub_le_iff.mp h2'
    have hX2_nn : (0 : ℝ) ≤ (conflictX₂ ε Δ i S o τ v c ω : ℝ) := Nat.cast_nonneg _
    have hY2_nn : (0 : ℝ) ≤ (conflictY₂ ε Δ i S o τ v c ω : ℝ) := Nat.cast_nonneg _
    have hEX2_nn : 0 ≤ ∫ ω', (conflictX₂ ε Δ i S o τ v c ω' : ℝ) ∂μ :=
      integral_nonneg fun _ ↦ Nat.cast_nonneg _
    have hEY2_nn : 0 ≤ ∫ ω', (conflictY₂ ε Δ i S o τ v c ω' : ℝ) ∂μ :=
      integral_nonneg fun _ ↦ Nat.cast_nonneg _
    have hY2_le : (conflictY₂ ε Δ i S o τ v c ω : ℝ) ≤
        (1 / 12 : ℝ) * TSeq ε Δ i ^ (1 - beta ε / 2) :=
      (conflictY₂_le_conflictX₂ ε Δ i S o τ v c ω).trans h3
    have hEY2_le : ∫ ω', (conflictY₂ ε Δ i S o τ v c ω' : ℝ) ∂μ ≤
        (1 / 24 : ℝ) * TSeq ε Δ i ^ (1 - beta ε / 2) := hEY2_le_EX2.trans hEX2_le
    have habs_le : |(tPrimeTotal ε Δ i S o τ ω v c : ℝ) -
        ∫ ω', (tPrimeTotal ε Δ i S o τ ω' v c : ℝ) ∂μ| ≤
        (1 / 2 : ℝ) * TSeq ε Δ i ^ (1 - beta ε / 2) := by
      rw [tPrimeTotal_eq_conflictXReal_sub_conflictYReal, hEtPrime, abs_sub_le_iff]
      have hx_s := conflictXReal_sandwich (o := o) (τ := τ) hv c ω
      have hy_s := conflictYReal_sandwich (o := o) (τ := τ) hv c ω
      have hTpow_nn : 0 ≤ TSeq ε Δ i ^ (1 - beta ε / 2) := Real.rpow_nonneg hTpos.le _
      constructor <;> linarith
    simp only [Set.mem_ofPred_eq] at hω; linarith
  have hu1 := measureReal_union_le (μ := μ) (Bad₁ ∪ Bad₂) Bad₃
  have hu2 := measureReal_union_le (μ := μ) Bad₁ Bad₂
  have hΔp : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hΔ_pow_pos : 0 < (Δ : ℝ) ^ (-Real.log (Δ : ℝ)) := Real.rpow_pos_of_pos hΔp _
  calc μ.real {ω | (1 / 2 : ℝ) * TSeq ε Δ i ^ (1 - beta ε / 2) <
        |(tPrimeTotal ε Δ i S o τ ω v c : ℝ) -
          ∫ ω', (tPrimeTotal ε Δ i S o τ ω' v c : ℝ) ∂μ|}
      ≤ μ.real (Bad₁ ∪ Bad₂ ∪ Bad₃) := measureReal_mono (μ := μ) hmain_sub (measure_ne_top μ _)
    _ ≤ μ.real Bad₁ + μ.real Bad₂ + μ.real Bad₃ := by linarith
    _ < (Δ : ℝ) ^ (-Real.log (Δ : ℝ)) := by linarith

end ConflictConcentration

end Papers.arxiv_2107_04253
