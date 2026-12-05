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

public import PaperLib.Probability.Concentration.MolloyReedTalagrand
public import Papers.arxiv_2107_04253.Expectation

import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Wasteful Colouring List-Size Concentration (`arXiv:2107.04253v1`)

Formalizes Lemma 3.10(a) (``) for Aliaj and Molloy (`arXiv:2107.04253v1`),
along with shared Talagrand concentration and finite-block σ-algebra helpers used for Lemma 3.10(b)
and Lemma 3.11 (``).

## Main declarations

- `measureReal_abs_card_nextLists_sub_gt_le`: Lemma 3.10(a), concentration of the surviving list
  size around its expectation within `LSeq ε Δ i ^ (1 - beta ε / 2)`.

## Source correspondence

- `arXiv:2107.04253v1`, `` (part `a)`):
  `measureReal_abs_card_nextLists_sub_gt_le`.

## Source notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2107_04253

open Set Finset Graph MeasureTheory ProbabilityTheory
open scoped Graph ENNReal

section Helpers

variable {α β : Type*} {G : Graph α β}

private lemma log_nat_pos_conc {Δ : ℕ} (hΔ : 2 ≤ Δ) : 0 < Real.log (Δ : ℝ) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < Δ))

/-- Greedy subset selection: whenever `k ≤ ∑ u ∈ s, w u`, there is `t ⊆ s` of size at most `k`
whose weights sum to at least `k`. -/
lemma exists_subset_sum_ge {ι : Type*} (s : Finset ι) (w : ι → ℕ) {k : ℕ}
    (hk : k ≤ ∑ u ∈ s, w u) :
    ∃ t ⊆ s, t.card ≤ k ∧ k ≤ ∑ u ∈ t, w u := by
  classical
  have hfilt : ∑ u ∈ s.filter (fun u ↦ 0 < w u), w u = ∑ u ∈ s, w u := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun u ↦ 0 < w u)]
    have h0 : ∑ u ∈ s.filter (fun u ↦ ¬ 0 < w u), w u = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        have := (Finset.mem_filter.mp hu).2; omega
    omega
  suffices h : ∀ (s' : Finset ι), (∀ u ∈ s', 0 < w u) → ∀ {k : ℕ}, k ≤ ∑ u ∈ s', w u →
      ∃ t ⊆ s', t.card ≤ k ∧ k ≤ ∑ u ∈ t, w u by
    obtain ⟨t, ht_sub, ht_card, ht_sum⟩ :=
      h (s.filter (fun u ↦ 0 < w u)) (fun u hu ↦ (Finset.mem_filter.mp hu).2) (hfilt.symm ▸ hk)
    exact ⟨t, ht_sub.trans (Finset.filter_subset _ _), ht_card, ht_sum⟩
  intro s' hs'; induction s' using Finset.cons_induction with
  | empty =>
    intro k hk; obtain rfl : k = 0 := by simpa using hk
    exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩
  | cons a s ha ih =>
    intro k hk
    rw [Finset.sum_cons] at hk
    have ha_pos : 0 < w a := hs' a (Finset.mem_cons_self _ _)
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
    · exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    · by_cases hka : k ≤ w a
      · have hk1 : 1 ≤ k := hk_pos
        exact ⟨{a}, Finset.singleton_subset_iff.mpr (Finset.mem_cons_self _ _),
          by simpa using hk1, by simpa using hka⟩
      · push Not at hka
        obtain ⟨t', ht'_sub, ht'_card, ht'_sum⟩ :=
          ih (fun u hu ↦ hs' u (Finset.mem_cons_of_mem hu)) (by omega : k - w a ≤ ∑ u ∈ s, w u)
        have ha_not : a ∉ t' := fun h ↦ ha (ht'_sub h)
        refine ⟨insert a t', Finset.insert_subset_iff.mpr
          ⟨Finset.mem_cons_self _ _, ht'_sub.trans (Finset.subset_cons _)⟩, ?_, ?_⟩
        · exact (Finset.card_insert_le a t').trans (by omega)
        · rw [Finset.sum_insert ha_not]; omega

/-- Cardinality difference bound `(F₁.card : ℝ) - (F₂.card : ℝ) ≤ (A.card : ℝ)` when
`F₁ \ F₂ ⊆ A`. -/
lemma card_sdiff_bound_of_subset {ι : Type*} [DecidableEq ι] (F₁ F₂ A : Finset ι)
    (hsub : F₁ \ F₂ ⊆ A) :
    (F₁.card : ℝ) - (F₂.card : ℝ) ≤ (A.card : ℝ) := by
  have hunion : F₁ ⊆ F₂ ∪ A := by
    intro x hx
    by_cases hx2 : x ∈ F₂
    · exact Finset.mem_union_left _ hx2
    · exact Finset.mem_union_right _ (hsub (Finset.mem_sdiff.mpr ⟨hx, hx2⟩))
  have hle : F₁.card ≤ F₂.card + A.card :=
    (Finset.card_le_card hunion).trans (Finset.card_union_le F₂ A)
  have hleR : (F₁.card : ℝ) ≤ (F₂.card : ℝ) + (A.card : ℝ) := by exact_mod_cast hle
  linarith

/-- Any function on the step product space depending only on coordinates in `S` is measurable
with respect to `TauCeti.Probability.blockSigma` over `S`. -/
lemma measurable_blockSigma_of_finset_congr [Finite V(G)] (ε : ℝ) (Δ i : ℕ)
    (S : Finset (TrialIdx V(G) (truncSize ε Δ i))) {γ : Type*} [MeasurableSpace γ]
    (f : (∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx) → γ)
    (hf : ∀ ω₁ ω₂, (∀ idx ∈ S, ω₁ idx = ω₂ idx) → f ω₁ = f ω₂) :
    Measurable[TauCeti.Probability.blockSigma (fun idx ω ↦ ω idx) (S : Set _)] f := by
  classical
  let _ : Fintype S := Fintype.ofFinite _
  rw [TauCeti.Probability.blockSigma_coe_eq_comap_finset_restrict]
  let defCoord : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx
    | .inl _ => (false, ⟨0, truncSize_pos ε Δ i⟩)
    | .inr _ => false
  let g : (∀ idx : S, TrialCoord (truncSize ε Δ i) idx.1) → γ := fun r ↦
    f fun idx ↦ if h : idx ∈ S then r ⟨idx, h⟩ else defCoord idx
  have hcomp : f = g ∘ (fun ω ↦ S.restrict (fun idx ↦ ω idx)) := by
    ext ω
    dsimp [g, Function.comp, Finset.restrict]
    exact hf _ _ fun idx hidx ↦ by simp [hidx]
  rw [hcomp]
  exact Measurable.comp .of_discrete (Measurable.of_comap_le le_rfl)

/-- Any event on the step product space determined by coordinates in `S` is measurable with respect
to `TauCeti.Probability.blockSigma` over `S`. -/
lemma measurableSet_blockSigma_of_finset_congr [Finite V(G)] (ε : ℝ) (Δ i : ℕ)
    (S : Finset (TrialIdx V(G) (truncSize ε Δ i)))
    (A : Set (∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx))
    (hA : ∀ ω₁ ω₂, (∀ idx ∈ S, ω₁ idx = ω₂ idx) → (ω₁ ∈ A ↔ ω₂ ∈ A)) :
    MeasurableSet[TauCeti.Probability.blockSigma (fun idx ω ↦ ω idx) (S : Set _)] A := by
  classical
  have hmeas : Measurable[TauCeti.Probability.blockSigma (fun idx ω ↦ ω idx) (S : Set _)]
      (fun ω ↦ decide (ω ∈ A)) :=
    measurable_blockSigma_of_finset_congr ε Δ i S (fun ω ↦ decide (ω ∈ A)) fun ω₁ ω₂ h ↦ by
      simp [hA ω₁ ω₂ h]
  have heq : A = (fun ω ↦ decide (ω ∈ A)) ⁻¹' {true} := by ext ω; simp
  rw [heq]
  exact MeasurableSet.preimage .of_discrete hmeas

/-- Mutual independence of the coordinate evaluation maps under `stepMeasure`. -/
lemma stepMeasure_iIndepFun_eval [Finite V(G)] (ε : ℝ) (Δ i : ℕ)
    (S : PartialListColoring V(G)) (o : G.Orientation) (τ : E(G) → ℕ × ℕ) :
    iIndepFun (fun idx (ω : ∀ j, TrialCoord (truncSize ε Δ i) j) ↦ ω idx)
      (stepMeasure ε Δ i S o τ) := by
  let _ : Fintype (TrialIdx V(G) (truncSize ε Δ i)) := Fintype.ofFinite _
  rw [stepMeasure_eq_pi]
  exact iIndepFun_pi (X := fun idx y ↦ y) (fun _ ↦ .of_discrete)

/-- Shared Molloy–Reed Talagrand concentration wrapper for `ℕ`-valued observables bounded by
`TSeq ε Δ i` with coordinatewise bounded differences `TSeq ε Δ i ^ (1 / 2 - beta ε)` and
`3 * k`-coordinate certificates. -/
lemma talagrand_r_three_bound [Finite V(G)] {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ}
    (hΔ : deltaThreshold ε < Δ) (S : PartialListColoring V(G)) (o : G.Orientation)
    (τ : E(G) → ℕ × ℕ) (hT : thresh ε Δ ≤ TSeq ε Δ i)
    (fNat : (∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx) → ℕ)
    (hf_le : ∀ ω, (fNat ω : ℝ) ≤ TSeq ε Δ i)
    (hf_bd : HasBoundedDifferences (fun ω ↦ (fNat ω : ℝ))
      (fun _ ↦ TSeq ε Δ i ^ (1 / 2 - beta ε)))
    (hf_cert : ∀ ω (k : ℕ), k ≤ fNat ω →
      ∃ J : Finset (TrialIdx V(G) (truncSize ε Δ i)), J.card ≤ 3 * k ∧
        ∀ ω', (∀ idx ∈ J, ω' idx = ω idx) → k ≤ fNat ω') :
    (stepMeasure ε Δ i S o τ).real {ω |
      (1 / 8 : ℝ) * TSeq ε Δ i ^ (1 - beta ε / 2) <
        |(fNat ω : ℝ) - ∫ ω', (fNat ω' : ℝ) ∂(stepMeasure ε Δ i S o τ)|} <
      (1 / 4 : ℝ) * (Δ : ℝ) ^ (-Real.log (Δ : ℝ)) := by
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
  set E := ∫ ω, (fNat ω : ℝ) ∂μ
  have hE_nn : 0 ≤ E := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have hE_le : E ≤ TSeq ε Δ i := by
    calc E ≤ ∫ _ : ∀ idx : TrialIdx V(G) m, TrialCoord m idx, TSeq ε Δ i ∂μ :=
          integral_mono .of_finite .of_finite hf_le
      _ = TSeq ε Δ i := by rw [integral_const, probReal_univ, one_smul]
  set t := (1 / 16 : ℝ) * TSeq ε Δ i ^ (1 - beta ε / 2)
  have ht_nn : 0 ≤ t := by positivity
  have hthresh_le : t + 20 * qT * Real.sqrt (6 * E) +
      64 * qT ^ 2 * 6 ≤ (1 / 8 : ℝ) * TSeq ε Δ i ^ (1 - beta ε / 2) := by
    have hE_scaled : 6 * E ≤ ((5 / 2 : ℝ) * TSeq ε Δ i ^ (1 / 2 : ℝ)) ^ 2 := by
      have hsq : ((5 / 2 : ℝ) * TSeq ε Δ i ^ (1 / 2 : ℝ)) ^ 2 = (25 / 4 : ℝ) * TSeq ε Δ i := by
        rw [mul_pow]; norm_num
        rw [← Real.rpow_natCast (TSeq ε Δ i ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hTpos.le]
        norm_num
      rw [hsq]; linarith
    have hsqrt_le : Real.sqrt (6 * E) ≤ (5 / 2 : ℝ) * TSeq ε Δ i ^ (1 / 2 : ℝ) :=
      (Real.sqrt_le_sqrt hE_scaled).trans_eq (Real.sqrt_sq (by positivity))
    have hq_sqrt : 20 * qT * Real.sqrt (6 * E) ≤ 50 * TSeq ε Δ i ^ (1 - beta ε) := by
      calc 20 * qT * Real.sqrt (6 * E)
          ≤ 20 * qT * ((5 / 2 : ℝ) * TSeq ε Δ i ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ = 50 * (TSeq ε Δ i ^ (1 / 2 - beta ε) * TSeq ε Δ i ^ (1 / 2 : ℝ)) := by
            dsimp [qT]; ring
        _ = 50 * TSeq ε Δ i ^ (1 - beta ε) := by
            rw [← Real.rpow_add hTpos]; congr 2; ring
    have hq_sq : 64 * qT ^ 2 * 6 ≤ 384 * TSeq ε Δ i ^ (1 - 2 * beta ε) := by
      have hpow : qT ^ 2 = TSeq ε Δ i ^ (1 - 2 * beta ε) := by
        dsimp [qT]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hTpos.le]; congr 1; ring
      rw [hpow]; linarith
    have hc1 := (thresh_concentration_bounds hε hΔ hT).1
    dsimp [t]; linarith
  have hexp_le : 4 * Real.exp (-(t ^ 2) / (8 * qT ^ 2 * 6 * (E + t))) ≤
      4 * Real.exp (-TSeq ε Δ i ^ beta ε / 24576) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    have ht_le_T : t ≤ TSeq ε Δ i :=
      (mul_le_of_le_one_left (Real.rpow_nonneg hTpos.le _) (by norm_num)).trans
        (Real.rpow_le_self_of_one_le hT1 (by linarith))
    have hEt_le : E + t ≤ 2 * TSeq ε Δ i := by linarith
    have hq_sq : qT ^ 2 = TSeq ε Δ i ^ (1 - 2 * beta ε) := by
      dsimp [qT]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hTpos.le]; congr 1; ring
    have hden_pos : 0 < 8 * qT ^ 2 * 6 * (E + t) := by
      have : 0 < qT := lt_of_lt_of_le zero_lt_one hqT1
      positivity
    have hden_le : 8 * qT ^ 2 * 6 * (E + t) ≤ 96 * TSeq ε Δ i ^ (2 - 2 * beta ε) := by
      have hmul : 96 * (TSeq ε Δ i ^ (1 - 2 * beta ε) * TSeq ε Δ i) =
          96 * TSeq ε Δ i ^ (2 - 2 * beta ε) := by
        conv_lhs => rhs; rhs; rw [← Real.rpow_one (TSeq ε Δ i)]
        rw [← Real.rpow_add hTpos]; congr 2; ring
      calc 8 * qT ^ 2 * 6 * (E + t)
          ≤ 8 * qT ^ 2 * 6 * (2 * TSeq ε Δ i) :=
            mul_le_mul_of_nonneg_left hEt_le (by positivity)
        _ = 96 * (TSeq ε Δ i ^ (1 - 2 * beta ε) * TSeq ε Δ i) := by rw [hq_sq]; ring
        _ = 96 * TSeq ε Δ i ^ (2 - 2 * beta ε) := hmul
    have ht_sq : t ^ 2 = (1 / 256 : ℝ) * TSeq ε Δ i ^ (2 - beta ε) := by
      dsimp [t]; rw [mul_pow]; norm_num
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hTpos.le]; congr 2; ring
    have hsplit : TSeq ε Δ i ^ (2 - beta ε) =
        TSeq ε Δ i ^ beta ε * TSeq ε Δ i ^ (2 - 2 * beta ε) := by
      rw [← Real.rpow_add hTpos]; congr 1; ring
    have hfrac : TSeq ε Δ i ^ beta ε / 24576 ≤ t ^ 2 / (8 * qT ^ 2 * 6 * (E + t)) := by
      rw [div_le_div_iff₀ (by norm_num) hden_pos, ht_sq, hsplit]
      have h1 : TSeq ε Δ i ^ beta ε * (8 * qT ^ 2 * 6 * (E + t)) ≤
          TSeq ε Δ i ^ beta ε * (96 * TSeq ε Δ i ^ (2 - 2 * beta ε)) :=
        mul_le_mul_of_nonneg_left hden_le (Real.rpow_nonneg hTpos.le _)
      have h2' : 0 ≤ TSeq ε Δ i ^ beta ε * TSeq ε Δ i ^ (2 - 2 * beta ε) := by positivity
      linarith
    rw [neg_div]; linarith
  have htal := @talagrand_expectation_two_sided_nat_discrete _ _ _ _ _ _
    (stepCoordMeasure ε Δ i S o τ)
    (fun idx ↦ isProbabilityMeasure_stepCoordMeasure ε Δ i S o τ idx)
    fNat qT 3 hqT1 (by norm_num) hf_bd hf_cert t ht_nn
  rw [← stepMeasure_eq_pi ε Δ i S o τ, show (2 * (3 : ℕ) : ℝ) = 6 by norm_num] at htal
  have hsub_set : {ω | (1 / 8 : ℝ) * TSeq ε Δ i ^ (1 - beta ε / 2) < |(fNat ω : ℝ) - E|} ⊆
      {ω | t + 20 * qT * Real.sqrt (6 * E) + 64 * qT ^ 2 * 6 < |(fNat ω : ℝ) - E|} :=
    fun _ hω ↦ hthresh_le.trans_lt hω
  exact (measureReal_mono (μ := μ) hsub_set (measure_ne_top μ _)).trans_lt
    ((htal.trans hexp_le).trans_lt (thresh_concentration_bounds hε hΔ hT).2.1)

end Helpers

/-! ### 1. Lemma 3.10(a): List-Size Concentration -/

section ListConcentration

variable {α β : Type*} {G : Graph α β}

/-- For an uncolored vertex `v` under `P(i)` and `thresh ε Δ ≤ LSeq ε Δ i`, the post-iteration
list size concentrates around its expectation within `LSeq ε Δ i ^ (1 - beta ε / 2)` with failure
probability `< Δ ^ (-Real.log Δ)`. -/
theorem measureReal_abs_card_nextLists_sub_gt_le [Finite V(G)] [Finite E(G)]
    {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ} (hΔ : deltaThreshold ε < Δ)
    {o : G.Orientation} {τ : E(G) → ℕ × ℕ} (hD : (o.conflictDegree τ : ℝ) ≤ dBound ε Δ)
    {S : PartialListColoring V(G)} (hP : SatisfiesPropertyP ε Δ i o τ S)
    (hL : thresh ε Δ ≤ LSeq ε Δ i) {v : V(G)} (hv : S.color v = none) :
    (stepMeasure ε Δ i S o τ).real {ω |
      LSeq ε Δ i ^ (1 - beta ε / 2) <
        |(((nextState ε Δ i S o τ ω).lists v).card : ℝ) -
          ∫ ω', (((nextState ε Δ i S o τ ω').lists v).card : ℝ)
            ∂(stepMeasure ε Δ i S o τ)|} <
      (Δ : ℝ) ^ (-Real.log (Δ : ℝ)) := by
  classical
  let m := truncSize ε Δ i
  let μ := stepMeasure ε Δ i S o τ
  let _ : Fintype (TrialIdx V(G) m) := Fintype.ofFinite _
  have _ := isProbabilityMeasure_stepMeasure ε Δ i S o τ
  have h2 := two_le_of_deltaThreshold_lt hε hΔ
  have hth1000 := one_thousand_le_thresh_of_deltaThreshold_lt hε hΔ
  have hLpos : 0 < LSeq ε Δ i := lt_of_lt_of_le (thresh_pos ε h2) hL
  have hL1 : 1 ≤ LSeq ε Δ i := by linarith
  have hβ0 := beta_pos hε; have hβ2 := beta_lt_half hε
  have hcard := truncSize_le_card_lists_of_propertyP hP hLpos hv
  let keptPred : (∀ idx : TrialIdx V(G) m, TrialCoord m idx) → Fin m → Prop := fun ω k ↦
    ω (.inr (v, k)) = true ∧
      ∀ w ∈ uncolNeighbors G S v,
        ¬ (isActivated ω w ∧
          hasConstraint o τ v w (slotColor ε Δ i S v k) (tentativeColor ε Δ i S ω w))
  let droppedNat : (∀ idx : TrialIdx V(G) m, TrialCoord m idx) → ℕ := fun ω ↦
    m - ((nextState ε Δ i S o τ ω).lists v).card
  have hsum_m : ∀ ω, ((nextState ε Δ i S o τ ω).lists v).card + droppedNat ω = m := by
    intro ω
    have hle : ((nextState ε Δ i S o τ ω).lists v).card ≤ m := by
      rw [nextState_lists, card_nextLists_eq_card_filter ε Δ i S o τ ω hv hcard]
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)
    exact Nat.add_sub_of_le hle
  have hdropped_filter : ∀ ω, droppedNat ω =
      ((Finset.univ : Finset (Fin m)).filter (fun k ↦ ¬ keptPred ω k)).card := by
    intro ω
    have h1 := hsum_m ω
    have h2' : ((nextState ε Δ i S o τ ω).lists v).card =
        ((Finset.univ : Finset (Fin m)).filter (keptPred ω)).card := by
      rw [nextState_lists, card_nextLists_eq_card_filter ε Δ i S o τ ω hv hcard]
    have hpart : ((Finset.univ : Finset (Fin m)).filter (fun k ↦ ¬ keptPred ω k)).card +
        ((Finset.univ : Finset (Fin m)).filter (keptPred ω)).card = m := by
      have hsdiff : (Finset.univ : Finset (Fin m)).filter (fun k ↦ ¬ keptPred ω k) =
          Finset.univ \ (Finset.univ : Finset (Fin m)).filter (keptPred ω) := by
        ext k; simp
      rw [hsdiff, Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _), Finset.card_fin]
    omega
  set q := LSeq ε Δ i ^ (1 / 2 - beta ε)
  have hq1 : 1 ≤ q := Real.one_le_rpow hL1 (by linarith)
  have hbd : HasBoundedDifferences (fun ω ↦ (droppedNat ω : ℝ)) (fun _ ↦ q) := by
    rw [hasBoundedDifferences_iff]
    intro idx ω₁ ω₂ hdiff
    have hsdiff_bound : ∀ x₁ x₂ : ∀ j : TrialIdx V(G) m, TrialCoord m j,
        (∀ j, j ≠ idx → x₁ j = x₂ j) →
        (droppedNat x₁ : ℝ) - (droppedNat x₂ : ℝ) ≤ q := by
      intro x₁ x₂ hagree
      rw [hdropped_filter x₁, hdropped_filter x₂]
      let F₁ : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter (fun k ↦ ¬ keptPred x₁ k)
      let F₂ : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter (fun k ↦ ¬ keptPred x₂ k)
      change (F₁.card : ℝ) - (F₂.card : ℝ) ≤ q
      cases idx with
      | inr ws =>
        rcases ws with ⟨w, s⟩
        by_cases hwv : w = v
        · subst hwv
          refine (card_sdiff_bound_of_subset F₁ F₂ {s} fun k hk ↦ ?_).trans (by simp [hq1])
          simp only [F₁, F₂, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
            true_and, not_not] at hk
          rw [Finset.mem_singleton]
          by_contra hks
          apply hk.1
          refine ⟨?_, fun u hu ↦ ?_⟩
          · rw [hagree (.inr (w, k)) (by simp [hks])]; exact hk.2.1
          · have hu_eq := hagree (.inl u) (by simp)
            rw [isActivated_congr hu_eq, tentativeColor_congr ε Δ i S hu_eq]
            exact hk.2.2 u hu
        · have heq : F₁ = F₂ := by
            ext k
            simp only [F₁, F₂, Finset.mem_filter, Finset.mem_univ, true_and, keptPred]
            have hk_eq := hagree (.inr (v, k)) (by simp [Ne.symm hwv])
            rw [hk_eq]
            refine not_congr (and_congr_right fun _ ↦ forall₂_congr fun u _ ↦ ?_)
            have hu_eq := hagree (.inl u) (by simp)
            rw [isActivated_congr hu_eq, tentativeColor_congr ε Δ i S hu_eq]
          rw [heq]; simp [(zero_le_one.trans hq1)]
      | inl u =>
        by_cases hu : u ∈ uncolNeighbors G S v
        · obtain ⟨hadj_vu, hu_col⟩ := mem_uncolNeighbors.mp hu
          let A_rem : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter fun k ↦
            isActivated x₁ u ∧
              hasConstraint o τ v u (slotColor ε Δ i S v k) (tentativeColor ε Δ i S x₁ u)
          have hsub : F₁ \ F₂ ⊆ A_rem := by
            intro k hk
            simp only [F₁, F₂, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
              true_and, not_not] at hk
            simp only [A_rem, Finset.mem_filter, Finset.mem_univ, true_and]
            by_contra hnot
            apply hk.1
            refine ⟨?_, fun w hw ↦ ?_⟩
            · rw [hagree (.inr (v, k)) (by simp)]; exact hk.2.1
            · by_cases hwu : w = u
              · subst hwu; exact hnot
              · have hw_eq := hagree (.inl w) (by simp [hwu])
                rw [isActivated_congr hw_eq, tentativeColor_congr ε Δ i S hw_eq]
                exact hk.2.2 w hw
          refine (card_sdiff_bound_of_subset F₁ F₂ A_rem hsub).trans ?_
          by_cases hact : isActivated x₁ u
          · have hA_sub : A_rem ⊆ (Finset.univ : Finset (Fin m)).filter fun k ↦
                hasConstraint o τ u v (tentativeColor ε Δ i S x₁ u) (slotColor ε Δ i S v k) := by
              intro k hk
              simp only [A_rem, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
              exact hasConstraint_comm.mp hk.2
            have hadj_uv : G.Adj u.1 v.1 := (G.adj_comm v.1 u.1).1 hadj_vu
            have hcard_le : (A_rem.card : ℝ) ≤
                (tParam (truncState ε Δ i S) o τ u v (tentativeColor ε Δ i S x₁ u) : ℝ) := by
              rw [tParam_truncState_eq_card_filter ε Δ i S o τ u v _ hadj_uv hv hcard]
              exact_mod_cast Finset.card_le_card hA_sub
            have ht_le : (tParam (truncState ε Δ i S) o τ u v (tentativeColor ε Δ i S x₁ u) : ℝ) ≤
                (tParam S o τ u v (tentativeColor ε Δ i S x₁ u) : ℝ) := by
              exact_mod_cast tParam_truncState_le ε Δ i S o τ u v _
            exact hcard_le.trans (ht_le.trans (tParam_le_rpow_half_sub_beta hε h2 hD S u v _ hL))
          · have hA_emp : A_rem = ∅ := by
              ext k
              simp only [A_rem, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.notMem_empty, iff_false]
              exact fun h ↦ hact h.1
            have hA0 : A_rem.card = 0 := Finset.card_eq_zero.mpr hA_emp
            rw [hA0]; simp [(zero_le_one.trans hq1)]
        · have heq : F₁ = F₂ := by
            ext k
            simp only [F₁, F₂, Finset.mem_filter, Finset.mem_univ, true_and, keptPred]
            rw [hagree (.inr (v, k)) (by simp)]
            refine not_congr (and_congr_right fun _ ↦ forall₂_congr fun w hw ↦ ?_)
            have hwu : w ≠ u := fun h ↦ hu (h ▸ hw)
            have hw_eq := hagree (.inl w) (by simp [hwu])
            rw [isActivated_congr hw_eq, tentativeColor_congr ε Δ i S hw_eq]
          rw [heq]; simp [(zero_le_one.trans hq1)]
    exact abs_sub_le_iff.mpr ⟨hsdiff_bound ω₁ ω₂ hdiff,
      hsdiff_bound ω₂ ω₁ fun j hj ↦ (hdiff j hj).symm⟩
  have hcert : ∀ ω (k : ℕ), k ≤ droppedNat ω →
      ∃ J : Finset (TrialIdx V(G) m), J.card ≤ 2 * k ∧
        ∀ ω' : ∀ idx : TrialIdx V(G) m, TrialCoord m idx,
          (∀ idx ∈ J, ω' idx = ω idx) → k ≤ droppedNat ω' := by
    intro ω k hk
    rw [hdropped_filter ω] at hk
    obtain ⟨K, hK_sub, hK_card⟩ := Finset.exists_subset_card_eq hk
    let coordOf : Fin m → TrialIdx V(G) m := fun s ↦
      if h : ω (.inr (v, s)) = true ∧
          ∃ w ∈ uncolNeighbors G S v, isActivated ω w ∧
            hasConstraint o τ v w (slotColor ε Δ i S v s) (tentativeColor ε Δ i S ω w) then
        .inl (Classical.choose h.2)
      else .inr (v, s)
    refine ⟨K.image coordOf, ?_, ?_⟩
    · exact Finset.card_image_le.trans (by omega)
    · intro ω' hagree
      rw [hdropped_filter ω', ← hK_card]
      refine Finset.card_le_card fun s hs ↦ ?_
      have hsF := hK_sub hs
      rw [Finset.mem_filter] at hsF ⊢
      refine ⟨Finset.mem_univ s, ?_⟩
      by_cases hcoin : ω (.inr (v, s)) = true
      · by_cases hw : ∃ w ∈ uncolNeighbors G S v, isActivated ω w ∧
            hasConstraint o τ v w (slotColor ε Δ i S v s) (tentativeColor ε Δ i S ω w)
        · have hcond : ω (.inr (v, s)) = true ∧
              ∃ w ∈ uncolNeighbors G S v, isActivated ω w ∧
                hasConstraint o τ v w (slotColor ε Δ i S v s) (tentativeColor ε Δ i S ω w) :=
            ⟨hcoin, hw⟩
          have hcoord : coordOf s = .inl (Classical.choose hw) := dite_eq_left hcond
          have hmemJ : (.inl (Classical.choose hw) : TrialIdx V(G) m) ∈ K.image coordOf :=
            hcoord ▸ Finset.mem_image_of_mem coordOf hs
          have hspec := Classical.choose_spec hw
          have heq := hagree _ hmemJ
          intro hkept
          exact hkept.2 _ hspec.1
            ⟨(isActivated_congr heq).mpr hspec.2.1,
              tentativeColor_congr ε Δ i S heq ▸ hspec.2.2⟩
        · exfalso; apply hsF.2; refine ⟨hcoin, fun w hwm hact ↦ hw ⟨w, hwm, hact⟩⟩
      · have hcond : ¬ (ω (.inr (v, s)) = true ∧
            ∃ w ∈ uncolNeighbors G S v, isActivated ω w ∧
              hasConstraint o τ v w (slotColor ε Δ i S v s) (tentativeColor ε Δ i S ω w)) :=
          fun h ↦ hcoin h.1
        have hcoord : coordOf s = .inr (v, s) := dite_eq_right hcond
        have hmemJ : (.inr (v, s) : TrialIdx V(G) m) ∈ K.image coordOf :=
          hcoord ▸ Finset.mem_image_of_mem coordOf hs
        have heq := hagree _ hmemJ
        intro hkept; exact hcoin (heq ▸ hkept.1)
  have hint_sum : (∫ ω, (((nextState ε Δ i S o τ ω).lists v).card : ℝ) ∂μ) +
      (∫ ω, (droppedNat ω : ℝ) ∂μ) = (m : ℝ) := by
    rw [← integral_add .of_finite .of_finite]
    have hpt : (fun ω ↦ (((nextState ε Δ i S o τ ω).lists v).card : ℝ) + (droppedNat ω : ℝ)) =
        fun _ ↦ (m : ℝ) := by
      ext ω; exact_mod_cast hsum_m ω
    rw [hpt, integral_const, probReal_univ, one_smul]
  have hint_card := integral_card_nextLists hε hΔ hD hP hL hv
  set E := ∫ ω, (droppedNat ω : ℝ) ∂μ
  have hE_nn : 0 ≤ E := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have hm_lt : (m : ℝ) < LSeq ε Δ i + 1 := by
    dsimp [m]; rw [truncSize_eq_ceil_of_pos hLpos]
    exact Nat.ceil_lt_add_one hLpos.le
  have hE_le : E ≤ LSeq ε Δ i + 1 := by
    have hlk : 0 ≤ LSeq ε Δ i * keepSeq ε Δ i := mul_nonneg hLpos.le (keepSeq_nonneg ε Δ i)
    linarith
  set t := (7 / 8 : ℝ) * LSeq ε Δ i ^ (1 - beta ε / 2)
  have ht_nn : 0 ≤ t := by positivity
  have hthresh_le : t + 20 * q * Real.sqrt (4 * E) +
      64 * q ^ 2 * 4 ≤ LSeq ε Δ i ^ (1 - beta ε / 2) := by
    have hE_scaled : 4 * E ≤ ((5 / 2 : ℝ) * LSeq ε Δ i ^ (1 / 2 : ℝ)) ^ 2 := by
      have hsq : ((5 / 2 : ℝ) * LSeq ε Δ i ^ (1 / 2 : ℝ)) ^ 2 = (25 / 4 : ℝ) * LSeq ε Δ i := by
        rw [mul_pow]; norm_num
        rw [← Real.rpow_natCast (LSeq ε Δ i ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hLpos.le]
        norm_num
      rw [hsq]; linarith
    have hsqrt_le : Real.sqrt (4 * E) ≤ (5 / 2 : ℝ) * LSeq ε Δ i ^ (1 / 2 : ℝ) :=
      (Real.sqrt_le_sqrt hE_scaled).trans_eq (Real.sqrt_sq (by positivity))
    have hq_sqrt : 20 * q * Real.sqrt (4 * E) ≤ 50 * LSeq ε Δ i ^ (1 - beta ε) := by
      calc 20 * q * Real.sqrt (4 * E)
          ≤ 20 * q * ((5 / 2 : ℝ) * LSeq ε Δ i ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ = 50 * (LSeq ε Δ i ^ (1 / 2 - beta ε) * LSeq ε Δ i ^ (1 / 2 : ℝ)) := by dsimp [q]; ring
        _ = 50 * LSeq ε Δ i ^ (1 - beta ε) := by
            rw [← Real.rpow_add hLpos]; congr 2; ring
    have hq_sq : 64 * q ^ 2 * 4 ≤ 384 * LSeq ε Δ i ^ (1 - 2 * beta ε) := by
      have hpow : q ^ 2 = LSeq ε Δ i ^ (1 - 2 * beta ε) := by
        dsimp [q]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hLpos.le]; congr 1; ring
      rw [hpow]
      nlinarith [Real.rpow_nonneg hLpos.le (1 - 2 * beta ε)]
    have hc1 := (thresh_concentration_bounds hε hΔ hL).1
    have hLpow_nn : 0 ≤ LSeq ε Δ i ^ (1 - beta ε / 2) := Real.rpow_nonneg hLpos.le _
    dsimp [t]; linarith
  have hexp_le : 4 * Real.exp (-(t ^ 2) / (8 * q ^ 2 * 4 * (E + t))) ≤
      4 * Real.exp (-LSeq ε Δ i ^ beta ε / 4096) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    have ht_le_L : t ≤ (7 / 8 : ℝ) * LSeq ε Δ i :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hL1 (by linarith)) (by norm_num)
    have hEt_le : E + t ≤ 2 * LSeq ε Δ i := by linarith
    have hq_sq : q ^ 2 = LSeq ε Δ i ^ (1 - 2 * beta ε) := by
      dsimp [q]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hLpos.le]; congr 1; ring
    have hden_pos : 0 < 8 * q ^ 2 * 4 * (E + t) := by
      have : 0 < q := lt_of_lt_of_le zero_lt_one hq1
      positivity
    have hden_le : 8 * q ^ 2 * 4 * (E + t) ≤ 64 * LSeq ε Δ i ^ (2 - 2 * beta ε) := by
      have hmul : 64 * (LSeq ε Δ i ^ (1 - 2 * beta ε) * LSeq ε Δ i) =
          64 * LSeq ε Δ i ^ (2 - 2 * beta ε) := by
        conv_lhs => rhs; rhs; rw [← Real.rpow_one (LSeq ε Δ i)]
        rw [← Real.rpow_add hLpos]; congr 2; ring
      calc 8 * q ^ 2 * 4 * (E + t)
          ≤ 8 * q ^ 2 * 4 * (2 * LSeq ε Δ i) :=
            mul_le_mul_of_nonneg_left hEt_le (by positivity)
        _ = 64 * (LSeq ε Δ i ^ (1 - 2 * beta ε) * LSeq ε Δ i) := by rw [hq_sq]; ring
        _ = 64 * LSeq ε Δ i ^ (2 - 2 * beta ε) := hmul
    have ht_sq : t ^ 2 = (49 / 64 : ℝ) * LSeq ε Δ i ^ (2 - beta ε) := by
      dsimp [t]; rw [mul_pow]; norm_num
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hLpos.le]; congr 2; ring
    have hsplit : LSeq ε Δ i ^ (2 - beta ε) =
        LSeq ε Δ i ^ beta ε * LSeq ε Δ i ^ (2 - 2 * beta ε) := by
      rw [← Real.rpow_add hLpos]; congr 1; ring
    have hfrac : LSeq ε Δ i ^ beta ε / 4096 ≤ t ^ 2 / (8 * q ^ 2 * 4 * (E + t)) := by
      rw [div_le_div_iff₀ (by norm_num) hden_pos, ht_sq, hsplit]
      have h1 : LSeq ε Δ i ^ beta ε * (8 * q ^ 2 * 4 * (E + t)) ≤
          LSeq ε Δ i ^ beta ε * (64 * LSeq ε Δ i ^ (2 - 2 * beta ε)) :=
        mul_le_mul_of_nonneg_left hden_le (Real.rpow_nonneg hLpos.le _)
      have h2' : 0 ≤ LSeq ε Δ i ^ beta ε * LSeq ε Δ i ^ (2 - 2 * beta ε) := by positivity
      have h3' : 1 * (LSeq ε Δ i ^ beta ε * LSeq ε Δ i ^ (2 - 2 * beta ε)) ≤
          (49 / 64 : ℝ) * (LSeq ε Δ i ^ beta ε * LSeq ε Δ i ^ (2 - 2 * beta ε)) * 4096 := by
        nlinarith
      linarith
    rw [neg_div]; linarith
  have htal := @talagrand_expectation_two_sided_nat_discrete _ _ _ _ _ _
    (stepCoordMeasure ε Δ i S o τ)
    (fun idx ↦ isProbabilityMeasure_stepCoordMeasure ε Δ i S o τ idx)
    droppedNat q 2 hq1 (by norm_num) hbd hcert t ht_nn
  rw [← stepMeasure_eq_pi ε Δ i S o τ, show (2 * (2 : ℕ) : ℝ) = 4 by norm_num] at htal
  have hsub_set : {ω | LSeq ε Δ i ^ (1 - beta ε / 2) <
        |(((nextState ε Δ i S o τ ω).lists v).card : ℝ) -
          ∫ ω', (((nextState ε Δ i S o τ ω').lists v).card : ℝ) ∂μ|} ⊆
      {ω | t + 20 * q * Real.sqrt (4 * E) + 64 * q ^ 2 * 4 < |(droppedNat ω : ℝ) - E|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have habs_eq : |(((nextState ε Δ i S o τ ω).lists v).card : ℝ) -
        ∫ ω', (((nextState ε Δ i S o τ ω').lists v).card : ℝ) ∂μ| =
        |(droppedNat ω : ℝ) - E| := by
      have h1 : (((nextState ε Δ i S o τ ω).lists v).card : ℝ) + (droppedNat ω : ℝ) = (m : ℝ) := by
        exact_mod_cast hsum_m ω
      have hdiff_eq : (((nextState ε Δ i S o τ ω).lists v).card : ℝ) -
          ∫ ω', (((nextState ε Δ i S o τ ω').lists v).card : ℝ) ∂μ =
          -((droppedNat ω : ℝ) - E) := by
        simp only [nextState_lists] at h1 hint_sum ⊢
        dsimp [E]; linarith
      rw [hdiff_eq, abs_neg]
    exact hthresh_le.trans_lt (habs_eq ▸ hω)
  have hprob_lt : μ.real {ω | LSeq ε Δ i ^ (1 - beta ε / 2) <
      |(((nextState ε Δ i S o τ ω).lists v).card : ℝ) -
        ∫ ω', (((nextState ε Δ i S o τ ω').lists v).card : ℝ) ∂μ|} <
      (1 / 4 : ℝ) * (Δ : ℝ) ^ (-Real.log (Δ : ℝ)) :=
    (measureReal_mono (μ := μ) hsub_set (measure_ne_top μ _)).trans_lt
      ((htal.trans hexp_le).trans_lt (thresh_downstream_bounds hε hΔ hL).2.2.2.2.1)
  have hΔp : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  linarith [Real.rpow_pos_of_pos hΔp (-Real.log (Δ : ℝ))]

end ListConcentration

end Papers.arxiv_2107_04253
