module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyang Pang, Kang Huang, Daniel E.
   Quevedo, Branka Vucetic, Yonghui Li, Wanchun Liu, "Deep Reinforcement Learning for Wireless
   Scheduling in Distributed Networked Control", arXiv:2109.12562 (v5),
   https://arxiv.org/abs/2109.12562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_12562.ClosedLoop
public import Papers.arxiv_2109_12562.StabilityDefs
public import Papers.arxiv_2109_12562.StabilitySufficiency
public import Papers.arxiv_2109_12562.StabilitySufficiencyAux

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Independence.Integration

/-!
# Stabilizability Sufficiency Term Bounds (Theorem 1(a))

Partition helpers, channel-prefix factorizations, two-step non-hit bounds, and single-term
second-moment bounds for the reset and wait phases of `persistentPolicy` (`arXiv:2109.12562v5`).

## Main declarations

- `Papers.«arxiv-2109.12562».integral_eq_sum_setIntegral_univ`
- `Papers.«arxiv-2109.12562».chan_last_factor_step`
- `Papers.«arxiv-2109.12562».lastTrueOpt_some_chan_fac`
- `Papers.«arxiv-2109.12562».lastTrueOpt_eq_some_max'`
- `Papers.«arxiv-2109.12562».shockFreeFwd_clSensorErr_data`
- `Papers.«arxiv-2109.12562».twoStep_noHit_prob_le`
- `Papers.«arxiv-2109.12562».sum_two_nest_bound`
- `Papers.«arxiv-2109.12562».two_step_term_bound`
- `Papers.«arxiv-2109.12562».first_wait_term_bound`

## Source correspondence

- `Manuscript.tex` (`arXiv:2109.12562v5`, Section III, Theorem 1(a);
  detailed proof deferred to [28] in `Manuscript.tex:414`).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal MatrixOrder Topology

namespace Papers.arxiv_2109_12562

lemma integral_eq_sum_setIntegral_univ {Ω α : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {t : Finset α} {Eset : α → Set Ω}
    (hE_null : ∀ a ∈ t, NullMeasurableSet (Eset a) P)
    (hE_disj : Set.PairwiseDisjoint (t : Set α) Eset)
    (huniv : Set.univ ⊆ ⋃ a ∈ t, Eset a)
    {f : Ω → ℝ} (hf : Integrable f P) :
    ∫ ω, f ω ∂P = ∑ a ∈ t, ∫ ω in Eset a, f ω ∂P := by
  classical
  have hsum : ∀ ω, f ω = ∑ a ∈ t, (Eset a).indicator f ω := fun ω ↦ by
    obtain ⟨a₀, ha₀, hω₀⟩ := Set.mem_iUnion₂.mp (huniv (Set.mem_univ ω))
    rw [Finset.sum_eq_single a₀]
    · exact (Set.indicator_of_mem hω₀ f).symm
    · intro b hb hba
      exact Set.indicator_of_notMem (fun hwb ↦ (hE_disj hb ha₀ hba).le_bot ⟨hwb, hω₀⟩) _
    · intro h; exact (h ha₀).elim
  conv_lhs =>
    arg 2; ext ω; rw [hsum ω]
  rw [integral_finsetSum _ fun a ha ↦ hf.indicator₀ (hE_null a ha)]
  exact Finset.sum_congr rfl fun a ha ↦ integral_indicator₀ (hE_null a ha)

lemma chan_last_factor_step {net : WncsNetwork} (F : Fin net.M → Finset (Fin net.N))
    (m : Fin net.M) (i : Fin net.N) (hi : i ∈ F m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (R : WncsRealization net Ω P)
    (k : ℕ) (isGamma : Bool) {r : ℕ} (hr : r < k) :
    ∃ A : Set ((idx : chanTimeRangeIndices net 0 k) → WncsShockType net idx.1),
      MeasurableSet A ∧
      {ω | (if isGamma then persGamma net F m i hi (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r
        else persBeta net F m i hi (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) = true} =
        (fun ω (idx : chanTimeRangeIndices net 0 k) ↦ localShockFun R idx.1 ω) ⁻¹' A := by
  let _ : MeasurableSpace Bool := ⊤
  let _ : MeasurableSingletonClass Bool := ⟨fun _ ↦ trivial⟩
  cases isGamma
  · obtain ⟨g, hg, hEq⟩ := factors_chan_mono R (le_refl 0) (Nat.succ_le_of_lt hr)
      (persBeta_factors net F m i hi R r)
    refine ⟨g ⁻¹' {true}, hg (measurableSet_singleton true), ?_⟩
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, hEq ω,
      Bool.false_eq_true, ↓reduceIte]
  · obtain ⟨g, hg, hEq⟩ := factors_chan_mono R (le_refl 0) (Nat.succ_le_of_lt hr)
      (persGamma_factors net F m i hi R r)
    refine ⟨g ⁻¹' {true}, hg (measurableSet_singleton true), ?_⟩
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, hEq ω, ↓reduceIte]

lemma lastTrueOpt_some_chan_fac {net : WncsNetwork} (F : Fin net.M → Finset (Fin net.N))
    (m : Fin net.M) (i : Fin net.N) (hi : i ∈ F m) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) (k : ℕ) (isGamma : Bool)
    {t : ℕ} (ht : t ≤ k) {s : ℕ} (hs : s < t) :
    let fn : Ω → ℕ → Bool := fun ω r ↦
      if isGamma then persGamma net F m i hi (fun a j ↦ R.chS m j a ω) (fun a j ↦ R.chC m j a ω) r
      else persBeta net F m i hi (fun a j ↦ R.chS m j a ω) (fun a j ↦ R.chC m j a ω) r
    ∃ A : Set ((idx : chanTimeRangeIndices net 0 k) → WncsShockType net idx.1),
      MeasurableSet A ∧ {ω | lastTrueOpt (fn ω) t = some s} =
        (fun ω (idx : chanTimeRangeIndices net 0 k) ↦ localShockFun R idx.1 ω) ⁻¹' A := by
  intro fn
  have hfac : ∀ r < k, ∃ A : Set ((idx : chanTimeRangeIndices net 0 k) → WncsShockType net idx.1),
      MeasurableSet A ∧ {ω | fn ω r = true} =
        (fun ω (idx : chanTimeRangeIndices net 0 k) ↦ localShockFun R idx.1 ω) ⁻¹' A :=
    fun r hr ↦ chan_last_factor_step F m i hi R k isGamma hr
  have hEq : {ω | lastTrueOpt (fn ω) t = some s} = {ω | fn ω s = true} ∩
      ⋂ r ∈ Finset.Ioo s t, ({ω | fn ω r = true} : Set Ω)ᶜ := by
    ext ω; simp only [Set.mem_ofPred_eq, lastTrueOpt_some_iff, Set.mem_inter_iff, Set.mem_iInter,
      Finset.mem_Ioo, Set.mem_compl_iff, Bool.not_eq_true]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, fun r ⟨hr1, hr2⟩ ↦ h2 r hr1 hr2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨hs, h1, fun r hr1 hr2 ↦ h2 r ⟨hr1, hr2⟩⟩⟩
  obtain ⟨As, hAs, hAs_eq⟩ := hfac s (hs.trans_le ht)
  choose A_r hAr_m hAr_eq using fun r (hr : r ∈ Finset.Ioo s t) ↦
    hfac r ((Finset.mem_Ioo.mp hr).2.trans_le ht)
  refine ⟨As ∩ ⋂ (r : ℕ) (hr : r ∈ Finset.Ioo s t), (A_r r hr)ᶜ, hAs.inter
    (MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun hr ↦ (hAr_m r hr).compl), ?_⟩
  rw [hEq, hAs_eq]; ext ω
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_compl_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun r hr ↦ ?_
  rw [hAr_eq r hr]; rfl

lemma lastTrueOpt_eq_some_max' (f : ℕ → Bool) {t : ℕ}
    (hne : ((Finset.range t).filter fun r ↦ f r = true).Nonempty) :
    lastTrueOpt f t = some (((Finset.range t).filter fun r ↦ f r = true).max' hne) := by
  let s := ((Finset.range t).filter fun r ↦ f r = true).max' hne
  have hs := Finset.mem_filter.mp (Finset.max'_mem _ hne)
  refine (lastTrueOpt_some_iff f t s).mpr ⟨Finset.mem_range.mp hs.1, hs.2, fun r _ h2 ↦ ?_⟩
  by_contra hf
  have hmem : r ∈ (Finset.range t).filter fun x ↦ f x = true :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, Bool.eq_true_of_not_eq_false hf⟩
  have := Finset.le_max' _ r hmem
  omega

lemma shockFreeFwd_clSensorErr_data {net : WncsNetwork} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) {s t k : ℕ} (hst : s ≤ t) (htk : t ≤ k) {r₀ ζe : ℝ}
    (htr : ∀ d : ℕ, (lyapIter (net.plants i).A (net.plants i).Qw d
      (net.plants i).steadyErrCov).trace < ζe * (r₀ ^ 2) ^ (d + 1)) :
    let Pl := net.plants i
    let X ω := shockFreeFwd Pl (clSensorErr π R xhat0 buf0 i s) (R.w i) s (t - s) ω
    (∃ f : ((idx : dataShockIndices net k) → WncsShockType net idx.1) → Fin Pl.n → ℝ,
      Measurable f ∧ ∀ ω, X ω = f (fun idx ↦ localShockFun R idx.1 ω)) ∧
    (∀ j, MemLp (fun ω ↦ X ω j) 2 P) ∧
    ∫ ω, X ω ⬝ᵥ X ω ∂P ≤ ζe * (r₀ ^ 2) ^ (t - s + 1) := by
  have := R.hProb
  intro Pl X
  have hmem_s : ∀ s', ∃ f : ((idx : dataShockIndices net s') → WncsShockType net idx.1) →
      Fin Pl.n → ℝ, Measurable f ∧
      ∀ ω, clSensorErr π R xhat0 buf0 i s' ω = f (fun idx ↦ localShockFun R idx.1 ω) := by
    intro s'
    obtain ⟨f, hf, hEq⟩ := pureSensorErr_eq_fromPrefix R i s'
    exact ⟨f, hf, fun ω ↦ (clSensorErr_eq_pureSensorErr π R xhat0 buf0 i s' ω).trans (hEq ω)⟩
  obtain ⟨g, hg, hg_eq⟩ := shockFreeFwd_fromPrefix R i s (t - s) (hmem_s s)
  let proj : ((idx : dataShockIndices net k) → WncsShockType net idx.1) →
      ((idx : dataShockIndices net (s + (t - s))) → WncsShockType net idx.1) :=
    fun q idx ↦ q ⟨idx.1, dataShockIndices_mono net (by omega) idx.2⟩
  have hfac : ∃ f : ((idx : dataShockIndices net k) → WncsShockType net idx.1) → Fin Pl.n → ℝ,
      Measurable f ∧ ∀ ω, X ω = f (fun idx ↦ localShockFun R idx.1 ω) :=
    ⟨g ∘ proj, hg.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _), fun ω ↦ hg_eq ω⟩
  have hL2 : ∀ j, MemLp (fun ω ↦ X ω j) 2 P :=
    memLp_shockFreeFwd R i s (t - s) (memLp_clSensorErr π R xhat0 buf0 i s)
  have hbd : ∫ ω, X ω ⬝ᵥ X ω ∂P ≤ ζe * (r₀ ^ 2) ^ (t - s + 1) := by
    have hsec : secMomentMat P (clSensorErr π R xhat0 buf0 i s) = Pl.steadyErrCov := by
      rw [secMomentMat_apply, vecCov_clSensorErr, vecMean_clSensorErr]; ext a b; simp [Pl]
    rw [integral_dotProduct_shockFreeFwd R i s (t - s) (memLp_clSensorErr π R xhat0 buf0 i s)
      (hmem_s s), hsec]
    exact (htr (t - s)).le
  exact ⟨hfac, hL2, hbd⟩

lemma twoStep_noHit_prob_le {net : WncsNetwork} (F : Fin net.M → Finset (Fin net.N))
    (m : Fin net.M) (i : Fin net.N) (him : i ∈ F m) {r₁ Wmax : ℝ}
    (hr₁_gt1 : 1 < r₁) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P)
    (W : PersistentFreqState (plantList net F m).length (maxWait net) → ℝ)
    (hW_le_max : ∀ st, W st ≤ Wmax)
    (hW_target : W ⟨plantListIdx net F m i him, .downlink⟩ = 1)
    (hnoHit_le : ∀ (a d : ℕ) (st₀ : PersistentFreqState (plantList net F m).length (maxWait net)),
      P.real {ω | noHitFrom net F m i a d st₀ (fun t j ↦ R.chS m j t ω)
        (fun t j ↦ R.chC m j t ω) = true} ≤ W st₀ * (r₁⁻¹) ^ d)
    {E : Set Ω} {s₁ t₁ k₁ : ℕ} (hs₁ : s₁ < t₁) (ht₁ : t₁ < k₁)
    (hE_cond : ∀ ω ∈ E,
      lastTrueOpt (fun r ↦ persGamma net F m i him (fun a j ↦ R.chS m j a ω)
        (fun a j ↦ R.chC m j a ω) r) k₁ = some t₁ ∧
      lastTrueOpt (fun r ↦ persBeta net F m i him (fun a j ↦ R.chS m j a ω)
        (fun a j ↦ R.chC m j a ω) r) t₁ = some s₁) :
    P.real E ≤ Wmax * r₁ ^ 2 * (r₁⁻¹) ^ (k₁ - s₁) := by
  have := R.hProb
  let hlen := List.length_pos_of_mem ((mem_plantList_iff net F m i).mpr him)
  let idx_i := plantListIdx net F m i him
  have hidx_i : (plantList net F m)[idx_i] = i := plantList_getElem_plantListIdx net F m i him
  let stPost : PersistentFreqState (plantList net F m).length (maxWait net) :=
    if hv : 2 ≤ (net.plants i).v then
      ⟨idx_i, .wait ⟨(net.plants i).v - 2, by have := le_maxWait net i; omega⟩⟩
    else ⟨nextPlantIdx idx_i, .uplink⟩
  let E₁ : Set Ω := {ω | freqRunFrom net F m ⟨⟨0, hlen⟩, .uplink⟩ (fun r j ↦ R.chS m j r ω)
    (fun r j ↦ R.chC m j r ω) (s₁ + 1) = ⟨idx_i, .downlink⟩}
  let E₂ : Set Ω := {ω | noHitFrom net F m i (s₁ + 1) (t₁ - s₁ - 1) ⟨idx_i, .downlink⟩
    (fun r j ↦ R.chS m j r ω) (fun r j ↦ R.chC m j r ω) = true}
  let E₃ : Set Ω := {ω | noHitFrom net F m i (t₁ + 1) (k₁ - t₁ - 1) stPost
    (fun r j ↦ R.chS m j r ω) (fun r j ↦ R.chC m j r ω) = true}
  have hE_sub : E ⊆ (E₁ ∩ E₂) ∩ E₃ := by
    intro ω hω
    obtain ⟨hgt, hls⟩ := hE_cond ω hω
    obtain ⟨_, hγt, hnoγ⟩ := (lastTrueOpt_some_iff _ k₁ t₁).mp hgt
    obtain ⟨_, hβs, hnoβ⟩ := (lastTrueOpt_some_iff _ t₁ s₁).mp hls
    have hst_down : freqRunFrom net F m ⟨⟨0, hlen⟩, .uplink⟩ (fun r j ↦ R.chS m j r ω)
        (fun r j ↦ R.chC m j r ω) t₁ = ⟨idx_i, .downlink⟩ := by
      have ht' := hγt; simp only [persGamma_apply, decide_eq_true_eq] at ht'
      have heq := (nodup_plantList net F m).getElem_inj_iff.mp (ht'.1.trans hidx_i.symm)
      exact congrArg₂ PersistentFreqState.mk (Fin.ext heq) ht'.2.1
    obtain ⟨s', hs't, hβs', hno_s', hs'1, hstay_s'⟩ :=
      persDownlink_has_uplink net F m i him (fun r j ↦ R.chS m j r ω)
        (fun r j ↦ R.chC m j r ω) t₁ hst_down
    have hs_eq : s' = s₁ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt'
      · rw [hno_s' s₁ hlt hs₁] at hβs; cases hβs
      · rw [hnoβ s' hgt' hs't] at hβs'; cases hβs'
    subst hs_eq
    refine ⟨⟨hs'1, ?_⟩, ?_⟩
    · dsimp only [E₂]; rw [Set.mem_ofPred_eq, noHitFrom_iff]; intro d hd
      have hstay_d := hstay_s' (s' + 1 + d) (by omega) (by omega)
      have hrun_add : freqRunFrom net F m ⟨idx_i, .downlink⟩
          (fun r j ↦ R.chS m j (s' + 1 + r) ω) (fun r j ↦ R.chC m j (s' + 1 + r) ω) d =
          ⟨idx_i, .downlink⟩ := by
        calc freqRunFrom net F m ⟨idx_i, .downlink⟩ (fun r j ↦ R.chS m j (s' + 1 + r) ω)
              (fun r j ↦ R.chC m j (s' + 1 + r) ω) d
            = freqRunFrom net F m (freqRunFrom net F m ⟨⟨0, hlen⟩, .uplink⟩
                (fun r j ↦ R.chS m j r ω) (fun r j ↦ R.chC m j r ω) (s' + 1))
                (fun r j ↦ R.chS m j (s' + 1 + r) ω)
                (fun r j ↦ R.chC m j (s' + 1 + r) ω) d := by rw [← hs'1]
          _ = freqRunFrom net F m ⟨⟨0, hlen⟩, .uplink⟩ (fun r j ↦ R.chS m j r ω)
                (fun r j ↦ R.chC m j r ω) (s' + 1 + d) :=
                (freqRunFrom_add net F m ⟨⟨0, hlen⟩, .uplink⟩ _ _ (s' + 1) d).symm
          _ = ⟨idx_i, .downlink⟩ := hstay_d.1
      simp only [hrun_add]; intro hcon; have hc := hcon.2.2; rw [hstay_d.2] at hc; cases hc
    · dsimp only [E₃]; rw [Set.mem_ofPred_eq, noHitFrom_iff]; intro d hd
      have hpost : freqRunFrom net F m ⟨⟨0, hlen⟩, .uplink⟩ (fun r j ↦ R.chS m j r ω)
          (fun r j ↦ R.chC m j r ω) (t₁ + 1) = stPost :=
        persGamma_postState_eq net F m i him (fun r j ↦ R.chS m j r ω)
          (fun r j ↦ R.chC m j r ω) hγt
      have hrun_add : freqRunFrom net F m stPost (fun r j ↦ R.chS m j (t₁ + 1 + r) ω)
          (fun r j ↦ R.chC m j (t₁ + 1 + r) ω) d =
          freqRunFrom net F m ⟨⟨0, hlen⟩, .uplink⟩ (fun r j ↦ R.chS m j r ω)
            (fun r j ↦ R.chC m j r ω) (t₁ + 1 + d) := by
        calc freqRunFrom net F m stPost (fun r j ↦ R.chS m j (t₁ + 1 + r) ω)
              (fun r j ↦ R.chC m j (t₁ + 1 + r) ω) d
            = freqRunFrom net F m (freqRunFrom net F m ⟨⟨0, hlen⟩, .uplink⟩
                (fun r j ↦ R.chS m j r ω) (fun r j ↦ R.chC m j r ω) (t₁ + 1))
                (fun r j ↦ R.chS m j (t₁ + 1 + r) ω)
                (fun r j ↦ R.chC m j (t₁ + 1 + r) ω) d := by rw [← hpost]
          _ = freqRunFrom net F m ⟨⟨0, hlen⟩, .uplink⟩ (fun r j ↦ R.chS m j r ω)
                (fun r j ↦ R.chC m j r ω) (t₁ + 1 + d) :=
                (freqRunFrom_add net F m ⟨⟨0, hlen⟩, .uplink⟩ _ _ (t₁ + 1) d).symm
      simp only [hrun_add]; rintro ⟨h1, h2, h3⟩
      have hno_d := hnoγ (t₁ + 1 + d) (by omega) (by omega)
      simp only [persGamma_apply, decide_eq_false_iff_not] at hno_d
      exact hno_d ⟨h1, h2, h3⟩
  have hE₁_fac : ∃ A, MeasurableSet A ∧ E₁ =
      (fun ω (idx : chanTimeRangeIndices net 0 (s₁ + 1)) ↦ localShockFun R idx.1 ω) ⁻¹' A := by
    obtain ⟨A, hA, hEq⟩ := set_factors_chan_mono R (le_refl 0)
      (show 0 + (s₁ + 1) ≤ s₁ + 1 from by omega)
      (freqRunFrom_factors_set F m i R 0 (s₁ + 1) ⟨⟨0, hlen⟩, .uplink⟩ ⟨idx_i, .downlink⟩)
    exact ⟨A, hA, by simpa only [zero_add] using hEq⟩
  have hE₂_fac := noHitFrom_factors_set F m i R (s₁ + 1) (t₁ - s₁ - 1) ⟨idx_i, .downlink⟩
  have hE₃_fac := noHitFrom_factors_set F m i R (t₁ + 1) (k₁ - t₁ - 1) stPost
  have hE₁₂_fac : ∃ A, MeasurableSet A ∧ E₁ ∩ E₂ =
      (fun ω (idx : chanTimeRangeIndices net 0 (t₁ + 1)) ↦ localShockFun R idx.1 ω) ⁻¹' A := by
    obtain ⟨A₁, h1, h1_eq⟩ := set_factors_chan_mono R (le_refl 0) (by omega : s₁ + 1 ≤ t₁ + 1)
      hE₁_fac
    obtain ⟨A₂, h2, h2_eq⟩ := set_factors_chan_mono R (Nat.zero_le (s₁ + 1))
      (by omega : s₁ + 1 + (t₁ - s₁ - 1) ≤ t₁ + 1) hE₂_fac
    refine ⟨A₁ ∩ A₂, h1.inter h2, ?_⟩
    dsimp only [E₂]; rw [h1_eq, h2_eq]; rfl
  have hm1 : P.real E ≤ P.real ((E₁ ∩ E₂) ∩ E₃) := measureReal_mono hE_sub (measure_ne_top P _)
  have h123 : P.real ((E₁ ∩ E₂) ∩ E₃) = P.real (E₁ ∩ E₂) * P.real E₃ :=
    measureReal_inter_chan R (show t₁ + 1 ≤ t₁ + 1 from le_rfl) hE₁₂_fac hE₃_fac
  have h12 : P.real (E₁ ∩ E₂) = P.real E₁ * P.real E₂ :=
    measureReal_inter_chan R (show s₁ + 1 ≤ s₁ + 1 from le_rfl) hE₁_fac hE₂_fac
  have hP1 : P.real E₁ ≤ 1 := measureReal_le_one
  have hP2 : P.real E₂ ≤ (r₁⁻¹) ^ (t₁ - s₁ - 1) := by
    have hWt : W ⟨idx_i, .downlink⟩ = 1 := hW_target
    have hno := hnoHit_le (s₁ + 1) (t₁ - s₁ - 1) ⟨idx_i, .downlink⟩
    simpa only [E₂, hWt, one_mul] using hno
  have hP3 : P.real E₃ ≤ Wmax * (r₁⁻¹) ^ (k₁ - t₁ - 1) :=
    (hnoHit_le (t₁ + 1) (k₁ - t₁ - 1) stPost).trans
      (mul_le_mul_of_nonneg_right (hW_le_max _) (by positivity))
  have hpow_eq : (r₁⁻¹) ^ (t₁ - s₁ - 1) * (r₁⁻¹) ^ (k₁ - t₁ - 1) = r₁ ^ 2 * (r₁⁻¹) ^ (k₁ - s₁) := by
    rw [← pow_add]
    have hr₁_ne : r₁ ≠ 0 := (zero_lt_one.trans hr₁_gt1).ne'
    have hexp : t₁ - s₁ - 1 + (k₁ - t₁ - 1) + 2 = k₁ - s₁ := by omega
    calc (r₁⁻¹) ^ (t₁ - s₁ - 1 + (k₁ - t₁ - 1))
        = r₁ ^ 2 * ((r₁⁻¹) ^ 2 * (r₁⁻¹) ^ (t₁ - s₁ - 1 + (k₁ - t₁ - 1))) := by
            rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr₁_ne, one_pow, one_mul]
      _ = r₁ ^ 2 * (r₁⁻¹) ^ (t₁ - s₁ - 1 + (k₁ - t₁ - 1) + 2) := by
            rw [← pow_add, add_comm 2]
      _ = r₁ ^ 2 * (r₁⁻¹) ^ (k₁ - s₁) := by rw [hexp]
  have hWmax_nn : 0 ≤ Wmax :=
    zero_le_one.trans (hW_target.symm.le.trans (hW_le_max ⟨idx_i, .downlink⟩))
  calc P.real E
      ≤ P.real E₁ * P.real E₂ * P.real E₃ := by rw [← h12, ← h123]; exact hm1
    _ ≤ 1 * (r₁⁻¹) ^ (t₁ - s₁ - 1) * (Wmax * (r₁⁻¹) ^ (k₁ - t₁ - 1)) :=
        mul_le_mul (mul_le_mul hP1 hP2 measureReal_nonneg zero_le_one) hP3
          measureReal_nonneg (by positivity)
    _ = Wmax * ((r₁⁻¹) ^ (t₁ - s₁ - 1) * (r₁⁻¹) ^ (k₁ - t₁ - 1)) := by ring
    _ = Wmax * r₁ ^ 2 * (r₁⁻¹) ^ (k₁ - s₁) := by rw [hpow_eq]; ring

lemma sum_two_nest_bound (k v : ℕ) (c2 q : ℝ) (hc2_nn : 0 ≤ c2) (hq_nn : 0 ≤ q)
    (hsum2 : Summable (fun d : ℕ ↦ (d : ℝ) ^ 2 * q ^ d)) :
    let S_two : Finset ((Fin k × Fin k) × (Fin k × Fin k)) :=
      Finset.univ.filter fun p : (Fin k × Fin k) × (Fin k × Fin k) ↦
        p.1.1.1 < p.1.2.1 ∧ p.1.2.1 < p.2.1.1 ∧ p.2.1.1 < p.2.2.1 ∧ k < p.2.2.1 + v
    ∑ p ∈ S_two, c2 * q ^ (p.2.2.1 - p.1.1.1) ≤
      (v : ℝ) * c2 * ∑' d : ℕ, (d : ℝ) ^ 2 * q ^ d := by
  intro S_two
  let Tf : Finset (Fin k) := Finset.univ.filter fun t : Fin k ↦ k < t.1 + v
  have hcard_Tf : Tf.card ≤ v := by
    have hle : Tf.card ≤ (Finset.Ico (k + 1 - v) (k + 1)).card := by
      refine Finset.card_le_card_of_injOn Fin.val (fun t ht ↦ ?_) (fun a _ b _ h ↦ Fin.ext h)
      simp only [Tf, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact Finset.mem_Ico.mpr ⟨by omega, t.isLt.trans (Nat.lt_succ_self k)⟩
    exact hle.trans (by simp; omega)
  let mapP : ((Fin k × Fin k) × (Fin k × Fin k)) →
      (_ : Fin k) × (_ : Fin k) × (Fin k × Fin k) :=
    fun p ↦ ⟨p.2.2, ⟨p.1.1, (p.1.2, p.2.1)⟩⟩
  have hinj : Function.Injective mapP := by
    rintro ⟨⟨a11, a12⟩, ⟨a21, a22⟩⟩ ⟨⟨b11, b12⟩, ⟨b21, b22⟩⟩ h
    have h22 : a22 = b22 := congrArg Sigma.fst h
    have h11 : a11 = b11 := congrArg (fun x ↦ x.2.1) h
    have h12 : a12 = b12 := congrArg (fun x ↦ x.2.2.1) h
    have h21 : a21 = b21 := congrArg (fun x ↦ x.2.2.2) h
    subst h22 h11 h12 h21; rfl
  let Rbig : Finset ((_ : Fin k) × (_ : Fin k) × (Fin k × Fin k)) :=
    Tf.sigma fun t ↦ (Finset.univ.filter fun sP : Fin k ↦ sP.1 < t.1).sigma fun sP ↦
      Finset.univ.filter fun mid : Fin k × Fin k ↦
        sP.1 < mid.1.1 ∧ mid.1.1 < mid.2.1 ∧ mid.2.1 < t.1
  have hsub : S_two.image mapP ⊆ Rbig := by
    intro x hx; rw [Finset.mem_image] at hx; obtain ⟨p, hp, rfl⟩ := hx
    rw [Finset.mem_filter] at hp
    simp only [Rbig, mapP, Finset.mem_sigma, Tf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hp.2.2.2.2, hp.2.1.trans (hp.2.2.1.trans hp.2.2.2.1),
      hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  have hsum_nest : ∑ p ∈ S_two, c2 * q ^ (p.2.2.1 - p.1.1.1) ≤
      ∑ t ∈ Tf, ∑ sP ∈ Finset.univ.filter (fun sP : Fin k ↦ sP.1 < t.1),
        ∑ _mid ∈ Finset.univ.filter (fun mid : Fin k × Fin k ↦
          sP.1 < mid.1.1 ∧ mid.1.1 < mid.2.1 ∧ mid.2.1 < t.1),
          c2 * q ^ (t.1 - sP.1) := by
    calc ∑ p ∈ S_two, c2 * q ^ (p.2.2.1 - p.1.1.1)
        = ∑ x ∈ S_two.image mapP, c2 * q ^ (x.1.1 - x.2.1.1) := by
            rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
      _ ≤ ∑ x ∈ Rbig, c2 * q ^ (x.1.1 - x.2.1.1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = ∑ t ∈ Tf, ∑ sP ∈ Finset.univ.filter (fun sP : Fin k ↦ sP.1 < t.1),
            ∑ _mid ∈ Finset.univ.filter (fun mid : Fin k × Fin k ↦
              sP.1 < mid.1.1 ∧ mid.1.1 < mid.2.1 ∧ mid.2.1 < t.1),
              c2 * q ^ (t.1 - sP.1) := by
            dsimp only [Rbig]
            exact (Finset.sum_sigma' Tf _ (fun (t : Fin k)
                (y : (_ : Fin k) × Fin k × Fin k) ↦ (c2 * q ^ (t.1 - y.1.1) : ℝ))).symm.trans
              (Finset.sum_congr rfl fun t _ ↦ (Finset.sum_sigma' _ _
                (fun (sP : Fin k) (_ : Fin k × Fin k) ↦ (c2 * q ^ (t.1 - sP.1) : ℝ))).symm)
  have ht_two_bound : ∀ t ∈ Tf,
      (∑ sP ∈ Finset.univ.filter (fun sP : Fin k ↦ sP.1 < t.1),
        ∑ _mid ∈ Finset.univ.filter (fun mid : Fin k × Fin k ↦
          sP.1 < mid.1.1 ∧ mid.1.1 < mid.2.1 ∧ mid.2.1 < t.1),
          c2 * q ^ (t.1 - sP.1)) ≤ c2 * ∑' d : ℕ, (d : ℝ) ^ 2 * q ^ d := by
    intro t _
    have hmid_le : ∀ sP ∈ Finset.univ.filter (fun sP : Fin k ↦ sP.1 < t.1),
        (∑ _mid ∈ Finset.univ.filter (fun mid : Fin k × Fin k ↦
          sP.1 < mid.1.1 ∧ mid.1.1 < mid.2.1 ∧ mid.2.1 < t.1),
          c2 * q ^ (t.1 - sP.1)) ≤
          c2 * (((t.1 - sP.1 : ℕ) : ℝ) ^ 2 * q ^ (t.1 - sP.1)) := by
      intro sP _
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter fun mid : Fin k × Fin k ↦
          sP.1 < mid.1.1 ∧ mid.1.1 < mid.2.1 ∧ mid.2.1 < t.1).card ≤ (t.1 - sP.1) ^ 2 := by
        have hsub' : (Finset.univ.filter fun mid : Fin k × Fin k ↦
            sP.1 < mid.1.1 ∧ mid.1.1 < mid.2.1 ∧ mid.2.1 < t.1) ⊆
            (Finset.univ.filter fun x : Fin k ↦ sP.1 < x.1 ∧ x.1 < t.1) ×ˢ
            (Finset.univ.filter fun y : Fin k ↦ sP.1 < y.1 ∧ y.1 < t.1) := by
          intro mid hm
          rw [Finset.mem_filter] at hm
          rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
          exact ⟨⟨Finset.mem_univ _, hm.2.1, hm.2.2.1.trans hm.2.2.2⟩,
            ⟨Finset.mem_univ _, hm.2.1.trans hm.2.2.1, hm.2.2.2⟩⟩
        have hcard1 : (Finset.univ.filter fun x : Fin k ↦ sP.1 < x.1 ∧ x.1 < t.1).card ≤
            (Finset.Ioo sP.1 t.1).card := by
          refine Finset.card_le_card_of_injOn Fin.val (fun x hx ↦ ?_) (fun a _ b _ h ↦ Fin.ext h)
          rw [Finset.mem_coe, Finset.mem_filter] at hx
          exact Finset.mem_Ioo.mpr hx.2
        have hcard2 : (Finset.Ioo sP.1 t.1).card ≤ t.1 - sP.1 := by simp
        calc _ ≤ ((Finset.univ.filter fun x : Fin k ↦ sP.1 < x.1 ∧ x.1 < t.1) ×ˢ
              (Finset.univ.filter fun y : Fin k ↦ sP.1 < y.1 ∧ y.1 < t.1)).card :=
              Finset.card_le_card hsub'
          _ = (Finset.univ.filter fun x : Fin k ↦ sP.1 < x.1 ∧ x.1 < t.1).card *
              (Finset.univ.filter fun x : Fin k ↦ sP.1 < x.1 ∧ x.1 < t.1).card :=
              Finset.card_product _ _
          _ ≤ (t.1 - sP.1) * (t.1 - sP.1) := Nat.mul_le_mul (hcard1.trans hcard2)
              (hcard1.trans hcard2)
          _ = (t.1 - sP.1) ^ 2 := (sq _).symm
      calc ((Finset.univ.filter fun mid : Fin k × Fin k ↦
              sP.1 < mid.1.1 ∧ mid.1.1 < mid.2.1 ∧ mid.2.1 < t.1).card : ℝ) *
              (c2 * q ^ (t.1 - sP.1))
          ≤ (((t.1 - sP.1) ^ 2 : ℕ) : ℝ) * (c2 * q ^ (t.1 - sP.1)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
        _ = c2 * (((t.1 - sP.1 : ℕ) : ℝ) ^ 2 * q ^ (t.1 - sP.1)) := by push_cast; ring
    calc ∑ sP ∈ Finset.univ.filter (fun sP : Fin k ↦ sP.1 < t.1),
          ∑ _mid ∈ Finset.univ.filter (fun mid : Fin k × Fin k ↦
            sP.1 < mid.1.1 ∧ mid.1.1 < mid.2.1 ∧ mid.2.1 < t.1),
            c2 * q ^ (t.1 - sP.1)
        ≤ ∑ sP ∈ Finset.univ.filter (fun sP : Fin k ↦ sP.1 < t.1),
            c2 * (((t.1 - sP.1 : ℕ) : ℝ) ^ 2 * q ^ (t.1 - sP.1)) := Finset.sum_le_sum hmid_le
      _ = c2 * ∑ sP ∈ Finset.univ.filter (fun sP : Fin k ↦ sP.1 < t.1),
            ((t.1 - sP.1 : ℕ) : ℝ) ^ 2 * q ^ (t.1 - sP.1) := by rw [← Finset.mul_sum]
      _ ≤ c2 * ∑ d ∈ Finset.range (k + 1), (d : ℝ) ^ 2 * q ^ d := by
          refine mul_le_mul_of_nonneg_left ?_ hc2_nn
          rw [← Finset.sum_image (f := fun d : ℕ ↦ (d : ℝ) ^ 2 * q ^ d)
              (g := fun sP : Fin k ↦ t.1 - sP.1) fun s₁ h1 s₂ h2 h ↦ by
                rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
                dsimp only at h; exact Fin.ext (by omega)]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr fun sP _ ↦ Finset.mem_range.mpr (by omega))
            fun d _ _ ↦ by positivity
      _ ≤ c2 * ∑' d : ℕ, (d : ℝ) ^ 2 * q ^ d :=
          mul_le_mul_of_nonneg_left
            (hsum2.sum_le_tsum (Finset.range (k + 1)) (fun d _ ↦ by positivity)) hc2_nn
  calc ∑ p ∈ S_two, c2 * q ^ (p.2.2.1 - p.1.1.1)
      ≤ ∑ t ∈ Tf, ∑ sP ∈ Finset.univ.filter (fun sP : Fin k ↦ sP.1 < t.1),
          ∑ _mid ∈ Finset.univ.filter (fun mid : Fin k × Fin k ↦
            sP.1 < mid.1.1 ∧ mid.1.1 < mid.2.1 ∧ mid.2.1 < t.1),
            c2 * q ^ (t.1 - sP.1) := hsum_nest
    _ ≤ ∑ _t ∈ Tf, c2 * ∑' d : ℕ, (d : ℝ) ^ 2 * q ^ d := Finset.sum_le_sum ht_two_bound
    _ ≤ (v : ℝ) * (c2 * ∑' d : ℕ, (d : ℝ) ^ 2 * q ^ d) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_Tf)
          (mul_nonneg hc2_nn (tsum_nonneg fun d ↦ by positivity))
    _ = (v : ℝ) * c2 * ∑' d : ℕ, (d : ℝ) ^ 2 * q ^ d := by ring

lemma two_step_term_bound {net : WncsNetwork} (F : Fin net.M → Finset (Fin net.N))
    (hF : IsUnstablePartition net F) (m : Fin net.M) (i : Fin net.N) (him : i ∈ F m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (k : ℕ) (r₁ : ℝ) (hr₁_gt1 : 1 < r₁) (r₀2 r₀ : ℝ) (hr₀_ge1 : 1 ≤ r₀) (hr₀_sq : r₀ ^ 2 = r₀2)
    (Wmax : ℝ) (W : PersistentFreqState (plantList net F m).length (maxWait net) → ℝ)
    (hW_le_max : ∀ st, W st ≤ Wmax)
    (hW_target : W ⟨plantListIdx net F m i him, .downlink⟩ = 1)
    (hnoHit_le : ∀ (a d : ℕ) (st₀ : PersistentFreqState (plantList net F m).length (maxWait net)),
      P.real {ω | noHitFrom net F m i a d st₀ (fun t j ↦ R.chS m j t ω)
        (fun t j ↦ R.chC m j t ω) = true} ≤ W st₀ * (r₁⁻¹) ^ d)
    (ζe : ℝ) (hζe_pos : ζe > 0)
    (htr_e : ∀ k : ℕ, (lyapIter (net.plants i).A (net.plants i).Qw k
      (net.plants i).steadyErrCov).trace < ζe * (r₀ ^ 2) ^ (k + 1))
    (Cw : ℝ) (hCw_pos : Cw > 0)
    (hCw_le : ∀ t' k' : ℕ, t' ≤ k' → k' - t' < (net.plants i).v →
      ∫ ω, (∑ q ∈ Finset.range (k' - t'), (net.plants i).A ^ q *ᵥ R.w i (k' - 1 - q) ω) ⬝ᵥ
        (∑ q ∈ Finset.range (k' - t'), (net.plants i).A ^ q *ᵥ R.w i (k' - 1 - q) ω) ∂P ≤ Cw)
    (CM : ℝ)
    (hM_le : ∀ {d : ℕ}, d < (net.plants i).v →
      normSqMat ((net.plants i).phi ^ d) ≤ CM ∧
      normSqMat ((net.plants i).A ^ d - (net.plants i).phi ^ d) ≤ CM)
    (q : ℝ) (hq_def : q = r₀2 / r₁) (hq_nn : 0 ≤ q)
    {p : (Fin k × Fin k) × (Fin k × Fin k)} (hsPtP : p.1.1.1 < p.1.2.1)
    (htPs : p.1.2.1 < p.2.1.1) (hst : p.2.1.1 < p.2.2.1)
    (htv : k < p.2.2.1 + (net.plants i).v)
    (hE_fac : ∃ A : Set ((idx : chanTimeRangeIndices net 0 k) → WncsShockType net idx.1),
      MeasurableSet A ∧
      {ω | lastTrueOpt (fun r ↦ persGamma net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) k = some p.2.2.1 ∧
        lastTrueOpt (fun r ↦ persGamma net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) p.2.2.1 = some p.1.2.1 ∧
        lastTrueOpt (fun r ↦ persBeta net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) p.1.2.1 = some p.1.1.1 ∧
        lastTrueOpt (fun r ↦ persBeta net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) p.2.2.1 = some p.2.1.1} =
        (fun ω (idx : chanTimeRangeIndices net 0 k) ↦ localShockFun R idx.1 ω) ⁻¹' A)
    (hE_null : NullMeasurableSet
      {ω | lastTrueOpt (fun r ↦ persGamma net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) k = some p.2.2.1 ∧
        lastTrueOpt (fun r ↦ persGamma net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) p.2.2.1 = some p.1.2.1 ∧
        lastTrueOpt (fun r ↦ persBeta net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) p.1.2.1 = some p.1.1.1 ∧
        lastTrueOpt (fun r ↦ persBeta net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) p.2.2.1 = some p.2.1.1} P) :
    let π := (persistentPolicy net F hF).toCausalPolicy
    let Cwait₂ : ℝ := 6 * CM * ζe * r₀2 + 3 * Cw
    let E_two : Set Ω := {ω |
      lastTrueOpt (fun r ↦ persGamma net F m i him (fun a j ↦ R.chS m j a ω)
        (fun a j ↦ R.chC m j a ω) r) k = some p.2.2.1 ∧
      lastTrueOpt (fun r ↦ persGamma net F m i him (fun a j ↦ R.chS m j a ω)
        (fun a j ↦ R.chC m j a ω) r) p.2.2.1 = some p.1.2.1 ∧
      lastTrueOpt (fun r ↦ persBeta net F m i him (fun a j ↦ R.chS m j a ω)
        (fun a j ↦ R.chC m j a ω) r) p.1.2.1 = some p.1.1.1 ∧
      lastTrueOpt (fun r ↦ persBeta net F m i him (fun a j ↦ R.chS m j a ω)
        (fun a j ↦ R.chC m j a ω) r) p.2.2.1 = some p.2.1.1}
    ∫ ω in E_two, clPlant π R xhat0 buf0 i k ω ⬝ᵥ clPlant π R xhat0 buf0 i k ω ∂P ≤
      (Wmax * r₁ ^ 2 * Cwait₂) * q ^ (p.2.2.1 - p.1.1.1) := by
  have := R.hProb
  intro π Cwait₂ E_two
  let Pl := net.plants i
  let β_fn : Ω → ℕ → Bool := fun ω t ↦ persBeta net F m i him (fun r j ↦ R.chS m j r ω)
    (fun r j ↦ R.chC m j r ω) t
  let γ_fn : Ω → ℕ → Bool := fun ω t ↦ persGamma net F m i him (fun r j ↦ R.chS m j r ω)
    (fun r j ↦ R.chC m j r ω) t
  have hβ_eq : ∀ ω t, clBeta π R xhat0 buf0 i t ω = β_fn ω t :=
    fun ω t ↦ clBeta_eq_persBeta net F hF R xhat0 buf0 him t ω
  have hγ_eq : ∀ ω t, clGamma π R xhat0 buf0 i t ω = γ_fn ω t :=
    fun ω t ↦ clGamma_eq_persGamma net F hF R xhat0 buf0 him t ω
  have hr₀2_gt0 : 0 ≤ r₀2 := hr₀_sq ▸ sq_nonneg r₀
  have hWmax_nn : 0 ≤ Wmax :=
    zero_le_one.trans (hW_target.symm.le.trans (hW_le_max _))
  have hCM_nn : 0 ≤ CM := (normSqMat_nonneg _).trans (hM_le (net.plants i).hv).1
  by_cases hne : E_two.Nonempty
  · obtain ⟨ω₀, hω₀⟩ := hne
    let sP := p.1.1.1; let tP := p.1.2.1; let s := p.2.1.1; let t := p.2.2.1
    let d := k - t
    let M₁ := Pl.phi ^ d; let M₂ := Pl.A ^ d - Pl.phi ^ d
    let Xt ω := shockFreeFwd Pl (clSensorErr π R xhat0 buf0 i sP) (R.w i) sP (t - sP) ω
    let Et ω := shockFreeFwd Pl (clSensorErr π R xhat0 buf0 i s) (R.w i) s (t - s) ω
    let Wt ω := ∑ q ∈ Finset.range d, Pl.A ^ q *ᵥ R.w i (k - 1 - q) ω
    let G ω := M₁ *ᵥ Xt ω + M₂ *ᵥ Et ω + Wt ω
    have htP_v : tP + Pl.v ≤ t := by
      obtain ⟨_, hγt0, _⟩ := (lastTrueOpt_some_iff (γ_fn ω₀) k t).mp hω₀.1
      obtain ⟨_, hγtP0, _⟩ := (lastTrueOpt_some_iff (γ_fn ω₀) t tP).mp hω₀.2.1
      have hno_v := pers_after_downlink_no_gamma net F m i him (fun r j ↦ R.chS m j r ω₀)
        (fun r j ↦ R.chC m j r ω₀) hγtP0
      by_contra hlt; dsimp only [Pl] at hlt
      have hbad := hno_v t (htPs.trans hst) (by omega)
      simp only [γ_fn] at hγt0; rw [hbad] at hγt0; cases hγt0
    have h_eq : ∀ ω ∈ E_two, clPlant π R xhat0 buf0 i k ω = G ω := by
      intro ω ⟨hgk, hgt, hlsp, hls⟩
      obtain ⟨_, hγt, hnoγ⟩ := (lastTrueOpt_some_iff (γ_fn ω) k t).mp hgk
      obtain ⟨_, hγtP, hnoγP⟩ := (lastTrueOpt_some_iff (γ_fn ω) t tP).mp hgt
      obtain ⟨_, hβsP, hnoβP⟩ := (lastTrueOpt_some_iff (β_fn ω) tP sP).mp hlsp
      obtain ⟨_, hβs, hnoβ⟩ := (lastTrueOpt_some_iff (β_fn ω) t s).mp hls
      have hx_t : clPlant π R xhat0 buf0 i t ω = Xt ω := by
        dsimp only [Xt, Pl]
        rw [clPlant_eq_plantState, shockFreeFwd_eq_sum, clSensorErr_eq_sensorError,
          Nat.add_sub_of_le (hsPtP.le.trans (htPs.le.trans hst.le))]
        exact plantState_reset_of_downlink (net.plants i) (R.x0 i ω)
          (R.x0 i ω - R.es0 i ω) (xhat0 i) (buf0 i) (fun r ↦ R.w i r ω)
          (fun r ↦ R.v i r ω) (fun r ↦ clBeta π R xhat0 buf0 i r ω)
          (fun r ↦ clGamma π R xhat0 buf0 i r ω) (fun r ↦ clControl π R xhat0 buf0 i r ω)
          (fun r ↦ (clControl_eq_appliedControl π R xhat0 buf0 i r ω).trans
            (by simp_rw [clRemoteEst_eq_remoteEstimate]))
          hsPtP (by rw [hβ_eq]; exact hβsP) (fun r h1 h2 ↦ by rw [hβ_eq]; exact hnoβP r h1 h2)
          (by rw [hγ_eq]; exact hγtP) htP_v (fun r h1 h2 ↦ by rw [hγ_eq]; exact hnoγP r h1 h2)
      have he_t : clRemoteErr π R xhat0 buf0 i t ω = Et ω := by
        dsimp only [Et, Pl]
        rw [clRemoteErr_eq_remoteError, shockFreeFwd_eq_sum, clSensorErr_eq_sensorError,
          Nat.add_sub_of_le hst.le,
          remoteError_of_uplink (net.plants i) (R.x0 i ω) (R.x0 i ω - R.es0 i ω) (xhat0 i)
            (fun r ↦ clControl π R xhat0 buf0 i r ω) (fun r ↦ R.w i r ω)
            (fun r ↦ R.v i r ω) (fun r ↦ clBeta π R xhat0 buf0 i r ω)
            hst (by rw [hβ_eq]; exact hβs) (fun r h1 h2 ↦ by rw [hβ_eq]; exact hnoβ r h1 h2)]
      have hadd := plantState_add_of_no_downlink (net.plants i) (R.x0 i ω)
        (R.x0 i ω - R.es0 i ω) (xhat0 i) (buf0 i) (fun r ↦ R.w i r ω) (fun r ↦ R.v i r ω)
        (fun r ↦ clBeta π R xhat0 buf0 i r ω) (fun r ↦ clGamma π R xhat0 buf0 i r ω)
        (fun r ↦ clControl π R xhat0 buf0 i r ω)
        (fun r ↦ (clControl_eq_appliedControl π R xhat0 buf0 i r ω).trans
          (by simp_rw [clRemoteEst_eq_remoteEstimate]))
        (t := t) (d := d) (by rw [hγ_eq]; exact hγt)
        (fun r h1 h2 ↦ by rw [hγ_eq]; exact hnoγ r h1 (by omega))
      rw [show t + d = k by omega] at hadd
      dsimp only [G, M₁, M₂, Pl]
      rw [clPlant_eq_plantState, hadd, ← clPlant_eq_plantState, ← clRemoteErr_eq_remoteError,
        hx_t, he_t]
    have hset_eq : ∫ ω in E_two, clPlant π R xhat0 buf0 i k ω ⬝ᵥ
          clPlant π R xhat0 buf0 i k ω ∂P = ∫ ω in E_two, G ω ⬝ᵥ G ω ∂P :=
      setIntegral_congr_ae₀ hE_null (Eventually.of_forall fun ω hω ↦ by rw [h_eq ω hω])
    obtain ⟨hX_fac, hX_L2, hX_mom0⟩ := shockFreeFwd_clSensorErr_data π R xhat0 buf0 i
      (hsPtP.le.trans (htPs.le.trans hst.le)) p.2.2.isLt.le htr_e
    obtain ⟨hEt_fac, hE_L2, hE_mom0⟩ := shockFreeFwd_clSensorErr_data π R xhat0 buf0 i
      hst.le p.2.2.isLt.le htr_e
    have hX_mom : ∫ ω, Xt ω ⬝ᵥ Xt ω ∂P ≤ ζe * r₀2 * (r₀ ^ 2) ^ (t - sP) := by
      calc ∫ ω, Xt ω ⬝ᵥ Xt ω ∂P ≤ ζe * (r₀ ^ 2) ^ (t - sP + 1) := hX_mom0
        _ = ζe * r₀2 * (r₀ ^ 2) ^ (t - sP) := by rw [pow_succ', hr₀_sq]; ring
    have hE_mom : ∫ ω, Et ω ⬝ᵥ Et ω ∂P ≤ ζe * r₀2 * (r₀ ^ 2) ^ (t - sP) := by
      calc ∫ ω, Et ω ⬝ᵥ Et ω ∂P ≤ ζe * (r₀ ^ 2) ^ (t - s + 1) := hE_mom0
        _ ≤ ζe * (r₀ ^ 2) ^ (t - sP + 1) := mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (one_le_pow₀ hr₀_ge1) (by omega)) hζe_pos.le
        _ = ζe * r₀2 * (r₀ ^ 2) ^ (t - sP) := by rw [pow_succ', hr₀_sq]; ring
    have hdv : k - t < (net.plants i).v := by dsimp only [Pl, t] at htv ⊢; omega
    obtain ⟨hW_fac, hW_L2, _, _, _⟩ := wTail_prop R i p.2.2.isLt.le hdv
    have hW_mom : ∫ ω, Wt ω ⬝ᵥ Wt ω ∂P ≤ Cw * (r₀ ^ 2) ^ (t - sP) :=
      (hCw_le t k p.2.2.isLt.le hdv).trans
        (le_mul_of_one_le_right hCw_pos.le (one_le_pow₀ (one_le_pow₀ hr₀_ge1)))
    obtain ⟨hM₁_le, hM₂_le⟩ := hM_le (show d < Pl.v by omega)
    obtain ⟨hG_fac, _, hG_bd⟩ := waitComb_bound R i k M₁ M₂ hX_fac hEt_fac hW_fac
      hX_L2 hE_L2 hW_L2 hM₁_le hM₂_le hX_mom hE_mom hW_mom
    have hG_bd' : ∫ ω, G ω ⬝ᵥ G ω ∂P ≤ Cwait₂ * (r₀ ^ 2) ^ (t - sP) :=
      hG_bd.trans_eq (by dsimp only [Cwait₂]; ring)
    have hP_le : P.real E_two ≤ Wmax * r₁ ^ 2 * (r₁⁻¹) ^ (t - sP) :=
      twoStep_noHit_prob_le F m i him hr₁_gt1 R W hW_le_max hW_target hnoHit_le
        hsPtP (htPs.trans hst) (fun _ hω ↦ ⟨hω.2.1, hω.2.2.1⟩)
    rw [hset_eq, setIntegral_eq_measureReal_mul_chan_data R k hE_fac hG_fac]
    have hint_nn : 0 ≤ ∫ ω, G ω ⬝ᵥ G ω ∂P :=
      integral_nonneg fun _ ↦ dotProduct_self_star_nonneg _
    have hq_eq : (r₁⁻¹) ^ (t - sP) * (r₀ ^ 2) ^ (t - sP) = q ^ (t - sP) := by
      rw [hr₀_sq, ← mul_pow, hq_def, div_eq_mul_inv, mul_comm]
    have hCwait₂_nn : 0 ≤ Cwait₂ := by dsimp only [Cwait₂]; positivity
    calc P.real E_two * ∫ ω, G ω ⬝ᵥ G ω ∂P
        ≤ (Wmax * r₁ ^ 2 * (r₁⁻¹) ^ (t - sP)) * (Cwait₂ * (r₀ ^ 2) ^ (t - sP)) :=
          mul_le_mul hP_le hG_bd' hint_nn (by positivity)
      _ = Wmax * r₁ ^ 2 * Cwait₂ * ((r₁⁻¹) ^ (t - sP) * (r₀ ^ 2) ^ (t - sP)) := by ring
      _ = (Wmax * r₁ ^ 2 * Cwait₂) * q ^ (t - sP) := by rw [hq_eq]
  · have hempty : E_two = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hempty, Measure.restrict_empty, integral_zero_measure]
    have hCwait₂_nn : 0 ≤ Cwait₂ := by dsimp only [Cwait₂]; positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg hWmax_nn (sq_nonneg r₁)) hCwait₂_nn)
      (pow_nonneg hq_nn _)

lemma first_wait_term_bound {net : WncsNetwork} (F : Fin net.M → Finset (Fin net.N))
    (hF : IsUnstablePartition net F) (m : Fin net.M) (i : Fin net.N) (him : i ∈ F m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (R : WncsRealization net Ω P)
    (hInit : HasBoundedInitEnergy R)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (k : ℕ) (r₀2 r₀ : ℝ) (hr₀_ge1 : 1 ≤ r₀) (hr₀_sq : r₀ ^ 2 = r₀2)
    (Col : ℝ) (hCol_le : ∀ k : ℕ,
      ∫ ω, openLoopPlant (net.plants i) (R.x0 i ω) (buf0 i) (fun t ↦ R.w i t ω) k ⬝ᵥ
        openLoopPlant (net.plants i) (R.x0 i ω) (buf0 i) (fun t ↦ R.w i t ω) k ∂P ≤
        Col * (r₀ ^ 2) ^ (k + 1))
    (ζe : ℝ) (hζe_pos : ζe > 0)
    (htr_e : ∀ k : ℕ, (lyapIter (net.plants i).A (net.plants i).Qw k
      (net.plants i).steadyErrCov).trace < ζe * (r₀ ^ 2) ^ (k + 1))
    (Cw : ℝ) (hCw_pos : Cw > 0)
    (hCw_le : ∀ t' k' : ℕ, t' ≤ k' → k' - t' < (net.plants i).v →
      ∫ ω, (∑ q ∈ Finset.range (k' - t'), (net.plants i).A ^ q *ᵥ R.w i (k' - 1 - q) ω) ⬝ᵥ
        (∑ q ∈ Finset.range (k' - t'), (net.plants i).A ^ q *ᵥ R.w i (k' - 1 - q) ω) ∂P ≤ Cw)
    (CM : ℝ)
    (hM_le : ∀ {d : ℕ}, d < (net.plants i).v →
      normSqMat ((net.plants i).phi ^ d) ≤ CM ∧
      normSqMat ((net.plants i).A ^ d - (net.plants i).phi ^ d) ≤ CM)
    {p : Fin k × Fin k} (hst : p.1.1 < p.2.1) (htv : k < p.2.1 + (net.plants i).v)
    (hE_fac : ∃ A : Set ((idx : chanTimeRangeIndices net 0 k) → WncsShockType net idx.1),
      MeasurableSet A ∧
      {ω | lastTrueOpt (fun r ↦ persGamma net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) k = some p.2.1 ∧
        lastTrueOpt (fun r ↦ persGamma net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) p.2.1 = none ∧
        lastTrueOpt (fun r ↦ persBeta net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) p.2.1 = some p.1.1} =
        (fun ω (idx : chanTimeRangeIndices net 0 k) ↦ localShockFun R idx.1 ω) ⁻¹' A)
    (hE_null : NullMeasurableSet
      {ω | lastTrueOpt (fun r ↦ persGamma net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) k = some p.2.1 ∧
        lastTrueOpt (fun r ↦ persGamma net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) p.2.1 = none ∧
        lastTrueOpt (fun r ↦ persBeta net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) p.2.1 = some p.1.1} P) :
    let π := (persistentPolicy net F hF).toCausalPolicy
    let Cwait₁ : ℝ := 3 * CM * Col * r₀2 + 3 * CM * ζe * r₀2 + 3 * Cw
    let E_first : Set Ω :=
      {ω | lastTrueOpt (fun r ↦ persGamma net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) k = some p.2.1 ∧
        lastTrueOpt (fun r ↦ persGamma net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) p.2.1 = none ∧
        lastTrueOpt (fun r ↦ persBeta net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) p.2.1 = some p.1.1}
    ∫ ω in E_first, clPlant π R xhat0 buf0 i k ω ⬝ᵥ clPlant π R xhat0 buf0 i k ω ∂P ≤
      P.real E_first * (Cwait₁ * (r₀ ^ 2) ^ p.2.1) := by
  have := R.hProb
  intro π Cwait₁ E_first
  let Pl := net.plants i
  let β_fn : Ω → ℕ → Bool := fun ω t ↦ persBeta net F m i him (fun r j ↦ R.chS m j r ω)
    (fun r j ↦ R.chC m j r ω) t
  let γ_fn : Ω → ℕ → Bool := fun ω t ↦ persGamma net F m i him (fun r j ↦ R.chS m j r ω)
    (fun r j ↦ R.chC m j r ω) t
  have hβ_eq : ∀ ω t, clBeta π R xhat0 buf0 i t ω = β_fn ω t :=
    fun ω t ↦ clBeta_eq_persBeta net F hF R xhat0 buf0 him t ω
  have hγ_eq : ∀ ω t, clGamma π R xhat0 buf0 i t ω = γ_fn ω t :=
    fun ω t ↦ clGamma_eq_persGamma net F hF R xhat0 buf0 him t ω
  let s := p.1.1; let t := p.2.1; let d := k - t
  let M₁ := Pl.phi ^ d; let M₂ := Pl.A ^ d - Pl.phi ^ d
  let Xt ω := openLoopPlant Pl (R.x0 i ω) (buf0 i) (fun r ↦ R.w i r ω) t
  let Et ω := shockFreeFwd Pl (clSensorErr π R xhat0 buf0 i s) (R.w i) s (t - s) ω
  let Wt ω := ∑ q ∈ Finset.range d, Pl.A ^ q *ᵥ R.w i (k - 1 - q) ω
  let G ω := M₁ *ᵥ Xt ω + M₂ *ᵥ Et ω + Wt ω
  have h_eq : ∀ ω ∈ E_first, clPlant π R xhat0 buf0 i k ω = G ω := by
    intro ω ⟨hgk, hgt, hls⟩
    obtain ⟨_, hγt, hnoγ⟩ := (lastTrueOpt_some_iff (γ_fn ω) k t).mp hgk
    have hno_before := (lastTrueOpt_none_iff (γ_fn ω) t).mp hgt
    obtain ⟨_, hβs, hnoβ⟩ := (lastTrueOpt_some_iff (β_fn ω) t s).mp hls
    have hx_t : clPlant π R xhat0 buf0 i t ω = Xt ω :=
      clPlant_eq_openLoopPlant_of_no_gamma π R xhat0 buf0 i ω fun r hr ↦ by
        rw [hγ_eq, hno_before r hr]
    have he_t : clRemoteErr π R xhat0 buf0 i t ω = Et ω := by
      dsimp only [Et, Pl]
      rw [clRemoteErr_eq_remoteError, shockFreeFwd_eq_sum, clSensorErr_eq_sensorError,
        Nat.add_sub_of_le hst.le,
        remoteError_of_uplink (net.plants i) (R.x0 i ω) (R.x0 i ω - R.es0 i ω) (xhat0 i)
          (fun r ↦ clControl π R xhat0 buf0 i r ω) (fun r ↦ R.w i r ω) (fun r ↦ R.v i r ω)
          (fun r ↦ clBeta π R xhat0 buf0 i r ω) hst (by rw [hβ_eq]; exact hβs)
          (fun r h1 h2 ↦ by rw [hβ_eq]; exact hnoβ r h1 h2)]
    have hadd := plantState_add_of_no_downlink (net.plants i) (R.x0 i ω)
      (R.x0 i ω - R.es0 i ω) (xhat0 i) (buf0 i) (fun r ↦ R.w i r ω) (fun r ↦ R.v i r ω)
      (fun r ↦ clBeta π R xhat0 buf0 i r ω) (fun r ↦ clGamma π R xhat0 buf0 i r ω)
      (fun r ↦ clControl π R xhat0 buf0 i r ω)
      (fun r ↦ (clControl_eq_appliedControl π R xhat0 buf0 i r ω).trans
        (by simp_rw [clRemoteEst_eq_remoteEstimate]))
      (t := t) (d := d) (by rw [hγ_eq]; exact hγt)
      (fun r h1 h2 ↦ by rw [hγ_eq]; exact hnoγ r h1 (by omega))
    rw [show t + d = k by omega] at hadd
    dsimp only [G, M₁, M₂, Pl]
    rw [clPlant_eq_plantState, hadd, ← clPlant_eq_plantState, ← clRemoteErr_eq_remoteError,
      hx_t, he_t]
  have hset_eq : ∫ ω in E_first, clPlant π R xhat0 buf0 i k ω ⬝ᵥ
        clPlant π R xhat0 buf0 i k ω ∂P = ∫ ω in E_first, G ω ⬝ᵥ G ω ∂P :=
    setIntegral_congr_ae₀ hE_null (Eventually.of_forall fun ω hω ↦ by rw [h_eq ω hω])
  obtain ⟨fX, hfX, hfX_eq⟩ := openLoop_fromPrefix R buf0 i t
  have hX_fac : ∃ f : ((idx : dataShockIndices net k) → WncsShockType net idx.1) → Fin Pl.n → ℝ,
      Measurable f ∧ ∀ ω, Xt ω = f (fun idx ↦ localShockFun R idx.1 ω) := by
    let proj : ((idx : dataShockIndices net k) → WncsShockType net idx.1) →
        ((idx : dataShockIndices net t) → WncsShockType net idx.1) :=
      fun q idx ↦ q ⟨idx.1, dataShockIndices_mono net p.2.isLt.le idx.2⟩
    exact ⟨fX ∘ proj, hfX.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _), hfX_eq⟩
  obtain ⟨hEt_fac, hE_L2, hE_mom0⟩ := shockFreeFwd_clSensorErr_data π R xhat0 buf0 i
    hst.le p.2.isLt.le htr_e
  have hE_mom : ∫ ω, Et ω ⬝ᵥ Et ω ∂P ≤ ζe * r₀2 * (r₀ ^ 2) ^ t := by
    calc ∫ ω, Et ω ⬝ᵥ Et ω ∂P ≤ ζe * (r₀ ^ 2) ^ (t - s + 1) := hE_mom0
      _ ≤ ζe * (r₀ ^ 2) ^ (t + 1) := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (one_le_pow₀ hr₀_ge1) (by omega)) hζe_pos.le
      _ = ζe * r₀2 * (r₀ ^ 2) ^ t := by rw [pow_succ', hr₀_sq]; ring
  have hX_mom : ∫ ω, Xt ω ⬝ᵥ Xt ω ∂P ≤ Col * r₀2 * (r₀ ^ 2) ^ t := by
    calc ∫ ω, Xt ω ⬝ᵥ Xt ω ∂P ≤ Col * (r₀ ^ 2) ^ (t + 1) := hCol_le t
      _ = Col * r₀2 * (r₀ ^ 2) ^ t := by rw [pow_succ', hr₀_sq]; ring
  have hdv : k - t < (net.plants i).v := by dsimp only [Pl, t] at htv ⊢; omega
  obtain ⟨hW_fac, hW_L2, _, _, _⟩ := wTail_prop R i p.2.isLt.le hdv
  have hW_mom : ∫ ω, Wt ω ⬝ᵥ Wt ω ∂P ≤ Cw * (r₀ ^ 2) ^ t :=
    (hCw_le t k p.2.isLt.le hdv).trans
      (le_mul_of_one_le_right hCw_pos.le (one_le_pow₀ (one_le_pow₀ hr₀_ge1)))
  obtain ⟨hM₁_le, hM₂_le⟩ := hM_le (show d < Pl.v by omega)
  obtain ⟨hG_fac, _, hG_bd⟩ := waitComb_bound R i k M₁ M₂ hX_fac hEt_fac hW_fac
    (openLoop_prop R hInit buf0 i t).1 hE_L2 hW_L2 hM₁_le hM₂_le hX_mom hE_mom hW_mom
  have hG_bd' : ∫ ω, G ω ⬝ᵥ G ω ∂P ≤ Cwait₁ * (r₀ ^ 2) ^ t :=
    hG_bd.trans_eq (by dsimp only [Cwait₁]; ring)
  rw [hset_eq, setIntegral_eq_measureReal_mul_chan_data R k hE_fac hG_fac]
  exact mul_le_mul_of_nonneg_left hG_bd' measureReal_nonneg

end Papers.arxiv_2109_12562
