module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Royi Jacobovic, "Recursive Construction of
   a Nash Equilibrium in a Two-Player Nonzero-Sum Stopping Game with Asymmetric Information",
   arXiv:2112.06527, https://arxiv.org/abs/2112.06527, DOI: https://doi.org/10.1137/21m1465044.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_06527.GameDefs

import TauCeti.Probability.Process.StoppedValue

/-!
# Recursive Construction for the Asymmetric-Information Stopping Game

This module formalizes the finite-horizon recursive construction of Section 2.2 of
`arXiv:2112.06527` (`main.tex`), defining the bounded hitting time,
Player 1's recursive step payoff, the value processes `player1Value` ($W^{1,n}$),
`player2Value` ($W^{2,n}$), and `condValueV` ($V^n$), the recursive sequences `tauTilde`,
`tauSeq`, `nuTilde`, `nuSeq`, `thetaSeq`, and `thetaStar`, and `IsGameRecursion`.

## Main declarations

* `Papers.arxiv_2112_06527.hittingTime`: first hitting time on `{0, ..., T}` in `WithTop ℕ`.
* `Papers.arxiv_2112_06527.player1StepPayoff`: Player 1's step payoff at `τ` against `ν`.
* `Papers.arxiv_2112_06527.player1Value`, `Papers.arxiv_2112_06527.player2Value`,
  `Papers.arxiv_2112_06527.condValueV`: conditional essential suprema $W^{1,n}$, $W^{2,n}$,
  and $V^n$, with measurability and `IsFamilyEssSup` realizations.
* `Papers.arxiv_2112_06527.tauTilde`, `Papers.arxiv_2112_06527.tauSeq`,
  `Papers.arxiv_2112_06527.nuTilde`, `Papers.arxiv_2112_06527.nuSeq`,
  `Papers.arxiv_2112_06527.thetaSeq`, `Papers.arxiv_2112_06527.thetaStar`: recursive
  sequences and sound stopping-time properties (`tauSeq 1, 2`, `nuSeq 1, 2`, `thetaSeq n`,
  and `thetaStar`).
* `Papers.arxiv_2112_06527.IsGameRecursion`,
  `Papers.arxiv_2112_06527.isGameRecursion_canonical`: specification and canonical realization.

## Source correspondence

* `subsec: recursive construction` (`main.tex:171-186, 204-212`).

## Formalization Notes

General stopping-time measurability (`tauSeq n ∈ 𝒯(𝔽)` and `nuSeq n ∈ 𝒯(𝔾^{τ_{n-1}})`) and
almost-sure monotonicity of `(tauSeq n)` and `(nuSeq n)` fail starting at `n = 3` and are omitted
here; only the sound measurability, horizon bounds, and stopping-time properties (`tauSeq 1, 2`,
`nuSeq 1, 2`, `thetaSeq n`, `thetaStar`) are established.
-/

public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2112_06527

section HittingTime

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- First date `t ≤ T` at which `A t ω = B t ω`, taking values in `WithTop ℕ` (`⊤` if never hit
on `{0, ..., T}`). -/
noncomputable def hittingTime {α : Type*} (T : ℕ) (A B : ℕ → Ω → α) (ω : Ω) : WithTop ℕ :=
  sInf {k : WithTop ℕ | ∃ t ≤ T, k = (t : WithTop ℕ) ∧ A t ω = B t ω}

/-- Definitional unfolding of `hittingTime`. -/
theorem hittingTime_def {α : Type*} (T : ℕ) (A B : ℕ → Ω → α) :
    hittingTime T A B =
      fun ω ↦ sInf {k : WithTop ℕ | ∃ t ≤ T, k = (t : WithTop ℕ) ∧ A t ω = B t ω} := by
  ext ω; simp only [hittingTime]

/-- Evaluation of `hittingTime`. -/
@[simp, grind =]
theorem hittingTime_apply {α : Type*} (T : ℕ) (A B : ℕ → Ω → α) (ω : Ω) :
    hittingTime T A B ω =
      sInf {k : WithTop ℕ | ∃ t ≤ T, k = (t : WithTop ℕ) ∧ A t ω = B t ω} := by
  simp only [hittingTime]

/-- Sublevel characterization of `hittingTime` at any finite date `k : ℕ`. -/
theorem hittingTime_le_iff {α : Type*} {T k : ℕ} {A B : ℕ → Ω → α} {ω : Ω} :
    hittingTime T A B ω ≤ (k : WithTop ℕ) ↔ ∃ t ≤ min k T, A t ω = B t ω := by
  classical
  constructor
  · intro hle
    let s : Finset ℕ := (Finset.range (T + 1)).filter (fun t ↦ A t ω = B t ω)
    by_cases hs : s.Nonempty
    · let t₀ : ℕ := s.min' hs
      have hm := Finset.mem_filter.mp (s.min'_mem hs)
      have ht₀_T : t₀ ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1)
      have ht₀_le : (t₀ : WithTop ℕ) ≤ hittingTime T A B ω := by
        rw [hittingTime_apply, le_sInf_iff]
        rintro m ⟨t, htT, rfl, hAB⟩
        exact WithTop.coe_le_coe.mpr (Finset.min'_le s t
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le htT), hAB⟩))
      exact ⟨t₀, le_min (WithTop.coe_le_coe.mp (ht₀_le.trans hle)) ht₀_T, hm.2⟩
    · have hemp : {m : WithTop ℕ | ∃ t ≤ T, m = (t : WithTop ℕ) ∧ A t ω = B t ω} = ∅ := by
        ext m; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨t, htT, rfl, hAB⟩
        exact hs ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le htT), hAB⟩⟩
      rw [hittingTime_apply, hemp, sInf_empty] at hle
      exact absurd hle (not_le_of_gt (WithTop.coe_lt_top k))
  · rintro ⟨t, ht, hAB⟩
    rw [hittingTime_apply]
    have hmem : (t : WithTop ℕ) ∈
        {m : WithTop ℕ | ∃ s ≤ T, m = (s : WithTop ℕ) ∧ A s ω = B s ω} :=
      ⟨t, (le_min_iff.mp ht).2, rfl, hAB⟩
    exact (sInf_le hmem).trans (WithTop.coe_le_coe.mpr (le_min_iff.mp ht).1)

/-- Strict lower-bound characterization of `hittingTime` at any finite date `k : ℕ`. -/
theorem lt_hittingTime_iff {α : Type*} {T k : ℕ} {A B : ℕ → Ω → α} {ω : Ω} :
    (k : WithTop ℕ) < hittingTime T A B ω ↔ ∀ t ≤ min k T, A t ω ≠ B t ω := by
  rw [← not_le, hittingTime_le_iff]; push Not; rfl

/-- Lower-bound characterization of `hittingTime` at any finite date `k : ℕ`. -/
theorem le_hittingTime_iff {α : Type*} {T k : ℕ} {A B : ℕ → Ω → α} {ω : Ω} :
    (k : WithTop ℕ) ≤ hittingTime T A B ω ↔ ∀ t ≤ T, t < k → A t ω ≠ B t ω := by
  rw [hittingTime_apply, le_sInf_iff]
  constructor
  · intro h t htT htk hAB
    have hk : k ≤ t := by simpa using h (t : WithTop ℕ) ⟨t, htT, rfl, hAB⟩
    omega
  · rintro h m ⟨t, htT, rfl, hAB⟩
    refine WithTop.coe_le_coe.mpr ?_; by_contra hlt; exact h t htT (not_le.mp hlt) hAB

/-- Characterization of `hittingTime` failing to hit on `{0, ..., T}`. -/
theorem hittingTime_eq_top_iff {α : Type*} {T : ℕ} {A B : ℕ → Ω → α} {ω : Ω} :
    hittingTime T A B ω = ⊤ ↔ ∀ t ≤ T, A t ω ≠ B t ω := by
  constructor
  · intro htop t htT hAB
    have hle : hittingTime T A B ω ≤ (t : WithTop ℕ) :=
      hittingTime_le_iff.mpr ⟨t, le_min le_rfl htT, hAB⟩
    rw [htop] at hle; exact not_le_of_gt (WithTop.coe_lt_top t) hle
  · intro hall
    have hemp : {m : WithTop ℕ | ∃ t ≤ T, m = (t : WithTop ℕ) ∧ A t ω = B t ω} = ∅ := by
      ext m; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨t, htT, rfl, hAB⟩; exact hall t htT hAB
    rw [hittingTime_apply, hemp, sInf_empty]

/-- If `A t` and `B t` are `ℱ t`-measurable for all `t ≤ T`, then `hittingTime T A B` is an
`ℱ`-stopping time. -/
theorem isStoppingTime_hittingTime {α : Type*} [MeasurableSpace α] [MeasurableEq α]
    {ℱ : Filtration ℕ m0} {T : ℕ} {A B : ℕ → Ω → α}
    (hA : ∀ t ≤ T, Measurable[ℱ t] (A t)) (hB : ∀ t ≤ T, Measurable[ℱ t] (B t)) :
    IsStoppingTime ℱ (hittingTime T A B) := by
  intro k
  change MeasurableSet[ℱ k] {ω : Ω | hittingTime T A B ω ≤ (k : WithTop ℕ)}
  have heq : {ω : Ω | hittingTime T A B ω ≤ (k : WithTop ℕ)} =
      ⋃ t ∈ Finset.range (min k T + 1), {ω : Ω | A t ω = B t ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, exists_prop]
    exact hittingTime_le_iff
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun t ht ↦ ?_
  have ht_le : t ≤ min k T := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  refine ℱ.mono (ht_le.trans (min_le_left k T)) _ ?_
  let : MeasurableSpace Ω := ℱ t
  exact measurableSet_eq_fun (hA t (ht_le.trans (min_le_right k T)))
    (hB t (ht_le.trans (min_le_right k T)))

/-- If `A t` and `B t` are `m0`-measurable for all `t ≤ T`, then `hittingTime T A B` is
`m0`-measurable. -/
theorem measurable_hittingTime {α : Type*} [MeasurableSpace α] [MeasurableEq α]
    {T : ℕ} {A B : ℕ → Ω → α}
    (hA : ∀ t ≤ T, Measurable[m0] (A t)) (hB : ∀ t ≤ T, Measurable[m0] (B t)) :
    Measurable[m0] (hittingTime T A B) :=
  (isStoppingTime_hittingTime (ℱ := Filtration.const ℕ m0 le_rfl) hA hB).measurable'

end HittingTime

section StepPayoffAndValues

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

private noncomputable def maxPayoffEnv (T : ℕ) (X Y : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  (Finset.range (T + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ max |X k ω| |Y k ω|)

private lemma maxPayoffEnv_nonneg (T : ℕ) (X Y : ℕ → Ω → ℝ) (ω : Ω) :
    0 ≤ maxPayoffEnv T X Y ω :=
  le_trans (le_max_of_le_left (abs_nonneg (X 0 ω)))
    (Finset.le_sup' (fun k ↦ max |X k ω| |Y k ω|) (Finset.mem_range.mpr (Nat.zero_lt_succ T)))

private lemma abs_le_maxPayoffEnv {T : ℕ} (X Y : ℕ → Ω → ℝ) {k : ℕ} (hk : k ≤ T) (ω : Ω) :
    |X k ω| ≤ maxPayoffEnv T X Y ω ∧ |Y k ω| ≤ maxPayoffEnv T X Y ω :=
  have hm := Finset.le_sup' (fun j ↦ max |X j ω| |Y j ω|)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  ⟨(le_max_left _ _).trans hm, (le_max_right _ _).trans hm⟩

private lemma measurable_finset_sup' {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → Ω → ℝ) (hf : ∀ a ∈ s, Measurable[m0] (f a)) :
    Measurable[m0] (fun ω ↦ s.sup' hs (fun a ↦ f a ω)) := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · rw [show (fun ω ↦ (insert a t).sup' hs (fun b ↦ f b ω)) =
          fun ω ↦ max (f a ω) (t.sup' ht (fun b ↦ f b ω)) from
        funext fun ω ↦ Finset.sup'_insert ht (fun b ↦ f b ω)]
      exact (hf a (Finset.mem_insert_self a t)).sup
        (ih ht fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integrable_maxPayoffEnv {P : Measure Ω} {ℱ₁ ℱ₂ : Filtration ℕ m0} {T : ℕ}
    {X Y : ℕ → Ω → ℝ} (hX : IsClassD P ℱ₁ T X) (hY : IsClassD P ℱ₂ T Y) :
    Integrable (maxPayoffEnv T X Y) P := by
  have hsum : Integrable (fun ω ↦ ∑ k ∈ Finset.range (T + 1), (|X k ω| + |Y k ω|)) P :=
    (integrable_finsetSum' (Finset.range (T + 1)) fun k hk ↦
      let hkT : k ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      (hX.integrable hkT).abs.add (hY.integrable hkT).abs).congr
      (ae_of_all P fun ω ↦ Finset.sum_apply ω (Finset.range (T + 1)) _)
  have hmeas : Measurable[m0] (maxPayoffEnv T X Y) :=
    measurable_finset_sup' (Finset.range (T + 1)) Finset.nonempty_range_add_one _ fun k _ ↦
      (continuous_abs.measurable.comp
        ((hX.stronglyAdapted k).measurable.mono (ℱ₁.le k) le_rfl)).sup
        (continuous_abs.measurable.comp
          ((hY.stronglyAdapted k).measurable.mono (ℱ₂.le k) le_rfl))
  refine hsum.mono hmeas.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (maxPayoffEnv_nonneg T X Y ω),
    Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))]
  exact Finset.sup'_le _ _ fun k hk ↦
    (max_le (le_add_of_nonneg_right (abs_nonneg _))
      (le_add_of_nonneg_left (abs_nonneg _))).trans
      (Finset.single_le_sum (fun j _ ↦ add_nonneg (abs_nonneg (X j ω)) (abs_nonneg (Y j ω))) hk)

/-- Player 1's step payoff at stopping time `τ` against `ν` on horizon `T`: equals
`stoppedValue X1 τ` on `{τ < ν}`, `X1 T` on `{τ ≥ ν ∧ ν = T}`, `stoppedValue Y1 ν` on
`{τ ≥ ν ∧ ν < T}`, and `0` otherwise. -/
noncomputable def player1StepPayoff (T : ℕ) (X1 Y1 : ℕ → Ω → ℝ)
    (τ ν : Ω → WithTop ℕ) (ω : Ω) : ℝ :=
  if τ ω < ν ω then stoppedValue X1 τ ω
  else if ν ω = (T : WithTop ℕ) then X1 T ω
  else if ν ω < (T : WithTop ℕ) then stoppedValue Y1 ν ω
  else 0

/-- Definitional unfolding of `player1StepPayoff`. -/
theorem player1StepPayoff_def (T : ℕ) (X1 Y1 : ℕ → Ω → ℝ) (τ ν : Ω → WithTop ℕ) :
    player1StepPayoff T X1 Y1 τ ν = fun ω ↦
      if τ ω < ν ω then stoppedValue X1 τ ω
      else if ν ω = (T : WithTop ℕ) then X1 T ω
      else if ν ω < (T : WithTop ℕ) then stoppedValue Y1 ν ω
      else 0 := by ext ω; simp only [player1StepPayoff]

/-- Evaluation of `player1StepPayoff`. -/
@[simp, grind =]
theorem player1StepPayoff_apply (T : ℕ) (X1 Y1 : ℕ → Ω → ℝ) (τ ν : Ω → WithTop ℕ) (ω : Ω) :
    player1StepPayoff T X1 Y1 τ ν ω =
      if τ ω < ν ω then stoppedValue X1 τ ω
      else if ν ω = (T : WithTop ℕ) then X1 T ω
      else if ν ω < (T : WithTop ℕ) then stoppedValue Y1 ν ω
      else 0 := by simp only [player1StepPayoff]

/-- `player1StepPayoff` respects `P`-almost-everywhere equality of random times. -/
theorem player1StepPayoff_congr_ae {P : Measure Ω} {T : ℕ} {X1 Y1 : ℕ → Ω → ℝ}
    {τ₁ τ₂ ν₁ ν₂ : Ω → WithTop ℕ} (hτ : τ₁ =ᵐ[P] τ₂) (hν : ν₁ =ᵐ[P] ν₂) :
    player1StepPayoff T X1 Y1 τ₁ ν₁ =ᵐ[P] player1StepPayoff T X1 Y1 τ₂ ν₂ := by
  filter_upwards [hτ, hν] with ω h1 h2
  simp only [player1StepPayoff_apply, stoppedValue, h1, h2]

/-- Measurability of `player1StepPayoff` for `m0`-measurable processes and random times. -/
theorem measurable_player1StepPayoff {T : ℕ} {X1 Y1 : ℕ → Ω → ℝ} {τ ν : Ω → WithTop ℕ}
    (hX1 : ∀ t, Measurable[m0] (X1 t)) (hY1 : ∀ t, Measurable[m0] (Y1 t))
    (hτ : Measurable[m0] τ) (hν : Measurable[m0] ν) :
    Measurable[m0] (player1StepPayoff T X1 Y1 τ ν) := by
  rw [player1StepPayoff_def]
  exact Measurable.ite (measurableSet_lt hτ hν) (measurable_stoppedValue_of_countable hX1 hτ)
    (Measurable.ite (measurableSet_eq_fun hν measurable_const) (hX1 T)
      (Measurable.ite (measurableSet_lt hν measurable_const)
        (measurable_stoppedValue_of_countable hY1 hν) measurable_const))

private lemma norm_player1StepPayoff_le_maxPayoffEnv {T : ℕ} {X1 Y1 : ℕ → Ω → ℝ}
    {τ ν : Ω → WithTop ℕ} {ω : Ω} (hν : ν ω ≤ (T : WithTop ℕ)) :
    ‖player1StepPayoff T X1 Y1 τ ν ω‖ ≤ maxPayoffEnv T X1 Y1 ω := by
  rw [player1StepPayoff_apply, Real.norm_eq_abs]
  split_ifs with h1 _ _
  · have hτT : τ ω ≤ (T : WithTop ℕ) := h1.le.trans hν
    lift τ ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top hτT with k hk
    rw [stoppedValue_of_eq hk.symm]
    exact (abs_le_maxPayoffEnv X1 Y1 (WithTop.coe_le_coe.mp (hk ▸ hτT)) ω).1
  · exact (abs_le_maxPayoffEnv X1 Y1 le_rfl ω).1
  · lift ν ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top hν with m hm
    rw [stoppedValue_of_eq hm.symm]
    exact (abs_le_maxPayoffEnv X1 Y1 (WithTop.coe_le_coe.mp (hm ▸ hν)) ω).2
  · rw [abs_zero]; exact maxPayoffEnv_nonneg T X1 Y1 ω

/-- Integrability of `player1StepPayoff` for class-$\mathcal{D}$ processes `X1, Y1`, a game
stopping time `τ`, and a measurable time `ν` bounded a.e. by `T`. -/
theorem integrable_player1StepPayoff {P : Measure Ω} {ℱ : Filtration ℕ m0} {t T : ℕ}
    {X1 Y1 : ℕ → Ω → ℝ} {τ ν : Ω → WithTop ℕ}
    (hX1 : IsClassD P ℱ T X1) (hY1 : IsClassD P ℱ T Y1)
    (hτ : IsGameStoppingTime P ℱ t T τ) (hνm : Measurable[m0] ν)
    (hνle : ∀ᵐ ω ∂P, ν ω ≤ (T : WithTop ℕ)) :
    Integrable (player1StepPayoff T X1 Y1 τ ν) P := by
  have hm : Measurable[m0] (player1StepPayoff T X1 Y1 τ ν) := measurable_player1StepPayoff
    (fun k ↦ (hX1.stronglyAdapted k).measurable.mono (ℱ.le k) le_rfl)
    (fun k ↦ (hY1.stronglyAdapted k).measurable.mono (ℱ.le k) le_rfl)
    hτ.isStoppingTime.measurable' hνm
  refine (integrable_maxPayoffEnv hX1 hY1).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hνle] with ω hω; exact norm_player1StepPayoff_le_maxPayoffEnv hω

private lemma norm_payoff2_le_maxPayoffEnv {T : ℕ} {X2 Y2 : ℕ → Ω → ℝ}
    {τ ν : Ω → WithTop ℕ} {ω : Ω} (hτ : τ ω ≤ (T : WithTop ℕ)) :
    ‖payoff2 X2 Y2 τ ν ω‖ ≤ maxPayoffEnv T X2 Y2 ω := by
  rw [payoff2_apply, Real.norm_eq_abs]
  split_ifs with h
  · have hνT : ν ω ≤ (T : WithTop ℕ) := h.le.trans hτ
    lift ν ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top hνT with k hk
    rw [stoppedValue_of_eq hk.symm]
    exact (abs_le_maxPayoffEnv X2 Y2 (WithTop.coe_le_coe.mp (hk ▸ hνT)) ω).1
  · lift τ ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top hτ with m hm
    rw [stoppedValue_of_eq hm.symm]
    exact (abs_le_maxPayoffEnv X2 Y2 (WithTop.coe_le_coe.mp (hm ▸ hτ)) ω).2

private lemma integrable_payoff2_of_measurable {P Q : Measure Ω} {𝒢 : Filtration ℕ m0} {T : ℕ}
    {X2 Y2 : ℕ → Ω → ℝ} {τ ν : Ω → WithTop ℕ}
    (hX2 : IsClassD P 𝒢 T X2) (hY2 : IsClassD P 𝒢 T Y2)
    (hM : Integrable (maxPayoffEnv T X2 Y2) Q) (hQP : Q ≪ P)
    (hτm : Measurable[m0] τ) (hνm : Measurable[m0] ν) (hτle : ∀ᵐ ω ∂P, τ ω ≤ (T : WithTop ℕ)) :
    Integrable (payoff2 X2 Y2 τ ν) Q := by
  have hm : Measurable[m0] (payoff2 X2 Y2 τ ν) := by
    rw [show payoff2 X2 Y2 τ ν =
        fun ω ↦ if ν ω < τ ω then stoppedValue X2 ν ω else stoppedValue Y2 τ ω from
      funext (payoff2_apply X2 Y2 τ ν)]
    exact Measurable.ite (measurableSet_lt hνm hτm)
      (measurable_stoppedValue_of_countable
        (fun k ↦ (hX2.stronglyAdapted k).measurable.mono (𝒢.le k) le_rfl) hνm)
      (measurable_stoppedValue_of_countable
        (fun k ↦ (hY2.stronglyAdapted k).measurable.mono (𝒢.le k) le_rfl) hτm)
  refine hM.mono' hm.aestronglyMeasurable ?_
  filter_upwards [hQP.ae_le hτle] with ω hω; exact norm_payoff2_le_maxPayoffEnv hω

private lemma isFamilyEssSup_condExp_family {m : MeasurableSpace Ω} (hm : m ≤ m0)
    {Q : Measure[m0] Ω} [IsProbabilityMeasure Q] {M : Ω → ℝ} (hM : Integrable M Q)
    {𝒰 : Set (Ω → ℝ)} (h𝒰_ne : 𝒰.Nonempty)
    (h𝒰 : ∀ U ∈ 𝒰, ∃ g : Ω → ℝ, U = Q[g | m] ∧ Integrable g Q ∧ g ≤ᵐ[Q] M) :
    IsFamilyEssSup (Q.trim hm) 𝒰 (familyEssSup (Q.trim hm) 𝒰) := by
  have hmeas : ∀ U ∈ 𝒰, AEMeasurable[m] U (Q.trim hm) := fun U hU ↦ by
    obtain ⟨g, rfl, _⟩ := h𝒰 U hU
    exact (stronglyMeasurable_condExp (m := m) (μ := Q)).measurable.aemeasurable
  refine isFamilyEssSup_familyEssSup h𝒰_ne hmeas ⟨Q[M | m],
    (stronglyMeasurable_condExp (m := m) (μ := Q)).measurable.aemeasurable, fun U hU ↦ ?_⟩
  obtain ⟨g, rfl, hg_int, hgM⟩ := h𝒰 U hU
  exact ae_le_trim_of_aemeasurable hm
    (stronglyMeasurable_condExp (m := m) (μ := Q)).measurable.aemeasurable
    (stronglyMeasurable_condExp (m := m) (μ := Q)).measurable.aemeasurable
    (condExp_mono hg_int hM hgM)

/-- Player 1's recursive value process $W^{1,n}_t$ given Player 2's stopping time `ν`. -/
noncomputable def player1Value (P : Measure Ω) (ℱ : Filtration ℕ m0) (T : ℕ)
    (X1 Y1 : ℕ → Ω → ℝ) (ν : Ω → WithTop ℕ) (t : ℕ) (ω : Ω) : ℝ :=
  familyEssSup (P.trim (ℱ.le t))
    {U : Ω → ℝ | ∃ τ, IsGameStoppingTime P ℱ t T τ ∧
      U = P[player1StepPayoff T X1 Y1 τ ν | ℱ t]} ω

/-- Definitional unfolding of `player1Value`. -/
theorem player1Value_def (P : Measure Ω) (ℱ : Filtration ℕ m0) (T : ℕ)
    (X1 Y1 : ℕ → Ω → ℝ) (ν : Ω → WithTop ℕ) (t : ℕ) :
    player1Value P ℱ T X1 Y1 ν t =
      familyEssSup (P.trim (ℱ.le t))
        {U : Ω → ℝ | ∃ τ, IsGameStoppingTime P ℱ t T τ ∧
          U = P[player1StepPayoff T X1 Y1 τ ν | ℱ t]} := by
  ext ω; simp only [player1Value]

/-- `player1Value ... t` is always `ℱ t`-measurable. -/
@[fun_prop]
theorem measurable_player1Value (P : Measure Ω) (ℱ : Filtration ℕ m0) (T : ℕ)
    (X1 Y1 : ℕ → Ω → ℝ) (ν : Ω → WithTop ℕ) (t : ℕ) :
    Measurable[ℱ t] (player1Value P ℱ T X1 Y1 ν t) := by
  rw [player1Value_def]; exact measurable_familyEssSup (P.trim (ℱ.le t)) _

/-- Essential-supremum realization for `player1Value` on `P.trim (ℱ.le t)`. -/
theorem isFamilyEssSup_player1Value {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {T : ℕ} {X1 Y1 : ℕ → Ω → ℝ} {ν : Ω → WithTop ℕ} {t : ℕ}
    (hX1 : IsClassD P ℱ T X1) (hY1 : IsClassD P ℱ T Y1)
    (hνm : Measurable[m0] ν) (hνle : ∀ᵐ ω ∂P, ν ω ≤ (T : WithTop ℕ)) (ht : t ≤ T) :
    IsFamilyEssSup (P.trim (ℱ.le t))
      {U : Ω → ℝ | ∃ τ, IsGameStoppingTime P ℱ t T τ ∧
        U = P[player1StepPayoff T X1 Y1 τ ν | ℱ t]}
      (player1Value P ℱ T X1 Y1 ν t) := by
  rw [player1Value_def]
  refine isFamilyEssSup_condExp_family (ℱ.le t) (integrable_maxPayoffEnv hX1 hY1)
    ⟨_, fun _ ↦ (T : WithTop ℕ), isGameStoppingTime_const P ℱ ht le_rfl, rfl⟩ ?_
  rintro _ ⟨τ, hτ, rfl⟩
  refine ⟨_, rfl, integrable_player1StepPayoff hX1 hY1 hτ hνm hνle, ?_⟩
  filter_upwards [hνle] with ω hω
  exact (le_abs_self _).trans
    ((Real.norm_eq_abs _).symm.le.trans (norm_player1StepPayoff_le_maxPayoffEnv hω))

/-- Player 2's recursive value process $W^{2,n}_t$ under the enlarged filtration `𝒢^τ`. -/
noncomputable def player2Value (P : Measure Ω) (𝒢 : Filtration ℕ m0) (T : ℕ)
    (X2 Y2 : ℕ → Ω → ℝ) (τ : Ω → WithTop ℕ)
    (hτ : ∀ s : ℕ, MeasurableSet[m0] {ω | τ ω ≤ (s : WithTop ℕ)}) (t : ℕ) (ω : Ω) : ℝ :=
  familyEssSup (P.trim ((enlargedFiltration 𝒢 τ hτ).le t))
    {U : Ω → ℝ | ∃ ν, IsGameStoppingTime P (enlargedFiltration 𝒢 τ hτ) t T ν ∧
      U = P[payoff2 X2 Y2 τ ν | enlargedFiltration 𝒢 τ hτ t]} ω

/-- Definitional unfolding of `player2Value`. -/
theorem player2Value_def (P : Measure Ω) (𝒢 : Filtration ℕ m0) (T : ℕ)
    (X2 Y2 : ℕ → Ω → ℝ) (τ : Ω → WithTop ℕ)
    (hτ : ∀ s : ℕ, MeasurableSet[m0] {ω | τ ω ≤ (s : WithTop ℕ)}) (t : ℕ) :
    player2Value P 𝒢 T X2 Y2 τ hτ t =
      familyEssSup (P.trim ((enlargedFiltration 𝒢 τ hτ).le t))
        {U : Ω → ℝ | ∃ ν, IsGameStoppingTime P (enlargedFiltration 𝒢 τ hτ) t T ν ∧
          U = P[payoff2 X2 Y2 τ ν | enlargedFiltration 𝒢 τ hτ t]} := by
  ext ω; simp only [player2Value]

/-- `player2Value ... t` is always measurable with respect to `enlargedFiltration 𝒢 τ hτ t`. -/
@[fun_prop]
theorem measurable_player2Value (P : Measure Ω) (𝒢 : Filtration ℕ m0) (T : ℕ)
    (X2 Y2 : ℕ → Ω → ℝ) (τ : Ω → WithTop ℕ)
    (hτ : ∀ s : ℕ, MeasurableSet[m0] {ω | τ ω ≤ (s : WithTop ℕ)}) (t : ℕ) :
    Measurable[enlargedFiltration 𝒢 τ hτ t] (player2Value P 𝒢 T X2 Y2 τ hτ t) := by
  rw [player2Value_def]
  exact measurable_familyEssSup (P.trim ((enlargedFiltration 𝒢 τ hτ).le t)) _

/-- Essential-supremum realization for `player2Value` on
`P.trim ((enlargedFiltration 𝒢 τ hτ).le t)`. -/
theorem isFamilyEssSup_player2Value {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : Filtration ℕ m0} {T : ℕ} {X2 Y2 : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ}
    {hτ : ∀ s : ℕ, MeasurableSet[m0] {ω | τ ω ≤ (s : WithTop ℕ)}} {t : ℕ}
    (hX2 : IsClassD P 𝒢 T X2) (hY2 : IsClassD P 𝒢 T Y2)
    (hτle : ∀ᵐ ω ∂P, τ ω ≤ (T : WithTop ℕ)) (ht : t ≤ T) :
    IsFamilyEssSup (P.trim ((enlargedFiltration 𝒢 τ hτ).le t))
      {U : Ω → ℝ | ∃ ν, IsGameStoppingTime P (enlargedFiltration 𝒢 τ hτ) t T ν ∧
        U = P[payoff2 X2 Y2 τ ν | enlargedFiltration 𝒢 τ hτ t]}
      (player2Value P 𝒢 T X2 Y2 τ hτ t) := by
  let ℱ' := enlargedFiltration 𝒢 τ hτ
  have hτm : Measurable[m0] τ := (isStoppingTime_enlargedFiltration 𝒢 τ hτ).measurable'
  rw [player2Value_def]
  refine isFamilyEssSup_condExp_family (ℱ'.le t) (integrable_maxPayoffEnv hX2 hY2)
    ⟨_, fun _ ↦ (T : WithTop ℕ), isGameStoppingTime_const P ℱ' ht le_rfl, rfl⟩ ?_
  rintro _ ⟨ν, hν, rfl⟩
  refine ⟨_, rfl, integrable_payoff2_of_measurable hX2 hY2 (integrable_maxPayoffEnv hX2 hY2)
    Measure.AbsolutelyContinuous.rfl hτm hν.isStoppingTime.measurable' hτle, ?_⟩
  filter_upwards [hτle] with ω hω
  exact (le_abs_self _).trans
    ((Real.norm_eq_abs _).symm.le.trans (norm_payoff2_le_maxPayoffEnv hω))

/-- Conditioned Player 2 value process $V^n_t$, taking values in `EReal` (`⊤` when
`P {ω' | t < τ ω'} = 0`). -/
noncomputable def condValueV (P : Measure Ω) (𝒢 : Filtration ℕ m0) (T : ℕ)
    (X2 Y2 : ℕ → Ω → ℝ) (τ : Ω → WithTop ℕ) (t : ℕ) (ω : Ω) : EReal := by
  classical
  exact if 0 < P {ω' | (t : WithTop ℕ) < τ ω'} then
    (familyEssSup ((P[|{ω' | (t : WithTop ℕ) < τ ω'}]).trim (𝒢.le t))
      {U : Ω → ℝ | ∃ θ, IsGameStoppingTime P 𝒢 t T θ ∧
        U = (P[|{ω' | (t : WithTop ℕ) < τ ω'}])[payoff2 X2 Y2 τ θ | 𝒢 t]} ω : EReal)
  else ⊤

/-- Definitional unfolding of `condValueV`. -/
theorem condValueV_def (P : Measure Ω) (𝒢 : Filtration ℕ m0) (T : ℕ)
    (X2 Y2 : ℕ → Ω → ℝ) (τ : Ω → WithTop ℕ) (t : ℕ) :
    condValueV P 𝒢 T X2 Y2 τ t = by
      classical
      exact fun ω ↦ if 0 < P {ω' | (t : WithTop ℕ) < τ ω'} then
        (familyEssSup ((P[|{ω' | (t : WithTop ℕ) < τ ω'}]).trim (𝒢.le t))
          {U : Ω → ℝ | ∃ θ, IsGameStoppingTime P 𝒢 t T θ ∧
            U = (P[|{ω' | (t : WithTop ℕ) < τ ω'}])[payoff2 X2 Y2 τ θ | 𝒢 t]} ω : EReal)
      else ⊤ := by classical ext ω; simp only [condValueV]

/-- Explicit formula for `condValueV` on the positive-probability continuation regime. -/
theorem condValueV_of_pos {P : Measure Ω} {𝒢 : Filtration ℕ m0} {T : ℕ}
    {X2 Y2 : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ} {t : ℕ}
    (hpos : 0 < P {ω' | (t : WithTop ℕ) < τ ω'}) (ω : Ω) :
    condValueV P 𝒢 T X2 Y2 τ t ω =
      (familyEssSup ((P[|{ω' | (t : WithTop ℕ) < τ ω'}]).trim (𝒢.le t))
        {U : Ω → ℝ | ∃ θ, IsGameStoppingTime P 𝒢 t T θ ∧
          U = (P[|{ω' | (t : WithTop ℕ) < τ ω'}])[payoff2 X2 Y2 τ θ | 𝒢 t]} ω : EReal) := by
  classical rw [congrFun (condValueV_def P 𝒢 T X2 Y2 τ t) ω,
    ite_eq_left_iff.mpr fun h ↦ absurd hpos h]

/-- On the zero-probability continuation regime, `condValueV` equals `⊤`. -/
theorem condValueV_of_eq_zero {P : Measure Ω} {𝒢 : Filtration ℕ m0} {T : ℕ}
    {X2 Y2 : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ} {t : ℕ}
    (hz : P {ω' | (t : WithTop ℕ) < τ ω'} = 0) (ω : Ω) :
    condValueV P 𝒢 T X2 Y2 τ t ω = ⊤ := by
  classical
  rw [congrFun (condValueV_def P 𝒢 T X2 Y2 τ t) ω, ite_eq_right_iff.mpr fun h ↦ absurd h _]
  simp [hz]

/-- `condValueV ... t` is always `𝒢 t`-measurable. -/
@[fun_prop]
theorem measurable_condValueV (P : Measure Ω) (𝒢 : Filtration ℕ m0) (T : ℕ)
    (X2 Y2 : ℕ → Ω → ℝ) (τ : Ω → WithTop ℕ) (t : ℕ) :
    Measurable[𝒢 t] (condValueV P 𝒢 T X2 Y2 τ t) := by
  classical rw [condValueV_def]; split_ifs
  · exact (measurable_familyEssSup
      ((P[|{ω' | (t : WithTop ℕ) < τ ω'}]).trim (𝒢.le t)) _).coe_real_ereal
  · exact measurable_const

/-- Essential-supremum realization of `condValueV` on `(P[|{t < τ}]).trim (𝒢.le t)` whenever
`0 < P {t < τ}`. -/
theorem isFamilyEssSup_condValueV_of_pos {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : Filtration ℕ m0} {T : ℕ} {X2 Y2 : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ} {t : ℕ}
    (hX2 : IsClassD P 𝒢 T X2) (hY2 : IsClassD P 𝒢 T Y2)
    (hτm : Measurable[m0] τ) (hτle : ∀ᵐ ω ∂P, τ ω ≤ (T : WithTop ℕ)) (ht : t ≤ T)
    (hpos : 0 < P {ω' | (t : WithTop ℕ) < τ ω'}) :
    IsFamilyEssSup ((P[|{ω' | (t : WithTop ℕ) < τ ω'}]).trim (𝒢.le t))
      {U : Ω → ℝ | ∃ θ, IsGameStoppingTime P 𝒢 t T θ ∧
        U = (P[|{ω' | (t : WithTop ℕ) < τ ω'}])[payoff2 X2 Y2 τ θ | 𝒢 t]}
      (fun ω ↦ (condValueV P 𝒢 T X2 Y2 τ t ω).toReal) := by
  let Q : Measure Ω := P[|{ω' | (t : WithTop ℕ) < τ ω'}]
  have hQ_prob : IsProbabilityMeasure Q := cond_isProbabilityMeasure hpos.ne'
  rw [show (fun ω ↦ (condValueV P 𝒢 T X2 Y2 τ t ω).toReal) =
      familyEssSup (Q.trim (𝒢.le t))
        {U : Ω → ℝ | ∃ θ, IsGameStoppingTime P 𝒢 t T θ ∧ U = Q[payoff2 X2 Y2 τ θ | 𝒢 t]} from
    funext fun ω ↦ by rw [condValueV_of_pos hpos, EReal.toReal_coe]]
  have hMQ : Integrable (maxPayoffEnv T X2 Y2) Q :=
    (integrable_maxPayoffEnv hX2 hY2).integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hpos.ne')
  have hQP : Q ≪ P :=
    (Measure.AbsolutelyContinuous.rfl.smul_left _).trans
      Measure.restrict_le_self.absolutelyContinuous
  refine isFamilyEssSup_condExp_family (𝒢.le t) hMQ
    ⟨_, fun _ ↦ (T : WithTop ℕ), isGameStoppingTime_const P 𝒢 ht le_rfl, rfl⟩ ?_
  rintro _ ⟨θ, hθ, rfl⟩
  refine ⟨_, rfl, integrable_payoff2_of_measurable hX2 hY2 hMQ hQP hτm
    hθ.isStoppingTime.measurable' hτle, ?_⟩
  filter_upwards [hQP.ae_le hτle] with ω hω
  exact (le_abs_self _).trans
    ((Real.norm_eq_abs _).symm.le.trans (norm_payoff2_le_maxPayoffEnv hω))

end StepPayoffAndValues

section RecursiveSequences

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

private noncomputable def gameSeqAux (P : Measure Ω) (ℱ 𝒢 : Filtration ℕ m0) (T : ℕ)
    (X1 Y1 X2 Y2 : ℕ → Ω → ℝ) :
    ℕ → {p : (Ω → WithTop ℕ) × (Ω → WithTop ℕ) //
      Measurable[m0] p.1 ∧ Measurable[m0] p.2 ∧
      (∀ ω, p.1 ω ≤ (T : WithTop ℕ)) ∧ (∀ ω, p.2 ω ≤ (T : WithTop ℕ))}
  | 0 => ⟨(fun _ ↦ (T : WithTop ℕ), fun _ ↦ (T : WithTop ℕ)),
      measurable_const, measurable_const, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  | n + 1 => by
    classical
    let prev := gameSeqAux P ℱ 𝒢 T X1 Y1 X2 Y2 n
    let τn := prev.1.1; let νn := prev.1.2
    let hτn : ∀ s : ℕ, MeasurableSet[m0] {ω | τn ω ≤ (s : WithTop ℕ)} :=
      fun _ ↦ measurableSet_le prev.2.1 measurable_const
    let τTildeNext : Ω → WithTop ℕ :=
      fun ω ↦ min (hittingTime T (player1Value P ℱ T X1 Y1 νn) X1 ω) (νn ω)
    let νTildeNext : Ω → WithTop ℕ :=
      fun ω ↦ min (hittingTime T (player2Value P 𝒢 T X2 Y2 τn hτn) X2 ω) (τn ω)
    let τNext : Ω → WithTop ℕ := if ∀ t ≤ T, Measurable[m0] (X1 t) then
      fun ω ↦ if τTildeNext ω < νn ω then τTildeNext ω else τn ω else τn
    let νNext : Ω → WithTop ℕ := if ∀ t ≤ T, Measurable[m0] (X2 t) then
      fun ω ↦ if νTildeNext ω < τn ω then νTildeNext ω else νn ω else νn
    refine ⟨(τNext, νNext), ?_, ?_, ?_, ?_⟩
    · dsimp only [τNext]; split_ifs with h1
      · have hhit := measurable_hittingTime
          (fun t _ ↦ (measurable_player1Value P ℱ T X1 Y1 νn t).mono (ℱ.le t) le_rfl) h1
        exact Measurable.ite (measurableSet_lt (hhit.min prev.2.2.1) prev.2.2.1)
          (hhit.min prev.2.2.1) prev.2.1
      · exact prev.2.1
    · dsimp only [νNext]; split_ifs with h2
      · have hhit := measurable_hittingTime (fun t _ ↦
          (measurable_player2Value P 𝒢 T X2 Y2 τn hτn t).mono
            ((enlargedFiltration 𝒢 τn hτn).le t) le_rfl) h2
        exact Measurable.ite (measurableSet_lt (hhit.min prev.2.1) prev.2.1)
          (hhit.min prev.2.1) prev.2.2.1
      · exact prev.2.2.1
    · intro ω; dsimp only [τNext]; split_ifs
      · dsimp only; split_ifs
        · exact (min_le_right _ _).trans (prev.2.2.2.2 ω)
        · exact prev.2.2.2.1 ω
      · exact prev.2.2.2.1 ω
    · intro ω; dsimp only [νNext]; split_ifs
      · dsimp only; split_ifs
        · exact (min_le_right _ _).trans (prev.2.2.2.1 ω)
        · exact prev.2.2.2.2 ω
      · exact prev.2.2.2.2 ω

/-- Player 1's recursive stopping-time sequence `τ_n` (`0, 1 ↦ T`, `n + 2 ↦ step (n + 1)`). -/
noncomputable def tauSeq (P : Measure Ω) (ℱ 𝒢 : Filtration ℕ m0) (T : ℕ)
    (X1 Y1 X2 Y2 : ℕ → Ω → ℝ) : ℕ → Ω → WithTop ℕ
  | 0 => fun _ ↦ (T : WithTop ℕ)
  | n + 1 => (gameSeqAux P ℱ 𝒢 T X1 Y1 X2 Y2 n).1.1

/-- Player 2's recursive stopping-time sequence `ν_n` (`0, 1 ↦ T`, `n + 2 ↦ step (n + 1)`). -/
noncomputable def nuSeq (P : Measure Ω) (ℱ 𝒢 : Filtration ℕ m0) (T : ℕ)
    (X1 Y1 X2 Y2 : ℕ → Ω → ℝ) : ℕ → Ω → WithTop ℕ
  | 0 => fun _ ↦ (T : WithTop ℕ)
  | n + 1 => (gameSeqAux P ℱ 𝒢 T X1 Y1 X2 Y2 n).1.2

section SeqBaseAPI

variable (P : Measure Ω) (ℱ 𝒢 : Filtration ℕ m0) (T : ℕ) (X1 Y1 X2 Y2 : ℕ → Ω → ℝ)

/-- Every `tauSeq ... n` is `m0`-measurable. -/
@[fun_prop] theorem measurable_tauSeq (n : ℕ) :
    Measurable[m0] (tauSeq P ℱ 𝒢 T X1 Y1 X2 Y2 n) := by
  cases n with
  | zero => exact measurable_const
  | succ n => exact (gameSeqAux P ℱ 𝒢 T X1 Y1 X2 Y2 n).2.1

/-- Every `nuSeq ... n` is `m0`-measurable. -/
@[fun_prop] theorem measurable_nuSeq (n : ℕ) :
    Measurable[m0] (nuSeq P ℱ 𝒢 T X1 Y1 X2 Y2 n) := by
  cases n with
  | zero => exact measurable_const
  | succ n => exact (gameSeqAux P ℱ 𝒢 T X1 Y1 X2 Y2 n).2.2.1

/-- Every `tauSeq ... n` is pointwise bounded above by `T`. -/
theorem tauSeq_le (n : ℕ) (ω : Ω) : tauSeq P ℱ 𝒢 T X1 Y1 X2 Y2 n ω ≤ (T : WithTop ℕ) := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact (gameSeqAux P ℱ 𝒢 T X1 Y1 X2 Y2 n).2.2.2.1 ω

/-- Every `nuSeq ... n` is pointwise bounded above by `T`. -/
theorem nuSeq_le (n : ℕ) (ω : Ω) : nuSeq P ℱ 𝒢 T X1 Y1 X2 Y2 n ω ≤ (T : WithTop ℕ) := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact (gameSeqAux P ℱ 𝒢 T X1 Y1 X2 Y2 n).2.2.2.2 ω

end SeqBaseAPI

/-- Player 1's auxiliary hitting time $\widetilde{\tau}_n$ (`0, 1 ↦ T`,
`n + 2 ↦ inf {t ≤ T | W^{1,n+1}_t = X^1_t} ∧ ν_{n+1}`). -/
noncomputable def tauTilde (P : Measure Ω) (ℱ 𝒢 : Filtration ℕ m0) (T : ℕ)
    (X1 Y1 X2 Y2 : ℕ → Ω → ℝ) : ℕ → Ω → WithTop ℕ
  | 0 => fun _ ↦ (T : WithTop ℕ)
  | 1 => fun _ ↦ (T : WithTop ℕ)
  | n + 2 =>
    let νn := nuSeq P ℱ 𝒢 T X1 Y1 X2 Y2 (n + 1)
    fun ω ↦ min (hittingTime T (player1Value P ℱ T X1 Y1 νn) X1 ω) (νn ω)

/-- Player 2's auxiliary hitting time $\widetilde{\nu}_n$ (`0, 1 ↦ T`,
`n + 2 ↦ inf {t ≤ T | W^{2,n+1}_t = X^2_t} ∧ τ_{n+1}`). -/
noncomputable def nuTilde (P : Measure Ω) (ℱ 𝒢 : Filtration ℕ m0) (T : ℕ)
    (X1 Y1 X2 Y2 : ℕ → Ω → ℝ) : ℕ → Ω → WithTop ℕ
  | 0 => fun _ ↦ (T : WithTop ℕ)
  | 1 => fun _ ↦ (T : WithTop ℕ)
  | n + 2 =>
    let τn := tauSeq P ℱ 𝒢 T X1 Y1 X2 Y2 (n + 1)
    let hτn : ∀ s : ℕ, MeasurableSet[m0] {ω | τn ω ≤ (s : WithTop ℕ)} :=
      fun _ ↦ measurableSet_le (measurable_tauSeq P ℱ 𝒢 T X1 Y1 X2 Y2 (n + 1)) measurable_const
    fun ω ↦ min (hittingTime T (player2Value P 𝒢 T X2 Y2 τn hτn) X2 ω) (τn ω)

/-- Player 2's modified $\mathbb{G}$-stopping sequence $\theta_n$ (`0, 1 ↦ T`,
`n + 2 ↦ inf {t ≤ T | V^{n+1}_t = X^2_t} ∧ T`). -/
noncomputable def thetaSeq (P : Measure Ω) (ℱ 𝒢 : Filtration ℕ m0) (T : ℕ)
    (X1 Y1 X2 Y2 : ℕ → Ω → ℝ) : ℕ → Ω → WithTop ℕ
  | 0 => fun _ ↦ (T : WithTop ℕ)
  | 1 => fun _ ↦ (T : WithTop ℕ)
  | n + 2 =>
    let τn := tauSeq P ℱ 𝒢 T X1 Y1 X2 Y2 (n + 1)
    fun ω ↦ min
      (hittingTime T (condValueV P 𝒢 T X2 Y2 τn) (fun t ω' ↦ (X2 t ω' : EReal)) ω)
      (T : WithTop ℕ)

/-- Limiting $\mathbb{G}$-stopping time $\theta^* = \inf_{n \ge 2} \theta_n$. -/
noncomputable def thetaStar (P : Measure Ω) (ℱ 𝒢 : Filtration ℕ m0) (T : ℕ)
    (X1 Y1 X2 Y2 : ℕ → Ω → ℝ) (ω : Ω) : WithTop ℕ :=
  ⨅ n : ℕ, thetaSeq P ℱ 𝒢 T X1 Y1 X2 Y2 (n + 2) ω

section SeqAPI

variable (P : Measure Ω) (ℱ 𝒢 : Filtration ℕ m0) (T : ℕ) (X1 Y1 X2 Y2 : ℕ → Ω → ℝ)

/-- `tauSeq` at index `0` equals `T`. -/
@[simp, grind =] theorem tauSeq_zero (ω : Ω) :
    tauSeq P ℱ 𝒢 T X1 Y1 X2 Y2 0 ω = (T : WithTop ℕ) := by simp only [tauSeq]

/-- `tauSeq` at index `1` equals `T`. -/
@[simp, grind =] theorem tauSeq_one (ω : Ω) :
    tauSeq P ℱ 𝒢 T X1 Y1 X2 Y2 1 ω = (T : WithTop ℕ) := by simp only [tauSeq, gameSeqAux]

/-- `nuSeq` at index `0` equals `T`. -/
@[simp, grind =] theorem nuSeq_zero (ω : Ω) :
    nuSeq P ℱ 𝒢 T X1 Y1 X2 Y2 0 ω = (T : WithTop ℕ) := by simp only [nuSeq]

/-- `nuSeq` at index `1` equals `T`. -/
@[simp, grind =] theorem nuSeq_one (ω : Ω) :
    nuSeq P ℱ 𝒢 T X1 Y1 X2 Y2 1 ω = (T : WithTop ℕ) := by simp only [nuSeq, gameSeqAux]

/-- `tauTilde` at index `0` equals `T`. -/
@[simp, grind =] theorem tauTilde_zero (ω : Ω) :
    tauTilde P ℱ 𝒢 T X1 Y1 X2 Y2 0 ω = (T : WithTop ℕ) := by simp only [tauTilde]

/-- `tauTilde` at index `1` equals `T`. -/
@[simp, grind =] theorem tauTilde_one (ω : Ω) :
    tauTilde P ℱ 𝒢 T X1 Y1 X2 Y2 1 ω = (T : WithTop ℕ) := by simp only [tauTilde]

/-- `nuTilde` at index `0` equals `T`. -/
@[simp, grind =] theorem nuTilde_zero (ω : Ω) :
    nuTilde P ℱ 𝒢 T X1 Y1 X2 Y2 0 ω = (T : WithTop ℕ) := by simp only [nuTilde]

/-- `nuTilde` at index `1` equals `T`. -/
@[simp, grind =] theorem nuTilde_one (ω : Ω) :
    nuTilde P ℱ 𝒢 T X1 Y1 X2 Y2 1 ω = (T : WithTop ℕ) := by simp only [nuTilde]

/-- `thetaSeq` at index `0` equals `T`. -/
@[simp, grind =] theorem thetaSeq_zero (ω : Ω) :
    thetaSeq P ℱ 𝒢 T X1 Y1 X2 Y2 0 ω = (T : WithTop ℕ) := by simp only [thetaSeq]

/-- `thetaSeq` at index `1` equals `T`. -/
@[simp, grind =] theorem thetaSeq_one (ω : Ω) :
    thetaSeq P ℱ 𝒢 T X1 Y1 X2 Y2 1 ω = (T : WithTop ℕ) := by simp only [thetaSeq]

/-- Unfolding of `tauTilde (n + 1)` for `1 ≤ n`. -/
theorem tauTilde_succ_of_pos {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    tauTilde P ℱ 𝒢 T X1 Y1 X2 Y2 (n + 1) ω =
      min (hittingTime T (player1Value P ℱ T X1 Y1 (nuSeq P ℱ 𝒢 T X1 Y1 X2 Y2 n)) X1 ω)
        (nuSeq P ℱ 𝒢 T X1 Y1 X2 Y2 n ω) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

/-- Unfolding of `nuTilde (n + 1)` for `1 ≤ n`. -/
theorem nuTilde_succ_of_pos {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    nuTilde P ℱ 𝒢 T X1 Y1 X2 Y2 (n + 1) ω =
      min (hittingTime T (player2Value P 𝒢 T X2 Y2 (tauSeq P ℱ 𝒢 T X1 Y1 X2 Y2 n)
        (fun _ ↦ measurableSet_le
          (measurable_tauSeq P ℱ 𝒢 T X1 Y1 X2 Y2 n) measurable_const)) X2 ω)
        (tauSeq P ℱ 𝒢 T X1 Y1 X2 Y2 n ω) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

/-- Recursive step equation for `tauSeq (n + 1)` (`1 ≤ n`) when `X1` is `m0`-measurable up to
`T`. -/
theorem tauSeq_succ_of_pos (hX1 : ∀ t ≤ T, Measurable[m0] (X1 t))
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    tauSeq P ℱ 𝒢 T X1 Y1 X2 Y2 (n + 1) ω =
      if tauTilde P ℱ 𝒢 T X1 Y1 X2 Y2 (n + 1) ω < nuSeq P ℱ 𝒢 T X1 Y1 X2 Y2 n ω then
        tauTilde P ℱ 𝒢 T X1 Y1 X2 Y2 (n + 1) ω
      else tauSeq P ℱ 𝒢 T X1 Y1 X2 Y2 n ω := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  dsimp only [tauSeq, gameSeqAux]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hX1 h]; rfl

/-- Recursive step equation for `nuSeq (n + 1)` (`1 ≤ n`) when `X2` is `m0`-measurable up to
`T`. -/
theorem nuSeq_succ_of_pos (hX2 : ∀ t ≤ T, Measurable[m0] (X2 t))
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    nuSeq P ℱ 𝒢 T X1 Y1 X2 Y2 (n + 1) ω =
      if nuTilde P ℱ 𝒢 T X1 Y1 X2 Y2 (n + 1) ω < tauSeq P ℱ 𝒢 T X1 Y1 X2 Y2 n ω then
        nuTilde P ℱ 𝒢 T X1 Y1 X2 Y2 (n + 1) ω
      else nuSeq P ℱ 𝒢 T X1 Y1 X2 Y2 n ω := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  dsimp only [nuSeq, gameSeqAux]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hX2 h]; rfl

/-- Unfolding of `thetaSeq (n + 1)` for `1 ≤ n`. -/
theorem thetaSeq_succ_of_pos {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    thetaSeq P ℱ 𝒢 T X1 Y1 X2 Y2 (n + 1) ω =
      min (hittingTime T (condValueV P 𝒢 T X2 Y2 (tauSeq P ℱ 𝒢 T X1 Y1 X2 Y2 n))
        (fun t ω' ↦ (X2 t ω' : EReal)) ω) (T : WithTop ℕ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

/-- Every `thetaSeq ... n` is pointwise bounded above by `T`. -/
theorem thetaSeq_le (n : ℕ) (ω : Ω) :
    thetaSeq P ℱ 𝒢 T X1 Y1 X2 Y2 n ω ≤ (T : WithTop ℕ) := by
  rcases n with _ | _ | n <;> [exact le_rfl; exact le_rfl; exact min_le_right _ _]

/-- Definitional unfolding of `thetaStar`. -/
theorem thetaStar_def :
    thetaStar P ℱ 𝒢 T X1 Y1 X2 Y2 =
      fun ω ↦ ⨅ n : ℕ, thetaSeq P ℱ 𝒢 T X1 Y1 X2 Y2 (n + 2) ω := by
  ext ω; simp only [thetaStar]

/-- Evaluation of `thetaStar`. -/
@[simp, grind =] theorem thetaStar_apply (ω : Ω) :
    thetaStar P ℱ 𝒢 T X1 Y1 X2 Y2 ω =
      ⨅ n : ℕ, thetaSeq P ℱ 𝒢 T X1 Y1 X2 Y2 (n + 2) ω := by simp only [thetaStar]

/-- `thetaStar` is pointwise bounded above by `T`. -/
theorem thetaStar_le (ω : Ω) : thetaStar P ℱ 𝒢 T X1 Y1 X2 Y2 ω ≤ (T : WithTop ℕ) := by
  rw [thetaStar_apply]; exact (iInf_le _ 0).trans (thetaSeq_le P ℱ 𝒢 T X1 Y1 X2 Y2 2 ω)

end SeqAPI

end RecursiveSequences

section StoppingTimeProperties

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Enlarging a filtration by a deterministic time leaves the filtration unchanged. -/
theorem enlargedFiltration_const (𝒢 : Filtration ℕ m0) (c : WithTop ℕ)
    (hc : ∀ s : ℕ, MeasurableSet[m0] {ω : Ω | (fun _ ↦ c) ω ≤ (s : WithTop ℕ)}) :
    enlargedFiltration 𝒢 (fun _ ↦ c) hc = 𝒢 := by
  refine Filtration.ext (funext fun t ↦ ?_)
  rw [enlargedFiltration_def]
  refine le_antisymm (sup_le le_rfl (MeasurableSpace.generateFrom_le ?_)) le_sup_left
  rintro A ⟨s, _, rfl⟩
  let : MeasurableSpace Ω := 𝒢 t
  by_cases hcs : c ≤ (s : WithTop ℕ)
  · rw [show {ω : Ω | (fun _ ↦ c) ω ≤ (s : WithTop ℕ)} = Set.univ from by ext _; simp [hcs]]
    exact MeasurableSet.univ
  · rw [show {ω : Ω | (fun _ ↦ c) ω ≤ (s : WithTop ℕ)} = ∅ from by ext _; simp [hcs]]
    exact MeasurableSet.empty

/-- `tauSeq ... 1` is an `ℱ`-game stopping time. -/
theorem isGameStoppingTime_tauSeq_one (P : Measure Ω) (ℱ 𝒢 : Filtration ℕ m0) (T : ℕ)
    (X1 Y1 X2 Y2 : ℕ → Ω → ℝ) :
    IsGameStoppingTime P ℱ 0 T (tauSeq P ℱ 𝒢 T X1 Y1 X2 Y2 1) := by
  rw [show tauSeq P ℱ 𝒢 T X1 Y1 X2 Y2 1 = fun _ ↦ (T : WithTop ℕ) from
    funext (tauSeq_one P ℱ 𝒢 T X1 Y1 X2 Y2)]
  exact isGameStoppingTime_const P ℱ (Nat.zero_le T) le_rfl

/-- `nuSeq ... 1` is a `𝒢`-game stopping time. -/
theorem isGameStoppingTime_nuSeq_one (P : Measure Ω) (ℱ 𝒢 : Filtration ℕ m0) (T : ℕ)
    (X1 Y1 X2 Y2 : ℕ → Ω → ℝ) :
    IsGameStoppingTime P 𝒢 0 T (nuSeq P ℱ 𝒢 T X1 Y1 X2 Y2 1) := by
  rw [show nuSeq P ℱ 𝒢 T X1 Y1 X2 Y2 1 = fun _ ↦ (T : WithTop ℕ) from
    funext (nuSeq_one P ℱ 𝒢 T X1 Y1 X2 Y2)]
  exact isGameStoppingTime_const P 𝒢 (Nat.zero_le T) le_rfl

/-- `tauTilde ... 1` is an `ℱ`-game stopping time. -/
theorem isGameStoppingTime_tauTilde_one (P : Measure Ω) (ℱ 𝒢 : Filtration ℕ m0) (T : ℕ)
    (X1 Y1 X2 Y2 : ℕ → Ω → ℝ) :
    IsGameStoppingTime P ℱ 0 T (tauTilde P ℱ 𝒢 T X1 Y1 X2 Y2 1) := by
  rw [show tauTilde P ℱ 𝒢 T X1 Y1 X2 Y2 1 = fun _ ↦ (T : WithTop ℕ) from
    funext (tauTilde_one P ℱ 𝒢 T X1 Y1 X2 Y2)]
  exact isGameStoppingTime_const P ℱ (Nat.zero_le T) le_rfl

/-- `tauTilde ... 2` is an `ℱ`-game stopping time whenever `X1` is strongly adapted to `ℱ`. -/
theorem isGameStoppingTime_tauTilde_two (P : Measure Ω) {ℱ : Filtration ℕ m0}
    (𝒢 : Filtration ℕ m0) (T : ℕ) {X1 : ℕ → Ω → ℝ} (hX1 : StronglyAdapted ℱ X1)
    (Y1 X2 Y2 : ℕ → Ω → ℝ) :
    IsGameStoppingTime P ℱ 0 T (tauTilde P ℱ 𝒢 T X1 Y1 X2 Y2 2) := by
  rw [show tauTilde P ℱ 𝒢 T X1 Y1 X2 Y2 2 = fun ω ↦ min
      (hittingTime T (player1Value P ℱ T X1 Y1 (fun _ ↦ (T : WithTop ℕ))) X1 ω) (T : WithTop ℕ)
    from funext fun ω ↦ by
      rw [tauTilde_succ_of_pos P ℱ 𝒢 T X1 Y1 X2 Y2 le_rfl,
        show nuSeq P ℱ 𝒢 T X1 Y1 X2 Y2 1 = fun _ ↦ (T : WithTop ℕ) from
          funext (nuSeq_one P ℱ 𝒢 T X1 Y1 X2 Y2)]]
  exact isGameStoppingTime_iff.mpr ⟨(isStoppingTime_hittingTime
    (fun t _ ↦ measurable_player1Value P ℱ T X1 Y1 _ t)
    (fun t _ ↦ (hX1 t).measurable)).min (isStoppingTime_const ℱ T),
    ae_of_all P fun _ ↦ ⟨bot_le, min_le_right _ _⟩⟩

/-- `tauSeq ... 2` is an `ℱ`-game stopping time whenever `X1` is strongly adapted to `ℱ`. -/
theorem isGameStoppingTime_tauSeq_two (P : Measure Ω) {ℱ : Filtration ℕ m0}
    (𝒢 : Filtration ℕ m0) (T : ℕ) {X1 : ℕ → Ω → ℝ} (hX1 : StronglyAdapted ℱ X1)
    (Y1 X2 Y2 : ℕ → Ω → ℝ) :
    IsGameStoppingTime P ℱ 0 T (tauSeq P ℱ 𝒢 T X1 Y1 X2 Y2 2) := by
  have hX1m : ∀ t ≤ T, Measurable[m0] (X1 t) := fun t _ ↦ (hX1 t).measurable.mono (ℱ.le t) le_rfl
  rw [show tauSeq P ℱ 𝒢 T X1 Y1 X2 Y2 2 = tauTilde P ℱ 𝒢 T X1 Y1 X2 Y2 2 from funext fun ω ↦ by
    rw [tauSeq_succ_of_pos P ℱ 𝒢 T X1 Y1 X2 Y2 hX1m le_rfl]
    have hle : tauTilde P ℱ 𝒢 T X1 Y1 X2 Y2 2 ω ≤ nuSeq P ℱ 𝒢 T X1 Y1 X2 Y2 1 ω := by
      rw [tauTilde_succ_of_pos P ℱ 𝒢 T X1 Y1 X2 Y2 le_rfl]; exact min_le_right _ _
    split_ifs with hlt
    · rfl
    · rw [tauSeq_one]; rw [nuSeq_one] at hle hlt; exact (le_antisymm hle (not_lt.mp hlt)).symm]
  exact isGameStoppingTime_tauTilde_two P 𝒢 T hX1 Y1 X2 Y2

/-- `nuTilde ... 1` is a `𝒢`-game stopping time. -/
theorem isGameStoppingTime_nuTilde_one (P : Measure Ω) (ℱ 𝒢 : Filtration ℕ m0) (T : ℕ)
    (X1 Y1 X2 Y2 : ℕ → Ω → ℝ) :
    IsGameStoppingTime P 𝒢 0 T (nuTilde P ℱ 𝒢 T X1 Y1 X2 Y2 1) := by
  rw [show nuTilde P ℱ 𝒢 T X1 Y1 X2 Y2 1 = fun _ ↦ (T : WithTop ℕ) from
    funext (nuTilde_one P ℱ 𝒢 T X1 Y1 X2 Y2)]
  exact isGameStoppingTime_const P 𝒢 (Nat.zero_le T) le_rfl

/-- `nuTilde ... 2` is a `𝒢`-game stopping time whenever `X2` is strongly adapted to `𝒢`. -/
theorem isGameStoppingTime_nuTilde_two (P : Measure Ω) (ℱ : Filtration ℕ m0)
    {𝒢 : Filtration ℕ m0} (T : ℕ) (X1 Y1 : ℕ → Ω → ℝ) {X2 : ℕ → Ω → ℝ}
    (hX2 : StronglyAdapted 𝒢 X2) (Y2 : ℕ → Ω → ℝ) :
    IsGameStoppingTime P 𝒢 0 T (nuTilde P ℱ 𝒢 T X1 Y1 X2 Y2 2) := by
  let τ1 := tauSeq P ℱ 𝒢 T X1 Y1 X2 Y2 1
  let hτ1 : ∀ s : ℕ, MeasurableSet[m0] {ω | τ1 ω ≤ (s : WithTop ℕ)} :=
    fun _ ↦ measurableSet_le (measurable_tauSeq P ℱ 𝒢 T X1 Y1 X2 Y2 1) measurable_const
  have hτ1_eq : τ1 = fun _ ↦ (T : WithTop ℕ) := funext (tauSeq_one P ℱ 𝒢 T X1 Y1 X2 Y2)
  have hfilt : enlargedFiltration 𝒢 τ1 hτ1 = 𝒢 := by
    have hT : ∀ s : ℕ,
        MeasurableSet[m0] {ω : Ω | (fun _ ↦ (T : WithTop ℕ)) ω ≤ (s : WithTop ℕ)} :=
      fun _ ↦ measurableSet_le measurable_const measurable_const
    convert enlargedFiltration_const 𝒢 (T : WithTop ℕ) hT using 1; simp only [hτ1_eq]
  rw [show nuTilde P ℱ 𝒢 T X1 Y1 X2 Y2 2 =
      fun ω ↦ min (hittingTime T (player2Value P 𝒢 T X2 Y2 τ1 hτ1) X2 ω) (T : WithTop ℕ) from
    funext fun ω ↦ by
      rw [nuTilde_succ_of_pos P ℱ 𝒢 T X1 Y1 X2 Y2 le_rfl]; simp only [τ1, tauSeq_one]]
  have hW2 : ∀ t ≤ T, Measurable[𝒢 t] (player2Value P 𝒢 T X2 Y2 τ1 hτ1 t) := fun t _ ↦ by
    have hm := measurable_player2Value P 𝒢 T X2 Y2 τ1 hτ1 t; rwa [hfilt] at hm
  exact isGameStoppingTime_iff.mpr
    ⟨(isStoppingTime_hittingTime hW2 (fun t _ ↦ (hX2 t).measurable)).min
      (isStoppingTime_const 𝒢 T), ae_of_all P fun _ ↦ ⟨bot_le, min_le_right _ _⟩⟩

/-- `nuSeq ... 2` is a `𝒢`-game stopping time whenever `X2` is strongly adapted to `𝒢`. -/
theorem isGameStoppingTime_nuSeq_two (P : Measure Ω) (ℱ : Filtration ℕ m0)
    {𝒢 : Filtration ℕ m0} (T : ℕ) (X1 Y1 : ℕ → Ω → ℝ) {X2 : ℕ → Ω → ℝ}
    (hX2 : StronglyAdapted 𝒢 X2) (Y2 : ℕ → Ω → ℝ) :
    IsGameStoppingTime P 𝒢 0 T (nuSeq P ℱ 𝒢 T X1 Y1 X2 Y2 2) := by
  have hX2m : ∀ t ≤ T, Measurable[m0] (X2 t) := fun t _ ↦ (hX2 t).measurable.mono (𝒢.le t) le_rfl
  rw [show nuSeq P ℱ 𝒢 T X1 Y1 X2 Y2 2 = nuTilde P ℱ 𝒢 T X1 Y1 X2 Y2 2 from funext fun ω ↦ by
    rw [nuSeq_succ_of_pos P ℱ 𝒢 T X1 Y1 X2 Y2 hX2m le_rfl]
    have hle : nuTilde P ℱ 𝒢 T X1 Y1 X2 Y2 2 ω ≤ tauSeq P ℱ 𝒢 T X1 Y1 X2 Y2 1 ω := by
      rw [nuTilde_succ_of_pos P ℱ 𝒢 T X1 Y1 X2 Y2 le_rfl]; exact min_le_right _ _
    split_ifs with hlt
    · rfl
    · rw [nuSeq_one]; rw [tauSeq_one] at hle hlt; exact (le_antisymm hle (not_lt.mp hlt)).symm]
  exact isGameStoppingTime_nuTilde_two P ℱ T X1 Y1 hX2 Y2

/-- `nuSeq ... 2` is also a game stopping time for `enlargedFiltration 𝒢 (fun _ ↦ T) _`. -/
theorem isGameStoppingTime_nuSeq_two_enlarged (P : Measure Ω) (ℱ : Filtration ℕ m0)
    {𝒢 : Filtration ℕ m0} (T : ℕ) (X1 Y1 : ℕ → Ω → ℝ) {X2 : ℕ → Ω → ℝ}
    (hX2 : StronglyAdapted 𝒢 X2) (Y2 : ℕ → Ω → ℝ)
    (hT : ∀ s : ℕ, MeasurableSet[m0] {ω : Ω | (fun _ ↦ (T : WithTop ℕ)) ω ≤ (s : WithTop ℕ)}) :
    IsGameStoppingTime P (enlargedFiltration 𝒢 (fun _ ↦ (T : WithTop ℕ)) hT) 0 T
      (nuSeq P ℱ 𝒢 T X1 Y1 X2 Y2 2) := by
  rw [enlargedFiltration_const 𝒢 (T : WithTop ℕ) hT]
  exact isGameStoppingTime_nuSeq_two P ℱ T X1 Y1 hX2 Y2

/-- Every `thetaSeq ... n` (`n : ℕ`) is a `𝒢`-game stopping time when `X2` is strongly adapted
to `𝒢`. -/
theorem isGameStoppingTime_thetaSeq (P : Measure Ω) (ℱ : Filtration ℕ m0)
    {𝒢 : Filtration ℕ m0} (T : ℕ) (X1 Y1 : ℕ → Ω → ℝ) {X2 : ℕ → Ω → ℝ}
    (hX2 : StronglyAdapted 𝒢 X2) (Y2 : ℕ → Ω → ℝ) (n : ℕ) :
    IsGameStoppingTime P 𝒢 0 T (thetaSeq P ℱ 𝒢 T X1 Y1 X2 Y2 n) := by
  rcases n with _ | _ | n
  · exact isGameStoppingTime_const P 𝒢 (Nat.zero_le T) le_rfl
  · exact isGameStoppingTime_const P 𝒢 (Nat.zero_le T) le_rfl
  · have hstop : IsStoppingTime 𝒢 (thetaSeq P ℱ 𝒢 T X1 Y1 X2 Y2 (n + 2)) := by
      rw [show thetaSeq P ℱ 𝒢 T X1 Y1 X2 Y2 (n + 2) = fun ω ↦ min
          (hittingTime T (condValueV P 𝒢 T X2 Y2 (tauSeq P ℱ 𝒢 T X1 Y1 X2 Y2 (n + 1)))
            (fun t ω' ↦ (X2 t ω' : EReal)) ω) (T : WithTop ℕ) from
        funext (thetaSeq_succ_of_pos P ℱ 𝒢 T X1 Y1 X2 Y2 (Nat.succ_pos n))]
      exact (isStoppingTime_hittingTime
        (fun t _ ↦ measurable_condValueV P 𝒢 T X2 Y2 (tauSeq P ℱ 𝒢 T X1 Y1 X2 Y2 (n + 1)) t)
        (fun t _ ↦ (hX2 t).measurable.coe_real_ereal)).min (isStoppingTime_const 𝒢 T)
    exact isGameStoppingTime_iff.mpr
      ⟨hstop, ae_of_all P fun ω ↦ ⟨bot_le, thetaSeq_le P ℱ 𝒢 T X1 Y1 X2 Y2 (n + 2) ω⟩⟩

/-- `thetaStar` is a `𝒢`-game stopping time whenever `X2` is strongly adapted to `𝒢`. -/
theorem isGameStoppingTime_thetaStar (P : Measure Ω) (ℱ : Filtration ℕ m0)
    {𝒢 : Filtration ℕ m0} (T : ℕ) (X1 Y1 : ℕ → Ω → ℝ) {X2 : ℕ → Ω → ℝ}
    (hX2 : StronglyAdapted 𝒢 X2) (Y2 : ℕ → Ω → ℝ) :
    IsGameStoppingTime P 𝒢 0 T (thetaStar P ℱ 𝒢 T X1 Y1 X2 Y2) := by
  have hstop : IsStoppingTime 𝒢 (thetaStar P ℱ 𝒢 T X1 Y1 X2 Y2) := fun k ↦ by
    change MeasurableSet[𝒢 k] {ω : Ω | thetaStar P ℱ 𝒢 T X1 Y1 X2 Y2 ω ≤ (k : WithTop ℕ)}
    have heq : {ω : Ω | thetaStar P ℱ 𝒢 T X1 Y1 X2 Y2 ω ≤ (k : WithTop ℕ)} =
        ⋃ n : ℕ, {ω : Ω | thetaSeq P ℱ 𝒢 T X1 Y1 X2 Y2 (n + 2) ω ≤ (k : WithTop ℕ)} := by
      ext ω; simp only [thetaStar_apply, Set.mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨fun hinf ↦ ?_, fun ⟨n, hn⟩ ↦ (iInf_le _ n).trans hn⟩
      by_contra hnone; push Not at hnone
      have hall : ∀ n : ℕ, ((k + 1 : ℕ) : WithTop ℕ) ≤
          thetaSeq P ℱ 𝒢 T X1 Y1 X2 Y2 (n + 2) ω := fun n ↦ by
        rcases hval : thetaSeq P ℱ 𝒢 T X1 Y1 X2 Y2 (n + 2) ω with _ | m
        · exact le_top
        · have hlt := hnone n; rw [hval] at hlt
          exact WithTop.coe_le_coe.mpr (WithTop.coe_lt_coe.mp hlt)
      have hk : k + 1 ≤ k := WithTop.coe_le_coe.mp ((le_iInf hall).trans hinf)
      omega
    rw [heq]
    exact MeasurableSet.iUnion fun n ↦
      (isGameStoppingTime_thetaSeq P ℱ T X1 Y1 hX2 Y2 (n + 2)).isStoppingTime k
  exact isGameStoppingTime_iff.mpr
    ⟨hstop, ae_of_all P fun ω ↦ ⟨bot_le, thetaStar_le P ℱ 𝒢 T X1 Y1 X2 Y2 ω⟩⟩

end StoppingTimeProperties

section RecursionSpecification

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Version-independent specification of the recursive stopping-game construction
(`τ_1 = ν_1 = T`, essential-supremum properties of `W^{1,n}`, `W^{2,n}`, `V^n`, and step equations
for `\widetilde{τ}_{n+1}`, `τ_{n+1}`, `\widetilde{ν}_{n+1}`, `ν_{n+1}`, and `θ_{n+1}` for all
`1 ≤ n`). -/
def IsGameRecursion (P : Measure Ω) (ℱ 𝒢 : Filtration ℕ m0) (T : ℕ)
    (X1 Y1 X2 Y2 : ℕ → Ω → ℝ) (W1 W2 : ℕ → ℕ → Ω → ℝ)
    (τTilde τ νTilde ν θ : ℕ → Ω → WithTop ℕ) (V : ℕ → ℕ → Ω → EReal) : Prop :=
  (τ 1 = fun _ ↦ (T : WithTop ℕ)) ∧ (ν 1 = fun _ ↦ (T : WithTop ℕ)) ∧
  (∀ n, 1 ≤ n → Measurable[m0] (τ n)) ∧
  (∀ n, 1 ≤ n → ∀ t ≤ T, Measurable[ℱ t] (W1 n t) ∧
    IsFamilyEssSup (P.trim (ℱ.le t)) {U : Ω → ℝ | ∃ σ, IsGameStoppingTime P ℱ t T σ ∧
      U = P[player1StepPayoff T X1 Y1 σ (ν n) | ℱ t]} (W1 n t)) ∧
  (∀ n, 1 ≤ n → ∀ t ≤ T,
    ∀ hτn : (∀ s : ℕ, MeasurableSet[m0] {ω | τ n ω ≤ (s : WithTop ℕ)}),
      Measurable[enlargedFiltration 𝒢 (τ n) hτn t] (W2 n t) ∧
      IsFamilyEssSup (P.trim ((enlargedFiltration 𝒢 (τ n) hτn).le t))
        {U : Ω → ℝ | ∃ σ, IsGameStoppingTime P (enlargedFiltration 𝒢 (τ n) hτn) t T σ ∧
          U = P[payoff2 X2 Y2 (τ n) σ | enlargedFiltration 𝒢 (τ n) hτn t]} (W2 n t)) ∧
  (∀ n, 1 ≤ n → ∀ t ≤ T, Measurable[𝒢 t] (V n t) ∧
    (0 < P {ω' | (t : WithTop ℕ) < τ n ω'} →
      IsFamilyEssSup ((P[|{ω' | (t : WithTop ℕ) < τ n ω'}]).trim (𝒢.le t))
        {U : Ω → ℝ | ∃ σ, IsGameStoppingTime P 𝒢 t T σ ∧
          U = (P[|{ω' | (t : WithTop ℕ) < τ n ω'}])[payoff2 X2 Y2 (τ n) σ | 𝒢 t]}
        (fun ω ↦ (V n t ω).toReal) ∧ ∀ ω, V n t ω = ((V n t ω).toReal : EReal)) ∧
    (P {ω' | (t : WithTop ℕ) < τ n ω'} = 0 → V n t = fun _ ↦ ⊤)) ∧
  (∀ n, 1 ≤ n →
    (τTilde (n + 1) = fun ω ↦ min (hittingTime T (W1 n) X1 ω) (ν n ω)) ∧
    (τ (n + 1) = fun ω ↦ if τTilde (n + 1) ω < ν n ω then τTilde (n + 1) ω else τ n ω) ∧
    (νTilde (n + 1) = fun ω ↦ min (hittingTime T (W2 n) X2 ω) (τ n ω)) ∧
    (ν (n + 1) = fun ω ↦ if νTilde (n + 1) ω < τ n ω then νTilde (n + 1) ω else ν n ω) ∧
    (θ (n + 1) = fun ω ↦
      min (hittingTime T (V n) (fun t ω ↦ (X2 t ω : EReal)) ω) (T : WithTop ℕ)))

/-- Definitional unfolding of `IsGameRecursion`. -/
theorem isGameRecursion_def (P : Measure Ω) (ℱ 𝒢 : Filtration ℕ m0) (T : ℕ)
    (X1 Y1 X2 Y2 : ℕ → Ω → ℝ) (W1 W2 : ℕ → ℕ → Ω → ℝ)
    (τTilde τ νTilde ν θ : ℕ → Ω → WithTop ℕ) (V : ℕ → ℕ → Ω → EReal) :
    IsGameRecursion P ℱ 𝒢 T X1 Y1 X2 Y2 W1 W2 τTilde τ νTilde ν θ V =
      ((τ 1 = fun _ ↦ (T : WithTop ℕ)) ∧ (ν 1 = fun _ ↦ (T : WithTop ℕ)) ∧
      (∀ n, 1 ≤ n → Measurable[m0] (τ n)) ∧
      (∀ n, 1 ≤ n → ∀ t ≤ T, Measurable[ℱ t] (W1 n t) ∧
        IsFamilyEssSup (P.trim (ℱ.le t)) {U : Ω → ℝ | ∃ σ, IsGameStoppingTime P ℱ t T σ ∧
          U = P[player1StepPayoff T X1 Y1 σ (ν n) | ℱ t]} (W1 n t)) ∧
      (∀ n, 1 ≤ n → ∀ t ≤ T,
        ∀ hτn : (∀ s : ℕ, MeasurableSet[m0] {ω | τ n ω ≤ (s : WithTop ℕ)}),
          Measurable[enlargedFiltration 𝒢 (τ n) hτn t] (W2 n t) ∧
          IsFamilyEssSup (P.trim ((enlargedFiltration 𝒢 (τ n) hτn).le t))
            {U : Ω → ℝ | ∃ σ, IsGameStoppingTime P (enlargedFiltration 𝒢 (τ n) hτn) t T σ ∧
              U = P[payoff2 X2 Y2 (τ n) σ | enlargedFiltration 𝒢 (τ n) hτn t]} (W2 n t)) ∧
      (∀ n, 1 ≤ n → ∀ t ≤ T, Measurable[𝒢 t] (V n t) ∧
        (0 < P {ω' | (t : WithTop ℕ) < τ n ω'} →
          IsFamilyEssSup ((P[|{ω' | (t : WithTop ℕ) < τ n ω'}]).trim (𝒢.le t))
            {U : Ω → ℝ | ∃ σ, IsGameStoppingTime P 𝒢 t T σ ∧
              U = (P[|{ω' | (t : WithTop ℕ) < τ n ω'}])[payoff2 X2 Y2 (τ n) σ | 𝒢 t]}
            (fun ω ↦ (V n t ω).toReal) ∧ ∀ ω, V n t ω = ((V n t ω).toReal : EReal)) ∧
        (P {ω' | (t : WithTop ℕ) < τ n ω'} = 0 → V n t = fun _ ↦ ⊤)) ∧
      (∀ n, 1 ≤ n →
        (τTilde (n + 1) = fun ω ↦ min (hittingTime T (W1 n) X1 ω) (ν n ω)) ∧
        (τ (n + 1) = fun ω ↦ if τTilde (n + 1) ω < ν n ω then τTilde (n + 1) ω else τ n ω) ∧
        (νTilde (n + 1) = fun ω ↦ min (hittingTime T (W2 n) X2 ω) (τ n ω)) ∧
        (ν (n + 1) = fun ω ↦ if νTilde (n + 1) ω < τ n ω then νTilde (n + 1) ω else ν n ω) ∧
        (θ (n + 1) = fun ω ↦
          min (hittingTime T (V n) (fun t ω ↦ (X2 t ω : EReal)) ω) (T : WithTop ℕ)))) := by
  simp only [IsGameRecursion]

/-- Equivalence characterizing `IsGameRecursion`. -/
@[simp, grind =]
theorem isGameRecursion_iff {P : Measure Ω} {ℱ 𝒢 : Filtration ℕ m0} {T : ℕ}
    {X1 Y1 X2 Y2 : ℕ → Ω → ℝ} {W1 W2 : ℕ → ℕ → Ω → ℝ}
    {τTilde τ νTilde ν θ : ℕ → Ω → WithTop ℕ} {V : ℕ → ℕ → Ω → EReal} :
    IsGameRecursion P ℱ 𝒢 T X1 Y1 X2 Y2 W1 W2 τTilde τ νTilde ν θ V ↔
      (τ 1 = fun _ ↦ (T : WithTop ℕ)) ∧ (ν 1 = fun _ ↦ (T : WithTop ℕ)) ∧
      (∀ n, 1 ≤ n → Measurable[m0] (τ n)) ∧
      (∀ n, 1 ≤ n → ∀ t ≤ T, Measurable[ℱ t] (W1 n t) ∧
        IsFamilyEssSup (P.trim (ℱ.le t)) {U : Ω → ℝ | ∃ σ, IsGameStoppingTime P ℱ t T σ ∧
          U = P[player1StepPayoff T X1 Y1 σ (ν n) | ℱ t]} (W1 n t)) ∧
      (∀ n, 1 ≤ n → ∀ t ≤ T,
        ∀ hτn : (∀ s : ℕ, MeasurableSet[m0] {ω | τ n ω ≤ (s : WithTop ℕ)}),
          Measurable[enlargedFiltration 𝒢 (τ n) hτn t] (W2 n t) ∧
          IsFamilyEssSup (P.trim ((enlargedFiltration 𝒢 (τ n) hτn).le t))
            {U : Ω → ℝ | ∃ σ, IsGameStoppingTime P (enlargedFiltration 𝒢 (τ n) hτn) t T σ ∧
              U = P[payoff2 X2 Y2 (τ n) σ | enlargedFiltration 𝒢 (τ n) hτn t]} (W2 n t)) ∧
      (∀ n, 1 ≤ n → ∀ t ≤ T, Measurable[𝒢 t] (V n t) ∧
        (0 < P {ω' | (t : WithTop ℕ) < τ n ω'} →
          IsFamilyEssSup ((P[|{ω' | (t : WithTop ℕ) < τ n ω'}]).trim (𝒢.le t))
            {U : Ω → ℝ | ∃ σ, IsGameStoppingTime P 𝒢 t T σ ∧
              U = (P[|{ω' | (t : WithTop ℕ) < τ n ω'}])[payoff2 X2 Y2 (τ n) σ | 𝒢 t]}
            (fun ω ↦ (V n t ω).toReal) ∧ ∀ ω, V n t ω = ((V n t ω).toReal : EReal)) ∧
        (P {ω' | (t : WithTop ℕ) < τ n ω'} = 0 → V n t = fun _ ↦ ⊤)) ∧
      (∀ n, 1 ≤ n →
        (τTilde (n + 1) = fun ω ↦ min (hittingTime T (W1 n) X1 ω) (ν n ω)) ∧
        (τ (n + 1) = fun ω ↦ if τTilde (n + 1) ω < ν n ω then τTilde (n + 1) ω else τ n ω) ∧
        (νTilde (n + 1) = fun ω ↦ min (hittingTime T (W2 n) X2 ω) (τ n ω)) ∧
        (ν (n + 1) = fun ω ↦ if νTilde (n + 1) ω < τ n ω then νTilde (n + 1) ω else ν n ω) ∧
        (θ (n + 1) = fun ω ↦
          min (hittingTime T (V n) (fun t ω ↦ (X2 t ω : EReal)) ω) (T : WithTop ℕ))) := by
  simp only [IsGameRecursion]

/-- In any game recursion, `τ n` and `ν n` are bounded pointwise by `T` for `1 ≤ n`. -/
theorem IsGameRecursion.tau_nu_le {P : Measure Ω} {ℱ 𝒢 : Filtration ℕ m0} {T : ℕ}
    {X1 Y1 X2 Y2 : ℕ → Ω → ℝ} {W1 W2 : ℕ → ℕ → Ω → ℝ}
    {τTilde τ νTilde ν θ : ℕ → Ω → WithTop ℕ} {V : ℕ → ℕ → Ω → EReal}
    (hrec : IsGameRecursion P ℱ 𝒢 T X1 Y1 X2 Y2 W1 W2 τTilde τ νTilde ν θ V)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    τ n ω ≤ (T : WithTop ℕ) ∧ ν n ω ≤ (T : WithTop ℕ) := by
  obtain ⟨hτ1, hν1, _, _, _, _, hstep⟩ := isGameRecursion_iff.mp hrec
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => rw [hτ1, hν1]; exact ⟨le_rfl, le_rfl⟩
  | succ m ih =>
    obtain ⟨ihτ, ihν⟩ := ih (Nat.le_add_left 1 m)
    obtain ⟨hτT, hτs, hνT, hνs, _⟩ := hstep (m + 1) (Nat.le_add_left 1 m)
    constructor
    · rw [hτs]; dsimp only; split_ifs
      · rw [hτT]; exact (min_le_right _ _).trans ihν
      · exact ihτ
    · rw [hνs]; dsimp only; split_ifs
      · rw [hνT]; exact (min_le_right _ _).trans ihτ
      · exact ihν

/-- In any game recursion, `θ (n + 1)` is bounded pointwise by `T` for `1 ≤ n`. -/
theorem IsGameRecursion.theta_le {P : Measure Ω} {ℱ 𝒢 : Filtration ℕ m0} {T : ℕ}
    {X1 Y1 X2 Y2 : ℕ → Ω → ℝ} {W1 W2 : ℕ → ℕ → Ω → ℝ}
    {τTilde τ νTilde ν θ : ℕ → Ω → WithTop ℕ} {V : ℕ → ℕ → Ω → EReal}
    (hrec : IsGameRecursion P ℱ 𝒢 T X1 Y1 X2 Y2 W1 W2 τTilde τ νTilde ν θ V)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) : θ (n + 1) ω ≤ (T : WithTop ℕ) := by
  obtain ⟨_, _, _, _, _, _, hstep⟩ := isGameRecursion_iff.mp hrec
  rw [(hstep n hn).2.2.2.2]; exact min_le_right _ _

/-- The canonical recursive definitions `player1Value`, `player2Value`, `tauTilde`, `tauSeq`,
`nuTilde`, `nuSeq`, `thetaSeq`, and `condValueV` satisfy `IsGameRecursion`. -/
theorem isGameRecursion_canonical {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ 𝒢 : Filtration ℕ m0} {T : ℕ} {X1 Y1 X2 Y2 : ℕ → Ω → ℝ}
    (hX1 : IsClassD P ℱ T X1) (hY1 : IsClassD P ℱ T Y1)
    (hX2 : IsClassD P 𝒢 T X2) (hY2 : IsClassD P 𝒢 T Y2) :
    IsGameRecursion P ℱ 𝒢 T X1 Y1 X2 Y2
      (fun n ↦ player1Value P ℱ T X1 Y1 (nuSeq P ℱ 𝒢 T X1 Y1 X2 Y2 n))
      (fun n ↦ player2Value P 𝒢 T X2 Y2 (tauSeq P ℱ 𝒢 T X1 Y1 X2 Y2 n)
        (fun _ ↦ measurableSet_le (measurable_tauSeq P ℱ 𝒢 T X1 Y1 X2 Y2 n) measurable_const))
      (tauTilde P ℱ 𝒢 T X1 Y1 X2 Y2) (tauSeq P ℱ 𝒢 T X1 Y1 X2 Y2)
      (nuTilde P ℱ 𝒢 T X1 Y1 X2 Y2) (nuSeq P ℱ 𝒢 T X1 Y1 X2 Y2)
      (thetaSeq P ℱ 𝒢 T X1 Y1 X2 Y2)
      (fun n ↦ condValueV P 𝒢 T X2 Y2 (tauSeq P ℱ 𝒢 T X1 Y1 X2 Y2 n)) := by
  have hX1m : ∀ t ≤ T, Measurable[m0] (X1 t) :=
    fun t _ ↦ (hX1.stronglyAdapted t).measurable.mono (ℱ.le t) le_rfl
  have hX2m : ∀ t ≤ T, Measurable[m0] (X2 t) :=
    fun t _ ↦ (hX2.stronglyAdapted t).measurable.mono (𝒢.le t) le_rfl
  rw [isGameRecursion_iff]
  refine ⟨funext (tauSeq_one P ℱ 𝒢 T X1 Y1 X2 Y2), funext (nuSeq_one P ℱ 𝒢 T X1 Y1 X2 Y2),
    fun n _ ↦ measurable_tauSeq P ℱ 𝒢 T X1 Y1 X2 Y2 n, ?_, ?_, ?_, ?_⟩
  · intro n _ t ht
    exact ⟨measurable_player1Value P ℱ T X1 Y1 _ t, isFamilyEssSup_player1Value hX1 hY1
      (measurable_nuSeq P ℱ 𝒢 T X1 Y1 X2 Y2 n) (ae_of_all P (nuSeq_le P ℱ 𝒢 T X1 Y1 X2 Y2 n)) ht⟩
  · intro n _ t ht _
    exact ⟨measurable_player2Value P 𝒢 T X2 Y2 _ _ t,
      isFamilyEssSup_player2Value hX2 hY2 (ae_of_all P (tauSeq_le P ℱ 𝒢 T X1 Y1 X2 Y2 n)) ht⟩
  · intro n _ t ht
    refine ⟨measurable_condValueV P 𝒢 T X2 Y2 _ t, fun hpos ↦ ⟨?_, fun ω ↦ ?_⟩,
      fun hz ↦ funext (condValueV_of_eq_zero hz)⟩
    · exact isFamilyEssSup_condValueV_of_pos hX2 hY2 (measurable_tauSeq P ℱ 𝒢 T X1 Y1 X2 Y2 n)
        (ae_of_all P (tauSeq_le P ℱ 𝒢 T X1 Y1 X2 Y2 n)) ht hpos
    · rw [condValueV_of_pos hpos, EReal.toReal_coe]
  · intro n hn
    exact ⟨funext (tauTilde_succ_of_pos P ℱ 𝒢 T X1 Y1 X2 Y2 hn),
      funext (tauSeq_succ_of_pos P ℱ 𝒢 T X1 Y1 X2 Y2 hX1m hn),
      funext (nuTilde_succ_of_pos P ℱ 𝒢 T X1 Y1 X2 Y2 hn),
      funext (nuSeq_succ_of_pos P ℱ 𝒢 T X1 Y1 X2 Y2 hX2m hn),
      funext (thetaSeq_succ_of_pos P ℱ 𝒢 T X1 Y1 X2 Y2 hn)⟩

end RecursionSpecification

end Papers.arxiv_2112_06527
