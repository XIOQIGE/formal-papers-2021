module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Pan, Haishan Ye, Tong Zhang,
   "Eigencurve: Optimal Learning Rate Schedule for SGD on Quadratic Objectives with Skewed
   Hessian Spectrums", arXiv:2110.14109 (v1), https://arxiv.org/abs/2110.14109. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_14109.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Bin Partitions and Schedule Properties for Eigencurve

This module proves the dyadic bin partition identities (`sum_eigencurveBinCount_eq`,
`eigencurveBinCount_zero_pos`), positivity and monotonicity of `eigencurveAlpha` and
`eigencurveSchedule`, the inverse-time upper bound `eq:eta_upper`
(`eigencurveSchedule_le_inv_time`), stability bound `eigencurveSchedule_le_inv_max`, and stage
evaluations for `geStepDecaySchedule`.

All declarations reside in `namespace Papers.arxiv_2110_14109` and require only standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `eigencurveBin_bounds`, `eigencurveBin_disjoint`, `exists_unique_eigencurveBin`,
  `sum_eigencurveBinCount_eq`, `eigencurveBinCount_zero_pos`, `eigencurveBinCount_mem_bounds`:
  exact disjoint-cover properties of the repaired dyadic eigenvalue bins.
* `eigencurveAlpha_pos`, `eigencurveAlpha_monotone`, `eigencurveAlpha_eq_of_bp_eq`:
  monotonicity and breakpoint properties of `α_i`.
* `eigencurveIntervalIndex_le`, `eigencurveIntervalIndex_spec`, `eigencurveIntervalIndex_eq_of_Ico`,
  `eigencurveIntervalIndex_eq_top`: interval index lookup properties.
* `eigencurveSchedule_eq_of_Ico`, `eigencurveSchedule_eq_of_ge`, `eigencurveSchedule_at_bp`,
  `eigencurveSchedule_pos`, `eigencurveSchedule_antitone`, `eigencurveSchedule_le_inv_time`,
  `eigencurveSchedule_le_inv_max`: `eq:eta_upper` and schedule regularity.
* `geStepDecaySchedule_of_stage`: stage formula for step decay.

## Source correspondence

* Section 3 (`main.tex:544-573`): dyadic partition `∑ s_i = d`, `0 < s_0`, `η_t` formula.
* Appendix E (`main.tex:2250-2254`, `2966-2994`): `eq:alpha_def`, `eq:eta_upper`.
* Appendix E (`main.tex:3448-3453`): step decay stage evaluation.
-/

public section

namespace Papers.arxiv_2110_14109

/-! ### Spectral bin partition properties -/

section BinProperties

/-- Any element `x` in `eigencurveBin μ I_max i` lies in `[μ * 2^i, μ * 2^{i+1}]`. -/
theorem eigencurveBin_bounds {μ : ℝ} {I_max i : ℕ} {x : ℝ}
    (hx : eigencurveBin μ I_max i x) :
    μ * (2 : ℝ) ^ i ≤ x ∧ x ≤ μ * (2 : ℝ) ^ (i + 1) := by
  rw [eigencurveBin_def] at hx
  refine ⟨hx.1, ?_⟩
  by_cases hlt : i + 1 < I_max
  · have h2 := hx.2
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)] at h2
    exact le_of_lt h2
  · have h2 := hx.2
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)] at h2
    exact h2

/-- Distinct dyadic bins `i₁ ≠ i₂` in `range I_max` are disjoint (`0 < μ`). -/
theorem eigencurveBin_disjoint {μ : ℝ} (hμ : 0 < μ) {I_max i₁ i₂ : ℕ}
    (hi₁ : i₁ < I_max) (hi₂ : i₂ < I_max) (hne : i₁ ≠ i₂) (x : ℝ)
    (hx₁ : eigencurveBin μ I_max i₁ x) (hx₂ : eigencurveBin μ I_max i₂ x) : False := by
  wlog hlt : i₁ < i₂
  · exact this hμ hi₂ hi₁ hne.symm x hx₂ hx₁ (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
  rw [eigencurveBin_def] at hx₁ hx₂
  have hi₁_lt : i₁ + 1 < I_max := lt_of_le_of_lt hlt hi₂
  have hx₁_upper : x < μ * (2 : ℝ) ^ (i₁ + 1) := by
    have h2 := hx₁.2
    rwa [ite_eq_left_iff.mpr (fun h ↦ absurd hi₁_lt h)] at h2
  have hpow : (2 : ℝ) ^ (i₁ + 1) ≤ (2 : ℝ) ^ i₂ :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlt
  have hmul : μ * (2 : ℝ) ^ (i₁ + 1) ≤ μ * (2 : ℝ) ^ i₂ :=
    mul_le_mul_of_nonneg_left hpow hμ.le
  linarith [hx₂.1]

/-- Any `x ∈ [μ, L]` with `0 < μ ≤ L ≤ μ * 2^I_max` and `0 < I_max` belongs to a unique bin
`i < I_max`. -/
theorem exists_unique_eigencurveBin {μ L : ℝ} (hμ : 0 < μ) {I_max : ℕ} (hI : 0 < I_max)
    (hupper : L ≤ μ * (2 : ℝ) ^ I_max) {x : ℝ} (hx_lo : μ ≤ x) (hx_hi : x ≤ L) :
    ∃! i : ℕ, i < I_max ∧ eigencurveBin μ I_max i x := by
  have hx_top : x ≤ μ * (2 : ℝ) ^ I_max := hx_hi.trans hupper
  have hex : ∃ i, i < I_max ∧ μ * (2 : ℝ) ^ i ≤ x ∧
      (if i + 1 < I_max then x < μ * (2 : ℝ) ^ (i + 1) else x ≤ μ * (2 : ℝ) ^ (i + 1)) := by
    classical
    let S := (Finset.range I_max).filter (fun i ↦ μ * (2 : ℝ) ^ i ≤ x)
    have h0mem : 0 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hI, by simpa using hx_lo⟩
    let i := S.max' ⟨0, h0mem⟩
    have hiS : i ∈ S := Finset.max'_mem S ⟨0, h0mem⟩
    have hi_lt : i < I_max := Finset.mem_range.1 (Finset.mem_filter.1 hiS).1
    have hi_le : μ * (2 : ℝ) ^ i ≤ x := (Finset.mem_filter.1 hiS).2
    refine ⟨i, hi_lt, hi_le, ?_⟩
    split_ifs with hnext
    · by_contra hge
      rw [not_lt] at hge
      have hsucc_mem : i + 1 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hnext, hge⟩
      have hle_max := Finset.le_max' S (i + 1) hsucc_mem
      omega
    · have hi_eq : i + 1 = I_max := by omega
      simpa [hi_eq] using hx_top
  obtain ⟨i, hi_lt, hi_bin⟩ := hex
  refine ⟨i, ⟨hi_lt, by rw [eigencurveBin_def]; exact hi_bin⟩, ?_⟩
  intro j ⟨hj_lt, hj_bin⟩
  by_contra hne
  exact eigencurveBin_disjoint hμ hj_lt hi_lt hne x hj_bin
    (by rw [eigencurveBin_def]; exact hi_bin)

/-- Total count across all `I_max` dyadic bins equals the dimension `d` whenever
`μ ≤ λ_j ≤ μ * 2^I_max` (`0 < μ`, `0 < I_max`). -/
theorem sum_eigencurveBinCount_eq {d : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {eigenvalues : Fin d → ℝ} {I_max : ℕ} (hI : 0 < I_max)
    (hlo : ∀ j, μ ≤ eigenvalues j) (hhi : ∀ j, eigenvalues j ≤ μ * (2 : ℝ) ^ I_max) :
    ∑ i ∈ Finset.range I_max, eigencurveBinCount μ eigenvalues I_max i = d := by
  classical
  have hpart : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      ∃! i ∈ Finset.range I_max, eigencurveBin μ I_max i (eigenvalues j) := by
    intro j _
    obtain ⟨i, ⟨hi_lt, hi_bin⟩, huniq⟩ :=
      exists_unique_eigencurveBin hμ hI (le_refl _) (hlo j) (hhi j)
    exact ⟨i, ⟨Finset.mem_range.2 hi_lt, hi_bin⟩, fun k ⟨hk_mem, hk_bin⟩ ↦
      huniq k ⟨Finset.mem_range.1 hk_mem, hk_bin⟩⟩
  have hdisj : (Finset.range I_max : Set ℕ).PairwiseDisjoint
      (fun i ↦ Finset.univ.filter (fun j ↦ eigencurveBin μ I_max i (eigenvalues j))) := by
    intro i₁ hi₁ i₂ hi₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro j hj₁ hj₂
    rw [Finset.mem_filter] at hj₁ hj₂
    exact eigencurveBin_disjoint hμ (Finset.mem_range.1 hi₁) (Finset.mem_range.1 hi₂)
      hne (eigenvalues j) hj₁.2 hj₂.2
  have hunion : (Finset.range I_max).biUnion
      (fun i ↦ Finset.univ.filter (fun j ↦ eigencurveBin μ I_max i (eigenvalues j))) =
      Finset.univ := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    obtain ⟨i, ⟨hi, hbin⟩, _⟩ := hpart j (Finset.mem_univ j)
    exact ⟨i, Finset.mem_range.1 hi, hbin⟩
  have hcard : ∑ i ∈ Finset.range I_max,
      (Finset.univ.filter (fun j ↦ eigencurveBin μ I_max i (eigenvalues j))).card =
      (Finset.univ : Finset (Fin d)).card := by
    rw [← Finset.card_biUnion hdisj, hunion]
  have hconv : ∀ i, eigencurveBinCount μ eigenvalues I_max i =
      (Finset.univ.filter (fun j ↦ eigencurveBin μ I_max i (eigenvalues j))).card := by
    intro i
    rw [eigencurveBinCount_def]
  simp_rw [hconv]
  simpa [Finset.card_univ, Fintype.card_fin] using hcard

/-- If at least one eigenvalue equals `μ` (`0 < μ`), the first bin count `s_0` is positive. -/
theorem eigencurveBinCount_zero_pos {d : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {eigenvalues : Fin d → ℝ} (I_max : ℕ) (hex : ∃ j : Fin d, eigenvalues j = μ) :
    0 < eigencurveBinCount μ eigenvalues I_max 0 := by
  classical
  obtain ⟨j, hj⟩ := hex
  rw [eigencurveBinCount_def]
  rw [Finset.card_pos]
  refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, ?_⟩⟩
  rw [eigencurveBin_def, pow_zero, mul_one, hj]
  refine ⟨le_rfl, ?_⟩
  split_ifs with hlt
  · simp [pow_one]; linarith
  · simp [pow_one]; linarith

/-- Every eigenvalue counted in bin `i` lies in `[μ * 2^i, μ * 2^{i+1}]`. -/
theorem eigencurveBinCount_mem_bounds {d : ℕ} {μ : ℝ} {eigenvalues : Fin d → ℝ}
    {I_max i : ℕ} {j : Fin d} :
    eigencurveBin μ I_max i (eigenvalues j) →
      μ * (2 : ℝ) ^ i ≤ eigenvalues j ∧ eigenvalues j ≤ μ * (2 : ℝ) ^ (i + 1) :=
  eigencurveBin_bounds

end BinProperties

/-! ### Eigencurve schedule properties and upper bounds -/

section EigencurveProperties

theorem eigencurveAlpha_pos {L μ : ℝ} (hL : 0 < L) (hμ : 0 ≤ μ) (bp : ℕ → ℕ) (i : ℕ) :
    0 < eigencurveAlpha L μ bp i := by
  rw [eigencurveAlpha_def]
  have hsum : 0 ≤ ∑ j ∈ Finset.range i, ((bp (j + 1) - bp j : ℕ) : ℝ) * (2 : ℝ) ^ j :=
    Finset.sum_nonneg fun j _ ↦ by positivity
  linarith [mul_nonneg hμ hsum]

theorem eigencurveAlpha_monotone {L μ : ℝ} (hμ : 0 ≤ μ) (bp : ℕ → ℕ) :
    Monotone (eigencurveAlpha L μ bp) := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine ih.trans ?_
    rw [eigencurveAlpha_succ]
    have hadd : 0 ≤ μ * ((bp (k + 1) - bp k : ℕ) : ℝ) * (2 : ℝ) ^ k := by positivity
    linarith

theorem eigencurveAlpha_eq_of_bp_eq {L μ : ℝ} (bp : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b)
    (heq : bp a = bp b) (hmono : Monotone bp) :
    eigencurveAlpha L μ bp a = eigencurveAlpha L μ bp b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ k hak ih =>
    have hbk : bp k = bp (k + 1) := by
      have h1 : bp a ≤ bp k := hmono hak
      have h2 : bp k ≤ bp (k + 1) := hmono (Nat.le_succ k)
      omega
    have hia : eigencurveAlpha L μ bp a = eigencurveAlpha L μ bp k := ih (by omega)
    rw [eigencurveAlpha_succ, ← hia, hbk, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul,
      add_zero]

private lemma filter_downward_eq_range {n : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hdown : ∀ i j, i < j → P j → P i) :
    (Finset.range n).filter P = Finset.range ((Finset.range n).filter P).card := by
  let S := (Finset.range n).filter P
  have hS_down : ∀ i j, i < j → j ∈ S → i ∈ S := by
    intro i j hij hj
    rw [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨lt_trans hij hj.1, hdown i j hij hj.2⟩
  ext k
  rw [Finset.mem_range]
  constructor
  · intro hk
    have hsub : Finset.range (k + 1) ⊆ S := by
      intro m hm
      rw [Finset.mem_range, Nat.lt_succ_iff] at hm
      rcases eq_or_lt_of_le hm with rfl | hmk
      · exact hk
      · exact hS_down m k hmk hk
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    exact Nat.lt_of_succ_le hcard
  · intro hk
    by_contra hnot
    have hsub : S ⊆ Finset.range k := by
      intro m hm
      rw [Finset.mem_range]
      by_contra hmk
      rw [not_lt] at hmk
      rcases eq_or_lt_of_le hmk with rfl | hkm
      · exact hnot hm
      · exact hnot (hS_down k m hkm hm)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle
    exact absurd hk (not_lt.mpr hle)

theorem eigencurveIntervalIndex_le (bp : ℕ → ℕ) (I_max t : ℕ) :
    eigencurveIntervalIndex bp I_max t ≤ I_max := by
  rw [eigencurveIntervalIndex_def]
  calc ((Finset.range I_max).filter (fun i ↦ bp (i + 1) ≤ t)).card
      ≤ (Finset.range I_max).card := Finset.card_filter_le _ _
    _ = I_max := Finset.card_range I_max

private lemma eigencurveIntervalIndex_mono (bp : ℕ → ℕ) (I_max : ℕ) :
    Monotone (eigencurveIntervalIndex bp I_max) := by
  intro t₁ t₂ ht
  simp only [eigencurveIntervalIndex_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.trans ht⟩

theorem eigencurveIntervalIndex_spec {bp : ℕ → ℕ} (hbp0 : bp 0 = 0) (hmono : Monotone bp)
    (I_max t : ℕ) :
    let i := eigencurveIntervalIndex bp I_max t
    bp i ≤ t ∧ (i < I_max → t < bp (i + 1)) := by
  let S := (Finset.range I_max).filter (fun j ↦ bp (j + 1) ≤ t)
  have hdown : ∀ a b, a < b → bp (b + 1) ≤ t → bp (a + 1) ≤ t := by
    intro a b hab hb
    exact (hmono (Nat.succ_le_succ hab.le)).trans hb
  have hS : S = Finset.range S.card := filter_downward_eq_range _ hdown
  change bp (eigencurveIntervalIndex bp I_max t) ≤ t ∧
    (eigencurveIntervalIndex bp I_max t < I_max →
      t < bp (eigencurveIntervalIndex bp I_max t + 1))
  rw [eigencurveIntervalIndex_def]
  change bp S.card ≤ t ∧ (S.card < I_max → t < bp (S.card + 1))
  constructor
  · cases hc : S.card with
    | zero => simp [hbp0]
    | succ k =>
      have hmem : k ∈ S := by rw [hS, hc]; exact Finset.mem_range.2 (Nat.lt_succ_self k)
      exact (Finset.mem_filter.1 hmem).2
  · intro hlt
    by_contra hle
    rw [not_lt] at hle
    have hmem : S.card ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, hle⟩
    have hmem' : S.card ∈ Finset.range S.card := hS ▸ hmem
    rw [Finset.mem_range] at hmem'
    exact Nat.lt_irrefl _ hmem'

theorem eigencurveIntervalIndex_eq_of_Ico {bp : ℕ → ℕ} (hmono : Monotone bp)
    {I_max k t : ℕ} (hk : k < I_max) (ht_lo : bp k ≤ t) (ht_hi : t < bp (k + 1)) :
    eigencurveIntervalIndex bp I_max t = k := by
  rw [eigencurveIntervalIndex_def]
  have hS : (Finset.range I_max).filter (fun j ↦ bp (j + 1) ≤ t) = Finset.range k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hle⟩
      by_contra hkj
      rw [not_lt] at hkj
      have h1 : bp (k + 1) ≤ bp (j + 1) := hmono (Nat.succ_le_succ hkj)
      omega
    · intro hjk
      refine ⟨lt_trans hjk hk, ?_⟩
      exact (hmono hjk).trans ht_lo
  rw [hS, Finset.card_range]

theorem eigencurveIntervalIndex_eq_top {bp : ℕ → ℕ} (hmono : Monotone bp)
    {I_max t : ℕ} (ht : bp I_max ≤ t) :
    eigencurveIntervalIndex bp I_max t = I_max := by
  rw [eigencurveIntervalIndex_def]
  have hS : (Finset.range I_max).filter (fun j ↦ bp (j + 1) ≤ t) = Finset.range I_max := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
    intro hj
    exact (hmono hj).trans ht
  rw [hS, Finset.card_range]

theorem eigencurveSchedule_eq_of_Ico {L μ : ℝ} {bp : ℕ → ℕ} (hmono : Monotone bp)
    {I_max k t : ℕ} (hk : k < I_max) (ht_lo : bp k ≤ t) (ht_hi : t < bp (k + 1)) :
    eigencurveSchedule L μ bp I_max t =
      1 / (eigencurveAlpha L μ bp k + (2 : ℝ) ^ k * μ * ((t - bp k : ℕ) : ℝ)) := by
  rw [eigencurveSchedule_def]
  dsimp only
  rw [eigencurveIntervalIndex_eq_of_Ico hmono hk ht_lo ht_hi]

theorem eigencurveSchedule_eq_of_ge {L μ : ℝ} {bp : ℕ → ℕ} (hmono : Monotone bp)
    {I_max t : ℕ} (ht : bp I_max ≤ t) :
    eigencurveSchedule L μ bp I_max t =
      1 / (eigencurveAlpha L μ bp I_max + (2 : ℝ) ^ I_max * μ * ((t - bp I_max : ℕ) : ℝ)) := by
  rw [eigencurveSchedule_def]
  dsimp only
  rw [eigencurveIntervalIndex_eq_top hmono ht]

theorem eigencurveSchedule_at_bp {L μ : ℝ} {bp : ℕ → ℕ} (hbp0 : bp 0 = 0) (hmono : Monotone bp)
    {I_max k : ℕ} (hk : k ≤ I_max) :
    eigencurveSchedule L μ bp I_max (bp k) = 1 / eigencurveAlpha L μ bp k := by
  rw [eigencurveSchedule_def]
  dsimp only
  set i := eigencurveIntervalIndex bp I_max (bp k)
  obtain ⟨hi_le, hi_lt⟩ := eigencurveIntervalIndex_spec hbp0 hmono I_max (bp k)
  rcases lt_trichotomy i k with hlt | heq | hgt
  · have hltI : i < I_max := lt_of_lt_of_le hlt hk
    have hbad : bp k < bp (i + 1) := hi_lt hltI
    have hle : bp (i + 1) ≤ bp k := hmono hlt
    exact absurd hbad (not_lt.mpr hle)
  · rw [heq, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
  · have hbpeq : bp k = bp i := le_antisymm (hmono hgt.le) hi_le
    have hαeq : eigencurveAlpha L μ bp k = eigencurveAlpha L μ bp i :=
      eigencurveAlpha_eq_of_bp_eq bp hgt.le hbpeq hmono
    rw [← hbpeq, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero, ← hαeq]

theorem eigencurveSchedule_pos {L μ : ℝ} (hL : 0 < L) (hμ : 0 ≤ μ) (bp : ℕ → ℕ)
    (I_max t : ℕ) :
    0 < eigencurveSchedule L μ bp I_max t := by
  rw [eigencurveSchedule_def]
  dsimp only
  have hα := eigencurveAlpha_pos hL hμ bp (eigencurveIntervalIndex bp I_max t)
  have hrem : 0 ≤ (2 : ℝ) ^ eigencurveIntervalIndex bp I_max t * μ *
      ((t - bp (eigencurveIntervalIndex bp I_max t) : ℕ) : ℝ) := by positivity
  exact one_div_pos.2 (by linarith)

theorem eigencurveSchedule_antitone {L μ : ℝ} (hL : 0 < L) (hμ : 0 ≤ μ)
    {bp : ℕ → ℕ} (hbp0 : bp 0 = 0) (hmono : Monotone bp) (I_max : ℕ) :
    Antitone (eigencurveSchedule L μ bp I_max) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  simp only [eigencurveSchedule_def]
  set i₁ := eigencurveIntervalIndex bp I_max t
  set i₂ := eigencurveIntervalIndex bp I_max (t + 1)
  have hspec₁ := eigencurveIntervalIndex_spec hbp0 hmono I_max t
  have hspec₂ := eigencurveIntervalIndex_spec hbp0 hmono I_max (t + 1)
  have hi₂_le : i₂ ≤ I_max := eigencurveIntervalIndex_le bp I_max (t + 1)
  have hi_le : i₁ ≤ i₂ := eigencurveIntervalIndex_mono bp I_max (Nat.le_succ t)
  have hden1_pos : 0 < eigencurveAlpha L μ bp i₁ + (2 : ℝ) ^ i₁ * μ * ((t - bp i₁ : ℕ) : ℝ) := by
    have hα := eigencurveAlpha_pos hL hμ bp i₁
    positivity
  refine one_div_le_one_div_of_le hden1_pos ?_
  rcases eq_or_lt_of_le hi_le with heq | hlt
  · rw [← heq]
    have hsub : ((t - bp i₁ : ℕ) : ℝ) ≤ ((t + 1 - bp i₁ : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_right (Nat.le_succ t) (bp i₁)
    have hmul : (2 : ℝ) ^ i₁ * μ * ((t - bp i₁ : ℕ) : ℝ) ≤
        (2 : ℝ) ^ i₁ * μ * ((t + 1 - bp i₁ : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hsub (by positivity)
    linarith
  · have hi₁_lt_I : i₁ < I_max := lt_of_lt_of_le hlt hi₂_le
    have hnext_lt : t < bp (i₁ + 1) := hspec₁.2 hi₁_lt_I
    have hnext_le : bp (i₁ + 1) ≤ t + 1 := by
      have h1 : bp (i₁ + 1) ≤ bp i₂ := hmono hlt
      exact h1.trans hspec₂.1
    have hteq : t + 1 = bp (i₁ + 1) := by omega
    have hbpeq : bp (i₁ + 1) = bp i₂ := by
      have h1 : bp (i₁ + 1) ≤ bp i₂ := hmono hlt
      have h2 : bp i₂ ≤ t + 1 := hspec₂.1
      omega
    have hαeq : eigencurveAlpha L μ bp (i₁ + 1) = eigencurveAlpha L μ bp i₂ :=
      eigencurveAlpha_eq_of_bp_eq bp hlt hbpeq hmono
    have hle_next : eigencurveAlpha L μ bp i₁ + (2 : ℝ) ^ i₁ * μ * ((t - bp i₁ : ℕ) : ℝ) ≤
        eigencurveAlpha L μ bp (i₁ + 1) := by
      rw [eigencurveAlpha_succ]
      have hsub1 : t - bp i₁ ≤ bp (i₁ + 1) - bp i₁ := Nat.sub_le_sub_right hnext_lt.le (bp i₁)
      have hsub1' : ((t - bp i₁ : ℕ) : ℝ) ≤ ((bp (i₁ + 1) - bp i₁ : ℕ) : ℝ) := by
        exact_mod_cast hsub1
      have hmul := mul_le_mul_of_nonneg_left hsub1' (by positivity : 0 ≤ (2 : ℝ) ^ i₁ * μ)
      linarith
    have htail : 0 ≤ (2 : ℝ) ^ i₂ * μ * ((t + 1 - bp i₂ : ℕ) : ℝ) := by positivity
    linarith

/-- Upper bound `eq:eta_upper`: `η_t ≤ 1 / (L + μ t)` for all `t ≥ 0`. -/
theorem eigencurveSchedule_le_inv_time {L μ : ℝ} (hL : 0 < L) (hμ : 0 ≤ μ)
    {bp : ℕ → ℕ} (hbp0 : bp 0 = 0) (hmono : Monotone bp) (I_max t : ℕ) :
    eigencurveSchedule L μ bp I_max t ≤ inverseTimeSchedule L μ t := by
  rw [eigencurveSchedule_def, inverseTimeSchedule_apply]
  dsimp only
  set i := eigencurveIntervalIndex bp I_max t
  obtain ⟨hi_le, _⟩ := eigencurveIntervalIndex_spec hbp0 hmono I_max t
  have hdenpos : 0 < L + μ * t := by positivity
  refine one_div_le_one_div_of_le hdenpos ?_
  have hsum_ge :
      (bp i : ℝ) ≤ ∑ j ∈ Finset.range i, ((bp (j + 1) - bp j : ℕ) : ℝ) * (2 : ℝ) ^ j := by
    have htele : ∑ j ∈ Finset.range i, ((bp (j + 1) - bp j : ℕ) : ℝ) = (bp i : ℝ) := by
      induction i with
      | zero => simp [hbp0]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have hk : bp k ≤ bp (k + 1) := hmono (Nat.le_succ k)
        rw [Nat.cast_sub hk]
        ring
    calc (bp i : ℝ)
        = ∑ j ∈ Finset.range i, ((bp (j + 1) - bp j : ℕ) : ℝ) := htele.symm
      _ ≤ ∑ j ∈ Finset.range i, ((bp (j + 1) - bp j : ℕ) : ℝ) * (2 : ℝ) ^ j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
          simpa using mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
  have hrem_ge : ((t - bp i : ℕ) : ℝ) ≤ (2 : ℝ) ^ i * ((t - bp i : ℕ) : ℝ) := by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
    simpa using mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
  have hsplit : (t : ℝ) = (bp i : ℝ) + ((t - bp i : ℕ) : ℝ) := by
    rw [← Nat.cast_add, Nat.add_sub_of_le hi_le]
  rw [eigencurveAlpha_def, hsplit]
  have hmul : μ * ((bp i : ℝ) + ((t - bp i : ℕ) : ℝ)) ≤
      μ * ∑ j ∈ Finset.range i, ((bp (j + 1) - bp j : ℕ) : ℝ) * (2 : ℝ) ^ j +
      (2 : ℝ) ^ i * μ * ((t - bp i : ℕ) : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hsum_ge hμ, mul_le_mul_of_nonneg_left hrem_ge hμ]
  linarith

/-- Step-size stability bound `η_t ≤ 1 / L` for all `t ≥ 0`. -/
theorem eigencurveSchedule_le_inv_max {L μ : ℝ} (hL : 0 < L) (hμ : 0 ≤ μ)
    {bp : ℕ → ℕ} (hbp0 : bp 0 = 0) (hmono : Monotone bp) (I_max t : ℕ) :
    eigencurveSchedule L μ bp I_max t ≤ 1 / L := by
  refine (eigencurveSchedule_le_inv_time hL hμ hbp0 hmono I_max t).trans ?_
  rw [inverseTimeSchedule_apply]
  exact one_div_le_one_div_of_le hL (by linarith [mul_nonneg hμ (Nat.cast_nonneg t)])

theorem geStepDecaySchedule_of_stage (η₁ : ℝ) {B ℓ k : ℕ}
    (hk : 1 + B * ℓ ≤ k) (hk2 : k ≤ B * (ℓ + 1)) :
    geStepDecaySchedule η₁ B k = η₁ / (2 : ℝ) ^ ℓ := by
  have hk0 : k ≠ 0 := by omega
  have hdiv : (k - 1) / B = ℓ := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]
      omega
    · rw [Nat.mul_comm]
      omega
  rw [geStepDecaySchedule_def]
  simp [hk0, hdiv]

end EigencurveProperties

end Papers.arxiv_2110_14109
