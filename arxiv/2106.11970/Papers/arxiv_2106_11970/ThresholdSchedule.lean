module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Kong, Wei Sun, Fanhua Shang, Yuanyuan
   Liu, Hongying Liu, "Learned Interpretable Residual Extragradient ISTA for Sparse Coding",
   arXiv:2106.11970 (v1), https://arxiv.org/abs/2106.11970. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11970.Defs

/-!
# Adaptive Threshold-Scaling Schedule for ELISTA

Formalization of the GLISTA-style off-support order statistic, pre-activation vectors,
threshold-scaling factors, non-circular ELISTA threshold schedule `IsElistaThresholdSchedule`,
upper bounds on the half-step and full-step scaling factors under false-positive cardinality
control, uniform pre-activation order-statistic bounds, and existence of the recursive threshold
schedule for Kong–Sun–Shang–Liu–Liu (`arXiv:2106.11970v1`).

## Main declarations

* `Papers.arxiv_2106_11970.offSupportOrderStat`: smallest nonnegative threshold leaving at most
  `k` off-support coordinates above the threshold.
* `Papers.arxiv_2106_11970.elistaMidPreAct`, `Papers.arxiv_2106_11970.elistaFullPreAct`:
  ELISTA half-step and full-step pre-activation vectors on noiseless observations.
* `Papers.arxiv_2106_11970.glistaScalingFactor`,
  `Papers.arxiv_2106_11970.glistaHalfStepScaling`,
  `Papers.arxiv_2106_11970.glistaFullStepScaling`: worst-case threshold-scaling ratios over
  `boundedSparseSet B s`.
* `Papers.arxiv_2106_11970.IsElistaThresholdSchedule`: non-circular ELISTA threshold schedule.
* `Papers.arxiv_2106_11970.glistaHalfStepScaling_le_one_of_fp_le`,
  `Papers.arxiv_2106_11970.glistaFullStepScaling_le_one_of_fp_le`,
  `Papers.arxiv_2106_11970.mul_glistaScalingFactor_le`,
  `Papers.arxiv_2106_11970.elistaFullStep_threshold_le_of_fp_le`: scaling and threshold upper
  bounds under false-positive control.
* `Papers.arxiv_2106_11970.exists_bound_offSupportOrderStat_elistaMidPreAct`,
  `Papers.arxiv_2106_11970.exists_bound_offSupportOrderStat_elistaFullPreAct`,
  `Papers.arxiv_2106_11970.exists_elistaThresholdSchedule`: uniform order-statistic boundedness
  and constructive existence of `IsElistaThresholdSchedule`.

## Source correspondence

Corresponds to `ELISTA_ICMLworkshop.tex` (`arXiv:2106.11970v1`):
* `Eq. (7)` (`ELISTA_ICMLworkshop.tex:395`) and Definition 2 of GLISTA (threshold-scaling schedule):
  `offSupportOrderStat`, `glistaScalingFactor`, `glistaHalfStepScaling`, `glistaFullStepScaling`,
  `IsElistaThresholdSchedule`, and `exists_elistaThresholdSchedule`.
-/

public section

noncomputable section

open Matrix Optimization

namespace Papers.arxiv_2106_11970

section ThresholdSchedule

variable {m n : Type*} [Fintype n]

/-- Smallest nonnegative threshold leaving at most `k` off-support coordinates with `|u i| > τ`. -/
@[nolint defsWithUnderscore]
def offSupportOrderStat (u xStar : n → ℝ) (k : ℕ) : ℝ := by
  classical
  exact sInf {τ : ℝ | 0 ≤ τ ∧ (Finset.univ.filter fun i : n ↦ xStar i = 0 ∧ τ < |u i|).card ≤ k}

/-- Definitional unfolding of `offSupportOrderStat`. -/
lemma offSupportOrderStat_def (u xStar : n → ℝ) (k : ℕ) : offSupportOrderStat u xStar k =
    (by classical exact sInf {τ : ℝ |
      0 ≤ τ ∧ (Finset.univ.filter fun i : n ↦ xStar i = 0 ∧ τ < |u i|).card ≤ k}) := by rfl

/-- `offSupportOrderStat` is always nonnegative. -/
lemma offSupportOrderStat_nonneg (u xStar : n → ℝ) (k : ℕ) :
    0 ≤ offSupportOrderStat u xStar k := by
  rw [offSupportOrderStat_def]
  exact Real.sInf_nonneg fun _ hx ↦ hx.1

/-- Any `τ ≥ 0` with at most `k` off-support coordinates strictly above `τ` upper-bounds
`offSupportOrderStat u xStar k`. -/
lemma offSupportOrderStat_le_of_card_le {u xStar : n → ℝ} {k : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hcard : (by classical exact (Finset.univ.filter fun i : n ↦
      xStar i = 0 ∧ τ < |u i|).card) ≤ k) :
    offSupportOrderStat u xStar k ≤ τ := by
  classical
  rw [offSupportOrderStat_def]
  exact csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨hτ, hcard⟩

private lemma filter_offSupport_gt_sum_abs_empty (u xStar : n → ℝ) : (by
    classical
    exact Finset.univ.filter fun i : n ↦ xStar i = 0 ∧ (∑ j : n, |u j|) < |u i|) = ∅ := by
  classical
  rw [Finset.filter_eq_empty_iff]
  intro i _ h
  exact not_lt_of_ge (Finset.single_le_sum (f := fun j ↦ |u j|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)) h.2

/-- The off-support order statistic is bounded above by the $\ell_1$ norm of `u`. -/
lemma offSupportOrderStat_le_sum_abs (u xStar : n → ℝ) (k : ℕ) :
    offSupportOrderStat u xStar k ≤ ∑ i : n, |u i| := by
  classical
  refine offSupportOrderStat_le_of_card_le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ?_
  rw [filter_offSupport_gt_sum_abs_empty u xStar, Finset.card_empty]
  exact Nat.zero_le k

/-- Strictly above `offSupportOrderStat u xStar k`, at most `k` off-support coordinates lie. -/
lemma card_offSupport_gt_offSupportOrderStat_le (u xStar : n → ℝ) (k : ℕ) : (by classical exact
    (Finset.univ.filter fun i : n ↦ xStar i = 0 ∧ offSupportOrderStat u xStar k < |u i|).card) ≤
    k := by
  classical
  let τStar : ℝ := offSupportOrderStat u xStar k
  let S : Set ℝ :=
    {τ : ℝ | 0 ≤ τ ∧ (Finset.univ.filter fun i : n ↦ xStar i = 0 ∧ τ < |u i|).card ≤ k}
  let F : Finset n := Finset.univ.filter fun i : n ↦ xStar i = 0 ∧ τStar < |u i|
  change F.card ≤ k
  by_cases hF : F.Nonempty
  · let m : ℝ := F.inf' hF fun i ↦ |u i|
    have hτlt : sInf S < m := by
      change τStar < m
      rw [Finset.lt_inf'_iff]
      exact fun i hi ↦ (Finset.mem_filter.mp hi).2.2
    have hS_ne : S.Nonempty := ⟨∑ j : n, |u j|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, by
      rw [filter_offSupport_gt_sum_abs_empty u xStar, Finset.card_empty]
      exact Nat.zero_le k⟩
    rcases exists_lt_of_csInf_lt hS_ne hτlt with ⟨τ, hτS, hτm⟩
    have hsub : F ⊆ Finset.univ.filter fun i : n ↦ xStar i = 0 ∧ τ < |u i| := fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1,
        lt_of_lt_of_le hτm (Finset.inf'_le (fun j ↦ |u j|) hi)⟩
    exact le_trans (Finset.card_le_card hsub) hτS.2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.card_empty]
    exact Nat.zero_le k

/-- For `0 ≤ θ`, soft-thresholding `u` at `θ` leaves at most `k` false positives iff
`offSupportOrderStat u xStar k ≤ θ`. -/
lemma falsePositiveCard_scalarSoftThreshold_le_iff {θ : ℝ} (hθ : 0 ≤ θ) (u xStar : n → ℝ) (k : ℕ) :
    falsePositiveCard (scalarSoftThreshold θ u) xStar ≤ k ↔ offSupportOrderStat u xStar k ≤ θ := by
  classical
  have hcard_eq : falsePositiveCard (scalarSoftThreshold θ u) xStar =
      (Finset.univ.filter fun i : n ↦ xStar i = 0 ∧ θ < |u i|).card := by
    rw [falsePositiveCard_def]
    congr 1
    refine Finset.filter_congr fun i _ ↦ ?_
    rw [ne_eq, scalarSoftThreshold_apply_eq_zero_iff hθ u i, not_le, and_comm]
  rw [hcard_eq]
  refine ⟨offSupportOrderStat_le_of_card_le hθ, fun hle ↦ ?_⟩
  have hsub : (Finset.univ.filter fun i : n ↦ xStar i = 0 ∧ θ < |u i|) ⊆
      (Finset.univ.filter fun i : n ↦ xStar i = 0 ∧ offSupportOrderStat u xStar k < |u i|) := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨hxs, hgt⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxs, lt_of_le_of_lt hle hgt⟩
  exact le_trans (Finset.card_le_card hsub) (card_offSupport_gt_offSupportOrderStat_le u xStar k)

/-- If `u` vanishes off the support of `xStar`, then `offSupportOrderStat u xStar k = 0`. -/
lemma offSupportOrderStat_eq_zero_of_offSupport_zero {u xStar : n → ℝ}
    (h : ∀ i : n, xStar i = 0 → u i = 0) (k : ℕ) : offSupportOrderStat u xStar k = 0 := by
  classical
  refine le_antisymm (offSupportOrderStat_le_of_card_le le_rfl ?_)
    (offSupportOrderStat_nonneg _ _ _)
  have hemp : (Finset.univ.filter fun i : n ↦ xStar i = 0 ∧ (0 : ℝ) < |u i|) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _ hi
    rw [h i hi.1, abs_zero] at hi
    exact lt_irrefl (0 : ℝ) hi.2
  rw [hemp, Finset.card_empty]
  exact Nat.zero_le k

/-- Pre-activation vector for the ELISTA half-step at layer `t` on noiseless observation. -/
@[nolint defsWithUnderscore]
def elistaMidPreAct [Fintype m] (A : Matrix m n ℝ) (W : ℕ → Matrix n m ℝ)
    (α₁ α₂ θ₁ θ₂ : ℕ → ℝ) (x₀ : n → ℝ) (t : ℕ) (xStar : n → ℝ) : n → ℝ :=
  let x := elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t
  x - (α₁ t • W t).mulVec (A.mulVec x - noiselessObservation A xStar)

/-- Definitional unfolding of `elistaMidPreAct`. -/
lemma elistaMidPreAct_def [Fintype m] (A : Matrix m n ℝ) (W : ℕ → Matrix n m ℝ)
    (α₁ α₂ θ₁ θ₂ : ℕ → ℝ) (x₀ : n → ℝ) (t : ℕ) (xStar : n → ℝ) :
    elistaMidPreAct A W α₁ α₂ θ₁ θ₂ x₀ t xStar =
      let x := elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t
      x - (α₁ t • W t).mulVec (A.mulVec x - noiselessObservation A xStar) := by rfl

/-- The ELISTA half-step iterate is soft-thresholding applied to `elistaMidPreAct`. -/
lemma elistaMidSeq_eq_softThreshold_preAct [Fintype m] (A : Matrix m n ℝ) (W : ℕ → Matrix n m ℝ)
    (α₁ α₂ θ₁ θ₂ : ℕ → ℝ) (x₀ : n → ℝ) (t : ℕ) (xStar : n → ℝ) :
    elistaMidSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t =
      scalarSoftThreshold (θ₁ t) (elistaMidPreAct A W α₁ α₂ θ₁ θ₂ x₀ t xStar) := by
  rw [elistaMidSeq_def, elistaMidStep_def, elistaMidPreAct_def]

/-- Pre-activation vector for the ELISTA full step at layer `t` on noiseless observation. -/
@[nolint defsWithUnderscore]
def elistaFullPreAct [Fintype m] (A : Matrix m n ℝ) (W : ℕ → Matrix n m ℝ)
    (α₁ α₂ θ₁ θ₂ : ℕ → ℝ) (x₀ : n → ℝ) (t : ℕ) (xStar : n → ℝ) : n → ℝ :=
  let x := elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t
  let xMid := elistaMidSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t
  x - (α₂ t • W t).mulVec (A.mulVec xMid - noiselessObservation A xStar)

/-- Definitional unfolding of `elistaFullPreAct`. -/
lemma elistaFullPreAct_def [Fintype m] (A : Matrix m n ℝ) (W : ℕ → Matrix n m ℝ)
    (α₁ α₂ θ₁ θ₂ : ℕ → ℝ) (x₀ : n → ℝ) (t : ℕ) (xStar : n → ℝ) :
    elistaFullPreAct A W α₁ α₂ θ₁ θ₂ x₀ t xStar =
      let x := elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t
      let xMid := elistaMidSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t
      x - (α₂ t • W t).mulVec (A.mulVec xMid - noiselessObservation A xStar) := by rfl

/-- The ELISTA full-step iterate is soft-thresholding applied to `elistaFullPreAct`. -/
lemma elistaSeq_succ_eq_softThreshold_preAct [Fintype m] (A : Matrix m n ℝ) (W : ℕ → Matrix n m ℝ)
    (α₁ α₂ θ₁ θ₂ : ℕ → ℝ) (x₀ : n → ℝ) (t : ℕ) (xStar : n → ℝ) :
    elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ (t + 1) =
      scalarSoftThreshold (θ₂ t) (elistaFullPreAct A W α₁ α₂ θ₁ θ₂ x₀ t xStar) := by
  rw [elistaSeq_succ, elistaStep_def, elistaFullPreAct_def, elistaMidSeq_def]

/-- Worst-case threshold-scaling ratio of `offSupportOrderStat` to
`α * A.generalizedMutualCoherence * supErrorL1 B s est` over `boundedSparseSet B s`. -/
@[nolint defsWithUnderscore]
def glistaScalingFactor [Fintype m] (A : Matrix m n ℝ) (B : ℝ) (s k : ℕ) (α : ℝ)
    (est preAct : (n → ℝ) → n → ℝ) : ℝ :=
  let denom := α * A.generalizedMutualCoherence * supErrorL1 B s est
  if denom = 0 then 0
  else sSup (insert (0 : ℝ)
    {r : ℝ | ∃ xStar ∈ boundedSparseSet B s,
      r = offSupportOrderStat (preAct xStar) xStar k / denom})

/-- Definitional unfolding of `glistaScalingFactor`. -/
lemma glistaScalingFactor_def [Fintype m] (A : Matrix m n ℝ) (B : ℝ) (s k : ℕ) (α : ℝ)
    (est preAct : (n → ℝ) → n → ℝ) : glistaScalingFactor A B s k α est preAct =
      let denom := α * A.generalizedMutualCoherence * supErrorL1 B s est
      if denom = 0 then 0
      else sSup (insert (0 : ℝ)
        {r : ℝ | ∃ xStar ∈ boundedSparseSet B s,
          r = offSupportOrderStat (preAct xStar) xStar k / denom}) := by rfl

/-- `glistaScalingFactor` is always nonnegative. -/
lemma glistaScalingFactor_nonneg [Fintype m] (A : Matrix m n ℝ) (B : ℝ) (s k : ℕ) (α : ℝ)
    (est preAct : (n → ℝ) → n → ℝ) : 0 ≤ glistaScalingFactor A B s k α est preAct := by
  rw [glistaScalingFactor_def]
  dsimp only
  split_ifs with h0
  · exact le_rfl
  · by_cases hdenom : 0 ≤ α * A.generalizedMutualCoherence * supErrorL1 B s est
    · refine Real.sSup_nonneg ?_
      rintro r (rfl | ⟨xStar, _, rfl⟩)
      · exact le_rfl
      · exact div_nonneg (offSupportOrderStat_nonneg _ _ _) hdenom
    · refine le_csSup ⟨0, ?_⟩ (Set.mem_insert 0 _)
      rintro r (rfl | ⟨xStar, _, rfl⟩)
      · exact le_rfl
      · exact div_nonpos_of_nonneg_of_nonpos
          (offSupportOrderStat_nonneg _ _ _) (le_of_not_ge hdenom)

/-- Uniform upper bound on `glistaScalingFactor` from an order-statistic bound on
`boundedSparseSet B s`. -/
lemma glistaScalingFactor_le [Fintype m] {A : Matrix m n ℝ} {B : ℝ} {s k : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {est preAct : (n → ℝ) → n → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ xStar ∈ boundedSparseSet B s, offSupportOrderStat (preAct xStar) xStar k ≤
      M * (α * A.generalizedMutualCoherence * supErrorL1 B s est)) :
    glistaScalingFactor A B s k α est preAct ≤ M := by
  rw [glistaScalingFactor_def]
  dsimp only
  split_ifs with h0
  · exact hM
  · have hpos : 0 < α * A.generalizedMutualCoherence * supErrorL1 B s est :=
      lt_of_le_of_ne (mul_nonneg (mul_nonneg hα (Matrix.generalizedMutualCoherence_nonneg A))
        (supErrorL1_nonneg B s est)) (Ne.symm h0)
    refine csSup_le (Set.insert_nonempty 0 _) ?_
    rintro r (rfl | ⟨xStar, hxStar, rfl⟩)
    · exact hM
    · exact (div_le_iff₀ hpos).mpr (h xStar hxStar)

/-- Under a positive scaling denominator and bounded order statistics on `boundedSparseSet B s`,
the scaled threshold upper-bounds `offSupportOrderStat (preAct xStar) xStar k`. -/
lemma offSupportOrderStat_le_mul_glistaScalingFactor [Fintype m] {A : Matrix m n ℝ} {B : ℝ}
    {s k : ℕ} {α : ℝ} {est preAct : (n → ℝ) → n → ℝ}
    (hdenom : 0 < α * A.generalizedMutualCoherence * supErrorL1 B s est)
    (hbdd : ∃ U : ℝ, ∀ xStar ∈ boundedSparseSet B s, offSupportOrderStat (preAct xStar) xStar k ≤ U)
    {xStar : n → ℝ} (hxStar : xStar ∈ boundedSparseSet B s) :
    offSupportOrderStat (preAct xStar) xStar k ≤ α * glistaScalingFactor A B s k α est preAct *
      A.generalizedMutualCoherence * supErrorL1 B s est := by
  rcases hbdd with ⟨U, hU⟩
  set denom : ℝ := α * A.generalizedMutualCoherence * supErrorL1 B s est
  set S : Set ℝ := insert (0 : ℝ)
    {r : ℝ | ∃ x ∈ boundedSparseSet B s, r = offSupportOrderStat (preAct x) x k / denom}
  have hS_bdd : BddAbove S := ⟨max 0 (U / denom), by
    rintro r (rfl | ⟨x, hx, rfl⟩)
    · exact le_max_left 0 _
    · exact le_trans (div_le_div_of_nonneg_right (hU x hx) (le_of_lt hdenom)) (le_max_right 0 _)⟩
  have hscale : glistaScalingFactor A B s k α est preAct = sSup S := by
    rw [glistaScalingFactor_def]
    exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (ne_of_gt hdenom)
  have hmul : offSupportOrderStat (preAct xStar) xStar k ≤
      glistaScalingFactor A B s k α est preAct * denom :=
    (div_le_iff₀ hdenom).mp (hscale ▸ le_csSup hS_bdd (Set.mem_insert_of_mem 0 ⟨xStar, hxStar,
      rfl⟩))
  simpa [denom, mul_assoc, mul_left_comm, mul_comm] using hmul

/-- Uniform upper bound on the scaled threshold product from a uniform order-statistic bound
`U ≥ 0` on `boundedSparseSet B s`. -/
lemma mul_glistaScalingFactor_le [Fintype m] {A : Matrix m n ℝ} {B : ℝ} {s k : ℕ}
    {α : ℝ} (hα : 0 ≤ α) {est preAct : (n → ℝ) → n → ℝ} {U : ℝ} (hU : 0 ≤ U)
    (h : ∀ xStar ∈ boundedSparseSet B s, offSupportOrderStat (preAct xStar) xStar k ≤ U) :
    α * glistaScalingFactor A B s k α est preAct *
      A.generalizedMutualCoherence * supErrorL1 B s est ≤ U := by
  set denom : ℝ := α * A.generalizedMutualCoherence * supErrorL1 B s est
  have hdenom_nonneg : 0 ≤ denom :=
    mul_nonneg (mul_nonneg hα (Matrix.generalizedMutualCoherence_nonneg A))
      (supErrorL1_nonneg B s est)
  have hlhs : α * glistaScalingFactor A B s k α est preAct *
      A.generalizedMutualCoherence * supErrorL1 B s est =
      glistaScalingFactor A B s k α est preAct * denom := by
    dsimp [denom]
    ring
  rw [hlhs]
  by_cases h0 : denom = 0
  · rw [h0, mul_zero]; exact hU
  · have hscale : glistaScalingFactor A B s k α est preAct ≤ U / denom := by
      refine glistaScalingFactor_le hα (div_nonneg hU hdenom_nonneg) fun xStar hxStar ↦ ?_
      rw [div_mul_cancel₀ U h0]; exact h xStar hxStar
    calc
      glistaScalingFactor A B s k α est preAct * denom ≤ (U / denom) * denom :=
        mul_le_mul_of_nonneg_right hscale hdenom_nonneg
      _ = U := div_mul_cancel₀ U h0

/-- Half-step threshold-scaling factor for ELISTA at layer `t` and budget `k`. -/
@[nolint defsWithUnderscore]
def glistaHalfStepScaling [Fintype m] (A : Matrix m n ℝ) (W : ℕ → Matrix n m ℝ)
    (α₁ α₂ θ₁ θ₂ : ℕ → ℝ) (B : ℝ) (s : ℕ) (x₀ : n → ℝ) (t k : ℕ) : ℝ :=
  glistaScalingFactor A B s k (α₁ t)
    (fun xStar ↦ elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t)
    (elistaMidPreAct A W α₁ α₂ θ₁ θ₂ x₀ t)

/-- Definitional unfolding of `glistaHalfStepScaling`. -/
lemma glistaHalfStepScaling_def [Fintype m] (A : Matrix m n ℝ) (W : ℕ → Matrix n m ℝ)
    (α₁ α₂ θ₁ θ₂ : ℕ → ℝ) (B : ℝ) (s : ℕ) (x₀ : n → ℝ) (t k : ℕ) :
    glistaHalfStepScaling A W α₁ α₂ θ₁ θ₂ B s x₀ t k = glistaScalingFactor A B s k (α₁ t)
      (fun xStar ↦ elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t)
      (elistaMidPreAct A W α₁ α₂ θ₁ θ₂ x₀ t) := by rfl

/-- `glistaHalfStepScaling` is always nonnegative. -/
lemma glistaHalfStepScaling_nonneg [Fintype m] (A : Matrix m n ℝ) (W : ℕ → Matrix n m ℝ)
    (α₁ α₂ θ₁ θ₂ : ℕ → ℝ) (B : ℝ) (s : ℕ) (x₀ : n → ℝ) (t k : ℕ) :
    0 ≤ glistaHalfStepScaling A W α₁ α₂ θ₁ θ₂ B s x₀ t k :=
  glistaScalingFactor_nonneg A B s k (α₁ t) _ _

/-- Full-step threshold-scaling factor for ELISTA at layer `t` and budget `k`. -/
@[nolint defsWithUnderscore]
def glistaFullStepScaling [Fintype m] (A : Matrix m n ℝ) (W : ℕ → Matrix n m ℝ)
    (α₁ α₂ θ₁ θ₂ : ℕ → ℝ) (B : ℝ) (s : ℕ) (x₀ : n → ℝ) (t k : ℕ) : ℝ :=
  glistaScalingFactor A B s k (α₂ t)
    (fun xStar ↦ elistaMidSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t)
    (elistaFullPreAct A W α₁ α₂ θ₁ θ₂ x₀ t)

/-- Definitional unfolding of `glistaFullStepScaling`. -/
lemma glistaFullStepScaling_def [Fintype m] (A : Matrix m n ℝ) (W : ℕ → Matrix n m ℝ)
    (α₁ α₂ θ₁ θ₂ : ℕ → ℝ) (B : ℝ) (s : ℕ) (x₀ : n → ℝ) (t k : ℕ) :
    glistaFullStepScaling A W α₁ α₂ θ₁ θ₂ B s x₀ t k = glistaScalingFactor A B s k (α₂ t)
      (fun xStar ↦ elistaMidSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t)
      (elistaFullPreAct A W α₁ α₂ θ₁ θ₂ x₀ t) := by rfl

/-- `glistaFullStepScaling` is always nonnegative. -/
lemma glistaFullStepScaling_nonneg [Fintype m] (A : Matrix m n ℝ) (W : ℕ → Matrix n m ℝ)
    (α₁ α₂ θ₁ θ₂ : ℕ → ℝ) (B : ℝ) (s : ℕ) (x₀ : n → ℝ) (t k : ℕ) :
    0 ≤ glistaFullStepScaling A W α₁ α₂ θ₁ θ₂ B s x₀ t k :=
  glistaScalingFactor_nonneg A B s k (α₂ t) _ _

/-- Non-circular ELISTA threshold schedule driven by `glistaHalfStepScaling`,
`glistaFullStepScaling`, and `A.generalizedMutualCoherence`. -/
@[nolint defsWithUnderscore]
def IsElistaThresholdSchedule [Fintype m] (A : Matrix m n ℝ) (W : ℕ → Matrix n m ℝ)
    (α₁ α₂ θ₁ θ₂ : ℕ → ℝ) (k₁ k₂ : ℕ → ℕ) (B : ℝ) (s : ℕ) (x₀ : n → ℝ) : Prop :=
  (∀ t : ℕ, 0 < k₁ t ∧ k₁ t < s ∧ 0 < k₂ t ∧ k₂ t < s) ∧
  (∀ t : ℕ,
    θ₁ t = α₁ t * glistaHalfStepScaling A W α₁ α₂ θ₁ θ₂ B s x₀ t (k₁ t) *
      A.generalizedMutualCoherence *
      supErrorL1 B s
        (fun xStar ↦ elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t) ∧
    θ₂ t = α₂ t * glistaFullStepScaling A W α₁ α₂ θ₁ θ₂ B s x₀ t (k₂ t) *
      A.generalizedMutualCoherence *
      supErrorL1 B s
        (fun xStar ↦ elistaMidSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t))

/-- Definitional unfolding of `IsElistaThresholdSchedule`. -/
lemma isElistaThresholdSchedule_def [Fintype m] (A : Matrix m n ℝ) (W : ℕ → Matrix n m ℝ)
    (α₁ α₂ θ₁ θ₂ : ℕ → ℝ) (k₁ k₂ : ℕ → ℕ) (B : ℝ) (s : ℕ) (x₀ : n → ℝ) :
    IsElistaThresholdSchedule A W α₁ α₂ θ₁ θ₂ k₁ k₂ B s x₀ =
      ((∀ t : ℕ, 0 < k₁ t ∧ k₁ t < s ∧ 0 < k₂ t ∧ k₂ t < s) ∧
        (∀ t : ℕ,
          θ₁ t = α₁ t * glistaHalfStepScaling A W α₁ α₂ θ₁ θ₂ B s x₀ t (k₁ t) *
            A.generalizedMutualCoherence *
            supErrorL1 B s
              (fun xStar ↦ elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t) ∧
          θ₂ t = α₂ t * glistaFullStepScaling A W α₁ α₂ θ₁ θ₂ B s x₀ t (k₂ t) *
            A.generalizedMutualCoherence *
            supErrorL1 B s
              (fun xStar ↦ elistaMidSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t))) := by
  rfl

private lemma preAct_apply_of_eq_zero [Fintype m] (A : Matrix m n ℝ) (W : Matrix n m ℝ)
    (α : ℝ) {x z xStar : n → ℝ} {i : n} (hxi : x i = 0) :
    (x - (α • W).mulVec (A.mulVec z - noiselessObservation A xStar)) i =
      -(α * ((W * A).mulVec (z - xStar) i)) := by
  rw [Pi.sub_apply, hxi, zero_sub, noiselessObservation_def, ← Matrix.mulVec_sub,
    Matrix.smul_mulVec, Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul]

private lemma abs_sub_mulVec_le_generalizedMutualCoherence [Fintype m] {A : Matrix m n ℝ}
    {W : Matrix n m ℝ} (hW : W ∈ A.optimalCoherenceWeights) (v : n → ℝ) (i : n) :
    |v i - (W * A).mulVec v i| ≤ A.generalizedMutualCoherence * ∑ j : n, |v j| := by
  classical
  have hbound := Matrix.abs_sub_smul_mulVec_apply_le hW.1 (le_of_eq hW.2) 1 v i
  simp only [sub_self, abs_zero, zero_mul, zero_add, abs_one, one_mul] at hbound
  exact le_trans hbound (mul_le_mul_of_nonneg_left
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _)
    (Matrix.generalizedMutualCoherence_nonneg A))

private lemma abs_preAct_apply_le_of_eq_zero [Fintype m] {A : Matrix m n ℝ} {W : Matrix n m ℝ}
    (hW : W ∈ A.optimalCoherenceWeights) {α E : ℝ} (hα : 0 ≤ α)
    {x z xStar : n → ℝ} {i : n} (hxi : x i = 0) (hzi : z i = 0) (hxs0 : xStar i = 0)
    (hE : ∑ j : n, |z j - xStar j| ≤ E) :
    |(x - (α • W).mulVec (A.mulVec z - noiselessObservation A xStar)) i| ≤
      α * A.generalizedMutualCoherence * E := by
  have hpre := preAct_apply_of_eq_zero A W α (z := z) (xStar := xStar) hxi
  have hbound := abs_sub_mulVec_le_generalizedMutualCoherence hW (z - xStar) i
  have hmul_eq : |(W * A).mulVec (z - xStar) i| =
      |(z - xStar) i - (W * A).mulVec (z - xStar) i| := by
    simp [Pi.sub_apply, hzi, hxs0]
  rw [hmul_eq.symm] at hbound
  have hμ_nonneg : 0 ≤ A.generalizedMutualCoherence := Matrix.generalizedMutualCoherence_nonneg A
  rw [hpre, abs_neg, abs_mul, abs_of_nonneg hα]
  calc
    α * |(W * A).mulVec (z - xStar) i|
      ≤ α * (A.generalizedMutualCoherence * ∑ j : n, |(z - xStar) j|) :=
        mul_le_mul_of_nonneg_left hbound hα
    _ ≤ α * (A.generalizedMutualCoherence * E) := by
        have hsum_eq : ∑ j : n, |(z - xStar) j| = ∑ j : n, |z j - xStar j| := rfl
        rw [hsum_eq]; gcongr
    _ = α * A.generalizedMutualCoherence * E := by ring

/-- If at layer `t` every $x^* \in \mathcal{X}(B, s)$ has at most `k₁` false positives in the
current iterate `elistaSeq ... t` and `k₁ ≤ k`, then `glistaHalfStepScaling ... t k ≤ 1`. -/
lemma glistaHalfStepScaling_le_one_of_fp_le [Fintype m] {A : Matrix m n ℝ}
    {W : ℕ → Matrix n m ℝ} {t : ℕ} (hW : W t ∈ A.optimalCoherenceWeights)
    {α₁ α₂ θ₁ θ₂ : ℕ → ℝ} (hα₁ : 0 ≤ α₁ t)
    {B : ℝ} {s k₁ k : ℕ} (hk : k₁ ≤ k) {x₀ : n → ℝ}
    (hbdd : ∃ M : ℝ, ∀ xStar ∈ boundedSparseSet B s,
      ∑ j : n, |elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t j - xStar j| ≤ M)
    (hfp : ∀ xStar ∈ boundedSparseSet B s,
      falsePositiveCard (elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t) xStar ≤
        k₁) :
    glistaHalfStepScaling A W α₁ α₂ θ₁ θ₂ B s x₀ t k ≤ 1 := by
  classical
  rw [glistaHalfStepScaling_def]
  refine glistaScalingFactor_le hα₁ zero_le_one fun xStar hxStar ↦ ?_
  let x : n → ℝ := elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t
  let E : ℝ := supErrorL1 B s
    (fun z ↦ elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A z) x₀ t)
  let τ : ℝ := 1 * (α₁ t * A.generalizedMutualCoherence * E)
  have hτ_nonneg : 0 ≤ τ := by
    have : 0 ≤ E := supErrorL1_nonneg B s _
    have := Matrix.generalizedMutualCoherence_nonneg A
    dsimp [τ]; positivity
  have hx_le_E : ∑ j : n, |x j - xStar j| ≤ E := l1Norm_sub_le_supErrorL1 hbdd hxStar
  refine offSupportOrderStat_le_of_card_le hτ_nonneg ?_
  have hsub : (Finset.univ.filter fun i : n ↦
      xStar i = 0 ∧ τ < |elistaMidPreAct A W α₁ α₂ θ₁ θ₂ x₀ t xStar i|) ⊆
      Finset.univ.filter fun i : n ↦ x i ≠ 0 ∧ xStar i = 0 := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨hxs0, hgt⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, hxs0⟩
    intro hxi0
    have hle := abs_preAct_apply_le_of_eq_zero hW hα₁ hxi0 hxi0 hxs0 hx_le_E
    rw [← elistaMidPreAct_def] at hle
    exact not_lt_of_ge (by simpa [τ] using hle) hgt
  calc
    (Finset.univ.filter fun i : n ↦
        xStar i = 0 ∧ τ < |elistaMidPreAct A W α₁ α₂ θ₁ θ₂ x₀ t xStar i|).card
      ≤ (Finset.univ.filter fun i : n ↦ x i ≠ 0 ∧ xStar i = 0).card := Finset.card_le_card hsub
    _ = falsePositiveCard x xStar := by rw [falsePositiveCard_def]
    _ ≤ k₁ := hfp xStar hxStar
    _ ≤ k := hk

/-- If at layer `t` every $x^* \in \mathcal{X}(B, s)$ has
`falsePositiveCard (elistaSeq ... t) xStar + falsePositiveCard (elistaMidSeq ... t) xStar ≤ k`,
then `glistaFullStepScaling ... t k ≤ 1`. -/
lemma glistaFullStepScaling_le_one_of_fp_le [Fintype m] {A : Matrix m n ℝ}
    {W : ℕ → Matrix n m ℝ} {t : ℕ} (hW : W t ∈ A.optimalCoherenceWeights)
    {α₁ α₂ θ₁ θ₂ : ℕ → ℝ} (hα₂ : 0 ≤ α₂ t)
    {B : ℝ} {s k : ℕ} {x₀ : n → ℝ}
    (hbdd : ∃ M : ℝ, ∀ xStar ∈ boundedSparseSet B s,
      ∑ j : n, |elistaMidSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t j - xStar j| ≤ M)
    (hfp : ∀ xStar ∈ boundedSparseSet B s,
      falsePositiveCard (elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t) xStar +
        falsePositiveCard (elistaMidSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t) xStar ≤
          k) :
    glistaFullStepScaling A W α₁ α₂ θ₁ θ₂ B s x₀ t k ≤ 1 := by
  classical
  rw [glistaFullStepScaling_def]
  refine glistaScalingFactor_le hα₂ zero_le_one fun xStar hxStar ↦ ?_
  let x : n → ℝ := elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t
  let xMid : n → ℝ := elistaMidSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t
  let E : ℝ := supErrorL1 B s
    (fun z ↦ elistaMidSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A z) x₀ t)
  let τ : ℝ := 1 * (α₂ t * A.generalizedMutualCoherence * E)
  have hτ_nonneg : 0 ≤ τ := by
    have := supErrorL1_nonneg B s
      (fun z ↦ elistaMidSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A z) x₀ t)
    have := Matrix.generalizedMutualCoherence_nonneg A
    dsimp [τ]; positivity
  have hxMid_le_E : ∑ j : n, |xMid j - xStar j| ≤ E := l1Norm_sub_le_supErrorL1 hbdd hxStar
  refine offSupportOrderStat_le_of_card_le hτ_nonneg ?_
  let F₁ : Finset n := Finset.univ.filter fun i : n ↦ x i ≠ 0 ∧ xStar i = 0
  let F₂ : Finset n := Finset.univ.filter fun i : n ↦ xMid i ≠ 0 ∧ xStar i = 0
  have hsub : (Finset.univ.filter fun i : n ↦
      xStar i = 0 ∧ τ < |elistaFullPreAct A W α₁ α₂ θ₁ θ₂ x₀ t xStar i|) ⊆ F₁ ∪ F₂ := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨hxs0, hgt⟩
    by_cases hxi0 : x i = 0
    · by_cases hxMidi0 : xMid i = 0
      · exfalso
        have hle := abs_preAct_apply_le_of_eq_zero hW hα₂ hxi0 hxMidi0 hxs0 hxMid_le_E
        rw [← elistaFullPreAct_def] at hle
        exact not_lt_of_ge (by simpa [τ] using hle) hgt
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxMidi0, hxs0⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi0, hxs0⟩)
  calc
    (Finset.univ.filter fun i : n ↦
        xStar i = 0 ∧ τ < |elistaFullPreAct A W α₁ α₂ θ₁ θ₂ x₀ t xStar i|).card
      ≤ (F₁ ∪ F₂).card := Finset.card_le_card hsub
    _ ≤ F₁.card + F₂.card := Finset.card_union_le F₁ F₂
    _ = falsePositiveCard x xStar + falsePositiveCard xMid xStar := by
        rw [falsePositiveCard_def, falsePositiveCard_def]
    _ ≤ k := hfp xStar hxStar

/-- Upper bound on the full-step threshold `α₂ t * glistaFullStepScaling ... * μ * E_mid` using
only false-positive control on the current iterate `elistaSeq ... t`. -/
lemma elistaFullStep_threshold_le_of_fp_le [Fintype m] {A : Matrix m n ℝ}
    {W : ℕ → Matrix n m ℝ} {t : ℕ} (hW : W t ∈ A.optimalCoherenceWeights)
    {α₁ α₂ θ₁ θ₂ : ℕ → ℝ} (hα₁ : 0 ≤ α₁ t) (hα₂ : 0 ≤ α₂ t) (hθ₁ : 0 ≤ θ₁ t)
    {B : ℝ} {s k : ℕ} {x₀ : n → ℝ}
    (hbdd_x : ∃ M : ℝ, ∀ xStar ∈ boundedSparseSet B s,
      ∑ j : n, |elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t j - xStar j| ≤ M)
    (hbdd_mid : ∃ M : ℝ, ∀ xStar ∈ boundedSparseSet B s,
      ∑ j : n, |elistaMidSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t j - xStar j| ≤ M)
    (hfp : ∀ xStar ∈ boundedSparseSet B s,
      falsePositiveCard
        (elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t) xStar ≤ k) :
    α₂ t * glistaFullStepScaling A W α₁ α₂ θ₁ θ₂ B s x₀ t k *
      A.generalizedMutualCoherence *
      supErrorL1 B s
        (fun xStar ↦ elistaMidSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t) ≤
      α₂ t * A.generalizedMutualCoherence *
        (α₁ t * supErrorL1 B s
            (fun xStar ↦ elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t) +
          supErrorL1 B s
            (fun xStar ↦ elistaMidSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t)) := by
  classical
  let E_x : ℝ := supErrorL1 B s
    (fun z ↦ elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A z) x₀ t)
  let E_mid : ℝ := supErrorL1 B s
    (fun z ↦ elistaMidSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A z) x₀ t)
  let μ : ℝ := A.generalizedMutualCoherence
  let τ : ℝ := α₂ t * μ * (α₁ t * E_x + E_mid)
  have hEx_nonneg : 0 ≤ E_x := supErrorL1_nonneg B s _
  have hEmid_nonneg : 0 ≤ E_mid := supErrorL1_nonneg B s _
  have hμ_nonneg : 0 ≤ μ := Matrix.generalizedMutualCoherence_nonneg A
  have hτ_nonneg : 0 ≤ τ := by dsimp [τ]; positivity
  rw [glistaFullStepScaling_def]
  refine mul_glistaScalingFactor_le hα₂ hτ_nonneg fun xStar hxStar ↦ ?_
  let x : n → ℝ := elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t
  let xMid : n → ℝ := elistaMidSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t
  have hx_le_Ex : ∑ j : n, |x j - xStar j| ≤ E_x := l1Norm_sub_le_supErrorL1 hbdd_x hxStar
  have hxMid_le_Emid : ∑ j : n, |xMid j - xStar j| ≤ E_mid :=
    l1Norm_sub_le_supErrorL1 hbdd_mid hxStar
  refine offSupportOrderStat_le_of_card_le hτ_nonneg ?_
  have hsub : (Finset.univ.filter fun i : n ↦
      xStar i = 0 ∧ τ < |elistaFullPreAct A W α₁ α₂ θ₁ θ₂ x₀ t xStar i|) ⊆
      Finset.univ.filter fun i : n ↦ x i ≠ 0 ∧ xStar i = 0 := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨hxs0, hgt⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, hxs0⟩
    intro hxi0
    have hmidPre_le := abs_preAct_apply_le_of_eq_zero hW hα₁ hxi0 hxi0 hxs0 hx_le_Ex
    rw [← elistaMidPreAct_def] at hmidPre_le
    have hxMid_abs : |xMid i| ≤ α₁ t * μ * E_x := by
      have hmid_eq : xMid i =
          scalarSoftThreshold (θ₁ t) (elistaMidPreAct A W α₁ α₂ θ₁ θ₂ x₀ t xStar) i :=
        congrFun (elistaMidSeq_eq_softThreshold_preAct A W α₁ α₂ θ₁ θ₂ x₀ t xStar) i
      exact le_trans (hmid_eq ▸ abs_scalarSoftThreshold_apply_le_abs hθ₁ _ i) hmidPre_le
    have hfullPre : elistaFullPreAct A W α₁ α₂ θ₁ θ₂ x₀ t xStar i =
        -(α₂ t * ((W t * A).mulVec (xMid - xStar) i)) := by
      rw [elistaFullPreAct_def]
      exact preAct_apply_of_eq_zero A (W t) (α₂ t) hxi0
    have hbound_mid := abs_sub_mulVec_le_generalizedMutualCoherence hW (xMid - xStar) i
    have hdecomp : (W t * A).mulVec (xMid - xStar) i =
        xMid i - ((xMid - xStar) i - (W t * A).mulVec (xMid - xStar) i) := by
      simp [Pi.sub_apply, hxs0]
    have hmul_mid_abs : |(W t * A).mulVec (xMid - xStar) i| ≤ α₁ t * μ * E_x + μ * E_mid := by
      calc
        |(W t * A).mulVec (xMid - xStar) i|
          ≤ |xMid i| + |(xMid - xStar) i - (W t * A).mulVec (xMid - xStar) i| := by
            conv_lhs => rw [hdecomp]
            exact abs_sub _ _
        _ ≤ α₁ t * μ * E_x + μ * ∑ j : n, |(xMid - xStar) j| := add_le_add hxMid_abs hbound_mid
        _ ≤ α₁ t * μ * E_x + μ * E_mid := by
            have hsum_eq : ∑ j : n, |(xMid - xStar) j| = ∑ j : n, |xMid j - xStar j| := rfl
            rw [hsum_eq]; gcongr
    have hle_τ : |elistaFullPreAct A W α₁ α₂ θ₁ θ₂ x₀ t xStar i| ≤ τ := by
      rw [hfullPre, abs_neg, abs_mul, abs_of_nonneg hα₂]
      calc
        α₂ t * |(W t * A).mulVec (xMid - xStar) i|
          ≤ α₂ t * (α₁ t * μ * E_x + μ * E_mid) := mul_le_mul_of_nonneg_left hmul_mid_abs hα₂
        _ = τ := by dsimp [τ]; ring
    exact not_lt_of_ge hle_τ hgt
  calc
    (Finset.univ.filter fun i : n ↦
        xStar i = 0 ∧ τ < |elistaFullPreAct A W α₁ α₂ θ₁ θ₂ x₀ t xStar i|).card
      ≤ (Finset.univ.filter fun i : n ↦ x i ≠ 0 ∧ xStar i = 0).card := Finset.card_le_card hsub
    _ = falsePositiveCard x xStar := by rw [falsePositiveCard_def]
    _ ≤ k := hfp xStar hxStar

private lemma sum_abs_mulVec_le (M : Matrix n n ℝ) (v : n → ℝ) :
    ∑ i : n, |M.mulVec v i| ≤ (∑ i : n, ∑ j : n, |M i j|) * ∑ j : n, |v j| := by
  calc
    ∑ i : n, |M.mulVec v i|
      ≤ ∑ i : n, (∑ j : n, |M i j|) * ∑ j : n, |v j| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        calc
          |M.mulVec v i| = |∑ j : n, M i j * v j| := rfl
          _ ≤ ∑ j : n, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : n, |M i j| * |v j| := by simp_rw [abs_mul]
          _ ≤ ∑ j : n, (∑ k : n, |M i k|) * |v j| := by
              refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              exact Finset.single_le_sum (f := fun k ↦ |M i k|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
          _ = (∑ k : n, |M i k|) * ∑ j : n, |v j| := (Finset.mul_sum _ _ _).symm
    _ = (∑ i : n, ∑ j : n, |M i j|) * ∑ j : n, |v j| := (Finset.sum_mul _ _ _).symm

private lemma exists_bound_offSupportOrderStat_preAct [Fintype m] (A : Matrix m n ℝ)
    (W : Matrix n m ℝ) (α : ℝ) {B : ℝ} (hB : 0 ≤ B) {s k : ℕ}
    {est₁ est₂ : (n → ℝ) → n → ℝ}
    (hbdd₁ : ∃ M : ℝ, ∀ xStar ∈ boundedSparseSet B s, ∑ j : n, |est₁ xStar j - xStar j| ≤ M)
    (hbdd₂ : ∃ M : ℝ, ∀ xStar ∈ boundedSparseSet B s, ∑ j : n, |est₂ xStar j - xStar j| ≤ M) :
    ∃ U : ℝ, ∀ xStar ∈ boundedSparseSet B s,
      offSupportOrderStat
        (est₁ xStar - (α • W).mulVec (A.mulVec (est₂ xStar) - noiselessObservation A xStar))
        xStar k ≤ U := by
  rcases hbdd₁ with ⟨M₁, hM₁⟩
  rcases hbdd₂ with ⟨M₂, hM₂⟩
  let M : Matrix n n ℝ := (α • W) * A
  let C : ℝ := ∑ i : n, ∑ j : n, |M i j|
  have hC_nonneg : 0 ≤ C :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨M₁ + (s : ℝ) * B + C * M₂, fun xStar hxStar ↦ ?_⟩
  have hrew : (α • W).mulVec (A.mulVec (est₂ xStar) - noiselessObservation A xStar) =
      M.mulVec (est₂ xStar - xStar) := by
    rw [noiselessObservation_def, ← Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  rw [hrew]
  have h1 : ∑ i : n, |est₁ xStar i| ≤ M₁ + (s : ℝ) * B := by
    calc
      ∑ i : n, |est₁ xStar i|
        = ∑ i : n, |(est₁ xStar i - xStar i) + xStar i| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring_nf
      _ ≤ ∑ i : n, (|est₁ xStar i - xStar i| + |xStar i|) :=
          Finset.sum_le_sum fun i _ ↦ abs_add_le _ _
      _ = (∑ i : n, |est₁ xStar i - xStar i|) + ∑ i : n, |xStar i| := Finset.sum_add_distrib
      _ ≤ M₁ + (s : ℝ) * B :=
          add_le_add (hM₁ xStar hxStar) (l1Norm_le_of_mem_boundedSparseSet hB hxStar)
  have h2 : ∑ i : n, |M.mulVec (est₂ xStar - xStar) i| ≤ C * M₂ := by
    calc
      ∑ i : n, |M.mulVec (est₂ xStar - xStar) i|
        ≤ C * ∑ j : n, |(est₂ xStar - xStar) j| := sum_abs_mulVec_le M (est₂ xStar - xStar)
      _ ≤ C * M₂ := mul_le_mul_of_nonneg_left (hM₂ xStar hxStar) hC_nonneg
  calc
    offSupportOrderStat (est₁ xStar - M.mulVec (est₂ xStar - xStar)) xStar k
      ≤ ∑ i : n, |(est₁ xStar - M.mulVec (est₂ xStar - xStar)) i| :=
        offSupportOrderStat_le_sum_abs _ xStar k
    _ ≤ ∑ i : n, (|est₁ xStar i| + |M.mulVec (est₂ xStar - xStar) i|) :=
        Finset.sum_le_sum fun i _ ↦ abs_sub _ _
    _ = (∑ i : n, |est₁ xStar i|) + ∑ i : n, |M.mulVec (est₂ xStar - xStar) i| :=
        Finset.sum_add_distrib
    _ ≤ M₁ + (s : ℝ) * B + C * M₂ := add_le_add h1 h2

/-- Uniform upper bound on `offSupportOrderStat (elistaMidPreAct ... xStar) xStar k` over
`boundedSparseSet B s` from a uniform $\ell_1$ error bound on `elistaSeq ... t`. -/
lemma exists_bound_offSupportOrderStat_elistaMidPreAct [Fintype m] {A : Matrix m n ℝ}
    {W : ℕ → Matrix n m ℝ} {α₁ α₂ θ₁ θ₂ : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) {s k : ℕ}
    {x₀ : n → ℝ} {t : ℕ}
    (hbdd_x : ∃ M : ℝ, ∀ xStar ∈ boundedSparseSet B s,
      ∑ j : n, |elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t j - xStar j| ≤ M) :
    ∃ U : ℝ, ∀ xStar ∈ boundedSparseSet B s,
      offSupportOrderStat (elistaMidPreAct A W α₁ α₂ θ₁ θ₂ x₀ t xStar) xStar k ≤ U := by
  simpa only [elistaMidPreAct_def] using
    exists_bound_offSupportOrderStat_preAct A (W t) (α₁ t) hB (k := k) hbdd_x hbdd_x

/-- Uniform upper bound on `offSupportOrderStat (elistaFullPreAct ... xStar) xStar k` over
`boundedSparseSet B s` from uniform $\ell_1$ error bounds on `elistaSeq ... t` and
`elistaMidSeq ... t`. -/
lemma exists_bound_offSupportOrderStat_elistaFullPreAct [Fintype m] {A : Matrix m n ℝ}
    {W : ℕ → Matrix n m ℝ} {α₁ α₂ θ₁ θ₂ : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) {s k : ℕ}
    {x₀ : n → ℝ} {t : ℕ}
    (hbdd_x : ∃ M : ℝ, ∀ xStar ∈ boundedSparseSet B s,
      ∑ j : n, |elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t j - xStar j| ≤ M)
    (hbdd_mid : ∃ M : ℝ, ∀ xStar ∈ boundedSparseSet B s,
      ∑ j : n, |elistaMidSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A xStar) x₀ t j - xStar j| ≤ M) :
    ∃ U : ℝ, ∀ xStar ∈ boundedSparseSet B s,
      offSupportOrderStat (elistaFullPreAct A W α₁ α₂ θ₁ θ₂ x₀ t xStar) xStar k ≤ U := by
  simpa only [elistaFullPreAct_def] using
    exists_bound_offSupportOrderStat_preAct A (W t) (α₂ t) hB (k := k) hbdd_x hbdd_mid

private def elistaScheduleThresholds [Fintype m] (A : Matrix m n ℝ) (W : Matrix n m ℝ)
    (α₁ α₂ : ℝ) (k₁ k₂ : ℕ) (B : ℝ) (s : ℕ) (x : (n → ℝ) → n → ℝ) : ℝ × ℝ :=
  let midPre : (n → ℝ) → n → ℝ :=
    fun z ↦ x z - (α₁ • W).mulVec (A.mulVec (x z) - noiselessObservation A z)
  let t₁ : ℝ :=
    α₁ * glistaScalingFactor A B s k₁ α₁ x midPre *
      A.generalizedMutualCoherence * supErrorL1 B s x
  let xMid : (n → ℝ) → n → ℝ :=
    fun z ↦ elistaMidStep A W α₁ t₁ (noiselessObservation A z) (x z)
  let fullPre : (n → ℝ) → n → ℝ :=
    fun z ↦ x z - (α₂ • W).mulVec (A.mulVec (xMid z) - noiselessObservation A z)
  let t₂ : ℝ :=
    α₂ * glistaScalingFactor A B s k₂ α₂ xMid fullPre *
      A.generalizedMutualCoherence * supErrorL1 B s xMid
  (t₁, t₂)

private def elistaScheduleState [Fintype m] (A : Matrix m n ℝ) (W : ℕ → Matrix n m ℝ)
    (α₁ α₂ : ℕ → ℝ) (k₁ k₂ : ℕ → ℕ) (B : ℝ) (s : ℕ) (x₀ : n → ℝ) :
    ℕ → ((n → ℝ) → n → ℝ) × ℝ × ℝ
  | 0 =>
      let x : (n → ℝ) → n → ℝ := fun _ ↦ x₀
      let th := elistaScheduleThresholds A (W 0) (α₁ 0) (α₂ 0) (k₁ 0) (k₂ 0) B s x
      (x, th.1, th.2)
  | t + 1 =>
      let prev := elistaScheduleState A W α₁ α₂ k₁ k₂ B s x₀ t
      let x : (n → ℝ) → n → ℝ :=
        fun z ↦ elistaStep A (W t) (α₁ t) (α₂ t) prev.2.1 prev.2.2
          (noiselessObservation A z) (prev.1 z)
      let th := elistaScheduleThresholds A (W (t + 1)) (α₁ (t + 1)) (α₂ (t + 1))
        (k₁ (t + 1)) (k₂ (t + 1)) B s x
      (x, th.1, th.2)

/-- Constructive existence of the recursive ELISTA threshold schedule
`IsElistaThresholdSchedule` for any valid false-positive budget sequences `k₁, k₂`. -/
theorem exists_elistaThresholdSchedule [Fintype m] (A : Matrix m n ℝ)
    (W : ℕ → Matrix n m ℝ) (α₁ α₂ : ℕ → ℝ) (k₁ k₂ : ℕ → ℕ)
    (B : ℝ) (s : ℕ) (x₀ : n → ℝ)
    (hk : ∀ t : ℕ, 0 < k₁ t ∧ k₁ t < s ∧ 0 < k₂ t ∧ k₂ t < s) :
    ∃ θ₁ θ₂ : ℕ → ℝ, IsElistaThresholdSchedule A W α₁ α₂ θ₁ θ₂ k₁ k₂ B s x₀ := by
  let state := elistaScheduleState A W α₁ α₂ k₁ k₂ B s x₀
  let θ₁ : ℕ → ℝ := fun t ↦ (state t).2.1
  let θ₂ : ℕ → ℝ := fun t ↦ (state t).2.2
  have hseq : ∀ t : ℕ,
      (fun z ↦ elistaSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A z) x₀ t) = (state t).1 := by
    intro t
    induction t with
    | zero =>
        funext z
        rw [elistaSeq_zero]
        rfl
    | succ t ih =>
        funext z
        rw [elistaSeq_succ, congrFun ih z]
        rfl
  have hpair : ∀ t : ℕ,
      (θ₁ t, θ₂ t) = elistaScheduleThresholds A (W t) (α₁ t) (α₂ t) (k₁ t) (k₂ t) B s
        (state t).1 := by
    intro t
    cases t <;> rfl
  refine ⟨θ₁, θ₂, hk, fun t ↦ ?_⟩
  have ht₁ : θ₁ t = (elistaScheduleThresholds A (W t) (α₁ t) (α₂ t) (k₁ t) (k₂ t) B s
      (state t).1).1 := congrArg Prod.fst (hpair t)
  have ht₂ : θ₂ t = (elistaScheduleThresholds A (W t) (α₁ t) (α₂ t) (k₁ t) (k₂ t) B s
      (state t).1).2 := congrArg Prod.snd (hpair t)
  dsimp only [elistaScheduleThresholds] at ht₁ ht₂
  have hmidPre : elistaMidPreAct A W α₁ α₂ θ₁ θ₂ x₀ t =
      fun z ↦ (state t).1 z -
        (α₁ t • W t).mulVec (A.mulVec ((state t).1 z) - noiselessObservation A z) := by
    funext z
    rw [elistaMidPreAct_def, congrFun (hseq t) z]
  have hmidSeq :
      (fun z ↦ elistaMidSeq A W α₁ α₂ θ₁ θ₂ (noiselessObservation A z) x₀ t) =
      fun z ↦ elistaMidStep A (W t) (α₁ t) (θ₁ t) (noiselessObservation A z) ((state t).1 z) := by
    funext z
    rw [elistaMidSeq_def, congrFun (hseq t) z]
  have hfullPre : elistaFullPreAct A W α₁ α₂ θ₁ θ₂ x₀ t =
      fun z ↦ (state t).1 z -
        (α₂ t • W t).mulVec (A.mulVec
          (elistaMidStep A (W t) (α₁ t) (θ₁ t) (noiselessObservation A z) ((state t).1 z)) -
          noiselessObservation A z) := by
    funext z
    rw [elistaFullPreAct_def, congrFun (hseq t) z, congrFun hmidSeq z]
  constructor
  · rw [glistaHalfStepScaling_def, hseq t, hmidPre]
    exact ht₁
  · rw [glistaFullStepScaling_def, hmidSeq, hfullPre]
    rw [← ht₁] at ht₂
    exact ht₂

end ThresholdSchedule

end Papers.arxiv_2106_11970
