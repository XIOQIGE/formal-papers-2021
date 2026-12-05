module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Curien,
   "Yet another proof of the strong law of large numbers", arXiv:2109.04315v1,
   https://arxiv.org/abs/2109.04315v1 (2021-09-09). Original paper copyright (c) 2021
   Nicolas Curien, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Papers.arxiv_2109_04315.Defs

import Mathlib.Probability.IdentDistribIndep

/-!
# Time-Space Reversal Duality for Random Walks

Step 2 ("Duality") of Nicolas Curien's *Yet another proof of the strong law of large numbers*
(`arXiv:2109.04315v1`): for a sequence `Y` of independent and identically distributed real-valued
increments, reversing the first `n` increments preserves the joint law, hence the reversed partial
differences `(S_n - S_{n - k})_{0 ≤ k ≤ n}` have the same joint distribution as `(S_k)_{0 ≤ k ≤ n}`.
Evaluating on the nonpositive orthant identifies the tail probability `μ {ω | n < T(ω)}` of the
positive-axis hitting time `T = posHittingTime (walkSum Y)` with the weak descending record
probability `μ {ω | IsWeakDescRecord (walkSum Y) n ω}`. Summing over `n : ℕ` yields the Lebesgue
expectation identity `∫⁻ T ∂μ = ∫⁻ weakDescRecordCount ∂μ`, from which `∫⁻ T ∂μ ≠ ⊤` implies that
the random walk `walkSum Y` is almost surely bounded from below.

## Main declarations

- `Papers.arxiv_2109_04315.identDistrib_rev_increments`
- `Papers.arxiv_2109_04315.identDistrib_rev_walkSum`
- `Papers.arxiv_2109_04315.measure_lt_posHittingTime_eq_isWeakDescRecord`
- `Papers.arxiv_2109_04315.measureReal_lt_posHittingTime_eq_isWeakDescRecord`
- `Papers.arxiv_2109_04315.lintegral_posHittingTime_eq_lintegral_weakDescRecordCount`
- `Papers.arxiv_2109_04315.ae_bddBelow_walkSum_of_lintegral_posHittingTime_ne_top`

## Source correspondence

`LLN.tex` (`arXiv:2109.04315v1`), Step 2 ("Duality", Figure 1):
- Equality in law `(S_n - S_n, S_n - S_{n - 1}, …, S_n - S_0) = (S_0, S_1, …, S_n)`:
  `identDistrib_rev_increments`, `identDistrib_rev_walkSum`.
- Identity `ℙ(T > n) = ℙ(n is a weak descending record time)`:
  `measure_lt_posHittingTime_eq_isWeakDescRecord`,
  `measureReal_lt_posHittingTime_eq_isWeakDescRecord`.
- Identity `𝔼[T] = 𝔼[# weak descending record times]` and almost-sure lower boundedness when
  `𝔼[T] < ∞`: `lintegral_posHittingTime_eq_lintegral_weakDescRecordCount`,
  `ae_bddBelow_walkSum_of_lintegral_posHittingTime_ne_top`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory PaperLib.Probability
open scoped ENNReal

namespace Papers.arxiv_2109_04315

private def prefixSumMap (n : ℕ) (y : Fin n → ℝ) (k : Fin (n + 1)) : ℝ :=
  ∑ i : Fin n with i.1 < k.1, y i

private lemma measurable_prefixSumMap (n : ℕ) : Measurable (prefixSumMap n) :=
  measurable_pi_iff.mpr fun k ↦
    (Finset.univ.filter fun i : Fin n ↦ i.1 < k.1).measurable_fun_sum fun i _ ↦
      measurable_pi_apply i

private lemma prefixSumMap_increments {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (k : Fin (n + 1)) :
    prefixSumMap n (fun i : Fin n ↦ Y i.1 ω) k = walkSum Y k.1 ω := by
  rw [prefixSumMap, walkSum_def]
  refine Finset.sum_bij (fun i _ ↦ i.1) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  · intro i₁ _ i₂ _ h
    exact Fin.ext h
  · intro j hj
    have hj_lt : j < k.1 := Finset.mem_range.mp hj
    exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_lt⟩, rfl⟩
  · intro _ _
    rfl

private lemma prefixSumMap_rev_increments {Ω : Type*} (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (k : Fin (n + 1)) :
    prefixSumMap n (fun i : Fin n ↦ Y (n - 1 - i.1) ω) k =
      walkSum Y n ω - walkSum Y (n - k.1) ω := by
  have hsum : walkSum Y n ω =
      walkSum Y (n - k.1) ω + walkSum (fun j ↦ Y (n - k.1 + j)) k.1 ω := by
    have hn : n - k.1 + k.1 = n := by omega
    simpa only [hn] using walkSum_add Y (n - k.1) k.1 ω
  have hsub : walkSum Y n ω - walkSum Y (n - k.1) ω =
      ∑ j ∈ Finset.range k.1, Y (n - k.1 + j) ω := by
    rw [hsum, add_sub_cancel_left, walkSum_def]
  rw [prefixSumMap, hsub]
  refine Finset.sum_bij (fun i _ ↦ k.1 - 1 - i.1) ?_ ?_ ?_ ?_
  · intro i hi
    have hi_lt : i.1 < k.1 := (Finset.mem_filter.mp hi).2
    exact Finset.mem_range.mpr (by omega)
  · intro i₁ hi₁ i₂ hi₂ h
    have h₁ : i₁.1 < k.1 := (Finset.mem_filter.mp hi₁).2
    have h₂ : i₂.1 < k.1 := (Finset.mem_filter.mp hi₂).2
    exact Fin.ext (by omega)
  · intro j hj
    have hj_lt : j < k.1 := Finset.mem_range.mp hj
    refine ⟨⟨k.1 - 1 - j, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
    dsimp only
    omega
  · intro i hi
    have hi_lt : i.1 < k.1 := (Finset.mem_filter.mp hi).2
    exact congrArg (Y · ω) (by omega)

/-- Reversing the order of the first `n` increments `(Y_{n - 1}, …, Y_0)` of an independent and
identically distributed sequence `Y` preserves the joint distribution of `(Y_0, …, Y_{n - 1})`. -/
theorem identDistrib_rev_increments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hindep : iIndepFun Y μ)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (n : ℕ) :
    IdentDistrib (fun ω (i : Fin n) ↦ Y (n - 1 - i.1) ω)
      (fun ω (i : Fin n) ↦ Y i.1 ω) μ μ := by
  refine IdentDistrib.pi (fun i ↦ (hident (n - 1 - i.1)).trans (hident i.1).symm) ?_ ?_
  · refine hindep.precomp (g := fun i : Fin n ↦ n - 1 - i.1) fun i j hij ↦ ?_
    dsimp only at hij
    exact Fin.ext (by omega)
  · exact hindep.precomp Fin.val_injective

/-- Time-space reversal duality of finite-horizon random walks: for an independent and identically
distributed increment sequence `Y`, the vector `(S_n - S_{n - k})_{0 ≤ k ≤ n}` of reversed partial
sums has the same joint distribution as `(S_k)_{0 ≤ k ≤ n}`. -/
theorem identDistrib_rev_walkSum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hindep : iIndepFun Y μ)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (n : ℕ) :
    IdentDistrib (fun ω (k : Fin (n + 1)) ↦ walkSum Y n ω - walkSum Y (n - k.1) ω)
      (fun ω (k : Fin (n + 1)) ↦ walkSum Y k.1 ω) μ μ := by
  have hcomp := (identDistrib_rev_increments hindep hident n).comp (measurable_prefixSumMap n)
  have hfst : prefixSumMap n ∘ (fun ω (i : Fin n) ↦ Y (n - 1 - i.1) ω) =
      fun ω (k : Fin (n + 1)) ↦ walkSum Y n ω - walkSum Y (n - k.1) ω := by
    ext ω k
    exact prefixSumMap_rev_increments Y n ω k
  have hsnd : prefixSumMap n ∘ (fun ω (i : Fin n) ↦ Y i.1 ω) =
      fun ω (k : Fin (n + 1)) ↦ walkSum Y k.1 ω := by
    ext ω k
    exact prefixSumMap_increments Y n ω k
  simpa only [hfst, hsnd] using hcomp

/-- For an independent and identically distributed increment sequence `Y` and every `n : ℕ`, the
event `(n : WithTop ℕ) < posHittingTime (walkSum Y) ω` has the same `μ`-measure as the weak
descending record event `IsWeakDescRecord (walkSum Y) n ω`. -/
theorem measure_lt_posHittingTime_eq_isWeakDescRecord {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : ℕ → Ω → ℝ} (hindep : iIndepFun Y μ)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (n : ℕ) :
    μ {ω | (n : WithTop ℕ) < posHittingTime (walkSum Y) ω} =
      μ {ω | IsWeakDescRecord (walkSum Y) n ω} := by
  let A : Set (Fin (n + 1) → ℝ) := {v | ∀ k : Fin (n + 1), v k ≤ 0}
  have hA : MeasurableSet A := by
    have hA_eq : A = ⋂ k : Fin (n + 1), {v | v k ≤ 0} := by
      ext v
      simp [A]
    rw [hA_eq]
    exact MeasurableSet.iInter fun k ↦ measurableSet_le (measurable_pi_apply k) measurable_const
  have hmem := (identDistrib_rev_walkSum hindep hident n).measure_mem_eq hA
  have hpre_hit : {ω | (fun k : Fin (n + 1) ↦ walkSum Y k.1 ω) ∈ A} =
      {ω | (n : WithTop ℕ) < posHittingTime (walkSum Y) ω} := by
    ext ω
    simp only [A, Set.mem_ofPred_eq, coe_lt_posHittingTime_iff]
    exact ⟨fun h k hk ↦ h ⟨k, Nat.lt_succ_of_le hk⟩, fun h k ↦ h k.1 (Nat.lt_succ_iff.mp k.2)⟩
  have hpre_rec :
      {ω | (fun k : Fin (n + 1) ↦ walkSum Y n ω - walkSum Y (n - k.1) ω) ∈ A} =
        {ω | IsWeakDescRecord (walkSum Y) n ω} := by
    ext ω
    simp only [A, Set.mem_ofPred_eq, sub_nonpos, isWeakDescRecord_def]
    refine ⟨fun h j hj ↦ ?_, fun h k ↦ h (n - k.1) (Nat.sub_le n k.1)⟩
    have hsub := h ⟨n - j, by omega⟩
    have hnj : n - (n - j) = j := by omega
    simpa only [hnj] using hsub
  rw [← hpre_hit, ← hpre_rec]
  exact hmem.symm

/-- Real-valued measure (`μ.real`) form of `measure_lt_posHittingTime_eq_isWeakDescRecord`. -/
theorem measureReal_lt_posHittingTime_eq_isWeakDescRecord {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : ℕ → Ω → ℝ} (hindep : iIndepFun Y μ)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (n : ℕ) :
    μ.real {ω | (n : WithTop ℕ) < posHittingTime (walkSum Y) ω} =
      μ.real {ω | IsWeakDescRecord (walkSum Y) n ω} := by
  simp only [measureReal_def, measure_lt_posHittingTime_eq_isWeakDescRecord hindep hident n]

private lemma measurable_walkSum_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) (k : ℕ) :
    Measurable (walkSum Y k) := by
  have heq : walkSum Y k = fun ω ↦ ∑ i ∈ Finset.range k, Y i ω :=
    funext fun ω ↦ walkSum_def Y k ω
  rw [heq]
  exact (Finset.range k).measurable_fun_sum fun i _ ↦ hY i

private lemma measurableSet_coe_lt_posHittingTime {Ω : Type*} [MeasurableSpace Ω]
    {S : ℕ → Ω → ℝ} (hS : ∀ k, Measurable (S k)) (n : ℕ) :
    MeasurableSet {ω | (n : WithTop ℕ) < posHittingTime S ω} := by
  have heq : {ω | (n : WithTop ℕ) < posHittingTime S ω} =
      ⋂ k ∈ Finset.range (n + 1), {ω | S k ω ≤ 0} := by
    ext ω
    simp [coe_lt_posHittingTime_iff]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun k _ ↦ measurableSet_le (hS k) measurable_const

private lemma withTop_toENNReal_eq_tsum (t : WithTop ℕ) :
    ENat.toENNReal t =
      (by classical exact ∑' n : ℕ, if (n : WithTop ℕ) < t then (1 : ℝ≥0∞) else 0) := by
  classical
  induction t using WithTop.recTopCoe with
  | top =>
    change (⊤ : ℝ≥0∞) = ∑' n : ℕ, if (n : WithTop ℕ) < ⊤ then (1 : ℝ≥0∞) else 0
    have htsum : (∑' n : ℕ, if (n : WithTop ℕ) < ⊤ then (1 : ℝ≥0∞) else 0) =
        ∑' _ : ℕ, (1 : ℝ≥0∞) :=
      tsum_congr fun n ↦ ite_eq_left (WithTop.coe_lt_top n)
    rw [htsum]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  | coe m =>
    change (m : ℝ≥0∞) = ∑' n : ℕ, if (n : WithTop ℕ) < (m : WithTop ℕ) then (1 : ℝ≥0∞) else 0
    rw [tsum_eq_sum (s := Finset.range m)]
    · have hsum : (∑ n ∈ Finset.range m,
          if (n : WithTop ℕ) < (m : WithTop ℕ) then (1 : ℝ≥0∞) else 0) =
          ∑ _ ∈ Finset.range m, (1 : ℝ≥0∞) := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        exact ite_eq_left (WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hn))
      rw [hsum]
      simp
    · intro n hn
      exact ite_eq_right fun hlt ↦ hn (Finset.mem_range.mpr (WithTop.coe_lt_coe.mp hlt))

/-- For an independent and identically distributed sequence `Y` of measurable increments, the
Lebesgue integral of the positive-axis hitting time `posHittingTime (walkSum Y)` equals the
Lebesgue integral of `weakDescRecordCount (walkSum Y)`. -/
theorem lintegral_posHittingTime_eq_lintegral_weakDescRecordCount {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : ℕ → Ω → ℝ} (hindep : iIndepFun Y μ)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hY : ∀ i, Measurable (Y i)) :
    ∫⁻ ω, ENat.toENNReal (posHittingTime (walkSum Y) ω) ∂μ =
      ∫⁻ ω, weakDescRecordCount (walkSum Y) ω ∂μ := by
  classical
  have hS : ∀ k, Measurable (walkSum Y k) := measurable_walkSum_of_measurable hY
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    if (n : WithTop ℕ) < posHittingTime (walkSum Y) ω then 1 else 0
  let g : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    if IsWeakDescRecord (walkSum Y) n ω then 1 else 0
  have hf_meas : ∀ n, Measurable (f n) := fun n ↦
    Measurable.ite (measurableSet_coe_lt_posHittingTime hS n) measurable_const measurable_const
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦
    Measurable.ite (measurableSet_isWeakDescRecord hS n) measurable_const measurable_const
  have hhit_eq : (fun ω ↦ ENat.toENNReal (posHittingTime (walkSum Y) ω)) = fun ω ↦ ∑' n, f n ω :=
    funext fun ω ↦ withTop_toENNReal_eq_tsum (posHittingTime (walkSum Y) ω)
  have hrec_eq : weakDescRecordCount (walkSum Y) = fun ω ↦ ∑' n, g n ω :=
    funext fun ω ↦ weakDescRecordCount_def (walkSum Y) ω
  rw [hhit_eq, hrec_eq, lintegral_tsum fun n ↦ (hf_meas n).aemeasurable,
    lintegral_tsum fun n ↦ (hg_meas n).aemeasurable]
  refine tsum_congr fun n ↦ ?_
  have hf_ind : f n = {ω | (n : WithTop ℕ) < posHittingTime (walkSum Y) ω}.indicator 1 := by
    ext ω
    simp [f, Set.indicator]
  have hg_ind : g n = {ω | IsWeakDescRecord (walkSum Y) n ω}.indicator 1 := by
    ext ω
    simp [g, Set.indicator]
  rw [hf_ind, hg_ind, lintegral_indicator_one (measurableSet_coe_lt_posHittingTime hS n),
    lintegral_indicator_one (measurableSet_isWeakDescRecord hS n)]
  exact measure_lt_posHittingTime_eq_isWeakDescRecord hindep hident n

/-- If `Y` is an independent and identically distributed sequence of measurable increments whose
random walk `walkSum Y` has finite expected positive-axis hitting time, then `walkSum Y · ω` is
`μ`-almost surely bounded from below. -/
theorem ae_bddBelow_walkSum_of_lintegral_posHittingTime_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : ℕ → Ω → ℝ} (hindep : iIndepFun Y μ)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hY : ∀ i, Measurable (Y i))
    (hfin : ∫⁻ ω, ENat.toENNReal (posHittingTime (walkSum Y) ω) ∂μ ≠ ⊤) :
    ∀ᵐ ω ∂μ, BddBelow (Set.range fun n ↦ walkSum Y n ω) := by
  have hrc_ne_top : ∫⁻ ω, weakDescRecordCount (walkSum Y) ω ∂μ ≠ ⊤ := by
    rwa [← lintegral_posHittingTime_eq_lintegral_weakDescRecordCount hindep hident hY]
  have hae_lt : ∀ᵐ ω ∂μ, weakDescRecordCount (walkSum Y) ω < ⊤ :=
    ae_lt_top (measurable_weakDescRecordCount (measurable_walkSum_of_measurable hY)) hrc_ne_top
  filter_upwards [hae_lt] with ω hω
  have hfin_rec : {n : ℕ | IsWeakDescRecord (walkSum Y) n ω}.Finite :=
    finite_isWeakDescRecord_iff_weakDescRecordCount_lt_top.mpr hω
  have hfin_set : {n : ℕ | ∀ k ≤ n, walkSum Y n ω ≤ walkSum Y k ω}.Finite := by
    simpa only [isWeakDescRecord_def] using hfin_rec
  exact bddBelow_range_of_finite_weakDescRecord hfin_set

end Papers.arxiv_2109_04315
