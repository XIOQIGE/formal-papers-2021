module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayadev S. Athreya, Krishna B. Athreya,
   "Extrema of Luroth Digits and a zeta function limit relation", arXiv:2110.01132,
   https://arxiv.org/abs/2110.01132. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2110_01132.LurothMap

import PaperLib.NumberTheory.Harmonic.OddHarmonic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniqueness of Discrete Maxima, Lüroth Digits, and Riemann Zeta Limit

Formalization of Section 2 (``), Lemma 1 (``), Theorem 1
(``), and Corollary 1 (``) of Athreya and Athreya, *Extrema of
Luroth Digits and a zeta function limit relation* (`arXiv:2110.01132v1`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence (`Luroth_Extrema__INTEGERS_formatting_.tex`)
- Lines 147–149 (`sec:maxproof`): `tailGE`, `uniqueMaxAtValEvent`, `uniqueMaxEvent`, `rhoKM`,
  `rhoK`. Lines 150–162 (`lem:partial`): `bernoulliTriangle`, `lurothCoeff`,
  `lurothQ_partial_fraction`. Lines 126–137, 164–168 (`theorem:rhok`, `cor:zeta`):
  `rhoK_lurothPMF_eq_zeta`, `tendsto_rhoK_one_iff`, `tendsto_luroth_zeta_sum`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_01132

open Filter Function MeasureTheory Set
open scoped ENNReal ProbabilityTheory Topology

/-! ### 1. Tail Probabilities, Unique-Maximum Events, and `rhoKM` / `rhoK` -/

/-- Upper tail probability `τ_n = P(Y ≥ n)` of a PMF `p` on `ℕ`. -/
def tailGE (p : PMF ℕ) (n : ℕ) : ℝ := (p.toMeasure (Set.Ici n)).toReal

/-- Definitional unfolding of `tailGE`. -/
theorem tailGE_def (p : PMF ℕ) : tailGE p = fun n ↦ (p.toMeasure (Set.Ici n)).toReal := by rfl

/-- Evaluation formula for `tailGE`. -/
@[simp, grind =]
theorem tailGE_apply (p : PMF ℕ) (n : ℕ) :
    tailGE p n = (p.toMeasure (Set.Ici n)).toReal := by rfl

/-- `tailGE p n` is nonnegative. -/
theorem tailGE_nonneg (p : PMF ℕ) (n : ℕ) : 0 ≤ tailGE p n := ENNReal.toReal_nonneg

/-- `tailGE p n` is at most `1`. -/
theorem tailGE_le_one (p : PMF ℕ) (n : ℕ) : tailGE p n ≤ 1 := by
  rw [tailGE_apply, ← measureReal_def]; exact measureReal_le_one

/-- `tailGE p 0 = 1` for every PMF `p` on `ℕ`. -/
theorem tailGE_zero (p : PMF ℕ) : tailGE p 0 = 1 := by
  have hIci : (Set.Ici (0 : ℕ) : Set ℕ) = Set.univ := by ext n; simp
  rw [tailGE_apply, hIci, measure_univ, ENNReal.toReal_one]

/-- Tail recurrence `tailGE p (n + 1) + (p n).toReal = tailGE p n`. -/
theorem tailGE_succ_add_pmf (p : PMF ℕ) (n : ℕ) :
    tailGE p (n + 1) + (p n).toReal = tailGE p n := by
  have hunion : Set.Ici n = Set.Ici (n + 1) ∪ {n} := by
    ext m; simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff]; omega
  rw [tailGE_apply, tailGE_apply, hunion,
    measure_union (Set.disjoint_singleton_right.mpr (by simp)) (measurableSet_singleton n),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    p.toMeasure_apply_singleton n (measurableSet_singleton n)]

/-- When `p 0 = 0`, `tailGE p 1 = 1`. -/
theorem tailGE_one_of_zero {p : PMF ℕ} (hp0 : p 0 = 0) : tailGE p 1 = 1 := by
  simpa [hp0, tailGE_zero] using tailGE_succ_add_pmf p 0

/-- `tailGE p` is antitone on `ℕ`. -/
theorem tailGE_antitone (p : PMF ℕ) : Antitone (tailGE p) := fun _ _ hmn ↦ by
  rw [tailGE_apply, tailGE_apply, ← measureReal_def, ← measureReal_def]
  exact measureReal_mono (Set.Ici_subset_Ici.mpr hmn) (measure_ne_top _ _)

private lemma tendsto_tailGE_zero (p : PMF ℕ) : Tendsto (tailGE p) atTop (𝓝 0) := by
  have hinter : (⋂ n : ℕ, Set.Ici n) = ∅ :=
    Set.eq_empty_of_forall_notMem fun m hm ↦ by simpa using (Set.mem_iInter.mp hm) (m + 1)
  have htend : Tendsto (fun n : ℕ ↦ p.toMeasure (Set.Ici n)) atTop (𝓝 0) := by
    simpa [hinter, Function.comp_def] using tendsto_measure_iInter_atTop (μ := p.toMeasure)
      (fun _ ↦ (.of_discrete : MeasurableSet _).nullMeasurableSet)
      (fun _ _ hmn ↦ Set.Ici_subset_Ici.mpr hmn) ⟨0, measure_ne_top _ _⟩
  simpa only [tailGE_def, Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend

private lemma hasSum_pmf_toReal (p : PMF ℕ) : HasSum (fun m : ℕ ↦ (p m).toReal) 1 := by
  simpa [← ENNReal.tsum_toReal_eq (fun m ↦ p.apply_ne_top m), p.tsum_coe] using
    ENNReal.hasSum_toReal p.tsum_coe_ne_top

/-- Event that the `k`-sample maximum equals `m` and is attained at a unique index `< k`. -/
def uniqueMaxAtValEvent {Ω : Type*} (Y : ℕ → Ω → ℕ) (k m : ℕ) : Set Ω :=
  {ω : Ω | sampleMax Y k ω = m ∧ ∃! i ∈ Finset.range k, Y i ω = m}

/-- Definitional unfolding of `uniqueMaxAtValEvent`. -/
theorem uniqueMaxAtValEvent_def {Ω : Type*} (Y : ℕ → Ω → ℕ) (k m : ℕ) :
    uniqueMaxAtValEvent Y k m =
      {ω : Ω | sampleMax Y k ω = m ∧ ∃! i ∈ Finset.range k, Y i ω = m} := by rfl

/-- Membership characterization for `uniqueMaxAtValEvent`. -/
@[simp]
theorem mem_uniqueMaxAtValEvent_iff {Ω : Type*} (Y : ℕ → Ω → ℕ) (k m : ℕ) (ω : Ω) :
    ω ∈ uniqueMaxAtValEvent Y k m ↔
      sampleMax Y k ω = m ∧ ∃! i ∈ Finset.range k, Y i ω = m := by rfl

private lemma uniqueMaxAtValEvent_eq_biUnion {Ω : Type*} (Y : ℕ → Ω → ℕ) (k m : ℕ) :
    uniqueMaxAtValEvent Y k m =
      ⋃ i ∈ Finset.range k,
        (Y i ⁻¹' {m} ∩ ⋂ j ∈ (Finset.range k).erase i, Y j ⁻¹' Set.Iio m) := by
  ext ω
  simp only [mem_uniqueMaxAtValEvent_iff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_singleton_iff, Set.mem_iInter, Finset.mem_erase, Set.mem_Iio, ExistsUnique,
    exists_prop]
  refine ⟨fun ⟨hmax, i, ⟨hi, hi_eq⟩, hi_u⟩ ↦ ⟨i, hi, hi_eq, fun j ⟨hj_ne, hj⟩ ↦ ?_⟩, ?_⟩
  · have := hmax ▸ (sampleMax_le_iff Y k ω (sampleMax Y k ω)).mp le_rfl j (Finset.mem_range.mp hj)
    have : Y j ω ≠ m := fun h ↦ hj_ne (hi_u j ⟨hj, h⟩); omega
  · rintro ⟨i, hi, hi_eq, hlt⟩
    refine ⟨le_antisymm ?_ ?_, i, ⟨hi, hi_eq⟩, fun j ⟨hj, hj_eq⟩ ↦ ?_⟩
    · rw [sampleMax_le_iff]; intro j hj
      exact (eq_or_ne j i).elim (fun h ↦ h ▸ hi_eq.le)
        fun h ↦ (hlt j ⟨h, Finset.mem_range.mpr hj⟩).le
    · rw [← hi_eq, sampleMax_apply]; exact Finset.le_sup (f := fun j ↦ Y j ω) hi
    · by_contra hji; exact absurd hj_eq (hlt j ⟨hji, hj⟩).ne

private lemma pairwiseDisjoint_uniqueMaxAtVal_pieces {Ω : Type*} (Y : ℕ → Ω → ℕ) (k m : ℕ) :
    (Finset.range k : Set ℕ).PairwiseDisjoint
      (fun i ↦ Y i ⁻¹' {m} ∩ ⋂ j ∈ (Finset.range k).erase i, Y j ⁻¹' Set.Iio m) := by
  intro i hi j _ hij; rw [Function.onFun, Set.disjoint_left]
  rintro ω ⟨hwi, _⟩ ⟨_, hltj⟩
  simp only [Set.mem_iInter, Set.mem_preimage, Finset.mem_erase, Set.mem_Iio] at hltj
  exact absurd (hwi : Y i ω = m) (hltj i ⟨hij, hi⟩).ne

/-- Measurability of `uniqueMaxAtValEvent Y k m` when each coordinate `Y i` is measurable. -/
theorem measurableSet_uniqueMaxAtValEvent {Ω : Type*} [MeasurableSpace Ω]
    {Y : ℕ → Ω → ℕ} (hY : ∀ i : ℕ, Measurable (Y i)) (k m : ℕ) :
    MeasurableSet (uniqueMaxAtValEvent Y k m) := by
  rw [uniqueMaxAtValEvent_eq_biUnion]
  exact Finset.measurableSet_biUnion _ fun i _ ↦
    ((hY i) .of_discrete).inter (Finset.measurableSet_biInter _ fun j _ ↦ (hY j) .of_discrete)

/-- Event that the `k`-sample maximum is attained at a unique index `< k`. -/
def uniqueMaxEvent {Ω : Type*} (Y : ℕ → Ω → ℕ) (k : ℕ) : Set Ω :=
  {ω : Ω | ∃! i ∈ Finset.range k, Y i ω = sampleMax Y k ω}

/-- Definitional unfolding of `uniqueMaxEvent`. -/
theorem uniqueMaxEvent_def {Ω : Type*} (Y : ℕ → Ω → ℕ) (k : ℕ) :
    uniqueMaxEvent Y k = {ω : Ω | ∃! i ∈ Finset.range k, Y i ω = sampleMax Y k ω} := by rfl

/-- Membership characterization for `uniqueMaxEvent`. -/
@[simp]
theorem mem_uniqueMaxEvent_iff {Ω : Type*} (Y : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    ω ∈ uniqueMaxEvent Y k ↔ ∃! i ∈ Finset.range k, Y i ω = sampleMax Y k ω := by rfl

/-- Decomposition of `uniqueMaxEvent` as the disjoint union of `uniqueMaxAtValEvent`. -/
theorem uniqueMaxEvent_eq_iUnion {Ω : Type*} (Y : ℕ → Ω → ℕ) (k : ℕ) :
    uniqueMaxEvent Y k = ⋃ m : ℕ, uniqueMaxAtValEvent Y k m := by
  ext ω; simp only [mem_uniqueMaxEvent_iff, Set.mem_iUnion, mem_uniqueMaxAtValEvent_iff]
  exact ⟨fun h ↦ ⟨sampleMax Y k ω, rfl, h⟩, fun ⟨_, rfl, h⟩ ↦ h⟩

/-- Measurability of `uniqueMaxEvent Y k` when each coordinate `Y i` is measurable. -/
theorem measurableSet_uniqueMaxEvent {Ω : Type*} [MeasurableSpace Ω]
    {Y : ℕ → Ω → ℕ} (hY : ∀ i : ℕ, Measurable (Y i)) (k : ℕ) :
    MeasurableSet (uniqueMaxEvent Y k) :=
  uniqueMaxEvent_eq_iUnion Y k ▸ MeasurableSet.iUnion (measurableSet_uniqueMaxAtValEvent hY k)

/-- Explicit formula `ρ_{k,m} = k * p_m * (1 - τ_m)^{k-1}`. -/
def rhoKM (p : PMF ℕ) (k m : ℕ) : ℝ := (k : ℝ) * (p m).toReal * (1 - tailGE p m) ^ (k - 1)

/-- Definitional unfolding of `rhoKM`. -/
theorem rhoKM_def (p : PMF ℕ) (k : ℕ) :
    rhoKM p k = fun m : ℕ ↦ (k : ℝ) * (p m).toReal * (1 - tailGE p m) ^ (k - 1) := by rfl

/-- Evaluation formula for `rhoKM`. -/
@[simp, grind =]
theorem rhoKM_apply (p : PMF ℕ) (k m : ℕ) :
    rhoKM p k m = (k : ℝ) * (p m).toReal * (1 - tailGE p m) ^ (k - 1) := by rfl

/-- `rhoKM p k m` is nonnegative. -/
theorem rhoKM_nonneg (p : PMF ℕ) (k m : ℕ) : 0 ≤ rhoKM p k m := by
  rw [rhoKM_apply]; have h1 : 0 ≤ 1 - tailGE p m := sub_nonneg.mpr (tailGE_le_one p m); positivity

/-- Exact series evaluation `HasSum (fun k ↦ rhoKM p (k + 1) m) ((p m).toReal / (tailGE p m)^2)`
whenever `0 < tailGE p m`. -/
theorem hasSum_rhoKM_succ {p : PMF ℕ} {m : ℕ} (hm : 0 < tailGE p m) :
    HasSum (fun k : ℕ ↦ rhoKM p (k + 1) m) ((p m).toReal / (tailGE p m) ^ 2) := by
  set r : ℝ := 1 - tailGE p m
  have hnorm : ‖r‖ < 1 := by
    rwa [Real.norm_of_nonneg (sub_nonneg.mpr (tailGE_le_one p m)), sub_lt_self_iff]
  have h12 : HasSum (fun k : ℕ ↦ ((k : ℝ) + 1) * r ^ k) (1 / (tailGE p m) ^ 2) := by
    have hne : tailGE p m ≠ 0 := hm.ne'
    have hval : r / (1 - r) ^ 2 + (1 - r)⁻¹ = 1 / (tailGE p m) ^ 2 := by
      rw [show 1 - r = tailGE p m by dsimp [r]; ring]; field_simp; dsimp [r]; ring
    exact (hval ▸ (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).add
      (hasSum_geometric_of_norm_lt_one hnorm)).congr_fun fun k ↦ by ring
  have hmul := h12.mul_left (p m).toReal; rw [mul_one_div] at hmul
  exact hmul.congr_fun fun k ↦ by simp [rhoKM_apply, r]; ring

/-- Value of `∑' k : ℕ, rhoKM p (k + 1) m` when `0 < tailGE p m`. -/
theorem tsum_rhoKM_succ {p : PMF ℕ} {m : ℕ} (hm : 0 < tailGE p m) :
    (∑' k : ℕ, rhoKM p (k + 1) m) = (p m).toReal / (tailGE p m) ^ 2 :=
  (hasSum_rhoKM_succ hm).tsum_eq

/-- Total unique-maximum probability `ρ_k = ∑' m : ℕ, ρ_{k,m}`. -/
def rhoK (p : PMF ℕ) (k : ℕ) : ℝ := ∑' m : ℕ, rhoKM p k m

/-- Definitional unfolding of `rhoK`. -/
theorem rhoK_def (p : PMF ℕ) : rhoK p = fun k ↦ ∑' m, rhoKM p k m := by rfl

/-- Evaluation formula for `rhoK`. -/
theorem rhoK_apply (p : PMF ℕ) (k : ℕ) : rhoK p k = ∑' m, rhoKM p k m := by rfl

/-- Summability of `m ↦ rhoKM p k m` for every `p : PMF ℕ` and `k : ℕ`. -/
theorem summable_rhoKM (p : PMF ℕ) (k : ℕ) : Summable (fun m : ℕ ↦ rhoKM p k m) :=
  ((hasSum_pmf_toReal p).summable.mul_left (k : ℝ)).of_nonneg_of_le (fun m ↦ rhoKM_nonneg p k m)
    fun m ↦ by
      rw [rhoKM_apply, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ENNReal.toReal_nonneg
        (pow_le_one₀ (sub_nonneg.mpr (tailGE_le_one p m)) (sub_le_self 1 (tailGE_nonneg p m))))
        (Nat.cast_nonneg k)

/-- When `p 0 = 0`, `rhoK p k = ∑' m : ℕ, rhoKM p k (m + 1)`. -/
theorem rhoK_eq_tsum_succ {p : PMF ℕ} (hp0 : p 0 = 0) (k : ℕ) :
    rhoK p k = ∑' m : ℕ, rhoKM p k (m + 1) := by
  rw [rhoK_apply, (summable_rhoKM p k).tsum_eq_zero_add,
    show rhoKM p k 0 = 0 by simp [rhoKM_apply, hp0], zero_add]

/-- When `p 0 = 0`, `rhoK p 1 = 1`. -/
theorem rhoK_one_of_zero {p : PMF ℕ} (hp0 : p 0 = 0) : rhoK p 1 = 1 := by
  have hs := (hasSum_pmf_toReal p).tsum_eq
  rw [(hasSum_pmf_toReal p).summable.tsum_eq_zero_add, hp0, ENNReal.toReal_zero, zero_add] at hs
  simpa [rhoK_eq_tsum_succ hp0 1, rhoKM_apply] using hs

/-- Probability that the `k`-sample maximum of an i.i.d. sequence equals `m` uniquely. -/
theorem measureReal_uniqueMaxAtValEvent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ℕ → Ω → ℕ} {p : PMF ℕ} (hY : ProbabilityTheory.IsIIDSample Y p.toMeasure μ)
    {k : ℕ} (_hk : 1 ≤ k) (m : ℕ) :
    μ.real (uniqueMaxAtValEvent Y k m) = rhoKM p k m := by
  have hμ_prob : IsProbabilityMeasure μ := hY.isProbabilityMeasure_left
  have hp_prob : IsProbabilityMeasure p.toMeasure := hY.isProbabilityMeasure_right
  have hpiece : ∀ i ∈ Finset.range k,
      μ.real (Y i ⁻¹' {m} ∩ ⋂ j ∈ (Finset.range k).erase i, Y j ⁻¹' Set.Iio m) =
        (p m).toReal * (1 - tailGE p m) ^ (k - 1) := by
    intro i hi
    let A : ℕ → Set ℕ := fun j ↦ if j = i then {m} else Set.Iio m
    have hinter : (Y i ⁻¹' {m} ∩ ⋂ j ∈ (Finset.range k).erase i, Y j ⁻¹' Set.Iio m) =
        ⋂ j ∈ Finset.range k, Y j ⁻¹' A j := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_iInter, Finset.mem_erase, Set.mem_Iio, A]
      refine ⟨fun ⟨hwi, hlt⟩ j hj ↦ ?_, fun h ↦ ⟨by simpa using h i hi, fun j ⟨hji, hj⟩ ↦ ?_⟩⟩
      · by_cases hji : j = i <;> [simp [hji, hwi]; simp [hji, hlt j ⟨hji, hj⟩]]
      · simpa [hji] using h j hj
    rw [hinter, measureReal_def, hY.measure_biInter_preimage_eq_prod _ fun _ _ ↦ .of_discrete,
      ENNReal.toReal_prod, ← Finset.insert_erase hi, Finset.prod_insert (Finset.notMem_erase i _)]
    congr 1
    · simp [A, p.toMeasure_apply_singleton m (measurableSet_singleton m)]
    · have hcompl : (Set.Iio m : Set ℕ) = (Set.Ici m)ᶜ := by ext n; simp
      have hterm : ∀ j ∈ (Finset.range k).erase i,
          (p.toMeasure (A j)).toReal = 1 - tailGE p m := fun j hj ↦ by
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp only [A, ite_eq_right_iff.mpr (fun h ↦ absurd h hji), hcompl, ← measureReal_def,
          measureReal_compl (.of_discrete : MeasurableSet (Set.Ici m)), probReal_univ,
          tailGE_apply]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_erase_of_mem hi,
        Finset.card_range]
  rw [uniqueMaxAtValEvent_eq_biUnion, measureReal_biUnion_finset
    (pairwiseDisjoint_uniqueMaxAtVal_pieces Y k m)
    fun i _ ↦ ((hY.measurable i) .of_discrete).inter
      (Finset.measurableSet_biInter _ fun j _ ↦ (hY.measurable j) .of_discrete),
    Finset.sum_congr rfl hpiece, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    rhoKM_apply, mul_assoc]

/-- Probability that the `k`-sample maximum of an i.i.d. sequence is achieved uniquely. -/
theorem measureReal_uniqueMaxEvent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ℕ → Ω → ℕ} {p : PMF ℕ} (hY : ProbabilityTheory.IsIIDSample Y p.toMeasure μ)
    {k : ℕ} (hk : 1 ≤ k) :
    μ.real (uniqueMaxEvent Y k) = rhoK p k := by
  have hμ_prob : IsProbabilityMeasure μ := hY.isProbabilityMeasure_left
  have hdisj : Pairwise (Disjoint on fun m : ℕ ↦ uniqueMaxAtValEvent Y k m) := fun _ _ h ↦
    Set.disjoint_left.mpr fun _ hm₁ hm₂ ↦ h (hm₁.1.symm.trans hm₂.1)
  have htsum := measure_iUnion (μ := μ) hdisj (measurableSet_uniqueMaxAtValEvent hY.measurable k)
  have hne_top : (∑' m : ℕ, μ (uniqueMaxAtValEvent Y k m)) ≠ ⊤ := htsum ▸ measure_ne_top μ _
  have hsum : HasSum (fun m : ℕ ↦ μ.real (uniqueMaxAtValEvent Y k m))
      (μ.real (uniqueMaxEvent Y k)) := by
    rw [uniqueMaxEvent_eq_iUnion, measureReal_def, htsum,
      ENNReal.tsum_toReal_eq (fun m ↦ measure_ne_top μ _)]
    exact ENNReal.hasSum_toReal hne_top
  rw [rhoK_apply, (hsum.congr_fun fun m ↦ (measureReal_uniqueMaxAtValEvent hY hk m).symm).tsum_eq]

/-- Probability `ρ_k` that the maximum of the first `k` Lüroth digits is attained uniquely. -/
def lurothUniqueMaxProb (k : ℕ) : ℝ := lurothUnitMeasure.real (uniqueMaxEvent lurothDigitSeq k)

/-- Definitional unfolding of `lurothUniqueMaxProb`. -/
theorem lurothUniqueMaxProb_def :
    lurothUniqueMaxProb = fun k : ℕ ↦ lurothUnitMeasure.real (uniqueMaxEvent lurothDigitSeq k) :=
  by rfl

/-- Identification `lurothUniqueMaxProb k = rhoK lurothPMF k` for `1 ≤ k`. -/
theorem lurothUniqueMaxProb_eq_rhoK {k : ℕ} (hk : 1 ≤ k) :
    lurothUniqueMaxProb k = rhoK lurothPMF k :=
  measureReal_uniqueMaxEvent (p := lurothPMF) (lurothMeasure_def ▸ isIIDSample_lurothDigitSeq) hk

/-- At `k = 1`, `lurothUniqueMaxProb 1 = 1`. -/
theorem lurothUniqueMaxProb_one : lurothUniqueMaxProb 1 = 1 := by
  rw [lurothUniqueMaxProb_eq_rhoK le_rfl, rhoK_one_of_zero lurothPMF_zero]

/-! ### 2. Eisenberg–Stengle–Strang / Athreya–Fidkowski Criterion -/

private lemma pow_sub_pow_le_mul {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (k : ℕ) :
    b ^ k - a ^ k ≤ (k : ℝ) * (b - a) * b ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hb : 0 ≤ b := ha.trans hab
    rw [show b ^ (k + 1) - a ^ (k + 1) = (b - a) * b ^ k + a * (b ^ k - a ^ k) by ring]
    rcases k with _ | k
    · simp
    · have h1 := mul_le_mul hab (by simpa using ih)
        (sub_nonneg.mpr (pow_le_pow_left₀ ha hab _)) hb
      have h2 : b * (((k : ℝ) + 1) * (b - a) * b ^ k) =
          ((k : ℝ) + 1) * (b - a) * b ^ (k + 1) := by rw [pow_succ]; ring
      simp only [Nat.add_sub_cancel]; push_cast at *; linarith [h1, h2]

private lemma add_pow_sub_ge_two {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) * d * a ^ (k - 1) + (k.choose 2 : ℝ) * d ^ 2 * a ^ (k - 2) ≤ (a + d) ^ k - a ^ k := by
  have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (k + 1) := fun j hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hj ⊢
    rcases hj with rfl | rfl | rfl <;> omega
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun j ↦ d ^ j * a ^ (k - j) * (k.choose j : ℝ)) hsub fun _ _ _ ↦ by positivity
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), ← add_pow d a k, add_comm d a]
    at hsum
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one,
    pow_one, Nat.choose_one_right] at hsum
  linarith [show d * a ^ (k - 1) * (k : ℝ) = (k : ℝ) * d * a ^ (k - 1) by ring,
    show d ^ 2 * a ^ (k - 2) * (k.choose 2 : ℝ) = (k.choose 2 : ℝ) * d ^ 2 * a ^ (k - 2) by ring]

private lemma add_pow_sub_ge_one {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * d * a ^ (k - 1) ≤ (a + d) ^ k - a ^ k :=
  (eq_or_lt_of_le hk).elim (fun h ↦ by subst h; simp) fun hk2 ↦
    le_trans (le_add_of_nonneg_right (by positivity)) (add_pow_sub_ge_two ha hd hk2)

private lemma hasSum_tail_diff (p : PMF ℕ) {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun m : ℕ ↦ (1 - tailGE p (m + 1)) ^ k - (1 - tailGE p m) ^ k) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · simp_rw [fun N ↦ (Finset.sum_range_sub (fun m : ℕ ↦ (1 - tailGE p m) ^ k) N).trans
      (by rw [tailGE_zero, sub_self, zero_pow (by omega), sub_zero])]
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_tailGE_zero p)).pow k)
  · intro m; exact sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr (tailGE_le_one p m))
      (sub_le_sub_left (tailGE_antitone p (Nat.le_succ m)) 1) k)

private lemma rhoKM_le_tail_diff (p : PMF ℕ) {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    rhoKM p k m ≤ (1 - tailGE p (m + 1)) ^ k - (1 - tailGE p m) ^ k := by
  rw [show 1 - tailGE p (m + 1) = (1 - tailGE p m) + (p m).toReal by
    linarith [tailGE_succ_add_pmf p m], rhoKM_apply]
  exact add_pow_sub_ge_one (sub_nonneg.mpr (tailGE_le_one p m)) ENNReal.toReal_nonneg hk

private lemma rhoK_le_one (p : PMF ℕ) {k : ℕ} (hk : 1 ≤ k) : rhoK p k ≤ 1 := by
  rw [rhoK_apply, ← (hasSum_tail_diff p hk).tsum_eq]
  exact (summable_rhoKM p k).tsum_le_tsum (rhoKM_le_tail_diff p hk)
    (hasSum_tail_diff p hk).summable

private lemma hasSum_tail_diff_sub_rhoKM (p : PMF ℕ) {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun m : ℕ ↦ ((1 - tailGE p (m + 1)) ^ k - (1 - tailGE p m) ^ k) - rhoKM p k m)
      (1 - rhoK p k) :=
  (hasSum_tail_diff p hk).sub (rhoK_apply p k ▸ (summable_rhoKM p k).hasSum)

private lemma choose_two_cast_ge {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ^ 2 / 4 ≤ (k.choose 2 : ℝ) := by
  rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self k).two_dvd (by norm_num),
    Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_ofNat]
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ k) (sub_nonneg.mpr hk2)]

private lemma tendsto_ratio_of_tendsto_rhoK {p : PMF ℕ}
    (hτ_pos : ∀ m : ℕ, 1 ≤ m → 0 < tailGE p m) (hrho : Tendsto (rhoK p) atTop (𝓝 1)) :
    Tendsto (fun m : ℕ ↦ (p m).toReal / tailGE p m) atTop (𝓝 0) := by
  let kSeq : ℕ → ℕ := fun m ↦ ⌊1 / (2 * tailGE p m)⌋₊
  have hk_tend : Tendsto kSeq atTop atTop := by
    rw [tendsto_atTop_atTop]; intro B
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_tailGE_zero p).eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * ((B : ℝ) + 1)))))
    refine ⟨max M 1, fun m hm ↦ Nat.le_floor ?_⟩
    have hτm : 0 < tailGE p m := hτ_pos m (le_trans (le_max_right M 1) hm)
    have h1 := mul_lt_mul_of_pos_left (hM m (le_trans (le_max_left M 1) hm))
      (by positivity : (0 : ℝ) < 2 * ((B : ℝ) + 1))
    rw [mul_one_div_cancel (by positivity)] at h1
    rw [le_div_iff₀ (by positivity)]; linarith
  have hcomp : Tendsto (fun m : ℕ ↦ 1 - rhoK p (kSeq m)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hrho).comp hk_tend
  have hsq_bound : ∀ᶠ m in atTop,
      ((p m).toReal / tailGE p m) ^ 2 ≤ 128 * (1 - rhoK p (kSeq m)) := by
    filter_upwards [(tendsto_tailGE_zero p).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)), eventually_ge_atTop 1] with m hm_le hm1
    have hτ_pos_m : 0 < tailGE p m := hτ_pos m hm1
    have hk_ge2 : 2 ≤ kSeq m :=
      Nat.le_floor (by rw [le_div_iff₀ (by positivity)]; norm_cast; linarith [hm_le])
    have hk_mul_le : (kSeq m : ℝ) * tailGE p m ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hτ_pos_m.le).trans_eq
        (by field_simp [hτ_pos_m.ne'])
    have hk_mul_gt : 1 / 4 < (kSeq m : ℝ) * tailGE p m := by
      have : (1 : ℝ) ≤ kSeq m := by exact_mod_cast (by omega : 1 ≤ kSeq m)
      have h2 := mul_lt_mul_of_pos_right
        ((Nat.lt_floor_add_one _).trans_le (by linarith : (kSeq m : ℝ) + 1 ≤ 2 * kSeq m)) hτ_pos_m
      rw [show 1 / (2 * tailGE p m) * tailGE p m = 1 / 2 by field_simp [hτ_pos_m.ne']] at h2
      linarith
    have hterm_ge : ((kSeq m).choose 2 : ℝ) * (p m).toReal ^ 2 *
        (1 - tailGE p m) ^ (kSeq m - 2) ≤ 1 - rhoK p (kSeq m) := by
      have hb : 1 - tailGE p (m + 1) = (1 - tailGE p m) + (p m).toReal := by
        linarith [tailGE_succ_add_pmf p m]
      have h1 := add_pow_sub_ge_two (sub_nonneg.mpr (tailGE_le_one p m))
        (ENNReal.toReal_nonneg (a := p m)) hk_ge2 (k := kSeq m)
      have hhas := hasSum_tail_diff_sub_rhoKM p (by omega : 1 ≤ kSeq m)
      have h2 := hhas.summable.le_tsum m fun n _ ↦
        sub_nonneg.mpr (rhoKM_le_tail_diff p (by omega) n)
      rw [hhas.tsum_eq] at h2; rw [← hb, ← rhoKM_apply] at h1; linarith
    have hbern : (1 / 2 : ℝ) ≤ (1 - tailGE p m) ^ (kSeq m - 2) := by
      have hpow := one_add_mul_le_pow (by linarith [hm_le] : -2 ≤ -tailGE p m) (kSeq m - 2)
      have hk_b : ((kSeq m - 2 : ℕ) : ℝ) * tailGE p m ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (kSeq m) 2)
          hτ_pos_m.le).trans hk_mul_le
      rw [sub_eq_add_neg]; linarith [hpow, show ((kSeq m - 2 : ℕ) : ℝ) * (-tailGE p m) =
        -(((kSeq m - 2 : ℕ) : ℝ) * tailGE p m) by ring]
    have hprod_ge : ((kSeq m : ℝ) ^ 2 / 4) * (p m).toReal ^ 2 * (1 / 2) ≤ 1 - rhoK p (kSeq m) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (choose_two_cast_ge hk_ge2)
        (sq_nonneg _)) (by norm_num)).trans
        ((mul_le_mul_of_nonneg_left hbern (by positivity)).trans hterm_ge)
    have : (1 / 16 : ℝ) ≤ ((kSeq m : ℝ) * tailGE p m) ^ 2 := by nlinarith [hk_mul_gt]
    rw [show ((kSeq m : ℝ) ^ 2 / 4) * (p m).toReal ^ 2 * (1 / 2) =
      ((kSeq m : ℝ) * tailGE p m) ^ 2 / 8 * ((p m).toReal / tailGE p m) ^ 2 by
        field_simp [hτ_pos_m.ne']; ring] at hprod_ge
    nlinarith [sq_nonneg ((p m).toReal / tailGE p m)]
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ eventually_atTop.mp ?_
  filter_upwards [hsq_bound, eventually_ge_atTop 1,
    hcomp.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε ^ 2 / 128))] with m h1 hm1 hlt
  have hnn : 0 ≤ (p m).toReal / tailGE p m := div_nonneg ENNReal.toReal_nonneg (hτ_pos m hm1).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith)

private lemma prefix_tail_diff_bound {p : PMF ℕ} (hτ_pos : ∀ m : ℕ, 1 ≤ m → 0 < tailGE p m)
    {M k : ℕ} (hM1 : 1 ≤ M) (hk1 : 1 ≤ k) {R δ ε : ℝ} (hR : 0 < R)
    (hR_exp : Real.exp (-R / 2) < ε / 3) (hδ_half : δ ≤ 1 / 2) (hK : (1 - tailGE p M) ^ k < ε / 3)
    (hM_ratio : ∀ m, M ≤ m → (p m).toReal / tailGE p m < δ)
    (hτ_small : ∃ n : ℕ, tailGE p n ≤ R / (k : ℝ)) :
    ∑ m ∈ Finset.range (max M (Nat.find hτ_small)),
        (((1 - tailGE p (m + 1)) ^ k - (1 - tailGE p m) ^ k) - rhoKM p k m) < ε / 3 := by
  let Nk := Nat.find hτ_small; let N := max M Nk
  have hle1 : ∑ m ∈ Finset.range N,
      (((1 - tailGE p (m + 1)) ^ k - (1 - tailGE p m) ^ k) - rhoKM p k m) ≤
      (1 - tailGE p N) ^ k :=
    (Finset.sum_le_sum fun m _ ↦ sub_le_self _ (rhoKM_nonneg p k m)).trans_eq
      ((Finset.sum_range_sub (fun m : ℕ ↦ (1 - tailGE p m) ^ k) N).trans
        (by rw [tailGE_zero, sub_self, zero_pow (by omega), sub_zero]))
  refine lt_of_le_of_lt hle1 ?_
  by_cases hMN : Nk ≤ M
  · rwa [show N = M from max_eq_left hMN]
  · have hm₀_pos : 0 < tailGE p (Nk - 1) := hτ_pos _ (by omega)
    have hτm₀_gt := lt_of_not_ge (Nat.find_min hτ_small (Nat.sub_lt (by omega) Nat.one_pos))
    have hpm₀ : (p (Nk - 1)).toReal ≤ δ * tailGE p (Nk - 1) :=
      (div_le_iff₀ hm₀_pos).mp (hM_ratio _ (by omega)).le
    have hτNk_ge : R / (2 * (k : ℝ)) ≤ tailGE p Nk := by
      have hmul := mul_le_mul (by linarith : (1 : ℝ) - 1 / 2 ≤ 1 - δ) hτm₀_gt.le
        (by positivity) (by linarith)
      have hsub := tailGE_succ_add_pmf p (Nk - 1)
      rw [show Nk - 1 + 1 = Nk by omega] at hsub
      nlinarith [show R / (2 * (k : ℝ)) = (1 - 1 / 2) * (R / (k : ℝ)) by ring]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hN_eq : N = Nk := max_eq_right (le_of_not_ge hMN)
    have hpow := pow_le_pow_left₀ (sub_nonneg.mpr (tailGE_le_one p N))
      (hN_eq ▸ (sub_le_sub_left hτNk_ge 1).trans (Real.one_sub_le_exp_neg _)) k
    rw [← Real.exp_nat_mul, show (k : ℝ) * -(R / (2 * (k : ℝ))) = -R / 2 by field_simp] at hpow
    exact hpow.trans_lt hR_exp

private lemma tail_term_rhoKM_bound {p : PMF ℕ} {k m : ℕ} (hk1 : 1 ≤ k) {R δ : ℝ}
    (hδ_pos : 0 < δ) (h2δR_le1 : 2 * δ * R ≤ 1) (hτm_pos : 0 < tailGE p m)
    (hτm_half : tailGE p m ≤ 1 / 2) (hτm_R : tailGE p m ≤ R / (k : ℝ))
    (hratio : (p m).toReal / tailGE p m ≤ δ) :
    ((1 - tailGE p (m + 1)) ^ k - (1 - tailGE p m) ^ k) - rhoKM p k m ≤
      (2 * δ * R) * ((1 - tailGE p (m + 1)) ^ k - (1 - tailGE p m) ^ k) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hpm_le : (p m).toReal ≤ δ * R / (k : ℝ) := ((div_le_iff₀ hτm_pos).mp hratio).trans
    ((mul_le_mul_of_nonneg_left hτm_R hδ_pos.le).trans_eq (mul_div_assoc _ _ _).symm)
  set a : ℝ := 1 - tailGE p m; set b : ℝ := 1 - tailGE p (m + 1)
  have ha_ge : 1 / 2 ≤ a := by dsimp [a]; linarith
  have hab : a ≤ b := sub_le_sub_left (tailGE_antitone p (Nat.le_succ m)) 1
  have hb_pos : 0 < b := lt_of_lt_of_le (by norm_num) (ha_ge.trans hab)
  have hba : b - a = (p m).toReal := by dsimp [a, b]; linarith [tailGE_succ_add_pmf p m]
  have hq_le : b ^ k - a ^ k ≤ (k : ℝ) * (p m).toReal * b ^ (k - 1) := by
    simpa [hba] using pow_sub_pow_le_mul (by linarith : 0 ≤ a) hab k
  have hpm_b_le : (p m).toReal / b ≤ 2 * δ * R / (k : ℝ) := (div_le_iff₀ hb_pos).mpr <| by
    have hRk : 0 ≤ δ * (R / (k : ℝ)) := mul_nonneg hδ_pos.le (hτm_pos.trans_le hτm_R).le
    calc (p m).toReal ≤ δ * R / (k : ℝ) := hpm_le
      _ = (2 * (1 / 2)) * (δ * (R / (k : ℝ))) := by ring
      _ ≤ (2 * b) * (δ * (R / (k : ℝ))) := mul_le_mul_of_nonneg_right (by linarith) hRk
      _ = 2 * δ * R / (k : ℝ) * b := by ring
  have hbern : 1 - 2 * δ * R ≤ (a / b) ^ (k - 1) := by
    have hle1 : (p m).toReal / b ≤ 1 := hpm_b_le.trans ((div_le_iff₀ hk_pos).mpr
      (by linarith [(by exact_mod_cast hk1 : (1 : ℝ) ≤ k)]))
    have hpow := one_add_mul_le_pow (by linarith : -2 ≤ -((p m).toReal / b)) (k - 1)
    have hkmul : ((k - 1 : ℕ) : ℝ) * ((p m).toReal / b) ≤ 2 * δ * R :=
      (mul_le_mul (by exact_mod_cast Nat.sub_le k 1) hpm_b_le
        (div_nonneg ENNReal.toReal_nonneg hb_pos.le) hk_pos.le).trans_eq (by field_simp)
    rw [show a / b = 1 + -((p m).toReal / b) by field_simp; linarith]
    linarith [hpow, show ((k - 1 : ℕ) : ℝ) * -((p m).toReal / b) =
      -(((k - 1 : ℕ) : ℝ) * ((p m).toReal / b)) by ring]
  have hrho_ge : (1 - 2 * δ * R) * (b ^ k - a ^ k) ≤ rhoKM p k m := by
    have h1 := mul_le_mul hbern hq_le (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) hab k))
      (pow_nonneg (div_nonneg (by linarith) hb_pos.le) _)
    rw [div_pow, show a ^ (k - 1) / b ^ (k - 1) * ((k : ℝ) * (p m).toReal * b ^ (k - 1)) =
      rhoKM p k m by rw [rhoKM_apply]; dsimp [a]; field_simp] at h1; exact h1
  linarith

private lemma tendsto_rhoK_of_tendsto_ratio {p : PMF ℕ}
    (hτ_pos : ∀ m : ℕ, 1 ≤ m → 0 < tailGE p m)
    (hratio : Tendsto (fun m : ℕ ↦ (p m).toReal / tailGE p m) atTop (𝓝 0)) :
    Tendsto (rhoK p) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let R : ℝ := 2 * max 1 (Real.log (3 / ε) + 1)
  have hR_pos : 0 < R := by positivity
  have hR_exp : Real.exp (-R / 2) < ε / 3 := by
    have : -R / 2 < Real.log (ε / 3) := by
      have := le_max_right 1 (Real.log (3 / ε) + 1)
      rw [show Real.log (ε / 3) = -Real.log (3 / ε) by rw [← Real.log_inv, inv_div]]
      dsimp [R]; linarith
    simpa [Real.exp_log (by positivity : 0 < ε / 3)] using Real.exp_lt_exp.mpr this
  let δ : ℝ := min (1 / 2) (min 1 ε / (6 * R))
  have hδ_pos : 0 < δ := by positivity
  have h2δR_le : 2 * δ * R ≤ min 1 ε / 3 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
      hR_pos.le).trans_eq (by field_simp; ring)
  have h2δR_le1 : 2 * δ * R ≤ 1 := h2δR_le.trans (by linarith [min_le_left (1 : ℝ) ε])
  have h2δR_eps : 2 * δ * R ≤ ε / 3 := h2δR_le.trans (by linarith [min_le_right (1 : ℝ) ε])
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hratio.eventually (Iio_mem_nhds hδ_pos))
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp
    ((tendsto_tailGE_zero p).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let M : ℕ := max (max M₁ M₂) 1
  have hM_nn : 0 ≤ 1 - tailGE p M := sub_nonneg.mpr (tailGE_le_one p M)
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hM_nn
      (sub_lt_self 1 (hτ_pos M (le_max_right _ 1)))).eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 3)))
  refine ⟨max K 1, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right K 1) hk
  have hK_lt : (1 - tailGE p M) ^ k < ε / 3 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hM_nn k)] using
      hK k (le_trans (le_max_left K 1) hk)
  have hτ_small : ∃ n : ℕ, tailGE p n ≤ R / (k : ℝ) := (eventually_atTop.mp
    ((tendsto_tailGE_zero p).eventually (Iic_mem_nhds (by positivity : 0 < R / (k : ℝ))))).imp
      fun _ h ↦ h _ le_rfl
  let N : ℕ := max M (Nat.find hτ_small)
  have hN_tail : tailGE p N ≤ R / (k : ℝ) :=
    (tailGE_antitone p (le_max_right M _)).trans (Nat.find_spec hτ_small)
  have hprefix := prefix_tail_diff_bound (δ := δ) hτ_pos (le_max_right _ 1) hk1 hR_pos hR_exp
    (min_le_left _ _) hK_lt (fun m hm ↦ hM₁ m
      (le_trans (le_trans (le_max_left M₁ M₂) (le_max_left _ 1)) hm)) hτ_small
  let q : ℕ → ℝ := fun m ↦ (1 - tailGE p (m + 1)) ^ k - (1 - tailGE p m) ^ k
  let d : ℕ → ℝ := fun m ↦ q m - rhoKM p k m
  have htail_sum : (∑' n : ℕ, d (n + N)) ≤ ε / 3 := by
    have hsum_full : Summable q := (hasSum_tail_diff p hk1).summable
    have hbound : ∀ n : ℕ, d (n + N) ≤ (2 * δ * R) * q (n + N) := fun n ↦ by
      have hm_M : M ≤ n + N := le_trans (le_max_left M _) (Nat.le_add_left N n)
      exact tail_term_rhoKM_bound hk1 hδ_pos h2δR_le1
        (hτ_pos _ (le_trans (le_max_right _ 1) hm_M))
        (hM₂ (n + N) (le_trans (le_trans (le_max_right M₁ M₂) (le_max_left _ 1)) hm_M))
        ((tailGE_antitone p (Nat.le_add_left N n)).trans hN_tail)
        (hM₁ (n + N) (le_trans (le_trans (le_max_left M₁ M₂) (le_max_left _ 1)) hm_M)).le
    have hts1 := ((summable_nat_add_iff N).mpr
      (hasSum_tail_diff_sub_rhoKM p hk1).summable).tsum_le_tsum hbound
      (((summable_nat_add_iff N).mpr hsum_full).mul_left (2 * δ * R))
    have hts2 : (∑' n : ℕ, q (n + N)) ≤ 1 := by
      have : 0 ≤ ∑ m ∈ Finset.range N, q m := Finset.sum_nonneg fun m _ ↦ sub_nonneg.mpr
        (pow_le_pow_left₀ (sub_nonneg.mpr (tailGE_le_one p m))
          (sub_le_sub_left (tailGE_antitone p (Nat.le_succ m)) 1) k)
      linarith [(hasSum_tail_diff p hk1).tsum_eq, hsum_full.sum_add_tsum_nat_add N]
    rw [tsum_mul_left] at hts1
    exact hts1.trans ((mul_le_mul_of_nonneg_left hts2 (by positivity)).trans (by linarith))
  have hhas := hasSum_tail_diff_sub_rhoKM p hk1
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (rhoK_le_one p hk1))]
  linarith [hhas.tsum_eq, hhas.summable.sum_add_tsum_nat_add N]

/-- Eisenberg–Stengle–Strang (1993) / Athreya–Fidkowski (2000) uniqueness criterion:
for a positive-integer discrete law with `∀ m ≥ 1, 0 < tailGE p m`,
`rhoK p k → 1` iff `(p m).toReal / tailGE p m → 0`. -/
theorem tendsto_rhoK_one_iff {p : PMF ℕ} (_hp0 : p 0 = 0)
    (hτ_pos : ∀ m : ℕ, 1 ≤ m → 0 < tailGE p m) :
    Tendsto (rhoK p) atTop (𝓝 1) ↔
      Tendsto (fun m : ℕ ↦ (p m).toReal / tailGE p m) atTop (𝓝 0) :=
  ⟨tendsto_ratio_of_tendsto_rhoK hτ_pos, tendsto_rhoK_of_tendsto_ratio hτ_pos⟩

/-! ### 3. Bernoulli's Triangle, Lemma 1, Theorem 1, and Corollary 1 -/

/-- Entries of Bernoulli's triangle: `T(l, j) = ∑ i ∈ range (j + 1), Nat.choose l i`. -/
def bernoulliTriangle (l j : ℕ) : ℕ := ∑ i ∈ Finset.range (j + 1), Nat.choose l i

/-- Definitional unfolding of `bernoulliTriangle`. -/
theorem bernoulliTriangle_def (l : ℕ) :
    bernoulliTriangle l = fun j : ℕ ↦ ∑ i ∈ Finset.range (j + 1), Nat.choose l i := by rfl

/-- Evaluation formula for `bernoulliTriangle`. -/
@[simp, grind =]
theorem bernoulliTriangle_apply (l j : ℕ) :
    bernoulliTriangle l j = ∑ i ∈ Finset.range (j + 1), Nat.choose l i := by rfl

/-- Column `0` of Bernoulli's triangle: `T(l, 0) = 1`. -/
theorem bernoulliTriangle_zero (l : ℕ) : bernoulliTriangle l 0 = 1 := by simp

/-- Diagonal of Bernoulli's triangle: `T(l, l) = 2 ^ l`. -/
theorem bernoulliTriangle_self (l : ℕ) : bernoulliTriangle l l = 2 ^ l := by
  rw [bernoulliTriangle_apply, Nat.sum_range_choose]

/-- Subdiagonal of Bernoulli's triangle: `T(l, l - 1) = 2 ^ l - 1` for `1 ≤ l`. -/
theorem bernoulliTriangle_sub_one {l : ℕ} (hl : 1 ≤ l) :
    bernoulliTriangle l (l - 1) = 2 ^ l - 1 := by
  have h : bernoulliTriangle l l = bernoulliTriangle l (l - 1) + Nat.choose l l := by
    rw [bernoulliTriangle_apply, bernoulliTriangle_apply, show l - 1 + 1 = l by omega,
      Finset.sum_range_succ]
  rw [bernoulliTriangle_self, Nat.choose_self] at h; omega

/-- Pascal-type recurrence for Bernoulli's triangle:
`T(l + 1, j + 1) = T(l, j + 1) + T(l, j)`. -/
theorem bernoulliTriangle_succ (l j : ℕ) :
    bernoulliTriangle (l + 1) (j + 1) =
      bernoulliTriangle l (j + 1) + bernoulliTriangle l j := by
  simp only [bernoulliTriangle_apply]
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun i ↦ Nat.choose l i) (j + 1)]
  simp only [Nat.choose_zero_right, Nat.choose_succ_succ, Nat.succ_eq_add_one,
    Finset.sum_add_distrib]; omega

/-- Signed coefficients `c(j, k) = (-1)^{j+1} T(k - 1, k - j)` (with `0` for `j > k`). -/
def lurothCoeff (j k : ℕ) : ℝ :=
  if j ≤ k then (-1 : ℝ) ^ (j + 1) * (bernoulliTriangle (k - 1) (k - j) : ℝ) else 0

/-- Definitional unfolding of `lurothCoeff`. -/
theorem lurothCoeff_def (j k : ℕ) :
    lurothCoeff j k = if j ≤ k then
      (-1 : ℝ) ^ (j + 1) * (bernoulliTriangle (k - 1) (k - j) : ℝ) else 0 := by rfl

/-- `lurothCoeff (k + 1) k = 0`. -/
theorem lurothCoeff_succ_diag (k : ℕ) : lurothCoeff (k + 1) k = 0 := by simp [lurothCoeff]

/-- `lurothCoeff 2 k = 1 - 2 ^ (k - 1)` for `1 ≤ k`. -/
theorem lurothCoeff_two {k : ℕ} (hk : 1 ≤ k) :
    lurothCoeff 2 k = 1 - (2 : ℝ) ^ (k - 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp [lurothCoeff]
  · rw [lurothCoeff_def, ite_eq_left_iff.mpr (fun h ↦ by omega),
      show k - 2 = (k - 1) - 1 by omega, bernoulliTriangle_sub_one (by omega),
      Nat.cast_sub (Nat.one_le_pow _ 2 (by decide))]
    push_cast; ring

/-- `lurothCoeff k k = (-1) ^ (k + 1)` for `1 ≤ k`. -/
theorem lurothCoeff_self {k : ℕ} (_hk : 1 ≤ k) :
    lurothCoeff k k = (-1 : ℝ) ^ (k + 1) := by
  rw [lurothCoeff_def, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), Nat.sub_self,
    bernoulliTriangle_zero]; simp

/-- `lurothCoeff 1 k = 2 ^ (k - 1)` for `1 ≤ k`. -/
theorem lurothCoeff_one {k : ℕ} (hk : 1 ≤ k) : lurothCoeff 1 k = (2 : ℝ) ^ (k - 1) := by
  rw [lurothCoeff_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk h), bernoulliTriangle_self]
  norm_num

/-- Signed recurrence `c(j, k) = c(j, k - 1) - c(j - 1, k - 1)` for `2 ≤ k` and `2 ≤ j ≤ k`. -/
theorem lurothCoeff_recurrence {j k : ℕ} (hk : 2 ≤ k) (hj2 : 2 ≤ j) (hjk : j ≤ k) :
    lurothCoeff j k = lurothCoeff j (k - 1) - lurothCoeff (j - 1) (k - 1) := by
  rw [lurothCoeff_def, ite_eq_left_iff.mpr (fun h ↦ absurd hjk h)]
  rcases eq_or_lt_of_le hjk with rfl | hlt
  · rw [lurothCoeff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), zero_sub,
      lurothCoeff_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : j - 1 ≤ j - 1) h),
      Nat.sub_self, Nat.sub_self, bernoulliTriangle_zero, show j - 1 + 1 = j by omega, pow_succ]
    simp
  · rw [lurothCoeff_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : j ≤ k - 1) h),
      lurothCoeff_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : j - 1 ≤ k - 1) h)]
    have hk_eq : k - 1 = k - 2 + 1 := by omega
    have hkj_eq : k - j = k - 1 - j + 1 := by omega
    have hkm1_eq : k - 1 - (j - 1) = (k - 1 - j) + 1 := by omega
    rw [hk_eq, hkj_eq, bernoulliTriangle_succ, ← hk_eq, ← hkj_eq, show k - 1 - 1 = k - 2 by omega,
      hkm1_eq, ← hkj_eq, Nat.cast_add, show j - 1 + 1 = j by omega, pow_succ (-1 : ℝ) j]; ring

/-- Explicit tail probability `tailGE lurothPMF m = 1 / m` for `1 ≤ m`. -/
theorem lurothTailGE (m : ℕ) (hm : 1 ≤ m) : tailGE lurothPMF m = 1 / (m : ℝ) := by
  rw [tailGE_apply, ← measureReal_def, ← lurothMeasure_def, lurothMeasure_real_Ici hm]

/-- Explicit formula `rhoKM lurothPMF k m = k * ((m - 1)^{k-1} / (m^k * (m + 1)))`. -/
theorem lurothRhoKM_eq {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    rhoKM lurothPMF k m =
      (k : ℝ) * (((m : ℝ) - 1) ^ (k - 1) / ((m : ℝ) ^ k * ((m : ℝ) + 1))) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hpow : (m : ℝ) ^ k = (m : ℝ) * (m : ℝ) ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  rw [rhoKM_apply, lurothPMF_toReal_eq hm, lurothTailGE m hm,
    show 1 - 1 / (m : ℝ) = ((m : ℝ) - 1) / (m : ℝ) by field_simp, div_pow, hpow]
  field_simp

/-- Normalized unique-maximum weight `Q_k(m) = k⁻¹ * ρ_{k,m}` for the Lüroth distribution. -/
def lurothQ (k m : ℕ) : ℝ := (k : ℝ)⁻¹ * rhoKM lurothPMF k m

/-- Definitional unfolding of `lurothQ`. -/
theorem lurothQ_def (k : ℕ) : lurothQ k = fun m ↦ (k : ℝ)⁻¹ * rhoKM lurothPMF k m := by rfl

/-- Evaluation formula for `lurothQ` when `1 ≤ k` and `1 ≤ m`. -/
theorem lurothQ_eq {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    lurothQ k m = ((m : ℝ) - 1) ^ (k - 1) / ((m : ℝ) ^ k * ((m : ℝ) + 1)) := by
  rw [lurothQ, lurothRhoKM_eq hk hm, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]

/-- Base case `Q_1(m) = 1 / (m * (m + 1))` for `1 ≤ m`. -/
theorem lurothQ_one {m : ℕ} (hm : 1 ≤ m) :
    lurothQ 1 m = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
  rw [lurothQ_eq le_rfl hm]; simp

/-- Step relation `Q_{k+1}(m) = (1 - 1 / m) * Q_k(m)` for `1 ≤ k` and `1 ≤ m`. -/
theorem lurothQ_succ {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    lurothQ (k + 1) m = (1 - 1 / (m : ℝ)) * lurothQ k m := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [lurothQ_eq (by omega) hm, lurothQ_eq hk hm, Nat.add_sub_cancel,
    show (m : ℝ) ^ (k + 1) = (m : ℝ) * (m : ℝ) ^ k by rw [pow_succ'],
    show ((m : ℝ) - 1) ^ k = ((m : ℝ) - 1) ^ (k - 1) * ((m : ℝ) - 1) by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]]
  field_simp

/-- Lemma 1 (`lem:partial`): partial-fraction expansion of `Q_k(m)` for `1 ≤ k` and `1 ≤ m`. -/
theorem lurothQ_partial_fraction {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    lurothQ k m =
      (2 : ℝ) ^ (k - 1) * (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) +
        ∑ j ∈ Finset.Icc 2 k,
          (bernoulliTriangle (k - 1) (k - j) : ℝ) * (-1 : ℝ) ^ (j + 1) * (1 / (m : ℝ) ^ j) := by
  have hmain : ∀ n : ℕ, 1 ≤ n →
      lurothQ n m = (2 : ℝ) ^ (n - 1) * (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) +
        ∑ j ∈ Finset.Icc 2 n, lurothCoeff j n * (1 / (m : ℝ) ^ j) := by
    intro n hn; induction n with
    | zero => omega
    | succ n ih =>
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      rcases eq_or_lt_of_le hn with h1 | hlt
      · obtain rfl : n = 0 := by omega
        rw [lurothQ_one hm, show Finset.Icc 2 1 = ∅ from Finset.Icc_eq_empty (by decide)]
        simp only [Nat.sub_self, pow_zero, one_mul, Finset.sum_empty, add_zero]; field_simp; ring
      · have hn1 : 1 ≤ n := Nat.lt_succ_iff.mp hlt
        rw [lurothQ_succ hn1 hm, ih hn1, mul_add]
        have hstep_head : (1 - 1 / (m : ℝ)) *
            ((2 : ℝ) ^ (n - 1) * (1 / (m : ℝ) - 1 / ((m : ℝ) + 1))) =
            (2 : ℝ) ^ n * (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) -
              lurothCoeff 1 n * (1 / (m : ℝ) ^ 2) := by
          rw [lurothCoeff_one hn1, show (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) by
            conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ']]; field_simp; ring
        have hsum_mul : (1 - 1 / (m : ℝ)) *
            (∑ j ∈ Finset.Icc 2 n, lurothCoeff j n * (1 / (m : ℝ) ^ j)) =
            (∑ j ∈ Finset.Icc 2 n, lurothCoeff j n * (1 / (m : ℝ) ^ j)) -
              ∑ j ∈ Finset.Icc 2 n, lurothCoeff j n * (1 / (m : ℝ) ^ (j + 1)) := by
          rw [sub_mul, one_mul, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; field_simp
        have hsum_left : (∑ j ∈ Finset.Icc 2 n, lurothCoeff j n * (1 / (m : ℝ) ^ j)) =
            ∑ j ∈ Finset.Icc 2 (n + 1), lurothCoeff j n * (1 / (m : ℝ) ^ j) := by
          rw [show Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp), lurothCoeff_succ_diag n, zero_mul, zero_add]
        have hsum_right : lurothCoeff 1 n * (1 / (m : ℝ) ^ 2) +
            ∑ j ∈ Finset.Icc 2 n, lurothCoeff j n * (1 / (m : ℝ) ^ (j + 1)) =
            ∑ j ∈ Finset.Icc 2 (n + 1), lurothCoeff (j - 1) n * (1 / (m : ℝ) ^ j) := by
          rw [show lurothCoeff 1 n * (1 / (m : ℝ) ^ 2) +
              ∑ j ∈ Finset.Icc 2 n, lurothCoeff j n * (1 / (m : ℝ) ^ (j + 1)) =
              ∑ j ∈ Finset.Icc 1 n, lurothCoeff j n * (1 / (m : ℝ) ^ (j + 1)) by
            rw [show Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
              Finset.sum_insert (by simp)]]
          refine Finset.sum_bij (fun j _ ↦ j + 1)
            (fun j hj ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega))
            (fun _ _ _ _ h ↦ by omega) (fun j hj ↦ ⟨j - 1, Finset.mem_Icc.mpr
              (by have := Finset.mem_Icc.mp hj; omega), by have := Finset.mem_Icc.mp hj; omega⟩)
            fun _ _ ↦ by simp
        have hcoeff_sum :
            (∑ j ∈ Finset.Icc 2 (n + 1), lurothCoeff j n * (1 / (m : ℝ) ^ j)) -
              ∑ j ∈ Finset.Icc 2 (n + 1), lurothCoeff (j - 1) n * (1 / (m : ℝ) ^ j) =
              ∑ j ∈ Finset.Icc 2 (n + 1), lurothCoeff j (n + 1) * (1 / (m : ℝ) ^ j) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hrec := lurothCoeff_recurrence (j := j) (k := n + 1) (by omega)
            (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
          rw [Nat.add_sub_cancel] at hrec; rw [hrec]; ring
        rw [hstep_head, hsum_mul, hsum_left, Nat.add_sub_cancel]
        linarith [hsum_right, hcoeff_sum]
  rw [hmain k hk]; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [lurothCoeff_def, ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_Icc.mp hj).2 h)]; ring

/-- Theorem 1 (`theorem:rhok`), real statement: explicit formula for `rhoK lurothPMF k`. -/
theorem rhoK_lurothPMF_eq_zeta {k : ℕ} (hk : 1 ≤ k) :
    rhoK lurothPMF k = (k : ℝ) * ((2 : ℝ) ^ (k - 1) + ∑ j ∈ Finset.Icc 2 k,
      (bernoulliTriangle (k - 1) (k - j) : ℝ) * (riemannZeta (j : ℂ)).re *
        (-1 : ℝ) ^ (j + 1)) := by
  have htel : HasSum (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · simp_rw [show ∀ m : ℕ, 1 / ((m : ℝ) + 2) = 1 / (((m + 1 : ℕ) : ℝ) + 1) by
        intro m; push_cast; ring, Finset.sum_range_sub' (fun m : ℕ ↦ 1 / ((m : ℝ) + 1))]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    · exact fun m ↦ sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hzeta : HasSum (fun m : ℕ ↦ ∑ j ∈ Finset.Icc 2 k,
      (bernoulliTriangle (k - 1) (k - j) : ℝ) * (-1 : ℝ) ^ (j + 1) * (1 / ((m : ℝ) + 1) ^ j))
      (∑ j ∈ Finset.Icc 2 k, (bernoulliTriangle (k - 1) (k - j) : ℝ) *
        (riemannZeta (j : ℂ)).re * (-1 : ℝ) ^ (j + 1)) :=
    hasSum_sum fun j hj ↦ by
      simpa [mul_comm, mul_assoc, mul_left_comm] using
        (Harmonic.hasSum_one_div_nat_add_one_pow (Finset.mem_Icc.mp hj).1).mul_left
          ((bernoulliTriangle (k - 1) (k - j) : ℝ) * (-1 : ℝ) ^ (j + 1))
  rw [rhoK_eq_tsum_succ lurothPMF_zero k]
  refine ((((by simpa using htel.mul_left ((2 : ℝ) ^ (k - 1)) : HasSum _ ((2 : ℝ) ^ (k - 1))).add
    hzeta).mul_left (k : ℝ)).congr_fun fun m ↦ ?_).tsum_eq
  have heq := congrArg ((k : ℝ) * ·) (lurothQ_partial_fraction hk (Nat.succ_pos m))
  rw [lurothQ, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))] at heq
  simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using heq

/-- Theorem 1 (`theorem:rhok`), complex statement casting `rhoK lurothPMF k` to `ℂ`. -/
theorem rhoK_lurothPMF_eq_zeta_complex {k : ℕ} (hk : 1 ≤ k) :
    (rhoK lurothPMF k : ℂ) = (k : ℂ) * ((2 : ℂ) ^ (k - 1) + ∑ j ∈ Finset.Icc 2 k,
      (bernoulliTriangle (k - 1) (k - j) : ℂ) * riemannZeta (j : ℂ) * (-1 : ℂ) ^ (j + 1)) := by
  have h := congrArg Complex.ofReal (rhoK_lurothPMF_eq_zeta hk); push_cast at h; rw [h]; congr 2
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [Harmonic.coe_re_riemannZeta_nat (Finset.mem_Icc.mp hj).1]

/-- Theorem 1 (`theorem:rhok`) for `lurothUniqueMaxProb` under `lurothUnitMeasure`. -/
theorem lurothUniqueMaxProb_eq_zeta {k : ℕ} (hk : 1 ≤ k) :
    lurothUniqueMaxProb k = (k : ℝ) * ((2 : ℝ) ^ (k - 1) + ∑ j ∈ Finset.Icc 2 k,
      (bernoulliTriangle (k - 1) (k - j) : ℝ) * (riemannZeta (j : ℂ)).re *
        (-1 : ℝ) ^ (j + 1)) := by
  rw [lurothUniqueMaxProb_eq_rhoK hk, rhoK_lurothPMF_eq_zeta hk]

/-- Theorem 1 (`theorem:rhok`) for any i.i.d. Lüroth sequence `X` on `(Ω, μ)`. -/
theorem measureReal_uniqueMaxEvent_luroth {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℕ} (hX : ProbabilityTheory.IsIIDSample X lurothMeasure μ)
    {k : ℕ} (hk : 1 ≤ k) :
    μ.real (uniqueMaxEvent X k) = (k : ℝ) * ((2 : ℝ) ^ (k - 1) + ∑ j ∈ Finset.Icc 2 k,
      (bernoulliTriangle (k - 1) (k - j) : ℝ) * (riemannZeta (j : ℂ)).re *
        (-1 : ℝ) ^ (j + 1)) :=
  (measureReal_uniqueMaxEvent (p := lurothPMF) (lurothMeasure_def ▸ hX) hk).trans
    (rhoK_lurothPMF_eq_zeta hk)

/-- Asymptotic uniqueness `rhoK lurothPMF k → 1` as `k → ∞`. -/
theorem tendsto_rhoK_lurothPMF : Tendsto (rhoK lurothPMF) atTop (𝓝 1) := by
  refine (tendsto_rhoK_one_iff lurothPMF_zero fun m hm ↦ ?_).mpr ?_
  · rw [lurothTailGE m hm]; positivity
  · refine ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [lurothPMF_toReal_eq hm, lurothTailGE m hm]
    field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)]

/-- Asymptotic uniqueness `lurothUniqueMaxProb k → 1` as `k → ∞`. -/
theorem tendsto_lurothUniqueMaxProb : Tendsto lurothUniqueMaxProb atTop (𝓝 1) :=
  tendsto_rhoK_lurothPMF.congr'
    ((eventually_ge_atTop 1).mono fun _ hk ↦ (lurothUniqueMaxProb_eq_rhoK hk).symm)

/-- Corollary 1 (`cor:zeta`), real form: limit identity relating Bernoulli's triangle and
zeta values `riemannZeta (j : ℂ)`. -/
theorem tendsto_luroth_zeta_sum :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * ((2 : ℝ) ^ (k - 1) + ∑ j ∈ Finset.Icc 2 k,
      (bernoulliTriangle (k - 1) (k - j) : ℝ) * (riemannZeta (j : ℂ)).re *
        (-1 : ℝ) ^ (j + 1))) atTop (𝓝 1) :=
  tendsto_rhoK_lurothPMF.congr'
    ((eventually_ge_atTop 1).mono fun _ hk ↦ rhoK_lurothPMF_eq_zeta hk)

/-- Corollary 1 (`cor:zeta`), complex form: limit identity in `ℂ`. -/
theorem tendsto_luroth_zeta_sum_complex :
    Tendsto (fun k : ℕ ↦ (k : ℂ) * ((2 : ℂ) ^ (k - 1) + ∑ j ∈ Finset.Icc 2 k,
      (bernoulliTriangle (k - 1) (k - j) : ℂ) * riemannZeta (j : ℂ) *
        (-1 : ℂ) ^ (j + 1))) atTop (𝓝 1) :=
  (by simpa only [Complex.ofReal_one, Function.comp_def] using
    (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_rhoK_lurothPMF) :
      Tendsto (fun k : ℕ ↦ (rhoK lurothPMF k : ℂ)) atTop (𝓝 1)).congr'
    ((eventually_ge_atTop 1).mono fun _ hk ↦ rhoK_lurothPMF_eq_zeta_complex hk)

end Papers.arxiv_2110_01132
