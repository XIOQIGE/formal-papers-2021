module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siegfried Hörmann, Thomas Kuenzer, Gregory
   Rice, "Estimating the conditional distribution in functional regression problems",
   arXiv:2105.01412 (v1), https://arxiv.org/abs/2105.01412. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Papers.arxiv_2105_01412.BootstrapConsistency
public import Papers.arxiv_2105_01412.GaussianConsistency
public import Papers.arxiv_2105_01412.Model

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Uniform Consistency over Monotone Families (`p:uniformconv`)

Formalizes Proposition `p:uniformconv` from Section 2.1 of Hörmann, Kuenzer, and Rice
(`arXiv:2105.01412v1`, L366–378, L981–1020): uniform consistency in probability on compact
`[a, b] ⊆ ℝ` and extended-real `[a, b] ⊆ EReal` (for both monotone and antitone families),
together with specializations to `hatPB`, `hatPGaussHilbert`, and `hatPGaussC`, and the `EReal`
bridge helper `exists_tendsto_Ioo_EReal`. Conditional quantile inversion (`cor:unif`) and scalar
transformation quantiles `q_p(T(Y) | X)` live in `Papers.arxiv_2105_01412.ConditionalQuantile`.
-/

namespace Papers.arxiv_2105_01412

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

public section

section Helpers

private lemma condProb_mono
    {H₁ H₂ Ω : Type*} [MeasurableSpace H₁] [MeasurableSpace H₂]
    [StandardBorelSpace H₂] [Nonempty H₂] [MeasurableSpace Ω]
    {Y : Ω → H₂} {X : Ω → H₁} {P : Measure Ω} [IsFiniteMeasure P]
    {A B : Set H₂} (hAB : A ⊆ B) (x : H₁) :
    condProb Y X P A x ≤ condProb Y X P B x := by
  rw [condProb_def, condProb_def]; exact measureReal_mono hAB

private lemma measurable_condProb_Xstar
    {H₁ H₂ Ω : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [StandardBorelSpace H₂] [Nonempty H₂] [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) {A : Set H₂} (hA : MeasurableSet A) :
    Measurable (fun ω ↦ condProb M.Ystar M.Xstar P A (M.Xstar ω)) := by
  simp_rw [condProb_def, Measure.real_def]
  exact ((ProbabilityTheory.condDistrib M.Ystar M.Xstar P).measurable_coe hA |>.comp
    M.measurable_Xstar).ennreal_toReal

private lemma tendsto_finset_sum_ennreal_zero
    {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ≥0∞}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_measure_le_one_div_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → ℝ} (hf_meas : AEMeasurable f P) (hf_pos : ∀ᵐ ω ∂P, 0 < f ω) :
    Tendsto (fun m : ℕ ↦ P {ω | f ω ≤ 1 / (m + 1 : ℝ)}) atTop (𝓝 0) := by
  let G : ℕ → Set Ω := fun m ↦ {ω | f ω ≤ 1 / (m + 1 : ℝ)}
  have hG_meas : ∀ m, NullMeasurableSet (G m) P := fun m ↦
    hf_meas.nullMeasurable measurableSet_Iic
  have hanti : Antitone G := fun i j hij ω hω ↦
    hω.trans (one_div_le_one_div_of_le (Nat.cast_add_one_pos (α := ℝ) i)
      (add_le_add (Nat.cast_le.mpr hij) le_rfl))
  have hnull : P (⋂ m, G m) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hf_pos)
    intro hpos; obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
    exact hm.not_ge (Set.mem_iInter.mp hω m)
  have ht := tendsto_measure_iInter_atTop hG_meas hanti ⟨0, measure_ne_top P _⟩
  rwa [hnull] at ht

private lemma tendstoInMeasure_neg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (h : TendstoInMeasure P f atTop g) :
    TendstoInMeasure P (fun n ω ↦ -f n ω) atTop (fun ω ↦ -g ω) := by
  rw [tendstoInMeasure_iff_dist] at h ⊢
  exact fun δ hδ ↦ by simpa only [dist_neg_neg] using h δ hδ

private lemma bddAbove_abs_sub_Icc_of_monotone
    {α : Type*} [LinearOrder α] {a b : α} {f g : α → ℝ}
    (hf : MonotoneOn f (Set.Icc a b)) (hg : MonotoneOn g (Set.Icc a b)) :
    BddAbove (Set.range fun ξ : Set.Icc a b ↦ |f ξ.1 - g ξ.1|) := by
  refine ⟨|f a| + |f b| + |g a| + |g b|, ?_⟩
  rintro _ ⟨⟨ξ, hξ⟩, rfl⟩
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hξ.1.trans hξ.2⟩
  have hb : b ∈ Set.Icc a b := ⟨hξ.1.trans hξ.2, le_rfl⟩
  exact abs_le.mpr
    ⟨by linarith [hf ha hξ hξ.1, hg hξ hb hξ.2, neg_abs_le (f a), le_abs_self (g b),
        abs_nonneg (f b), abs_nonneg (g a)],
      by linarith [hf hξ hb hξ.2, hg ha hξ hξ.1, le_abs_self (f b), neg_abs_le (g a),
        abs_nonneg (f a), abs_nonneg (g b)]⟩

private lemma tendstoInMeasure_iSup_of_exists
    {α Ω : Type*} [LinearOrder α] [MeasurableSpace Ω] {P : Measure Ω}
    {a b : α} (hab : a ≤ b) {W : α → Ω → ℝ} {hatP : ℕ → Ω → α → ℝ}
    (hW_mono : ∀ᵐ ω ∂P, MonotoneOn (fun ξ ↦ W ξ ω) (Set.Icc a b))
    (hhatP_mono : ∀ n ω, MonotoneOn (hatP n ω) (Set.Icc a b))
    (hex : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P {ω | ∃ ξ ∈ Set.Icc a b, ε ≤ |hatP n ω ξ - W ξ ω|}) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ ⨆ ξ : Set.Icc a b, |hatP n ω ξ.1 - W ξ.1 ω|) atTop 0 := by
  rw [tendstoInMeasure_iff_dist]; intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hex (ε / 2) (half_pos hε))
    (fun _ ↦ bot_le) fun n ↦ ?_
  have hne : Nonempty (Set.Icc a b) := ⟨⟨a, Set.left_mem_Icc.mpr hab⟩⟩
  let Ωm : Set Ω := {ω | MonotoneOn (fun ξ ↦ W ξ ω) (Set.Icc a b)}
  have hsub : {ω | ε ≤ dist (⨆ ξ : Set.Icc a b, |hatP n ω ξ.1 - W ξ.1 ω|) 0} ⊆
      Ωmᶜ ∪ {ω | ∃ ξ ∈ Set.Icc a b, ε / 2 ≤ |hatP n ω ξ - W ξ ω|} := fun ω hω ↦ by
    by_cases hωm : ω ∈ Ωm
    · refine Or.inr ?_
      have hnn : 0 ≤ ⨆ ξ : Set.Icc a b, |hatP n ω ξ.1 - W ξ.1 ω| := (abs_nonneg _).trans
        (le_ciSup (bddAbove_abs_sub_Icc_of_monotone (hhatP_mono n ω) hωm)
          ⟨a, Set.left_mem_Icc.mpr hab⟩)
      change ε ≤ dist (⨆ ξ : Set.Icc a b, |hatP n ω ξ.1 - W ξ.1 ω|) 0 at hω
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hω
      by_contra hno; simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hno
      linarith [ciSup_le fun ξ : Set.Icc a b ↦ (hno ξ.1 ξ.2).le]
    · exact Or.inl hωm
  calc P {ω | ε ≤ dist (⨆ ξ : Set.Icc a b, |hatP n ω ξ.1 - W ξ.1 ω|) 0}
      ≤ P Ωmᶜ + P {ω | ∃ ξ ∈ Set.Icc a b, ε / 2 ≤ |hatP n ω ξ - W ξ ω|} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ = P {ω | ∃ ξ ∈ Set.Icc a b, ε / 2 ≤ |hatP n ω ξ - W ξ ω|} := by
        rw [show P Ωmᶜ = 0 from ae_iff.mp hW_mono, zero_add]

private lemma tendstoInMeasure_iSup_of_exists_antitone
    {α Ω : Type*} [LinearOrder α] [MeasurableSpace Ω] {P : Measure Ω}
    {a b : α} (hab : a ≤ b) {W : α → Ω → ℝ} {hatP : ℕ → Ω → α → ℝ}
    (hW_anti : ∀ᵐ ω ∂P, AntitoneOn (fun ξ ↦ W ξ ω) (Set.Icc a b))
    (hhatP_anti : ∀ n ω, AntitoneOn (hatP n ω) (Set.Icc a b))
    (hex : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P {ω | ∃ ξ ∈ Set.Icc a b, ε ≤ |hatP n ω ξ - W ξ ω|}) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ ⨆ ξ : Set.Icc a b, |hatP n ω ξ.1 - W ξ.1 ω|) atTop 0 := by
  simpa only [neg_sub_neg, abs_sub_comm] using tendstoInMeasure_iSup_of_exists hab
    (W := fun ξ ω ↦ -W ξ ω) (hatP := fun n ω ξ ↦ -hatP n ω ξ)
    (hW_anti.mono fun _ h ↦ h.neg) (fun n ω ↦ (hhatP_anti n ω).neg)
    (fun ε hε ↦ by simpa only [neg_sub_neg, abs_sub_comm] using hex ε hε)

end Helpers

section UniformConvCompact

private noncomputable def dyadicGrid (a b : ℝ) (m j : ℕ) : ℝ :=
  a + (j : ℝ) / ((2 ^ m : ℕ) : ℝ) * (b - a)

private lemma dyadicGrid_mem_Icc {a b : ℝ} (hab : a ≤ b) (m j : ℕ) (hj : j ≤ 2 ^ m) :
    dyadicGrid a b m j ∈ Set.Icc a b := by
  have hpow : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hj1 : (j : ℝ) / ((2 ^ m : ℕ) : ℝ) ≤ 1 := (div_le_one hpow).mpr (by exact_mod_cast hj)
  exact ⟨by unfold dyadicGrid; linarith [mul_nonneg (div_nonneg (Nat.cast_nonneg j) hpow.le) hba],
    by unfold dyadicGrid; linarith [mul_le_mul_of_nonneg_right hj1 hba]⟩

private lemma dyadicGrid_mono {a b : ℝ} (hab : a ≤ b) (m : ℕ) {i j : ℕ} (hij : i ≤ j) :
    dyadicGrid a b m i ≤ dyadicGrid a b m j := by
  have hpow : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  unfold dyadicGrid; linarith [mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hpow.le) (sub_nonneg.mpr hab)]

private lemma dyadicGrid_double (a b : ℝ) (m j : ℕ) :
    dyadicGrid a b (m + 1) (2 * j) = dyadicGrid a b m j := by
  have hne : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
  unfold dyadicGrid; push_cast [pow_succ]; field_simp

private lemma dyadicGrid_step_dist {a b : ℝ} (hab : a ≤ b) (m j : ℕ) :
    dist (dyadicGrid a b m (j + 1)) (dyadicGrid a b m j) = (b - a) / ((2 ^ m : ℕ) : ℝ) := by
  have hpow : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  unfold dyadicGrid; rw [Real.dist_eq, show (a + ((j + 1 : ℕ) : ℝ) / ((2 ^ m : ℕ) : ℝ) * (b - a)) -
    (a + (j : ℝ) / ((2 ^ m : ℕ) : ℝ) * (b - a)) = (b - a) / ((2 ^ m : ℕ) : ℝ) by
      push_cast; field_simp; ring, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) hpow.le)]

private lemma exists_dyadicGrid_cell {a b : ℝ} (hab : a ≤ b) (m : ℕ) {ξ : ℝ}
    (hξ : ξ ∈ Set.Icc a b) :
    ∃ i : Fin (2 ^ m), dyadicGrid a b m i.1 ≤ ξ ∧ ξ ≤ dyadicGrid a b m (i.1 + 1) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ⟨⟨0, by positivity⟩, by simp [dyadicGrid, le_antisymm hξ.2 hξ.1],
      by simp [dyadicGrid, le_antisymm hξ.2 hξ.1]⟩
  · have hba : 0 < b - a := sub_pos.mpr hlt
    have hpow : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
    by_cases hξb : ξ = b
    · subst hξb; have hpos : 0 < 2 ^ m := by positivity
      refine ⟨⟨2 ^ m - 1, Nat.sub_lt hpos Nat.one_pos⟩,
        (dyadicGrid_mem_Icc hab m (2 ^ m - 1) (Nat.sub_le _ _)).2, ?_⟩
      rw [Nat.sub_add_cancel hpos, dyadicGrid, div_self hpow.ne', one_mul, add_sub_cancel]
    · let t : ℝ := ((2 ^ m : ℕ) : ℝ) * ((ξ - a) / (b - a))
      have ht0 : 0 ≤ t := mul_nonneg hpow.le (div_nonneg (sub_nonneg.mpr hξ.1) hba.le)
      have htlt : t < ((2 ^ m : ℕ) : ℝ) := (mul_lt_iff_lt_one_right hpow).mpr
        ((div_lt_one hba).mpr (sub_lt_sub_right (lt_of_le_of_ne hξ.2 hξb) a))
      have hteq : (ξ - a) / (b - a) * ((2 ^ m : ℕ) : ℝ) = t := by dsimp only [t]; ring
      refine ⟨⟨Nat.floor t, (Nat.floor_lt ht0).mpr htlt⟩, ?_, ?_⟩ <;> unfold dyadicGrid
      · have h1 : (Nat.floor t : ℝ) / ((2 ^ m : ℕ) : ℝ) ≤ (ξ - a) / (b - a) :=
          (div_le_iff₀ hpow).mpr (by linarith [Nat.floor_le ht0])
        linarith [(le_div_iff₀ hba).mp h1]
      · have h1 : (ξ - a) / (b - a) < ((Nat.floor t + 1 : ℕ) : ℝ) / ((2 ^ m : ℕ) : ℝ) :=
          (lt_div_iff₀ hpow).mpr (by
            rw [Nat.cast_add, Nat.cast_one]; linarith [Nat.lt_floor_add_one t])
        linarith [(div_lt_iff₀ hba).mp h1]

private lemma tendsto_measure_dyadic_bad
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {a b : ℝ} (hab : a ≤ b) {W : ℝ → Ω → ℝ}
    (hW_meas : ∀ ξ ∈ Set.Icc a b, AEMeasurable (W ξ) P)
    (hW_mono : ∀ᵐ ω ∂P, MonotoneOn (fun ξ ↦ W ξ ω) (Set.Icc a b))
    (hW_cont : ∀ᵐ ω ∂P, ContinuousOn (fun ξ ↦ W ξ ω) (Set.Icc a b))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun m : ℕ ↦ P ({ω | MonotoneOn (fun ξ ↦ W ξ ω) (Set.Icc a b)} ∩
      ⋃ i : Fin (2 ^ m),
        {ω | δ < W (dyadicGrid a b m (i.1 + 1)) ω - W (dyadicGrid a b m i.1) ω}))
      atTop (𝓝 0) := by
  let G : ℕ → Set Ω := fun m ↦ {ω | MonotoneOn (fun ξ ↦ W ξ ω) (Set.Icc a b)} ∩
    ⋃ i : Fin (2 ^ m), {ω | δ < W (dyadicGrid a b m (i.1 + 1)) ω - W (dyadicGrid a b m i.1) ω}
  have hG_meas : ∀ m, NullMeasurableSet (G m) P := fun m ↦
    ((NullMeasurableSet.of_null (ae_iff.mp hW_mono)).of_compl).inter
      (NullMeasurableSet.iUnion fun i ↦
        ((hW_meas _ (dyadicGrid_mem_Icc hab m (i.1 + 1) (Nat.succ_le_of_lt i.2))).sub
          (hW_meas _ (dyadicGrid_mem_Icc hab m i.1 i.2.le))).nullMeasurable measurableSet_Ioi)
  have hG_anti : Antitone G := antitone_nat_of_succ_le fun m ω ⟨hmono, hmem⟩ ↦ ⟨hmono, by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
    have hj : i.1 / 2 < 2 ^ m := Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using i.2)
    have hle2 : i.1 + 1 ≤ 2 * (i.1 / 2 + 1) := by omega
    refine Set.mem_iUnion.mpr ⟨⟨i.1 / 2, hj⟩, ?_⟩
    have hW1 := hmono (dyadicGrid_mem_Icc hab m (i.1 / 2) hj.le)
      (dyadicGrid_mem_Icc hab (m + 1) i.1 i.2.le) (by
        rw [← dyadicGrid_double a b m (i.1 / 2)]
        exact dyadicGrid_mono hab (m + 1) (Nat.mul_div_le i.1 2))
    have hW2 := hmono (dyadicGrid_mem_Icc hab (m + 1) (i.1 + 1) (Nat.succ_le_of_lt i.2))
      (dyadicGrid_mem_Icc hab m (i.1 / 2 + 1) (Nat.succ_le_of_lt hj)) (by
        rw [← dyadicGrid_double a b m (i.1 / 2 + 1)]
        exact dyadicGrid_mono hab (m + 1) hle2)
    change δ < W (dyadicGrid a b (m + 1) (i.1 + 1)) ω - W (dyadicGrid a b (m + 1) i.1) ω at hi
    change δ < W (dyadicGrid a b m (i.1 / 2 + 1)) ω - W (dyadicGrid a b m (i.1 / 2)) ω; linarith⟩
  have hnull : P (⋂ m, G m) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hW_cont)
    intro hcont
    obtain ⟨γ, hγ, hγs⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hcont) δ hδ
    have htend : Tendsto (fun m : ℕ ↦ (b - a) / ((2 ^ m : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop (by
        simpa [Nat.cast_pow] using tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    obtain ⟨m, hm⟩ := ((tendsto_order.mp htend).2 γ hγ).exists
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hω m).2
    have hW := hγs _ (dyadicGrid_mem_Icc hab m (i.1 + 1) (Nat.succ_le_of_lt i.2))
      _ (dyadicGrid_mem_Icc hab m i.1 i.2.le) (by rwa [dyadicGrid_step_dist hab m i.1])
    rw [Real.dist_eq] at hW
    change δ < W (dyadicGrid a b m (i.1 + 1)) ω - W (dyadicGrid a b m i.1) ω at hi
    linarith [le_abs_self (W (dyadicGrid a b m (i.1 + 1)) ω - W (dyadicGrid a b m i.1) ω)]
  have ht := tendsto_measure_iInter_atTop hG_meas hG_anti ⟨0, measure_ne_top P _⟩
  rwa [hnull] at ht

section ProcessCompact
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {a b : ℝ} (hab : a ≤ b) {W : ℝ → Ω → ℝ} {hatP : ℕ → Ω → ℝ → ℝ}
  (hW_meas : ∀ ξ ∈ Set.Icc a b, AEMeasurable (W ξ) P)
  (hW_mono : ∀ᵐ ω ∂P, MonotoneOn (fun ξ ↦ W ξ ω) (Set.Icc a b))
  (hW_cont : ∀ᵐ ω ∂P, ContinuousOn (fun ξ ↦ W ξ ω) (Set.Icc a b))
  (hhatP_mono : ∀ n ω, MonotoneOn (hatP n ω) (Set.Icc a b))
  (htend : ∀ ξ ∈ Set.Icc a b, TendstoInMeasure P (fun n ω ↦ hatP n ω ξ) atTop (W ξ))
include hab hW_meas hW_mono hW_cont hhatP_mono htend

/-- **Proposition `p:uniformconv` (abstract monotone process, uniform event bound on `[a, b]`).** -/
theorem tendsto_measure_exists_Icc_of_monotone_process {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P {ω | ∃ ξ ∈ Set.Icc a b, ε ≤ |hatP n ω ξ - W ξ ω|}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]; intro η hη
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨m, hm⟩ := ((ENNReal.tendsto_nhds_zero.mp
    (tendsto_measure_dyadic_bad hab hW_meas hW_mono hW_cont (half_pos hε))) (η / 2) hη2).exists
  have hsum : Tendsto (fun n ↦ ∑ j : Fin (2 ^ m + 1),
      P {ω | ε / 2 ≤ |hatP n ω (dyadicGrid a b m j.1) - W (dyadicGrid a b m j.1) ω|})
      atTop (𝓝 0) :=
    tendsto_finset_sum_ennreal_zero Finset.univ fun j _ ↦ by
      simpa only [Real.dist_eq] using (tendstoInMeasure_iff_dist.mp
        (htend _ (dyadicGrid_mem_Icc hab m j.1 (Nat.lt_succ_iff.mp j.2)))) (ε / 2) (half_pos hε)
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp hsum) (η / 2) hη2] with n hn
  let Ωm : Set Ω := {ω | MonotoneOn (fun ξ ↦ W ξ ω) (Set.Icc a b)}
  let BadG : Set Ω := Ωm ∩ ⋃ i : Fin (2 ^ m),
    {ω | ε / 2 < W (dyadicGrid a b m (i.1 + 1)) ω - W (dyadicGrid a b m i.1) ω}
  let BadP : Set Ω := ⋃ j : Fin (2 ^ m + 1),
    {ω | ε / 2 ≤ |hatP n ω (dyadicGrid a b m j.1) - W (dyadicGrid a b m j.1) ω|}
  have hsub : {ω | ∃ ξ ∈ Set.Icc a b, ε ≤ |hatP n ω ξ - W ξ ω|} ⊆ Ωmᶜ ∪ BadG ∪ BadP := by
    rintro ω ⟨ξ, hξ, hξ_ge⟩
    by_cases hωm : ω ∈ Ωm
    · by_cases hbg : ω ∈ BadG
      · exact Or.inl (Or.inr hbg)
      · refine Or.inr ?_; by_contra hbp
        obtain ⟨i, hi_le, hi_ge⟩ := exists_dyadicGrid_cell hab m hξ
        have hg0 := dyadicGrid_mem_Icc hab m i.1 i.2.le
        have hg1 := dyadicGrid_mem_Icc hab m (i.1 + 1) (Nat.succ_le_of_lt i.2)
        have hstep : W (dyadicGrid a b m (i.1 + 1)) ω - W (dyadicGrid a b m i.1) ω ≤ ε / 2 :=
          not_lt.mp fun hgt ↦ hbg ⟨hωm, Set.mem_iUnion.mpr ⟨i, hgt⟩⟩
        have hpt0 : |hatP n ω (dyadicGrid a b m i.1) - W (dyadicGrid a b m i.1) ω| < ε / 2 :=
          not_le.mp fun hge ↦ hbp (Set.mem_iUnion.mpr ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, hge⟩)
        have hpt1 :
            |hatP n ω (dyadicGrid a b m (i.1 + 1)) - W (dyadicGrid a b m (i.1 + 1)) ω| < ε / 2 :=
          not_le.mp fun hge ↦ hbp (Set.mem_iUnion.mpr ⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, hge⟩)
        have hP0 := hhatP_mono n ω hg0 hξ hi_le; have hP1 := hhatP_mono n ω hξ hg1 hi_ge
        have hW0 : W (dyadicGrid a b m i.1) ω ≤ W ξ ω := hωm hg0 hξ hi_le
        have hW1 : W ξ ω ≤ W (dyadicGrid a b m (i.1 + 1)) ω := hωm hξ hg1 hi_ge
        have hlt : |hatP n ω ξ - W ξ ω| < ε :=
          abs_lt.mpr ⟨by linarith [(abs_lt.mp hpt0).1], by linarith [(abs_lt.mp hpt1).2]⟩
        linarith
    · exact Or.inl (Or.inl hωm)
  calc P {ω | ∃ ξ ∈ Set.Icc a b, ε ≤ |hatP n ω ξ - W ξ ω|}
      ≤ (P Ωmᶜ + P BadG) + P BadP :=
        ((measure_mono hsub).trans (measure_union_le _ _)).trans
          (add_le_add (measure_union_le _ _) le_rfl)
    _ = P BadG + P BadP := by rw [show P Ωmᶜ = 0 from ae_iff.mp hW_mono, zero_add]
    _ ≤ η / 2 + η / 2 := add_le_add hm ((measure_iUnion_fintype_le P _).trans hn)
    _ = η := ENNReal.add_halves η

/-- **Proposition `p:uniformconv` (abstract monotone process on `[a, b]`, subtype `⨆` form).** -/
theorem tendstoInMeasure_iSup_Icc_of_monotone_process :
    TendstoInMeasure P (fun n ω ↦ ⨆ ξ : Set.Icc a b, |hatP n ω ξ.1 - W ξ.1 ω|) atTop 0 :=
  tendstoInMeasure_iSup_of_exists hab hW_mono hhatP_mono fun _ hε ↦
    tendsto_measure_exists_Icc_of_monotone_process hab hW_meas hW_mono hW_cont hhatP_mono htend hε

/-- **Proposition `p:uniformconv` (abstract monotone process on `[a, b]`, bounded `⨆` form).** -/
theorem tendstoInMeasure_biSup_Icc_of_monotone_process :
    TendstoInMeasure P (fun n ω ↦ ⨆ ξ ∈ Set.Icc a b, |hatP n ω ξ - W ξ ω|) atTop 0 := by
  refine (tendstoInMeasure_iSup_Icc_of_monotone_process hab hW_meas hW_mono hW_cont hhatP_mono
    htend).congr_left fun n ↦ ?_
  filter_upwards [hW_mono] with ω hωm
  have hbdd := bddAbove_abs_sub_Icc_of_monotone (hhatP_mono n ω) hωm
  have hne : Nonempty (Set.Icc a b) := ⟨⟨a, Set.left_mem_Icc.mpr hab⟩⟩
  have houter : BddAbove (Set.range fun ξ : ℝ ↦ ⨆ (_ : ξ ∈ Set.Icc a b), |hatP n ω ξ - W ξ ω|) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M, ?_⟩; rintro _ ⟨ξ, rfl⟩; dsimp only
    by_cases hξ : ξ ∈ Set.Icc a b
    · rw [ciSup_pos hξ]; exact hM ⟨⟨ξ, hξ⟩, rfl⟩
    · rw [ciSup_neg hξ, Real.sSup_empty]
      exact (abs_nonneg _).trans (hM ⟨⟨a, Set.left_mem_Icc.mpr hab⟩, rfl⟩)
  refine le_antisymm
    (ciSup_le fun ξ ↦ le_trans (by rw [ciSup_pos ξ.2]) (le_ciSup houter ξ.1))
    (ciSup_le fun ξ ↦ by
      by_cases hξ : ξ ∈ Set.Icc a b
      · rw [ciSup_pos hξ]; exact le_ciSup hbdd ⟨ξ, hξ⟩
      · rw [ciSup_neg hξ, Real.sSup_empty]
        exact (abs_nonneg _).trans (le_ciSup hbdd ⟨a, Set.left_mem_Icc.mpr hab⟩))
end ProcessCompact

section CondProbCompact
variable {H₁ H₂ Ω : Type*}
  [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [MeasurableSpace H₂] [BorelSpace H₂]
  [StandardBorelSpace H₂] [Nonempty H₂] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) {a b : ℝ} (hab : a ≤ b)
  {A : ℝ → Set H₂} (hA_meas : ∀ ξ ∈ Set.Icc a b, MeasurableSet (A ξ))

section CondProbCompactMono
variable (hA_mono : MonotoneOn A (Set.Icc a b))
  {hatP : ℕ → Ω → ℝ → ℝ} (hhatP_mono : ∀ n ω, MonotoneOn (hatP n ω) (Set.Icc a b))
  (hW_cont : ∀ᵐ ω ∂P,
    ContinuousOn (fun ξ ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (Set.Icc a b))
  (htend : ∀ ξ ∈ Set.Icc a b, TendstoInMeasure P (fun n ω ↦ hatP n ω ξ) atTop
    (fun ω ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)))
include hab hA_meas hA_mono hhatP_mono hW_cont htend

/-- **Proposition `p:uniformconv` (compact `[a, b]`, increasing sets, uniform event bound).** -/
theorem tendsto_measure_exists_Icc_of_monotone {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P {ω | ∃ ξ ∈ Set.Icc a b,
      ε ≤ |hatP n ω ξ - condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)|}) atTop (𝓝 0) :=
  tendsto_measure_exists_Icc_of_monotone_process hab
    (W := fun ξ ω ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (hatP := hatP)
    (fun ξ hξ ↦ (measurable_condProb_Xstar M (hA_meas ξ hξ)).aemeasurable)
    (Eventually.of_forall fun ω _ h₁ _ h₂ hle ↦ condProb_mono (hA_mono h₁ h₂ hle) (M.Xstar ω))
    hW_cont hhatP_mono htend hε

/-- **Proposition `p:uniformconv` (compact `[a, b]`, increasing sets, `⨆` form).** -/
theorem tendstoInMeasure_iSup_Icc_of_monotone :
    TendstoInMeasure P (fun n ω ↦ ⨆ ξ : Set.Icc a b,
      |hatP n ω ξ.1 - condProb M.Ystar M.Xstar P (A ξ.1) (M.Xstar ω)|) atTop 0 :=
  tendstoInMeasure_iSup_of_exists hab
    (W := fun ξ ω ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (hatP := hatP)
    (Eventually.of_forall fun ω _ h₁ _ h₂ hle ↦ condProb_mono (hA_mono h₁ h₂ hle) (M.Xstar ω))
    hhatP_mono fun _ hε ↦
      tendsto_measure_exists_Icc_of_monotone M hab hA_meas hA_mono hhatP_mono hW_cont htend hε

/-- **Proposition `p:uniformconv` (compact `[a, b]`, increasing sets, bounded `⨆` form).** -/
theorem tendstoInMeasure_biSup_Icc_of_monotone :
    TendstoInMeasure P (fun n ω ↦ ⨆ ξ ∈ Set.Icc a b,
      |hatP n ω ξ - condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)|) atTop 0 :=
  tendstoInMeasure_biSup_Icc_of_monotone_process hab
    (W := fun ξ ω ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (hatP := hatP)
    (fun ξ hξ ↦ (measurable_condProb_Xstar M (hA_meas ξ hξ)).aemeasurable)
    (Eventually.of_forall fun ω _ h₁ _ h₂ hle ↦ condProb_mono (hA_mono h₁ h₂ hle) (M.Xstar ω))
    hW_cont hhatP_mono htend
end CondProbCompactMono

section CondProbCompactAnti
variable (hA_anti : AntitoneOn A (Set.Icc a b))
  {hatP : ℕ → Ω → ℝ → ℝ} (hhatP_anti : ∀ n ω, AntitoneOn (hatP n ω) (Set.Icc a b))
  (hW_cont : ∀ᵐ ω ∂P,
    ContinuousOn (fun ξ ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (Set.Icc a b))
  (htend : ∀ ξ ∈ Set.Icc a b, TendstoInMeasure P (fun n ω ↦ hatP n ω ξ) atTop
    (fun ω ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)))
include hab hA_meas hA_anti hhatP_anti hW_cont htend

/-- **Proposition `p:uniformconv` (compact `[a, b]`, decreasing sets, uniform event bound).** -/
theorem tendsto_measure_exists_Icc_of_antitone {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P {ω | ∃ ξ ∈ Set.Icc a b,
      ε ≤ |hatP n ω ξ - condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)|}) atTop (𝓝 0) := by
  simpa only [neg_sub_neg, abs_sub_comm] using tendsto_measure_exists_Icc_of_monotone_process hab
    (W := fun ξ ω ↦ -condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω))
    (hatP := fun n ω ξ ↦ -hatP n ω ξ)
    (fun ξ hξ ↦ (measurable_condProb_Xstar M (hA_meas ξ hξ)).aemeasurable.neg)
    (Eventually.of_forall fun ω _ h₁ _ h₂ hle ↦
      neg_le_neg (condProb_mono (hA_anti h₁ h₂ hle) (M.Xstar ω)))
    (hW_cont.mono fun _ hω ↦ hω.neg) (fun n ω ↦ (hhatP_anti n ω).neg)
    (fun ξ hξ ↦ tendstoInMeasure_neg (htend ξ hξ)) hε

/-- **Proposition `p:uniformconv` (compact `[a, b]`, decreasing sets, `⨆` form).** -/
theorem tendstoInMeasure_iSup_Icc_of_antitone :
    TendstoInMeasure P (fun n ω ↦ ⨆ ξ : Set.Icc a b,
      |hatP n ω ξ.1 - condProb M.Ystar M.Xstar P (A ξ.1) (M.Xstar ω)|) atTop 0 :=
  tendstoInMeasure_iSup_of_exists_antitone hab
    (W := fun ξ ω ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (hatP := hatP)
    (Eventually.of_forall fun ω _ h₁ _ h₂ hle ↦ condProb_mono (hA_anti h₁ h₂ hle) (M.Xstar ω))
    hhatP_anti fun _ hε ↦
      tendsto_measure_exists_Icc_of_antitone M hab hA_meas hA_anti hhatP_anti hW_cont htend hε
end CondProbCompactAnti
end CondProbCompact
end UniformConvCompact

section UniformConvEReal

private noncomputable def erealToReal (ξ : EReal) : ℝ :=
  if ξ = ⊥ then -1 else if ξ = ⊤ then 1 else ξ.toReal / (1 + |ξ.toReal|)

private noncomputable def realToEReal (t : ℝ) : EReal :=
  if t ≤ -1 then ⊥ else if 1 ≤ t then ⊤ else ((t / (1 - |t|) : ℝ) : EReal)

private lemma real_div_one_add_abs_mem_Ioo (x : ℝ) : x / (1 + |x|) ∈ Set.Ioo (-1 : ℝ) 1 :=
  ⟨(lt_div_iff₀ (by positivity)).mpr (by linarith [neg_abs_le x]),
    (div_lt_iff₀ (by positivity)).mpr (by linarith [le_abs_self x])⟩

private lemma realToEReal_of_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    realToEReal t = ((t / (1 - |t|) : ℝ) : EReal) := by
  rw [realToEReal, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht.1),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht.2)]

private lemma erealToReal_mem_Icc (ξ : EReal) : erealToReal ξ ∈ Set.Icc (-1 : ℝ) 1 := by
  induction ξ with
  | bot | top => simp [erealToReal]
  | coe x => simpa [erealToReal] using Set.Ioo_subset_Icc_self (real_div_one_add_abs_mem_Ioo x)

private lemma erealToReal_strictMono : StrictMono erealToReal := fun a b hab ↦ by
  induction a with
  | bot => induction b with
    | bot => exact absurd hab (lt_irrefl _)
    | top => simp [erealToReal]
    | coe y => simpa [erealToReal] using (real_div_one_add_abs_mem_Ioo y).1
  | top => exact absurd hab (not_lt_of_ge le_top)
  | coe x => induction b with
    | bot => exact absurd hab (not_lt_of_ge bot_le)
    | top => simpa [erealToReal] using (real_div_one_add_abs_mem_Ioo x).2
    | coe y =>
      simp only [erealToReal, EReal.coe_ne_bot, EReal.coe_ne_top, ↓reduceIte, EReal.toReal_coe]
      have hxy := EReal.coe_lt_coe_iff.mp hab
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
      · rw [abs_of_nonneg hx, abs_of_nonneg hy]; nlinarith
      · linarith
      · rw [abs_of_neg hx, abs_of_nonneg hy]; nlinarith
      · rw [abs_of_neg hx, abs_of_neg hy]; nlinarith

private lemma realToEReal_erealToReal (ξ : EReal) : realToEReal (erealToReal ξ) = ξ := by
  induction ξ with
  | bot | top => simp [erealToReal, realToEReal]
  | coe x =>
    have hx : 0 < 1 + |x| := by positivity
    simp only [erealToReal, EReal.coe_ne_bot, EReal.coe_ne_top, ↓reduceIte, EReal.toReal_coe]
    rw [realToEReal_of_Ioo (real_div_one_add_abs_mem_Ioo x)]
    congr 1; rw [abs_div, abs_of_pos hx]; field_simp; ring

private lemma realToEReal_mono : Monotone realToEReal := fun s t hst ↦ by
  by_cases hs : s ≤ -1
  · simp [realToEReal, hs]
  · by_cases ht : 1 ≤ t
    · simp [realToEReal, ht, (by linarith : ¬ t ≤ -1)]
    · have hsI : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨not_le.mp hs, hst.trans_lt (not_le.mp ht)⟩
      have htI : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hsI.1.trans_le hst, not_le.mp ht⟩
      rw [realToEReal_of_Ioo hsI, realToEReal_of_Ioo htI, EReal.coe_le_coe_iff,
        div_le_div_iff₀ (sub_pos.mpr (abs_lt.mpr hsI)) (sub_pos.mpr (abs_lt.mpr htI))]
      rcases le_or_gt 0 s with hs0 | hs0 <;> rcases le_or_gt 0 t with ht0 | ht0
      · rw [abs_of_nonneg hs0, abs_of_nonneg ht0]; nlinarith
      · linarith
      · rw [abs_of_neg hs0, abs_of_nonneg ht0]; nlinarith
      · rw [abs_of_neg hs0, abs_of_neg ht0]; nlinarith

private lemma realToEReal_neg (t : ℝ) : realToEReal (-t) = -realToEReal t := by
  by_cases h1 : t ≤ -1
  · simp [realToEReal, h1, (by linarith : 1 ≤ -t), (by linarith : ¬ -t ≤ -1)]
  · by_cases h2 : 1 ≤ t
    · simp [realToEReal, h1, h2, (by linarith : -t ≤ -1)]
    · simp [realToEReal, h1, h2, (by linarith : ¬ -t ≤ -1), (by linarith : ¬ 1 ≤ -t), neg_div]

private lemma continuousOn_realToEReal : ContinuousOn realToEReal (Set.Icc (-1 : ℝ) 1) := by
  have h1v : realToEReal 1 = ⊤ := by simp [realToEReal]
  have hm1v : realToEReal (-1) = ⊥ := by simp [realToEReal]
  have htop : ∀ M : ℝ, ∀ᶠ t in 𝓝[Set.Icc (-1 : ℝ) 1] 1, (M : EReal) < realToEReal t := fun M ↦ by
    let M' : ℝ := max M 0 + 2
    have hM' : 0 < M' := by positivity
    have hδle : 1 / M' ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by dsimp only [M']; linarith [le_max_right M 0])
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith [div_pos one_pos hM'] :
      1 - 1 / M' < 1) (by norm_num : (1 : ℝ) < 2)), self_mem_nhdsWithin] with t ht htIcc
    rcases eq_or_lt_of_le htIcc.2 with rfl | htlt
    · rw [h1v]; exact EReal.coe_lt_top M
    · have ht0 : 0 < t := by linarith [ht.1]
      rw [realToEReal_of_Ioo ⟨by linarith, htlt⟩, EReal.coe_lt_coe_iff, abs_of_pos ht0,
        lt_div_iff₀ (sub_pos.mpr htlt)]
      have h1 := mul_le_mul_of_nonneg_right (le_max_left M 0) (sub_pos.mpr htlt).le
      have h2 := mul_le_mul_of_nonneg_left (by linarith [ht.1] : 1 - t ≤ 1 / M') (le_max_right M 0)
      have h3 : (max M 0 + 1) / M' < 1 := (div_lt_one hM').mpr (by dsimp only [M']; linarith)
      linarith [ht.1, show max M 0 * (1 / M') + 1 / M' = (max M 0 + 1) / M' by ring]
  intro t ht
  by_cases h1 : t = 1
  · subst h1; rw [ContinuousWithinAt, h1v, EReal.tendsto_nhds_top_iff_real]; exact htop
  · by_cases h2 : t = -1
    · subst h2; rw [ContinuousWithinAt, hm1v, EReal.tendsto_nhds_bot_iff_real]; intro M
      have hmap : Tendsto (fun s : ℝ ↦ -s) (𝓝[Set.Icc (-1 : ℝ) 1] (-1)) (𝓝[Set.Icc (-1 : ℝ) 1] 1) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using (continuous_neg.tendsto (-1 : ℝ)).mono_left nhdsWithin_le_nhds)
          (by
            filter_upwards [self_mem_nhdsWithin] with s hs
            exact ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      filter_upwards [hmap.eventually (htop (-M))] with s hs
      have hneg := EReal.neg_lt_neg_iff.mpr hs
      rwa [realToEReal_neg, neg_neg, ← EReal.coe_neg, neg_neg] at hneg
    · have htI : t ∈ Set.Ioo (-1 : ℝ) 1 :=
        ⟨lt_of_le_of_ne ht.1 (Ne.symm h2), lt_of_le_of_ne ht.2 h1⟩
      have hden : 1 - |t| ≠ 0 := (sub_pos.mpr (abs_lt.mpr htI)).ne'
      refine ((continuous_coe_real_ereal.continuousAt.comp
        (continuousAt_id.div (continuousAt_const.sub continuous_abs.continuousAt) hden)).congr
        ?_).continuousWithinAt
      filter_upwards [Ioo_mem_nhds htI.1 htI.2] with s hs; exact (realToEReal_of_Ioo hs).symm

/-- Bridge lemma connecting continuity on the real interior `(a, b) ∩ ℝ` together with right/left
limits at extended-real endpoints `a < b : EReal` to `ContinuousOn f (Set.Icc a b)`. -/
theorem continuousOn_Icc_EReal_of_real_continuousOn
    {a b : EReal} (hab : a < b) {f : EReal → ℝ}
    (hcont_int : ContinuousOn (fun x : ℝ ↦ f (x : EReal))
      {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b})
    (hright : Tendsto (fun x : ℝ ↦ f (x : EReal))
      (Filter.comap Real.toEReal (𝓝[>] a)) (𝓝 (f a)))
    (hleft : Tendsto (fun x : ℝ ↦ f (x : EReal))
      (Filter.comap Real.toEReal (𝓝[<] b)) (𝓝 (f b))) :
    ContinuousOn f (Set.Icc a b) := by
  have hIoo : Set.Ioo a b ⊆ Set.range Real.toEReal := fun t ht ↦
    ⟨t.toReal, EReal.coe_toReal (ne_of_lt (ht.2.trans_le le_top)) (ne_of_gt (bot_le.trans_lt ht.1))⟩
  intro ξ hξ
  rcases eq_or_lt_of_le hξ.1 with hξa | hξ1
  · rw [← hξa]
    have hmem : Set.range Real.toEReal ∈ 𝓝[>] a := Filter.mem_of_superset
      (Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds hab)) self_mem_nhdsWithin)
      fun t ⟨h1, h2⟩ ↦ hIoo ⟨h2, h1⟩
    have hgt : Tendsto f (𝓝[>] a) (𝓝 (f a)) := by
      rw [← Filter.map_comap_of_mem hmem, Filter.tendsto_map'_iff]; exact hright
    exact (continuousWithinAt_insert_self.mpr hgt).mono fun t ht ↦
      (eq_or_lt_of_le ht.1).imp Eq.symm id
  · rcases eq_or_lt_of_le hξ.2 with rfl | hξ2
    · have hmem : Set.range Real.toEReal ∈ 𝓝[<] ξ := Filter.mem_of_superset
        (Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hab)) self_mem_nhdsWithin)
        fun t ⟨h1, h2⟩ ↦ hIoo ⟨h1, h2⟩
      have hlt : Tendsto f (𝓝[<] ξ) (𝓝 (f ξ)) := by
        rw [← Filter.map_comap_of_mem hmem, Filter.tendsto_map'_iff]; exact hleft
      exact (continuousWithinAt_insert_self.mpr hlt).mono fun t ht ↦
        (eq_or_lt_of_le ht.2).imp id id
    · have hnb : ξ ≠ ⊥ := ne_of_gt (bot_le.trans_lt hξ1)
      have hnt : ξ ≠ ⊤ := ne_of_lt (hξ2.trans_le le_top)
      have hf : ContinuousAt (fun x : ℝ ↦ f (x : EReal)) ξ.toReal :=
        hcont_int.continuousAt ((isOpen_Ioo.preimage continuous_coe_real_ereal).mem_nhds
          (by simpa [EReal.coe_toReal hnt hnb] using ⟨hξ1, hξ2⟩))
      have htr : ContinuousAt EReal.toReal ξ := EReal.continuousOn_toReal.continuousAt
        ((isClosed_singleton.union isClosed_singleton).isOpen_compl.mem_nhds (by simp [hnb, hnt]))
      refine ((hf.comp htr).congr ?_).continuousWithinAt
      filter_upwards [Ioo_mem_nhds hξ1 hξ2] with t ht
      exact congrArg f (EReal.coe_toReal (ne_of_lt (ht.2.trans_le le_top))
        (ne_of_gt (bot_le.trans_lt ht.1)))

private lemma erealToReal_realToEReal {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    erealToReal (realToEReal t) = t := by
  have hden : 0 < 1 - |t| := sub_pos.mpr (abs_lt.mpr ht)
  simp only [realToEReal_of_Ioo ht, erealToReal, EReal.coe_ne_bot, EReal.coe_ne_top, ↓reduceIte,
    EReal.toReal_coe]
  rw [abs_div, abs_of_pos hden]; field_simp; ring

/-- For any `a < b` in `EReal`, there exist an antitone sequence `u : ℕ → ℝ` and a monotone
sequence `v : ℕ → ℝ` inside `(a, b) ∩ ℝ` converging in `EReal` to `a` and `b`, respectively. -/
theorem exists_tendsto_Ioo_EReal {a b : EReal} (hab : a < b) :
    ∃ u v : ℕ → ℝ,
      Antitone u ∧ Monotone v ∧
      (∀ k, u k < v k ∧ a < (u k : EReal) ∧ (v k : EReal) < b) ∧
      Tendsto (fun k ↦ (u k : EReal)) atTop (𝓝 a) ∧
      Tendsto (fun k ↦ (v k : EReal)) atTop (𝓝 b) := by
  let x₀ : ℝ := erealToReal a; let y₀ : ℝ := erealToReal b
  have hxy : x₀ < y₀ := erealToReal_strictMono hab
  let d : ℝ := (y₀ - x₀) / 4; have hd : 0 < d := by dsimp only [d]; linarith
  let u₀ : ℕ → ℝ := fun k ↦ x₀ + d / (k + 1 : ℝ)
  let v₀ : ℕ → ℝ := fun k ↦ y₀ - d / (k + 1 : ℝ)
  have hx0_mem : x₀ ∈ Set.Icc (-1 : ℝ) 1 := erealToReal_mem_Icc a
  have hy0_mem : y₀ ∈ Set.Icc (-1 : ℝ) 1 := erealToReal_mem_Icc b
  have hdk : ∀ k : ℕ, 0 < d / (k + 1 : ℝ) ∧ d / (k + 1 : ℝ) ≤ d := fun k ↦
    ⟨div_pos hd (by positivity), div_le_self hd.le (by linarith)⟩
  have hu₀_Ioo : ∀ k : ℕ, u₀ k ∈ Set.Ioo (-1 : ℝ) 1 := fun k ↦
    ⟨by dsimp only [u₀]; linarith [hx0_mem.1, (hdk k).1],
      by have hk := (hdk k).2; dsimp only [u₀, d] at hk ⊢; linarith [hy0_mem.2, hk]⟩
  have hv₀_Ioo : ∀ k : ℕ, v₀ k ∈ Set.Ioo (-1 : ℝ) 1 := fun k ↦
    ⟨by have hk := (hdk k).2; dsimp only [v₀, d] at hk ⊢; linarith [hx0_mem.1, hk],
      by dsimp only [v₀]; linarith [hy0_mem.2, (hdk k).1]⟩
  have huv₀ : ∀ k : ℕ, u₀ k < v₀ k := fun k ↦ by
    have hk := (hdk k).2; dsimp only [u₀, v₀, d] at hk ⊢; linarith
  let u : ℕ → ℝ := fun k ↦ u₀ k / (1 - |u₀ k|)
  let v : ℕ → ℝ := fun k ↦ v₀ k / (1 - |v₀ k|)
  have hu_eq : ∀ k : ℕ, (u k : EReal) = realToEReal (u₀ k) := fun k ↦
    (realToEReal_of_Ioo (hu₀_Ioo k)).symm
  have hv_eq : ∀ k : ℕ, (v k : EReal) = realToEReal (v₀ k) := fun k ↦
    (realToEReal_of_Ioo (hv₀_Ioo k)).symm
  have hstrict_coe : ∀ {s t : ℝ}, s ∈ Set.Ioo (-1 : ℝ) 1 → t ∈ Set.Ioo (-1 : ℝ) 1 → s < t →
      realToEReal s < realToEReal t := fun hs ht hst ↦ by
    refine lt_of_le_of_ne (realToEReal_mono hst.le) fun heq ↦ ?_
    have h1 := congrArg erealToReal heq
    rw [erealToReal_realToEReal hs, erealToReal_realToEReal ht] at h1; linarith
  refine ⟨u, v, fun i j hij ↦ EReal.coe_le_coe_iff.mp ?_,
    fun i j hij ↦ EReal.coe_le_coe_iff.mp ?_, fun k ↦ ⟨EReal.coe_lt_coe_iff.mp ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hu_eq, hu_eq]; exact realToEReal_mono <| add_le_add le_rfl <|
      div_le_div_of_nonneg_left hd.le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
  · rw [hv_eq, hv_eq]; exact realToEReal_mono <| sub_le_sub le_rfl <|
      div_le_div_of_nonneg_left hd.le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
  · rw [hu_eq, hv_eq]; exact hstrict_coe (hu₀_Ioo k) (hv₀_Ioo k) (huv₀ k)
  · rw [hu_eq]; refine lt_of_le_of_ne ?_ fun heq ↦ ?_
    · rw [← realToEReal_erealToReal a]
      exact realToEReal_mono (by dsimp only [u₀, x₀]; linarith [(hdk k).1])
    · have h1 := congrArg erealToReal heq
      rw [erealToReal_realToEReal (hu₀_Ioo k)] at h1; dsimp only [u₀, x₀] at h1
      linarith [(hdk k).1]
  · rw [hv_eq]; refine lt_of_le_of_ne ?_ fun heq ↦ ?_
    · rw [← realToEReal_erealToReal b]
      exact realToEReal_mono (by dsimp only [v₀, y₀]; linarith [(hdk k).1])
    · have h1 := congrArg erealToReal heq
      rw [erealToReal_realToEReal (hv₀_Ioo k)] at h1; dsimp only [v₀, y₀] at h1
      linarith [(hdk k).1]
  · simp_rw [hu_eq]
    have hu_lim : Tendsto u₀ atTop (𝓝 x₀) := by
      simpa [u₀, div_eq_mul_inv] using (tendsto_const_nhds (x := x₀)).add
        ((tendsto_const_nhds (x := d)).mul tendsto_one_div_add_atTop_nhds_zero_nat)
    have ht : Tendsto u₀ atTop (𝓝[Set.Icc (-1 : ℝ) 1] x₀) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
        (Eventually.of_forall fun k ↦ Set.Ioo_subset_Icc_self (hu₀_Ioo k))
    have hlim : Tendsto (fun k ↦ realToEReal (u₀ k)) atTop (𝓝 (realToEReal x₀)) :=
      (continuousOn_realToEReal x₀ hx0_mem).tendsto.comp ht
    rwa [realToEReal_erealToReal] at hlim
  · simp_rw [hv_eq]
    have hv_lim : Tendsto v₀ atTop (𝓝 y₀) := by
      simpa [v₀, div_eq_mul_inv] using (tendsto_const_nhds (x := y₀)).sub
        ((tendsto_const_nhds (x := d)).mul tendsto_one_div_add_atTop_nhds_zero_nat)
    have ht : Tendsto v₀ atTop (𝓝[Set.Icc (-1 : ℝ) 1] y₀) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_lim
        (Eventually.of_forall fun k ↦ Set.Ioo_subset_Icc_self (hv₀_Ioo k))
    have hlim : Tendsto (fun k ↦ realToEReal (v₀ k)) atTop (𝓝 (realToEReal y₀)) :=
      (continuousOn_realToEReal y₀ hy0_mem).tendsto.comp ht
    rwa [realToEReal_erealToReal] at hlim

section ProcessEReal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {a b : EReal} (hab : a ≤ b) {W : EReal → Ω → ℝ} {hatP : ℕ → Ω → EReal → ℝ}
  (hW_meas : ∀ ξ ∈ Set.Icc a b, AEMeasurable (W ξ) P)
  (hW_mono : ∀ᵐ ω ∂P, MonotoneOn (fun ξ ↦ W ξ ω) (Set.Icc a b))
  (hW_cont : ∀ᵐ ω ∂P, ContinuousOn (fun ξ ↦ W ξ ω) (Set.Icc a b))
  (hhatP_mono : ∀ n ω, MonotoneOn (hatP n ω) (Set.Icc a b))
  (htend : ∀ ξ ∈ Set.Icc a b, TendstoInMeasure P (fun n ω ↦ hatP n ω ξ) atTop (W ξ))
include hab hW_meas hW_mono hW_cont hhatP_mono htend

/-- **Proposition `p:uniformconv` (abstract monotone process on `[a, b] ⊆ EReal`, event bound).** -/
theorem tendsto_measure_exists_EReal_of_monotone_process {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P {ω | ∃ ξ ∈ Set.Icc a b, ε ≤ |hatP n ω ξ - W ξ ω|}) atTop (𝓝 0) := by
  have hmaps : Set.MapsTo realToEReal (Set.Icc (erealToReal a) (erealToReal b)) (Set.Icc a b) :=
    fun t ht ↦ ⟨by rw [← realToEReal_erealToReal a]; exact realToEReal_mono ht.1,
      by rw [← realToEReal_erealToReal b]; exact realToEReal_mono ht.2⟩
  have hsub : Set.Icc (erealToReal a) (erealToReal b) ⊆ Set.Icc (-1 : ℝ) 1 := fun t ht ↦
    ⟨(erealToReal_mem_Icc a).1.trans ht.1, ht.2.trans (erealToReal_mem_Icc b).2⟩
  have heq : ∀ n, {ω | ∃ ξ ∈ Set.Icc a b, ε ≤ |hatP n ω ξ - W ξ ω|} =
      {ω | ∃ t ∈ Set.Icc (erealToReal a) (erealToReal b),
        ε ≤ |hatP n ω (realToEReal t) - W (realToEReal t) ω|} := fun n ↦ by
    ext ω; exact ⟨fun ⟨ξ, hξ, h⟩ ↦ ⟨erealToReal ξ, ⟨erealToReal_strictMono.monotone hξ.1,
      erealToReal_strictMono.monotone hξ.2⟩, by rwa [realToEReal_erealToReal]⟩,
      fun ⟨t, ht, h⟩ ↦ ⟨realToEReal t, hmaps ht, h⟩⟩
  simpa only [heq] using tendsto_measure_exists_Icc_of_monotone_process
    (erealToReal_strictMono.monotone hab) (W := fun t ω ↦ W (realToEReal t) ω)
    (hatP := fun n ω t ↦ hatP n ω (realToEReal t)) (fun t ht ↦ hW_meas _ (hmaps ht))
    (hW_mono.mono fun _ h _ hs _ ht hst ↦ h (hmaps hs) (hmaps ht) (realToEReal_mono hst))
    (hW_cont.mono fun _ h ↦ h.comp (continuousOn_realToEReal.mono hsub) hmaps)
    (fun n ω _ hs _ ht hst ↦ hhatP_mono n ω (hmaps hs) (hmaps ht) (realToEReal_mono hst))
    (fun t ht ↦ htend _ (hmaps ht)) hε

/-- **Proposition `p:uniformconv` (abstract monotone process on `[a, b] ⊆ EReal`, `⨆` form).** -/
theorem tendstoInMeasure_iSup_EReal_of_monotone_process :
    TendstoInMeasure P (fun n ω ↦ ⨆ ξ : Set.Icc a b, |hatP n ω ξ.1 - W ξ.1 ω|) atTop 0 :=
  tendstoInMeasure_iSup_of_exists hab hW_mono hhatP_mono fun _ hε ↦
    tendsto_measure_exists_EReal_of_monotone_process hab hW_meas hW_mono hW_cont hhatP_mono htend hε
end ProcessEReal

section CondProbEReal
variable {H₁ H₂ Ω : Type*}
  [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [MeasurableSpace H₂] [BorelSpace H₂]
  [StandardBorelSpace H₂] [Nonempty H₂] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) {a b : EReal} (hab : a ≤ b)
  {A : EReal → Set H₂} (hA_meas : ∀ ξ ∈ Set.Icc a b, MeasurableSet (A ξ))

section CondProbERealMono
variable (hA_mono : MonotoneOn A (Set.Icc a b))
  {hatP : ℕ → Ω → EReal → ℝ} (hhatP_mono : ∀ n ω, MonotoneOn (hatP n ω) (Set.Icc a b))
  (hW_cont : ∀ᵐ ω ∂P,
    ContinuousOn (fun ξ : EReal ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (Set.Icc a b))
  (htend : ∀ ξ ∈ Set.Icc a b, TendstoInMeasure P (fun n ω ↦ hatP n ω ξ) atTop
    (fun ω ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)))
include hab hA_meas hA_mono hhatP_mono hW_cont htend

/-- **Proposition `p:uniformconv` (general `[a, b] ⊆ EReal`, increasing sets, event bound).** -/
theorem tendsto_measure_exists_EReal_of_monotone {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P {ω | ∃ ξ ∈ Set.Icc a b,
      ε ≤ |hatP n ω ξ - condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)|}) atTop (𝓝 0) :=
  tendsto_measure_exists_EReal_of_monotone_process hab
    (W := fun ξ ω ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (hatP := hatP)
    (fun ξ hξ ↦ (measurable_condProb_Xstar M (hA_meas ξ hξ)).aemeasurable)
    (Eventually.of_forall fun ω _ h₁ _ h₂ hle ↦ condProb_mono (hA_mono h₁ h₂ hle) (M.Xstar ω))
    hW_cont hhatP_mono htend hε

/-- **Proposition `p:uniformconv` (general `[a, b] ⊆ EReal`, increasing sets, `⨆` form).** -/
theorem tendstoInMeasure_iSup_EReal_of_monotone :
    TendstoInMeasure P (fun n ω ↦ ⨆ ξ : Set.Icc a b,
      |hatP n ω ξ.1 - condProb M.Ystar M.Xstar P (A ξ.1) (M.Xstar ω)|) atTop 0 :=
  tendstoInMeasure_iSup_of_exists hab
    (W := fun ξ ω ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (hatP := hatP)
    (Eventually.of_forall fun ω _ h₁ _ h₂ hle ↦ condProb_mono (hA_mono h₁ h₂ hle) (M.Xstar ω))
    hhatP_mono fun _ hε ↦
      tendsto_measure_exists_EReal_of_monotone M hab hA_meas hA_mono hhatP_mono hW_cont htend hε
end CondProbERealMono

include hab hA_meas in
/-- **Proposition `p:uniformconv` (general `[a, b] ⊆ EReal`, decreasing sets, `⨆` form).** -/
theorem tendstoInMeasure_iSup_EReal_of_antitone (hA_anti : AntitoneOn A (Set.Icc a b))
    {hatP : ℕ → Ω → EReal → ℝ} (hhatP_anti : ∀ n ω, AntitoneOn (hatP n ω) (Set.Icc a b))
    (hW_cont : ∀ᵐ ω ∂P,
      ContinuousOn (fun ξ : EReal ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (Set.Icc a b))
    (htend : ∀ ξ ∈ Set.Icc a b, TendstoInMeasure P (fun n ω ↦ hatP n ω ξ) atTop
      (fun ω ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω))) :
    TendstoInMeasure P (fun n ω ↦ ⨆ ξ : Set.Icc a b,
      |hatP n ω ξ.1 - condProb M.Ystar M.Xstar P (A ξ.1) (M.Xstar ω)|) atTop 0 := by
  simpa only [neg_sub_neg, abs_sub_comm] using tendstoInMeasure_iSup_EReal_of_monotone_process hab
    (W := fun ξ ω ↦ -condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω))
    (hatP := fun n ω ξ ↦ -hatP n ω ξ)
    (fun ξ hξ ↦ (measurable_condProb_Xstar M (hA_meas ξ hξ)).aemeasurable.neg)
    (Eventually.of_forall fun ω _ h₁ _ h₂ hle ↦
      neg_le_neg (condProb_mono (hA_anti h₁ h₂ hle) (M.Xstar ω)))
    (hW_cont.mono fun _ hω ↦ hω.neg) (fun n ω ↦ (hhatP_anti n ω).neg)
    (fun ξ hξ ↦ tendstoInMeasure_neg (htend ξ hξ))
end CondProbEReal
end UniformConvEReal

section UniformConvSpecializations
variable {H₁ Ω : Type*}
  [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

section HatPBSpec
variable {H₂ : Type*} [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [MeasurableSpace H₂]
  [BorelSpace H₂] [SecondCountableTopology H₂] [StandardBorelSpace H₂] [Nonempty H₂]
  (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (E : SampleEstimator P M)
  (hcons : PredictionConsistency P M.ρ E.ρHat M.X M.Xstar)
include hcons

/-- **Proposition `p:uniformconv` for `hatPB` (`boot`, compact `[a, b]`).** -/
theorem tendstoInMeasure_iSup_Icc_hatPB {a b : ℝ} (hab : a ≤ b) {A : ℝ → Set H₂}
    (hA_meas : ∀ ξ ∈ Set.Icc a b, MeasurableSet (A ξ)) (hA_mono : MonotoneOn A (Set.Icc a b))
    (hfront : ∀ ξ ∈ Set.Icc a b, P {ω | M.Ystar ω ∈ frontier (A ξ)} = 0)
    (hW_cont : ∀ᵐ ω ∂P,
      ContinuousOn (fun ξ ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (Set.Icc a b)) :
    TendstoInMeasure P (fun n ω ↦ ⨆ ξ : Set.Icc a b,
      |hatPB E.ρHat M.X M.Y n ω (A ξ.1) (M.Xstar ω) -
        condProb M.Ystar M.Xstar P (A ξ.1) (M.Xstar ω)|) atTop 0 :=
  tendstoInMeasure_iSup_Icc_of_monotone M hab hA_meas hA_mono
    (hatP := fun n ω ξ ↦ hatPB E.ρHat M.X M.Y n ω (A ξ) (M.Xstar ω))
    (fun n ω _ h₁ _ h₂ hle ↦ hatPB_mono E.ρHat M.X M.Y n ω (hA_mono h₁ h₂ hle) (M.Xstar ω))
    hW_cont (fun ξ hξ ↦ tendstoInMeasure_hatPB M E hcons (hA_meas ξ hξ) (hfront ξ hξ))

/-- **Proposition `p:uniformconv` for `hatPB` (`boot`, extended-real `[a, b] ⊆ EReal`).** -/
theorem tendstoInMeasure_iSup_EReal_hatPB {a b : EReal} (hab : a ≤ b) {A : EReal → Set H₂}
    (hA_meas : ∀ ξ ∈ Set.Icc a b, MeasurableSet (A ξ)) (hA_mono : MonotoneOn A (Set.Icc a b))
    (hfront : ∀ ξ ∈ Set.Icc a b, P {ω | M.Ystar ω ∈ frontier (A ξ)} = 0)
    (hW_cont : ∀ᵐ ω ∂P,
      ContinuousOn (fun ξ : EReal ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (Set.Icc a b)) :
    TendstoInMeasure P (fun n ω ↦ ⨆ ξ : Set.Icc a b,
      |hatPB E.ρHat M.X M.Y n ω (A ξ.1) (M.Xstar ω) -
        condProb M.Ystar M.Xstar P (A ξ.1) (M.Xstar ω)|) atTop 0 :=
  tendstoInMeasure_iSup_EReal_of_monotone M hab hA_meas hA_mono
    (hatP := fun n ω ξ ↦ hatPB E.ρHat M.X M.Y n ω (A ξ) (M.Xstar ω))
    (fun n ω _ h₁ _ h₂ hle ↦ hatPB_mono E.ρHat M.X M.Y n ω (hA_mono h₁ h₂ hle) (M.Xstar ω))
    hW_cont (fun ξ hξ ↦ tendstoInMeasure_hatPB M E hcons (hA_meas ξ hξ) (hfront ξ hξ))
end HatPBSpec

/-- **Proposition `p:uniformconv` for `hatPGaussHilbert` (`Gauss` in `H₂`, compact `[a, b]`).** -/
theorem tendstoInMeasure_iSup_Icc_hatPGaussHilbert
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (E : SampleEstimator P M)
    [IsGaussian (P.map M.εstar)] (hmean : ∫ ω, M.εstar ω ∂P = 0)
    (hout : OutOfSampleConsistent P M.ρ E.ρHat M.Xstar)
    (hcons : HilbertGaussConsistency P M.ρ E.ρHat M.X)
    {a b : ℝ} (hab : a ≤ b) {A : ℝ → Set H₂} (hA_meas : ∀ ξ ∈ Set.Icc a b, MeasurableSet (A ξ))
    (hA_mono : MonotoneOn A (Set.Icc a b))
    (hfront : ∀ ξ ∈ Set.Icc a b, P {ω | M.Ystar ω ∈ frontier (A ξ)} = 0)
    (hW_cont : ∀ᵐ ω ∂P,
      ContinuousOn (fun ξ ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (Set.Icc a b)) :
    TendstoInMeasure P (fun n ω ↦ ⨆ ξ : Set.Icc a b,
      |hatPGaussHilbert E.ρHat M.X M.Y n ω (A ξ.1) (M.Xstar ω) -
        condProb M.Ystar M.Xstar P (A ξ.1) (M.Xstar ω)|) atTop 0 :=
  tendstoInMeasure_iSup_Icc_of_monotone M hab hA_meas hA_mono
    (hatP := fun n ω ξ ↦ hatPGaussHilbert E.ρHat M.X M.Y n ω (A ξ) (M.Xstar ω))
    (fun n ω _ h₁ _ h₂ hle ↦
      hatPGaussHilbert_mono E.ρHat M.X M.Y n ω (hA_mono h₁ h₂ hle) (M.Xstar ω))
    hW_cont (fun ξ hξ ↦ tendstoInMeasure_hatPGaussHilbert M E hmean hout hcons
      (hA_meas ξ hξ) (hfront ξ hξ))

/-- **Proposition `p:uniformconv` for `hatPGaussHilbert` (`Gauss` in `H₂`, `[a, b] ⊆ EReal`).** -/
theorem tendstoInMeasure_iSup_EReal_hatPGaussHilbert
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (E : SampleEstimator P M)
    [IsGaussian (P.map M.εstar)] (hmean : ∫ ω, M.εstar ω ∂P = 0)
    (hout : OutOfSampleConsistent P M.ρ E.ρHat M.Xstar)
    (hcons : HilbertGaussConsistency P M.ρ E.ρHat M.X)
    {a b : EReal} (hab : a ≤ b) {A : EReal → Set H₂}
    (hA_meas : ∀ ξ ∈ Set.Icc a b, MeasurableSet (A ξ))
    (hA_mono : MonotoneOn A (Set.Icc a b))
    (hfront : ∀ ξ ∈ Set.Icc a b, P {ω | M.Ystar ω ∈ frontier (A ξ)} = 0)
    (hW_cont : ∀ᵐ ω ∂P,
      ContinuousOn (fun ξ : EReal ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (Set.Icc a b)) :
    TendstoInMeasure P (fun n ω ↦ ⨆ ξ : Set.Icc a b,
      |hatPGaussHilbert E.ρHat M.X M.Y n ω (A ξ.1) (M.Xstar ω) -
        condProb M.Ystar M.Xstar P (A ξ.1) (M.Xstar ω)|) atTop 0 :=
  tendstoInMeasure_iSup_EReal_of_monotone M hab hA_meas hA_mono
    (hatP := fun n ω ξ ↦ hatPGaussHilbert E.ρHat M.X M.Y n ω (A ξ) (M.Xstar ω))
    (fun n ω _ h₁ _ h₂ hle ↦
      hatPGaussHilbert_mono E.ρHat M.X M.Y n ω (hA_mono h₁ h₂ hle) (M.Xstar ω))
    hW_cont (fun ξ hξ ↦ tendstoInMeasure_hatPGaussHilbert M E hmean hout hcons
      (hA_meas ξ hξ) (hfront ξ hξ))

/-- **Proposition `p:uniformconv` for `hatPGaussC` (`Gauss` in `C[0, 1]`, compact `[a, b]`).** -/
theorem tendstoInMeasure_iSup_Icc_hatPGaussC
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ))) (E : SampleEstimator P M)
    [IsGaussian (P.map M.εstar)] (hmean : ∫ ω, M.εstar ω ∂P = 0)
    (hout : OutOfSampleConsistent P M.ρ E.ρHat M.Xstar)
    (hcons : ContinuousGaussConsistency P M.ρ E.ρHat M.X M.Y)
    {a b : ℝ} (hab : a ≤ b) {A : ℝ → Set C(unitInterval, ℝ)}
    (hA_meas : ∀ ξ ∈ Set.Icc a b, MeasurableSet (A ξ)) (hA_mono : MonotoneOn A (Set.Icc a b))
    (hfront : ∀ ξ ∈ Set.Icc a b, P {ω | M.Ystar ω ∈ frontier (A ξ)} = 0)
    (hW_cont : ∀ᵐ ω ∂P,
      ContinuousOn (fun ξ ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (Set.Icc a b)) :
    TendstoInMeasure P (fun n ω ↦ ⨆ ξ : Set.Icc a b,
      |hatPGaussC E.ρHat M.X M.Y n ω (A ξ.1) (M.Xstar ω) -
        condProb M.Ystar M.Xstar P (A ξ.1) (M.Xstar ω)|) atTop 0 :=
  tendstoInMeasure_iSup_Icc_of_monotone M hab hA_meas hA_mono
    (hatP := fun n ω ξ ↦ hatPGaussC E.ρHat M.X M.Y n ω (A ξ) (M.Xstar ω))
    (fun n ω _ h₁ _ h₂ hle ↦ hatPGaussC_mono E.ρHat M.X M.Y n ω (hA_mono h₁ h₂ hle) (M.Xstar ω))
    hW_cont (fun ξ hξ ↦ tendstoInMeasure_hatPGaussC M E hmean hout hcons (hA_meas ξ hξ)
      (hfront ξ hξ))

/-- **Proposition `p:uniformconv` for `hatPGaussC` (`Gauss` in `C[0, 1]`, `[a, b] ⊆ EReal`).** -/
theorem tendstoInMeasure_iSup_EReal_hatPGaussC
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ))) (E : SampleEstimator P M)
    [IsGaussian (P.map M.εstar)] (hmean : ∫ ω, M.εstar ω ∂P = 0)
    (hout : OutOfSampleConsistent P M.ρ E.ρHat M.Xstar)
    (hcons : ContinuousGaussConsistency P M.ρ E.ρHat M.X M.Y)
    {a b : EReal} (hab : a ≤ b) {A : EReal → Set C(unitInterval, ℝ)}
    (hA_meas : ∀ ξ ∈ Set.Icc a b, MeasurableSet (A ξ)) (hA_mono : MonotoneOn A (Set.Icc a b))
    (hfront : ∀ ξ ∈ Set.Icc a b, P {ω | M.Ystar ω ∈ frontier (A ξ)} = 0)
    (hW_cont : ∀ᵐ ω ∂P,
      ContinuousOn (fun ξ : EReal ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (Set.Icc a b)) :
    TendstoInMeasure P (fun n ω ↦ ⨆ ξ : Set.Icc a b,
      |hatPGaussC E.ρHat M.X M.Y n ω (A ξ.1) (M.Xstar ω) -
        condProb M.Ystar M.Xstar P (A ξ.1) (M.Xstar ω)|) atTop 0 :=
  tendstoInMeasure_iSup_EReal_of_monotone M hab hA_meas hA_mono
    (hatP := fun n ω ξ ↦ hatPGaussC E.ρHat M.X M.Y n ω (A ξ) (M.Xstar ω))
    (fun n ω _ h₁ _ h₂ hle ↦ hatPGaussC_mono E.ρHat M.X M.Y n ω (hA_mono h₁ h₂ hle) (M.Xstar ω))
    hW_cont (fun ξ hξ ↦ tendstoInMeasure_hatPGaussC M E hmean hout hcons (hA_meas ξ hξ)
      (hfront ξ hξ))
end UniformConvSpecializations

end

end Papers.arxiv_2105_01412
