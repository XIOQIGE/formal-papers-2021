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

public import Mathlib.Topology.EMetricSpace.Weak
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Papers.arxiv_2105_01412.UniformQuantile

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Conditional Quantiles and Level Inversion (`cor:unif`)

Formalizes Corollary `cor:unif` from Section 2.1 of Hörmann, Kuenzer, and Rice
(`arXiv:2105.01412v1`, L348–385, L1022–1050) for monotone right-continuous families of sets on
both compact intervals `[a, b] ⊆ ℝ` and potentially unbounded extended-real intervals
`[a, b] ⊆ EReal` (including `[⊥, ⊤]`):

- Compact `[a, b] ⊆ ℝ` (`ConditionalQuantiles`): `xiP`, `hatXiP`, `hatXiPB`, `hatXiPGaussHilbert`,
  `hatXiPGaussC`, right-continuity lemmas, `tendstoInMeasure_eval_hatXiP*`, and
  `tendstoInMeasure_hatXiP*`.
- Extended-real `[a, b] ⊆ EReal` (`ERealConditionalQuantiles`): `xiPEReal`, `hatXiPEReal`,
  `hatXiPB*EReal`, `continuousWithinAt_*_EReal_of_iInter_Ioc`,
  `tendstoInMeasure_eval_hatXiPEReal*`, `tendstoInMeasure_hatXiPEReal*`, and `.toReal` forms.
-/

namespace Papers.arxiv_2105_01412

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

public section

section ConditionalQuantiles

/-- **Conditional level inversion `ξ_p(X) = inf {ξ ∈ [a, b] | W(ξ, ω) ≥ p}`** (Section 2.1). -/
noncomputable def xiP {Ω : Type*} (W : ℝ → Ω → ℝ) (a b p : ℝ) (ω : Ω) : ℝ :=
  sInf {ξ ∈ Set.Icc a b | p ≤ W ξ ω}

theorem xiP_def {Ω : Type*} (W : ℝ → Ω → ℝ) (a b p : ℝ) (ω : Ω) :
    xiP W a b p ω = sInf {ξ ∈ Set.Icc a b | p ≤ W ξ ω} := by rfl

/-- **Estimated conditional level inversion `hat ξ_p(X) = inf {ξ ∈ [a, b] | hatP n ω ξ ≥ p}`**
(``). -/
noncomputable def hatXiP {Ω : Type*} (hatP : ℕ → Ω → ℝ → ℝ) (a b p : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  sInf {ξ ∈ Set.Icc a b | p ≤ hatP n ω ξ}

theorem hatXiP_def {Ω : Type*} (hatP : ℕ → Ω → ℝ → ℝ) (a b p : ℝ) (n : ℕ) (ω : Ω) :
    hatXiP hatP a b p n ω = sInf {ξ ∈ Set.Icc a b | p ≤ hatP n ω ξ} := by rfl

/-- **Monotonicity of `hatXiP` in `p` (guarded against `sInf ∅ = 0`):** whenever `p₁ ≤ p₂` and
`{ξ ∈ [a, b] | p₂ ≤ hatP n ω ξ}` is nonempty, `hatXiP hatP a b p₁ n ω ≤ hatXiP hatP a b p₂ n ω`. -/
theorem hatXiP_mono_of_nonempty
    {Ω : Type*} {hatP : ℕ → Ω → ℝ → ℝ} {a b p₁ p₂ : ℝ} {n : ℕ} {ω : Ω}
    (hp : p₁ ≤ p₂) (hne : {ξ ∈ Set.Icc a b | p₂ ≤ hatP n ω ξ}.Nonempty) :
    hatXiP hatP a b p₁ n ω ≤ hatXiP hatP a b p₂ n ω := by
  rw [hatXiP_def, hatXiP_def]
  exact csInf_le_csInf ⟨a, fun _ hξ ↦ hξ.1.1⟩ hne fun _ ⟨hξ, hle⟩ ↦ ⟨hξ, hp.trans hle⟩

/-- **Monotonicity of `p ↦ hatXiP hatP a b p n ω` on `(-∞, hatP n ω b]`** (Section 2.1). -/
theorem monotoneOn_hatXiP
    {Ω : Type*} (hatP : ℕ → Ω → ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) (n : ℕ) (ω : Ω) :
    MonotoneOn (fun p ↦ hatXiP hatP a b p n ω) (Set.Iic (hatP n ω b)) :=
  fun _ _ _ hp₂ hle ↦ hatXiP_mono_of_nonempty hle ⟨b, Set.right_mem_Icc.mpr hab, hp₂⟩

section HatXiPBDefs
variable {H₁ H₂ Ω : Type*} [Add H₂] [Sub H₂]
  (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂) (Xstar : Ω → H₁) (A : ℝ → Set H₂)
/-- Residual bootstrap level-inversion estimator `\hat ξ_p^B(X)` (``). -/
noncomputable def hatXiPB (a b p : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  hatXiP (fun m ω' ξ ↦ hatPB ρHat X Y m ω' (A ξ) (Xstar ω')) a b p n ω
theorem hatXiPB_def (a b p : ℝ) (n : ℕ) (ω : Ω) :
    hatXiPB ρHat X Y Xstar A a b p n ω =
      sInf {ξ ∈ Set.Icc a b | p ≤ hatPB ρHat X Y n ω (A ξ) (Xstar ω)} := by rfl
theorem monotoneOn_hatXiPB {a b : ℝ} (hab : a ≤ b) (n : ℕ) (ω : Ω) :
    MonotoneOn (fun p ↦ hatXiPB ρHat X Y Xstar A a b p n ω)
      (Set.Iic (hatPB ρHat X Y n ω (A b) (Xstar ω))) :=
  monotoneOn_hatXiP (fun m ω' ξ ↦ hatPB ρHat X Y m ω' (A ξ) (Xstar ω')) hab n ω
end HatXiPBDefs

section HatXiPGaussHilbertDefs
variable {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
  (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂) (Xstar : Ω → H₁) (A : ℝ → Set H₂)
/-- Conditional Gaussian (Hilbert `H₂`) level-inversion estimator `\hat ξ_p^G(X)`. -/
noncomputable def hatXiPGaussHilbert (a b p : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  hatXiP (fun m ω' ξ ↦ hatPGaussHilbert ρHat X Y m ω' (A ξ) (Xstar ω')) a b p n ω
theorem hatXiPGaussHilbert_def (a b p : ℝ) (n : ℕ) (ω : Ω) :
    hatXiPGaussHilbert ρHat X Y Xstar A a b p n ω =
      sInf {ξ ∈ Set.Icc a b | p ≤ hatPGaussHilbert ρHat X Y n ω (A ξ) (Xstar ω)} := by rfl
theorem monotoneOn_hatXiPGaussHilbert {a b : ℝ} (hab : a ≤ b) (n : ℕ) (ω : Ω) :
    MonotoneOn (fun p ↦ hatXiPGaussHilbert ρHat X Y Xstar A a b p n ω)
      (Set.Iic (hatPGaussHilbert ρHat X Y n ω (A b) (Xstar ω))) :=
  monotoneOn_hatXiP (fun m ω' ξ ↦ hatPGaussHilbert ρHat X Y m ω' (A ξ) (Xstar ω')) hab n ω
end HatXiPGaussHilbertDefs

section HatXiPGaussCDefs
variable {H₁ Ω : Type*} (ρHat : ℕ → Ω → H₁ → C(unitInterval, ℝ)) (X : ℤ → Ω → H₁)
  (Y : ℤ → Ω → C(unitInterval, ℝ)) (Xstar : Ω → H₁) (A : ℝ → Set C(unitInterval, ℝ))
/-- Conditional Gaussian (`C[0, 1]`) level-inversion estimator `\hat ξ_p^G(X)`. -/
noncomputable def hatXiPGaussC (a b p : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  hatXiP (fun m ω' ξ ↦ hatPGaussC ρHat X Y m ω' (A ξ) (Xstar ω')) a b p n ω
theorem hatXiPGaussC_def (a b p : ℝ) (n : ℕ) (ω : Ω) :
    hatXiPGaussC ρHat X Y Xstar A a b p n ω =
      sInf {ξ ∈ Set.Icc a b | p ≤ hatPGaussC ρHat X Y n ω (A ξ) (Xstar ω)} := by rfl
theorem monotoneOn_hatXiPGaussC {a b : ℝ} (hab : a ≤ b) (n : ℕ) (ω : Ω) :
    MonotoneOn (fun p ↦ hatXiPGaussC ρHat X Y Xstar A a b p n ω)
      (Set.Iic (hatPGaussC ρHat X Y n ω (A b) (Xstar ω))) :=
  monotoneOn_hatXiP (fun m ω' ξ ↦ hatPGaussC ρHat X Y m ω' (A ξ) (Xstar ω')) hab n ω
end HatXiPGaussCDefs

/-- Equivalence between sequential and continuous right-continuity for monotone set families. -/
theorem iInter_Ioc_eq_iff_iInter_nat {H₂ : Type*} {a b : ℝ} {A : ℝ → Set H₂}
    (hA_mono : MonotoneOn A (Set.Icc a b)) {ξ : ℝ} (hξ : ξ ∈ Set.Ico a b) :
    (⋂ r ∈ Set.Ioc ξ b, A r) = A ξ ↔
      (⋂ k : ℕ, A (min b (ξ + 1 / (k + 1 : ℝ)))) = A ξ := by
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 1 : ℝ) := fun k ↦ by positivity
  refine ⟨fun hIoc ↦ Set.Subset.antisymm (fun y hy ↦ ?_) (fun y hy ↦ Set.mem_iInter.mpr fun k ↦ ?_),
    fun hnat ↦ Set.Subset.antisymm (fun y hy ↦ ?_) (fun y hy ↦ Set.mem_iInter₂.mpr fun r hr ↦
      hA_mono ⟨hξ.1, hξ.2.le⟩ ⟨hξ.1.trans hr.1.le, hr.2⟩ hr.1.le hy)⟩
  · rw [← hIoc, Set.mem_iInter₂]; intro r hr
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hr.1)
    exact hA_mono ⟨le_min (hξ.1.trans hξ.2.le) (by linarith [hξ.1, hpos k]), min_le_left _ _⟩
      ⟨hξ.1.trans hr.1.le, hr.2⟩ (min_le_of_right_le (by linarith)) (Set.mem_iInter.mp hy k)
  · have hge : ξ ≤ min b (ξ + 1 / (k + 1 : ℝ)) := le_min hξ.2.le (by linarith [hpos k])
    exact hA_mono ⟨hξ.1, hξ.2.le⟩ ⟨hξ.1.trans hge, min_le_left _ _⟩ hge hy
  · rw [← hnat, Set.mem_iInter]; intro k
    exact Set.mem_iInter₂.mp hy _ ⟨lt_min hξ.2 (by linarith [hpos k]), min_le_left _ _⟩

/-- Right-continuity of `ξ ↦ μ.real (A ξ)` on `[a, b)` for any finite measure `μ` and monotone
right-continuous measurable family `A`. -/
theorem continuousWithinAt_measureReal_of_iInter_Ioc
    {H₂ : Type*} [MeasurableSpace H₂] (μ : Measure H₂) [IsFiniteMeasure μ]
    {a b : ℝ} {A : ℝ → Set H₂} (hA_meas : ∀ ξ ∈ Set.Icc a b, MeasurableSet (A ξ))
    (hA_mono : MonotoneOn A (Set.Icc a b))
    (hA_rc : ∀ ξ ∈ Set.Ico a b, (⋂ r ∈ Set.Ioc ξ b, A r) = A ξ)
    {ξ : ℝ} (hξ : ξ ∈ Set.Ico a b) :
    ContinuousWithinAt (fun r ↦ μ.real (A r)) (Set.Ici ξ) ξ := by
  let seq : ℕ → ℝ := fun k ↦ min b (ξ + 1 / (k + 1 : ℝ))
  have hmem : ∀ k, seq k ∈ Set.Icc a b := fun k ↦
    ⟨le_min (hξ.1.trans hξ.2.le)
      (by linarith [hξ.1, (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ))]), min_le_left _ _⟩
  have hgt : ∀ k, ξ < seq k := fun k ↦
    lt_min hξ.2 (by linarith [(by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ))])
  have hanti : Antitone (fun k ↦ A (seq k)) := fun i j hij ↦
    hA_mono (hmem j) (hmem i) <| min_le_min_left b <| add_le_add le_rfl
      (one_div_le_one_div_of_le (Nat.cast_add_one_pos (α := ℝ) i)
        (add_le_add (Nat.cast_le.mpr hij) le_rfl))
  have htend : Tendsto (fun k ↦ μ.real (A (seq k))) atTop (𝓝 (μ.real (A ξ))) := by
    have henn : Tendsto (fun k ↦ μ (A (seq k))) atTop (𝓝 (μ (A ξ))) := by
      rw [← (iInter_Ioc_eq_iff_iInter_nat hA_mono hξ).mp (hA_rc ξ hξ)]
      exact tendsto_measure_iInter_atTop (fun k ↦ (hA_meas _ (hmem k)).nullMeasurableSet)
        hanti ⟨0, measure_ne_top μ _⟩
    exact (ENNReal.continuousAt_toReal (measure_ne_top μ (A ξ))).tendsto.comp henn
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine ⟨seq k - ξ, sub_pos.mpr (hgt k), fun r hr hdist ↦ ?_⟩
  have hle : r ≤ seq k := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr)] at hdist; linarith
  have hrm : r ∈ Set.Icc a b := ⟨hξ.1.trans hr, hle.trans (min_le_left _ _)⟩
  have h1 : μ.real (A ξ) ≤ μ.real (A r) := measureReal_mono (hA_mono ⟨hξ.1, hξ.2.le⟩ hrm hr)
  have h2 : μ.real (A r) ≤ μ.real (A (seq k)) := measureReal_mono (hA_mono hrm (hmem k) hle)
  have hk' := hk k le_rfl
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))] at hk'
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)]; linarith

/-- Right-continuity of `hatPB` on `[a, b)` for a monotone right-continuous family of sets. -/
theorem continuousWithinAt_hatPB_of_iInter_Ioc
    {H₁ H₂ Ω : Type*} [Add H₂] [Sub H₂]
    (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂)
    {a b : ℝ} {A : ℝ → Set H₂} (hA_mono : MonotoneOn A (Set.Icc a b))
    (hA_rc : ∀ ξ ∈ Set.Ico a b, (⋂ r ∈ Set.Ioc ξ b, A r) = A ξ)
    (n : ℕ) (ω : Ω) (x : H₁) {ξ : ℝ} (hξ : ξ ∈ Set.Ico a b) :
    ContinuousWithinAt (fun r ↦ hatPB ρHat X Y n ω (A r) x) (Set.Ici ξ) ξ := by
  have hpt : ∀ k : ℕ, ∃ r₀ ∈ Set.Ioc ξ b, ∀ r ∈ Set.Icc ξ r₀,
      Set.indicator (A r) (fun _ ↦ (1 : ℝ)) (ρHat n ω x + hatEps ρHat X Y n k ω) =
        Set.indicator (A ξ) (fun _ ↦ (1 : ℝ)) (ρHat n ω x + hatEps ρHat X Y n k ω) := fun k ↦ by
    let z := ρHat n ω x + hatEps ρHat X Y n k ω
    by_cases hz : z ∈ A ξ
    · refine ⟨b, ⟨hξ.2, le_rfl⟩, fun r hr ↦ ?_⟩
      rw [Set.indicator_of_mem (hA_mono ⟨hξ.1, hξ.2.le⟩ ⟨hξ.1.trans hr.1, hr.2⟩ hr.1 hz),
        Set.indicator_of_mem hz]
    · have hnot : z ∉ ⋂ r ∈ Set.Ioc ξ b, A r := by rwa [hA_rc ξ hξ]
      rw [Set.mem_iInter₂] at hnot; push Not at hnot; obtain ⟨r₀, hr₀, hzr₀⟩ := hnot
      refine ⟨r₀, hr₀, fun r hr ↦ ?_⟩
      rw [Set.indicator_of_notMem fun hm ↦ hzr₀ (hA_mono ⟨hξ.1.trans hr.1, hr.2.trans hr₀.2⟩
        ⟨hξ.1.trans hr₀.1.le, hr₀.2⟩ hr.2 hm), Set.indicator_of_notMem hz]
  choose r₀ hr₀_mem hr₀_eq using hpt
  let S : Finset ℝ := insert b ((Finset.range n).image r₀)
  have hS_ne : S.Nonempty := ⟨b, Finset.mem_insert_self _ _⟩
  have hgt : ξ < S.min' hS_ne := (Finset.lt_min'_iff S hS_ne).mpr fun s hs ↦ by
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · exact hξ.2
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hs'; exact (hr₀_mem k).1
  refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hgt), self_mem_nhdsWithin] with r hr1 hr2
  rw [hatPB_def, hatPB_def]; congr 1
  exact Finset.sum_congr rfl fun k hk ↦ hr₀_eq k r ⟨hr2, hr1.le.trans
    (Finset.min'_le S (r₀ k) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem r₀ hk)))⟩

/-- Right-continuity of `hatPGaussHilbert` on `[a, b)` for a monotone right-continuous family. -/
theorem continuousWithinAt_hatPGaussHilbert_of_iInter_Ioc
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂)
    {a b : ℝ} {A : ℝ → Set H₂} (hA_meas : ∀ ξ ∈ Set.Icc a b, MeasurableSet (A ξ))
    (hA_mono : MonotoneOn A (Set.Icc a b))
    (hA_rc : ∀ ξ ∈ Set.Ico a b, (⋂ r ∈ Set.Ioc ξ b, A r) = A ξ)
    (n : ℕ) (ω : Ω) (x : H₁) {ξ : ℝ} (hξ : ξ ∈ Set.Ico a b) :
    ContinuousWithinAt (fun r ↦ hatPGaussHilbert ρHat X Y n ω (A r) x) (Set.Ici ξ) ξ := by
  simp_rw [hatPGaussHilbert_def]
  exact continuousWithinAt_measureReal_of_iInter_Ioc
    (gaussPredLawHilbert ρHat X Y n ω x) hA_meas hA_mono hA_rc hξ

/-- Right-continuity of `hatPGaussC` on `[a, b)` for a monotone right-continuous family. -/
theorem continuousWithinAt_hatPGaussC_of_iInter_Ioc
    {H₁ Ω : Type*} (ρHat : ℕ → Ω → H₁ → C(unitInterval, ℝ)) (X : ℤ → Ω → H₁)
    (Y : ℤ → Ω → C(unitInterval, ℝ)) {a b : ℝ} {A : ℝ → Set C(unitInterval, ℝ)}
    (hA_meas : ∀ ξ ∈ Set.Icc a b, MeasurableSet (A ξ)) (hA_mono : MonotoneOn A (Set.Icc a b))
    (hA_rc : ∀ ξ ∈ Set.Ico a b, (⋂ r ∈ Set.Ioc ξ b, A r) = A ξ)
    (n : ℕ) (ω : Ω) (x : H₁) {ξ : ℝ} (hξ : ξ ∈ Set.Ico a b) :
    ContinuousWithinAt (fun r ↦ hatPGaussC ρHat X Y n ω (A r) x) (Set.Ici ξ) ξ := by
  simp_rw [hatPGaussC_def]
  exact continuousWithinAt_measureReal_of_iInter_Ioc
    (gaussPredLawC ρHat X Y n ω x) hA_meas hA_mono hA_rc hξ

private lemma abs_eval_hatXiP_sub_le
    {a b p δ : ℝ} (hab : a < b) {w f : ℝ → ℝ} (hw_cont : ContinuousOn w (Set.Icc a b))
    (hf_rc : ∀ ξ ∈ Set.Ico a b, ContinuousWithinAt f (Set.Ici ξ) ξ)
    (hsup : ∀ ξ ∈ Set.Icc a b, |f ξ - w ξ| < δ)
    (ha_cross : δ < p - w a) (hb_cross : δ < w b - p) :
    let ξhat := sInf {ξ ∈ Set.Icc a b | p ≤ f ξ}
    ξhat ∈ Set.Icc a b ∧ |w ξhat - p| ≤ δ := by
  intro ξhat
  let S : Set ℝ := {ξ ∈ Set.Icc a b | p ≤ f ξ}
  have hfa : f a < p := by linarith [(abs_lt.mp (hsup a (Set.left_mem_Icc.mpr hab.le))).2]
  have hfb : p < f b := by linarith [(abs_lt.mp (hsup b (Set.right_mem_Icc.mpr hab.le))).1]
  have hSne : S.Nonempty := ⟨b, Set.right_mem_Icc.mpr hab.le, hfb.le⟩
  have hSbdd : BddBelow S := ⟨a, fun _ hξ ↦ hξ.1.1⟩
  have hξm : ξhat ∈ Set.Icc a b :=
    ⟨le_csInf hSne fun _ hξ ↦ hξ.1.1, csInf_le hSbdd ⟨Set.right_mem_Icc.mpr hab.le, hfb.le⟩⟩
  have hfge : p ≤ f ξhat := by
    rcases eq_or_lt_of_le hξm.2 with hξb | hξlt
    · rw [hξb]; exact hfb.le
    · have hseq : ∀ k : ℕ, ∃ x ∈ S, ξhat ≤ x ∧ x < ξhat + 1 / (k + 1 : ℝ) := fun k ↦ by
        obtain ⟨x, hxS, hxlt⟩ := exists_lt_of_csInf_lt hSne (b := ξhat + 1 / (k + 1 : ℝ))
          (by linarith [(by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ))])
        exact ⟨x, hxS, csInf_le hSbdd hxS, hxlt⟩
      choose x hxS hxge hxlt using hseq
      have ht1 : Tendsto (fun k : ℕ ↦ ξhat + 1 / (k + 1 : ℝ)) atTop (𝓝 ξhat) := by
        simpa using (tendsto_const_nhds (x := ξhat)).add tendsto_one_div_add_atTop_nhds_zero_nat
      have hxt : Tendsto x atTop (𝓝[Set.Ici ξhat] ξhat) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht1 hxge
            fun k ↦ (hxlt k).le)
          (Eventually.of_forall hxge)
      exact ge_of_tendsto ((hf_rc ξhat ⟨hξm.1, hξlt⟩).tendsto.comp hxt)
        (Eventually.of_forall fun k ↦ (hxS k).2)
  have hξa : a < ξhat := lt_of_le_of_ne hξm.1 fun h ↦ by rw [← h] at hfge; linarith
  have hwge : p - δ ≤ w ξhat := by linarith [(abs_lt.mp (hsup ξhat hξm)).2]
  have hwle : w ξhat ≤ p + δ := by
    let y : ℕ → ℝ := fun k ↦ max a (ξhat - 1 / (k + 1 : ℝ))
    have hym : ∀ k, y k ∈ Set.Icc a b := fun k ↦
      ⟨le_max_left _ _, max_le hab.le
        (by linarith [hξm.2, (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ))])⟩
    have hsub : Tendsto (fun k : ℕ ↦ ξhat - 1 / (k + 1 : ℝ)) atTop (𝓝 ξhat) := by
      simpa using (tendsto_const_nhds (x := ξhat)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    have hyt : Tendsto y atTop (𝓝[Set.Icc a b] ξhat) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [y, max_eq_right hξa.le] using (tendsto_const_nhds (x := a)).max hsub)
        (Eventually.of_forall hym)
    refine le_of_tendsto ((hw_cont ξhat hξm).tendsto.comp hyt) (Eventually.of_forall fun k ↦ ?_)
    have hfy : f (y k) < p := not_le.mp fun hge ↦
      (max_lt hξa (by linarith [(by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ))])).not_ge
        (csInf_le hSbdd ⟨hym k, hge⟩)
    dsimp only [Function.comp_apply]; linarith [(abs_lt.mp (hsup (y k) (hym k))).1]
  exact ⟨hξm, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma tendsto_measure_le_one_div_zero_loc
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

private lemma tendsto_finset_sum_ennreal_zero_loc
    {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ≥0∞}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Corollary `cor:unif` Part (i) (abstract process, with strict-crossing repair):**
`W(hatXiP n ω, ω) →^P p`. -/
theorem tendstoInMeasure_eval_hatXiP_process
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {a b p : ℝ} (hab : a < b) {W : ℝ → Ω → ℝ} {hatP : ℕ → Ω → ℝ → ℝ}
    (hWa_meas : AEMeasurable (W a) P) (hWb_meas : AEMeasurable (W b) P)
    (hW_cont : ∀ᵐ ω ∂P, ContinuousOn (fun ξ ↦ W ξ ω) (Set.Icc a b))
    (hcross : ∀ᵐ ω ∂P, W a ω < p ∧ p < W b ω)
    (hhatP_rc : ∀ n ω, ∀ ξ ∈ Set.Ico a b, ContinuousWithinAt (hatP n ω) (Set.Ici ξ) ξ)
    (hunif : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ P {ω | ∃ ξ ∈ Set.Icc a b, δ ≤ |hatP n ω ξ - W ξ ω|}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω ↦ W (hatXiP hatP a b p n ω) ω) atTop (fun _ ↦ p) := by
  rw [tendstoInMeasure_iff_dist]; intro ε hε; rw [ENNReal.tendsto_nhds_zero]; intro η hη
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  let γ : Ω → ℝ := fun ω ↦ min (p - W a ω) (W b ω - p)
  obtain ⟨m, hm⟩ := ((ENNReal.tendsto_nhds_zero.mp (tendsto_measure_le_one_div_zero_loc
    ((aemeasurable_const.sub hWa_meas).min (hWb_meas.sub aemeasurable_const))
    (hcross.mono fun _ ⟨h1, h2⟩ ↦ lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)))) (η / 2) hη2).exists
  let δ : ℝ := min (ε / 2) (1 / (m + 1 : ℝ))
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp (hunif δ (lt_min (half_pos hε) (by positivity))))
    (η / 2) hη2] with n hn
  let Ωc : Set Ω := {ω | ContinuousOn (fun ξ ↦ W ξ ω) (Set.Icc a b)}
  let Gm : Set Ω := {ω | γ ω ≤ 1 / (m + 1 : ℝ)}
  let BadS : Set Ω := {ω | ∃ ξ ∈ Set.Icc a b, δ ≤ |hatP n ω ξ - W ξ ω|}
  have hsub : {ω | ε ≤ dist (W (hatXiP hatP a b p n ω) ω) p} ⊆ Ωcᶜ ∪ Gm ∪ BadS := fun ω hω ↦ by
    by_cases hωc : ω ∈ Ωc; swap; · exact Or.inl (Or.inl hωc)
    by_cases hωg : ω ∈ Gm; · exact Or.inl (Or.inr hωg)
    refine Or.inr ?_; by_contra hns
    simp only [BadS, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hns
    have hδl : δ < γ ω := (min_le_right _ _).trans_lt (not_le.mp hωg)
    have hres := abs_eval_hatXiP_sub_le hab hωc (hhatP_rc n ω) hns
      (hδl.trans_le (min_le_left _ _)) (hδl.trans_le (min_le_right _ _))
    change ε ≤ dist (W (hatXiP hatP a b p n ω) ω) p at hω; rw [Real.dist_eq, hatXiP_def] at hω
    linarith [hres.2, min_le_left (ε / 2) (1 / (m + 1 : ℝ))]
  calc P {ω | ε ≤ dist (W (hatXiP hatP a b p n ω) ω) p}
      ≤ (P Ωcᶜ + P Gm) + P BadS := ((measure_mono hsub).trans (measure_union_le _ _)).trans
        (add_le_add (measure_union_le _ _) le_rfl)
    _ = P Gm + P BadS := by rw [show P Ωcᶜ = 0 from ae_iff.mp hW_cont, zero_add]
    _ ≤ η / 2 + η / 2 := add_le_add hm hn
    _ = η := ENNReal.add_halves η

private lemma xiP_eq_of_strictMono {a b p : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Icc a b)) (hw_strict : StrictMonoOn w (Set.Icc a b))
    (hcross : w a < p ∧ p < w b) :
    let ξ₀ := sInf {ξ ∈ Set.Icc a b | p ≤ w ξ}; ξ₀ ∈ Set.Icc a b ∧ w ξ₀ = p := by
  intro ξ₀
  obtain ⟨c, hcm, hwc⟩ := intermediate_value_Icc hab.le hw_cont ⟨hcross.1.le, hcross.2.le⟩
  have hSeq : {ξ ∈ Set.Icc a b | p ≤ w ξ} = Set.Icc c b := by
    ext ξ; refine ⟨fun ⟨hξ, hle⟩ ↦ ⟨not_lt.mp fun hlt ↦ by linarith [hw_strict hξ hcm hlt], hξ.2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨hcm.1.trans h1, h2⟩, (eq_or_lt_of_le h1).elim (fun h ↦ h ▸ hwc.symm.le)
        fun hlt ↦ hwc ▸ (hw_strict hcm ⟨hcm.1.trans h1, h2⟩ hlt).le⟩⟩
  have : ξ₀ = c := by dsimp only [ξ₀]; rw [hSeq, csInf_Icc hcm.2]
  rw [this]; exact ⟨hcm, hwc⟩

private lemma exists_grid_interval_between
    {a b ε : ℝ} (hab : a < b) {M : ℕ} (hM : 0 < M) (hmesh : 2 * ((b - a) / (M : ℝ)) < ε)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : ε ≤ y - x) :
    ∃ i : Fin M, x < a + (i.1 : ℝ) * ((b - a) / (M : ℝ)) ∧
      a + ((i.1 + 1 : ℕ) : ℝ) * ((b - a) / (M : ℝ)) < y := by
  let h : ℝ := (b - a) / (M : ℝ); let j : ℕ := Nat.floor ((x - a) / h)
  have hh : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hM)
  have hMh : (M : ℝ) * h = b - a := mul_div_cancel₀ (b - a) (Nat.cast_ne_zero.mpr hM.ne')
  have h1 : x < a + ((j + 1 : ℕ) : ℝ) * h := by
    push_cast; linarith [(div_lt_iff₀ hh).mp (Nat.lt_floor_add_one ((x - a) / h))]
  have h2 : a + ((j + 2 : ℕ) : ℝ) * h < y := by
    push_cast
    linarith [(le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hx.1) hh.le))]
  have hj2 : j + 2 < M := by
    exact_mod_cast (mul_lt_mul_iff_left₀ hh).mp (by linarith [h2.trans_le hy.2, hMh] :
      ((j + 2 : ℕ) : ℝ) * h < (M : ℝ) * h)
  exact ⟨⟨j + 1, by omega⟩, h1, h2⟩

/-- **Corollary `cor:unif` Part (ii) (abstract process, with strict-crossing repair):**
`hatXiP hatP a b p →^P xiP W a b p`. -/
theorem tendstoInMeasure_hatXiP_process
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {a b p : ℝ} (hab : a < b) {W : ℝ → Ω → ℝ} {hatP : ℕ → Ω → ℝ → ℝ}
    (hW_meas : ∀ ξ ∈ Set.Icc a b, AEMeasurable (W ξ) P)
    (hW_cont : ∀ᵐ ω ∂P, ContinuousOn (fun ξ ↦ W ξ ω) (Set.Icc a b))
    (hW_strict : ∀ᵐ ω ∂P, StrictMonoOn (fun ξ ↦ W ξ ω) (Set.Icc a b))
    (hcross : ∀ᵐ ω ∂P, W a ω < p ∧ p < W b ω)
    (hhatP_rc : ∀ n ω, ∀ ξ ∈ Set.Ico a b, ContinuousWithinAt (hatP n ω) (Set.Ici ξ) ξ)
    (hunif : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ P {ω | ∃ ξ ∈ Set.Icc a b, δ ≤ |hatP n ω ξ - W ξ ω|}) atTop (𝓝 0)) :
    TendstoInMeasure P (hatXiP hatP a b p) atTop (xiP W a b p) := by
  have heval := tendstoInMeasure_eval_hatXiP_process hab
    (hW_meas a (Set.left_mem_Icc.mpr hab.le)) (hW_meas b (Set.right_mem_Icc.mpr hab.le))
    hW_cont hcross hhatP_rc hunif
  rw [tendstoInMeasure_iff_dist]; intro ε hε; rw [ENNReal.tendsto_nhds_zero]; intro η hη
  have hη3 : 0 < η / 3 := ENNReal.div_pos hη.ne' ENNReal.ofNat_ne_top
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * (b - a) / ε)
  let M : ℕ := M₀ + 1; have hMp : 0 < M := Nat.succ_pos M₀
  let h : ℝ := (b - a) / (M : ℝ)
  have hhp : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hMp)
  have hmesh : 2 * h < ε := by
    have := (div_lt_iff₀ hε).mp (hM₀.trans (by exact_mod_cast Nat.lt_succ_self M₀ : (M₀ : ℝ) < M))
    dsimp only [h]; rw [mul_div_assoc', div_lt_iff₀ (Nat.cast_pos.mpr hMp)]; linarith
  let t : ℕ → ℝ := fun k ↦ a + (k : ℝ) * h
  have htm : ∀ k ≤ M, t k ∈ Set.Icc a b := fun k hk ↦ by
    have hMh : (M : ℝ) * h = b - a := mul_div_cancel₀ (b - a) (Nat.cast_ne_zero.mpr hMp.ne')
    exact ⟨by dsimp only [t]; linarith [mul_nonneg (Nat.cast_nonneg k) hhp.le],
      by dsimp only [t]; linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hhp.le]⟩
  let G : ℕ → Set Ω := fun m ↦
    ⋃ i : Fin M, {ω | W (t (i.1 + 1)) ω - W (t i.1) ω ≤ 1 / (m + 1 : ℝ)}
  have hGt : Tendsto (fun m ↦ P (G m)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_finset_sum_ennreal_zero_loc Finset.univ fun i _ ↦ tendsto_measure_le_one_div_zero_loc
        ((hW_meas _ (htm (i.1 + 1) (Nat.succ_le_of_lt i.2))).sub (hW_meas _ (htm i.1 i.2.le)))
        (hW_strict.mono fun _ hs ↦ sub_pos.mpr <|
          hs (htm i.1 i.2.le) (htm (i.1 + 1) (Nat.succ_le_of_lt i.2))
            (by dsimp only [t]; push_cast; linarith)))
      (fun _ ↦ bot_le) fun m ↦ measure_iUnion_fintype_le P _
  obtain ⟨m, hm⟩ := ((ENNReal.tendsto_nhds_zero.mp hGt) (η / 3) hη3).exists
  have hmt : Tendsto (fun n ↦ P {ω | hatXiP hatP a b p n ω ∉ Set.Icc a b}) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]; intro ρ hρ; have hρ2 : 0 < ρ / 2 := ENNReal.half_pos hρ.ne'
    obtain ⟨k, hk⟩ := ((ENNReal.tendsto_nhds_zero.mp (tendsto_measure_le_one_div_zero_loc
      ((hW_meas b (Set.right_mem_Icc.mpr hab.le)).sub aemeasurable_const)
      (hcross.mono fun _ h ↦ sub_pos.mpr h.2))) (ρ / 2) hρ2).exists
    filter_upwards [(ENNReal.tendsto_nhds_zero.mp (hunif (1 / (k + 1 : ℝ)) (by positivity)))
      (ρ / 2) hρ2] with n hn
    have hsub : {ω | hatXiP hatP a b p n ω ∉ Set.Icc a b} ⊆ {ω | W b ω - p ≤ 1 / (k + 1 : ℝ)} ∪
        {ω | ∃ ξ ∈ Set.Icc a b, 1 / (k + 1 : ℝ) ≤ |hatP n ω ξ - W ξ ω|} := fun ω hω ↦ by
      by_cases hH : W b ω - p ≤ 1 / (k + 1 : ℝ); · exact Or.inl hH
      refine Or.inr ?_; by_contra hns
      simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hns
      have hpb : p ≤ hatP n ω b := by
        linarith [not_le.mp hH, (abs_lt.mp (hns b (Set.right_mem_Icc.mpr hab.le))).1]
      exact hω ⟨le_csInf ⟨b, Set.right_mem_Icc.mpr hab.le, hpb⟩ fun _ hξ ↦ hξ.1.1,
        csInf_le ⟨a, fun _ hξ ↦ hξ.1.1⟩ ⟨Set.right_mem_Icc.mpr hab.le, hpb⟩⟩
    exact ((measure_mono hsub).trans (measure_union_le _ _)).trans
      ((add_le_add hk hn).trans_eq (ENNReal.add_halves ρ))
  let δ : ℝ := 1 / (m + 1 : ℝ)
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp hmt) (η / 3) hη3,
    (ENNReal.tendsto_nhds_zero.mp ((tendstoInMeasure_iff_dist.mp heval) δ (by positivity)))
      (η / 3) hη3] with n hn_mem hn_eval
  let Ω₁ : Set Ω := {ω | ContinuousOn (fun ξ ↦ W ξ ω) (Set.Icc a b) ∧
    StrictMonoOn (fun ξ ↦ W ξ ω) (Set.Icc a b) ∧ (W a ω < p ∧ p < W b ω)}
  have hΩ₁ : P Ω₁ᶜ = 0 :=
    ae_iff.mp (by filter_upwards [hW_cont, hW_strict, hcross] with ω h1 h2 h3; exact ⟨h1, h2, h3⟩)
  have hsub : {ω | ε ≤ dist (hatXiP hatP a b p n ω) (xiP W a b p ω)} ⊆
      Ω₁ᶜ ∪ G m ∪ {ω | hatXiP hatP a b p n ω ∉ Set.Icc a b} ∪
        {ω | δ ≤ dist (W (hatXiP hatP a b p n ω) ω) p} := fun ω hω ↦ by
    by_cases hω1 : ω ∈ Ω₁; swap; · exact Or.inl (Or.inl (Or.inl hω1))
    by_cases hωG : ω ∈ G m; · exact Or.inl (Or.inl (Or.inr hωG))
    by_cases hωm : hatXiP hatP a b p n ω ∈ Set.Icc a b; swap; · exact Or.inl (Or.inr hωm)
    refine Or.inr ?_; rcases hω1 with ⟨hcont, hstrict, hcr⟩
    have hξ₀ := xiP_eq_of_strictMono hab hcont hstrict hcr; rw [← xiP_def] at hξ₀
    have hgap : ∀ {x y : ℝ}, x ∈ Set.Icc a b → y ∈ Set.Icc a b → ε ≤ y - x →
        δ < W y ω - W x ω := fun hx hy hxy ↦ by
      obtain ⟨i, hi1, hi2⟩ := exists_grid_interval_between hab hMp hmesh hx hy hxy
      have hgi : δ < W (t (i.1 + 1)) ω - W (t i.1) ω :=
        not_le.mp fun hle ↦ hωG (Set.mem_iUnion.mpr ⟨i, hle⟩)
      linarith [hstrict hx (htm i.1 i.2.le) hi1,
        hstrict (htm (i.1 + 1) (Nat.succ_le_of_lt i.2)) hy hi2]
    change ε ≤ dist (hatXiP hatP a b p n ω) (xiP W a b p ω) at hω
    change δ ≤ dist (W (hatXiP hatP a b p n ω) ω) p; rw [Real.dist_eq] at hω ⊢
    rcases le_or_gt (hatXiP hatP a b p n ω) (xiP W a b p ω) with hle | hgt
    · have h1 := hgap hωm hξ₀.1 (by rwa [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hω)
      rw [hξ₀.2] at h1; exact (le_abs.mpr (Or.inr (by linarith))).trans_eq rfl
    · have h1 := hgap hξ₀.1 hωm (by rwa [abs_of_pos (sub_pos.mpr hgt)] at hω)
      rw [hξ₀.2] at h1; exact le_abs.mpr (Or.inl (by linarith))
  have h3 : η / 3 + η / 3 + η / 3 = η := by
    rw [show η / 3 + η / 3 + η / 3 = (3 : ℝ≥0∞) * (η / 3) by ring,
      ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  calc P {ω | ε ≤ dist (hatXiP hatP a b p n ω) (xiP W a b p ω)}
      ≤ ((P Ω₁ᶜ + P (G m)) + P {ω | hatXiP hatP a b p n ω ∉ Set.Icc a b}) +
          P {ω | δ ≤ dist (W (hatXiP hatP a b p n ω) ω) p} :=
        ((measure_mono hsub).trans (measure_union_le _ _)).trans
          (add_le_add ((measure_union_le _ _).trans
            (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)
    _ = P (G m) + P {ω | hatXiP hatP a b p n ω ∉ Set.Icc a b} +
          P {ω | δ ≤ dist (W (hatXiP hatP a b p n ω) ω) p} := by rw [hΩ₁, zero_add]
    _ ≤ η / 3 + η / 3 + η / 3 := add_le_add (add_le_add hm hn_mem) hn_eval
    _ = η := h3

section CorUnifModel
variable {H₁ Ω : Type*}
  [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [BorelSpace H₁] in
private lemma condProb_mono_loc
    {H₂ : Type*} [MeasurableSpace H₂] [StandardBorelSpace H₂] [Nonempty H₂]
    {Y : Ω → H₂} {X : Ω → H₁} {A B : Set H₂} (hAB : A ⊆ B) (x : H₁) :
    condProb Y X P A x ≤ condProb Y X P B x := by
  rw [condProb_def, condProb_def]; exact measureReal_mono hAB

private lemma measurable_condProb_Xstar_loc
    {H₂ : Type*} [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [StandardBorelSpace H₂] [Nonempty H₂] (M : RegressionModel P (H₁ := H₁) (H₂ := H₂))
    {A : Set H₂} (hA : MeasurableSet A) :
    Measurable (fun ω ↦ condProb M.Ystar M.Xstar P A (M.Xstar ω)) := by
  simp_rw [condProb_def, Measure.real_def]
  exact ((ProbabilityTheory.condDistrib M.Ystar M.Xstar P).measurable_coe hA |>.comp
    M.measurable_Xstar).ennreal_toReal

section CorUnifGeneric
variable {H₂ : Type*} [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [MeasurableSpace H₂]
  [BorelSpace H₂] [StandardBorelSpace H₂] [Nonempty H₂]
  (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) {a b p : ℝ} (hab : a < b)
  {A : ℝ → Set H₂} (hA_meas : ∀ ξ ∈ Set.Icc a b, MeasurableSet (A ξ))
  (hA_mono : MonotoneOn A (Set.Icc a b)) {hatP : ℕ → Ω → ℝ → ℝ}
  (hhatP_mono : ∀ n ω, MonotoneOn (hatP n ω) (Set.Icc a b))
  (hhatP_rc : ∀ n ω, ∀ ξ ∈ Set.Ico a b, ContinuousWithinAt (hatP n ω) (Set.Ici ξ) ξ)
  (hW_cont : ∀ᵐ ω ∂P,
    ContinuousOn (fun ξ ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (Set.Icc a b))
include hab hA_meas hA_mono hhatP_mono hhatP_rc hW_cont

/-- **Corollary `cor:unif` Part (i) (`P(Y ∈ A_{\hat ξ_p(X)} | X) →^P p`, with strict-crossing
repair).** -/
theorem tendstoInMeasure_eval_hatXiP
    (hcross : ∀ᵐ ω ∂P, condProb M.Ystar M.Xstar P (A a) (M.Xstar ω) < p ∧
      p < condProb M.Ystar M.Xstar P (A b) (M.Xstar ω))
    (htend : ∀ ξ ∈ Set.Icc a b, TendstoInMeasure P (fun n ω ↦ hatP n ω ξ) atTop
      (fun ω ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω))) :
    TendstoInMeasure P
      (fun n ω ↦ condProb M.Ystar M.Xstar P (A (hatXiP hatP a b p n ω)) (M.Xstar ω))
      atTop (fun _ ↦ p) :=
  tendstoInMeasure_eval_hatXiP_process hab
    (W := fun ξ ω ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (hatP := hatP)
    (measurable_condProb_Xstar_loc M (hA_meas a (Set.left_mem_Icc.mpr hab.le))).aemeasurable
    (measurable_condProb_Xstar_loc M (hA_meas b (Set.right_mem_Icc.mpr hab.le))).aemeasurable
    hW_cont hcross hhatP_rc
    (fun _ hδ ↦ tendsto_measure_exists_Icc_of_monotone M hab.le hA_meas hA_mono hhatP_mono
      hW_cont htend hδ)

/-- **Corollary `cor:unif` Part (ii) (`\hat ξ_p(X) →^P ξ_p(X)`, with strict-crossing repair).** -/
theorem tendstoInMeasure_hatXiP
    (hW_strict : ∀ᵐ ω ∂P,
      StrictMonoOn (fun ξ ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (Set.Icc a b))
    (hcross : ∀ᵐ ω ∂P, condProb M.Ystar M.Xstar P (A a) (M.Xstar ω) < p ∧
      p < condProb M.Ystar M.Xstar P (A b) (M.Xstar ω))
    (htend : ∀ ξ ∈ Set.Icc a b, TendstoInMeasure P (fun n ω ↦ hatP n ω ξ) atTop
      (fun ω ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω))) :
    TendstoInMeasure P (hatXiP hatP a b p) atTop
      (xiP (fun ξ ω ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) a b p) :=
  tendstoInMeasure_hatXiP_process hab
    (W := fun ξ ω ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (hatP := hatP)
    (fun ξ hξ ↦ (measurable_condProb_Xstar_loc M (hA_meas ξ hξ)).aemeasurable)
    hW_cont hW_strict hcross hhatP_rc
    (fun _ hδ ↦ tendsto_measure_exists_Icc_of_monotone M hab.le hA_meas hA_mono hhatP_mono
      hW_cont htend hδ)
end CorUnifGeneric

/-- **Corollary `cor:unif` Part (i) for `hatPB`.** -/
theorem tendstoInMeasure_eval_hatXiPB
    {H₂ : Type*} [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [SecondCountableTopology H₂] [StandardBorelSpace H₂] [Nonempty H₂]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (E : SampleEstimator P M)
    (hcons : PredictionConsistency P M.ρ E.ρHat M.X M.Xstar) {a b p : ℝ} (hab : a < b)
    {A : ℝ → Set H₂} (hA_meas : ∀ ξ ∈ Set.Icc a b, MeasurableSet (A ξ))
    (hA_mono : MonotoneOn A (Set.Icc a b))
    (hA_rc : ∀ ξ ∈ Set.Ico a b, (⋂ r ∈ Set.Ioc ξ b, A r) = A ξ)
    (hfront : ∀ ξ ∈ Set.Icc a b, P {ω | M.Ystar ω ∈ frontier (A ξ)} = 0)
    (hW_cont : ∀ᵐ ω ∂P,
      ContinuousOn (fun ξ ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (Set.Icc a b))
    (hcross : ∀ᵐ ω ∂P, condProb M.Ystar M.Xstar P (A a) (M.Xstar ω) < p ∧
      p < condProb M.Ystar M.Xstar P (A b) (M.Xstar ω)) :
    TendstoInMeasure P (fun n ω ↦ condProb M.Ystar M.Xstar P
      (A (hatXiPB E.ρHat M.X M.Y M.Xstar A a b p n ω)) (M.Xstar ω)) atTop (fun _ ↦ p) :=
  tendstoInMeasure_eval_hatXiP M hab hA_meas hA_mono
    (hatP := fun n ω ξ ↦ hatPB E.ρHat M.X M.Y n ω (A ξ) (M.Xstar ω))
    (fun n ω _ h₁ _ h₂ hle ↦ hatPB_mono E.ρHat M.X M.Y n ω (hA_mono h₁ h₂ hle) (M.Xstar ω))
    (fun n ω _ hξ ↦ continuousWithinAt_hatPB_of_iInter_Ioc E.ρHat M.X M.Y hA_mono hA_rc n ω
      (M.Xstar ω) hξ)
    hW_cont hcross
    (fun ξ hξ ↦ tendstoInMeasure_hatPB M E hcons (hA_meas ξ hξ) (hfront ξ hξ))

/-- **Corollary `cor:unif` Part (ii) specialized to `hatPB` (`\hat ξ_p^B(X) →^P ξ_p(X)`).** -/
theorem tendstoInMeasure_hatXiPB
    {H₂ : Type*} [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [SecondCountableTopology H₂] [StandardBorelSpace H₂] [Nonempty H₂]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (E : SampleEstimator P M)
    (hcons : PredictionConsistency P M.ρ E.ρHat M.X M.Xstar) {a b p : ℝ} (hab : a < b)
    {A : ℝ → Set H₂} (hA_meas : ∀ ξ ∈ Set.Icc a b, MeasurableSet (A ξ))
    (hA_mono : MonotoneOn A (Set.Icc a b))
    (hA_rc : ∀ ξ ∈ Set.Ico a b, (⋂ r ∈ Set.Ioc ξ b, A r) = A ξ)
    (hfront : ∀ ξ ∈ Set.Icc a b, P {ω | M.Ystar ω ∈ frontier (A ξ)} = 0)
    (hW_cont : ∀ᵐ ω ∂P,
      ContinuousOn (fun ξ ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (Set.Icc a b))
    (hW_strict : ∀ᵐ ω ∂P,
      StrictMonoOn (fun ξ ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (Set.Icc a b))
    (hcross : ∀ᵐ ω ∂P, condProb M.Ystar M.Xstar P (A a) (M.Xstar ω) < p ∧
      p < condProb M.Ystar M.Xstar P (A b) (M.Xstar ω)) :
    TendstoInMeasure P (hatXiPB E.ρHat M.X M.Y M.Xstar A a b p) atTop
      (xiP (fun ξ ω ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) a b p) :=
  tendstoInMeasure_hatXiP M hab hA_meas hA_mono
    (hatP := fun n ω ξ ↦ hatPB E.ρHat M.X M.Y n ω (A ξ) (M.Xstar ω))
    (fun n ω _ h₁ _ h₂ hle ↦ hatPB_mono E.ρHat M.X M.Y n ω (hA_mono h₁ h₂ hle) (M.Xstar ω))
    (fun n ω _ hξ ↦ continuousWithinAt_hatPB_of_iInter_Ioc E.ρHat M.X M.Y hA_mono hA_rc n ω
      (M.Xstar ω) hξ)
    hW_cont hW_strict hcross
    (fun ξ hξ ↦ tendstoInMeasure_hatPB M E hcons (hA_meas ξ hξ) (hfront ξ hξ))

/-- **Corollary `cor:unif` Part (i) for `hatPGaussHilbert`.** -/
theorem tendstoInMeasure_eval_hatXiPGaussHilbert
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (E : SampleEstimator P M)
    [IsGaussian (P.map M.εstar)] (hmean : ∫ ω, M.εstar ω ∂P = 0)
    (hout : OutOfSampleConsistent P M.ρ E.ρHat M.Xstar)
    (hcons : HilbertGaussConsistency P M.ρ E.ρHat M.X)
    {a b p : ℝ} (hab : a < b) {A : ℝ → Set H₂} (hA_meas : ∀ ξ ∈ Set.Icc a b, MeasurableSet (A ξ))
    (hA_mono : MonotoneOn A (Set.Icc a b))
    (hA_rc : ∀ ξ ∈ Set.Ico a b, (⋂ r ∈ Set.Ioc ξ b, A r) = A ξ)
    (hfront : ∀ ξ ∈ Set.Icc a b, P {ω | M.Ystar ω ∈ frontier (A ξ)} = 0)
    (hW_cont : ∀ᵐ ω ∂P,
      ContinuousOn (fun ξ ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (Set.Icc a b))
    (hcross : ∀ᵐ ω ∂P, condProb M.Ystar M.Xstar P (A a) (M.Xstar ω) < p ∧
      p < condProb M.Ystar M.Xstar P (A b) (M.Xstar ω)) :
    TendstoInMeasure P (fun n ω ↦ condProb M.Ystar M.Xstar P
      (A (hatXiPGaussHilbert E.ρHat M.X M.Y M.Xstar A a b p n ω)) (M.Xstar ω)) atTop
      (fun _ ↦ p) :=
  tendstoInMeasure_eval_hatXiP M hab hA_meas hA_mono
    (hatP := fun n ω ξ ↦ hatPGaussHilbert E.ρHat M.X M.Y n ω (A ξ) (M.Xstar ω))
    (fun n ω _ h₁ _ h₂ hle ↦
      hatPGaussHilbert_mono E.ρHat M.X M.Y n ω (hA_mono h₁ h₂ hle) (M.Xstar ω))
    (fun n ω _ hξ ↦ continuousWithinAt_hatPGaussHilbert_of_iInter_Ioc E.ρHat M.X M.Y hA_meas
      hA_mono hA_rc n ω (M.Xstar ω) hξ)
    hW_cont hcross
    (fun ξ hξ ↦ tendstoInMeasure_hatPGaussHilbert M E hmean hout hcons
      (hA_meas ξ hξ) (hfront ξ hξ))

/-- **Corollary `cor:unif` Part (ii) specialized to `hatPGaussHilbert`.** -/
theorem tendstoInMeasure_hatXiPGaussHilbert
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (E : SampleEstimator P M)
    [IsGaussian (P.map M.εstar)] (hmean : ∫ ω, M.εstar ω ∂P = 0)
    (hout : OutOfSampleConsistent P M.ρ E.ρHat M.Xstar)
    (hcons : HilbertGaussConsistency P M.ρ E.ρHat M.X)
    {a b p : ℝ} (hab : a < b) {A : ℝ → Set H₂} (hA_meas : ∀ ξ ∈ Set.Icc a b, MeasurableSet (A ξ))
    (hA_mono : MonotoneOn A (Set.Icc a b))
    (hA_rc : ∀ ξ ∈ Set.Ico a b, (⋂ r ∈ Set.Ioc ξ b, A r) = A ξ)
    (hfront : ∀ ξ ∈ Set.Icc a b, P {ω | M.Ystar ω ∈ frontier (A ξ)} = 0)
    (hW_cont : ∀ᵐ ω ∂P,
      ContinuousOn (fun ξ ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (Set.Icc a b))
    (hW_strict : ∀ᵐ ω ∂P,
      StrictMonoOn (fun ξ ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (Set.Icc a b))
    (hcross : ∀ᵐ ω ∂P, condProb M.Ystar M.Xstar P (A a) (M.Xstar ω) < p ∧
      p < condProb M.Ystar M.Xstar P (A b) (M.Xstar ω)) :
    TendstoInMeasure P (hatXiPGaussHilbert E.ρHat M.X M.Y M.Xstar A a b p) atTop
      (xiP (fun ξ ω ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) a b p) :=
  tendstoInMeasure_hatXiP M hab hA_meas hA_mono
    (hatP := fun n ω ξ ↦ hatPGaussHilbert E.ρHat M.X M.Y n ω (A ξ) (M.Xstar ω))
    (fun n ω _ h₁ _ h₂ hle ↦
      hatPGaussHilbert_mono E.ρHat M.X M.Y n ω (hA_mono h₁ h₂ hle) (M.Xstar ω))
    (fun n ω _ hξ ↦ continuousWithinAt_hatPGaussHilbert_of_iInter_Ioc E.ρHat M.X M.Y hA_meas
      hA_mono hA_rc n ω (M.Xstar ω) hξ)
    hW_cont hW_strict hcross
    (fun ξ hξ ↦ tendstoInMeasure_hatPGaussHilbert M E hmean hout hcons
      (hA_meas ξ hξ) (hfront ξ hξ))

/-- **Corollary `cor:unif` Part (i) for `hatPGaussC`.** -/
theorem tendstoInMeasure_eval_hatXiPGaussC
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ))) (E : SampleEstimator P M)
    [IsGaussian (P.map M.εstar)] (hmean : ∫ ω, M.εstar ω ∂P = 0)
    (hout : OutOfSampleConsistent P M.ρ E.ρHat M.Xstar)
    (hcons : ContinuousGaussConsistency P M.ρ E.ρHat M.X M.Y)
    {a b p : ℝ} (hab : a < b) {A : ℝ → Set C(unitInterval, ℝ)}
    (hA_meas : ∀ ξ ∈ Set.Icc a b, MeasurableSet (A ξ)) (hA_mono : MonotoneOn A (Set.Icc a b))
    (hA_rc : ∀ ξ ∈ Set.Ico a b, (⋂ r ∈ Set.Ioc ξ b, A r) = A ξ)
    (hfront : ∀ ξ ∈ Set.Icc a b, P {ω | M.Ystar ω ∈ frontier (A ξ)} = 0)
    (hW_cont : ∀ᵐ ω ∂P,
      ContinuousOn (fun ξ ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (Set.Icc a b))
    (hcross : ∀ᵐ ω ∂P, condProb M.Ystar M.Xstar P (A a) (M.Xstar ω) < p ∧
      p < condProb M.Ystar M.Xstar P (A b) (M.Xstar ω)) :
    TendstoInMeasure P (fun n ω ↦ condProb M.Ystar M.Xstar P
      (A (hatXiPGaussC E.ρHat M.X M.Y M.Xstar A a b p n ω)) (M.Xstar ω)) atTop (fun _ ↦ p) :=
  tendstoInMeasure_eval_hatXiP M hab hA_meas hA_mono
    (hatP := fun n ω ξ ↦ hatPGaussC E.ρHat M.X M.Y n ω (A ξ) (M.Xstar ω))
    (fun n ω _ h₁ _ h₂ hle ↦ hatPGaussC_mono E.ρHat M.X M.Y n ω (hA_mono h₁ h₂ hle) (M.Xstar ω))
    (fun n ω _ hξ ↦ continuousWithinAt_hatPGaussC_of_iInter_Ioc E.ρHat M.X M.Y hA_meas hA_mono
      hA_rc n ω (M.Xstar ω) hξ)
    hW_cont hcross
    (fun ξ hξ ↦ tendstoInMeasure_hatPGaussC M E hmean hout hcons (hA_meas ξ hξ) (hfront ξ hξ))

/-- **Corollary `cor:unif` Part (ii) specialized to `hatPGaussC` (`\hat ξ_p^G(X) →^P ξ_p(X)`).** -/
theorem tendstoInMeasure_hatXiPGaussC
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ))) (E : SampleEstimator P M)
    [IsGaussian (P.map M.εstar)] (hmean : ∫ ω, M.εstar ω ∂P = 0)
    (hout : OutOfSampleConsistent P M.ρ E.ρHat M.Xstar)
    (hcons : ContinuousGaussConsistency P M.ρ E.ρHat M.X M.Y)
    {a b p : ℝ} (hab : a < b) {A : ℝ → Set C(unitInterval, ℝ)}
    (hA_meas : ∀ ξ ∈ Set.Icc a b, MeasurableSet (A ξ)) (hA_mono : MonotoneOn A (Set.Icc a b))
    (hA_rc : ∀ ξ ∈ Set.Ico a b, (⋂ r ∈ Set.Ioc ξ b, A r) = A ξ)
    (hfront : ∀ ξ ∈ Set.Icc a b, P {ω | M.Ystar ω ∈ frontier (A ξ)} = 0)
    (hW_cont : ∀ᵐ ω ∂P,
      ContinuousOn (fun ξ ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (Set.Icc a b))
    (hW_strict : ∀ᵐ ω ∂P,
      StrictMonoOn (fun ξ ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (Set.Icc a b))
    (hcross : ∀ᵐ ω ∂P, condProb M.Ystar M.Xstar P (A a) (M.Xstar ω) < p ∧
      p < condProb M.Ystar M.Xstar P (A b) (M.Xstar ω)) :
    TendstoInMeasure P (hatXiPGaussC E.ρHat M.X M.Y M.Xstar A a b p) atTop
      (xiP (fun ξ ω ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) a b p) :=
  tendstoInMeasure_hatXiP M hab hA_meas hA_mono
    (hatP := fun n ω ξ ↦ hatPGaussC E.ρHat M.X M.Y n ω (A ξ) (M.Xstar ω))
    (fun n ω _ h₁ _ h₂ hle ↦ hatPGaussC_mono E.ρHat M.X M.Y n ω (hA_mono h₁ h₂ hle) (M.Xstar ω))
    (fun n ω _ hξ ↦ continuousWithinAt_hatPGaussC_of_iInter_Ioc E.ρHat M.X M.Y hA_meas hA_mono
      hA_rc n ω (M.Xstar ω) hξ)
    hW_cont hW_strict hcross
    (fun ξ hξ ↦ tendstoInMeasure_hatPGaussC M E hmean hout hcons (hA_meas ξ hξ) (hfront ξ hξ))

end CorUnifModel
end ConditionalQuantiles

section ERealConditionalQuantiles

/-- **Conditional level inversion `ξ_p(X) = inf {ξ ∈ [a, b] | W(ξ, ω) ≥ p}` on `[a, b] ⊆ EReal`**
(Section 2.1, L350). -/
noncomputable def xiPEReal {Ω : Type*} (W : EReal → Ω → ℝ) (a b : EReal) (p : ℝ) (ω : Ω) : EReal :=
  sInf {ξ ∈ Set.Icc a b | p ≤ W ξ ω}

theorem xiPEReal_def {Ω : Type*} (W : EReal → Ω → ℝ) (a b : EReal) (p : ℝ) (ω : Ω) :
    xiPEReal W a b p ω = sInf {ξ ∈ Set.Icc a b | p ≤ W ξ ω} := by rfl

/-- **Estimated conditional level inversion on `[a, b] ⊆ EReal`** (``). -/
noncomputable def hatXiPEReal
    {Ω : Type*} (hatP : ℕ → Ω → EReal → ℝ) (a b : EReal) (p : ℝ) (n : ℕ) (ω : Ω) : EReal :=
  sInf {ξ ∈ Set.Icc a b | p ≤ hatP n ω ξ}

theorem hatXiPEReal_def
    {Ω : Type*} (hatP : ℕ → Ω → EReal → ℝ) (a b : EReal) (p : ℝ) (n : ℕ) (ω : Ω) :
    hatXiPEReal hatP a b p n ω = sInf {ξ ∈ Set.Icc a b | p ≤ hatP n ω ξ} := by rfl

/-- Unconditional monotonicity of `p ↦ hatXiPEReal hatP a b p n ω` in `EReal` (Section 2.1). -/
theorem monotone_hatXiPEReal
    {Ω : Type*} (hatP : ℕ → Ω → EReal → ℝ) (a b : EReal) (n : ℕ) (ω : Ω) :
    Monotone (fun p ↦ hatXiPEReal hatP a b p n ω) := fun _ _ hp ↦ by
  dsimp only
  rw [hatXiPEReal_def, hatXiPEReal_def]
  exact sInf_le_sInf fun _ ⟨hξ, hle⟩ ↦ ⟨hξ, hp.trans hle⟩

section ERealHatXiDefs
variable {H₁ H₂ Ω : Type*} [Add H₂] [Sub H₂]
  (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂) (Xstar : Ω → H₁)
  (A : EReal → Set H₂)

/-- Residual bootstrap level-inversion estimator on `[a, b] ⊆ EReal`. -/
noncomputable def hatXiPBEReal (a b : EReal) (p : ℝ) (n : ℕ) (ω : Ω) : EReal :=
  hatXiPEReal (fun m ω' ξ ↦ hatPB ρHat X Y m ω' (A ξ) (Xstar ω')) a b p n ω

theorem hatXiPBEReal_def (a b : EReal) (p : ℝ) (n : ℕ) (ω : Ω) :
    hatXiPBEReal ρHat X Y Xstar A a b p n ω =
      sInf {ξ ∈ Set.Icc a b | p ≤ hatPB ρHat X Y n ω (A ξ) (Xstar ω)} := by rfl

theorem monotone_hatXiPBEReal (a b : EReal) (n : ℕ) (ω : Ω) :
    Monotone (fun p ↦ hatXiPBEReal ρHat X Y Xstar A a b p n ω) :=
  monotone_hatXiPEReal (fun m ω' ξ ↦ hatPB ρHat X Y m ω' (A ξ) (Xstar ω')) a b n ω
end ERealHatXiDefs

section ERealHatXiGaussHilbertDefs
variable {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
  (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂) (Xstar : Ω → H₁)
  (A : EReal → Set H₂)

/-- Conditional Gaussian (Hilbert `H₂`) level-inversion estimator on `[a, b] ⊆ EReal`. -/
noncomputable def hatXiPGaussHilbertEReal (a b : EReal) (p : ℝ) (n : ℕ) (ω : Ω) : EReal :=
  hatXiPEReal (fun m ω' ξ ↦ hatPGaussHilbert ρHat X Y m ω' (A ξ) (Xstar ω')) a b p n ω

theorem hatXiPGaussHilbertEReal_def (a b : EReal) (p : ℝ) (n : ℕ) (ω : Ω) :
    hatXiPGaussHilbertEReal ρHat X Y Xstar A a b p n ω =
      sInf {ξ ∈ Set.Icc a b | p ≤ hatPGaussHilbert ρHat X Y n ω (A ξ) (Xstar ω)} := by rfl

theorem monotone_hatXiPGaussHilbertEReal (a b : EReal) (n : ℕ) (ω : Ω) :
    Monotone (fun p ↦ hatXiPGaussHilbertEReal ρHat X Y Xstar A a b p n ω) :=
  monotone_hatXiPEReal (fun m ω' ξ ↦ hatPGaussHilbert ρHat X Y m ω' (A ξ) (Xstar ω')) a b n ω
end ERealHatXiGaussHilbertDefs

section ERealHatXiGaussCDefs
variable {H₁ Ω : Type*} (ρHat : ℕ → Ω → H₁ → C(unitInterval, ℝ)) (X : ℤ → Ω → H₁)
  (Y : ℤ → Ω → C(unitInterval, ℝ)) (Xstar : Ω → H₁) (A : EReal → Set C(unitInterval, ℝ))

/-- Conditional Gaussian (`C[0, 1]`) level-inversion estimator on `[a, b] ⊆ EReal`. -/
noncomputable def hatXiPGaussCEReal (a b : EReal) (p : ℝ) (n : ℕ) (ω : Ω) : EReal :=
  hatXiPEReal (fun m ω' ξ ↦ hatPGaussC ρHat X Y m ω' (A ξ) (Xstar ω')) a b p n ω

theorem hatXiPGaussCEReal_def (a b : EReal) (p : ℝ) (n : ℕ) (ω : Ω) :
    hatXiPGaussCEReal ρHat X Y Xstar A a b p n ω =
      sInf {ξ ∈ Set.Icc a b | p ≤ hatPGaussC ρHat X Y n ω (A ξ) (Xstar ω)} := by rfl

theorem monotone_hatXiPGaussCEReal (a b : EReal) (n : ℕ) (ω : Ω) :
    Monotone (fun p ↦ hatXiPGaussCEReal ρHat X Y Xstar A a b p n ω) :=
  monotone_hatXiPEReal (fun m ω' ξ ↦ hatPGaussC ρHat X Y m ω' (A ξ) (Xstar ω')) a b n ω
end ERealHatXiGaussCDefs

/-- Right-continuity of `ξ ↦ μ.real (A ξ)` on `[a, b) ⊆ EReal` for any finite measure `μ` and
monotone right-continuous measurable family `A : EReal → Set H₂`. -/
theorem continuousWithinAt_measureReal_EReal_of_iInter_Ioc
    {H₂ : Type*} [MeasurableSpace H₂] (μ : Measure H₂) [IsFiniteMeasure μ]
    {a b : EReal} {A : EReal → Set H₂} (hA_meas : ∀ ξ ∈ Set.Icc a b, MeasurableSet (A ξ))
    (hA_mono : MonotoneOn A (Set.Icc a b))
    (hA_rc : ∀ ξ ∈ Set.Ico a b, (⋂ r ∈ Set.Ioc ξ b, A r) = A ξ)
    {ξ : EReal} (hξ : ξ ∈ Set.Ico a b) :
    ContinuousWithinAt (fun r : EReal ↦ μ.real (A r)) (Set.Ici ξ) ξ := by
  obtain ⟨u, _, hu_anti, _, huv, hu_lim, _⟩ := exists_tendsto_Ioo_EReal hξ.2
  have hmem : ∀ k : ℕ, (u k : EReal) ∈ Set.Icc a b := fun k ↦
    ⟨hξ.1.trans (huv k).2.1.le, (EReal.coe_lt_coe_iff.mpr (huv k).1).le.trans (huv k).2.2.le⟩
  have hinter : (⋂ k : ℕ, A (u k : EReal)) = A ξ := by
    refine Set.Subset.antisymm (fun y hy ↦ ?_) (fun y hy ↦ Set.mem_iInter.mpr fun k ↦
      hA_mono ⟨hξ.1, hξ.2.le⟩ (hmem k) (huv k).2.1.le hy)
    rw [← hA_rc ξ hξ, Set.mem_iInter₂]
    intro r hr
    obtain ⟨k, hk⟩ := (hu_lim.eventually (Iio_mem_nhds hr.1)).exists
    exact hA_mono (hmem k) ⟨hξ.1.trans hr.1.le, hr.2⟩ hk.le (Set.mem_iInter.mp hy k)
  have hanti : Antitone (fun k : ℕ ↦ A (u k : EReal)) := fun i j hij ↦
    hA_mono (hmem j) (hmem i) (EReal.coe_le_coe_iff.mpr (hu_anti hij))
  have htend : Tendsto (fun k : ℕ ↦ μ.real (A (u k : EReal))) atTop (𝓝 (μ.real (A ξ))) := by
    have henn : Tendsto (fun k : ℕ ↦ μ (A (u k : EReal))) atTop (𝓝 (μ (A ξ))) := by
      rw [← hinter]
      exact tendsto_measure_iInter_atTop (fun k ↦ (hA_meas _ (hmem k)).nullMeasurableSet)
        hanti ⟨0, measure_ne_top μ _⟩
    exact (ENNReal.continuousAt_toReal (measure_ne_top μ (A ξ))).tendsto.comp henn
  rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp htend ε hε
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Iio_mem_nhds (huv k).2.1] with r hr_lt hr_ge
  have hrm : r ∈ Set.Icc a b := ⟨hξ.1.trans hr_ge, hr_lt.le.trans (hmem k).2⟩
  have h1 : μ.real (A ξ) ≤ μ.real (A r) := measureReal_mono (hA_mono ⟨hξ.1, hξ.2.le⟩ hrm hr_ge)
  have h2 : μ.real (A r) ≤ μ.real (A (u k : EReal)) :=
    measureReal_mono (hA_mono hrm (hmem k) hr_lt.le)
  have hk' := hk k le_rfl
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))] at hk'
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)]; linarith

/-- Right-continuity of `hatPB` on `[a, b) ⊆ EReal` for a monotone right-continuous family. -/
theorem continuousWithinAt_hatPB_EReal_of_iInter_Ioc
    {H₁ H₂ Ω : Type*} [Add H₂] [Sub H₂]
    (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂)
    {a b : EReal} {A : EReal → Set H₂} (hA_mono : MonotoneOn A (Set.Icc a b))
    (hA_rc : ∀ ξ ∈ Set.Ico a b, (⋂ r ∈ Set.Ioc ξ b, A r) = A ξ)
    (n : ℕ) (ω : Ω) (x : H₁) {ξ : EReal} (hξ : ξ ∈ Set.Ico a b) :
    ContinuousWithinAt (fun r : EReal ↦ hatPB ρHat X Y n ω (A r) x) (Set.Ici ξ) ξ := by
  have hpt : ∀ k : ℕ, ∃ r₀ ∈ Set.Ioc ξ b, ∀ r ∈ Set.Icc ξ r₀,
      Set.indicator (A r) (fun _ ↦ (1 : ℝ)) (ρHat n ω x + hatEps ρHat X Y n k ω) =
        Set.indicator (A ξ) (fun _ ↦ (1 : ℝ)) (ρHat n ω x + hatEps ρHat X Y n k ω) := fun k ↦ by
    let z := ρHat n ω x + hatEps ρHat X Y n k ω
    by_cases hz : z ∈ A ξ
    · refine ⟨b, ⟨hξ.2, le_rfl⟩, fun r hr ↦ ?_⟩
      rw [Set.indicator_of_mem (hA_mono ⟨hξ.1, hξ.2.le⟩ ⟨hξ.1.trans hr.1, hr.2⟩ hr.1 hz),
        Set.indicator_of_mem hz]
    · have hnot : z ∉ ⋂ r ∈ Set.Ioc ξ b, A r := by rwa [hA_rc ξ hξ]
      rw [Set.mem_iInter₂] at hnot; push Not at hnot; obtain ⟨r₀, hr₀, hzr₀⟩ := hnot
      refine ⟨r₀, hr₀, fun r hr ↦ ?_⟩
      rw [Set.indicator_of_notMem fun hm ↦ hzr₀ (hA_mono ⟨hξ.1.trans hr.1, hr.2.trans hr₀.2⟩
        ⟨hξ.1.trans hr₀.1.le, hr₀.2⟩ hr.2 hm), Set.indicator_of_notMem hz]
  choose r₀ hr₀_mem hr₀_eq using hpt
  let S : Finset EReal := insert b ((Finset.range n).image r₀)
  have hS_ne : S.Nonempty := ⟨b, Finset.mem_insert_self _ _⟩
  have hgt : ξ < S.min' hS_ne := (Finset.lt_min'_iff S hS_ne).mpr fun s hs ↦ by
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · exact hξ.2
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hs'; exact (hr₀_mem k).1
  refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hgt), self_mem_nhdsWithin] with r hr1 hr2
  rw [hatPB_def, hatPB_def]; congr 1
  exact Finset.sum_congr rfl fun k hk ↦ hr₀_eq k r ⟨hr2, hr1.le.trans
    (Finset.min'_le S (r₀ k) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem r₀ hk)))⟩

/-- Right-continuity of `hatPGaussHilbert` on `[a, b) ⊆ EReal`. -/
theorem continuousWithinAt_hatPGaussHilbert_EReal_of_iInter_Ioc
    {H₁ H₂ Ω : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (ρHat : ℕ → Ω → H₁ → H₂) (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂)
    {a b : EReal} {A : EReal → Set H₂} (hA_meas : ∀ ξ ∈ Set.Icc a b, MeasurableSet (A ξ))
    (hA_mono : MonotoneOn A (Set.Icc a b))
    (hA_rc : ∀ ξ ∈ Set.Ico a b, (⋂ r ∈ Set.Ioc ξ b, A r) = A ξ)
    (n : ℕ) (ω : Ω) (x : H₁) {ξ : EReal} (hξ : ξ ∈ Set.Ico a b) :
    ContinuousWithinAt (fun r : EReal ↦ hatPGaussHilbert ρHat X Y n ω (A r) x) (Set.Ici ξ) ξ := by
  simp_rw [hatPGaussHilbert_def]
  exact continuousWithinAt_measureReal_EReal_of_iInter_Ioc
    (gaussPredLawHilbert ρHat X Y n ω x) hA_meas hA_mono hA_rc hξ

/-- Right-continuity of `hatPGaussC` on `[a, b) ⊆ EReal`. -/
theorem continuousWithinAt_hatPGaussC_EReal_of_iInter_Ioc
    {H₁ Ω : Type*} (ρHat : ℕ → Ω → H₁ → C(unitInterval, ℝ)) (X : ℤ → Ω → H₁)
    (Y : ℤ → Ω → C(unitInterval, ℝ)) {a b : EReal} {A : EReal → Set C(unitInterval, ℝ)}
    (hA_meas : ∀ ξ ∈ Set.Icc a b, MeasurableSet (A ξ)) (hA_mono : MonotoneOn A (Set.Icc a b))
    (hA_rc : ∀ ξ ∈ Set.Ico a b, (⋂ r ∈ Set.Ioc ξ b, A r) = A ξ)
    (n : ℕ) (ω : Ω) (x : H₁) {ξ : EReal} (hξ : ξ ∈ Set.Ico a b) :
    ContinuousWithinAt (fun r : EReal ↦ hatPGaussC ρHat X Y n ω (A r) x) (Set.Ici ξ) ξ := by
  simp_rw [hatPGaussC_def]
  exact continuousWithinAt_measureReal_EReal_of_iInter_Ioc
    (gaussPredLawC ρHat X Y n ω x) hA_meas hA_mono hA_rc hξ

private lemma sInf_Icc_EReal_eq_coe_sInf_Icc
    {a b : EReal} {u₀ v₀ p : ℝ} (hau : a < (u₀ : EReal)) (huv : u₀ < v₀) (hvb : (v₀ : EReal) < b)
    {f : EReal → ℝ} (hf_mono : MonotoneOn f (Set.Icc a b))
    (hfu : f (u₀ : EReal) < p) (hfv : p < f (v₀ : EReal)) :
    sInf {ξ ∈ Set.Icc a b | p ≤ f ξ} =
      ((sInf {x ∈ Set.Icc u₀ v₀ | p ≤ f (x : EReal)} : ℝ) : EReal) := by
  let S : Set EReal := {ξ ∈ Set.Icc a b | p ≤ f ξ}
  let S' : Set ℝ := {x ∈ Set.Icc u₀ v₀ | p ≤ f (x : EReal)}
  have hu_mem : (u₀ : EReal) ∈ Set.Icc a b :=
    ⟨hau.le, (EReal.coe_lt_coe_iff.mpr huv).le.trans hvb.le⟩
  have hv_mem : (v₀ : EReal) ∈ Set.Icc a b :=
    ⟨hau.le.trans (EReal.coe_lt_coe_iff.mpr huv).le, hvb.le⟩
  have hS'_ne : S'.Nonempty := ⟨v₀, Set.right_mem_Icc.mpr huv.le, hfv.le⟩
  have hS'_bdd : BddBelow S' := ⟨u₀, fun _ hx ↦ hx.1.1⟩
  let s : ℝ := sInf S'
  have hs_mem : s ∈ Set.Icc u₀ v₀ :=
    ⟨le_csInf hS'_ne fun _ hx ↦ hx.1.1, csInf_le hS'_bdd ⟨Set.right_mem_Icc.mpr huv.le, hfv.le⟩⟩
  have hu_le : ∀ ξ ∈ S, (u₀ : EReal) ≤ ξ := fun ξ ⟨hξ, hle⟩ ↦ not_lt.mp fun hlt ↦ by
    have hfl : f ξ ≤ f (u₀ : EReal) := hf_mono hξ hu_mem hlt.le
    linarith
  have hle_coe : (s : EReal) ≤ sInf S := le_sInf fun ξ hξ ↦ by
    have hξu : (u₀ : EReal) ≤ ξ := hu_le ξ hξ
    rcases le_or_gt ξ (v₀ : EReal) with hξv | hξv
    · have hnb : ξ ≠ ⊥ := ne_of_gt (bot_le.trans_lt (EReal.bot_lt_coe u₀ |>.trans_le hξu))
      have hnt : ξ ≠ ⊤ := ne_of_lt (hξv.trans_lt (EReal.coe_lt_top v₀))
      have hxS' : ξ.toReal ∈ S' :=
        ⟨⟨EReal.coe_le_coe_iff.mp (by simpa [EReal.coe_toReal hnt hnb] using hξu),
          EReal.coe_le_coe_iff.mp (by simpa [EReal.coe_toReal hnt hnb] using hξv)⟩,
          by simpa [EReal.coe_toReal hnt hnb] using hξ.2⟩
      exact (EReal.coe_le_coe_iff.mpr (csInf_le hS'_bdd hxS')).trans_eq (EReal.coe_toReal hnt hnb)
    · exact (EReal.coe_le_coe_iff.mpr hs_mem.2).trans hξv.le
  have hS_le : sInf S ≤ (v₀ : EReal) := sInf_le ⟨hv_mem, hfv.le⟩
  have hnb : sInf S ≠ ⊥ := ne_of_gt (bot_le.trans_lt ((EReal.bot_lt_coe s).trans_le hle_coe))
  have hnt : sInf S ≠ ⊤ := ne_of_lt (hS_le.trans_lt (EReal.coe_lt_top v₀))
  have hcoe_le : sInf S ≤ (s : EReal) := by
    rw [← EReal.coe_toReal hnt hnb, EReal.coe_le_coe_iff]
    refine le_csInf hS'_ne fun x hx ↦ EReal.coe_le_coe_iff.mp ?_
    rw [EReal.coe_toReal hnt hnb]
    exact sInf_le ⟨⟨hau.le.trans (EReal.coe_le_coe_iff.mpr hx.1.1),
      (EReal.coe_le_coe_iff.mpr hx.1.2).trans hvb.le⟩, hx.2⟩
  exact le_antisymm hcoe_le hle_coe

private lemma choose_crossing_EReal_Icc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {a b : EReal} (hab : a < b) {p : ℝ} {W : EReal → Ω → ℝ}
    (hW_meas : ∀ ξ ∈ Set.Icc a b, AEMeasurable (W ξ) P)
    (hW_mono : ∀ᵐ ω ∂P, MonotoneOn (fun ξ ↦ W ξ ω) (Set.Icc a b))
    (hW_cont : ∀ᵐ ω ∂P, ContinuousOn (fun ξ ↦ W ξ ω) (Set.Icc a b))
    (hcross : ∀ᵐ ω ∂P, W a ω < p ∧ p < W b ω)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ (u₀ v₀ : ℝ) (E : Set Ω),
      u₀ < v₀ ∧ a < (u₀ : EReal) ∧ (v₀ : EReal) < b ∧
      MeasurableSet E ∧ P Eᶜ ≤ η ∧
      ∀ᵐ ω ∂(P.restrict E), W (u₀ : EReal) ω < p ∧ p < W (v₀ : EReal) ω := by
  obtain ⟨u, v, hu_anti, hv_mono, huv, hu_lim, hv_lim⟩ := exists_tendsto_Ioo_EReal hab
  have hu_mem : ∀ k : ℕ, (u k : EReal) ∈ Set.Icc a b := fun k ↦
    ⟨(huv k).2.1.le, (EReal.coe_lt_coe_iff.mpr (huv k).1).le.trans (huv k).2.2.le⟩
  have hv_mem : ∀ k : ℕ, (v k : EReal) ∈ Set.Icc a b := fun k ↦
    ⟨(huv k).2.1.le.trans (EReal.coe_lt_coe_iff.mpr (huv k).1).le, (huv k).2.2.le⟩
  let W_u : ℕ → Ω → ℝ := fun k ↦ (hW_meas (u k : EReal) (hu_mem k)).mk (W (u k : EReal))
  let W_v : ℕ → Ω → ℝ := fun k ↦ (hW_meas (v k : EReal) (hv_mem k)).mk (W (v k : EReal))
  let E : ℕ → Set Ω := fun k ↦ {ω | W_u k ω < p ∧ p < W_v k ω}
  have hE_meas : ∀ k : ℕ, MeasurableSet (E k) := fun k ↦
    ((hW_meas (u k : EReal) (hu_mem k)).measurable_mk measurableSet_Iio).inter
      ((hW_meas (v k : EReal) (hv_mem k)).measurable_mk measurableSet_Ioi)
  let Ω₀ : Set Ω := {ω | MonotoneOn (fun ξ ↦ W ξ ω) (Set.Icc a b) ∧
    ContinuousOn (fun ξ ↦ W ξ ω) (Set.Icc a b) ∧ (W a ω < p ∧ p < W b ω)}
  have hΩ₀ : P Ω₀ᶜ = 0 := ae_iff.mp <| by
    filter_upwards [hW_mono, hW_cont, hcross] with ω h1 h2 h3; exact ⟨h1, h2, h3⟩
  let B : ℕ → Set Ω := fun k ↦ {ω ∈ Ω₀ | ¬(W (u k : EReal) ω < p ∧ p < W (v k : EReal) ω)}
  have hB_anti : Antitone B := fun i j hij ω ⟨hω0, hnot⟩ ↦ ⟨hω0, fun ⟨h1, h2⟩ ↦ hnot
    ⟨(hω0.1 (hu_mem j) (hu_mem i) (EReal.coe_le_coe_iff.mpr (hu_anti hij))).trans_lt h1,
      h2.trans_le (hω0.1 (hv_mem i) (hv_mem j) (EReal.coe_le_coe_iff.mpr (hv_mono hij)))⟩⟩
  have hB_null : P (⋂ k, B k) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) hΩ₀
    intro hω0
    have hca := ((hω0.2.1 a (Set.left_mem_Icc.mpr hab.le)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
        (Eventually.of_forall hu_mem)))
    have hcb := ((hω0.2.1 b (Set.right_mem_Icc.mpr hab.le)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_lim
        (Eventually.of_forall hv_mem)))
    obtain ⟨k, hk⟩ := ((hca.eventually (Iio_mem_nhds hω0.2.2.1)).and
      (hcb.eventually (Ioi_mem_nhds hω0.2.2.2))).exists
    exact (Set.mem_iInter.mp hω k).2 hk
  have hB_meas : ∀ k : ℕ, NullMeasurableSet (B k) P := fun k ↦ by
    have hsub_ae : (E k)ᶜ =ᵐ[P] (B k : Set Ω) := by
      have hae_eq : ∀ᵐ ω ∂P, W_u k ω = W (u k : EReal) ω ∧ W_v k ω = W (v k : EReal) ω :=
        ((hW_meas (u k : EReal) (hu_mem k)).ae_eq_mk.symm).and
          ((hW_meas (v k : EReal) (hv_mem k)).ae_eq_mk.symm)
      filter_upwards [hae_eq, hW_mono, hW_cont, hcross] with ω ⟨he1, he2⟩ hm hc hcr
      simp only [B, E, Ω₀, Set.mem_compl_iff, Set.mem_ofPred_eq, he1, he2,
        show (MonotoneOn (fun ξ ↦ W ξ ω) (Set.Icc a b) ∧
          ContinuousOn (fun ξ ↦ W ξ ω) (Set.Icc a b) ∧ W a ω < p ∧ p < W b ω) ↔ True from
          iff_true_intro ⟨hm, hc, hcr⟩, true_and]
    exact NullMeasurableSet.congr (hE_meas k).compl.nullMeasurableSet hsub_ae
  have hB_lim : Tendsto (fun k ↦ P (B k)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop hB_meas hB_anti ⟨0, measure_ne_top P _⟩
    rwa [hB_null] at ht
  have hEc_lim : Tendsto (fun k ↦ P (E k)ᶜ) atTop (𝓝 0) := by
    refine hB_lim.congr fun k ↦ measure_congr ?_
    have hae_eq : ∀ᵐ ω ∂P, W_u k ω = W (u k : EReal) ω ∧ W_v k ω = W (v k : EReal) ω :=
      ((hW_meas (u k : EReal) (hu_mem k)).ae_eq_mk.symm).and
        ((hW_meas (v k : EReal) (hv_mem k)).ae_eq_mk.symm)
    filter_upwards [hae_eq, hW_mono, hW_cont, hcross] with ω ⟨he1, he2⟩ hm hc hcr
    simp only [B, E, Ω₀, Set.mem_compl_iff, Set.mem_ofPred_eq, he1, he2,
      show (MonotoneOn (fun ξ ↦ W ξ ω) (Set.Icc a b) ∧
        ContinuousOn (fun ξ ↦ W ξ ω) (Set.Icc a b) ∧ W a ω < p ∧ p < W b ω) ↔ True from
        iff_true_intro ⟨hm, hc, hcr⟩, true_and]
  obtain ⟨k, hk⟩ := ((ENNReal.tendsto_nhds_zero.mp hEc_lim) η hη).exists
  refine ⟨u k, v k, E k, (huv k).1, (huv k).2.1, (huv k).2.2, hE_meas k, hk, ?_⟩
  have hae_eq : ∀ᵐ ω ∂P, W_u k ω = W (u k : EReal) ω ∧ W_v k ω = W (v k : EReal) ω :=
    ((hW_meas (u k : EReal) (hu_mem k)).ae_eq_mk.symm).and
      ((hW_meas (v k : EReal) (hv_mem k)).ae_eq_mk.symm)
  filter_upwards [ae_restrict_mem (hE_meas k), ae_restrict_of_ae hae_eq] with ω hωE ⟨he1, he2⟩
  rwa [← he1, ← he2]

/-- **Corollary `cor:unif` Part (i) on `[a, b] ⊆ EReal` (abstract process):**
`W(hatXiPEReal n ω, ω) →^P p`. -/
theorem tendstoInMeasure_eval_hatXiPEReal_process
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {a b : EReal} (hab : a < b) {p : ℝ} {W : EReal → Ω → ℝ} {hatP : ℕ → Ω → EReal → ℝ}
    (hW_meas : ∀ ξ ∈ Set.Icc a b, AEMeasurable (W ξ) P)
    (hW_mono : ∀ᵐ ω ∂P, MonotoneOn (fun ξ ↦ W ξ ω) (Set.Icc a b))
    (hW_cont : ∀ᵐ ω ∂P, ContinuousOn (fun ξ ↦ W ξ ω) (Set.Icc a b))
    (hcross : ∀ᵐ ω ∂P, W a ω < p ∧ p < W b ω)
    (hhatP_mono : ∀ n ω, MonotoneOn (hatP n ω) (Set.Icc a b))
    (hhatP_rc : ∀ n ω, ∀ ξ ∈ Set.Ico a b, ContinuousWithinAt (hatP n ω) (Set.Ici ξ) ξ)
    (hunif : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ P {ω | ∃ ξ ∈ Set.Icc a b, δ ≤ |hatP n ω ξ - W ξ ω|}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω ↦ W (hatXiPEReal hatP a b p n ω) ω) atTop (fun _ ↦ p) := by
  rw [tendstoInMeasure_iff_dist]; intro ε hε; rw [ENNReal.tendsto_nhds_zero]; intro η hη
  have hη4 : 0 < η / 4 := ENNReal.div_pos hη.ne' ENNReal.ofNat_ne_top
  obtain ⟨u₀, v₀, E, huv, hau, hvb, hE_meas, hEc_le, hE_cross⟩ :=
    choose_crossing_EReal_Icc hab hW_meas hW_mono hW_cont hcross hη4
  let P' : Measure Ω := P.restrict E
  have hmaps : Set.MapsTo Real.toEReal (Set.Icc u₀ v₀) (Set.Icc a b) := fun x hx ↦
    ⟨hau.le.trans (EReal.coe_le_coe_iff.mpr hx.1),
      (EReal.coe_le_coe_iff.mpr hx.2).trans hvb.le⟩
  let W' : ℝ → Ω → ℝ := fun x ω ↦ W (x : EReal) ω
  let hatP' : ℕ → Ω → ℝ → ℝ := fun n ω x ↦ hatP n ω (x : EReal)
  have hu_mem : (u₀ : EReal) ∈ Set.Icc a b := hmaps (Set.left_mem_Icc.mpr huv.le)
  have hv_mem : (v₀ : EReal) ∈ Set.Icc a b := hmaps (Set.right_mem_Icc.mpr huv.le)
  let γ : Ω → ℝ := fun ω ↦ min (p - W' u₀ ω) (W' v₀ ω - p)
  obtain ⟨m, hm⟩ := ((ENNReal.tendsto_nhds_zero.mp (tendsto_measure_le_one_div_zero_loc
    (P := P') (((aemeasurable_const.sub (hW_meas _ hu_mem).restrict).min
      ((hW_meas _ hv_mem).restrict.sub aemeasurable_const)))
    (hE_cross.mono fun _ ⟨h1, h2⟩ ↦ lt_min (sub_pos.mpr h1) (sub_pos.mpr h2))))
    (η / 4) hη4).exists
  let δ : ℝ := 1 / (m + 1 : ℝ)
  have heval_P' : TendstoInMeasure P' (fun n ω ↦ W' (hatXiP hatP' u₀ v₀ p n ω) ω) atTop
      (fun _ ↦ p) :=
    tendstoInMeasure_eval_hatXiP_process huv
      (hW_meas _ hu_mem).restrict (hW_meas _ hv_mem).restrict
      ((ae_restrict_of_ae hW_cont).mono fun _ hc ↦
        hc.comp continuous_coe_real_ereal.continuousOn hmaps)
      hE_cross
      (fun n ω x hx ↦ (hhatP_rc n ω (x : EReal) ⟨hau.le.trans (EReal.coe_le_coe_iff.mpr hx.1),
        (EReal.coe_lt_coe_iff.mpr hx.2).trans hvb⟩).comp
        continuous_coe_real_ereal.continuousWithinAt fun _ hle ↦ EReal.coe_le_coe_iff.mpr hle)
      fun d hd ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hunif d hd)
        (fun _ ↦ bot_le) fun n ↦ (Measure.restrict_apply_le E _).trans <|
          measure_mono fun ω ⟨x, hx, h⟩ ↦ ⟨(x : EReal), hmaps hx, h⟩
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp ((tendstoInMeasure_iff_dist.mp heval_P') ε hε))
    (η / 4) hη4, (ENNReal.tendsto_nhds_zero.mp (hunif δ (by positivity))) (η / 4) hη4]
    with n hn_eval hn_unif
  let BadG : Set Ω := {ω | γ ω ≤ δ} ∩ E
  let BadS : Set Ω := {ω | ∃ ξ ∈ Set.Icc a b, δ ≤ |hatP n ω ξ - W ξ ω|}
  let BadE : Set Ω := {ω | ε ≤ dist (W' (hatXiP hatP' u₀ v₀ p n ω) ω) p} ∩ E
  have hsub : {ω | ε ≤ dist (W (hatXiPEReal hatP a b p n ω) ω) p} ⊆
      Eᶜ ∪ BadG ∪ BadS ∪ BadE := fun ω hω ↦ by
    by_cases hωE : ω ∈ E; swap; · exact Or.inl (Or.inl (Or.inl hωE))
    by_cases hωG : ω ∈ BadG; · exact Or.inl (Or.inl (Or.inr hωG))
    by_cases hωS : ω ∈ BadS; · exact Or.inl (Or.inr hωS)
    refine Or.inr ⟨?_, hωE⟩
    have hγ : δ < γ ω := not_le.mp fun hle ↦ hωG ⟨hle, hωE⟩
    have hns : ∀ ξ ∈ Set.Icc a b, |hatP n ω ξ - W ξ ω| < δ := by
      intro ξ hξ; by_contra hge; exact hωS ⟨ξ, hξ, not_lt.mp hge⟩
    have hfu : hatP n ω (u₀ : EReal) < p := by
      linarith [(abs_lt.mp (hns _ hu_mem)).2, hγ.trans_le (min_le_left _ _)]
    have hfv : p < hatP n ω (v₀ : EReal) := by
      linarith [(abs_lt.mp (hns _ hv_mem)).1, hγ.trans_le (min_le_right _ _)]
    have heq : hatXiPEReal hatP a b p n ω = (hatXiP hatP' u₀ v₀ p n ω : EReal) :=
      sInf_Icc_EReal_eq_coe_sInf_Icc hau huv hvb (hhatP_mono n ω) hfu hfv
    change ε ≤ dist (W (hatXiPEReal hatP a b p n ω) ω) p at hω
    rwa [heq] at hω
  have h4 : η / 4 + η / 4 + η / 4 + η / 4 = η := by
    rw [show η / 4 + η / 4 + η / 4 + η / 4 = (4 : ℝ≥0∞) * (η / 4) by ring,
      ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  calc P {ω | ε ≤ dist (W (hatXiPEReal hatP a b p n ω) ω) p}
      ≤ ((P Eᶜ + P BadG) + P BadS) + P BadE :=
        ((measure_mono hsub).trans (measure_union_le _ _)).trans
          (add_le_add ((measure_union_le _ _).trans
            (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)
    _ = P Eᶜ + P' {ω | γ ω ≤ δ} + P BadS +
          P' {ω | ε ≤ dist (W' (hatXiP hatP' u₀ v₀ p n ω) ω) p} := by
        rw [← Measure.restrict_apply' hE_meas, ← Measure.restrict_apply' hE_meas]
    _ ≤ η / 4 + η / 4 + η / 4 + η / 4 :=
        add_le_add (add_le_add (add_le_add hEc_le hm) hn_unif) hn_eval
    _ = η := h4

/-- **Corollary `cor:unif` Part (ii) on `[a, b] ⊆ EReal` (abstract process):**
`hatXiPEReal hatP a b p →^P xiPEReal W a b p` in `EReal`. -/
theorem tendstoInMeasure_hatXiPEReal_process
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {a b : EReal} (hab : a < b) {p : ℝ} {W : EReal → Ω → ℝ} {hatP : ℕ → Ω → EReal → ℝ}
    (hW_meas : ∀ ξ ∈ Set.Icc a b, AEMeasurable (W ξ) P)
    (hW_cont : ∀ᵐ ω ∂P, ContinuousOn (fun ξ ↦ W ξ ω) (Set.Icc a b))
    (hW_strict : ∀ᵐ ω ∂P, StrictMonoOn (fun ξ ↦ W ξ ω) (Set.Icc a b))
    (hcross : ∀ᵐ ω ∂P, W a ω < p ∧ p < W b ω)
    (hhatP_mono : ∀ n ω, MonotoneOn (hatP n ω) (Set.Icc a b))
    (hhatP_rc : ∀ n ω, ∀ ξ ∈ Set.Ico a b, ContinuousWithinAt (hatP n ω) (Set.Ici ξ) ξ)
    (hunif : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ P {ω | ∃ ξ ∈ Set.Icc a b, δ ≤ |hatP n ω ξ - W ξ ω|}) atTop (𝓝 0)) :
    TendstoInMeasure P (hatXiPEReal hatP a b p) atTop (xiPEReal W a b p) := by
  refine tendstoInMeasure_of_ne_top fun ε hε hε_top ↦ ?_
  rw [ENNReal.tendsto_nhds_zero]; intro η hη
  have hη4 : 0 < η / 4 := ENNReal.div_pos hη.ne' ENNReal.ofNat_ne_top
  have hεR : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  have hW_mono : ∀ᵐ ω ∂P, MonotoneOn (fun ξ ↦ W ξ ω) (Set.Icc a b) :=
    hW_strict.mono fun _ h ↦ h.monotoneOn
  obtain ⟨u₀, v₀, E, huv, hau, hvb, hE_meas, hEc_le, hE_cross⟩ :=
    choose_crossing_EReal_Icc hab hW_meas hW_mono hW_cont hcross hη4
  let P' : Measure Ω := P.restrict E
  have hmaps : Set.MapsTo Real.toEReal (Set.Icc u₀ v₀) (Set.Icc a b) := fun x hx ↦
    ⟨hau.le.trans (EReal.coe_le_coe_iff.mpr hx.1),
      (EReal.coe_le_coe_iff.mpr hx.2).trans hvb.le⟩
  let W' : ℝ → Ω → ℝ := fun x ω ↦ W (x : EReal) ω
  let hatP' : ℕ → Ω → ℝ → ℝ := fun n ω x ↦ hatP n ω (x : EReal)
  have hu_mem : (u₀ : EReal) ∈ Set.Icc a b := hmaps (Set.left_mem_Icc.mpr huv.le)
  have hv_mem : (v₀ : EReal) ∈ Set.Icc a b := hmaps (Set.right_mem_Icc.mpr huv.le)
  let γ : Ω → ℝ := fun ω ↦ min (p - W' u₀ ω) (W' v₀ ω - p)
  obtain ⟨m, hm⟩ := ((ENNReal.tendsto_nhds_zero.mp (tendsto_measure_le_one_div_zero_loc
    (P := P') (((aemeasurable_const.sub (hW_meas _ hu_mem).restrict).min
      ((hW_meas _ hv_mem).restrict.sub aemeasurable_const)))
    (hE_cross.mono fun _ ⟨h1, h2⟩ ↦ lt_min (sub_pos.mpr h1) (sub_pos.mpr h2))))
    (η / 4) hη4).exists
  let δ : ℝ := 1 / (m + 1 : ℝ)
  have hxi_P' : TendstoInMeasure P' (hatXiP hatP' u₀ v₀ p) atTop (xiP W' u₀ v₀ p) :=
    tendstoInMeasure_hatXiP_process huv
      (fun x hx ↦ (hW_meas (x : EReal) (hmaps hx)).restrict)
      ((ae_restrict_of_ae hW_cont).mono fun _ hc ↦
        hc.comp continuous_coe_real_ereal.continuousOn hmaps)
      ((ae_restrict_of_ae hW_strict).mono fun _ hs _ hx _ hy hxy ↦
        hs (hmaps hx) (hmaps hy) (EReal.coe_lt_coe_iff.mpr hxy))
      hE_cross
      (fun n ω x hx ↦ (hhatP_rc n ω (x : EReal) ⟨hau.le.trans (EReal.coe_le_coe_iff.mpr hx.1),
        (EReal.coe_lt_coe_iff.mpr hx.2).trans hvb⟩).comp
        continuous_coe_real_ereal.continuousWithinAt fun _ hle ↦ EReal.coe_le_coe_iff.mpr hle)
      fun d hd ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hunif d hd)
        (fun _ ↦ bot_le) fun n ↦ (Measure.restrict_apply_le E _).trans <|
          measure_mono fun ω ⟨x, hx, h⟩ ↦ ⟨(x : EReal), hmaps hx, h⟩
  filter_upwards
    [(ENNReal.tendsto_nhds_zero.mp ((tendstoInMeasure_iff_dist.mp hxi_P') ε.toReal hεR))
      (η / 4) hη4,
     (ENNReal.tendsto_nhds_zero.mp (hunif δ (by positivity))) (η / 4) hη4]
    with n hn_xi hn_unif
  let NullW : Set Ω := {ω | ¬MonotoneOn (fun ξ ↦ W ξ ω) (Set.Icc a b)}
  let NullC : Set Ω := {ω | ¬(W (u₀ : EReal) ω < p ∧ p < W (v₀ : EReal) ω)} ∩ E
  let BadG : Set Ω := {ω | γ ω ≤ δ} ∩ E
  let BadS : Set Ω := {ω | ∃ ξ ∈ Set.Icc a b, δ ≤ |hatP n ω ξ - W ξ ω|}
  let BadX : Set Ω := {ω | ε.toReal ≤ dist (hatXiP hatP' u₀ v₀ p n ω) (xiP W' u₀ v₀ p ω)} ∩ E
  have hNullW : P NullW = 0 := ae_iff.mp hW_mono
  have hNullC : P NullC = 0 := by rw [← Measure.restrict_apply' hE_meas]; exact ae_iff.mp hE_cross
  have hsub : {ω | ε ≤ edist (hatXiPEReal hatP a b p n ω) (xiPEReal W a b p ω)} ⊆
      Eᶜ ∪ NullW ∪ NullC ∪ BadG ∪ BadS ∪ BadX := fun ω hω ↦ by
    by_cases hωE : ω ∈ E; swap; · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hωE))))
    by_cases hωW : ω ∈ NullW; · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hωW))))
    by_cases hωC : ω ∈ NullC; · exact Or.inl (Or.inl (Or.inl (Or.inr hωC)))
    by_cases hωG : ω ∈ BadG; · exact Or.inl (Or.inl (Or.inr hωG))
    by_cases hωS : ω ∈ BadS; · exact Or.inl (Or.inr hωS)
    refine Or.inr ⟨?_, hωE⟩
    have hWm : MonotoneOn (fun ξ ↦ W ξ ω) (Set.Icc a b) := not_not.mp hωW
    have hWcr : W (u₀ : EReal) ω < p ∧ p < W (v₀ : EReal) ω := not_not.mp fun hc ↦ hωC ⟨hc, hωE⟩
    have hγ : δ < γ ω := not_le.mp fun hle ↦ hωG ⟨hle, hωE⟩
    have hns : ∀ ξ ∈ Set.Icc a b, |hatP n ω ξ - W ξ ω| < δ := by
      intro ξ hξ; by_contra hge; exact hωS ⟨ξ, hξ, not_lt.mp hge⟩
    have hfu : hatP n ω (u₀ : EReal) < p := by
      linarith [(abs_lt.mp (hns _ hu_mem)).2, hγ.trans_le (min_le_left _ _)]
    have hfv : p < hatP n ω (v₀ : EReal) := by
      linarith [(abs_lt.mp (hns _ hv_mem)).1, hγ.trans_le (min_le_right _ _)]
    have hxi_eq : xiPEReal W a b p ω = (xiP W' u₀ v₀ p ω : EReal) :=
      sInf_Icc_EReal_eq_coe_sInf_Icc hau huv hvb hWm hWcr.1 hWcr.2
    have hhat_eq : hatXiPEReal hatP a b p n ω = (hatXiP hatP' u₀ v₀ p n ω : EReal) :=
      sInf_Icc_EReal_eq_coe_sInf_Icc hau huv hvb (hhatP_mono n ω) hfu hfv
    change ε ≤ edist (hatXiPEReal hatP a b p n ω) (xiPEReal W a b p ω) at hω
    rw [hhat_eq, hxi_eq] at hω
    have hed : edist (hatXiP hatP' u₀ v₀ p n ω : EReal) (xiP W' u₀ v₀ p ω : EReal) =
        ENNReal.ofReal (dist (hatXiP hatP' u₀ v₀ p n ω) (xiP W' u₀ v₀ p ω)) := by
      rw [← edist_dist]; rfl
    rwa [hed, ENNReal.le_ofReal_iff_toReal_le hε_top dist_nonneg] at hω
  have h4 : η / 4 + η / 4 + η / 4 + η / 4 = η := by
    rw [show η / 4 + η / 4 + η / 4 + η / 4 = (4 : ℝ≥0∞) * (η / 4) by ring,
      ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  calc P {ω | ε ≤ edist (hatXiPEReal hatP a b p n ω) (xiPEReal W a b p ω)}
      ≤ (((((P Eᶜ + P NullW) + P NullC) + P BadG) + P BadS) + P BadX) :=
        ((measure_mono hsub).trans (measure_union_le _ _)).trans
          (add_le_add ((measure_union_le _ _).trans
            (add_le_add ((measure_union_le _ _).trans
              (add_le_add ((measure_union_le _ _).trans
                (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)
    _ = P Eᶜ + P' {ω | γ ω ≤ δ} + P BadS +
          P' {ω | ε.toReal ≤ dist (hatXiP hatP' u₀ v₀ p n ω) (xiP W' u₀ v₀ p ω)} := by
        rw [hNullW, hNullC, add_zero, add_zero,
          ← Measure.restrict_apply' hE_meas, ← Measure.restrict_apply' hE_meas]
    _ ≤ η / 4 + η / 4 + η / 4 + η / 4 :=
        add_le_add (add_le_add (add_le_add hEc_le hm) hn_unif) hn_xi
    _ = η := h4

private lemma ofReal_dist_toReal_le_edist (u v : EReal) {ε : ℝ} (hε : 0 < ε)
    (h : ε ≤ dist u.toReal v.toReal) : ENNReal.ofReal ε ≤ edist u v := by
  induction u <;> induction v <;> simp only [EReal.toReal_bot, EReal.toReal_top,
    EReal.toReal_coe, dist_self] at h
  · linarith
  · exact le_top
  · linarith
  · exact le_top
  · exact (ENNReal.ofReal_le_ofReal h).trans_eq (by rw [← edist_dist]; rfl)
  · exact le_top
  · linarith
  · exact le_top
  · linarith

/-- Real-valued `.toReal` convergence in probability deduced from `EReal` convergence in measure. -/
theorem tendstoInMeasure_toReal_of_ereal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → EReal} {g : Ω → EReal}
    (h : TendstoInMeasure P f atTop g) :
    TendstoInMeasure P (fun n ω ↦ (f n ω).toReal) atTop (fun ω ↦ (g ω).toReal) := by
  rw [tendstoInMeasure_iff_dist]; intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)) (fun _ ↦ bot_le) fun n ↦
    measure_mono fun ω hω ↦ ofReal_dist_toReal_le_edist (f n ω) (g ω) hε hω

section ERealCorUnifModel
variable {H₁ Ω : Type*}
  [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [MeasurableSpace H₁] [BorelSpace H₁]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

section ERealCorUnifGeneric
variable {H₂ : Type*} [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [MeasurableSpace H₂]
  [BorelSpace H₂] [StandardBorelSpace H₂] [Nonempty H₂]
  (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) {a b : EReal} (hab : a < b) {p : ℝ}
  {A : EReal → Set H₂} (hA_meas : ∀ ξ ∈ Set.Icc a b, MeasurableSet (A ξ))
  (hA_mono : MonotoneOn A (Set.Icc a b)) {hatP : ℕ → Ω → EReal → ℝ}
  (hhatP_mono : ∀ n ω, MonotoneOn (hatP n ω) (Set.Icc a b))
  (hhatP_rc : ∀ n ω, ∀ ξ ∈ Set.Ico a b, ContinuousWithinAt (hatP n ω) (Set.Ici ξ) ξ)
  (hW_cont : ∀ᵐ ω ∂P,
    ContinuousOn (fun ξ : EReal ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (Set.Icc a b))
include hab hA_meas hA_mono hhatP_mono hhatP_rc hW_cont

/-- **Corollary `cor:unif` Part (i) on `[a, b] ⊆ EReal`:** `P(Y ∈ A_{\hat ξ_p(X)} | X) →^P p`. -/
theorem tendstoInMeasure_eval_hatXiPEReal
    (hcross : ∀ᵐ ω ∂P, condProb M.Ystar M.Xstar P (A a) (M.Xstar ω) < p ∧
      p < condProb M.Ystar M.Xstar P (A b) (M.Xstar ω))
    (htend : ∀ ξ ∈ Set.Icc a b, TendstoInMeasure P (fun n ω ↦ hatP n ω ξ) atTop
      (fun ω ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω))) :
    TendstoInMeasure P
      (fun n ω ↦ condProb M.Ystar M.Xstar P (A (hatXiPEReal hatP a b p n ω)) (M.Xstar ω))
      atTop (fun _ ↦ p) :=
  tendstoInMeasure_eval_hatXiPEReal_process hab
    (W := fun ξ ω ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (hatP := hatP)
    (fun ξ hξ ↦ (measurable_condProb_Xstar_loc M (hA_meas ξ hξ)).aemeasurable)
    (Eventually.of_forall fun ω _ h₁ _ h₂ hle ↦ condProb_mono_loc (hA_mono h₁ h₂ hle) (M.Xstar ω))
    hW_cont hcross hhatP_mono hhatP_rc
    (fun _ hδ ↦ tendsto_measure_exists_EReal_of_monotone M hab.le hA_meas hA_mono hhatP_mono
      hW_cont htend hδ)

/-- **Corollary `cor:unif` Part (ii) on `[a, b] ⊆ EReal`:** `hatXiPEReal →^P xiPEReal` in
`EReal`. -/
theorem tendstoInMeasure_hatXiPEReal
    (hW_strict : ∀ᵐ ω ∂P,
      StrictMonoOn (fun ξ : EReal ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (Set.Icc a b))
    (hcross : ∀ᵐ ω ∂P, condProb M.Ystar M.Xstar P (A a) (M.Xstar ω) < p ∧
      p < condProb M.Ystar M.Xstar P (A b) (M.Xstar ω))
    (htend : ∀ ξ ∈ Set.Icc a b, TendstoInMeasure P (fun n ω ↦ hatP n ω ξ) atTop
      (fun ω ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω))) :
    TendstoInMeasure P (hatXiPEReal hatP a b p) atTop
      (xiPEReal (fun ξ ω ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) a b p) :=
  tendstoInMeasure_hatXiPEReal_process hab
    (W := fun ξ ω ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (hatP := hatP)
    (fun ξ hξ ↦ (measurable_condProb_Xstar_loc M (hA_meas ξ hξ)).aemeasurable)
    hW_cont hW_strict hcross hhatP_mono hhatP_rc
    (fun _ hδ ↦ tendsto_measure_exists_EReal_of_monotone M hab.le hA_meas hA_mono hhatP_mono
      hW_cont htend hδ)
end ERealCorUnifGeneric

/-- **Corollary `cor:unif` Part (i) on `[a, b] ⊆ EReal` for `hatPB`.** -/
theorem tendstoInMeasure_eval_hatXiPBEReal
    {H₂ : Type*} [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [SecondCountableTopology H₂] [StandardBorelSpace H₂] [Nonempty H₂]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (E : SampleEstimator P M)
    (hcons : PredictionConsistency P M.ρ E.ρHat M.X M.Xstar) {a b : EReal} (hab : a < b) {p : ℝ}
    {A : EReal → Set H₂} (hA_meas : ∀ ξ ∈ Set.Icc a b, MeasurableSet (A ξ))
    (hA_mono : MonotoneOn A (Set.Icc a b))
    (hA_rc : ∀ ξ ∈ Set.Ico a b, (⋂ r ∈ Set.Ioc ξ b, A r) = A ξ)
    (hfront : ∀ ξ ∈ Set.Icc a b, P {ω | M.Ystar ω ∈ frontier (A ξ)} = 0)
    (hW_cont : ∀ᵐ ω ∂P,
      ContinuousOn (fun ξ : EReal ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (Set.Icc a b))
    (hcross : ∀ᵐ ω ∂P, condProb M.Ystar M.Xstar P (A a) (M.Xstar ω) < p ∧
      p < condProb M.Ystar M.Xstar P (A b) (M.Xstar ω)) :
    TendstoInMeasure P (fun n ω ↦ condProb M.Ystar M.Xstar P
      (A (hatXiPBEReal E.ρHat M.X M.Y M.Xstar A a b p n ω)) (M.Xstar ω)) atTop (fun _ ↦ p) :=
  tendstoInMeasure_eval_hatXiPEReal M hab hA_meas hA_mono
    (hatP := fun n ω ξ ↦ hatPB E.ρHat M.X M.Y n ω (A ξ) (M.Xstar ω))
    (fun n ω _ h₁ _ h₂ hle ↦ hatPB_mono E.ρHat M.X M.Y n ω (hA_mono h₁ h₂ hle) (M.Xstar ω))
    (fun n ω _ hξ ↦ continuousWithinAt_hatPB_EReal_of_iInter_Ioc E.ρHat M.X M.Y hA_mono hA_rc n ω
      (M.Xstar ω) hξ)
    hW_cont hcross (fun ξ hξ ↦ tendstoInMeasure_hatPB M E hcons (hA_meas ξ hξ) (hfront ξ hξ))

/-- **Corollary `cor:unif` Part (ii) on `[a, b] ⊆ EReal` for `hatPB`.** -/
theorem tendstoInMeasure_hatXiPBEReal
    {H₂ : Type*} [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    [SecondCountableTopology H₂] [StandardBorelSpace H₂] [Nonempty H₂]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (E : SampleEstimator P M)
    (hcons : PredictionConsistency P M.ρ E.ρHat M.X M.Xstar) {a b : EReal} (hab : a < b) {p : ℝ}
    {A : EReal → Set H₂} (hA_meas : ∀ ξ ∈ Set.Icc a b, MeasurableSet (A ξ))
    (hA_mono : MonotoneOn A (Set.Icc a b))
    (hA_rc : ∀ ξ ∈ Set.Ico a b, (⋂ r ∈ Set.Ioc ξ b, A r) = A ξ)
    (hfront : ∀ ξ ∈ Set.Icc a b, P {ω | M.Ystar ω ∈ frontier (A ξ)} = 0)
    (hW_cont : ∀ᵐ ω ∂P,
      ContinuousOn (fun ξ : EReal ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (Set.Icc a b))
    (hW_strict : ∀ᵐ ω ∂P,
      StrictMonoOn (fun ξ : EReal ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (Set.Icc a b))
    (hcross : ∀ᵐ ω ∂P, condProb M.Ystar M.Xstar P (A a) (M.Xstar ω) < p ∧
      p < condProb M.Ystar M.Xstar P (A b) (M.Xstar ω)) :
    TendstoInMeasure P (hatXiPBEReal E.ρHat M.X M.Y M.Xstar A a b p) atTop
      (xiPEReal (fun ξ ω ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) a b p) :=
  tendstoInMeasure_hatXiPEReal M hab hA_meas hA_mono
    (hatP := fun n ω ξ ↦ hatPB E.ρHat M.X M.Y n ω (A ξ) (M.Xstar ω))
    (fun n ω _ h₁ _ h₂ hle ↦ hatPB_mono E.ρHat M.X M.Y n ω (hA_mono h₁ h₂ hle) (M.Xstar ω))
    (fun n ω _ hξ ↦ continuousWithinAt_hatPB_EReal_of_iInter_Ioc E.ρHat M.X M.Y hA_mono hA_rc n ω
      (M.Xstar ω) hξ)
    hW_cont hW_strict hcross
    (fun ξ hξ ↦ tendstoInMeasure_hatPB M E hcons (hA_meas ξ hξ) (hfront ξ hξ))

/-- **Corollary `cor:unif` Part (i) on `[a, b] ⊆ EReal` for `hatPGaussHilbert`.** -/
theorem tendstoInMeasure_eval_hatXiPGaussHilbertEReal
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (E : SampleEstimator P M)
    [IsGaussian (P.map M.εstar)] (hmean : ∫ ω, M.εstar ω ∂P = 0)
    (hout : OutOfSampleConsistent P M.ρ E.ρHat M.Xstar)
    (hcons : HilbertGaussConsistency P M.ρ E.ρHat M.X)
    {a b : EReal} (hab : a < b) {p : ℝ}
    {A : EReal → Set H₂} (hA_meas : ∀ ξ ∈ Set.Icc a b, MeasurableSet (A ξ))
    (hA_mono : MonotoneOn A (Set.Icc a b))
    (hA_rc : ∀ ξ ∈ Set.Ico a b, (⋂ r ∈ Set.Ioc ξ b, A r) = A ξ)
    (hfront : ∀ ξ ∈ Set.Icc a b, P {ω | M.Ystar ω ∈ frontier (A ξ)} = 0)
    (hW_cont : ∀ᵐ ω ∂P,
      ContinuousOn (fun ξ : EReal ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (Set.Icc a b))
    (hcross : ∀ᵐ ω ∂P, condProb M.Ystar M.Xstar P (A a) (M.Xstar ω) < p ∧
      p < condProb M.Ystar M.Xstar P (A b) (M.Xstar ω)) :
    TendstoInMeasure P (fun n ω ↦ condProb M.Ystar M.Xstar P
      (A (hatXiPGaussHilbertEReal E.ρHat M.X M.Y M.Xstar A a b p n ω)) (M.Xstar ω)) atTop
      (fun _ ↦ p) :=
  tendstoInMeasure_eval_hatXiPEReal M hab hA_meas hA_mono
    (hatP := fun n ω ξ ↦ hatPGaussHilbert E.ρHat M.X M.Y n ω (A ξ) (M.Xstar ω))
    (fun n ω _ h₁ _ h₂ hle ↦
      hatPGaussHilbert_mono E.ρHat M.X M.Y n ω (hA_mono h₁ h₂ hle) (M.Xstar ω))
    (fun n ω _ hξ ↦ continuousWithinAt_hatPGaussHilbert_EReal_of_iInter_Ioc E.ρHat M.X M.Y
      hA_meas hA_mono hA_rc n ω (M.Xstar ω) hξ)
    hW_cont hcross
    (fun ξ hξ ↦ tendstoInMeasure_hatPGaussHilbert M E hmean hout hcons
      (hA_meas ξ hξ) (hfront ξ hξ))

/-- **Corollary `cor:unif` Part (ii) on `[a, b] ⊆ EReal` for `hatPGaussHilbert`.** -/
theorem tendstoInMeasure_hatXiPGaussHilbertEReal
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) (E : SampleEstimator P M)
    [IsGaussian (P.map M.εstar)] (hmean : ∫ ω, M.εstar ω ∂P = 0)
    (hout : OutOfSampleConsistent P M.ρ E.ρHat M.Xstar)
    (hcons : HilbertGaussConsistency P M.ρ E.ρHat M.X)
    {a b : EReal} (hab : a < b) {p : ℝ}
    {A : EReal → Set H₂} (hA_meas : ∀ ξ ∈ Set.Icc a b, MeasurableSet (A ξ))
    (hA_mono : MonotoneOn A (Set.Icc a b))
    (hA_rc : ∀ ξ ∈ Set.Ico a b, (⋂ r ∈ Set.Ioc ξ b, A r) = A ξ)
    (hfront : ∀ ξ ∈ Set.Icc a b, P {ω | M.Ystar ω ∈ frontier (A ξ)} = 0)
    (hW_cont : ∀ᵐ ω ∂P,
      ContinuousOn (fun ξ : EReal ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (Set.Icc a b))
    (hW_strict : ∀ᵐ ω ∂P,
      StrictMonoOn (fun ξ : EReal ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (Set.Icc a b))
    (hcross : ∀ᵐ ω ∂P, condProb M.Ystar M.Xstar P (A a) (M.Xstar ω) < p ∧
      p < condProb M.Ystar M.Xstar P (A b) (M.Xstar ω)) :
    TendstoInMeasure P (hatXiPGaussHilbertEReal E.ρHat M.X M.Y M.Xstar A a b p) atTop
      (xiPEReal (fun ξ ω ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) a b p) :=
  tendstoInMeasure_hatXiPEReal M hab hA_meas hA_mono
    (hatP := fun n ω ξ ↦ hatPGaussHilbert E.ρHat M.X M.Y n ω (A ξ) (M.Xstar ω))
    (fun n ω _ h₁ _ h₂ hle ↦
      hatPGaussHilbert_mono E.ρHat M.X M.Y n ω (hA_mono h₁ h₂ hle) (M.Xstar ω))
    (fun n ω _ hξ ↦ continuousWithinAt_hatPGaussHilbert_EReal_of_iInter_Ioc E.ρHat M.X M.Y
      hA_meas hA_mono hA_rc n ω (M.Xstar ω) hξ)
    hW_cont hW_strict hcross
    (fun ξ hξ ↦ tendstoInMeasure_hatPGaussHilbert M E hmean hout hcons
      (hA_meas ξ hξ) (hfront ξ hξ))

/-- **Corollary `cor:unif` Part (i) on `[a, b] ⊆ EReal` for `hatPGaussC`.** -/
theorem tendstoInMeasure_eval_hatXiPGaussCEReal
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ))) (E : SampleEstimator P M)
    [IsGaussian (P.map M.εstar)] (hmean : ∫ ω, M.εstar ω ∂P = 0)
    (hout : OutOfSampleConsistent P M.ρ E.ρHat M.Xstar)
    (hcons : ContinuousGaussConsistency P M.ρ E.ρHat M.X M.Y)
    {a b : EReal} (hab : a < b) {p : ℝ} {A : EReal → Set C(unitInterval, ℝ)}
    (hA_meas : ∀ ξ ∈ Set.Icc a b, MeasurableSet (A ξ)) (hA_mono : MonotoneOn A (Set.Icc a b))
    (hA_rc : ∀ ξ ∈ Set.Ico a b, (⋂ r ∈ Set.Ioc ξ b, A r) = A ξ)
    (hfront : ∀ ξ ∈ Set.Icc a b, P {ω | M.Ystar ω ∈ frontier (A ξ)} = 0)
    (hW_cont : ∀ᵐ ω ∂P,
      ContinuousOn (fun ξ : EReal ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (Set.Icc a b))
    (hcross : ∀ᵐ ω ∂P, condProb M.Ystar M.Xstar P (A a) (M.Xstar ω) < p ∧
      p < condProb M.Ystar M.Xstar P (A b) (M.Xstar ω)) :
    TendstoInMeasure P (fun n ω ↦ condProb M.Ystar M.Xstar P
      (A (hatXiPGaussCEReal E.ρHat M.X M.Y M.Xstar A a b p n ω)) (M.Xstar ω)) atTop
      (fun _ ↦ p) :=
  tendstoInMeasure_eval_hatXiPEReal M hab hA_meas hA_mono
    (hatP := fun n ω ξ ↦ hatPGaussC E.ρHat M.X M.Y n ω (A ξ) (M.Xstar ω))
    (fun n ω _ h₁ _ h₂ hle ↦ hatPGaussC_mono E.ρHat M.X M.Y n ω (hA_mono h₁ h₂ hle) (M.Xstar ω))
    (fun n ω _ hξ ↦ continuousWithinAt_hatPGaussC_EReal_of_iInter_Ioc E.ρHat M.X M.Y hA_meas
      hA_mono hA_rc n ω (M.Xstar ω) hξ)
    hW_cont hcross
    (fun ξ hξ ↦ tendstoInMeasure_hatPGaussC M E hmean hout hcons (hA_meas ξ hξ) (hfront ξ hξ))

/-- **Corollary `cor:unif` Part (ii) on `[a, b] ⊆ EReal` for `hatPGaussC`.** -/
theorem tendstoInMeasure_hatXiPGaussCEReal
    (M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ))) (E : SampleEstimator P M)
    [IsGaussian (P.map M.εstar)] (hmean : ∫ ω, M.εstar ω ∂P = 0)
    (hout : OutOfSampleConsistent P M.ρ E.ρHat M.Xstar)
    (hcons : ContinuousGaussConsistency P M.ρ E.ρHat M.X M.Y)
    {a b : EReal} (hab : a < b) {p : ℝ} {A : EReal → Set C(unitInterval, ℝ)}
    (hA_meas : ∀ ξ ∈ Set.Icc a b, MeasurableSet (A ξ)) (hA_mono : MonotoneOn A (Set.Icc a b))
    (hA_rc : ∀ ξ ∈ Set.Ico a b, (⋂ r ∈ Set.Ioc ξ b, A r) = A ξ)
    (hfront : ∀ ξ ∈ Set.Icc a b, P {ω | M.Ystar ω ∈ frontier (A ξ)} = 0)
    (hW_cont : ∀ᵐ ω ∂P,
      ContinuousOn (fun ξ : EReal ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (Set.Icc a b))
    (hW_strict : ∀ᵐ ω ∂P,
      StrictMonoOn (fun ξ : EReal ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) (Set.Icc a b))
    (hcross : ∀ᵐ ω ∂P, condProb M.Ystar M.Xstar P (A a) (M.Xstar ω) < p ∧
      p < condProb M.Ystar M.Xstar P (A b) (M.Xstar ω)) :
    TendstoInMeasure P (hatXiPGaussCEReal E.ρHat M.X M.Y M.Xstar A a b p) atTop
      (xiPEReal (fun ξ ω ↦ condProb M.Ystar M.Xstar P (A ξ) (M.Xstar ω)) a b p) :=
  tendstoInMeasure_hatXiPEReal M hab hA_meas hA_mono
    (hatP := fun n ω ξ ↦ hatPGaussC E.ρHat M.X M.Y n ω (A ξ) (M.Xstar ω))
    (fun n ω _ h₁ _ h₂ hle ↦ hatPGaussC_mono E.ρHat M.X M.Y n ω (hA_mono h₁ h₂ hle) (M.Xstar ω))
    (fun n ω _ hξ ↦ continuousWithinAt_hatPGaussC_EReal_of_iInter_Ioc E.ρHat M.X M.Y hA_meas
      hA_mono hA_rc n ω (M.Xstar ω) hξ)
    hW_cont hW_strict hcross
    (fun ξ hξ ↦ tendstoInMeasure_hatPGaussC M E hmean hout hcons (hA_meas ξ hξ) (hfront ξ hξ))

end ERealCorUnifModel
end ERealConditionalQuantiles

end

end Papers.arxiv_2105_01412
