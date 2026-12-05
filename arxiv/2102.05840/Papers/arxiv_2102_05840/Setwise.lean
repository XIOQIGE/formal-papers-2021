module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liangang Ma, "Sequential convergence on the
   space of Borel measures", arXiv:2102.05840, https://arxiv.org/abs/2102.05840. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2102_05840.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Setwise Convergence of Sequences of Borel Measures

This module formalizes in Lean under standard Lean axioms the metric-space characterization,
counterexamples on `[1, ∞)`, and divergence criterion for setwise sequential convergence from
Sections 2 and 4 of Liangang Ma, *Sequential convergence on the space of Borel measures*
(`arXiv:2102.05840`).

## Main declarations

- `tendstoSetwise_tfae`, `tendstoSetwise_iff_forall_isOpen`, `tendstoSetwise_iff_forall_isClosed`:
  Feinberg–Kasyanov–Zgurovsky equivalence between setwise convergence, convergence on all open
  sets, and convergence on all closed sets for finite Borel measures on a metric space.
- `example4_1_bounded_sets_not_setwise`: Counterexample on `[1, ∞)` showing convergence on all
  bounded sets does not imply setwise convergence.
- `example4_2_unbounded_integral_diverges`: Counterexample on `[1, ∞)` showing setwise
  convergence does not preserve integrals of unbounded nonnegative measurable functions.
- `tendsto_lintegral_eq_top_of_tendstoSetwise` and
  `tendsto_extendedIntegral_eq_top_of_tendstoSetwise`: Divergence of integrals of nonnegative
  measurable functions with infinite limit integral under setwise convergence.

## Source correspondence

Source: `main.tex` (`arXiv:2102.05840`).

- Theorem 2.8 (`\label{thm4}`, `main.tex:261-268`): `tendstoSetwise_tfae`,
  `tendstoSetwise_iff_forall_isOpen`, `tendstoSetwise_iff_forall_isClosed`.
- Example 4.1 (`\label{exm2}`, `main.tex:631-651`): `example4_1_bounded_sets_not_setwise`.
- Example 4.2 (`\label{exm3}`, `main.tex:654-681`): `example4_2_unbounded_integral_diverges`.
- Proposition 4.4 (`\label{pro3}`, `main.tex:706-731`):
  `tendsto_lintegral_eq_top_of_tendstoSetwise`, `tendsto_extendedIntegral_eq_top_of_tendstoSetwise`.

## Formalization notes

See `Papers/arxiv-2102.05840/README.md` (`## Formalization Notes`) for the exact limits `1`, `2`,
and `3` in Example 4.2 (`\label{exm3}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2102_05840

/-! ### 1. Feinberg–Kasyanov–Zgurovsky characterization on metric spaces -/

section MetricSetwise
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma tendsto_isClosed_iff_tendsto_isOpen {ν : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ] :
    (∀ B : Set X, IsOpen B → Tendsto (fun n ↦ ν n B) atTop (𝓝 (μ B))) ↔
      (∀ A : Set X, IsClosed A → Tendsto (fun n ↦ ν n A) atTop (𝓝 (μ A))) := by
  refine ⟨fun hopen A hA ↦ ?_, fun hclosed B hB ↦ ?_⟩
  · have huniv := (tendsto_measure_iff_tendsto_measureReal univ).mp (hopen univ isOpen_univ)
    have hcompl := (tendsto_measure_iff_tendsto_measureReal Aᶜ).mp (hopen Aᶜ hA.isOpen_compl)
    refine (tendsto_measure_iff_tendsto_measureReal A).mpr ?_
    have heq : ∀ ρ : Measure X, [IsFiniteMeasure ρ] → ρ.real A = ρ.real univ - ρ.real Aᶜ := by
      intro ρ _
      have hadd := measureReal_add_measureReal_compl (μ := ρ) hA.measurableSet
      linarith
    simp_rw [heq]
    exact huniv.sub hcompl
  · have huniv := (tendsto_measure_iff_tendsto_measureReal univ).mp (hclosed univ isClosed_univ)
    have hcompl := (tendsto_measure_iff_tendsto_measureReal Bᶜ).mp (hclosed Bᶜ hB.isClosed_compl)
    refine (tendsto_measure_iff_tendsto_measureReal B).mpr ?_
    have heq : ∀ ρ : Measure X, [IsFiniteMeasure ρ] → ρ.real B = ρ.real univ - ρ.real Bᶜ := by
      intro ρ _
      have hadd := measureReal_add_measureReal_compl (μ := ρ) hB.measurableSet
      linarith
    simp_rw [heq]
    exact huniv.sub hcompl

private lemma tendstoSetwise_of_tendsto_isOpen_and_isClosed {ν : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ]
    (hopen : ∀ B : Set X, IsOpen B → Tendsto (fun n ↦ ν n B) atTop (𝓝 (μ B)))
    (hclosed : ∀ A : Set X, IsClosed A → Tendsto (fun n ↦ ν n A) atTop (𝓝 (μ A))) :
    TendstoSetwise ν μ := by
  rw [tendstoSetwise_iff_forall_measurableSet]
  intro E hE
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨U, hEU, hUopen, hU_lt⟩ := E.exists_isOpen_lt_of_lt (μ := μ) _
    (ENNReal.lt_add_right (measure_ne_top μ E) (ENNReal.ofReal_pos.mpr hε2).ne')
  have hU_real : μ.real U < μ.real E + ε / 2 := by
    have h1 := ENNReal.toReal_strict_mono
      ((ENNReal.add_lt_add_right ENNReal.ofReal_ne_top (measure_lt_top μ E)).ne) hU_lt
    rwa [ENNReal.toReal_add (measure_ne_top μ E) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hε2.le] at h1
  obtain ⟨F, hFE, hFclosed, hF_real⟩ :
      ∃ F ⊆ E, IsClosed F ∧ μ.real E - ε / 2 < μ.real F := by
    by_cases hE0 : μ E = 0
    · refine ⟨∅, empty_subset E, isClosed_empty, ?_⟩
      simp [measureReal_def, hE0, hε2]
    · obtain ⟨F, hFE, hFclosed, hF_gt⟩ :=
        (Measure.WeaklyRegular.innerRegular_measurable (μ := μ) ⟨hE, measure_ne_top μ E⟩)
          (μ E - ENNReal.ofReal (ε / 2))
          (ENNReal.sub_lt_self (measure_ne_top μ E) hE0 (ENNReal.ofReal_pos.mpr hε2).ne')
      refine ⟨F, hFE, hFclosed, ?_⟩
      rcases le_total (μ E) (ENNReal.ofReal (ε / 2)) with hle | hle
      · have hE_le : (μ E).toReal ≤ ε / 2 := by
          simpa [ENNReal.toReal_ofReal hε2.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        rw [measureReal_def, measureReal_def]
        exact lt_of_le_of_lt (sub_nonpos.mpr hE_le)
          (ENNReal.toReal_pos (pos_of_gt hF_gt).ne' (measure_ne_top μ F))
      · rw [measureReal_def, measureReal_def]
        have h1 := ENNReal.toReal_strict_mono (measure_ne_top μ F) hF_gt
        rwa [ENNReal.toReal_sub_of_le hle (measure_ne_top μ E),
          ENNReal.toReal_ofReal hε2.le] at h1
  have hFt := (tendsto_measure_iff_tendsto_measureReal F).mp (hclosed F hFclosed)
  have hUt := (tendsto_measure_iff_tendsto_measureReal U).mp (hopen U hUopen)
  filter_upwards [(Metric.tendsto_nhds.mp hFt) (ε / 2) hε2,
    (Metric.tendsto_nhds.mp hUt) (ε / 2) hε2] with n hFn hUn
  rw [Real.dist_eq] at hFn hUn ⊢
  have hmono1 : (ν n).real F ≤ (ν n).real E := measureReal_mono hFE
  have hmono2 : (ν n).real E ≤ (ν n).real U := measureReal_mono hEU
  rw [abs_lt] at hFn hUn ⊢
  constructor <;> linarith

/-- Equivalence between setwise convergence, convergence on all open sets, and convergence on all
closed sets for sequences of finite Borel measures on a metric space. -/
theorem tendstoSetwise_tfae (ν : ℕ → Measure X) (μ : Measure X)
    [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ] :
    [TendstoSetwise ν μ,
      ∀ B : Set X, IsOpen B → Tendsto (fun n ↦ ν n B) atTop (𝓝 (μ B)),
      ∀ A : Set X, IsClosed A → Tendsto (fun n ↦ ν n A) atTop (𝓝 (μ A))].TFAE := by
  tfae_have 1 → 2 := fun h B hB ↦
    tendstoSetwise_iff_forall_measurableSet_ennreal.mp h B hB.measurableSet
  tfae_have 2 ↔ 3 := tendsto_isClosed_iff_tendsto_isOpen
  tfae_have 2 → 1 := fun h2 ↦
    tendstoSetwise_of_tendsto_isOpen_and_isClosed h2 (tendsto_isClosed_iff_tendsto_isOpen.mp h2)
  tfae_finish

theorem tendstoSetwise_iff_forall_isOpen {ν : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ] :
    TendstoSetwise ν μ ↔ ∀ B : Set X, IsOpen B → Tendsto (fun n ↦ ν n B) atTop (𝓝 (μ B)) :=
  (tendstoSetwise_tfae ν μ).out 1 2

theorem tendstoSetwise_iff_forall_isClosed {ν : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ] :
    TendstoSetwise ν μ ↔ ∀ A : Set X, IsClosed A → Tendsto (fun n ↦ ν n A) atTop (𝓝 (μ A)) :=
  (tendstoSetwise_tfae ν μ).out 1 3

end MetricSetwise

/-! ### 2. Counterexamples on `[1, ∞)` for bounded sets and unbounded test functions -/

section RayExamples

/-- The half-line `[1, ∞)` with its standard subspace metric and Borel structure. -/
abbrev HalfRay := Set.Ici (1 : ℝ)

/-- Extended-nonnegative Lebesgue density `x ↦ x⁻⁴` supported on `[1, ∞)`. -/
def rayBaseDensity (x : ℝ) : ℝ≥0∞ :=
  if 1 ≤ x then ENNReal.ofReal (x ^ (-4 : ℝ)) else 0

private lemma measurable_rayBaseDensity : Measurable rayBaseDensity :=
  Measurable.ite measurableSet_Ici
    ((measurable_id.pow_const (-4 : ℝ)).ennreal_ofReal) measurable_const

private lemma lintegral_rayBaseDensity_Ioi (a : ℝ) (ha : 1 ≤ a) :
    ∫⁻ x in Ioi a, rayBaseDensity x = ENNReal.ofReal (a ^ (-3 : ℝ) / 3) := by
  have ha0 : 0 < a := by linarith
  have h1 : ∀ᵐ x ∂(volume.restrict (Ioi a)),
      rayBaseDensity x = ENNReal.ofReal (x ^ (-4 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hax : a < x := mem_Ioi.mp hx
    simp [rayBaseDensity, ha.trans hax.le]
  rw [lintegral_congr_ae h1]
  have hint := integrableOn_Ioi_rpow_of_lt (a := -4) (c := a) (by norm_num) ha0
  have hnonneg : ∀ᵐ x ∂(volume.restrict (Ioi a)), (0 : ℝ) ≤ x ^ (-4 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := by linarith [mem_Ioi.mp hx]
    exact Real.rpow_nonneg hx0 _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg, integral_Ioi_rpow_of_lt (by norm_num) ha0]
  have hpow : (-4 + 1 : ℝ) = -3 := by norm_num
  rw [hpow]
  congr 1; ring

private lemma lintegral_rayBaseDensity_univ :
    ∫⁻ x, rayBaseDensity x = ENNReal.ofReal (1 / 3) := by
  have huniv : (univ : Set ℝ) = Iic 1 ∪ Ioi 1 := Iic_union_Ioi.symm
  have hdisj : Disjoint (Iic (1 : ℝ)) (Ioi 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1 h2
  have hzero : ∫⁻ x in Iic (1 : ℝ), rayBaseDensity x = 0 := by
    have hsplit : Iic (1 : ℝ) = Iio 1 ∪ {1} := Iio_union_right.symm
    have hdisj1 : Disjoint (Iio (1 : ℝ)) {1} := Set.disjoint_left.mpr fun x h1 h2 ↦
      ne_of_lt (mem_Iio.mp h1) (mem_singleton_iff.mp h2)
    have h0_iio : ∫⁻ x in Iio (1 : ℝ), rayBaseDensity x = 0 := by
      have heq : ∀ x ∈ Iio (1 : ℝ), rayBaseDensity x = 0 := fun x hx ↦ by
        simp [rayBaseDensity, not_le.mpr (mem_Iio.mp hx)]
      rw [setLIntegral_congr_fun measurableSet_Iio heq, lintegral_zero]
    rw [hsplit, lintegral_union (measurableSet_singleton 1) hdisj1, h0_iio,
      setLIntegral_measure_zero {1} _ (measure_singleton 1), zero_add]
  calc ∫⁻ x, rayBaseDensity x
      = ∫⁻ x in univ, rayBaseDensity x := by rw [setLIntegral_univ]
    _ = ∫⁻ x in Iic 1 ∪ Ioi 1, rayBaseDensity x := by rw [← huniv]
    _ = (∫⁻ x in Iic 1, rayBaseDensity x) + ∫⁻ x in Ioi 1, rayBaseDensity x :=
        lintegral_union measurableSet_Ioi hdisj
    _ = ENNReal.ofReal (1 / 3) := by
        rw [hzero, zero_add, lintegral_rayBaseDensity_Ioi 1 le_rfl]
        norm_num

/-- Base finite Borel measure on `[1, ∞)` with Lebesgue density `x ↦ x⁻⁴`. -/
def rayBaseMeasure : Measure HalfRay :=
  Measure.comap Subtype.val (volume.withDensity rayBaseDensity)

private lemma rayBaseMeasure_apply {A : Set HalfRay} (hA : MeasurableSet A) :
    rayBaseMeasure A = ∫⁻ x in Subtype.val '' A, rayBaseDensity x := by
  have hemb : MeasurableEmbedding (Subtype.val : HalfRay → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  rw [rayBaseMeasure, Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ hs ↦ hemb.measurableSet_image.mpr hs) _ hA,
    withDensity_apply _ (hemb.measurableSet_image.mpr hA)]

private lemma rayBaseMeasure_univ_lt_top : rayBaseMeasure univ < ⊤ := by
  rw [rayBaseMeasure_apply MeasurableSet.univ, Subtype.coe_image_univ]
  calc ∫⁻ x in Ici (1 : ℝ), rayBaseDensity x
      ≤ ∫⁻ x, rayBaseDensity x := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (1 / 3) := lintegral_rayBaseDensity_univ
    _ < ⊤ := ENNReal.ofReal_lt_top

instance instIsFiniteMeasureRayBaseMeasure : IsFiniteMeasure rayBaseMeasure where
  measure_univ_lt_top := rayBaseMeasure_univ_lt_top

/-- Sequence of measures on `[1, ∞)` adding a unit Lebesgue mass on `(n + 1, n + 2]`. -/
def example41Measures (n : ℕ) : Measure HalfRay :=
  rayBaseMeasure.restrict {x : HalfRay | (x : ℝ) ≤ (n + 1 : ℝ)} +
    Measure.comap Subtype.val (volume.restrict (Ioc (n + 1 : ℝ) (n + 2 : ℝ)))

private lemma example41Measures_univ_lt_top (n : ℕ) : example41Measures n univ < ⊤ := by
  have hemb : MeasurableEmbedding (Subtype.val : HalfRay → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  rw [example41Measures, add_apply]
  refine ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, ?_⟩
  rw [Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ hs ↦ hemb.measurableSet_image.mpr hs) _ MeasurableSet.univ,
    Measure.restrict_apply (hemb.measurableSet_image.mpr MeasurableSet.univ)]
  exact lt_of_le_of_lt (measure_mono inter_subset_right)
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)

instance instIsFiniteMeasureExample41 (n : ℕ) : IsFiniteMeasure (example41Measures n) where
  measure_univ_lt_top := example41Measures_univ_lt_top n

/-- `example41Measures n` converges to `rayBaseMeasure` on every
bounded set (in particular every bounded closed or open set), yet fails to converge setwisely
because a unit mass escapes to infinity. -/
theorem example4_1_bounded_sets_not_setwise :
    (∀ A : Set HalfRay, Bornology.IsBounded A →
      Tendsto (fun n ↦ example41Measures n A) atTop (𝓝 (rayBaseMeasure A))) ∧
    ¬ TendstoSetwise example41Measures rayBaseMeasure := by
  have hemb : MeasurableEmbedding (Subtype.val : HalfRay → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  refine ⟨fun A hA ↦ ?_, fun hset ↦ ?_⟩
  · obtain ⟨R, hR⟩ := hA.subset_closedBall (⟨1, le_rfl⟩ : HalfRay)
    obtain ⟨N, hN⟩ := exists_nat_ge (max R 0 + 1)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hnR : max R 0 + 1 ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    have hA_sub : A ⊆ {x : HalfRay | (x : ℝ) ≤ (n + 1 : ℝ)} := by
      intro x hx
      have hd : dist x ⟨1, le_rfl⟩ ≤ R := Metric.mem_closedBall.mp (hR hx)
      rw [Subtype.dist_eq, Real.dist_eq] at hd
      have hx1 : (1 : ℝ) ≤ x := x.2
      have hxR : (x : ℝ) - 1 ≤ R := (le_abs_self _).trans hd
      have hRle : R ≤ max R 0 := le_max_left R 0
      change (x : ℝ) ≤ (n + 1 : ℝ)
      linarith
    have hA_disj : Disjoint (Subtype.val '' A) (Ioc (n + 1 : ℝ) (n + 2 : ℝ)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨hx1, _⟩
      have hxle : (x : ℝ) ≤ (n + 1 : ℝ) := hA_sub hx
      exact not_lt.mpr hxle hx1
    have hmeas_trunc : MeasurableSet {x : HalfRay | (x : ℝ) ≤ (n + 1 : ℝ)} :=
      measurableSet_Iic.preimage measurable_subtype_coe
    rw [example41Measures, add_apply, Measure.restrict_apply' hmeas_trunc, inter_eq_left.mpr hA_sub]
    have hzero : Measure.comap Subtype.val
        (volume.restrict (Ioc (n + 1 : ℝ) (n + 2 : ℝ))) A = 0 := by
      refine measure_mono_null hA_sub ?_
      rw [Measure.comap_apply Subtype.val Subtype.val_injective
        (fun _ hs ↦ hemb.measurableSet_image.mpr hs) _ hmeas_trunc,
        Measure.restrict_apply (hemb.measurableSet_image.mpr hmeas_trunc)]
      have hdisj_trunc : Disjoint (Subtype.val '' {x : HalfRay | (x : ℝ) ≤ (n + 1 : ℝ)})
          (Ioc (n + 1 : ℝ) (n + 2 : ℝ)) := by
        rw [Set.disjoint_left]
        rintro _ ⟨x, hx, rfl⟩ ⟨hx1, _⟩
        exact not_lt.mpr hx hx1
      rw [hdisj_trunc.inter_eq, measure_empty]
    rw [hzero, add_zero]
  · have huniv := tendstoSetwise_iff_forall_measurableSet_ennreal.mp hset univ MeasurableSet.univ
    have heq : ∀ n : ℕ, example41Measures n univ =
        rayBaseMeasure {x : HalfRay | (x : ℝ) ≤ (n + 1 : ℝ)} + 1 := fun n ↦ by
      have hmeas_trunc : MeasurableSet {x : HalfRay | (x : ℝ) ≤ (n + 1 : ℝ)} :=
        measurableSet_Iic.preimage measurable_subtype_coe
      rw [example41Measures, add_apply, Measure.restrict_apply' hmeas_trunc, univ_inter]
      congr 1
      rw [Measure.comap_apply Subtype.val Subtype.val_injective
        (fun _ hs ↦ hemb.measurableSet_image.mpr hs) _ MeasurableSet.univ,
        Subtype.coe_image_univ, Measure.restrict_apply measurableSet_Ici]
      have hinter : Ici (1 : ℝ) ∩ Ioc (n + 1 : ℝ) (n + 2 : ℝ) = Ioc (n + 1 : ℝ) (n + 2 : ℝ) := by
        ext x; simp only [mem_inter_iff, mem_Ici, mem_Ioc, and_iff_right_iff_imp]
        intro hx; linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      rw [hinter, Real.volume_Ioc]
      norm_num
    have htrunc_lim : Tendsto (fun n : ℕ ↦ rayBaseMeasure {x : HalfRay | (x : ℝ) ≤ (n + 1 : ℝ)})
        atTop (𝓝 (rayBaseMeasure univ)) := by
      have hmono : Monotone fun n : ℕ ↦ {x : HalfRay | (x : ℝ) ≤ (n + 1 : ℝ)} := by
        intro a b hab x hx
        have hx' : (x : ℝ) ≤ (a + 1 : ℝ) := hx
        change (x : ℝ) ≤ (b + 1 : ℝ)
        linarith [show (a : ℝ) ≤ (b : ℝ) from Nat.cast_le.mpr hab]
      have hunion : (⋃ n : ℕ, {x : HalfRay | (x : ℝ) ≤ (n + 1 : ℝ)}) = univ := by
        ext x; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
        obtain ⟨n, hn⟩ := exists_nat_ge (x : ℝ)
        exact ⟨n, hn.trans (by linarith)⟩
      have h1 := tendsto_measure_iUnion_atTop (μ := rayBaseMeasure) hmono
      rwa [hunion] at h1
    have hlim2 : Tendsto (fun n : ℕ ↦ example41Measures n univ) atTop
        (𝓝 (rayBaseMeasure univ + 1)) := by
      simp_rw [heq]
      exact htrunc_lim.add tendsto_const_nhds
    have hcontra := tendsto_nhds_unique huniv hlim2
    have hfin : rayBaseMeasure univ ≠ ⊤ := measure_ne_top rayBaseMeasure univ
    have h1 : rayBaseMeasure univ + 0 = rayBaseMeasure univ + 1 := by simpa using hcontra
    exact zero_ne_one ((ENNReal.add_right_inj hfin).mp h1)

/-- Sequence of measures on `[1, ∞)` converging setwisely to `rayBaseMeasure` while oscillating on
`f(x) = x²`. -/
def example42Measures (n : ℕ) : Measure HalfRay :=
  let c : ℝ := if Odd n then 1 else 2
  rayBaseMeasure.restrict {x : HalfRay | (x : ℝ) ≤ (n + 1 : ℝ)} +
    ENNReal.ofReal (c / (n + 1 : ℝ) ^ 2) •
      Measure.comap Subtype.val (volume.restrict (Icc (n + 1 : ℝ) (n + 2 : ℝ)))

private lemma example42Measures_univ_lt_top (n : ℕ) : example42Measures n univ < ⊤ := by
  have hemb : MeasurableEmbedding (Subtype.val : HalfRay → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  dsimp only [example42Measures]
  rw [add_apply]
  refine ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, ?_⟩
  rw [smul_apply, smul_eq_mul, Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ hs ↦ hemb.measurableSet_image.mpr hs) _ MeasurableSet.univ,
    Measure.restrict_apply (hemb.measurableSet_image.mpr MeasurableSet.univ)]
  have hfin : (volume (Subtype.val '' (univ : Set HalfRay) ∩ Icc (n + 1 : ℝ) (n + 2 : ℝ))) < ⊤ :=
    lt_of_le_of_lt (measure_mono inter_subset_right)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

instance instIsFiniteMeasureExample42 (n : ℕ) : IsFiniteMeasure (example42Measures n) where
  measure_univ_lt_top := example42Measures_univ_lt_top n

/-- `example42Measures n` converges setwisely to `rayBaseMeasure`, yet the integrals of the
unbounded function `f(x) = x²` converge to `2` along odd indices and to `3` along even indices. -/
theorem example4_2_unbounded_integral_diverges :
    TendstoSetwise example42Measures rayBaseMeasure ∧
    Tendsto (fun k : ℕ ↦ ∫ x : HalfRay, (x : ℝ) ^ 2 ∂(example42Measures (2 * k + 1)))
      atTop (𝓝 (2 : ℝ)) ∧
    Tendsto (fun k : ℕ ↦ ∫ x : HalfRay, (x : ℝ) ^ 2 ∂(example42Measures (2 * k)))
      atTop (𝓝 (3 : ℝ)) := by
  have h_emb : MeasurableEmbedding (Subtype.val : HalfRay → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  have hmeas_trunc : ∀ n : ℕ, MeasurableSet {x : HalfRay | (x : ℝ) ≤ (n + 1 : ℝ)} := fun n ↦
    measurableSet_Iic.preimage measurable_subtype_coe
  have hset : TendstoSetwise example42Measures rayBaseMeasure := by
    rw [tendstoSetwise_iff_forall_measurableSet_ennreal]
    intro A hA
    have hmono : Monotone fun n : ℕ ↦ {x : HalfRay | (x : ℝ) ≤ (n + 1 : ℝ)} ∩ A := by
      intro a b hab
      refine inter_subset_inter_left A fun x hx ↦ ?_
      have hx' : (x : ℝ) ≤ (a + 1 : ℝ) := hx
      change (x : ℝ) ≤ (b + 1 : ℝ)
      linarith [show (a : ℝ) ≤ (b : ℝ) from Nat.cast_le.mpr hab]
    have hunion : (⋃ n : ℕ, {x : HalfRay | (x : ℝ) ≤ (n + 1 : ℝ)} ∩ A) = A := by
      ext x; simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (x : ℝ)
      exact ⟨n, hn.trans (by linarith), hx⟩
    have hlim1 : Tendsto
        (fun n : ℕ ↦ rayBaseMeasure ({x : HalfRay | (x : ℝ) ≤ (n + 1 : ℝ)} ∩ A))
        atTop (𝓝 (rayBaseMeasure A)) := by
      have h1 := tendsto_measure_iUnion_atTop (μ := rayBaseMeasure) hmono
      rwa [hunion] at h1
    have htail_le : ∀ n : ℕ,
        (ENNReal.ofReal ((if Odd n then (1 : ℝ) else 2) / (n + 1 : ℝ) ^ 2) •
          Measure.comap Subtype.val (volume.restrict (Icc (n + 1 : ℝ) (n + 2 : ℝ)))) A ≤
          ENNReal.ofReal (2 / (n + 1 : ℝ) ^ 2) := fun n ↦ by
      rw [smul_apply, smul_eq_mul]
      have hvol : Measure.comap Subtype.val
          (volume.restrict (Icc (n + 1 : ℝ) (n + 2 : ℝ))) A ≤ 1 := by
        refine (measure_mono (subset_univ A)).trans_eq ?_
        rw [Measure.comap_apply Subtype.val Subtype.val_injective
          (fun _ hs ↦ h_emb.measurableSet_image.mpr hs) _ MeasurableSet.univ,
          Subtype.coe_image_univ, Measure.restrict_apply measurableSet_Ici]
        have hinter : Ici (1 : ℝ) ∩ Icc (n + 1 : ℝ) (n + 2 : ℝ) = Icc (n + 1 : ℝ) (n + 2 : ℝ) := by
          ext x; simp only [mem_inter_iff, mem_Ici, mem_Icc, and_iff_right_iff_imp]
          intro hx; linarith [Nat.cast_nonneg (α := ℝ) n]
        rw [hinter, Real.volume_Icc]
        norm_num
      have hc : (if Odd n then (1 : ℝ) else 2) / (n + 1 : ℝ) ^ 2 ≤ 2 / (n + 1 : ℝ) ^ 2 := by
        split_ifs <;> gcongr; norm_num
      calc ENNReal.ofReal ((if Odd n then (1 : ℝ) else 2) / (n + 1 : ℝ) ^ 2) *
              Measure.comap Subtype.val (volume.restrict (Icc (n + 1 : ℝ) (n + 2 : ℝ))) A
          ≤ ENNReal.ofReal (2 / (n + 1 : ℝ) ^ 2) * 1 :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hc) hvol
        _ = ENNReal.ofReal (2 / (n + 1 : ℝ) ^ 2) := mul_one _
    have hlim2 : Tendsto (fun n : ℕ ↦
        (ENNReal.ofReal ((if Odd n then (1 : ℝ) else 2) / (n + 1 : ℝ) ^ 2) •
          Measure.comap Subtype.val (volume.restrict (Icc (n + 1 : ℝ) (n + 2 : ℝ)))) A)
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun _ ↦ bot_le) htail_le
      have h0 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n + 1 : ℝ) ^ 2) atTop (𝓝 0) := by
        refine tendsto_const_nhds.div_atTop ?_
        have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
    have hadd : ∀ n : ℕ, example42Measures n A =
        rayBaseMeasure ({x : HalfRay | (x : ℝ) ≤ (n + 1 : ℝ)} ∩ A) +
          (ENNReal.ofReal ((if Odd n then (1 : ℝ) else 2) / (n + 1 : ℝ) ^ 2) •
            Measure.comap Subtype.val
              (volume.restrict (Icc (n + 1 : ℝ) (n + 2 : ℝ)))) A := fun n ↦ by
      rw [example42Measures, add_apply, Measure.restrict_apply' (hmeas_trunc n), inter_comm A]
    simp_rw [hadd]
    simpa using hlim1.add hlim2
  have hint_formula : ∀ n : ℕ,
      ∫ x : HalfRay, (x : ℝ) ^ 2 ∂(example42Measures n) =
        (1 - 1 / (n + 1 : ℝ)) + (if Odd n then (1 : ℝ) else 2) *
          (((n + 2 : ℝ) ^ 3 - (n + 1 : ℝ) ^ 3) / (3 * (n + 1 : ℝ) ^ 2)) := by
    intro n
    have hcont : Continuous (fun x : HalfRay ↦ (x : ℝ) ^ 2) := continuous_subtype_val.pow 2
    have hfin_tail : IsFiniteMeasure
        (ENNReal.ofReal ((if Odd n then (1 : ℝ) else 2) / (n + 1 : ℝ) ^ 2) •
          Measure.comap (Subtype.val : HalfRay → ℝ)
            (volume.restrict (Icc (n + 1 : ℝ) (n + 2 : ℝ)))) := by
      constructor
      rw [smul_apply, smul_eq_mul, Measure.comap_apply Subtype.val Subtype.val_injective
        (fun _ hs ↦ h_emb.measurableSet_image.mpr hs) _ MeasurableSet.univ,
        Measure.restrict_apply (h_emb.measurableSet_image.mpr MeasurableSet.univ)]
      have hfin :
          (volume (Subtype.val '' (univ : Set HalfRay) ∩ Icc (n + 1 : ℝ) (n + 2 : ℝ))) < ⊤ :=
        lt_of_le_of_lt (measure_mono inter_subset_right)
          (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
    have hint1 : Integrable (fun x : HalfRay ↦ (x : ℝ) ^ 2)
        (rayBaseMeasure.restrict {x : HalfRay | (x : ℝ) ≤ (n + 1 : ℝ)}) := by
      refine Integrable.of_bound hcont.aestronglyMeasurable ((n + 1 : ℝ) ^ 2) ?_
      filter_upwards [ae_restrict_mem (hmeas_trunc n)] with x hx
      have hx1 : (1 : ℝ) ≤ x := x.2
      have hx_le : (x : ℝ) ≤ (n + 1 : ℝ) := hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr
        (by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; exact hx_le)
    have hint2 : Integrable (fun x : HalfRay ↦ (x : ℝ) ^ 2)
        (ENNReal.ofReal ((if Odd n then (1 : ℝ) else 2) / (n + 1 : ℝ) ^ 2) •
          Measure.comap (Subtype.val : HalfRay → ℝ)
            (volume.restrict (Icc (n + 1 : ℝ) (n + 2 : ℝ)))) := by
      refine Integrable.of_bound hcont.aestronglyMeasurable ((n + 2 : ℝ) ^ 2) ?_
      rw [ae_iff, smul_apply, smul_eq_mul]
      have hzero : Measure.comap (Subtype.val : HalfRay → ℝ)
          (volume.restrict (Icc (n + 1 : ℝ) (n + 2 : ℝ)))
          {x : HalfRay | ¬‖(x : ℝ) ^ 2‖ ≤ (n + 2 : ℝ) ^ 2} = 0 := by
        have hsub : {x : HalfRay | ¬‖(x : ℝ) ^ 2‖ ≤ (n + 2 : ℝ) ^ 2} ⊆
            {x : HalfRay | (n + 2 : ℝ) < (x : ℝ)} := by
          intro x hx
          have hx1 : (1 : ℝ) ≤ x := x.2
          have hnot : (n + 2 : ℝ) ^ 2 < (x : ℝ) ^ 2 := by
            simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (x : ℝ))] using hx
          by_contra hle
          have hle' : (x : ℝ) ≤ (n + 2 : ℝ) := not_lt.mp hle
          have hsq : (x : ℝ) ^ 2 ≤ (n + 2 : ℝ) ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; exact hle')
          linarith
        refine measure_mono_null hsub ?_
        have hm : MeasurableSet {x : HalfRay | (n + 2 : ℝ) < (x : ℝ)} :=
          measurableSet_Ioi.preimage measurable_subtype_coe
        rw [Measure.comap_apply Subtype.val Subtype.val_injective
          (fun _ hs ↦ h_emb.measurableSet_image.mpr hs) _ hm,
          Measure.restrict_apply (h_emb.measurableSet_image.mpr hm)]
        have hdisj : Disjoint (Subtype.val '' {x : HalfRay | (n + 2 : ℝ) < (x : ℝ)})
            (Icc (n + 1 : ℝ) (n + 2 : ℝ)) := by
          rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨_, hx2⟩; exact not_lt.mpr hx2 hx
        rw [hdisj.inter_eq, measure_empty]
      rw [hzero, mul_zero]
    rw [example42Measures, integral_add_measure hint1 hint2]
    have h1 : ∫ x : HalfRay, (x : ℝ) ^ 2 ∂
        (rayBaseMeasure.restrict {x : HalfRay | (x : ℝ) ≤ (n + 1 : ℝ)}) =
          1 - 1 / (n + 1 : ℝ) := by
      have h_eq_comap : rayBaseMeasure.restrict {x : HalfRay | (x : ℝ) ≤ (n + 1 : ℝ)} =
          Measure.comap Subtype.val
            ((volume.withDensity rayBaseDensity).restrict (Icc (1 : ℝ) (n + 1 : ℝ))) := by
        ext s hs
        rw [Measure.restrict_apply' (hmeas_trunc n),
          rayBaseMeasure_apply (hs.inter (hmeas_trunc n)),
          Measure.comap_apply Subtype.val Subtype.val_injective
            (fun _ ht ↦ h_emb.measurableSet_image.mpr ht) _ hs,
          Measure.restrict_apply (h_emb.measurableSet_image.mpr hs),
          withDensity_apply _ ((h_emb.measurableSet_image.mpr hs).inter measurableSet_Icc)]
        congr 2; ext y; constructor
        · rintro ⟨y', hy, rfl⟩; exact ⟨⟨y', hy.1, rfl⟩, ⟨y'.2, hy.2⟩⟩
        · rintro ⟨⟨y', hy, rfl⟩, hy_icc⟩; exact ⟨y', ⟨hy, hy_icc.2⟩, rfl⟩
      rw [h_eq_comap, integral_subtype_comap measurableSet_Ici (fun x : ℝ ↦ x ^ 2)]
      have hinter1 : Ici (1 : ℝ) ∩ Icc (1 : ℝ) (n + 1 : ℝ) = Icc (1 : ℝ) (n + 1 : ℝ) := by
        ext x; simp only [mem_inter_iff, mem_Ici, mem_Icc, and_iff_right_iff_imp]
        exact fun hx ↦ hx.1
      let g : ℝ → ℝ := fun x ↦ if 1 ≤ x then x ^ (-4 : ℝ) else 0
      have hg_meas : Measurable g :=
        Measurable.ite measurableSet_Ici (measurable_id.pow_const (-4 : ℝ)) measurable_const
      have hdens_eq : rayBaseDensity = fun x : ℝ ↦ ((g x).toNNReal : ℝ≥0∞) := by
        ext x; dsimp [rayBaseDensity, g]; split_ifs with hx
        · rfl
        · simp
      rw [Measure.restrict_restrict measurableSet_Ici, hinter1, hdens_eq,
        setIntegral_withDensity_eq_setIntegral_smul hg_meas.real_toNNReal
          (fun x : ℝ ↦ x ^ 2) measurableSet_Icc]
      have hae : (fun x : ℝ ↦ (g x).toNNReal • x ^ 2) =ᵐ[volume.restrict (Icc 1 (n + 1 : ℝ))]
          fun x : ℝ ↦ x ^ (-2 : ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        have hx1 : (1 : ℝ) ≤ x := hx.1
        have hpos : 0 ≤ x ^ (-4 : ℝ) := Real.rpow_nonneg (by linarith) (-4 : ℝ)
        simp only [g, ite_eq_left_iff.mpr fun h ↦ absurd hx1 h, NNReal.smul_def,
          Real.coe_toNNReal _ hpos, smul_eq_mul]
        calc x ^ (-4 : ℝ) * x ^ 2 = x ^ (-4 : ℝ) * x ^ (2 : ℝ) := by norm_cast
          _ = x ^ (-4 + 2 : ℝ) := (Real.rpow_add (by linarith) _ _).symm
          _ = x ^ (-2 : ℝ) := by norm_num
      have h_not_zero : (0 : ℝ) ∉ uIcc (1 : ℝ) (n + 1 : ℝ) := by
        rw [uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n])]
        rintro ⟨h0, _⟩; linarith
      rw [integral_congr_ae hae, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n]),
        integral_rpow (Or.inr ⟨by norm_num, h_not_zero⟩)]
      calc ((n + 1 : ℝ) ^ (-2 + 1 : ℝ) - (1 : ℝ) ^ (-2 + 1 : ℝ)) / (-2 + 1 : ℝ)
          = ((n + 1 : ℝ) ^ (-1 : ℝ) - 1) / (-1) := by norm_num
        _ = 1 - 1 / (n + 1 : ℝ) := by rw [Real.rpow_neg_one]; ring
    have h2 : ∫ x : HalfRay, (x : ℝ) ^ 2 ∂
        (ENNReal.ofReal ((if Odd n then (1 : ℝ) else 2) / (n + 1 : ℝ) ^ 2) •
          Measure.comap (Subtype.val : HalfRay → ℝ)
            (volume.restrict (Icc (n + 1 : ℝ) (n + 2 : ℝ)))) =
        (if Odd n then (1 : ℝ) else 2) *
          (((n + 2 : ℝ) ^ 3 - (n + 1 : ℝ) ^ 3) / (3 * (n + 1 : ℝ) ^ 2)) := by
      have hc_nonneg : 0 ≤ (if Odd n then (1 : ℝ) else 2) / (n + 1 : ℝ) ^ 2 := by
        split_ifs <;> positivity
      rw [integral_smul_measure, ENNReal.toReal_ofReal hc_nonneg, smul_eq_mul,
        integral_subtype_comap measurableSet_Ici (fun x : ℝ ↦ x ^ 2)]
      have hinter2 : Ici (1 : ℝ) ∩ Icc (n + 1 : ℝ) (n + 2 : ℝ) = Icc (n + 1 : ℝ) (n + 2 : ℝ) := by
        ext x; simp only [mem_inter_iff, mem_Ici, mem_Icc, and_iff_right_iff_imp]
        intro hx; linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
      rw [Measure.restrict_restrict measurableSet_Ici, hinter2, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n]),
        integral_pow]
      field_simp [hn1]; ring
    rw [h1, h2]
  have hcubic : Tendsto (fun m : ℕ ↦
      ((m + 2 : ℝ) ^ 3 - (m + 1 : ℝ) ^ 3) / (3 * (m + 1 : ℝ) ^ 2)) atTop (𝓝 1) := by
    have heq : ∀ m : ℕ, ((m + 2 : ℝ) ^ 3 - (m + 1 : ℝ) ^ 3) / (3 * (m + 1 : ℝ) ^ 2) =
        1 + 1 / (m + 1 : ℝ) + 1 / (3 * (m + 1 : ℝ) ^ 2) := fun m ↦ by
      have hm : (m + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hm]; ring
    simp_rw [heq]
    have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (3 * (m + 1 : ℝ) ^ 2)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      have hlin : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact Tendsto.const_mul_atTop (by norm_num)
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin)
    simpa using (tendsto_const_nhds.add h1).add h2
  have hinv : Tendsto (fun m : ℕ ↦ 1 - (1 : ℝ) / (m + 1 : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub h1
  refine ⟨hset, ?_, ?_⟩
  · have hodd_sub : StrictMono (fun k : ℕ ↦ 2 * k + 1) := fun a b hab ↦ by dsimp only; omega
    have h1 := (hinv.comp hodd_sub.tendsto_atTop).add
      ((tendsto_const_nhds (x := (1 : ℝ))).mul (hcubic.comp hodd_sub.tendsto_atTop))
    have hsimp : (fun k : ℕ ↦ ∫ x : HalfRay, (x : ℝ) ^ 2 ∂(example42Measures (2 * k + 1))) =
        fun k : ℕ ↦ (1 - 1 / ((2 * k + 1 : ℕ) + 1 : ℝ)) + 1 *
          ((((2 * k + 1 : ℕ) + 2 : ℝ) ^ 3 - ((2 * k + 1 : ℕ) + 1 : ℝ) ^ 3) /
            (3 * ((2 * k + 1 : ℕ) + 1 : ℝ) ^ 2)) := by
      ext k; rw [hint_formula (2 * k + 1), ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, rfl⟩ h]
    rw [hsimp]
    convert h1 using 2 <;> norm_num
  · have heven_sub : StrictMono (fun k : ℕ ↦ 2 * k) := fun a b hab ↦ by dsimp only; omega
    have h1 := (hinv.comp heven_sub.tendsto_atTop).add
      ((tendsto_const_nhds (x := (2 : ℝ))).mul (hcubic.comp heven_sub.tendsto_atTop))
    have hsimp : (fun k : ℕ ↦ ∫ x : HalfRay, (x : ℝ) ^ 2 ∂(example42Measures (2 * k))) =
        fun k : ℕ ↦ (1 - 1 / ((2 * k : ℕ) + 1 : ℝ)) + 2 *
          ((((2 * k : ℕ) + 2 : ℝ) ^ 3 - ((2 * k : ℕ) + 1 : ℝ) ^ 3) /
            (3 * ((2 * k : ℕ) + 1 : ℝ) ^ 2)) := by
      ext k
      rw [hint_formula (2 * k),
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr (even_two_mul k))]
    rw [hsimp]
    convert h1 using 2 <;> norm_num

/-- The exact limit integral of `x ↦ x^2` with respect to `rayBaseMeasure` in Example 4.2
(`\label{exm3}`, `main.tex:681`) is `1` (correcting the value `1/3` printed in the source). -/
theorem example4_2_limit_integral :
    ∫ x : HalfRay, (x : ℝ) ^ 2 ∂rayBaseMeasure = 1 := by
  rw [rayBaseMeasure, integral_subtype_comap measurableSet_Ici (fun x : ℝ ↦ x ^ 2)]
  let g : ℝ → ℝ := fun x ↦ if 1 ≤ x then x ^ (-4 : ℝ) else 0
  have hg_meas : Measurable g :=
    Measurable.ite measurableSet_Ici (measurable_id.pow_const (-4 : ℝ)) measurable_const
  have hdens_eq : rayBaseDensity = fun x : ℝ ↦ ((g x).toNNReal : ℝ≥0∞) := by
    ext x; dsimp [rayBaseDensity, g]; split_ifs with hx
    · rfl
    · simp
  rw [hdens_eq, setIntegral_withDensity_eq_setIntegral_smul hg_meas.real_toNNReal
    (fun x : ℝ ↦ x ^ 2) measurableSet_Ici]
  have hae : (fun x : ℝ ↦ (g x).toNNReal • x ^ 2) =ᵐ[volume.restrict (Ici (1 : ℝ))]
      fun x : ℝ ↦ x ^ (-2 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    have hx1 : (1 : ℝ) ≤ x := hx
    have hpos : 0 ≤ x ^ (-4 : ℝ) := Real.rpow_nonneg (by linarith) (-4 : ℝ)
    simp only [g, ite_eq_left_iff.mpr fun h ↦ absurd hx1 h, NNReal.smul_def,
      Real.coe_toNNReal _ hpos, smul_eq_mul]
    calc x ^ (-4 : ℝ) * x ^ 2 = x ^ (-4 : ℝ) * x ^ (2 : ℝ) := by norm_cast
      _ = x ^ (-4 + 2 : ℝ) := (Real.rpow_add (by linarith) _ _).symm
      _ = x ^ (-2 : ℝ) := by norm_num
  rw [integral_congr_ae hae, integral_Ici_eq_integral_Ioi,
    integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  norm_num

/-- In Example 4.2 (`\label{exm3}`, `main.tex:672`), `example42Measures n` converges to
`rayBaseMeasure` in total variation (`TendstoTV`). -/
theorem example4_2_tendstoTV : TendstoTV example42Measures rayBaseMeasure := by
  classical
  have h_emb : MeasurableEmbedding (Subtype.val : HalfRay → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  rw [tendstoTV_def]
  have hbound : ∀ n : ℕ,
      etvIntegralSup 1 (example42Measures n) rayBaseMeasure ≤
        ENNReal.ofReal (3 / (n + 1 : ℝ) ^ 2) := by
    intro n
    rw [etvIntegralSup_def]
    refine sSup_le ?_
    rintro _ ⟨f, hf, rfl⟩
    dsimp only
    have hint_ν : Integrable f (example42Measures n) :=
      hf.memBoundedMeasurable.integrable (example42Measures n)
    have hint_μ : Integrable f rayBaseMeasure :=
      hf.memBoundedMeasurable.integrable rayBaseMeasure
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hint_ν, hint_μ⟩ hnot]
    let S : Set HalfRay := {x : HalfRay | (x : ℝ) ≤ (n + 1 : ℝ)}
    have hS : MeasurableSet S := measurableSet_Iic.preimage measurable_subtype_coe
    let tail : Measure HalfRay :=
      ENNReal.ofReal ((if Odd n then (1 : ℝ) else 2) / (n + 1 : ℝ) ^ 2) •
        Measure.comap Subtype.val (volume.restrict (Icc (n + 1 : ℝ) (n + 2 : ℝ)))
    have htail_univ : tail univ ≤ ENNReal.ofReal (2 / (n + 1 : ℝ) ^ 2) := by
      dsimp [tail]
      rw [smul_apply, smul_eq_mul, Measure.comap_apply Subtype.val Subtype.val_injective
        (fun _ hs ↦ h_emb.measurableSet_image.mpr hs) _ MeasurableSet.univ,
        Subtype.coe_image_univ, Measure.restrict_apply measurableSet_Ici]
      have hinter : Ici (1 : ℝ) ∩ Icc (n + 1 : ℝ) (n + 2 : ℝ) = Icc (n + 1 : ℝ) (n + 2 : ℝ) := by
        ext x; simp only [mem_inter_iff, mem_Ici, mem_Icc, and_iff_right_iff_imp]
        intro _; linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [hinter, Real.volume_Icc]
      have hc : (if Odd n then (1 : ℝ) else 2) / (n + 1 : ℝ) ^ 2 ≤ 2 / (n + 1 : ℝ) ^ 2 := by
        split_ifs <;> gcongr; norm_num
      calc ENNReal.ofReal ((if Odd n then (1 : ℝ) else 2) / (n + 1 : ℝ) ^ 2) *
              ENNReal.ofReal ((n + 2 : ℝ) - (n + 1 : ℝ))
          = ENNReal.ofReal ((if Odd n then (1 : ℝ) else 2) / (n + 1 : ℝ) ^ 2) * 1 := by norm_num
        _ ≤ ENNReal.ofReal (2 / (n + 1 : ℝ) ^ 2) := by
            rw [mul_one]; exact ENNReal.ofReal_le_ofReal hc
    have hfin_tail : IsFiniteMeasure tail := ⟨lt_of_le_of_lt htail_univ ENNReal.ofReal_lt_top⟩
    have hSc_meas : rayBaseMeasure Sᶜ ≤ ENNReal.ofReal (1 / (n + 1 : ℝ) ^ 2) := by
      have himg : Subtype.val '' Sᶜ = Ioi (n + 1 : ℝ) := by
        ext x; simp only [S, mem_image, mem_compl_iff, mem_ofPred_eq, not_le, mem_Ioi]
        refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ?_⟩
        have hx1 : (1 : ℝ) ≤ x := by
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith
        exact ⟨⟨x, hx1⟩, hx, rfl⟩
      rw [rayBaseMeasure_apply hS.compl, himg,
        lintegral_rayBaseDensity_Ioi (n + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n])]
      refine ENNReal.ofReal_le_ofReal ?_
      have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hn0 : (0 : ℝ) < (n + 1 : ℝ) := by linarith
      have hrp : (n + 1 : ℝ) ^ (-3 : ℝ) ≤ (n + 1 : ℝ) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn0.le, Real.rpow_natCast,
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn0.le,
        Real.rpow_natCast] at hrp
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn0.le, Real.rpow_natCast,
        div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hn0), one_mul]
      have hmul := mul_le_mul_of_nonneg_right hrp (sq_nonneg (n + 1 : ℝ))
      rw [inv_mul_cancel₀ (sq_pos_of_pos hn0).ne'] at hmul
      linarith
    have hint_diff : ∫ x, f x ∂(example42Measures n) - ∫ x, f x ∂rayBaseMeasure =
        ∫ x, f x ∂tail - ∫ x, f x ∂(rayBaseMeasure.restrict Sᶜ) := by
      have h1 : example42Measures n = rayBaseMeasure.restrict S + tail := rfl
      rw [h1, integral_add_measure (hint_μ.integrableOn) (hf.memBoundedMeasurable.integrable tail)]
      conv_lhs => rw [← integral_add_compl hS hint_μ]
      ring
    have habs_le_real : ∀ ρ : Measure HalfRay, [IsFiniteMeasure ρ] →
        |∫ x, f x ∂ρ| ≤ ρ.real univ := fun ρ _ ↦ by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm f).trans ((integral_mono
        (hf.memBoundedMeasurable.integrable ρ).norm (integrable_const (1 : ℝ)) fun x ↦ by
          simpa [Real.norm_eq_abs] using (memMeasurableIcc_iff_abs_le.mp hf).2 x).trans_eq ?_)
      simp
    have htail_real : tail.real univ ≤ 2 / (n + 1 : ℝ) ^ 2 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) htail_univ
    have hSc_real : (rayBaseMeasure.restrict Sᶜ).real univ ≤ 1 / (n + 1 : ℝ) ^ 2 := by
      rw [Measure.real, Measure.restrict_apply_univ]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hSc_meas
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hint_diff]
    calc |∫ x, f x ∂tail - ∫ x, f x ∂(rayBaseMeasure.restrict Sᶜ)|
        ≤ |∫ x, f x ∂tail| + |∫ x, f x ∂(rayBaseMeasure.restrict Sᶜ)| := abs_sub _ _
      _ ≤ tail.real univ + (rayBaseMeasure.restrict Sᶜ).real univ :=
          add_le_add (habs_le_real tail) (habs_le_real _)
      _ ≤ 2 / (n + 1 : ℝ) ^ 2 + 1 / (n + 1 : ℝ) ^ 2 := add_le_add htail_real hSc_real
      _ = 3 / (n + 1 : ℝ) ^ 2 := by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ bot_le) hbound
  have h0 : Tendsto (fun n : ℕ ↦ (3 : ℝ) / (n + 1 : ℝ) ^ 2) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0

end RayExamples

/-! ### 3. Divergence of infinite nonnegative integrals under setwise convergence -/

section Proposition44
variable {X : Type*} [MeasurableSpace X]

/-- If `ν_n → μ` setwisely for finite measures and `f : X → ℝ` is
nonnegative measurable with `∫⁻ f dμ = ⊤`, then `∫⁻ f dν_n → ⊤`. -/
theorem tendsto_lintegral_eq_top_of_tendstoSetwise {ν : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ] (hset : TendstoSetwise ν μ)
    {f : X → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hinf : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ⊤) :
    Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂(ν n)) atTop (𝓝 ⊤) := by
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro M
  let trunc : ℕ → X → ℝ := fun k x ↦ if f x < (k : ℝ) then f x else 0
  have htrunc_meas : ∀ k : ℕ, Measurable (trunc k) := fun k ↦
    Measurable.ite (measurableSet_Iio.preimage hf_meas) hf_meas measurable_const
  have htrunc_mb : ∀ k : ℕ, MemBoundedMeasurable (trunc k) := fun k ↦
    memBoundedMeasurable_iff_exists_abs_le.mpr ⟨htrunc_meas k, (k : ℝ), fun x ↦ by
      dsimp only [trunc]; split_ifs with hlt
      · rw [abs_of_nonneg (hf_nonneg x)]; exact hlt.le
      · rw [abs_zero]; exact Nat.cast_nonneg k⟩
  have htrunc_nonneg : ∀ k x, 0 ≤ trunc k x := fun k x ↦ by
    dsimp only [trunc]; split_ifs <;> [exact hf_nonneg x; exact le_rfl]
  have htrunc_mono : Monotone fun k x ↦ ENNReal.ofReal (trunc k x) := by
    intro a b hab x
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [trunc]
    by_cases ha : f x < (a : ℝ)
    · have hb : f x < (b : ℝ) := ha.trans_le (Nat.cast_le.mpr hab)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h, ite_eq_left_iff.mpr fun h ↦ absurd hb h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha]
      by_cases hb : f x < (b : ℝ)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hb h]; exact hf_nonneg x
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb]
  have htrunc_sup : ∀ x, ⨆ k : ℕ, ENNReal.ofReal (trunc k x) = ENNReal.ofReal (f x) := by
    intro x
    obtain ⟨k, hk⟩ := exists_nat_gt (f x)
    refine le_antisymm (iSup_le fun m ↦ ENNReal.ofReal_le_ofReal ?_) ?_
    · dsimp only [trunc]; split_ifs <;> [exact le_rfl; exact hf_nonneg x]
    · refine le_iSup_of_le k ?_
      dsimp only [trunc]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
  have hsup_eq : ⨆ k : ℕ, ∫⁻ x, ENNReal.ofReal (trunc k x) ∂μ = ⊤ := by
    rw [← lintegral_iSup (fun k ↦ (htrunc_meas k).ennreal_ofReal) htrunc_mono]
    simp_rw [htrunc_sup]
    exact hinf
  have hlt_sup : (M : ℝ≥0∞) + 1 < ⨆ k : ℕ, ∫⁻ x, ENNReal.ofReal (trunc k x) ∂μ := by
    rw [hsup_eq]; exact ENNReal.add_lt_top.mpr ⟨ENNReal.coe_lt_top, ENNReal.one_lt_top⟩
  obtain ⟨k, hk⟩ := lt_iSup_iff.mp hlt_sup
  have hk_real : (M : ℝ) + 1 < ∫ x, trunc k x ∂μ := by
    have hfin := (htrunc_mb k).integrable μ
    have heq := ofReal_integral_eq_lintegral_ofReal hfin (Eventually.of_forall (htrunc_nonneg k))
    have hlt' : ENNReal.ofReal ((M : ℝ) + 1) < ENNReal.ofReal (∫ x, trunc k x ∂μ) := by
      rw [heq, ENNReal.ofReal_add (NNReal.coe_nonneg M) zero_le_one, ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_one]
      exact hk
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hlt'
  have ht := ((htrunc_mb k).tendstoExtendedIntegral_iff_tendsto_integral).mp (hset _ (htrunc_mb k))
  filter_upwards [(Metric.tendsto_nhds.mp ht) 1 zero_lt_one] with n hn
  rw [Real.dist_eq, abs_lt] at hn
  have hfin_n := (htrunc_mb k).integrable (ν n)
  have heq_n := ofReal_integral_eq_lintegral_ofReal hfin_n (Eventually.of_forall (htrunc_nonneg k))
  have hle_n : ∫⁻ x, ENNReal.ofReal (trunc k x) ∂(ν n) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂(ν n) := by
    refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
    dsimp only [trunc]; split_ifs <;> [exact le_rfl; exact hf_nonneg x]
  have hM_lt : (M : ℝ≥0∞) < ∫⁻ x, ENNReal.ofReal (trunc k x) ∂(ν n) := by
    rw [← heq_n, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr (by linarith)
  exact hM_lt.trans_le hle_n

/-- Extended-real divergence of infinite nonnegative integrals under setwise convergence. -/
theorem tendsto_extendedIntegral_eq_top_of_tendstoSetwise {ν : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ] (hset : TendstoSetwise ν μ)
    {f : X → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hinf : extendedIntegral μ f = ⊤) :
    Tendsto (fun n ↦ extendedIntegral (ν n) f) atTop (𝓝 ⊤) := by
  rw [extendedIntegral_of_nonneg μ hf_nonneg, EReal.coe_ennreal_eq_top_iff] at hinf
  simp_rw [extendedIntegral_of_nonneg _ hf_nonneg]
  exact EReal.tendsto_coe_ennreal.mpr
    (tendsto_lintegral_eq_top_of_tendstoSetwise hset hf_meas hf_nonneg hinf)

end Proposition44

end Papers.arxiv_2102_05840
