module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Creutz, Nikita Evseev, "An approach to
   metric space valued Sobolev maps via weak* derivatives", arXiv:2106.15449v1,
   https://arxiv.org/abs/2106.15449v1, DOI: https://doi.org/10.1515/agms-2023-0107. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Covering.ApproximateContinuity
public import PaperLib.MeasureTheory.Integral.WeakStarLp
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Measurability and Gelfand Integrability of Banach-Valued Functions

Formalizes essential separable valuedness, weak-$*$ measurability, approximate continuity,
Federer's measurability theorem, the weak-$*$ Pettis measurability theorem, and existence and
Bochner compatibility of the Gelfand integral.

## Main declarations

- `Papers.arxiv_2106_15449.IsEssentiallySeparablyValuedOn`,
  `Papers.arxiv_2106_15449.IsWeakStarMeasurableOn`,
  `Papers.arxiv_2106_15449.IsApproxContinuousOnAt`.
- `Papers.arxiv_2106_15449.nullMeasurable_iff_ae_isApproxContinuousOnAt`,
  `Papers.arxiv_2106_15449.aestronglyMeasurable_iff_ae_isApproxContinuousOnAt`.
- `Papers.arxiv_2106_15449.nullMeasurable_iff_isWeakStarMeasurableOn`,
  `Papers.arxiv_2106_15449.aestronglyMeasurable_iff_isWeakStarMeasurableOn`.
- `Papers.arxiv_2106_15449.existsUnique_gelfandIntegral`,
  `Papers.arxiv_2106_15449.gelfandIntegralOn_eq_bochnerIntegral_of_isWeakStarMeasurableOn`.

## Source correspondence

Corresponds to Sections 2.1 and 2.2 of `main.tex`
(`arXiv:2106.15449v1`): Theorem 2.1, Lemma 2.2, and Lemma 2.3.
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2106_15449

/-! ### 1. Measurability and approximate continuity (Section 2.1) -/

section MeasurabilityDefs

variable {α β : Type*} [MeasurableSpace α] [TopologicalSpace β]

/-- A map `f : α → β` is **essentially separably valued** on `E` with respect to `μ` if there
exists a `μ`-null subset `N ⊆ E` such that `f '' (E \ N)` is separable. -/
@[expose] def IsEssentiallySeparablyValuedOn (E : Set α) (μ : Measure α) (f : α → β) : Prop :=
  ∃ N : Set α, N ⊆ E ∧ μ N = 0 ∧ IsSeparable (f '' (E \ N))

theorem isEssentiallySeparablyValuedOn_def (E : Set α) (μ : Measure α) (f : α → β) :
    IsEssentiallySeparablyValuedOn E μ f =
      (∃ N : Set α, N ⊆ E ∧ μ N = 0 ∧ IsSeparable (f '' (E \ N))) := rfl

@[simp, grind =]
theorem isEssentiallySeparablyValuedOn_iff {E : Set α} {μ : Measure α} {f : α → β} :
    IsEssentiallySeparablyValuedOn E μ f ↔
      ∃ N : Set α, N ⊆ E ∧ μ N = 0 ∧ IsSeparable (f '' (E \ N)) := Iff.rfl

/-- On a `μ`-null-measurable set `E`, `IsEssentiallySeparablyValuedOn E μ f` is equivalent to the
existence of a separable subset `s ⊆ β` such that `f x ∈ s` for `(μ.restrict E)`-a.e. `x`. -/
theorem isEssentiallySeparablyValuedOn_iff_exists_isSeparable_ae
    {E : Set α} {μ : Measure α} (hE : NullMeasurableSet E μ) {f : α → β} :
    IsEssentiallySeparablyValuedOn E μ f ↔
      ∃ s : Set β, IsSeparable s ∧ ∀ᵐ x ∂μ.restrict E, f x ∈ s := by
  refine ⟨fun ⟨N, _, hN0, hsep⟩ ↦ ⟨f '' (E \ N), hsep, ?_⟩, fun ⟨s, hs, hae⟩ ↦ ?_⟩
  · rw [ae_iff, Measure.restrict_apply_eq_zero' hE]
    refine measure_mono_null (fun x ⟨hx_not, hxE⟩ ↦ ?_) hN0
    by_contra hxN; exact hx_not ⟨x, ⟨hxE, hxN⟩, rfl⟩
  · refine ⟨{x ∈ E | f x ∉ s}, fun _ hx ↦ hx.1, ?_, hs.mono ?_⟩
    · rw [ae_iff] at hae
      have hset : {x ∈ E | f x ∉ s} = {x | f x ∉ s} ∩ E := by ext x; simp [and_comm]
      rw [hset]; exact Measure.measure_inter_eq_zero_of_restrict hae
    · rintro _ ⟨x, ⟨hxE, hxN⟩, rfl⟩; by_contra hxs; exact hxN ⟨hxE, hxs⟩

/-- On a `μ`-null-measurable set `E`, an essentially separably valued map into a Borel
pseudometrizable space is `(μ.restrict E)`-a.e. strongly measurable iff it is
`(μ.restrict E)`-null-measurable. -/
theorem IsEssentiallySeparablyValuedOn.aestronglyMeasurable_iff_nullMeasurable
    [PseudoMetrizableSpace β] [MeasurableSpace β] [BorelSpace β] {E : Set α} {μ : Measure α}
    (hE : NullMeasurableSet E μ) {f : α → β} (hsep : IsEssentiallySeparablyValuedOn E μ f) :
    AEStronglyMeasurable f (μ.restrict E) ↔ NullMeasurable f (μ.restrict E) := by
  rw [aestronglyMeasurable_iff_nullMeasurable_separable]
  exact ⟨fun h ↦ h.1, fun h ↦
    ⟨h, (isEssentiallySeparablyValuedOn_iff_exists_isSeparable_ae hE).1 hsep⟩⟩

end MeasurabilityDefs

section WeakStarMeasurableDefs

variable {α V : Type*} [MeasurableSpace α] [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- A map `f : α → StrongDual ℝ V` is **weak-$*$ measurable on `E`** with respect to `μ` if
`x ↦ f x v` is `(μ.restrict E)`-null-measurable for every `v : V`. -/
@[expose] def IsWeakStarMeasurableOn (E : Set α) (μ : Measure α) (f : α → StrongDual ℝ V) : Prop :=
  ∀ v : V, NullMeasurable (fun x ↦ f x v) (μ.restrict E)

theorem isWeakStarMeasurableOn_def (E : Set α) (μ : Measure α) (f : α → StrongDual ℝ V) :
    IsWeakStarMeasurableOn E μ f =
      (∀ v : V, NullMeasurable (fun x ↦ f x v) (μ.restrict E)) := rfl

@[simp, grind =]
theorem isWeakStarMeasurableOn_iff {E : Set α} {μ : Measure α} {f : α → StrongDual ℝ V} :
    IsWeakStarMeasurableOn E μ f ↔
      ∀ v : V, NullMeasurable (fun x ↦ f x v) (μ.restrict E) := Iff.rfl

/-- Characterization of `IsWeakStarMeasurableOn` via `AEMeasurable` real scalar evaluations. -/
theorem isWeakStarMeasurableOn_iff_aemeasurable {E : Set α} {μ : Measure α}
    {f : α → StrongDual ℝ V} :
    IsWeakStarMeasurableOn E μ f ↔
      ∀ v : V, AEMeasurable (fun x ↦ f x v) (μ.restrict E) :=
  forall_congr' fun _ ↦ ⟨NullMeasurable.aemeasurable, AEMeasurable.nullMeasurable⟩

/-- Characterization of `IsWeakStarMeasurableOn` via `AEStronglyMeasurable` real evaluations. -/
theorem isWeakStarMeasurableOn_iff_aestronglyMeasurable {E : Set α} {μ : Measure α}
    {f : α → StrongDual ℝ V} :
    IsWeakStarMeasurableOn E μ f ↔
      ∀ v : V, AEStronglyMeasurable (fun x ↦ f x v) (μ.restrict E) :=
  isWeakStarMeasurableOn_iff_aemeasurable.trans
    (forall_congr' fun _ ↦ aestronglyMeasurable_iff_aemeasurable.symm)

end WeakStarMeasurableDefs

section ApproxContinuity

/-- A map `f : F → V` on a pseudometric measure space is **approximately continuous on `E` at `x`**
if for every `ε > 0`, `volume {y ∈ B(x, r) ∩ E | ε ≤ ‖f y - f x‖} / volume (B(x, r)) → 0` as
`r → 0⁺`. -/
@[expose] def IsApproxContinuousOnAt {F V : Type*} [PseudoMetricSpace F] [MeasureSpace F]
    [SeminormedAddCommGroup V] (E : Set F) (f : F → V) (x : F) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun r : ℝ ↦ volume {y ∈ Metric.ball x r ∩ E | ε ≤ ‖f y - f x‖} /
      volume (Metric.ball x r)) (𝓝[>] 0) (𝓝 0)

theorem isApproxContinuousOnAt_def {F V : Type*} [PseudoMetricSpace F] [MeasureSpace F]
    [SeminormedAddCommGroup V] (E : Set F) (f : F → V) (x : F) :
    IsApproxContinuousOnAt E f x =
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun r : ℝ ↦ volume {y ∈ Metric.ball x r ∩ E | ε ≤ ‖f y - f x‖} /
          volume (Metric.ball x r)) (𝓝[>] 0) (𝓝 0)) := rfl

@[simp, grind =]
theorem isApproxContinuousOnAt_iff {F V : Type*} [PseudoMetricSpace F] [MeasureSpace F]
    [SeminormedAddCommGroup V] {E : Set F} {f : F → V} {x : F} :
    IsApproxContinuousOnAt E f x ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun r : ℝ ↦ volume {y ∈ Metric.ball x r ∩ E | ε ≤ ‖f y - f x‖} /
          volume (Metric.ball x r)) (𝓝[>] 0) (𝓝 0) := Iff.rfl

section ApproxMeasurability

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasureSpace F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]

private lemma measure_inter_closedBall_eq_ball {A : Set F} {x : F} {r : ℝ} (hr : 0 < r) :
    volume (A ∩ Metric.closedBall x r) = volume (A ∩ Metric.ball x r) := by
  refine le_antisymm ?_ (measure_mono (inter_subset_inter_right A ball_subset_closedBall))
  have hsub : A ∩ Metric.closedBall x r ⊆ (A ∩ Metric.ball x r) ∪ Metric.sphere x r := by
    intro y ⟨hyA, hyB⟩
    rcases eq_or_lt_of_le (Metric.mem_closedBall.1 hyB) with heq | hlt
    · exact Or.inr (Metric.mem_sphere.2 heq)
    · exact Or.inl ⟨hyA, Metric.mem_ball.2 hlt⟩
  calc volume (A ∩ Metric.closedBall x r)
      ≤ volume ((A ∩ Metric.ball x r) ∪ Metric.sphere x r) := measure_mono hsub
    _ ≤ volume (A ∩ Metric.ball x r) + volume (Metric.sphere x r) := measure_union_le _ _
    _ = volume (A ∩ Metric.ball x r) := by
        rw [Measure.addHaar_sphere_of_ne_zero volume x hr.ne', add_zero]

private lemma measure_closedBall_eq_ball {x : F} {r : ℝ} (hr : 0 < r) :
    volume (Metric.closedBall x r) = volume (Metric.ball x r) := by
  simpa using measure_inter_closedBall_eq_ball (A := univ) hr

private lemma isApproxContinuousOnAt_of_restrict
    [SeminormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V] {E : Set F}
    (hE : NullMeasurableSet E volume) {f : F → V} {s : Set V} (hs_sep : IsSeparable s)
    (hfs : ∀ᵐ x ∂volume.restrict E, f x ∈ s) (hf : NullMeasurable f (volume.restrict E)) :
    ∀ᵐ x ∂volume.restrict E, IsApproxContinuousOnAt E f x := by
  classical
  rcases eq_empty_or_nonempty s with rfl | ⟨v₀, hv₀⟩
  · have hbot : volume.restrict E = 0 := by simpa using hfs
    rw [hbot]; simp
  have : SeparableSpace s := hs_sep.separableSpace
  have hf_ae : AEMeasurable f (volume.restrict E) := hf.aemeasurable_of_aerange hfs
  obtain ⟨f₁, hf₁_meas, hf₁_range, hff₁⟩ := hf_ae.exists_ae_eq_range_subset hfs ⟨v₀, hv₀⟩
  let g : F → s := fun x ↦ ⟨f₁ x, hf₁_range ⟨x, rfl⟩⟩
  have hg_meas : Measurable g := hf₁_meas.subtype_mk
  have happrox_g := Besicovitch.ae_isApproxContinuousAt (volume.restrict E) hg_meas.aemeasurable
  filter_upwards [happrox_g, hff₁] with x hgx hx_eq ε hε
  let U : Set s := Subtype.val ⁻¹' Metric.ball (f x) ε
  have hU_nhds : U ∈ 𝓝 (g x) :=
    (Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds (by simp [g, hx_eq, hε])
  have hgx_U := (isApproxContinuousAt_iff_tendsto.1 hgx) U hU_nhds
  let Z : Set F := {y | f y ≠ f₁ y}
  have hZE_zero : volume (Z ∩ E) = 0 := Measure.measure_inter_eq_zero_of_restrict (ae_iff.1 hff₁)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgx_U
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr0 : 0 < r)
  have hsub : {y ∈ Metric.ball x r ∩ E | ε ≤ ‖f y - f x‖} ⊆
      ({y | g y ∉ U} ∩ Metric.closedBall x r ∩ E) ∪ (Z ∩ E) := by
    rintro y ⟨⟨hyB, hyE⟩, hy_eps⟩
    by_cases hyZ : y ∈ Z
    · exact Or.inr ⟨hyZ, hyE⟩
    · refine Or.inl ⟨⟨?_, ball_subset_closedBall hyB⟩, hyE⟩
      have hfy : f y = (g y : V) := not_not.1 hyZ
      simp only [U, mem_ofPred_eq, mem_preimage, Metric.mem_ball, dist_eq_norm, ← hfy]
      exact not_lt.2 hy_eps
  have hnum : volume {y ∈ Metric.ball x r ∩ E | ε ≤ ‖f y - f x‖} ≤
      (volume.restrict E) ({y | g y ∉ U} ∩ Metric.closedBall x r) := by
    calc volume {y ∈ Metric.ball x r ∩ E | ε ≤ ‖f y - f x‖}
        ≤ volume (({y | g y ∉ U} ∩ Metric.closedBall x r ∩ E) ∪ (Z ∩ E)) := measure_mono hsub
      _ ≤ volume ({y | g y ∉ U} ∩ Metric.closedBall x r ∩ E) + volume (Z ∩ E) :=
          measure_union_le _ _
      _ = (volume.restrict E) ({y | g y ∉ U} ∩ Metric.closedBall x r) := by
          rw [hZE_zero, add_zero, Measure.restrict_apply₀' hE]
  have hden : (volume.restrict E) (Metric.closedBall x r) ≤ volume (Metric.ball x r) := by
    rw [Measure.restrict_apply₀' hE, ← measure_closedBall_eq_ball hr0]
    exact measure_mono inter_subset_left
  exact ENNReal.div_le_div hnum hden

private lemma nullMeasurableSet_preimage_closedBall_inter [NormedAddCommGroup V]
    {E : Set F} (hE : NullMeasurableSet E volume) {f : F → V}
    (happ : ∀ᵐ x ∂volume.restrict E, IsApproxContinuousOnAt E f x) (v : V) (δ : ℝ) :
    NullMeasurableSet (f ⁻¹' Metric.closedBall v δ ∩ E) volume := by
  let A : Set F := f ⁻¹' Metric.closedBall v δ ∩ E
  suffices hloc : ∀ k : ℕ, NullMeasurableSet (A ∩ Metric.ball (0 : F) k) volume by
    have hunion : A = ⋃ k : ℕ, A ∩ Metric.ball (0 : F) k := by
      rw [← inter_iUnion, Metric.iUnion_ball_nat, inter_univ]
    change NullMeasurableSet A volume
    rw [hunion]
    exact NullMeasurableSet.iUnion hloc
  intro k
  let Ak : Set F := A ∩ Metric.ball (0 : F) k
  obtain ⟨E', hEE', hE'_meas, hE'_ae⟩ := hE.exists_measurable_superset_ae_eq
  let Mk : Set F := toMeasurable volume Ak
  let Bk : Set F := Mk ∩ E' ∩ Metric.ball (0 : F) k
  have hBk_meas : MeasurableSet Bk :=
    ((measurableSet_toMeasurable volume Ak).inter hE'_meas).inter measurableSet_ball
  have hAk_sub : Ak ⊆ Bk := fun x ⟨⟨hxA, hxE⟩, hxBall⟩ ↦
    ⟨⟨subset_toMeasurable volume Ak ⟨⟨hxA, hxE⟩, hxBall⟩, hEE' hxE⟩, hxBall⟩
  have hdens_Bk := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet
    (volume : Measure F) hBk_meas
  have happ_E : ∀ᵐ x ∂volume, x ∈ E → IsApproxContinuousOnAt E f x := (ae_restrict_iff'₀ hE).1 happ
  have hAk_fin : volume Ak ≠ ∞ :=
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  have hbad_E_null : volume ((Bk ∩ E) \ Ak) = 0 := by
    refine measure_mono_null (t := {x | ¬ (Tendsto (fun r ↦ volume (Bk ∩ Metric.closedBall x r) /
        volume (Metric.closedBall x r)) (𝓝[>] 0) (𝓝 (Bk.indicator 1 x)) ∧
        (x ∈ E → IsApproxContinuousOnAt E f x))}) ?_ (ae_iff.1 (hdens_Bk.and happ_E))
    intro x ⟨⟨hxBk, hxE⟩, hxAk⟩ ⟨hdens, happrox⟩
    have hx_not_ball : f x ∉ Metric.closedBall v δ := fun hmem ↦ hxAk ⟨⟨hmem, hxE⟩, hxBk.2⟩
    set ε : ℝ := dist (f x) v - δ
    have hε : 0 < ε := sub_pos.2 (not_le.1 (Metric.mem_closedBall.not.1 hx_not_ball))
    have happ_x := happrox hxE ε hε
    rw [indicator_of_mem hxBk, Pi.one_apply] at hdens
    have hle : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        volume (Bk ∩ Metric.closedBall x r) / volume (Metric.closedBall x r) ≤
          volume {y ∈ Metric.ball x r ∩ E | ε ≤ ‖f y - f x‖} / volume (Metric.ball x r) := by
      filter_upwards [self_mem_nhdsWithin] with r (hr0 : 0 < r)
      have hT_meas : MeasurableSet (E' ∩ Metric.ball (0 : F) k ∩ Metric.ball x r) :=
        (hE'_meas.inter measurableSet_ball).inter measurableSet_ball
      have hmeas_eq : volume (Bk ∩ Metric.ball x r) = volume (Ak ∩ Metric.ball x r) := by
        rw [show Bk ∩ Metric.ball x r = Mk ∩ (E' ∩ Metric.ball (0 : F) k ∩ Metric.ball x r) by
              ext y; simp only [Bk, mem_inter_iff, and_assoc],
            show Ak ∩ Metric.ball x r = Ak ∩ (E' ∩ Metric.ball (0 : F) k ∩ Metric.ball x r) by
              ext y; simp only [Ak, A, mem_inter_iff]; tauto]
        exact Measure.measure_toMeasurable_inter hT_meas hAk_fin
      have hAk_sub_bad : Ak ∩ Metric.ball x r ⊆ {y ∈ Metric.ball x r ∩ E | ε ≤ ‖f y - f x‖} := by
        rintro y ⟨⟨⟨hy_ball_v, hyE⟩, _⟩, hy_ball_x⟩
        refine ⟨⟨hy_ball_x, hyE⟩, ?_⟩
        have hyd : dist (f y) v ≤ δ := Metric.mem_closedBall.1 hy_ball_v
        have htri : dist (f x) v ≤ ‖f y - f x‖ + δ := by
          calc dist (f x) v ≤ dist (f x) (f y) + dist (f y) v := dist_triangle _ _ _
            _ = ‖f y - f x‖ + dist (f y) v := by rw [dist_comm, dist_eq_norm]
            _ ≤ ‖f y - f x‖ + δ := by gcongr
        linarith
      rw [measure_inter_closedBall_eq_ball hr0, measure_closedBall_eq_ball hr0, hmeas_eq]
      exact ENNReal.div_le_div_right (measure_mono hAk_sub_bad) _
    exact one_ne_zero (le_bot_iff.1 (le_of_tendsto_of_tendsto hdens happ_x hle))
  have hdiff_null : volume (Bk \ Ak) = 0 := by
    refine measure_mono_null (fun x ⟨hxBk, hxAk⟩ ↦ ?_)
      (measure_union_null hbad_E_null (ae_eq_set.1 hE'_ae).1)
    by_cases hxE : x ∈ E
    · exact Or.inl ⟨⟨hxBk, hxE⟩, hxAk⟩
    · exact Or.inr ⟨hxBk.1.2, hxE⟩
  have hAe : Ak =ᵐ[volume] Bk :=
    ae_eq_set.2
      ⟨measure_mono_null (fun _ h ↦ False.elim (h.2 (hAk_sub h.1))) measure_empty, hdiff_null⟩
  exact hBk_meas.nullMeasurableSet.congr hAe.symm

private lemma nullMeasurableSet_preimage_isOpen_of_closedBall [PseudoMetricSpace V]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {E : Set α}
    {f : α → V} {s : Set V} (hs_sep : IsSeparable s) (hfs : ∀ᵐ x ∂μ.restrict E, f x ∈ s)
    (hball : ∀ (v : V) (δ : ℝ), 0 < δ →
      NullMeasurableSet (f ⁻¹' Metric.closedBall v δ) (μ.restrict E))
    {U : Set V} (hU : IsOpen U) :
    NullMeasurableSet (f ⁻¹' U) (μ.restrict E) := by
  classical
  rcases eq_empty_or_nonempty s with rfl | ⟨x₀, hx₀⟩
  · have hbot : μ.restrict E = 0 := by simpa using hfs
    rw [hbot]; exact NullMeasurableSet.of_null rfl
  have : SeparableSpace s := hs_sep.separableSpace
  have : Nonempty s := ⟨⟨x₀, hx₀⟩⟩
  let D : ℕ → V := fun i ↦ (TopologicalSpace.denseSeq s i : V)
  have hD_dense : ∀ x ∈ s, ∀ ε : ℝ, 0 < ε → ∃ i : ℕ, dist x (D i) < ε := by
    intro x hx ε hε
    obtain ⟨_, ⟨i, rfl⟩, hy⟩ := Metric.mem_closure_iff.1
      ((TopologicalSpace.denseRange_denseSeq s) ⟨x, hx⟩) ε hε
    exact ⟨i, hy⟩
  let P : Type _ := {p : ℕ × ℕ // Metric.closedBall (D p.1) (1 / ((p.2 : ℝ) + 1)) ⊆ U}
  have hsU : s ∩ U = s ∩ ⋃ p : P, Metric.closedBall (D p.1.1) (1 / ((p.1.2 : ℝ) + 1)) := by
    ext x
    simp only [mem_inter_iff, mem_iUnion]
    refine ⟨fun ⟨hxs, hxU⟩ ↦ ⟨hxs, ?_⟩, fun ⟨hxs, p, hxp⟩ ↦ ⟨hxs, p.2 hxp⟩⟩
    obtain ⟨ε, hε, hball_U⟩ := Metric.isOpen_iff.1 hU x hxU
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by linarith)
    obtain ⟨i, hi⟩ := hD_dense x hxs (1 / ((m : ℝ) + 1)) (by positivity)
    refine ⟨⟨(i, m), fun y hy ↦ hball_U ?_⟩, Metric.mem_closedBall.2 hi.le⟩
    calc dist y x ≤ dist y (D i) + dist (D i) x := dist_triangle _ _ _
      _ ≤ 1 / ((m : ℝ) + 1) + dist x (D i) := by rw [dist_comm (D i) x]; gcongr; exact hy
      _ < 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) := by gcongr
      _ < ε / 3 + ε / 3 := by gcongr
      _ < ε := by linarith
  have hU_ae : f ⁻¹' U =ᵐ[μ.restrict E]
      ⋃ p : P, f ⁻¹' Metric.closedBall (D p.1.1) (1 / ((p.1.2 : ℝ) + 1)) := by
    filter_upwards [hfs] with x hxs
    simp only [mem_preimage, mem_iUnion]
    refine ⟨fun hxU ↦ ?_, fun ⟨p, hxp⟩ ↦ p.2 hxp⟩
    have : f x ∈ s ∩ U := ⟨hxs, hxU⟩
    rw [hsU] at this
    simpa using this.2
  have : Countable P := inferInstance
  exact (NullMeasurableSet.iUnion fun p : P ↦
    hball (D p.1.1) (1 / ((p.1.2 : ℝ) + 1)) (by positivity)).congr hU_ae.symm

private lemma nullMeasurable_of_forall_isOpen {α V : Type*} [MeasurableSpace α]
    [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V] {μ : Measure α} {f : α → V}
    (h : ∀ U : Set V, IsOpen U → NullMeasurableSet (f ⁻¹' U) μ) :
    NullMeasurable f μ := by
  intro s hs
  rw [BorelSpace.measurable_eq (α := V)] at hs
  induction hs with
  | basic u hu => exact h u hu
  | empty => exact nullMeasurableSet_empty
  | compl _ _ ih => simpa [preimage_compl] using ih.compl
  | iUnion _ _ ih => simpa [preimage_iUnion] using NullMeasurableSet.iUnion ih

/-- **Federer's approximate-continuity measurability theorem.** Let `E` be a Lebesgue measurable
subset of a finite-dimensional real normed space `F` (covering both `EuclideanSpace ℝ (Fin n)` and
`ℝ`), `V` a real normed space, and `f : F → V` essentially separably valued on `E`. Then `f` is
`(volume.restrict E)`-null-measurable if and only if `f` is approximately continuous on `E` at
almost every `x ∈ E`. -/
theorem nullMeasurable_iff_ae_isApproxContinuousOnAt [NormedAddCommGroup V] [MeasurableSpace V]
    [BorelSpace V] {E : Set F} (hE : NullMeasurableSet E volume) {f : F → V}
    (hsep : IsEssentiallySeparablyValuedOn E volume f) :
    NullMeasurable f (volume.restrict E) ↔
      ∀ᵐ x ∂volume.restrict E, IsApproxContinuousOnAt E f x := by
  obtain ⟨s, hs_sep, hfs⟩ := (isEssentiallySeparablyValuedOn_iff_exists_isSeparable_ae hE).1 hsep
  refine ⟨fun hf ↦ isApproxContinuousOnAt_of_restrict hE hs_sep hfs hf, fun happ ↦ ?_⟩
  refine nullMeasurable_of_forall_isOpen fun U hU ↦
    nullMeasurableSet_preimage_isOpen_of_closedBall hs_sep hfs (fun v δ _ ↦ ?_) hU
  exact (nullMeasurableSet_restrict hE).2
    (nullMeasurableSet_preimage_closedBall_inter hE happ v δ)

/-- **Federer's approximate-continuity measurability theorem** (`AEStronglyMeasurable` form).
For an essentially separably valued map `f : F → V` on a null-measurable set `E`, `f` is
`(volume.restrict E)`-a.e. strongly measurable if and only if `f` is approximately continuous on
`E` at almost every `x ∈ E`. -/
theorem aestronglyMeasurable_iff_ae_isApproxContinuousOnAt [NormedAddCommGroup V]
    {E : Set F} (hE : NullMeasurableSet E volume) {f : F → V}
    (hsep : IsEssentiallySeparablyValuedOn E volume f) :
    AEStronglyMeasurable f (volume.restrict E) ↔
      ∀ᵐ x ∂volume.restrict E, IsApproxContinuousOnAt E f x := by
  borelize V
  exact (hsep.aestronglyMeasurable_iff_nullMeasurable hE).trans
    (nullMeasurable_iff_ae_isApproxContinuousOnAt hE hsep)

end ApproxMeasurability

end ApproxContinuity

section WeakStarPettis

variable {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma exists_unit_eval_ge_norm_sub (φ : StrongDual ℝ V) (k : ℕ) :
    ∃ v : V, ‖v‖ ≤ 1 ∧ ‖φ‖ - 1 / ((k : ℝ) + 1) ≤ φ v := by
  by_cases hφ : ‖φ‖ - 1 / ((k : ℝ) + 1) ≤ 0
  · exact ⟨0, by simp, by simpa using hφ⟩
  · have hpos : 0 < ‖φ‖ - 1 / ((k : ℝ) + 1) := not_le.1 hφ
    have hlt : ‖φ‖ - 1 / ((k : ℝ) + 1) < ‖φ‖ := sub_lt_self _ (by positivity)
    have hnot : ¬ (∀ v : V, ‖φ v‖ ≤ (‖φ‖ - 1 / ((k : ℝ) + 1)) * ‖v‖) := fun hb ↦
      not_le_of_gt hlt (φ.opNorm_le_bound hpos.le hb)
    push Not at hnot
    obtain ⟨v, hv⟩ := hnot
    have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv
    have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
    let w : V := ‖v‖⁻¹ • v
    have hw_norm : ‖w‖ ≤ 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
    have hw_abs : ‖φ‖ - 1 / ((k : ℝ) + 1) ≤ |φ w| := by
      rw [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hvn, ← div_eq_inv_mul,
        le_div_iff₀ hvn]
      simpa [Real.norm_eq_abs] using hv.le
    rcases le_total 0 (φ w) with hw_pos | hw_neg
    · exact ⟨w, hw_norm, by rwa [abs_of_nonneg hw_pos] at hw_abs⟩
    · exact ⟨-w, by simpa using hw_norm, by simpa [map_neg, abs_of_nonpos hw_neg] using hw_abs⟩

/-- **Weak-$*$ Pettis measurability theorem.** Let `E` be a `μ`-null-measurable set, `V` a real
normed space, and `f : α → StrongDual ℝ V` essentially separably valued on `E`. Then `f` is
`(μ.restrict E)`-null-measurable if and only if `f` is weak-$*$ measurable on `E`. -/
theorem nullMeasurable_iff_isWeakStarMeasurableOn {E : Set α} {μ : Measure α}
    (hE : NullMeasurableSet E μ) {f : α → StrongDual ℝ V}
    (hsep : IsEssentiallySeparablyValuedOn E μ f) :
    NullMeasurable f (μ.restrict E) ↔ IsWeakStarMeasurableOn E μ f := by
  classical
  refine ⟨fun hf v ↦ (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp_nullMeasurable hf,
    fun hws ↦ ?_⟩
  obtain ⟨s, hs_sep, hfs⟩ := (isEssentiallySeparablyValuedOn_iff_exists_isSeparable_ae hE).1 hsep
  rcases eq_empty_or_nonempty s with rfl | ⟨φ₀, hφ₀⟩
  · have hbot : μ.restrict E = 0 := by simpa using hfs
    rw [hbot]; exact fun _ _ ↦ NullMeasurableSet.of_null rfl
  have : SeparableSpace s := hs_sep.separableSpace
  have : Nonempty s := ⟨⟨φ₀, hφ₀⟩⟩
  let D : ℕ → StrongDual ℝ V := fun j ↦ (TopologicalSpace.denseSeq s j : StrongDual ℝ V)
  have hD_dense : ∀ φ ∈ s, ∀ ε : ℝ, 0 < ε → ∃ j : ℕ, ‖φ - D j‖ < ε := by
    intro φ hφ ε hε
    obtain ⟨_, ⟨j, rfl⟩, hdist⟩ := Metric.mem_closure_iff.1
      ((TopologicalSpace.denseRange_denseSeq s) ⟨φ, hφ⟩) ε hε
    exact ⟨j, by simpa only [Subtype.dist_eq, dist_eq_norm] using hdist⟩
  refine nullMeasurable_of_forall_isOpen fun U hU ↦
    nullMeasurableSet_preimage_isOpen_of_closedBall hs_sep hfs (fun v₀ δ _ ↦ ?_) hU
  choose u hu_norm hu_eval using fun j k ↦ exists_unit_eval_ge_norm_sub (v₀ - D j) k
  let C : Set α := ⋂ j : ℕ, ⋂ k : ℕ, {x : α | (v₀ - f x) (u j k) ≤ δ}
  have hC_meas : NullMeasurableSet C (μ.restrict E) := by
    refine NullMeasurableSet.iInter fun j ↦ NullMeasurableSet.iInter fun k ↦ ?_
    have hsub_ae : AEMeasurable (fun x ↦ v₀ (u j k) - f x (u j k)) (μ.restrict E) :=
      aemeasurable_const.sub ((isWeakStarMeasurableOn_iff_aemeasurable.1 hws) (u j k))
    have hset : {x : α | (v₀ - f x) (u j k) ≤ δ} =
        (fun x ↦ v₀ (u j k) - f x (u j k)) ⁻¹' Set.Iic δ := by
      ext x; simp [sub_apply]
    rw [hset]
    exact hsub_ae.nullMeasurable measurableSet_Iic
  have hC_ae : f ⁻¹' Metric.closedBall v₀ δ =ᵐ[μ.restrict E] C := by
    filter_upwards [hfs] with x hxs
    simp only [C, mem_preimage, Metric.mem_closedBall, dist_eq_norm, mem_iInter, mem_ofPred_eq]
    refine ⟨fun hx j k ↦ ?_, fun hx ↦ ?_⟩
    · calc (v₀ - f x) (u j k) ≤ |(v₀ - f x) (u j k)| := le_abs_self _
        _ ≤ ‖v₀ - f x‖ * ‖u j k‖ := by simpa [Real.norm_eq_abs] using (v₀ - f x).le_opNorm (u j k)
        _ ≤ ‖f x - v₀‖ * 1 := by rw [norm_sub_rev]; gcongr; exact hu_norm j k
        _ ≤ δ := by rwa [mul_one]
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by linarith)
      obtain ⟨j, hj⟩ := hD_dense (f x) hxs (ε / 3) (by linarith)
      have h1 : ‖v₀ - f x‖ ≤ ‖v₀ - D j‖ + ‖D j - f x‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (v₀ - D j) (D j - f x)
      have h2 : (v₀ - D j) (u j k) ≤ δ + ‖D j - f x‖ := by
        calc (v₀ - D j) (u j k)
            = (v₀ - f x) (u j k) + (f x - D j) (u j k) := by simp
          _ ≤ δ + |(f x - D j) (u j k)| := add_le_add (hx j k) (le_abs_self _)
          _ ≤ δ + ‖f x - D j‖ * ‖u j k‖ := by
              gcongr; simpa [Real.norm_eq_abs] using (f x - D j).le_opNorm (u j k)
          _ ≤ δ + ‖D j - f x‖ * 1 := by rw [norm_sub_rev]; gcongr; exact hu_norm j k
          _ = δ + ‖D j - f x‖ := by rw [mul_one]
      have h3 : ‖D j - f x‖ < ε / 3 := by rwa [norm_sub_rev]
      rw [norm_sub_rev]
      linarith [hu_eval j k]
  exact hC_meas.congr hC_ae.symm

/-- **Weak-$*$ Pettis measurability theorem** (`AEStronglyMeasurable` form). -/
theorem aestronglyMeasurable_iff_isWeakStarMeasurableOn {E : Set α} {μ : Measure α}
    (hE : NullMeasurableSet E μ) {f : α → StrongDual ℝ V}
    (hsep : IsEssentiallySeparablyValuedOn E μ f) :
    AEStronglyMeasurable f (μ.restrict E) ↔ IsWeakStarMeasurableOn E μ f :=
  (hsep.aestronglyMeasurable_iff_nullMeasurable hE).trans
    (nullMeasurable_iff_isWeakStarMeasurableOn hE hsep)

end WeakStarPettis

/-! ### 2. Gelfand integral (Section 2.2) -/

section GelfandIntegral

variable {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V]

/-- **Existence and uniqueness of the Gelfand integral.** If `f : α → StrongDual ℝ V` is scalarly
integrable on `E` against `μ`, then there is a unique `vStar : StrongDual ℝ V` whose evaluation at
every `v : V` equals `∫ x in E, f x v ∂μ`. -/
theorem existsUnique_gelfandIntegral {E : Set α} {μ : Measure α} {f : α → StrongDual ℝ V}
    (hf : ∀ v : V, IntegrableOn (fun x ↦ f x v) E μ) :
    ∃! vStar : StrongDual ℝ V, ∀ v : V, vStar v = ∫ x in E, f x v ∂μ :=
  ⟨gelfandIntegralOn μ E f, gelfandIntegralOn_apply hf, fun _ hw ↦
    ContinuousLinearMap.ext fun v ↦ (hw v).trans (gelfandIntegralOn_apply hf v).symm⟩

/-- **Bochner compatibility of the Gelfand integral.** If `f : α → StrongDual ℝ V` is weak-$*$
measurable on a `μ`-null-measurable set `E`, essentially separably valued on `E`, and
`x ↦ ‖f x‖` is integrable on `E`, then `f` is Bochner integrable on `E` and its Gelfand
integral coincides with its Bochner integral. -/
theorem gelfandIntegralOn_eq_bochnerIntegral_of_isWeakStarMeasurableOn {E : Set α} {μ : Measure α}
    (hE : NullMeasurableSet E μ) {f : α → StrongDual ℝ V}
    (hfm : IsWeakStarMeasurableOn E μ f) (hsep : IsEssentiallySeparablyValuedOn E μ f)
    (hnorm : IntegrableOn (fun x ↦ ‖f x‖) E μ) :
    gelfandIntegralOn μ E f = ∫ x in E, f x ∂μ :=
  gelfandIntegralOn_eq_bochnerIntegral
    ((integrable_norm_iff ((aestronglyMeasurable_iff_isWeakStarMeasurableOn hE hsep).2 hfm)).mp
      hnorm)

end GelfandIntegral

end Papers.arxiv_2106_15449
