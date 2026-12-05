module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mokhtar Kirane, Ahmad Z. Fino, Sebti
   Kerbal, "Nonexistence of global positive solutions for p-Laplacian equations with non-linear
   memory", arXiv:2110.00729, https://arxiv.org/abs/2110.00729. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00729.WeakSolution

import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Support Vanishing, Weak-Formulation Integrability, and Time Restriction

This module establishes support-vanishing properties of admissible test functions, product-space
integrability of every term in the weak formulation (3.1) (`\label{weaksolution}`) of
Kirane–Fino–Kerbal (`arXiv:2110.00729v1`), and restriction of weak solutions to shorter time
intervals.

## Main declarations

* Test-function support vanishing (`Papers.arxiv_2110_00729`):
  `IsAdmissibleTestFun.eq_zero_of_gt`, `IsAdmissibleTestFun.halfSpaceWeakGrad_ae_eq_zero_of_gt`,
  `IsAdmissibleTestFun.halfSpaceWeakGrad_ae_eq_zero_of_norm_gt`.
* Weak-formulation integrability:
  `integrableOn_slabWeakTimeDeriv_mul_testFun`, `integrableOn_flux_inner_testFun`,
  `integrableOn_riemannLiouvilleIntegral_rpow_mul_testFun`.
* Monotonicity in time:
  `IsCaratheodoryWeakSolutionOn.mono`, `IsWeakSolutionOn.mono`.

## Source correspondence

* `main.tex` (`arXiv:2110.00729v1`): Section 3, Definition 3.1
  (`\label{weaksolution}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2110_00729

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

section IntegrabilityAndSupport

private theorem ae_prod_restrict_of_ae_slice {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {s : Set α} {t : Set β}
    {P : α × β → Prop} (hPm : MeasurableSet {z | P z})
    (hslice : ∀ᵐ x ∂μ.restrict s, ∀ᵐ y ∂ν.restrict t, P (x, y)) :
    ∀ᵐ z ∂(μ.prod ν).restrict (s ×ˢ t), P z := by
  rw [← Measure.prod_restrict s t]
  exact (Measure.ae_prod_iff_ae_ae hPm).mpr hslice

private theorem ae_slice_of_ae_prod_restrict {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {s : Set α} {t : Set β}
    {P : α × β → Prop}
    (hprod : ∀ᵐ z ∂(μ.prod ν).restrict (s ×ˢ t), P z) :
    ∀ᵐ x ∂μ.restrict s, ∀ᵐ y ∂ν.restrict t, P (x, y) := by
  rw [← Measure.prod_restrict s t] at hprod
  exact Measure.ae_ae_of_ae_prod hprod

private theorem halfSpaceWeakGrad_ae_eq_zero_of_eq_zero_on {d : ℕ}
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : HasHalfSpaceWeakGrad φ g)
    (hgm : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0 ×ˢ Set.univ)))
    {S₀ : Set ℝ} (hS₀m : MeasurableSet S₀) {U : Opens (EuclideanSpace ℝ (Fin d))}
    (hφ0 : ∀ t ∈ S₀, ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin d))), φ (t, x) = 0) :
    ∀ᵐ z ∂volume.restrict (Set.Ioi 0 ×ˢ Set.univ),
      z.1 ∈ S₀ → z.2 ∈ (U : Set (EuclideanSpace ℝ (Fin d))) → g z = 0 := by
  let gm := hgm.mk g
  have hslice_m : ∀ᵐ t ∂volume.restrict (Set.Ioi 0), ∀ᵐ x ∂volume, gm (t, x) = g (t, x) := by
    simpa [Measure.restrict_univ] using ae_slice_of_ae_prod_restrict hgm.ae_eq_mk.symm
  have hslice_zero : ∀ᵐ t ∂volume.restrict (Set.Ioi 0),
      ∀ᵐ x ∂volume, t ∈ S₀ → x ∈ (U : Set (EuclideanSpace ℝ (Fin d))) → gm (t, x) = 0 := by
    filter_upwards [hg, hslice_m] with t ht htm
    by_cases htS : t ∈ S₀
    · have hzero : TauCeti.HasWeakFDerivOn volume U (fun y ↦ φ (t, y)) 0 :=
        TauCeti.hasWeakFDerivOn_zero.congr_ae
          (ae_restrict_of_forall_mem U.isOpen.measurableSet fun y hy ↦ (hφ0 t htS y hy).symm)
      have hae := (ae_restrict_iff' U.isOpen.measurableSet).mp ((ht.mono le_top).ae_eq hzero)
      filter_upwards [htm, hae] with x hx hgx _ hxU
      rw [hx]
      have hgx' : innerSL ℝ (g (t, x)) = innerSL ℝ 0 := by
        simpa using hgx hxU
      exact innerSL_inj.mp hgx'
    · exact Eventually.of_forall fun _ h _ ↦ absurd h htS
  have hmeas_prop : MeasurableSet
      {z : ℝ × EuclideanSpace ℝ (Fin d) |
        z.1 ∈ S₀ → z.2 ∈ (U : Set (EuclideanSpace ℝ (Fin d))) → gm z = 0} := by
    have h1 : MeasurableSet {z : ℝ × EuclideanSpace ℝ (Fin d) | z.1 ∈ S₀} :=
      hS₀m.preimage measurable_fst
    have h2 : MeasurableSet {z : ℝ × EuclideanSpace ℝ (Fin d) |
        z.2 ∈ (U : Set (EuclideanSpace ℝ (Fin d)))} :=
      U.isOpen.measurableSet.preimage measurable_snd
    have h3 : MeasurableSet {z : ℝ × EuclideanSpace ℝ (Fin d) | gm z = 0} :=
      measurableSet_eq_fun hgm.stronglyMeasurable_mk.measurable measurable_const
    have hset : {z : ℝ × EuclideanSpace ℝ (Fin d) |
        z.1 ∈ S₀ → z.2 ∈ (U : Set (EuclideanSpace ℝ (Fin d))) → gm z = 0} =
        ({z : ℝ × EuclideanSpace ℝ (Fin d) | z.1 ∈ S₀})ᶜ ∪
          (({z : ℝ × EuclideanSpace ℝ (Fin d) | z.2 ∈ (U : Set (EuclideanSpace ℝ (Fin d)))})ᶜ ∪
            {z : ℝ × EuclideanSpace ℝ (Fin d) | gm z = 0}) := by
      ext z
      simp [imp_iff_not_or]
    rw [hset]
    exact h1.compl.union (h2.compl.union h3)
  have hgm_zero : ∀ᵐ z ∂volume.restrict (Set.Ioi 0 ×ˢ Set.univ),
      z.1 ∈ S₀ → z.2 ∈ (U : Set (EuclideanSpace ℝ (Fin d))) → gm z = 0 :=
    ae_prod_restrict_of_ae_slice hmeas_prop
      (by simpa [Measure.restrict_univ] using hslice_zero)
  filter_upwards [hgm_zero, hgm.ae_eq_mk] with z hz hzeq htS hxU
  rw [hzeq]
  exact hz htS hxU

/-- On `(0, ∞) ∩ (T, ∞)`, an admissible test function on `(0, T)` vanishes everywhere. -/
theorem IsAdmissibleTestFun.eq_zero_of_gt {d : ℕ} {p : ℝ≥0∞} {T : ℝ}
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsAdmissibleTestFun d p T φ)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : T < t) (x : EuclideanSpace ℝ (Fin d)) :
    φ (t, x) = 0 := by
  obtain ⟨R, _, hbd⟩ := hφ.eq_zero_of_notMem_closedBall
  by_contra hne
  exact absurd (hbd t ht0 x hne).1 (not_le_of_gt htT)

/-- On `((0, ∞) ∩ (T, ∞)) × ℝᵈ`, the spatial weak gradient of an admissible test function on
`(0, T)` vanishes almost everywhere. -/
theorem IsAdmissibleTestFun.halfSpaceWeakGrad_ae_eq_zero_of_gt {d : ℕ} {p : ℝ≥0∞} {T : ℝ}
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsAdmissibleTestFun d p T φ) :
    ∀ᵐ z ∂volume.restrict (Set.Ioi 0 ×ˢ Set.univ), T < z.1 → halfSpaceWeakGrad φ z = 0 := by
  have hzero : ∀ t ∈ Set.Ioi 0 ∩ Set.Ioi T, ∀ x ∈ ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))), φ (t, x) = 0 :=
    fun t ht x _ ↦ hφ.eq_zero_of_gt ht.1.le ht.2 x
  have hae := halfSpaceWeakGrad_ae_eq_zero_of_eq_zero_on hφ.hasHalfSpaceWeakGrad
    hφ.halfSpaceWeakGrad_aestronglyMeasurable (measurableSet_Ioi.inter measurableSet_Ioi) hzero
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ), hae] with
    z hz0 hz hT
  exact hz ⟨hz0.1, hT⟩ trivial

/-- Outside a compact ball `closedBall 0 R`, an admissible test function vanishes on `[0, ∞)` and
its spatial weak gradient vanishes almost everywhere. -/
theorem IsAdmissibleTestFun.halfSpaceWeakGrad_ae_eq_zero_of_norm_gt {d : ℕ} {p : ℝ≥0∞} {T : ℝ}
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsAdmissibleTestFun d p T φ) :
    ∃ R > 0, (∀ t ≥ 0, ∀ x, R < ‖x‖ → φ (t, x) = 0) ∧
      (∀ᵐ z ∂volume.restrict (Set.Ioi 0 ×ˢ Set.univ),
        R < ‖z.2‖ → halfSpaceWeakGrad φ z = 0) := by
  obtain ⟨R, hR, hbd⟩ := hφ.eq_zero_of_notMem_closedBall
  refine ⟨R, hR, fun t ht x hx ↦ ?_, ?_⟩
  · by_contra hne
    exact absurd (hbd t ht x hne).2 (not_le_of_gt hx)
  · let U : Opens (EuclideanSpace ℝ (Fin d)) :=
      ⟨{x | R < ‖x‖}, isOpen_lt continuous_const continuous_norm⟩
    have hzero : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin d))), φ (t, x) = 0 :=
      fun t ht x hx ↦ by
        by_contra hne
        exact absurd (hbd t ht.le x hne).2 (not_le_of_gt hx)
    have hae := halfSpaceWeakGrad_ae_eq_zero_of_eq_zero_on hφ.hasHalfSpaceWeakGrad
      hφ.halfSpaceWeakGrad_aestronglyMeasurable measurableSet_Ioi hzero
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ), hae] with
      z hz0 hz hx
    exact hz hz0.1 hx

private theorem memLp_conj_exponent_of_gt_one {p : ℝ} (hp : 1 < p) :
    (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal (p / (p - 1))) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_inv_of_pos (div_pos hp0 hp1),
    ← ENNReal.ofReal_add (inv_nonneg.mpr hp0.le) (inv_nonneg.mpr (div_nonneg hp0.le hp1.le)),
    inv_one, show p⁻¹ + (p / (p - 1))⁻¹ = 1 by field_simp [hp0.ne', hp1.ne']; ring,
    ENNReal.ofReal_one]

private theorem integrableOn_slab_of_compact_support {d : ℕ} {T : ℝ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {R : ℝ} (hsupp : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), ‖z.2‖ > R → f z = 0)
    (hint : IntegrableOn f (Set.Ioo 0 T ×ˢ Metric.closedBall 0 R) volume) :
    IntegrableOn f (spaceTimeSlab d T) volume := by
  have heq : f =ᵐ[volume.restrict (spaceTimeSlab d T)]
      (Set.Ioo 0 T ×ˢ Metric.closedBall 0 R).indicator f := by
    filter_upwards [ae_restrict_mem (measurableSet_spaceTimeSlab d T), hsupp] with z hz hsz
    by_cases hzR : ‖z.2‖ ≤ R
    · have hmem : z ∈ Set.Ioo 0 T ×ˢ Metric.closedBall 0 R :=
        ⟨mem_spaceTimeSlab_iff.mp hz,
          Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hzR)⟩
      rw [Set.indicator_of_mem hmem]
    · have hnot : z ∉ Set.Ioo 0 T ×ˢ Metric.closedBall 0 R := fun h ↦
        hzR (by simpa [Metric.mem_closedBall, dist_zero_right] using h.2)
      rw [Set.indicator_of_notMem hnot, hsz (lt_of_not_ge hzR)]
  refine Integrable.congr ?_ heq.symm
  rw [integrable_indicator_iff (measurableSet_Ioo.prod measurableSet_closedBall)]
  exact hint.mono_measure Measure.restrict_le_self

/-- First-order term `∫_{Q_T} ∂_t u · φ` in (3.1) is integrable on `Q_T` for every
`u ∈ W^{1,2}(0, T; L^2_loc)` and admissible test function `φ`. -/
theorem integrableOn_slabWeakTimeDeriv_mul_testFun {d : ℕ} {p : ℝ≥0∞} {T : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemW12TimeL2Loc d T u)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsAdmissibleTestFun d p T φ) :
    IntegrableOn (fun z ↦ slabWeakTimeDeriv T u z * φ z) (spaceTimeSlab d T) volume := by
  obtain ⟨R, _, hφ0, _⟩ := hφ.halfSpaceWeakGrad_ae_eq_zero_of_norm_gt
  have hK_u : MemLp (slabWeakTimeDeriv T u) 2
      (volume.restrict (Set.Ioo 0 T ×ˢ Metric.closedBall 0 R)) :=
    hu.slabWeakTimeDeriv_memLp (isCompact_closedBall 0 R)
  have hK_φ : MemLp φ 2 (volume.restrict (Set.Ioo 0 T ×ˢ Metric.closedBall 0 R)) :=
    hφ.memLp_two.mono_measure (Measure.restrict_mono
      (Set.prod_mono Set.Ioo_subset_Ioi_self (Set.subset_univ _)) le_rfl)
  have hmul : IntegrableOn (fun z ↦ slabWeakTimeDeriv T u z * φ z)
      (Set.Ioo 0 T ×ˢ Metric.closedBall 0 R) volume := by
    have hi : Integrable (fun z ↦ φ z * slabWeakTimeDeriv T u z)
        (volume.restrict (Set.Ioo 0 T ×ˢ Metric.closedBall 0 R)) :=
      hK_φ.integrable_mul hK_u
    simpa [IntegrableOn, mul_comm] using hi
  have hsupp : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T),
      ‖z.2‖ > R → slabWeakTimeDeriv T u z * φ z = 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_spaceTimeSlab d T)] with z hz hx
    rw [mem_spaceTimeSlab_iff] at hz
    rw [hφ0 z.1 hz.1.le z.2 hx, mul_zero]
  exact integrableOn_slab_of_compact_support hsupp hmul

/-- Spatial flux term `∫_{Q_T} ⟨A(t, x, u, ∇u), ∇φ⟩` in (3.1) is integrable on `Q_T` under the
Carathéodory growth bound `|A(t, x, u, w)| ≤ c₂ |w|^{p-1}`. -/
theorem integrableOn_flux_inner_testFun {d : ℕ} {p c₁ c₂ : ℝ} (hp : 1 < p) {T : ℝ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    (hAc : IsCaratheodoryFlux d A) (hAg : IsCoerciveBoundedFlux d p c₁ c₂ A)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_nonneg : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), 0 ≤ u z)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (spaceTimeSlab d T)))
    (hu_w : MemLpTimeW1pLoc d (ENNReal.ofReal p) T u)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsAdmissibleTestFun d (ENNReal.ofReal p) T φ) :
    IntegrableOn (fun z ↦ inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T u z)) (halfSpaceWeakGrad φ z))
      (spaceTimeSlab d T) volume := by
  obtain ⟨R, _, _, hg0⟩ := hφ.halfSpaceWeakGrad_ae_eq_zero_of_norm_gt
  have hμ_sub : volume.restrict (spaceTimeSlab d T) ≪ volume.restrict (Set.Ioi 0 ×ˢ Set.univ) :=
    Measure.restrict_mono (Set.prod_mono Set.Ioo_subset_Ioi_self Set.Subset.rfl) le_rfl
      |>.absolutelyContinuous
  have hAm_slab : AEStronglyMeasurable (fun z ↦ A z.1 z.2 (u z) (slabWeakGrad T u z))
      (volume.restrict (spaceTimeSlab d T)) :=
    hAc.aestronglyMeasurable_comp hμ_sub hu_meas hu_w.slabWeakGrad_aestronglyMeasurable hu_nonneg
  have hconj := memLp_conj_exponent_of_gt_one hp
  let p' : ℝ := p / (p - 1)
  have hp'0 : 0 < p' := div_pos (by linarith) (by linarith)
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hK_grad : MemLp (slabWeakGrad T u) (ENNReal.ofReal p)
      (volume.restrict (Set.Ioo 0 T ×ˢ Metric.closedBall 0 R)) :=
    hu_w.slabWeakGrad_memLp (isCompact_closedBall 0 R)
  have hAm_K : AEStronglyMeasurable (fun z ↦ A z.1 z.2 (u z) (slabWeakGrad T u z))
      (volume.restrict (Set.Ioo 0 T ×ˢ Metric.closedBall 0 R)) :=
    hAm_slab.mono_measure (Measure.restrict_mono
      (Set.prod_mono Set.Subset.rfl (Set.subset_univ _)) le_rfl)
  have hK_A : MemLp (fun z ↦ A z.1 z.2 (u z) (slabWeakGrad T u z)) (ENNReal.ofReal p')
      (volume.restrict (Set.Ioo 0 T ×ˢ Metric.closedBall 0 R)) := by
    have hp'_ne : ENNReal.ofReal p' ≠ 0 := (ENNReal.ofReal_pos.mpr hp'0).ne'
    have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith : 0 < p)).ne'
    have hsn : eLpNorm (fun z ↦ A z.1 z.2 (u z) (slabWeakGrad T u z)) (ENNReal.ofReal p')
        (volume.restrict (Set.Ioo 0 T ×ˢ Metric.closedBall 0 R)) ≤
        ENNReal.ofReal c₂ * (eLpNorm (slabWeakGrad T u) (ENNReal.ofReal p)
          (volume.restrict (Set.Ioo 0 T ×ˢ Metric.closedBall 0 R))) ^ (p - 1) := by
      have hbd : ∀ᵐ z ∂volume.restrict (Set.Ioo 0 T ×ˢ Metric.closedBall 0 R),
          ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ ≤ c₂ * ‖slabWeakGrad T u z‖ ^ (p - 1) := by
        have hmem_K : ∀ᵐ z : ℝ × EuclideanSpace ℝ (Fin d)
            ∂volume.restrict (Set.Ioo 0 T ×ˢ Metric.closedBall 0 R),
            z ∈ Set.Ioo 0 T ×ˢ Metric.closedBall 0 R :=
          ae_restrict_mem (measurableSet_Ioo.prod measurableSet_closedBall)
        have hnon_K : ∀ᵐ z ∂volume.restrict (Set.Ioo 0 T ×ˢ Metric.closedBall 0 R), 0 ≤ u z :=
          ae_mono (Measure.restrict_mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ _)) le_rfl)
            hu_nonneg
        filter_upwards [hmem_K, hnon_K] with z hz hu0z
        exact (hAg.2.2 z.1 z.2 (u z) (slabWeakGrad T u z) hz.1.1 hu0z).2
      rw [eLpNorm_eq_eLpNorm' hp'_ne ENNReal.ofReal_ne_top hAm_K, eLpNorm'_eq_lintegral_eNorm,
        eLpNorm_eq_eLpNorm' hp_ne ENNReal.ofReal_ne_top hK_grad.aestronglyMeasurable,
        eLpNorm'_eq_lintegral_eNorm]
      simp only [ENNReal.toReal_ofReal hp'0.le, ENNReal.toReal_ofReal (by linarith : 0 ≤ p)]
      have hc₂0 : 0 < c₂ := hAg.2.1
      have hle_enorm : ∀ᵐ z ∂volume.restrict (Set.Ioo 0 T ×ˢ Metric.closedBall 0 R),
          ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ₑ ^ p' ≤
            ENNReal.ofReal (c₂ ^ p') * ‖slabWeakGrad T u z‖ₑ ^ p := by
        filter_upwards [hbd] with z hz
        rw [← ofReal_norm (A z.1 z.2 (u z) (slabWeakGrad T u z)),
          ← ofReal_norm (slabWeakGrad T u z),
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp'0.le,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith : 0 ≤ p),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hc₂0.le _)]
        apply ENNReal.ofReal_le_ofReal
        calc ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ ^ p'
            ≤ (c₂ * ‖slabWeakGrad T u z‖ ^ (p - 1)) ^ p' :=
              Real.rpow_le_rpow (norm_nonneg _) hz hp'0.le
          _ = c₂ ^ p' * (‖slabWeakGrad T u z‖ ^ (p - 1)) ^ p' :=
              Real.mul_rpow hc₂0.le (Real.rpow_nonneg (norm_nonneg _) _)
          _ = c₂ ^ p' * ‖slabWeakGrad T u z‖ ^ p := by
              rw [← Real.rpow_mul (norm_nonneg _), show (p - 1) * p' = p from by
                dsimp [p']; field_simp [hp1.ne']]
      calc (∫⁻ z in Set.Ioo 0 T ×ˢ Metric.closedBall 0 R,
              ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ₑ ^ p') ^ (1 / p')
          ≤ (∫⁻ z in Set.Ioo 0 T ×ˢ Metric.closedBall 0 R,
              ENNReal.ofReal (c₂ ^ p') * ‖slabWeakGrad T u z‖ₑ ^ p) ^ (1 / p') := by
            exact ENNReal.rpow_le_rpow (lintegral_mono_ae hle_enorm) (one_div_nonneg.mpr hp'0.le)
        _ = (ENNReal.ofReal (c₂ ^ p') * ∫⁻ z in Set.Ioo 0 T ×ˢ Metric.closedBall 0 R,
              ‖slabWeakGrad T u z‖ₑ ^ p) ^ (1 / p') := by
            rw [lintegral_const_mul'' _ ((hK_grad.aestronglyMeasurable.eNorm).pow_const p)]
        _ = ENNReal.ofReal c₂ * (∫⁻ z in Set.Ioo 0 T ×ˢ Metric.closedBall 0 R,
              ‖slabWeakGrad T u z‖ₑ ^ p) ^ (1 / p') := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp'0.le),
              ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hc₂0.le p')
                (one_div_nonneg.mpr hp'0.le),
              ← Real.rpow_mul hc₂0.le, mul_one_div_cancel hp'0.ne', Real.rpow_one]
        _ = ENNReal.ofReal c₂ * ((∫⁻ z in Set.Ioo 0 T ×ˢ Metric.closedBall 0 R,
              ‖slabWeakGrad T u z‖ₑ ^ p) ^ (1 / p)) ^ (p - 1) := by
            rw [← ENNReal.rpow_mul, show (1 / p) * (p - 1) = 1 / p' from by
              dsimp [p']; field_simp [hp1.ne', (by linarith : p ≠ 0)]]
    exact hsn.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hp1.le hK_grad.eLpNorm_ne_top))
  have hK_φ : MemLp (halfSpaceWeakGrad φ) (ENNReal.ofReal p)
      (volume.restrict (Set.Ioo 0 T ×ˢ Metric.closedBall 0 R)) :=
    hφ.halfSpaceWeakGrad_memLp_p.mono_measure (Measure.restrict_mono
      (Set.prod_mono Set.Ioo_subset_Ioi_self (Set.subset_univ _)) le_rfl)
  have hmul : IntegrableOn
      (fun z ↦ inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T u z)) (halfSpaceWeakGrad φ z))
      (Set.Ioo 0 T ×ˢ Metric.closedBall 0 R) volume := by
    have hsm : AEStronglyMeasurable
        (fun z ↦ inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T u z)) (halfSpaceWeakGrad φ z))
        (volume.restrict (Set.Ioo 0 T ×ˢ Metric.closedBall 0 R)) :=
      hAm_K.inner hK_φ.aestronglyMeasurable
    have h1 : MemLp (fun z ↦ inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T u z)) (halfSpaceWeakGrad φ z))
        1 (volume.restrict (Set.Ioo 0 T ×ˢ Metric.closedBall 0 R)) := by
      have he : eLpNorm
          (fun z ↦ inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T u z)) (halfSpaceWeakGrad φ z)) 1
          (volume.restrict (Set.Ioo 0 T ×ˢ Metric.closedBall 0 R)) ≤
          eLpNorm (fun z ↦ ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ * ‖halfSpaceWeakGrad φ z‖) 1
            (volume.restrict (Set.Ioo 0 T ×ˢ Metric.closedBall 0 R)) :=
        eLpNorm_mono_ae hsm (Eventually.of_forall fun z ↦ by
          simpa [Real.norm_eq_abs] using abs_real_inner_le_norm _ _)
      have hmul_lp : eLpNorm
          (fun z ↦ ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ * ‖halfSpaceWeakGrad φ z‖) 1
          (volume.restrict (Set.Ioo 0 T ×ˢ Metric.closedBall 0 R)) ≤
          eLpNorm (fun z ↦ ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖) (ENNReal.ofReal p')
            (volume.restrict (Set.Ioo 0 T ×ˢ Metric.closedBall 0 R)) *
          eLpNorm (fun z ↦ ‖halfSpaceWeakGrad φ z‖) (ENNReal.ofReal p)
            (volume.restrict (Set.Ioo 0 T ×ˢ Metric.closedBall 0 R)) := by
        have ht : ENNReal.HolderTriple (ENNReal.ofReal p') (ENNReal.ofReal p) 1 := hconj.symm
        exact eLpNorm_smul_le_mul_eLpNorm hK_A.aestronglyMeasurable.norm
          hK_φ.aestronglyMeasurable.norm
      exact he.trans_lt (hmul_lp.trans_lt (ENNReal.mul_lt_top
        (by simpa using hK_A.norm.eLpNorm_lt_top)
        (by simpa using hK_φ.norm.eLpNorm_lt_top)))
    exact memLp_one_iff_integrable.mp h1
  have hsupp : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), ‖z.2‖ > R →
      inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T u z)) (halfSpaceWeakGrad φ z) = 0 := by
    filter_upwards [ae_mono (Measure.restrict_mono
      (Set.prod_mono Set.Ioo_subset_Ioi_self Set.Subset.rfl) le_rfl) hg0] with z hz hx
    rw [hz hx, inner_zero_right]
  exact integrableOn_slab_of_compact_support hsupp hmul

/-- Memory term `∫_{Q_T} I_{0^+}^{1-γ}(u^q) · φ` in (3.1) is integrable on `Q_T` for
`γ < 1`, `q > 0`, `u ∈ L^{2q}_{loc}(Q_T)`, and admissible test `φ`. -/
theorem integrableOn_riemannLiouvilleIntegral_rpow_mul_testFun {d : ℕ} {p : ℝ≥0∞}
    {q γ T : ℝ} (hγ1 : γ < 1) (hq : 0 < q)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_q : MemLocalSpaceTimeLp d (ENNReal.ofReal (2 * q)) T u)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsAdmissibleTestFun d p T φ) :
    IntegrableOn
      (fun z ↦ MeasureTheory.riemannLiouvilleIntegral (1 - γ) 0 (fun s ↦ u (s, z.2) ^ q) z.1 *
        φ z)
      (spaceTimeSlab d T) volume := by
  obtain ⟨R, _, hφ0, _⟩ := hφ.halfSpaceWeakGrad_ae_eq_zero_of_norm_gt
  rcases le_or_gt T 0 with hT0 | hT0
  · have hemp : spaceTimeSlab d T = ∅ := by
      ext ⟨t, x⟩
      simp only [mem_spaceTimeSlab_iff, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun ht0 htT ↦ absurd (ht0.trans htT) (not_lt.mpr hT0)
    simp [hemp]
  let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  have hK : IsCompact K := isCompact_closedBall 0 R
  have hKm : MeasurableSet K := measurableSet_closedBall
  have hu_memLp : MemLp u (ENNReal.ofReal (2 * q)) (volume.restrict (Set.Ioo 0 T ×ˢ K)) :=
    hu_q K hK
  have h2q0 : 0 < 2 * q := by linarith
  have hfin_Ioo : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) := ⟨by simp⟩
  have hfin_K : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hu2q_int : IntegrableOn (fun z ↦ ‖u z‖ ^ (2 * q)) (Set.Ioo 0 T ×ˢ K) volume := by
    have h := memLp_one_iff_integrable.mp (hu_memLp.norm_rpow (ENNReal.ofReal_pos.mpr h2q0).ne'
      ENNReal.ofReal_ne_top)
    simpa [IntegrableOn, ENNReal.toReal_ofReal (by linarith : 0 ≤ q)] using h
  have h_uq2 : MemLp (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ u z ^ q) 2
      (volume.restrict (Set.Ioo 0 T ×ˢ K)) := by
    have hm_uq : AEStronglyMeasurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ u z ^ q)
        (volume.restrict (Set.Ioo 0 T ×ˢ K)) :=
      (hu_memLp.aestronglyMeasurable.aemeasurable.pow_const q).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq hm_uq).mpr ?_
    refine hu2q_int.mono' (hm_uq.aemeasurable.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.rpow_two,
      show (u z ^ q) ^ (2 : ℝ) = |u z ^ q| ^ (2 : ℝ) from by
        rw [Real.rpow_two, Real.rpow_two, sq_abs]]
    calc |u z ^ q| ^ (2 : ℝ) ≤ (‖u z‖ ^ q) ^ (2 : ℝ) := by
          gcongr
          rw [Real.norm_eq_abs]
          exact Real.abs_rpow_le_abs_rpow (u z) q
      _ = ‖u z‖ ^ (2 * q) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_comm q 2]
  have h_uq_m : AEStronglyMeasurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ u z ^ q)
      (volume.restrict (Set.Ioo 0 T ×ˢ K)) := h_uq2.aestronglyMeasurable
  let f := h_uq_m.mk (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ u z ^ q)
  have hf_meas : Measurable f := h_uq_m.stronglyMeasurable_mk.measurable
  have hf_eq : (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ u z ^ q) =ᵐ[
      (volume.restrict (Set.Ioo 0 T)).prod (volume.restrict K)] f := by
    rw [Measure.prod_restrict]
    exact h_uq_m.ae_eq_mk
  have hf2 : ∫⁻ x in K, ∫⁻ s in Set.Ioo 0 T, ‖f (s, x)‖ₑ ^ (2 : ℝ) ∂volume ∂volume < ⊤ := by
    have hfin_int := h_uq2.eLpNorm_lt_top
    rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top h_uq_m,
      eLpNorm'_eq_lintegral_eNorm] at hfin_int
    simp only [ENNReal.toReal_ofNat] at hfin_int
    have hfin2 : (∫⁻ z in Set.Ioo 0 T ×ˢ K, ‖u z ^ q‖ₑ ^ (2 : ℝ)) < ⊤ := by
      have hlt := ENNReal.rpow_lt_top_of_nonneg (by positivity : (0 : ℝ) ≤ 2) hfin_int.ne
      rwa [← ENNReal.rpow_mul, mul_comm (1 / 2 : ℝ) 2, mul_one_div_cancel two_ne_zero,
        ENNReal.rpow_one] at hlt
    have hprod_eq : ∫⁻ z in Set.Ioo 0 T ×ˢ K, ‖f z‖ₑ ^ (2 : ℝ) =
        ∫⁻ x in K, ∫⁻ s in Set.Ioo 0 T, ‖f (s, x)‖ₑ ^ (2 : ℝ) ∂volume ∂volume := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict (Set.Ioo 0 T) K,
        lintegral_prod_symm _ (hf_meas.eNorm.pow_const 2).aemeasurable]
    rw [← hprod_eq]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfin2
    filter_upwards [h_uq_m.ae_eq_mk] with z hz
    dsimp [f]
    rw [← hz]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hG : 0 < Real.Gamma (1 - γ) := Real.Gamma_pos_of_pos h1γ
  let cG : ℝ := (Real.Gamma (1 - γ))⁻¹
  let k : ℝ → ℝ → ℝ≥0∞ := fun t s ↦ if s < t then ENNReal.ofReal ((t - s) ^ (-γ) * cG) else 0
  have hk_meas : Measurable (Function.uncurry k) := by
    refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ measurable_const
    exact ((((measurable_fst.sub measurable_snd).pow_const (-γ)).mul_const cG)).ennreal_ofReal
  have hrow : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ∫⁻ s, k t s ∂volume.restrict (Set.Ioo 0 T) ≤
      ENNReal.ofReal (T ^ (1 - γ) / ((1 - γ) * Real.Gamma (1 - γ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hrow_le : ∫⁻ s, k t s ∂volume.restrict (Set.Ioo 0 T) =
        ENNReal.ofReal (∫ s in Set.Ioo 0 t, (t - s) ^ (-γ) * cG) := by
      have h_int : IntegrableOn (fun s ↦ (t - s) ^ (-γ) * cG) (Set.Ioo 0 t) volume := by
        have h0 : IntervalIntegrable (fun y ↦ y ^ (-γ)) volume 0 (t - 0) :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -γ)
        have h1 : IntervalIntegrable (fun s ↦ (t - s) ^ (-γ)) volume 0 t := by
          simpa [sub_zero] using (h0.comp_sub_left t).symm
        exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mp h1).mul_const cG
      have hset : ∫⁻ s in Set.Ioo 0 T, k t s =
          ∫⁻ s in Set.Ioo 0 t, ENNReal.ofReal ((t - s) ^ (-γ) * cG) := by
        rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
        congr 1; ext s
        by_cases hst : s < t
        · by_cases hs0 : 0 < s
          · have hsT : s < T := hst.trans ht.2
            simp [Set.indicator, hs0, hsT, hst, k]
          · simp [Set.indicator, hs0, hst, k]
        · have hnot : ¬ (0 < s ∧ s < t) := fun h ↦ hst h.2
          by_cases hs0T : s ∈ Set.Ioo 0 T
          · simp [Set.indicator, hs0T, hst, k]
          · simp [Set.indicator, hs0T, hnot]
      rw [hset, ← ofReal_integral_eq_lintegral_ofReal h_int]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (inv_nonneg.mpr hG.le)
    rw [hrow_le]
    apply ENNReal.ofReal_le_ofReal
    have hval : (∫ s in Set.Ioo 0 t, (t - s) ^ (-γ) * cG) =
        t ^ (1 - γ) / ((1 - γ) * Real.Gamma (1 - γ)) := by
      rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht.1.le]
      have hsub : (∫ s in (0 : ℝ)..t, (t - s) ^ (-γ)) = t ^ (1 - γ) / (1 - γ) := by
        rw [intervalIntegral.integral_comp_sub_left (fun y ↦ y ^ (-γ)) t, sub_zero, sub_self,
          integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -γ)),
          Real.zero_rpow (by linarith : -γ + 1 ≠ 0), sub_zero,
          show -γ + 1 = 1 - γ by ring]
      rw [hsub]
      dsimp [cG]
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc, mul_comm (1 - γ)⁻¹]
    rw [hval]
    gcongr
    · exact ht.1.le
    · exact ht.2.le
  have hcol : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), ∫⁻ t, k t s ∂volume.restrict (Set.Ioo 0 T) ≤
      ENNReal.ofReal (T ^ (1 - γ) / ((1 - γ) * Real.Gamma (1 - γ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hcol_le : ∫⁻ t, k t s ∂volume.restrict (Set.Ioo 0 T) =
        ENNReal.ofReal (∫ t in Set.Ioo s T, (t - s) ^ (-γ) * cG) := by
      have h_int : IntegrableOn (fun t ↦ (t - s) ^ (-γ) * cG) (Set.Ioo s T) volume := by
        have h1 : IntervalIntegrable (fun y ↦ y ^ (-γ)) volume 0 (T - s) :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -γ)
        have h2 : IntervalIntegrable (fun t ↦ (t - s) ^ (-γ)) volume s T := by
          simpa using h1.comp_sub_right s
        exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2.le).mp h2).mul_const cG
      have hset : ∫⁻ t in Set.Ioo 0 T, k t s =
          ∫⁻ t in Set.Ioo s T, ENNReal.ofReal ((t - s) ^ (-γ) * cG) := by
        rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
        congr 1; ext t
        by_cases hst : s < t
        · by_cases htT : t < T
          · have ht0 : 0 < t := hs.1.trans hst
            simp [Set.indicator, ht0, htT, hst, k]
          · simp [Set.indicator, htT, hst, k]
        · have hnot : ¬ (s < t ∧ t < T) := fun h ↦ hst h.1
          by_cases ht0T : t ∈ Set.Ioo 0 T
          · simp [Set.indicator, ht0T, hst, k]
          · simp [Set.indicator, ht0T, hnot]
      rw [hset, ← ofReal_integral_eq_lintegral_ofReal h_int]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact mul_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.1).le _) (inv_nonneg.mpr hG.le)
    rw [hcol_le]
    apply ENNReal.ofReal_le_ofReal
    have hval : (∫ t in Set.Ioo s T, (t - s) ^ (-γ) * cG) =
        (T - s) ^ (1 - γ) / ((1 - γ) * Real.Gamma (1 - γ)) := by
      rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hs.2.le,
        intervalIntegral.integral_comp_sub_right (fun y ↦ y ^ (-γ)) s, sub_self,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -γ)),
        Real.zero_rpow (by linarith : -γ + 1 ≠ 0), sub_zero, show -γ + 1 = 1 - γ by ring]
      dsimp [cG]
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc, mul_comm (1 - γ)⁻¹]
    rw [hval]
    gcongr
    · exact sub_nonneg.mpr hs.2.le
    · exact sub_le_self T hs.1.le
  let C := ENNReal.ofReal (T ^ (1 - γ) / ((1 - γ) * Real.Gamma (1 - γ)))
  have hC : C < ⊤ := ENNReal.ofReal_lt_top
  have hschur : ∀ x, ∫⁻ t in Set.Ioo 0 T, (∫⁻ s in Set.Ioo 0 T, k t s * ‖f (s, x)‖ₑ) ^ (2 : ℝ) ≤
      C ^ (2 - 1 : ℝ) * C * ∫⁻ s in Set.Ioo 0 T, ‖f (s, x)‖ₑ ^ (2 : ℝ) :=
    fun x ↦ TauCeti.lintegral_rpow_lintegral_mul_le hk_meas.aemeasurable
      ((hf_meas.comp measurable_prodMk_right).eNorm.aemeasurable)
      (by norm_num) hrow hcol
  let I_f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    MeasureTheory.riemannLiouvilleIntegral (1 - γ) 0 (fun s ↦ f (s, z.2)) z.1
  have hIf_meas : AEStronglyMeasurable I_f (volume.restrict (Set.Ioo 0 T ×ˢ K)) := by
    let F : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ → ℝ := fun p ↦
      if p.2 < p.1.1 ∧ 0 < p.2 then ((p.1.1 - p.2) ^ (-γ) * cG) * f (p.2, p.1.2) else 0
    have hFm : Measurable F := by
      refine Measurable.ite
        ((measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst)).inter
          (measurableSet_lt measurable_const measurable_snd)) ?_ measurable_const
      exact (((((measurable_fst.comp measurable_fst).sub measurable_snd).pow_const
        (-γ)).mul_const cG)).mul
        (hf_meas.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    have hI_eq : ∀ z ∈ Set.Ioo 0 T ×ˢ K, I_f z = ∫ s in Set.Ioo 0 T, F (z, s) := by
      intro ⟨t, x⟩ ⟨ht, _⟩
      simp only [I_f, MeasureTheory.riemannLiouvilleIntegral_def, F, cG, smul_eq_mul]
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      congr 1; ext s
      by_cases hst : s < t
      · by_cases hs0 : 0 < s
        · have hsT : s < T := hst.trans ht.2
          simp [Set.indicator, hs0, hst, hsT, show 1 - γ - 1 = -γ by ring, div_eq_mul_inv,
            mul_assoc]
        · simp [Set.indicator, hs0, hst]
      · have hnot : ¬ (0 < s ∧ s < t) := fun h ↦ hst h.2
        by_cases hs0T : s ∈ Set.Ioo 0 T
        · simp [Set.indicator, hs0T, hst]
        · simp [Set.indicator, hs0T, hnot]
    have hsm : StronglyMeasurable
        (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ ∫ s in Set.Ioo 0 T, F (z, s)) :=
      hFm.stronglyMeasurable.integral_prod_right'
    exact hsm.aestronglyMeasurable.congr (ae_restrict_of_forall_mem
      (measurableSet_Ioo.prod hKm) fun z hz ↦ (hI_eq z hz).symm)
  have hIf_L2 : MemLp I_f 2 (volume.restrict (Set.Ioo 0 T ×ˢ K)) := by
    rw [MemLp, eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hIf_meas,
      eLpNorm'_eq_lintegral_eNorm]
    simp only [ENNReal.toReal_ofNat]
    have hIf_prod : AEMeasurable (fun z ↦ ‖I_f z‖ₑ ^ (2 : ℝ))
        ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict K)) := by
      rw [Measure.prod_restrict]
      exact hIf_meas.eNorm.pow_const (2 : ℝ)
    have hprod_le : ∫⁻ z in Set.Ioo 0 T ×ˢ K, ‖I_f z‖ₑ ^ (2 : ℝ) ≤
        ∫⁻ x in K, ∫⁻ t in Set.Ioo 0 T,
          (∫⁻ s in Set.Ioo 0 T, k t s * ‖f (s, x)‖ₑ) ^ (2 : ℝ) ∂volume ∂volume := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict (Set.Ioo 0 T) K,
        lintegral_prod_symm _ hIf_prod]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hKm] with x _
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hnorm : ‖I_f (t, x)‖ₑ ≤ ∫⁻ s in Set.Ioo 0 T, k t s * ‖f (s, x)‖ₑ := by
        simp only [I_f, MeasureTheory.riemannLiouvilleIntegral_def, smul_eq_mul]
        calc ‖∫ s in Set.Ioo 0 t, (t - s) ^ (1 - γ - 1) / Real.Gamma (1 - γ) * f (s, x)‖ₑ
            ≤ ∫⁻ s in Set.Ioo 0 t,
                ‖(t - s) ^ (-γ) / Real.Gamma (1 - γ) * f (s, x)‖ₑ := by
              simpa [show 1 - γ - 1 = -γ by ring] using
                eNorm_integral_le_lintegral_eNorm
                  (fun s ↦ (t - s) ^ (-γ) / Real.Gamma (1 - γ) * f (s, x))
          _ ≤ ∫⁻ s in Set.Ioo 0 T, k t s * ‖f (s, x)‖ₑ := by
              rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
              refine lintegral_mono fun s ↦ ?_
              by_cases hs : s ∈ Set.Ioo 0 t
              · have hsT : s ∈ Set.Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
                simp only [Set.indicator_of_mem hs, Set.indicator_of_mem hsT, k, hs.2, ↓reduceIte]
                rw [eNorm_mul, ← ofReal_norm, div_eq_mul_inv, Real.norm_of_nonneg (mul_nonneg
                  (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (inv_nonneg.mpr hG.le))]
              · simp [Set.indicator_of_notMem hs]
      exact ENNReal.rpow_le_rpow hnorm (by positivity)
    have hfinal : ∫⁻ x in K, ∫⁻ t in Set.Ioo 0 T,
          (∫⁻ s in Set.Ioo 0 T, k t s * ‖f (s, x)‖ₑ) ^ (2 : ℝ) ∂volume ∂volume ≤
        C ^ (2 - 1 : ℝ) * C *
          ∫⁻ x in K, ∫⁻ s in Set.Ioo 0 T, ‖f (s, x)‖ₑ ^ (2 : ℝ) ∂volume ∂volume := by
      rw [← lintegral_const_mul'' _
        ((hf_meas.eNorm.pow_const (2 : ℝ)).aemeasurable.lintegral_prod_left')]
      exact lintegral_mono fun x ↦ hschur x
    have hlt_top : C ^ (2 - 1 : ℝ) * C *
        ∫⁻ x in K, ∫⁻ s in Set.Ioo 0 T, ‖f (s, x)‖ₑ ^ (2 : ℝ) ∂volume ∂volume < ⊤ :=
      ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hC.ne) hC) hf2
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (hprod_le.trans_lt (hfinal.trans_lt hlt_top)).ne
  have hae_slice_eq : ∀ᵐ x ∂volume.restrict K, ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T),
      u (s, x) ^ q = f (s, x) := by
    have hswap : ∀ᵐ p ∂(volume.restrict K).prod (volume.restrict (Set.Ioo 0 T)),
        u (p.2, p.1) ^ q = f (p.2, p.1) :=
      (Measure.measurePreserving_swap (μ := volume.restrict K)
        (ν := volume.restrict (Set.Ioo 0 T))).quasiMeasurePreserving.ae hf_eq
    exact Measure.ae_ae_of_ae_prod hswap
  let N_x : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ¬ ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), u (s, x) ^ q = f (s, x)}
  have hNx_null : (volume.restrict K) N_x = 0 := ae_iff.mp hae_slice_eq
  obtain ⟨B_x, hNxB, _, hBx_null⟩ := exists_measurable_superset_of_null hNx_null
  have hprod_null : (volume.restrict (Set.Ioo 0 T ×ˢ K)) (Set.univ ×ˢ B_x) = 0 := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict (Set.Ioo 0 T) K, Measure.prod_prod,
      hBx_null, mul_zero]
  have hI_ae_eq : (fun z ↦ MeasureTheory.riemannLiouvilleIntegral (1 - γ) 0
      (fun s ↦ u (s, z.2) ^ q) z.1) =ᵐ[volume.restrict (Set.Ioo 0 T ×ˢ K)] I_f := by
    have hnot : ∀ᵐ z ∂volume.restrict (Set.Ioo 0 T ×ˢ K), z ∉ (Set.univ ×ˢ B_x) := by
      rw [ae_iff]
      convert hprod_null using 2
      ext z; simp
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hKm), hnot] with ⟨t, x⟩ ⟨ht, _⟩ hzx
    have hx_good : x ∉ N_x := fun hnx ↦ hzx ⟨trivial, hNxB hnx⟩
    have hx_ae : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), u (s, x) ^ q = f (s, x) := by
      simpa [N_x] using hx_good
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hsub_ae := (ae_restrict_iff' measurableSet_Ioo).mp
      (ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht.2.le) le_rfl) hx_ae)
    filter_upwards [hsub_ae] with s hs hs_mem
    change ((t - s) ^ (1 - γ - 1) / Real.Gamma (1 - γ)) • u (s, x) ^ q =
      ((t - s) ^ (1 - γ - 1) / Real.Gamma (1 - γ)) • f (s, x)
    rw [hs hs_mem]
  have h_I_L2 : MemLp
      (fun z ↦ MeasureTheory.riemannLiouvilleIntegral (1 - γ) 0 (fun s ↦ u (s, z.2) ^ q) z.1)
      2 (volume.restrict (Set.Ioo 0 T ×ˢ K)) :=
    hIf_L2.ae_eq hI_ae_eq.symm
  have h_φ_L2 : MemLp φ 2 (volume.restrict (Set.Ioo 0 T ×ˢ K)) :=
    hφ.memLp_two.mono_measure (Measure.restrict_mono
      (Set.prod_mono Set.Ioo_subset_Ioi_self (Set.subset_univ _)) le_rfl)
  have hmul : IntegrableOn
      (fun z ↦ MeasureTheory.riemannLiouvilleIntegral (1 - γ) 0 (fun s ↦ u (s, z.2) ^ q) z.1 *
        φ z)
      (Set.Ioo 0 T ×ˢ K) volume :=
    h_I_L2.integrable_mul h_φ_L2
  have hsupp : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), ‖z.2‖ > R →
      MeasureTheory.riemannLiouvilleIntegral (1 - γ) 0 (fun s ↦ u (s, z.2) ^ q) z.1 *
        φ z = 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_spaceTimeSlab d T)] with z hz hx
    rw [mem_spaceTimeSlab_iff] at hz
    rw [hφ0 z.1 hz.1.le z.2 hx, mul_zero]
  exact integrableOn_slab_of_compact_support hsupp hmul

/-- Restriction of a Carathéodory weak solution from `(0, T₂)` to `(0, T₁)` for `0 < T₁ ≤ T₂`. -/
theorem IsCaratheodoryWeakSolutionOn.mono {d : ℕ} {p q γ T₁ T₂ : ℝ}
    (hT : T₁ ≤ T₂)
    {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsCaratheodoryWeakSolutionOn d p q γ A T₂ u₀ u) :
    IsCaratheodoryWeakSolutionOn d p q γ A T₁ u₀ u := by
  refine ⟨hu.1.mono hT, hu.2.1.mono hT, hu.2.2.1.mono hT, hu.2.2.2.1.mono hT,
    ae_mono (Measure.restrict_mono (spaceTimeSlab_mono hT) le_rfl) hu.2.2.2.2.1,
    hu.2.2.2.2.2.1, fun φ hφ ↦ ?_⟩
  have heq := hu.2.2.2.2.2.2 φ (hφ.mono hT)
  have hdiff_null : volume (spaceTimeSlab d T₂ \ spaceTimeSlab d T₁ ∩
      {z : ℝ × EuclideanSpace ℝ (Fin d) | z.1 ≤ T₁}) = 0 := by
    have hsub : spaceTimeSlab d T₂ \ spaceTimeSlab d T₁ ∩
        {z : ℝ × EuclideanSpace ℝ (Fin d) | z.1 ≤ T₁} ⊆
        ({T₁} ×ˢ Set.univ : Set (ℝ × EuclideanSpace ℝ (Fin d))) := by
      rintro ⟨t, x⟩ ⟨⟨ht₂, ht₁⟩, hle⟩
      simp only [mem_spaceTimeSlab_iff, not_and, not_lt] at ht₂ ht₁
      exact ⟨le_antisymm hle (ht₁ ht₂.1), trivial⟩
    refine measure_mono_null hsub ?_
    change ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin d))))
      ({T₁} ×ˢ Set.univ) = 0
    rw [Measure.prod_prod]
    simp
  have hnull : ∀ᵐ z : ℝ × EuclideanSpace ℝ (Fin d),
      z ∉ spaceTimeSlab d T₂ \ spaceTimeSlab d T₁ ∩
        {z : ℝ × EuclideanSpace ℝ (Fin d) | z.1 ≤ T₁} := by
    rw [ae_iff]
    convert hdiff_null using 2
    ext z
    simp [mem_spaceTimeSlab_iff, and_assoc]
  have h1 : ∫ z in spaceTimeSlab d T₂,
        MeasureTheory.riemannLiouvilleIntegral (1 - γ) 0 (fun s ↦ u (s, z.2) ^ q) z.1 * φ z =
      ∫ z in spaceTimeSlab d T₁,
        MeasureTheory.riemannLiouvilleIntegral (1 - γ) 0 (fun s ↦ u (s, z.2) ^ q) z.1 * φ z := by
    rw [← integral_indicator (measurableSet_spaceTimeSlab d T₂),
      ← integral_indicator (measurableSet_spaceTimeSlab d T₁)]
    refine integral_congr_ae ?_
    filter_upwards [hnull] with ⟨t, x⟩ hz
    by_cases ht₁ : (t, x) ∈ spaceTimeSlab d T₁
    · have ht₂ : (t, x) ∈ spaceTimeSlab d T₂ := spaceTimeSlab_mono hT ht₁
      simp [ht₁, ht₂]
    · by_cases ht₂ : (t, x) ∈ spaceTimeSlab d T₂
      · have htT₁ : T₁ < t := by
          by_contra hle
          exact hz ⟨⟨ht₂, ht₁⟩, not_lt.mp hle⟩
        have hφ0 := hφ.eq_zero_of_gt (mem_spaceTimeSlab_iff.mp ht₂).1.le htT₁ x
        simp [ht₁, ht₂, hφ0]
      · simp [ht₁, ht₂]
  have hgrad := slabWeakGrad_mono_ae hT (hu.2.2.1.mono hT) hu.2.2.1
  have hgrad' : ∀ᵐ z : ℝ × EuclideanSpace ℝ (Fin d),
      z ∈ spaceTimeSlab d T₁ → slabWeakGrad T₁ u z = slabWeakGrad T₂ u z :=
    (ae_restrict_iff' (measurableSet_spaceTimeSlab d T₁)).mp hgrad
  have hφ_gt : ∀ᵐ z : ℝ × EuclideanSpace ℝ (Fin d),
      z ∈ Set.Ioi 0 ×ˢ Set.univ → T₁ < z.1 → halfSpaceWeakGrad φ z = 0 :=
    (ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)).mp
      hφ.halfSpaceWeakGrad_ae_eq_zero_of_gt
  have h2 : ∫ z in spaceTimeSlab d T₂,
        inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T₂ u z)) (halfSpaceWeakGrad φ z) =
      ∫ z in spaceTimeSlab d T₁,
        inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T₁ u z)) (halfSpaceWeakGrad φ z) := by
    rw [← integral_indicator (measurableSet_spaceTimeSlab d T₂),
      ← integral_indicator (measurableSet_spaceTimeSlab d T₁)]
    refine integral_congr_ae ?_
    filter_upwards [hnull, hgrad', hφ_gt] with ⟨t, x⟩ hz hgr hφg
    by_cases ht₁ : (t, x) ∈ spaceTimeSlab d T₁
    · have ht₂ : (t, x) ∈ spaceTimeSlab d T₂ := spaceTimeSlab_mono hT ht₁
      simp [ht₁, ht₂, hgr ht₁]
    · by_cases ht₂ : (t, x) ∈ spaceTimeSlab d T₂
      · have htT₁ : T₁ < t := by
          by_contra hle
          exact hz ⟨⟨ht₂, ht₁⟩, not_lt.mp hle⟩
        have ht_pos : (t, x) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ :=
          ⟨(mem_spaceTimeSlab_iff.mp ht₂).1, trivial⟩
        simp [ht₁, ht₂, hφg ht_pos htT₁]
      · simp [ht₁, ht₂]
  have hdt := slabWeakTimeDeriv_mono_ae hT (hu.2.2.2.1.mono hT) hu.2.2.2.1
  have hdt' : ∀ᵐ z : ℝ × EuclideanSpace ℝ (Fin d),
      z ∈ spaceTimeSlab d T₁ → slabWeakTimeDeriv T₁ u z = slabWeakTimeDeriv T₂ u z :=
    (ae_restrict_iff' (measurableSet_spaceTimeSlab d T₁)).mp hdt
  have h3 : ∫ z in spaceTimeSlab d T₂, slabWeakTimeDeriv T₂ u z * φ z =
      ∫ z in spaceTimeSlab d T₁, slabWeakTimeDeriv T₁ u z * φ z := by
    rw [← integral_indicator (measurableSet_spaceTimeSlab d T₂),
      ← integral_indicator (measurableSet_spaceTimeSlab d T₁)]
    refine integral_congr_ae ?_
    filter_upwards [hnull, hdt'] with ⟨t, x⟩ hz hdtz
    by_cases ht₁ : (t, x) ∈ spaceTimeSlab d T₁
    · have ht₂ : (t, x) ∈ spaceTimeSlab d T₂ := spaceTimeSlab_mono hT ht₁
      simp [ht₁, ht₂, hdtz ht₁]
    · by_cases ht₂ : (t, x) ∈ spaceTimeSlab d T₂
      · have htT₁ : T₁ < t := by
          by_contra hle
          exact hz ⟨⟨ht₂, ht₁⟩, not_lt.mp hle⟩
        have hφ0 := hφ.eq_zero_of_gt (mem_spaceTimeSlab_iff.mp ht₂).1.le htT₁ x
        simp [ht₁, ht₂, hφ0]
      · simp [ht₁, ht₂]
  rw [← h1, ← h2, ← h3]
  exact heq

/-- Restriction of a `p`-Laplacian weak solution from `(0, T₂)` to `(0, T₁)` for `T₁ ≤ T₂`. -/
theorem IsWeakSolutionOn.mono {d : ℕ} {p q γ T₁ T₂ : ℝ} (hT : T₁ ≤ T₂)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsWeakSolutionOn d p q γ T₂ u₀ u) :
    IsWeakSolutionOn d p q γ T₁ u₀ u :=
  IsCaratheodoryWeakSolutionOn.mono hT hu

end IntegrabilityAndSupport

end Papers.arxiv_2110_00729

end
