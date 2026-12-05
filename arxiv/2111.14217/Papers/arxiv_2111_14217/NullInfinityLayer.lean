module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anıl Zenginoğlu, "A Null Infinity Layer for
   Wave Scattering", arXiv:2111.14217, https://arxiv.org/abs/2111.14217, DOI:
   https://doi.org/10.1137/25m1760404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Null Infinity Layer: Annular Geometry, Interface Matching, and PML/PAL Comparison

This module formalizes Section 4 (including Figure 1's annular setup and Section 4.1's PML/PAL
comparison) of Anıl Zenginoğlu, "A Null Infinity Layer for Wave Scattering" (`arXiv:2111.14217`).

## Main declarations

* Annular geometry (`interiorAnnularDomain`, `interfaceSphere`, `nullInfinityLayerAnnulus`,
  `annularLayerSetup`): partitions `{x | x ∉ closure D ∧ ‖x‖ < S}` into the interior domain
  (`‖x‖ < R`) and outer null infinity layer (`R ≤ ‖x‖ < S`) of thickness `S - R > 0`.
* Layer conformal factor and coordinate map (`heavisideStep`, `nilOmega`, `nilMap`, `nilHeight`,
  `nilMetricFactor`): interior identity for `ρ < R`, bounds on `[R, S)`, strict monotonicity,
  smoothness on `(R, S)`, divergence at `S⁻`, bijection `[R, S) → [R, ∞)`, `C^n` interface
  matching at `ρ = R` (`g(R) = R`, `g'(R) = 1`, `g^(m)(R) = 0` for `2 ≤ m ≤ n`), and layer
  metric/boost identities on `(R, S)`.
* Section 4.1 wave comparison (`pmlCoord`, `pmlWave`, `palCompression`, `palRadius`, `palWave`,
  `nilWave`): exponential damping of `pmlWave`, infinite boundary damping and undamped limit of
  `palWave`, oscillation-free radiative recovery of `nilWave` with `h(ρ) = g(ρ) - ρ`, and the
  sign discrepancy on line 301 (`h(ρ) = g(ρ) - R` vs. printed `h(ρ) = g(ρ) + R`).

## Source correspondence

* `helmholtz.tex`, Sec. 4 (lines 254–284) and Fig. 1:
  annular domain decomposition, `\eqref{eq:layer}` (`nilOmega`, `nilMap`), interface matching at
  `ρ = R`, and height function `\eqref{eq:h}` with `K = 1`.
* `helmholtz.tex`, Sec. 4.1 (lines 286–304): `\eqref{eq:pml}` coordinate transformation and
  plane-wave comparison of `U_PML`, `U_PAL`, and `u_NIL`.

## Formalization Notes

* `helmholtz.tex`, line 301: the paper states that `h(ρ) = g(ρ) + R` recovers the undamped PAL
  solution `exp (i * k * R)`, whereas `exp (-i * k * (g(ρ) + R)) * exp (i * k * g(ρ))` equals
  `exp (-i * k * R)`. Using `h(ρ) = g(ρ) - R` instead yields `exp (i * k * R) = U_PAL|_{σ=0}`.
  Formalized in `nilWave_sub_interface`, `nilWave_add_interface`, and
  `erratum_nilWave_add_ne_palWave`.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_14217

open Filter Metric Set Topology
open scoped ContDiff

section AnnularGeometry

/-! ### Annular Null Infinity Layer Geometry -/

/-- Interior annular domain surrounding scatterer `D` inside interface radius `R`. -/
def interiorAnnularDomain {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | x ∉ closure D ∧ ‖x‖ < R}

/-- Spherical matching interface of radius `R` between interior and layer domains. -/
def interfaceSphere {d : ℕ} (R : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.sphere 0 R

/-- Annular null infinity layer between interface radius `R` and outer boundary `S`. -/
def nullInfinityLayerAnnulus {d : ℕ} (R S : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | R ≤ ‖x‖ ∧ ‖x‖ < S}

@[simp]
theorem mem_interiorAnnularDomain {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ interiorAnnularDomain D R ↔ x ∉ closure D ∧ ‖x‖ < R := Iff.rfl

@[simp]
theorem mem_interfaceSphere {d : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ interfaceSphere R ↔ ‖x‖ = R := by simp [interfaceSphere]

@[simp]
theorem mem_nullInfinityLayerAnnulus {d : ℕ} {R S : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ nullInfinityLayerAnnulus R S ↔ R ≤ ‖x‖ ∧ ‖x‖ < S := Iff.rfl

/-- The interior domain and outer null infinity layer are disjoint. -/
theorem interiorAnnularDomain_disjoint_nullInfinityLayerAnnulus {d : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin d))) (R S : ℝ) :
    Disjoint (interiorAnnularDomain D R) (nullInfinityLayerAnnulus R S) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ (not_le_of_gt hx₁.2) hx₂.1

/-- The interior domain is disjoint from the matching interface sphere. -/
theorem interiorAnnularDomain_disjoint_interfaceSphere {d : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ) :
    Disjoint (interiorAnnularDomain D R) (interfaceSphere R) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2.ne (mem_interfaceSphere.mp hx₂)

/-- When `R < S`, the matching interface sphere lies inside the null infinity layer annulus. -/
theorem interfaceSphere_subset_nullInfinityLayerAnnulus {d : ℕ} {R S : ℝ} (hRS : R < S) :
    interfaceSphere (d := d) R ⊆ nullInfinityLayerAnnulus R S := by
  intro x hx; rw [mem_interfaceSphere] at hx; exact ⟨hx.ge, hx.symm ▸ hRS⟩

/-- If `closure D ⊆ Metric.ball 0 R`, then the null infinity layer is disjoint from `closure D`. -/
theorem nullInfinityLayerAnnulus_disjoint_closure {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {R S : ℝ} (hD : closure D ⊆ Metric.ball 0 R) :
    Disjoint (nullInfinityLayerAnnulus R S) (closure D) := by
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  exact (not_le_of_gt (by simpa [Metric.mem_ball, dist_zero_right] using hD hx₂)) hx₁.1

/-- When `R < S` and `closure D ⊆ Metric.ball 0 R`, `{x | x ∉ closure D ∧ ‖x‖ < S}` is the union
of the interior annular domain and the null infinity layer annulus. -/
theorem interiorAnnularDomain_union_nullInfinityLayerAnnulus {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {R S : ℝ} (hRS : R < S)
    (hD : closure D ⊆ Metric.ball 0 R) :
    {x : EuclideanSpace ℝ (Fin d) | x ∉ closure D ∧ ‖x‖ < S} =
      interiorAnnularDomain D R ∪ nullInfinityLayerAnnulus R S := by
  ext x; constructor
  · rintro ⟨hxD, hxS⟩
    rcases lt_or_ge ‖x‖ R with hxR | hxR
    · exact Or.inl ⟨hxD, hxR⟩
    · exact Or.inr ⟨hxR, hxS⟩
  · rintro (⟨hxD, hxR⟩ | ⟨hxR, hxS⟩)
    · exact ⟨hxD, hxR.trans hRS⟩
    · refine ⟨fun hxD ↦ ?_, hxS⟩
      exact (not_le_of_gt (by simpa [Metric.mem_ball, dist_zero_right] using hD hxD)) hxR

/-- Positive-dimension annular setup: positive layer thickness `S - R`, nonempty interface and
layer annulus, disjointness, and decomposition of the truncated exterior domain. -/
theorem annularLayerSetup {d : ℕ} (hd : 0 < d) (D : Set (EuclideanSpace ℝ (Fin d)))
    {R S : ℝ} (hR : 0 < R) (hRS : R < S) (hD : closure D ⊆ Metric.ball 0 R) :
    0 < S - R ∧ (interfaceSphere (d := d) R).Nonempty ∧
      (nullInfinityLayerAnnulus (d := d) R S).Nonempty ∧
      Disjoint (interiorAnnularDomain D R) (nullInfinityLayerAnnulus R S) ∧
      {x : EuclideanSpace ℝ (Fin d) | x ∉ closure D ∧ ‖x‖ < S} =
        interiorAnnularDomain D R ∪ nullInfinityLayerAnnulus R S := by
  have hx0 : ‖R • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)‖ = R := by
    simp [norm_smul, Real.norm_of_nonneg hR.le]
  have hxInt : R • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) ∈ interfaceSphere (d := d) R :=
    mem_interfaceSphere.mpr hx0
  exact ⟨sub_pos.mpr hRS, ⟨_, hxInt⟩,
    ⟨_, interfaceSphere_subset_nullInfinityLayerAnnulus hRS hxInt⟩,
    interiorAnnularDomain_disjoint_nullInfinityLayerAnnulus D R S,
    interiorAnnularDomain_union_nullInfinityLayerAnnulus hRS hD⟩

end AnnularGeometry

section NullInfinityMap

/-! ### NIL Conformal Factor, Coordinate Mapping, and Interface Matching -/

/-- The Heaviside step function returning `1` for `0 ≤ x` and `0` for `x < 0`. -/
def heavisideStep (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else 0

@[simp]
theorem heavisideStep_of_nonneg {x : ℝ} (hx : 0 ≤ x) : heavisideStep x = 1 := by
  simp [heavisideStep, hx]

@[simp]
theorem heavisideStep_of_neg {x : ℝ} (hx : x < 0) : heavisideStep x = 0 := by
  simp [heavisideStep, not_le_of_gt hx]

/-- Conformal factor `Ω(ρ) = 1 - ((ρ - R) / (S - R))^n Θ(ρ - R)` of the null infinity layer. -/
def nilOmega (R S : ℝ) (n : ℕ) (ρ : ℝ) : ℝ :=
  1 - ((ρ - R) / (S - R)) ^ n * heavisideStep (ρ - R)

/-- Radial coordinate mapping `g(ρ) = R + (ρ - R) / Ω(ρ)` of the null infinity layer. -/
def nilMap (R S : ℝ) (n : ℕ) (ρ : ℝ) : ℝ :=
  R + (ρ - R) / nilOmega R S n ρ

/-- NIL height function `h(ρ) = g(ρ) - ρ` (`K = 1`). -/
def nilHeight (R S : ℝ) (n : ℕ) (ρ : ℝ) : ℝ :=
  nilMap R S n ρ - ρ

/-- NIL metric factor `G(ρ) = (dg/dρ)⁻¹`. -/
def nilMetricFactor (R S : ℝ) (n : ℕ) (ρ : ℝ) : ℝ :=
  (deriv (nilMap R S n) ρ)⁻¹

theorem nilOmega_def (R S : ℝ) (n : ℕ) (ρ : ℝ) :
    nilOmega R S n ρ = 1 - ((ρ - R) / (S - R)) ^ n * heavisideStep (ρ - R) := by rfl

theorem nilMap_def (R S : ℝ) (n : ℕ) (ρ : ℝ) :
    nilMap R S n ρ = R + (ρ - R) / nilOmega R S n ρ := by rfl

theorem nilHeight_def (R S : ℝ) (n : ℕ) (ρ : ℝ) :
    nilHeight R S n ρ = nilMap R S n ρ - ρ := by rfl

theorem nilOmega_of_lt {R S : ℝ} {n : ℕ} {ρ : ℝ} (hρ : ρ < R) : nilOmega R S n ρ = 1 := by
  simp [nilOmega, sub_neg.mpr hρ]

theorem nilMap_of_lt {R S : ℝ} {n : ℕ} {ρ : ℝ} (hρ : ρ < R) : nilMap R S n ρ = ρ := by
  simp [nilMap, nilOmega_of_lt hρ]

theorem nilOmega_of_ge {R S : ℝ} {n : ℕ} {ρ : ℝ} (hρ : R ≤ ρ) :
    nilOmega R S n ρ = 1 - ((ρ - R) / (S - R)) ^ n := by
  simp [nilOmega, sub_nonneg.mpr hρ]

theorem nilOmega_at_interface (R S : ℝ) {n : ℕ} (hn : 1 ≤ n) : nilOmega R S n R = 1 := by
  rw [nilOmega_of_ge le_rfl]; simp [zero_pow (by lia : n ≠ 0)]

theorem nilMap_at_interface (R S : ℝ) {n : ℕ} (hn : 1 ≤ n) : nilMap R S n R = R := by
  simp [nilMap, nilOmega_at_interface R S hn]

theorem nilHeight_of_le {R S : ℝ} {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ : ρ ≤ R) :
    nilHeight R S n ρ = 0 := by
  rcases lt_or_eq_of_le hρ with hlt | hEq
  · simp [nilHeight, nilMap_of_lt hlt]
  · simp [nilHeight, hEq, nilMap_at_interface R S hn]

theorem nilOmega_pos {R S : ℝ} (hRS : R < S) {n : ℕ} (hn : 1 ≤ n)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ico R S) : 0 < nilOmega R S n ρ := by
  rw [nilOmega_of_ge hρ.1, sub_pos]
  have hSR : 0 < S - R := sub_pos.mpr hRS
  exact pow_lt_one₀ (div_nonneg (sub_nonneg.mpr hρ.1) hSR.le)
    ((div_lt_one hSR).mpr (sub_lt_sub_right hρ.2 R)) (by lia)

theorem nilOmega_le_one {R S : ℝ} (hRS : R < S) (n : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Ico R S) :
    nilOmega R S n ρ ≤ 1 := by
  rw [nilOmega_of_ge hρ.1, sub_le_self_iff]
  exact pow_nonneg (div_nonneg (sub_nonneg.mpr hρ.1) (sub_pos.mpr hRS).le) n

theorem nilOmega_lt_one {R S : ℝ} (hRS : R < S) (n : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo R S) :
    nilOmega R S n ρ < 1 := by
  rw [nilOmega_of_ge hρ.1.le, sub_lt_self_iff]
  exact pow_pos (div_pos (sub_pos.mpr hρ.1) (sub_pos.mpr hRS)) n

theorem le_nilMap {R S : ℝ} (hRS : R < S) {n : ℕ} (hn : 1 ≤ n)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ico R S) : R ≤ nilMap R S n ρ := by
  rw [nilMap, le_add_iff_nonneg_right]
  exact div_nonneg (sub_nonneg.mpr hρ.1) (nilOmega_pos hRS hn hρ).le

/-- The coordinate mapping `nilMap` is strictly increasing on `[R, S)`. -/
theorem strictMonoOn_nilMap {R S : ℝ} (hRS : R < S) {n : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (nilMap R S n) (Set.Ico R S) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ h₁₂
  have hSR : 0 < S - R := sub_pos.mpr hRS
  have hω₁ : 0 < nilOmega R S n ρ₁ := nilOmega_pos hRS hn hρ₁
  have hω₂ : 0 < nilOmega R S n ρ₂ := nilOmega_pos hRS hn hρ₂
  have hpow : ((ρ₁ - R) / (S - R)) ^ n < ((ρ₂ - R) / (S - R)) ^ n :=
    pow_lt_pow_left₀ (div_lt_div_of_pos_right (sub_lt_sub_right h₁₂ R) hSR)
      (div_nonneg (sub_nonneg.mpr hρ₁.1) hSR.le) (by lia)
  have hω₁₂ : nilOmega R S n ρ₂ < nilOmega R S n ρ₁ := by
    rw [nilOmega_of_ge hρ₁.1, nilOmega_of_ge hρ₂.1]; exact sub_lt_sub_left hpow 1
  have hnum : (ρ₁ - R) * nilOmega R S n ρ₂ < (ρ₂ - R) * nilOmega R S n ρ₁ :=
    (mul_le_mul_of_nonneg_left hω₁₂.le (sub_nonneg.mpr hρ₁.1)).trans_lt
      (mul_lt_mul_of_pos_right (sub_lt_sub_right h₁₂ R) hω₁)
  rw [nilMap, nilMap, add_lt_add_iff_left, div_lt_div_iff₀ hω₁ hω₂]; exact hnum

private lemma nilMap_eq_smooth_on_Ico {R S : ℝ} {n : ℕ} {ρ : ℝ} (hρ : R ≤ ρ) :
    nilMap R S n ρ = R + (ρ - R) / (1 - ((ρ - R) / (S - R)) ^ n) := by
  rw [nilMap, nilOmega_of_ge hρ]

/-- On `(R, S)`, `nilMap` is real-analytic (`C^⊤`). -/
theorem contDiffOn_nilMap_Ioo {R S : ℝ} (hRS : R < S) {n : ℕ} (hn : 1 ≤ n) :
    ContDiffOn ℝ ⊤ (nilMap R S n) (Set.Ioo R S) := by
  have hbase : ContDiffOn ℝ ⊤
      (fun ρ ↦ R + (ρ - R) / (1 - ((ρ - R) / (S - R)) ^ n)) (Set.Ioo R S) :=
    contDiffOn_const.add ((contDiffOn_id.sub contDiffOn_const).div
      (contDiffOn_const.sub (((contDiffOn_id.sub contDiffOn_const).div_const _).pow n))
      fun ρ hρ ↦ by
        rw [← nilOmega_of_ge hρ.1.le]; exact (nilOmega_pos hRS hn ⟨hρ.1.le, hρ.2⟩).ne')
  exact hbase.congr fun ρ hρ ↦ nilMap_eq_smooth_on_Ico hρ.1.le

/-- As `ρ → S⁻`, `nilMap` diverges to `+∞`, mapping the outer boundary to null infinity. -/
theorem tendsto_nilMap_atTop {R S : ℝ} (hRS : R < S) {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto (nilMap R S n) (nhdsWithin S (Set.Iio S)) Filter.atTop := by
  have hIoo : Set.Ioo R S ∈ nhdsWithin S (Set.Iio S) :=
    inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hRS)) self_mem_nhdsWithin
  have hω_lim : (1 : ℝ) - ((S - R) / (S - R)) ^ n = 0 := by
    rw [div_self (sub_ne_zero.mpr hRS.ne'), one_pow, sub_self]
  have hω_gt : Filter.Tendsto (fun ρ ↦ 1 - ((ρ - R) / (S - R)) ^ n)
      (nhdsWithin S (Set.Iio S)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hω_lim ▸
      (by fun_prop : ContinuousAt (fun ρ ↦ 1 - ((ρ - R) / (S - R)) ^ n) S).tendsto.mono_left
        nhdsWithin_le_nhds) ?_
    filter_upwards [hIoo] with ρ hρ
    rw [← nilOmega_of_ge hρ.1.le]; exact nilOmega_pos hRS hn ⟨hρ.1.le, hρ.2⟩
  have hnum : Filter.Tendsto (fun ρ ↦ ρ - R) (nhdsWithin S (Set.Iio S)) (𝓝 (S - R)) :=
    ((continuousAt_id.sub continuousAt_const).tendsto).mono_left nhdsWithin_le_nhds
  have hadd : Filter.Tendsto (fun ρ ↦ R + (ρ - R) / (1 - ((ρ - R) / (S - R)) ^ n))
      (nhdsWithin S (Set.Iio S)) Filter.atTop := by
    simpa [div_eq_inv_mul] using
      tendsto_const_nhds.add_atTop (hω_gt.inv_tendsto_nhdsGT_zero.atTop_mul_pos (sub_pos.mpr hRS)
        hnum)
  exact hadd.congr' (by
    filter_upwards [hIoo] with ρ hρ; exact (nilMap_eq_smooth_on_Ico hρ.1.le).symm)

/-- The coordinate mapping `nilMap` gives a bijection from `[R, S)` onto `[R, ∞)`. -/
theorem bijOn_nilMap {R S : ℝ} (hRS : R < S) {n : ℕ} (hn : 1 ≤ n) :
    Set.BijOn (nilMap R S n) (Set.Ico R S) (Set.Ici R) := by
  refine ⟨fun ρ hρ ↦ le_nilMap hRS hn hρ, (strictMonoOn_nilMap hRS hn).injOn, fun y hy ↦ ?_⟩
  rcases eq_or_lt_of_le hy with rfl | hRy
  · exact ⟨R, ⟨le_rfl, hRS⟩, nilMap_at_interface R S hn⟩
  · have hIoo : Set.Ioo R S ∈ nhdsWithin S (Set.Iio S) :=
      inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hRS)) self_mem_nhdsWithin
    have hbig : ∀ᶠ ρ in nhdsWithin S (Set.Iio S), y < nilMap R S n ρ :=
      (tendsto_nilMap_atTop hRS hn).eventually_gt_atTop y
    have hne : (nhdsWithin S (Set.Iio S)).NeBot := nhdsWithin_Iio_neBot le_rfl
    obtain ⟨b, hbIoo, hby⟩ := (Filter.Eventually.and hIoo hbig).exists
    have hcont : ContinuousOn (nilMap R S n) (Set.Icc R b) := by
      have hcont' : ContinuousOn (fun ρ ↦ R + (ρ - R) / (1 - ((ρ - R) / (S - R)) ^ n))
          (Set.Icc R b) :=
        continuousOn_const.add ((continuousOn_id.sub continuousOn_const).div
          (continuousOn_const.sub (((continuousOn_id.sub continuousOn_const).div_const _).pow n))
          fun x hx ↦ by rw [← nilOmega_of_ge hx.1]; exact (nilOmega_pos hRS hn
            ⟨hx.1, hx.2.trans_lt hbIoo.2⟩).ne')
      exact hcont'.congr fun x hx ↦ nilMap_eq_smooth_on_Ico hx.1
    have hyIcc : y ∈ Set.Icc (nilMap R S n R) (nilMap R S n b) := by
      rw [nilMap_at_interface R S hn]; exact ⟨hRy.le, hby.le⟩
    obtain ⟨ρ, hρIcc, hρy⟩ := intermediate_value_Icc hbIoo.1.le hcont hyIcc
    exact ⟨ρ, ⟨hρIcc.1, hρIcc.2.trans_lt hbIoo.2⟩, hρy⟩

private lemma piecewise_pow_contDiffOn_and_iteratedDeriv (R δ : ℝ) (hδ : 0 < δ) :
    ∀ k : ℕ, ∀ (m : ℕ) (ψ f : ℝ → ℝ),
      k + 1 ≤ m → ContDiffOn ℝ ∞ ψ (Metric.ball R δ) →
      (∀ x ∈ Metric.ball R δ, f x = if x ≤ R then 0 else (x - R) ^ m * ψ x) →
      ContDiffOn ℝ (k : ℕ∞ω) f (Metric.ball R δ) ∧ ∀ j ≤ k, iteratedDeriv j f R = 0 := by
  intro k
  induction k with
  | zero =>
    intro m ψ f hm hψ hf
    have hR : R ∈ Metric.ball R δ := mem_ball_self hδ
    have hfR : f R = 0 := by simp [hf R hR]
    have hmne : m ≠ 0 := by lia
    have hcont : ContinuousOn f (Metric.ball R δ) := by
      rw [isOpen_ball.continuousOn_iff]
      intro x hx
      rcases lt_trichotomy x R with hlt | hxR | hgt
      · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) x).congr ?_
        filter_upwards [IsOpen.mem_nhds (isOpen_ball.inter isOpen_Iio) ⟨hx, hlt⟩] with y hy
        simp [hf y hy.1, hy.2.le]
      · rw [hxR]
        have hleft : ContinuousWithinAt f (Set.Iic R) R :=
          (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq (by
            filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hR),
              self_mem_nhdsWithin] with y hy₁ hy₂
            simp [hf y hy₁, Set.mem_Iic.mp hy₂]) hfR
        have hright : ContinuousWithinAt f (Set.Ici R) R := by
          have hpow : ContinuousAt (fun y ↦ (y - R) ^ m * ψ y) R :=
            ((continuousAt_id.sub continuousAt_const).pow m).mul
              (hψ.continuousOn.continuousAt (isOpen_ball.mem_nhds hR))
          refine hpow.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [hfR, zero_pow hmne])
          filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hR),
            self_mem_nhdsWithin] with y hy₁ hy₂
          rcases eq_or_lt_of_le (Set.mem_Ici.mp hy₂) with hyR | hygt
          · simp [← hyR, hfR, zero_pow hmne]
          · simp [hf y hy₁, not_le_of_gt hygt]
        have hu := hleft.union hright
        rwa [Set.Iic_union_Ici, continuousWithinAt_univ] at hu
      · have hpow : ContinuousAt (fun y ↦ (y - R) ^ m * ψ y) x :=
          ((continuousAt_id.sub continuousAt_const).pow m).mul
            (hψ.continuousOn.continuousAt (isOpen_ball.mem_nhds hx))
        refine hpow.congr ?_
        filter_upwards [IsOpen.mem_nhds (isOpen_ball.inter isOpen_Ioi) ⟨hx, hgt⟩] with y hy
        simp [hf y hy.1, not_le_of_gt hy.2]
    refine ⟨by rw [Nat.cast_zero]; exact contDiffOn_zero.mpr hcont, fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := Nat.le_zero.mp hj; simp [hfR]
  | succ k ih =>
    intro m ψ f hm hψ hf
    have hR : R ∈ Metric.ball R δ := mem_ball_self hδ
    have hfR : f R = 0 := by simp [hf R hR]
    let ψ' : ℝ → ℝ := fun x ↦ (m : ℝ) * ψ x + (x - R) * deriv ψ x
    have hψ' : ContDiffOn ℝ ∞ ψ' (Metric.ball R δ) :=
      (contDiffOn_const.mul hψ).add
        ((contDiffOn_id.sub contDiffOn_const).mul (hψ.deriv_of_isOpen isOpen_ball (by simp)))
    have hderiv_all : ∀ x ∈ Metric.ball R δ,
        HasDerivAt f (if x ≤ R then 0 else (x - R) ^ (m - 1) * ψ' x) x := by
      intro x hx
      have hψ_diff : DifferentiableAt ℝ ψ x :=
        (hψ.differentiableOn (by simp) x hx).differentiableAt (isOpen_ball.mem_nhds hx)
      have hpow_deriv : HasDerivAt (fun y ↦ (y - R) ^ m * ψ y)
          ((m : ℝ) * (x - R) ^ (m - 1) * ψ x + (x - R) ^ m * deriv ψ x) x := by
        simpa using (((hasDerivAt_id' x).sub_const R).fun_pow m).fun_mul hψ_diff.hasDerivAt
      rcases lt_trichotomy x R with hlt | hxR | hgt
      · have hev : f =ᶠ[𝓝 x] 0 := by
          filter_upwards [IsOpen.mem_nhds (isOpen_ball.inter isOpen_Iio) ⟨hx, hlt⟩] with y hy
          simp [hf y hy.1, hy.2.le]
        simpa [hlt.le] using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
      · rw [hxR]
        have hleft : HasDerivWithinAt f 0 (Set.Iic R) R :=
          (hasDerivWithinAt_const R (Set.Iic R) (0 : ℝ)).congr_of_eventuallyEq (by
            filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hR),
              self_mem_nhdsWithin] with y hy₁ hy₂
            simp [hf y hy₁, Set.mem_Iic.mp hy₂]) hfR
        have hright : HasDerivWithinAt f 0 (Set.Ici R) R := by
          have hm1 : m - 1 ≠ 0 := by lia
          have hm0 : m ≠ 0 := by lia
          have hpow0 : HasDerivAt (fun y ↦ (y - R) ^ m * ψ y) 0 R := by
            have hψR : DifferentiableAt ℝ ψ R :=
              (hψ.differentiableOn (by simp) R hR).differentiableAt (isOpen_ball.mem_nhds hR)
            simpa [sub_self, zero_pow hm1, zero_pow hm0] using
              (((hasDerivAt_id' R).sub_const R).fun_pow m).fun_mul hψR.hasDerivAt
          refine hpow0.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [hfR, zero_pow hm0])
          filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hR),
            self_mem_nhdsWithin] with y hy₁ hy₂
          rcases eq_or_lt_of_le (Set.mem_Ici.mp hy₂) with hyR | hygt
          · simp [← hyR, hfR, zero_pow hm0]
          · simp [hf y hy₁, not_le_of_gt hygt]
        have hu := hleft.union hright
        rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu; simpa using hu
      · have hev : f =ᶠ[𝓝 x] fun y ↦ (y - R) ^ m * ψ y := by
          filter_upwards [IsOpen.mem_nhds (isOpen_ball.inter isOpen_Ioi) ⟨hx, hgt⟩] with y hy
          simp [hf y hy.1, not_le_of_gt hy.2]
        have hval : (m : ℝ) * (x - R) ^ (m - 1) * ψ x + (x - R) ^ m * deriv ψ x =
            (x - R) ^ (m - 1) * ψ' x := by
          have hpow_split : (x - R) ^ m = (x - R) ^ (m - 1) * (x - R) := by
            conv_lhs => rw [← Nat.sub_add_cancel (by lia : 1 ≤ m), pow_succ]
          rw [hpow_split]; simp only [ψ']; ring
        simp only [not_le_of_gt hgt, ↓reduceIte]
        exact (hpow_deriv.congr_of_eventuallyEq hev).congr_deriv hval
    have hih := ih (m - 1) ψ' (deriv f) (by lia) hψ' fun x hx ↦ (hderiv_all x hx).deriv
    have hcd : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) f (Metric.ball R δ) := by
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_ball]
      exact ⟨fun x hx ↦ (hderiv_all x hx).differentiableAt.differentiableWithinAt,
        fun h ↦ by simp at h, hih.1⟩
    refine ⟨hcd, fun j hj ↦ ?_⟩
    cases j with
    | zero => simp [hfR]
    | succ j => rw [iteratedDeriv_succ']; exact hih.2 j (Nat.le_of_succ_le_succ hj)

private lemma nilHeight_eq_piecewise_on_ball {R S : ℝ} (hRS : R < S) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ Metric.ball R (S - R)) :
    nilHeight R S n x =
      if x ≤ R then 0 else
        (x - R) ^ (n + 1) * ((S - R) ^ n * (1 - ((x - R) / (S - R)) ^ n))⁻¹ := by
  rcases le_or_gt x R with hxR | hxR
  · simp [nilHeight_of_le hn hxR, hxR]
  · have hSR : 0 < S - R := sub_pos.mpr hRS
    have hxS : x < S := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hxR)] at hx; linarith
    have hω : 0 < 1 - ((x - R) / (S - R)) ^ n := by
      rw [← nilOmega_of_ge hxR.le]; exact nilOmega_pos hRS hn ⟨hxR.le, hxS⟩
    simp only [not_le_of_gt hxR, ↓reduceIte, nilHeight, nilMap, nilOmega_of_ge hxR.le]
    let ωval : ℝ := 1 - ((x - R) / (S - R)) ^ n
    have hω_ne : ωval ≠ 0 := hω.ne'
    have h1 : R + (x - R) / ωval - x = (x - R) * (1 - ωval) / ωval := by
      field_simp [hω_ne]; ring
    change R + (x - R) / ωval - x = (x - R) ^ (n + 1) * ((S - R) ^ n * ωval)⁻¹
    rw [h1, show 1 - ωval = ((x - R) / (S - R)) ^ n from by simp [ωval], div_pow, pow_succ']
    field_simp [pow_ne_zero n hSR.ne']

private lemma nilHeight_smooth_and_iteratedDeriv {R S : ℝ} (hRS : R < S) {n : ℕ} (hn : 1 ≤ n) :
    ContDiffOn ℝ (n : ℕ∞ω) (nilHeight R S n) (Metric.ball R (S - R)) ∧
      ∀ j ≤ n, iteratedDeriv j (nilHeight R S n) R = 0 := by
  have hSR : 0 < S - R := sub_pos.mpr hRS
  let ψ : ℝ → ℝ := fun x ↦ ((S - R) ^ n * (1 - ((x - R) / (S - R)) ^ n))⁻¹
  have hψ : ContDiffOn ℝ ∞ ψ (Metric.ball R (S - R)) := by
    refine ((contDiffOn_const.mul (contDiffOn_const.sub
      (((contDiffOn_fun_id.sub contDiffOn_const).div_const _).pow n))).inv fun x hx ↦ ?_).of_le
      le_top
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have hdiv : |(x - R) / (S - R)| < 1 := by
      rw [abs_div, abs_of_pos hSR]; exact (div_lt_one hSR).mpr hx
    have hpow : |((x - R) / (S - R)) ^ n| < 1 := by
      rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hdiv (by lia)
    exact mul_ne_zero (pow_ne_zero n hSR.ne') (by linarith [(abs_lt.mp hpow).2])
  exact piecewise_pow_contDiffOn_and_iteratedDeriv R (S - R) hSR n (n + 1) ψ (nilHeight R S n)
    le_rfl hψ fun x hx ↦ nilHeight_eq_piecewise_on_ball hRS hn hx

/-- At the interface `ρ = R`, `nilMap` is `C^n` whenever `R < S` and `1 ≤ n`. -/
theorem contDiffAt_nilMap_interface {R S : ℝ} (hRS : R < S) {n : ℕ} (hn : 1 ≤ n) :
    ContDiffAt ℝ n (nilMap R S n) R := by
  have hh : ContDiffAt ℝ n (nilHeight R S n) R :=
    (nilHeight_smooth_and_iteratedDeriv hRS hn).1.contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_self (sub_pos.mpr hRS)))
  have heq : nilMap R S n = fun ρ ↦ ρ + nilHeight R S n ρ := by ext ρ; simp [nilHeight]
  rw [heq]; exact contDiffAt_id.add hh

/-- First-order matching at the interface: `dg/dρ(R) = 1` for `R < S` and `1 ≤ n`. -/
theorem hasDerivAt_nilMap_interface {R S : ℝ} (hRS : R < S) {n : ℕ} (hn : 1 ≤ n) :
    HasDerivAt (nilMap R S n) 1 R := by
  have hinfo := nilHeight_smooth_and_iteratedDeriv hRS hn
  have hh_cd : ContDiffAt ℝ 1 (nilHeight R S n) R :=
    (hinfo.1.of_le (Nat.cast_le.mpr hn)).contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_self (sub_pos.mpr hRS)))
  have hh_deriv : deriv (nilHeight R S n) R = 0 := by
    simpa [iteratedDeriv_one] using hinfo.2 1 hn
  have hh_has : HasDerivAt (nilHeight R S n) 0 R :=
    hh_deriv ▸ (hh_cd.differentiableAt one_ne_zero).hasDerivAt
  have heq : nilMap R S n = fun ρ ↦ ρ + nilHeight R S n ρ := by ext ρ; simp [nilHeight]
  rw [heq]; simpa using (hasDerivAt_id' R).fun_add hh_has

theorem deriv_nilMap_interface {R S : ℝ} (hRS : R < S) {n : ℕ} (hn : 1 ≤ n) :
    deriv (nilMap R S n) R = 1 :=
  (hasDerivAt_nilMap_interface hRS hn).deriv

/-- Higher-order interface matching: for `2 ≤ n` and every `2 ≤ m ≤ n`, the `m`-th derivative of
`nilMap` vanishes at `ρ = R`. -/
theorem iteratedDeriv_nilMap_interface {R S : ℝ} (hRS : R < S) {n m : ℕ}
    (hn : 2 ≤ n) (hm₂ : 2 ≤ m) (hmn : m ≤ n) :
    iteratedDeriv m (nilMap R S n) R = 0 := by
  have hinfo := nilHeight_smooth_and_iteratedDeriv hRS (by lia : 1 ≤ n)
  have hh_cd : ContDiffAt ℝ m (nilHeight R S n) R :=
    (hinfo.1.of_le (Nat.cast_le.mpr hmn)).contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_self (sub_pos.mpr hRS)))
  have heq : nilMap R S n = fun ρ ↦ ρ + nilHeight R S n ρ := by ext ρ; simp [nilHeight]
  rw [heq, iteratedDeriv_fun_add (f := fun ρ ↦ ρ) contDiffAt_id hh_cd, iteratedDeriv_fun_id,
    hinfo.2 m hmn]
  simp [show m ≠ 0 by lia, show m ≠ 1 by lia]

/-- Special case `m = n` of higher-order interface matching for `1 < n`. -/
theorem iteratedDeriv_nilMap_top_interface {R S : ℝ} (hRS : R < S) {n : ℕ} (hn : 1 < n) :
    iteratedDeriv n (nilMap R S n) R = 0 :=
  iteratedDeriv_nilMap_interface hRS hn hn le_rfl

/-- Derivative formula for `nilMap` on the open layer `(R, S)`. -/
theorem hasDerivAt_nilMap_of_mem_Ioo {R S : ℝ} (hRS : R < S) {n : ℕ} (hn : 1 ≤ n)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo R S) :
    HasDerivAt (nilMap R S n)
      ((1 + ((n : ℝ) - 1) * ((ρ - R) / (S - R)) ^ n) / nilOmega R S n ρ ^ 2) ρ := by
  have hω_pos : 0 < nilOmega R S n ρ := nilOmega_pos hRS hn ⟨hρ.1.le, hρ.2⟩
  let u : ℝ → ℝ := fun x ↦ (x - R) / (S - R)
  have hu : HasDerivAt u (S - R)⁻¹ ρ := by
    simpa [u, div_eq_mul_inv] using ((hasDerivAt_id' ρ).sub_const R).mul_const (S - R)⁻¹
  have hω : HasDerivAt (fun x ↦ 1 - u x ^ n)
      (-((n : ℝ) * u ρ ^ (n - 1) * (S - R)⁻¹)) ρ := by
    simpa using (hasDerivAt_const ρ (1 : ℝ)).fun_sub (hu.fun_pow n)
  have hω_val : 1 - u ρ ^ n = nilOmega R S n ρ := (nilOmega_of_ge hρ.1.le).symm
  have hadd := (hasDerivAt_const ρ R).fun_add
    (((hasDerivAt_id' ρ).sub_const R).fun_div hω (hω_val ▸ hω_pos.ne'))
  have heq : nilMap R S n =ᶠ[𝓝 ρ] fun x ↦ R + (x - R) / (1 - u x ^ n) := by
    filter_upwards [isOpen_Ioo.mem_nhds hρ] with x hx; exact nilMap_eq_smooth_on_Ico hx.1.le
  have hmul : (ρ - R) * ((n : ℝ) * u ρ ^ (n - 1) * (S - R)⁻¹) = (n : ℝ) * u ρ ^ n := by
    have hpow : u ρ * u ρ ^ (n - 1) = u ρ ^ n := by
      conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    calc (ρ - R) * ((n : ℝ) * u ρ ^ (n - 1) * (S - R)⁻¹)
        = (n : ℝ) * (u ρ * u ρ ^ (n - 1)) := by simp only [u, div_eq_mul_inv]; ring
      _ = (n : ℝ) * u ρ ^ n := by rw [hpow]
  have hd_eq : 0 + (1 * (1 - u ρ ^ n) - (ρ - R) * -((n : ℝ) * u ρ ^ (n - 1) * (S - R)⁻¹)) /
      (1 - u ρ ^ n) ^ 2 =
      (1 + ((n : ℝ) - 1) * ((ρ - R) / (S - R)) ^ n) / nilOmega R S n ρ ^ 2 := by
    rw [hω_val, zero_add, mul_neg, sub_neg_eq_add, one_mul, hmul, nilOmega_of_ge hρ.1.le]
    simp only [u]; ring
  exact (hadd.congr_of_eventuallyEq heq).congr_deriv hd_eq

/-- On the open layer `(R, S)`, `deriv (nilMap R S n) ρ > 1` (and in particular `> 0`). -/
theorem one_lt_deriv_nilMap_of_mem_Ioo {R S : ℝ} (hRS : R < S) {n : ℕ} (hn : 1 ≤ n)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo R S) : 1 < deriv (nilMap R S n) ρ := by
  rw [(hasDerivAt_nilMap_of_mem_Ioo hRS hn hρ).deriv]
  have hω_pos : 0 < nilOmega R S n ρ := nilOmega_pos hRS hn ⟨hρ.1.le, hρ.2⟩
  have hω_sq : nilOmega R S n ρ ^ 2 < 1 := by
    have hlt := nilOmega_lt_one hRS n hρ; nlinarith
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith
  have hpow : 0 ≤ ((ρ - R) / (S - R)) ^ n :=
    pow_nonneg (div_nonneg (sub_pos.mpr hρ.1).le (sub_pos.mpr hRS).le) n
  exact (one_lt_div (sq_pos_of_pos hω_pos)).mpr (hω_sq.trans_le (by nlinarith))

/-- Boost relation on `(R, S)` for general order `n ≥ 1`:
`G(ρ) * h'(ρ) = 1 - Ω(ρ)^2 / (1 + (n - 1) ((ρ - R) / (S - R))^n)`. -/
theorem nilMetricFactor_mul_deriv_nilHeight {R S : ℝ} (hRS : R < S) {n : ℕ} (hn : 1 ≤ n)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo R S) :
    nilMetricFactor R S n ρ * deriv (nilHeight R S n) ρ =
      1 - nilOmega R S n ρ ^ 2 / (1 + ((n : ℝ) - 1) * ((ρ - R) / (S - R)) ^ n) := by
  have hd_has := hasDerivAt_nilMap_of_mem_Ioo hRS hn hρ
  have hd_ne : deriv (nilMap R S n) ρ ≠ 0 :=
    (zero_lt_one.trans (one_lt_deriv_nilMap_of_mem_Ioo hRS hn hρ)).ne'
  have hh_deriv : deriv (nilHeight R S n) ρ = deriv (nilMap R S n) ρ - 1 :=
    (hd_has.differentiableAt.hasDerivAt.sub (hasDerivAt_id ρ)).deriv
  rw [nilMetricFactor, hh_deriv, mul_sub, inv_mul_cancel₀ hd_ne, mul_one, hd_has.deriv, inv_div]

/-- For `n = 1` (the PAL compression profile), `G(ρ) * h'(ρ) = 1 - Ω(ρ)^2` on `(R, S)`. -/
theorem nilMetricFactor_mul_deriv_nilHeight_one {R S : ℝ} (hRS : R < S)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo R S) :
    nilMetricFactor R S 1 ρ * deriv (nilHeight R S 1) ρ = 1 - nilOmega R S 1 ρ ^ 2 := by
  simpa using nilMetricFactor_mul_deriv_nilHeight hRS le_rfl hρ

/-- On `(R, S)`, the NIL boost `G(ρ) * h'(ρ)` lies strictly in `(0, 1)`. -/
theorem nilBoost_mem_Ioo {R S : ℝ} (hRS : R < S) {n : ℕ} (hn : 1 ≤ n)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo R S) :
    nilMetricFactor R S n ρ * deriv (nilHeight R S n) ρ ∈ Set.Ioo 0 1 := by
  have hd_gt : 1 < deriv (nilMap R S n) ρ := one_lt_deriv_nilMap_of_mem_Ioo hRS hn hρ
  have hh_deriv : deriv (nilHeight R S n) ρ = deriv (nilMap R S n) ρ - 1 :=
    ((hasDerivAt_nilMap_of_mem_Ioo hRS hn hρ).differentiableAt.hasDerivAt.sub
      (hasDerivAt_id ρ)).deriv
  rw [nilMetricFactor, hh_deriv, mul_sub, inv_mul_cancel₀ (zero_lt_one.trans hd_gt).ne', mul_one]
  exact ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ hd_gt),
    sub_lt_self 1 (inv_pos.mpr (zero_lt_one.trans hd_gt))⟩

/-- As `ρ → S⁻`, the NIL boost `G(ρ) * h'(ρ)` approaches the characteristic limit `1`. -/
theorem tendsto_nilBoost_one {R S : ℝ} (hRS : R < S) {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto (fun ρ ↦ nilMetricFactor R S n ρ * deriv (nilHeight R S n) ρ)
      (nhdsWithin S (Set.Iio S)) (nhds 1) := by
  have hIoo : Set.Ioo R S ∈ nhdsWithin S (Set.Iio S) :=
    inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hRS)) self_mem_nhdsWithin
  have hcont : ContinuousAt (fun ρ ↦ 1 - (1 - ((ρ - R) / (S - R)) ^ n) ^ 2 /
      (1 + ((n : ℝ) - 1) * ((ρ - R) / (S - R)) ^ n)) S := by
    refine ContinuousAt.sub continuousAt_const (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
    rw [div_self (sub_ne_zero.mpr hRS.ne'), one_pow, mul_one, add_sub_cancel]
    exact Nat.cast_ne_zero.mpr (by lia)
  have hval : (1 : ℝ) - (1 - ((S - R) / (S - R)) ^ n) ^ 2 /
      (1 + ((n : ℝ) - 1) * ((S - R) / (S - R)) ^ n) = 1 := by
    rw [div_self (sub_ne_zero.mpr hRS.ne'), one_pow, sub_self, sq, zero_mul, zero_div, sub_zero]
  refine (by simpa [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds :
      Filter.Tendsto (fun ρ ↦ 1 - (1 - ((ρ - R) / (S - R)) ^ n) ^ 2 /
        (1 + ((n : ℝ) - 1) * ((ρ - R) / (S - R)) ^ n))
        (nhdsWithin S (Set.Iio S)) (nhds 1)).congr' ?_
  filter_upwards [hIoo] with ρ hρ
  rw [nilMetricFactor_mul_deriv_nilHeight hRS hn hρ, nilOmega_of_ge hρ.1.le]

end NullInfinityMap

section PMLAndPALComparison

/-! ### Section 4.1: Relationship to PML and PAL -/

/-- The complex PML coordinate transformation `x(r) = r + i σ (r - R)`. -/
def pmlCoord (R σ r : ℝ) : ℂ :=
  (r : ℂ) + Complex.I * (σ : ℂ) * ((r - R : ℝ) : ℂ)

/-- The PML plane-wave solution `U_PML(r) = exp (i k x(r))`. -/
def pmlWave (k R σ r : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * pmlCoord R σ r)

/-- Explicit factored form `U_PML(r) = exp (i k r) * exp (-k σ (r - R))`. -/
theorem pmlWave_eq (k R σ r : ℝ) :
    pmlWave k R σ r =
      Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) *
        Complex.exp (-((k * σ * (r - R) : ℝ) : ℂ)) := by
  rw [pmlWave, pmlCoord, ← Complex.exp_add]
  congr 1
  calc Complex.I * (k : ℂ) * ((r : ℂ) + Complex.I * (σ : ℂ) * ((r - R : ℝ) : ℂ))
      = Complex.I * (k : ℂ) * (r : ℂ) +
          (Complex.I * Complex.I) * ((k : ℂ) * (σ : ℂ) * ((r - R : ℝ) : ℂ)) := by ring
    _ = Complex.I * (k : ℂ) * (r : ℂ) + -((k * σ * (r - R) : ℝ) : ℂ) := by
          rw [Complex.I_mul_I]; push_cast; ring

/-- Amplitude of the PML plane wave: `‖U_PML(r)‖ = exp (-k σ (r - R))`. -/
theorem norm_pmlWave (k R σ r : ℝ) :
    ‖pmlWave k R σ r‖ = Real.exp (-k * σ * (r - R)) := by
  rw [pmlWave_eq, norm_mul, Complex.norm_exp, Complex.norm_exp]
  simp [Complex.mul_re, mul_assoc]

/-- Inside the PML (`r > R`) with `k > 0` and `σ > 0`, the wave amplitude is strictly damped. -/
theorem norm_pmlWave_lt_one {k R σ r : ℝ} (hk : 0 < k) (hσ : 0 < σ) (hr : R < r) :
    ‖pmlWave k R σ r‖ < 1 := by
  rw [norm_pmlWave, Real.exp_lt_one_iff]
  have hpos : 0 < k * σ * (r - R) := mul_pos (mul_pos hk hσ) (sub_pos.mpr hr)
  linarith

/-- As `r → +∞`, the PML plane wave decays exponentially to `0` for `k > 0`, `σ > 0`. -/
theorem tendsto_norm_pmlWave_atTop {k σ : ℝ} (R : ℝ) (hk : 0 < k) (hσ : 0 < σ) :
    Filter.Tendsto (fun r ↦ ‖pmlWave k R σ r‖) Filter.atTop (nhds 0) := by
  simp_rw [norm_pmlWave]
  refine Real.tendsto_exp_atBot.comp ?_
  simpa [mul_assoc, sub_eq_add_neg] using Filter.Tendsto.const_mul_atTop_of_neg (r := -k * σ)
    (by rw [neg_mul]; exact neg_neg_of_pos (mul_pos hk hσ))
    (Filter.tendsto_id.atTop_add (tendsto_const_nhds (x := -R)))

/-- The PAL compression function `T(ρ) = (S - R)(ρ - R)/(S - ρ)`. -/
def palCompression (R S ρ : ℝ) : ℝ :=
  (S - R) * (ρ - R) / (S - ρ)

/-- The PAL radial coordinate mapping `r(ρ) = R + T(ρ)`. -/
def palRadius (R S ρ : ℝ) : ℝ :=
  R + palCompression R S ρ

/-- The rescaled PAL plane-wave solution `U_PAL(ρ) = exp (-i k T(ρ)) U_PML(r(ρ))`. -/
def palWave (k R S σ ρ : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (k : ℂ) * (palCompression R S ρ : ℂ)) *
    pmlWave k R σ (palRadius R S ρ)

/-- On `[R, S)`, `palCompression R S ρ` coincides with `(ρ - R) / nilOmega R S 1 ρ`. -/
theorem palCompression_eq_nil {R S ρ : ℝ} (hRS : R < S) (hρ : ρ ∈ Set.Ico R S) :
    palCompression R S ρ = (ρ - R) / nilOmega R S 1 ρ := by
  rw [palCompression, nilOmega_of_ge hρ.1, pow_one]
  field_simp [(sub_pos.mpr hRS).ne', (sub_pos.mpr hρ.2).ne']; ring

/-- On `[R, S)`, the PAL coordinate mapping agrees with `nilMap` of order `n = 1`. -/
theorem palRadius_eq_nilMap {R S ρ : ℝ} (hRS : R < S) (hρ : ρ ∈ Set.Ico R S) :
    palRadius R S ρ = nilMap R S 1 ρ := by
  rw [palRadius, nilMap, palCompression_eq_nil hRS hρ]

/-- Simplified form `U_PAL(ρ) = exp (i k R) * exp (-k σ T(ρ))`. -/
theorem palWave_eq (k R S σ ρ : ℝ) :
    palWave k R S σ ρ =
      Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
        Complex.exp (-((k * σ * palCompression R S ρ : ℝ) : ℂ)) := by
  simp only [palWave, pmlWave_eq, palRadius, ← Complex.exp_add]; congr 1; push_cast; ring

/-- Amplitude of the PAL plane wave: `‖U_PAL(ρ)‖ = exp (-k σ T(ρ))`. -/
theorem norm_palWave (k R S σ ρ : ℝ) :
    ‖palWave k R S σ ρ‖ = Real.exp (-k * σ * palCompression R S ρ) := by
  rw [palWave_eq, norm_mul, Complex.norm_exp, Complex.norm_exp]; simp [Complex.mul_re, mul_assoc]

/-- Infinite boundary damping of PAL: as `ρ → S⁻`, `‖U_PAL(ρ)‖ → 0` for `k > 0`, `σ > 0`. -/
theorem tendsto_norm_palWave_zero {k R S σ : ℝ} (hRS : R < S) (hk : 0 < k) (hσ : 0 < σ) :
    Filter.Tendsto (fun ρ ↦ ‖palWave k R S σ ρ‖) (nhdsWithin S (Set.Iio S)) (nhds 0) := by
  simp_rw [norm_palWave]
  have hSρ_gt : Filter.Tendsto (fun ρ ↦ S - ρ) (nhdsWithin S (Set.Iio S)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (by filter_upwards [self_mem_nhdsWithin] with ρ hρ; exact sub_pos.mpr hρ)
    simpa using (by fun_prop : ContinuousAt (fun ρ : ℝ ↦ S - ρ) S).tendsto.mono_left
      nhdsWithin_le_nhds
  have hnum : Filter.Tendsto (fun ρ ↦ (S - R) * (ρ - R))
      (nhdsWithin S (Set.Iio S)) (𝓝 ((S - R) * (S - R))) :=
    ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).tendsto).mono_left
      nhdsWithin_le_nhds
  have hT : Filter.Tendsto (palCompression R S) (nhdsWithin S (Set.Iio S)) Filter.atTop :=
    (hSρ_gt.inv_tendsto_nhdsGT_zero.atTop_mul_pos
      (mul_pos (sub_pos.mpr hRS) (sub_pos.mpr hRS)) hnum).congr
      fun ρ ↦ by simp [palCompression, div_eq_inv_mul]
  exact Real.tendsto_exp_atBot.comp (by
    simpa [mul_assoc] using Filter.Tendsto.const_mul_atTop_of_neg (r := -k * σ)
      (by rw [neg_mul]; exact neg_neg_of_pos (mul_pos hk hσ)) hT)

/-- In the undamped limit `σ = 0`, the PAL plane wave reduces to the constant `exp (i k R)`. -/
theorem palWave_undamped (k R S ρ : ℝ) :
    palWave k R S 0 ρ = Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) := by simp [palWave_eq]

/-- The NIL rescaled plane wave `u_NIL(ρ) = exp (-i k h(ρ)) * exp (i k g(ρ))`. -/
def nilWave (k : ℝ) (g h : ℝ → ℝ) (ρ : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (k : ℂ) * (h ρ : ℂ)) *
    Complex.exp (Complex.I * (k : ℂ) * (g ρ : ℂ))

/-- With height function `h(ρ) = g(ρ) - ρ`, the NIL rescaled wave simplifies to `exp (i k ρ)`. -/
theorem nilWave_sub_id (k : ℝ) (g : ℝ → ℝ) (ρ : ℝ) :
    nilWave k g (fun s ↦ g s - s) ρ = Complex.exp (Complex.I * (k : ℂ) * (ρ : ℂ)) := by
  rw [nilWave, ← Complex.exp_add]; congr 1; push_cast; ring

/-- Specializing `nilWave_sub_id` to `g = nilMap R S n` and `h = nilHeight R S n`. -/
theorem nilWave_nilMap_nilHeight (k R S : ℝ) (n : ℕ) (ρ : ℝ) :
    nilWave k (nilMap R S n) (nilHeight R S n) ρ =
      Complex.exp (Complex.I * (k : ℂ) * (ρ : ℂ)) :=
  nilWave_sub_id k (nilMap R S n) ρ

/-- Without artificial damping, the NIL wave maintains unit amplitude `1` across the layer. -/
theorem norm_nilWave_sub_id (k : ℝ) (g : ℝ → ℝ) (ρ : ℝ) :
    ‖nilWave k g (fun s ↦ g s - s) ρ‖ = 1 := by
  rw [nilWave_sub_id, Complex.norm_exp]; simp [Complex.mul_re]

/-- Direct access to the radiative field at null infinity: as `ρ → S⁻`, `u_NIL(ρ) → exp (i k S)`. -/
theorem tendsto_nilWave_sub_id (k S : ℝ) (g : ℝ → ℝ) :
    Filter.Tendsto (nilWave k g (fun s ↦ g s - s))
      (nhdsWithin S (Set.Iio S)) (nhds (Complex.exp (Complex.I * (k : ℂ) * (S : ℂ)))) := by
  rw [show nilWave k g (fun s ↦ g s - s) =
      fun ρ : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (ρ : ℂ)) from funext (nilWave_sub_id k g)]
  exact (by fun_prop : ContinuousAt (fun ρ : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (ρ : ℂ)))
    S).tendsto.mono_left nhdsWithin_le_nhds

/-- With the corrected height function `h(ρ) = g(ρ) - R`, the NIL wave recovers the undamped PAL
wave `exp (i k R)`. -/
theorem nilWave_sub_interface (k R S : ℝ) (g : ℝ → ℝ) (ρ : ℝ) :
    nilWave k g (fun s ↦ g s - R) ρ = palWave k R S 0 ρ := by
  rw [nilWave, ← Complex.exp_add, palWave_undamped]; congr 1; push_cast; ring

/-- With the paper's printed height function `h(ρ) = g(ρ) + R`, the NIL wave instead yields
`exp (-i k R)`. -/
theorem nilWave_add_interface (k R : ℝ) (g : ℝ → ℝ) (ρ : ℝ) :
    nilWave k g (fun s ↦ g s + R) ρ = Complex.exp (-Complex.I * (k : ℂ) * (R : ℂ)) := by
  rw [nilWave, ← Complex.exp_add]; congr 1; push_cast; ring

/-- At `k = 1` and `R = π / 2`, the height choice `h(ρ) = g(ρ) + R` gives `-i`, which differs from
the undamped PAL wave `palWave 1 (π / 2) S 0 ρ = i`. -/
theorem erratum_nilWave_add_ne_palWave (g : ℝ → ℝ) (S ρ : ℝ) :
    nilWave 1 g (fun s ↦ g s + Real.pi / 2) ρ ≠ palWave 1 (Real.pi / 2) S 0 ρ := by
  rw [nilWave_add_interface, palWave_undamped]
  have hpos : Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [show Complex.I * ((1 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) =
      (Real.pi : ℂ) / 2 * Complex.I from by push_cast; ring, Complex.exp_pi_div_two_mul_I]
  have hneg : Complex.exp (-Complex.I * ((1 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) =
      -Complex.I := by
    rw [show -Complex.I * ((1 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) =
      -((Real.pi : ℂ) / 2 * Complex.I) from by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [hpos, hneg]
  intro h; have him := congrArg Complex.im h; simp at him; norm_num at him

/-- Inside the null infinity layer `(π / 2, π)` with `g = nilMap (π / 2) π 1`, there exists `ρ`
where `nilWave 1 g (fun s ↦ g s + π / 2) ρ ≠ palWave 1 (π / 2) π 0 ρ`. -/
theorem erratum_nilWave_add_ne_palWave_nilMap :
    ∃ ρ ∈ Set.Ioo (Real.pi / 2) Real.pi,
      nilWave 1 (nilMap (Real.pi / 2) Real.pi 1)
        (fun s ↦ nilMap (Real.pi / 2) Real.pi 1 s + Real.pi / 2) ρ ≠
        palWave 1 (Real.pi / 2) Real.pi 0 ρ := by
  refine ⟨3 * Real.pi / 4, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
  exact erratum_nilWave_add_ne_palWave _ Real.pi (3 * Real.pi / 4)

end PMLAndPALComparison

end Papers.arxiv_2111_14217
