module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghui Zhang, Zhiqing Han, "Normalized
   ground states for Kirchhoff equations in R3 with a critical nonlinearity", arXiv:2103.07174,
   https://arxiv.org/abs/2103.07174, DOI: https://doi.org/10.1063/5.0067520. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07174.MountainPassGeometry

import PaperLib.Analysis.SobolevSymmetrization.PolyaSzego
import Papers.arxiv_2103_07174.VariationalCalculus
import TauCeti.Analysis.Sobolev.W1p.Density

/-!
# Pohozaev Infimum Characterization and Radial Symmetry Equality

Establishes $m(c) = \gamma_c = \gamma_{c,r} = m_r(c) > 0$ (Lemma 3.7) on
$H^1(\mathbb{R}^3)$ via compactly supported $C_c^\infty$ approximation and bounded-ball Schwarz
symmetrization (Pólya–Szegő inequality).

## Main declarations

* `pohozaevInfimum_pos`, `radialPohozaevInfimum_pos`: strict positivity $m(c), m_r(c) > 0$.
* `pohozaevInfimum_eq_mountainPassLevel`, `radialPohozaevInfimum_eq_radialMountainPassLevel`:
  $m(c) = \gamma_c$ and $m_r(c) = \gamma_{c,r}$.
* `radialPohozaevInfimum_eq_pohozaevInfimum`, `lemma_gammac_mc`: whole-space radial symmetry
  equality $m(c) = \gamma_c = \gamma_{c,r} = m_r(c) > 0$ (Lemma 3.7).

## Source correspondence

Corresponds to Section 3, Lemma 3.7.

## Formalization notes

* `main.tex:196` (Lemma 2.1): $V(c)$ omits $u \in S(c)$; repaired via `pohozaevManifold`.
-/

public section
noncomputable section
namespace Papers.arxiv_2103_07174
open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology
attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace
local instance instFactOneLeTwoSR : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance instFactOneLeSixSR : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
private lemma ae_eq_top_iff {F : Type*} {f g : R3 → F} :
    (f =ᵐ[(volume : Measure R3).restrict ((⊤ : Opens R3) : Set R3)] g) ↔ (f =ᵐ[volume] g) := by
  simp only [Opens.coe_top, Measure.restrict_univ]
section GroundStateAndSymmetry
private lemma bddBelow_energy_pohozaevManifold_pos {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c) :
    ∀ u ∈ pohozaevManifold a b p c, a * barrierK a b p c / 2 ≤ kirchhoffEnergy a b p u := by
  intro u hu; rw [mem_pohozaevManifold_iff] at hu
  have hgt : 2 * barrierK a b p c < gradNormSq u := by
    by_contra hle; linarith [((barrierK_spec ha hb hp14 hp6 hc).1 u hu.1 (not_lt.mp hle)).1, hu.2]
  have hE_ge := energy_sub_quarter_p_of_nonneg ha hp14 hu.2
    (gradNormSq_pos_of_mem_massSphereS hc hu.1)
  calc a * barrierK a b p c / 2 = (a / 4) * (2 * barrierK a b p c) := by ring
    _ ≤ (a / 4) * gradNormSq u := mul_le_mul_of_nonneg_left hgt.le (by positivity)
    _ ≤ kirchhoffEnergy a b p u := hE_ge
private lemma bddBelow_energy_pohozaevManifold {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c) :
    BddBelow (kirchhoffEnergy a b p '' pohozaevManifold a b p c) := by
  have hK := (barrierK_pos (b := b) (c := c) ha hp14).le
  refine ⟨0, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact (mul_nonneg (mul_nonneg ha.le hK) (by norm_num)).trans
    (bddBelow_energy_pohozaevManifold_pos ha hb hp14 hp6 hc u hu)
/-- Strict positivity of the Pohozaev infimum $m(c) > 0$. -/
theorem pohozaevInfimum_pos {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b) (hp14 : 14 / 3 ≤ p)
    (hp6 : p < 6) (hc : 0 < c) : 0 < pohozaevInfimum a b p c := by
  rw [pohozaevInfimum_def]; have hK_pos := barrierK_pos (b := b) (c := c) ha hp14
  refine lt_of_lt_of_le (by positivity : 0 < a * barrierK a b p c / 2)
    (le_csInf ((nonempty_pohozaevManifold ha hb hp14 hp6 hc).image _) ?_)
  rintro _ ⟨u, hu, rfl⟩; exact bddBelow_energy_pohozaevManifold_pos ha hb hp14 hp6 hc u hu
/-- Strict positivity of the radial Pohozaev infimum $m_r(c) > 0$. -/
theorem radialPohozaevInfimum_pos {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b) (hp14 : 14 / 3 ≤ p)
    (hp6 : p < 6) (hc : 0 < c) : 0 < radialPohozaevInfimum a b p c := by
  have hle : pohozaevInfimum a b p c ≤ radialPohozaevInfimum a b p c := by
    rw [pohozaevInfimum_def, radialPohozaevInfimum_def]
    exact csInf_le_csInf (bddBelow_energy_pohozaevManifold ha hb hp14 hp6 hc)
      ((nonempty_pohozaevManifold_inter_radial ha hb hp14 hp6 hc).image _)
      (image_mono inter_subset_left)
  exact (pohozaevInfimum_pos ha hb hp14 hp6 hc).trans_le hle
private lemma exists_mem_pohozaevManifold_on_path {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c)
    {h : C(Icc (0 : ℝ) 1, H1R3)} (hh : h ∈ mountainPassPaths a b p c (barrierK a b p c)) :
    ∃ t : Icc (0 : ℝ) 1, h t ∈ pohozaevManifold a b p c := by
  rw [mountainPassPaths_def] at hh
  let φ : Icc (0 : ℝ) 1 → ℝ := fun t ↦ kirchhoffP a b p (h t)
  have hcont : Continuous φ := (continuous_kirchhoffP (by linarith) hp6.le).comp h.continuous
  let t₀ : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let t₁ : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have hP0 : 0 < φ t₀ := ((barrierK_spec ha hb hp14 hp6 hc).2.1 _ hh.2.1).1
  have h1 := mem_sublevelSet_iff.mp hh.2.2
  have hP1 : φ t₁ < 0 := kirchhoffP_neg_of_kirchhoffEnergy_nonpos ha hb hp14 hp6 hc h1.1 h1.2
  obtain ⟨t, _, ht⟩ := isPreconnected_univ.intermediate_value (mem_univ t₁) (mem_univ t₀)
    hcont.continuousOn ⟨hP1.le, hP0.le⟩
  exact ⟨t, mem_pohozaevManifold_iff.mpr ⟨hh.1 t, ht⟩⟩
private lemma exists_fiberSegmentPath_max_le {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c) {u : H1R3}
    (hu : u ∈ pohozaevManifold a b p c) :
    ∃ h ∈ mountainPassPaths a b p c (barrierK a b p c),
      (∀ t : Icc (0 : ℝ) 1, TauCeti.IsRadialW1p u.1 → TauCeti.IsRadialW1p (h t).1) ∧
      sSup (range (fun t ↦ kirchhoffEnergy a b p (h t))) ≤ kirchhoffEnergy a b p u := by
  have hp0 : p ≠ 0 := by linarith
  have hu_sph : u ∈ massSphereS c := (mem_pohozaevManifold_iff.mp hu).1
  obtain ⟨s₀, s₁, hh, hs⟩ := fiberSegmentPath_mem ha hb hp14 hp6 hc (barrierK_pos ha hp14) hu_sph
  refine ⟨fiberSegmentPath s₀ s₁, hh, fun t hrad ↦ ?_, ?_⟩
  · obtain ⟨s, hrs⟩ := hs t; rw [hrs, fiberMap_isRadial_iff]; exact hrad
  · refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩; obtain ⟨s, hrs⟩ := hs t
    dsimp only; rw [hrs, ← fiberEnergyPhi_eq_kirchhoffEnergy_fiberMap a b hp0]
    have ht_zero := fiberMaxTime_eq ha hb hp14 hp6 hc hu_sph (s := 0)
      (by simpa only [fiberMap_zero_s] using hu)
    have h0 : fiberEnergyPhi a b p u 0 = kirchhoffEnergy a b p u := by
      rw [fiberEnergyPhi_eq_kirchhoffEnergy_fiberMap a b hp0, fiberMap_zero_s]
    have hle := fiberEnergyPhi_le_fiberMaxTime ha hb hp14 hp6 hc hu_sph s
    rwa [← ht_zero, h0] at hle
/-- Equality between the Pohozaev infimum and the mountain-pass level: $m(c) = \gamma_c$. -/
theorem pohozaevInfimum_eq_mountainPassLevel {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c) :
    pohozaevInfimum a b p c = mountainPassLevel a b p c (barrierK a b p c) := by
  have hp2 : 2 ≤ p := by linarith
  have hK_pos := barrierK_pos (b := b) (c := c) ha hp14
  refine le_antisymm ?_ ?_
  · rw [mountainPassLevel_def, pohozaevInfimum_def]
    refine le_csInf ((nonempty_mountainPassPaths ha hb hp14 hp6 hc hK_pos).image _) ?_
    rintro _ ⟨h, hh, rfl⟩
    obtain ⟨t, ht⟩ := exists_mem_pohozaevManifold_on_path ha hb hp14 hp6 hc hh
    exact (csInf_le (bddBelow_energy_pohozaevManifold ha hb hp14 hp6 hc) ⟨h t, ht, rfl⟩).trans
      (le_csSup (bddAbove_range_energy_path hp2 hp6.le h) ⟨t, rfl⟩)
  · rw [pohozaevInfimum_def, mountainPassLevel_def]
    refine le_csInf ((nonempty_pohozaevManifold ha hb hp14 hp6 hc).image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨h, hh, _, hsup⟩ := exists_fiberSegmentPath_max_le ha hb hp14 hp6 hc hu
    exact (csInf_le (bddBelow_mountainPassPaths hp2 hp6.le) ⟨h, hh, rfl⟩).trans hsup
/-- Equality between the radial Pohozaev infimum and the radial mountain-pass level:
$m_r(c) = \gamma_{c,r}$. -/
theorem radialPohozaevInfimum_eq_radialMountainPassLevel {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c) :
    radialPohozaevInfimum a b p c = radialMountainPassLevel a b p c (barrierK a b p c) := by
  have hp2 : 2 ≤ p := by linarith
  have hK_pos := barrierK_pos (b := b) (c := c) ha hp14
  refine le_antisymm ?_ ?_
  · rw [radialMountainPassLevel_def, radialPohozaevInfimum_def]
    refine le_csInf ((nonempty_radialMountainPassPaths ha hb hp14 hp6 hc hK_pos).image _) ?_
    rintro _ ⟨h, hh, rfl⟩; rw [radialMountainPassPaths_def] at hh
    obtain ⟨t, ht⟩ := exists_mem_pohozaevManifold_on_path ha hb hp14 hp6 hc hh.1
    have hbdd := (bddBelow_energy_pohozaevManifold ha hb hp14 hp6 hc).mono
      (image_mono (inter_subset_left (t := (radialSubmodule : Set H1R3))))
    exact (csInf_le hbdd ⟨h t, ⟨ht, SetLike.mem_coe.mpr (mem_radialSubmodule_iff.mpr (hh.2 t))⟩,
      rfl⟩).trans (le_csSup (bddAbove_range_energy_path hp2 hp6.le h) ⟨t, rfl⟩)
  · rw [radialPohozaevInfimum_def, radialMountainPassLevel_def]
    refine le_csInf ((nonempty_pohozaevManifold_inter_radial ha hb hp14 hp6 hc).image _) ?_
    rintro _ ⟨u, ⟨hu, hu_rad⟩, rfl⟩
    obtain ⟨h, hh, hrad, hsup⟩ := exists_fiberSegmentPath_max_le ha hb hp14 hp6 hc hu
    have hmem : h ∈ radialMountainPassPaths a b p c (barrierK a b p c) := by
      rw [radialMountainPassPaths_def]
      exact ⟨hh, fun t ↦ hrad t (mem_radialSubmodule_iff.mp (SetLike.mem_coe.mp hu_rad))⟩
    exact (csInf_le (bddBelow_radialMountainPassPaths hp2 hp6.le) ⟨h, hmem, rfl⟩).trans hsup
private lemma lpIntegral_extendByZeroL {Ω : Opens R3} (u : TauCeti.W1p0 volume Ω 2)
    {q : ℝ} (hq : 0 < q) :
    lpIntegral q (TauCeti.W1p0.extendByZeroL (Omega' := (⊤ : Opens R3)) le_top u) =
      ∫ x in (Ω : Set R3), |TauCeti.W1p.value u.1 x| ^ q := by
  have hind : (TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL (Omega' := (⊤ : Opens R3)) le_top u :
      TauCeti.W1p volume (⊤ : Opens R3) 2) : R3 → ℝ) =ᵐ[volume]
      (Ω : Set R3).indicator (TauCeti.W1p.value u.1 : R3 → ℝ) := by
    rw [TauCeti.W1p0.value_extendByZeroL]
    simpa only [Opens.coe_top, Measure.restrict_univ] using TauCeti.coeFn_extendByZeroLpₗᵢ ℝ
      Ω.isOpen.measurableSet.nullMeasurableSet (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) _
  rw [lpIntegral_def, ← integral_indicator Ω.isOpen.measurableSet]
  refine integral_congr_ae (hind.mono fun x hx ↦ ?_)
  dsimp only; rw [hx]
  by_cases hxΩ : x ∈ (Ω : Set R3)
  · rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ]
  · rw [indicator_of_notMem hxΩ, indicator_of_notMem hxΩ, abs_zero, Real.zero_rpow hq.ne']
private lemma exists_radial_symmetrization_ofTestFunction {p : ℝ} (hp0 : 0 < p)
    (phi : 𝓓((⊤ : Opens R3), ℝ)) :
    let u_phi : H1R3 := ⟨TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 phi,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩
    ∃ v : H1R3, TauCeti.IsRadialW1p v.1 ∧
      gradNormSq v ≤ gradNormSq u_phi ∧ l2NormSq v = l2NormSq u_phi ∧
      lpIntegral p v = lpIntegral p u_phi ∧ lpIntegral 6 v = lpIntegral 6 u_phi := by
  intro u_phi
  obtain ⟨R, hR⟩ := phi.hasCompactSupport.isBounded.subset_ball (0 : R3)
  have hR_sub : tsupport (phi : R3 → ℝ) ⊆ ball (0 : R3) (max R 1) :=
    hR.trans (ball_subset_ball (le_max_left R 1))
  let Ω : Opens R3 := ⟨ball (0 : R3) (max R 1), isOpen_ball⟩
  have hΩ : IsBounded (Ω : Set R3) := isBounded_ball
  let phiΩ : 𝓓(Ω, ℝ) := ⟨phi, phi.contDiff, phi.hasCompactSupport, hR_sub⟩
  let uΩ : TauCeti.W1p0 volume Ω 2 :=
    ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 2 phiΩ,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule phiΩ⟩
  have hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by decide
  let uStarΩ := TauCeti.W1p0.schwarzSymmetrization hΩ hp1 hp_top uΩ
  let v : H1R3 := TauCeti.W1p0.extendByZeroL (Omega' := (⊤ : Opens R3)) le_top uStarΩ
  let Ωs := TauCeti.symmetrizedBallOpens volume Ω
  have hv_rad : TauCeti.IsRadialW1p v.1 := by
    obtain ⟨g, _, _, hg_zero, huStar_ae⟩ :=
      TauCeti.W1p0.exists_radial_profile_schwarzSymmetrization hΩ hp1 hp_top uΩ
    have hball := TauCeti.symmetrizedBall_eq_ball_symmetrizedRadius volume hΩ.measure_lt_top.ne
    rw [← TauCeti.coe_symmetrizedBallOpens volume Ω] at huStar_ae
    have hv_ind : (TauCeti.W1p.value v.1 : R3 → ℝ) =ᵐ[volume]
        (Ωs : Set R3).indicator (TauCeti.W1p.value uStarΩ.1 : R3 → ℝ) := by
      dsimp only [v]; rw [TauCeti.W1p0.value_extendByZeroL]
      simpa only [Opens.coe_top, Measure.restrict_univ] using TauCeti.coeFn_extendByZeroLpₗᵢ ℝ
        Ωs.isOpen.measurableSet.nullMeasurableSet (SetLike.coe_subset_coe.mpr (le_top : Ωs ≤ ⊤)) _
    have hv_ae : (TauCeti.W1p.value v.1 : R3 → ℝ) =ᵐ[volume] fun x : R3 ↦ g ‖x‖ := by
      filter_upwards [hv_ind, (ae_restrict_iff' Ωs.isOpen.measurableSet).mp huStar_ae] with
        x hx1 hx2
      rw [hx1]
      by_cases hx : x ∈ (Ωs : Set R3)
      · rw [indicator_of_mem hx, hx2 hx]
      · rw [indicator_of_notMem hx]
        rw [TauCeti.coe_symmetrizedBallOpens, hball, mem_ball_zero_iff, not_lt] at hx
        exact (hg_zero ‖x‖ hx).symm
    rw [TauCeti.isRadialW1p_iff_value_ae]; intro Q
    filter_upwards [Q.measurePreserving.quasiMeasurePreserving.ae_eq_comp hv_ae, hv_ae] with
      x hqx hx
    simp only [Function.comp_apply, Q.norm_map] at hqx; exact hqx.trans hx.symm
  have hu_ext : TauCeti.W1p0.extendByZeroL (Omega' := (⊤ : Opens R3)) le_top uΩ = u_phi := by
    refine TauCeti.W1p0.ext_value (p := 2) (Lp.ext (ae_eq_top_iff.mpr ?_))
    have hv_ext : (TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL (Omega' := (⊤ : Opens R3))
          le_top uΩ : TauCeti.W1p volume (⊤ : Opens R3) 2) : R3 → ℝ) =ᵐ[volume]
        (Ω : Set R3).indicator (TauCeti.W1p.value uΩ.1 : R3 → ℝ) := by
      rw [TauCeti.W1p0.value_extendByZeroL]
      simpa only [Opens.coe_top, Measure.restrict_univ] using TauCeti.coeFn_extendByZeroLpₗᵢ ℝ
        Ω.isOpen.measurableSet.nullMeasurableSet (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) _
    filter_upwards [hv_ext, TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) phi,
      (ae_restrict_iff' Ω.isOpen.measurableSet).mp
        (TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) phiΩ)]
      with x h1 h2 h3
    rw [h1, h2]
    by_cases hx : x ∈ (Ω : Set R3)
    · rw [indicator_of_mem hx, h3 hx]; rfl
    · rw [indicator_of_notMem hx]
      exact (image_eq_zero_of_notMem_tsupport fun hc ↦ hx (hR_sub hc)).symm
  have hv_grad : gradNormSq v ≤ gradNormSq u_phi := by
    rw [gradNormSq_def, gradNormSq_def]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    dsimp only [v]
    rw [TauCeti.W1p0.norm_gradient_extendByZeroL, ← hu_ext,
      TauCeti.W1p0.norm_gradient_extendByZeroL]
    exact TauCeti.W1p0.norm_gradient_schwarzSymmetrization_le hΩ hp1 hp_top uΩ
  have hv_lp : ∀ q : ℝ, 0 < q → lpIntegral q v = lpIntegral q u_phi := fun q hq ↦ by
    have hs := TauCeti.W1p0.setIntegral_comp_abs_schwarzSymmetrization hΩ hp1 hp_top uΩ
      ((continuous_abs.rpow_const fun _ ↦ Or.inr hq.le).measurable)
    simp only [abs_abs] at hs
    rw [← TauCeti.coe_symmetrizedBallOpens volume Ω] at hs
    have hrhs : lpIntegral q u_phi = ∫ x in (Ω : Set R3), |TauCeti.W1p.value uΩ.1 x| ^ q := by
      rw [← hu_ext]; exact lpIntegral_extendByZeroL uΩ hq
    exact (lpIntegral_extendByZeroL uStarΩ hq).trans (hs.trans hrhs.symm)
  have hv_l2 : l2NormSq v = l2NormSq u_phi := by
    rw [l2NormSq_eq_lpIntegral_two, l2NormSq_eq_lpIntegral_two]
    exact hv_lp 2 zero_lt_two
  exact ⟨v, hv_rad, hv_grad, hv_l2, hv_lp p hp0, hv_lp 6 (by norm_num)⟩
private lemma fiberMaxTime_mem_Icc_of_bounds {a b p c G L E₀ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c) (hG : 0 < G) (hL : 0 < L) (hE₀ : 0 < E₀) :
    let B_hi := (a * (2 * G) + b * (2 * G) ^ 2) / ((1 / 2 : ℝ) * L)
    let C_lo := ((1 / 2 : ℝ) * E₀) / ((a / 2) * (2 * G) + (b / 4) * (2 * G) ^ 2)
    let M := max ((1 / 2 : ℝ) * |Real.log B_hi|) ((1 / 2 : ℝ) * |Real.log C_lo|) + 1
    ∀ w ∈ massSphereS c, gradNormSq w ≤ 2 * G → (1 / 2 : ℝ) * L ≤ lpIntegral 6 w →
      (1 / 2 : ℝ) * E₀ ≤ kirchhoffEnergy a b p w → fiberMaxTime a b p w ∈ Icc (-M) M := by
  intro B_hi C_lo M w hw_sph hgrad_hi hl6_lo hE_lo
  have hp0 : 0 < p := by linarith
  have hB_pos : 0 < B_hi := by positivity
  have hC_pos : 0 < C_lo := by positivity
  have hM_nn : 0 ≤ M := by
    have : 0 ≤ max ((1 / 2 : ℝ) * |Real.log B_hi|) ((1 / 2 : ℝ) * |Real.log C_lo|) :=
      le_max_of_le_left (by positivity)
    linarith
  set t := fiberMaxTime a b p w
  have hP0 := (mem_pohozaevManifold_iff.mp (fiberMaxTime_spec ha hb hp14 hp6 hc hw_sph).1).2
  have hE_ge : (1 / 2 : ℝ) * E₀ ≤ fiberEnergyPhi a b p w t := hE_lo.trans (by
    have h0 := fiberEnergyPhi_le_fiberMaxTime ha hb hp14 hp6 hc hw_sph 0
    rwa [fiberEnergyPhi_eq_kirchhoffEnergy_fiberMap a b hp0.ne', fiberMap_zero_s] at h0)
  refine ⟨?_, ?_⟩
  · by_cases ht_ge : 0 ≤ t
    · exact (neg_nonpos.mpr hM_nn).trans ht_ge
    · push Not at ht_ge
      have he4_le_2 : Real.exp (4 * t) ≤ Real.exp (2 * t) := Real.exp_le_exp.mpr (by linarith)
      rw [fiberEnergyPhi_def, auxiliaryFunctionalI_def, WithLp.toLp_fst, WithLp.toLp_snd] at hE_ge
      have hp_nn := mul_nonneg (div_nonneg (Real.exp_pos (p * betaP p * t)).le hp0.le)
        (lpIntegral_nonneg p w)
      have h6_nn := mul_nonneg (div_nonneg (Real.exp_pos (6 * t)).le (by norm_num : (0 : ℝ) ≤ 6))
        (lpIntegral_nonneg 6 w)
      have hineq : (1 / 2 : ℝ) * E₀ ≤
          Real.exp (2 * t) * ((a / 2) * (2 * G) + (b / 4) * (2 * G) ^ 2) :=
        calc (1 / 2 : ℝ) * E₀ ≤ a / 2 * Real.exp (2 * t) * gradNormSq w +
              b / 4 * Real.exp (4 * t) * (gradNormSq w) ^ 2 := by linarith
          _ ≤ a / 2 * Real.exp (2 * t) * (2 * G) + b / 4 * Real.exp (2 * t) * (2 * G) ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_left hgrad_hi
                (mul_nonneg (by positivity) (Real.exp_pos _).le))
                (mul_le_mul (mul_le_mul_of_nonneg_left he4_le_2 (by positivity))
                  (pow_le_pow_left₀ (gradNormSq_nonneg _) hgrad_hi 2) (sq_nonneg _)
                  (mul_nonneg (div_nonneg hb.le (by norm_num)) (Real.exp_pos _).le))
          _ = _ := by ring
      have hC_le : C_lo ≤ Real.exp (2 * t) := by
        dsimp only [C_lo]; rwa [div_le_iff₀ (by positivity)]
      have hlog := (Real.log_le_log hC_pos hC_le).trans_eq (Real.log_exp _)
      linarith [neg_abs_le (Real.log C_lo),
        le_max_right ((1 / 2 : ℝ) * |Real.log B_hi|) ((1 / 2 : ℝ) * |Real.log C_lo|)]
  · by_cases ht_le : t ≤ 0
    · exact ht_le.trans hM_nn
    · push Not at ht_le
      have he2_le_4 : Real.exp (2 * t) ≤ Real.exp (4 * t) := Real.exp_le_exp.mpr (by linarith)
      rw [kirchhoffP_def, fiberMap_gradNormSq, fiberMap_lpIntegral p w t,
        fiberMap_lpIntegral 6 w t] at hP0
      have h4_exp : (Real.exp (2 * t) * gradNormSq w) ^ 2 =
          Real.exp (4 * t) * (gradNormSq w) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast (Real.exp (2 * t)) 2, ← Real.exp_mul]
        congr 2; push_cast; ring
      rw [show 3 * ((6 : ℝ) - 2) / 2 * t = 6 * t by ring, h4_exp] at hP0
      have hbp_nn := mul_nonneg (betaP_pos (p := p) (by linarith)).le
        (mul_nonneg (Real.exp_pos (3 * (p - 2) / 2 * t)).le (lpIntegral_nonneg p w))
      have hineq : Real.exp (4 * t) * Real.exp (2 * t) * ((1 / 2 : ℝ) * L) ≤
          Real.exp (4 * t) * (a * (2 * G) + b * (2 * G) ^ 2) := by
        rw [← Real.exp_add, show 4 * t + 2 * t = 6 * t by ring]
        calc Real.exp (6 * t) * ((1 / 2 : ℝ) * L)
            ≤ Real.exp (6 * t) * lpIntegral 6 w :=
              mul_le_mul_of_nonneg_left hl6_lo (Real.exp_pos _).le
          _ ≤ a * (Real.exp (2 * t) * gradNormSq w) +
                b * (Real.exp (4 * t) * (gradNormSq w) ^ 2) := by linarith
          _ ≤ a * (Real.exp (4 * t) * (2 * G)) + b * (Real.exp (4 * t) * (2 * G) ^ 2) := add_le_add
              (mul_le_mul_of_nonneg_left
                (mul_le_mul he2_le_4 hgrad_hi (gradNormSq_nonneg _) (Real.exp_pos _).le) ha.le)
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (gradNormSq_nonneg _) hgrad_hi 2) (Real.exp_pos _).le) hb.le)
          _ = _ := by ring
      have he2_le : Real.exp (2 * t) ≤ B_hi := by
        rw [le_div_iff₀ (by positivity)]
        exact le_of_mul_le_mul_left (by simpa only [mul_assoc] using hineq) (Real.exp_pos (4 * t))
      have hlog := (Real.log_le_log (Real.exp_pos _) he2_le).trans_eq' (Real.log_exp _)
      linarith [le_abs_self (Real.log B_hi),
        le_max_left ((1 / 2 : ℝ) * |Real.log B_hi|) ((1 / 2 : ℝ) * |Real.log C_lo|)]
/-- Equality between the radial and full Pohozaev infima: $m_r(c) = m(c)$. -/
theorem radialPohozaevInfimum_eq_pohozaevInfimum {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c) :
    radialPohozaevInfimum a b p c = pohozaevInfimum a b p c := by
  have hp0 : 0 < p := by linarith
  have hp2 : 2 ≤ p := by linarith
  refine le_antisymm ?_ ?_
  · rw [pohozaevInfimum_def]
    refine le_csInf ((nonempty_pohozaevManifold ha hb hp14 hp6 hc).image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hu_sph : u ∈ massSphereS c := (mem_pohozaevManifold_iff.mp hu).1
    have hdense := TauCeti.W1p.denseRange_ofTestFunctionₗ_top (E := R3) (mu := volume) (p := 2)
      ENNReal.ofNat_ne_top
    choose φ hφ using fun k : ℕ ↦
      Metric.mem_closure_range_iff.mp (hdense u.1) (((k : ℝ) + 1)⁻¹) (by positivity)
    let u_seq : ℕ → H1R3 := fun k ↦
      ⟨TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (φ k),
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ k)⟩
    have hu_lim : Tendsto u_seq atTop (𝓝 u) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε; rw [one_div] at hN
      refine ⟨N, fun k hk ↦ ?_⟩
      have hinv : ((k : ℝ) + 1)⁻¹ < ε :=
        (inv_anti₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)
          (by exact_mod_cast Nat.add_le_add_right hk 1)).trans_lt hN
      rw [show dist (u_seq k) u = dist u.1 (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (φ k)) from
        dist_comm _ _]
      exact (hφ k).trans hinv
    have hl2_lim : Tendsto (fun k ↦ l2NormSq (u_seq k)) atTop (𝓝 (c ^ 2)) := by
      change Tendsto (l2NormSq ∘ u_seq) atTop (𝓝 (c ^ 2))
      rw [← mem_massSphereS_iff_l2NormSq.mp hu_sph]
      exact (continuous_l2NormSq.tendsto u).comp hu_lim
    choose v_seq hv_spec using fun k ↦ exists_radial_symmetrization_ofTestFunction hp0 (φ k)
    let α : ℕ → ℝ := fun k ↦ c / √(l2NormSq (u_seq k))
    have hα_lim : Tendsto α atTop (𝓝 1) := by
      have hsqrt := (Real.continuous_sqrt.tendsto (c ^ 2)).comp hl2_lim
      rw [Real.sqrt_sq hc.le] at hsqrt
      have hdiv := (tendsto_const_nhds (x := c)).div hsqrt hc.ne'
      rwa [div_self hc.ne'] at hdiv
    let w_seq : ℕ → H1R3 := fun k ↦ α k • v_seq k
    let w'_seq : ℕ → H1R3 := fun k ↦ α k • u_seq k
    have hw'_lim : Tendsto w'_seq atTop (𝓝 u) := by simpa only [one_smul] using hα_lim.smul hu_lim
    have hg_u_pos := gradNormSq_pos_of_mem_massSphereS hc hu_sph
    have hl6_u_pos := lpIntegral_six_pos_of_mem_massSphereS hc hu_sph
    have hK_pos := barrierK_pos (b := b) (c := c) ha hp14
    have hE_u_pos : 0 < kirchhoffEnergy a b p u :=
      (by positivity : 0 < a * barrierK a b p c / 2).trans_le
        (bddBelow_energy_pohozaevManifold_pos ha hb hp14 hp6 hc u hu)
    have hg_lim := (continuous_gradNormSq.tendsto u).comp hw'_lim
    have hl6_lim := ((continuous_lpIntegral (by norm_num) le_rfl).tendsto u).comp hw'_lim
    have hE_lim := ((continuous_kirchhoffEnergy (a := a) (b := b) hp2 hp6.le).tendsto u).comp
      hw'_lim
    have hev : ∀ᶠ k in atTop, 0 < l2NormSq (u_seq k) ∧ gradNormSq (w'_seq k) ≤ 2 * gradNormSq u ∧
        (1 / 2 : ℝ) * lpIntegral 6 u ≤ lpIntegral 6 (w'_seq k) ∧
        (1 / 2 : ℝ) * kirchhoffEnergy a b p u ≤ kirchhoffEnergy a b p (w'_seq k) :=
      (hl2_lim.eventually (Ioi_mem_nhds (sq_pos_of_pos hc))).and
        ((hg_lim.eventually (Iic_mem_nhds (by linarith : gradNormSq u < 2 * gradNormSq u))).and
        ((hl6_lim.eventually (Ici_mem_nhds
          (by linarith : (1 / 2 : ℝ) * lpIntegral 6 u < lpIntegral 6 u))).and
        (hE_lim.eventually (Ici_mem_nhds
          (by linarith : (1 / 2 : ℝ) * kirchhoffEnergy a b p u < kirchhoffEnergy a b p u)))))
    rw [eventually_atTop] at hev; obtain ⟨N, hN⟩ := hev
    have h_sph : ∀ k ≥ N, w'_seq k ∈ massSphereS c ∧ w_seq k ∈ massSphereS c := fun k hk ↦ by
      have hl2_pos := (hN k hk).1
      have hsq : α k ^ 2 = c ^ 2 / l2NormSq (u_seq k) := by
        dsimp only [α]; rw [div_pow, Real.sq_sqrt hl2_pos.le]
      refine ⟨?_, ?_⟩
      · rw [mem_massSphereS_iff_l2NormSq, l2NormSq_smul, hsq, div_mul_cancel₀ _ hl2_pos.ne']
      · rw [mem_massSphereS_iff_l2NormSq, l2NormSq_smul, (hv_spec k).2.2.1, hsq,
          div_mul_cancel₀ _ hl2_pos.ne']
    let t' : ℕ → ℝ := fun k ↦ fiberMaxTime a b p (w'_seq k)
    have ht'_bdd := fun k : ℕ ↦ fiberMaxTime_mem_Icc_of_bounds ha hb hp14 hp6 hc hg_u_pos
      hl6_u_pos hE_u_pos (w'_seq (k + N)) (h_sph (k + N) (Nat.le_add_left N k)).1
      (hN (k + N) (Nat.le_add_left N k)).2.1 (hN (k + N) (Nat.le_add_left N k)).2.2.1
      (hN (k + N) (Nat.le_add_left N k)).2.2.2
    obtain ⟨t_star, _, φ_sub, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq ht'_bdd
    have hprod_lim : Tendsto (fun k ↦ WithLp.toLp 2 (w'_seq (φ_sub k + N), t' (φ_sub k + N)))
        atTop (𝓝 (WithLp.toLp 2 (u, t_star))) :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ H1R3 ℝ).symm.continuous.tendsto (u, t_star)).comp
        ((hw'_lim.comp ((tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop)).prodMk_nhds hφ_lim)
    have hI_lim : Tendsto (fun k ↦ fiberEnergyPhi a b p (w'_seq (φ_sub k + N)) (t' (φ_sub k + N)))
        atTop (𝓝 (fiberEnergyPhi a b p u t_star)) := by
      simpa only [Function.comp_def, fiberEnergyPhi_def] using
        ((continuous_auxiliaryFunctionalI (a := a) (b := b) hp2 hp6.le).tendsto _).comp hprod_lim
    have hr_le : ∀ k : ℕ, radialPohozaevInfimum a b p c ≤
        fiberEnergyPhi a b p (w'_seq (φ_sub k + N)) (t' (φ_sub k + N)) := by
      intro k; let m := φ_sub k + N
      obtain ⟨hw'_sph, hw_sph⟩ := h_sph m (Nat.le_add_left N (φ_sub k))
      have hrad_mem : fiberMap (w_seq m) (fiberMaxTime a b p (w_seq m)) ∈
          pohozaevManifold a b p c ∩ (radialSubmodule : Set H1R3) :=
        ⟨(fiberMaxTime_spec ha hb hp14 hp6 hc hw_sph).1, SetLike.mem_coe.mpr
          (mem_radialSubmodule_iff.mpr (fiberMap_isRadial_iff.mpr ((hv_spec m).1.smul (α m))))⟩
      have h1 : radialPohozaevInfimum a b p c ≤
          fiberEnergyPhi a b p (w_seq m) (fiberMaxTime a b p (w_seq m)) := by
        rw [radialPohozaevInfimum_def, fiberEnergyPhi_eq_kirchhoffEnergy_fiberMap a b hp0.ne']
        exact csInf_le ((bddBelow_energy_pohozaevManifold ha hb hp14 hp6 hc).mono
          (image_mono (inter_subset_left (t := (radialSubmodule : Set H1R3))))) ⟨_, hrad_mem, rfl⟩
      have h2 : fiberEnergyPhi a b p (w_seq m) (fiberMaxTime a b p (w_seq m)) ≤
          fiberEnergyPhi a b p (w'_seq m) (fiberMaxTime a b p (w_seq m)) := by
        set tm := fiberMaxTime a b p (w_seq m)
        rw [fiberEnergyPhi_def, auxiliaryFunctionalI_def, fiberEnergyPhi_def,
          auxiliaryFunctionalI_def]
        simp only [WithLp.toLp_fst, WithLp.toLp_snd]
        have hg_le : gradNormSq (w_seq m) ≤ gradNormSq (w'_seq m) := by
          dsimp only [w_seq, w'_seq]; rw [gradNormSq_smul, gradNormSq_smul]
          exact mul_le_mul_of_nonneg_left (hv_spec m).2.1 (sq_nonneg _)
        have hlp_eq : lpIntegral p (w_seq m) = lpIntegral p (w'_seq m) := by
          dsimp only [w_seq, w'_seq]; rw [lpIntegral_smul, lpIntegral_smul, (hv_spec m).2.2.2.1]
        have hl6_eq : lpIntegral 6 (w_seq m) = lpIntegral 6 (w'_seq m) := by
          dsimp only [w_seq, w'_seq]; rw [lpIntegral_smul, lpIntegral_smul, (hv_spec m).2.2.2.2]
        rw [hlp_eq, hl6_eq]
        have ht1 := mul_le_mul_of_nonneg_left hg_le
          (mul_nonneg (div_nonneg ha.le zero_le_two) (Real.exp_pos (2 * tm)).le)
        have ht2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gradNormSq_nonneg _) hg_le 2)
          (mul_nonneg (div_nonneg hb.le (by norm_num : (0 : ℝ) ≤ 4)) (Real.exp_pos (4 * tm)).le)
        linarith
      exact h1.trans (h2.trans (fiberEnergyPhi_le_fiberMaxTime ha hb hp14 hp6 hc hw'_sph _))
    have ht_zero := fiberMaxTime_eq ha hb hp14 hp6 hc hu_sph (s := 0)
      (by simpa only [fiberMap_zero_s] using hu)
    have h0 : fiberEnergyPhi a b p u 0 = kirchhoffEnergy a b p u := by
      rw [fiberEnergyPhi_eq_kirchhoffEnergy_fiberMap a b hp0.ne', fiberMap_zero_s]
    have hmax_u : fiberEnergyPhi a b p u t_star ≤ kirchhoffEnergy a b p u := by
      have hle := fiberEnergyPhi_le_fiberMaxTime ha hb hp14 hp6 hc hu_sph t_star
      rwa [← ht_zero, h0] at hle
    exact (ge_of_tendsto hI_lim (Eventually.of_forall hr_le)).trans hmax_u
  · rw [pohozaevInfimum_def, radialPohozaevInfimum_def]
    exact csInf_le_csInf (bddBelow_energy_pohozaevManifold ha hb hp14 hp6 hc)
      ((nonempty_pohozaevManifold_inter_radial ha hb hp14 hp6 hc).image _)
      (image_mono inter_subset_left)
/-- Ground-state, minimax, and radial symmetry equality:
$m(c) = \gamma_c = \gamma_{c,r} = m_r(c) > 0$ (Lemma 3.7). -/
theorem lemma_gammac_mc {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b) (hp14 : 14 / 3 ≤ p)
    (hp6 : p < 6) (hc : 0 < c) :
    pohozaevInfimum a b p c = mountainPassLevel a b p c (barrierK a b p c) ∧
    mountainPassLevel a b p c (barrierK a b p c) =
      radialMountainPassLevel a b p c (barrierK a b p c) ∧
    radialMountainPassLevel a b p c (barrierK a b p c) = radialPohozaevInfimum a b p c ∧
    0 < mountainPassLevel a b p c (barrierK a b p c) := by
  have hm := pohozaevInfimum_eq_mountainPassLevel ha hb hp14 hp6 hc
  have hmr := radialPohozaevInfimum_eq_radialMountainPassLevel ha hb hp14 hp6 hc
  have hsym := radialPohozaevInfimum_eq_pohozaevInfimum ha hb hp14 hp6 hc
  have hpos := pohozaevInfimum_pos ha hb hp14 hp6 hc
  exact ⟨hm, by linarith, hmr.symm, by linarith⟩
end GroundStateAndSymmetry
end Papers.arxiv_2103_07174
