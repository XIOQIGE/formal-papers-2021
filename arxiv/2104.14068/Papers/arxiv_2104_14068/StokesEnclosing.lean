module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Kohl, Eduardo Corona, Vani Cheruvu,
   Shravan Veerapaneni, "Fast and accurate solvers for simulating Janus particle suspensions in
   Stokes flow", arXiv:2104.14068 (v1), https://arxiv.org/abs/2104.14068. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14068.StokesKernels

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

/-!
# Enclosing-Sphere Conservation Laws for Stokes Double-Layer Potentials

Proves that for any continuous density `μ` on a particle sphere `S(y₀, r)`, the velocity flux,
net hydrodynamic force, and net hydrodynamic torque of `sphereStokesDL y₀ r μ` across any
strictly enclosing sphere `S(c₀, R')` (`‖y₀ - c₀‖ + r < R'`) equal `-∫_{S(y₀, r)} μ · n`, `0`,
and `0`, respectively (`sphereIntegral_sphereStokesDL_enclosing_normal`,
`netForce_sphereStokesDL_enclosing_sphere`, `netTorque_sphereStokesDL_enclosing_sphere`).
-/

public section

noncomputable section

namespace Papers.arxiv_2104_14068

open Filter InnerProductGeometry InnerProductSpace MeasureTheory Metric Set TauCeti TauCeti.PDE
open scoped ContDiff Real RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private lemma integrable_toSphere_of_continuous_se {F : Type*} [NormedAddCommGroup F]
    {f : S² → F} (hf : Continuous f) : Integrable f (volume : Measure ℝ³).toSphere :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def cross3CLM_se (q : ℝ³) : ℝ³ →L[ℝ] ℝ³ :=
  LinearMap.toContinuousLinearMap
    { toFun := cross3 q
      map_add' := fun a b ↦ InnerProductGeometry.cross3_add_right q a b
      map_smul' := fun c a ↦ InnerProductGeometry.cross3_smul_right c q a }

private def seSphereMap (c : ℝ³) (r : ℝ) (z : S²) : ℝ³ := c + r • (z : ℝ³)

private lemma continuous_seSphereMap (c : ℝ³) (r : ℝ) : Continuous (seSphereMap c r) :=
  continuous_const.add (continuous_subtype_val.const_smul r)

private lemma seSphereMap_mem_sphere (c : ℝ³) {r : ℝ} (hr : 0 ≤ r) (z : S²) :
    seSphereMap c r z ∈ Metric.sphere c r := by
  rw [Metric.mem_sphere, dist_eq_norm, seSphereMap, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hr, norm_eq_of_mem_sphere z, mul_one]

private def seOffDiagPairs : Set (ℝ³ × ℝ³) := {p : ℝ³ × ℝ³ | p.1 ≠ p.2}

private lemma isOpen_seOffDiagPairs : IsOpen seOffDiagPairs := by
  rw [show seOffDiagPairs = (fun p : ℝ³ × ℝ³ ↦ p.1 - p.2) ⁻¹' ({0}ᶜ : Set ℝ³) from by
    ext p; simp [seOffDiagPairs, sub_ne_zero]]
  exact isOpen_ne.preimage (continuous_fst.sub continuous_snd)

private lemma vec3_eq_sum_single_se (v : ℝ³) :
    v = ∑ j : Fin 3, (v j) • EuclideanSpace.single j (1 : ℝ) := by
  ext k; fin_cases k <;> simp [Fin.sum_univ_three]

private lemma stressletKernel_sum_single_se (x y a b : ℝ³) :
    stressletKernel x y a b =
      ∑ j : Fin 3, (b j) • stressletKernel x y a (EuclideanSpace.single j (1 : ℝ)) := by
  conv_lhs => rw [vec3_eq_sum_single_se b]
  simp_rw [stressletKernel_def, inner_sum, real_inner_smul_right, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul]; congr 1; ring

private lemma stressletPress_sum_single_se (x y a b : ℝ³) :
    stressletPress x y a b =
      ∑ j : Fin 3, (b j) * stressletPress x y a (EuclideanSpace.single j (1 : ℝ)) := by
  conv_lhs => rw [vec3_eq_sum_single_se b]
  simp_rw [stressletPress_def, inner_sum, real_inner_smul_right, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma contDiffOn_stressletKernel_prod_se (c : ℝ³) (r : ℝ) (b : ℝ³) :
    ContDiffOn ℝ ∞
      (fun p : ℝ³ × ℝ³ ↦ stressletKernel p.1 p.2 (particleNormal c r p.2) b)
      seOffDiagPairs := by
  refine isOpen_seOffDiagPairs.contDiffOn_iff.mpr fun p (hp : p.1 ≠ p.2) ↦ ?_
  have hsub : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr hp
  have hn : ContDiffAt ℝ ∞ (fun q : ℝ³ × ℝ³ ↦ ‖q.1 - q.2‖) p :=
    (contDiffAt_norm ℝ hsub).comp p (contDiff_fst.sub contDiff_snd).contDiffAt
  have hrp : ContDiffAt ℝ ∞ (fun q : ℝ³ × ℝ³ ↦ ‖q.1 - q.2‖ ^ (-5 : ℝ)) p :=
    hn.rpow_const_of_ne (norm_ne_zero_iff.mpr hsub)
  have hnormVec : ContDiffAt ℝ ∞ (fun q : ℝ³ × ℝ³ ↦ r⁻¹ • (q.2 - c)) p :=
    ((contDiff_snd.sub contDiff_const).const_smul r⁻¹).contDiffAt
  have ha : ContDiffAt ℝ ∞
      (fun q : ℝ³ × ℝ³ ↦ ⟪q.1 - q.2, particleNormal c r q.2⟫_ℝ) p := by
    simpa [particleNormal_def] using (contDiff_fst.sub contDiff_snd).contDiffAt.inner ℝ hnormVec
  have hb : ContDiffAt ℝ ∞ (fun q : ℝ³ × ℝ³ ↦ ⟪q.1 - q.2, b⟫_ℝ) p :=
    (contDiff_fst.sub contDiff_snd).contDiffAt.inner ℝ contDiffAt_const
  have hsc : ContDiffAt ℝ ∞ (fun q : ℝ³ × ℝ³ ↦ -(3 / (4 * Real.pi)) *
      ‖q.1 - q.2‖ ^ (-5 : ℝ) * ⟪q.1 - q.2, particleNormal c r q.2⟫_ℝ * ⟪q.1 - q.2, b⟫_ℝ) p :=
    (((contDiffAt_const.mul hrp).mul ha).mul hb)
  have heq : (fun q : ℝ³ × ℝ³ ↦ stressletKernel q.1 q.2 (particleNormal c r q.2) b) =
      fun q ↦ (-(3 / (4 * Real.pi)) * ‖q.1 - q.2‖ ^ (-5 : ℝ) *
        ⟪q.1 - q.2, particleNormal c r q.2⟫_ℝ * ⟪q.1 - q.2, b⟫_ℝ) • (q.1 - q.2) :=
    funext fun q ↦ stressletKernel_def _ _ _ _
  rw [heq]
  exact hsc.smul (contDiff_fst.sub contDiff_snd).contDiffAt

private lemma contDiffOn_stressletPress_prod_se (c : ℝ³) (r : ℝ) (b : ℝ³) :
    ContDiffOn ℝ ∞
      (fun p : ℝ³ × ℝ³ ↦ stressletPress p.1 p.2 (particleNormal c r p.2) b)
      seOffDiagPairs := by
  refine isOpen_seOffDiagPairs.contDiffOn_iff.mpr fun p (hp : p.1 ≠ p.2) ↦ ?_
  have hsub : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr hp
  have hn : ContDiffAt ℝ ∞ (fun q : ℝ³ × ℝ³ ↦ ‖q.1 - q.2‖) p :=
    (contDiffAt_norm ℝ hsub).comp p (contDiff_fst.sub contDiff_snd).contDiffAt
  have hrp5 : ContDiffAt ℝ ∞ (fun q : ℝ³ × ℝ³ ↦ ‖q.1 - q.2‖ ^ (-5 : ℝ)) p :=
    hn.rpow_const_of_ne (norm_ne_zero_iff.mpr hsub)
  have hrp3 : ContDiffAt ℝ ∞ (fun q : ℝ³ × ℝ³ ↦ ‖q.1 - q.2‖ ^ (-3 : ℝ)) p :=
    hn.rpow_const_of_ne (norm_ne_zero_iff.mpr hsub)
  have hnormVec : ContDiffAt ℝ ∞ (fun q : ℝ³ × ℝ³ ↦ r⁻¹ • (q.2 - c)) p :=
    ((contDiff_snd.sub contDiff_const).const_smul r⁻¹).contDiffAt
  have ha : ContDiffAt ℝ ∞
      (fun q : ℝ³ × ℝ³ ↦ ⟪q.1 - q.2, particleNormal c r q.2⟫_ℝ) p := by
    simpa [particleNormal_def] using (contDiff_fst.sub contDiff_snd).contDiffAt.inner ℝ hnormVec
  have hb : ContDiffAt ℝ ∞ (fun q : ℝ³ × ℝ³ ↦ ⟪q.1 - q.2, b⟫_ℝ) p :=
    (contDiff_fst.sub contDiff_snd).contDiffAt.inner ℝ contDiffAt_const
  have hab : ContDiffAt ℝ ∞ (fun q : ℝ³ × ℝ³ ↦ ⟪particleNormal c r q.2, b⟫_ℝ) p := by
    simpa [particleNormal_def] using hnormVec.inner ℝ contDiffAt_const
  have heq : (fun q : ℝ³ × ℝ³ ↦ stressletPress q.1 q.2 (particleNormal c r q.2) b) =
      fun q ↦ -(2 * Real.pi)⁻¹ *
        (3 * ‖q.1 - q.2‖ ^ (-5 : ℝ) * ⟪q.1 - q.2, particleNormal c r q.2⟫_ℝ *
          ⟪q.1 - q.2, b⟫_ℝ - ‖q.1 - q.2‖ ^ (-3 : ℝ) * ⟪particleNormal c r q.2, b⟫_ℝ) :=
    funext fun q ↦ stressletPress_def _ _ _ _
  rw [heq]
  exact contDiffAt_const.mul
    ((((contDiffAt_const.mul hrp5).mul ha).mul hb).sub (hrp3.mul hab))

private lemma integrable_and_integral_finset_sum_se {α ι F : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) {f : ι → α → F}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨ih_int, ih_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_int := hf a (Finset.mem_insert_self a s)
    simp only [Finset.sum_insert ha]
    exact ⟨ha_int.add ih_int, by rw [integral_add ha_int ih_int, ih_eq]⟩

private lemma integral_finset_sum_se {α ι F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) {f : ι → α → F}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ :=
  (integrable_and_integral_finset_sum_se s hf).2

private lemma sphere_enclosing_ne_of_pos {y₀ c₀ : ℝ³} {r R' : ℝ} (hr : 0 < r)
    (hsep : ‖y₀ - c₀‖ + r < R') (w z : S²) : c₀ + R' • (w : ℝ³) ≠ y₀ + r • (z : ℝ³) := by
  intro heq
  have hR' : 0 < R' := by linarith [norm_nonneg (y₀ - c₀)]
  have h1 : ‖(c₀ + R' • (w : ℝ³)) - c₀‖ = R' := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR'.le,
      norm_eq_of_mem_sphere w, mul_one]
  have h2 : ‖(y₀ + r • (z : ℝ³)) - c₀‖ ≤ ‖y₀ - c₀‖ + r := by
    calc ‖(y₀ + r • (z : ℝ³)) - c₀‖ = ‖(y₀ - c₀) + r • (z : ℝ³)‖ := by abel_nf
      _ ≤ ‖y₀ - c₀‖ + ‖r • (z : ℝ³)‖ := norm_add_le _ _
      _ = ‖y₀ - c₀‖ + r := by
          rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere z, mul_one]
  rw [heq] at h1
  linarith

private lemma enclosing_eccentricAnnulus_props (y₀ c₀ : ℝ³) {r R' : ℝ} (hr : 0 < r)
    (hsep : ‖y₀ - c₀‖ + r < R') (z : S²) :
    let y : ℝ³ := seSphereMap y₀ r z
    let ε : ℝ := (R' - (‖y₀ - c₀‖ + r)) / 2
    0 < ε ∧ ‖y - c₀‖ + ε < R' ∧
      closure (eccentricAnnulus y ε c₀ R') ⊆ ({y}ᶜ : Set ℝ³) := by
  intro y ε
  have hy_bd : ‖y - c₀‖ ≤ ‖y₀ - c₀‖ + r := by
    calc ‖y - c₀‖ = ‖(y₀ - c₀) + r • (z : ℝ³)‖ := by dsimp [y, seSphereMap]; abel_nf
      _ ≤ ‖y₀ - c₀‖ + ‖r • (z : ℝ³)‖ := norm_add_le _ _
      _ = ‖y₀ - c₀‖ + r := by
          rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere z, mul_one]
  have hε : 0 < ε := half_pos (sub_pos.mpr hsep)
  have hsep_y : ‖y - c₀‖ + ε < R' := by dsimp [ε]; linarith
  have hsub_y : closure (eccentricAnnulus y ε c₀ R') ⊆ ({y}ᶜ : Set ℝ³) := fun x hx hxy ↦ by
    rw [closure_eccentricAnnulus hε hsep_y, Set.mem_ofPred_eq, hxy, sub_self, norm_zero] at hx
    linarith [hx.1]
  exact ⟨hε, hsep_y, hsub_y⟩

section EnclosingSphereConservation

/-- Velocity flux of `sphereStokesDL y₀ r μ` across any strictly enclosing sphere `S(c₀, R')`
equals `-∫_{S(y₀, r)} μ · n`. -/
theorem sphereIntegral_sphereStokesDL_enclosing_normal (y₀ c₀ : ℝ³) {r R' : ℝ} (hr : 0 < r)
    (hsep : ‖y₀ - c₀‖ + r < R') {μ : ℝ³ → ℝ³} (hμ : ContinuousOn μ (Metric.sphere y₀ r)) :
    sphereIntegral c₀ R' (fun x ↦ ⟪sphereStokesDL y₀ r μ x, particleNormal c₀ R' x⟫_ℝ) =
      -sphereIntegral y₀ r (fun y ↦ ⟪μ y, particleNormal y₀ r y⟫_ℝ) := by
  have hR' : 0 < R' := by linarith [norm_nonneg (y₀ - c₀)]
  let mapW : S² → ℝ³ := seSphereMap c₀ R'
  let mapZ : S² → ℝ³ := seSphereMap y₀ r
  have hmW : Continuous mapW := continuous_seSphereMap c₀ R'
  have hmZ : Continuous mapZ := continuous_seSphereMap y₀ r
  have hμZ : Continuous fun z : S² ↦ μ (mapZ z) :=
    hμ.comp_continuous hmZ (seSphereMap_mem_sphere y₀ hr.le)
  have hnormZ : Continuous fun z : S² ↦ particleNormal y₀ r (mapZ z) := by
    have heq : (fun z : S² ↦ particleNormal y₀ r (mapZ z)) = fun z : S² ↦ (z : ℝ³) :=
      funext fun z ↦ by
        simp [mapZ, seSphereMap, particleNormal_def, add_sub_cancel_left, smul_smul,
          inv_mul_cancel₀ hr.ne']
    rw [heq]; exact continuous_subtype_val
  have hnormW : Continuous fun w : S² ↦ particleNormal c₀ R' (mapW w) := by
    have heq : (fun w : S² ↦ particleNormal c₀ R' (mapW w)) = fun w : S² ↦ (w : ℝ³) :=
      funext fun w ↦ by
        simp [mapW, seSphereMap, particleNormal_def, add_sub_cancel_left, smul_smul,
          inv_mul_cancel₀ hR'.ne']
    rw [heq]; exact continuous_subtype_val
  let K : S² → S² → ℝ := fun w z ↦
    ⟪stressletKernel (mapW w) (mapZ z) (particleNormal y₀ r (mapZ z)) (μ (mapZ z)),
      particleNormal c₀ R' (mapW w)⟫_ℝ
  have hK_cont : Continuous (Function.uncurry K) := by
    have hsub : Continuous (fun p : S² × S² ↦ mapW p.1 - mapZ p.2) :=
      (hmW.comp continuous_fst).sub (hmZ.comp continuous_snd)
    have hnz : ∀ p : S² × S², ‖mapW p.1 - mapZ p.2‖ ≠ 0 := fun p hp ↦
      sphere_enclosing_ne_of_pos hr hsep p.1 p.2 (sub_eq_zero.mp (norm_eq_zero.mp hp))
    have hsc : Continuous fun p : S² × S² ↦
        stressletKernel (mapW p.1) (mapZ p.2) (particleNormal y₀ r (mapZ p.2)) (μ (mapZ p.2)) := by
      simp_rw [stressletKernel_def]
      exact ((((continuous_const.mul (hsub.norm.rpow_const fun p ↦ Or.inl (hnz p))).mul
        (hsub.inner (hnormZ.comp continuous_snd))).mul
        (hsub.inner (hμZ.comp continuous_snd))).smul hsub)
    exact hsc.inner (hnormW.comp continuous_fst)
  have hK_int : Integrable (Function.uncurry K)
      (((volume : Measure ℝ³).toSphere).prod ((volume : Measure ℝ³).toSphere)) :=
    hK_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hLHS : sphereIntegral c₀ R' (fun x ↦ ⟪sphereStokesDL y₀ r μ x, particleNormal c₀ R' x⟫_ℝ) =
      R' ^ 2 * r ^ 2 * ∫ w : S², ∫ z : S², K w z
        ∂(volume : Measure ℝ³).toSphere ∂(volume : Measure ℝ³).toSphere := by
    have hrhs_w : ∀ w : S²,
        ⟪sphereStokesDL y₀ r μ (mapW w), particleNormal c₀ R' (mapW w)⟫_ℝ =
          r ^ 2 * ∫ z : S², K w z ∂(volume : Measure ℝ³).toSphere := fun w ↦ by
      have hint_w : Integrable (fun z : S² ↦
          stressletKernel (mapW w) (mapZ z) (particleNormal y₀ r (mapZ z)) (μ (mapZ z)))
          (volume : Measure ℝ³).toSphere := by
        refine integrable_toSphere_of_continuous_se ?_
        have hsub : Continuous fun z : S² ↦ mapW w - mapZ z := continuous_const.sub hmZ
        have hnz : ∀ z : S², ‖mapW w - mapZ z‖ ≠ 0 := fun z hz ↦
          sphere_enclosing_ne_of_pos hr hsep w z (sub_eq_zero.mp (norm_eq_zero.mp hz))
        simp_rw [stressletKernel_def]
        exact ((((continuous_const.mul (hsub.norm.rpow_const fun z ↦ Or.inl (hnz z))).mul
          (hsub.inner hnormZ)).mul (hsub.inner hμZ)).smul hsub)
      have hcomm := ((innerSL ℝ (particleNormal c₀ R' (mapW w))).integral_comp_comm hint_w).symm
      simp only [innerSL_apply_apply] at hcomm
      rw [sphereStokesDL_def, sphereIntegral_def, real_inner_smul_left, real_inner_comm]
      congr 1
      change ⟪particleNormal c₀ R' (mapW w), ∫ z : S²,
        stressletKernel (mapW w) (mapZ z) (particleNormal y₀ r (mapZ z)) (μ (mapZ z))
          ∂(volume : Measure ℝ³).toSphere⟫_ℝ = _
      rw [hcomm]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only [K]; exact real_inner_comm _ _
    rw [sphereIntegral_def, smul_eq_mul]
    simp only [show ∀ w : S², c₀ + R' • (w : ℝ³) = mapW w from fun _ ↦ rfl, hrhs_w,
      integral_const_mul]
    ring
  have hRHS_in : ∀ z : S², R' ^ 2 * ∫ w : S², K w z ∂(volume : Measure ℝ³).toSphere =
      -⟪μ (mapZ z), particleNormal y₀ r (mapZ z)⟫_ℝ := fun z ↦ by
    let y : ℝ³ := mapZ z
    let a : ℝ³ := particleNormal y₀ r y
    let b : ℝ³ := μ y
    obtain ⟨hε, hsep_y, hsub_y⟩ := enclosing_eccentricAnnulus_props y₀ c₀ hr hsep z
    have hflux := isHomogeneousStokesOn_eccentricAnnulus_flux_eq hε hsep_y isOpen_ne hsub_y
      (isHomogeneousStokesOn_stressletKernel y a b)
    rw [sphereIntegral_stresslet_inner_normal y a b hε, sphereIntegral_def, smul_eq_mul] at hflux
    dsimp only [K, mapW, seSphereMap]
    rw [hflux, real_inner_comm]
  rw [hLHS, MeasureTheory.integral_integral_swap hK_int]
  have hmul : R' ^ 2 * r ^ 2 * ∫ z : S², ∫ w : S², K w z
      ∂(volume : Measure ℝ³).toSphere ∂(volume : Measure ℝ³).toSphere =
      r ^ 2 * ∫ z : S², (R' ^ 2 * ∫ w : S², K w z ∂(volume : Measure ℝ³).toSphere)
        ∂(volume : Measure ℝ³).toSphere := by
    rw [integral_const_mul]; ring
  rw [hmul]
  simp_rw [hRHS_in, integral_neg, sphereIntegral_def, smul_eq_mul]
  dsimp only [mapZ, seSphereMap]; ring

private lemma sphereStokesDL_fderiv_cauchyStress_on_enclosing (y₀ c₀ : ℝ³) {r R' : ℝ}
    (hr : 0 < r) (hsep : ‖y₀ - c₀‖ + r < R') {μ : ℝ³ → ℝ³}
    (hμ : ContinuousOn μ (Metric.sphere y₀ r)) (x : ℝ³) (hx : x ∈ Metric.sphere c₀ R') (v : ℝ³) :
    cauchyStress 1 (sphereStokesDL y₀ r μ) (sphereStokesDLPress y₀ r μ) x v =
      r ^ 2 • ∑ j : Fin 3, ∫ z : S², μ (seSphereMap y₀ r z) j •
        cauchyStress 1
          (fun w ↦ stressletKernel w (seSphereMap y₀ r z)
            (particleNormal y₀ r (seSphereMap y₀ r z)) (EuclideanSpace.single j 1))
          (fun w ↦ stressletPress w (seSphereMap y₀ r z)
            (particleNormal y₀ r (seSphereMap y₀ r z)) (EuclideanSpace.single j 1))
          x v ∂(volume : Measure ℝ³).toSphere := by
  have hR' : 0 < R' := by linarith [norm_nonneg (y₀ - c₀)]
  let hm := continuous_seSphereMap y₀ r
  let hmem := seSphereMap_mem_sphere y₀ hr.le
  let Ω : Set ℝ³ := (Metric.sphere y₀ r)ᶜ
  have hΩ : IsOpen Ω := isClosed_sphere.isOpen_compl
  have hxΩ : x ∈ Ω := fun hm_s ↦ by
    rw [Metric.mem_sphere, dist_eq_norm] at hx hm_s
    have htri := norm_sub_le_norm_sub_add_norm_sub x y₀ c₀
    linarith
  let U : Fin 3 → ℝ³ × ℝ³ → ℝ³ := fun j p ↦
    stressletKernel p.1 p.2 (particleNormal y₀ r p.2) (EuclideanSpace.single j 1)
  let P : Fin 3 → ℝ³ × ℝ³ → ℝ := fun j p ↦
    stressletPress p.1 p.2 (particleNormal y₀ r p.2) (EuclideanSpace.single j 1)
  let g : Fin 3 → S² → ℝ := fun j z ↦ μ (seSphereMap y₀ r z) j
  have hg (j : Fin 3) : Integrable (g j) (volume : Measure ℝ³).toSphere :=
    integrable_toSphere_of_continuous_se
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (hμ.comp_continuous hm hmem))
  have hU_cd (j : Fin 3) : ContDiffOn ℝ ∞ (U j) seOffDiagPairs :=
    contDiffOn_stressletKernel_prod_se y₀ r (EuclideanSpace.single j 1)
  have hP_cd (j : Fin 3) : ContDiffOn ℝ ∞ (P j) seOffDiagPairs :=
    contDiffOn_stressletPress_prod_se y₀ r (EuclideanSpace.single j 1)
  have hmem' : ∀ y ∈ Ω, ∀ z : S², (y, seSphereMap y₀ r z) ∈ seOffDiagPairs :=
    fun y hy z (hEq : y = seSphereMap y₀ r z) ↦ hy (hEq ▸ hmem z)
  let uTerm : Fin 3 → ℝ³ → ℝ³ := fun j w ↦
    r ^ 2 • ∫ z : S², g j z • U j (w, seSphereMap y₀ r z) ∂(volume : Measure ℝ³).toSphere
  let pTerm : Fin 3 → ℝ³ → ℝ := fun j w ↦
    r ^ 2 * ∫ z : S², g j z * P j (w, seSphereMap y₀ r z) ∂(volume : Measure ℝ³).toSphere
  have hu_eq : sphereStokesDL y₀ r μ =ᶠ[𝓝 x] fun w ↦ ∑ j : Fin 3, uTerm j w := by
    filter_upwards [hΩ.mem_nhds hxΩ] with w hw
    have hK_int (j : Fin 3) : Integrable (fun z : S² ↦ g j z • U j (w, seSphereMap y₀ r z))
        (volume : Measure ℝ³).toSphere := by
      have hμc : Continuous fun z : S² ↦ g j z :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (hμ.comp_continuous hm hmem)
      have hK_off : Continuous fun z : S² ↦ U j (w, seSphereMap y₀ r z) :=
        (hU_cd j).continuousOn.comp_continuous (continuous_const.prodMk hm) (hmem' w hw)
      exact integrable_toSphere_of_continuous_se (hμc.smul hK_off)
    rw [sphereStokesDL_def, sphereIntegral_def]
    have hid : ∑ j : Fin 3, uTerm j w = r ^ 2 • ∑ j : Fin 3, ∫ z : S²,
        g j z • U j (w, seSphereMap y₀ r z) ∂(volume : Measure ℝ³).toSphere := by
      dsimp [uTerm]; rw [← Finset.smul_sum]
    rw [hid, ← integral_finset_sum_se Finset.univ fun j _ ↦ hK_int j]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    exact stressletKernel_sum_single_se w (seSphereMap y₀ r z)
      (particleNormal y₀ r (seSphereMap y₀ r z)) (μ (seSphereMap y₀ r z))
  have hp_eq : sphereStokesDLPress y₀ r μ x = ∑ j : Fin 3, pTerm j x := by
    have hP_int (j : Fin 3) : Integrable (fun z : S² ↦ g j z * P j (x, seSphereMap y₀ r z))
        (volume : Measure ℝ³).toSphere := by
      have hμc : Continuous fun z : S² ↦ g j z :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (hμ.comp_continuous hm hmem)
      have hP_off : Continuous fun z : S² ↦ P j (x, seSphereMap y₀ r z) :=
        (hP_cd j).continuousOn.comp_continuous (continuous_const.prodMk hm) (hmem' x hxΩ)
      exact integrable_toSphere_of_continuous_se (hμc.mul hP_off)
    rw [sphereStokesDLPress_def, sphereIntegral_def, smul_eq_mul]
    have hid : ∑ j : Fin 3, pTerm j x = r ^ 2 * ∑ j : Fin 3, ∫ z : S²,
        g j z * P j (x, seSphereMap y₀ r z) ∂(volume : Measure ℝ³).toSphere := by
      dsimp [pTerm]; rw [← Finset.mul_sum]
    rw [hid, ← integral_finset_sum_se Finset.univ fun j _ ↦ hP_int j]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    exact stressletPress_sum_single_se x (seSphereMap y₀ r z)
      (particleNormal y₀ r (seSphereMap y₀ r z)) (μ (seSphereMap y₀ r z))
  have hfd_j (j : Fin 3) : HasFDerivAt (uTerm j)
      (r ^ 2 • ∫ z : S², g j z • fderiv ℝ (fun w ↦ U j (w, seSphereMap y₀ r z)) x
        ∂(volume : Measure ℝ³).toSphere) x :=
    (TauCeti.hasFDerivAt_integral_smul_of_contDiffOn (hg j) hm isOpen_seOffDiagPairs
      ((hU_cd j).of_le (by simp)) (hmem' x hxΩ)).const_smul (r ^ 2)
  have hfd_sum : fderiv ℝ (fun w ↦ ∑ j : Fin 3, uTerm j w) x =
      ∑ j : Fin 3, r ^ 2 • ∫ z : S², g j z • fderiv ℝ (fun w ↦ U j (w, seSphereMap y₀ r z)) x
        ∂(volume : Measure ℝ³).toSphere := by
    exact ((HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hfd_j j).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp only [Finset.sum_apply])).fderiv
  have hfd_u : fderiv ℝ (sphereStokesDL y₀ r μ) x =
      r ^ 2 • ∑ j : Fin 3, ∫ z : S², g j z • fderiv ℝ (fun w ↦ U j (w, seSphereMap y₀ r z)) x
        ∂(volume : Measure ℝ³).toSphere := by
    rw [hu_eq.fderiv_eq, hfd_sum, ← Finset.smul_sum]
  let DU : Fin 3 → ℝ³ × ℝ³ → (ℝ³ →L[ℝ] ℝ³) := fun j p ↦ fderiv ℝ (fun w ↦ U j (w, p.2)) p.1
  have hDU_cont (j : Fin 3) : ContinuousOn (DU j) seOffDiagPairs :=
    (((hU_cd j).of_le (by simp)).fderiv_partial_of_isOpen (m := 0)
      isOpen_seOffDiagPairs).continuousOn
  have hDU_int (j : Fin 3) : Integrable (fun z : S² ↦ g j z • DU j (x, seSphereMap y₀ r z))
      (volume : Measure ℝ³).toSphere :=
    TauCeti.integrable_smul_of_continuousOn (hg j) hm (hDU_cont j) (hmem' x hxΩ)
  have hP_int (j : Fin 3) : Integrable (fun z : S² ↦ g j z * P j (x, seSphereMap y₀ r z))
      (volume : Measure ℝ³).toSphere := by
    have hμc : Continuous fun z : S² ↦ g j z :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (hμ.comp_continuous hm hmem)
    have hP_off : Continuous fun z : S² ↦ P j (x, seSphereMap y₀ r z) :=
      (hP_cd j).continuousOn.comp_continuous (continuous_const.prodMk hm) (hmem' x hxΩ)
    exact integrable_toSphere_of_continuous_se (hμc.mul hP_off)
  let adjCLM : (ℝ³ →L[ℝ] ℝ³) →L[ℝ] (ℝ³ →L[ℝ] ℝ³) :=
    { toFun := ContinuousLinearMap.adjoint
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ by simp
      cont := ContinuousLinearMap.adjoint.continuous }
  let adjApp : (ℝ³ →L[ℝ] ℝ³) →L[ℝ] ℝ³ := (ContinuousLinearMap.apply ℝ ℝ³ v).comp adjCLM
  let negSmulV : ℝ →L[ℝ] ℝ³ := (ContinuousLinearMap.id ℝ ℝ).smulRight (-v)
  have hp_smul : -(sphereStokesDLPress y₀ r μ x • v) =
      r ^ 2 • ∑ j : Fin 3, ∫ z : S², g j z • (-(P j (x, seSphereMap y₀ r z) • v))
        ∂(volume : Measure ℝ³).toSphere := by
    have heq1 : -(sphereStokesDLPress y₀ r μ x • v) = negSmulV (∑ j : Fin 3, pTerm j x) := by
      rw [hp_eq]; simp [negSmulV, Finset.sum_smul]
    rw [heq1, map_sum]
    have hsum : ∑ j : Fin 3, negSmulV (pTerm j x) =
        r ^ 2 • ∑ j : Fin 3, negSmulV (∫ z : S², g j z * P j (x, seSphereMap y₀ r z)
          ∂(volume : Measure ℝ³).toSphere) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [pTerm]
      rw [← smul_eq_mul, map_smul]
    rw [hsum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← negSmulV.integral_comp_comm (hP_int j)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp [negSmulV, smul_smul, smul_neg]
  have hf_app : fderiv ℝ (sphereStokesDL y₀ r μ) x v =
      r ^ 2 • ∑ j : Fin 3, ∫ z : S², g j z • (DU j (x, seSphereMap y₀ r z) v)
        ∂(volume : Measure ℝ³).toSphere := by
    have h1 := congrArg (fun L : ℝ³ →L[ℝ] ℝ³ ↦ (ContinuousLinearMap.apply ℝ ℝ³ v) L) hfd_u
    rw [ContinuousLinearMap.apply_apply, map_smul, map_sum] at h1
    rw [h1]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← (ContinuousLinearMap.apply ℝ ℝ³ v).integral_comp_comm (hDU_int j)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp
  have hf_adj : (fderiv ℝ (sphereStokesDL y₀ r μ) x).adjoint v =
      r ^ 2 • ∑ j : Fin 3, ∫ z : S², g j z • ((DU j (x, seSphereMap y₀ r z)).adjoint v)
        ∂(volume : Measure ℝ³).toSphere := by
    have h1 := congrArg (fun L : ℝ³ →L[ℝ] ℝ³ ↦ adjApp L) hfd_u
    have h1' : (fderiv ℝ (sphereStokesDL y₀ r μ) x).adjoint v =
        r ^ 2 • ∑ j : Fin 3, adjApp (∫ z : S², g j z • DU j (x, seSphereMap y₀ r z)
          ∂(volume : Measure ℝ³).toSphere) := by
      simpa [adjApp, adjCLM, map_smul, map_sum] using h1
    rw [h1']; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← adjApp.integral_comp_comm (hDU_int j)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp [adjApp, adjCLM]
  have hint_P (j : Fin 3) : Integrable (fun z : S² ↦ g j z • (-(P j (x, seSphereMap y₀ r z) • v)))
      (volume : Measure ℝ³).toSphere :=
    (negSmulV.integrable_comp (hP_int j)).congr (Eventually.of_forall fun z ↦ by
      simp [negSmulV, smul_smul, smul_neg])
  have hint_D1 (j : Fin 3) : Integrable (fun z : S² ↦ g j z • (DU j (x, seSphereMap y₀ r z) v))
      (volume : Measure ℝ³).toSphere :=
    (ContinuousLinearMap.apply ℝ ℝ³ v).integrable_comp (hDU_int j)
  have hint_D2 (j : Fin 3) : Integrable (fun z : S² ↦
      g j z • ((DU j (x, seSphereMap y₀ r z)).adjoint v)) (volume : Measure ℝ³).toSphere :=
    (adjApp.integrable_comp (hDU_int j)).congr (Eventually.of_forall fun z ↦ by
      simp [adjApp, adjCLM])
  rw [cauchyStress_apply, one_smul, hp_smul, hf_app, hf_adj, ← smul_add, ← smul_add,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h12 : ∫ z : S², g j z • (DU j (x, seSphereMap y₀ r z) v) +
      g j z • ((DU j (x, seSphereMap y₀ r z)).adjoint v) ∂(volume : Measure ℝ³).toSphere =
      (∫ z : S², g j z • (DU j (x, seSphereMap y₀ r z) v) ∂(volume : Measure ℝ³).toSphere) +
      (∫ z : S², g j z • ((DU j (x, seSphereMap y₀ r z)).adjoint v)
        ∂(volume : Measure ℝ³).toSphere) :=
    integral_add (hint_D1 j) (hint_D2 j)
  have h123 : ∫ z : S², g j z • (-(P j (x, seSphereMap y₀ r z) • v)) +
      (g j z • (DU j (x, seSphereMap y₀ r z) v) +
        g j z • ((DU j (x, seSphereMap y₀ r z)).adjoint v))
        ∂(volume : Measure ℝ³).toSphere =
      (∫ z : S², g j z • (-(P j (x, seSphereMap y₀ r z) • v)) ∂(volume : Measure ℝ³).toSphere) +
      (∫ z : S², g j z • (DU j (x, seSphereMap y₀ r z) v) +
        g j z • ((DU j (x, seSphereMap y₀ r z)).adjoint v)
        ∂(volume : Measure ℝ³).toSphere) :=
    integral_add (hint_P j) ((hint_D1 j).add (hint_D2 j))
  rw [← h12, ← h123]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only [g, U, P, DU]
  rw [cauchyStress_apply, one_smul, smul_add, smul_add]

private lemma continuous_cauchyStress_stresslet_prod_se (y₀ c₀ : ℝ³) {r R' : ℝ} (hr : 0 < r)
    (hsep : ‖y₀ - c₀‖ + r < R') (j : Fin 3) :
    Continuous (fun p : S² × S² ↦
      cauchyStress 1
        (fun x ↦ stressletKernel x (seSphereMap y₀ r p.2)
          (particleNormal y₀ r (seSphereMap y₀ r p.2)) (EuclideanSpace.single j 1))
        (fun x ↦ stressletPress x (seSphereMap y₀ r p.2)
          (particleNormal y₀ r (seSphereMap y₀ r p.2)) (EuclideanSpace.single j 1))
        (seSphereMap c₀ R' p.1) (particleNormal c₀ R' (seSphereMap c₀ R' p.1))) := by
  have hR' : 0 < R' := by linarith [norm_nonneg (y₀ - c₀)]
  let mapW : S² → ℝ³ := seSphereMap c₀ R'
  let mapZ : S² → ℝ³ := seSphereMap y₀ r
  have hmW : Continuous mapW := continuous_seSphereMap c₀ R'
  have hmZ : Continuous mapZ := continuous_seSphereMap y₀ r
  have hnormW : Continuous fun w : S² ↦ particleNormal c₀ R' (mapW w) := by
    have heq : (fun w : S² ↦ particleNormal c₀ R' (mapW w)) = fun w : S² ↦ (w : ℝ³) :=
      funext fun w ↦ by
        simp [mapW, seSphereMap, particleNormal_def, add_sub_cancel_left, smul_smul,
          inv_mul_cancel₀ hR'.ne']
    rw [heq]; exact continuous_subtype_val
  let U : ℝ³ × ℝ³ → ℝ³ := fun q ↦
    stressletKernel q.1 q.2 (particleNormal y₀ r q.2) (EuclideanSpace.single j 1)
  let P : ℝ³ × ℝ³ → ℝ := fun q ↦
    stressletPress q.1 q.2 (particleNormal y₀ r q.2) (EuclideanSpace.single j 1)
  let DU : ℝ³ × ℝ³ → (ℝ³ →L[ℝ] ℝ³) := fun q ↦ fderiv ℝ (fun w ↦ U (w, q.2)) q.1
  have hU_cd : ContDiffOn ℝ ∞ U seOffDiagPairs :=
    contDiffOn_stressletKernel_prod_se y₀ r (EuclideanSpace.single j 1)
  have hP_cd : ContDiffOn ℝ ∞ P seOffDiagPairs :=
    contDiffOn_stressletPress_prod_se y₀ r (EuclideanSpace.single j 1)
  have hDU_cont : ContinuousOn DU seOffDiagPairs :=
    (((hU_cd.of_le (by simp)).fderiv_partial_of_isOpen (m := 0)
      isOpen_seOffDiagPairs).continuousOn)
  have hpair_cont : Continuous fun p : S² × S² ↦ (mapW p.1, mapZ p.2) :=
    (hmW.comp continuous_fst).prodMk (hmZ.comp continuous_snd)
  have hpair_mem : ∀ p : S² × S², (mapW p.1, mapZ p.2) ∈ seOffDiagPairs := fun p ↦
    sphere_enclosing_ne_of_pos hr hsep p.1 p.2
  have hP_cont : Continuous fun p : S² × S² ↦ P (mapW p.1, mapZ p.2) :=
    hP_cd.continuousOn.comp_continuous hpair_cont hpair_mem
  have hDU_c : Continuous fun p : S² × S² ↦ DU (mapW p.1, mapZ p.2) :=
    hDU_cont.comp_continuous hpair_cont hpair_mem
  let adjCLM : (ℝ³ →L[ℝ] ℝ³) →L[ℝ] (ℝ³ →L[ℝ] ℝ³) :=
    { toFun := ContinuousLinearMap.adjoint
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ by simp
      cont := ContinuousLinearMap.adjoint.continuous }
  have heq : (fun p : S² × S² ↦
      cauchyStress 1
        (fun x ↦ stressletKernel x (mapZ p.2) (particleNormal y₀ r (mapZ p.2))
          (EuclideanSpace.single j 1))
        (fun x ↦ stressletPress x (mapZ p.2) (particleNormal y₀ r (mapZ p.2))
          (EuclideanSpace.single j 1))
        (mapW p.1) (particleNormal c₀ R' (mapW p.1))) =
      fun p : S² × S² ↦ -(P (mapW p.1, mapZ p.2) • particleNormal c₀ R' (mapW p.1)) +
        (DU (mapW p.1, mapZ p.2) (particleNormal c₀ R' (mapW p.1)) +
          adjCLM (DU (mapW p.1, mapZ p.2)) (particleNormal c₀ R' (mapW p.1))) :=
    funext fun p ↦ by rw [cauchyStress_apply, one_smul]; rfl
  change Continuous (fun p : S² × S² ↦
    cauchyStress 1
      (fun x ↦ stressletKernel x (mapZ p.2) (particleNormal y₀ r (mapZ p.2))
        (EuclideanSpace.single j 1))
      (fun x ↦ stressletPress x (mapZ p.2) (particleNormal y₀ r (mapZ p.2))
        (EuclideanSpace.single j 1))
      (mapW p.1) (particleNormal c₀ R' (mapW p.1)))
  rw [heq]
  exact ((hP_cont.smul (hnormW.comp continuous_fst)).neg).add
    ((hDU_c.clm_apply (hnormW.comp continuous_fst)).add
      ((adjCLM.continuous.comp hDU_c).clm_apply (hnormW.comp continuous_fst)))

private lemma integrable_cauchyStress_stresslet_prod_se (y₀ c₀ : ℝ³) {r R' : ℝ} (hr : 0 < r)
    (hsep : ‖y₀ - c₀‖ + r < R') {μ : ℝ³ → ℝ³} (hμ : ContinuousOn μ (Metric.sphere y₀ r))
    (j : Fin 3) :
    let mapW : S² → ℝ³ := seSphereMap c₀ R'
    let mapZ : S² → ℝ³ := seSphereMap y₀ r
    Integrable (fun p : S² × S² ↦ μ (mapZ p.2) j •
      cauchyStress 1
        (fun x ↦ stressletKernel x (mapZ p.2) (particleNormal y₀ r (mapZ p.2))
          (EuclideanSpace.single j 1))
        (fun x ↦ stressletPress x (mapZ p.2) (particleNormal y₀ r (mapZ p.2))
          (EuclideanSpace.single j 1))
        (mapW p.1) (particleNormal c₀ R' (mapW p.1)))
      (((volume : Measure ℝ³).toSphere).prod ((volume : Measure ℝ³).toSphere)) := by
  have hmZ : Continuous (seSphereMap y₀ r) := continuous_seSphereMap y₀ r
  have hμZ : Continuous fun z : S² ↦ μ (seSphereMap y₀ r z) j :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
      (hμ.comp_continuous hmZ (seSphereMap_mem_sphere y₀ hr.le))
  exact ((hμZ.comp continuous_snd).smul
    (continuous_cauchyStress_stresslet_prod_se y₀ c₀ hr hsep j)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Net hydrodynamic force of `sphereStokesDL y₀ r μ` across any strictly enclosing sphere
`S(c₀, R')` vanishes. -/
theorem netForce_sphereStokesDL_enclosing_sphere (y₀ c₀ : ℝ³) {r R' : ℝ} (hr : 0 < r)
    (hsep : ‖y₀ - c₀‖ + r < R') {μ : ℝ³ → ℝ³} (hμ : ContinuousOn μ (Metric.sphere y₀ r)) :
    netForce (cauchyStress 1 (sphereStokesDL y₀ r μ) (sphereStokesDLPress y₀ r μ)) c₀ R' = 0 := by
  have hR' : 0 < R' := by linarith [norm_nonneg (y₀ - c₀)]
  let mapW : S² → ℝ³ := seSphereMap c₀ R'
  let mapZ : S² → ℝ³ := seSphereMap y₀ r
  let F : Fin 3 → S² → S² → ℝ³ := fun j w z ↦
    μ (mapZ z) j • cauchyStress 1
      (fun x ↦ stressletKernel x (mapZ z) (particleNormal y₀ r (mapZ z))
        (EuclideanSpace.single j 1))
      (fun x ↦ stressletPress x (mapZ z) (particleNormal y₀ r (mapZ z))
        (EuclideanSpace.single j 1))
      (mapW w) (particleNormal c₀ R' (mapW w))
  have hF_int (j : Fin 3) : Integrable (Function.uncurry (F j))
      (((volume : Measure ℝ³).toSphere).prod ((volume : Measure ℝ³).toSphere)) :=
    integrable_cauchyStress_stresslet_prod_se y₀ c₀ hr hsep hμ j
  have hF_w (j : Fin 3) : Integrable
      (fun w : S² ↦ ∫ z : S², F j w z ∂(volume : Measure ℝ³).toSphere)
      (volume : Measure ℝ³).toSphere :=
    (hF_int j).integral_prod_left
  have hLHS : netForce (cauchyStress 1 (sphereStokesDL y₀ r μ) (sphereStokesDLPress y₀ r μ)) c₀ R' =
      (R' ^ 2 * r ^ 2) • ∑ j : Fin 3, ∫ w : S², ∫ z : S², F j w z
        ∂(volume : Measure ℝ³).toSphere ∂(volume : Measure ℝ³).toSphere := by
    rw [netForce_def, sphereIntegral_def]
    have hpt : ∀ w : S², cauchyStress 1 (sphereStokesDL y₀ r μ) (sphereStokesDLPress y₀ r μ)
        (mapW w) (particleNormal c₀ R' (mapW w)) =
        r ^ 2 • ∑ j : Fin 3, ∫ z : S², F j w z ∂(volume : Measure ℝ³).toSphere := fun w ↦
      sphereStokesDL_fderiv_cauchyStress_on_enclosing y₀ c₀ hr hsep hμ (mapW w)
        (seSphereMap_mem_sphere c₀ hR'.le w) (particleNormal c₀ R' (mapW w))
    simp only [show ∀ w : S², c₀ + R' • (w : ℝ³) = mapW w from fun _ ↦ rfl]
    simp_rw [hpt, integral_smul, integral_finset_sum_se Finset.univ fun j _ ↦ hF_w j, smul_smul]
  rw [hLHS]
  suffices hzero : ∀ j : Fin 3, ∫ w : S², ∫ z : S², F j w z
      ∂(volume : Measure ℝ³).toSphere ∂(volume : Measure ℝ³).toSphere = 0 by
    simp [hzero]
  intro j
  rw [MeasureTheory.integral_integral_swap (hF_int j)]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun z ↦ ?_)
  rw [Pi.zero_apply]
  dsimp only [F]
  rw [integral_smul]
  suffices hinner : ∫ w : S², cauchyStress 1
      (fun x ↦ stressletKernel x (mapZ z) (particleNormal y₀ r (mapZ z))
        (EuclideanSpace.single j 1))
      (fun x ↦ stressletPress x (mapZ z) (particleNormal y₀ r (mapZ z))
        (EuclideanSpace.single j 1))
      (mapW w) (particleNormal c₀ R' (mapW w)) ∂(volume : Measure ℝ³).toSphere = 0 by
    rw [hinner, smul_zero]
  let y : ℝ³ := mapZ z
  let a : ℝ³ := particleNormal y₀ r y
  let b : ℝ³ := EuclideanSpace.single j (1 : ℝ)
  obtain ⟨hε, hsep_y, hsub_y⟩ := enclosing_eccentricAnnulus_props y₀ c₀ hr hsep z
  have hnf := netForce_eq_of_eccentricAnnulus hε hsep_y isOpen_ne hsub_y
    (isHomogeneousStokesOn_stressletKernel y a b)
  rw [netForce_stresslet_sphere y a b hε, netForce_def, sphereIntegral_def] at hnf
  exact (smul_eq_zero.mp hnf).resolve_left (pow_ne_zero 2 hR'.ne')

/-- Net hydrodynamic torque of `sphereStokesDL y₀ r μ` about `c₀` across any strictly enclosing
sphere `S(c₀, R')` vanishes. -/
theorem netTorque_sphereStokesDL_enclosing_sphere (y₀ c₀ : ℝ³) {r R' : ℝ} (hr : 0 < r)
    (hsep : ‖y₀ - c₀‖ + r < R') {μ : ℝ³ → ℝ³} (hμ : ContinuousOn μ (Metric.sphere y₀ r)) :
    netTorque (cauchyStress 1 (sphereStokesDL y₀ r μ) (sphereStokesDLPress y₀ r μ)) c₀ R' = 0 := by
  have hR' : 0 < R' := by linarith [norm_nonneg (y₀ - c₀)]
  let mapW : S² → ℝ³ := seSphereMap c₀ R'
  let mapZ : S² → ℝ³ := seSphereMap y₀ r
  let T : Fin 3 → S² → S² → ℝ³ := fun j w z ↦
    μ (mapZ z) j • cross3 (R' • (w : ℝ³)) (cauchyStress 1
      (fun x ↦ stressletKernel x (mapZ z) (particleNormal y₀ r (mapZ z))
        (EuclideanSpace.single j 1))
      (fun x ↦ stressletPress x (mapZ z) (particleNormal y₀ r (mapZ z))
        (EuclideanSpace.single j 1))
      (mapW w) (particleNormal c₀ R' (mapW w)))
  have hT_int (j : Fin 3) : Integrable (Function.uncurry (T j))
      (((volume : Measure ℝ³).toSphere).prod ((volume : Measure ℝ³).toSphere)) := by
    have hσ_cont := continuous_cauchyStress_stresslet_prod_se y₀ c₀ hr hsep j
    have hK_cont : Continuous (fun p : S² × S² ↦
        cross3 (R' • (p.1 : ℝ³)) (cauchyStress 1
          (fun x ↦ stressletKernel x (mapZ p.2) (particleNormal y₀ r (mapZ p.2))
            (EuclideanSpace.single j 1))
          (fun x ↦ stressletPress x (mapZ p.2) (particleNormal y₀ r (mapZ p.2))
            (EuclideanSpace.single j 1))
          (mapW p.1) (particleNormal c₀ R' (mapW p.1)))) := by
      have heq_c : (fun p : S² × S² ↦ cross3 (R' • (p.1 : ℝ³)) (cauchyStress 1
          (fun x ↦ stressletKernel x (mapZ p.2) (particleNormal y₀ r (mapZ p.2))
            (EuclideanSpace.single j 1))
          (fun x ↦ stressletPress x (mapZ p.2) (particleNormal y₀ r (mapZ p.2))
            (EuclideanSpace.single j 1))
          (mapW p.1) (particleNormal c₀ R' (mapW p.1)))) =
          fun p ↦ WithLp.toLp 2 (crossProduct (R' • (p.1 : ℝ³)).ofLp
            ((cauchyStress 1
              (fun x ↦ stressletKernel x (mapZ p.2) (particleNormal y₀ r (mapZ p.2))
                (EuclideanSpace.single j 1))
              (fun x ↦ stressletPress x (mapZ p.2) (particleNormal y₀ r (mapZ p.2))
                (EuclideanSpace.single j 1))
              (mapW p.1) (particleNormal c₀ R' (mapW p.1))).ofLp)) :=
        funext fun p ↦ InnerProductGeometry.cross3_def _ _
      have hfst_cont : Continuous fun p : S² × S² ↦ R' • (p.1 : ℝ³) :=
        (continuous_subtype_val.comp continuous_fst).const_smul R'
      rw [heq_c]; fun_prop
    have hmZ : Continuous mapZ := continuous_seSphereMap y₀ r
    have hμZ : Continuous fun z : S² ↦ μ (mapZ z) j :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
        (hμ.comp_continuous hmZ (seSphereMap_mem_sphere y₀ hr.le))
    exact ((hμZ.comp continuous_snd).smul hK_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hT_w (j : Fin 3) : Integrable
      (fun w : S² ↦ ∫ z : S², T j w z ∂(volume : Measure ℝ³).toSphere)
      (volume : Measure ℝ³).toSphere :=
    (hT_int j).integral_prod_left
  have hLHS : netTorque (cauchyStress 1 (sphereStokesDL y₀ r μ) (sphereStokesDLPress y₀ r μ))
        c₀ R' =
      (R' ^ 2 * r ^ 2) • ∑ j : Fin 3, ∫ w : S², ∫ z : S², T j w z
        ∂(volume : Measure ℝ³).toSphere ∂(volume : Measure ℝ³).toSphere := by
    rw [netTorque_def, sphereIntegral_def]
    have hpt : ∀ w : S², cross3 ((mapW w) - c₀)
        (cauchyStress 1 (sphereStokesDL y₀ r μ) (sphereStokesDLPress y₀ r μ)
          (mapW w) (particleNormal c₀ R' (mapW w))) =
        r ^ 2 • ∑ j : Fin 3, ∫ z : S², T j w z ∂(volume : Measure ℝ³).toSphere := fun w ↦ by
      have hcs := sphereStokesDL_fderiv_cauchyStress_on_enclosing y₀ c₀ hr hsep hμ (mapW w)
        (seSphereMap_mem_sphere c₀ hR'.le w) (particleNormal c₀ R' (mapW w))
      have hdiff : mapW w - c₀ = R' • (w : ℝ³) := add_sub_cancel_left c₀ (R' • (w : ℝ³))
      rw [hdiff, hcs]
      change cross3CLM_se (R' • (w : ℝ³)) (r ^ 2 • ∑ j : Fin 3, _) = _
      rw [map_smul, map_sum]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      let Fz : S² → ℝ³ := fun z ↦ μ (mapZ z) j • cauchyStress 1
        (fun x ↦ stressletKernel x (mapZ z) (particleNormal y₀ r (mapZ z))
          (EuclideanSpace.single j 1))
        (fun x ↦ stressletPress x (mapZ z) (particleNormal y₀ r (mapZ z))
          (EuclideanSpace.single j 1))
        (mapW w) (particleNormal c₀ R' (mapW w))
      have hFz_int : Integrable Fz (volume : Measure ℝ³).toSphere := by
        have hmZ : Continuous mapZ := continuous_seSphereMap y₀ r
        have hμZ : Continuous fun z : S² ↦ μ (mapZ z) j :=
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
            (hμ.comp_continuous hmZ (seSphereMap_mem_sphere y₀ hr.le))
        have hσ_z : Continuous fun z : S² ↦ cauchyStress 1
            (fun x ↦ stressletKernel x (mapZ z) (particleNormal y₀ r (mapZ z))
              (EuclideanSpace.single j 1))
            (fun x ↦ stressletPress x (mapZ z) (particleNormal y₀ r (mapZ z))
              (EuclideanSpace.single j 1))
            (mapW w) (particleNormal c₀ R' (mapW w)) :=
          (continuous_cauchyStress_stresslet_prod_se y₀ c₀ hr hsep j).comp
            (continuous_const.prodMk continuous_id)
        exact integrable_toSphere_of_continuous_se (hμZ.smul hσ_z)
      rw [← (cross3CLM_se (R' • (w : ℝ³))).integral_comp_comm hFz_int]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only [Fz, T]
      change cross3 (R' • (w : ℝ³)) (μ (mapZ z) j • _) = _
      rw [InnerProductGeometry.cross3_smul_right]
    simp only [show ∀ w : S², c₀ + R' • (w : ℝ³) = mapW w from fun _ ↦ rfl]
    simp_rw [hpt, integral_smul, integral_finset_sum_se Finset.univ fun j _ ↦ hT_w j, smul_smul]
  rw [hLHS]
  suffices hzero : ∀ j : Fin 3, ∫ w : S², ∫ z : S², T j w z
      ∂(volume : Measure ℝ³).toSphere ∂(volume : Measure ℝ³).toSphere = 0 by
    simp [hzero]
  intro j
  rw [MeasureTheory.integral_integral_swap (hT_int j)]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun z ↦ ?_)
  rw [Pi.zero_apply]
  dsimp only [T]
  rw [integral_smul]
  suffices hinner : ∫ w : S², cross3 (R' • (w : ℝ³)) (cauchyStress 1
      (fun x ↦ stressletKernel x (mapZ z) (particleNormal y₀ r (mapZ z))
        (EuclideanSpace.single j 1))
      (fun x ↦ stressletPress x (mapZ z) (particleNormal y₀ r (mapZ z))
        (EuclideanSpace.single j 1))
      (mapW w) (particleNormal c₀ R' (mapW w))) ∂(volume : Measure ℝ³).toSphere = 0 by
    rw [hinner, smul_zero]
  let y : ℝ³ := mapZ z
  let a : ℝ³ := particleNormal y₀ r y
  let b : ℝ³ := EuclideanSpace.single j (1 : ℝ)
  obtain ⟨hε, hsep_y, hsub_y⟩ := enclosing_eccentricAnnulus_props y₀ c₀ hr hsep z
  have hnt := netTorque_eq_of_eccentricAnnulus hε hsep_y isOpen_ne hsub_y
    (isHomogeneousStokesOn_stressletKernel y a b)
  rw [netTorque_stresslet_sphere y a b hε, netForce_stresslet_sphere y a b hε,
    InnerProductGeometry.cross3_zero_right, add_zero, netTorque_def, sphereIntegral_def] at hnt
  simp_rw [add_sub_cancel_left] at hnt
  dsimp only [y, a, b, mapW, seSphereMap]
  exact (smul_eq_zero.mp hnt).resolve_left (pow_ne_zero 2 hR'.ne')

end EnclosingSphereConservation

end Papers.arxiv_2104_14068

end
