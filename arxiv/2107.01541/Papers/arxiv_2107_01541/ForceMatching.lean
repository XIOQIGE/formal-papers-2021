module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Kunze, "A second look at the Kurth
   solution in galactic dynamics", arXiv:2107.01541, https://arxiv.org/abs/2107.01541 (Kinetic
   and Related Models, DOI: 10.3934/krm.2021028). Original paper copyright (c) 2021 Markus Kunze,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original author is implied. See
   README.md.
-/

public import Papers.arxiv_2107_01541.HamiltonianJacobian

import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates

/-!
# Planar Change of Variables and Radial Poisson Force Matching

Formalizes the Section 2 planar change-of-variables and radial Newtonian force-matching arguments
in Markus Kunze, *A second look at the Kurth solution in galactic dynamics* (`arXiv:2107.01541`):

1. **Connected-slice image identification on general open preconnected radial intervals**:
   `Papers.«arxiv-2107.01541».image_Ioo_eq_Ioo_of_strictMono_tendsto`,
   `Papers.«arxiv-2107.01541».image_inter_support_eq_of_slice_connected`, and
   `Papers.«arxiv-2107.01541».image_inter_support_eq_of_radial_ode` on an arbitrary open
   preconnected radial set `I ⊆ (0, ∞)` (accommodating both bounded-support states like `Q_K`
   with `I = (0, 1)` and unbounded-support steady states like the Plummer sphere with
   `I = (0, ∞)`).
2. **Unit-Jacobian 2D change of variables & radial force matching**:
   `Papers.«arxiv-2107.01541».lintegral_radial_prod_change_of_vars`,
   `Papers.«arxiv-2107.01541».integrableOn_radial_prod_comp_iff`,
   `Papers.«arxiv-2107.01541».integral_radial_prod_change_of_vars`,
   `Papers.«arxiv-2107.01541».radial_poisson_flux_ratio_eq`, and
   `Papers.«arxiv-2107.01541».deriv_uF_eq_ratio_mul_deriv_uQ`.

## Main declarations

* `Papers.«arxiv-2107.01541».image_Ioo_eq_Ioo_of_strictMono_tendsto`,
  `Papers.«arxiv-2107.01541».image_inter_support_eq_of_slice_connected`,
  `Papers.«arxiv-2107.01541».image_inter_support_eq_of_radial_ode`,
  `Papers.«arxiv-2107.01541».lintegral_radial_prod_change_of_vars`,
  `Papers.«arxiv-2107.01541».integrableOn_radial_prod_comp_iff`,
  `Papers.«arxiv-2107.01541».integral_radial_prod_change_of_vars`,
  `Papers.«arxiv-2107.01541».radial_poisson_flux_ratio_eq`,
  `Papers.«arxiv-2107.01541».deriv_uF_eq_ratio_mul_deriv_uQ`.

## Source correspondence

* `main.tex` Section 2: `\label{Ust_lsg}`, `\label{gema}`,
  `\label{glas1}`, `\label{glas2}`, `\label{umd}` (lines 361-373, 453-509).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2107_01541

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Laplacian NNReal Real RealInnerProductSpace Topology

/-! ### Planar Change of Variables and Potential Force Matching -/

section PlanarChangeOfVariables

/-- A strictly monotone continuous map on `(0, ∞)` with limit `0` at `0+` maps `(0, r_tilde)`
onto `(0, φ r_tilde)`. -/
theorem image_Ioo_eq_Ioo_of_strictMono_tendsto {φ : ℝ → ℝ}
    (hmono : StrictMonoOn φ (Set.Ioi 0)) (hcont : ContinuousOn φ (Set.Ioi 0))
    (hlim : Tendsto φ (𝓝[>] 0) (𝓝 0)) {r_tilde : ℝ} (hr : 0 < r_tilde) :
    0 < φ r_tilde ∧ φ '' Set.Ioo 0 r_tilde = Set.Ioo 0 (φ r_tilde) := by
  have hpos_all : ∀ r ∈ Set.Ioi (0 : ℝ), 0 < φ r := fun r hr_pos ↦ by
    have hle : 0 ≤ φ (r / 2) := le_of_tendsto_of_tendsto hlim tendsto_const_nhds
      (Filter.Eventually.mono (Ioo_mem_nhdsGT (half_pos hr_pos)) fun δ hδ ↦
        (hmono hδ.1 (half_pos hr_pos) hδ.2).le)
    exact hle.trans_lt (hmono (half_pos hr_pos) hr_pos (half_lt_self hr_pos))
  refine ⟨hpos_all r_tilde hr, Set.ext fun R' ↦ ⟨fun ⟨r, ⟨hr0, hrt⟩, h⟩ ↦ h ▸
      ⟨hpos_all r hr0, hmono hr0 hr hrt⟩, fun ⟨hR0, hRt⟩ ↦ ?_⟩⟩
  obtain ⟨δ, hδ_lt, hδ_mem⟩ := (((tendsto_order.1 hlim).2 R' hR0).and (Ioo_mem_nhdsGT hr)).exists
  obtain ⟨r, hr_icc, hr_eq⟩ := intermediate_value_Icc hδ_mem.2.le
    (hcont.mono fun s hs ↦ hδ_mem.1.trans_le hs.1) ⟨hδ_lt.le, hRt.le⟩
  rcases eq_or_lt_of_le hr_icc.1 with rfl | hlt1
  · exact absurd hr_eq hδ_lt.ne
  rcases eq_or_lt_of_le hr_icc.2 with rfl | hlt2
  · exact absurd hr_eq hRt.ne'
  exact ⟨r, ⟨hδ_mem.1.trans hlt1, hlt2⟩, hr_eq⟩

private lemma isPreconnected_of_connected_vertical_slices {S : Set (ℝ × ℝ)} {I : Set ℝ}
    (hI_conn : IsPreconnected I) (hS_open : IsOpen S) (hS_sub : S ⊆ I ×ˢ Set.univ)
    (hS_slice : ∀ R' ∈ I,
      ({P' : ℝ | (R', P') ∈ S}).Nonempty ∧ IsPreconnected {P' : ℝ | (R', P') ∈ S}) :
    IsPreconnected S := by
  intro U V hU hV hSUV ⟨⟨R', P'⟩, hS1, hU1⟩ ⟨⟨R'', P''⟩, hS2, hV2⟩
  have hI_sub : I ⊆ Prod.fst '' (S ∩ U) ∪ Prod.fst '' (S ∩ V) := fun R₁ hR₁ ↦ by
    obtain ⟨P₁, hP₁⟩ := (hS_slice R₁ hR₁).1
    exact (hSUV hP₁).imp (fun h ↦ ⟨(R₁, P₁), ⟨hP₁, h⟩, rfl⟩) (fun h ↦ ⟨(R₁, P₁), ⟨hP₁, h⟩, rfl⟩)
  obtain ⟨R₀', hR'_mem, ⟨⟨_, P1⟩, ⟨hS1', hU1'⟩, hr1⟩, ⟨⟨_, P2⟩, ⟨hS2', hV2'⟩, hr2⟩⟩ :=
    hI_conn _ _ (isOpenMap_fst _ (hS_open.inter hU))
      (isOpenMap_fst _ (hS_open.inter hV)) hI_sub
      ⟨R', (hS_sub hS1).1, ⟨(R', P'), ⟨hS1, hU1⟩, rfl⟩⟩
      ⟨R'', (hS_sub hS2).1, ⟨(R'', P''), ⟨hS2, hV2⟩, rfl⟩⟩
  dsimp only at hr1 hr2; rw [hr1] at hS1' hU1'; rw [hr2] at hS2' hV2'
  obtain ⟨P₀', hP'S, hP'U, hP'V⟩ := (hS_slice R₀' hR'_mem).2 {P' : ℝ | (R₀', P') ∈ U}
    {P' : ℝ | (R₀', P') ∈ V} (hU.preimage (continuous_const.prodMk continuous_id))
    (hV.preimage (continuous_const.prodMk continuous_id))
    (fun _ h ↦ hSUV h) ⟨P1, hS1', hU1'⟩ ⟨P2, hS2', hV2'⟩
  exact ⟨(R₀', P₀'), hP'S, hP'U, hP'V⟩

private lemma hasStrictFDerivAt_invFunOn_planar {Z : ℝ × ℝ → ℝ × ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hZ_c1 : ContDiffOn ℝ 1 Z D) (hZ_bij : Set.BijOn Z D D)
    (hZ_det : ∀ q ∈ D, (fderiv ℝ Z q).toLinearMap.det ≠ 0) {w : ℝ × ℝ} (hw : w ∈ D) :
    HasStrictFDerivAt (Function.invFunOn Z D)
      (((fderiv ℝ Z (Function.invFunOn Z D w)).toContinuousLinearEquivOfDetNeZero
        (hZ_det _ (Function.invFunOn_mem (hZ_bij.surjOn hw)))).symm : ℝ × ℝ →L[ℝ] ℝ × ℝ) w := by
  let q := Function.invFunOn Z D w
  have hq := Function.invFunOn_mem (hZ_bij.surjOn hw)
  have hZq := Function.invFunOn_eq (hZ_bij.surjOn hw)
  let L := (fderiv ℝ Z q).toContinuousLinearEquivOfDetNeZero (hZ_det q hq)
  have hfL : HasStrictFDerivAt Z (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) q :=
    (hZ_c1.contDiffAt (hD.mem_nhds hq)).hasStrictFDerivAt_fderiv one_ne_zero
  have h_inv_eq : Function.invFunOn Z D =ᶠ[𝓝 w] hfL.localInverse Z L q := by
    have hr := hfL.eventually_right_inverse; have htend := hfL.localInverse_tendsto
    rw [hZq] at hr htend
    filter_upwards [hD.mem_nhds hw, hr, htend.eventually (hD.mem_nhds hq)] with y hyD hy_eq hy_inD
    exact hZ_bij.injOn (Function.invFunOn_mem (hZ_bij.surjOn hyD)) hy_inD
      ((Function.invFunOn_eq (hZ_bij.surjOn hyD)).trans hy_eq.symm)
  have hloc := hfL.to_localInverse; rw [hZq] at hloc
  exact hloc.congr_of_eventuallyEq h_inv_eq.symm

private lemma fderiv_det_ne_zero_of_jacobianDet2 {R P : ℝ → ℝ → ℝ → ℝ} {t : ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hZ_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) D)
    (hZ_det : ∀ q ∈ D, jacobianDet2 R P t q.1 q.2 ≠ 0) :
    ∀ q ∈ D, (fderiv ℝ (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) q).toLinearMap.det ≠ 0 :=
  fun q hq ↦ by
    have hZq := (hZ_c1.contDiffAt (hD.mem_nhds hq)).differentiableAt one_ne_zero
    rw [det_fderiv_prodMk_eq_jacobianDet2 hZq.fst hZq.snd]; exact hZ_det q hq

private lemma invFunOn_fst_partials {R P : ℝ → ℝ → ℝ → ℝ} {t : ℝ} {S_Q : Set (ℝ × ℝ)}
    (hZ_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) (Set.Ioi 0 ×ˢ Set.univ))
    (hZ_bij : Set.BijOn (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2))
      (Set.Ioi 0 ×ˢ Set.univ) (Set.Ioi 0 ×ˢ Set.univ))
    (hdet : ∀ q ∈ Set.Ioi 0 ×ˢ Set.univ,
      (fderiv ℝ (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) q).toLinearMap.det ≠ 0)
    (hR_fst : ∀ q ∈ Set.Ioi 0 ×ˢ Set.univ, (R t q.1 q.2, P t q.1 q.2) ∈ S_Q →
      0 < partialFst (fun x ↦ R t x.1 x.2) q)
    (hR_snd : ∀ q ∈ Set.Ioi 0 ×ˢ Set.univ, (R t q.1 q.2, P t q.1 q.2) ∈ S_Q →
      partialSnd (fun x ↦ R t x.1 x.2) q = 0)
    {w : ℝ × ℝ} (hwD : w ∈ Set.Ioi 0 ×ˢ Set.univ) (hwS : w ∈ S_Q) :
    let Z : ℝ × ℝ → ℝ × ℝ := fun q ↦ (R t q.1 q.2, P t q.1 q.2)
    let Zinv := Function.invFunOn Z (Set.Ioi 0 ×ˢ Set.univ)
    partialSnd (fun p ↦ (Zinv p).1) w = 0 ∧ (fderiv ℝ (fun p ↦ (Zinv p).1) w) (1, 0) =
      (partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (Zinv w))⁻¹ := by
  let D : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.univ
  let Z : ℝ × ℝ → ℝ × ℝ := fun q ↦ (R t q.1 q.2, P t q.1 q.2)
  let q := Function.invFunOn Z D w
  have hD : IsOpen D := isOpen_Ioi.prod isOpen_univ
  have hqD : q ∈ D := Function.invFunOn_mem (hZ_bij.surjOn hwD)
  have hZq : Z q = w := Function.invFunOn_eq (hZ_bij.surjOn hwD)
  have hqS : (R t q.1 q.2, P t q.1 q.2) ∈ S_Q := by change Z q ∈ S_Q; rw [hZq]; exact hwS
  have hq_diff := (hZ_c1.contDiffAt (hD.mem_nhds hqD)).differentiableAt one_ne_zero
  let L := (fderiv ℝ Z q).toContinuousLinearEquivOfDetNeZero (hdet q hqD)
  have hL_fst : ∀ v : ℝ × ℝ, (L v).1 = partialFst (fun x ↦ R t x.1 x.2) q * v.1 := fun v ↦ by
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    have h1 : (fderiv ℝ (fun x ↦ R t x.1 x.2) q) v =
        partialFst (fun x ↦ R t x.1 x.2) q * v.1 := by
      conv_lhs => rw [hv, map_add, map_smul, map_smul, ← hq_diff.fst.hasFDerivAt.partialFst_eq,
        ← hq_diff.fst.hasFDerivAt.partialSnd_eq, hR_snd q hqD hqS]
      simp [mul_comm]
    change (fderiv ℝ Z q v).1 = _
    rw [(hq_diff.fst.hasFDerivAt.prodMk hq_diff.snd.hasFDerivAt).fderiv]; exact h1
  have ha : partialFst (fun x ↦ R t x.1 x.2) q ≠ 0 := (hR_fst q hqD hqS).ne'
  have hmul : ∀ u : ℝ × ℝ, partialFst (fun x ↦ R t x.1 x.2) q * (L.symm u).1 = u.1 := fun u ↦ by
    rw [← hL_fst (L.symm u), L.apply_symm_apply]
  have hZinv_fst : HasFDerivAt (fun p ↦ (Function.invFunOn Z D p).1) _ w :=
    hasFDerivAt_fst.comp w (hasStrictFDerivAt_invFunOn_planar hD hZ_c1 hZ_bij hdet hwD).hasFDerivAt
  refine ⟨?_, ?_⟩
  · rw [hZinv_fst.partialSnd_eq]; exact (mul_eq_zero.mp (hmul (0, 1))).resolve_left ha
  · rw [hZinv_fst.fderiv]; exact eq_inv_of_mul_eq_one_right (hmul (1, 0))

private lemma exists_r_of_slice_connected {R P : ℝ → ℝ → ℝ → ℝ} {t : ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_pos : I ⊆ Set.Ioi 0)
    {S_Q : Set (ℝ × ℝ)} (hS_open : IsOpen S_Q) (hS_slice : ∀ R' ∈ I,
      ({P' : ℝ | (R', P') ∈ S_Q}).Nonempty ∧ IsPreconnected {P' : ℝ | (R', P') ∈ S_Q})
    (hZ_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) (Set.Ioi 0 ×ˢ Set.univ))
    (hZ_bij : Set.BijOn (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2))
      (Set.Ioi 0 ×ˢ Set.univ) (Set.Ioi 0 ×ˢ Set.univ))
    (hZ_det : ∀ q ∈ Set.Ioi 0 ×ˢ Set.univ, jacobianDet2 R P t q.1 q.2 ≠ 0)
    (hR_fst : ∀ q ∈ Set.Ioi 0 ×ˢ Set.univ, (R t q.1 q.2, P t q.1 q.2) ∈ S_Q →
      0 < partialFst (fun x ↦ R t x.1 x.2) q)
    (hR_snd : ∀ q ∈ Set.Ioi 0 ×ˢ Set.univ, (R t q.1 q.2, P t q.1 q.2) ∈ S_Q →
      partialSnd (fun x ↦ R t x.1 x.2) q = 0) :
    ∃ rOf : ℝ → ℝ, StrictMonoOn rOf I ∧ ∀ R' ∈ I, ∀ P',
      (R', P') ∈ S_Q → (Function.invFunOn (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2))
        (Set.Ioi 0 ×ˢ Set.univ) (R', P')).1 = rOf R' := by
  classical
  let D : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.univ
  let Z : ℝ × ℝ → ℝ × ℝ := fun q ↦ (R t q.1 q.2, P t q.1 q.2)
  let Zinv : ℝ × ℝ → ℝ × ℝ := Function.invFunOn Z D
  have hD : IsOpen D := isOpen_Ioi.prod isOpen_univ
  have hdet := fderiv_det_ne_zero_of_jacobianDet2 hD hZ_c1 hZ_det
  have hslice_const : ∀ R' ∈ I, ∀ P₁ P₂ : ℝ, (R', P₁) ∈ S_Q → (R', P₂) ∈ S_Q →
      (Zinv (R', P₁)).1 = (Zinv (R', P₂)).1 := fun R' hR' P₁ P₂ h1 h2 ↦
    (hS_open.preimage (continuous_const.prodMk continuous_id)).is_const_of_deriv_eq_zero
      (hS_slice R' hR').2 (f := fun P' ↦ (Zinv (R', P')).1)
      (fun P' _ ↦ (hasFDerivAt_fst.comp (R', P') (hasStrictFDerivAt_invFunOn_planar hD hZ_c1 hZ_bij
        hdet (⟨hI_pos hR', Set.mem_univ _⟩ : (R', P') ∈ D)).hasFDerivAt).hasDerivAt_snd
          |>.differentiableAt.differentiableWithinAt)
      (fun P' hP' ↦ (invFunOn_fst_partials hZ_c1 hZ_bij hdet hR_fst hR_snd
        (⟨hI_pos hR', Set.mem_univ _⟩ : (R', P') ∈ D) hP').1) h1 h2
  let rOf : ℝ → ℝ := fun R' ↦
    if h : R' ∈ I then (Zinv (R', (hS_slice R' h).1.some)).1 else 0
  have hrOf_eq : ∀ R' ∈ I, ∀ P', (R', P') ∈ S_Q → (Zinv (R', P')).1 = rOf R' := by
    intro R' hR' P' hP'; dsimp only [rOf]; split_ifs
    exact hslice_const R' hR' P' _ hP' (hS_slice R' hR').1.some_mem
  refine ⟨rOf, ?_, hrOf_eq⟩
  have hrOf_deriv : ∀ R' ∈ I, DifferentiableAt ℝ rOf R' ∧ 0 < deriv rOf R' := by
    intro R' hR'
    let P' := (hS_slice R' hR').1.some; have hP' := (hS_slice R' hR').1.some_mem
    have hwD : (R', P') ∈ D := ⟨hI_pos hR', Set.mem_univ _⟩
    have hev : rOf =ᶠ[𝓝 R'] fun x ↦ (Zinv (x, P')).1 := by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (hS_open.mem_nhds hP'), hI_open.mem_nhds hR'] with x hxS hxI
      exact (hrOf_eq x hxI P' hxS).symm
    have hZinv_fst : HasFDerivAt (fun p ↦ (Zinv p).1) _ (R', P') := hasFDerivAt_fst.comp (R', P')
      (hasStrictFDerivAt_invFunOn_planar hD hZ_c1 hZ_bij hdet hwD).hasFDerivAt
    have hd_rOf := hZinv_fst.hasDerivAt_fst.congr_of_eventuallyEq hev
    refine ⟨hd_rOf.differentiableAt, ?_⟩
    rw [hd_rOf.deriv, ← hZinv_fst.fderiv,
      (invFunOn_fst_partials hZ_c1 hZ_bij hdet hR_fst hR_snd hwD hP').2, inv_pos]
    exact hR_fst _ (Function.invFunOn_mem (hZ_bij.surjOn hwD)) (by
      change Z (Zinv (R', P')) ∈ S_Q; dsimp only [Z, Zinv]
      rw [Function.invFunOn_eq (hZ_bij.surjOn hwD)]; exact hP')
  have hI_conv : Convex ℝ I := (isPreconnected_iff_ordConnected.mp hI_conn).convex
  exact strictMonoOn_of_deriv_pos hI_conv
    (fun R' hR' ↦ (hrOf_deriv R' hR').1.continuousAt.continuousWithinAt)
    (fun R' hR' ↦ (hrOf_deriv R' (interior_subset hR')).2)

/-- **Connected-slice image identification**: under a `C¹` bijection `Z_t : (0, ∞) × ℝ → (0, ∞) × ℝ`
with nonvanishing Jacobian and `∂_r R > 0`, if `S_Q ⊆ I × ℝ` is open for an open preconnected
radial interval `I ⊆ (0, ∞)` containing `(0, δ₀)` (`δ₀ > 0`) with nonempty connected vertical
slices, `∂_{p_r} R = 0` on `Z_t⁻¹(S_Q)`, and a radial profile `R_slice` mapping `(0, r_tilde)`
onto `(0, R_top)` agrees with `R` on at least one point of each active fiber, then
`Z_t '' ((0, r_tilde) × ℝ) ∩ S_Q = ((0, R_top) × ℝ) ∩ S_Q`. -/
theorem image_inter_support_eq_of_slice_connected {R P : ℝ → ℝ → ℝ → ℝ}
    {t r_tilde R_top δ₀ : ℝ} {I : Set ℝ} {S_Q : Set (ℝ × ℝ)} {R_slice : ℝ → ℝ}
    (hr_tilde : 0 < r_tilde) (hδ₀ : 0 < δ₀) (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hI_pos : I ⊆ Set.Ioi 0) (hI_origin : Set.Ioo 0 δ₀ ⊆ I)
    (hS_open : IsOpen S_Q) (hS_sub : S_Q ⊆ I ×ˢ Set.univ)
    (hS_slice : ∀ R' ∈ I,
      ({P' : ℝ | (R', P') ∈ S_Q}).Nonempty ∧ IsPreconnected {P' : ℝ | (R', P') ∈ S_Q})
    (hZ_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) (Set.Ioi 0 ×ˢ Set.univ))
    (hZ_bij : Set.BijOn (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2))
      (Set.Ioi 0 ×ˢ Set.univ) (Set.Ioi 0 ×ˢ Set.univ))
    (hZ_det : ∀ q ∈ Set.Ioi 0 ×ˢ Set.univ, jacobianDet2 R P t q.1 q.2 ≠ 0)
    (hR_fst : ∀ q ∈ Set.Ioi 0 ×ˢ Set.univ, (R t q.1 q.2, P t q.1 q.2) ∈ S_Q →
      0 < partialFst (fun x ↦ R t x.1 x.2) q)
    (hR_snd : ∀ q ∈ Set.Ioi 0 ×ˢ Set.univ, (R t q.1 q.2, P t q.1 q.2) ∈ S_Q →
      partialSnd (fun x ↦ R t x.1 x.2) q = 0)
    (hRslice_mono : StrictMonoOn R_slice (Set.Ioi 0))
    (hRslice_cont : ContinuousOn R_slice (Set.Ioi 0))
    (hRslice_lim : Tendsto R_slice (𝓝[>] 0) (𝓝 0)) (hRslice_top : R_slice r_tilde = R_top)
    (hRslice_hit : ∀ r ∈ Set.Ioi 0, R_slice r ∈ I →
      ∃ p : ℝ, (R t r p, P t r p) ∈ S_Q ∧ R t r p = R_slice r) :
    (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) '' (Set.Ioo 0 r_tilde ×ˢ Set.univ) ∩ S_Q =
      (Set.Ioo 0 R_top ×ˢ Set.univ) ∩ S_Q := by
  let D : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.univ
  let Z : ℝ × ℝ → ℝ × ℝ := fun q ↦ (R t q.1 q.2, P t q.1 q.2)
  let Zinv : ℝ × ℝ → ℝ × ℝ := Function.invFunOn Z D
  obtain ⟨hRtop_pos, hIm_slice⟩ :=
    image_Ioo_eq_Ioo_of_strictMono_tendsto hRslice_mono hRslice_cont hRslice_lim hr_tilde
  rw [hRslice_top] at hRtop_pos hIm_slice
  obtain ⟨rOf, hrOf_mono, hrOf_eq⟩ := exists_r_of_slice_connected hI_open hI_conn hI_pos hS_open
    hS_slice hZ_c1 hZ_bij hZ_det hR_fst hR_snd
  have hZinv_left : ∀ {r p : ℝ}, (r, p) ∈ D → Zinv (Z (r, p)) = (r, p) := fun hqD ↦
    hZ_bij.injOn (Function.invFunOn_apply_mem (f := Z) hqD) hqD
      (Function.invFunOn_apply_eq (f := Z) hqD)
  have hrOf_hit : ∀ r ∈ Set.Ioi 0, R_slice r ∈ I → rOf (R_slice r) = r := by
    intro r hr_pos hRr_mem
    obtain ⟨p, hpS, hp_eq⟩ := hRslice_hit r hr_pos hRr_mem
    have hZeq : Z (r, p) = (R_slice r, P t r p) := by simp [Z, hp_eq]
    have h1 := hrOf_eq (R_slice r) hRr_mem (P t r p) (hZeq ▸ hpS)
    have h2 := congrArg Prod.fst (hZinv_left (r := r) (p := p) ⟨hr_pos, Set.mem_univ _⟩)
    rw [hZeq] at h2; exact h1.symm.trans h2
  have hI_ord : OrdConnected I := isPreconnected_iff_ordConnected.mp hI_conn
  ext ⟨R', P'⟩; constructor
  · rintro ⟨⟨⟨r, p⟩, ⟨⟨hr0, hrt⟩, _⟩, hZrp⟩, hS⟩
    have hR'_mem : R' ∈ I := (hS_sub hS).1
    refine ⟨⟨⟨hI_pos hR'_mem, ?_⟩, Set.mem_univ _⟩, hS⟩
    by_cases hRtop_mem : R_top ∈ I
    · have hrOf_lt : rOf R' < rOf R_top := by
        have h1 := hrOf_eq R' hR'_mem P' hS
        have h2 : (Zinv (R', P')).1 = r := by
          rw [← hZrp]; exact congrArg Prod.fst (hZinv_left (r := r) (p := p) ⟨hr0, Set.mem_univ _⟩)
        rw [← h1, h2, ← hRslice_top, hrOf_hit r_tilde hr_tilde (hRslice_top.symm ▸ hRtop_mem)]
        exact hrt
      by_contra hge
      exact (hrOf_mono.le_iff_le hRtop_mem hR'_mem).mpr (not_lt.mp hge) |>.not_gt hrOf_lt
    · by_contra hge
      have hle : R_top ≤ R' := not_lt.mp hge
      let x₀ : ℝ := min (δ₀ / 2) (R_top / 2)
      have hx₀_pos : 0 < x₀ := lt_min (half_pos hδ₀) (half_pos hRtop_pos)
      have hx₀_I : x₀ ∈ I := hI_origin ⟨hx₀_pos, (min_le_left _ _).trans_lt (half_lt_self hδ₀)⟩
      have hx₀_le : x₀ ≤ R_top := ((min_le_right _ _).trans_lt (half_lt_self hRtop_pos)).le
      exact hRtop_mem (hI_ord.out hx₀_I hR'_mem ⟨hx₀_le, hle⟩)
  · rintro ⟨⟨⟨hR'0, hR't⟩, _⟩, hS⟩
    have hR'_mem : R' ∈ I := (hS_sub hS).1
    obtain ⟨r, ⟨hr0, hrt⟩, rfl⟩ := hIm_slice.symm.subset ⟨hR'0, hR't⟩
    let q := Zinv (R_slice r, P')
    have hZq : Z q = (R_slice r, P') :=
      Function.invFunOn_eq (hZ_bij.surjOn ⟨hI_pos hR'_mem, Set.mem_univ _⟩)
    have hq1 : q.1 = r := by rw [hrOf_eq (R_slice r) hR'_mem P' hS, hrOf_hit r hr0 hR'_mem]
    exact ⟨⟨q, ⟨⟨hq1 ▸ hr0, hq1 ▸ hrt⟩, Set.mem_univ _⟩, hZq⟩, hS⟩

/-- **Radial-ODE image identification**: when `S_Q ⊆ I × ℝ` is open for an open preconnected
radial set `I ⊆ (0, ∞)` with nonempty connected vertical slices and on `Z_t⁻¹(S_Q)` we have
`∂_{p_r} R = 0` and `∂_r R = R / r`, `R(t, r, p) = σ r` on `Z_t⁻¹(S_Q)` for a constant `σ > 0`,
giving `Z_t '' ((0, r_tilde) × ℝ) ∩ S_Q = ((0, R_top) × ℝ) ∩ S_Q` when `R_top = σ r_tilde`. -/
theorem image_inter_support_eq_of_radial_ode {R P : ℝ → ℝ → ℝ → ℝ}
    {t r_tilde R_top : ℝ} {I : Set ℝ} {S_Q : Set (ℝ × ℝ)}
    (hI_conn : IsPreconnected I) (hI_pos : I ⊆ Set.Ioi 0) (hS_open : IsOpen S_Q)
    (hS_sub : S_Q ⊆ I ×ˢ Set.univ) (hS_slice : ∀ R' ∈ I,
      ({P' : ℝ | (R', P') ∈ S_Q}).Nonempty ∧ IsPreconnected {P' : ℝ | (R', P') ∈ S_Q})
    (hZ_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) (Set.Ioi 0 ×ˢ Set.univ))
    (hZ_bij : Set.BijOn (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2))
      (Set.Ioi 0 ×ˢ Set.univ) (Set.Ioi 0 ×ˢ Set.univ))
    (hZ_det : ∀ q ∈ Set.Ioi 0 ×ˢ Set.univ, jacobianDet2 R P t q.1 q.2 ≠ 0)
    (hR_snd : ∀ q ∈ Set.Ioi 0 ×ˢ Set.univ, (R t q.1 q.2, P t q.1 q.2) ∈ S_Q →
      partialSnd (fun x ↦ R t x.1 x.2) q = 0)
    (hR_ode : ∀ q ∈ Set.Ioi 0 ×ˢ Set.univ, (R t q.1 q.2, P t q.1 q.2) ∈ S_Q →
      partialFst (fun x ↦ R t x.1 x.2) q = R t q.1 q.2 / q.1)
    (hR_anchor : ∃ q₀ ∈ Set.Ioi 0 ×ˢ Set.univ, (R t q₀.1 q₀.2, P t q₀.1 q₀.2) ∈ S_Q ∧
      R_top = (R t q₀.1 q₀.2 / q₀.1) * r_tilde) :
    (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) '' (Set.Ioo 0 r_tilde ×ˢ Set.univ) ∩ S_Q =
      (Set.Ioo 0 R_top ×ˢ Set.univ) ∩ S_Q := by
  let D : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.univ
  let Z : ℝ × ℝ → ℝ × ℝ := fun q ↦ (R t q.1 q.2, P t q.1 q.2)
  let Zinv : ℝ × ℝ → ℝ × ℝ := Function.invFunOn Z D
  let Ω : Set (ℝ × ℝ) := D ∩ Z ⁻¹' S_Q
  have hD : IsOpen D := isOpen_Ioi.prod isOpen_univ
  have hdet := fderiv_det_ne_zero_of_jacobianDet2 hD hZ_c1 hZ_det
  have hZinv_cont : ContinuousOn Zinv D := fun w hw ↦
    (hasStrictFDerivAt_invFunOn_planar hD hZ_c1 hZ_bij hdet hw).continuousAt.continuousWithinAt
  have hSQ_sub_D : S_Q ⊆ D := hS_sub.trans (Set.prod_mono hI_pos Subset.rfl)
  have hΩ_eq_im : Zinv '' S_Q = Ω := by
    ext q; refine ⟨?_, ?_⟩
    · rintro ⟨w, hwS, rfl⟩
      refine ⟨Function.invFunOn_mem (hZ_bij.surjOn (hSQ_sub_D hwS)), ?_⟩
      change Z (Zinv w) ∈ S_Q; dsimp only [Z, Zinv]
      rw [Function.invFunOn_eq (hZ_bij.surjOn (hSQ_sub_D hwS))]; exact hwS
    · rintro ⟨hqD, hqS⟩
      exact ⟨Z q, hqS, hZ_bij.injOn (Function.invFunOn_apply_mem (f := Z) hqD) hqD
        (Function.invFunOn_apply_eq (f := Z) hqD)⟩
  have hΩ_conn : IsPreconnected Ω := hΩ_eq_im ▸
    (isPreconnected_of_connected_vertical_slices hI_conn hS_open hS_sub hS_slice).image Zinv
      (hZinv_cont.mono hSQ_sub_D)
  obtain ⟨q₀, hq₀D, hq₀S, hRtop_eq⟩ := hR_anchor
  let σ : ℝ := R t q₀.1 q₀.2 / q₀.1
  have hσ_pos : 0 < σ := div_pos (hI_pos (hS_sub hq₀S).1) hq₀D.1
  have hR_mul : ∀ q ∈ Ω, R t q.1 q.2 = σ * q.1 := by
    have hdiv_diff : ∀ x ∈ Ω, DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ R t p.1 p.2 / p.1) x :=
      fun x hx ↦ (((hZ_c1.contDiffAt (hD.mem_nhds hx.1)).differentiableAt one_ne_zero).fst).mul
        ((hasDerivAt_inv hx.1.1.ne').comp_hasFDerivAt x hasFDerivAt_fst).differentiableAt
    have hF_zero : ∀ x ∈ Ω, fderiv ℝ (fun p : ℝ × ℝ ↦ R t p.1 p.2 / p.1) x = 0 := by
      intro x hx
      have hfst : partialFst (fun p : ℝ × ℝ ↦ R t p.1 p.2 / p.1) x = 0 := by
        rw [hZ_c1.fst.partialFst_div contDiffOn_fst hD hx.1 hx.1.1.ne', partialFst_fst,
          hR_ode x hx.1 hx.2]; field_simp [hx.1.1.ne']; ring
      have hsnd : partialSnd (fun p : ℝ × ℝ ↦ R t p.1 p.2 / p.1) x = 0 := by
        rw [hZ_c1.fst.partialSnd_div contDiffOn_fst hD hx.1 hx.1.1.ne', partialSnd_fst,
          hR_snd x hx.1 hx.2]; simp
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [hv, map_add, map_smul, map_smul, ← (hdiv_diff x hx).hasFDerivAt.partialFst_eq,
        ← (hdiv_diff x hx).hasFDerivAt.partialSnd_eq, hfst, hsnd]
      simp
    intro q hq
    have hc := (hZ_c1.continuousOn.isOpen_inter_preimage hD hS_open).is_const_of_fderiv_eq_zero
      hΩ_conn (fun x hx ↦ (hdiv_diff x hx).differentiableWithinAt) hF_zero hq ⟨hq₀D, hq₀S⟩
    dsimp only [σ]; field_simp [hq.1.1.ne', hq₀D.1.ne'] at hc ⊢; linarith
  ext ⟨R', P'⟩; refine ⟨?_, ?_⟩
  · rintro ⟨⟨q, ⟨⟨hq0, hqt⟩, _⟩, hZq⟩, hS⟩
    have hZq' : (R t q.1 q.2, P t q.1 q.2) = (R', P') := hZq
    have hR'_eq : R' = σ * q.1 := (congrArg Prod.fst hZq.symm).trans
      (hR_mul q ⟨⟨hq0, Set.mem_univ _⟩,
        (show (R t q.1 q.2, P t q.1 q.2) ∈ S_Q from hZq'.symm ▸ hS)⟩)
    refine ⟨⟨⟨hI_pos (hS_sub hS).1, ?_⟩, Set.mem_univ _⟩, hS⟩
    rw [hR'_eq, hRtop_eq]; exact mul_lt_mul_of_pos_left hqt hσ_pos
  · rintro ⟨⟨⟨_, hR't⟩, _⟩, hS⟩
    have hwD : (R', P') ∈ D := ⟨hI_pos (hS_sub hS).1, Set.mem_univ _⟩
    let q := Zinv (R', P')
    have hqD := Function.invFunOn_mem (hZ_bij.surjOn hwD)
    have hZq := Function.invFunOn_eq (hZ_bij.surjOn hwD)
    have hZq' : (R t q.1 q.2, P t q.1 q.2) = (R', P') := hZq
    have hR'_eq : R' = σ * q.1 := (congrArg Prod.fst hZq.symm).trans
      (hR_mul q ⟨hqD, (show (R t q.1 q.2, P t q.1 q.2) ∈ S_Q from hZq'.symm ▸ hS)⟩)
    rw [hR'_eq, hRtop_eq] at hR't
    exact ⟨⟨q, ⟨⟨hqD.1, lt_of_mul_lt_mul_left hR't hσ_pos.le⟩, Set.mem_univ _⟩, hZq⟩, hS⟩

private lemma planar_cov_setup {Z : ℝ × ℝ → ℝ × ℝ} {r_tilde R_top : ℝ} {S_Q : Set (ℝ × ℝ)}
    (hZ_c1 : ContDiffOn ℝ 1 Z (Set.Ioi 0 ×ˢ Set.univ))
    (hZ_inj : Set.InjOn Z (Set.Ioi 0 ×ˢ Set.univ))
    (hZ_det : ∀ q ∈ Set.Ioi 0 ×ˢ Set.univ, |(fderiv ℝ Z q).toLinearMap.det| = 1)
    (hS_open : IsOpen S_Q)
    (hIm : Z '' (Set.Ioo 0 r_tilde ×ˢ Set.univ) ∩ S_Q = (Set.Ioo 0 R_top ×ˢ Set.univ) ∩ S_Q) :
    MeasurableSet ((Set.Ioo 0 r_tilde ×ˢ Set.univ) ∩ Z ⁻¹' S_Q) ∧
      ((Set.Ioo 0 r_tilde ×ˢ Set.univ) ∩ Z ⁻¹' S_Q) ⊆ Set.Ioi 0 ×ˢ Set.univ ∧
      (∀ q ∈ (Set.Ioo 0 r_tilde ×ˢ Set.univ) ∩ Z ⁻¹' S_Q,
        HasFDerivWithinAt Z (fderiv ℝ Z q) ((Set.Ioo 0 r_tilde ×ˢ Set.univ) ∩ Z ⁻¹' S_Q) q) ∧
      Set.InjOn Z ((Set.Ioo 0 r_tilde ×ˢ Set.univ) ∩ Z ⁻¹' S_Q) ∧
      Z '' ((Set.Ioo 0 r_tilde ×ˢ Set.univ) ∩ Z ⁻¹' S_Q) = (Set.Ioo 0 R_top ×ˢ Set.univ) ∩ S_Q ∧
      (∀ q ∈ (Set.Ioo 0 r_tilde ×ˢ Set.univ) ∩ Z ⁻¹' S_Q, |(fderiv ℝ Z q).det| = 1) := by
  let D : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.univ
  let s : Set (ℝ × ℝ) := (Set.Ioo 0 r_tilde ×ˢ Set.univ) ∩ Z ⁻¹' S_Q
  have hD : IsOpen D := isOpen_Ioi.prod isOpen_univ
  have hs_sub : s ⊆ D :=
    Set.inter_subset_left.trans (Set.prod_mono Set.Ioo_subset_Ioi_self Subset.rfl)
  have hs_meas : MeasurableSet s := by
    rw [show s = (Set.Ioo 0 r_tilde ×ˢ Set.univ) ∩ (D ∩ Z ⁻¹' S_Q) from Set.ext fun q ↦
      ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ⟨Set.Ioo_subset_Ioi_self h1.1, h1.2⟩, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩]
    exact (measurableSet_Ioo.prod MeasurableSet.univ).inter
      (hZ_c1.continuousOn.isOpen_inter_preimage hD hS_open).measurableSet
  exact ⟨hs_meas, hs_sub,
    fun q hq ↦ ((hZ_c1.contDiffAt (hD.mem_nhds (hs_sub hq))).differentiableAt one_ne_zero)
      |>.hasFDerivAt.hasFDerivWithinAt,
    hZ_inj.mono hs_sub, (Set.image_inter_preimage Z _ _).trans hIm, fun q hq ↦ hZ_det q (hs_sub hq)⟩

private lemma indicator_preimage_eq {β : Type*} [Zero β] {Z : ℝ × ℝ → ℝ × ℝ}
    {A S_Q : Set (ℝ × ℝ)} {f : ℝ × ℝ → β} (hf : ∀ q, Z q ∉ S_Q → f q = 0) :
    A.indicator f = (A ∩ Z ⁻¹' S_Q).indicator f := by
  ext q
  by_cases h1 : q ∈ A <;> by_cases h2 : Z q ∈ S_Q <;> simp [h1, h2, hf]

private lemma fderiv_det_abs_eq_one {R P : ℝ → ℝ → ℝ → ℝ} {t : ℝ}
    (hZ_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) (Set.Ioi 0 ×ˢ Set.univ))
    (hZ_det : ∀ q ∈ Set.Ioi 0 ×ˢ Set.univ, |jacobianDet2 R P t q.1 q.2| = 1) :
    ∀ q ∈ Set.Ioi 0 ×ˢ Set.univ,
      |(fderiv ℝ (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) q).toLinearMap.det| = 1 :=
  fun q hq ↦ by
    have hqd := (hZ_c1.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hq)).differentiableAt
      one_ne_zero
    rw [det_fderiv_prodMk_eq_jacobianDet2 hqd.fst hqd.snd]; exact hZ_det q hq

/-- **Tonelli 2D change of variables** $(r, p_r) \mapsto (R(t, r, p_r), P(t, r, p_r))$ on
`ℝ≥0∞`-valued measurable functions supported in `S_Q`. -/
theorem lintegral_radial_prod_change_of_vars {R P : ℝ → ℝ → ℝ → ℝ}
    {t r_tilde R_top : ℝ} {S_Q : Set (ℝ × ℝ)}
    (hZ_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) (Set.Ioi 0 ×ˢ Set.univ))
    (hZ_inj : Set.InjOn (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) (Set.Ioi 0 ×ˢ Set.univ))
    (hZ_det : ∀ q ∈ Set.Ioi 0 ×ˢ Set.univ, |jacobianDet2 R P t q.1 q.2| = 1) (hS_open : IsOpen S_Q)
    (hIm : (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) '' (Set.Ioo 0 r_tilde ×ˢ Set.univ) ∩
      S_Q = (Set.Ioo 0 R_top ×ˢ Set.univ) ∩ S_Q)
    {G : ℝ → ℝ → ℝ≥0∞} (hG_meas : Measurable (Function.uncurry G))
    (hG_supp : ∀ R' P', (R', P') ∉ S_Q → G R' P' = 0) :
    ∫⁻ r in Set.Ioo 0 r_tilde, ∫⁻ p_r : ℝ, G (R t r p_r) (P t r p_r) =
      ∫⁻ R' in Set.Ioo 0 R_top, ∫⁻ P' : ℝ, G R' P' := by
  let Z : ℝ × ℝ → ℝ × ℝ := fun q ↦ (R t q.1 q.2, P t q.1 q.2)
  let s : Set (ℝ × ℝ) := (Set.Ioo 0 r_tilde ×ˢ Set.univ) ∩ Z ⁻¹' S_Q
  obtain ⟨hs_meas, _, hZ_fderiv, hZ_inj_s, him_s, hdet_s⟩ :=
    planar_cov_setup hZ_c1 hZ_inj (fderiv_det_abs_eq_one hZ_c1 hZ_det) hS_open hIm
  have hchg := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure ℝ).prod (volume : Measure ℝ)) hs_meas hZ_fderiv hZ_inj_s
    (Function.uncurry G)
  rw [← Measure.volume_eq_prod, him_s] at hchg
  have hchg' : ∫⁻ x in (Set.Ioo 0 R_top ×ˢ Set.univ) ∩ S_Q, Function.uncurry G x =
      ∫⁻ q in s, G (R t q.1 q.2) (P t q.1 q.2) := by
    rw [hchg]; refine setLIntegral_congr_fun hs_meas fun q hq ↦ ?_
    dsimp only [Function.uncurry]; rw [hdet_s q hq]; simp
  have hL := setLIntegral_prod (μ := volume) (ν := volume) (s := Set.Ioo 0 r_tilde) (t := Set.univ)
    (fun q : ℝ × ℝ ↦ G (R t q.1 q.2) (P t q.1 q.2))
    (hG_meas.comp_aemeasurable ((hZ_c1.continuousOn.mono
      (Set.prod_mono Set.Ioo_subset_Ioi_self Subset.rfl)).aemeasurable
        (measurableSet_Ioo.prod MeasurableSet.univ)))
  have hR := setLIntegral_prod (μ := volume) (ν := volume) (s := Set.Ioo 0 R_top) (t := Set.univ)
    (Function.uncurry G) hG_meas.aemeasurable
  simp only [Measure.restrict_univ, ← Measure.volume_eq_prod] at hL hR
  change (∫⁻ r in Set.Ioo 0 r_tilde, ∫⁻ p_r : ℝ, G (R t r p_r) (P t r p_r)) =
    ∫⁻ R' in Set.Ioo 0 R_top, ∫⁻ P' : ℝ, Function.uncurry G (R', P')
  rw [← hL, ← hR, ← lintegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ),
    ← lintegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ),
    indicator_preimage_eq (Z := Z) (fun q hq ↦ hG_supp _ _ hq),
    indicator_preimage_eq (Z := id) (f := Function.uncurry G) (fun q hq ↦ hG_supp q.1 q.2 hq),
    Set.preimage_id, lintegral_indicator hs_meas,
    lintegral_indicator ((measurableSet_Ioo.prod MeasurableSet.univ).inter hS_open.measurableSet)]
  exact hchg'.symm

/-- Equivalence of 2D `IntegrableOn` under `(r, p_r) ↦ (R t r p_r, P t r p_r)` for functions
supported in `S_Q`. -/
theorem integrableOn_radial_prod_comp_iff {R P : ℝ → ℝ → ℝ → ℝ}
    {t r_tilde R_top : ℝ} {S_Q : Set (ℝ × ℝ)}
    (hZ_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) (Set.Ioi 0 ×ˢ Set.univ))
    (hZ_inj : Set.InjOn (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) (Set.Ioi 0 ×ˢ Set.univ))
    (hZ_det : ∀ q ∈ Set.Ioi 0 ×ˢ Set.univ, |jacobianDet2 R P t q.1 q.2| = 1) (hS_open : IsOpen S_Q)
    (hIm : (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) '' (Set.Ioo 0 r_tilde ×ˢ Set.univ) ∩
      S_Q = (Set.Ioo 0 R_top ×ˢ Set.univ) ∩ S_Q)
    {g : ℝ → ℝ → ℝ} (hg_supp : ∀ R' P', (R', P') ∉ S_Q → g R' P' = 0) :
    IntegrableOn (Function.uncurry g) (Set.Ioo 0 R_top ×ˢ Set.univ) ↔
      IntegrableOn (fun q : ℝ × ℝ ↦ g (R t q.1 q.2) (P t q.1 q.2))
        (Set.Ioo 0 r_tilde ×ˢ Set.univ) := by
  let Z : ℝ × ℝ → ℝ × ℝ := fun q ↦ (R t q.1 q.2, P t q.1 q.2)
  let s : Set (ℝ × ℝ) := (Set.Ioo 0 r_tilde ×ˢ Set.univ) ∩ Z ⁻¹' S_Q
  obtain ⟨hs_meas, _, hZ_fderiv, hZ_inj_s, him_s, hdet_s⟩ :=
    planar_cov_setup hZ_c1 hZ_inj (fderiv_det_abs_eq_one hZ_c1 hZ_det) hS_open hIm
  have hiff := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (μ := (volume : Measure ℝ).prod (volume : Measure ℝ)) hs_meas hZ_fderiv hZ_inj_s
    (Function.uncurry g)
  rw [← Measure.volume_eq_prod, him_s] at hiff
  have hiff' : IntegrableOn (Function.uncurry g) ((Set.Ioo 0 R_top ×ˢ Set.univ) ∩ S_Q) ↔
      IntegrableOn (fun q : ℝ × ℝ ↦ g (R t q.1 q.2) (P t q.1 q.2)) s := by
    rw [hiff]; exact integrableOn_congr_fun
      (fun q hq ↦ by dsimp only [Function.uncurry]; rw [hdet_s q hq]; simp) hs_meas
  have hR_iff : IntegrableOn (Function.uncurry g) (Set.Ioo 0 R_top ×ˢ Set.univ) ↔
      IntegrableOn (Function.uncurry g) ((Set.Ioo 0 R_top ×ˢ Set.univ) ∩ S_Q) := by
    rw [← integrable_indicator_iff (measurableSet_Ioo.prod MeasurableSet.univ),
      ← integrable_indicator_iff ((measurableSet_Ioo.prod MeasurableSet.univ).inter
        hS_open.measurableSet),
      indicator_preimage_eq (Z := id) (f := Function.uncurry g) (fun q hq ↦ hg_supp q.1 q.2 hq),
      Set.preimage_id]
  have hL_iff : IntegrableOn (fun q : ℝ × ℝ ↦ g (R t q.1 q.2) (P t q.1 q.2))
        (Set.Ioo 0 r_tilde ×ˢ Set.univ) ↔
      IntegrableOn (fun q : ℝ × ℝ ↦ g (R t q.1 q.2) (P t q.1 q.2)) s := by
    rw [← integrable_indicator_iff (measurableSet_Ioo.prod MeasurableSet.univ),
      ← integrable_indicator_iff hs_meas,
      indicator_preimage_eq (Z := Z) (fun q hq ↦ hg_supp _ _ hq)]
  exact hR_iff.trans (hiff'.trans hL_iff.symm)

/-- **2D change of variables** $(r, p_r) \mapsto (R(t, r, p_r), P(t, r, p_r))$ for iterated
Bochner integrals of a function `g : ℝ → ℝ → ℝ` supported in `S_Q`, proved via
`MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`. -/
theorem integral_radial_prod_change_of_vars {R P : ℝ → ℝ → ℝ → ℝ}
    {t r_tilde R_top : ℝ} {S_Q : Set (ℝ × ℝ)}
    (hZ_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) (Set.Ioi 0 ×ˢ Set.univ))
    (hZ_inj : Set.InjOn (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) (Set.Ioi 0 ×ˢ Set.univ))
    (hZ_det : ∀ q ∈ Set.Ioi 0 ×ˢ Set.univ, |jacobianDet2 R P t q.1 q.2| = 1) (hS_open : IsOpen S_Q)
    (hIm : (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) '' (Set.Ioo 0 r_tilde ×ˢ Set.univ) ∩
      S_Q = (Set.Ioo 0 R_top ×ˢ Set.univ) ∩ S_Q)
    {g : ℝ → ℝ → ℝ} (hg_supp : ∀ R' P', (R', P') ∉ S_Q → g R' P' = 0)
    (hg_int : IntegrableOn (Function.uncurry g) (Set.Ioo 0 R_top ×ˢ Set.univ)) :
    ∫ r in Set.Ioo 0 r_tilde, ∫ p_r : ℝ, g (R t r p_r) (P t r p_r) =
      ∫ R' in Set.Ioo 0 R_top, ∫ P' : ℝ, g R' P' := by
  let Z : ℝ × ℝ → ℝ × ℝ := fun q ↦ (R t q.1 q.2, P t q.1 q.2)
  let s : Set (ℝ × ℝ) := (Set.Ioo 0 r_tilde ×ˢ Set.univ) ∩ Z ⁻¹' S_Q
  obtain ⟨hs_meas, _, hZ_fderiv, hZ_inj_s, him_s, hdet_s⟩ :=
    planar_cov_setup hZ_c1 hZ_inj (fderiv_det_abs_eq_one hZ_c1 hZ_det) hS_open hIm
  have hchg := integral_image_eq_integral_abs_det_fderiv_smul
    (μ := (volume : Measure ℝ).prod (volume : Measure ℝ)) hs_meas hZ_fderiv hZ_inj_s
    (Function.uncurry g)
  rw [← Measure.volume_eq_prod, him_s] at hchg
  have hchg' : ∫ x in (Set.Ioo 0 R_top ×ˢ Set.univ) ∩ S_Q, Function.uncurry g x =
      ∫ q in s, g (R t q.1 q.2) (P t q.1 q.2) := by
    rw [hchg]; refine setIntegral_congr_fun hs_meas fun q hq ↦ ?_
    dsimp only [Function.uncurry]; rw [hdet_s q hq]; simp
  have hL := setIntegral_prod (μ := volume) (ν := volume)
    (fun q : ℝ × ℝ ↦ g (R t q.1 q.2) (P t q.1 q.2)) (by simpa [Measure.volume_eq_prod] using
      (integrableOn_radial_prod_comp_iff hZ_c1 hZ_inj hZ_det hS_open hIm hg_supp).mp hg_int)
  have hR := setIntegral_prod (μ := volume) (ν := volume)
    (Function.uncurry g) (by simpa [Measure.volume_eq_prod] using hg_int)
  simp only [Measure.restrict_univ, ← Measure.volume_eq_prod] at hL hR
  change (∫ r in Set.Ioo 0 r_tilde, ∫ p_r : ℝ, g (R t r p_r) (P t r p_r)) =
    ∫ R' in Set.Ioo 0 R_top, ∫ P' : ℝ, Function.uncurry g (R', P')
  rw [← hL, ← hR, ← integral_indicator (measurableSet_Ioo.prod MeasurableSet.univ),
    ← integral_indicator (measurableSet_Ioo.prod MeasurableSet.univ),
    indicator_preimage_eq (Z := Z) (fun q hq ↦ hg_supp _ _ hq),
    indicator_preimage_eq (Z := id) (f := Function.uncurry g) (fun q hq ↦ hg_supp q.1 q.2 hq),
    Set.preimage_id, integral_indicator hs_meas,
    integral_indicator ((measurableSet_Ioo.prod MeasurableSet.univ).inter hS_open.measurableSet)]
  exact hchg'.symm

private lemma spatialDensity_ansatz_eq_spherical {Qtilde : ℝ → ℝ → ℝ} {uQ : ℝ → ℝ}
    {R P : ℝ → ℝ → ℝ → ℝ} {t : ℝ} {x : Vec3} (hx : x ≠ 0)
    (hint : Integrable (fun v : Vec3 ↦ ansatzPhaseFunc Qtilde uQ R P t x v)) :
    ‖x‖ ^ 2 * spatialDensity (ansatzPhaseFunc Qtilde uQ R P) t x =
      π * ∫ p_r : ℝ, ∫ β in Set.Ioi (0 : ℝ), ansatzRadial Qtilde uQ R P t ‖x‖ p_r β := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [spatialDensity_def]
  change ‖x‖ ^ 2 * ∫ v : Vec3, ansatzRadial Qtilde uQ R P t ‖x‖
    (TauCeti.radialMomentum (x, v)) (angMomSq x v) = _
  rw [integral_radialMomentum_angMomSq hx (g := ansatzRadial Qtilde uQ R P t ‖x‖) hint,
    ← mul_assoc, show ‖x‖ ^ 2 * (π / ‖x‖ ^ 2) = π by field_simp [hnx]]

private lemma spatialDensity_jeans_eq_spherical {Qtilde : ℝ → ℝ → ℝ} {uQ : ℝ → ℝ}
    {x : Vec3} (hx : x ≠ 0) (hint : Integrable (fun v : Vec3 ↦ jeansPhaseFunc Qtilde uQ x v)) :
    ‖x‖ ^ 2 * ∫ v : Vec3, jeansPhaseFunc Qtilde uQ x v = π * ∫ P' : ℝ,
      ∫ β in Set.Ioi (0 : ℝ), Qtilde (P' ^ 2 / 2 + uQ ‖x‖ + β / (2 * ‖x‖ ^ 2)) β := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  let g0 : ℝ → ℝ → ℝ := fun p_r β ↦ Qtilde (p_r ^ 2 / 2 + uQ ‖x‖ + β / (2 * ‖x‖ ^ 2)) β
  rw [show (fun v : Vec3 ↦ jeansPhaseFunc Qtilde uQ x v) =
    fun v : Vec3 ↦ g0 (TauCeti.radialMomentum (x, v)) (angMomSq x v) from
      funext (jeansPhaseFunc_eq_sphericalVars Qtilde uQ hx)] at hint ⊢
  rw [integral_radialMomentum_angMomSq hx (g := g0) hint, ← mul_assoc,
    show ‖x‖ ^ 2 * (π / ‖x‖ ^ 2) = π by field_simp [hnx]]

private lemma radial_integrable_of_unit_axis {G : ℝ → ℝ → ℝ → ℝ} {x : Vec3} (hx : x ≠ 0)
    {e₀ : Vec3} (he₀ : ‖e₀‖ = 1) (hint : Integrable (fun v : Vec3 ↦
      G ‖x‖ (TauCeti.radialMomentum (‖x‖ • e₀, v)) (angMomSq (‖x‖ • e₀) v))) :
    Integrable (fun v : Vec3 ↦ G ‖x‖ (TauCeti.radialMomentum (x, v)) (angMomSq x v)) ∧
      ∫ v : Vec3, G ‖x‖ (TauCeti.radialMomentum (x, v)) (angMomSq x v) =
        ∫ v : Vec3, G ‖x‖ (TauCeti.radialMomentum (‖x‖ • e₀, v)) (angMomSq (‖x‖ • e₀) v) := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u₁ : Vec3 := ‖x‖⁻¹ • x; have hu₁ : ‖u₁‖ = 1 := by simp [u₁, norm_smul, hx]
  let idx0 : Fin (Module.finrank ℝ Vec3) := ⟨0, by rw [finrank_euclideanSpace_fin]; norm_num⟩
  obtain ⟨f₁, hf₁⟩ := TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval u₁ idx0
  obtain ⟨f₂, hf₂⟩ := TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval e₀ idx0
  let pCongr : EuclideanSpace ℝ (Fin (Module.finrank ℝ Vec3)) ≃ₗᵢ[ℝ] Vec3 :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr finrank_euclideanSpace_fin)
  let T₁ := f₁.trans pCongr; let T₂ := f₂.trans pCongr
  have hT_single : ∀ {u : Vec3} (T : Vec3 ≃ₗᵢ[ℝ] Vec3) (f : Vec3 ≃ₗᵢ[ℝ] _),
      T = f.trans pCongr → ‖u‖ = 1 → (f u).ofLp idx0 = 1 → T u = EuclideanSpace.single 0 1 := by
    intro u T f hTf hu hfu
    have h0 : T u 0 = 1 := by
      rw [hTf]; exact (congrArg (fun j ↦ (f u).ofLp j) (Fin.ext rfl)).trans hfu
    have hnorm : ‖T u‖ ^ 2 = 1 := by rw [T.norm_map, hu, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, h0] at hnorm
    have h12 : (T u 1) ^ 2 + (T u 2) ^ 2 = 0 := by
      simp only [Real.norm_eq_abs, sq_abs, one_pow] at hnorm; linarith
    have h1 : T u 1 = 0 := by nlinarith [sq_nonneg (T u 1), sq_nonneg (T u 2)]
    have h2 : T u 2 = 0 := by nlinarith [sq_nonneg (T u 1), sq_nonneg (T u 2)]
    ext i; fin_cases i <;> simp [h0, h1, h2]
  have hT1 := hT_single T₁ f₁ rfl hu₁ (by simpa [hu₁] using (hf₁ u₁).symm)
  have hT2 := hT_single T₂ f₂ rfl he₀ (by simpa [he₀] using (hf₂ e₀).symm)
  let T : Vec3 ≃ₗᵢ[ℝ] Vec3 := T₁.trans T₂.symm
  have hTu1 : T u₁ = e₀ := show T₂.symm (T₁ u₁) = e₀ by rw [hT1, ← hT2, T₂.symm_apply_apply]
  have hTx : T x = ‖x‖ • e₀ := by
    conv_lhs => rw [show x = ‖x‖ • u₁ by simp [u₁, smul_smul, hnx.ne']]
    rw [map_smul, hTu1]
  let F : Vec3 → ℝ := fun w ↦
    G ‖x‖ (TauCeti.radialMomentum (‖x‖ • e₀, w)) (angMomSq (‖x‖ • e₀) w)
  have hcomp : F ∘ T = fun v : Vec3 ↦ G ‖x‖ (TauCeti.radialMomentum (x, v)) (angMomSq x v) := by
    ext v; simp [Function.comp_apply, F, ← hTx, TauCeti.radialMomentum_apply, angMomSq_def,
      T.inner_map_map, T.norm_map]
  exact ⟨hcomp ▸ (T.measurePreserving.integrable_comp_emb
      T.toHomeomorph.measurableEmbedding).mpr hint,
    hcomp ▸ T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding F⟩

/-- **Radial Poisson flux ratio identity**: under the 2D change of variables
`(r, p_r) ↦ (R(t, r, p_r), P(t, r, p_r))` supported in `S_Q`, the enclosed radial mass flux of
`ansatzPhaseFunc Qtilde uQ R P` on `(0, r_tilde)` equals `R_top ^ 2 / r_tilde ^ 2` times that of
`jeansPhaseFunc Qtilde uQ` on `(0, R_top)`. -/
theorem radial_poisson_flux_ratio_eq {Qtilde : ℝ → ℝ → ℝ} {uQ : ℝ → ℝ} {R P : ℝ → ℝ → ℝ → ℝ}
    {t r_tilde R_top : ℝ} {S_Q : Set (ℝ × ℝ)} {e₀ : Vec3} (he₀ : ‖e₀‖ = 1)
    (hr_tilde : 0 < r_tilde) (hR_top : 0 < R_top)
    (hZ_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) (Set.Ioi 0 ×ˢ Set.univ))
    (hZ_inj : Set.InjOn (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) (Set.Ioi 0 ×ˢ Set.univ))
    (hZ_det : ∀ q ∈ Set.Ioi 0 ×ˢ Set.univ, |jacobianDet2 R P t q.1 q.2| = 1) (hS_open : IsOpen S_Q)
    (hIm : (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) '' (Set.Ioo 0 r_tilde ×ˢ Set.univ) ∩
      S_Q = (Set.Ioo 0 R_top ×ˢ Set.univ) ∩ S_Q)
    (hQ_supp : ∀ R' P' β : ℝ, (R', P') ∉ S_Q → 0 < β →
      Qtilde (P' ^ 2 / 2 + uQ R' + β / (2 * R' ^ 2)) β = 0)
    (hf_int : ∀ r ∈ Set.Ioo 0 r_tilde,
      Integrable (fun v : Vec3 ↦ ansatzPhaseFunc Qtilde uQ R P t (r • e₀) v))
    (hQ_int : ∀ R' ∈ Set.Ioo 0 R_top,
      Integrable (fun v : Vec3 ↦ jeansPhaseFunc Qtilde uQ (R' • e₀) v))
    (hg_int : IntegrableOn (Function.uncurry fun R' P' : ℝ ↦
        ∫ β in Set.Ioi (0 : ℝ), Qtilde (P' ^ 2 / 2 + uQ R' + β / (2 * R' ^ 2)) β)
      (Set.Ioo 0 R_top ×ˢ Set.univ)) :
    (4 * π / r_tilde ^ 2) * ∫ r in (0 : ℝ)..r_tilde,
        r ^ 2 * spatialDensity (ansatzPhaseFunc Qtilde uQ R P) t (r • e₀) =
      (R_top ^ 2 / r_tilde ^ 2) * ((4 * π / R_top ^ 2) * ∫ R' in (0 : ℝ)..R_top,
        R' ^ 2 * ∫ v : Vec3, jeansPhaseFunc Qtilde uQ (R' • e₀) v) := by
  let g : ℝ → ℝ → ℝ := fun R' P' ↦
    ∫ β in Set.Ioi (0 : ℝ), Qtilde (P' ^ 2 / 2 + uQ R' + β / (2 * R' ^ 2)) β
  have hg_supp : ∀ R' P', (R', P') ∉ S_Q → g R' P' = 0 := fun R' P' hnot ↦
    setIntegral_eq_zero_of_forall_eq_zero fun β hβ ↦ hQ_supp R' P' β hnot hβ
  have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₀]; exact one_ne_zero)
  have hf_eq : Set.EqOn (fun r ↦ r ^ 2 * spatialDensity (ansatzPhaseFunc Qtilde uQ R P) t (r • e₀))
      (fun r ↦ π * ∫ p_r : ℝ, g (R t r p_r) (P t r p_r)) (Set.Ioo 0 r_tilde) := fun r hr ↦ by
    have hs := spatialDensity_ansatz_eq_spherical (smul_ne_zero hr.1.ne' he₀_ne) (hf_int r hr)
    rwa [show ‖r • e₀‖ = r by rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg hr.1.le]] at hs
  have hQ_eq : Set.EqOn (fun R' ↦ R' ^ 2 * ∫ v : Vec3, jeansPhaseFunc Qtilde uQ (R' • e₀) v)
      (fun R' ↦ π * ∫ P' : ℝ, g R' P') (Set.Ioo 0 R_top) := fun R' hR' ↦ by
    have hs := spatialDensity_jeans_eq_spherical (smul_ne_zero hR'.1.ne' he₀_ne) (hQ_int R' hR')
    rwa [show ‖R' • e₀‖ = R' by rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg hR'.1.le]] at hs
  rw [intervalIntegral.integral_of_le hr_tilde.le, intervalIntegral.integral_of_le hR_top.le,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    setIntegral_congr_fun measurableSet_Ioo hf_eq, setIntegral_congr_fun measurableSet_Ioo hQ_eq,
    integral_const_mul, integral_const_mul,
    integral_radial_prod_change_of_vars hZ_c1 hZ_inj hZ_det hS_open hIm hg_supp hg_int]
  field_simp [hr_tilde.ne', hR_top.ne']

/-- **Potential force matching**: when `U_f(t, x) = uF t ‖x‖` and `U_Q(x) = uQ ‖x‖` solve the
radial Poisson equations `Δ U_f = 4π ρ_f` and `Δ U_Q = 4π ρ_Q` away from finitely many spherical
shells, and the transformed ansatz matches `Qtilde` under the unit-Jacobian planar map
`(r, p_r) ↦ (R t r p_r, P t r p_r)` on `S_Q`, we have
`deriv (uF t) r_tilde = (R_top ^ 2 / r_tilde ^ 2) * deriv uQ R_top`. -/
theorem deriv_uF_eq_ratio_mul_deriv_uQ {Qtilde : ℝ → ℝ → ℝ} {uQ : ℝ → ℝ}
    {R P : ℝ → ℝ → ℝ → ℝ} {Uf : ℝ → Vec3 → ℝ} {uF : ℝ → ℝ → ℝ} {UQ : Vec3 → ℝ}
    {Sf SQ_rad : Finset ℝ} {t r_tilde R_top : ℝ} {S_Q : Set (ℝ × ℝ)} {e₀ : Vec3}
    (he₀ : ‖e₀‖ = 1) (hr_tilde : 0 < r_tilde) (hR_top : 0 < R_top)
    (hUf : ∀ x : Vec3, Uf t x = uF t ‖x‖) (huF_c1 : ContDiffOn ℝ 1 (uF t) (Set.Ici 0))
    (hUf_c2 : ContDiffOn ℝ 2 (Uf t) {x : Vec3 | ‖x‖ ∉ insert (0 : ℝ) (Sf : Set ℝ)})
    (hΔf : ∀ x : Vec3, ‖x‖ ∉ insert (0 : ℝ) (Sf : Set ℝ) →
      Δ (Uf t) x = 4 * π * spatialDensity (ansatzPhaseFunc Qtilde uQ R P) t x)
    (hf_int_Icc : IntegrableOn
      (fun r ↦ r ^ 2 * spatialDensity (ansatzPhaseFunc Qtilde uQ R P) t (r • e₀))
      (Set.Icc 0 r_tilde))
    (hf_int_all : ∀ r : ℝ, 0 < r →
      Integrable (fun v : Vec3 ↦ ansatzPhaseFunc Qtilde uQ R P t (r • e₀) v))
    (hUQ : ∀ x : Vec3, UQ x = uQ ‖x‖) (huQ_c1 : ContDiffOn ℝ 1 uQ (Set.Ici 0))
    (hUQ_c2 : ContDiffOn ℝ 2 UQ {x : Vec3 | ‖x‖ ∉ insert (0 : ℝ) (SQ_rad : Set ℝ)})
    (hΔQ : ∀ x : Vec3, ‖x‖ ∉ insert (0 : ℝ) (SQ_rad : Set ℝ) →
      Δ UQ x = 4 * π * ∫ v : Vec3, jeansPhaseFunc Qtilde uQ x v)
    (hQ_int_Icc : IntegrableOn
      (fun R' ↦ R' ^ 2 * ∫ v : Vec3, jeansPhaseFunc Qtilde uQ (R' • e₀) v) (Set.Icc 0 R_top))
    (hQ_int_all : ∀ R' : ℝ, 0 < R' →
      Integrable (fun v : Vec3 ↦ jeansPhaseFunc Qtilde uQ (R' • e₀) v))
    (hZ_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) (Set.Ioi 0 ×ˢ Set.univ))
    (hZ_inj : Set.InjOn (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) (Set.Ioi 0 ×ˢ Set.univ))
    (hZ_det : ∀ q ∈ Set.Ioi 0 ×ˢ Set.univ, |jacobianDet2 R P t q.1 q.2| = 1) (hS_open : IsOpen S_Q)
    (hIm : (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) '' (Set.Ioo 0 r_tilde ×ˢ Set.univ) ∩
      S_Q = (Set.Ioo 0 R_top ×ˢ Set.univ) ∩ S_Q)
    (hQ_supp : ∀ R' P' β : ℝ, (R', P') ∉ S_Q → 0 < β →
      Qtilde (P' ^ 2 / 2 + uQ R' + β / (2 * R' ^ 2)) β = 0)
    (hg_int : IntegrableOn (Function.uncurry fun R' P' : ℝ ↦
        ∫ β in Set.Ioi (0 : ℝ), Qtilde (P' ^ 2 / 2 + uQ R' + β / (2 * R' ^ 2)) β)
      (Set.Ioo 0 R_top ×ˢ Set.univ)) :
    deriv (uF t) r_tilde = (R_top ^ 2 / r_tilde ^ 2) * deriv uQ R_top := by
  let ρf : ℝ → ℝ := fun r ↦ spatialDensity (ansatzPhaseFunc Qtilde uQ R P) t (r • e₀)
  let ρQ : ℝ → ℝ := fun R' ↦ ∫ v : Vec3, jeansPhaseFunc Qtilde uQ (R' • e₀) v
  have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₀]; exact one_ne_zero)
  have hΔf_rad : ∀ x : Vec3, ‖x‖ ∉ insert (0 : ℝ) (Sf : Set ℝ) →
      Δ (Uf t) x = 4 * π * ρf ‖x‖ := fun x hx ↦ by
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (fun h ↦ hx (by simp [h]))
    have heq := radial_integrable_of_unit_axis (G := ansatzRadial Qtilde uQ R P t) hx0 he₀
      (by simpa [ansatzPhaseFunc_def, norm_smul, he₀] using hf_int_all ‖x‖ (norm_pos_iff.mpr hx0))
    rw [hΔf x hx]; congr 1; rw [spatialDensity_def]
    change ∫ v : Vec3, ansatzRadial Qtilde uQ R P t ‖x‖
      (TauCeti.radialMomentum (x, v)) (angMomSq x v) = _
    rw [heq.2]; simp [ρf, spatialDensity_def, ansatzPhaseFunc_def, norm_smul, he₀]
  have hΔQ_rad : ∀ x : Vec3, ‖x‖ ∉ insert (0 : ℝ) (SQ_rad : Set ℝ) →
      Δ UQ x = 4 * π * ρQ ‖x‖ := fun x hx ↦ by
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (fun h ↦ hx (by simp [h]))
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let GQ : ℝ → ℝ → ℝ → ℝ := fun R' p β ↦ Qtilde (p ^ 2 / 2 + uQ R' + β / (2 * R' ^ 2)) β
    have hQ_rad_e : (fun v : Vec3 ↦ jeansPhaseFunc Qtilde uQ (‖x‖ • e₀) v) = fun v : Vec3 ↦
        GQ ‖x‖ (TauCeti.radialMomentum (‖x‖ • e₀, v)) (angMomSq (‖x‖ • e₀) v) := by
      ext v
      have hn : ‖‖x‖ • e₀‖ = ‖x‖ := by rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg hnx.le]
      rw [jeansPhaseFunc_eq_sphericalVars Qtilde uQ (smul_ne_zero hnx.ne' he₀_ne) v, hn]
    have heq := radial_integrable_of_unit_axis (G := GQ) hx0 he₀
      (by rw [← hQ_rad_e]; exact hQ_int_all ‖x‖ hnx)
    rw [hΔQ x hx, show (fun v : Vec3 ↦ jeansPhaseFunc Qtilde uQ x v) =
      fun v : Vec3 ↦ GQ ‖x‖ (TauCeti.radialMomentum (x, v)) (angMomSq x v) from
        funext (jeansPhaseFunc_eq_sphericalVars Qtilde uQ hx0), heq.2, ← hQ_rad_e]
  rw [deriv_radial_poisson_eq hUf huF_c1 hUf_c2 hΔf_rad hr_tilde hf_int_Icc,
    deriv_radial_poisson_eq hUQ huQ_c1 hUQ_c2 hΔQ_rad hR_top hQ_int_Icc]
  exact radial_poisson_flux_ratio_eq he₀ hr_tilde hR_top hZ_c1 hZ_inj hZ_det hS_open hIm
    hQ_supp (fun r hr ↦ hf_int_all r hr.1) (fun R' hR' ↦ hQ_int_all R' hR'.1) hg_int

end PlanarChangeOfVariables

end Papers.arxiv_2107_01541

end
