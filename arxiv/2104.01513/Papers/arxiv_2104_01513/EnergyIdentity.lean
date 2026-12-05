module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haixia Li, "Finite time blow-up for the
   heat flow of H-surface with constant mean curvature", arXiv:2104.01513v1,
   https://arxiv.org/abs/2104.01513v1. Original paper copyright (c) 2021 Haixia Li, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01513.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2104_01513.SpatialIdentities

/-!
# Temporal Evolution of `‖u(t)‖₂²` and the Energy Identity (`\label{lem-ei}`)

This module establishes the temporal differential identities for regular solutions
`u : ℝ → ℝ² → ℝ³` of the constant mean curvature `H₀` surface heat flow on a bounded open
domain `Ω ⊆ ℝ²`:

1. **`L²` norm evolution (`\eqref{monotonicity}`)**:
   `(d/dt) ‖u(t)‖₂² = -2 N(u(t))` on `(0, T)`.
2. **Differential energy dissipation (`\label{lem-ei}`)**:
   `(d/dt) E(u(t)) = -‖u_t(t)‖₂²` on `(0, T)`.
3. **Integrated energy identity (Lemma 2.1, `\label{lem-ei}`, `\eqref{ei}`)**:
   `∫_{t₁}^{t₂} ∫_Ω ‖u_t(s, x)‖² dx ds + E(u(t₂)) = E(u(t₁))` for all `0 ≤ t₁ ≤ t₂ < T`,
   together with monotonicity `E(u(t₂)) ≤ E(u(t₁))`.

## Main declarations

* `Papers.«arxiv-2104.01513».hasDerivAt_l2NormSq`: `(d/dt) ‖u(t)‖₂² = -2 N(u(t))`
  (`\eqref{monotonicity}`).
* `Papers.«arxiv-2104.01513».hasDerivAt_potentialEnergy`: `(d/dt) E(u(t)) = -‖u_t(t)‖₂²`.
* `Papers.«arxiv-2104.01513».energy_identity`: Lemma 2.1 (`\label{lem-ei}`, `\eqref{ei}`).
* `Papers.«arxiv-2104.01513».potentialEnergy_antitone`: monotonicity `E(u(t₂)) ≤ E(u(t₁))`.

## Source correspondence

* Section 2, Lemma 2.1 (`\label{lem-ei}`, `\label{ei}`): `hasDerivAt_potentialEnergy`,
  `energy_identity`, `potentialEnergy_antitone`.
* Section 2, Theorem 2.1 Step I (`\label{monotonicity}`): `hasDerivAt_l2NormSq`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_01513

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace Topology

private def basisX2 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

private def basisY2 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

private lemma norm_basisX2 : ‖basisX2‖ = 1 := by
  simp [basisX2, PiLp.norm_single]

private lemma norm_basisY2 : ‖basisY2‖ = 1 := by
  simp [basisY2, PiLp.norm_single]

private lemma hasDerivAt_partialX
    {u ut : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hfd : HasDerivAt (fun s ↦ fderiv ℝ (u s) x) (fderiv ℝ (ut t) x) t) :
    HasDerivAt (fun s ↦ partialX (u s) x) (partialX (ut t) x) t :=
  (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisX2).hasFDerivAt.comp_hasDerivAt
    t hfd

private lemma hasDerivAt_partialY
    {u ut : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hfd : HasDerivAt (fun s ↦ fderiv ℝ (u s) x) (fderiv ℝ (ut t) x) t) :
    HasDerivAt (fun s ↦ partialY (u s) x) (partialY (ut t) x) t :=
  (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisY2).hasFDerivAt.comp_hasDerivAt
    t hfd

private lemma exists_compact_subinterval_bound
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {T : ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) :
    ∃ (a b : ℝ), 0 < a ∧ a < t₀ ∧ t₀ < b ∧ b < T ∧
      Icc a b ⊆ Ioo 0 T ∧
      IsCompact (Icc a b ×ˢ closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := by
  obtain ⟨a, ha0, hat₀⟩ := exists_between ht₀.1
  obtain ⟨b, ht₀b, hbT⟩ := exists_between ht₀.2
  exact ⟨a, b, ha0, hat₀, ht₀b, hbT,
    fun s hs ↦ ⟨ha0.trans_le hs.1, hs.2.trans_lt hbT⟩,
    isCompact_Icc.prod hOmega_bdd.isCompact_closure,
    isFiniteMeasure_restrict.2 hOmega_bdd.measure_lt_top.ne⟩

private lemma hasDerivAt_integral_norm_sq
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {T : ℝ} {u ut : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hu_deriv : ∀ t ∈ Ioo 0 T, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))),
      HasDerivAt (fun s ↦ u s x) (ut t x) t)
    (hu_joint : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ u p.1 p.2)
      (Ioo 0 T ×ˢ closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (hut_joint : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ut p.1 p.2)
      (Ioo 0 T ×ˢ closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) :
    HasDerivAt (fun t ↦ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖u t x‖ ^ 2)
      (2 * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ⟪u t₀ x, ut t₀ x⟫_ℝ) t₀ := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))
  have hOm := Omega.isOpen.measurableSet
  obtain ⟨a, b, _, hat₀, ht₀b, _, hIcc_sub, hcomp, _⟩ :=
    exists_compact_subinterval_bound hOmega_bdd ht₀
  obtain ⟨Su, hSu⟩ := hcomp.exists_bound_of_continuousOn
    (hu_joint.mono (Set.prod_mono hIcc_sub subset_rfl))
  obtain ⟨Sut, hSut⟩ := hcomp.exists_bound_of_continuousOn
    (hut_joint.mono (Set.prod_mono hIcc_sub subset_rfl))
  let Mu : ℝ := max Su 0
  let Mut : ℝ := max Sut 0
  let C : ℝ := 2 * Mu * Mut
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun x ↦ ‖u t x‖ ^ 2) μ := by
    filter_upwards [Ioo_mem_nhds hat₀ ht₀b] with t ht
    have hc : ContinuousOn (fun x ↦ ‖u t x‖ ^ 2) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      ((hu_joint.comp (continuousOn_const.prodMk continuousOn_id)
        fun x hx ↦ ⟨hIcc_sub ⟨ht.1.le, ht.2.le⟩, subset_closure hx⟩).norm).pow 2
    exact hc.aestronglyMeasurable hOm
  have hF_int : Integrable (fun x ↦ ‖u t₀ x‖ ^ 2) μ := by
    have hc : ContinuousOn (fun x ↦ ‖u t₀ x‖ ^ 2) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      ((hu_joint.comp (continuousOn_const.prodMk continuousOn_id)
        fun x _ ↦ ⟨ht₀, subset_closure ‹_›⟩).norm).pow 2
    refine Integrable.of_bound (hc.aestronglyMeasurable hOm) (Mu ^ 2) ?_
    filter_upwards [ae_restrict_mem hOm] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hn : ‖u t₀ x‖ ≤ Mu :=
      (hSu (t₀, x) ⟨⟨hat₀.le, ht₀b.le⟩, subset_closure hx⟩).trans (le_max_left _ _)
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hF'_meas : AEStronglyMeasurable (fun x ↦ 2 * ⟪u t₀ x, ut t₀ x⟫_ℝ) μ := by
    have hcu : ContinuousOn (fun x ↦ u t₀ x) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      hu_joint.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht₀, subset_closure hx⟩
    have hcut : ContinuousOn (fun x ↦ ut t₀ x) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      hut_joint.comp (continuousOn_const.prodMk continuousOn_id)
        fun x hx ↦ ⟨ht₀, subset_closure hx⟩
    exact (continuousOn_const.mul (hcu.inner hcut)).aestronglyMeasurable hOm
  have h_bound : ∀ᵐ x ∂μ, ∀ t ∈ Ioo a b, ‖2 * ⟪u t x, ut t x⟫_ℝ‖ ≤ C := by
    filter_upwards [ae_restrict_mem hOm] with x hx t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
    have h1 : ‖u t x‖ ≤ Mu :=
      (hSu (t, x) ⟨⟨ht.1.le, ht.2.le⟩, subset_closure hx⟩).trans (le_max_left _ _)
    have h2 : ‖ut t x‖ ≤ Mut :=
      (hSut (t, x) ⟨⟨ht.1.le, ht.2.le⟩, subset_closure hx⟩).trans (le_max_left _ _)
    calc 2 * |⟪u t x, ut t x⟫_ℝ| ≤ 2 * (‖u t x‖ * ‖ut t x‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
      _ ≤ 2 * (Mu * Mut) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _)) zero_le_two
      _ = C := by ring
  have h_diff : ∀ᵐ x ∂μ, ∀ t ∈ Ioo a b,
      HasDerivAt (fun s ↦ ‖u s x‖ ^ 2) (2 * ⟪u t x, ut t x⟫_ℝ) t := by
    filter_upwards [ae_restrict_mem hOm] with x hx t ht
    have hd := (hu_deriv t (hIcc_sub ⟨ht.1.le, ht.2.le⟩) x hx).norm_sq
    exact hd.congr_deriv (by rw [real_inner_comm])
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds hat₀ ht₀b) hF_meas hF_int hF'_meas h_bound (integrable_const C) h_diff).2
  rwa [integral_const_mul] at hd_int

private lemma hasDerivAt_integral_dirichlet
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {T : ℝ} {u ut : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {du dut : ℝ → EuclideanSpace ℝ (Fin 2) →
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3))}
    (hdu_eq : ∀ t ∈ Ioo 0 T, EqOn (fderiv ℝ (u t)) (du t) (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hdut_eq : ∀ t ∈ Ioo 0 T,
      EqOn (fderiv ℝ (ut t)) (dut t) (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hu_fd_deriv : ∀ t ∈ Ioo 0 T, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))),
      HasDerivAt (fun s ↦ fderiv ℝ (u s) x) (fderiv ℝ (ut t) x) t)
    (hdu_joint : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ du p.1 p.2)
      (Ioo 0 T ×ˢ closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (hdut_joint : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ dut p.1 p.2)
      (Ioo 0 T ×ˢ closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) :
    HasDerivAt
      (fun t ↦ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        (‖partialX (u t) x‖ ^ 2 + ‖partialY (u t) x‖ ^ 2))
      (2 * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        (⟪partialX (u t₀) x, partialX (ut t₀) x⟫_ℝ +
          ⟪partialY (u t₀) x, partialY (ut t₀) x⟫_ℝ)) t₀ := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))
  have hOm := Omega.isOpen.measurableSet
  obtain ⟨a, b, _, hat₀, ht₀b, _, hIcc_sub, hcomp, _⟩ :=
    exists_compact_subinterval_bound hOmega_bdd ht₀
  obtain ⟨Sdu, hSdu⟩ := hcomp.exists_bound_of_continuousOn
    (hdu_joint.mono (Set.prod_mono hIcc_sub subset_rfl))
  obtain ⟨Sdut, hSdut⟩ := hcomp.exists_bound_of_continuousOn
    (hdut_joint.mono (Set.prod_mono hIcc_sub subset_rfl))
  let Mdu : ℝ := max Sdu 0
  let Mdut : ℝ := max Sdut 0
  let C : ℝ := 4 * Mdu * Mdut
  have hpx_bnd : ∀ t ∈ Icc a b, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))),
      ‖partialX (u t) x‖ ≤ Mdu ∧ ‖partialY (u t) x‖ ≤ Mdu := by
    intro t ht x hx
    have h1 : ‖du t x‖ ≤ Mdu :=
      (hSdu (t, x) ⟨ht, subset_closure hx⟩).trans (le_max_left _ _)
    refine ⟨?_, ?_⟩
    · calc ‖partialX (u t) x‖ = ‖du t x basisX2‖ := by
            simp [partialX_def, basisX2, hdu_eq t (hIcc_sub ht) hx]
        _ ≤ ‖du t x‖ * ‖basisX2‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ Mdu * 1 := mul_le_mul h1 norm_basisX2.le (norm_nonneg _) (le_max_right _ _)
        _ = Mdu := mul_one _
    · calc ‖partialY (u t) x‖ = ‖du t x basisY2‖ := by
            simp [partialY_def, basisY2, hdu_eq t (hIcc_sub ht) hx]
        _ ≤ ‖du t x‖ * ‖basisY2‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ Mdu * 1 := mul_le_mul h1 norm_basisY2.le (norm_nonneg _) (le_max_right _ _)
        _ = Mdu := mul_one _
  have hpxt_bnd : ∀ t ∈ Icc a b, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))),
      ‖partialX (ut t) x‖ ≤ Mdut ∧ ‖partialY (ut t) x‖ ≤ Mdut := by
    intro t ht x hx
    have h1 : ‖dut t x‖ ≤ Mdut :=
      (hSdut (t, x) ⟨ht, subset_closure hx⟩).trans (le_max_left _ _)
    refine ⟨?_, ?_⟩
    · calc ‖partialX (ut t) x‖ = ‖dut t x basisX2‖ := by
            simp [partialX_def, basisX2, hdut_eq t (hIcc_sub ht) hx]
        _ ≤ ‖dut t x‖ * ‖basisX2‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ Mdut * 1 := mul_le_mul h1 norm_basisX2.le (norm_nonneg _) (le_max_right _ _)
        _ = Mdut := mul_one _
    · calc ‖partialY (ut t) x‖ = ‖dut t x basisY2‖ := by
            simp [partialY_def, basisY2, hdut_eq t (hIcc_sub ht) hx]
        _ ≤ ‖dut t x‖ * ‖basisY2‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ Mdut * 1 := mul_le_mul h1 norm_basisY2.le (norm_nonneg _) (le_max_right _ _)
        _ = Mdut := mul_one _
  have hcont_slice (t : ℝ) (ht : t ∈ Ioo 0 T) :
      ContinuousOn (fun x ↦ ‖partialX (u t) x‖ ^ 2 + ‖partialY (u t) x‖ ^ 2)
        (Omega : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hcdu : ContinuousOn (du t) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      hdu_joint.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht, subset_closure hx⟩
    have hcX : ContinuousOn (partialX (u t)) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisX2).continuous.comp_continuousOn
        hcdu).congr fun x hx ↦ by simp [partialX_def, basisX2, hdu_eq t ht hx]
    have hcY : ContinuousOn (partialY (u t)) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisY2).continuous.comp_continuousOn
        hcdu).congr fun x hx ↦ by simp [partialY_def, basisY2, hdu_eq t ht hx]
    exact (hcX.norm.pow 2).add (hcY.norm.pow 2)
  have hF_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (fun x ↦ ‖partialX (u t) x‖ ^ 2 + ‖partialY (u t) x‖ ^ 2) μ := by
    filter_upwards [Ioo_mem_nhds hat₀ ht₀b] with t ht
    exact (hcont_slice t (hIcc_sub ⟨ht.1.le, ht.2.le⟩)).aestronglyMeasurable hOm
  have hF_int : Integrable
      (fun x ↦ ‖partialX (u t₀) x‖ ^ 2 + ‖partialY (u t₀) x‖ ^ 2) μ := by
    refine Integrable.of_bound ((hcont_slice t₀ ht₀).aestronglyMeasurable hOm)
      (Mdu ^ 2 + Mdu ^ 2) ?_
    filter_upwards [ae_restrict_mem hOm] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    obtain ⟨h1, h2⟩ := hpx_bnd t₀ ⟨hat₀.le, ht₀b.le⟩ x hx
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2)
      (pow_le_pow_left₀ (norm_nonneg _) h2 2)
  have hF'_meas : AEStronglyMeasurable
      (fun x ↦ 2 * (⟪partialX (u t₀) x, partialX (ut t₀) x⟫_ℝ +
        ⟪partialY (u t₀) x, partialY (ut t₀) x⟫_ℝ)) μ := by
    have hcdu : ContinuousOn (du t₀) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      hdu_joint.comp (continuousOn_const.prodMk continuousOn_id)
        fun x hx ↦ ⟨ht₀, subset_closure hx⟩
    have hcdut : ContinuousOn (dut t₀) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      hdut_joint.comp (continuousOn_const.prodMk continuousOn_id)
        fun x hx ↦ ⟨ht₀, subset_closure hx⟩
    have hcX : ContinuousOn (partialX (u t₀)) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisX2).continuous.comp_continuousOn
        hcdu).congr fun x hx ↦ by simp [partialX_def, basisX2, hdu_eq t₀ ht₀ hx]
    have hcY : ContinuousOn (partialY (u t₀)) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisY2).continuous.comp_continuousOn
        hcdu).congr fun x hx ↦ by simp [partialY_def, basisY2, hdu_eq t₀ ht₀ hx]
    have hcXt : ContinuousOn (partialX (ut t₀)) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisX2).continuous.comp_continuousOn
        hcdut).congr fun x hx ↦ by simp [partialX_def, basisX2, hdut_eq t₀ ht₀ hx]
    have hcYt : ContinuousOn (partialY (ut t₀)) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisY2).continuous.comp_continuousOn
        hcdut).congr fun x hx ↦ by simp [partialY_def, basisY2, hdut_eq t₀ ht₀ hx]
    exact (continuousOn_const.mul ((hcX.inner hcXt).add (hcY.inner hcYt))).aestronglyMeasurable hOm
  have h_bound : ∀ᵐ x ∂μ, ∀ t ∈ Ioo a b,
      ‖2 * (⟪partialX (u t) x, partialX (ut t) x⟫_ℝ +
        ⟪partialY (u t) x, partialY (ut t) x⟫_ℝ)‖ ≤ C := by
    filter_upwards [ae_restrict_mem hOm] with x hx t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
    obtain ⟨hx1, hy1⟩ := hpx_bnd t ⟨ht.1.le, ht.2.le⟩ x hx
    obtain ⟨hx2, hy2⟩ := hpxt_bnd t ⟨ht.1.le, ht.2.le⟩ x hx
    have h1 : |⟪partialX (u t) x, partialX (ut t) x⟫_ℝ| ≤ Mdu * Mdut :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hx1 hx2 (norm_nonneg _) (le_max_right _ _))
    have h2 : |⟪partialY (u t) x, partialY (ut t) x⟫_ℝ| ≤ Mdu * Mdut :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hy1 hy2 (norm_nonneg _) (le_max_right _ _))
    have habs : |⟪partialX (u t) x, partialX (ut t) x⟫_ℝ +
        ⟪partialY (u t) x, partialY (ut t) x⟫_ℝ| ≤ 2 * (Mdu * Mdut) :=
      (abs_add_le _ _).trans (by linarith)
    calc 2 * |⟪partialX (u t) x, partialX (ut t) x⟫_ℝ +
          ⟪partialY (u t) x, partialY (ut t) x⟫_ℝ|
        ≤ 2 * (2 * (Mdu * Mdut)) := mul_le_mul_of_nonneg_left habs zero_le_two
      _ = C := by ring
  have h_diff : ∀ᵐ x ∂μ, ∀ t ∈ Ioo a b,
      HasDerivAt (fun s ↦ ‖partialX (u s) x‖ ^ 2 + ‖partialY (u s) x‖ ^ 2)
        (2 * (⟪partialX (u t) x, partialX (ut t) x⟫_ℝ +
          ⟪partialY (u t) x, partialY (ut t) x⟫_ℝ)) t := by
    filter_upwards [ae_restrict_mem hOm] with x hx t ht
    have hfd := hu_fd_deriv t (hIcc_sub ⟨ht.1.le, ht.2.le⟩) x hx
    have hd1 := (hasDerivAt_partialX hfd).norm_sq
    have hd2 := (hasDerivAt_partialY hfd).norm_sq
    convert hd1.add hd2 using 1
    rw [real_inner_comm (partialX (ut t) x), real_inner_comm (partialY (ut t) x)]
    ring
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds hat₀ ht₀b) hF_meas hF_int hF'_meas h_bound (integrable_const C) h_diff).2
  rwa [integral_const_mul] at hd_int

private lemma hasDerivAt_integral_tripleVolume
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {T : ℝ} {u ut : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {du dut : ℝ → EuclideanSpace ℝ (Fin 2) →
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3))}
    (hdu_eq : ∀ t ∈ Ioo 0 T, EqOn (fderiv ℝ (u t)) (du t) (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hdut_eq : ∀ t ∈ Ioo 0 T,
      EqOn (fderiv ℝ (ut t)) (dut t) (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hu_deriv : ∀ t ∈ Ioo 0 T, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))),
      HasDerivAt (fun s ↦ u s x) (ut t x) t)
    (hu_fd_deriv : ∀ t ∈ Ioo 0 T, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))),
      HasDerivAt (fun s ↦ fderiv ℝ (u s) x) (fderiv ℝ (ut t) x) t)
    (hu_joint : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ u p.1 p.2)
      (Ioo 0 T ×ˢ closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (hut_joint : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ut p.1 p.2)
      (Ioo 0 T ×ˢ closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (hdu_joint : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ du p.1 p.2)
      (Ioo 0 T ×ˢ closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (hdut_joint : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ dut p.1 p.2)
      (Ioo 0 T ×ˢ closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) :
    HasDerivAt
      (fun t ↦ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪u t x, vec3Cross (partialX (u t) x) (partialY (u t) x)⟫_ℝ)
      (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        (⟪ut t₀ x, vec3Cross (partialX (u t₀) x) (partialY (u t₀) x)⟫_ℝ +
          ⟪u t₀ x, vec3Cross (partialX (ut t₀) x) (partialY (u t₀) x)⟫_ℝ +
          ⟪u t₀ x, vec3Cross (partialX (u t₀) x) (partialY (ut t₀) x)⟫_ℝ)) t₀ := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))
  have hOm := Omega.isOpen.measurableSet
  obtain ⟨a, b, _, hat₀, ht₀b, _, hIcc_sub, hcomp, _⟩ :=
    exists_compact_subinterval_bound hOmega_bdd ht₀
  obtain ⟨Su, hSu⟩ := hcomp.exists_bound_of_continuousOn
    (hu_joint.mono (Set.prod_mono hIcc_sub subset_rfl))
  obtain ⟨Sut, hSut⟩ := hcomp.exists_bound_of_continuousOn
    (hut_joint.mono (Set.prod_mono hIcc_sub subset_rfl))
  obtain ⟨Sdu, hSdu⟩ := hcomp.exists_bound_of_continuousOn
    (hdu_joint.mono (Set.prod_mono hIcc_sub subset_rfl))
  obtain ⟨Sdut, hSdut⟩ := hcomp.exists_bound_of_continuousOn
    (hdut_joint.mono (Set.prod_mono hIcc_sub subset_rfl))
  let Mu : ℝ := max Su 0
  let Mut : ℝ := max Sut 0
  let Mdu : ℝ := max Sdu 0
  let Mdut : ℝ := max Sdut 0
  let C : ℝ := Mut * (Mdu * Mdu) + Mu * (Mdut * Mdu) + Mu * (Mdu * Mdut)
  have hpx_bnd : ∀ t ∈ Icc a b, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))),
      ‖partialX (u t) x‖ ≤ Mdu ∧ ‖partialY (u t) x‖ ≤ Mdu := by
    intro t ht x hx
    have h1 : ‖du t x‖ ≤ Mdu :=
      (hSdu (t, x) ⟨ht, subset_closure hx⟩).trans (le_max_left _ _)
    refine ⟨?_, ?_⟩
    · calc ‖partialX (u t) x‖ = ‖du t x basisX2‖ := by
            simp [partialX_def, basisX2, hdu_eq t (hIcc_sub ht) hx]
        _ ≤ ‖du t x‖ * ‖basisX2‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ Mdu * 1 := mul_le_mul h1 norm_basisX2.le (norm_nonneg _) (le_max_right _ _)
        _ = Mdu := mul_one _
    · calc ‖partialY (u t) x‖ = ‖du t x basisY2‖ := by
            simp [partialY_def, basisY2, hdu_eq t (hIcc_sub ht) hx]
        _ ≤ ‖du t x‖ * ‖basisY2‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ Mdu * 1 := mul_le_mul h1 norm_basisY2.le (norm_nonneg _) (le_max_right _ _)
        _ = Mdu := mul_one _
  have hpxt_bnd : ∀ t ∈ Icc a b, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))),
      ‖partialX (ut t) x‖ ≤ Mdut ∧ ‖partialY (ut t) x‖ ≤ Mdut := by
    intro t ht x hx
    have h1 : ‖dut t x‖ ≤ Mdut :=
      (hSdut (t, x) ⟨ht, subset_closure hx⟩).trans (le_max_left _ _)
    refine ⟨?_, ?_⟩
    · calc ‖partialX (ut t) x‖ = ‖dut t x basisX2‖ := by
            simp [partialX_def, basisX2, hdut_eq t (hIcc_sub ht) hx]
        _ ≤ ‖dut t x‖ * ‖basisX2‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ Mdut * 1 := mul_le_mul h1 norm_basisX2.le (norm_nonneg _) (le_max_right _ _)
        _ = Mdut := mul_one _
    · calc ‖partialY (ut t) x‖ = ‖dut t x basisY2‖ := by
            simp [partialY_def, basisY2, hdut_eq t (hIcc_sub ht) hx]
        _ ≤ ‖dut t x‖ * ‖basisY2‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ Mdut * 1 := mul_le_mul h1 norm_basisY2.le (norm_nonneg _) (le_max_right _ _)
        _ = Mdut := mul_one _
  have hcont_F (t : ℝ) (ht : t ∈ Ioo 0 T) :
      ContinuousOn (fun x ↦ ⟪u t x, vec3Cross (partialX (u t) x) (partialY (u t) x)⟫_ℝ)
        (Omega : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hcu : ContinuousOn (u t) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      hu_joint.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht, subset_closure hx⟩
    have hcdu : ContinuousOn (du t) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      hdu_joint.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht, subset_closure hx⟩
    have hcX : ContinuousOn (partialX (u t)) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisX2).continuous.comp_continuousOn
        hcdu).congr fun x hx ↦ by simp [partialX_def, basisX2, hdu_eq t ht hx]
    have hcY : ContinuousOn (partialY (u t)) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisY2).continuous.comp_continuousOn
        hcdu).congr fun x hx ↦ by simp [partialY_def, basisY2, hdu_eq t ht hx]
    exact hcu.inner (vec3CrossBilinL.continuous₂.comp_continuousOn (hcX.prodMk hcY))
  have hF_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable
        (fun x ↦ ⟪u t x, vec3Cross (partialX (u t) x) (partialY (u t) x)⟫_ℝ) μ := by
    filter_upwards [Ioo_mem_nhds hat₀ ht₀b] with t ht
    exact (hcont_F t (hIcc_sub ⟨ht.1.le, ht.2.le⟩)).aestronglyMeasurable hOm
  have hF_int : Integrable
      (fun x ↦ ⟪u t₀ x, vec3Cross (partialX (u t₀) x) (partialY (u t₀) x)⟫_ℝ) μ := by
    refine Integrable.of_bound ((hcont_F t₀ ht₀).aestronglyMeasurable hOm) (Mu * (Mdu * Mdu)) ?_
    filter_upwards [ae_restrict_mem hOm] with x hx
    rw [Real.norm_eq_abs]
    have hu_le : ‖u t₀ x‖ ≤ Mu :=
      (hSu (t₀, x) ⟨⟨hat₀.le, ht₀b.le⟩, subset_closure hx⟩).trans (le_max_left _ _)
    obtain ⟨hx1, hy1⟩ := hpx_bnd t₀ ⟨hat₀.le, ht₀b.le⟩ x hx
    calc |⟪u t₀ x, vec3Cross (partialX (u t₀) x) (partialY (u t₀) x)⟫_ℝ|
        ≤ ‖u t₀ x‖ * ‖vec3Cross (partialX (u t₀) x) (partialY (u t₀) x)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖u t₀ x‖ * (‖partialX (u t₀) x‖ * ‖partialY (u t₀) x‖) :=
          mul_le_mul_of_nonneg_left (norm_vec3Cross_le _ _) (norm_nonneg _)
      _ ≤ Mu * (Mdu * Mdu) :=
          mul_le_mul hu_le (mul_le_mul hx1 hy1 (norm_nonneg _) (le_max_right _ _))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (le_max_right _ _)
  have hF'_meas : AEStronglyMeasurable
      (fun x ↦ ⟪ut t₀ x, vec3Cross (partialX (u t₀) x) (partialY (u t₀) x)⟫_ℝ +
        ⟪u t₀ x, vec3Cross (partialX (ut t₀) x) (partialY (u t₀) x)⟫_ℝ +
        ⟪u t₀ x, vec3Cross (partialX (u t₀) x) (partialY (ut t₀) x)⟫_ℝ) μ := by
    have hcu : ContinuousOn (u t₀) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      hu_joint.comp (continuousOn_const.prodMk continuousOn_id)
        fun x hx ↦ ⟨ht₀, subset_closure hx⟩
    have hcut : ContinuousOn (ut t₀) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      hut_joint.comp (continuousOn_const.prodMk continuousOn_id)
        fun x hx ↦ ⟨ht₀, subset_closure hx⟩
    have hcdu : ContinuousOn (du t₀) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      hdu_joint.comp (continuousOn_const.prodMk continuousOn_id)
        fun x hx ↦ ⟨ht₀, subset_closure hx⟩
    have hcdut : ContinuousOn (dut t₀) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      hdut_joint.comp (continuousOn_const.prodMk continuousOn_id)
        fun x hx ↦ ⟨ht₀, subset_closure hx⟩
    have hcX : ContinuousOn (partialX (u t₀)) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisX2).continuous.comp_continuousOn
        hcdu).congr fun x hx ↦ by simp [partialX_def, basisX2, hdu_eq t₀ ht₀ hx]
    have hcY : ContinuousOn (partialY (u t₀)) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisY2).continuous.comp_continuousOn
        hcdu).congr fun x hx ↦ by simp [partialY_def, basisY2, hdu_eq t₀ ht₀ hx]
    have hcXt : ContinuousOn (partialX (ut t₀)) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisX2).continuous.comp_continuousOn
        hcdut).congr fun x hx ↦ by simp [partialX_def, basisX2, hdut_eq t₀ ht₀ hx]
    have hcYt : ContinuousOn (partialY (ut t₀)) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisY2).continuous.comp_continuousOn
        hcdut).congr fun x hx ↦ by simp [partialY_def, basisY2, hdut_eq t₀ ht₀ hx]
    have ht1 := hcut.inner (𝕜 := ℝ)
      (vec3CrossBilinL.continuous₂.comp_continuousOn (hcX.prodMk hcY))
    have ht2 := hcu.inner (𝕜 := ℝ)
      (vec3CrossBilinL.continuous₂.comp_continuousOn (hcXt.prodMk hcY))
    have ht3 := hcu.inner (𝕜 := ℝ)
      (vec3CrossBilinL.continuous₂.comp_continuousOn (hcX.prodMk hcYt))
    exact ((ht1.add ht2).add ht3).aestronglyMeasurable hOm
  have h_bound : ∀ᵐ x ∂μ, ∀ t ∈ Ioo a b,
      ‖⟪ut t x, vec3Cross (partialX (u t) x) (partialY (u t) x)⟫_ℝ +
        ⟪u t x, vec3Cross (partialX (ut t) x) (partialY (u t) x)⟫_ℝ +
        ⟪u t x, vec3Cross (partialX (u t) x) (partialY (ut t) x)⟫_ℝ‖ ≤ C := by
    filter_upwards [ae_restrict_mem hOm] with x hx t ht
    rw [Real.norm_eq_abs]
    have hu_le : ‖u t x‖ ≤ Mu :=
      (hSu (t, x) ⟨⟨ht.1.le, ht.2.le⟩, subset_closure hx⟩).trans (le_max_left _ _)
    have hut_le : ‖ut t x‖ ≤ Mut :=
      (hSut (t, x) ⟨⟨ht.1.le, ht.2.le⟩, subset_closure hx⟩).trans (le_max_left _ _)
    obtain ⟨hx1, hy1⟩ := hpx_bnd t ⟨ht.1.le, ht.2.le⟩ x hx
    obtain ⟨hx2, hy2⟩ := hpxt_bnd t ⟨ht.1.le, ht.2.le⟩ x hx
    have h1 : |⟪ut t x, vec3Cross (partialX (u t) x) (partialY (u t) x)⟫_ℝ| ≤
        Mut * (Mdu * Mdu) :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (norm_vec3Cross_le _ _)
        (norm_nonneg _)).trans (mul_le_mul hut_le (mul_le_mul hx1 hy1 (norm_nonneg _)
        (le_max_right _ _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (le_max_right _ _)))
    have h2 : |⟪u t x, vec3Cross (partialX (ut t) x) (partialY (u t) x)⟫_ℝ| ≤
        Mu * (Mdut * Mdu) :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (norm_vec3Cross_le _ _)
        (norm_nonneg _)).trans (mul_le_mul hu_le (mul_le_mul hx2 hy1 (norm_nonneg _)
        (le_max_right _ _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (le_max_right _ _)))
    have h3 : |⟪u t x, vec3Cross (partialX (u t) x) (partialY (ut t) x)⟫_ℝ| ≤
        Mu * (Mdu * Mdut) :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (norm_vec3Cross_le _ _)
        (norm_nonneg _)).trans (mul_le_mul hu_le (mul_le_mul hx1 hy2 (norm_nonneg _)
        (le_max_right _ _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (le_max_right _ _)))
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
  have h_diff : ∀ᵐ x ∂μ, ∀ t ∈ Ioo a b,
      HasDerivAt (fun s ↦ ⟪u s x, vec3Cross (partialX (u s) x) (partialY (u s) x)⟫_ℝ)
        (⟪ut t x, vec3Cross (partialX (u t) x) (partialY (u t) x)⟫_ℝ +
          ⟪u t x, vec3Cross (partialX (ut t) x) (partialY (u t) x)⟫_ℝ +
          ⟪u t x, vec3Cross (partialX (u t) x) (partialY (ut t) x)⟫_ℝ) t := by
    filter_upwards [ae_restrict_mem hOm] with x hx t ht
    have hmem := hIcc_sub ⟨ht.1.le, ht.2.le⟩
    have hdu_t := hu_deriv t hmem x hx
    have hfd_t := hu_fd_deriv t hmem x hx
    have hcr := (vec3CrossBilinL.hasFDerivAt_of_bilinear
      (hasDerivAt_partialX hfd_t) (hasDerivAt_partialY hfd_t)).hasDerivAt
    have htot := hdu_t.inner (𝕜 := ℝ) hcr
    refine htot.congr_deriv ?_
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precompR_apply,
      ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.toSpanSingleton_apply, vec3CrossBilinL_apply, one_smul]
    rw [inner_add_right]
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds hat₀ ht₀b) hF_meas hF_int hF'_meas h_bound (integrable_const C) h_diff).2

/-- Differential identity (`\eqref{monotonicity}`) for a regular solution to the `H₀`-surface
heat flow: `(d/dt) ‖u(t)‖₂² = -2 N(u(t))` for every `t ∈ (0, T)`. -/
theorem hasDerivAt_l2NormSq
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {H₀ : ℝ} {u₀ : H10Vec3 Omega} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hflow : IsRegularHSurfaceFlow H₀ Omega u₀ T u) :
    ∃ uSob : ℝ → H10Vec3 Omega,
      uSob 0 = u₀ ∧
      ContinuousOn uSob (Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, ∀ i : Fin 3,
        (TauCeti.W1p.value (uSob t i : TauCeti.W1p volume Omega 2) :
          EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Omega] fun x ↦ u t x i) ∧
      ∀ t ∈ Ioo 0 T,
        HasDerivAt (fun s ↦ l2NormSq (uSob s)) (-2 * nehariFunctional H₀ (uSob t)) t := by
  obtain ⟨hT, uSob, ut, du, dut, hu₀, huSob_cont, _, hu_ae, hreg,
    hu_joint, hdu_joint, hut_joint, hdut_joint, _⟩ := hflow
  refine ⟨uSob, hu₀, huSob_cont, hu_ae, fun t ht ↦ ?_⟩
  have hOm := Omega.isOpen.measurableSet
  obtain ⟨hu_cd, _, _, _, _, hu_h2, _, _, _, _, _, hpde⟩ := hreg t ht
  have hd_int := hasDerivAt_integral_norm_sq hOmega_bdd
    (fun s hs x hx ↦ (hreg s hs).2.2.2.2.2.2.2.2.2.2.2 x hx |>.1)
    hu_joint hut_joint ht
  have hcongr : (fun s ↦ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖u s x‖ ^ 2) =ᶠ[𝓝 t]
      fun s ↦ l2NormSq (uSob s) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (l2NormSq_eq_setIntegral_of_ae_eq (hu_ae s (Ioo_subset_Ico_self hs))).symm
  have hd_l2 := hd_int.congr_of_eventuallyEq hcongr.symm
  have hgreen := integral_inner_laplacian_self hu_cd (hu_ae t (Ioo_subset_Ico_self ht)) hu_h2
  have hvol := tripleVolumeIntegral_eq_setIntegral_of_contDiffOn
    (hu_cd.of_le one_le_two) (hu_ae t (Ioo_subset_Ico_self ht))
  have hint_eq :
      2 * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ⟪u t x, ut t x⟫_ℝ =
        -2 * nehariFunctional H₀ (uSob t) := by
    have hpt : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪u t x, ut t x⟫_ℝ =
          ⟪u t x, Δ (u t) x⟫_ℝ -
            (2 * H₀) * ⟪u t x, vec3Cross (partialX (u t) x) (partialY (u t) x)⟫_ℝ := by
      intro x hx
      rw [(hpde x hx).2.2, inner_sub_right, inner_smul_right]
    rw [integral_congr_ae ((ae_restrict_iff' hOm).2 (ae_of_all _ hpt))]
    have h1 : Integrable (fun x ↦ ⟪u t x, Δ (u t) x⟫_ℝ)
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := by
      have hi (i : Fin 3) : Integrable (fun x ↦ u t x i * Δ (u t) x i)
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := by
        have hm1 : MemLp (fun x ↦ u t x i) 2
            (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
          (Lp.memLp (TauCeti.W1p.value
            (uSob t i : TauCeti.W1p volume Omega 2))).ae_eq (hu_ae t (Ioo_subset_Ico_self ht) i)
        have hm2 : MemLp (fun x ↦ Δ (u t) x i) 2
            (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := by
          refine (memLp_laplacian_coord_of_memLp_iteratedFDeriv hu_cd hu_h2 i).ae_eq ?_
          filter_upwards [ae_restrict_mem hOm] with x hxΩ
          exact (laplacian_apply ((hu_cd x hxΩ).contDiffAt (Omega.isOpen.mem_nhds hxΩ)) i).symm
        exact hm1.integrable_mul hm2
      simp_rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_three]
      exact ((hi 0).add ((hi 1).add (hi 2))).congr
        (Filter.Eventually.of_forall fun x ↦ by simp [Pi.add_apply]; ring)
    have h2 : Integrable (fun x ↦
        (2 * H₀) * ⟪u t x, vec3Cross (partialX (u t) x) (partialY (u t) x)⟫_ℝ)
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := by
      have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
        isFiniteMeasure_restrict.2 hOmega_bdd.measure_lt_top.ne
      obtain ⟨a, ha0, hat⟩ := exists_between ht.1
      obtain ⟨b, htb, hbT⟩ := exists_between ht.2
      have hcomp : IsCompact (Icc a b ×ˢ closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
        isCompact_Icc.prod hOmega_bdd.isCompact_closure
      obtain ⟨Su, hSu⟩ := hcomp.exists_bound_of_continuousOn
        (hu_joint.mono (Set.prod_mono (fun s hs ↦ ⟨ha0.trans_le hs.1, hs.2.trans_lt hbT⟩)
          subset_rfl))
      obtain ⟨Sdu, hSdu⟩ := hcomp.exists_bound_of_continuousOn
        (hdu_joint.mono (Set.prod_mono (fun s hs ↦ ⟨ha0.trans_le hs.1, hs.2.trans_lt hbT⟩)
          subset_rfl))
      have hm : AEStronglyMeasurable (fun x ↦
          (2 * H₀) * ⟪u t x, vec3Cross (partialX (u t) x) (partialY (u t) x)⟫_ℝ)
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := by
        have hcu : ContinuousOn (u t) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
          hu_joint.comp (continuousOn_const.prodMk continuousOn_id)
            fun x hx ↦ ⟨ht, subset_closure hx⟩
        have hcdu : ContinuousOn (du t) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
          hdu_joint.comp (continuousOn_const.prodMk continuousOn_id)
            fun x hx ↦ ⟨ht, subset_closure hx⟩
        have hcX : ContinuousOn (partialX (u t)) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisX2).continuous
            |>.comp_continuousOn hcdu).congr fun x hx ↦ by
            simp [partialX_def, basisX2, (hreg t ht).2.2.2.2.1 hx]
        have hcY : ContinuousOn (partialY (u t)) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisY2).continuous
            |>.comp_continuousOn hcdu).congr fun x hx ↦ by
            simp [partialY_def, basisY2, (hreg t ht).2.2.2.2.1 hx]
        exact (continuousOn_const.mul
          (hcu.inner (vec3CrossBilinL.continuous₂.comp_continuousOn
            (hcX.prodMk hcY)))).aestronglyMeasurable hOm
      refine Integrable.of_bound hm (|2 * H₀| * (max Su 0 * (max Sdu 0 * max Sdu 0))) ?_
      filter_upwards [ae_restrict_mem hOm] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      have hu_le : ‖u t x‖ ≤ max Su 0 :=
        (hSu (t, x) ⟨⟨hat.le, htb.le⟩, subset_closure hx⟩).trans (le_max_left _ _)
      have hdu_le : ‖du t x‖ ≤ max Sdu 0 :=
        (hSdu (t, x) ⟨⟨hat.le, htb.le⟩, subset_closure hx⟩).trans (le_max_left _ _)
      have hpx_le : ‖partialX (u t) x‖ ≤ max Sdu 0 := by
        calc ‖partialX (u t) x‖ = ‖du t x basisX2‖ := by
              simp [partialX_def, basisX2, (hreg t ht).2.2.2.2.1 hx]
          _ ≤ ‖du t x‖ * ‖basisX2‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ max Sdu 0 * 1 := mul_le_mul hdu_le norm_basisX2.le (norm_nonneg _) (le_max_right _ _)
          _ = max Sdu 0 := mul_one _
      have hpy_le : ‖partialY (u t) x‖ ≤ max Sdu 0 := by
        calc ‖partialY (u t) x‖ = ‖du t x basisY2‖ := by
              simp [partialY_def, basisY2, (hreg t ht).2.2.2.2.1 hx]
          _ ≤ ‖du t x‖ * ‖basisY2‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ max Sdu 0 * 1 := mul_le_mul hdu_le norm_basisY2.le (norm_nonneg _) (le_max_right _ _)
          _ = max Sdu 0 := mul_one _
      exact mul_le_mul_of_nonneg_left
        ((abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (norm_vec3Cross_le _ _)
          (norm_nonneg _)).trans (mul_le_mul hu_le (mul_le_mul hpx_le hpy_le (norm_nonneg _)
          (le_max_right _ _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (le_max_right _ _))))
        (abs_nonneg _)
    rw [integral_sub h1 h2, integral_const_mul, hgreen, ← hvol, nehariFunctional_def]
    ring
  rwa [hint_eq] at hd_l2

/-- Differential energy dissipation identity on `(0, T)` (`\label{lem-ei}`):
`(d/dt) E(u(t)) = -∫_Ω ‖u_t(t, x)‖² dx` for every `t ∈ (0, T)`. -/
theorem hasDerivAt_potentialEnergy
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {H₀ : ℝ} {u₀ : H10Vec3 Omega} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hflow : IsRegularHSurfaceFlow H₀ Omega u₀ T u) :
    ∃ (uSob : ℝ → H10Vec3 Omega)
      (ut : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)),
      uSob 0 = u₀ ∧
      ContinuousOn uSob (Ico 0 T) ∧
      ContinuousWithinAt (fun t ↦ tripleVolumeIntegral (uSob t)) (Ici 0) 0 ∧
      (∀ t ∈ Ico 0 T, ∀ i : Fin 3,
        (TauCeti.W1p.value (uSob t i : TauCeti.W1p volume Omega 2) :
          EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Omega] fun x ↦ u t x i) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        HasDerivAt (fun s ↦ u s x) (ut t x) t) ∧
      (∀ t ∈ Ioo 0 T,
        ContinuousOn (ut t) (closure (Omega : Set (EuclideanSpace ℝ (Fin 2))))) ∧
      (∀ t ∈ Ioo 0 T,
        ContinuousOn (fderiv ℝ (ut t)) (Omega : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ u p.1 p.2)
        (Ioo 0 T ×ˢ closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ut p.1 p.2)
        (Ioo 0 T ×ˢ closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ t ∈ Ico 0 T,
        IntegrableOn (fun s ↦ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖ut s x‖ ^ 2)
          (Ioc 0 t)) ∧
      ∀ t ∈ Ioo 0 T,
        HasDerivAt (fun s ↦ potentialEnergy H₀ (uSob s))
          (-(∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖ut t x‖ ^ 2)) t := by
  obtain ⟨hT, uSob, ut, du, dut, hu₀, huSob_cont, hvol_cont0, hu_ae, hreg,
    hu_joint, hdu_joint, hut_joint, hdut_joint, hut_int⟩ := hflow
  refine ⟨uSob, ut, hu₀, huSob_cont, hvol_cont0, hu_ae,
    (fun t ht x hx ↦ (hreg t ht).2.2.2.2.2.2.2.2.2.2.2 x hx |>.1),
    (fun t ht ↦ (hreg t ht).2.2.2.2.2.2.2.1),
    (fun t ht ↦ (hreg t ht).2.2.2.2.2.2.1.continuousOn_fderiv_of_isOpen Omega.isOpen le_rfl),
    hu_joint, hut_joint, hut_int, fun t ht ↦ ?_⟩
  have hOm := Omega.isOpen.measurableSet
  obtain ⟨hu_cd, hu_cl, _, hdu_cl, hdu_eq, hu_h2,
    hut_cd, hut_cl, hut_zero, hdut_cl, hdut_eq, hpde⟩ := hreg t ht
  have hd_dir0 := hasDerivAt_integral_dirichlet hOmega_bdd
    (fun s hs ↦ (hreg s hs).2.2.2.2.1) (fun s hs ↦ (hreg s hs).2.2.2.2.2.2.2.2.2.2.1)
    (fun s hs x hx ↦ (hreg s hs).2.2.2.2.2.2.2.2.2.2.2 x hx |>.2.1)
    hdu_joint hdut_joint ht
  have hcongr_dir :
      (fun s ↦ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        (‖partialX (u s) x‖ ^ 2 + ‖partialY (u s) x‖ ^ 2)) =ᶠ[𝓝 t]
      fun s ↦ dirichletNormSq (uSob s) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (dirichletNormSq_eq_setIntegral_of_contDiffOn ((hreg s hs).1.of_le one_le_two)
      (hu_ae s (Ioo_subset_Ico_self hs))).symm
  have hd_dir := hd_dir0.congr_of_eventuallyEq hcongr_dir.symm
  have hd_vol0 := hasDerivAt_integral_tripleVolume hOmega_bdd
    (fun s hs ↦ (hreg s hs).2.2.2.2.1) (fun s hs ↦ (hreg s hs).2.2.2.2.2.2.2.2.2.2.1)
    (fun s hs x hx ↦ (hreg s hs).2.2.2.2.2.2.2.2.2.2.2 x hx |>.1)
    (fun s hs x hx ↦ (hreg s hs).2.2.2.2.2.2.2.2.2.2.2 x hx |>.2.1)
    hu_joint hut_joint hdu_joint hdut_joint ht
  have hcongr_vol :
      (fun s ↦ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪u s x, vec3Cross (partialX (u s) x) (partialY (u s) x)⟫_ℝ) =ᶠ[𝓝 t]
      fun s ↦ tripleVolumeIntegral (uSob s) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (tripleVolumeIntegral_eq_setIntegral_of_contDiffOn ((hreg s hs).1.of_le one_le_two)
      (hu_ae s (Ioo_subset_Ico_self hs))).symm
  have hd_vol := hd_vol0.congr_of_eventuallyEq hcongr_vol.symm
  have hgreen_ut := integral_inner_laplacian_test hOmega_bdd hu_cd
    (hu_ae t (Ioo_subset_Ico_self ht)) hu_h2 hut_cd hut_cl hut_zero hdut_cl hdut_eq
  have hibp_ut := integral_tripleVolume_ibp hOmega_bdd hu_cd hu_cl hdu_cl hdu_eq
    hut_cd hut_cl hut_zero hdut_cl hdut_eq
  have hvol_deriv_eq :
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        (⟪ut t x, vec3Cross (partialX (u t) x) (partialY (u t) x)⟫_ℝ +
          ⟪u t x, vec3Cross (partialX (ut t) x) (partialY (u t) x)⟫_ℝ +
          ⟪u t x, vec3Cross (partialX (u t) x) (partialY (ut t) x)⟫_ℝ) =
      3 * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪ut t x, vec3Cross (partialX (u t) x) (partialY (u t) x)⟫_ℝ := by
    have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
      isFiniteMeasure_restrict.2 hOmega_bdd.measure_lt_top.ne
    obtain ⟨Su, hSu⟩ := hOmega_bdd.isCompact_closure.exists_bound_of_continuousOn hu_cl
    obtain ⟨Sut, hSut⟩ := hOmega_bdd.isCompact_closure.exists_bound_of_continuousOn hut_cl
    obtain ⟨Sdu, hSdu⟩ := hOmega_bdd.isCompact_closure.exists_bound_of_continuousOn hdu_cl
    obtain ⟨Sdut, hSdut⟩ := hOmega_bdd.isCompact_closure.exists_bound_of_continuousOn hdut_cl
    let Mu := max Su 0; let Mut := max Sut 0; let Mdu := max Sdu 0; let Mdut := max Sdut 0
    have hint_a : Integrable (fun x ↦
        ⟪ut t x, vec3Cross (partialX (u t) x) (partialY (u t) x)⟫_ℝ)
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := by
      have hm : AEStronglyMeasurable (fun x ↦
          ⟪ut t x, vec3Cross (partialX (u t) x) (partialY (u t) x)⟫_ℝ)
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := by
        have hcX : ContinuousOn (partialX (u t)) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisX2).continuous
            |>.comp_continuousOn (hdu_cl.mono subset_closure)).congr fun x hx ↦ by
            simp [partialX_def, basisX2, hdu_eq hx]
        have hcY : ContinuousOn (partialY (u t)) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisY2).continuous
            |>.comp_continuousOn (hdu_cl.mono subset_closure)).congr fun x hx ↦ by
            simp [partialY_def, basisY2, hdu_eq hx]
        exact ((hut_cl.mono subset_closure).inner
          (vec3CrossBilinL.continuous₂.comp_continuousOn (hcX.prodMk hcY))).aestronglyMeasurable hOm
      refine Integrable.of_bound hm (Mut * (Mdu * Mdu)) ?_
      filter_upwards [ae_restrict_mem hOm] with x hx
      rw [Real.norm_eq_abs]
      have h1 : ‖ut t x‖ ≤ Mut := (hSut x (subset_closure hx)).trans (le_max_left _ _)
      have h2 : ‖partialX (u t) x‖ ≤ Mdu := by
        calc ‖partialX (u t) x‖ = ‖du t x basisX2‖ := by
              simp [partialX_def, basisX2, hdu_eq hx]
          _ ≤ ‖du t x‖ * ‖basisX2‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ Mdu * 1 := mul_le_mul ((hSdu x (subset_closure hx)).trans (le_max_left _ _))
              norm_basisX2.le (norm_nonneg _) (le_max_right _ _)
          _ = Mdu := mul_one _
      have h3 : ‖partialY (u t) x‖ ≤ Mdu := by
        calc ‖partialY (u t) x‖ = ‖du t x basisY2‖ := by
              simp [partialY_def, basisY2, hdu_eq hx]
          _ ≤ ‖du t x‖ * ‖basisY2‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ Mdu * 1 := mul_le_mul ((hSdu x (subset_closure hx)).trans (le_max_left _ _))
              norm_basisY2.le (norm_nonneg _) (le_max_right _ _)
          _ = Mdu := mul_one _
      exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (norm_vec3Cross_le _ _)
        (norm_nonneg _)).trans (mul_le_mul h1 (mul_le_mul h2 h3 (norm_nonneg _)
        (le_max_right _ _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (le_max_right _ _)))
    have hint_b : Integrable (fun x ↦
        ⟪u t x, vec3Cross (partialX (ut t) x) (partialY (u t) x)⟫_ℝ +
          ⟪u t x, vec3Cross (partialX (u t) x) (partialY (ut t) x)⟫_ℝ)
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := by
      have hm : AEStronglyMeasurable (fun x ↦
          ⟪u t x, vec3Cross (partialX (ut t) x) (partialY (u t) x)⟫_ℝ +
            ⟪u t x, vec3Cross (partialX (u t) x) (partialY (ut t) x)⟫_ℝ)
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := by
        have hcX : ContinuousOn (partialX (u t)) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisX2).continuous
            |>.comp_continuousOn (hdu_cl.mono subset_closure)).congr fun x hx ↦ by
            simp [partialX_def, basisX2, hdu_eq hx]
        have hcY : ContinuousOn (partialY (u t)) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisY2).continuous
            |>.comp_continuousOn (hdu_cl.mono subset_closure)).congr fun x hx ↦ by
            simp [partialY_def, basisY2, hdu_eq hx]
        have hcXt : ContinuousOn (partialX (ut t)) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisX2).continuous
            |>.comp_continuousOn (hdut_cl.mono subset_closure)).congr fun x hx ↦ by
            simp [partialX_def, basisX2, hdut_eq hx]
        have hcYt : ContinuousOn (partialY (ut t)) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisY2).continuous
            |>.comp_continuousOn (hdut_cl.mono subset_closure)).congr fun x hx ↦ by
            simp [partialY_def, basisY2, hdut_eq hx]
        have ht2 := (hu_cl.mono subset_closure).inner (𝕜 := ℝ)
          (vec3CrossBilinL.continuous₂.comp_continuousOn (hcXt.prodMk hcY))
        have ht3 := (hu_cl.mono subset_closure).inner (𝕜 := ℝ)
          (vec3CrossBilinL.continuous₂.comp_continuousOn (hcX.prodMk hcYt))
        exact (ht2.add ht3).aestronglyMeasurable hOm
      refine Integrable.of_bound hm (Mu * (Mdut * Mdu) + Mu * (Mdu * Mdut)) ?_
      filter_upwards [ae_restrict_mem hOm] with x hx
      rw [Real.norm_eq_abs]
      have h1 : ‖u t x‖ ≤ Mu := (hSu x (subset_closure hx)).trans (le_max_left _ _)
      have h2 : ‖partialX (u t) x‖ ≤ Mdu := by
        calc ‖partialX (u t) x‖ = ‖du t x basisX2‖ := by
              simp [partialX_def, basisX2, hdu_eq hx]
          _ ≤ ‖du t x‖ * ‖basisX2‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ Mdu * 1 := mul_le_mul ((hSdu x (subset_closure hx)).trans (le_max_left _ _))
              norm_basisX2.le (norm_nonneg _) (le_max_right _ _)
          _ = Mdu := mul_one _
      have h3 : ‖partialY (u t) x‖ ≤ Mdu := by
        calc ‖partialY (u t) x‖ = ‖du t x basisY2‖ := by
              simp [partialY_def, basisY2, hdu_eq hx]
          _ ≤ ‖du t x‖ * ‖basisY2‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ Mdu * 1 := mul_le_mul ((hSdu x (subset_closure hx)).trans (le_max_left _ _))
              norm_basisY2.le (norm_nonneg _) (le_max_right _ _)
          _ = Mdu := mul_one _
      have h2t : ‖partialX (ut t) x‖ ≤ Mdut := by
        calc ‖partialX (ut t) x‖ = ‖dut t x basisX2‖ := by
              simp [partialX_def, basisX2, hdut_eq hx]
          _ ≤ ‖dut t x‖ * ‖basisX2‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ Mdut * 1 := mul_le_mul ((hSdut x (subset_closure hx)).trans (le_max_left _ _))
              norm_basisX2.le (norm_nonneg _) (le_max_right _ _)
          _ = Mdut := mul_one _
      have h3t : ‖partialY (ut t) x‖ ≤ Mdut := by
        calc ‖partialY (ut t) x‖ = ‖dut t x basisY2‖ := by
              simp [partialY_def, basisY2, hdut_eq hx]
          _ ≤ ‖dut t x‖ * ‖basisY2‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ Mdut * 1 := mul_le_mul ((hSdut x (subset_closure hx)).trans (le_max_left _ _))
              norm_basisY2.le (norm_nonneg _) (le_max_right _ _)
          _ = Mdut := mul_one _
      have hb1 : |⟪u t x, vec3Cross (partialX (ut t) x) (partialY (u t) x)⟫_ℝ| ≤
          Mu * (Mdut * Mdu) :=
        (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (norm_vec3Cross_le _ _)
          (norm_nonneg _)).trans (mul_le_mul h1 (mul_le_mul h2t h3 (norm_nonneg _)
          (le_max_right _ _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (le_max_right _ _)))
      have hb2 : |⟪u t x, vec3Cross (partialX (u t) x) (partialY (ut t) x)⟫_ℝ| ≤
          Mu * (Mdu * Mdut) :=
        (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (norm_vec3Cross_le _ _)
          (norm_nonneg _)).trans (mul_le_mul h1 (mul_le_mul h2 h3t (norm_nonneg _)
          (le_max_right _ _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (le_max_right _ _)))
      exact (abs_add_le _ _).trans (add_le_add hb1 hb2)
    have hassoc :
        (fun x ↦ ⟪ut t x, vec3Cross (partialX (u t) x) (partialY (u t) x)⟫_ℝ +
          ⟪u t x, vec3Cross (partialX (ut t) x) (partialY (u t) x)⟫_ℝ +
          ⟪u t x, vec3Cross (partialX (u t) x) (partialY (ut t) x)⟫_ℝ) =
        fun x ↦ ⟪ut t x, vec3Cross (partialX (u t) x) (partialY (u t) x)⟫_ℝ +
          (⟪u t x, vec3Cross (partialX (ut t) x) (partialY (u t) x)⟫_ℝ +
            ⟪u t x, vec3Cross (partialX (u t) x) (partialY (ut t) x)⟫_ℝ) := by
      ext x; ring
    rw [hassoc, integral_add hint_a hint_b, hibp_ut]
    ring
  have hpde_ut :
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖ut t x‖ ^ 2 =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
          (⟪ut t x, Δ (u t) x⟫_ℝ -
            (2 * H₀) * ⟪ut t x, vec3Cross (partialX (u t) x) (partialY (u t) x)⟫_ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hOm] with x hx
    rw [← real_inner_self_eq_norm_sq, (hpde x hx).2.2, inner_sub_right, inner_smul_right]
  have hd_tot := (hd_dir.const_mul (1 / 2 : ℝ)).add (hd_vol.const_mul (2 * H₀ / 3 : ℝ))
  refine (hd_tot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [potentialEnergy_def, Pi.add_apply]
  · rw [hvol_deriv_eq]
    have h1 : (1 / 2 : ℝ) *
        (2 * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
          (⟪partialX (u t) x, partialX (ut t) x⟫_ℝ +
            ⟪partialY (u t) x, partialY (ut t) x⟫_ℝ)) =
        -(∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ⟪ut t x, Δ (u t) x⟫_ℝ) := by
      linarith [hgreen_ut]
    have h2 : (2 * H₀ / 3 : ℝ) *
        (3 * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
          ⟪ut t x, vec3Cross (partialX (u t) x) (partialY (u t) x)⟫_ℝ) =
        (2 * H₀) * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
          ⟪ut t x, vec3Cross (partialX (u t) x) (partialY (u t) x)⟫_ℝ := by ring
    have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
      isFiniteMeasure_restrict.2 hOmega_bdd.measure_lt_top.ne
    obtain ⟨Sut, hSut⟩ := hOmega_bdd.isCompact_closure.exists_bound_of_continuousOn hut_cl
    obtain ⟨Sdu, hSdu⟩ := hOmega_bdd.isCompact_closure.exists_bound_of_continuousOn hdu_cl
    have hint_lap : Integrable (fun x ↦ ⟪ut t x, Δ (u t) x⟫_ℝ)
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := by
      have hi (i : Fin 3) : Integrable (fun x ↦ ut t x i * Δ (u t) x i)
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := by
        have hm1 : MemLp (fun x ↦ ut t x i) 2
            (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := by
          have hm : AEStronglyMeasurable (fun x ↦ ut t x i)
              (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
            ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp_continuousOn
              hut_cd.continuousOn).aestronglyMeasurable hOm
          refine MemLp.of_bound hm (max Sut 0) ?_
          filter_upwards [ae_restrict_mem hOm] with x hx
          rw [Real.norm_eq_abs]
          exact (PiLp.norm_apply_le (ut t x) i).trans
            ((hSut x (subset_closure hx)).trans (le_max_left _ _))
        have hm2 : MemLp (fun x ↦ Δ (u t) x i) 2
            (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := by
          refine (memLp_laplacian_coord_of_memLp_iteratedFDeriv hu_cd hu_h2 i).ae_eq ?_
          filter_upwards [ae_restrict_mem hOm] with x hxΩ
          exact (laplacian_apply ((hu_cd x hxΩ).contDiffAt (Omega.isOpen.mem_nhds hxΩ)) i).symm
        exact hm1.integrable_mul hm2
      simp_rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_three]
      exact ((hi 0).add ((hi 1).add (hi 2))).congr
        (Filter.Eventually.of_forall fun x ↦ by simp [Pi.add_apply]; ring)
    have hint_tr : Integrable (fun x ↦
        (2 * H₀) * ⟪ut t x, vec3Cross (partialX (u t) x) (partialY (u t) x)⟫_ℝ)
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := by
      have hm : AEStronglyMeasurable (fun x ↦
          (2 * H₀) * ⟪ut t x, vec3Cross (partialX (u t) x) (partialY (u t) x)⟫_ℝ)
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := by
        have hcX : ContinuousOn (partialX (u t)) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisX2).continuous
            |>.comp_continuousOn (hdu_cl.mono subset_closure)).congr fun x hx ↦ by
            simp [partialX_def, basisX2, hdu_eq hx]
        have hcY : ContinuousOn (partialY (u t)) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisY2).continuous
            |>.comp_continuousOn (hdu_cl.mono subset_closure)).congr fun x hx ↦ by
            simp [partialY_def, basisY2, hdu_eq hx]
        exact (continuousOn_const.mul ((hut_cl.mono subset_closure).inner
          (vec3CrossBilinL.continuous₂.comp_continuousOn
            (hcX.prodMk hcY)))).aestronglyMeasurable hOm
      refine Integrable.of_bound hm
        (|2 * H₀| * (max Sut 0 * (max Sdu 0 * max Sdu 0))) ?_
      filter_upwards [ae_restrict_mem hOm] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      have h1' : ‖ut t x‖ ≤ max Sut 0 := (hSut x (subset_closure hx)).trans (le_max_left _ _)
      have h2' : ‖partialX (u t) x‖ ≤ max Sdu 0 := by
        calc ‖partialX (u t) x‖ = ‖du t x basisX2‖ := by
              simp [partialX_def, basisX2, hdu_eq hx]
          _ ≤ ‖du t x‖ * ‖basisX2‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ max Sdu 0 * 1 := mul_le_mul ((hSdu x (subset_closure hx)).trans (le_max_left _ _))
              norm_basisX2.le (norm_nonneg _) (le_max_right _ _)
          _ = max Sdu 0 := mul_one _
      have h3' : ‖partialY (u t) x‖ ≤ max Sdu 0 := by
        calc ‖partialY (u t) x‖ = ‖du t x basisY2‖ := by
              simp [partialY_def, basisY2, hdu_eq hx]
          _ ≤ ‖du t x‖ * ‖basisY2‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ max Sdu 0 * 1 := mul_le_mul ((hSdu x (subset_closure hx)).trans (le_max_left _ _))
              norm_basisY2.le (norm_nonneg _) (le_max_right _ _)
          _ = max Sdu 0 := mul_one _
      exact mul_le_mul_of_nonneg_left
        ((abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (norm_vec3Cross_le _ _)
          (norm_nonneg _)).trans (mul_le_mul h1' (mul_le_mul h2' h3' (norm_nonneg _)
          (le_max_right _ _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (le_max_right _ _))))
        (abs_nonneg _)
    rw [hpde_ut, integral_sub hint_lap hint_tr, integral_const_mul]
    linarith [h1, h2]

/-- **Lemma 2.1 (`\label{lem-ei}`, `\eqref{ei}`)**: for any regular solution
`u : Ω × [0, T) → ℝ³` (`0 < T ≤ ∞`) to problem (`\label{1.2}`) with `H ≡ H₀` and `χ = 0`,
`∫_{t₁}^{t₂} ∫_Ω ‖u_t(s, x)‖² dx ds + E(u(t₂)) = E(u(t₁))` for all `0 ≤ t₁ ≤ t₂ < T`. -/
theorem energy_identity
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {H₀ : ℝ} {u₀ : H10Vec3 Omega} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hflow : IsRegularHSurfaceFlow H₀ Omega u₀ T u) :
    ∃ (uSob : ℝ → H10Vec3 Omega)
      (ut : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)),
      uSob 0 = u₀ ∧
      ContinuousOn uSob (Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, ∀ i : Fin 3,
        (TauCeti.W1p.value (uSob t i : TauCeti.W1p volume Omega 2) :
          EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Omega] fun x ↦ u t x i) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        HasDerivAt (fun s ↦ u s x) (ut t x) t) ∧
      (∀ t ∈ Ioo 0 T,
        ContinuousOn (ut t) (closure (Omega : Set (EuclideanSpace ℝ (Fin 2))))) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ u p.1 p.2)
        (Ioo 0 T ×ˢ closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ut p.1 p.2)
        (Ioo 0 T ×ˢ closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ t ∈ Ico 0 T,
        IntegrableOn (fun s ↦ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖ut s x‖ ^ 2)
          (Ioc 0 t)) ∧
      ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ < T →
        (∫ s in t₁..t₂, ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖ut s x‖ ^ 2) +
          potentialEnergy H₀ (uSob t₂) = potentialEnergy H₀ (uSob t₁) := by
  obtain ⟨uSob, ut, hu₀, huSob_cont, hvol_cont0, hu_ae, hu_deriv, hut_cl, _,
    hu_joint, hut_joint, hut_int, hE_deriv⟩ := hasDerivAt_potentialEnergy hOmega_bdd hflow
  have hE_cont : ContinuousOn (fun s ↦ potentialEnergy H₀ (uSob s)) (Ico 0 T) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · have hdir_cont : Continuous (fun v : H10Vec3 Omega ↦ dirichletNormSq v) := by
        rw [funext dirichletNormSq_def]
        have hcomp (i : Fin 3) : Continuous (fun v : H10Vec3 Omega ↦
            ‖TauCeti.W1p.gradient (v i : TauCeti.W1p volume Omega 2)‖ ^ 2) := by
          have hg : Continuous (fun v : H10Vec3 Omega ↦
              TauCeti.W1p.gradientL (v i : TauCeti.W1p volume Omega 2)) :=
            TauCeti.W1p.gradientL.continuous.comp
              ((TauCeti.w1p0Submodule volume Omega 2).toSubmodule.subtypeL.continuous.comp
                (PiLp.continuous_apply (p := 2)
                  (β := fun _ : Fin 3 ↦ TauCeti.W1p0 volume Omega 2) i))
          exact ((continuous_norm.comp hg).pow 2).congr fun v ↦ by
            simp [TauCeti.W1p.gradientL_apply]
        simp_rw [Fin.sum_univ_three]
        exact ((hcomp 0).add ((hcomp 1).add (hcomp 2))).congr fun v ↦ by simp [Pi.add_apply]; ring
      have h1 : ContinuousWithinAt (fun r ↦ (1 / 2 : ℝ) * dirichletNormSq (uSob r)) (Ico 0 T) 0 :=
        continuousWithinAt_const.mul (hdir_cont.continuousAt.tendsto.comp (huSob_cont 0 hs))
      have h2 : ContinuousWithinAt (fun r ↦ (2 * H₀ / 3 : ℝ) * tripleVolumeIntegral (uSob r))
          (Ico 0 T) 0 :=
        continuousWithinAt_const.mul (hvol_cont0.mono Ico_subset_Ici_self)
      exact h1.add h2
    · exact ((hE_deriv s ⟨hs_pos, hs.2⟩).continuousAt.continuousWithinAt)
  refine ⟨uSob, ut, hu₀, huSob_cont, hu_ae, hu_deriv, hut_cl, hu_joint, hut_joint, hut_int, ?_⟩
  intro t₁ t₂ ht₁ ht₁₂ ht₂
  rcases eq_or_lt_of_le ht₁₂ with rfl | ht₁₂_lt
  · simp
  let D : ℝ → ℝ := fun s ↦ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖ut s x‖ ^ 2
  have hD_int : IntervalIntegrable D volume t₁ t₂ := by
    have hsub : Ioc t₁ t₂ ⊆ Ioc 0 t₂ := Ioc_subset_Ioc_left ht₁
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁₂_lt.le).2
      ((hut_int t₂ ⟨ht₁.trans ht₁₂_lt.le, ht₂⟩).mono_set hsub)
  have hE_Icc : ContinuousOn (fun s ↦ potentialEnergy H₀ (uSob s)) (Icc t₁ t₂) :=
    hE_cont.mono fun s hs ↦ ⟨ht₁.trans hs.1, hs.2.trans_lt ht₂⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁₂_lt.le hE_Icc
    (fun (s : ℝ) (hs : s ∈ Ioo t₁ t₂) ↦
      hE_deriv s ⟨lt_of_le_of_lt ht₁ (Set.mem_Ioo.1 hs).1, lt_trans (Set.mem_Ioo.1 hs).2 ht₂⟩)
    hD_int.neg
  rw [intervalIntegral.integral_neg] at hftc
  linarith

/-- Monotonicity of potential energy along regular solutions (`\label{lem-ei}`):
`E(u(t₂)) ≤ E(u(t₁))` for all `0 ≤ t₁ ≤ t₂ < T`. -/
theorem potentialEnergy_antitone
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {H₀ : ℝ} {u₀ : H10Vec3 Omega} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hflow : IsRegularHSurfaceFlow H₀ Omega u₀ T u) :
    ∃ uSob : ℝ → H10Vec3 Omega,
      uSob 0 = u₀ ∧
      ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ < T →
        potentialEnergy H₀ (uSob t₂) ≤ potentialEnergy H₀ (uSob t₁) := by
  obtain ⟨uSob, ut, hu₀, _, _, _, _, _, _, _, hei⟩ := energy_identity hOmega_bdd hflow
  refine ⟨uSob, hu₀, fun {t₁ t₂} ht₁ ht₁₂ ht₂ ↦ ?_⟩
  have hnn : 0 ≤ ∫ s in t₁..t₂, ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖ut s x‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht₁₂ fun s _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  linarith [hei ht₁ ht₁₂ ht₂]

end Papers.arxiv_2104_01513
