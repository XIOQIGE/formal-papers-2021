/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Kitamura, Katsuaki Morisawa,
   Hiroyuki Takamura, "The lifespan of classical solutions of semilinear wave equations with
   spatial weights and compactly supported data in one space dimension", arXiv:2103.08156,
   https://arxiv.org/abs/2103.08156, DOI: https://doi.org/10.1016/j.jde.2021.10.062. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08156.Defs

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Fundamental Null-Coordinate Lower Bounds on the Interior Blow-Up Cone

Lower bounds for classical `C²` solutions of the 1D weighted semilinear wave equation in null
coordinates `α = s + y`, `β = s - y` on `upperInteriorDomain`, separating the initial-data wake,
the initial characteristic strip `[0, R]`, and the interior nonlinear Duhamel integral over
`[R, t - x]`.

## Main declarations

* `Papers.arxiv_2103_08156.nullLowerConst`, `Papers.arxiv_2103_08156.nullLowerConst_pos`.
* `Papers.arxiv_2103_08156.classicalSol_ge_smul_dAlembert`,
  `Papers.arxiv_2103_08156.classicalSol_eq_wake_add_duhamel`.
* `Papers.arxiv_2103_08156.IsWeightedWaveClassicalSol.continuousOn_abs_rpow`,
  `Papers.arxiv_2103_08156.IsWeightedWaveClassicalSol.continuousOn_nullIntegrand`,
  `Papers.arxiv_2103_08156.IsWeightedWaveClassicalSol.intervalIntegrable_nullIntegrand_inner`,
  `Papers.arxiv_2103_08156.IsWeightedWaveClassicalSol.intervalIntegrable_nullIntegrand_outer`,
  `Papers.arxiv_2103_08156.IsWeightedWaveClassicalSol.nullIntegral_inner_mono_right`,
  `Papers.arxiv_2103_08156.classicalSol_ge_nullIntegral_add_initialStrip`.

## Source correspondence

* `main.tex`:
  - Section 4 (``, ``, ``, ``,
    ``): `nullLowerConst`, `classicalSol_ge_smul_dAlembert`,
    `classicalSol_eq_wake_add_duhamel`, `classicalSol_ge_nullIntegral_add_initialStrip`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2103_08156

open Function Filter MeasureTheory Set intervalIntegral
open scoped ContDiff Interval Topology

private lemma apply_eq_zero_of_tsupport_subset_Icc {h : ℝ → ℝ} {R y : ℝ}
    (hsupp : tsupport h ⊆ Icc (-R) R) (hy : R < |y|) : h y = 0 := by
  by_contra hne
  have hmem : y ∈ Icc (-R) R := hsupp (subset_tsupport h hne)
  rcases abs_cases y with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hmem.1, hmem.2]

/-! ### Section 7: Section 4 fundamental null-coordinate lower bounds -/

/-- The positive constant `C₀ = (1 / 8) * ((√2)⁻¹) ^ max 0 (-(1 + a))`. -/
def nullLowerConst (a : ℝ) : ℝ := (1 / 8 : ℝ) * ((Real.sqrt 2)⁻¹) ^ max (0 : ℝ) (-(1 + a))

theorem nullLowerConst_def (a : ℝ) :
    nullLowerConst a = (1 / 8 : ℝ) * ((Real.sqrt 2)⁻¹) ^ max (0 : ℝ) (-(1 + a)) := by rfl

/-- Strict positivity of `nullLowerConst a` for all `a : ℝ`. -/
theorem nullLowerConst_pos (a : ℝ) : 0 < nullLowerConst a :=
  mul_pos (by positivity) (Real.rpow_pos_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)) _)

/-- Every classical solution on `[0, T) × ℝ` is bounded below by `ε * dAlembert f g t x`. -/
theorem classicalSol_ge_smul_dAlembert {p a ε : ℝ} {f g : ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsWeightedWaveClassicalSol p a ε f g T u) {t : ℝ} (ht : t ∈ Ico 0 T) (x : ℝ) :
    ε * TauCeti.PDE.dAlembert f g t x ≤ u t x := by
  have hint := isWeightedWaveIntegralSol_iff.mp hu.isWeightedWaveIntegralSol
  rw [hint.2.2 t ht x]
  have hnn : 0 ≤ duhamelWeightOp a (fun s y ↦ |u s y| ^ p) t x :=
    duhamelWeightOp_nonneg ht.1 fun _ _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  linarith

/-- Inside the wake cone `R + |x| ≤ t` (`0 ≤ R`), a classical solution with compactly supported
initial data in `[-R, R]` equals `(ε / 2) * ∫ g + duhamelWeightOp a (|u| ^ p) t x`. -/
theorem classicalSol_eq_wake_add_duhamel {p a ε R : ℝ} (hR : 0 ≤ R) {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_supp : tsupport f ⊆ Icc (-R) R)
    (hg_supp : tsupport g ⊆ Icc (-R) R) {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsWeightedWaveClassicalSol p a ε f g T u) {t : ℝ} (ht : t ∈ Ico 0 T) {x : ℝ}
    (hx : R + |x| ≤ t) :
    u t x = (ε / 2) * (∫ y : ℝ, g y) + duhamelWeightOp a (fun s y ↦ |u s y| ^ p) t x := by
  have hint := isWeightedWaveIntegralSol_iff.mp hu.isWeightedWaveIntegralSol
  rw [hint.2.2 t ht x,
    PDE.dAlembert_eq_half_integral_of_le_sub_abs hR hx hf_cont
      (fun _ hy ↦ apply_eq_zero_of_tsupport_subset_Icc hf_supp hy)
      (fun _ hy ↦ apply_eq_zero_of_tsupport_subset_Icc hg_supp hy), smul_eq_mul]
  ring

/-- Joint continuity of `(s, y) ↦ |u s y| ^ p` on `[0, T) × ℝ` for any classical solution `u`. -/
theorem IsWeightedWaveClassicalSol.continuousOn_abs_rpow {p a ε : ℝ} {f g : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsWeightedWaveClassicalSol p a ε f g T u) :
    ContinuousOn (fun q : ℝ × ℝ ↦ |u q.1 q.2| ^ p) (Ico 0 T ×ˢ univ) := by
  have hu' := isWeightedWaveClassicalSol_iff.mp hu
  let S : Set (ℝ × ℝ) := Ico 0 T ×ˢ univ
  have hS_uniq : UniqueDiffOn ℝ S := (uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ
  let U : ℝ × ℝ → ℝ := Function.uncurry u
  let D : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fderivWithin ℝ U S
  have hD_c1 : ContDiffOn ℝ 1 D S := hu'.2.1.fderivWithin hS_uniq (m := 1) (by norm_num)
  have hU_diff : ∀ q ∈ S, HasFDerivWithinAt U (D q) S q := fun q hq ↦
    (hu'.2.1.differentiableOn (by norm_num) q hq).hasFDerivWithinAt
  have hD_diff : ∀ q ∈ S, HasFDerivWithinAt D (fderivWithin ℝ D S q) S q := fun q hq ↦
    (hD_c1.differentiableOn one_ne_zero q hq).hasFDerivWithinAt
  have hdt1 : ∀ r ∈ Ico 0 T, ∀ y : ℝ,
      HasDerivWithinAt (fun q ↦ u q y) (D (r, y) (1, 0)) (Ico 0 T) r := fun r hr y ↦ by
    have hcomp := (hU_diff (r, y) ⟨hr, mem_univ y⟩).comp_hasDerivWithinAt r
      (TauCeti.hasDerivAt_prodMk_left r y).hasDerivWithinAt
      (by intro q hq; exact ⟨hq, mem_univ y⟩)
    exact hcomp
  have hdt2 : ∀ s ∈ Ico 0 T, ∀ y : ℝ,
      HasDerivWithinAt (fun r ↦ derivWithin (fun q ↦ u q y) (Ico 0 T) r)
        (fderivWithin ℝ D S (s, y) (1, 0) (1, 0)) (Ico 0 T) s := fun s hs y ↦ by
    have hcomp := (hD_diff (s, y) ⟨hs, mem_univ y⟩).comp_hasDerivWithinAt s
      (TauCeti.hasDerivAt_prodMk_left s y).hasDerivWithinAt
      (by intro r hr; exact ⟨hr, mem_univ y⟩)
    have hev : (fun r ↦ derivWithin (fun q ↦ u q y) (Ico 0 T) r) =ᶠ[𝓝[Ico 0 T] s]
        fun r ↦ D (r, y) (1, 0) :=
      eventually_nhdsWithin_of_forall fun r hr ↦
        (hdt1 r hr y).derivWithin (uniqueDiffOn_Ico 0 T r hr)
    exact ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp_hasDerivWithinAt s
      hcomp).congr_of_eventuallyEq hev ((hdt1 s hs y).derivWithin (uniqueDiffOn_Ico 0 T s hs))
  have hdx1 : ∀ s ∈ Ico 0 T, ∀ y : ℝ, HasDerivAt (u s) (D (s, y) (0, 1)) y := fun s hs y ↦
    hasDerivWithinAt_univ.mp ((hU_diff (s, y) ⟨hs, mem_univ y⟩).comp_hasDerivWithinAt y
      (TauCeti.hasDerivAt_prodMk_right s y).hasDerivWithinAt (s := univ)
      (fun _ _ ↦ ⟨hs, mem_univ _⟩))
  have hdx2 : ∀ s ∈ Ico 0 T, ∀ y : ℝ,
      HasDerivAt (deriv (u s)) (fderivWithin ℝ D S (s, y) (0, 1) (0, 1)) y := fun s hs y ↦ by
    have hcomp := (hD_diff (s, y) ⟨hs, mem_univ y⟩).comp_hasDerivWithinAt y
      (TauCeti.hasDerivAt_prodMk_right s y).hasDerivWithinAt (s := univ)
      (fun _ _ ↦ ⟨hs, mem_univ _⟩)
    rw [show deriv (u s) = fun z ↦ D (s, z) (0, 1) from funext fun z ↦ (hdx1 s hs z).deriv]
    exact hasDerivWithinAt_univ.mp
      ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt y hcomp)
  have hD2_cont : ContinuousOn (fderivWithin ℝ D S) S :=
    hD_c1.continuousOn_fderivWithin hS_uniq le_rfl
  have hbox_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ fderivWithin ℝ D S q (1, 0) (1, 0) -
        fderivWithin ℝ D S q (0, 1) (0, 1)) S :=
    ((hD2_cont.clm_apply continuousOn_const).clm_apply continuousOn_const).sub
      ((hD2_cont.clm_apply continuousOn_const).clm_apply continuousOn_const)
  have hw_cont : Continuous (fun q : ℝ × ℝ ↦ (1 + q.2 ^ 2) ^ ((1 + a) / 2)) := by
    have h1 : Continuous (fun q : ℝ × ℝ ↦ 1 + q.2 ^ 2) :=
      continuous_const.add (continuous_snd.pow 2)
    exact h1.rpow_const fun _ ↦ Or.inl (by positivity)
  have hprod_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ (fderivWithin ℝ D S q (1, 0) (1, 0) -
        fderivWithin ℝ D S q (0, 1) (0, 1)) * (1 + q.2 ^ 2) ^ ((1 + a) / 2)) S :=
    hbox_cont.mul hw_cont.continuousOn
  refine hprod_cont.congr fun q hq ↦ ?_
  dsimp only
  rw [← (hdt2 q.1 hq.1 q.2).derivWithin (uniqueDiffOn_Ico 0 T q.1 hq.1),
    ← (hdx2 q.1 hq.1 q.2).deriv, hu'.2.2.2.2 q.1 hq.1 q.2,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by positivity) _).ne']

private lemma continuous_clamped_abs_rpow {p a ε T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsWeightedWaveClassicalSol p a ε f g T u) {t : ℝ} (ht : t ∈ Ico 0 T) :
    Continuous (Function.uncurry fun s y ↦ |u (min (max s 0) t) y| ^ p) :=
  continuousOn_univ.mp <| hu.continuousOn_abs_rpow.comp
    (((continuous_fst.max continuous_const).min continuous_const).prodMk
      continuous_snd).continuousOn
    fun _ _ ↦ ⟨⟨le_min (le_max_right _ _) ht.1, (min_le_right _ _).trans_lt ht.2⟩, mem_univ _⟩

private lemma intervalIntegrable_moving_lower {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    {r : ℝ → ℝ} (hr : Continuous r) {A B c b₁ b₂ : ℝ}
    (hr_mem : ∀ β ∈ Icc (min b₁ b₂) (max b₁ b₂), r β ∈ Icc A B) (hc : c ∈ Icc A B) :
    IntervalIntegrable (fun β ↦ ∫ α in (r β)..c, F α β) volume b₁ b₂ :=
  (intervalIntegral.continuousOn_integral_of_continuousOn (A := A) (B := B)
    hF.continuousOn hr.continuousOn continuousOn_const hr_mem (fun _ _ ↦ hc)).intervalIntegrable

/-- Joint continuity of the reduced null-coordinate integrand on the trapezoid
`{0 ≤ β ≤ t - x ∧ β ≤ α ≤ t + x}` when `(t, x) ∈ upperInteriorDomain R T`. -/
theorem IsWeightedWaveClassicalSol.continuousOn_nullIntegrand {p a ε R T : ℝ} {f g : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsWeightedWaveClassicalSol p a ε f g T u) {t x : ℝ}
    (htx : (t, x) ∈ upperInteriorDomain R T) :
    ContinuousOn
      (fun q : ℝ × ℝ ↦
        |u ((q.2 + q.1) / 2) ((q.2 - q.1) / 2)| ^ p / (1 + (q.2 - q.1) / 2) ^ (1 + a))
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ t - x ∧ q.1 ≤ q.2 ∧ q.2 ≤ t + x} := by
  have htx' := mem_upperInteriorDomain_iff.mp htx
  let Ω : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ t - x ∧ q.1 ≤ q.2 ∧ q.2 ≤ t + x}
  have hmap : Continuous (fun q : ℝ × ℝ ↦ ((q.2 + q.1) / 2, (q.2 - q.1) / 2)) :=
    ((continuous_snd.add continuous_fst).div_const 2).prodMk
      ((continuous_snd.sub continuous_fst).div_const 2)
  have hnum : ContinuousOn (fun q : ℝ × ℝ ↦ |u ((q.2 + q.1) / 2) ((q.2 - q.1) / 2)| ^ p) Ω :=
    hu.continuousOn_abs_rpow.comp hmap.continuousOn fun q hq ↦ by
      dsimp only
      exact ⟨⟨by linarith [hq.1, hq.2.2.1], by linarith [hq.2.1, hq.2.2.2, htx'.1.2]⟩, mem_univ _⟩
  have hbase : ContinuousOn (fun q : ℝ × ℝ ↦ 1 + (q.2 - q.1) / 2) Ω :=
    (continuous_const.add ((continuous_snd.sub continuous_fst).div_const 2)).continuousOn
  have hden : ContinuousOn (fun q : ℝ × ℝ ↦ (1 + (q.2 - q.1) / 2) ^ (1 + a)) Ω :=
    hbase.rpow_const fun q hq ↦ Or.inl (by linarith [hq.2.2.1])
  exact hnum.div hden fun q hq ↦ (Real.rpow_pos_of_pos (by linarith [hq.2.2.1]) _).ne'

/-- Inner interval integrability of the null-coordinate integrand in `α ∈ [β, t + x]`. -/
theorem IsWeightedWaveClassicalSol.intervalIntegrable_nullIntegrand_inner {p a ε R T : ℝ}
    {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsWeightedWaveClassicalSol p a ε f g T u) {t x : ℝ}
    (htx : (t, x) ∈ upperInteriorDomain R T) {β α₁ α₂ : ℝ} (hβ : β ∈ Icc 0 (t - x))
    (hα₁ : α₁ ∈ Icc β (t + x)) (hα₂ : α₂ ∈ Icc β (t + x)) :
    IntervalIntegrable
      (fun α ↦ |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + a))
      volume α₁ α₂ := by
  refine ((hu.continuousOn_nullIntegrand htx).comp
    (continuous_const.prodMk continuous_id).continuousOn fun α hα ↦ ?_).intervalIntegrable
  have hα_mem : α ∈ Icc β (t + x) := (convex_Icc β (t + x)).ordConnected.uIcc_subset hα₁ hα₂ hα
  exact ⟨hβ.1, hβ.2, hα_mem.1, hα_mem.2⟩

/-- Outer interval integrability of `β ↦ ∫ α in β..(t + x), ...` on `[0, t - x]`. -/
theorem IsWeightedWaveClassicalSol.intervalIntegrable_nullIntegrand_outer {p a ε R T : ℝ}
    {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsWeightedWaveClassicalSol p a ε f g T u) {t x : ℝ}
    (htx : (t, x) ∈ upperInteriorDomain R T) {β₁ β₂ : ℝ}
    (hβ₁ : β₁ ∈ Icc 0 (t - x)) (hβ₂ : β₂ ∈ Icc 0 (t - x)) :
    IntervalIntegrable
      (fun β ↦ ∫ α in β..(t + x),
        |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + a))
      volume β₁ β₂ := by
  have htx' := mem_upperInteriorDomain_iff.mp htx
  let vCl : ℝ → ℝ → ℝ := fun s y ↦ |u (min (max s 0) t) y| ^ p
  let Hext : ℝ → ℝ → ℝ := fun α β ↦
    vCl ((α + β) / 2) ((α - β) / 2) / (1 + max 0 ((α - β) / 2)) ^ (1 + a)
  have hpos_den : ∀ q : ℝ × ℝ, 0 < 1 + max (0 : ℝ) ((q.1 - q.2) / 2) :=
    fun q ↦ by linarith [le_max_left (0 : ℝ) ((q.1 - q.2) / 2)]
  have hHext : Continuous (Function.uncurry Hext) := by
    have h1 := (continuous_clamped_abs_rpow hu htx'.1).comp
      (((continuous_fst.add continuous_snd).div_const 2).prodMk
        ((continuous_fst.sub continuous_snd).div_const 2))
    have h2 : Continuous (fun q : ℝ × ℝ ↦ (1 + max (0 : ℝ) ((q.1 - q.2) / 2)) ^ (1 + a)) :=
      (continuous_const.add (continuous_const.max
        ((continuous_fst.sub continuous_snd).div_const 2))).rpow_const
        fun q ↦ Or.inl (hpos_den q).ne'
    exact h1.div h2 fun q ↦ (Real.rpow_pos_of_pos (hpos_den q) _).ne'
  have hint := intervalIntegrable_moving_lower hHext continuous_id'
    (A := min 0 (t + x)) (B := max (t - x) (t + x)) (c := t + x) (b₁ := β₁) (b₂ := β₂)
    (fun β hβ ↦ by
      have h := (convex_Icc 0 (t - x)).ordConnected.uIcc_subset hβ₁ hβ₂ hβ
      exact ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_left _ _)⟩)
    ⟨min_le_right _ _, le_max_right _ _⟩
  refine hint.congr fun β hβ ↦ ?_
  have hβ_Icc : β ∈ Icc 0 (t - x) :=
    (convex_Icc 0 (t - x)).ordConnected.uIcc_subset hβ₁ hβ₂ (uIoc_subset_uIcc hβ)
  refine intervalIntegral.integral_congr fun α hα ↦ ?_
  rw [uIcc_of_le (by linarith [hβ_Icc.2, htx'.2.1])] at hα
  dsimp [Hext, vCl]
  rw [max_eq_left (by linarith [hβ_Icc.1, hα.1]), min_eq_left (by linarith [hβ_Icc.2, hα.2]),
    max_eq_right (by linarith [hα.1])]

/-- Monotonicity of the inner null-coordinate integral under shrinking `γ ∈ [β, t + x]`. -/
theorem IsWeightedWaveClassicalSol.nullIntegral_inner_mono_right {p a ε R T : ℝ} {f g : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsWeightedWaveClassicalSol p a ε f g T u) {t x : ℝ}
    (htx : (t, x) ∈ upperInteriorDomain R T) {β γ : ℝ} (hβ : β ∈ Icc 0 (t - x))
    (hγ : γ ∈ Icc β (t + x)) :
    (∫ α in β..γ, |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + a)) ≤
      ∫ α in β..(t + x), |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + a) := by
  have htx' := mem_upperInteriorDomain_iff.mp htx
  have hβ_le_tx : β ≤ t + x := by linarith [hβ.2, htx'.2.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hu.intervalIntegrable_nullIntegrand_inner htx hβ ⟨le_rfl, hβ_le_tx⟩ hγ)
    (hu.intervalIntegrable_nullIntegrand_inner htx hβ hγ ⟨hβ_le_tx, le_rfl⟩)]
  have hrem : 0 ≤ ∫ α in γ..(t + x),
      |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + a) :=
    intervalIntegral.integral_nonneg hγ.2 fun α hα ↦
      div_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
        (Real.rpow_pos_of_pos (by linarith [hγ.1, hα.1]) _).le
  linarith

/-- **Fundamental null-coordinate lower bound on `upperInteriorDomain`**. -/
theorem classicalSol_ge_nullIntegral_add_initialStrip {p a ε R : ℝ} (hR : 1 ≤ R) {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_supp : tsupport f ⊆ Icc (-R) R)
    (hg_supp : tsupport g ⊆ Icc (-R) R) {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsWeightedWaveClassicalSol p a ε f g T u) {t x : ℝ}
    (htx : (t, x) ∈ upperInteriorDomain R T) :
    (ε / 2) * (∫ y : ℝ, g y) +
        nullLowerConst a *
          (∫ β in (0 : ℝ)..R, ∫ α in β..(t + x),
            |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + a)) +
        nullLowerConst a *
          (∫ β in R..(t - x), ∫ α in β..(t + x),
            |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + a)) ≤
      u t x := by
  have htx' := mem_upperInteriorDomain_iff.mp htx
  have ht : t ∈ Ico 0 T := htx'.1
  have hx_pos : 0 < x := htx'.2.1
  have hR_lt : R < t - x := htx'.2.2
  have hR0 : 0 ≤ R := by linarith
  rw [classicalSol_eq_wake_add_duhamel hR0 hf_cont hf_supp hg_supp hu ht
    (by rw [abs_of_pos hx_pos]; linarith)]
  have hv_Icc : ContinuousOn (Function.uncurry fun s y ↦ |u s y| ^ p) (Icc 0 t ×ˢ univ) :=
    hu.continuousOn_abs_rpow.mono fun q hq ↦ ⟨⟨hq.1.1, hq.1.2.trans_lt ht.2⟩, hq.2⟩
  rw [duhamelWeightOp_eq_nullIntegral ht.1 x hv_Icc]
  let vCl : ℝ → ℝ → ℝ := fun s y ↦ |u (min (max s 0) t) y| ^ p
  let Gext : ℝ → ℝ → ℝ := fun α β ↦
    vCl ((α + β) / 2) ((α - β) / 2) / (1 + ((α - β) / 2) ^ 2) ^ ((1 + a) / 2)
  have hpos_sq : ∀ q : ℝ × ℝ, 0 < 1 + ((q.1 - q.2) / 2) ^ 2 := fun _ ↦ by positivity
  have hGext : Continuous (Function.uncurry Gext) := by
    have h1 := (continuous_clamped_abs_rpow hu ht).comp
      (((continuous_fst.add continuous_snd).div_const 2).prodMk
        ((continuous_fst.sub continuous_snd).div_const 2))
    have h2 : Continuous (fun q : ℝ × ℝ ↦ (1 + ((q.1 - q.2) / 2) ^ 2) ^ ((1 + a) / 2)) :=
      (continuous_const.add (((continuous_fst.sub continuous_snd).div_const 2).pow 2)).rpow_const
        fun q ↦ Or.inl (hpos_sq q).ne'
    exact h1.div h2 fun q ↦ (Real.rpow_pos_of_pos (hpos_sq q) _).ne'
  have hG_eq : ∀ β ∈ Icc (-(t + x)) (t - x), ∀ α ∈ Icc (-β) (t + x),
      |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + ((α - β) / 2) ^ 2) ^ ((1 + a) / 2) = Gext α β := by
    intro β hβ α hα; dsimp [Gext, vCl]
    rw [max_eq_left (by linarith [hα.1]), min_eq_left (by linarith [hβ.2, hα.2])]
  have hG_outer : ∀ b₁ b₂ : ℝ, IntervalIntegrable (fun β ↦ ∫ α in (-β)..(t + x), Gext α β)
      volume b₁ b₂ := fun b₁ b₂ ↦
    intervalIntegrable_moving_lower hGext continuous_neg
      (A := min (-max b₁ b₂) (t + x)) (B := max (-min b₁ b₂) (t + x)) (c := t + x)
      (fun β hβ ↦ ⟨(min_le_left _ _).trans (by linarith [hβ.2]),
        (by linarith [hβ.1] : -β ≤ -min b₁ b₂).trans (le_max_left _ _)⟩)
      ⟨min_le_right _ _, le_max_right _ _⟩
  have htot_eq : (∫ β in (-(t + x))..(t - x), ∫ α in (-β)..(t + x),
        |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + ((α - β) / 2) ^ 2) ^ ((1 + a) / 2)) =
      (∫ β in (-(t + x))..0, ∫ α in (-β)..(t + x), Gext α β) +
        (∫ β in (0 : ℝ)..R, ∫ α in (-β)..(t + x), Gext α β) +
        (∫ β in R..(t - x), ∫ α in (-β)..(t + x), Gext α β) := by
    have hcongr : (∫ β in (-(t + x))..(t - x), ∫ α in (-β)..(t + x),
          |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + ((α - β) / 2) ^ 2) ^ ((1 + a) / 2)) =
        ∫ β in (-(t + x))..(t - x), ∫ α in (-β)..(t + x), Gext α β := by
      refine intervalIntegral.integral_congr fun β hβ ↦ ?_
      rw [uIcc_of_le (by linarith [ht.1, hx_pos])] at hβ
      refine intervalIntegral.integral_congr fun α hα ↦ ?_
      rw [uIcc_of_le (by linarith [hβ.1])] at hα; exact hG_eq β hβ α hα
    rw [hcongr, ← intervalIntegral.integral_add_adjacent_intervals (hG_outer (-(t + x)) 0)
      ((hG_outer 0 R).trans (hG_outer R (t - x))),
      ← intervalIntegral.integral_add_adjacent_intervals (hG_outer 0 R) (hG_outer R (t - x)),
      add_assoc]
  have hneg_nn : 0 ≤ ∫ β in (-(t + x))..0, ∫ α in (-β)..(t + x), Gext α β :=
    intervalIntegral.integral_nonneg (by linarith [ht.1, hx_pos]) fun β hβ ↦
      intervalIntegral.integral_nonneg (by linarith [hβ.1]) fun _ _ ↦
        div_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (by positivity)
  let c_a : ℝ := ((Real.sqrt 2)⁻¹) ^ max (0 : ℝ) (-(1 + a))
  have hca_pos : 0 < c_a :=
    Real.rpow_pos_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)) _
  have hinner_est : ∀ β ∈ Icc 0 (t - x),
      c_a * (∫ α in β..(t + x),
          |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + a)) ≤
        ∫ α in (-β)..(t + x), Gext α β := by
    intro β hβ
    have hc : Continuous (fun α ↦ Gext α β) := hGext.comp (continuous_id.prodMk continuous_const)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-β) β) (hc.intervalIntegrable β (t + x)),
      ← intervalIntegral.integral_const_mul]
    have hα_nn : 0 ≤ ∫ α in (-β)..β, Gext α β :=
      intervalIntegral.integral_nonneg (by linarith [hβ.1]) fun _ _ ↦
        div_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (by positivity)
    have hmono : (∫ α in β..(t + x),
          c_a * (|u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + a))) ≤
        ∫ α in β..(t + x), Gext α β := by
      refine intervalIntegral.integral_mono_on (by linarith [hβ.2, hx_pos])
        ((hu.intervalIntegrable_nullIntegrand_inner htx hβ
          ⟨le_rfl, by linarith [hβ.2, hx_pos]⟩ ⟨by linarith [hβ.2, hx_pos], le_rfl⟩).const_mul c_a)
        (hc.intervalIntegrable β (t + x)) fun α hα ↦ ?_
      rw [← hG_eq β ⟨by linarith [hβ.1, ht.1, hx_pos], hβ.2⟩ α ⟨by linarith [hβ.1, hα.1], hα.2⟩]
      have hw_le := rpow_one_add_abs_le_spatialWeight a ((α - β) / 2)
      rw [abs_of_nonneg (by linarith [hα.1]), spatialWeight_def] at hw_le
      calc c_a * (|u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + a))
          = |u ((α + β) / 2) ((α - β) / 2)| ^ p * (c_a / (1 + (α - β) / 2) ^ (1 + a)) :=
            mul_div_left_comm _ _ _
        _ ≤ |u ((α + β) / 2) ((α - β) / 2)| ^ p *
            ((1 + ((α - β) / 2) ^ 2) ^ ((1 + a) / 2))⁻¹ :=
          mul_le_mul_of_nonneg_left hw_le (Real.rpow_nonneg (abs_nonneg _) p)
        _ = |u ((α + β) / 2) ((α - β) / 2)| ^ p /
            (1 + ((α - β) / 2) ^ 2) ^ ((1 + a) / 2) := (div_eq_mul_inv _ _).symm
    linarith
  have hstrip (b₁ b₂ : ℝ) (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) (hb₂ : b₂ ≤ t - x) :
      c_a * (∫ β in b₁..b₂, ∫ α in β..(t + x),
          |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + a)) ≤
        ∫ β in b₁..b₂, ∫ α in (-β)..(t + x), Gext α β := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hb
      ((hu.intervalIntegrable_nullIntegrand_outer htx ⟨hb₁, hb.trans hb₂⟩
        ⟨hb₁.trans hb, hb₂⟩).const_mul c_a)
      (hG_outer b₁ b₂) fun β hβ ↦ hinner_est β ⟨hb₁.trans hβ.1, hβ.2.trans hb₂⟩
  have hI_nn (b₁ b₂ : ℝ) (hb : b₁ ≤ b₂) (hb₂ : b₂ ≤ t - x) :
      0 ≤ ∫ β in b₁..b₂, ∫ α in β..(t + x),
        |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + a) :=
    intervalIntegral.integral_nonneg hb fun β hβ ↦
      intervalIntegral.integral_nonneg (by linarith [hβ.2]) fun α hα ↦
        div_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
          (Real.rpow_pos_of_pos (by linarith [hα.1]) _).le
  rw [htot_eq, nullLowerConst_def]
  change (ε / 2) * (∫ y : ℝ, g y) + ((1 / 8 : ℝ) * c_a) * _ + ((1 / 8 : ℝ) * c_a) * _ ≤ _
  nlinarith [hca_pos, hstrip 0 R le_rfl hR0 hR_lt.le, hstrip R (t - x) hR0 hR_lt.le le_rfl,
    hI_nn 0 R hR0 hR_lt.le, hI_nn R (t - x) hR_lt.le le_rfl]


end Papers.arxiv_2103_08156
