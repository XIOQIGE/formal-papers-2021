module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shodai Kubota, "Subdifferential
   decomposition of 1D-regularized total variation with nonhomogeneous coefficients",
   arXiv:2104.10417, https://arxiv.org/abs/2104.10417. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10417.VAlphaRelaxation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Fenchel--Moreau Relaxation and Density in Energy for `V_α`

This module establishes the Fenchel--Moreau relaxation of the unrelaxed weighted total variation
functional on `H¹(-L, L)` and deduces the density in energy of `H¹(-L, L)` in the effective domain
`D(V_α)` (`Remark \ref{Rem.V_alp}`, Fact 4) of Shodai Kubota, *Subdifferential decomposition of
1D-regularized total variation with nonhomogeneous coefficients* (`arXiv:2104.10417`).

## Main declarations

* `Papers.arxiv_2104_10417.exists_vSpace_tendsto_vTilde`: approximation in `HSpace L` and in
  weighted variation `\widetilde{V}_α` by sequences in `VSpace L ⊂ W^{1,1}(-L, L)` for every
  `θ ∈ D(V_α)` (`Remark \ref{Rem.V_alp}`, Fact 4).

## Source correspondence

* `main.tex`:
  * `Remark \ref{Rem.V_alp}` (Fact 4): `exists_vSpace_tendsto_vTilde`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_10417

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

section FenchelMoreauRelaxation

/-- Unrelaxed weighted total variation functional on `HSpace L`, taking `vTilde α (toW11Space u)`
when `θ = W1p.value u` for `u : VSpace L` and `⊤` otherwise. -/
private def vAlphaUnrelaxed (L : ℝ) (α : VSpace L) (θ : HSpace L) : EReal :=
  ⨅ (u : VSpace L) (_ : TauCeti.W1p.value u = θ), ((vTilde α (toW11Space u) : ℝ) : EReal)

private lemma vAlphaUnrelaxed_eq_of_value_eq {L : ℝ} (α : VSpace L) {u : VSpace L} {θ : HSpace L}
    (hu : TauCeti.W1p.value u = θ) :
    vAlphaUnrelaxed L α θ = ((vTilde α (toW11Space u) : ℝ) : EReal) := by
  dsimp only [vAlphaUnrelaxed]
  refine le_antisymm (iInf₂_le u hu) (le_iInf₂ fun u' hu' ↦ ?_)
  have heq : u' = u := w1p_value_injective (hu'.trans hu.symm)
  rw [heq]

private lemma vAlphaUnrelaxed_eq_top_of_not_exists {L : ℝ} (α : VSpace L) {θ : HSpace L}
    (h : ¬ ∃ u : VSpace L, TauCeti.W1p.value u = θ) :
    vAlphaUnrelaxed L α θ = ⊤ := by
  dsimp only [vAlphaUnrelaxed]
  refine eq_top_iff.2 (le_iInf₂ fun u hu ↦ ?_)
  exact absurd ⟨u, hu⟩ h

private lemma exists_vSpace_zero_grad_inner_gt {L : ℝ} (hL : 0 < L)
    {wStar : HSpace L} (hint_w : ∫ x in Ioo (-L) L, wStar x ≠ 0) (r : ℝ) :
    ∃ u : VSpace L,
      (TauCeti.W1p.gradient u : HSpace L) = 0 ∧
      r < ⟪(TauCeti.W1p.value u : HSpace L), wStar⟫_ℝ := by
  have hab : -L < L := neg_lt_self hL
  have hfin_om : IsFiniteMeasure (volume.restrict ((omegaInterval L : Opens ℝ) : Set ℝ)) :=
    ⟨by simp⟩
  let c1 : VSpace L :=
    TauCeti.W1p.const (mu := volume) (Omega := omegaInterval L) (p := 2) (1 : ℝ)
  let I : ℝ := ∫ x in Ioo (-L) L, wStar x
  let k : ℝ := (max r 0 + 1) / I
  let u : VSpace L := k • c1
  let vu : HSpace L := TauCeti.W1p.value u
  let vc1 : HSpace L := TauCeti.W1p.value c1
  refine ⟨u, ?_, ?_⟩
  · dsimp only [u]
    rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply,
      TauCeti.W1p.gradient_const, smul_zero]
  · change r < ⟪vu, wStar⟫_ℝ
    rw [inner_hSpace_eq_integral]
    have hval_u : vu = k • vc1 := by
      dsimp only [vu, vc1, u]
      rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
      rfl
    have hc1_rep : ∀ y : Icc (-L) L, contRep hL c1 y = 1 := fun y ↦
      congrArg (fun g : C(Icc (-L) L, ℝ) ↦ g y)
        (TauCeti.W1p.intervalRepresentativeL_const hab (1 : ℝ))
    have heq : ∫ x in Ioo (-L) L, vu x * wStar x = k * I := by
      rw [← MeasureTheory.integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul k vc1,
        TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab c1] with x hsm hc1
      have h1' : vc1 x = 1 :=
        hc1.trans (hc1_rep (projIcc (-L) L hab.le x))
      rw [hval_u, hsm, Pi.smul_apply, smul_eq_mul, h1', mul_one]
    rw [heq]
    dsimp only [k]
    rw [div_mul_cancel₀ _ hint_w]
    linarith [le_max_left r 0]

private lemma fenchelConjugate_vAlphaUnrelaxed_eq {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) (wStar : HSpace L) :
    TauCeti.fenchelConjugate (innerₗ (HSpace L)) (vAlphaUnrelaxed L α) wStar =
      by
        classical
        exact if ∃ φ ∈ admissibleTestSet hL α, -(TauCeti.W1p.gradient φ : HSpace L) = wStar
          then 0 else ⊤ := by
  classical
  have hab : -L < L := neg_lt_self hL
  split_ifs with hex
  · obtain ⟨φ, hφ_mem, hφ_grad⟩ := hex
    rw [TauCeti.fenchelConjugate_apply]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun θ ↦ ?_
      by_cases hθ : ∃ u : VSpace L, TauCeti.W1p.value u = θ
      · obtain ⟨u, rfl⟩ := hθ
        let vu : HSpace L := TauCeti.W1p.value u
        rw [vAlphaUnrelaxed_eq_of_value_eq α (rfl : TauCeti.W1p.value u = vu)]
        change (((innerₗ (HSpace L)) vu wStar : ℝ) : EReal) -
          ((vTilde α (toW11Space u) : ℝ) : EReal) ≤ 0
        rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_nonpos, sub_nonpos,
          inner_hSpace_eq_integral]
        have hibp := integral_value_mul_gradient_eq_neg_of_mem_v0Space hL u hφ_mem.1
        have h1 : ∫ x in Ioo (-L) L, vu x * wStar x =
            ∫ x in Ioo (-L) L, TauCeti.W1p.value φ x * TauCeti.W1p.gradient u x := by
          have h2 : ∫ x in Ioo (-L) L, vu x * wStar x =
              -∫ x in Ioo (-L) L, TauCeti.W1p.value u x * TauCeti.W1p.gradient φ x := by
            rw [← MeasureTheory.integral_neg]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_neg (TauCeti.W1p.gradient φ : HSpace L)] with x hneg
            have hwx : wStar x = -((TauCeti.W1p.gradient φ : HSpace L) x) := by
              have h1' : (-(TauCeti.W1p.gradient φ : HSpace L)) x = wStar x :=
                congrArg (fun f : HSpace L ↦ f x) hφ_grad
              exact h1'.symm.trans hneg
            change vu x * wStar x = -(vu x * ((TauCeti.W1p.gradient φ : HSpace L) x))
            rw [hwx]; ring
          have h3 : ∫ x in Ioo (-L) L, TauCeti.W1p.value φ x * TauCeti.W1p.gradient u x =
              ∫ x in Ioo (-L) L, TauCeti.W1p.gradient u x * TauCeti.W1p.value φ x := by
            refine integral_congr_ae ?_; filter_upwards with x; ring
          linarith
        rw [h1, vTilde_toW11Space]
        obtain ⟨Mα, _, hMα⟩ := exists_contRep_abs_le hL α
        have hint_lhs : Integrable (fun x ↦ TauCeti.W1p.value φ x * TauCeti.W1p.gradient u x)
            (volume.restrict (Ioo (-L) L)) :=
          (Lp.memLp (TauCeti.W1p.value φ)).integrable_mul (Lp.memLp (TauCeti.W1p.gradient u))
        have hint_rhs : Integrable (fun x ↦ TauCeti.W1p.value α x * |TauCeti.W1p.gradient u x|)
            (volume.restrict (Ioo (-L) L)) :=
          (memLp_two_bdd_mul (Lp.aestronglyMeasurable _) Mα
            (ae_abs_value_le_of_contRep_le hL α hMα)
            (Lp.memLp (TauCeti.W1p.gradient u)).norm).integrable (by norm_num)
        refine integral_mono_ae hint_lhs hint_rhs ?_
        filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab φ,
          TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab α,
          ae_restrict_mem measurableSet_Ioo] with x hxφ hxα hxI
        have hxφ' : TauCeti.W1p.value φ x = contRep hL φ (projIcc (-L) L hab.le x) := hxφ
        have hxα' : TauCeti.W1p.value α x = contRep hL α (projIcc (-L) L hab.le x) := hxα
        rw [hxφ', hxα']
        calc contRep hL φ (projIcc (-L) L hab.le x) * TauCeti.W1p.gradient u x
            ≤ |contRep hL φ (projIcc (-L) L hab.le x) * TauCeti.W1p.gradient u x| := le_abs_self _
          _ = |contRep hL φ (projIcc (-L) L hab.le x)| * |TauCeti.W1p.gradient u x| := abs_mul _ _
          _ ≤ contRep hL α (projIcc (-L) L hab.le x) * |TauCeti.W1p.gradient u x| :=
              mul_le_mul_of_nonneg_right (hφ_mem.2 _) (abs_nonneg _)
      · rw [vAlphaUnrelaxed_eq_top_of_not_exists α hθ, EReal.sub_top]
        exact bot_le
    · have hval0 : TauCeti.W1p.value (0 : VSpace L) = (0 : HSpace L) := by
        rw [← TauCeti.W1p.valueL_apply, map_zero]
        rfl
      have hv0 : vTilde α (toW11Space (0 : VSpace L)) = 0 := by
        rw [vTilde_toW11Space]
        refine (integral_congr_ae ?_).trans (integral_zero ℝ ℝ)
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (-L) L))] with x hx
        have hgx : TauCeti.W1p.gradient (0 : VSpace L) x = 0 := by
          have hg0 : (TauCeti.W1p.gradient (0 : VSpace L) : HSpace L) = 0 := by
            rw [← TauCeti.W1p.gradientL_apply, map_zero]
          rw [hg0]; exact hx
        rw [hgx, abs_zero, mul_zero]
      refine le_iSup_of_le (0 : HSpace L) ?_
      rw [vAlphaUnrelaxed_eq_of_value_eq α hval0, hv0, innerₗ_apply_apply, inner_zero_left,
        EReal.coe_zero, sub_zero]
  · rw [TauCeti.fenchelConjugate_apply]
    refine eq_top_iff.2 (le_of_forall_lt fun c hc ↦ ?_)
    cases c with
    | top => exact absurd hc not_top_lt
    | bot =>
      have hval0 : TauCeti.W1p.value (0 : VSpace L) = (0 : HSpace L) := by
        rw [← TauCeti.W1p.valueL_apply, map_zero]
        rfl
      have hv0 : vTilde α (toW11Space (0 : VSpace L)) = 0 := by
        rw [vTilde_toW11Space]
        refine (integral_congr_ae ?_).trans (integral_zero ℝ ℝ)
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (-L) L))] with x hx
        have hgx : TauCeti.W1p.gradient (0 : VSpace L) x = 0 := by
          have hg0 : (TauCeti.W1p.gradient (0 : VSpace L) : HSpace L) = 0 := by
            rw [← TauCeti.W1p.gradientL_apply, map_zero]
          rw [hg0]; exact hx
        rw [hgx, abs_zero, mul_zero]
      refine lt_of_lt_of_le (EReal.bot_lt_coe 0) (le_iSup_of_le (0 : HSpace L) ?_)
      rw [vAlphaUnrelaxed_eq_of_value_eq α hval0, hv0, innerₗ_apply_apply, inner_zero_left,
        EReal.coe_zero, sub_zero]
    | coe r =>
      by_cases hint_w : ∫ x in Ioo (-L) L, wStar x = 0
      · obtain ⟨φ, hφ_grad, hφ_L1, hφ_L2⟩ := exists_vSpace_primitive hL (-wStar)
        have hφ_grad' : -(TauCeti.W1p.gradient φ : HSpace L) = wStar := by
          rw [hφ_grad]; exact neg_neg wStar
        have hφ_v0 : φ ∈ V0Space L := by
          rw [mem_v0Space_iff_bdryTrace_eq_zero hL, bdryTrace_def,
            TauCeti.W1p.intervalTraceL_apply hab φ, ← contRep_def hL]
          have hint_neg : ∫ x in Ioo (-L) L, (-wStar : HSpace L) x = 0 := by
            have h1 : ∫ x in Ioo (-L) L, (-wStar : HSpace L) x =
                -∫ x in Ioo (-L) L, wStar x := by
              rw [← MeasureTheory.integral_neg]
              refine integral_congr_ae ?_
              filter_upwards [Lp.coeFn_neg wStar] with x hx
              rw [hx, Pi.neg_apply]
            rw [h1, hint_w, neg_zero]
          ext
          · simp only [Prod.fst_zero]; exact hφ_L1
          · simp only [Prod.snd_zero]; rw [hφ_L2, hint_neg]
        have hnot_bnd : ¬ ∀ x : Icc (-L) L, |contRep hL φ x| ≤ contRep hL α x := fun hle ↦
          hex ⟨φ, ⟨hφ_v0, hle⟩, hφ_grad'⟩
        push Not at hnot_bnd
        obtain ⟨x₀, hx₀⟩ := hnot_bnd
        let diff : ℝ → ℝ := fun x ↦
          |contRep hL φ (projIcc (-L) L hab.le x)| - contRep hL α (projIcc (-L) L hab.le x)
        have hdiff_cont : Continuous diff :=
          ((contRep hL φ).continuous.comp continuous_projIcc).abs.sub
            ((contRep hL α).continuous.comp continuous_projIcc)
        have hdiff_pos0 : 0 < diff x₀.1 := by
          dsimp only [diff]
          rw [projIcc_of_mem hab.le x₀.2]
          linarith
        obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuous_iff.1 hdiff_cont x₀.1
          (diff x₀.1 / 2) (half_pos hdiff_pos0)
        let a : ℝ := max (-L) (x₀.1 - δ / 2)
        let b : ℝ := min L (x₀.1 + δ / 2)
        have hab_sub : a < b := by
          dsimp only [a, b]
          rcases x₀.2 with ⟨hxL, hxR⟩
          simp only [max_lt_iff, lt_min_iff]
          exact ⟨⟨hab, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        have ha_ge : -L ≤ a := le_max_left _ _
        have hb_le : b ≤ L := min_le_left _ _
        have hsub_Ioo : Ioo a b ⊆ Ioo (-L) L := Ioo_subset_Ioo ha_ge hb_le
        have hdiff_pos_ab : ∀ x ∈ Ioo a b, diff x₀.1 / 2 ≤ diff x := by
          intro x hx
          have hdist : dist x x₀.1 < δ := by
            rw [Real.dist_eq, abs_lt]
            have h1 : x₀.1 - δ / 2 ≤ a := le_max_right _ _
            have h2 : b ≤ x₀.1 + δ / 2 := min_le_right _ _
            constructor <;> linarith [hx.1, hx.2]
          have hd := hδ_ball x hdist
          rw [Real.dist_eq, abs_lt] at hd
          linarith [hd.1]
        have hφ_ne0 : ∀ x ∈ Ioo a b, contRep hL φ (projIcc (-L) L hab.le x) ≠ 0 := by
          intro x hx h0
          have h1 := hdiff_pos_ab x hx
          dsimp only [diff] at h1
          rw [h0, abs_zero, zero_sub] at h1
          have hα_nn := hcoeff.alpha_nonneg (projIcc (-L) L hab.le x)
          linarith
        let mid : ℝ := (a + b) / 2
        have hmid_mem : mid ∈ Ioo a b :=
          ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩
        let sgn0 : ℝ := if 0 < contRep hL φ (projIcc (-L) L hab.le mid) then 1 else -1
        have hφ_sign : ∀ x ∈ Ioo a b,
            sgn0 * contRep hL φ (projIcc (-L) L hab.le x) =
              |contRep hL φ (projIcc (-L) L hab.le x)| := by
          intro x hx
          have hcont_on : ContinuousOn (fun t ↦ contRep hL φ (projIcc (-L) L hab.le t)) (Ioo a b) :=
            ((contRep hL φ).continuous.comp continuous_projIcc).continuousOn
          rcases lt_or_gt_of_ne (hφ_ne0 mid hmid_mem) with hneg | hpos
          · have hs : sgn0 = -1 := ite_eq_right_iff.2 fun h ↦ absurd h (not_lt.2 hneg.le)
            have hx_neg : contRep hL φ (projIcc (-L) L hab.le x) < 0 := by
              by_contra hge
              push Not at hge
              have hmem0 : (0 : ℝ) ∈ Icc (contRep hL φ (projIcc (-L) L hab.le mid))
                  (contRep hL φ (projIcc (-L) L hab.le x)) := ⟨hneg.le, hge⟩
              obtain ⟨z, hz_mem, hz0⟩ :=
                isPreconnected_Ioo.intermediate_value hmid_mem hx hcont_on hmem0
              exact hφ_ne0 z hz_mem hz0
            rw [hs, neg_one_mul, abs_of_neg hx_neg]
          · have hs : sgn0 = 1 := ite_eq_left_iff.2 fun h ↦ absurd hpos h
            have hx_pos : 0 < contRep hL φ (projIcc (-L) L hab.le x) := by
              by_contra hle
              push Not at hle
              have hmem0 : (0 : ℝ) ∈ Icc (contRep hL φ (projIcc (-L) L hab.le x))
                  (contRep hL φ (projIcc (-L) L hab.le mid)) := ⟨hle, hpos.le⟩
              obtain ⟨z, hz_mem, hz0⟩ :=
                isPreconnected_Ioo.intermediate_value hx hmid_mem hcont_on hmem0
              exact hφ_ne0 z hz_mem hz0
            rw [hs, one_mul, abs_of_pos hx_pos]
        have hind_mem : MemLp ((Ioo a b).indicator (fun _ : ℝ ↦ (1 : ℝ))) 2
            (volume.restrict (Ioo (-L) L)) :=
          memLp_two_of_ae_abs_le (aestronglyMeasurable_const.indicator measurableSet_Ioo) 1
            (ae_of_all _ fun x ↦ by by_cases hx : x ∈ Ioo a b <;> simp [hx])
        let gInd : HSpace L := toHSpace hind_mem
        obtain ⟨u0, hu0_grad, _, _⟩ := exists_vSpace_primitive hL gInd
        have hgap_pos : 0 < (b - a) * (diff x₀.1 / 2) :=
          mul_pos (sub_pos.2 hab_sub) (half_pos hdiff_pos0)
        let K : ℝ := (max r 0 + 1) / ((b - a) * (diff x₀.1 / 2))
        have hK_pos : 0 < K := div_pos (by positivity) hgap_pos
        let u : VSpace L := (K * sgn0) • u0
        let vu : HSpace L := TauCeti.W1p.value u
        have hu_grad_ae : TauCeti.W1p.gradient u =ᵐ[volume.restrict (Ioo (-L) L)]
            fun x ↦ K * sgn0 * (Ioo a b).indicator (fun _ : ℝ ↦ (1 : ℝ)) x := by
          have hg_eq : (TauCeti.W1p.gradient u : HSpace L) = (K * sgn0) • gInd := by
            change (TauCeti.W1p.gradient ((K * sgn0) • u0) : HSpace L) = (K * sgn0) • gInd
            rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
            exact congrArg ((K * sgn0) • ·) hu0_grad
          filter_upwards [Lp.coeFn_smul (K * sgn0) gInd, toHSpace_ae_eq hind_mem] with x hsm hind
          have h1 : TauCeti.W1p.gradient u x = ((K * sgn0) • gInd) x :=
            congrArg (fun f : HSpace L ↦ f x) hg_eq
          rw [h1, hsm, Pi.smul_apply, smul_eq_mul, hind]
        have hinner_val : ⟪vu, wStar⟫_ℝ =
            K * ∫ x in Ioo a b, |contRep hL φ (projIcc (-L) L hab.le x)| := by
          rw [inner_hSpace_eq_integral]
          have hibp := integral_value_mul_gradient_eq_neg_of_mem_v0Space hL u hφ_v0
          have h1 : ∫ x in Ioo (-L) L, vu x * wStar x =
              ∫ x in Ioo (-L) L, TauCeti.W1p.value φ x * TauCeti.W1p.gradient u x := by
            have h2 : ∫ x in Ioo (-L) L, vu x * wStar x =
                -∫ x in Ioo (-L) L, TauCeti.W1p.value u x * TauCeti.W1p.gradient φ x := by
              rw [← MeasureTheory.integral_neg]
              refine integral_congr_ae ?_
              filter_upwards [Lp.coeFn_neg (TauCeti.W1p.gradient φ : HSpace L)] with x hneg
              have hwx : wStar x = -TauCeti.W1p.gradient φ x := by
                have h1' : (-(TauCeti.W1p.gradient φ : HSpace L)) x = wStar x :=
                  congrArg (fun f : HSpace L ↦ f x) hφ_grad'
                exact h1'.symm.trans hneg
              change vu x * wStar x = -(vu x * ((TauCeti.W1p.gradient φ : HSpace L) x))
              rw [hwx]; ring
            have h3 : ∫ x in Ioo (-L) L, TauCeti.W1p.value φ x * TauCeti.W1p.gradient u x =
                ∫ x in Ioo (-L) L, TauCeti.W1p.gradient u x * TauCeti.W1p.value φ x := by
              refine integral_congr_ae ?_; filter_upwards with x; ring
            linarith
          have hrestr : (volume.restrict (Ioo (-L) L)).restrict (Ioo a b) =
              volume.restrict (Ioo a b) :=
            Measure.restrict_restrict_of_subset hsub_Ioo
          have hind_eq : ∫ x in Ioo a b, K * |contRep hL φ (projIcc (-L) L hab.le x)| =
              ∫ x in Ioo (-L) L,
                (Ioo a b).indicator (fun y ↦ K * |contRep hL φ (projIcc (-L) L hab.le y)|) x := by
            rw [MeasureTheory.integral_indicator measurableSet_Ioo, hrestr]
          rw [h1, ← MeasureTheory.integral_const_mul, hind_eq]
          refine integral_congr_ae ?_
          filter_upwards [hu_grad_ae,
            TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab φ,
            ae_restrict_mem measurableSet_Ioo] with x hgu hxφ hxI
          have hxφ' : TauCeti.W1p.value φ x = contRep hL φ (projIcc (-L) L hab.le x) := hxφ
          rw [hgu, hxφ']
          by_cases hxa : x ∈ Ioo a b
          · simp only [hxa, indicator_of_mem, mul_one]
            calc contRep hL φ (projIcc (-L) L hab.le x) * (K * sgn0)
                = K * (sgn0 * contRep hL φ (projIcc (-L) L hab.le x)) := by ring
              _ = K * |contRep hL φ (projIcc (-L) L hab.le x)| := by rw [hφ_sign x hxa]
          · simp [hxa]
        have hvtilde_val : vTilde α (toW11Space u) =
            K * ∫ x in Ioo a b, contRep hL α (projIcc (-L) L hab.le x) := by
          rw [vTilde_toW11Space, ← MeasureTheory.integral_const_mul]
          have hrestr : (volume.restrict (Ioo (-L) L)).restrict (Ioo a b) =
              volume.restrict (Ioo a b) :=
            Measure.restrict_restrict_of_subset hsub_Ioo
          have hind_eq : ∫ x in Ioo a b, K * contRep hL α (projIcc (-L) L hab.le x) =
              ∫ x in Ioo (-L) L,
                (Ioo a b).indicator (fun y ↦ K * contRep hL α (projIcc (-L) L hab.le y)) x := by
            rw [MeasureTheory.integral_indicator measurableSet_Ioo, hrestr]
          rw [hind_eq]
          refine integral_congr_ae ?_
          filter_upwards [hu_grad_ae,
            TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab α,
            ae_restrict_mem measurableSet_Ioo] with x hgu hxα hxI
          have hxα' : TauCeti.W1p.value α x = contRep hL α (projIcc (-L) L hab.le x) := hxα
          rw [hgu, hxα']
          by_cases hxa : x ∈ Ioo a b
          · simp only [hxa, indicator_of_mem, mul_one]
            have habs_ks : |K * sgn0| = K := by
              rw [abs_mul, abs_of_pos hK_pos]
              have hs1 : |sgn0| = 1 := by dsimp only [sgn0]; split_ifs <;> norm_num
              rw [hs1, mul_one]
            rw [habs_ks]; ring
          · simp [hxa]
        have hdiff_gt : (r : EReal) <
            ((⟪vu, wStar⟫_ℝ - vTilde α (toW11Space u) : ℝ) : EReal) := by
          rw [EReal.coe_lt_coe_iff, hinner_val, hvtilde_val]
          have hint1 : IntegrableOn (fun x ↦ |contRep hL φ (projIcc (-L) L hab.le x)|)
              (Ioo a b) volume :=
            (((contRep hL φ).continuous.comp continuous_projIcc).abs.integrableOn_Icc).mono_set
              Ioo_subset_Icc_self
          have hint2 : IntegrableOn (fun x ↦ contRep hL α (projIcc (-L) L hab.le x))
              (Ioo a b) volume :=
            (((contRep hL α).continuous.comp continuous_projIcc).integrableOn_Icc).mono_set
              Ioo_subset_Icc_self
          have hlow_int : (b - a) * (diff x₀.1 / 2) ≤ ∫ x in Ioo a b, diff x := by
            have hvol_ab : (volume.restrict (Ioo a b)).real univ = b - a := by
              rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo,
                ENNReal.toReal_ofReal (by linarith)]
            calc (b - a) * (diff x₀.1 / 2)
                = ∫ _ in Ioo a b, (diff x₀.1 / 2) := by
                  rw [MeasureTheory.integral_const, smul_eq_mul, hvol_ab, mul_comm]
              _ ≤ ∫ x in Ioo a b, diff x := by
                  refine setIntegral_mono_ae_restrict (integrableOn_const (by simp))
                    (hint1.sub hint2) ?_
                  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
                  exact hdiff_pos_ab x hx
          have hsub_int : (∫ x in Ioo a b, |contRep hL φ (projIcc (-L) L hab.le x)|) -
              (∫ x in Ioo a b, contRep hL α (projIcc (-L) L hab.le x)) =
              ∫ x in Ioo a b, diff x :=
            (integral_sub hint1 hint2).symm
          have hmul_eq : K * ((b - a) * (diff x₀.1 / 2)) = max r 0 + 1 := by
            dsimp only [K]
            field_simp [hgap_pos.ne']
          have hge : K * ((b - a) * (diff x₀.1 / 2)) ≤
              K * (∫ x in Ioo a b, |contRep hL φ (projIcc (-L) L hab.le x)|) -
              K * (∫ x in Ioo a b, contRep hL α (projIcc (-L) L hab.le x)) := by
            rw [← mul_sub, hsub_int]
            exact mul_le_mul_of_nonneg_left hlow_int hK_pos.le
          linarith [le_max_left r 0]
        refine lt_of_lt_of_le hdiff_gt (le_iSup_of_le vu ?_)
        have hvu : vAlphaUnrelaxed L α vu = ((vTilde α (toW11Space u) : ℝ) : EReal) :=
          vAlphaUnrelaxed_eq_of_value_eq α (rfl : TauCeti.W1p.value u = vu)
        rw [hvu, innerₗ_apply_apply, EReal.coe_sub]
      · obtain ⟨u, hu_grad, hu_gt⟩ := exists_vSpace_zero_grad_inner_gt hL hint_w r
        let vu : HSpace L := TauCeti.W1p.value u
        have hv_u : vTilde α (toW11Space u) = 0 := by
          rw [vTilde_toW11Space]
          refine (integral_congr_ae ?_).trans (integral_zero ℝ ℝ)
          filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (-L) L))] with x hx
          have hgx : TauCeti.W1p.gradient u x = 0 := by
            rw [hu_grad]; exact hx
          rw [hgx, abs_zero, mul_zero]
        have hlt : (r : EReal) < (⟪vu, wStar⟫_ℝ : EReal) :=
          EReal.coe_lt_coe_iff.2 hu_gt
        refine lt_of_lt_of_le hlt (le_iSup_of_le vu ?_)
        have hvu : vAlphaUnrelaxed L α vu = ((vTilde α (toW11Space u) : ℝ) : EReal) :=
          vAlphaUnrelaxed_eq_of_value_eq α (rfl : TauCeti.W1p.value u = vu)
        rw [hvu, hv_u, innerₗ_apply_apply, EReal.coe_zero, sub_zero]

private lemma fenchelConjugate_vAlpha_eq_fenchelConjugate_vAlphaUnrelaxed
    {L : ℝ} {hL : 0 < L} {α β : VSpace L} (hcoeff : CoeffHypothesis hL α β) :
    TauCeti.fenchelConjugate (innerₗ (HSpace L)) (vAlpha hL α) =
      TauCeti.fenchelConjugate (innerₗ (HSpace L)) (vAlphaUnrelaxed L α) := by
  classical
  have hab : -L < L := neg_lt_self hL
  funext wStar
  rw [fenchelConjugate_vAlphaUnrelaxed_eq hcoeff wStar]
  split_ifs with hex
  · obtain ⟨φ, hφ_mem, hφ_grad⟩ := hex
    rw [TauCeti.fenchelConjugate_apply]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun θ ↦ ?_
      by_cases htop : vAlpha hL α θ = ⊤
      · rw [htop, EReal.sub_top]; exact bot_le
      · lift vAlpha hL α θ to ℝ using ⟨htop, vAlpha_ne_bot hcoeff θ⟩ with v hv
        rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_nonpos, sub_nonpos,
          inner_hSpace_eq_integral]
        have h1 : ∫ x in Ioo (-L) L, θ x * wStar x =
            ∫ x in Ioo (-L) L, θ x * TauCeti.W1p.gradient (-φ) x := by
          refine integral_congr_ae ?_
          have hg_neg : (TauCeti.W1p.gradient (-φ) : HSpace L) = -TauCeti.W1p.gradient φ := by
            rw [← TauCeti.W1p.gradientL_apply, map_neg, TauCeti.W1p.gradientL_apply]
          filter_upwards with x
          have hgx : TauCeti.W1p.gradient (-φ) x = wStar x := by
            have h1' : (TauCeti.W1p.gradient (-φ) : HSpace L) x =
                (-(TauCeti.W1p.gradient φ : HSpace L)) x :=
              congrArg (fun f : HSpace L ↦ f x) hg_neg
            have h2' : (-(TauCeti.W1p.gradient φ : HSpace L)) x = wStar x :=
              congrArg (fun f : HSpace L ↦ f x) hφ_grad
            change (TauCeti.W1p.gradient (-φ) : HSpace L) x = wStar x
            rw [h1', h2']
          rw [hgx]
        have hneg_φ_mem : -φ ∈ admissibleTestSet hL α := by
          refine ⟨Submodule.neg_mem _ hφ_mem.1, fun x ↦ ?_⟩
          have hneg_rep : contRep hL (-φ) x = -contRep hL φ x := by
            change (TauCeti.W1p.intervalRepresentativeL (neg_lt_self hL) (-φ)) x =
              -(TauCeti.W1p.intervalRepresentativeL (neg_lt_self hL) φ) x
            have hmap := map_neg (TauCeti.W1p.intervalRepresentativeL (neg_lt_self hL)) φ
            exact congrArg (fun g : C(Icc (-L) L, ℝ) ↦ g x) hmap
          rw [hneg_rep, abs_neg]
          exact hφ_mem.2 x
        have hle : ((∫ x in Ioo (-L) L, θ x * TauCeti.W1p.gradient (-φ) x : ℝ) : EReal) ≤
            (v : EReal) := by
          rw [hv, vAlpha_def]
          exact le_sSup (α := EReal) ⟨-φ, hneg_φ_mem, rfl⟩
        rw [h1]
        exact EReal.coe_le_coe_iff.1 hle
    · refine le_iSup_of_le (0 : HSpace L) ?_
      rw [vAlpha_zero hcoeff, innerₗ_apply_apply, inner_zero_left, EReal.coe_zero, sub_zero]
  · have hle : TauCeti.fenchelConjugate (innerₗ (HSpace L)) (vAlphaUnrelaxed L α) wStar ≤
        TauCeti.fenchelConjugate (innerₗ (HSpace L)) (vAlpha hL α) wStar := by
      rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply]
      refine iSup_le fun θ ↦ le_iSup_of_le θ ?_
      have hV_le : vAlpha hL α θ ≤ vAlphaUnrelaxed L α θ := by
        by_cases hθ : ∃ u : VSpace L, TauCeti.W1p.value u = θ
        · obtain ⟨u, rfl⟩ := hθ
          let vu : HSpace L := TauCeti.W1p.value u
          rw [vAlphaUnrelaxed_eq_of_value_eq α (rfl : TauCeti.W1p.value u = vu),
            vAlpha_eq_vTilde_of_vSpace hcoeff u]
        · rw [vAlphaUnrelaxed_eq_top_of_not_exists α hθ]
          exact le_top
      exact EReal.sub_le_sub le_rfl hV_le
    rw [fenchelConjugate_vAlphaUnrelaxed_eq hcoeff wStar, ite_eq_right_iff.2 fun h ↦ absurd h hex]
      at hle
    exact top_le_iff.1 hle

/-- **Fenchel--Moreau relaxation of `V_α` (`Remark \ref{Rem.V_alp}`, Fact 4)**:
for every `θ : HSpace L` in the effective domain `D(V_α)` (`vAlpha hL α θ ≠ ⊤`), there exists
a sequence `{ϑ_i}_{i=1}^∞ ⊂ H¹(-L, L) ⊂ W^{1,1}(-L, L)` converging strongly to `θ` in
`HSpace L` such that `\widetilde{V}_α(ϑ_i) → V_α(θ)`. -/
theorem exists_vSpace_tendsto_vTilde {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) {θ : HSpace L} (hdom : vAlpha hL α θ ≠ ⊤) :
    ∃ ϑ : ℕ → VSpace L,
      Tendsto (fun i ↦ TauCeti.W1p.value (ϑ i)) atTop (𝓝 θ) ∧
      Tendsto (fun i ↦ vTilde α (toW11Space (ϑ i))) atTop (𝓝 (vAlpha hL α θ).toReal) := by
  classical
  let E0 : Set (HSpace L × ℝ) := {p | vAlphaUnrelaxed L α p.1 ≤ (p.2 : EReal)}
  let Γ : HSpace L → EReal := fun z ↦ ⨅ (r : ℝ) (_ : (z, r) ∈ closure E0), (r : EReal)
  have hE0_up : ∀ {z : HSpace L} {s r : ℝ}, (z, s) ∈ E0 → s ≤ r → (z, r) ∈ E0 := by
    intro z s r hzs hsr
    simp only [Set.mem_ofPred_eq, E0] at hzs ⊢
    exact hzs.trans (EReal.coe_le_coe_iff.2 hsr)
  have hcl_up : ∀ {z : HSpace L} {s r : ℝ}, (z, s) ∈ closure E0 → s ≤ r → (z, r) ∈ closure E0 := by
    intro z s r hzs hsr
    let T : HSpace L × ℝ → HSpace L × ℝ := fun p ↦ (p.1, p.2 + (r - s))
    have hT_cont : Continuous T := continuous_fst.prodMk (continuous_snd.add continuous_const)
    have hT_maps : MapsTo T E0 E0 := fun p hp ↦ hE0_up hp (by linarith)
    have hmem := (hT_maps.closure hT_cont) hzs
    simpa [T] using hmem
  have hE0_sub_V : E0 ⊆ {p : HSpace L × ℝ | vAlpha hL α p.1 ≤ (p.2 : EReal)} := by
    rintro ⟨z, r⟩ hzr
    simp only [Set.mem_ofPred_eq, E0] at hzr ⊢
    by_cases hz : ∃ u : VSpace L, TauCeti.W1p.value u = z
    · obtain ⟨u, rfl⟩ := hz
      rw [vAlphaUnrelaxed_eq_of_value_eq α rfl] at hzr
      rw [vAlpha_eq_vTilde_of_vSpace hcoeff u]
      exact hzr
    · rw [vAlphaUnrelaxed_eq_top_of_not_exists α hz] at hzr
      exact absurd hzr (not_le_of_gt (EReal.coe_lt_top r))
  have hΓ_epi : {p : HSpace L × ℝ | Γ p.1 ≤ (p.2 : EReal)} = closure E0 := by
    ext ⟨z, r⟩
    simp only [Set.mem_ofPred_eq, Γ]
    constructor
    · intro hle
      have hsub : ∀ n : ℕ, (z, r + 1 / ((n : ℝ) + 1)) ∈ closure E0 := by
        intro n
        have hlt : (⨅ (s : ℝ) (_ : (z, s) ∈ closure E0), (s : EReal)) <
            ((r + 1 / ((n : ℝ) + 1) : ℝ) : EReal) :=
          lt_of_le_of_lt hle
            (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right r (one_div_pos.2 (by positivity))))
        obtain ⟨s, hs⟩ := iInf_lt_iff.1 hlt
        obtain ⟨hs_mem, hs_lt⟩ := iInf_lt_iff.1 hs
        exact hcl_up hs_mem (EReal.coe_lt_coe_iff.1 hs_lt).le
      have htend : Tendsto (fun n : ℕ ↦ (z, r + 1 / ((n : ℝ) + 1))) atTop (𝓝 (z, r)) := by
        have h0 : Tendsto (fun n : ℕ ↦ r + 1 / ((n : ℝ) + 1)) atTop (𝓝 (r + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h0
        exact tendsto_const_nhds.prodMk_nhds h0
      exact isClosed_closure.mem_of_tendsto htend (Eventually.of_forall hsub)
    · intro hmem
      exact iInf₂_le r hmem
  have hΓ_ne_bot : ∀ z : HSpace L, Γ z ≠ ⊥ := by
    intro z hbot
    have hle_neg1 : Γ z ≤ ((-1 : ℝ) : EReal) := by rw [hbot]; exact bot_le
    have hmem_neg1 : (z, (-1 : ℝ)) ∈ closure E0 := by
      rw [← hΓ_epi]; exact hle_neg1
    have hV_closed_real : IsClosed {p : HSpace L × ℝ | vAlpha hL α p.1 ≤ (p.2 : EReal)} :=
      (lowerSemicontinuous_iff_isClosed_epigraph.1 (lowerSemicontinuous_vAlpha hL α)).preimage
        (continuous_fst.prodMk (EReal.continuous_coe_iff.2 continuous_snd))
    have hcl_sub : closure E0 ⊆ {p : HSpace L × ℝ | vAlpha hL α p.1 ≤ (p.2 : EReal)} :=
      hV_closed_real.closure_subset_iff.2 hE0_sub_V
    have hv_le : vAlpha hL α z ≤ ((-1 : ℝ) : EReal) := hcl_sub hmem_neg1
    have hv_nn : (0 : EReal) ≤ vAlpha hL α z := vAlpha_nonneg hcoeff z
    exact not_le_of_gt (EReal.coe_lt_coe_iff.2 (by norm_num : (-1 : ℝ) < 0)) (hv_nn.trans hv_le)
  have hE0_conv : Convex ℝ E0 := by
    rintro ⟨z₁, r₁⟩ hz₁ ⟨z₂, r₂⟩ hz₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, E0, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
      Prod.snd_add, smul_eq_mul] at hz₁ hz₂ ⊢
    have hne1 : vAlphaUnrelaxed L α z₁ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hz₁
    have hne2 : vAlphaUnrelaxed L α z₂ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hz₂
    have hex1 : ∃ u₁ : VSpace L, TauCeti.W1p.value u₁ = z₁ := by
      by_contra h; exact hne1 (vAlphaUnrelaxed_eq_top_of_not_exists α h)
    have hex2 : ∃ u₂ : VSpace L, TauCeti.W1p.value u₂ = z₂ := by
      by_contra h; exact hne2 (vAlphaUnrelaxed_eq_top_of_not_exists α h)
    obtain ⟨u₁, rfl⟩ := hex1
    obtain ⟨u₂, rfl⟩ := hex2
    rw [vAlphaUnrelaxed_eq_of_value_eq α rfl, EReal.coe_le_coe_iff,
      vTilde_toW11Space] at hz₁ hz₂
    let vz : HSpace L :=
      a • (TauCeti.W1p.value u₁ : HSpace L) + b • (TauCeti.W1p.value u₂ : HSpace L)
    have hval_c : TauCeti.W1p.value (a • u₁ + b • u₂) = vz := by
      dsimp only [vz]
      rw [← TauCeti.W1p.valueL_apply, map_add, map_smul, map_smul,
        TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
    change vAlphaUnrelaxed L α vz ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
    rw [vAlphaUnrelaxed_eq_of_value_eq α hval_c, EReal.coe_le_coe_iff, vTilde_toW11Space]
    obtain ⟨Mα, _, hMα⟩ := exists_contRep_abs_le hL α
    have hα_abs : ∀ᵐ x ∂volume.restrict (Ioo (-L) L), |TauCeti.W1p.value α x| ≤ Mα :=
      ae_abs_value_le_of_contRep_le hL α hMα
    have hint1 : Integrable (fun x ↦ TauCeti.W1p.value α x * |TauCeti.W1p.gradient u₁ x|)
        (volume.restrict (Ioo (-L) L)) :=
      (memLp_two_bdd_mul (Lp.aestronglyMeasurable _) Mα hα_abs
        (Lp.memLp (TauCeti.W1p.gradient u₁)).norm).integrable (by norm_num)
    have hint2 : Integrable (fun x ↦ TauCeti.W1p.value α x * |TauCeti.W1p.gradient u₂ x|)
        (volume.restrict (Ioo (-L) L)) :=
      (memLp_two_bdd_mul (Lp.aestronglyMeasurable _) Mα hα_abs
        (Lp.memLp (TauCeti.W1p.gradient u₂)).norm).integrable (by norm_num)
    have hint_c : Integrable (fun x ↦
        TauCeti.W1p.value α x * |TauCeti.W1p.gradient (a • u₁ + b • u₂) x|)
        (volume.restrict (Ioo (-L) L)) :=
      (memLp_two_bdd_mul (Lp.aestronglyMeasurable _) Mα hα_abs
        (Lp.memLp (TauCeti.W1p.gradient (a • u₁ + b • u₂))).norm).integrable (by norm_num)
    have hgrad_c : (TauCeti.W1p.gradient (a • u₁ + b • u₂) : HSpace L) =
        a • (TauCeti.W1p.gradient u₁ : HSpace L) + b • (TauCeti.W1p.gradient u₂ : HSpace L) := by
      rw [← TauCeti.W1p.gradientL_apply, map_add, map_smul, map_smul,
        TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply]
    calc ∫ x in Ioo (-L) L, TauCeti.W1p.value α x * |TauCeti.W1p.gradient (a • u₁ + b • u₂) x|
        ≤ ∫ x in Ioo (-L) L, (a * (TauCeti.W1p.value α x * |TauCeti.W1p.gradient u₁ x|) +
            b * (TauCeti.W1p.value α x * |TauCeti.W1p.gradient u₂ x|)) := by
          refine integral_mono_ae hint_c ((hint1.const_mul a).add (hint2.const_mul b)) ?_
          filter_upwards [hcoeff.ae_alpha_nonneg,
            Lp.coeFn_add (a • (TauCeti.W1p.gradient u₁ : HSpace L))
              (b • (TauCeti.W1p.gradient u₂ : HSpace L)),
            Lp.coeFn_smul a (TauCeti.W1p.gradient u₁ : HSpace L),
            Lp.coeFn_smul b (TauCeti.W1p.gradient u₂ : HSpace L)] with x hxα hadd hsm1 hsm2
          have hgx : TauCeti.W1p.gradient (a • u₁ + b • u₂) x =
              a * TauCeti.W1p.gradient u₁ x + b * TauCeti.W1p.gradient u₂ x := by
            rw [hgrad_c, hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply,
              smul_eq_mul, smul_eq_mul]
          rw [hgx]
          have habs_le : |a * TauCeti.W1p.gradient u₁ x + b * TauCeti.W1p.gradient u₂ x| ≤
              a * |TauCeti.W1p.gradient u₁ x| + b * |TauCeti.W1p.gradient u₂ x| := by
            calc |a * TauCeti.W1p.gradient u₁ x + b * TauCeti.W1p.gradient u₂ x|
                ≤ |a * TauCeti.W1p.gradient u₁ x| + |b * TauCeti.W1p.gradient u₂ x| :=
                  abs_add_le _ _
              _ = a * |TauCeti.W1p.gradient u₁ x| + b * |TauCeti.W1p.gradient u₂ x| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          have hmul := mul_le_mul_of_nonneg_left habs_le hxα
          linarith
      _ = a * (∫ x in Ioo (-L) L, TauCeti.W1p.value α x * |TauCeti.W1p.gradient u₁ x|) +
          b * (∫ x in Ioo (-L) L, TauCeti.W1p.value α x * |TauCeti.W1p.gradient u₂ x|) := by
          rw [integral_add (hint1.const_mul a) (hint2.const_mul b),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      _ ≤ a * r₁ + b * r₂ := by
          linarith [mul_le_mul_of_nonneg_left hz₁ ha, mul_le_mul_of_nonneg_left hz₂ hb]
  have hΓ_conv : Convex ℝ {p : HSpace L × ℝ | Γ p.1 ≤ (p.2 : EReal)} := by
    rw [hΓ_epi]; exact hE0_conv.closure
  have hΓ_lsc : LowerSemicontinuous Γ := by
    refine lowerSemicontinuous_iff_isClosed_preimage.2 fun a ↦ ?_
    cases a with
    | top =>
      have heq : Γ ⁻¹' Iic ⊤ = univ := by ext z; simp
      rw [heq]; exact isClosed_univ
    | bot =>
      have heq : Γ ⁻¹' Iic ⊥ = ∅ :=
        eq_empty_of_forall_notMem fun z hz ↦ hΓ_ne_bot z (le_bot_iff.1 hz)
      rw [heq]; exact isClosed_empty
    | coe r =>
      have heq : Γ ⁻¹' Iic (r : EReal) = (fun z : HSpace L ↦ (z, r)) ⁻¹' closure E0 := by
        ext z
        simp only [Set.mem_preimage, Set.mem_Iic, ← hΓ_epi, Set.mem_ofPred_eq]
      rw [heq]
      exact isClosed_closure.preimage (continuous_id.prodMk continuous_const)
  have hΓ_star : TauCeti.fenchelConjugate (innerₗ (HSpace L)) Γ =
      TauCeti.fenchelConjugate (innerₗ (HSpace L)) (vAlphaUnrelaxed L α) := by
    funext wStar
    refine le_antisymm ?_ ?_
    · by_cases hex :
        ∃ φ ∈ admissibleTestSet hL α, -(TauCeti.W1p.gradient φ : HSpace L) = wStar
      · rw [fenchelConjugate_vAlphaUnrelaxed_eq hcoeff wStar,
          ite_eq_left_iff.2 fun h ↦ absurd hex h, TauCeti.fenchelConjugate_apply]
        refine iSup_le fun z ↦ ?_
        by_cases htop : Γ z = ⊤
        · rw [htop, EReal.sub_top]; exact bot_le
        · lift Γ z to ℝ using ⟨htop, hΓ_ne_bot z⟩ with rz hrz
          have hmem_cl : (z, rz) ∈ closure E0 := by
            rw [← hΓ_epi]; exact le_of_eq hrz.symm
          rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_nonpos]
          let g : HSpace L × ℝ → ℝ := fun p ↦ ⟪p.1, wStar⟫_ℝ - p.2
          have hg_cont : Continuous g :=
            (continuous_fst.inner continuous_const).sub continuous_snd
          have hg_nonpos : ∀ p ∈ E0, g p ≤ 0 := by
            rintro ⟨z', r'⟩ hp
            simp only [Set.mem_ofPred_eq, E0] at hp
            have hle_sup : ((⟪z', wStar⟫_ℝ - r' : ℝ) : EReal) ≤
                TauCeti.fenchelConjugate (innerₗ (HSpace L)) (vAlphaUnrelaxed L α) wStar := by
              rw [TauCeti.fenchelConjugate_apply]
              refine le_iSup_of_le z' ?_
              rw [innerₗ_apply_apply]
              exact EReal.sub_le_sub (le_refl ((⟪z', wStar⟫_ℝ : ℝ) : EReal)) hp
            rw [fenchelConjugate_vAlphaUnrelaxed_eq hcoeff wStar,
              ite_eq_left_iff.2 fun h ↦ absurd hex h] at hle_sup
            exact EReal.coe_le_coe_iff.1 hle_sup
          exact (isClosed_Iic.preimage hg_cont).closure_subset_iff.2
            (fun p hp ↦ hg_nonpos p hp) hmem_cl
      · rw [fenchelConjugate_vAlphaUnrelaxed_eq hcoeff wStar,
          ite_eq_right_iff.2 fun h ↦ absurd h hex]
        exact le_top
    · rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply]
      refine iSup_le fun z ↦ le_iSup_of_le z ?_
      have hΓ_le : Γ z ≤ vAlphaUnrelaxed L α z := by
        by_cases hz : ∃ u : VSpace L, TauCeti.W1p.value u = z
        · obtain ⟨u, rfl⟩ := hz
          rw [vAlphaUnrelaxed_eq_of_value_eq α rfl]
          dsimp only [Γ]
          refine (iInf_le _ (vTilde α (toW11Space u))).trans (iInf_le _ (subset_closure ?_))
          simp only [Set.mem_ofPred_eq, E0, vAlphaUnrelaxed_eq_of_value_eq α rfl, le_refl]
        · rw [vAlphaUnrelaxed_eq_top_of_not_exists α hz]
          exact le_top
      exact EReal.sub_le_sub le_rfl hΓ_le
  have hΓ_eq_V : Γ = vAlpha hL α := by
    have hV_conv : Convex ℝ {p : HSpace L × ℝ | vAlpha hL α p.1 ≤ (p.2 : EReal)} :=
      vAlpha_convex hL α
    have h1 := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hΓ_conv hΓ_lsc hΓ_ne_bot
    have h2 := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
      hV_conv (lowerSemicontinuous_vAlpha hL α) (vAlpha_ne_bot hcoeff)
    rw [← h1, ← h2, hΓ_star, fenchelConjugate_vAlpha_eq_fenchelConjugate_vAlphaUnrelaxed hcoeff]
  lift vAlpha hL α θ to ℝ using ⟨hdom, vAlpha_ne_bot hcoeff θ⟩ with r hr
  have hmem_cl : (θ, r) ∈ closure E0 := by
    rw [← hΓ_epi, hΓ_eq_V]
    simp only [Set.mem_ofPred_eq, ← hr, le_refl]
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.1 hmem_cl
  have hseq_ex : ∀ i : ℕ, ∃ u : VSpace L,
      TauCeti.W1p.value u = (seq i).1 ∧ vTilde α (toW11Space u) ≤ (seq i).2 := by
    intro i
    have hpi := hseq_mem i
    simp only [Set.mem_ofPred_eq, E0] at hpi
    have hne : vAlphaUnrelaxed L α (seq i).1 ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) hpi
    have hex : ∃ u : VSpace L, TauCeti.W1p.value u = (seq i).1 := by
      by_contra h; exact hne (vAlphaUnrelaxed_eq_top_of_not_exists α h)
    obtain ⟨u, hu⟩ := hex
    rw [vAlphaUnrelaxed_eq_of_value_eq α hu, EReal.coe_le_coe_iff] at hpi
    exact ⟨u, hu, hpi⟩
  choose ϑ hϑ_val hϑ_le using hseq_ex
  refine ⟨ϑ, ?_, ?_⟩
  · have heq : (fun i ↦ TauCeti.W1p.value (ϑ i)) = fun i ↦ (seq i).1 := funext hϑ_val
    rw [heq]
    exact continuous_fst.continuousAt.tendsto.comp hseq_lim
  · have hlim2 : Tendsto (fun i ↦ (seq i).2) atTop (𝓝 r) :=
      continuous_snd.continuousAt.tendsto.comp hseq_lim
    have heq_val : (fun i ↦ TauCeti.W1p.value (ϑ i)) = fun i ↦ (seq i).1 := funext hϑ_val
    have htend1 : Tendsto (fun i ↦ TauCeti.W1p.value (ϑ i)) atTop (𝓝 θ) := by
      rw [heq_val]; exact continuous_fst.continuousAt.tendsto.comp hseq_lim
    have hr_toReal : ((r : EReal)).toReal = r := EReal.toReal_coe r
    rw [hr_toReal]
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    have hlsc_ev : ∀ᶠ i in atTop,
        ((r - ε / 2 : ℝ) : EReal) < vAlpha hL α (TauCeti.W1p.value (ϑ i)) := by
      have hlt : ((r - ε / 2 : ℝ) : EReal) < vAlpha hL α θ := by
        rw [← hr]; exact EReal.coe_lt_coe_iff.2 (by linarith)
      exact htend1 ((lowerSemicontinuous_vAlpha hL α) θ _ hlt)
    have hup_ev : ∀ᶠ i in atTop, (seq i).2 < r + ε / 2 :=
      (Metric.tendsto_nhds.1 hlim2 (ε / 2) (half_pos hε)).mono fun i hi ↦ by
        rw [Real.dist_eq, abs_lt] at hi; linarith [hi.2]
    filter_upwards [hlsc_ev, hup_ev] with i hlow hup
    rw [vAlpha_eq_vTilde_of_vSpace hcoeff (ϑ i), EReal.coe_lt_coe_iff] at hlow
    have hle := hϑ_le i
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

end FenchelMoreauRelaxation

end Papers.arxiv_2104_10417

end
