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

public import PaperLib.Analysis.Variational.MoscoConvergence
public import Papers.arxiv_2104_10417.Subdifferentials

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mosco Convergence of the Regularized Functionals (`Lemma \ref{Mosco.psi}`)

This module proves Section 3 (`Lemma \ref{Mosco.psi}`) of Shodai Kubota,
*Subdifferential decomposition of 1D-regularized total variation with nonhomogeneous coefficients*
(`arXiv:2104.10417`), establishing that `Φ_{α,β}^{ε_m} → Φ_{α,β}` on `H = L²(-L, L)` in the
sense of Mosco whenever `ε_m > 0` and `ε_m → 0`.

## Main declarations

* `Papers.arxiv_2104_10417.tendstoMosco_phiEps`: Mosco convergence
  `Φ_{α,β}^{ε_n} → Φ_{α,β}` on `HSpace L` (`Lemma \ref{Mosco.psi}`).

## Source correspondence

* `main.tex`:
  * Section 3, `Lemma \ref{Mosco.psi}`: `tendstoMosco_phiEps`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_10417

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-- **Mosco convergence of `Φ_{α,β}^ε` to `Φ_{α,β}` (`Lemma \ref{Mosco.psi}`)**:
for every sequence `ε_n > 0` with `ε_n → 0`, the regularized functionals `Φ_{α,β}^{ε_n}`
converge to `Φ_{α,β}` on `H = L²(-L, L)` in the sense of Mosco (`Definition \ref{Def.Mosco}`). -/
theorem tendstoMosco_phiEps {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) {ε : ℕ → ℝ}
    (hε_pos : ∀ n : ℕ, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    TauCeti.TendstoMosco (fun n ↦ phiEps α β (ε n)) (phiAlphaBeta hL α β) := by
  obtain ⟨αmax, hαmax_nonneg, hα_ae⟩ := hcoeff.exists_ae_alpha_bounds
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (-L) L)) := ⟨by simp⟩
  have hfin_om : IsFiniteMeasure (volume.restrict ((omegaInterval L : Opens ℝ) : Set ℝ)) :=
    ⟨by simp⟩
  have hint_abs : ∀ v : VSpace L,
      Integrable (fun x ↦ TauCeti.W1p.value α x * |TauCeti.W1p.gradient v x|)
        (volume.restrict (Ioo (-L) L)) := fun v ↦
    (memLp_two_bdd_mul (Lp.aestronglyMeasurable _) αmax
      (by filter_upwards [hα_ae] with x hx; exact (abs_of_nonneg hx.1).le.trans hx.2)
      (Lp.memLp (TauCeti.W1p.gradient v)).norm).integrable (by norm_num)
  have hint_feps : ∀ (r : ℝ) (v : VSpace L),
      Integrable (fun x ↦ TauCeti.W1p.value α x * fEps r (TauCeti.W1p.gradient v x))
        (volume.restrict (Ioo (-L) L)) := fun r v ↦ by
    have hcont_r : Continuous (fEps r) := by
      have h1 : fEps r = fun y ↦ Real.sqrt (r ^ 2 + y ^ 2) := funext fun y ↦ fEps_def r y
      rw [h1]
      exact (continuous_const.add (continuous_id.pow 2)).sqrt
    have hgv_norm : Integrable (fun x ↦ ‖TauCeti.W1p.gradient v x‖)
        (volume.restrict (Ioo (-L) L)) :=
      (Lp.memLp (TauCeti.W1p.gradient v)).norm.integrable (by norm_num)
    refine Integrable.mono'
      (hgv_norm.const_mul αmax |>.add
        ((integrable_const (1 : ℝ)).const_mul (αmax * |r|)))
      ((Lp.aestronglyMeasurable (TauCeti.W1p.value α)).mul
        (hcont_r.aestronglyMeasurable.comp_aemeasurable
          (Lp.aestronglyMeasurable (TauCeti.W1p.gradient v)).aemeasurable)) ?_
    filter_upwards [hα_ae] with x hxα
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hxα.1, abs_of_nonneg (fEps_nonneg r _)]
    have hfe := fEps_le_abs_add_abs r (TauCeti.W1p.gradient v x)
    rw [Real.norm_eq_abs]
    nlinarith [hxα.1, hxα.2, abs_nonneg (TauCeti.W1p.gradient v x), abs_nonneg r]
  refine TauCeti.tendstoMosco_iff.2 ⟨fun θ u hu ↦ ?_, fun θ ↦ ?_⟩
  · have hle_pointwise : ∀ n : ℕ,
        phiAlphaBeta hL α β (u n) ≤ phiEps α β (ε n) (u n) := by
      intro n
      by_cases hv : ∃ v : VSpace L, TauCeti.W1p.value v = u n
      · obtain ⟨v, hv_val⟩ := hv
        have hvα : vAlpha hL α (u n) = ((vTilde α (toW11Space v) : ℝ) : EReal) := by
          rw [← hv_val]
          exact vAlpha_eq_vTilde_of_vSpace hcoeff v
        rw [phiAlphaBeta_def, hvα, wBeta_eq_of_value_eq β hv_val, ← EReal.coe_add,
          phiEps_eq_of_value_eq α β (ε n) hv_val, EReal.coe_le_coe_iff, vTilde_toW11Space]
        have hint_le :
            (∫ x in Ioo (-L) L, TauCeti.W1p.value α x * |TauCeti.W1p.gradient v x|) ≤
              ∫ x in Ioo (-L) L,
                TauCeti.W1p.value α x * fEps (ε n) (TauCeti.W1p.gradient v x) := by
          refine integral_mono_ae (hint_abs v) (hint_feps (ε n) v) ?_
          filter_upwards [hα_ae] with x hxα
          exact mul_le_mul_of_nonneg_left (abs_le_fEps (ε n) _) hxα.1
        linarith
      · rw [phiEps_eq_top_of_not_exists α β (ε n) hv]
        exact le_top
    calc phiAlphaBeta hL α β θ
        ≤ liminf (fun n ↦ phiAlphaBeta hL α β (u n)) atTop :=
          (TauCeti.isWeakSeqLowerSemicontinuous_iff.1
            (isWeakSeqLowerSemicontinuous_phiAlphaBeta hcoeff)) hu
      _ ≤ liminf (fun n ↦ phiEps α β (ε n) (u n)) atTop :=
          liminf_le_liminf (Eventually.of_forall hle_pointwise)
  · refine ⟨fun _ ↦ θ, tendsto_const_nhds, ?_⟩
    by_cases hv : ∃ v : VSpace L, TauCeti.W1p.value v = θ
    · obtain ⟨v, hv_val⟩ := hv
      have hvα : vAlpha hL α θ = ((vTilde α (toW11Space v) : ℝ) : EReal) := by
        rw [← hv_val]
        exact vAlpha_eq_vTilde_of_vSpace hcoeff v
      have hphi_lim : Tendsto (fun n ↦ phiEps α β (ε n) θ) atTop
          (𝓝 (phiAlphaBeta hL α β θ)) := by
        rw [phiAlphaBeta_def, hvα, wBeta_eq_of_value_eq β hv_val, ← EReal.coe_add,
          vTilde_toW11Space]
        have hrew : (fun n ↦ phiEps α β (ε n) θ) =
            fun n ↦ (((∫ x in Ioo (-L) L,
                TauCeti.W1p.value α x * fEps (ε n) (TauCeti.W1p.gradient v x)) +
              (1 / 2 : ℝ) * ∫ x in Ioo (-L) L,
                TauCeti.W1p.value β x * TauCeti.W1p.gradient v x ^ 2 : ℝ) : EReal) :=
          funext fun n ↦ phiEps_eq_of_value_eq α β (ε n) hv_val
        rw [hrew]
        refine EReal.tendsto_coe.2 (Tendsto.add_const _ ?_)
        refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
        refine squeeze_zero_norm (fun n ↦ ?_)
          (by simpa [mul_zero] using
            (tendsto_iff_norm_sub_tendsto_zero.1 hε_lim).const_mul (αmax * (2 * L)))
        rw [norm_norm, ← integral_sub (hint_feps (ε n) v) (hint_abs v), Real.norm_eq_abs]
        calc |∫ x in Ioo (-L) L,
              (TauCeti.W1p.value α x * fEps (ε n) (TauCeti.W1p.gradient v x) -
                TauCeti.W1p.value α x * |TauCeti.W1p.gradient v x|)|
            ≤ ∫ x in Ioo (-L) L,
                |(TauCeti.W1p.value α x * fEps (ε n) (TauCeti.W1p.gradient v x) -
                  TauCeti.W1p.value α x * |TauCeti.W1p.gradient v x|)| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _ in Ioo (-L) L, αmax * |ε n| := by
              refine integral_mono_ae ((hint_feps (ε n) v).sub (hint_abs v)).abs
                (integrable_const (αmax * |ε n|)) ?_
              filter_upwards [hα_ae] with x hxα
              have hdiff : TauCeti.W1p.value α x * fEps (ε n) (TauCeti.W1p.gradient v x) -
                  TauCeti.W1p.value α x * |TauCeti.W1p.gradient v x| =
                  TauCeti.W1p.value α x *
                    (fEps (ε n) (TauCeti.W1p.gradient v x) - |TauCeti.W1p.gradient v x|) := by
                ring
              rw [hdiff, abs_mul, abs_of_nonneg hxα.1,
                abs_of_nonneg (sub_nonneg.2 (abs_le_fEps (ε n) _))]
              exact mul_le_mul hxα.2 ((fEps_sub_abs_le (hε_pos n).le _).trans (le_abs_self _))
                (sub_nonneg.2 (abs_le_fEps (ε n) _)) hαmax_nonneg
          _ = αmax * (2 * L) * |ε n| := by
              rw [integral_const, Measure.real_def, Measure.restrict_apply MeasurableSet.univ,
                univ_inter, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
              ring
      exact hphi_lim.limsup_eq.le
    · rw [phiAlphaBeta_def, wBeta_eq_top_of_not_exists β hv,
        EReal.add_top_of_ne_bot (vAlpha_ne_bot hcoeff θ)]
      exact le_top

end Papers.arxiv_2104_10417

end
