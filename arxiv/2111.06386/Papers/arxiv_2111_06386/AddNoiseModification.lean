module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Graves, Allison Beemer, Jorg Kliewer,
   Oliver Kosut, Paul L. Yu, "Keyless Authentication for AWGN Channels", arXiv:2111.06386,
   https://arxiv.org/abs/2111.06386, DOI: https://doi.org/10.1109/tit.2022.3205886. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2111_06386.Defs
public import Papers.arxiv_2111_06386.OverlayCodes

import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2111_06386.AddNoiseConcentration
import Papers.arxiv_2111_06386.AddNoiseTargeted
import Papers.arxiv_2111_06386.GaussianLemmas
import Papers.arxiv_2111_06386.GaussianPosterior
import TauCeti.MeasureTheory.Measure.Real

/-!
# Code Modification 1: Non-Asymptotic Theorem (`thm:1stcode`)

Formalizes the main non-asymptotic existence and performance guarantee for Code Modification 1
(`addNoiseCode`) from Graves, Beemer, Kliewer, Kosut, and Yu,
*"Keyless Authentication for AWGN Channels"*, `arXiv:2111.06386`.

## Main declarations

- `Papers.arxiv_2111_06386.addNoiseCode_power_le`: deterministic per-code upper bound on
  `codePower (addNoiseCode H ρDec ρDelta δ K f t)`.
- `Papers.arxiv_2111_06386.addNoiseModification_nonasymptotic`: high-probability
  (`≥ 1 - (2 + √(2/π)) e^{-n}`) existence of a shift realization `t` simultaneously satisfying
  rate preservation, power, decoding error, and targeted false authentication bounds
  (`thm:1stcode`).

## Source correspondence

In `main.tex`:
- Appendix `app:gen`, Theorem `thm:1stcode` (lines 1181–1227) and Appendix `app:1stcode`
  (lines 1881–2127): `addNoiseCode_power_le`, `addNoiseModification_nonasymptotic`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Real Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2111_06386

/-- Deterministic per-code power upper bound for Code Modification 1 (`main.tex:1899-1904`). -/
theorem addNoiseCode_power_le {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype M] [Nonempty M] {n : ℕ} (H : DeterministicCode M n)
    {ρDec ρDelta δ : ℝ} (hρDelta : 0 ≤ ρDelta) (K : Finset ℝ) (f t : M → Fin n → ℝ)
    {Bquad Bcross : ℝ}
    (ht_quad : ∀ m : M, (∑ i : Fin n, ((t m i) ^ 2 + (f m i) ^ 2 * ρDelta)) / (n : ℝ) ≤ Bquad)
    (ht_cross : ∀ m : M, (∑ i : Fin n, 2 * t m i * H.encoder m i) / (n : ℝ) ≤ Bcross) :
    codePower (addNoiseCode H ρDec ρDelta δ K f t) ≤
      codePower H.toStochasticCode + Bcross + Bquad := by
  rw [codePower_of_nonempty]
  refine Finset.sup'_le _ _ fun m _ ↦ ?_
  rw [codewordPower_addNoiseCode H hρDelta K f t m]
  have hsplit :
      (∑ i : Fin n, ((H.encoder m i) ^ 2 + 2 * t m i * H.encoder m i +
        (t m i) ^ 2 + (f m i) ^ 2 * ρDelta)) / (n : ℝ) =
      codewordPower H.toStochasticCode m +
        (∑ i : Fin n, 2 * t m i * H.encoder m i) / (n : ℝ) +
        (∑ i : Fin n, ((t m i) ^ 2 + (f m i) ^ 2 * ρDelta)) / (n : ℝ) := by
    rw [codewordPower_deterministic, ← add_div, ← add_div]
    congr 1; simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit]
  linarith [codewordPower_le_codePower H.toStochasticCode m, ht_cross m, ht_quad m]

/-- Non-asymptotic performance guarantees for Code Modification 1 (`thm:1stcode`,
`main.tex:1181-1227`, `1881-2127`). -/
theorem addNoiseModification_nonasymptotic {M : Type*} [MeasurableSpace M]
    [MeasurableSingletonClass M] [Fintype M] [Nonempty M] {n : ℕ}
    (hn : 1 ≤ n) (H : DeterministicCode M n) {ρDec ρDelta ρAdv δ γ : ℝ}
    {K : Finset ℝ} {f : M → Fin n → ℝ}
    (hρDec : 0 < ρDec) (hρDelta : 0 < ρDelta) (hρAdv : 0 < ρAdv)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hf : IsOverlayCode (codeRate H.toStochasticCode) K γ f) :
    let lam := targetedAuthExponentParam ρDec ρDelta ρAdv δ K γ
    1 - (2 + Real.sqrt (2 / Real.pi)) * Real.exp (-(n : ℝ)) ≤
      (addNoiseShiftMeasure M n ρDelta f).real
        {t : M → Fin n → ℝ |
          let J := addNoiseCode H ρDec ρDelta δ K f t
          codeRate J = codeRate H.toStochasticCode ∧
          codePower J ≤ codePower H.toStochasticCode +
            2 * Real.sqrt (2 * codePower H.toStochasticCode * ρDelta *
              (codeRate H.toStochasticCode + 1)) +
            ρDelta * (1 + 8 * ((overlayExtendedLevels K).card : ℝ) *
              (codeRate H.toStochasticCode + 1 + Real.log (K.card : ℝ) / (n : ℝ))) ∧
          codeErrorProb J ρDec ≤ codeErrorProb H.toStochasticCode (ρDec + ρDelta) +
            Real.sqrt ((n : ℝ) / 2 * Real.exp (-(n : ℝ) * codeRate H.toStochasticCode)) +
            (K.card : ℝ) * Real.exp (-(1 / 8 : ℝ) * (overlayBlockSize K n : ℝ) * δ ^ 2) ∧
          targetedFalseAuthProb J ρDec ρAdv ≤
            Real.exp (-(1 / 8 : ℝ) * (overlayBlockSize K n : ℝ) * (1 - γ) * lam ^ 2) +
              Real.exp (-(1 / 8 : ℝ) * (overlayBlockSize K n : ℝ) * γ * lam ^ 2)} := by
  classical
  intro lam
  let μT := addNoiseShiftMeasure M n ρDelta f
  let rH := codeRate H.toStochasticCode
  let ωH := codePower H.toStochasticCode
  let ℓ := overlayBlockSize K n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hM_pos : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hf_bounds : ∀ m i, 0 ≤ f m i ∧ f m i ≤ 1 := fun m i ↦ by
    have hm := hf.range_subset m i
    rw [overlayExtendedLevels_def, Finset.mem_insert] at hm
    rcases hm with h1 | hK
    · rw [h1]; exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨(hf.subset_Ico _ hK).1, (hf.subset_Ico _ hK).2.le⟩
  have hexp_rH : (Fintype.card M : ℝ) * Real.exp (-(n : ℝ) * rH) = 1 := by
    have hrH_eq : (n : ℝ) * rH = Real.log (Fintype.card M : ℝ) := by
      dsimp only [rH]; rw [codeRate_def, mul_div_cancel₀ _ hn_pos.ne']
    rw [neg_mul, Real.exp_neg, hrH_eq, Real.exp_log hM_pos, mul_inv_cancel₀ hM_pos.ne']
  let Bquad : ℝ := ρDelta * (1 + 8 * ((overlayExtendedLevels K).card : ℝ) *
    (rH + 1 + Real.log (K.card : ℝ) / (n : ℝ)))
  let Bcross : ℝ := 2 * Real.sqrt (2 * ωH * ρDelta * (rH + 1))
  let Berr : ℝ := codeErrorProb H.toStochasticCode (ρDec + ρDelta) +
    Real.sqrt ((n : ℝ) / 2 * Real.exp (-(n : ℝ) * rH))
  let GoodQuad : Set (M → Fin n → ℝ) :=
    {t | ∀ m : M, (∑ i : Fin n, ((t m i) ^ 2 + (f m i) ^ 2 * ρDelta)) / (n : ℝ) ≤ Bquad}
  let GoodCross : Set (M → Fin n → ℝ) :=
    {t | ∀ m : M, (∑ i : Fin n, 2 * t m i * H.encoder m i) / (n : ℝ) ≤ Bcross}
  let S_err (m : M) : Set (Fin n → ℝ) := {y | H.decoder y ≠ m}
  have hS_err (m : M) : MeasurableSet (S_err m) :=
    (measurableSet_singleton m).compl.preimage H.measurable_decoder
  let GoodErr : Set (M → Fin n → ℝ) :=
    {t | (∑ m : M, ((addNoiseEncoder H ρDelta f t m) ∗ iidGaussian n ρDec).real (S_err m)) /
      (Fintype.card M : ℝ) ≤ Berr}
  have hGood_sub :
      GoodQuad ∩ GoodCross ∩ GoodErr ⊆
        {t : M → Fin n → ℝ |
          let J := addNoiseCode H ρDec ρDelta δ K f t
          codeRate J = rH ∧
          codePower J ≤ ωH + Bcross + Bquad ∧
          codeErrorProb J ρDec ≤ Berr +
            (K.card : ℝ) * Real.exp (-(1 / 8 : ℝ) * (ℓ : ℝ) * δ ^ 2) ∧
          targetedFalseAuthProb J ρDec ρAdv ≤
            Real.exp (-(1 / 8 : ℝ) * (ℓ : ℝ) * (1 - γ) * lam ^ 2) +
              Real.exp (-(1 / 8 : ℝ) * (ℓ : ℝ) * γ * lam ^ 2)} := by
    rintro t ⟨⟨ht_quad, ht_cross⟩, ht_err⟩
    dsimp only [mem_ofPred_eq]
    exact ⟨addNoiseCode_rate H ρDec ρDelta δ K f t,
      addNoiseCode_power_le H hρDelta.le K f t ht_quad ht_cross,
      (addNoiseCode_errorProb_le H hρDec hρDelta hδ0 hδ1 hf t).trans (add_le_add ht_err le_rfl),
      addNoiseCode_targetedFalseAuthProb_le H hρDec hρDelta hρAdv hδ0 hδ1 hf t⟩
  have hGoodQuad_meas : MeasurableSet GoodQuad := by
    have heq : GoodQuad = ⋂ m : M,
        {t : M → Fin n → ℝ |
          (∑ i : Fin n, ((t m i) ^ 2 + (f m i) ^ 2 * ρDelta)) / (n : ℝ) ≤ Bquad} := by
      ext t; simp only [GoodQuad, mem_ofPred_eq, mem_iInter]
    rw [heq]; refine MeasurableSet.iInter fun m ↦ measurableSet_le ?_ measurable_const
    have hm_meas : Measurable fun t : M → Fin n → ℝ ↦ t m := measurable_pi_apply m
    fun_prop
  have hGoodCross_meas : MeasurableSet GoodCross := by
    have heq : GoodCross = ⋂ m : M,
        {t : M → Fin n → ℝ | (∑ i : Fin n, 2 * t m i * H.encoder m i) / (n : ℝ) ≤ Bcross} := by
      ext t; simp only [GoodCross, mem_ofPred_eq, mem_iInter]
    rw [heq]; refine MeasurableSet.iInter fun m ↦ measurableSet_le ?_ measurable_const
    have hm_meas : Measurable fun t : M → Fin n → ℝ ↦ t m := measurable_pi_apply m
    fun_prop
  have hGoodErr_meas : MeasurableSet GoodErr := by
    refine measurableSet_le ((Finset.measurable_sum Finset.univ fun m _ ↦ ?_).div_const _)
      measurable_const
    have heq :
        (fun t : M → Fin n → ℝ ↦
          ((addNoiseEncoder H ρDelta f t m) ∗ iidGaussian n ρDec).real (S_err m)) =
        fun t ↦ ∫ p : (Fin n → ℝ) × (Fin n → ℝ),
          (S_err m).indicator (fun _ ↦ (1 : ℝ))
            (fun i ↦ H.encoder m i + t m i + p.1 i + p.2 i)
          ∂((heteroGaussian fun i ↦ (f m i) ^ 2 * ρDelta).prod (iidGaussian n ρDec)) := by
      ext t
      rw [addNoiseEncoder_def, addNoiseEncoder_conv_iidGaussian]
      rw [map_measureReal_apply (by fun_prop) (hS_err m),
        ← integral_indicator_one ((hS_err m).preimage (by fun_prop))]
      rfl
    rw [heq]
    exact ((measurable_const.indicator (hS_err m)).comp
      (by fun_prop : Measurable fun u : (M → Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) ↦
        fun i ↦ H.encoder m i + u.1 m i + u.2.1 i + u.2.2 i)).stronglyMeasurable
      |>.integral_prod_right'.measurable
  let Good := GoodQuad ∩ GoodCross ∩ GoodErr
  have hGood_meas : MeasurableSet Good := (hGoodQuad_meas.inter hGoodCross_meas).inter hGoodErr_meas
  have hcompl_bound : μT.real Goodᶜ ≤ (2 + Real.sqrt (2 / Real.pi)) * Real.exp (-(n : ℝ)) := by
    have hcompl_eq : Goodᶜ = (GoodQuadᶜ ∪ GoodCrossᶜ) ∪ GoodErrᶜ := by
      simp only [Good, compl_inter]
    rw [hcompl_eq]
    calc
      μT.real ((GoodQuadᶜ ∪ GoodCrossᶜ) ∪ GoodErrᶜ)
        ≤ μT.real (GoodQuadᶜ ∪ GoodCrossᶜ) + μT.real GoodErrᶜ := measureReal_union_le _ _
      _ ≤ (μT.real GoodQuadᶜ + μT.real GoodCrossᶜ) + μT.real GoodErrᶜ :=
          add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ (Real.exp (-(n : ℝ)) + Real.sqrt (2 / Real.pi) * Real.exp (-(n : ℝ))) +
            Real.exp (-(n : ℝ)) := add_le_add
          (add_le_add (addNoiseModification_badQuad_le hn hρDelta hf hexp_rH)
            (addNoiseModification_badCross_le hn H hρDelta hf_bounds hexp_rH))
          (addNoiseModification_badErr_le hn H hρDec hρDelta hf_bounds hexp_rH)
      _ = (2 + Real.sqrt (2 / Real.pi)) * Real.exp (-(n : ℝ)) := by ring
  have huniv : μT.real Good + μT.real Goodᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hGood_meas.compl, union_compl_self, probReal_univ]
  have hgood_ge : 1 - (2 + Real.sqrt (2 / Real.pi)) * Real.exp (-(n : ℝ)) ≤ μT.real Good := by
    linarith
  exact hgood_ge.trans (measureReal_mono hGood_sub (measure_ne_top _ _))

end Papers.arxiv_2111_06386

end
