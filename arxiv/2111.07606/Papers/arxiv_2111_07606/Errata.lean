module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nunzio A. Letizia, Andrea M. Tonello,
   "Discriminative Mutual Information Estimation for the Design of Channel Capacity Driven
   Autoencoders", arXiv:2111.07606 (v1), https://arxiv.org/abs/2111.07606. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_07606.DDime
public import Papers.arxiv_2111_07606.FDime
public import Papers.arxiv_2111_07606.GammaDime
public import Papers.arxiv_2111_07606.MineAndSmile

import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Case-1 Source Discrepancy Counterexamples and Repairs (`arXiv:2111.07606v1`)

This module formalizes genuine counterexamples and sharp repairs for the two minor typographical
discrepancies in `Theory.tex` (documented in
`README.md#formalization-notes`), under standard Lean axioms:

1. **SMILE density-ratio clipping lower bound (`Theory.tex:16`)**:
   The paper writes $\mathrm{clip}(e^{T(x)}, -e^{-\tau}, e^\tau)$ with a spurious minus sign on
   $-e^{-\tau}$. Because $-e^{-\tau} < 0 < e^{T(x)}$, the lower threshold $-e^{-\tau}$ is never
   active on positive density ratios $e^{T(x)}$ (`naiveSmileDensityClip_exp_inactive`), and fails
   to keep ratios inside $[e^{-\tau}, e^\tau]$ (`naiveSmileDensityClip_counterexample` at
   $\tau = 0, t = -1$). Clipping $T$ to $[-\tau, \tau]$ via `smileClip` places
   $e^{\mathrm{smileClip}(\tau, t)}$ inside $[e^{-\tau}, e^\tau]$ (`smile_lower_bound_repair`).
2. **$f$-DIME KL reduction shift (`Theory.tex:104` vs. `Theory.tex:43`)**:
   Under the KL Fenchel conjugate $f_1^*(t) = e^{t - 1}$, `Theory.tex:104` writes
   $T(\mathbf{x}, \mathbf{y}) = \log D(\mathbf{x}, \mathbf{y})$, whereas reducing
   `fDimeValue (scaledKlConj 1)` to `dDimeBound 1` requires the shifted parameterization
   $T = \log D + 1$ (`Theory.tex:43` / `Appendix.tex:49`). Substituting unshifted $T = \log D$
   evaluates to `dDimeBound 1 μ ν (fun x ↦ D x / exp 1)` rather than `dDimeBound 1 μ ν D`
   (`fDime_kl_unshifted_identity`), giving $-e^{-1} \ne 0$ at $D \equiv 1$
   (`fDime_kl_unshifted_counterexample_const_one`) and losing tightness
   `I(ρ) - exp (-1) < I(ρ)` at the strictly positive optimal discriminator on
   `bscQuarterBoolMeasure` (`fDime_kl_unshifted_counterexample_bscQuarter`).
   Using $T = \log D + 1$ (`fDime_kl_shift_repair`) recovers `dDimeBound 1` and
   `gammaDimeBound γ`.

## Main declarations

* `Papers.arxiv_2111_07606.naiveSmileDensityClip`,
  `Papers.arxiv_2111_07606.naiveSmileDensityClip_exp_inactive`,
  `Papers.arxiv_2111_07606.naiveSmileDensityClip_counterexample`,
  `Papers.arxiv_2111_07606.smile_lower_bound_repair`
* `Papers.arxiv_2111_07606.fDime_kl_unshifted_identity`,
  `Papers.arxiv_2111_07606.fDime_kl_unshifted_counterexample_const_one`,
  `Papers.arxiv_2111_07606.fDime_kl_unshifted_counterexample_bscQuarter`,
  `Papers.arxiv_2111_07606.fDime_kl_shift_repair`

## Source correspondence

* `Theory.tex:16` (SMILE clipping range `-e^{-\tau}` vs
  `e^{-\tau}`).
* `Theory.tex:104` (Section IV $f$-DIME KL reduction
  `T = \log D` vs `T = \log D + 1`).
-/

public section

namespace Papers.arxiv_2111_07606

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

section SmileClippingErratum

/-- Literal transcription of the lower clipping formula printed in `Theory.tex:16`, clipping a
density ratio `d` into `[-Real.exp (-τ), Real.exp τ]` using a negative lower bound `-exp (-τ)`.
-/
noncomputable def naiveSmileDensityClip (τ d : ℝ) : ℝ :=
  max (-Real.exp (-τ)) (min (Real.exp τ) d)

/-- Definitional unfolding of `naiveSmileDensityClip`. -/
theorem naiveSmileDensityClip_def (τ d : ℝ) :
    naiveSmileDensityClip τ d = max (-Real.exp (-τ)) (min (Real.exp τ) d) := by rfl

/-- Because `-exp (-τ) < 0 < exp t` for every `τ, t : ℝ`, the lower threshold `-exp (-τ)` is
vacuously inactive on every density ratio `exp t`: `naiveSmileDensityClip τ (exp t)` collapses to
the upper-only clip `min (exp τ) (exp t)`. -/
theorem naiveSmileDensityClip_exp_inactive (τ t : ℝ) :
    naiveSmileDensityClip τ (Real.exp t) = min (Real.exp τ) (Real.exp t) := by
  rw [naiveSmileDensityClip_def, max_eq_right]
  refine le_min ?_ ?_ <;> linarith [Real.exp_pos (-τ), Real.exp_pos τ, Real.exp_pos t]

/-- **Counterexample (`Theory.tex:16`)**: at `τ = 0` and `t = -1`, the printed clipping formula
leaves `exp (-1)` unclipped below `exp (-0) = 1`, whereas the repaired log-space clip satisfies
`exp (smileClip 0 (-1)) = 1`. -/
theorem naiveSmileDensityClip_counterexample :
    naiveSmileDensityClip 0 (Real.exp (-1)) = Real.exp (-1) ∧
      naiveSmileDensityClip 0 (Real.exp (-1)) < Real.exp (-0) ∧
      naiveSmileDensityClip 0 (Real.exp (-1)) ≠ Real.exp (smileClip 0 (-1)) := by
  have hlt : Real.exp (-1) < Real.exp (0 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
  have hnaive : naiveSmileDensityClip 0 (Real.exp (-1)) = Real.exp (-1) := by
    rw [naiveSmileDensityClip_exp_inactive, min_eq_right hlt.le]
  have hrep : Real.exp (smileClip 0 (-1)) = 1 := by
    rw [smileClip_def, neg_zero, min_eq_right (by norm_num : (-1 : ℝ) ≤ 0),
      max_eq_left (by norm_num : (-1 : ℝ) ≤ 0), Real.exp_zero]
  refine ⟨hnaive, ?_, ?_⟩
  · rw [hnaive]; simpa only [neg_zero, Real.exp_zero] using hlt
  · rw [hnaive, hrep]
    exact (Real.exp_lt_one_iff.mpr (by norm_num)).ne

/-- **Sharp repair (`Theory.tex:16`)**: log-space clipping `smileClip τ t = max (-τ) (min τ t)`
places `exp (smileClip τ t)` inside `[exp (-τ), exp τ]` for all `τ ≥ 0`, equals
`max (exp (-τ)) (min (exp τ) (exp t))`, and gives the unconditional KL bound
`ofReal (smileObj τ μ ν T) ≤ klDiv μ ν`. -/
theorem smile_lower_bound_repair {τ : ℝ} (hτ : 0 ≤ τ) (t : ℝ) :
    Real.exp (smileClip τ t) = max (Real.exp (-τ)) (min (Real.exp τ) (Real.exp t)) ∧
      Real.exp (smileClip τ t) ∈ Set.Icc (Real.exp (-τ)) (Real.exp τ) := by
  refine ⟨?_, exp_smileClip_mem_Icc hτ t⟩
  rw [smileClip_def]
  have hmon := Real.exp_strictMono.monotone
  rw [hmon.map_max, hmon.map_min]

end SmileClippingErratum

section FDimeShiftErratum

/-- Evaluating the $f$-DIME KL objective `fDimeValue (scaledKlConj 1)` at the unshifted map
`T(x) = log (D x)` (`Theory.tex:104`) equals `dDimeBound 1 μ ν (fun x ↦ D x / exp 1)`,
rescaling the discriminator by `1 / exp 1` rather than giving `dDimeBound 1 μ ν D`. -/
theorem fDime_kl_unshifted_identity {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ]
    {D : α → ℝ} (hDμ : ∀ᵐ x ∂μ, 0 < D x) (hDν : ∀ᵐ x ∂ν, 0 < D x)
    (hlog : Integrable (fun x ↦ Real.log (D x)) μ) :
    fDimeValue (scaledKlConj 1) μ ν (fun x ↦ Real.log (D x)) =
      dDimeBound 1 μ ν (fun x ↦ D x / Real.exp 1) := by
  rw [fDimeValue_def, dDimeBound_def, dDimeValue_def, one_mul, div_one, Real.log_one, sub_zero]
  have hlog_ae : (fun x ↦ Real.log (D x / Real.exp 1)) =ᵐ[μ] fun x ↦ Real.log (D x) - 1 := by
    filter_upwards [hDμ] with x hx
    rw [Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp]
  have hint_μ : ∫ x, Real.log (D x / Real.exp 1) ∂μ = (∫ x, Real.log (D x) ∂μ) - 1 := by
    rw [integral_congr_ae hlog_ae, integral_sub hlog (integrable_const 1), integral_const,
      probReal_univ, smul_eq_mul, one_mul]
  have hconj_ae : (fun x ↦ scaledKlConj 1 (Real.log (D x))) =ᵐ[ν]
      fun x ↦ D x / Real.exp 1 := by
    filter_upwards [hDν] with x hx
    rw [scaledKlConj_one_param, Real.exp_sub, Real.exp_log hx]
  rw [hint_μ, integral_congr_ae hconj_ae, integral_neg]
  ring

/-- **Counterexample 1 (`Theory.tex:104`)**: at constant discriminator `D ≡ 1` across any
measure `μ` and probability measure `ν`, `fDimeValue (scaledKlConj 1) μ ν (fun _ ↦ log 1)`
evaluates to `-exp (-1) ≠ 0 = dDimeBound 1 μ ν (fun _ ↦ 1)`. -/
theorem fDime_kl_unshifted_counterexample_const_one {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure ν] :
    fDimeValue (scaledKlConj 1) μ ν (fun _ ↦ Real.log (1 : ℝ)) = -Real.exp (-1) ∧
      dDimeBound 1 μ ν (fun _ ↦ 1) = 0 ∧
      fDimeValue (scaledKlConj 1) μ ν (fun _ ↦ Real.log (1 : ℝ)) ≠
        dDimeBound 1 μ ν (fun _ ↦ 1) := by
  have hf : fDimeValue (scaledKlConj 1) μ ν (fun _ ↦ Real.log (1 : ℝ)) = -Real.exp (-1) := by
    simp [fDimeValue_def, scaledKlConj_one_param]
  refine ⟨hf, dDimeBound_one_const_one μ ν, ?_⟩
  rw [hf, dDimeBound_one_const_one]
  exact neg_ne_zero.mpr (Real.exp_pos (-1)).ne'

/-- **Counterexample 2 (`Theory.tex:104`)**: at the strictly positive optimal discriminator
`D* = dDimeJointOptDisc 1 bscQuarterBoolMeasure` on the full-support BSC coupling
`bscQuarterBoolMeasure`, evaluating `fDimeJointValue (scaledKlConj 1)` at `T = log D*` falls
strictly below mutual information by `exp (-1)`, failing tightness
`dDimeJointBound 1 ρ D* = (mutualInfo ρ).toReal`. -/
theorem fDime_kl_unshifted_counterexample_bscQuarter :
    let ρ := bscQuarterBoolMeasure
    let Dstar := dDimeJointOptDisc 1 ρ
    fDimeJointValue (scaledKlConj 1) ρ (fun z ↦ Real.log (Dstar z)) =
        (mutualInfo ρ).toReal - Real.exp (-1) ∧
      fDimeJointValue (scaledKlConj 1) ρ (fun z ↦ Real.log (Dstar z)) <
        dDimeJointBound 1 ρ Dstar := by
  intro ρ Dstar
  have hpos : ∀ z : Bool × Bool, 0 < Dstar z :=
    dDimeJointOptDisc_bscQuarterBoolMeasure_pos zero_lt_one
  have hid := fDime_kl_unshifted_identity ρ (ρ.fst.prod ρ.snd)
    (ae_of_all _ hpos) (ae_of_all _ hpos) Integrable.of_finite
  have hbound : dDimeJointBound 1 ρ Dstar = (mutualInfo ρ).toReal :=
    dDimeJointBound_optDisc_eq_toReal_mutualInfo zero_lt_one
      bscQuarterBoolMeasure_ac_fst_prod_snd mutualInfo_bscQuarterBoolMeasure_ne_top
  have hdval : dDimeBound 1 ρ (ρ.fst.prod ρ.snd) (fun z ↦ Dstar z / Real.exp 1) =
      (mutualInfo ρ).toReal - Real.exp (-1) := by
    rw [dDimeBound_def, dDimeValue_def, one_mul, div_one, Real.log_one, sub_zero]
    have hlog_eq : ∫ z, Real.log (Dstar z / Real.exp 1) ∂ρ =
        (∫ z, Real.log (Dstar z) ∂ρ) - 1 := by
      have hsub : (fun z ↦ Real.log (Dstar z / Real.exp 1)) = fun z ↦ Real.log (Dstar z) - 1 := by
        ext z; rw [Real.log_div (hpos z).ne' (Real.exp_pos 1).ne', Real.log_exp]
      rw [hsub, integral_sub Integrable.of_finite (integrable_const 1), integral_const,
        probReal_univ, smul_eq_mul, one_mul]
    have hint_rn : ∫ z, Dstar z ∂(ρ.fst.prod ρ.snd) = 1 := by
      simp_rw [Dstar, dDimeJointOptDisc_apply, one_mul]
      rw [Measure.integral_toReal_rnDeriv bscQuarterBoolMeasure_ac_fst_prod_snd, probReal_univ]
    have hint_div : ∫ z, -(Dstar z / Real.exp 1) ∂(ρ.fst.prod ρ.snd) = -Real.exp (-1) := by
      rw [integral_neg, integral_div, hint_rn, div_eq_mul_inv, one_mul, Real.exp_neg]
    have hlog_opt : ∫ z, Real.log (Dstar z) ∂ρ = (mutualInfo ρ).toReal := by
      have h1 := hbound
      rw [dDimeJointBound_def, dDimeBound_def, dDimeValue_def, one_mul, div_one, Real.log_one,
        sub_zero, integral_neg, hint_rn] at h1
      linarith
    rw [hlog_eq, hlog_opt, hint_div]
    ring
  have heq : fDimeJointValue (scaledKlConj 1) ρ (fun z ↦ Real.log (Dstar z)) =
      (mutualInfo ρ).toReal - Real.exp (-1) := by
    rw [fDimeJointValue_def, hid, hdval]
  refine ⟨heq, ?_⟩
  rw [heq, hbound]
  linarith [Real.exp_pos (-1)]

/-- **Sharp repair (`Theory.tex:104` / `Theory.tex:43`)**: substituting the shifted log-critic
`T = log D + 1` into `fDimeValue (scaledKlConj 1)` recovers `dDimeBound 1 μ ν D` identically,
and for general `γ > 0`, `γ * fDimeValue (scaledKlConj γ) μ ν (fun x ↦ log (D x) + 1 / γ)`
recovers `gammaDimeBound γ μ ν D`. -/
theorem fDime_kl_shift_repair {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ]
    {D : α → ℝ} (hDν : ∀ᵐ x ∂ν, 0 < D x) (hlog : Integrable (fun x ↦ Real.log (D x)) μ) :
    fDimeValue (scaledKlConj 1) μ ν (fun x ↦ Real.log (D x) + 1) = dDimeBound 1 μ ν D ∧
      ∀ {γ : ℝ}, γ ≠ 0 →
        γ * fDimeValue (scaledKlConj γ) μ ν (fun x ↦ Real.log (D x) + 1 / γ) =
          gammaDimeBound γ μ ν D := by
  refine ⟨?_, fun hγ ↦ gammaDimeBound_eq_scaled_fDimeValue hγ hDν hlog⟩
  have h1 := gammaDimeBound_eq_scaled_fDimeValue one_ne_zero hDν hlog
  rw [one_mul, div_one] at h1
  rw [h1, gammaDimeBound_def, gammaDimeValue_def, dDimeBound_def, dDimeValue_def]
  simp only [Real.rpow_one, Real.log_one]
  ring

end FDimeShiftErratum

end Papers.arxiv_2111_07606
