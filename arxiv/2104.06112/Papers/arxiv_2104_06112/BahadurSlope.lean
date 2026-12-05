module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuichi Akaoka, Kazuki Okamura, Yoshiki
   Otobe, "Bahadur efficiency of the maximum likelihood estimator and one-step estimator for
   quasi-arithmetic means of the Cauchy distribution", arXiv:2104.06112 (v2),
   https://arxiv.org/abs/2104.06112, DOI: https://doi.org/10.1007/s10463-021-00818-y. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2104_06112.CauchyKL
import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Density

/-!
# Exact Bahadur Slope, Bahadur-Gupta-Zabell Lower Bound, Cauchy Score, and Cramér-Rao Bound

This module establishes the Bahadur slope formulas, large-deviation lower bound for consistent
estimators, score and Fisher-scoring identities, and complex Cramér-Rao inequality for
upper-half-plane Cauchy distributions `cauchyUHP θ` in `arXiv:2104.06112v2` under standard Lean
axioms:

* Exact Bahadur slope formula `bahadurSlope_eq` (and real counterpart `bahadurSlopeReal_eq`),
  quadratic small-radius limit `tendsto_bahadurSlopeReal_div_sq`, and the Bahadur-Gupta-Zabell
  large-deviation lower bound `bahadur_gupta_zabell_lower_bound` for consistent sequences of
  measurable estimators.
* Explicit formula `cauchyScore_eq` for the Cauchy log-likelihood score vector, counterexample
  `cauchyScore_ne_printedCauchyScoreFormula` refuting the sign-flipped intermediate display,
  Fisher-scoring representation `oneStepFrom_eq_fisherScoring`, zero-mean and Fisher covariance
  identities `integral_cauchyScore_eq_zero` and `integral_cauchyScore_mul_eq_fisherMatrix`, and
  the complex Cramér-Rao lower bound `complex_cramer_rao_cauchyUHP`.

## Main declarations

* `Papers.«arxiv-2104.06112».bahadurSlope_eq`
* `Papers.«arxiv-2104.06112».bahadurSlopeReal_eq`
* `Papers.«arxiv-2104.06112».tendsto_bahadurSlopeReal_div_sq`
* `Papers.«arxiv-2104.06112».bahadur_gupta_zabell_lower_bound`
* `Papers.«arxiv-2104.06112».cauchyScore_eq`
* `Papers.«arxiv-2104.06112».cauchyScore_ne_printedCauchyScoreFormula`
* `Papers.«arxiv-2104.06112».oneStepFrom_eq_fisherScoring`
* `Papers.«arxiv-2104.06112».integral_cauchyScore_eq_zero`
* `Papers.«arxiv-2104.06112».integral_cauchyScore_mul_eq_fisherMatrix`
* `Papers.«arxiv-2104.06112».complex_cramer_rao_cauchyUHP`

## Source correspondence

* Section 3 (`2-LDP-GM-revision.tex`, lines 234–249): Bahadur slope Eq. (3.2)
  (`\label{b-formula}`), small-radius quadratic order Eq. (3.3) (`\label{b-order}`), and
  Bahadur-Gupta-Zabell consistent-estimator lower bound (line 247).
* Section 4 (`2-LDP-GM-revision.tex`, lines 329–342, 373–378): Cauchy score `Ψ(x; θ)`, Fisher
  information matrix `I_n(θ)`, Fisher-scoring representation of `Z_n`, and complex Cramér-Rao
  inequality Eq. (4.4) (`\label{CR}`).

## Formalization notes

* Proves `cauchyScore 1 UpperHalfPlane.I ≠ printedCauchyScoreFormula 1 UpperHalfPlane.I`,
  recording the sign flip in the first component of the intermediate display on line 338 of
  `2-LDP-GM-revision.tex`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2104_06112

open MeasureTheory ProbabilityTheory Complex UpperHalfPlane Filter Topology Set
open scoped ENNReal NNReal Real

/-! ### Section 3: Exact Bahadur slope and Bahadur-Gupta-Zabell lower bound -/

/-- Closed-form expression for the exact Bahadur slope `bahadurSlope ε θ` for `ε ≥ 0`, achieved
along the upward imaginary ray `θ' = θ + (ε + δ) i` as `δ → 0⁺`. -/
theorem bahadurSlope_eq (θ : ℍ) {ε : ℝ} (hε : 0 ≤ ε) :
    bahadurSlope ε θ =
      ENNReal.ofReal (Real.log (1 + ε ^ 2 / (4 * θ.im * (θ.im + ε)))) := by
  have him : 0 < θ.im := θ.im_pos
  rw [bahadurSlope_def]
  refine le_antisymm ?_ ?_
  · let g : ℝ → ℝ≥0∞ := fun δ ↦
      ENNReal.ofReal
        (Real.log (1 + (ε + δ) ^ 2 / (4 * θ.im * (θ.im + ε + δ))))
    have hg_tend : Tendsto g (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (Real.log (1 + ε ^ 2 / (4 * θ.im * (θ.im + ε)))))) := by
      have hden0 : 4 * θ.im * (θ.im + ε + 0) ≠ 0 := by positivity
      have harg0 : 1 + (ε + 0) ^ 2 / (4 * θ.im * (θ.im + ε + 0)) ≠ 0 := by positivity
      have hcont : ContinuousAt g 0 := by
        dsimp [g]
        refine ENNReal.continuous_ofReal.continuousAt.comp ?_
        refine ContinuousAt.log ?_ harg0
        refine continuousAt_const.add (ContinuousAt.div ?_ ?_ hden0)
        · exact ((continuousAt_const.add continuousAt_id).pow 2)
        · exact continuousAt_const.mul (continuousAt_const.add continuousAt_id)
      have hg0 : g 0 = ENNReal.ofReal (Real.log (1 + ε ^ 2 / (4 * θ.im * (θ.im + ε)))) := by
        dsimp [g]; ring_nf
      rw [← hg0]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hg_tend ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ_pos : 0 < δ := hδ
    let θ' : ℍ := ⟨(θ : ℂ) + ((ε + δ : ℝ) : ℂ) * Complex.I, by
      simp only [Complex.add_im, UpperHalfPlane.coe_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      linarith⟩
    have hdist : ε < ‖(θ' : ℂ) - (θ : ℂ)‖ := by
      have hsub : (θ' : ℂ) - (θ : ℂ) = ((ε + δ : ℝ) : ℂ) * Complex.I := add_sub_cancel_left _ _
      rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
    have hle := iInf₂_le
      (f := fun (ζ : ℍ) (_ : ε < ‖(ζ : ℂ) - (θ : ℂ)‖) ↦
        InformationTheory.klDiv (cauchyUHP ζ) (cauchyUHP θ)) θ' hdist
    rw [klDiv_cauchyUHP] at hle
    refine hle.trans_eq ?_
    dsimp [g]
    have hsub' : (θ : ℂ) - (θ' : ℂ) = -(((ε + δ : ℝ) : ℂ) * Complex.I) := by
      change (θ : ℂ) - ((θ : ℂ) + ((ε + δ : ℝ) : ℂ) * Complex.I) = _
      ring
    have him' : θ'.im = θ.im + ε + δ := by
      change ((θ : ℂ) + ((ε + δ : ℝ) : ℂ) * Complex.I).im = _
      simp [add_assoc]
    rw [hsub', norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), him']
  · refine le_iInf₂ fun θ' hθ' ↦ ?_
    rw [klDiv_cauchyUHP]
    refine ENNReal.ofReal_le_ofReal (Real.log_le_log (by positivity) ?_)
    refine add_le_add_right ?_ 1
    let r : ℝ := ‖(θ' : ℂ) - (θ : ℂ)‖
    have hr_eq : ‖(θ : ℂ) - (θ' : ℂ)‖ = r := norm_sub_rev _ _
    rw [hr_eq]
    have hr_pos : 0 < r := hε.trans_lt hθ'
    have him_le : θ'.im ≤ θ.im + r := by
      have h1 : θ'.im - θ.im = ((θ' : ℂ) - (θ : ℂ)).im := by simp
      have h2 : ((θ' : ℂ) - (θ : ℂ)).im ≤ r :=
        (le_abs_self _).trans (Complex.abs_im_le_norm _)
      linarith only [h1, h2]
    have hstep1 : ε ^ 2 / (4 * θ.im * (θ.im + ε)) ≤ r ^ 2 / (4 * θ.im * (θ.im + r)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), ← sub_nonneg]
      have hfac : r ^ 2 * (4 * θ.im * (θ.im + ε)) - ε ^ 2 * (4 * θ.im * (θ.im + r)) =
          4 * θ.im * (r - ε) * ((r + ε) * θ.im + r * ε) := by ring
      rw [hfac]
      exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hθ'.le)) (by positivity)
    have hstep2 : r ^ 2 / (4 * θ.im * (θ.im + r)) ≤ r ^ 2 / (4 * θ.im * θ'.im) := by
      refine div_le_div_of_nonneg_left (sq_nonneg r) (by positivity) ?_
      exact mul_le_mul_of_nonneg_left him_le (by positivity)
    exact hstep1.trans hstep2

/-- Real-valued Bahadur slope formula `bahadurSlopeReal ε θ` for `ε ≥ 0`. -/
theorem bahadurSlopeReal_eq (θ : ℍ) {ε : ℝ} (hε : 0 ≤ ε) :
    bahadurSlopeReal ε θ =
      Real.log (1 + ε ^ 2 / (4 * θ.im * (θ.im + ε))) := by
  have him : 0 < θ.im := θ.im_pos
  rw [bahadurSlopeReal_def, bahadurSlope_eq θ hε,
    ENNReal.toReal_ofReal (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))]

/-- Small-radius quadratic asymptotics `bahadurSlopeReal ε θ / ε² → 1 / (4 Im(θ)²)` as
`ε → 0⁺`. -/
theorem tendsto_bahadurSlopeReal_div_sq (θ : ℍ) :
    Tendsto (fun ε : ℝ ↦ bahadurSlopeReal ε θ / ε ^ 2)
      (𝓝[>] 0) (𝓝 (1 / (4 * θ.im ^ 2))) := by
  have him : 0 < θ.im := θ.im_pos
  let u : ℝ → ℝ := fun ε ↦ ε ^ 2 / (4 * θ.im * (θ.im + ε))
  have hlog_deriv : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
  have hslope : Tendsto (fun t : ℝ ↦ (Real.log (1 + t) - Real.log 1) / t) (𝓝[≠] 0) (𝓝 1) := by
    simpa [div_eq_inv_mul] using hlog_deriv.tendsto_slope_zero
  have hu_tend0 : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt u 0 := by
      dsimp [u]
      refine ContinuousAt.div (continuousAt_id.pow 2)
        (continuousAt_const.mul (continuousAt_const.add continuousAt_id)) (by positivity)
    have hu0 : u 0 = 0 := by simp [u]
    conv_rhs => rw [← hu0]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hu_nhdsNe : Tendsto u (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tend0 ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : 0 < ε := hε
    dsimp [u]
    exact ne_of_gt (by positivity)
  have hfac1 : Tendsto (fun ε : ℝ ↦ (Real.log (1 + u ε) - Real.log 1) / u ε)
      (𝓝[>] 0) (𝓝 1) := hslope.comp hu_nhdsNe
  have hfac2 : Tendsto (fun ε : ℝ ↦ 1 / (4 * θ.im * (θ.im + ε)))
      (𝓝[>] 0) (𝓝 (1 / (4 * θ.im ^ 2))) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ 1 / (4 * θ.im * (θ.im + ε))) 0 :=
      continuousAt_const.div
        (continuousAt_const.mul (continuousAt_const.add continuousAt_id)) (by positivity)
    have hval : (1 : ℝ) / (4 * θ.im * (θ.im + 0)) = 1 / (4 * θ.im ^ 2) := by ring
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun ε : ℝ ↦
      ((Real.log (1 + u ε) - Real.log 1) / u ε) * (1 / (4 * θ.im * (θ.im + ε))))
      (𝓝[>] 0) (𝓝 (1 / (4 * θ.im ^ 2))) := by
    simpa using hfac1.mul hfac2
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε_pos : 0 < ε := hε
  rw [bahadurSlopeReal_eq θ hε_pos.le, Real.log_one, sub_zero]
  dsimp [u]
  have hden : 4 * θ.im * (θ.im + ε) ≠ 0 := by positivity
  field_simp [hε_pos.ne', hden]

private theorem neg_one_le_mul_log {t : ℝ} (ht : 0 ≤ t) : -1 ≤ t * Real.log t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)
    rw [Real.log_inv] at h
    have hmul := mul_le_mul_of_nonneg_left h ht_pos.le
    have hinv : t * (t⁻¹ - 1) = 1 - t := by field_simp [ht_pos.ne']
    nlinarith only [hmul, hinv, ht_pos]

private theorem bgz_alt_lower_bound
    {T : (n : ℕ) → (Fin n → ℝ) → ℂ} (hT_meas : ∀ n, Measurable (T n))
    (hcons : ∀ θ' : ℍ, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ ↦
        (Measure.pi fun _ : Fin n ↦ cauchyUHP θ').real {x | δ < ‖T n x - (θ' : ℂ)‖})
        atTop (𝓝 0))
    (θ θ' : ℍ) {ε : ℝ} (hθ' : ε < ‖(θ' : ℂ) - (θ : ℂ)‖) :
    ((-Real.log (1 + ‖(θ : ℂ) - (θ' : ℂ)‖ ^ 2 / (4 * θ.im * θ'.im)) : ℝ) : EReal) ≤
      liminf (fun n : ℕ ↦
        (((n : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log ((Measure.pi fun _ : Fin n ↦ cauchyUHP θ)
            {x | ε < ‖T n x - (θ : ℂ)‖})) atTop := by
  let K : ℝ := Real.log (1 + ‖(θ : ℂ) - (θ' : ℂ)‖ ^ 2 / (4 * θ.im * θ'.im))
  have hK_nn : 0 ≤ K := by
    dsimp [K]
    have him1 : 0 < θ.im := θ.im_pos
    have him2 : 0 < θ'.im := θ'.im_pos
    exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  let P' : (n : ℕ) → Measure (Fin n → ℝ) := fun n ↦ Measure.pi fun _ : Fin n ↦ cauchyUHP θ'
  let P : (n : ℕ) → Measure (Fin n → ℝ) := fun n ↦ Measure.pi fun _ : Fin n ↦ cauchyUHP θ
  let A : (n : ℕ) → Set (Fin n → ℝ) := fun n ↦ {x | ε < ‖T n x - (θ : ℂ)‖}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦
    measurableSet_lt measurable_const (((hT_meas n).sub measurable_const).norm)
  let p : ℕ → ℝ := fun n ↦ (P' n).real (A n)
  let q : ℕ → ℝ := fun n ↦ (P n).real (A n)
  let δ : ℝ := (‖(θ' : ℂ) - (θ : ℂ)‖ - ε) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith only [hθ']
  have hp_tend : Tendsto p atTop (𝓝 1) := by
    let B : (n : ℕ) → Set (Fin n → ℝ) := fun n ↦ {x | δ < ‖T n x - (θ' : ℂ)‖}
    have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦
      measurableSet_lt measurable_const (((hT_meas n).sub measurable_const).norm)
    have hsub : ∀ n, (B n)ᶜ ⊆ A n := by
      intro n x hx
      simp only [B, mem_compl_iff, mem_ofPred_eq, not_lt] at hx
      simp only [A, mem_ofPred_eq]
      have htri : ‖(θ' : ℂ) - (θ : ℂ)‖ ≤ ‖T n x - (θ' : ℂ)‖ + ‖T n x - (θ : ℂ)‖ := by
        have h := norm_sub_le ((θ' : ℂ) - T n x) ((θ : ℂ) - T n x)
        rw [sub_sub_sub_cancel_right, norm_sub_rev (θ' : ℂ) (T n x),
          norm_sub_rev (θ : ℂ) (T n x)] at h
        exact h
      linarith only [hx, htri, show ‖(θ' : ℂ) - (θ : ℂ)‖ - δ = (‖(θ' : ℂ) - (θ : ℂ)‖ + ε) / 2 by
        dsimp [δ]; ring, hθ']
    have hlow : ∀ n, 1 - (P' n).real (B n) ≤ p n := by
      intro n
      have hcompl : (P' n).real (B n)ᶜ = 1 - (P' n).real (B n) := by
        rw [probReal_compl_eq_one_sub (hB_meas n)]
      rw [← hcompl]
      exact measureReal_mono (hsub n) (measure_ne_top _ _)
    have hup : ∀ n, p n ≤ 1 := fun n ↦ by dsimp [p]; simp
    have h1 : Tendsto (fun n ↦ 1 - (P' n).real (B n)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hcons θ' δ hδ_pos)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds hlow hup
  let u : ℕ → ℝ := fun n ↦ -K / p n - 2 / ((n : ℝ) * p n)
  have hu_tend : Tendsto u atTop (𝓝 (-K)) := by
    have hp_inv : Tendsto (fun n ↦ (p n)⁻¹) atTop (𝓝 1) := by
      simpa using hp_tend.inv₀ one_ne_zero
    have hn_inv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have ht1 : Tendsto (fun n ↦ -K / p n) atTop (𝓝 (-K)) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hp_inv
    have ht2 : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) * p n)) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ 2 / ((n : ℝ) * p n)) =
          fun n : ℕ ↦ 2 * (n : ℝ)⁻¹ * (p n)⁻¹ := funext fun n ↦ by ring
      rw [heq]
      simpa using (tendsto_const_nhds.mul hn_inv).mul hp_inv
    simpa [u] using ht1.sub ht2
  have hev_p : ∀ᶠ n in atTop, 1 / 2 ≤ p n :=
    hp_tend.eventually (Ici_mem_nhds (by norm_num))
  have hev_le : ∀ᶠ n : ℕ in atTop,
      ((u n : ℝ) : EReal) ≤
        (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P n (A n)) := by
    filter_upwards [hev_p, eventually_ge_atTop 1] with n hpn hn1
    have hp_pos : 0 < p n := by linarith only [hpn]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hp_le1 : p n ≤ 1 := by dsimp [p]; simp
    have hq_nn : 0 ≤ q n := measureReal_nonneg
    have hq_le1 : q n ≤ 1 := by dsimp [q]; simp
    let pu : unitInterval := ⟨p n, measureReal_nonneg, hp_le1⟩
    let qu : unitInterval := ⟨q n, hq_nn, hq_le1⟩
    have hbkl : InformationTheory.binaryKL pu qu ≤ ENNReal.ofReal ((n : ℝ) * K) := by
      have h1 := InformationTheory.binaryKL_measureReal_le_klDiv (P' n) (P n) (hA_meas n)
      have h2 : InformationTheory.klDiv (P' n) (P n) = ENNReal.ofReal ((n : ℝ) * K) := by
        dsimp [P', P]
        rw [InformationTheory.klDiv_pi_const, Fintype.card_fin, klDiv_cauchyUHP θ' θ,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
      exact h1.trans_eq h2
    have hq_pos : 0 < q n := by
      rcases hq_nn.eq_or_lt with hq0 | hq_pos
      · exfalso
        have hqu0 : qu = 0 := Subtype.ext hq0.symm
        have hpu_ne : pu ≠ 0 := fun h0 ↦ hp_pos.ne' (congrArg Subtype.val h0)
        rw [hqu0, InformationTheory.binaryKL_zero_right] at hbkl
        simp only [hpu_ne, ↓reduceIte, top_le_iff] at hbkl
        exact ENNReal.ofReal_ne_top hbkl
      · exact hq_pos
    have hineq : -2 - p n * Real.log (q n) ≤ (n : ℝ) * K := by
      rcases hq_le1.eq_or_lt with hq1 | hq_lt1
      · rw [hq1, Real.log_one, mul_zero, sub_zero]
        have hnn : 0 ≤ (n : ℝ) * K := mul_nonneg hn_pos.le hK_nn
        linarith only [hnn]
      · rw [InformationTheory.binaryKL_of_pos_of_lt_one pu hq_pos hq_lt1] at hbkl
        have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hn_pos.le hK_nn)).mp hbkl
        change p n * Real.log (p n / q n) + (1 - p n) * Real.log ((1 - p n) / (1 - q n)) ≤
          (n : ℝ) * K at hreal
        have ht1 : -1 - p n * Real.log (q n) ≤ p n * Real.log (p n / q n) := by
          rw [Real.log_div hp_pos.ne' hq_pos.ne', mul_sub]
          linarith only [neg_one_le_mul_log hp_pos.le]
        have ht2 : -1 ≤ (1 - p n) * Real.log ((1 - p n) / (1 - q n)) := by
          rcases hp_le1.eq_or_lt with hp1 | hp_lt1
          · rw [hp1, sub_self, zero_mul]; norm_num
          · have h1p : 0 < 1 - p n := sub_pos.mpr hp_lt1
            have h1q : 0 < 1 - q n := sub_pos.mpr hq_lt1
            rw [Real.log_div h1p.ne' h1q.ne', mul_sub]
            have hlog_neg : Real.log (1 - q n) ≤ 0 :=
              Real.log_nonpos h1q.le (by linarith only [hq_pos])
            have hprod_nonpos : (1 - p n) * Real.log (1 - q n) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos h1p.le hlog_neg
            linarith only [neg_one_le_mul_log h1p.le, hprod_nonpos]
        linarith only [hreal, ht1, ht2]
    have hu_le : u n ≤ (n : ℝ)⁻¹ * Real.log (q n) := by
      dsimp [u]
      have hnp : 0 < (n : ℝ) * p n := mul_pos hn_pos hp_pos
      have hdiv : (-K * (n : ℝ) - 2) / ((n : ℝ) * p n) ≤ Real.log (q n) / (n : ℝ) := by
        rw [div_le_div_iff₀ hnp hn_pos]
        nlinarith only [hineq, hn_pos]
      have hlhs : (-K * (n : ℝ) - 2) / ((n : ℝ) * p n) = -K / p n - 2 / ((n : ℝ) * p n) := by
        field_simp [hn_pos.ne', hp_pos.ne']
      rw [← hlhs, inv_mul_eq_div]
      exact hdiv
    have hlog_eq : ENNReal.log (P n (A n)) = (Real.log (q n) : EReal) :=
      ENNReal.log_pos_real' hq_pos
    rw [hlog_eq, ← EReal.coe_mul]
    exact EReal.coe_le_coe_iff.mpr hu_le
  have hu_ereal : Tendsto (fun n ↦ ((u n : ℝ) : EReal)) atTop (𝓝 ((-K : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr hu_tend
  rw [← hu_ereal.liminf_eq]
  exact liminf_le_liminf hev_le

/-- Bahadur-Gupta-Zabell large-deviation lower bound: for any sequence of measurable estimators
`T n : (Fin n → ℝ) → ℂ` consistent under every `cauchyUHP θ'`, the asymptotic exponential decay
rate of `P_θ^⊗n(|T_n - θ| > ε)` is bounded below by `-bahadurSlope ε θ`. -/
theorem bahadur_gupta_zabell_lower_bound
    {T : (n : ℕ) → (Fin n → ℝ) → ℂ} (hT_meas : ∀ n, Measurable (T n))
    (hcons : ∀ θ' : ℍ, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ ↦
        (Measure.pi fun _ : Fin n ↦ cauchyUHP θ').real {x | δ < ‖T n x - (θ' : ℂ)‖})
        atTop (𝓝 0))
    (θ : ℍ) {ε : ℝ} (hε : 0 < ε) :
    -(bahadurSlope ε θ : EReal) ≤
      liminf (fun n : ℕ ↦
        (((n : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log ((Measure.pi fun _ : Fin n ↦ cauchyUHP θ)
            {x | ε < ‖T n x - (θ : ℂ)‖})) atTop := by
  have him : 0 < θ.im := θ.im_pos
  let b : ℝ := Real.log (1 + ε ^ 2 / (4 * θ.im * (θ.im + ε)))
  have hb_nn : 0 ≤ b := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hb_coe : -(bahadurSlope ε θ : EReal) = ((-b : ℝ) : EReal) := by
    rw [bahadurSlope_eq θ hε.le, EReal.coe_ennreal_ofReal]
    change -((max b 0 : ℝ) : EReal) = ((-b : ℝ) : EReal)
    rw [max_eq_left hb_nn, ← EReal.coe_neg]
  rw [hb_coe]
  let g : ℝ → EReal := fun η ↦
    ((-Real.log (1 + (ε + η) ^ 2 / (4 * θ.im * (θ.im + ε + η))) : ℝ) : EReal)
  have hg_tend : Tendsto g (𝓝[>] 0) (𝓝 ((-b : ℝ) : EReal)) := by
    refine EReal.tendsto_coe.mpr ?_
    have hcont : ContinuousAt
        (fun η : ℝ ↦ -Real.log (1 + (ε + η) ^ 2 / (4 * θ.im * (θ.im + ε + η)))) 0 := by
      refine ContinuousAt.neg (ContinuousAt.log ?_ (by positivity))
      refine continuousAt_const.add (ContinuousAt.div ?_ ?_ (by positivity))
      · exact (continuousAt_const.add continuousAt_id).pow 2
      · exact continuousAt_const.mul (continuousAt_const.add continuousAt_id)
    have hval : -Real.log (1 + (ε + 0) ^ 2 / (4 * θ.im * (θ.im + ε + 0))) = -b := by
      dsimp [b]; ring_nf
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hg_tend ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hη_pos : 0 < η := hη
  let θ' : ℍ := ⟨(θ : ℂ) + ((ε + η : ℝ) : ℂ) * Complex.I, by
    simp only [Complex.add_im, UpperHalfPlane.coe_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    linarith⟩
  have hdist : ε < ‖(θ' : ℂ) - (θ : ℂ)‖ := by
    have hsub : (θ' : ℂ) - (θ : ℂ) = ((ε + η : ℝ) : ℂ) * Complex.I := add_sub_cancel_left _ _
    rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    linarith
  have hbgz := bgz_alt_lower_bound hT_meas hcons θ θ' hdist
  have hg_eq : g η =
      ((-Real.log (1 + ‖(θ : ℂ) - (θ' : ℂ)‖ ^ 2 / (4 * θ.im * θ'.im)) : ℝ) : EReal) := by
    dsimp [g]
    have hsub' : (θ : ℂ) - (θ' : ℂ) = -(((ε + η : ℝ) : ℂ) * Complex.I) := by
      change (θ : ℂ) - ((θ : ℂ) + ((ε + η : ℝ) : ℂ) * Complex.I) = _; ring
    have him' : θ'.im = θ.im + ε + η := by
      change ((θ : ℂ) + ((ε + η : ℝ) : ℂ) * Complex.I).im = _; simp [add_assoc]
    rw [hsub', norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), him']
  rwa [← hg_eq] at hbgz

/-! ### Section 4: Cauchy score, Erratum 2a, Fisher scoring, and complex Cramér-Rao -/

private theorem hasDerivAt_log_cauchyPDF_loc (x : ℝ) (σ : ℝ) (hσ : 0 < σ) (μ : ℝ) :
    HasDerivAt (fun m : ℝ ↦ Real.log (Real.pi⁻¹ * σ * ((x - m) ^ 2 + σ ^ 2)⁻¹))
      (2 * (x - μ) / ((x - μ) ^ 2 + σ ^ 2)) μ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hq_pos : 0 < (x - μ) ^ 2 + σ ^ 2 := by positivity
  have hq : HasDerivAt (fun m : ℝ ↦ (x - m) ^ 2 + σ ^ 2) (-2 * (x - μ)) μ := by
    have h1 : HasDerivAt (fun m : ℝ ↦ x - m) (0 - 1) μ :=
      (hasDerivAt_const μ x).fun_sub (hasDerivAt_id μ)
    exact ((h1.fun_pow 2).add_const (σ ^ 2)).congr_deriv (by simp)
  have hp : HasDerivAt (fun m : ℝ ↦ Real.pi⁻¹ * σ * ((x - m) ^ 2 + σ ^ 2)⁻¹)
      (Real.pi⁻¹ * σ * (-(-2 * (x - μ)) / ((x - μ) ^ 2 + σ ^ 2) ^ 2)) μ :=
    (hq.fun_inv hq_pos.ne').const_mul (Real.pi⁻¹ * σ)
  have hp_pos : Real.pi⁻¹ * σ * ((x - μ) ^ 2 + σ ^ 2)⁻¹ ≠ 0 := by positivity
  refine (hp.log hp_pos).congr_deriv ?_
  field_simp [hpi.ne', hσ.ne', hq_pos.ne']

private theorem hasDerivAt_log_cauchyPDF_scale (x μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt (fun s : ℝ ↦ Real.log (Real.pi⁻¹ * s * ((x - μ) ^ 2 + s ^ 2)⁻¹))
      (((x - μ) ^ 2 - σ ^ 2) / (σ * ((x - μ) ^ 2 + σ ^ 2))) σ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hq_pos : 0 < (x - μ) ^ 2 + σ ^ 2 := by positivity
  have hnum : HasDerivAt (fun s : ℝ ↦ Real.pi⁻¹ * s) Real.pi⁻¹ σ := by
    simpa using (hasDerivAt_id σ).const_mul Real.pi⁻¹
  have hq : HasDerivAt (fun s : ℝ ↦ (x - μ) ^ 2 + s ^ 2) (2 * σ) σ :=
    (((hasDerivAt_id σ).fun_pow 2).const_add ((x - μ) ^ 2)).congr_deriv (by simp)
  have hp := hnum.fun_mul (hq.fun_inv hq_pos.ne')
  have hp_pos : Real.pi⁻¹ * σ * ((x - μ) ^ 2 + σ ^ 2)⁻¹ ≠ 0 := by positivity
  refine (hp.log hp_pos).congr_deriv ?_
  field_simp [hpi.ne', hσ.ne', hq_pos.ne']
  ring

/-- Closed-form expression for the Cauchy score vector `cauchyScore x θ` in terms of the real
and imaginary parts of `cayleyKernel`. -/
theorem cauchyScore_eq (x : ℝ) (θ : ℍ) :
    cauchyScore x θ =
      WithLp.toLp 2 ![-cayleyKernelIm x θ / θ.im, cayleyKernelRe x θ / θ.im] := by
  have him : 0 < θ.im := θ.im_pos
  have hq_pos : 0 < (x - θ.re) ^ 2 + θ.im ^ 2 := by positivity
  rw [cauchyScore_apply]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    have hfun : (fun μ : ℝ ↦ Real.log (ProbabilityTheory.cauchyPDFReal μ (cauchyScale θ) x)) =
        fun μ : ℝ ↦ Real.log (Real.pi⁻¹ * θ.im * ((x - μ) ^ 2 + θ.im ^ 2)⁻¹) := by
      ext μ
      rw [ProbabilityTheory.cauchyPDFReal_def, coe_cauchyScale]
    rw [hfun, (hasDerivAt_log_cauchyPDF_loc x θ.im him θ.re).deriv, cayleyKernelIm_eq]
    field_simp [him.ne', hq_pos.ne']
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [(hasDerivAt_log_cauchyPDF_scale x θ.re him).deriv, cayleyKernelRe_eq]
    field_simp [him.ne', hq_pos.ne']

/-- Counterexample refuting `printedCauchyScoreFormula`: at `x = 1` and `θ = I`, the true score
has first component `1`, whereas the printed intermediate display gives `-1`. -/
theorem cauchyScore_ne_printedCauchyScoreFormula :
    cauchyScore 1 UpperHalfPlane.I ≠ printedCauchyScoreFormula 1 UpperHalfPlane.I := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  rw [cauchyScore_eq, printedCauchyScoreFormula_apply] at h0
  simp only [Fin.isValue, Matrix.cons_val_zero, cayleyKernelIm_eq,
    UpperHalfPlane.I_re, UpperHalfPlane.I_im] at h0
  norm_num at h0

/-- Fisher-scoring representation of the deterministic one-step map `oneStepFrom x (y : ℂ)` for
any `y ∈ ℍ` and sample size `n ≥ 1`. -/
theorem oneStepFrom_eq_fisherScoring {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (y : ℍ) :
    oneStepFrom x (y : ℂ) =
      (y : ℂ) +
        complexEquivEuclidean.symm
          ((cauchyFisherMatrix n y)⁻¹.toEuclideanLin (∑ j : Fin n, cauchyScore (x j) y)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hy_ne : y.im ≠ 0 := y.im_pos.ne'
  let c : ℝ := (n : ℝ) / (2 * y.im ^ 2)
  have hc_ne : c ≠ 0 := div_ne_zero hn_ne (mul_ne_zero two_ne_zero (pow_ne_zero 2 hy_ne))
  have hinv : (cauchyFisherMatrix n y)⁻¹ = c⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [cauchyFisherMatrix_def]
    change (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (c⁻¹ • 1) = 1
    rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hc_ne, one_smul]
  have hlin : (cauchyFisherMatrix n y)⁻¹.toEuclideanLin (∑ j : Fin n, cauchyScore (x j) y) =
      c⁻¹ • ∑ j : Fin n, cauchyScore (x j) y := by
    rw [hinv, map_smul, LinearMap.smul_apply]
    congr 1
    ext i
    simp [Matrix.toEuclideanLin]
  have hsum_lp : ∀ i : Fin 2,
      (∑ j : Fin n, cauchyScore (x j) y) i = ∑ j : Fin n, cauchyScore (x j) y i :=
    fun i ↦ by simp
  have hs0 : ∀ j : Fin n, cauchyScore (x j) y 0 = -(cayleyKernel (x j : ℂ) y).im / y.im := by
    intro j; rw [cauchyScore_eq]; simp [cayleyKernelIm_apply]
  have hs1 : ∀ j : Fin n, cauchyScore (x j) y 1 = (cayleyKernel (x j : ℂ) y).re / y.im := by
    intro j; rw [cauchyScore_eq]; simp [cayleyKernelRe_apply]
  rw [hlin, oneStepFrom_apply, complexEquivEuclidean_symm_apply]
  congr 1
  simp only [rawCayley_coe, PiLp.smul_apply, smul_eq_mul, hsum_lp, Finset.mul_sum,
    Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hs0 j, hs1 j]
  dsimp [c]
  have hcoef : 2 * (y.im : ℂ) * Complex.I / (n : ℂ) =
      ((2 * y.im / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hcoef]
  apply Complex.ext <;> (simp; field_simp [hn_ne, hy_ne]; simp [sq]; ring)

/-- The Cauchy score vector `cauchyScore x θ` has zero expectation under `cauchyUHP θ`. -/
theorem integral_cauchyScore_eq_zero (θ : ℍ) (i : Fin 2) :
    ∫ x : ℝ, cauchyScore x θ i ∂cauchyUHP θ = 0 := by
  have hint : Integrable (fun x : ℝ ↦ cayleyKernel (x : ℂ) θ) (cauchyUHP θ) :=
    Integrable.of_bound (continuous_cayleyKernel_ofReal θ).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by simp [norm_cayleyKernel_ofReal])
  have h0 : ∫ x : ℝ, cayleyKernel (x : ℂ) θ ∂cauchyUHP θ = 0 := by
    simpa using integral_cayleyKernel_pow_self_eq_zero θ le_rfl
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · have hfun : (fun x : ℝ ↦ cauchyScore x θ 0) =
        fun x : ℝ ↦ -(cayleyKernel (x : ℂ) θ).im / θ.im := by
      ext x; rw [cauchyScore_eq]; simp [cayleyKernelIm_apply]
    rw [hfun]
    simp_rw [neg_div]
    rw [integral_neg, integral_div]
    have him : ∫ x : ℝ, (cayleyKernel (x : ℂ) θ).im ∂cauchyUHP θ = 0 := by
      simpa [h0] using Complex.imCLM.integral_comp_comm hint
    simp [him]
  · have hfun : (fun x : ℝ ↦ cauchyScore x θ 1) =
        fun x : ℝ ↦ (cayleyKernel (x : ℂ) θ).re / θ.im := by
      ext x; rw [cauchyScore_eq]; simp [cayleyKernelRe_apply]
    rw [hfun, integral_div]
    have hre : ∫ x : ℝ, (cayleyKernel (x : ℂ) θ).re ∂cauchyUHP θ = 0 := by
      simpa [h0] using Complex.reCLM.integral_comp_comm hint
    simp [hre]

/-- Single-sample Fisher information covariance identity: the outer product of `cauchyScore x θ`
under `cauchyUHP θ` equals `cauchyFisherMatrix 1 θ`. -/
theorem integral_cauchyScore_mul_eq_fisherMatrix (θ : ℍ) (i j : Fin 2) :
    ∫ x : ℝ, cauchyScore x θ i * cauchyScore x θ j ∂cauchyUHP θ =
      cauchyFisherMatrix 1 θ i j := by
  let h₁ : ℝ → ℝ := fun x ↦ (cayleyKernel (x : ℂ) θ).re
  let h₂ : ℝ → ℝ := fun x ↦ (cayleyKernel (x : ℂ) θ).im
  have hc_cont : Continuous (fun x : ℝ ↦ cayleyKernel (x : ℂ) θ) :=
    continuous_cayleyKernel_ofReal θ
  have hh1_cont : Continuous h₁ := Complex.continuous_re.comp hc_cont
  have hh2_cont : Continuous h₂ := Complex.continuous_im.comp hc_cont
  have hint_sq1 : Integrable (fun x : ℝ ↦ h₁ x ^ 2) (cauchyUHP θ) :=
    Integrable.of_bound (hh1_cont.pow 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one]
        dsimp [h₁]; rw [← cayleyKernelRe_apply]
        exact abs_cayleyKernelRe_le_one x θ)
  have hint_sq2 : Integrable (fun x : ℝ ↦ h₂ x ^ 2) (cauchyUHP θ) :=
    Integrable.of_bound (hh2_cont.pow 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one]
        dsimp [h₂]; rw [← cayleyKernelIm_apply]
        exact abs_cayleyKernelIm_le_one x θ)
  have hint_c2 : Integrable (fun x : ℝ ↦ cayleyKernel (x : ℂ) θ ^ 2) (cauchyUHP θ) :=
    Integrable.of_bound (hc_cont.pow 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by simp [norm_cayleyKernel_ofReal])
  have hc2_zero : ∫ x : ℝ, cayleyKernel (x : ℂ) θ ^ 2 ∂cauchyUHP θ = 0 :=
    integral_cayleyKernel_pow_self_eq_zero θ (by omega)
  have hsum_one : ∫ x : ℝ, h₁ x ^ 2 ∂cauchyUHP θ + ∫ x : ℝ, h₂ x ^ 2 ∂cauchyUHP θ = 1 := by
    rw [← integral_add hint_sq1 hint_sq2]
    have hpt : (fun x : ℝ ↦ h₁ x ^ 2 + h₂ x ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext x
      have hn := norm_cayleyKernel_ofReal x θ
      have hns : Complex.normSq (cayleyKernel (x : ℂ) θ) = 1 := by
        rw [← Complex.sq_norm, hn, one_pow]
      rw [Complex.normSq_apply] at hns
      dsimp [h₁, h₂]
      linarith only [hns, show h₁ x ^ 2 = h₁ x * h₁ x by ring,
        show h₂ x ^ 2 = h₂ x * h₂ x by ring]
    rw [hpt, integral_const, probReal_univ, one_smul]
  have hdiff_zero : ∫ x : ℝ, h₁ x ^ 2 ∂cauchyUHP θ - ∫ x : ℝ, h₂ x ^ 2 ∂cauchyUHP θ = 0 := by
    rw [← integral_sub hint_sq1 hint_sq2]
    have hre : ∫ x : ℝ, (cayleyKernel (x : ℂ) θ ^ 2).re ∂cauchyUHP θ = 0 := by
      simpa [hc2_zero] using Complex.reCLM.integral_comp_comm hint_c2
    have hpt : (fun x : ℝ ↦ h₁ x ^ 2 - h₂ x ^ 2) =
        fun x : ℝ ↦ (cayleyKernel (x : ℂ) θ ^ 2).re := by
      ext x; dsimp [h₁, h₂]; simp [sq]
    rwa [hpt]
  have hprod_zero : ∫ x : ℝ, h₁ x * h₂ x ∂cauchyUHP θ = 0 := by
    have him : ∫ x : ℝ, (cayleyKernel (x : ℂ) θ ^ 2).im ∂cauchyUHP θ = 0 := by
      simpa [hc2_zero] using Complex.imCLM.integral_comp_comm hint_c2
    have hpt : (fun x : ℝ ↦ (cayleyKernel (x : ℂ) θ ^ 2).im) =
        fun x : ℝ ↦ 2 * (h₁ x * h₂ x) := by
      ext x; dsimp [h₁, h₂]; simp [sq]; ring
    rw [hpt, integral_const_mul] at him
    linarith only [him]
  have hh1_val : ∫ x : ℝ, h₁ x ^ 2 ∂cauchyUHP θ = 1 / 2 := by
    linarith only [hsum_one, hdiff_zero]
  have hh2_val : ∫ x : ℝ, h₂ x ^ 2 ∂cauchyUHP θ = 1 / 2 := by
    linarith only [hsum_one, hdiff_zero]
  have hs0 : ∀ x : ℝ, cauchyScore x θ 0 = -h₂ x / θ.im := by
    intro x; rw [cauchyScore_eq]; simp [h₂, cayleyKernelIm_apply]
  have hs1 : ∀ x : ℝ, cauchyScore x θ 1 = h₁ x / θ.im := by
    intro x; rw [cauchyScore_eq]; simp [h₁, cayleyKernelRe_apply]
  rw [cauchyFisherMatrix_def, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Nat.cast_one]
  fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · simp_rw [hs0]
    have hpt : (fun x : ℝ ↦ (-h₂ x / θ.im) * (-h₂ x / θ.im)) =
        fun x : ℝ ↦ h₂ x ^ 2 / θ.im ^ 2 := by ext x; ring
    rw [hpt, integral_div, hh2_val]
    simp only [↓reduceIte, mul_one]
    ring
  · simp_rw [hs0, hs1]
    have hpt : (fun x : ℝ ↦ (-h₂ x / θ.im) * (h₁ x / θ.im)) =
        fun x : ℝ ↦ -(1 / θ.im ^ 2) * (h₁ x * h₂ x) := by ext x; ring
    rw [hpt, integral_const_mul, hprod_zero, mul_zero]
    simp
  · simp_rw [hs0, hs1]
    have hpt : (fun x : ℝ ↦ (h₁ x / θ.im) * (-h₂ x / θ.im)) =
        fun x : ℝ ↦ -(1 / θ.im ^ 2) * (h₁ x * h₂ x) := by ext x; ring
    rw [hpt, integral_const_mul, hprod_zero, mul_zero]
    simp
  · simp_rw [hs1]
    have hpt : (fun x : ℝ ↦ (h₁ x / θ.im) * (h₁ x / θ.im)) =
        fun x : ℝ ↦ h₁ x ^ 2 / θ.im ^ 2 := by ext x; ring
    rw [hpt, integral_div, hh1_val]
    simp only [↓reduceIte, mul_one]
    ring

private theorem abs_cauchyScore_le (x : ℝ) (θ : ℍ) (i : Fin 2) :
    |cauchyScore x θ i| ≤ 1 / θ.im := by
  have him : 0 < θ.im := θ.im_pos
  rw [cauchyScore_eq]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [abs_div, abs_neg, abs_of_pos him]
    exact div_le_div_of_nonneg_right (abs_cayleyKernelIm_le_one x θ) him.le
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [abs_div, abs_of_pos him]
    exact div_le_div_of_nonneg_right (abs_cayleyKernelRe_le_one x θ) him.le

private theorem continuous_cauchyScore (θ : ℍ) (i : Fin 2) :
    Continuous (fun x : ℝ ↦ cauchyScore x θ i) := by
  have hc := continuous_cayleyKernel_ofReal θ
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · have hfun : (fun x : ℝ ↦ cauchyScore x θ 0) =
        fun x : ℝ ↦ -(cayleyKernel (x : ℂ) θ).im / θ.im := by
      ext x; rw [cauchyScore_eq]; simp [cayleyKernelIm_apply]
    rw [hfun]
    exact (Complex.continuous_im.comp hc).neg.div_const _
  · have hfun : (fun x : ℝ ↦ cauchyScore x θ 1) =
        fun x : ℝ ↦ (cayleyKernel (x : ℂ) θ).re / θ.im := by
      ext x; rw [cauchyScore_eq]; simp [cayleyKernelRe_apply]
    rw [hfun]
    exact (Complex.continuous_re.comp hc).div_const _

private theorem cauchyUHPPDFReal_ratio_le_nine (θ θ' : ℍ)
    (hre : |θ'.re - θ.re| ≤ θ.im / 2) (him1 : θ.im / 2 ≤ θ'.im)
    (him2 : θ'.im ≤ 3 * θ.im / 2) (y : ℝ) :
    cauchyUHPPDFReal θ' y / cauchyUHPPDFReal θ y ≤ 9 := by
  have hσ : 0 < θ.im := θ.im_pos
  have hσ' : 0 < θ'.im := θ'.im_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [cauchyUHPPDFReal_apply, cauchyUHPPDFReal_apply]
  let u : ℝ := y - θ.re
  let d : ℝ := θ'.re - θ.re
  have hsub : y - θ'.re = u - d := by dsimp [u, d]; ring
  rw [hsub]
  have hd_sq : d ^ 2 ≤ θ.im ^ 2 / 4 := by
    have habs := abs_le.mp hre
    nlinarith only [habs.1, habs.2]
  have hq_pos : 0 < u ^ 2 + θ.im ^ 2 := by positivity
  have hq'_pos : 0 < (u - d) ^ 2 + θ'.im ^ 2 := by positivity
  have hrat_eq :
      (Real.pi⁻¹ * θ'.im * ((u - d) ^ 2 + θ'.im ^ 2)⁻¹) /
        (Real.pi⁻¹ * θ.im * (u ^ 2 + θ.im ^ 2)⁻¹) =
      (θ'.im * (u ^ 2 + θ.im ^ 2)) / (θ.im * ((u - d) ^ 2 + θ'.im ^ 2)) := by
    field_simp [hpi.ne', hσ.ne', hq_pos.ne', hq'_pos.ne']
  rw [hrat_eq, div_le_iff₀ (mul_pos hσ hq'_pos)]
  have hquad : u ^ 2 + θ.im ^ 2 ≤ 6 * ((u - d) ^ 2 + θ'.im ^ 2) := by
    have h1 : u ^ 2 ≤ 2 * (u - d) ^ 2 + 2 * d ^ 2 := by
      have hsq : 0 ≤ (u - 2 * d) ^ 2 := sq_nonneg _
      nlinarith only [hsq]
    have h2 : θ.im ^ 2 ≤ 4 * θ'.im ^ 2 := by nlinarith only [him1, hσ]
    nlinarith only [h1, h2, hd_sq, sq_nonneg (u - d), sq_nonneg θ'.im]
  have hmul1 : θ'.im * (u ^ 2 + θ.im ^ 2) ≤ (3 * θ.im / 2) * (6 * ((u - d) ^ 2 + θ'.im ^ 2)) :=
    mul_le_mul him2 hquad hq_pos.le (by linarith only [hσ])
  linarith only [hmul1]

private theorem hasDerivAt_finset_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {t : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun u : ℝ ↦ ∏ i ∈ s, f i u)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j t) * f' i) t := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (1 : ℝ)
  | insert a s ha ih =>
    have hfa : HasDerivAt (f a) (f' a) t := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hmul := hfa.mul hfs
    have hfun : (fun u : ℝ ↦ ∏ i ∈ insert a s, f i u) =
        fun u : ℝ ↦ f a u * ∏ i ∈ s, f i u := by
      ext u; exact Finset.prod_insert ha
    rw [hfun]
    refine hmul.congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, mul_comm (f' a), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hai : a ≠ i := fun h ↦ ha (h ▸ hi)
    have hnotmem : a ∉ s.erase i := fun h ↦ ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hai, Finset.prod_insert hnotmem, mul_assoc]

private theorem pi_cauchyUHP_eq_withDensity {n : ℕ} (θ' θ : ℍ) :
    (Measure.pi fun _ : Fin n ↦ cauchyUHP θ') =
      (Measure.pi fun _ : Fin n ↦ cauchyUHP θ).withDensity
        (fun x : Fin n → ℝ ↦
          ENNReal.ofReal
            (∏ j : Fin n, (cauchyUHPPDFReal θ' (x j) / cauchyUHPPDFReal θ (x j)))) := by
  let ρ : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (cauchyUHPPDFReal θ' y / cauchyUHPPDFReal θ y)
  have hρ_meas : Measurable ρ :=
    ((continuous_cauchyUHPPDFReal θ').div (continuous_cauchyUHPPDFReal θ)
      fun y ↦ (cauchyUHPPDFReal_pos θ y).ne').measurable.ennreal_ofReal
  have hwd_coord : (fun _ : Fin n ↦ cauchyUHP θ') =
      fun _ : Fin n ↦ (cauchyUHP θ).withDensity ρ :=
    funext fun _ ↦ (withDensity_ratio_cauchyUHP θ' θ).symm
  have : ∀ _ : Fin n, SigmaFinite ((cauchyUHP θ).withDensity ρ) := fun _ ↦ by
    rw [show (cauchyUHP θ).withDensity ρ = cauchyUHP θ' from withDensity_ratio_cauchyUHP θ' θ]
    infer_instance
  rw [hwd_coord, TauCeti.pi_withDensity (fun _ : Fin n ↦ cauchyUHP θ) (fun _ ↦ hρ_meas)]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp [ρ]
  rw [ENNReal.ofReal_prod_of_nonneg]
  intro j _
  exact div_nonneg (cauchyUHPPDFReal_nonneg θ' _) (cauchyUHPPDFReal_nonneg θ _)

private theorem integral_sum_cauchyScore_sq {n : ℕ} (θ : ℍ) (k : Fin 2) :
    ∫ x : Fin n → ℝ, (∑ j : Fin n, cauchyScore (x j) θ k) ^ 2
      ∂(Measure.pi fun _ : Fin n ↦ cauchyUHP θ) =
      (n : ℝ) / (2 * θ.im ^ 2) := by
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ cauchyUHP θ
  let s : ℝ → ℝ := fun y ↦ cauchyScore y θ k
  have hs_cont : Continuous s := continuous_cauchyScore θ k
  have hindep : iIndepFun (fun (j : Fin n) (x : Fin n → ℝ) ↦ s (x j)) P :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ hs_cont.measurable.aemeasurable
  have hmp : ∀ j : Fin n, MeasurePreserving (Function.eval j) P (cauchyUHP θ) :=
    fun j ↦ MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ cauchyUHP θ) j
  have hint_pair : ∀ i j : Fin n, Integrable (fun x : Fin n → ℝ ↦ s (x i) * s (x j)) P := by
    intro i j
    have hcont_ij : Continuous (fun x : Fin n → ℝ ↦ s (x i) * s (x j)) :=
      (hs_cont.comp (continuous_apply i)).mul (hs_cont.comp (continuous_apply j))
    refine Integrable.of_bound hcont_ij.aestronglyMeasurable ((1 / θ.im) ^ 2)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (abs_cauchyScore_le (x i) θ k) (abs_cauchyScore_le (x j) θ k)
      (abs_nonneg _) (by positivity)
  have hexpand : (fun x : Fin n → ℝ ↦ (∑ j : Fin n, s (x j)) ^ 2) =
      fun x ↦ ∑ i : Fin n, ∑ j : Fin n, s (x i) * s (x j) := by
    ext x
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  change ∫ x : Fin n → ℝ, (∑ j : Fin n, s (x j)) ^ 2 ∂P = _
  rw [hexpand, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ hint_pair i j]
  have hrow : ∀ i : Fin n, ∫ x : Fin n → ℝ, (∑ j : Fin n, s (x i) * s (x j)) ∂P =
      1 / (2 * θ.im ^ 2) := by
    intro i
    rw [integral_finsetSum _ fun j _ ↦ hint_pair i j]
    have hterm : ∀ j : Fin n, ∫ x : Fin n → ℝ, s (x i) * s (x j) ∂P =
        if j = i then 1 / (2 * θ.im ^ 2) else 0 := by
      intro j
      by_cases hji : j = i
      · subst hji
        have hcomp : ∫ x : Fin n → ℝ, s (x j) * s (x j) ∂P =
            ∫ y : ℝ, s y * s y ∂cauchyUHP θ := by
          rw [← (hmp j).map_eq]
          have hs2_cont : Continuous (fun y : ℝ ↦ s y * s y) := hs_cont.mul hs_cont
          symm
          exact integral_map (measurable_pi_apply j).aemeasurable hs2_cont.aestronglyMeasurable
        rw [hcomp]
        dsimp [s]
        rw [integral_cauchyScore_mul_eq_fisherMatrix θ k k, cauchyFisherMatrix_def]
        simp
      · have hij : i ≠ j := Ne.symm hji
        simp only [hji, ↓reduceIte]
        have hind_ij := hindep.indepFun hij
        have h1 : AEStronglyMeasurable (fun x : Fin n → ℝ ↦ s (x i)) P :=
          (hs_cont.comp (continuous_apply i)).aestronglyMeasurable
        have h2 : AEStronglyMeasurable (fun x : Fin n → ℝ ↦ s (x j)) P :=
          (hs_cont.comp (continuous_apply j)).aestronglyMeasurable
        rw [hind_ij.integral_fun_mul_eq_mul_integral h1 h2]
        have hi0 : ∫ x : Fin n → ℝ, s (x i) ∂P = 0 := by
          have hcomp : ∫ x : Fin n → ℝ, s (x i) ∂P = ∫ y : ℝ, s y ∂cauchyUHP θ := by
            rw [← (hmp i).map_eq]
            exact (integral_map (measurable_pi_apply i).aemeasurable
              hs_cont.aestronglyMeasurable).symm
          exact hcomp.trans (integral_cauchyScore_eq_zero θ k)
        rw [hi0, zero_mul]
    simp_rw [hterm]
    simp
  simp_rw [hrow]
  simp [div_eq_mul_inv]

private noncomputable def shiftReUHP (θ : ℍ) (t : ℝ) : ℍ :=
  ⟨(θ : ℂ) + (t : ℂ), by simp [θ.im_pos]⟩

@[simp]
private theorem coe_shiftReUHP (θ : ℍ) (t : ℝ) :
    ((shiftReUHP θ t : ℍ) : ℂ) = (θ : ℂ) + (t : ℂ) := by rfl

@[simp]
private theorem shiftReUHP_re (θ : ℍ) (t : ℝ) :
    (shiftReUHP θ t).re = θ.re + t := by
  rw [← UpperHalfPlane.coe_re, coe_shiftReUHP]
  simp

@[simp]
private theorem shiftReUHP_im (θ : ℍ) (t : ℝ) :
    (shiftReUHP θ t).im = θ.im := by
  rw [← UpperHalfPlane.coe_im, coe_shiftReUHP]
  simp

private noncomputable def shiftImUHP (θ : ℍ) (t : ℝ) : ℍ :=
  ⟨(θ.re : ℂ) + ((max (θ.im / 2) (θ.im + t) : ℝ) : ℂ) * Complex.I, by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    exact lt_of_lt_of_le (half_pos θ.im_pos) (le_max_left _ _)⟩

@[simp]
private theorem coe_shiftImUHP (θ : ℍ) (t : ℝ) :
    ((shiftImUHP θ t : ℍ) : ℂ) =
      (θ.re : ℂ) + ((max (θ.im / 2) (θ.im + t) : ℝ) : ℂ) * Complex.I := by rfl

@[simp]
private theorem shiftImUHP_re (θ : ℍ) (t : ℝ) :
    (shiftImUHP θ t).re = θ.re := by
  rw [← UpperHalfPlane.coe_re, coe_shiftImUHP]
  simp

@[simp]
private theorem shiftImUHP_im (θ : ℍ) (t : ℝ) :
    (shiftImUHP θ t).im = max (θ.im / 2) (θ.im + t) := by
  rw [← UpperHalfPlane.coe_im, coe_shiftImUHP]
  simp

private theorem prod_le_pow_card {ι : Type*} (s : Finset ι) {f : ι → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfC : ∀ i ∈ s, f i ≤ C) :
    ∏ i ∈ s, f i ≤ C ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact mul_le_mul (hfC a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfC i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)) hC

private theorem cov_cauchyScore_coord_eq_one {n : ℕ} {T : (Fin n → ℝ) → ℂ}
    (hT : ∀ θ' : ℍ, MemLp T 2 (Measure.pi fun _ : Fin n ↦ cauchyUHP θ') ∧
      ∫ x, T x ∂(Measure.pi fun _ : Fin n ↦ cauchyUHP θ') = (θ' : ℂ))
    (θ : ℍ) (k : Fin 2) :
    ∫ x : Fin n → ℝ,
      (∑ j : Fin n, cauchyScore (x j) θ k) *
        (if k = 0 then (T x).re - θ.re else (T x).im - θ.im)
      ∂(Measure.pi fun _ : Fin n ↦ cauchyUHP θ) = 1 := by
  have hσ : 0 < θ.im := θ.im_pos
  let P : ℍ → Measure (Fin n → ℝ) := fun θ' ↦ Measure.pi fun _ : Fin n ↦ cauchyUHP θ'
  let L : ℂ →L[ℝ] ℝ := if k = 0 then Complex.reCLM else Complex.imCLM
  let g : (Fin n → ℝ) → ℝ := fun x ↦ L (T x) - L (θ : ℂ)
  have hg_pt : ∀ x : Fin n → ℝ,
      (if k = 0 then (T x).re - θ.re else (T x).im - θ.im) = g x := by
    intro x; fin_cases k <;> simp [g, L]
  simp_rw [hg_pt]
  have hT_int : ∀ θ' : ℍ, Integrable T (P θ') := fun θ' ↦
    (hT θ').1.integrable one_le_two
  have hg_int_all : ∀ θ' : ℍ, Integrable g (P θ') := fun θ' ↦
    (L.integrable_comp (hT_int θ')).sub (integrable_const _)
  let sInterval : Set ℝ := Ioo (-(θ.im / 2)) (θ.im / 2)
  have hs_nhds : sInterval ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
  let γ : ℝ → ℍ := fun t ↦ if k = 0 then shiftReUHP θ t else shiftImUHP θ t
  have hγ0 : γ 0 = θ := by
    dsimp [γ]
    split_ifs
    · ext; simp
    · ext
      simp [Complex.ext_iff, max_eq_right (show θ.im / 2 ≤ θ.im by linarith)]
  have hγ_bounds : ∀ t ∈ sInterval,
      |(γ t).re - θ.re| ≤ θ.im / 2 ∧ θ.im / 2 ≤ (γ t).im ∧ (γ t).im ≤ 3 * θ.im / 2 := by
    intro t ht
    have ht1 : -(θ.im / 2) < t := ht.1
    have ht2 : t < θ.im / 2 := ht.2
    dsimp [γ]
    split_ifs
    · simp only [shiftReUHP_re, shiftReUHP_im, add_sub_cancel_left]
      exact ⟨abs_le.mpr ⟨ht1.le, ht2.le⟩, by linarith, by linarith⟩
    · have hmax : max (θ.im / 2) (θ.im + t) = θ.im + t := max_eq_right (by linarith)
      simp only [shiftImUHP_re, shiftImUHP_im, sub_self, abs_zero]
      exact ⟨by positivity, le_max_left _ _, by rw [hmax]; linarith⟩
  let r : ℝ → ℝ → ℝ := fun t y ↦ cauchyUHPPDFReal (γ t) y / cauchyUHPPDFReal θ y
  have hr_deriv : ∀ y : ℝ, ∀ t ∈ sInterval,
      HasDerivAt (fun u ↦ r u y) (r t y * cauchyScore y (γ t) k) t := by
    intro y t ht
    have hpθ_ne : cauchyUHPPDFReal θ y ≠ 0 := (cauchyUHPPDFReal_pos θ y).ne'
    fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · have hγ_eq : ∀ u : ℝ, γ u = shiftReUHP θ u := fun u ↦ by simp [γ]
      have hfun : (fun u : ℝ ↦ r u y) =
          fun u : ℝ ↦ Real.exp (Real.log (Real.pi⁻¹ * θ.im *
            ((y - (θ.re + u)) ^ 2 + θ.im ^ 2)⁻¹)) / cauchyUHPPDFReal θ y := by
        ext u
        dsimp [r]
        rw [hγ_eq u, cauchyUHPPDFReal_apply, shiftReUHP_re, shiftReUHP_im,
          Real.exp_log (by positivity)]
      rw [hfun]
      have hcomp : HasDerivAt
          (fun u : ℝ ↦ Real.log (Real.pi⁻¹ * θ.im * ((y - (θ.re + u)) ^ 2 + θ.im ^ 2)⁻¹))
          (2 * (y - (θ.re + t)) / ((y - (θ.re + t)) ^ 2 + θ.im ^ 2)) t :=
        (HasDerivAt.comp t (hasDerivAt_log_cauchyPDF_loc y θ.im hσ (θ.re + t))
          ((hasDerivAt_id t).const_add θ.re)).congr_deriv (mul_one _)
      have hexp := (hcomp.exp).div_const (cauchyUHPPDFReal θ y)
      refine hexp.congr_deriv ?_
      dsimp [r]
      rw [hγ_eq t, cauchyScore_eq, PiLp.toLp_apply, Matrix.cons_val_zero, cayleyKernelIm_eq,
        Real.exp_log (by positivity), cauchyUHPPDFReal_apply (shiftReUHP θ t), shiftReUHP_re,
        shiftReUHP_im]
      have hq_ne : (y - (θ.re + t)) ^ 2 + θ.im ^ 2 ≠ 0 := by positivity
      field_simp [Real.pi_ne_zero, hσ.ne', hq_ne, hpθ_ne]
    · have hγ_eq : ∀ u : ℝ, γ u = shiftImUHP θ u := fun u ↦ by simp [γ]
      have hev : (fun u : ℝ ↦ r u y) =ᶠ[𝓝 t]
          fun u : ℝ ↦ Real.exp (Real.log (Real.pi⁻¹ * (θ.im + u) *
            ((y - θ.re) ^ 2 + (θ.im + u) ^ 2)⁻¹)) / cauchyUHPPDFReal θ y := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
        dsimp [r]
        have hmax_u : max (θ.im / 2) (θ.im + u) = θ.im + u := max_eq_right (by linarith [hu.1])
        have hu_pos : 0 < θ.im + u := by linarith [hu.1]
        rw [hγ_eq u, cauchyUHPPDFReal_apply, shiftImUHP_re, shiftImUHP_im, hmax_u,
          Real.exp_log (by positivity)]
      have ht_pos : 0 < θ.im + t := by linarith [ht.1]
      have hcomp : HasDerivAt
          (fun u : ℝ ↦ Real.log (Real.pi⁻¹ * (θ.im + u) *
            ((y - θ.re) ^ 2 + (θ.im + u) ^ 2)⁻¹))
          (((y - θ.re) ^ 2 - (θ.im + t) ^ 2) /
            ((θ.im + t) * ((y - θ.re) ^ 2 + (θ.im + t) ^ 2))) t :=
        (HasDerivAt.comp t (hasDerivAt_log_cauchyPDF_scale y θ.re ht_pos)
          ((hasDerivAt_id t).const_add θ.im)).congr_deriv (mul_one _)
      have hexp := ((hcomp.exp).div_const (cauchyUHPPDFReal θ y)).congr_of_eventuallyEq hev
      refine hexp.congr_deriv ?_
      dsimp [r]
      have hmax_t : max (θ.im / 2) (θ.im + t) = θ.im + t := max_eq_right (by linarith [ht.1])
      rw [hγ_eq t, cauchyScore_eq, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        cayleyKernelRe_eq, Real.exp_log (by positivity), cauchyUHPPDFReal_apply (shiftImUHP θ t),
        shiftImUHP_re, shiftImUHP_im, hmax_t]
      have hq_ne : (y - θ.re) ^ 2 + (θ.im + t) ^ 2 ≠ 0 := by positivity
      field_simp [Real.pi_ne_zero, ht_pos.ne', hq_ne, hpθ_ne]
  let F : ℝ → (Fin n → ℝ) → ℝ := fun t x ↦ (∏ j : Fin n, r t (x j)) * g x
  let F' : ℝ → (Fin n → ℝ) → ℝ := fun t x ↦
    (∑ j : Fin n, (∏ m ∈ Finset.univ.erase j, r t (x m)) *
      (r t (x j) * cauchyScore (x j) (γ t) k)) * g x
  let C_dom : ℝ := (n : ℝ) * 9 ^ n * (18 / θ.im)
  let bound : (Fin n → ℝ) → ℝ := fun x ↦ C_dom * ‖g x‖
  have hmeas_prod_all : ∀ t : ℝ, Measurable (fun x : Fin n → ℝ ↦ ∏ j : Fin n, r t (x j)) := by
    intro t
    refine Finset.measurable_prod _ fun j _ ↦ ?_
    exact ((continuous_cauchyUHPPDFReal (γ t)).div (continuous_cauchyUHPPDFReal θ)
      fun y ↦ (cauchyUHPPDFReal_pos θ y).ne').measurable.comp (measurable_pi_apply j)
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) (P θ) :=
    Filter.Eventually.of_forall fun t ↦
      (hmeas_prod_all t).aestronglyMeasurable.mul (hg_int_all θ).aestronglyMeasurable
  have hF0_eq : F 0 = g := by
    ext x
    dsimp [F, r]
    rw [hγ0]
    have h1 : ∀ j : Fin n, cauchyUHPPDFReal θ (x j) / cauchyUHPPDFReal θ (x j) = 1 :=
      fun j ↦ div_self (cauchyUHPPDFReal_pos θ (x j)).ne'
    simp [h1]
  have hF0_int : Integrable (F 0) (P θ) := by
    rw [hF0_eq]; exact hg_int_all θ
  have hF'0_eq : F' 0 = fun x ↦ (∑ j : Fin n, cauchyScore (x j) θ k) * g x := by
    ext x
    dsimp [F', r]
    rw [hγ0]
    have h1 : ∀ m : Fin n, cauchyUHPPDFReal θ (x m) / cauchyUHPPDFReal θ (x m) = 1 :=
      fun m ↦ div_self (cauchyUHPPDFReal_pos θ (x m)).ne'
    simp [h1]
  have hF'0_meas : AEStronglyMeasurable (F' 0) (P θ) := by
    rw [hF'0_eq]
    have hmeas_sum : Measurable (fun x : Fin n → ℝ ↦ ∑ j : Fin n, cauchyScore (x j) θ k) :=
      Finset.measurable_sum _ fun j _ ↦
        (continuous_cauchyScore θ k).measurable.comp (measurable_pi_apply j)
    exact hmeas_sum.aestronglyMeasurable.mul (hg_int_all θ).aestronglyMeasurable
  have h_diff : ∀ᵐ x ∂P θ, ∀ t ∈ sInterval, HasDerivAt (F · x) (F' t x) t := by
    refine Filter.Eventually.of_forall fun x t ht ↦ ?_
    have hprod := hasDerivAt_finset_prod_real Finset.univ
      (f := fun j u ↦ r u (x j))
      (f' := fun j ↦ r t (x j) * cauchyScore (x j) (γ t) k)
      (fun j _ ↦ hr_deriv (x j) t ht)
    exact hprod.mul_const (g x)
  have h_bound : ∀ᵐ x ∂P θ, ∀ t ∈ sInterval, ‖F' t x‖ ≤ bound x := by
    refine Filter.Eventually.of_forall fun x t ht ↦ ?_
    obtain ⟨hre_t, him1_t, him2_t⟩ := hγ_bounds t ht
    rw [Real.norm_eq_abs]
    dsimp [F', bound, C_dom]
    rw [abs_mul, ← Real.norm_eq_abs (g x)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hterm_le : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        |(∏ m ∈ Finset.univ.erase j, r t (x m)) *
          (r t (x j) * cauchyScore (x j) (γ t) k)| ≤ 9 ^ n * (18 / θ.im) := by
      intro j _
      have hr_nn : ∀ y : ℝ, 0 ≤ r t y := fun y ↦
        div_nonneg (cauchyUHPPDFReal_nonneg _ _) (cauchyUHPPDFReal_nonneg _ _)
      have hr_le9 : ∀ y : ℝ, r t y ≤ 9 :=
        cauchyUHPPDFReal_ratio_le_nine θ (γ t) hre_t him1_t him2_t
      have hprod_le : |∏ m ∈ Finset.univ.erase j, r t (x m)| ≤ 9 ^ n := by
        rw [abs_of_nonneg (Finset.prod_nonneg fun m _ ↦ hr_nn (x m))]
        have h1 := prod_le_pow_card (Finset.univ.erase j) (by norm_num)
          (fun m _ ↦ hr_nn (x m)) (fun m _ ↦ hr_le9 (x m))
        have hcard : (Finset.univ.erase j).card ≤ n := by
          simp
        exact h1.trans (pow_le_pow_right₀ (by norm_num) hcard)
      have hsc_le : |r t (x j) * cauchyScore (x j) (γ t) k| ≤ 18 / θ.im := by
        rw [abs_mul, abs_of_nonneg (hr_nn (x j))]
        have hs_le : |cauchyScore (x j) (γ t) k| ≤ 2 / θ.im := by
          refine (abs_cauchyScore_le (x j) (γ t) k).trans ?_
          have hγ_pos : 0 < (γ t).im := (γ t).im_pos
          rw [div_le_div_iff₀ hγ_pos hσ]
          linarith only [him1_t]
        calc
          r t (x j) * |cauchyScore (x j) (γ t) k|
            ≤ 9 * (2 / θ.im) := mul_le_mul (hr_le9 (x j)) hs_le (abs_nonneg _) (by norm_num)
          _ = 18 / θ.im := by ring
      rw [abs_mul]
      exact mul_le_mul hprod_le hsc_le (abs_nonneg _) (by positivity)
    calc
      |∑ j : Fin n, (∏ m ∈ Finset.univ.erase j, r t (x m)) *
          (r t (x j) * cauchyScore (x j) (γ t) k)|
        ≤ ∑ j : Fin n, |(∏ m ∈ Finset.univ.erase j, r t (x m)) *
            (r t (x j) * cauchyScore (x j) (γ t) k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, 9 ^ n * (18 / θ.im) := Finset.sum_le_sum hterm_le
      _ = (n : ℝ) * 9 ^ n * (18 / θ.im) := by simp [mul_assoc]
  have hbound_int : Integrable bound (P θ) := (hg_int_all θ).norm.const_mul C_dom
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF0_int
    hF'0_meas h_bound hbound_int h_diff).2
  have hint_id : (fun t : ℝ ↦ ∫ x, F t x ∂P θ) =ᶠ[𝓝 0] id := by
    filter_upwards [hs_nhds] with t ht
    have hwd := pi_cauchyUHP_eq_withDensity (n := n) (γ t) θ
    have hint_eq : ∫ x, g x ∂P (γ t) = ∫ x, F t x ∂P θ := by
      dsimp [P, F]
      rw [hwd, TauCeti.Probability.integral_withDensity_ofReal (hmeas_prod_all t).aemeasurable]
      · simp [r, smul_eq_mul]
      · exact Filter.Eventually.of_forall fun x ↦ Finset.prod_nonneg fun j _ ↦
          div_nonneg (cauchyUHPPDFReal_nonneg _ _) (cauchyUHPPDFReal_nonneg _ _)
    rw [← hint_eq]
    have hexp_g : ∫ x, g x ∂P (γ t) = L (γ t : ℂ) - L (θ : ℂ) := by
      dsimp [g]
      rw [integral_sub (L.integrable_comp (hT_int (γ t))) (integrable_const _),
        L.integral_comp_comm (hT_int (γ t)), (hT (γ t)).2,
        integral_const, probReal_univ, one_smul]
    rw [hexp_g]
    fin_cases k
    · simp [L, γ]
    · have hmax_t : max (θ.im / 2) (θ.im + t) = θ.im + t := max_eq_right (by linarith [ht.1])
      simp [L, γ, hmax_t]
  have hid_deriv : HasDerivAt (fun t : ℝ ↦ ∫ x, F t x ∂P θ) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq hint_id
  have heq1 := hparam.unique hid_deriv
  rwa [hF'0_eq] at heq1

/-- Complex Cramér-Rao inequality for `cauchyUHP θ`: for sample size `n ≥ 1` and any measurable
estimator `T : (Fin n → ℝ) → ℂ` that is square-integrable and unbiased (`E^θ'[T] = θ'`) for
every `θ' ∈ ℍ`, `4 Im(θ)² ≤ n * complexVariance T (P_θ^⊗n)`. -/
theorem complex_cramer_rao_cauchyUHP {n : ℕ} (hn : 1 ≤ n) {T : (Fin n → ℝ) → ℂ}
    (hT_meas : Measurable T)
    (hT : ∀ θ' : ℍ, MemLp T 2 (Measure.pi fun _ : Fin n ↦ cauchyUHP θ') ∧
      ∫ x, T x ∂(Measure.pi fun _ : Fin n ↦ cauchyUHP θ') = (θ' : ℂ))
    (θ : ℍ) :
    4 * θ.im ^ 2 ≤
      (n : ℝ) * complexVariance T (Measure.pi fun _ : Fin n ↦ cauchyUHP θ) := by
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ cauchyUHP θ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hσ_pos : 0 < θ.im := θ.im_pos
  have hT_int : Integrable T P := (hT θ).1.integrable one_le_two
  have hcoord : ∀ (k : Fin 2) (L : ℂ →L[ℝ] ℝ),
      (L = if k = 0 then Complex.reCLM else Complex.imCLM) →
      2 * θ.im ^ 2 ≤ (n : ℝ) * ProbabilityTheory.variance (fun x ↦ L (T x)) P := by
    intro k L hL
    let S : (Fin n → ℝ) → ℝ := fun x ↦ ∑ j : Fin n, cauchyScore (x j) θ k
    let g : (Fin n → ℝ) → ℝ := fun x ↦ L (T x) - L (θ : ℂ)
    have hmean_L : ∫ x, L (T x) ∂P = L (θ : ℂ) := by
      rw [L.integral_comp_comm hT_int, (hT θ).2]
    have hm_LT : AEMeasurable (fun x ↦ L (T x)) P :=
      (L.continuous.measurable.comp hT_meas).aemeasurable
    have hvar_eq : ProbabilityTheory.variance (fun x ↦ L (T x)) P = ∫ x, g x ^ 2 ∂P := by
      rw [ProbabilityTheory.variance_eq_integral hm_LT, hmean_L]
    have hg_memLp : MemLp g 2 P := (L.comp_memLp' (hT θ).1).sub (memLp_const _)
    have hg2_int : Integrable (fun x ↦ g x ^ 2) P := hg_memLp.integrable_sq
    have hS_meas : Measurable S :=
      Finset.measurable_sum _ fun j _ ↦
        (continuous_cauchyScore θ k).measurable.comp (measurable_pi_apply j)
    have hS_bdd : ∀ x : Fin n → ℝ, ‖S x‖ ≤ (n : ℝ) * (1 / θ.im) := by
      intro x
      rw [Real.norm_eq_abs]
      dsimp [S]
      calc
        |∑ j : Fin n, cauchyScore (x j) θ k|
          ≤ ∑ j : Fin n, |cauchyScore (x j) θ k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin n, 1 / θ.im := Finset.sum_le_sum fun j _ ↦ abs_cauchyScore_le (x j) θ k
        _ = (n : ℝ) * (1 / θ.im) := by simp
    have hS2_int : Integrable (fun x ↦ S x ^ 2) P := by
      have hB_nn : 0 ≤ (n : ℝ) * (1 / θ.im) := mul_nonneg (Nat.cast_nonneg n) (by positivity)
      refine Integrable.of_bound (hS_meas.pow_const 2).aestronglyMeasurable
        (((n : ℝ) * (1 / θ.im)) ^ 2) (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_sq, abs_of_nonneg hB_nn]
      simpa only [Real.norm_eq_abs] using hS_bdd x
    have hSg_int : Integrable (fun x ↦ S x * g x) P :=
      Integrable.bdd_mul (hg_memLp.integrable one_le_two) hS_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall hS_bdd)
    let c : ℝ := 2 * θ.im ^ 2 / (n : ℝ)
    have hcov : ∫ x, S x * g x ∂P = 1 := by
      have h1 := cov_cauchyScore_coord_eq_one hT θ k
      have hg_if : ∀ x : Fin n → ℝ,
          (if k = 0 then (T x).re - θ.re else (T x).im - θ.im) = g x := by
        intro x; subst hL; fin_cases k <;> simp [g]
      simp_rw [hg_if] at h1
      exact h1
    have hS2_val : ∫ x, S x ^ 2 ∂P = (n : ℝ) / (2 * θ.im ^ 2) :=
      integral_sum_cauchyScore_sq θ k
    have hnn : 0 ≤ ∫ x, (g x - c * S x) ^ 2 ∂P :=
      integral_nonneg fun x ↦ sq_nonneg _
    have hexp_sq : (fun x ↦ (g x - c * S x) ^ 2) =
        fun x ↦ (g x ^ 2 - (2 * c) * (S x * g x)) + c ^ 2 * S x ^ 2 := by
      ext x; ring
    have hmul_int : Integrable (fun x ↦ (2 * c) * (S x * g x)) P :=
      hSg_int.const_mul (2 * c)
    have hsub_int : Integrable (fun x ↦ g x ^ 2 - (2 * c) * (S x * g x)) P :=
      hg2_int.sub hmul_int
    have hsq_int : Integrable (fun x ↦ c ^ 2 * S x ^ 2) P :=
      hS2_int.const_mul (c ^ 2)
    rw [hexp_sq, integral_add hsub_int hsq_int, integral_sub hg2_int hmul_int,
      integral_const_mul, integral_const_mul, hcov, hS2_val, ← hvar_eq] at hnn
    have hc_ident : 2 * c * 1 - c ^ 2 * ((n : ℝ) / (2 * θ.im ^ 2)) =
        2 * θ.im ^ 2 / (n : ℝ) := by
      dsimp [c]
      field_simp [hn_pos.ne', hσ_pos.ne']
      ring
    have hv_ge : 2 * θ.im ^ 2 / (n : ℝ) ≤ ProbabilityTheory.variance (fun x ↦ L (T x)) P := by
      linarith only [hnn, hc_ident]
    linarith only [(div_le_iff₀ hn_pos).mp hv_ge]
  have h_re := hcoord 0 Complex.reCLM rfl
  have h_im := hcoord 1 Complex.imCLM rfl
  simp only [Complex.reCLM_apply] at h_re
  simp only [Complex.imCLM_apply] at h_im
  rw [complexVariance_def]
  linarith only [h_re, h_im]

end Papers.arxiv_2104_06112
