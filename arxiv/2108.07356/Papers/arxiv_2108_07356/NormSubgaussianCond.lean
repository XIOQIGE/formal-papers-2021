module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cutler, Dmitriy Drusvyatskiy, Zaid
   Harchaoui, "Stochastic Optimization under Distributional Drift", arXiv:2108.07356,
   https://arxiv.org/abs/2108.07356. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07356.Defs
public import PaperLib.Probability.Concentration.SubWeibullBernstein
public import PaperLib.Probability.Moments.SubGaussianMoments
public import PaperLib.Probability.NormSubgaussianVector.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.Holder

/-!
# Conditional Norm-Sub-Gaussian Vectors, Jin et al. Lemma 3, and Remark 1 (`arxiv-2108.07356`)

Conditional norm-sub-Gaussian calculus under standard Lean axioms for Joshua Cutler, Dmitriy
Drusvyatskiy, and Zaid Harchaoui, *Stochastic Optimization under Distributional Drift*
(`arXiv:2108.07356`, JMLR 24(147):1–56, 2023):

* Conditional norm-tail bridge to `ProbabilityTheory.HasCondSubWeibullTail` and conditional
  and unconditional second-moment and `L²` bounds (`setLIntegral_norm_sq_le`,
  `integrable_norm_sq`, `condExp_norm_sq_le`, `integral_norm_sq_le`,
  `HasCondSubWeibullTail.memLp_two`).
* Conditional Jin et al. (2019, Lemma 3) with explicit absolute constant `c = 6`: sub-exponential
  squared norm (`setLIntegral_exp_norm_sq_le`, `integrable_exp_norm_sq`, `condExp_exp_norm_sq_le`)
  and directional sub-Gaussianity (`setLIntegral_exp_inner_le`, `setLIntegral_exp_mul_inner_le`,
  `condExp_exp_mul_inner_le`).
* Assumption implications: `HasSubgaussianDriftNoise.hasBoundedSecondMoments` (Assumptions 3 & 9
  imply Assumptions 2 & 8 with identical `(ΔBar, σ)`) and
  `HasFuncGapSubgaussian.hasFuncGapSecondMoments` (Assumptions 5 & 11 imply Assumptions 4 & 10 with
  identical `(μHat, ΔBar, σ)`).
* Remark 1 (`rem:subg`): bounded drift, bounded noise, and coordinate-wise conditional sub-Gaussian
  vectors on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`).

## Source correspondence

From `main.tex` (`arXiv:2108.07356`):

* Sections 3.2 & 5.2 (`assumpt_light`, `assumpt_light_dec` → `assump:sec_moment`,
  `assump:sec_moment_dec`): `HasSubgaussianDriftNoise.hasBoundedSecondMoments`.
* Section 3.2 (`rem:subg`): `condExp_exp_sq_le_of_norm_le`, `condExp_indicator_norm_le_of_norm_le`,
  `condExp_indicator_norm_le_of_coord_tail`, `rem_subg_drift_coord_tail_explicit`,
  `rem_subg_drift_coord_tail`, `rem_subg_drift_coord_mgf_explicit`, `rem_subg_drift_coord_mgf`,
  `rem_subg_noise_coord_tail`, `rem_subg_noise_coord_mgf`.
* Sections 4.2 & 5.3 (`assmp:funcgap2`, `assmp:funcgap2dec` → `assmp:funcgap0`,
  `assmp:funcgap0dec`): `HasFuncGapSubgaussian.hasFuncGapSecondMoments`.
* Sections 6.2 & 6.4 (proofs of Theorem 18 / `HPtrack1` and Proposition 5 / `prop:tailbd1`, citing
  Jin et al. 2019 Lemma 3): `setLIntegral_exp_norm_sq_le`, `condExp_exp_norm_sq_le`,
  `setLIntegral_exp_inner_le`, `setLIntegral_exp_mul_inner_le`, `condExp_exp_mul_inner_le`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Nat

namespace Papers.arxiv_2108_07356

open VariationalAnalysis (InGamma0)

/-! ### Conditional Sub-Weibull Tails and Second Moments -/

section CondSubWeibullSecondMoment

private lemma condExp_le_const_of_setLIntegral_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ) {f : Ω → ℝ}
    (hf_nn : ∀ ω, 0 ≤ f ω) (hf : Integrable f P) {B : ℝ} (hB : 0 ≤ B)
    (hset : ∀ s : Set Ω, MeasurableSet[m] s →
      ∫⁻ ω in s, ENNReal.ofReal (f ω) ∂P ≤ ENNReal.ofReal B * P s) :
    P[f | m] ≤ᵐ[P] fun _ ↦ B := by
  have : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  refine ae_le_of_ae_le_trim (hm := hm) (ae_le_of_forall_setIntegral_le
    (integrable_condExp.trim hm stronglyMeasurable_condExp)
    ((integrable_const B).trim hm stronglyMeasurable_const) fun s hs _ ↦ ?_)
  rw [← setIntegral_trim hm stronglyMeasurable_condExp hs,
    ← setIntegral_trim hm stronglyMeasurable_const hs,
    setIntegral_condExp hm hf hs, setIntegral_const, smul_eq_mul, mul_comm,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf_nn) hf.aestronglyMeasurable.restrict]
  have hto := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P s)) (hset s hs)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB, ← measureReal_def] at hto

private lemma sigma_pos_of_norm_tail {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} {σ : ℝ}
    (h : ProbabilityTheory.HasCondSubWeibullTail m X P 2 (σ / Real.sqrt 2) 2) :
    0 < σ := by
  have hK : 0 < σ / Real.sqrt 2 :=
    ((ProbabilityTheory.hasCondSubWeibullTail_iff _ _ _ _ _ _).1 h).2.1
  have hrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hmul := mul_pos hK hrt
  rwa [div_mul_cancel₀ _ hrt.ne'] at hmul

/-- A conditional norm tail `P(‖X‖ ≥ τ | m) ≤ 2 exp(-2 τ² / σ²)` for `τ > 0` yields
`HasCondSubWeibullTail m (fun ω ↦ ‖X ω‖) P 2 (σ / √2) 2`. -/
theorem hasCondSubWeibullTail_norm_of_condExp_indicator_le {Ω H : Type*}
    {m mΩ : MeasurableSpace Ω} [NormedAddCommGroup H] {P : Measure Ω} [IsFiniteMeasure P]
    (hm : m ≤ mΩ) {X : Ω → H} {σ : ℝ}
    (hX : Measurable (fun ω ↦ ‖X ω‖)) (hσ : 0 < σ)
    (htail : ∀ τ : ℝ, 0 < τ →
      P[{ω | τ ≤ ‖X ω‖}.indicator (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[P]
        fun _ ↦ 2 * Real.exp (-2 * τ ^ 2 / σ ^ 2)) :
    ProbabilityTheory.HasCondSubWeibullTail m (fun ω ↦ ‖X ω‖) P 2 (σ / Real.sqrt 2) 2 := by
  rw [ProbabilityTheory.hasCondSubWeibullTail_iff_condExp_indicator_le hm hX]
  refine ⟨two_pos, div_pos hσ (Real.sqrt_pos.2 two_pos), two_pos, fun t ht ↦ ?_⟩
  have hset : {ω | t ≤ |‖X ω‖|} = {ω | t ≤ ‖X ω‖} := by
    ext ω; simp
  have hexp : -(t / (σ / Real.sqrt 2)) ^ (2 : ℝ) = -2 * t ^ 2 / σ ^ 2 := by
    rw [Real.rpow_two, div_pow, div_pow, Real.sq_sqrt zero_le_two]
    field_simp [hσ.ne']
  rw [hset, hexp]
  rcases ht.eq_or_lt with rfl | ht_pos
  · have huniv : {ω : Ω | (0 : ℝ) ≤ ‖X ω‖} = Set.univ := by ext ω; simp [norm_nonneg]
    rw [huniv, Set.indicator_univ, condExp_const hm]
    refine ae_of_all P fun _ ↦ by norm_num
  · exact htail t ht_pos

/-- Conditional second-moment set `lintegral` bound for a conditional norm-sub-Gaussian vector:
`∫⁻ ω in s, ofReal (‖X ω‖ ^ 2) ∂P ≤ ofReal (σ ^ 2) * P s` for every `m`-measurable set `s`. -/
theorem setLIntegral_norm_sq_le {Ω H : Type*} {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {P : Measure Ω} (hm : m ≤ mΩ) {X : Ω → H} {σ : ℝ}
    (hX : AEMeasurable (fun ω ↦ ‖X ω‖) P)
    (h : ProbabilityTheory.HasCondSubWeibullTail m (fun ω ↦ ‖X ω‖) P 2 (σ / Real.sqrt 2) 2)
    {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫⁻ ω in s, ENNReal.ofReal (‖X ω‖ ^ 2) ∂P ≤ ENNReal.ofReal (σ ^ 2) * P s := by
  have hmom := h.setLIntegral_abs_rpow_le hm hX two_pos hs
  have hcongr : ∫⁻ ω in s, ENNReal.ofReal (‖X ω‖ ^ 2) ∂P =
      ∫⁻ ω in s, ENNReal.ofReal (|‖X ω‖| ^ (2 : ℝ)) ∂P := by
    refine setLIntegral_congr_fun (hm s hs) fun ω _ ↦ ?_
    rw [abs_of_nonneg (norm_nonneg (X ω)), Real.rpow_two]
  have hconst : 2 * (σ / Real.sqrt 2) ^ (2 : ℝ) * Real.Gamma ((2 : ℝ) / 2 + 1) = σ ^ 2 := by
    rw [Real.rpow_two, div_pow, Real.sq_sqrt zero_le_two, div_self two_ne_zero, one_add_one_eq_two,
      Real.Gamma_two, mul_one]
    ring
  rwa [hcongr, ← hconst]

/-- Squared norm `‖X‖ ^ 2` of a conditional norm-sub-Gaussian vector is integrable on a finite
measure space. -/
theorem integrable_norm_sq {Ω H : Type*} {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ)
    {X : Ω → H} {σ : ℝ} (hX : AEMeasurable (fun ω ↦ ‖X ω‖) P)
    (h : ProbabilityTheory.HasCondSubWeibullTail m (fun ω ↦ ‖X ω‖) P 2 (σ / Real.sqrt 2) 2) :
    Integrable (fun ω ↦ ‖X ω‖ ^ 2) P := by
  have hint := h.integrable_abs_rpow hm hX two_pos
  have heq : (fun ω ↦ |‖X ω‖| ^ (2 : ℝ)) = fun ω ↦ ‖X ω‖ ^ 2 := by
    ext ω; rw [abs_of_nonneg (norm_nonneg (X ω)), Real.rpow_two]
  rwa [heq] at hint

/-- Conditional second moment bound `P[‖X‖ ^ 2 | m] ≤ᵐ[P] σ ^ 2`. -/
theorem condExp_norm_sq_le {Ω H : Type*} {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ)
    {X : Ω → H} {σ : ℝ} (hX : AEMeasurable (fun ω ↦ ‖X ω‖) P)
    (h : ProbabilityTheory.HasCondSubWeibullTail m (fun ω ↦ ‖X ω‖) P 2 (σ / Real.sqrt 2) 2) :
    P[fun ω ↦ ‖X ω‖ ^ 2 | m] ≤ᵐ[P] fun _ ↦ σ ^ 2 :=
  condExp_le_const_of_setLIntegral_le hm (fun ω ↦ sq_nonneg (‖X ω‖))
    (integrable_norm_sq hm hX h) (sq_nonneg σ)
    (fun _ hs ↦ setLIntegral_norm_sq_le hm hX h hs)

/-- Unconditional second moment bound `∫ ω, ‖X ω‖ ^ 2 ∂P ≤ σ ^ 2 * P.real Set.univ`. -/
theorem integral_norm_sq_le {Ω H : Type*} {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ)
    {X : Ω → H} {σ : ℝ} (hX : AEMeasurable (fun ω ↦ ‖X ω‖) P)
    (h : ProbabilityTheory.HasCondSubWeibullTail m (fun ω ↦ ‖X ω‖) P 2 (σ / Real.sqrt 2) 2) :
    ∫ ω, ‖X ω‖ ^ 2 ∂P ≤ σ ^ 2 * P.real Set.univ := by
  have hint := integrable_norm_sq hm hX h
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ sq_nonneg (‖X ω‖))
    hint.aestronglyMeasurable]
  have hset := setLIntegral_norm_sq_le hm hX h MeasurableSet.univ
  rw [Measure.restrict_univ] at hset
  have hto := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P Set.univ)) hset
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg σ), ← measureReal_def] at hto

/-- Unconditional second moment bound `∫ ω, ‖X ω‖ ^ 2 ∂P ≤ σ ^ 2` on a probability space. -/
theorem integral_norm_sq_le_one {Ω H : Type*} {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {X : Ω → H} {σ : ℝ} (hX : AEMeasurable (fun ω ↦ ‖X ω‖) P)
    (h : ProbabilityTheory.HasCondSubWeibullTail m (fun ω ↦ ‖X ω‖) P 2 (σ / Real.sqrt 2) 2) :
    ∫ ω, ‖X ω‖ ^ 2 ∂P ≤ σ ^ 2 := by
  simpa using integral_norm_sq_le hm hX h

/-- A strongly measurable conditional norm-sub-Gaussian vector belongs to `L²(P)`. -/
theorem HasCondSubWeibullTail.memLp_two {Ω H : Type*} {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ)
    {X : Ω → H} {σ : ℝ} (hX : StronglyMeasurable X)
    (h : ProbabilityTheory.HasCondSubWeibullTail m (fun ω ↦ ‖X ω‖) P 2 (σ / Real.sqrt 2) 2) :
    MemLp X 2 P :=
  (memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).2
    (integrable_norm_sq hm hX.norm.aemeasurable h)

end CondSubWeibullSecondMoment

/-! ### Conditional Jin et al. (2019) Lemma 3 (`c = 6`) -/

section ConditionalJinEtAlLemma3

private lemma hasSum_real_exp_series (x : ℝ) :
    HasSum (fun k : ℕ ↦ x ^ k / (k ! : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private lemma setLIntegral_exp_mul_sq_le_of_tail {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (hm : m ≤ mΩ) {Y : Ω → ℝ} {K : ℝ} (hY : AEMeasurable Y P)
    (h : ProbabilityTheory.HasCondSubWeibullTail m Y P 2 K 2)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hr_lt : lam * K ^ 2 < 1)
    {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫⁻ ω in s, ENNReal.ofReal (Real.exp (lam * Y ω ^ 2)) ∂P ≤
      ENNReal.ofReal (1 + 2 * ((lam * K ^ 2) / (1 - lam * K ^ 2))) * P s := by
  have hK : 0 < K :=
    ((ProbabilityTheory.hasCondSubWeibullTail_iff _ _ _ _ _ _).1 h).2.1
  set r : ℝ := lam * K ^ 2
  have hr0 : 0 ≤ r := by positivity
  have hser (ω : Ω) :
      ENNReal.ofReal (Real.exp (lam * Y ω ^ 2)) =
        ∑' k : ℕ, ENNReal.ofReal (lam ^ k * |Y ω| ^ (2 * k) / (k ! : ℝ)) := by
    have hhs : HasSum (fun k : ℕ ↦ lam ^ k * |Y ω| ^ (2 * k) / (k ! : ℝ))
        (Real.exp (lam * Y ω ^ 2)) := by
      refine (hasSum_real_exp_series (lam * Y ω ^ 2)).congr_fun fun k ↦ ?_
      rw [mul_pow, pow_mul, sq_abs]
    rw [← hhs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hhs.summable]
  have hYabs : AEMeasurable (fun ω ↦ |Y ω|) (P.restrict s) :=
    (continuous_abs.measurable.comp_aemeasurable hY).restrict
  have hmeas : ∀ k : ℕ,
      AEMeasurable (fun ω ↦ ENNReal.ofReal (lam ^ k * |Y ω| ^ (2 * k) / (k ! : ℝ)))
        (P.restrict s) := fun k ↦
    (((hYabs.pow_const (2 * k)).const_mul (lam ^ k)).div_const _).ennreal_ofReal
  rw [show ∫⁻ ω in s, ENNReal.ofReal (Real.exp (lam * Y ω ^ 2)) ∂P =
      ∑' k : ℕ, ∫⁻ ω in s, ENNReal.ofReal (lam ^ k * |Y ω| ^ (2 * k) / (k ! : ℝ)) ∂P from by
    simp_rw [hser]; exact lintegral_tsum hmeas]
  let a : ℕ → ℝ≥0∞ := fun k ↦ if k = 0 then ENNReal.ofReal 1 else ENNReal.ofReal (2 * r ^ k)
  have hterm : ∀ k : ℕ,
      ∫⁻ ω in s, ENNReal.ofReal (lam ^ k * |Y ω| ^ (2 * k) / (k ! : ℝ)) ∂P ≤ a k * P s := by
    intro k
    cases k with
    | zero => simp [a, Measure.restrict_apply' (hm s hs)]
    | succ n =>
      have hconst :
          (fun ω ↦ ENNReal.ofReal (lam ^ (n + 1) * |Y ω| ^ (2 * (n + 1)) / ((n + 1)! : ℝ))) =
            fun ω ↦ ENNReal.ofReal (lam ^ (n + 1) / ((n + 1)! : ℝ)) *
              ENNReal.ofReal (|Y ω| ^ (2 * (n + 1))) := by
        ext ω; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      rw [hconst, lintegral_const_mul'' _ (hYabs.pow_const _).ennreal_ofReal]
      have hmom := h.setLIntegral_abs_rpow_le hm hY (p := ((2 * (n + 1) : ℕ) : ℝ))
        (by positivity) hs
      have hcongr :
          ∫⁻ ω in s, ENNReal.ofReal (|Y ω| ^ (2 * (n + 1))) ∂P =
            ∫⁻ ω in s, ENNReal.ofReal (|Y ω| ^ ((2 * (n + 1) : ℕ) : ℝ)) ∂P := by
        refine setLIntegral_congr_fun (hm s hs) fun ω _ ↦ ?_
        rw [Real.rpow_natCast]
      rw [hcongr]
      refine (mul_le_mul_of_nonneg_left hmom zero_le).trans_eq ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      dsimp [a]
      congr 2
      have hpowK : K ^ ((2 * (n + 1) : ℕ) : ℝ) = (K ^ 2) ^ (n + 1) := by
        rw [Real.rpow_natCast, pow_mul]
      have hgam : Real.Gamma (((2 * (n + 1) : ℕ) : ℝ) / 2 + 1) = ((n + 1)! : ℝ) := by
        rw [show ((2 * (n + 1) : ℕ) : ℝ) / 2 + 1 = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
          Real.Gamma_nat_eq_factorial]
      rw [hpowK, hgam]
      have hfac_ne : ((n + 1)! : ℝ) ≠ 0 := (Nat.cast_pos.2 (Nat.factorial_pos _)).ne'
      rw [mul_pow, div_mul_eq_mul_div, div_eq_iff hfac_ne]
      ring
  refine (tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_right]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  have hsum_succ : ∑' n : ℕ, a (n + 1) = ENNReal.ofReal (2 * (r / (1 - r))) := by
    have hgeom : HasSum (fun n : ℕ ↦ 2 * r ^ (n + 1)) (2 * (r / (1 - r))) := by
      have hg := ((hasSum_geometric_of_lt_one hr0 hr_lt).mul_left r).mul_left 2
      rw [show 2 * (r * (1 - r)⁻¹) = 2 * (r / (1 - r)) by ring] at hg
      exact hg.congr_fun fun n ↦ by ring
    rw [← hgeom.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom.summable]
    exact tsum_congr fun n ↦ by simp [a]
  rw [show a 0 = ENNReal.ofReal 1 by simp [a], hsum_succ,
    ← ENNReal.ofReal_add zero_le_one
      (mul_nonneg zero_le_two (div_nonneg hr0 (sub_nonneg.2 hr_lt.le)))]

/-- **Conditional Jin et al. (2019) Lemma 3, Part (i)** (`c = 6`): for `0 ≤ lam ≤ (6 * σ²)⁻¹`
and any `m`-measurable set `s`,
`∫⁻ ω in s, ofReal (exp (lam * ‖X ω‖ ^ 2)) ∂P ≤ ofReal (exp (lam * (6 * σ ^ 2))) * P s`. -/
theorem setLIntegral_exp_norm_sq_le {Ω H : Type*} {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {P : Measure Ω} (hm : m ≤ mΩ) {X : Ω → H} {σ : ℝ}
    (hX : AEMeasurable (fun ω ↦ ‖X ω‖) P)
    (h : ProbabilityTheory.HasCondSubWeibullTail m (fun ω ↦ ‖X ω‖) P 2 (σ / Real.sqrt 2) 2)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ (6 * σ ^ 2)⁻¹)
    {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫⁻ ω in s, ENNReal.ofReal (Real.exp (lam * ‖X ω‖ ^ 2)) ∂P ≤
      ENNReal.ofReal (Real.exp (lam * (6 * σ ^ 2))) * P s := by
  have hσ : 0 < σ := sigma_pos_of_norm_tail h
  have hK : (σ / Real.sqrt 2) ^ 2 = σ ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt zero_le_two]
  have hr1 : lam * (σ / Real.sqrt 2) ^ 2 ≤ 1 / 12 := by
    rw [hK]
    have hmul : lam * σ ^ 2 ≤ (6 * σ ^ 2)⁻¹ * σ ^ 2 :=
      mul_le_mul_of_nonneg_right hlam1 (sq_nonneg σ)
    have h16 : (6 * σ ^ 2)⁻¹ * σ ^ 2 = 1 / 6 := by field_simp [hσ.ne']
    linarith
  have hbase := setLIntegral_exp_mul_sq_le_of_tail hm hX h hlam0 (hr1.trans_lt (by norm_num)) hs
  refine hbase.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
  have hr0 : 0 ≤ lam * (σ / Real.sqrt 2) ^ 2 := by positivity
  have hden : 11 / 12 ≤ 1 - lam * (σ / Real.sqrt 2) ^ 2 := by linarith
  have hdiv : lam * (σ / Real.sqrt 2) ^ 2 / (1 - lam * (σ / Real.sqrt 2) ^ 2) ≤
      lam * (σ / Real.sqrt 2) ^ 2 / (11 / 12) :=
    div_le_div_of_nonneg_left hr0 (by norm_num) hden
  have h6 : 1 + 12 * (lam * (σ / Real.sqrt 2) ^ 2) = 1 + lam * (6 * σ ^ 2) := by
    rw [hK]; ring
  linarith [Real.add_one_le_exp (lam * (6 * σ ^ 2))]

/-- Exponential integrability of `exp (lam * ‖X‖ ^ 2)` for `0 ≤ lam ≤ (6 * σ ^ 2)⁻¹`. -/
theorem integrable_exp_norm_sq {Ω H : Type*} {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ)
    {X : Ω → H} {σ : ℝ} (hX : AEMeasurable (fun ω ↦ ‖X ω‖) P)
    (h : ProbabilityTheory.HasCondSubWeibullTail m (fun ω ↦ ‖X ω‖) P 2 (σ / Real.sqrt 2) 2)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ (6 * σ ^ 2)⁻¹) :
    Integrable (fun ω ↦ Real.exp (lam * ‖X ω‖ ^ 2)) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (lam * ‖X ω‖ ^ 2)) P :=
    (((hX.pow_const 2).const_mul lam).exp).aestronglyMeasurable
  have hset := setLIntegral_exp_norm_sq_le hm hX h hlam0 hlam1 MeasurableSet.univ
  rw [Measure.restrict_univ] at hset
  refine ⟨hmeas, ?_⟩
  have hfin : (∫⁻ ω, ‖Real.exp (lam * ‖X ω‖ ^ 2)‖ₑ ∂P) =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * ‖X ω‖ ^ 2)) ∂P :=
    lintegral_congr_ae (ae_of_all _ fun _ ↦ Real.eNorm_eq_ofReal (Real.exp_pos _).le)
  rw [HasFiniteIntegral, hfin]
  exact hset.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P Set.univ))

/-- Conditional MGF bound for `‖X‖ ^ 2` (`c = 6`):
`P[exp (lam * ‖X‖ ^ 2) | m] ≤ᵐ[P] exp (lam * (6 * σ ^ 2))` for `0 ≤ lam ≤ (6 * σ ^ 2)⁻¹`. -/
theorem condExp_exp_norm_sq_le {Ω H : Type*} {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ)
    {X : Ω → H} {σ : ℝ} (hX : AEMeasurable (fun ω ↦ ‖X ω‖) P)
    (h : ProbabilityTheory.HasCondSubWeibullTail m (fun ω ↦ ‖X ω‖) P 2 (σ / Real.sqrt 2) 2)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ (6 * σ ^ 2)⁻¹) :
    P[fun ω ↦ Real.exp (lam * ‖X ω‖ ^ 2) | m] ≤ᵐ[P]
      fun _ ↦ Real.exp (lam * (6 * σ ^ 2)) :=
  condExp_le_const_of_setLIntegral_le hm (fun _ ↦ (Real.exp_pos _).le)
    (integrable_exp_norm_sq hm hX h hlam0 hlam1) (Real.exp_pos _).le
    (fun _ hs ↦ setLIntegral_exp_norm_sq_le hm hX h hlam0 hlam1 hs)

/-- Conditional orthogonality: if `P[X | m] =ᵐ[P] 0`, `X ∈ L²(P)`, `w` is strongly
`m`-measurable, and `w ∈ L²(P)`, then `∫ ω, ⟪X ω, w ω⟫_ℝ ∂P = 0`. -/
theorem integral_inner_eq_zero_of_stronglyMeasurable_of_memLp {Ω H : Type*}
    {m mΩ : MeasurableSpace Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ) {X w : Ω → H}
    (hX_L2 : MemLp X 2 P) (hX_ce : P[X | m] =ᵐ[P] 0)
    (hw_meas : StronglyMeasurable[m] w) (hw_L2 : MemLp w 2 P) :
    ∫ ω, ⟪X ω, w ω⟫_ℝ ∂P = 0 := by
  have hint_sym : Integrable (fun ω ↦ ⟪w ω, X ω⟫_ℝ) P :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hw_L2 hX_L2)
  have hX_int : Integrable X P := hX_L2.integrable one_le_two
  have hpull : P[fun ω ↦ ⟪w ω, X ω⟫_ℝ | m] =ᵐ[P] fun ω ↦ ⟪w ω, P[X | m] ω⟫_ℝ :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hw_meas hint_sym hX_int
  have hce0 : P[fun ω ↦ ⟪w ω, X ω⟫_ℝ | m] =ᵐ[P] 0 := by
    filter_upwards [hpull, hX_ce] with ω hp hz
    rw [Pi.zero_apply, hp, hz, Pi.zero_apply, inner_zero_right]
  have hint0 : ∫ ω, ⟪w ω, X ω⟫_ℝ ∂P = 0 := by
    rw [← integral_condExp hm, integral_congr_ae hce0]
    simp only [Pi.zero_apply, integral_zero]
  simpa only [real_inner_comm] using hint0

private lemma exp_sub_le_cosh_two (y : ℝ) : Real.exp y - y ≤ Real.cosh (2 * y) := by
  have hid : 2 * Real.cosh (2 * y) - 2 * (Real.exp y - y) =
      (Real.exp y - 1) ^ 2 + (Real.exp (-2 * y) + 2 * y - 1) := by
    rw [Real.cosh_eq, show Real.exp (2 * y) = Real.exp y ^ 2 by
      rw [show 2 * y = y + y by ring, Real.exp_add, sq], show -(2 * y) = -2 * y by ring]
    ring
  have h1 : 0 ≤ (Real.exp y - 1) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ Real.exp (-2 * y) + 2 * y - 1 := by linarith [Real.add_one_le_exp (-2 * y)]
  linarith

private lemma two_pow_mul_factorial_sq_le_two_mul_factorial :
    ∀ m : ℕ, 2 ^ m * (m !) ^ 2 ≤ (2 * m)!
  | 0 => by simp
  | k + 1 => by
    have ih := two_pow_mul_factorial_sq_le_two_mul_factorial k
    have hfac1 : (2 * (k + 1))! = (2 * k + 2) * (2 * k + 1) * (2 * k)! := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ, mul_assoc]
    have hpow : 2 ^ (k + 1) * ((k + 1)!) ^ 2 =
        (2 * (k + 1) ^ 2) * (2 ^ k * (k !) ^ 2) := by
      rw [pow_succ, Nat.factorial_succ]; ring
    have hstep : 2 * (k + 1) ^ 2 ≤ (2 * k + 2) * (2 * k + 1) := by nlinarith
    rw [hpow, hfac1]
    exact Nat.mul_le_mul hstep ih

private lemma exists_zpow_two_le_and_lt {r : ℝ} (hr : 0 < r) :
    ∃ n : ℤ, (2 : ℝ) ^ n ≤ r ∧ r < (2 : ℝ) ^ (n + 1) := by
  by_cases hr1 : 1 ≤ r
  · have hex : ∃ k : ℕ, r < (2 : ℝ) ^ (k + 1) := by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt r one_lt_two
      exact ⟨k, hk.trans_le (pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self k)).le⟩
    classical
    have hn_lt : r < (2 : ℝ) ^ (Nat.find hex + 1) := Nat.find_spec hex
    have hn_le : (2 : ℝ) ^ (Nat.find hex) ≤ r := by
      cases hn : Nat.find hex with
      | zero => simpa using hr1
      | succ m =>
        by_contra hnot; push Not at hnot
        exact Nat.find_min hex (hn ▸ Nat.lt_succ_self m) hnot
    refine ⟨(Nat.find hex : ℤ), ?_, ?_⟩
    · simpa only [zpow_natCast] using hn_le
    · simpa only [← Int.natCast_succ, zpow_natCast] using hn_lt
  · push Not at hr1
    have hinv1 : 1 < r⁻¹ := (one_lt_inv₀ hr).2 hr1
    have hex : ∃ k : ℕ, r⁻¹ < (2 : ℝ) ^ (k + 1) := by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt r⁻¹ one_lt_two
      exact ⟨k, hk.trans_le (pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self k)).le⟩
    classical
    have hk_lt : r⁻¹ < (2 : ℝ) ^ (Nat.find hex + 1) := Nat.find_spec hex
    have hk_le : (2 : ℝ) ^ (Nat.find hex) ≤ r⁻¹ := by
      cases hk : Nat.find hex with
      | zero => simpa using hinv1.le
      | succ m =>
        by_contra hnot; push Not at hnot
        exact Nat.find_min hex (hk ▸ Nat.lt_succ_self m) hnot
    set k : ℕ := Nat.find hex
    have hr_gt : (2 : ℝ) ^ (-(k + 1 : ℤ)) < r := by
      rw [show -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
        inv_lt_comm₀ (pow_pos two_pos _) hr]
      exact hk_lt
    have hr_le : r ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
      rw [zpow_neg, zpow_natCast, le_inv_comm₀ hr (pow_pos two_pos _)]
      exact hk_le
    rcases hr_le.eq_or_lt with hr_eq | hr_lt
    · exact ⟨-(k : ℤ), hr_eq.ge, by rw [hr_eq]; exact zpow_lt_zpow_right₀ one_lt_two (by omega)⟩
    · exact ⟨-(k + 1 : ℤ), hr_gt.le, by
        rw [show -(k + 1 : ℤ) + 1 = -(k : ℤ) by ring]; exact hr_lt⟩

private lemma hasSum_cosh_even_odd (x : ℝ) :
    HasSum (fun m : ℕ ↦ (x ^ m + (-x) ^ m) / (2 * (m ! : ℝ))) (Real.cosh x) := by
  have h3 := ((hasSum_real_exp_series x).add (hasSum_real_exp_series (-x))).div_const 2
  rw [← Real.cosh_eq] at h3
  exact h3.congr_fun fun m ↦ by ring

private lemma cosh_term_nonneg (x : ℝ) (m : ℕ) :
    0 ≤ (x ^ m + (-x) ^ m) / (2 * (m ! : ℝ)) := by
  rcases Nat.even_or_odd m with hm | hm
  · rw [hm.neg_pow]
    obtain ⟨k, rfl⟩ := hm
    have hsq : 0 ≤ x ^ (k + k) := by rw [← two_mul, pow_mul]; exact pow_nonneg (sq_nonneg x) k
    positivity
  · rw [hm.neg_pow, add_neg_cancel, zero_div]

private lemma setLIntegral_cosh_two_inner_le {Ω H : Type*} {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : Measure Ω} (hm : m ≤ mΩ)
    {X w : Ω → H} {σ b : ℝ}
    (hXm : StronglyMeasurable X) (hw : StronglyMeasurable[m] w)
    (h : ProbabilityTheory.HasCondSubWeibullTail m (fun ω ↦ ‖X ω‖) P 2 (σ / Real.sqrt 2) 2)
    {S : Set Ω} (hS : MeasurableSet[m] S) (hwb : ∀ ω ∈ S, ‖w ω‖ ≤ b) :
    ∫⁻ ω in S, ENNReal.ofReal (Real.cosh (2 * ⟪X ω, w ω⟫_ℝ)) ∂P ≤
      ENNReal.ofReal (Real.exp (2 * σ ^ 2 * b ^ 2)) * P S := by
  have hX_norm : AEMeasurable (fun ω ↦ ‖X ω‖) P := hXm.norm.aemeasurable
  have hinner_meas : Measurable (fun ω ↦ 2 * ⟪X ω, w ω⟫_ℝ) :=
    measurable_const.mul (hXm.inner (hw.mono hm)).measurable
  have hser (ω : Ω) :
      ENNReal.ofReal (Real.cosh (2 * ⟪X ω, w ω⟫_ℝ)) =
        ∑' k : ℕ, ENNReal.ofReal
          (((2 * ⟪X ω, w ω⟫_ℝ) ^ k + (-(2 * ⟪X ω, w ω⟫_ℝ)) ^ k) / (2 * (k ! : ℝ))) := by
    have hhs := hasSum_cosh_even_odd (2 * ⟪X ω, w ω⟫_ℝ)
    rw [← hhs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ cosh_term_nonneg _ _) hhs.summable]
  have hmeas : ∀ k : ℕ,
      AEMeasurable (fun ω ↦ ENNReal.ofReal
        (((2 * ⟪X ω, w ω⟫_ℝ) ^ k + (-(2 * ⟪X ω, w ω⟫_ℝ)) ^ k) / (2 * (k ! : ℝ))))
        (P.restrict S) := fun k ↦ by
    have hm1 : AEMeasurable (fun ω ↦ 2 * ⟪X ω, w ω⟫_ℝ) (P.restrict S) :=
      hinner_meas.aemeasurable.restrict
    exact ((((hm1.pow_const k).add ((hm1.neg).pow_const k)).div_const _)).ennreal_ofReal
  rw [show ∫⁻ ω in S, ENNReal.ofReal (Real.cosh (2 * ⟪X ω, w ω⟫_ℝ)) ∂P =
      ∑' k : ℕ, ∫⁻ ω in S, ENNReal.ofReal
        (((2 * ⟪X ω, w ω⟫_ℝ) ^ k + (-(2 * ⟪X ω, w ω⟫_ℝ)) ^ k) / (2 * (k ! : ℝ))) ∂P from by
    simp_rw [hser]; exact lintegral_tsum hmeas]
  let u : ℝ := σ ^ 2 * b ^ 2
  let g : ℕ → ℝ≥0∞ := fun k ↦
    if k = 0 then ENNReal.ofReal 1
    else if Even k then ENNReal.ofReal (2 * u ^ (k / 2) / ((k / 2)! : ℝ))
    else 0
  have hterm : ∀ k : ℕ,
      ∫⁻ ω in S, ENNReal.ofReal
        (((2 * ⟪X ω, w ω⟫_ℝ) ^ k + (-(2 * ⟪X ω, w ω⟫_ℝ)) ^ k) / (2 * (k ! : ℝ))) ∂P ≤
        g k * P S := by
    intro k
    rcases Nat.even_or_odd k with hk | hk
    · obtain ⟨j, rfl⟩ := hk
      rw [← two_mul]
      cases j with
      | zero => simp [g, Measure.restrict_apply' (hm S hS)]
      | succ n =>
        set j := n + 1
        have h2j_ne : 2 * j ≠ 0 := by omega
        have heq_fn (ω : Ω) :
            ((2 * ⟪X ω, w ω⟫_ℝ) ^ (2 * j) + (-(2 * ⟪X ω, w ω⟫_ℝ)) ^ (2 * j)) /
                (2 * ((2 * j)! : ℝ)) =
              (2 * ⟪X ω, w ω⟫_ℝ) ^ (2 * j) / ((2 * j)! : ℝ) := by
          rw [(even_two_mul j).neg_pow]; ring
        have hpt : ∀ᵐ ω ∂(P.restrict S),
            ENNReal.ofReal
                (((2 * ⟪X ω, w ω⟫_ℝ) ^ (2 * j) + (-(2 * ⟪X ω, w ω⟫_ℝ)) ^ (2 * j)) /
                  (2 * ((2 * j)! : ℝ))) ≤
              ENNReal.ofReal ((2 * b) ^ (2 * j) / ((2 * j)! : ℝ)) *
                ENNReal.ofReal (‖X ω‖ ^ (2 * j)) := by
          filter_upwards [ae_restrict_mem (hm S hS)] with ω hω
          rw [heq_fn,
            ← ENNReal.ofReal_mul (div_nonneg ((even_two_mul j).pow_nonneg _) (by positivity))]
          refine ENNReal.ofReal_le_ofReal ?_
          have habs : |2 * ⟪X ω, w ω⟫_ℝ| ≤ 2 * b * ‖X ω‖ := by
            rw [abs_mul, abs_of_pos two_pos]
            calc
              2 * |⟪X ω, w ω⟫_ℝ| ≤ 2 * (‖X ω‖ * ‖w ω‖) :=
                mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
              _ ≤ 2 * (‖X ω‖ * b) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hwb ω hω) (norm_nonneg _)) zero_le_two
              _ = 2 * b * ‖X ω‖ := by ring
          have hpow : (2 * ⟪X ω, w ω⟫_ℝ) ^ (2 * j) ≤ (2 * b) ^ (2 * j) * ‖X ω‖ ^ (2 * j) := by
            rw [← (even_two_mul j).pow_abs]
            exact (pow_le_pow_left₀ (abs_nonneg _) habs (2 * j)).trans_eq (mul_pow _ _ _)
          exact (div_le_div_of_nonneg_right hpow (by positivity)).trans_eq (by ring)
        refine (lintegral_mono_ae hpt).trans ?_
        rw [lintegral_const_mul'' _ (hX_norm.restrict.pow_const _).ennreal_ofReal]
        have hmom := h.setLIntegral_abs_rpow_le hm hX_norm (p := ((2 * j : ℕ) : ℝ))
          (by positivity) hS
        have hcongr :
            ∫⁻ ω in S, ENNReal.ofReal (‖X ω‖ ^ (2 * j)) ∂P =
              ∫⁻ ω in S, ENNReal.ofReal (|‖X ω‖| ^ ((2 * j : ℕ) : ℝ)) ∂P := by
          refine setLIntegral_congr_fun (hm S hS) fun ω _ ↦ ?_
          rw [abs_of_nonneg (norm_nonneg (X ω)), Real.rpow_natCast]
        rw [hcongr]
        refine (mul_le_mul_of_nonneg_left hmom zero_le).trans ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        have hg_eq : g (2 * j) = ENNReal.ofReal (2 * u ^ j / (j ! : ℝ)) := by
          simp [g, h2j_ne, even_two_mul j, Nat.mul_div_right j two_pos]
        rw [hg_eq,
          ← ENNReal.ofReal_mul (div_nonneg ((even_two_mul j).pow_nonneg _) (by positivity))]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpowK : (σ / Real.sqrt 2) ^ ((2 * j : ℕ) : ℝ) = (σ ^ 2 / 2) ^ j := by
          rw [Real.rpow_natCast, pow_mul, div_pow, Real.sq_sqrt zero_le_two]
        have hgam : Real.Gamma (((2 * j : ℕ) : ℝ) / 2 + 1) = (j ! : ℝ) := by
          rw [show ((2 * j : ℕ) : ℝ) / 2 + 1 = (j : ℝ) + 1 by push_cast; ring,
            Real.Gamma_nat_eq_factorial]
        rw [hpowK, hgam]
        have hcomb :
            ((2 * b) ^ (2 * j) / ((2 * j)! : ℝ)) * (2 * (σ ^ 2 / 2) ^ j * (j ! : ℝ)) =
              2 * u ^ j * (2 ^ j * (j ! : ℝ) / ((2 * j)! : ℝ)) := by
          rw [mul_pow, show (2 : ℝ) ^ (2 * j) = (4 : ℝ) ^ j by rw [pow_mul]; norm_num,
            show b ^ (2 * j) = (b ^ 2) ^ j by rw [pow_mul]]
          dsimp [u]; rw [mul_pow, div_pow]
          have hdiv : (4 : ℝ) ^ j / (2 : ℝ) ^ j = 2 ^ j := by rw [← div_pow]; norm_num
          calc
            (4 : ℝ) ^ j * (b ^ 2) ^ j / ((2 * j)! : ℝ) * (2 * ((σ ^ 2) ^ j / 2 ^ j) * (j ! : ℝ))
                = 2 * ((σ ^ 2) ^ j * (b ^ 2) ^ j) *
                    (((4 : ℝ) ^ j / 2 ^ j) * (j ! : ℝ) / ((2 * j)! : ℝ)) := by ring
            _ = _ := by rw [hdiv]
        have hfac_nat : (2 : ℝ) ^ j * (j ! : ℝ) ^ 2 ≤ ((2 * j)! : ℝ) := by
          exact_mod_cast two_pow_mul_factorial_sq_le_two_mul_factorial j
        have hfac_div : (2 : ℝ) ^ j * (j ! : ℝ) / ((2 * j)! : ℝ) ≤ (j ! : ℝ)⁻¹ := by
          have h1 : (2 : ℝ) ^ j * (j ! : ℝ) * (j ! : ℝ) ≤ ((2 * j)! : ℝ) := by
            simpa [sq, mul_assoc] using hfac_nat
          rw [div_le_iff₀ (by positivity)]
          calc
            (2 : ℝ) ^ j * (j ! : ℝ) = (2 : ℝ) ^ j * (j ! : ℝ) * (j ! : ℝ) * (j ! : ℝ)⁻¹ := by
              field_simp [(Nat.cast_pos.2 (Nat.factorial_pos j)).ne']
            _ ≤ ((2 * j)! : ℝ) * (j ! : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (j ! : ℝ)⁻¹ * ((2 * j)! : ℝ) := mul_comm _ _
        rw [hcomb]
        exact (mul_le_mul_of_nonneg_left hfac_div (by positivity)).trans_eq (by ring)
    · have hzero : ∀ ω, ((2 * ⟪X ω, w ω⟫_ℝ) ^ k + (-(2 * ⟪X ω, w ω⟫_ℝ)) ^ k) /
          (2 * (k ! : ℝ)) = 0 := fun ω ↦ by rw [hk.neg_pow, add_neg_cancel, zero_div]
      simp [hzero]
  refine (tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_right]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  have heven : ∑' k : ℕ, g k = ∑' j : ℕ, g (2 * j) := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun (p : {j : ℕ // g (2 * j) ≠ 0}) ↦ 2 * p.1)
      (fun ⟨_, _⟩ ⟨_, _⟩ hab ↦ Subtype.ext (Nat.mul_left_cancel two_pos hab)) (fun m hm_ne ↦ ?_)
      (fun ⟨_, _⟩ ↦ rfl)
    rcases Nat.even_or_odd m with hm_ev | hm_od
    · obtain ⟨j, rfl⟩ := hm_ev; rw [← two_mul] at hm_ne ⊢; exact ⟨⟨j, hm_ne⟩, rfl⟩
    · exfalso
      have hne0 : m ≠ 0 := by rintro rfl; simp at hm_od
      simp [g, hne0, Nat.not_even_iff_odd.2 hm_od] at hm_ne
  rw [heven, tsum_eq_zero_add' CompleteLattice.summable]
  have hg0 : g (2 * 0) = ENNReal.ofReal 1 := by simp [g]
  have hsum_succ : ∑' n : ℕ, g (2 * (n + 1)) = ENNReal.ofReal (2 * (Real.exp u - 1)) := by
    have hhs_tail : HasSum (fun n : ℕ ↦ u ^ (n + 1) / ((n + 1)! : ℝ)) (Real.exp u - 1) := by
      simpa using (hasSum_nat_add_iff' 1).2 (hasSum_real_exp_series u)
    have hhs2 := hhs_tail.mul_left 2
    rw [← hhs2.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hhs2.summable]
    refine tsum_congr fun n ↦ ?_
    have h2ne : 2 * (n + 1) ≠ 0 := by omega
    simp only [g, h2ne, ↓reduceIte, even_two_mul, Nat.mul_div_right _ two_pos]
    congr 1; ring
  have hu0 : 0 ≤ u := by positivity
  rw [hg0, hsum_succ, ← ENNReal.ofReal_add zero_le_one
    (mul_nonneg zero_le_two (sub_nonneg.2 (Real.one_le_exp hu0)))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq : 0 ≤ (Real.exp u - 1) ^ 2 := sq_nonneg _
  have h2u : Real.exp u ^ 2 = Real.exp (2 * u) := by rw [sq, ← Real.exp_add, two_mul]
  have hle : 1 + 2 * (Real.exp u - 1) ≤ Real.exp (2 * u) := by nlinarith [hsq, h2u]
  simpa only [u, mul_assoc] using hle

/-- **Conditional Jin et al. (2019) Lemma 3, Part (ii)** (`c = 6`): for any `m`-measurable
`w : Ω → H` (without boundedness assumptions) and any `m`-measurable `A`,
`∫⁻ ω in A, ofReal (exp ⟪X ω, w ω⟫) ∂P ≤ ∫⁻ ω in A, ofReal (exp ((6 * σ)² * ‖w ω‖² / 2)) ∂P`. -/
theorem setLIntegral_exp_inner_le {Ω H : Type*} {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ) {X : Ω → H} {σ : ℝ}
    (hXm : StronglyMeasurable X) (hX_ce : P[X | m] =ᵐ[P] 0)
    (hX_tail : ProbabilityTheory.HasCondSubWeibullTail m (fun ω ↦ ‖X ω‖) P 2 (σ / Real.sqrt 2) 2)
    {w : Ω → H} (hw : StronglyMeasurable[m] w) {A : Set Ω} (hA : MeasurableSet[m] A) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp ⟪X ω, w ω⟫_ℝ) ∂P ≤
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp ((6 * σ) ^ 2 * ‖w ω‖ ^ 2 / 2)) ∂P := by
  have hX_L2 : MemLp X 2 P := HasCondSubWeibullTail.memLp_two hm hXm hX_tail
  have hw_norm_meas : Measurable[m] (fun ω ↦ ‖w ω‖) := hw.norm.measurable
  let A₀ : Set Ω := A ∩ {ω | w ω = 0}
  let Az : ℤ → Set Ω := fun n ↦ A ∩ {ω | (2 : ℝ) ^ n ≤ ‖w ω‖ ∧ ‖w ω‖ < (2 : ℝ) ^ (n + 1)}
  have hA₀ : MeasurableSet[m] A₀ := by
    refine hA.inter ?_
    rw [show {ω | w ω = 0} = (fun ω ↦ ‖w ω‖) ⁻¹' {0} by ext ω; simp [norm_eq_zero]]
    exact (measurableSet_singleton 0).preimage hw_norm_meas
  have hAz (n : ℤ) : MeasurableSet[m] (Az n) :=
    hA.inter (measurableSet_Ico.preimage hw_norm_meas)
  have hUnion : A = A₀ ∪ ⋃ n : ℤ, Az n := by
    ext ω
    constructor
    · intro hω
      rcases (norm_nonneg (w ω)).eq_or_lt with h0 | hpos
      · exact Or.inl ⟨hω, norm_eq_zero.1 h0.symm⟩
      · obtain ⟨n, hn1, hn2⟩ := exists_zpow_two_le_and_lt hpos
        exact Or.inr (Set.mem_iUnion.2 ⟨n, hω, hn1, hn2⟩)
    · rintro (⟨hω, _⟩ | hω)
      · exact hω
      · obtain ⟨n, hωn, _⟩ := Set.mem_iUnion.1 hω; exact hωn
  have hdisj₀ : Disjoint A₀ (⋃ n : ℤ, Az n) := by
    rw [Set.disjoint_left]
    intro ω hω₀ hωz
    obtain ⟨n, _, hn1, _⟩ := Set.mem_iUnion.1 hωz
    have hw0 : w ω = 0 := hω₀.2
    have h0 : ‖w ω‖ = 0 := by simp [hw0]
    linarith [zpow_pos (two_pos : (0 : ℝ) < 2) n]
  have hpair : Pairwise fun n₁ n₂ ↦ Disjoint (Az n₁) (Az n₂) := by
    intro n₁ n₂ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : (2 : ℝ) ^ (n₁ + 1) ≤ (2 : ℝ) ^ n₂ := zpow_le_zpow_right₀ one_le_two (by omega)
      linarith [h1.2.2, h2.2.1]
    · have hpow : (2 : ℝ) ^ (n₂ + 1) ≤ (2 : ℝ) ^ n₁ := zpow_le_zpow_right₀ one_le_two (by omega)
      linarith [h2.2.2, h1.2.1]
  have hA₀_eq :
      ∫⁻ ω in A₀, ENNReal.ofReal (Real.exp ⟪X ω, w ω⟫_ℝ) ∂P =
        ∫⁻ ω in A₀, ENNReal.ofReal (Real.exp ((6 * σ) ^ 2 * ‖w ω‖ ^ 2 / 2)) ∂P := by
    refine setLIntegral_congr_fun (hm A₀ hA₀) fun ω hω ↦ ?_
    have hw0 : w ω = 0 := hω.2
    simp [hw0]
  have hAz_le (n : ℤ) :
      ∫⁻ ω in Az n, ENNReal.ofReal (Real.exp ⟪X ω, w ω⟫_ℝ) ∂P ≤
        ∫⁻ ω in Az n, ENNReal.ofReal (Real.exp ((6 * σ) ^ 2 * ‖w ω‖ ^ 2 / 2)) ∂P := by
    let S := Az n
    have hS : MeasurableSet[m] S := hAz n
    let b : ℝ := (2 : ℝ) ^ (n + 1)
    have hb : 0 < b := zpow_pos two_pos (n + 1)
    have hwb : ∀ ω ∈ S, ‖w ω‖ ≤ b := fun ω hω ↦ hω.2.2.le
    have hcosh := setLIntegral_cosh_two_inner_le hm hXm hw hX_tail hS hwb
    have hw_ind_meas : StronglyMeasurable[m] (S.indicator w) := hw.indicator hS
    have hw_ind_L2 : MemLp (S.indicator w) 2 P :=
      MemLp.of_bound ((hw_ind_meas.mono hm).aestronglyMeasurable) b (ae_of_all _ fun ω ↦ by
        by_cases hω : ω ∈ S <;> simp [hω, hb.le, hwb])
    have hinner_on : IntegrableOn (fun ω ↦ ⟪X ω, w ω⟫_ℝ) S P := by
      have hsym : Integrable (fun ω ↦ ⟪S.indicator w ω, X ω⟫_ℝ) P :=
        memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hw_ind_L2 hX_L2)
      have hint : Integrable (fun ω ↦ ⟪X ω, S.indicator w ω⟫_ℝ) P := by
        simpa only [real_inner_comm] using hsym
      have hcongr : S.indicator (fun ω ↦ ⟪X ω, w ω⟫_ℝ) = fun ω ↦ ⟪X ω, S.indicator w ω⟫_ℝ := by
        ext ω; by_cases hω : ω ∈ S <;> simp [hω]
      rwa [← integrable_indicator_iff (hm S hS), hcongr]
    have hinner_zero : ∫ ω in S, ⟪X ω, w ω⟫_ℝ ∂P = 0 := by
      have h0 := integral_inner_eq_zero_of_stronglyMeasurable_of_memLp hm hX_L2 hX_ce
        hw_ind_meas hw_ind_L2
      have hcongr : (fun ω ↦ ⟪X ω, S.indicator w ω⟫_ℝ) =
          S.indicator (fun ω ↦ ⟪X ω, w ω⟫_ℝ) := by
        ext ω; by_cases hω : ω ∈ S <;> simp [hω]
      rwa [hcongr, integral_indicator (hm S hS)] at h0
    have hcosh_on : IntegrableOn (fun ω ↦ Real.cosh (2 * ⟪X ω, w ω⟫_ℝ)) S P := by
      have hm_cosh : AEStronglyMeasurable (fun ω ↦ Real.cosh (2 * ⟪X ω, w ω⟫_ℝ))
          (P.restrict S) :=
        (Real.continuous_cosh.comp (continuous_const_mul 2)).measurable.comp_aemeasurable
          ((hXm.inner (hw.mono hm)).measurable.aemeasurable.restrict) |>.aestronglyMeasurable
      refine ⟨hm_cosh, ?_⟩
      have hfin : ∫⁻ ω in S, ‖Real.cosh (2 * ⟪X ω, w ω⟫_ℝ)‖ₑ ∂P =
          ∫⁻ ω in S, ENNReal.ofReal (Real.cosh (2 * ⟪X ω, w ω⟫_ℝ)) ∂P :=
        setLIntegral_congr_fun (hm S hS) fun _ _ ↦ Real.eNorm_eq_ofReal (Real.cosh_pos _).le
      rw [HasFiniteIntegral, hfin]
      exact hcosh.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P S))
    have hexp_on : IntegrableOn (fun ω ↦ Real.exp ⟪X ω, w ω⟫_ℝ) S P := by
      have hm_exp : AEStronglyMeasurable (fun ω ↦ Real.exp ⟪X ω, w ω⟫_ℝ) (P.restrict S) :=
        Real.continuous_exp.measurable.comp_aemeasurable
          ((hXm.inner (hw.mono hm)).measurable.aemeasurable.restrict) |>.aestronglyMeasurable
      refine (hinner_on.norm.add hcosh_on).mono' hm_exp (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs]
      linarith [exp_sub_le_cosh_two ⟪X ω, w ω⟫_ℝ, le_abs_self ⟪X ω, w ω⟫_ℝ]
    have hint_le : ∫ ω in S, Real.exp ⟪X ω, w ω⟫_ℝ ∂P ≤
        ∫ ω in S, Real.cosh (2 * ⟪X ω, w ω⟫_ℝ) ∂P := by
      calc
        ∫ ω in S, Real.exp ⟪X ω, w ω⟫_ℝ ∂P
            ≤ ∫ ω in S, (⟪X ω, w ω⟫_ℝ + Real.cosh (2 * ⟪X ω, w ω⟫_ℝ)) ∂P :=
              integral_mono hexp_on (hinner_on.add hcosh_on) fun ω ↦ by
                linarith [exp_sub_le_cosh_two ⟪X ω, w ω⟫_ℝ]
        _ = (∫ ω in S, ⟪X ω, w ω⟫_ℝ ∂P) + ∫ ω in S, Real.cosh (2 * ⟪X ω, w ω⟫_ℝ) ∂P :=
              integral_add hinner_on hcosh_on
        _ = ∫ ω in S, Real.cosh (2 * ⟪X ω, w ω⟫_ℝ) ∂P := by rw [hinner_zero, zero_add]
    have hlint_le :
        ∫⁻ ω in S, ENNReal.ofReal (Real.exp ⟪X ω, w ω⟫_ℝ) ∂P ≤
          ENNReal.ofReal (Real.exp (2 * σ ^ 2 * b ^ 2)) * P S := by
      rw [← ofReal_integral_eq_lintegral_ofReal hexp_on (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      calc
        ENNReal.ofReal (∫ ω in S, Real.exp ⟪X ω, w ω⟫_ℝ ∂P)
            ≤ ENNReal.ofReal (∫ ω in S, Real.cosh (2 * ⟪X ω, w ω⟫_ℝ) ∂P) :=
              ENNReal.ofReal_le_ofReal hint_le
        _ = ∫⁻ ω in S, ENNReal.ofReal (Real.cosh (2 * ⟪X ω, w ω⟫_ℝ)) ∂P :=
              ofReal_integral_eq_lintegral_ofReal hcosh_on
                (ae_of_all _ fun _ ↦ (Real.cosh_pos _).le)
        _ ≤ ENNReal.ofReal (Real.exp (2 * σ ^ 2 * b ^ 2)) * P S := hcosh
    refine hlint_le.trans ?_
    rw [← setLIntegral_const S (ENNReal.ofReal (Real.exp (2 * σ ^ 2 * b ^ 2)))]
    refine setLIntegral_mono_ae' (hm S hS) (ae_of_all _ fun ω hω ↦ ?_)
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have hb_le : b ≤ 2 * ‖w ω‖ := by
      rw [show b = 2 * (2 : ℝ) ^ n by dsimp [b]; rw [zpow_add₀ two_ne_zero, zpow_one, mul_comm]]
      exact mul_le_mul_of_nonneg_left hω.2.1 zero_le_two
    have hbsq : b ^ 2 ≤ 4 * ‖w ω‖ ^ 2 := by
      linarith [pow_le_pow_left₀ hb.le hb_le 2]
    nlinarith [sq_nonneg σ, sq_nonneg ‖w ω‖]
  have hsplit (f : Ω → ℝ≥0∞) :
      ∫⁻ ω in A, f ω ∂P = ∫⁻ ω in A₀, f ω ∂P + ∑' n : ℤ, ∫⁻ ω in Az n, f ω ∂P := by
    conv_lhs => rw [hUnion]
    rw [Measure.restrict_union hdisj₀ (hm _ (MeasurableSet.iUnion fun n ↦ hAz n)),
      lintegral_add_measure, lintegral_iUnion (fun n ↦ hm _ (hAz n)) hpair f]
  rw [hsplit, hsplit, hA₀_eq]
  exact add_le_add le_rfl (tsum_le_tsum hAz_le)

/-- Scalar directional specialization of `setLIntegral_exp_inner_le` for any `lam : ℝ` and any
`m`-measurable direction `u` with `∀ ω, ‖u ω‖ ≤ 1`. -/
theorem setLIntegral_exp_mul_inner_le {Ω H : Type*} {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ) {X : Ω → H} {σ : ℝ}
    (hXm : StronglyMeasurable X) (hX_ce : P[X | m] =ᵐ[P] 0)
    (hX_tail : ProbabilityTheory.HasCondSubWeibullTail m (fun ω ↦ ‖X ω‖) P 2 (σ / Real.sqrt 2) 2)
    (lam : ℝ) {u : Ω → H} (hu : StronglyMeasurable[m] u) (hu_bd : ∀ ω, ‖u ω‖ ≤ 1)
    {A : Set Ω} (hA : MeasurableSet[m] A) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp (lam * ⟪X ω, u ω⟫_ℝ)) ∂P ≤
      ENNReal.ofReal (Real.exp (lam ^ 2 * (6 * σ) ^ 2 / 2)) * P A := by
  have h1 := setLIntegral_exp_inner_le hm hXm hX_ce hX_tail (hu.const_smul lam) hA
  have hcongr :
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (lam * ⟪X ω, u ω⟫_ℝ)) ∂P =
        ∫⁻ ω in A, ENNReal.ofReal (Real.exp ⟪X ω, lam • u ω⟫_ℝ) ∂P :=
    setLIntegral_congr_fun (hm A hA) fun _ _ ↦ by rw [inner_smul_right]
  rw [hcongr]
  refine h1.trans ?_
  rw [← setLIntegral_const A (ENNReal.ofReal (Real.exp (lam ^ 2 * (6 * σ) ^ 2 / 2)))]
  refine setLIntegral_mono_ae' (hm A hA) (ae_of_all _ fun ω _ ↦ ?_)
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have hnorm : ‖lam • u ω‖ ^ 2 ≤ lam ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hsq : ‖u ω‖ ^ 2 ≤ 1 := by
      have hle := hu_bd ω; have hn := norm_nonneg (u ω); nlinarith
    nlinarith [sq_nonneg lam]
  calc
    (6 * σ) ^ 2 * ‖(lam • u) ω‖ ^ 2 / 2
        ≤ (6 * σ) ^ 2 * lam ^ 2 / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)) zero_le_two
    _ = lam ^ 2 * (6 * σ) ^ 2 / 2 := by ring

/-- Integrability of `exp (lam * ⟪X ω, u ω⟫_ℝ)` for any `lam : ℝ` and bounded `m`-measurable `u`. -/
theorem integrable_exp_mul_inner {Ω H : Type*} {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ) {X : Ω → H} {σ : ℝ}
    (hXm : StronglyMeasurable X) (hX_ce : P[X | m] =ᵐ[P] 0)
    (hX_tail : ProbabilityTheory.HasCondSubWeibullTail m (fun ω ↦ ‖X ω‖) P 2 (σ / Real.sqrt 2) 2)
    (lam : ℝ) {u : Ω → H} (hu : StronglyMeasurable[m] u) (hu_bd : ∀ ω, ‖u ω‖ ≤ 1) :
    Integrable (fun ω ↦ Real.exp (lam * ⟪X ω, u ω⟫_ℝ)) P := by
  have hm_exp : AEStronglyMeasurable (fun ω ↦ Real.exp (lam * ⟪X ω, u ω⟫_ℝ)) P :=
    (Real.continuous_exp.comp (continuous_const_mul lam)).measurable.comp_aemeasurable
      (hXm.inner (hu.mono hm)).measurable.aemeasurable |>.aestronglyMeasurable
  have hset := setLIntegral_exp_mul_inner_le hm hXm hX_ce hX_tail lam hu hu_bd MeasurableSet.univ
  rw [Measure.restrict_univ] at hset
  refine ⟨hm_exp, ?_⟩
  have hfin : (∫⁻ ω, ‖Real.exp (lam * ⟪X ω, u ω⟫_ℝ)‖ₑ ∂P) =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * ⟪X ω, u ω⟫_ℝ)) ∂P :=
    lintegral_congr_ae (ae_of_all _ fun _ ↦ Real.eNorm_eq_ofReal (Real.exp_pos _).le)
  rw [HasFiniteIntegral, hfin]
  exact hset.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P Set.univ))

/-- Conditional Jin et al. (2019) Lemma 3 directional sub-Gaussian MGF bound (`c = 6`):
`P[exp (lam * ⟪X, u⟫) | m] ≤ᵐ[P] exp (lam ^ 2 * (6 * σ) ^ 2 / 2)`. -/
theorem condExp_exp_mul_inner_le {Ω H : Type*} {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ) {X : Ω → H} {σ : ℝ}
    (hXm : StronglyMeasurable X) (hX_ce : P[X | m] =ᵐ[P] 0)
    (hX_tail : ProbabilityTheory.HasCondSubWeibullTail m (fun ω ↦ ‖X ω‖) P 2 (σ / Real.sqrt 2) 2)
    (lam : ℝ) {u : Ω → H} (hu : StronglyMeasurable[m] u) (hu_bd : ∀ ω, ‖u ω‖ ≤ 1) :
    P[fun ω ↦ Real.exp (lam * ⟪X ω, u ω⟫_ℝ) | m] ≤ᵐ[P]
      fun _ ↦ Real.exp (lam ^ 2 * (6 * σ) ^ 2 / 2) :=
  condExp_le_const_of_setLIntegral_le hm (fun _ ↦ (Real.exp_pos _).le)
    (integrable_exp_mul_inner hm hXm hX_ce hX_tail lam hu hu_bd) (Real.exp_pos _).le
    (fun _ hs ↦ setLIntegral_exp_mul_inner_le hm hXm hX_ce hX_tail lam hu hu_bd hs)

end ConditionalJinEtAlLemma3

/-! ### Assumption Implications (Assumptions 3/9 → 2/8 and 5/11 → 4/10) -/

section AssumptionImplications

private lemma integrable_and_integral_sq_le_of_exp_mgf_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → ℝ} {M : ℝ} (hM : 0 < M)
    (hmgf : ∀ s : ℝ, 0 ≤ s → s ≤ (M ^ 2)⁻¹ →
      Integrable (fun ω ↦ Real.exp (s * G ω ^ 2)) P ∧
      ∫ ω, Real.exp (s * G ω ^ 2) ∂P ≤ Real.exp (s * M ^ 2)) :
    Integrable (fun ω ↦ G ω ^ 2) P ∧ ∫ ω, G ω ^ 2 ∂P ≤ M ^ 2 := by
  have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
  set s₀ : ℝ := (M ^ 2)⁻¹
  have hs₀ : 0 < s₀ := inv_pos.2 hM2
  have hs₀_inv : 0 < s₀⁻¹ := inv_pos.2 hs₀
  have hint₀ : Integrable (fun ω ↦ Real.exp (s₀ * G ω ^ 2)) P := (hmgf s₀ hs₀.le le_rfl).1
  have hae_meas : AEMeasurable (fun ω ↦ G ω ^ 2) P := by
    have hfun : (fun ω ↦ G ω ^ 2) =
        fun ω ↦ s₀⁻¹ * Real.log (Real.exp (s₀ * G ω ^ 2)) := by
      ext ω; rw [Real.log_exp, inv_mul_cancel_left₀ hs₀.ne']
    rw [hfun]
    exact (hint₀.aemeasurable.log).const_mul s₀⁻¹
  have hint_sq : Integrable (fun ω ↦ G ω ^ 2) P := by
    refine (hint₀.const_mul s₀⁻¹).mono' hae_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hexp : s₀ * G ω ^ 2 ≤ Real.exp (s₀ * G ω ^ 2) := by
      linarith [Real.add_one_le_exp (s₀ * G ω ^ 2)]
    calc
      G ω ^ 2 = s₀⁻¹ * (s₀ * G ω ^ 2) := (inv_mul_cancel_left₀ hs₀.ne' _).symm
      _ ≤ s₀⁻¹ * Real.exp (s₀ * G ω ^ 2) := mul_le_mul_of_nonneg_left hexp hs₀_inv.le
  have hbound_s : ∀ s ∈ Set.Ioo (0 : ℝ) s₀,
      ∫ ω, G ω ^ 2 ∂P ≤ M ^ 2 / (1 - s * M ^ 2) := by
    intro s hs
    have hs_pos : 0 < s := hs.1
    have hs_lt : s < s₀ := hs.2
    have h_s := hmgf s hs_pos.le hs_lt.le
    have hpt : ∀ ω, G ω ^ 2 ≤ (Real.exp (s * G ω ^ 2) - 1) / s := fun ω ↦ by
      have hexp := Real.add_one_le_exp (s * G ω ^ 2)
      rw [le_div_iff₀ hs_pos]; linarith
    have hint_rhs : Integrable (fun ω ↦ (Real.exp (s * G ω ^ 2) - 1) / s) P :=
      (h_s.1.sub (integrable_const 1)).div_const s
    have hmono := integral_mono hint_sq hint_rhs hpt
    rw [integral_div, integral_sub h_s.1 (integrable_const 1), integral_const,
      probReal_univ, one_smul] at hmono
    have hu_lt : s * M ^ 2 < 1 := (lt_div_iff₀ hM2).1 (by simpa only [one_div] using hs_lt)
    have h1u : 0 < 1 - s * M ^ 2 := sub_pos.2 hu_lt
    have hexp_inv : Real.exp (s * M ^ 2) ≤ (1 - s * M ^ 2)⁻¹ := by
      have hneg := Real.add_one_le_exp (-(s * M ^ 2))
      rw [Real.exp_neg] at hneg
      have hinv := inv_anti₀ h1u (by linarith : 1 - s * M ^ 2 ≤ (Real.exp (s * M ^ 2))⁻¹)
      rwa [inv_inv] at hinv
    have h1 : (∫ ω, Real.exp (s * G ω ^ 2) ∂P - 1) / s ≤ (Real.exp (s * M ^ 2) - 1) / s :=
      div_le_div_of_nonneg_right (sub_le_sub_right h_s.2 1) hs_pos.le
    have h2 : (Real.exp (s * M ^ 2) - 1) / s ≤ ((1 - s * M ^ 2)⁻¹ - 1) / s :=
      div_le_div_of_nonneg_right (sub_le_sub_right hexp_inv 1) hs_pos.le
    have halg : ((1 - s * M ^ 2)⁻¹ - 1) / s = M ^ 2 / (1 - s * M ^ 2) := by
      field_simp [hs_pos.ne', h1u.ne']; ring
    exact hmono.trans (h1.trans (h2.trans_eq halg))
  have htend : Tendsto (fun s : ℝ ↦ M ^ 2 / (1 - s * M ^ 2)) (𝓝[>] 0) (𝓝 (M ^ 2)) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ M ^ 2 / (1 - s * M ^ 2)) 0 :=
      continuousAt_const.div (continuousAt_const.sub (continuousAt_id.mul continuousAt_const))
        (by norm_num)
    have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using hlim
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∫ ω, G ω ^ 2 ∂P ≤ M ^ 2 / (1 - s * M ^ 2) :=
    eventually_of_mem (Ioo_mem_nhdsGT hs₀) hbound_s
  exact ⟨hint_sq, ge_of_tendsto htend hev⟩

/-- **Assumption 3 / 9 implies Assumption 2 / 8** with the same constants `(ΔBar, σ)`:
`HasSubgaussianDriftNoise P ℱ xBar z ΔBar σ` implies `HasBoundedSecondMoments P xBar z ΔBar σ`. -/
theorem HasSubgaussianDriftNoise.hasBoundedSecondMoments {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {xBar z : ℕ → Ω → H} {ΔBar σ : ℝ}
    (hz : ∀ t, Measurable (fun ω ↦ ‖z t ω‖))
    (h : HasSubgaussianDriftNoise P ℱ xBar z ΔBar σ) :
    HasBoundedSecondMoments P xBar z ΔBar σ := by
  rcases h with ⟨hΔ_pos, hσ_pos, hdrift, hnoise⟩
  refine ⟨hΔ_pos, hσ_pos, fun t ↦ ?_⟩
  have hdrift_t := integrable_and_integral_sq_le_of_exp_mgf_le hΔ_pos fun s hs0 hs1 ↦ by
    have hpair := hdrift t s hs0 hs1
    refine ⟨hpair.1, ?_⟩
    rw [← integral_condExp (ℱ.le t)]
    exact (integral_mono_ae integrable_condExp (integrable_const _) hpair.2).trans_eq (by simp)
  have htail_t := hasCondSubWeibullTail_norm_of_condExp_indicator_le (ℱ.le t) (hz t) hσ_pos
    (hnoise t)
  exact ⟨hdrift_t.1, hdrift_t.2, integrable_norm_sq (ℱ.le t) (hz t).aemeasurable htail_t,
    integral_norm_sq_le_one (ℱ.le t) (hz t).aemeasurable htail_t⟩

/-- **Assumption 5 / 11 implies Assumption 4 / 10** with the same constants `(μHat, ΔBar, σ)`:
`HasFuncGapSubgaussian P ℱ gradf z xBar μHat ΔBar σ` implies
`HasFuncGapSecondMoments P gradf z xBar μHat ΔBar σ`. -/
theorem HasFuncGapSubgaussian.hasFuncGapSecondMoments {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {μ L γ μHat ΔBar σ : ℝ} {f : Ω → ℕ → H → H → ℝ} {gradf : Ω → ℕ → H → H → H}
    {r₀ : H → EReal} {x xBar z : ℕ → Ω → H}
    (hf : ∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y))
    (hr : InGamma0 r₀) (hγ0 : 0 ≤ γ) (hγμ : γ < μ)
    (hγ : ∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ t ω, xBar t ω = eqPoint (f ω t) r₀)
    (hsf : IsStochasticFramework P ℱ x xBar z)
    (h : HasFuncGapSubgaussian P ℱ gradf z xBar μHat ΔBar σ) :
    HasFuncGapSecondMoments P gradf z xBar μHat ΔBar σ := by
  rcases h with ⟨hμHat_pos, hΔ_pos, hσ_pos, hbdd, hdrift, hnoise⟩
  have hxBar_meas : ∀ t : ℕ, Measurable (xBar t) := fun t ↦
    ((hsf.stronglyMeasurable_xBar t).mono (ℱ.le t)).measurable
  have hz_sm : ∀ t : ℕ, StronglyMeasurable (z t) := fun t ↦
    (hsf.isMartingaleDifference.stronglyMeasurable_succ t).mono (ℱ.le (t + 1))
  have hnoise_tail : ∀ i t : ℕ, i < t →
      ProbabilityTheory.HasCondSubWeibullTail (futSigma mΩ ℱ xBar i t)
        (fun ω ↦ ‖z i ω‖) P 2 (σ / Real.sqrt 2) 2 := fun i t hit ↦
    hasCondSubWeibullTail_norm_of_condExp_indicator_le (futSigma_le (hxBar_meas t))
      (hz_sm i).norm.measurable hσ_pos (hnoise i t hit).2.2
  have hdrift_sec : ∀ i t : ℕ, i < t →
      Integrable (fun ω ↦ gradDrift (gradf ω) i t ^ 2) P ∧
        ∫ ω, gradDrift (gradf ω) i t ^ 2 ∂P ≤ (μHat * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2 := by
    intro i t hit
    have hti : (0 : ℝ) < (t : ℝ) - (i : ℝ) := sub_pos.2 (Nat.cast_lt.2 hit)
    exact integrable_and_integral_sq_le_of_exp_mgf_le (by positivity) (hdrift i t hit)
  have hxBar_L2 : ∀ t : ℕ, MemLp (xBar t) 2 P := by
    intro t
    have h0_sm : StronglyMeasurable[⊥] (xBar 0) := by
      rw [← hsf.filtration_zero]; exact hsf.stronglyMeasurable_xBar 0
    obtain ⟨c₀, hc₀⟩ := stronglyMeasurable_bot_iff.1 h0_sm
    have h0_L2 : MemLp (xBar 0) 2 P := by rw [hc₀]; exact memLp_const c₀
    cases t with
    | zero => exact h0_L2
    | succ k =>
      have h0_lt : 0 < k + 1 := Nat.succ_pos k
      have hG_int := (hdrift_sec 0 (k + 1) h0_lt).1
      have hμγ : 0 < μ - γ := sub_pos.2 hγμ
      have hsub_meas : AEStronglyMeasurable (fun ω ↦ xBar (k + 1) ω - xBar 0 ω) P :=
        (((hsf.stronglyMeasurable_xBar (k + 1)).mono (ℱ.le (k + 1))).sub
          ((hsf.stronglyMeasurable_xBar 0).mono (ℱ.le 0))).aestronglyMeasurable
      have hsub_L2 : MemLp (fun ω ↦ xBar (k + 1) ω - xBar 0 ω) 2 P := by
        rw [memLp_two_iff_integrable_sq_norm hsub_meas]
        refine (hG_int.const_mul (((μ - γ)⁻¹) ^ 2)).mono'
          (hsub_meas.norm.pow 2) (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hlem := mul_norm_eqPoint_sub_le_gradDrift (hf ω) hr hγ0 hγμ (hγ ω)
          (hbdd ω 0 (k + 1) h0_lt)
        rw [← hxBar 0 ω, ← hxBar (k + 1) ω] at hlem
        have hnorm : ‖xBar (k + 1) ω - xBar 0 ω‖ ≤
            (μ - γ)⁻¹ * gradDrift (gradf ω) 0 (k + 1) := by
          rw [norm_sub_rev, ← div_eq_inv_mul]
          exact (le_div_iff₀ hμγ).2 (by simpa only [mul_comm] using hlem)
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have hadd : xBar (k + 1) = (fun ω ↦ xBar (k + 1) ω - xBar 0 ω) + xBar 0 := by ext ω; simp
      rw [hadd]
      exact hsub_L2.add h0_L2
  refine ⟨hμHat_pos, hΔ_pos, hσ_pos, hbdd, fun t ↦ ?_, fun i t hit ↦ ?_⟩
  · have htail := hnoise_tail t (t + 1) (Nat.lt_succ_self t)
    have hfut : futSigma mΩ ℱ xBar t (t + 1) ≤ mΩ := futSigma_le (hxBar_meas (t + 1))
    exact ⟨integrable_norm_sq hfut (hz_sm t).norm.aemeasurable htail,
      integral_norm_sq_le_one hfut (hz_sm t).norm.aemeasurable htail⟩
  · have hfut : futSigma mΩ ℱ xBar i t ≤ mΩ := futSigma_le (hxBar_meas t)
    have htail := hnoise_tail i t hit
    have hz_L2 : MemLp (z i) 2 P := HasCondSubWeibullTail.memLp_two hfut (hz_sm i) htail
    have hxBar_fut : StronglyMeasurable[futSigma mΩ ℱ xBar i t] (xBar t) :=
      stronglyMeasurable_xBar_futSigma ℱ xBar i t
    have hint_in : Integrable (fun ω ↦ ⟪z i ω, xBar t ω⟫_ℝ) P := by
      have hsym : Integrable (fun ω ↦ ⟪xBar t ω, z i ω⟫_ℝ) P :=
        memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (hxBar_L2 t) hz_L2)
      simpa only [real_inner_comm] using hsym
    have hzero := integral_inner_eq_zero_of_stronglyMeasurable_of_memLp hfut hz_L2
      (hnoise i t hit).2.1 hxBar_fut (hxBar_L2 t)
    exact ⟨(hdrift_sec i t hit).1, (hdrift_sec i t hit).2, hint_in, hzero⟩

end AssumptionImplications

/-! ### Remark 1 (`rem:subg`): Bounded and Coordinate-Wise Sub-Gaussian Vectors -/

section Remark1

private lemma lintegral_finset_sum_ae {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    ∫⁻ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫⁻ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    rw [lintegral_add_left' (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Remark 1 (`rem:subg`), bounded drift**: if `‖d ω‖ ≤ Δ` `P`-a.e., then `‖d‖ ^ 2` is
conditionally sub-exponential given `m` with parameter `Δ ^ 2`. -/
theorem condExp_exp_sq_le_of_norm_le {Ω H : Type*} {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ)
    {d : Ω → H} {Δ : ℝ} (hd : AEMeasurable (fun ω ↦ ‖d ω‖) P)
    (hbdd : ∀ᵐ ω ∂P, ‖d ω‖ ≤ Δ) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun ω ↦ Real.exp (s * ‖d ω‖ ^ 2)) P ∧
      P[fun ω ↦ Real.exp (s * ‖d ω‖ ^ 2) | m] ≤ᵐ[P] fun _ ↦ Real.exp (s * Δ ^ 2) := by
  have hae : ∀ᵐ ω ∂P, Real.exp (s * ‖d ω‖ ^ 2) ≤ Real.exp (s * Δ ^ 2) := by
    filter_upwards [hbdd] with ω hω
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hω 2) hs)
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (s * ‖d ω‖ ^ 2)) P :=
    (((hd.pow_const 2).const_mul s).exp).aestronglyMeasurable
  have hint : Integrable (fun ω ↦ Real.exp (s * ‖d ω‖ ^ 2)) P := by
    refine (integrable_const (Real.exp (s * Δ ^ 2))).mono' hmeas ?_
    filter_upwards [hae] with ω hω
    rwa [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hmono := condExp_mono hint (integrable_const (Real.exp (s * Δ ^ 2))) hae (m := m)
  rw [condExp_const hm] at hmono
  exact ⟨hint, hmono⟩

/-- **Remark 1 (`rem:subg`), bounded noise**: if `‖z ω‖ ≤ σ / 2` `P`-a.e. (`σ > 0`), then `z`
satisfies the conditional norm tail `P(‖z‖ ≥ τ | m) ≤ 2 exp (-2 τ² / σ²)` for all `τ > 0`. -/
theorem condExp_indicator_norm_le_of_norm_le {Ω H : Type*} {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ)
    {z : Ω → H} {σ : ℝ} (hz : Measurable (fun ω ↦ ‖z ω‖)) (hσ : 0 < σ)
    (hbdd : ∀ᵐ ω ∂P, ‖z ω‖ ≤ σ / 2) {τ : ℝ} (hτ : 0 < τ) :
    P[{ω | τ ≤ ‖z ω‖}.indicator (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[P]
      fun _ ↦ 2 * Real.exp (-2 * τ ^ 2 / σ ^ 2) := by
  have hA : MeasurableSet {ω | τ ≤ ‖z ω‖} := measurableSet_Ici.preimage hz
  have hint : Integrable ({ω | τ ≤ ‖z ω‖}.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hA
  by_cases hτ_gt : σ / 2 < τ
  · have hae0 : ({ω | τ ≤ ‖z ω‖}.indicator (fun _ ↦ (1 : ℝ))) =ᵐ[P] 0 := by
      filter_upwards [hbdd] with ω hω
      simp [not_le.2 (hω.trans_lt hτ_gt)]
    have hce0 : P[{ω | τ ≤ ‖z ω‖}.indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[P] 0 :=
      (condExp_congr_ae hae0).trans (by rw [condExp_zero])
    filter_upwards [hce0] with ω hω
    rw [hω, Pi.zero_apply]; positivity
  · push Not at hτ_gt
    have hae1 : ({ω | τ ≤ ‖z ω‖}.indicator (fun _ ↦ (1 : ℝ))) ≤ᵐ[P] fun _ ↦ (1 : ℝ) :=
      ae_of_all _ fun ω ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω
    have hce1 : P[{ω | τ ≤ ‖z ω‖}.indicator (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[P] fun _ ↦ (1 : ℝ) := by
      have hmono := condExp_mono hint (integrable_const (1 : ℝ)) hae1 (m := m)
      rwa [condExp_const hm] at hmono
    have hexp_half : (1 : ℝ) ≤ 2 * Real.exp (-1 / 2) := by
      have hexp1 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
      have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
      have hle2 : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hneg : Real.exp (-1 / 2) = (Real.exp (1 / 2))⁻¹ := by rw [← Real.exp_neg]; norm_num
      rw [hneg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]
      exact hle2
    have hmono_exp : (-1 : ℝ) / 2 ≤ -2 * τ ^ 2 / σ ^ 2 := by
      have hsq : τ ^ 2 ≤ (σ / 2) ^ 2 := pow_le_pow_left₀ hτ.le hτ_gt 2
      have hdiv : 2 * τ ^ 2 / σ ^ 2 ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hσ) two_pos]; linarith
      rw [show (-1 : ℝ) / 2 = -(1 / 2) by ring, show -2 * τ ^ 2 / σ ^ 2 = -(2 * τ ^ 2 / σ ^ 2) by
        ring, neg_le_neg_iff]
      exact hdiv
    have hle_rhs : (1 : ℝ) ≤ 2 * Real.exp (-2 * τ ^ 2 / σ ^ 2) :=
      hexp_half.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hmono_exp) zero_le_two)
    filter_upwards [hce1] with ω hω; exact hω.trans hle_rhs

/-- Conditional sub-Gaussian MGF implies conditional two-sided tail bound for a scalar variable. -/
theorem condExp_indicator_abs_le_of_subgaussian_mgf {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ} {K : ℝ}
    (hY : Measurable Y) (hK : 0 < K)
    (hmgf : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * Y ω)) P ∧
      P[fun ω ↦ Real.exp (t * Y ω) | m] ≤ᵐ[P] fun _ ↦ Real.exp (t ^ 2 * K ^ 2 / 2))
    {τ : ℝ} (hτ : 0 < τ) :
    P[{ω | τ ≤ |Y ω|}.indicator (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[P]
      fun _ ↦ 2 * Real.exp (-τ ^ 2 / (2 * K ^ 2)) := by
  set t : ℝ := τ / K ^ 2
  have ht : 0 ≤ t := by positivity
  have hA : MeasurableSet {ω | τ ≤ |Y ω|} :=
    measurableSet_Ici.preimage (continuous_abs.measurable.comp hY)
  have hint_ind : Integrable ({ω | τ ≤ |Y ω|}.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hA
  have hp := hmgf t
  have hn := hmgf (-t)
  have hpt : ∀ ω, ({ω | τ ≤ |Y ω|}.indicator (fun _ ↦ (1 : ℝ))) ω ≤
      Real.exp (-t * τ) * (Real.exp (t * Y ω) + Real.exp (-t * Y ω)) := fun ω ↦ by
    by_cases hω : τ ≤ |Y ω|
    · simp only [Set.indicator, Set.mem_ofPred_eq, hω, ↓reduceIte]
      rcases le_total 0 (Y ω) with hy | hy
      · have hle : τ ≤ Y ω := by rwa [abs_of_nonneg hy] at hω
        have h1 : 1 ≤ Real.exp (-t * τ) * Real.exp (t * Y ω) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
        have h2 : 0 ≤ Real.exp (-t * τ) * Real.exp (-t * Y ω) := by positivity
        linarith
      · have hle : τ ≤ -Y ω := by rwa [abs_of_nonpos hy] at hω
        have h1 : 1 ≤ Real.exp (-t * τ) * Real.exp (-t * Y ω) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
        have h2 : 0 ≤ Real.exp (-t * τ) * Real.exp (t * Y ω) := by positivity
        linarith
    · simp only [Set.indicator, Set.mem_ofPred_eq, hω, ↓reduceIte]; positivity
  have hsum_int : Integrable (fun ω ↦ Real.exp (-t * τ) *
      (Real.exp (t * Y ω) + Real.exp (-t * Y ω))) P :=
    (hp.1.add hn.1).const_mul _
  have hmono := condExp_mono hint_ind hsum_int (ae_of_all _ hpt) (m := m)
  have hlin : P[fun ω ↦ Real.exp (-t * τ) * (Real.exp (t * Y ω) + Real.exp (-t * Y ω)) | m] =ᵐ[P]
      fun ω ↦ Real.exp (-t * τ) *
        (P[fun ω ↦ Real.exp (t * Y ω) | m] ω + P[fun ω ↦ Real.exp (-t * Y ω) | m] ω) := by
    have hsm :
        P[fun ω ↦ Real.exp (-t * τ) * (Real.exp (t * Y ω) + Real.exp (-t * Y ω)) | m] =ᵐ[P]
          fun ω ↦ Real.exp (-t * τ) *
            P[fun ω ↦ Real.exp (t * Y ω) + Real.exp (-t * Y ω) | m] ω :=
      condExp_smul (Real.exp (-t * τ)) (fun ω ↦ Real.exp (t * Y ω) + Real.exp (-t * Y ω)) m
    have hadd :
        P[fun ω ↦ Real.exp (t * Y ω) + Real.exp (-t * Y ω) | m] =ᵐ[P]
          fun ω ↦ P[fun ω ↦ Real.exp (t * Y ω) | m] ω + P[fun ω ↦ Real.exp (-t * Y ω) | m] ω :=
      condExp_add hp.1 hn.1 m
    filter_upwards [hsm, hadd] with ω hs ha
    rw [hs, ha]
  filter_upwards [hmono, hlin, hp.2, hn.2] with ω hmω hlω hpω hnω
  have hnω' : P[fun ω' ↦ Real.exp (-t * Y ω') | m] ω ≤ Real.exp (t ^ 2 * K ^ 2 / 2) :=
    hnω.trans_eq (by congr 2; ring)
  have hbound : Real.exp (-t * τ) *
      (P[fun ω' ↦ Real.exp (t * Y ω') | m] ω + P[fun ω' ↦ Real.exp (-t * Y ω') | m] ω) ≤
      Real.exp (-t * τ) * (2 * Real.exp (t ^ 2 * K ^ 2 / 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have halg : Real.exp (-t * τ) * (2 * Real.exp (t ^ 2 * K ^ 2 / 2)) =
      2 * Real.exp (-τ ^ 2 / (2 * K ^ 2)) := by
    rw [mul_left_comm, ← Real.exp_add]; congr 2; dsimp [t]; field_simp [hK.ne']; ring
  exact (hmω.trans hlω.le).trans (hbound.trans_eq halg)

/-- Conditional MGF bound on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) from coordinate-wise conditional
sub-Gaussian tails: at `lam = (16 * d * K²)⁻¹`, `P[exp (lam * ‖X‖²) | m] ≤ᵐ 9 / 7` (hence `≤ 2`). -/
theorem condExp_exp_norm_sq_le_of_coord_tail {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ) {d : ℕ} (hd : 0 < d)
    {X : Ω → EuclideanSpace ℝ (Fin d)} {K : ℝ} (hX : Measurable X) (hK : 0 < K)
    (hcoord : ∀ j : Fin d, ∀ τ : ℝ, 0 < τ →
      P[{ω | τ ≤ |X ω j|}.indicator (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[P]
        fun _ ↦ 2 * Real.exp (-τ ^ 2 / (2 * K ^ 2))) :
    let lam : ℝ := (16 * (d : ℝ) * K ^ 2)⁻¹
    Integrable (fun ω ↦ Real.exp (lam * ‖X ω‖ ^ 2)) P ∧
      P[fun ω ↦ Real.exp (lam * ‖X ω‖ ^ 2) | m] ≤ᵐ[P] fun _ ↦ (9 / 7 : ℝ) := by
  intro lam
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  have hlam_pos : 0 < lam := by positivity
  have hjensen : ∀ ω, Real.exp (lam * ‖X ω‖ ^ 2) ≤
      (d : ℝ)⁻¹ * ∑ j : Fin d, Real.exp ((d : ℝ) * lam * (X ω j) ^ 2) := by
    intro ω
    have hnorm_sq : ‖X ω‖ ^ 2 = ∑ j : Fin d, (X ω j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    have hconv := convexOn_exp.map_sum_le (t := Finset.univ)
      (w := fun _ : Fin d ↦ (d : ℝ)⁻¹) (p := fun j : Fin d ↦ (d : ℝ) * lam * (X ω j) ^ 2)
      (fun _ _ ↦ by positivity) (by simp [hd_pos.ne']) (fun _ _ ↦ Set.mem_univ _)
    have harg : ∑ j : Fin d, (d : ℝ)⁻¹ • ((d : ℝ) * lam * (X ω j) ^ 2) = lam * ‖X ω‖ ^ 2 := by
      simp only [smul_eq_mul, hnorm_sq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hd_pos.ne']
    rw [harg] at hconv
    simpa only [smul_eq_mul, Finset.mul_sum] using hconv
  have hcoord_tail (j : Fin d) :
      ProbabilityTheory.HasCondSubWeibullTail m (fun ω ↦ X ω j) P 2 (Real.sqrt 2 * K) 2 := by
    have hXj : Measurable (fun ω ↦ X ω j) :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp hX
    rw [ProbabilityTheory.hasCondSubWeibullTail_iff_condExp_indicator_le hm hXj]
    refine ⟨two_pos, mul_pos (Real.sqrt_pos.2 two_pos) hK, two_pos, fun τ hτ ↦ ?_⟩
    rw [show -(τ / (Real.sqrt 2 * K)) ^ (2 : ℝ) = -τ ^ 2 / (2 * K ^ 2) by
      rw [Real.rpow_two, div_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring]
    rcases hτ.eq_or_lt with rfl | hτ_pos
    · have huniv : {ω : Ω | (0 : ℝ) ≤ |X ω j|} = Set.univ := by ext ω; simp [abs_nonneg]
      rw [huniv, Set.indicator_univ, condExp_const hm]
      exact ae_of_all _ fun _ ↦ by norm_num
    · exact hcoord j τ hτ_pos
  let lam₀ : ℝ := (d : ℝ) * lam
  have hlam₀_eq : lam₀ = (16 * K ^ 2)⁻¹ := by dsimp [lam₀, lam]; field_simp [hd_pos.ne', hK.ne']
  have hcoord_set (j : Fin d) {s : Set Ω} (hs : MeasurableSet[m] s) :
      ∫⁻ ω in s, ENNReal.ofReal (Real.exp (lam₀ * (X ω j) ^ 2)) ∂P ≤
        ENNReal.ofReal (9 / 7 : ℝ) * P s := by
    have hXj : AEMeasurable (fun ω ↦ X ω j) P :=
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp hX).aemeasurable
    have hr_eq : lam₀ * (Real.sqrt 2 * K) ^ 2 = 1 / 8 := by
      rw [hlam₀_eq, mul_pow, Real.sq_sqrt zero_le_two]; field_simp [hK.ne']; norm_num
    have hbase := setLIntegral_exp_mul_sq_le_of_tail hm hXj (hcoord_tail j) (lam := lam₀)
      (by dsimp [lam₀]; positivity) (by rw [hr_eq]; norm_num) hs
    rwa [hr_eq, show (1 : ℝ) + 2 * ((1 / 8 : ℝ) / (1 - 1 / 8)) = 9 / 7 by norm_num] at hbase
  have hset_all {s : Set Ω} (hs : MeasurableSet[m] s) :
      ∫⁻ ω in s, ENNReal.ofReal (Real.exp (lam * ‖X ω‖ ^ 2)) ∂P ≤
        ENNReal.ofReal (9 / 7 : ℝ) * P s := by
    have hstep1 :
        ∫⁻ ω in s, ENNReal.ofReal (Real.exp (lam * ‖X ω‖ ^ 2)) ∂P ≤
          ∫⁻ ω in s, ENNReal.ofReal ((d : ℝ)⁻¹) *
            ∑ j : Fin d, ENNReal.ofReal (Real.exp (lam₀ * (X ω j) ^ 2)) ∂P := by
      refine setLIntegral_mono_ae' (hm s hs) (ae_of_all _ fun ω _ ↦ ?_)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hjensen ω)
    have hsum_meas : ∀ j : Fin d,
        AEMeasurable (fun ω ↦ ENNReal.ofReal (Real.exp (lam₀ * (X ω j) ^ 2))) (P.restrict s) :=
      fun j ↦ (((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp hX).pow_const
        2).const_mul lam₀).exp).aemeasurable.restrict.ennreal_ofReal
    have hpull :
        ∫⁻ ω in s, ENNReal.ofReal ((d : ℝ)⁻¹) *
            ∑ j : Fin d, ENNReal.ofReal (Real.exp (lam₀ * (X ω j) ^ 2)) ∂P =
          ENNReal.ofReal ((d : ℝ)⁻¹) *
            ∑ j : Fin d, ∫⁻ ω in s, ENNReal.ofReal (Real.exp (lam₀ * (X ω j) ^ 2)) ∂P := by
      rw [lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum _ fun j _ ↦ hsum_meas j),
        lintegral_finset_sum_ae fun j _ ↦ hsum_meas j]
    have hsum_bd :
        ∑ j : Fin d, ∫⁻ ω in s, ENNReal.ofReal (Real.exp (lam₀ * (X ω j) ^ 2)) ∂P ≤
          ∑ _j : Fin d, ENNReal.ofReal (9 / 7 : ℝ) * P s :=
      Finset.sum_le_sum fun j _ ↦ hcoord_set j hs
    have hsum_const :
        ∑ _j : Fin d, ENNReal.ofReal (9 / 7 : ℝ) * P s =
          ENNReal.ofReal (d : ℝ) * (ENNReal.ofReal (9 / 7 : ℝ) * P s) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_natCast]
    refine hstep1.trans (hpull.trans_le ?_)
    calc
      ENNReal.ofReal ((d : ℝ)⁻¹) *
          ∑ j : Fin d, ∫⁻ ω in s, ENNReal.ofReal (Real.exp (lam₀ * (X ω j) ^ 2)) ∂P
          ≤ ENNReal.ofReal ((d : ℝ)⁻¹) *
              (ENNReal.ofReal (d : ℝ) * (ENNReal.ofReal (9 / 7 : ℝ) * P s)) :=
            mul_le_mul_of_nonneg_left (hsum_bd.trans_eq hsum_const) zero_le
      _ = (ENNReal.ofReal ((d : ℝ)⁻¹) * ENNReal.ofReal (d : ℝ)) *
            (ENNReal.ofReal (9 / 7 : ℝ) * P s) := by ring
      _ = ENNReal.ofReal (9 / 7 : ℝ) * P s := by
            rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hd_pos.ne',
              ENNReal.ofReal_one, one_mul]
  have hint : Integrable (fun ω ↦ Real.exp (lam * ‖X ω‖ ^ 2)) P := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (lam * ‖X ω‖ ^ 2)) P :=
      (((hX.norm.pow_const 2).const_mul lam).exp).aemeasurable.aestronglyMeasurable
    have hset := hset_all MeasurableSet.univ
    rw [Measure.restrict_univ] at hset
    refine ⟨hmeas, ?_⟩
    have hfin : (∫⁻ ω, ‖Real.exp (lam * ‖X ω‖ ^ 2)‖ₑ ∂P) =
        ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * ‖X ω‖ ^ 2)) ∂P :=
      lintegral_congr_ae (ae_of_all _ fun _ ↦ Real.eNorm_eq_ofReal (Real.exp_pos _).le)
    rw [HasFiniteIntegral, hfin]
    exact hset.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P Set.univ))
  exact ⟨hint, condExp_le_const_of_setLIntegral_le hm (fun _ ↦ (Real.exp_pos _).le) hint
    (by norm_num) (fun _ hs ↦ hset_all hs)⟩

/-- **Remark 1 (`rem:subg`)**, vector tail from coordinate-wise conditional sub-Gaussian tails on
`EuclideanSpace ℝ (Fin d)` (`d ≥ 1`): `P(‖X‖ ≥ τ | m) ≤ 2 exp (-τ² / (16 * d * K²))`. -/
theorem condExp_indicator_norm_le_of_coord_tail {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ) {d : ℕ} (hd : 0 < d)
    {X : Ω → EuclideanSpace ℝ (Fin d)} {K : ℝ} (hX : Measurable X) (hK : 0 < K)
    (hcoord : ∀ j : Fin d, ∀ τ : ℝ, 0 < τ →
      P[{ω | τ ≤ |X ω j|}.indicator (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[P]
        fun _ ↦ 2 * Real.exp (-τ ^ 2 / (2 * K ^ 2)))
    {τ : ℝ} (hτ : 0 < τ) :
    P[{ω | τ ≤ ‖X ω‖}.indicator (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[P]
      fun _ ↦ 2 * Real.exp (-τ ^ 2 / (16 * (d : ℝ) * K ^ 2)) := by
  set lam : ℝ := (16 * (d : ℝ) * K ^ 2)⁻¹
  have hlam : 0 < lam := by positivity
  obtain ⟨hint_exp, hce_exp⟩ := condExp_exp_norm_sq_le_of_coord_tail hm hd hX hK hcoord
  have hA : MeasurableSet {ω | τ ≤ ‖X ω‖} := measurableSet_Ici.preimage hX.norm
  have hint_ind : Integrable ({ω | τ ≤ ‖X ω‖}.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hA
  have hpt : ∀ ω, ({ω | τ ≤ ‖X ω‖}.indicator (fun _ ↦ (1 : ℝ))) ω ≤
      Real.exp (-lam * τ ^ 2) * Real.exp (lam * ‖X ω‖ ^ 2) := fun ω ↦ by
    by_cases hω : τ ≤ ‖X ω‖
    · simp only [Set.indicator, Set.mem_ofPred_eq, hω, ↓reduceIte]
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have hsq : τ ^ 2 ≤ ‖X ω‖ ^ 2 := pow_le_pow_left₀ hτ.le hω 2
      nlinarith
    · simp only [Set.indicator, Set.mem_ofPred_eq, hω, ↓reduceIte]; positivity
  have hmono := condExp_mono hint_ind (hint_exp.const_mul _) (ae_of_all _ hpt) (m := m)
  have hsm : P[fun ω ↦ Real.exp (-lam * τ ^ 2) * Real.exp (lam * ‖X ω‖ ^ 2) | m] =ᵐ[P]
      fun ω ↦ Real.exp (-lam * τ ^ 2) * P[fun ω ↦ Real.exp (lam * ‖X ω‖ ^ 2) | m] ω :=
    condExp_smul (Real.exp (-lam * τ ^ 2)) (fun ω ↦ Real.exp (lam * ‖X ω‖ ^ 2)) m
  filter_upwards [hmono, hsm, hce_exp] with ω hmω hsω heω
  have hbound : Real.exp (-lam * τ ^ 2) *
      P[fun ω' ↦ Real.exp (lam * ‖X ω'‖ ^ 2) | m] ω ≤ (9 / 7 : ℝ) * Real.exp (-lam * τ ^ 2) := by
    calc
      Real.exp (-lam * τ ^ 2) * P[fun ω' ↦ Real.exp (lam * ‖X ω'‖ ^ 2) | m] ω
          ≤ Real.exp (-lam * τ ^ 2) * (9 / 7 : ℝ) :=
            mul_le_mul_of_nonneg_left heω (Real.exp_pos _).le
      _ = (9 / 7 : ℝ) * Real.exp (-lam * τ ^ 2) := mul_comm _ _
  have h97 : (9 / 7 : ℝ) * Real.exp (-lam * τ ^ 2) ≤
      2 * Real.exp (-τ ^ 2 / (16 * (d : ℝ) * K ^ 2)) := by
    rw [show -lam * τ ^ 2 = -τ ^ 2 / (16 * (d : ℝ) * K ^ 2) by dsimp [lam]; ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le
  exact (hmω.trans hsω.le).trans (hbound.trans h97)

/-- **Remark 1 (`rem:subg`), coordinate-wise sub-Gaussian drift (explicit constant)** in
`EuclideanSpace ℝ (Fin d)` (`d ≥ 1`): coordinate scale `Δ / √d` gives conditional norm tail with
parameter `2 * √2 * Δ` and conditional sub-exponential squared norm with explicit parameter
`192 * Δ²`. -/
theorem rem_subg_drift_coord_tail_explicit {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ) {d : ℕ} (hd : 0 < d)
    {X : Ω → EuclideanSpace ℝ (Fin d)} {Δ : ℝ} (hX : Measurable X) (hΔ : 0 < Δ)
    (hcoord : ∀ j : Fin d, ∀ τ : ℝ, 0 < τ →
      P[{ω | τ ≤ |X ω j|}.indicator (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[P]
        fun _ ↦ 2 * Real.exp (-τ ^ 2 / (2 * (Δ / Real.sqrt (d : ℝ)) ^ 2))) :
    (∀ τ : ℝ, 0 < τ →
      P[{ω | τ ≤ ‖X ω‖}.indicator (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[P]
        fun _ ↦ 2 * Real.exp (-τ ^ 2 / (2 * (2 * Real.sqrt 2 * Δ) ^ 2))) ∧
    (∀ s : ℝ, 0 ≤ s → s ≤ (192 * Δ ^ 2)⁻¹ →
      Integrable (fun ω ↦ Real.exp (s * ‖X ω‖ ^ 2)) P ∧
        P[fun ω ↦ Real.exp (s * ‖X ω‖ ^ 2) | m] ≤ᵐ[P]
          fun _ ↦ Real.exp (s * (192 * Δ ^ 2))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  set K : ℝ := Δ / Real.sqrt (d : ℝ)
  have hK : 0 < K := div_pos hΔ (Real.sqrt_pos.2 hd_pos)
  have h16 : 16 * (d : ℝ) * K ^ 2 = 2 * (2 * Real.sqrt 2 * Δ) ^ 2 := by
    dsimp [K]
    rw [div_pow, Real.sq_sqrt hd_pos.le, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
    field_simp [hd_pos.ne']; ring
  have htail : ∀ τ : ℝ, 0 < τ →
      P[{ω | τ ≤ ‖X ω‖}.indicator (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[P]
        fun _ ↦ 2 * Real.exp (-τ ^ 2 / (2 * (2 * Real.sqrt 2 * Δ) ^ 2)) := fun τ hτ ↦ by
    simpa only [h16] using condExp_indicator_norm_le_of_coord_tail hm hd hX hK hcoord hτ
  refine ⟨htail, fun s hs0 hs1 ↦ ?_⟩
  set σeff : ℝ := 4 * Real.sqrt 2 * Δ
  have hσeff : 0 < σeff := by positivity
  have h2eq : ∀ τ : ℝ, -τ ^ 2 / (2 * (2 * Real.sqrt 2 * Δ) ^ 2) = -2 * τ ^ 2 / σeff ^ 2 := by
    intro τ; dsimp [σeff]
    rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
    ring
  have hcond_tail :
      ProbabilityTheory.HasCondSubWeibullTail m (fun ω ↦ ‖X ω‖) P 2 (σeff / Real.sqrt 2) 2 :=
    hasCondSubWeibullTail_norm_of_condExp_indicator_le hm hX.norm hσeff fun τ hτ ↦ by
      simpa only [h2eq τ] using htail τ hτ
  have h6eq : 6 * σeff ^ 2 = 192 * Δ ^ 2 := by
    dsimp [σeff]; rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring
  have hs1' : s ≤ (6 * σeff ^ 2)⁻¹ := by rwa [h6eq]
  refine ⟨integrable_exp_norm_sq hm hX.norm.aemeasurable hcond_tail hs0 hs1', ?_⟩
  simpa only [h6eq] using condExp_exp_norm_sq_le hm hX.norm.aemeasurable hcond_tail hs0 hs1'

universe u

/-- **Remark 1 (`rem:subg`), coordinate-wise sub-Gaussian drift** in `EuclideanSpace ℝ (Fin d)`
(`d ≥ 1`): there exists an absolute constant `c > 0` (`c = 192`) independent of dimension `d`,
scale `Δ`, `Ω`, and `P` such that coordinate scale `Δ / √d` gives conditional norm tail with
parameter `2 * √2 * Δ` and conditional sub-exponential squared norm with parameter `c * Δ²`. -/
theorem rem_subg_drift_coord_tail :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type u} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P],
        m ≤ mΩ → ∀ {d : ℕ}, 0 < d → ∀ {X : Ω → EuclideanSpace ℝ (Fin d)} {Δ : ℝ},
        Measurable X → 0 < Δ →
        (∀ j : Fin d, ∀ τ : ℝ, 0 < τ →
          P[{ω | τ ≤ |X ω j|}.indicator (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[P]
            fun _ ↦ 2 * Real.exp (-τ ^ 2 / (2 * (Δ / Real.sqrt (d : ℝ)) ^ 2))) →
        (∀ τ : ℝ, 0 < τ →
          P[{ω | τ ≤ ‖X ω‖}.indicator (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[P]
            fun _ ↦ 2 * Real.exp (-τ ^ 2 / (2 * (2 * Real.sqrt 2 * Δ) ^ 2))) ∧
        (∀ s : ℝ, 0 ≤ s → s ≤ (c * Δ ^ 2)⁻¹ →
          Integrable (fun ω ↦ Real.exp (s * ‖X ω‖ ^ 2)) P ∧
            P[fun ω ↦ Real.exp (s * ‖X ω‖ ^ 2) | m] ≤ᵐ[P]
              fun _ ↦ Real.exp (s * (c * Δ ^ 2))) := by
  refine ⟨192, by norm_num, ?_⟩
  intro Ω m mΩ P _ hm d hd X Δ hX hΔ hcoord
  exact rem_subg_drift_coord_tail_explicit hm hd hX hΔ hcoord

/-- **Remark 1 (`rem:subg`)**, explicit MGF form (`c = 192`) for coordinate-wise conditional
sub-Gaussian drift on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) with coordinate parameter `Δ / √d`. -/
theorem rem_subg_drift_coord_mgf_explicit {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ) {d : ℕ} (hd : 0 < d)
    {X : Ω → EuclideanSpace ℝ (Fin d)} {Δ : ℝ} (hX : Measurable X) (hΔ : 0 < Δ)
    (hmgf : ∀ j : Fin d, ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * X ω j)) P ∧
      P[fun ω ↦ Real.exp (t * X ω j) | m] ≤ᵐ[P]
        fun _ ↦ Real.exp (t ^ 2 * (Δ / Real.sqrt (d : ℝ)) ^ 2 / 2)) :
    (∀ τ : ℝ, 0 < τ →
      P[{ω | τ ≤ ‖X ω‖}.indicator (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[P]
        fun _ ↦ 2 * Real.exp (-τ ^ 2 / (2 * (2 * Real.sqrt 2 * Δ) ^ 2))) ∧
    (∀ s : ℝ, 0 ≤ s → s ≤ (192 * Δ ^ 2)⁻¹ →
      Integrable (fun ω ↦ Real.exp (s * ‖X ω‖ ^ 2)) P ∧
        P[fun ω ↦ Real.exp (s * ‖X ω‖ ^ 2) | m] ≤ᵐ[P]
          fun _ ↦ Real.exp (s * (192 * Δ ^ 2))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  have hK : 0 < Δ / Real.sqrt (d : ℝ) := div_pos hΔ (Real.sqrt_pos.2 hd_pos)
  refine rem_subg_drift_coord_tail_explicit hm hd hX hΔ fun j τ hτ ↦ ?_
  have hXj : Measurable (fun ω ↦ X ω j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp hX
  exact condExp_indicator_abs_le_of_subgaussian_mgf hXj hK (hmgf j) hτ

/-- **Remark 1 (`rem:subg`)**, MGF form for coordinate-wise conditional sub-Gaussian drift on
`EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) with coordinate parameter `Δ / √d` and absolute constant
`c > 0` (`c = 192`) independent of `d`, `Δ`, `Ω`, and `P`. -/
theorem rem_subg_drift_coord_mgf :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type u} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P],
        m ≤ mΩ → ∀ {d : ℕ}, 0 < d → ∀ {X : Ω → EuclideanSpace ℝ (Fin d)} {Δ : ℝ},
        Measurable X → 0 < Δ →
        (∀ j : Fin d, ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * X ω j)) P ∧
          P[fun ω ↦ Real.exp (t * X ω j) | m] ≤ᵐ[P]
            fun _ ↦ Real.exp (t ^ 2 * (Δ / Real.sqrt (d : ℝ)) ^ 2 / 2)) →
        (∀ τ : ℝ, 0 < τ →
          P[{ω | τ ≤ ‖X ω‖}.indicator (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[P]
            fun _ ↦ 2 * Real.exp (-τ ^ 2 / (2 * (2 * Real.sqrt 2 * Δ) ^ 2))) ∧
        (∀ s : ℝ, 0 ≤ s → s ≤ (c * Δ ^ 2)⁻¹ →
          Integrable (fun ω ↦ Real.exp (s * ‖X ω‖ ^ 2)) P ∧
            P[fun ω ↦ Real.exp (s * ‖X ω‖ ^ 2) | m] ≤ᵐ[P]
              fun _ ↦ Real.exp (s * (c * Δ ^ 2))) := by
  refine ⟨192, by norm_num, ?_⟩
  intro Ω m mΩ P _ hm d hd X Δ hX hΔ hmgf
  exact rem_subg_drift_coord_mgf_explicit hm hd hX hΔ hmgf

/-- **Remark 1 (`rem:subg`), coordinate-wise sub-Gaussian noise** in `EuclideanSpace ℝ (Fin d)`
(`d ≥ 1`): coordinate scale `σ / (4 * √(2 * d))` gives conditional norm tail
`P(‖X‖ ≥ τ | m) ≤ 2 exp (-2 τ² / σ²)`. -/
theorem rem_subg_noise_coord_tail {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ) {d : ℕ} (hd : 0 < d)
    {X : Ω → EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hX : Measurable X) (hσ : 0 < σ)
    (hcoord : ∀ j : Fin d, ∀ τ : ℝ, 0 < τ →
      P[{ω | τ ≤ |X ω j|}.indicator (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[P]
        fun _ ↦ 2 * Real.exp (-τ ^ 2 / (2 * (σ / (4 * Real.sqrt (2 * (d : ℝ)))) ^ 2)))
    {τ : ℝ} (hτ : 0 < τ) :
    P[{ω | τ ≤ ‖X ω‖}.indicator (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[P]
      fun _ ↦ 2 * Real.exp (-2 * τ ^ 2 / σ ^ 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  set K : ℝ := σ / (4 * Real.sqrt (2 * (d : ℝ)))
  have hK : 0 < K := div_pos hσ (mul_pos (by norm_num) (Real.sqrt_pos.2 (mul_pos two_pos hd_pos)))
  have h_eq : -τ ^ 2 / (16 * (d : ℝ) * K ^ 2) = -2 * τ ^ 2 / σ ^ 2 := by
    dsimp [K]
    rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two hd_pos.le)]
    field_simp [hd_pos.ne', hσ.ne']; ring
  simpa only [h_eq] using condExp_indicator_norm_le_of_coord_tail hm hd hX hK hcoord hτ

/-- **Remark 1 (`rem:subg`)**, MGF form for coordinate-wise conditional sub-Gaussian noise on
`EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) with coordinate parameter `σ / (4 * √(2 * d))`. -/
theorem rem_subg_noise_coord_mgf {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ) {d : ℕ} (hd : 0 < d)
    {X : Ω → EuclideanSpace ℝ (Fin d)} {σ : ℝ} (hX : Measurable X) (hσ : 0 < σ)
    (hmgf : ∀ j : Fin d, ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * X ω j)) P ∧
      P[fun ω ↦ Real.exp (t * X ω j) | m] ≤ᵐ[P]
        fun _ ↦ Real.exp (t ^ 2 * (σ / (4 * Real.sqrt (2 * (d : ℝ)))) ^ 2 / 2))
    {τ : ℝ} (hτ : 0 < τ) :
    P[{ω | τ ≤ ‖X ω‖}.indicator (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[P]
      fun _ ↦ 2 * Real.exp (-2 * τ ^ 2 / σ ^ 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  have hK : 0 < σ / (4 * Real.sqrt (2 * (d : ℝ))) :=
    div_pos hσ (mul_pos (by norm_num) (Real.sqrt_pos.2 (mul_pos two_pos hd_pos)))
  refine rem_subg_noise_coord_tail hm hd hX hσ (fun j τ' hτ' ↦ ?_) hτ
  have hXj : Measurable (fun ω ↦ X ω j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp hX
  exact condExp_indicator_abs_le_of_subgaussian_mgf hXj hK (hmgf j) hτ'

end Remark1

end Papers.arxiv_2108_07356
