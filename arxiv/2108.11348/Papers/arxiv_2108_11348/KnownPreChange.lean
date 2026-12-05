module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Liang, Venugopal V. Veeravalli,
   "Non-Parametric Quickest Mean Change Detection", arXiv:2108.11348 (v1),
   https://arxiv.org/abs/2108.11348. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11348.LaiLowerBound
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul

import PaperLib.InformationTheory.FisherInformation.ExponentialFamily
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.Tilted
import Mathlib.Topology.Order.IntermediateValue

/-!
# Known Pre-Change Minimax Optimal Test (Section III-A)

Formalizes Section III-A (`subsec:known_pre`, lines 329–416) of Yuchen Liang and Venugopal V.
Veeravalli, *Non-Parametric Quickest Mean Change Detection* (`arXiv:2108.11348v1`).

## Main declarations

- `knownPreCgf`, `tiltedPostMeasure`: pre-change CGF `\kappa_0(\lambda)` (`\label{eq:kappa0_def}`)
  and exponentially tilted least-favorable post-change measure `\tilde{P}_1`
  (`\label{tilteddistr}`).
- `cusumStat_tiltedPostMeasure_ae_eq`, `cusumRule_tiltedPostMeasure_ae_eq`: explicit affine CuSum
  statistic `\label{opt_stat}` and stopping rule for `(P_0, \tilde{P}_1)`.
- `strictMonoOn_deriv_cgf_interior`, `exists_deriv_cgf_gt_of_measure_Ioi_pos`,
  `existsUnique_tilted_param_of_gt`, `existsUnique_tilted_param`: strict monotonicity of `\kappa_0'`
  and sharp existence/uniqueness of `\lambda^* > 0` solving `\kappa_0'(\lambda^*) = \eta`
  (`\label{lambdastar}`).
- `klDiv_tiltedPostMeasure`, `tilted_min_klDiv`, `isWSBounded_knownPre`, `known_pre_asymp_opt`,
  `known_pre_asymp_opt_bounded`: KL Bregman identity, Pythagorean optimality over `ℳ₁`,
  WS-boundedness, and repaired Theorem 3.1.
- `tilted_opt_kl_counterexample_no_root`, `known_pre_literal_counterexample`,
  `exists_knownPreChange_witness`: Case 1 errata counterexamples and joint non-vacuity witness.

## Formalization Notes

See `README.md#formalization-notes`: (i) Theorem 3.1 omits the condition `P₀(X > η) > 0`
(or an upper crossing of `η`) needed for `λ^*` to exist (`tilted_opt_kl_counterexample_no_root`);
(ii) the literal full class `ℳ₁` fails WS-boundedness (singular measures like `dirac η`) and fails
uniform variance (`known_pre_literal_counterexample` exhibits finite-KL, `L²`, density-equipped
non-stationary sequences in `ℳ₁` with `WADD = ∞` at every threshold `b > 0`).
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_11348

/-! ### Pre-change CGF and exponentially tilted post-change law -/

section TiltedPrePost

/-- Pre-change cumulant-generating function `κ₀(λ) = ln 𝔼^{P₀}[exp(λ X)]`
(`\label{eq:kappa0_def}`). -/
noncomputable def knownPreCgf (P₀ : Measure ℝ) (lam : ℝ) : ℝ :=
  cgf id P₀ lam

/-- Definitional formula for `knownPreCgf`. -/
theorem knownPreCgf_def (P₀ : Measure ℝ) :
    knownPreCgf P₀ = cgf id P₀ := by rfl

/-- Evaluation formula for `knownPreCgf`. -/
@[simp]
theorem knownPreCgf_apply (P₀ : Measure ℝ) (lam : ℝ) :
    knownPreCgf P₀ lam = cgf id P₀ lam := by rfl

/-- Exponentially tilted post-change measure `P̃₁` with density `exp(λ x - κ₀(λ))` relative to
`P₀` (`\label{tilteddistr}`). -/
noncomputable def tiltedPostMeasure (P₀ : Measure ℝ) (lam : ℝ) : Measure ℝ :=
  P₀.tilted (fun x : ℝ ↦ lam * x)

/-- Definitional formula for `tiltedPostMeasure`. -/
theorem tiltedPostMeasure_def (P₀ : Measure ℝ) (lam : ℝ) :
    tiltedPostMeasure P₀ lam = P₀.tilted (fun x : ℝ ↦ lam * x) := by rfl

/-- `tiltedPostMeasure P₀ lam` coincides with `P₀.tilted (lam * id ·)`. -/
theorem tiltedPostMeasure_eq_tilted_mul (P₀ : Measure ℝ) (lam : ℝ) :
    tiltedPostMeasure P₀ lam = P₀.tilted (lam * id ·) := by rfl

/-- For `lam ∈ integrableExpSet id P₀`, `tiltedPostMeasure P₀ lam` is a probability measure. -/
theorem isProbabilityMeasure_tiltedPostMeasure {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    {lam : ℝ} (hlam : lam ∈ integrableExpSet id P₀) :
    IsProbabilityMeasure (tiltedPostMeasure P₀ lam) :=
  isProbabilityMeasure_tilted hlam

/-- At `lam = 0`, `tiltedPostMeasure P₀ 0 = P₀`. -/
@[simp]
theorem tiltedPostMeasure_zero (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] :
    tiltedPostMeasure P₀ 0 = P₀ := by
  rw [tiltedPostMeasure_def]
  simp

/-- `tiltedPostMeasure P₀ lam` is always absolutely continuous with respect to `P₀`. -/
theorem tiltedPostMeasure_absolutelyContinuous (P₀ : Measure ℝ) (lam : ℝ) :
    tiltedPostMeasure P₀ lam ≪ P₀ :=
  tilted_absolutelyContinuous P₀ _

/-- For `lam ∈ integrableExpSet id P₀`, `P₀` is absolutely continuous with respect to
`tiltedPostMeasure P₀ lam`. -/
theorem absolutelyContinuous_tiltedPostMeasure {P₀ : Measure ℝ} {lam : ℝ}
    (hlam : lam ∈ integrableExpSet id P₀) :
    P₀ ≪ tiltedPostMeasure P₀ lam :=
  absolutelyContinuous_tilted hlam

/-- `P₀`-almost everywhere log-likelihood ratio of `tiltedPostMeasure P₀ lam` against `P₀`. -/
theorem llr_tiltedPostMeasure_ae {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    {lam : ℝ} (hlam : lam ∈ integrableExpSet id P₀) :
    llr (tiltedPostMeasure P₀ lam) P₀ =ᵐ[P₀] fun x ↦ lam * x - knownPreCgf P₀ lam := by
  have hlog := MeasureTheory.log_rnDeriv_tilted_left_self (μ := P₀) (f := fun x : ℝ ↦ lam * x) hlam
  filter_upwards [hlog] with x hx
  simpa [llr, tiltedPostMeasure_def, knownPreCgf_apply, cgf, mgf] using hx

/-- `tiltedPostMeasure P₀ lam`-almost everywhere log-likelihood ratio against `P₀`. -/
theorem llr_tiltedPostMeasure_ae_tilted {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    {lam : ℝ} (hlam : lam ∈ integrableExpSet id P₀) :
    llr (tiltedPostMeasure P₀ lam) P₀ =ᵐ[tiltedPostMeasure P₀ lam]
      fun x ↦ lam * x - knownPreCgf P₀ lam :=
  (tiltedPostMeasure_absolutelyContinuous P₀ lam).ae_le (llr_tiltedPostMeasure_ae hlam)

/-- Explicit affine CuSum statistic (`\label{opt_stat}`, line 353) under any independent sequence
whose marginals are absolutely continuous with respect to `P₀`. -/
theorem cusumStat_tiltedPostMeasure_ae_eq {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    {lam : ℝ} (hlam : lam ∈ integrableExpSet id P₀)
    {Q : ℕ → Measure ℝ} [∀ t, IsProbabilityMeasure (Q t)] (hQ : ∀ t, Q t ≪ P₀) :
    ∀ᵐ ω ∂Measure.infinitePi Q, ∀ t : ℕ,
      cusumStat P₀ (tiltedPostMeasure P₀ lam) t ω =
        cusumProcess (fun n (ω' : ℕ → ℝ) ↦ lam * ω' n - knownPreCgf P₀ lam) t ω := by
  have hae_coord : ∀ n : ℕ,
      ∀ᵐ ω ∂Measure.infinitePi Q,
        llr (tiltedPostMeasure P₀ lam) P₀ (ω n) = lam * ω n - knownPreCgf P₀ lam := by
    intro n
    have hmap : (Measure.infinitePi Q).map (fun ω : ℕ → ℝ ↦ ω n) = Q n :=
      Measure.infinitePi_map_eval (μ := Q) n
    exact ae_of_ae_map (measurable_pi_apply n).aemeasurable
      (hmap ▸ (hQ n).ae_le (llr_tiltedPostMeasure_ae hlam))
  filter_upwards [ae_all_iff.mpr hae_coord] with ω hω t
  induction t with
  | zero => simp
  | succ k ih => simp [cusumStat_succ, cusumProcess_succ, ih, hω k]

/-- Almost-sure equality between `cusumRule P₀ (tiltedPostMeasure P₀ lam) b` and the explicit
affine-increment stopping rule (`\label{opt_stat}`). -/
theorem cusumRule_tiltedPostMeasure_ae_eq {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    {lam : ℝ} (hlam : lam ∈ integrableExpSet id P₀) (b : ℝ)
    {Q : ℕ → Measure ℝ} [∀ t, IsProbabilityMeasure (Q t)] (hQ : ∀ t, Q t ≪ P₀) :
    cusumRule P₀ (tiltedPostMeasure P₀ lam) b =ᵐ[Measure.infinitePi Q]
      cusumStoppingTime (fun n (ω : ℕ → ℝ) ↦ lam * ω n - knownPreCgf P₀ lam) b := by
  filter_upwards [cusumStat_tiltedPostMeasure_ae_eq hlam hQ] with ω hω
  rw [cusumRule_def]
  simp only [cusumStoppingTime_def, ← cusumStat_def]
  congr 1; ext t
  simp_rw [hω]

end TiltedPrePost

/-! ### Strict monotonicity and existence/uniqueness of `λ^*` -/

section TiltedParameter

private lemma iteratedDeriv_two_cgf_pos {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (hσ : 0 < variance id P₀) {v : ℝ} (hv : v ∈ interior (integrableExpSet id P₀)) :
    0 < iteratedDeriv 2 (cgf id P₀) v := by
  rw [← variance_tilted_mul hv]
  refine lt_of_le_of_ne (variance_nonneg _ _) (fun hzero ↦ ?_)
  have _ : IsProbabilityMeasure (P₀.tilted (v * id ·)) :=
    isProbabilityMeasure_tilted (interior_subset hv)
  have hae_tilted : ∀ᵐ x ∂(P₀.tilted (v * id ·)),
      id x = ∫ y, id y ∂(P₀.tilted (v * id ·)) :=
    ae_eq_integral_of_variance_eq_zero (memLp_tilted_mul hv 2) hzero.symm
  have hae_P₀ : (id : ℝ → ℝ) =ᵐ[P₀] fun _ ↦ ∫ y, id y ∂(P₀.tilted (v * id ·)) :=
    (absolutelyContinuous_tilted (interior_subset hv)).ae_le hae_tilted
  have hvar0 : variance id P₀ = 0 := by
    rw [variance_congr hae_P₀, variance_eq_integral aestronglyMeasurable_const.aemeasurable]
    simp
  linarith

/-- On `interior (integrableExpSet id P₀)`, the derivative of the pre-change CGF `κ₀'` is
strictly increasing whenever `0 < variance id P₀`. -/
theorem strictMonoOn_deriv_cgf_interior {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (hσ : 0 < variance id P₀) :
    StrictMonoOn (deriv (cgf id P₀)) (interior (integrableExpSet id P₀)) := by
  let D := interior (integrableExpSet id P₀)
  have hD_conv : Convex ℝ D := convex_integrableExpSet.interior
  have hD_cont : ContinuousOn (deriv (cgf id P₀)) D :=
    (analyticOnNhd_cgf.deriv).continuousOn
  refine strictMonoOn_of_deriv_pos hD_conv hD_cont fun v hv ↦ ?_
  rw [isOpen_interior.interior_eq] at hv
  have h2 := iteratedDeriv_two_cgf_pos hσ hv
  rwa [iteratedDeriv_succ, iteratedDeriv_one] at h2

private lemma indicator_sub_abs_le_mul_exp {η δ lam x : ℝ} (hδ : 0 < δ) (hlam : 0 ≤ lam) :
    (Ici (η + δ)).indicator (fun _ ↦ δ * Real.exp (lam * δ)) x - |x - η| ≤
      (x - η) * Real.exp (lam * (x - η)) := by
  by_cases hx : x ∈ Ici (η + δ)
  · rw [Set.indicator_of_mem hx]
    have hx_ge : δ ≤ x - η := by linarith [mem_Ici.mp hx]
    have hexp_le : Real.exp (lam * δ) ≤ Real.exp (lam * (x - η)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx_ge hlam)
    have h1 : δ * Real.exp (lam * δ) ≤ (x - η) * Real.exp (lam * δ) :=
      mul_le_mul_of_nonneg_right hx_ge (Real.exp_pos _).le
    have h2 : (x - η) * Real.exp (lam * δ) ≤ (x - η) * Real.exp (lam * (x - η)) :=
      mul_le_mul_of_nonneg_left hexp_le (hδ.le.trans hx_ge)
    linarith [abs_nonneg (x - η)]
  · rw [Set.indicator_of_notMem hx, zero_sub]
    rcases le_total η x with hηx | hxη
    · have hnn : 0 ≤ (x - η) * Real.exp (lam * (x - η)) :=
        mul_nonneg (sub_nonneg.mpr hηx) (Real.exp_pos _).le
      linarith [abs_nonneg (x - η)]
    · have hneg : x - η ≤ 0 := sub_nonpos.mpr hxη
      have hexp_le : Real.exp (lam * (x - η)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hlam hneg)
      have hmul : (x - η) * 1 ≤ (x - η) * Real.exp (lam * (x - η)) :=
        mul_le_mul_of_nonpos_left hexp_le hneg
      rw [abs_of_nonpos hneg]
      linarith

/-- If `Ici 0 ⊆ interior (integrableExpSet id P₀)` and `0 < P₀ (Ioi η)`, then there exists
`lam > 0` in the interior where `η < deriv (cgf id P₀) lam`. -/
theorem exists_deriv_cgf_gt_of_measure_Ioi_pos {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h0 : 0 ∈ interior (integrableExpSet id P₀))
    (hIci : Set.Ici (0 : ℝ) ⊆ interior (integrableExpSet id P₀))
    {η : ℝ} (hpos : 0 < P₀ (Set.Ioi η)) :
    ∃ lam : ℝ, 0 < lam ∧ lam ∈ interior (integrableExpSet id P₀) ∧ η < deriv (cgf id P₀) lam := by
  have h_iUnion : Set.Ioi η = ⋃ n : ℕ, Set.Ici (η + 1 / ((n : ℝ) + 1)) := by
    ext x
    simp only [mem_Ioi, mem_iUnion, mem_Ici]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 0 < P₀ (Set.Ici (η + 1 / ((n : ℝ) + 1))) := by
    by_contra hall
    push Not at hall
    have h0' : ∀ k : ℕ, P₀ (Set.Ici (η + 1 / ((k : ℝ) + 1))) = 0 :=
      fun k ↦ nonpos_iff_eq_zero.mp (hall k)
    have hzero : P₀ (Set.Ioi η) = 0 := by
      rw [h_iUnion, measure_iUnion_null_iff]
      exact h0'
    exact hpos.ne' hzero
  let δ : ℝ := 1 / ((n : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hp_pos : 0 < P₀.real (Ici (η + δ)) := ENNReal.toReal_pos hn.ne' (measure_ne_top P₀ _)
  have hid_int : Integrable (id : ℝ → ℝ) P₀ := integrable_of_mem_interior_integrableExpSet h0
  have habs_int : Integrable (fun x : ℝ ↦ |x - η|) P₀ := (hid_int.sub (integrable_const η)).abs
  let M : ℝ := ∫ x, |x - η| ∂P₀
  have hexp_top : Tendsto (fun lam : ℝ ↦ δ * Real.exp (lam * δ) * P₀.real (Ici (η + δ)))
      atTop atTop :=
    ((Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hδ)).const_mul_atTop hδ
      ).atTop_mul_const hp_pos
  obtain ⟨lam, hlam_big⟩ :=
    eventually_atTop.mp (hexp_top.eventually (eventually_gt_atTop M))
  have hlam_ge1 : 1 ≤ max lam 1 := le_max_right _ _
  have hlam_pos : 0 < max lam 1 := lt_of_lt_of_le zero_lt_one hlam_ge1
  let L := max lam 1
  have hL_big : M < δ * Real.exp (L * δ) * P₀.real (Ici (η + δ)) :=
    hlam_big L (le_max_left _ _)
  have hL_mem : L ∈ interior (integrableExpSet id P₀) := hIci hlam_pos.le
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (L * x)) P₀ := interior_subset hL_mem
  have hint_x_exp : Integrable (fun x : ℝ ↦ x * Real.exp (L * x)) P₀ := by
    simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet hL_mem 1
  have hint_shift : Integrable (fun x : ℝ ↦ (x - η) * Real.exp (L * (x - η))) P₀ := by
    have heq : (fun x : ℝ ↦ (x - η) * Real.exp (L * (x - η))) =
        fun x ↦ Real.exp (-L * η) * (x * Real.exp (L * x) - η * Real.exp (L * x)) := by
      ext x
      rw [mul_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
      ring
    rw [heq]
    exact (hint_x_exp.sub (hint_exp.const_mul η)).const_mul _
  have hint_lhs : Integrable (fun x : ℝ ↦
      (Ici (η + δ)).indicator (fun _ ↦ δ * Real.exp (L * δ)) x - |x - η|) P₀ :=
    ((integrable_const _).indicator measurableSet_Ici).sub habs_int
  have hle_int := integral_mono hint_lhs hint_shift
    fun x ↦ indicator_sub_abs_le_mul_exp hδ hlam_pos.le
  have hlhs_val : ∫ x, ((Ici (η + δ)).indicator (fun _ ↦ δ * Real.exp (L * δ)) x - |x - η|) ∂P₀ =
      δ * Real.exp (L * δ) * P₀.real (Ici (η + δ)) - M := by
    rw [integral_sub ((integrable_const _).indicator measurableSet_Ici) habs_int,
      integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_comm]
  have hshift_pos : 0 < ∫ x, (x - η) * Real.exp (L * (x - η)) ∂P₀ := by linarith
  have hfac : ∫ x, (x - η) * Real.exp (L * (x - η)) ∂P₀ =
      Real.exp (-(L * η)) * ∫ x, (x - η) * Real.exp (L * x) ∂P₀ := by
    rw [← integral_const_mul]
    congr 1; ext x
    rw [show L * (x - η) = L * x + -(L * η) by ring, Real.exp_add]
    ring
  have hdiff_pos : 0 < ∫ x, (x - η) * Real.exp (L * x) ∂P₀ := by
    rw [hfac] at hshift_pos
    exact pos_of_mul_pos_right hshift_pos (Real.exp_pos _).le
  have hnum_gt : η * mgf id P₀ L < ∫ x, x * Real.exp (L * x) ∂P₀ := by
    have hsub_eq : ∫ x, (x - η) * Real.exp (L * x) ∂P₀ =
        (∫ x, x * Real.exp (L * x) ∂P₀) - η * mgf id P₀ L := by
      have heq : (fun x : ℝ ↦ (x - η) * Real.exp (L * x)) =
          fun x ↦ x * Real.exp (L * x) - η * Real.exp (L * x) := by
        ext x; ring
      rw [heq, integral_sub hint_x_exp (hint_exp.const_mul η), integral_const_mul, mgf]
      rfl
    linarith
  have hmgf_pos : 0 < mgf id P₀ L := mgf_pos hint_exp
  refine ⟨L, hlam_pos, hL_mem, ?_⟩
  rw [deriv_cgf hL_mem]
  exact (lt_div_iff₀ hmgf_pos).mpr (by simpa [mul_comm] using hnum_gt)

/-- Existence and uniqueness of `λ^* > 0` solving `κ₀'(λ^*) = η` whenever an interior point
`u > 0` already achieves `η ≤ κ₀'(u)`. -/
theorem existsUnique_tilted_param_of_gt {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h0 : 0 ∈ interior (integrableExpSet id P₀)) (hσ : 0 < variance id P₀)
    {η : ℝ} (hμ : ∫ x, x ∂P₀ < η)
    {u : ℝ} (hu_mem : u ∈ interior (integrableExpSet id P₀)) (hu_pos : 0 < u)
    (hu_ge : η ≤ deriv (cgf id P₀) u) :
    ∃! lam : ℝ, lam ∈ interior (integrableExpSet id P₀) ∧ 0 < lam ∧ deriv (cgf id P₀) lam = η := by
  have hIcc_sub : Icc 0 u ⊆ interior (integrableExpSet id P₀) := by
    simpa [segment_eq_Icc hu_pos.le] using convex_integrableExpSet.interior.segment_subset h0 hu_mem
  have hcont : ContinuousOn (deriv (cgf id P₀)) (Icc 0 u) :=
    analyticOnNhd_cgf.deriv.continuousOn.mono hIcc_sub
  have hderiv0 : deriv (cgf id P₀) 0 = ∫ x, x ∂P₀ := by
    rw [deriv_cgf_zero h0]; simp
  have hη_mem : η ∈ Icc (deriv (cgf id P₀) 0) (deriv (cgf id P₀) u) :=
    ⟨hderiv0.symm ▸ hμ.le, hu_ge⟩
  obtain ⟨lam, hlam_icc, hlam_eq⟩ := intermediate_value_Icc hu_pos.le hcont hη_mem
  have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_icc.1 fun hzero ↦ by
    rw [← hzero, hderiv0] at hlam_eq
    linarith
  refine ⟨lam, ⟨hIcc_sub hlam_icc, hlam_pos, hlam_eq⟩, ?_⟩
  intro y ⟨hy_mem, _, hy_eq⟩
  by_contra hne
  have hmono := strictMonoOn_deriv_cgf_interior hσ
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (hmono hy_mem (hIcc_sub hlam_icc) hlt).ne (hy_eq.trans hlam_eq.symm)
  · exact (hmono (hIcc_sub hlam_icc) hy_mem hgt).ne (hlam_eq.trans hy_eq.symm)

/-- Existence and uniqueness of `λ^* > 0` solving `κ₀'(λ^*) = η` (`\label{lambdastar}`) under
`Ici 0 ⊆ interior (integrableExpSet id P₀)` and `0 < P₀ (Ioi η)`. -/
theorem existsUnique_tilted_param {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h0 : 0 ∈ interior (integrableExpSet id P₀))
    (hIci : Set.Ici (0 : ℝ) ⊆ interior (integrableExpSet id P₀))
    {η : ℝ} (hμ : ∫ x, x ∂P₀ < η) (hpos : 0 < P₀ (Set.Ioi η)) :
    ∃! lam : ℝ, lam ∈ interior (integrableExpSet id P₀) ∧ 0 < lam ∧ deriv (cgf id P₀) lam = η := by
  have hσ : 0 < variance id P₀ := by
    refine lt_of_le_of_ne (variance_nonneg _ _) fun hzero ↦ ?_
    have hae : (id : ℝ → ℝ) =ᵐ[P₀] fun _ ↦ ∫ y, y ∂P₀ :=
      ae_eq_integral_of_variance_eq_zero (memLp_of_mem_interior_integrableExpSet h0 2) hzero.symm
    have hnull : P₀ (Set.Ioi η) = 0 :=
      measure_mono_null (fun x (hx : η < x) ↦ by
        change id x ≠ (fun _ ↦ ∫ y, y ∂P₀) x
        rw [id_eq]
        exact ne_of_gt (hμ.trans hx)) (ae_iff.mp hae)
    exact hpos.ne' hnull
  obtain ⟨u, hu_pos, hu_mem, hu_gt⟩ := exists_deriv_cgf_gt_of_measure_Ioi_pos h0 hIci hpos
  exact existsUnique_tilted_param_of_gt h0 hσ hμ hu_mem hu_pos hu_gt.le

end TiltedParameter

/-! ### KL optimality, WS-boundedness, and repaired Theorem 3.1 -/

section KnownPreOptimality

/-- Exact KL divergence formula `D(P̃₁ ‖ P₀) = λ * κ₀'(λ) - κ₀(λ)`. -/
theorem klDiv_tiltedPostMeasure {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h0 : 0 ∈ interior (integrableExpSet id P₀))
    {lam : ℝ} (hlam : lam ∈ interior (integrableExpSet id P₀)) :
    klDiv (tiltedPostMeasure P₀ lam) P₀ =
      ENNReal.ofReal (lam * deriv (cgf id P₀) lam - knownPreCgf P₀ lam) := by
  have heq : klDiv (tiltedPostMeasure P₀ lam) P₀ =
      klDiv (P₀.tilted (lam * id ·)) (P₀.tilted ((0 : ℝ) * id ·)) := by
    rw [tiltedPostMeasure_eq_tilted_mul]
    congr 1
    simp
  rw [heq, klDiv_tilted_mul hlam h0, cgf_zero]
  congr 1; rw [knownPreCgf_apply]; ring

/-- Strictly positive finite KL divergence `0 < (klDiv (tiltedPostMeasure P₀ lam) P₀).toReal`
whenever `0 < lam` and `0 < variance id P₀`. -/
theorem klDiv_tiltedPostMeasure_pos {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h0 : 0 ∈ interior (integrableExpSet id P₀)) (hσ : 0 < variance id P₀)
    {lam : ℝ} (hlam : lam ∈ interior (integrableExpSet id P₀)) (hlam_pos : 0 < lam) :
    0 < (klDiv (tiltedPostMeasure P₀ lam) P₀).toReal := by
  have hIcc : Icc 0 lam ⊆ interior (integrableExpSet id P₀) := by
    simpa [segment_eq_Icc hlam_pos.le] using convex_integrableExpSet.interior.segment_subset h0 hlam
  have hcont : ContinuousOn (cgf id P₀) (Icc 0 lam) :=
    analyticOnNhd_cgf.continuousOn.mono hIcc
  have hdiff : ∀ c ∈ Ioo 0 lam, HasDerivAt (cgf id P₀) (deriv (cgf id P₀) c) c := fun c hc ↦
    (analyticAt_cgf (hIcc (Ioo_subset_Icc_self hc))).differentiableAt.hasDerivAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (cgf id P₀) (deriv (cgf id P₀))
    hlam_pos hcont hdiff
  have hlt : deriv (cgf id P₀) c < deriv (cgf id P₀) lam :=
    strictMonoOn_deriv_cgf_interior hσ (hIcc (Ioo_subset_Icc_self hc_mem)) hlam hc_mem.2
  rw [cgf_zero, sub_zero, sub_zero] at hc_eq
  have hbound : cgf id P₀ lam < lam * deriv (cgf id P₀) lam := by
    have hdiv : cgf id P₀ lam / lam < deriv (cgf id P₀) lam := hc_eq ▸ hlt
    linarith [(div_lt_iff₀ hlam_pos).mp hdiv]
  rw [klDiv_tiltedPostMeasure h0 hlam, knownPreCgf_apply, ENNReal.toReal_ofReal (by linarith)]
  linarith

/-- **KL divergence minimization and Pythagorean inequality** over `meanThresholdClass η`:
for every `P₁ ∈ meanThresholdClass η`, `klDiv tP₁ P₀ ≤ klDiv P₁ P₀`, and whenever
`klDiv P₁ P₀ ≠ ⊤`, `klDiv P₁ tP₁ ≠ ⊤` and `klDiv tP₁ P₀ + klDiv P₁ tP₁ ≤ klDiv P₁ P₀`. -/
theorem tilted_min_klDiv {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h0 : 0 ∈ interior (integrableExpSet id P₀))
    {lam η : ℝ} (hlam : lam ∈ interior (integrableExpSet id P₀)) (hlam_nn : 0 ≤ lam)
    (hderiv : deriv (cgf id P₀) lam = η)
    {P₁ : Measure ℝ} (hP₁ : P₁ ∈ meanThresholdClass η) :
    let tP₁ := tiltedPostMeasure P₀ lam
    klDiv tP₁ P₀ ≤ klDiv P₁ P₀ ∧
      (klDiv P₁ P₀ ≠ ⊤ → klDiv P₁ tP₁ ≠ ⊤ ∧ klDiv tP₁ P₀ + klDiv P₁ tP₁ ≤ klDiv P₁ P₀) := by
  intro tP₁
  have _ : IsProbabilityMeasure tP₁ := isProbabilityMeasure_tiltedPostMeasure (interior_subset hlam)
  rcases mem_meanThresholdClass_iff.mp hP₁ with ⟨hP₁_prob, hP₁_int, hP₁_mean⟩
  have h_fin : klDiv P₁ P₀ ≠ ⊤ → klDiv P₁ tP₁ ≠ ⊤ ∧ klDiv tP₁ P₀ + klDiv P₁ tP₁ ≤ klDiv P₁ P₀ := by
    intro hne0
    obtain ⟨h_ac0, h_int0⟩ := klDiv_ne_top_iff.mp hne0
    have h_ac_tilted : P₀ ≪ tP₁ := absolutelyContinuous_tiltedPostMeasure (interior_subset hlam)
    have h_ac1 : P₁ ≪ tP₁ := h_ac0.trans h_ac_tilted
    have hchain : llr P₁ P₀ =ᵐ[P₁] fun x ↦ llr P₁ tP₁ x + llr tP₁ P₀ x :=
      llr_chain_of_ac h_ac1 (tiltedPostMeasure_absolutelyContinuous P₀ lam)
    have hllr_tP₁ : llr tP₁ P₀ =ᵐ[P₁] fun x ↦ lam * x - knownPreCgf P₀ lam :=
      h_ac0.ae_le (llr_tiltedPostMeasure_ae (interior_subset hlam))
    have hlin_int : Integrable (fun x : ℝ ↦ lam * x - knownPreCgf P₀ lam) P₁ :=
      (hP₁_int.const_mul lam).sub (integrable_const _)
    have h_int1 : Integrable (llr P₁ tP₁) P₁ := by
      have hdiff : (llr P₁ tP₁ : ℝ → ℝ) =ᵐ[P₁]
          fun x ↦ llr P₁ P₀ x - (lam * x - knownPreCgf P₀ lam) := by
        filter_upwards [hchain, hllr_tP₁] with x hx1 hx2
        linarith
      exact (h_int0.sub hlin_int).congr hdiff.symm
    have hne1 : klDiv P₁ tP₁ ≠ ⊤ := klDiv_ne_top h_ac1 h_int1
    refine ⟨hne1, ?_⟩
    have h_tP₁_ne_top : klDiv tP₁ P₀ ≠ ⊤ := by
      rw [klDiv_tiltedPostMeasure h0 hlam]; exact ENNReal.ofReal_ne_top
    have hlin_val : ∫ x, (lam * x - knownPreCgf P₀ lam) ∂P₁ =
        lam * (∫ x, x ∂P₁) - knownPreCgf P₀ lam := by
      have hint_mul : Integrable (fun x : ℝ ↦ lam * x) P₁ := by
        simpa using hP₁_int.const_mul lam
      rw [integral_sub hint_mul (integrable_const _)]
      congr 1
      · change ∫ x, lam * x ∂P₁ = lam * ∫ x, x ∂P₁
        exact integral_const_mul lam (fun x : ℝ ↦ x)
      · rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hkl0_eq : (klDiv P₁ P₀).toReal =
        (klDiv P₁ tP₁).toReal + (lam * (∫ x, x ∂P₁) - knownPreCgf P₀ lam) := by
      have hae_sum : llr P₁ P₀ =ᵐ[P₁]
          fun x ↦ llr P₁ tP₁ x + (lam * x - knownPreCgf P₀ lam) := by
        filter_upwards [hchain, hllr_tP₁] with x hx1 hx2; linarith
      rw [toReal_klDiv_of_measure_eq h_ac0 (by simp), integral_congr_ae hae_sum,
        integral_add h_int1 hlin_int, ← toReal_klDiv_of_measure_eq h_ac1 (by simp), hlin_val]
    have h_tP₁_toReal : (klDiv tP₁ P₀).toReal = lam * η - knownPreCgf P₀ lam := by
      have heq_0 : P₀ = P₀.tilted ((0 : ℝ) * id ·) := by simp
      dsimp only [tP₁]
      nth_rw 2 [heq_0]
      rw [tiltedPostMeasure_eq_tilted_mul, toReal_klDiv_tilted_mul hlam h0, cgf_zero, hderiv,
        knownPreCgf_apply]
      ring
    have h_ineq : (klDiv tP₁ P₀).toReal + (klDiv P₁ tP₁).toReal ≤ (klDiv P₁ P₀).toReal := by
      have hmul_le : lam * η ≤ lam * ∫ x, x ∂P₁ := mul_le_mul_of_nonneg_left hP₁_mean hlam_nn
      linarith
    rw [← ENNReal.ofReal_toReal h_tP₁_ne_top, ← ENNReal.ofReal_toReal hne1,
      ← ENNReal.ofReal_toReal hne0,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal h_ineq
  refine ⟨?_, h_fin⟩
  by_cases hne0 : klDiv P₁ P₀ = ⊤
  · rw [hne0]; exact le_top
  · exact le_self_add.trans (h_fin hne0).2

/-- **WS-boundedness and uniform LLR variance** for `{P₀}` and the finite-KL uniform-variance
mean-threshold class
`{P₁ ∈ meanThresholdClass η | klDiv P₁ P₀ ≠ ⊤ ∧ MemLp id 2 P₁ ∧ Var(P₁) ≤ V}`. -/
theorem isWSBounded_knownPre {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h0 : 0 ∈ interior (integrableExpSet id P₀))
    {lam η V : ℝ} (hlam : lam ∈ interior (integrableExpSet id P₀)) (hlam_nn : 0 ≤ lam)
    (hderiv : deriv (cgf id P₀) lam = η)
    (hV_tP₁ : variance id (tiltedPostMeasure P₀ lam) ≤ V) :
    let tP₁ := tiltedPostMeasure P₀ lam
    let 𝒫₁ := {P₁ ∈ meanThresholdClass η |
      klDiv P₁ P₀ ≠ ⊤ ∧ MemLp (id : ℝ → ℝ) 2 P₁ ∧ variance id P₁ ≤ V}
    IsWSBounded {P₀} 𝒫₁ P₀ tP₁ ∧
      ∀ P₁ ∈ 𝒫₁, MemLp (llr tP₁ P₀) 2 P₁ ∧ variance (llr tP₁ P₀) P₁ ≤ lam ^ 2 * V := by
  intro tP₁ 𝒫₁
  have _ : IsProbabilityMeasure tP₁ := isProbabilityMeasure_tiltedPostMeasure (interior_subset hlam)
  have htP₁_mean : ∫ x, x ∂tP₁ = η := by
    rw [← hderiv]
    exact integral_tilted_mul_self hlam
  have htP₁_ne_top : klDiv tP₁ P₀ ≠ ⊤ := by
    rw [klDiv_tiltedPostMeasure h0 hlam]; exact ENNReal.ofReal_ne_top
  have htP₁_mem : tP₁ ∈ 𝒫₁ :=
    ⟨mem_meanThresholdClass_iff.mpr
      ⟨inferInstance, (memLp_tilted_mul hlam 1).integrable le_rfl, htP₁_mean.ge⟩,
      htP₁_ne_top, memLp_tilted_mul hlam 2, hV_tP₁⟩
  refine ⟨?_, ?_⟩
  · rw [isWSBounded_iff]
    refine ⟨mem_singleton P₀, htP₁_mem, fun P₁ hP₁ ↦ ?_, fun P hP ↦ ?_⟩
    · have hmin := (tilted_min_klDiv h0 hlam hlam_nn hderiv hP₁.1).2 hP₁.2.1
      exact ⟨hP₁.2.1, hmin.1, hmin.2⟩
    · rw [mem_singleton_iff.mp hP]
      exact ⟨le_rfl, (Measure.lintegral_rnDeriv
        (tiltedPostMeasure_absolutelyContinuous P₀ lam)).trans measure_univ⟩
  · intro P₁ hP₁
    have _ : IsProbabilityMeasure P₁ := (mem_meanThresholdClass_iff.mp hP₁.1).1
    obtain ⟨h_ac, _⟩ := klDiv_ne_top_iff.mp hP₁.2.1
    have hae : llr tP₁ P₀ =ᵐ[P₁] fun x ↦ lam * x - knownPreCgf P₀ lam :=
      h_ac.ae_le (llr_tiltedPostMeasure_ae (interior_subset hlam))
    refine ⟨MemLp.ae_eq hae.symm ((hP₁.2.2.1.const_mul lam).sub (memLp_const _)), ?_⟩
    rw [variance_congr hae]
    change variance (fun x : ℝ ↦ lam * id x - knownPreCgf P₀ lam) P₁ ≤ lam ^ 2 * V
    rw [variance_sub_const (measurable_id.const_mul lam).aestronglyMeasurable, variance_const_mul]
    exact mul_le_mul_of_nonneg_left hP₁.2.2.2 (sq_nonneg lam)

/-- **Repaired Theorem 3.1 (`known_pre_asymp_opt`)**: for stationary known pre-change law `P₀`
and post-change class `𝒫₁ = {P₁ ∈ ℳ₁ : D(P₁ ‖ P₀) < ∞ ∧ MemLp id 2 P₁ ∧ Var(P₁) ≤ V}`
with `Var^{tP₁}(X) ≤ V`, the tilted CuSum test `cusumRule P₀ tP₁ |ln α|` solves the minimax
robust mean-change problem asymptotically as `α → 0+` with worst-case delay rate
`|ln α| / (lam * η - knownPreCgf P₀ lam)`. -/
theorem known_pre_asymp_opt {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h0 : 0 ∈ interior (integrableExpSet id P₀)) (hσ : 0 < variance id P₀)
    {lam η V : ℝ} (hlam : lam ∈ interior (integrableExpSet id P₀)) (hlam_pos : 0 < lam)
    (hderiv : deriv (cgf id P₀) lam = η)
    (hV_tP₁ : variance id (tiltedPostMeasure P₀ lam) ≤ V) :
    let tP₁ := tiltedPostMeasure P₀ lam
    let I := lam * η - knownPreCgf P₀ lam
    let 𝒫₁ := {P₁ ∈ meanThresholdClass η |
      klDiv P₁ P₀ ≠ ⊤ ∧ MemLp (id : ℝ → ℝ) 2 P₁ ∧ variance id P₁ ≤ V}
    let worstWadd (τ : (ℕ → ℝ) → WithTop ℕ) : ℝ≥0∞ :=
      ⨆ (P₁ : ℕ → Measure ℝ) (_ : ∀ t, P₁ t ∈ 𝒫₁), wadd (fun _ ↦ P₀) P₁ τ
    let minimaxWadd (α : ℝ) : ℝ≥0∞ :=
      ⨅ τ ∈ feasibleStoppingTimes {P₀} α, worstWadd τ
    let maximinWadd (α : ℝ) : ℝ≥0∞ :=
      ⨆ (P₁ : ℕ → Measure ℝ) (_ : ∀ t, P₁ t ∈ 𝒫₁),
        ⨅ τ ∈ feasibleStoppingTimes {P₀} α, wadd (fun _ ↦ P₀) P₁ τ
    (∀ α ∈ Set.Ioo (0 : ℝ) 1,
      cusumRule P₀ tP₁ |Real.log α| ∈ feasibleStoppingTimes {P₀} α) ∧
      Tendsto (fun α ↦ (worstWadd (cusumRule P₀ tP₁ |Real.log α|)).toReal /
        (|Real.log α| / I)) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun α ↦ (minimaxWadd α).toReal / (|Real.log α| / I)) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun α ↦ (maximinWadd α).toReal / (|Real.log α| / I)) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun α ↦ (worstWadd (cusumRule P₀ tP₁ |Real.log α|)).toReal /
        (minimaxWadd α).toReal) (𝓝[>] 0) (𝓝 1) := by
  intro tP₁ I 𝒫₁ worstWadd minimaxWadd maximinWadd
  have _ : IsProbabilityMeasure tP₁ := isProbabilityMeasure_tiltedPostMeasure (interior_subset hlam)
  obtain ⟨hws, hvar_all⟩ := isWSBounded_knownPre h0 hlam hlam_pos.le hderiv hV_tP₁
  have hkl_pos : 0 < (klDiv tP₁ P₀).toReal := klDiv_tiltedPostMeasure_pos h0 hσ hlam hlam_pos
  have hkl_ne_top : klDiv tP₁ P₀ ≠ ⊤ := by
    rw [klDiv_tiltedPostMeasure h0 hlam]; exact ENNReal.ofReal_ne_top
  have hI_eq : (klDiv tP₁ P₀).toReal = I := by
    have heq : klDiv tP₁ P₀ = ENNReal.ofReal I := by
      rw [klDiv_tiltedPostMeasure h0 hlam, hderiv]
    have hnn : 0 ≤ I := by
      have hto : 0 ≤ (klDiv (P₀.tilted (lam * id ·)) (P₀.tilted ((0 : ℝ) * id ·))).toReal :=
        ENNReal.toReal_nonneg
      rw [toReal_klDiv_tilted_mul hlam h0, cgf_zero, hderiv] at hto
      dsimp [I]; rw [knownPreCgf_apply]; linarith
    rw [heq, ENNReal.toReal_ofReal hnn]
  have hasym := asymp_opt_non_stat hws
    (fun _ hP ↦ (mem_singleton_iff.mp hP) ▸ inferInstance)
    (fun _ hP ↦ (mem_meanThresholdClass_iff.mp hP.1).1)
    (absolutelyContinuous_tiltedPostMeasure (interior_subset hlam))
    (fun _ hP ↦ (mem_singleton_iff.mp hP).symm ▸ Measure.AbsolutelyContinuous.rfl)
    hkl_pos hkl_ne_top ⟨lam ^ 2 * V, hvar_all⟩
  have hworst_eq : ∀ τ : (ℕ → ℝ) → WithTop ℕ,
      (⨆ (Q₀ : ℕ → Measure ℝ) (_ : ∀ t, Q₀ t ∈ ({P₀} : Set (Measure ℝ)))
        (P₁ : ℕ → Measure ℝ) (_ : ∀ t, P₁ t ∈ 𝒫₁), wadd Q₀ P₁ τ) = worstWadd τ := by
    intro τ
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun Q₀ hQ₀ ↦ ?_
      have hQ₀_eq : Q₀ = fun _ ↦ P₀ := funext fun t ↦ mem_singleton_iff.mp (hQ₀ t)
      rw [hQ₀_eq]
    · exact le_iSup₂_of_le (fun _ ↦ P₀) (fun _ ↦ mem_singleton P₀) le_rfl
  have hmaximin_eq : ∀ α : ℝ,
      (⨆ (Q₀ : ℕ → Measure ℝ) (_ : ∀ t, Q₀ t ∈ ({P₀} : Set (Measure ℝ)))
        (P₁ : ℕ → Measure ℝ) (_ : ∀ t, P₁ t ∈ 𝒫₁),
          ⨅ τ ∈ feasibleStoppingTimes {P₀} α, wadd Q₀ P₁ τ) = maximinWadd α := by
    intro α
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun Q₀ hQ₀ ↦ ?_
      have hQ₀_eq : Q₀ = fun _ ↦ P₀ := funext fun t ↦ mem_singleton_iff.mp (hQ₀ t)
      rw [hQ₀_eq]
    · exact le_iSup₂_of_le (fun _ ↦ P₀) (fun _ ↦ mem_singleton P₀) le_rfl
  rcases hasym with ⟨hfeas, h1, h2, h3, h4⟩
  dsimp only [tP₁, I, 𝒫₁, worstWadd, minimaxWadd, maximinWadd]
  dsimp only at h1 h2 h3 h4
  dsimp only [tP₁, I, 𝒫₁, worstWadd, maximinWadd] at hworst_eq hmaximin_eq hI_eq
  simp_rw [hworst_eq] at h1 h2 h4
  simp_rw [hmaximin_eq] at h3
  simp_rw [hI_eq] at h1 h2 h3
  exact ⟨hfeas, h1, h2, h3, h4⟩

/-- **Theorem 3.1 on `[0, 1]`-bounded distributions (`known_pre_asymp_opt_bounded`)**: on
`{P₁ ∈ boundedMeanThresholdClass η | klDiv P₁ P₀ ≠ ⊤}`, the `L²` and uniform variance bounds
hold automatically with `V = 1 / 4`, so `cusumRule P₀ tP₁ |ln α|` is asymptotically minimax
optimal whenever `P₀` is `[0, 1]`-supported (making `tP₁ ∈ boundedMeanThresholdClass η`). -/
theorem known_pre_asymp_opt_bounded {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h0 : 0 ∈ interior (integrableExpSet id P₀)) (hσ : 0 < variance id P₀)
    (hsupp : ∀ᵐ x ∂P₀, x ∈ Icc (0 : ℝ) 1)
    {lam η : ℝ} (hlam : lam ∈ interior (integrableExpSet id P₀)) (hlam_pos : 0 < lam)
    (hderiv : deriv (cgf id P₀) lam = η) :
    let tP₁ := tiltedPostMeasure P₀ lam
    let I := lam * η - knownPreCgf P₀ lam
    let 𝒫₁ := {P₁ ∈ boundedMeanThresholdClass η | klDiv P₁ P₀ ≠ ⊤}
    let worstWadd (τ : (ℕ → ℝ) → WithTop ℕ) : ℝ≥0∞ :=
      ⨆ (P₁ : ℕ → Measure ℝ) (_ : ∀ t, P₁ t ∈ 𝒫₁), wadd (fun _ ↦ P₀) P₁ τ
    let minimaxWadd (α : ℝ) : ℝ≥0∞ :=
      ⨅ τ ∈ feasibleStoppingTimes {P₀} α, worstWadd τ
    let maximinWadd (α : ℝ) : ℝ≥0∞ :=
      ⨆ (P₁ : ℕ → Measure ℝ) (_ : ∀ t, P₁ t ∈ 𝒫₁),
        ⨅ τ ∈ feasibleStoppingTimes {P₀} α, wadd (fun _ ↦ P₀) P₁ τ
    (∀ α ∈ Set.Ioo (0 : ℝ) 1,
      cusumRule P₀ tP₁ |Real.log α| ∈ feasibleStoppingTimes {P₀} α) ∧
      Tendsto (fun α ↦ (worstWadd (cusumRule P₀ tP₁ |Real.log α|)).toReal /
        (|Real.log α| / I)) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun α ↦ (minimaxWadd α).toReal / (|Real.log α| / I)) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun α ↦ (maximinWadd α).toReal / (|Real.log α| / I)) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun α ↦ (worstWadd (cusumRule P₀ tP₁ |Real.log α|)).toReal /
        (minimaxWadd α).toReal) (𝓝[>] 0) (𝓝 1) := by
  intro tP₁ I 𝒫₁ worstWadd minimaxWadd maximinWadd
  have _ : IsProbabilityMeasure tP₁ := isProbabilityMeasure_tiltedPostMeasure (interior_subset hlam)
  have hvar_le : ∀ P₁ : Measure ℝ, [IsProbabilityMeasure P₁] →
      (∀ᵐ x ∂P₁, x ∈ Icc (0 : ℝ) 1) → MemLp (id : ℝ → ℝ) 2 P₁ ∧ variance id P₁ ≤ 1 / 4 := by
    intro P₁ _ hP₁_supp
    have hL2 : MemLp (id : ℝ → ℝ) 2 P₁ :=
      memLp_of_bounded hP₁_supp measurable_id.aestronglyMeasurable 2
    refine ⟨hL2, ?_⟩
    rw [← variance_sub_const measurable_id.aestronglyMeasurable (1 / 2)]
    refine (variance_le_expectation_sq (measurable_id.sub_const _).aestronglyMeasurable).trans ?_
    have hpt : (fun x : ℝ ↦ (x - 1 / 2) ^ 2) ≤ᵐ[P₁] fun _ ↦ (1 / 4 : ℝ) := by
      filter_upwards [hP₁_supp] with x hx
      have h1 : |x - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [← sq_abs (x - 1 / 2)]
      nlinarith [abs_nonneg (x - 1 / 2)]
    simpa using integral_mono_ae ((hL2.sub (memLp_const _)).integrable_sq) (integrable_const _) hpt
  have htP₁_supp : ∀ᵐ x ∂tP₁, x ∈ Icc (0 : ℝ) 1 :=
    (tiltedPostMeasure_absolutelyContinuous P₀ lam) hsupp
  have htP₁_var : variance id tP₁ ≤ 1 / 4 := (hvar_le tP₁ htP₁_supp).2
  have h𝒫₁_set : {P₁ ∈ boundedMeanThresholdClass η | klDiv P₁ P₀ ≠ ⊤} =
      {P₁ ∈ meanThresholdClass η |
        klDiv P₁ P₀ ≠ ⊤ ∧ MemLp (id : ℝ → ℝ) 2 P₁ ∧ variance id P₁ ≤ 1 / 4} := by
    ext P₁
    constructor
    · intro hP₁
      rcases mem_boundedMeanThresholdClass_iff.mp hP₁.1 with ⟨hprob, hP₁_supp, hmean⟩
      have hv := hvar_le P₁ hP₁_supp
      exact ⟨boundedMeanThresholdClass_subset_meanThresholdClass η hP₁.1,
        hP₁.2, hv.1, hv.2⟩
    · intro hP₁
      rcases mem_meanThresholdClass_iff.mp hP₁.1 with ⟨hprob, _, hmean⟩
      obtain ⟨h_ac, _⟩ := klDiv_ne_top_iff.mp hP₁.2.1
      exact ⟨mem_boundedMeanThresholdClass_iff.mpr ⟨hprob, h_ac hsupp, hmean⟩, hP₁.2.1⟩
  dsimp only [tP₁, I, 𝒫₁, worstWadd, minimaxWadd, maximinWadd]
  simp_rw [h𝒫₁_set]
  have hres := known_pre_asymp_opt h0 hσ hlam hlam_pos hderiv htP₁_var
  dsimp only at hres
  exact hres

end KnownPreOptimality

/-! ### Case 1 Errata counterexamples and joint non-vacuity witness -/

section KnownPreErrataAndWitness

/-- **Case 1 Erratum (`tilted_opt_kl_counterexample_no_root`)**: Theorem 3.1 assumes `P₀` has
Lebesgue density and mean `μ₀ < η` without requiring `P₀(X > η) > 0` (or an upper crossing of
`η`). For uniform `P₀` on `[0, 1/2]` and `η = 1`, `P₀` has bounded density, support in `[0, 1]`,
`integrableExpSet id P₀ = univ`, mean `< 1`, and positive variance, yet `κ₀'(λ) ≠ 1` for all `λ`. -/
theorem tilted_opt_kl_counterexample_no_root :
    ∃ (P₀ : Measure ℝ) (_ : IsProbabilityMeasure P₀) (p₀ : ℝ → ℝ) (η : ℝ),
      P₀ = volume.withDensity (fun x ↦ ENNReal.ofReal (p₀ x)) ∧
      (∀ x, 0 ≤ p₀ x ∧ p₀ x ≤ 2) ∧
      (∀ᵐ x ∂P₀, x ∈ Icc (0 : ℝ) 1) ∧
      integrableExpSet id P₀ = Set.univ ∧
      ∫ x, x ∂P₀ < η ∧ 0 < variance id P₀ ∧
      ∀ lam ∈ interior (integrableExpSet id P₀), deriv (cgf id P₀) lam ≠ η := by
  let p₀ : ℝ → ℝ := (Icc (0 : ℝ) (1 / 2)).indicator fun _ ↦ 2
  let P₀ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (p₀ x)
  have hp₀_meas : Measurable fun x : ℝ ↦ ENNReal.ofReal (p₀ x) :=
    ENNReal.measurable_ofReal.comp (measurable_const.indicator measurableSet_Icc)
  have hP₀_univ : P₀ Set.univ = 1 := by
    rw [show P₀ Set.univ = ∫⁻ x, ENNReal.ofReal (p₀ x) ∂volume by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ],
      show (fun x ↦ ENNReal.ofReal (p₀ x)) = (Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (2 : ℝ≥0∞))
        by
          ext x; dsimp only [p₀]
          by_cases hx : x ∈ Icc (0 : ℝ) (1 / 2)
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, ENNReal.ofReal_ofNat]
          · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, ENNReal.ofReal_zero],
      lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
      show (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2 - 0) = ENNReal.ofReal 2 * ENNReal.ofReal (1 / 2) by
        norm_num [ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul zero_le_two]
    norm_num
  let _ : IsProbabilityMeasure P₀ := ⟨hP₀_univ⟩
  have hsupp_half : ∀ᵐ x ∂P₀, x ∈ Icc (0 : ℝ) (1 / 2) := by
    rw [ae_iff]
    change P₀ (Icc (0 : ℝ) (1 / 2))ᶜ = 0
    rw [withDensity_apply _ measurableSet_Icc.compl]
    exact setLIntegral_eq_zero measurableSet_Icc.compl fun x hx ↦ by
      dsimp only [p₀]; rw [Set.indicator_of_notMem hx, ENNReal.ofReal_zero]; rfl
  have hsupp : ∀ᵐ x ∂P₀, x ∈ Icc (0 : ℝ) 1 :=
    hsupp_half.mono fun x hx ↦ ⟨hx.1, hx.2.trans (by norm_num)⟩
  have hexp_univ : integrableExpSet id P₀ = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun t ↦
      integrable_exp_mul_of_mem_Icc (a := 0) (b := 1) measurable_id.aemeasurable hsupp
  have h0_mem : 0 ∈ interior (integrableExpSet id P₀) := by rw [hexp_univ, interior_univ]; trivial
  have hmean_lt : ∫ x, x ∂P₀ < 1 := by
    have hid_int : Integrable (id : ℝ → ℝ) P₀ := integrable_of_mem_interior_integrableExpSet h0_mem
    have hle : ∫ x, x ∂P₀ ≤ ∫ _x, (1 / 2 : ℝ) ∂P₀ :=
      integral_mono_ae hid_int (integrable_const _) (hsupp_half.mono fun _ hx ↦ hx.2)
    simpa using hle.trans_lt (by norm_num)
  have hvar_pos : 0 < variance id P₀ := by
    refine lt_of_le_of_ne (variance_nonneg _ _) fun hzero ↦ ?_
    have hae : (id : ℝ → ℝ) =ᵐ[P₀] fun _ ↦ ∫ y, y ∂P₀ :=
      ae_eq_integral_of_variance_eq_zero (memLp_of_mem_interior_integrableExpSet h0_mem 2)
        hzero.symm
    let c := ∫ y, y ∂P₀
    have hnull_sing : P₀ {c} = 0 :=
      (withDensity_absolutelyContinuous _ _) (measure_singleton c)
    have hnull_compl : P₀ ({c}ᶜ) = 0 := ae_iff.mpr hae
    have h1 : P₀ Set.univ ≤ P₀ {c} + P₀ ({c}ᶜ) := by
      rw [← Set.union_compl_self {c}]
      exact measure_union_le _ _
    rw [measure_univ, hnull_sing, hnull_compl, add_zero] at h1
    exact one_ne_zero (le_antisymm h1 _root_.zero_le)
  refine ⟨P₀, inferInstance, p₀, 1, rfl, fun x ↦ ?_, hsupp, hexp_univ, hmean_lt, hvar_pos, ?_⟩
  · by_cases hx : x ∈ Icc (0 : ℝ) (1 / 2)
    · dsimp only [p₀]; rw [Set.indicator_of_mem hx]; norm_num
    · dsimp only [p₀]; rw [Set.indicator_of_notMem hx]; norm_num
  · intro lam hlam heq
    have _ : IsProbabilityMeasure (P₀.tilted (lam * id ·)) :=
      isProbabilityMeasure_tilted (interior_subset hlam)
    have hle_half : deriv (cgf id P₀) lam ≤ 1 / 2 := by
      rw [← integral_tilted_mul_self hlam]
      have hsupp_t : ∀ᵐ x ∂(P₀.tilted (lam * id ·)), x ≤ 1 / 2 :=
        (tilted_absolutelyContinuous P₀ _).ae_le (hsupp_half.mono fun _ hx ↦ hx.2)
      have hint_t : Integrable (id : ℝ → ℝ) (P₀.tilted (lam * id ·)) :=
        (memLp_tilted_mul hlam 1).integrable le_rfl
      have hmono := integral_mono_ae hint_t (integrable_const (1 / 2 : ℝ)) hsupp_t
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
      exact hmono
    linarith

private noncomputable def twoBoxEps (t : ℕ) : ℝ := 1 / (4 * ((t : ℝ) + 2))
private noncomputable def twoBoxShift (t : ℕ) : ℝ := 2 / twoBoxEps t
private noncomputable def twoBoxDensity (t : ℕ) (x : ℝ) : ℝ :=
  (Icc (-1 : ℝ) 0).indicator (fun _ ↦ 1 - twoBoxEps t) x +
    (Icc (twoBoxShift t) (twoBoxShift t + 1)).indicator (fun _ ↦ twoBoxEps t) x
private noncomputable def twoBoxMeasure (t : ℕ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (twoBoxDensity t x))

private lemma twoBoxEps_pos (t : ℕ) : 0 < twoBoxEps t := by dsimp [twoBoxEps]; positivity
private lemma twoBoxEps_le_eighth (t : ℕ) : twoBoxEps t ≤ 1 / 8 :=
  one_div_le_one_div_of_le (by norm_num)
    (by have ht : (8 : ℝ) ≤ 4 * ((t : ℝ) + 2) := by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
        exact ht)
private lemma sixteen_le_twoBoxShift (t : ℕ) : 16 ≤ twoBoxShift t :=
  (le_div_iff₀ (twoBoxEps_pos t)).mpr (by linarith [twoBoxEps_le_eighth t])
private lemma twoBox_disjoint (t : ℕ) :
    Disjoint (Icc (-1 : ℝ) 0) (Icc (twoBoxShift t) (twoBoxShift t + 1)) :=
  disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1, sixteen_le_twoBoxShift t]
private lemma twoBoxDensity_nonneg (t : ℕ) (x : ℝ) : 0 ≤ twoBoxDensity t x :=
  add_nonneg (indicator_nonneg (fun _ _ ↦ by linarith [twoBoxEps_le_eighth t]) x)
    (indicator_nonneg (fun _ _ ↦ (twoBoxEps_pos t).le) x)
private lemma measurable_twoBoxDensity (t : ℕ) : Measurable (twoBoxDensity t) :=
  (measurable_const.indicator measurableSet_Icc).add (measurable_const.indicator measurableSet_Icc)

private lemma twoBoxMeasure_ae_mem (t : ℕ) : ∀ᵐ x ∂twoBoxMeasure t,
    x ∈ Icc (-1 : ℝ) 0 ∪ Icc (twoBoxShift t) (twoBoxShift t + 1) := by
  have hm := ((measurableSet_Icc (a := (-1 : ℝ)) (b := 0)).union
    (measurableSet_Icc (a := twoBoxShift t) (b := twoBoxShift t + 1))).compl
  rw [ae_iff]; change (twoBoxMeasure t) _ᶜ = 0; rw [twoBoxMeasure, withDensity_apply _ hm]
  exact setLIntegral_eq_zero hm fun x hx ↦ by
    have h1 : x ∉ Icc (-1 : ℝ) 0 := fun h ↦ hx (Or.inl h)
    have h2 : x ∉ Icc (twoBoxShift t) (twoBoxShift t + 1) := fun h ↦ hx (Or.inr h)
    have hd0 : twoBoxDensity t x = 0 := by simp [twoBoxDensity, h1, h2]
    simp [hd0]

private lemma twoBoxMeasure_integral_eq {t : ℕ} {g : ℝ → ℝ}
    (hg1 : IntegrableOn g (Icc (-1 : ℝ) 0) volume)
    (hg2 : IntegrableOn g (Icc (twoBoxShift t) (twoBoxShift t + 1)) volume) :
    Integrable g (twoBoxMeasure t) ∧ ∫ x, g x ∂twoBoxMeasure t =
      (1 - twoBoxEps t) * (∫ x in Icc (-1 : ℝ) 0, g x) +
        twoBoxEps t * (∫ x in Icc (twoBoxShift t) (twoBoxShift t + 1), g x) := by
  let φ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (twoBoxDensity t x)
  have hφ_m : Measurable φ := ENNReal.measurable_ofReal.comp (measurable_twoBoxDensity t)
  have hφ_lt : ∀ᵐ x ∂volume, φ x < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hprod : (fun x ↦ (φ x).toReal • g x) =
      (Icc (-1 : ℝ) 0).indicator (fun x ↦ (1 - twoBoxEps t) * g x) +
        (Icc (twoBoxShift t) (twoBoxShift t + 1)).indicator (fun x ↦ twoBoxEps t * g x) := by
    ext x; rw [smul_eq_mul, ENNReal.toReal_ofReal (twoBoxDensity_nonneg t x)]
    by_cases h1 : x ∈ Icc (-1 : ℝ) 0
    · simp [twoBoxDensity, h1, disjoint_left.mp (twoBox_disjoint t) h1]
    · by_cases h2 : x ∈ Icc (twoBoxShift t) (twoBoxShift t + 1) <;> simp [twoBoxDensity, h1, h2]
  have hi1 := (integrable_indicator_iff measurableSet_Icc).mpr (hg1.const_mul (1 - twoBoxEps t))
  have hi2 := (integrable_indicator_iff measurableSet_Icc).mpr (hg2.const_mul (twoBoxEps t))
  refine ⟨by
    change Integrable g (volume.withDensity φ)
    rw [integrable_withDensity_iff_integrable_smul' hφ_m hφ_lt, hprod]; exact hi1.add hi2, ?_⟩
  change ∫ x, g x ∂(volume.withDensity φ) = _
  rw [integral_withDensity_eq_integral_toReal_smul hφ_m hφ_lt, hprod, Pi.add_def,
    integral_add hi1 hi2, integral_indicator measurableSet_Icc,
    integral_indicator measurableSet_Icc, integral_const_mul, integral_const_mul]

private lemma isProbabilityMeasure_twoBoxMeasure (t : ℕ) :
    IsProbabilityMeasure (twoBoxMeasure t) := by
  have h := twoBoxMeasure_integral_eq (t := t) (g := fun _ ↦ (1 : ℝ))
    continuousOn_const.integrableOn_Icc continuousOn_const.integrableOn_Icc
  have h1 : ∫ x, (1 : ℝ) ∂twoBoxMeasure t = 1 := by
    rw [h.2, setIntegral_const, setIntegral_const]
    simp [measureReal_def, Real.volume_Icc]
  exact ⟨by simpa [h1] using
    (ofReal_integral_eq_lintegral_ofReal h.1 (ae_of_all _ fun _ ↦ zero_le_one)).symm⟩

private lemma twoBoxMeasure_klDiv_ne_top (t : ℕ) :
    klDiv (twoBoxMeasure t) (gaussianReal 0 1) ≠ ⊤ := by
  let _ : IsProbabilityMeasure (twoBoxMeasure t) := isProbabilityMeasure_twoBoxMeasure t
  have h_ac_vol : twoBoxMeasure t ≪ volume := withDensity_absolutelyContinuous _ _
  refine klDiv_ne_top (h_ac_vol.trans (gaussianReal_absolutelyContinuous' 0 one_ne_zero)) ?_
  have hm_d : Measurable (fun x : ℝ ↦ ENNReal.ofReal (twoBoxDensity t x)) :=
    ENNReal.measurable_ofReal.comp (measurable_twoBoxDensity t)
  have hrn : (twoBoxMeasure t).rnDeriv (gaussianReal 0 1) =ᵐ[twoBoxMeasure t]
      fun x ↦ ENNReal.ofReal (twoBoxDensity t x) / gaussianPDF 0 1 x := by
    filter_upwards [(h_ac_vol.trans (gaussianReal_absolutelyContinuous' 0 one_ne_zero)).ae_le
        (Measure.rnDeriv_eq_div h_ac_vol (gaussianReal_absolutelyContinuous 0 one_ne_zero)),
      h_ac_vol.ae_le (Measure.rnDeriv_withDensity volume hm_d),
      h_ac_vol.ae_le (rnDeriv_gaussianReal 0 1)] with x hx hx1 hx2
    dsimp only [twoBoxMeasure] at hx ⊢
    rw [hx, hx1, hx2]
  refine Integrable.of_bound (measurable_llr _ _).aestronglyMeasurable
    (|Real.log (twoBoxEps t)| + |Real.log (Real.sqrt (2 * Real.pi))| +
      (twoBoxShift t + 1) ^ 2 / 2 + 1) ?_
  filter_upwards [hrn, twoBoxMeasure_ae_mem t] with x hrx hx_mem
  rw [Real.norm_eq_abs, llr, hrx, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (twoBoxDensity_nonneg t x), toReal_gaussianPDF]
  have hd_val : twoBoxDensity t x = 1 - twoBoxEps t ∨ twoBoxDensity t x = twoBoxEps t :=
    hx_mem.elim
      (fun h1 ↦ Or.inl (by simp [twoBoxDensity, h1, disjoint_left.mp (twoBox_disjoint t) h1]))
      (fun h2 ↦ Or.inr (by simp [twoBoxDensity, h2, disjoint_right.mp (twoBox_disjoint t) h2]))
  have hε8 := twoBoxEps_le_eighth t; have hε0 := twoBoxEps_pos t
  have hd_ge : twoBoxEps t ≤ twoBoxDensity t x := hd_val.elim (fun h ↦ by linarith) (fun h ↦ h.ge)
  have hd_le : twoBoxDensity t x ≤ 1 := hd_val.elim (fun h ↦ by linarith) (fun h ↦ by linarith)
  have hd_pos : 0 < twoBoxDensity t x := hε0.trans_le hd_ge
  rw [Real.log_div hd_pos.ne' (gaussianPDFReal_pos 0 1 x one_ne_zero).ne']
  have hlog_d : |Real.log (twoBoxDensity t x)| ≤ |Real.log (twoBoxEps t)| := by
    rw [abs_le]; have := Real.log_le_log hε0 hd_ge; have := Real.log_nonpos hd_pos.le hd_le
    constructor <;>
      linarith [neg_abs_le (Real.log (twoBoxEps t)), abs_nonneg (Real.log (twoBoxEps t))]
  have hlog_g : |Real.log (gaussianPDFReal 0 1 x)| ≤
      |Real.log (Real.sqrt (2 * Real.pi))| + (twoBoxShift t + 1) ^ 2 / 2 := by
    have h16 := sixteen_le_twoBoxShift t
    have hx_le : |x| ≤ twoBoxShift t + 1 := abs_le.mpr (hx_mem.elim
      (fun h1 ↦ ⟨by linarith [h1.1], by linarith [h1.2]⟩)
      (fun h2 ↦ ⟨by linarith [h2.1], by linarith [h2.2]⟩))
    have hsq : x ^ 2 ≤ (twoBoxShift t + 1) ^ 2 :=
      sq_abs x ▸ pow_le_pow_left₀ (abs_nonneg _) hx_le 2
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    calc |Real.log ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))|
        = |-Real.log (Real.sqrt (2 * Real.pi)) + -x ^ 2 / 2| := by
            rw [Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')
              (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
      _ ≤ |-Real.log (Real.sqrt (2 * Real.pi))| + |-x ^ 2 / 2| := abs_add_le _ _
      _ = |Real.log (Real.sqrt (2 * Real.pi))| + x ^ 2 / 2 := by
            rw [abs_neg, neg_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 2)]
      _ ≤ |Real.log (Real.sqrt (2 * Real.pi))| + (twoBoxShift t + 1) ^ 2 / 2 := by gcongr
  exact (abs_sub _ _).trans (by linarith)

private lemma tilted_gaussianZeroOne_one_eq :
    tiltedPostMeasure (gaussianReal 0 1) 1 = gaussianReal 1 1 := by
  have hm : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (x - 1 / 2)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have h1 : tiltedPostMeasure (gaussianReal 0 1) 1 =
      (gaussianReal 0 1).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (x - 1 / 2))) := by
    refine Measure.ext fun s hs ↦ ?_
    rw [tiltedPostMeasure_def, tilted_apply' _ _ hs, withDensity_apply _ hs]
    refine setLIntegral_congr_fun hs fun a _ ↦ ?_
    have hmgf : ∫ x, Real.exp (1 * x) ∂gaussianReal 0 1 = Real.exp (1 / 2) := by
      change mgf id (gaussianReal 0 1) 1 = Real.exp (1 / 2)
      rw [mgf_id_gaussianReal]
      norm_num
    rw [hmgf, one_mul, ← Real.exp_sub]
  rw [h1, gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianReal_of_var_ne_zero 1 one_ne_zero,
    ← withDensity_mul volume (measurable_gaussianPDF 0 1) hm]
  congr 1; ext x; simp only [Pi.mul_apply, gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_assoc, ← Real.exp_add]
  exact congrArg ENNReal.ofReal (congrArg _ (congrArg Real.exp (by ring)))

private lemma twoBox_indep_split (P₀ P₁ : ℕ → Measure ℝ)
    [∀ t, IsProbabilityMeasure (P₀ t)] [∀ t, IsProbabilityMeasure (P₁ t)] (ν cut : ℕ) :
    Indep (⨆ i ∈ {i : ℕ | i < cut}, MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω i) inferInstance)
      (⨆ i ∈ {i : ℕ | cut ≤ i}, MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω i) inferInstance)
      (changePointMeasure P₀ P₁ ν) :=
  indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le)
    (iIndepFun_changePointMeasure P₀ P₁ ν).iIndep
    (disjoint_left.mpr fun _ h1 h2 ↦ by simp only [mem_ofPred_eq] at h1 h2; omega)

private lemma obsFiltration_le_comap_lt_twoBox (k : ℕ) :
    obsFiltration k ≤ ⨆ i ∈ {i : ℕ | i < k},
      MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω i) inferInstance := by
  rw [obsFiltration_def, prefixFiltration_def]
  exact iSup₂_le fun i hi ↦ le_iSup₂_of_le i hi le_rfl

/-- **Case 1 Erratum (`known_pre_literal_counterexample`)**: even when `P₀ = gaussianReal 0 1`
(`∫ X = 0 < η = 1`, `λ^* = 1`, `tP₁ = gaussianReal 1 1`), the literal class `meanThresholdClass 1`
(i) fails `IsWSBounded` (due to singular measures like `Measure.dirac 1`), and (ii) admits an
explicit non-stationary sequence `P₁ : ℕ → Measure ℝ` of finite-KL, `L²`, Lebesgue-density
measures in `meanThresholdClass 1` such that `wadd (fun _ ↦ P₀) P₁ (cusumRule P₀ tP₁ b) = ⊤`
for every threshold `b > 0`. -/
theorem known_pre_literal_counterexample :
    ∃ (P₀ : Measure ℝ) (_ : IsProbabilityMeasure P₀)
      (tP₁ : Measure ℝ) (_ : IsProbabilityMeasure tP₁) (η lam : ℝ) (P₁ : ℕ → Measure ℝ),
      0 ∈ interior (integrableExpSet id P₀) ∧ 0 < variance id P₀ ∧ ∫ x, x ∂P₀ < η ∧
      lam ∈ interior (integrableExpSet id P₀) ∧ 0 < lam ∧ deriv (cgf id P₀) lam = η ∧
      tP₁ = tiltedPostMeasure P₀ lam ∧
      P₀ ≪ volume ∧ tP₁ ≪ volume ∧
      ¬ IsWSBounded {P₀} (meanThresholdClass η) P₀ tP₁ ∧
      (∀ t, P₁ t ∈ meanThresholdClass η ∧ P₁ t ≪ volume ∧
        klDiv (P₁ t) P₀ ≠ ⊤ ∧ MemLp (id : ℝ → ℝ) 2 (P₁ t)) ∧
      (∀ b : ℝ, 0 < b → wadd (fun _ ↦ P₀) P₁ (cusumRule P₀ tP₁ b) = ⊤) := by
  let P₀ : Measure ℝ := gaussianReal 0 1
  let tP₁ : Measure ℝ := tiltedPostMeasure P₀ 1
  have _ : IsProbabilityMeasure tP₁ := by
    rw [show tP₁ = gaussianReal 1 1 from tilted_gaussianZeroOne_one_eq]; infer_instance
  have htP₁_eq : tP₁ = gaussianReal 1 1 := tilted_gaussianZeroOne_one_eq
  have hexp_univ : integrableExpSet id P₀ = Set.univ := integrableExpSet_id_gaussianReal
  have h0_mem : 0 ∈ interior (integrableExpSet id P₀) := by rw [hexp_univ, interior_univ]; trivial
  have h1_mem : (1 : ℝ) ∈ interior (integrableExpSet id P₀) := by
    rw [hexp_univ, interior_univ]; trivial
  have hcgf_eq : cgf id P₀ = fun t : ℝ ↦ t ^ 2 / 2 := by
    ext t; simp [P₀, cgf, mgf_id_gaussianReal]
  have hderiv1 : deriv (cgf id P₀) 1 = 1 := by
    rw [hcgf_eq]
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) 1 1 := by
      simpa using ((hasDerivAt_pow 2 (1 : ℝ)).div_const 2)
    exact hd.deriv
  have hnot_ws : ¬ IsWSBounded {P₀} (meanThresholdClass 1) P₀ tP₁ := by
    intro hws
    have hdirac_mem : Measure.dirac (1 : ℝ) ∈ meanThresholdClass 1 :=
      mem_meanThresholdClass_iff.mpr ⟨inferInstance, integrable_dirac (by norm_num), by simp⟩
    have hne : klDiv (Measure.dirac 1) P₀ ≠ ⊤ := ((isWSBounded_iff.mp hws).2.2.1 _ hdirac_mem).1
    have hac : Measure.dirac (1 : ℝ) ≪ P₀ := (klDiv_ne_top_iff.mp hne).1
    have hnull : P₀ {1} = 0 :=
      (gaussianReal_absolutelyContinuous 0 one_ne_zero) (measure_singleton 1)
    have h1 : (Measure.dirac (1 : ℝ)) {1} = 0 := hac hnull
    simp at h1
  have hprob_P₁ := isProbabilityMeasure_twoBoxMeasure
  have hP₁_props : ∀ t : ℕ, twoBoxMeasure t ∈ meanThresholdClass 1 ∧
      twoBoxMeasure t ≪ volume ∧ klDiv (twoBoxMeasure t) P₀ ≠ ⊤ ∧
      MemLp (id : ℝ → ℝ) 2 (twoBoxMeasure t) := by
    intro t
    have _ : IsProbabilityMeasure (twoBoxMeasure t) := hprob_P₁ t
    have hid := twoBoxMeasure_integral_eq (t := t) (g := fun x : ℝ ↦ x)
      continuousOn_id.integrableOn_Icc continuousOn_id.integrableOn_Icc
    have hmul : twoBoxEps t * twoBoxShift t = 2 := mul_div_cancel₀ 2 (twoBoxEps_pos t).ne'
    have hmean_val : ∫ x, x ∂twoBoxMeasure t = 3 / 2 + twoBoxEps t := by
      rw [hid.2, show ∫ x in Icc (-1 : ℝ) 0, x = -1 / 2 by
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
            integral_id]; norm_num,
        show ∫ x in Icc (twoBoxShift t) (twoBoxShift t + 1), x = twoBoxShift t + 1 / 2 by
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
            integral_id]; ring,
        mul_add, hmul]
      ring
    have hmean_ge : 1 ≤ ∫ x, x ∂twoBoxMeasure t := by linarith [twoBoxEps_pos t]
    have hL2 : MemLp (id : ℝ → ℝ) 2 (twoBoxMeasure t) := by
      refine memLp_of_bounded (a := -1) (b := twoBoxShift t + 1) ?_
        measurable_id.aestronglyMeasurable 2
      filter_upwards [twoBoxMeasure_ae_mem t] with x hx
      have h16 := sixteen_le_twoBoxShift t
      dsimp only [id]
      exact hx.elim (fun h1 ↦ ⟨h1.1, by linarith [h1.2]⟩)
        (fun h2 ↦ ⟨by linarith [h2.1], h2.2⟩)
    exact ⟨mem_meanThresholdClass_iff.mpr ⟨hprob_P₁ t, hid.1, hmean_ge⟩,
      withDensity_absolutelyContinuous _ _, twoBoxMeasure_klDiv_ne_top t, hL2⟩
  refine ⟨P₀, inferInstance, tP₁, inferInstance, 1, 1, twoBoxMeasure, h0_mem, ?_, ?_, h1_mem,
    one_pos, hderiv1, rfl, gaussianReal_absolutelyContinuous 0 one_ne_zero,
    htP₁_eq ▸ gaussianReal_absolutelyContinuous 1 one_ne_zero, hnot_ws, hP₁_props, fun b hb ↦ ?_⟩
  · simp [P₀, variance_id_gaussianReal]
  · simp [P₀, integral_id_gaussianReal]
  · have hllr_ae : llr tP₁ P₀ =ᵐ[volume] fun x ↦ x - 1 / 2 := by
      simpa [htP₁_eq, P₀] using llr_gaussianReal_one_ae_volume 1 0
    have h_ae : ∀ t, llr tP₁ P₀ =ᵐ[twoBoxMeasure t] fun x ↦ x - 1 / 2 :=
      fun t ↦ (withDensity_absolutelyContinuous _ _).ae_le hllr_ae
    have h_all_N : ∀ N : ℕ, (N : ℝ≥0∞) ≤ wadd (fun _ ↦ P₀) twoBoxMeasure (cusumRule P₀ tP₁ b) := by
      intro N
      let M : ℕ := max (2 * N) 1
      let ν : ℕ := 2 * M + 1
      let P : Measure (ℕ → ℝ) := changePointMeasure (fun _ ↦ P₀) twoBoxMeasure ν
      let A : Set (ℕ → ℝ) := {ω | ∀ k < ν - 1, llr tP₁ P₀ (ω k) ≤ 0}
      let B : Set (ℕ → ℝ) := {ω | ∀ j < M, llr tP₁ P₀ (ω (ν - 1 + j)) ≤ 0}
      have hA_meas : MeasurableSet[obsFiltration (ν - 1)] A :=
        (show A = ⋂ k ∈ Finset.range (ν - 1), {ω : ℕ → ℝ | llr tP₁ P₀ (ω k) ≤ 0} by
          ext; simp [A]) ▸ Finset.measurableSet_biInter _ fun _ hk ↦ ((measurable_llr tP₁ P₀).comp
          (measurable_obsFiltration_of_lt (Finset.mem_range.mp hk))) measurableSet_Iic
      have hB_m : MeasurableSet[⨆ i ∈ {i : ℕ | ν - 1 ≤ i},
          MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω i) inferInstance] B :=
        (show B = ⋂ j ∈ Finset.range M, {ω : ℕ → ℝ | llr tP₁ P₀ (ω (ν - 1 + j)) ≤ 0} by
          ext; simp [B]) ▸ Finset.measurableSet_biInter _ fun j _ ↦ ((measurable_llr tP₁ P₀).comp
          ((comap_measurable _).mono (le_iSup₂_of_le (ν - 1 + j) (Nat.le_add_right _ _) le_rfl)
            le_rfl)) measurableSet_Iic
      have hB_meas : MeasurableSet B := iSup₂_le (fun i _ ↦ (measurable_pi_apply i).comap_le) B hB_m
      have hAB_indep : P (A ∩ B) = P A * P B :=
        ((twoBox_indep_split (fun _ ↦ P₀) twoBoxMeasure ν (ν - 1)).indepSet_of_measurableSet
          (obsFiltration_le_comap_lt_twoBox (ν - 1) A hA_meas) hB_m).measure_inter_eq_mul
      have hA_prob : P A ≠ 0 := by
        dsimp only [P]
        rw [show A = ⋂ k ∈ Finset.range (ν - 1),
            (fun ω : ℕ → ℝ ↦ ω k) ⁻¹' (llr tP₁ P₀ ⁻¹' Iic (0 : ℝ)) by ext; simp [A],
          (iIndepFun_changePointMeasure (fun _ ↦ P₀) twoBoxMeasure ν).meas_biInter
            (S := Finset.range (ν - 1))
            (fun _ _ ↦ ⟨_, (measurable_llr tP₁ P₀) measurableSet_Iic, rfl⟩),
          Finset.prod_ne_zero_iff]
        intro k hk
        rw [← Measure.map_apply (measurable_pi_apply k)
            ((measurable_llr tP₁ P₀) measurableSet_Iic), map_eval_changePointMeasure,
          ite_eq_left_iff.mpr (by have := Finset.mem_range.mp hk; omega)]
        have hm_eq : P₀ (llr tP₁ P₀ ⁻¹' Iic (0 : ℝ)) = P₀ (Iic (1 / 2 : ℝ)) := measure_congr (by
          filter_upwards [(gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le hllr_ae]
            with x hx
          simp only [mem_preimage, mem_Iic, hx]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
        rw [hm_eq]
        exact fun h0 ↦ (by rw [Real.volume_Icc]; simp : volume (Icc (0 : ℝ) (1 / 2)) ≠ 0)
          ((gaussianReal_absolutelyContinuous' 0 one_ne_zero)
            (measure_mono_null (fun _ h ↦ h.2) h0))
      have hP_pos_le : ∀ j, P {ω | 0 < llr tP₁ P₀ (ω (ν - 1 + j))} ≤
          ENNReal.ofReal (1 / (8 * (M : ℝ))) := fun j ↦ by
        have h_eq_P : P {ω | 0 < llr tP₁ P₀ (ω (ν - 1 + j))} =
            twoBoxMeasure (ν - 1 + j) {x : ℝ | 0 < llr tP₁ P₀ x} := by
          have hmp := Measure.map_apply (μ := P) (measurable_pi_apply (ν - 1 + j))
            ((measurable_llr tP₁ P₀) (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))))
          rw [map_eval_changePointMeasure, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)] at hmp
          exact hmp.symm
        rw [h_eq_P]
        refine (measure_mono_ae <| by
          filter_upwards [h_ae (ν - 1 + j), twoBoxMeasure_ae_mem (ν - 1 + j)]
            with x hl hm hgt
          exact hm.elim (fun h1 ↦ absurd (show 0 < llr tP₁ P₀ x from hgt) (by linarith [h1.2, hl]))
            id).trans ?_
        rw [show twoBoxMeasure (ν - 1 + j)
            (Icc (twoBoxShift (ν - 1 + j)) (twoBoxShift (ν - 1 + j) + 1)) =
            ENNReal.ofReal (twoBoxEps (ν - 1 + j)) by
          rw [twoBoxMeasure, withDensity_apply _ measurableSet_Icc, setLIntegral_congr_fun
              measurableSet_Icc (g := fun _ ↦ ENNReal.ofReal (twoBoxEps (ν - 1 + j)))
              (fun _ hx ↦ by
                simp [twoBoxDensity, hx, disjoint_right.mp (twoBox_disjoint _) hx]),
            setLIntegral_const, Real.volume_Icc,
            show twoBoxShift (ν - 1 + j) + 1 - twoBoxShift (ν - 1 + j) = 1 by ring,
            ENNReal.ofReal_one, mul_one]]
        exact ENNReal.ofReal_le_ofReal <| one_div_le_one_div_of_le (by positivity) <| by
          have hge : 2 * (M : ℝ) ≤ ((ν - 1 + j : ℕ) : ℝ) + 2 := by
            norm_cast; dsimp [ν]; omega
          linarith
      have hB_prob : (1 / 2 : ℝ≥0∞) ≤ P B := by
        have hBc_le : P Bᶜ ≤ 1 / 2 := by
          rw [show Bᶜ = ⋃ j ∈ Finset.range M, {ω : ℕ → ℝ | 0 < llr tP₁ P₀ (ω (ν - 1 + j))} by
            ext; simp [B, not_le]]
          refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun j _ ↦
            hP_pos_le j).trans ?_)
          have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast M,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg M),
            show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by simp [ENNReal.ofReal_inv_of_pos]]
          exact ENNReal.ofReal_le_ofReal (by field_simp [hM_pos.ne']; norm_num)
        have hsum_B : P Bᶜ + P B = 1 := by
          rw [← measure_union disjoint_compl_left hB_meas, Set.compl_union_self, measure_univ]
        have h1 : (1 : ℝ≥0∞) ≤ 1 / 2 + P B := calc
          (1 : ℝ≥0∞) = P Bᶜ + P B := hsum_B.symm
          _ ≤ 1 / 2 + P B := add_le_add hBc_le le_rfl
        exact (show (1 / 2 : ℝ≥0∞) = 1 - 1 / 2 by norm_num).trans_le (tsub_le_iff_left.mpr h1)
      have hdelay_AB : ∀ ω ∈ A ∩ B, (M : ℝ≥0∞) ≤ postChangeDelay ν (cusumRule P₀ tP₁ b) ω := by
        intro ω ⟨hωA, hωB⟩
        have hW_zero : ∀ k ≤ ν - 1 + M, cusumStat P₀ tP₁ k ω = 0 := fun k hk ↦ by
          induction k with
          | zero => simp
          | succ m ih =>
            rw [cusumStat_succ, ih (Nat.le_of_succ_le hk), zero_add, max_eq_right
              (if hm_pre : m < ν - 1 then hωA m hm_pre else by
                simpa [show ν - 1 + (m - (ν - 1)) = m by omega] using
                  hωB (m - (ν - 1)) (by omega))]
        cases hτ : cusumRule P₀ tP₁ b ω with
        | top => simp [hτ]
        | coe k =>
          rw [postChangeDelay_coe hτ]; norm_cast; by_contra hle
          have hle' : cusumRule P₀ tP₁ b ω ≤ ((ν - 1 + M : ℕ) : WithTop ℕ) :=
            hτ ▸ Nat.cast_le.mpr (by omega)
          rw [cusumRule_def, cusumStoppingTime_le_iff] at hle'
          obtain ⟨m, hm, hge⟩ := hle'; rw [← cusumStat_def] at hge; linarith [hW_zero m hm, hb]
      have h_int_ge : (M : ℝ≥0∞) * (1 / 2) * P A ≤
          ∫⁻ ω in A, postChangeDelay ν (cusumRule P₀ tP₁ b) ω ∂P :=
        ((show (M : ℝ≥0∞) * (1 / 2) * P A ≤ (M : ℝ≥0∞) * P B * P A by gcongr).trans_eq
          (show (M : ℝ≥0∞) * P B * P A = ∫⁻ _ in A ∩ B, (M : ℝ≥0∞) ∂P by
            rw [setLIntegral_const, hAB_indep]; ring)).trans ((lintegral_mono_ae
            (ae_restrict_of_forall_mem ((obsFiltration.le _ A hA_meas).inter hB_meas)
              hdelay_AB)).trans (lintegral_mono_set inter_subset_left))
      have hN_eq : (N : ℝ≥0∞) = ((2 * N : ℕ) : ℝ≥0∞) * (1 / 2) := calc
        (N : ℝ≥0∞) = (N : ℝ≥0∞) * (2 * 2⁻¹) := by
          rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
        _ = ((2 * N : ℕ) : ℝ≥0∞) * (1 / 2) := by push_cast; rw [one_div]; ring
      exact (hN_eq.trans_le (by gcongr; exact_mod_cast (le_max_left (2 * N) 1 : 2 * N ≤ M))).trans
        (((ENNReal.le_div_iff_mul_le (Or.inl hA_prob) (Or.inl (measure_ne_top P A))).mpr
          h_int_ge).trans ((div_setLIntegral_le_condDelayEssSup hA_meas hA_prob).trans
            (condDelayEssSup_le_wadd (fun _ ↦ P₀) twoBoxMeasure (by dsimp [ν]; omega) _)))
    by_contra hlt; obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hlt; exact not_le_of_gt hN (h_all_N N)

/-- Joint non-vacuity witness for `existsUnique_tilted_param` and `known_pre_asymp_opt_bounded`
on the `[0, 1]` uniform distribution `P₀ = volume.restrict (Icc 0 1)` with threshold `η = 3 / 4`,
including a distinct post-change alternative `P₁' ≠ tP₁` in `{P₁ ∈ boundedMeanThresholdClass η |
klDiv P₁ P₀ ≠ ⊤}`. -/
theorem exists_knownPreChange_witness :
    ∃ (P₀ : Measure ℝ) (_ : IsProbabilityMeasure P₀) (η lam : ℝ),
      (∀ᵐ x ∂P₀, x ∈ Icc (0 : ℝ) 1) ∧
      0 ∈ interior (integrableExpSet id P₀) ∧
      Set.Ici (0 : ℝ) ⊆ interior (integrableExpSet id P₀) ∧
      0 < variance id P₀ ∧
      ∫ x, x ∂P₀ < η ∧ 0 < P₀ (Set.Ioi η) ∧
      lam ∈ interior (integrableExpSet id P₀) ∧ 0 < lam ∧ deriv (cgf id P₀) lam = η ∧
      let tP₁ := tiltedPostMeasure P₀ lam
      let 𝒫₁ := {P₁ ∈ boundedMeanThresholdClass η | klDiv P₁ P₀ ≠ ⊤}
      IsProbabilityMeasure tP₁ ∧
      (∃ P₁' ∈ 𝒫₁, P₁' ≠ tP₁) ∧
      IsWSBounded {P₀} 𝒫₁ P₀ tP₁ ∧
      0 < (klDiv tP₁ P₀).toReal := by
  let P₀ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hP₀_univ : P₀ Set.univ = 1 := by
    simp [P₀, Real.volume_Icc]
  let _ : IsProbabilityMeasure P₀ := ⟨hP₀_univ⟩
  have hsupp : ∀ᵐ x ∂P₀, x ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hexp_univ : integrableExpSet id P₀ = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun t ↦
      integrable_exp_mul_of_mem_Icc (a := 0) (b := 1) measurable_id.aemeasurable hsupp
  have h0_mem : 0 ∈ interior (integrableExpSet id P₀) := by rw [hexp_univ, interior_univ]; trivial
  have hIci : Set.Ici (0 : ℝ) ⊆ interior (integrableExpSet id P₀) := by
    rw [hexp_univ, interior_univ]; exact subset_univ _
  have hmean : ∫ x, x ∂P₀ = 1 / 2 := by
    change ∫ x in Icc (0 : ℝ) 1, x = 1 / 2
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  have hpos : 0 < P₀ (Set.Ioi (3 / 4 : ℝ)) := by
    have hsub : Ioc (3 / 4 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 ∩ Ioi (3 / 4) := fun x hx ↦
      ⟨⟨by linarith [hx.1], hx.2⟩, hx.1⟩
    have hlt : (0 : ℝ≥0∞) < volume (Ioc (3 / 4 : ℝ) 1) := by
      rw [Real.volume_Ioc]; norm_num
    rw [show P₀ (Ioi (3 / 4)) = volume (Ioi (3 / 4) ∩ Icc (0 : ℝ) 1) from
      Measure.restrict_apply measurableSet_Ioi]
    rw [Set.inter_comm]
    exact hlt.trans_le (measure_mono hsub)
  have hvar : 0 < variance id P₀ := by
    refine lt_of_le_of_ne (variance_nonneg _ _) fun hzero ↦ ?_
    have hae : (id : ℝ → ℝ) =ᵐ[P₀] fun _ ↦ ∫ y, y ∂P₀ :=
      ae_eq_integral_of_variance_eq_zero (memLp_of_mem_interior_integrableExpSet h0_mem 2)
        hzero.symm
    let c := ∫ y, y ∂P₀
    have hnull_sing : P₀ {c} = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton c)) _root_.zero_le
    have hnull_compl : P₀ ({c}ᶜ) = 0 := ae_iff.mpr hae
    have h1 : P₀ Set.univ ≤ P₀ {c} + P₀ ({c}ᶜ) := by
      rw [← Set.union_compl_self {c}]
      exact measure_union_le _ _
    rw [measure_univ, hnull_sing, hnull_compl, add_zero] at h1
    exact one_ne_zero (le_antisymm h1 _root_.zero_le)
  obtain ⟨lam, ⟨hlam_mem, hlam_pos, hderiv⟩, _⟩ :=
    existsUnique_tilted_param h0_mem hIci (by linarith : ∫ x, x ∂P₀ < 3 / 4) hpos
  let tP₁ := tiltedPostMeasure P₀ lam
  let P₁' := tiltedPostMeasure P₀ (lam + 1)
  have hlam1_mem : lam + 1 ∈ interior (integrableExpSet id P₀) := by
    rw [hexp_univ, interior_univ]; trivial
  have _ : IsProbabilityMeasure tP₁ :=
    isProbabilityMeasure_tiltedPostMeasure (interior_subset hlam_mem)
  have _ : IsProbabilityMeasure P₁' :=
    isProbabilityMeasure_tiltedPostMeasure (interior_subset hlam1_mem)
  have hlt_deriv : (3 / 4 : ℝ) < deriv (cgf id P₀) (lam + 1) := by
    rw [← hderiv]
    exact strictMonoOn_deriv_cgf_interior hvar hlam_mem hlam1_mem (by linarith)
  have hmean' : (3 / 4 : ℝ) < ∫ x, x ∂P₁' := by
    change (3 / 4 : ℝ) < ∫ x, id x ∂tiltedPostMeasure P₀ (lam + 1)
    rw [tiltedPostMeasure_eq_tilted_mul, integral_tilted_mul_self hlam1_mem]
    exact hlt_deriv
  have hmean_t : ∫ x, x ∂tP₁ = 3 / 4 := by
    rw [← hderiv]
    exact integral_tilted_mul_self hlam_mem
  have hP₁'_ne : P₁' ≠ tP₁ := fun heq ↦ by
    have hm := congrArg (fun M : Measure ℝ ↦ ∫ x, x ∂M) heq
    linarith
  have hP₁'_mem : P₁' ∈ {P₁ ∈ boundedMeanThresholdClass (3 / 4) | klDiv P₁ P₀ ≠ ⊤} := by
    refine ⟨mem_boundedMeanThresholdClass_iff.mpr
      ⟨inferInstance, (tiltedPostMeasure_absolutelyContinuous P₀ (lam + 1)) hsupp, hmean'.le⟩, ?_⟩
    rw [klDiv_tiltedPostMeasure h0_mem hlam1_mem]
    exact ENNReal.ofReal_ne_top
  have htP₁_var : variance id tP₁ ≤ variance id tP₁ := le_rfl
  obtain ⟨hws_full, _⟩ := isWSBounded_knownPre h0_mem hlam_mem hlam_pos.le hderiv htP₁_var
  have hws : IsWSBounded {P₀}
      {P₁ ∈ boundedMeanThresholdClass (3 / 4) | klDiv P₁ P₀ ≠ ⊤} P₀ tP₁ := by
    rw [isWSBounded_iff] at hws_full ⊢
    refine ⟨hws_full.1, ⟨mem_boundedMeanThresholdClass_iff.mpr
      ⟨inferInstance, (tiltedPostMeasure_absolutelyContinuous P₀ lam) hsupp, hmean_t.ge⟩, ?_⟩,
      fun P₁ hP₁ ↦ ?_, hws_full.2.2.2⟩
    · rw [klDiv_tiltedPostMeasure h0_mem hlam_mem]; exact ENNReal.ofReal_ne_top
    · have hmin := (tilted_min_klDiv h0_mem hlam_mem hlam_pos.le hderiv
        (boundedMeanThresholdClass_subset_meanThresholdClass _ hP₁.1)).2 hP₁.2
      exact ⟨hP₁.2, hmin.1, hmin.2⟩
  exact ⟨P₀, inferInstance, 3 / 4, lam, hsupp, h0_mem, hIci, hvar, by linarith, hpos, hlam_mem,
    hlam_pos, hderiv, inferInstance, ⟨P₁', hP₁'_mem, hP₁'_ne⟩, hws,
    klDiv_tiltedPostMeasure_pos h0_mem hvar hlam_mem hlam_pos⟩

end KnownPreErrataAndWitness

end Papers.arxiv_2108_11348
