module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyan Ding, Qin Li, "Constrained Ensemble
   Langevin Monte Carlo", arXiv:2102.04279 (v4), https://arxiv.org/abs/2102.04279, DOI:
   https://doi.org/10.3934/fods.2021034. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_04279.Defs
public import PaperLib.Probability.Diffusion.LogConcaveGibbs
public import PaperLib.Probability.Diffusion.OverdampedLangevinInvariance
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import all Papers.arxiv_2102_04279.Defs
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Classical LMC Coupling Convergence and Large-`N` Neighbor Probability

Synchronous coupling between classical LMC (`lmcSingle`) and the stationary overdamped Langevin
flow (`langevinFlow`), an `N`-particle coupled space (`exists_coupled_cEnLMC_langevin`), and the
repaired Lemma B.1 (`lem:largeN`) with its `d = 1` literal counterexample.

## Main declarations

* `lmcSingle`, `lmcSingle_eq_lmcPosSingle`, `measurable_lmcSingle`, `aemeasurable_lmcSingle`
* `langevinFlow`, `continuous_langevinFlow`, `measurable_langevinFlow`, `iIndepFun_langevinFlow`
* `lmc_dist_stationary_langevin_le`, `lmc_dist_stationary_langevin_w1_le`,
  `exists_coupled_cEnLMC_langevin`
* `unitBallVol`, `neighbor_count_limsup_le_repaired`,
  `neighbor_count_limsup_le_literal_of_unitBallVol_le_one`, `neighbor_count_literal_counterexample`

## Source correspondence (`arXiv:2102.04279v4`, `submit_revision.tex`)

* Proposition 2 (`thm:disyz`, Appendix `pfthm:disyz`) -> `lmc_dist_stationary_langevin_le`,
  `lmc_dist_stationary_langevin_w1_le`; Section 5.2.2 coupling -> `exists_coupled_cEnLMC_langevin`.
* Lemma B.1 (`lem:largeN`, Appendix B) -> `unitBallVol`, `neighbor_count_limsup_le_repaired`,
  `neighbor_count_limsup_le_literal_of_unitBallVol_le_one`, `neighbor_count_literal_counterexample`.

## Formalization Notes

* Lemma B.1 (`lem:largeN`, `submit_revision.tex`) omits `unitBallVol d` in `M * η^d *
  unitBallVol d`,
  giving `1 - exp (-c * M)` instead of `1 - exp (-c * M * unitBallVol d)`, refuted at `d = 1` by
  `neighbor_count_literal_counterexample`.
-/

public section

namespace Papers.arxiv_2102_04279

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Coupled Single-Particle LMC and Stationary Langevin SDE Flow -/

/-- Coupled single-particle classical LMC trajectory `z^m` driven by Brownian increments. -/
def lmcSingle {d : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (z0 : Ω → EuclideanSpace ℝ (Fin d)) (B : ℝ → Ω → EuclideanSpace ℝ (Fin d)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0 => z0
  | m + 1 => fun ω ↦ let z := lmcSingle f h z0 B m ω
    z - h • gradient f z + √2 • (B (((m : ℝ) + 1) * h) ω - B ((m : ℝ) * h) ω)

@[simp] theorem lmcSingle_zero {d : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (z0 : Ω → EuclideanSpace ℝ (Fin d)) (B : ℝ → Ω → EuclideanSpace ℝ (Fin d)) :
    lmcSingle f h z0 B 0 = z0 := (rfl)

@[simp] theorem lmcSingle_succ {d : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (z0 : Ω → EuclideanSpace ℝ (Fin d)) (B : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (m : ℕ) (ω : Ω) :
    lmcSingle f h z0 B (m + 1) ω = lmcSingle f h z0 B m ω -
      h • gradient f (lmcSingle f h z0 B m ω) +
      √2 • (B (((m : ℝ) + 1) * h) ω - B ((m : ℝ) * h) ω) := (rfl)

/-- Identification of `lmcSingle` with `lmcPosSingle` on normalized Brownian increments. -/
theorem lmcSingle_eq_lmcPosSingle {d : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {h : ℝ} (hh : 0 < h) (z0 : Ω → EuclideanSpace ℝ (Fin d))
    (B : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (m : ℕ) (ω : Ω) :
    lmcSingle f h z0 B m ω = lmcPosSingle f h (z0 ω)
      (fun k ↦ (1 / √h) • (B (((k : ℝ) + 1) * h) ω - B ((k : ℝ) * h) ω)) m := by
  induction m with
  | zero => rw [lmcSingle_zero, lmcPosSingle_zero]
  | succ m ih =>
    simp only [lmcSingle_succ, lmcPosSingle_succ, ih]; congr 1
    rw [smul_smul, Real.sqrt_mul zero_le_two, mul_assoc, one_div,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hh).ne', mul_one]

/-- Measurability of `lmcSingle f h z0 B m`. -/
theorem measurable_lmcSingle {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hgf : Measurable (gradient f)) (h : ℝ)
    {z0 : Ω → EuclideanSpace ℝ (Fin d)} (hz0 : Measurable z0)
    {B : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hB : ∀ t, Measurable (B t)) (m : ℕ) :
    Measurable (lmcSingle f h z0 B m) := by
  induction m with
  | zero => exact hz0
  | succ m ih =>
    exact (ih.sub ((hgf.comp ih).const_smul h)).add (((hB _).sub (hB _)).const_smul √2)

/-- Almost-everywhere measurability of `lmcSingle f h z0 B m`. -/
theorem aemeasurable_lmcSingle {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hgf : Measurable (gradient f)) (h : ℝ)
    {z0 : Ω → EuclideanSpace ℝ (Fin d)} (hz0 : AEMeasurable z0 P)
    {B : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hB : ∀ t, Measurable (B t)) (m : ℕ) :
    AEMeasurable (lmcSingle f h z0 B m) P := by
  induction m with
  | zero => exact hz0
  | succ m ih =>
    exact (ih.sub ((hgf.comp_aemeasurable ih).const_smul h)).add
      ((((hB _).sub (hB _)).const_smul √2).aemeasurable)

/-- Continuous-time overdamped Langevin SDE flow `Y_t = Y_0 - ∫₀ᵗ ∇f(Y_s) ds + √2 B_t`. -/
def langevinFlow {d : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (B : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (y0 : Ω → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  pathwiseFlow (fun x ↦ -gradient f x) (fun s ↦ √2 • B s ω) (y0 ω) t

/-- Definitional expansion of `langevinFlow`. -/
theorem langevinFlow_def {d : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (B : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (y0 : Ω → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (ω : Ω) : langevinFlow f B y0 t ω =
      pathwiseFlow (fun x ↦ -gradient f x) (fun s ↦ √2 • B s ω) (y0 ω) t := (rfl)

@[simp] theorem langevinFlow_zero {d : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (B : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (y0 : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    langevinFlow f B y0 0 ω = y0 ω := by rw [langevinFlow_def, pathwiseFlow_zero]

/-- Sample-path continuity of `t ↦ langevinFlow f B y0 t ω` for continuous `B · ω`. -/
theorem continuous_langevinFlow {d : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {B : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hB : ∀ ω, Continuous (fun s ↦ B s ω))
    (y0 : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    Continuous (fun t ↦ langevinFlow f B y0 t ω) :=
  continuous_pathwiseFlow _ ((continuous_const : Continuous (fun _ : ℝ ↦ (√2 : ℝ))).smul (hB ω)) _

private lemma measurable_intervalIntegral_of_continuous {Ω E : Type*} (m₀ : MeasurableSpace Ω)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {g : ℝ → Ω → E} (hg_cont : ∀ ω, Continuous (fun r ↦ g r ω))
    (hg_meas : ∀ r, @Measurable Ω E m₀ _ (g r)) (a b : ℝ) :
    @Measurable Ω E m₀ _ (fun ω ↦ ∫ r in a..b, g r ω) := by
  let _ : MeasurableSpace Ω := m₀
  have hg := (measurable_uncurry_of_continuous_of_measurable hg_cont hg_meas).stronglyMeasurable
  rcases le_total a b with hab | hba
  · simpa only [intervalIntegral.integral_of_le hab] using
      (hg.integral_prod_left (μ := volume.restrict (Ioc a b))).measurable
  · rw [show (fun ω ↦ ∫ r in a..b, g r ω) = fun ω ↦ -∫ r in Ioc b a, g r ω from funext fun ω ↦
      by rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hba]]
    exact (hg.integral_prod_left (μ := volume.restrict (Ioc b a))).measurable.neg

private def picardIter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → E) (w : ℝ → E) (x : E) : ℕ → ℝ → E
  | 0 => fun _ ↦ x
  | k + 1 => fun s ↦ x + (∫ r in (0 : ℝ)..s, φ (picardIter φ w x k r)) + (w s - w 0)

private lemma continuous_picardIter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → E} (hφ : Continuous φ) {w : ℝ → E} (hw : Continuous w) (x : E) (k : ℕ) :
    Continuous (picardIter φ w x k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    exact (continuous_const.add (intervalIntegral.continuous_primitive (μ := volume)
      (fun a b ↦ (hφ.comp ih).intervalIntegrable a b) 0)).add (hw.sub continuous_const)

private lemma norm_pathwiseFlow_sub_picardIter_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {φ : E → E} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    {w : ℝ → E} (hw : Continuous w) (x : E) {M T : ℝ}
    (hM : ∀ s ∈ Icc 0 T, ‖pathwiseFlow φ w x s - x‖ ≤ M) (k : ℕ) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ‖pathwiseFlow φ w x s - picardIter φ w x k s‖ ≤ M * ((K : ℝ) * s) ^ k / (k.factorial : ℝ) := by
  induction k generalizing s with
  | zero => simpa [picardIter] using hM s hs
  | succ k ih =>
    have hi_γ : IntervalIntegrable (fun r ↦ φ (pathwiseFlow φ w x r)) volume 0 s :=
      (hφ.continuous.comp (continuous_pathwiseFlow φ hw x)).intervalIntegrable 0 s
    have hi_k : IntervalIntegrable (fun r ↦ φ (picardIter φ w x k r)) volume 0 s :=
      (hφ.continuous.comp (continuous_picardIter hφ.continuous hw x k)).intervalIntegrable 0 s
    rw [pathwiseFlow_eq_integral hφ hw x s]; dsimp only [picardIter]
    rw [(by abel : (x + ∫ r in (0 : ℝ)..s, φ (pathwiseFlow φ w x r)) + (w s - w 0) -
        ((x + ∫ r in (0 : ℝ)..s, φ (picardIter φ w x k r)) + (w s - w 0)) =
        (∫ r in (0 : ℝ)..s, φ (pathwiseFlow φ w x r)) -
          ∫ r in (0 : ℝ)..s, φ (picardIter φ w x k r)), ← intervalIntegral.integral_sub hi_γ hi_k]
    refine (intervalIntegral.norm_integral_le_of_norm_le hs.1 (.of_forall fun r hr ↦
      (hφ.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left (ih ⟨hr.1.le, hr.2.trans hs.2⟩)
        K.coe_nonneg)) (Continuous.intervalIntegrable (by fun_prop) (μ := volume) 0 s)).trans_eq ?_
    rw [show (fun r : ℝ ↦ (K : ℝ) * (M * ((K : ℝ) * r) ^ k / (k.factorial : ℝ))) =
        fun r ↦ (M * (K : ℝ) ^ (k + 1) / (k.factorial : ℝ)) * r ^ k from by
          ext r; rw [mul_pow]; ring,
      intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero,
      Nat.factorial_succ, mul_pow]
    have hk : (k.factorial : ℝ) * ((k : ℝ) + 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) (by positivity)
    push_cast; field_simp [hk]

private lemma measurable_pathwiseFlow_of {d : ℕ} {Ω : Type*} (m₀ : MeasurableSpace Ω)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    {y0 : Ω → EuclideanSpace ℝ (Fin d)} (hy0 : @Measurable Ω _ m₀ _ y0)
    {w : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hw_cont : ∀ ω, Continuous (fun s ↦ w s ω))
    (hw_meas : ∀ s, @Measurable Ω _ m₀ _ (w s)) (t : ℝ) :
    @Measurable Ω _ m₀ _ (fun ω ↦ pathwiseFlow φ (fun s ↦ w s ω) (y0 ω) t) := by
  have hnn : ∀ {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {Kψ : ℝ≥0},
      LipschitzWith Kψ ψ → ∀ {v : ℝ → Ω → EuclideanSpace ℝ (Fin d)},
      (∀ ω, Continuous (fun s ↦ v s ω)) → (∀ s, @Measurable Ω _ m₀ _ (v s)) →
      ∀ s : ℝ, 0 ≤ s → @Measurable Ω _ m₀ _ (fun ω ↦ pathwiseFlow ψ (fun r ↦ v r ω) (y0 ω) s) := by
    intro ψ Kψ hψ v hv_cont hv_meas s hs; let _ : MeasurableSpace Ω := m₀
    have hpic : ∀ k r, Measurable (fun ω ↦ picardIter ψ (fun u ↦ v u ω) (y0 ω) k r) := by
      intro k; induction k with
      | zero => exact fun _ ↦ hy0
      | succ k ih => exact fun r ↦ (hy0.add (measurable_intervalIntegral_of_continuous m₀
        (fun ω ↦ hψ.continuous.comp (continuous_picardIter hψ.continuous (hv_cont ω) (y0 ω) k))
        (fun u ↦ hψ.continuous.measurable.comp (ih u)) 0 r)).add ((hv_meas r).sub (hv_meas 0))
    refine measurable_of_tendsto_metrizable (fun k ↦ hpic k s) (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := s)).exists_bound_of_continuousOn
      ((continuous_pathwiseFlow ψ (hv_cont ω) (y0 ω)).sub continuous_const).norm.continuousOn
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
      simpa only [norm_sub_rev] using norm_pathwiseFlow_sub_picardIter_le hψ (hv_cont ω) (y0 ω)
        (M := max M₀ 0) (fun r hr ↦ (le_abs_self _).trans ((hM₀ r hr).trans (le_max_left _ _))) k
        ⟨hs, le_rfl⟩) ?_
    simpa [mul_div_assoc] using
      ((Real.summable_pow_div_factorial ((Kψ : ℝ) * s)).tendsto_atTop_zero).const_mul (max M₀ 0)
  rcases le_total 0 t with ht | ht
  · exact hnn hφ hw_cont hw_meas t ht
  · rw [show (fun ω ↦ pathwiseFlow φ (fun s ↦ w s ω) (y0 ω) t) =
        fun ω ↦ pathwiseFlow (fun y ↦ -φ y) (fun s ↦ w (-s) ω) (y0 ω) (-t) from funext fun ω ↦ by
      have hsol : SolvesAdditiveIntegralEqOn (-t) (fun y ↦ -φ y) (fun s ↦ w (-s) ω) (y0 ω)
          (fun s ↦ pathwiseFlow φ (fun r ↦ w r ω) (y0 ω) (-s)) := by
        rw [solvesAdditiveIntegralEqOn_iff]
        refine ⟨((continuous_pathwiseFlow φ (hw_cont ω) (y0 ω)).comp continuous_neg).continuousOn,
          fun s _ ↦ ?_⟩
        rw [pathwiseFlow_eq_integral hφ (hw_cont ω) (y0 ω) (-s)]
        have hcomp := intervalIntegral.integral_comp_neg
          (fun r ↦ φ (pathwiseFlow φ (fun u ↦ w u ω) (y0 ω) r)) (a := 0) (b := s)
        simp only [neg_zero] at hcomp
        rw [intervalIntegral.integral_symm, ← hcomp, intervalIntegral.integral_neg, neg_zero]
      simpa only [neg_neg] using eqOn_pathwiseFlow_of_solvesAdditiveIntegralEqOn
        (φ₁ := fun y ↦ -φ y) (w := fun s ↦ w (-s) ω) hφ.neg ((hw_cont ω).comp continuous_neg)
        hsol ⟨by linarith, le_rfl⟩]
    exact hnn hφ.neg (fun ω ↦ (hw_cont ω).comp continuous_neg)
      (fun s ↦ hw_meas (-s)) (-t) (by linarith)

/-- Measurability of `ω ↦ langevinFlow f B y0 t ω` for Lipschitz `gradient f`. -/
theorem measurable_langevinFlow {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : LipschitzWith ⟨L, hL⟩ (gradient f))
    {B : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hB_cont : ∀ ω, Continuous (fun s ↦ B s ω))
    (hB_meas : ∀ s, Measurable (B s)) {y0 : Ω → EuclideanSpace ℝ (Fin d)} (hy0 : Measurable y0)
    (t : ℝ) : Measurable (fun ω ↦ langevinFlow f B y0 t ω) :=
  measurable_pathwiseFlow_of inferInstance hf_lip.neg hy0
    (fun ω ↦ (continuous_const : Continuous (fun _ : ℝ ↦ (√2 : ℝ))).smul (hB_cont ω))
    (fun s ↦ (hB_meas s).const_smul √2) t

/-- Independence across particles `i : Fin N` of `langevinFlow f (B i) (y0 i) t` when the
initial pairs `(y0 i, B i)` are mutually independent. -/
theorem iIndepFun_langevinFlow {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : LipschitzWith ⟨L, hL⟩ (gradient f))
    {y0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)} {B : Fin N → ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hB_cont : ∀ i ω, Continuous (fun s ↦ B i s ω))
    (hIndep : iIndepFun (fun (i : Fin N) ω ↦ (y0 i ω, fun s : ℝ ↦ B i s ω)) P) (t : ℝ) :
    iIndepFun (fun (i : Fin N) ω ↦ langevinFlow f (B i) (y0 i) t ω) P := by
  rw [iIndepFun_iff_iIndep] at hIndep ⊢; refine iIndep_of_iIndep_of_le hIndep fun i ↦ ?_
  let m_i := MeasurableSpace.comap (fun ω ↦ (y0 i ω, fun s : ℝ ↦ B i s ω)) inferInstance
  have hm_pair : @Measurable Ω _ m_i _ (fun ω ↦ (y0 i ω, fun s : ℝ ↦ B i s ω)) :=
    measurable_iff_comap_le.mpr le_rfl
  exact @Measurable.comap_le _ _ m_i _ _ <| measurable_pathwiseFlow_of m_i hf_lip.neg
    (by let _ : MeasurableSpace Ω := m_i; exact measurable_fst.comp hm_pair)
    (fun ω ↦ (continuous_const : Continuous (fun _ : ℝ ↦ (√2 : ℝ))).smul (hB_cont i ω))
    (fun s ↦ by
      let _ : MeasurableSpace Ω := m_i
      exact ((measurable_pi_apply s).comp (measurable_snd.comp hm_pair)).const_smul √2) t

/-! ### Proposition 2: Quantitative $L^1$ Bound Between LMC and Stationary Langevin -/

private lemma sq_intervalIntegral_le_of_continuous {φ : ℝ → ℝ} (hφ : Continuous φ) {a b : ℝ}
    (hab : a ≤ b) : (∫ s in a..b, φ s) ^ 2 ≤ (b - a) * ∫ s in a..b, (φ s) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hh : 0 < b - a := sub_pos.mpr hlt; let c := (∫ s in a..b, φ s) / (b - a)
    have h1 : IntervalIntegrable (fun s ↦ (φ s) ^ 2) volume a b := (hφ.pow 2).intervalIntegrable a b
    have h2 : IntervalIntegrable (fun s ↦ (2 * c) * φ s) volume a b :=
      (continuous_const.mul hφ).intervalIntegrable a b
    have hnn : 0 ≤ ∫ s in a..b, ((φ s) ^ 2 - (2 * c) * φ s + c ^ 2) :=
      intervalIntegral.integral_nonneg hab fun s _ ↦ by nlinarith [sq_nonneg (φ s - c)]
    rw [intervalIntegral.integral_add (h1.sub h2) intervalIntegrable_const,
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hnn
    have heq : (∫ s in a..b, (φ s) ^ 2) - 2 * c * (∫ s in a..b, φ s) + (b - a) * c ^ 2 =
        (∫ s in a..b, (φ s) ^ 2) - (∫ s in a..b, φ s) ^ 2 / (b - a) := by
      dsimp [c]; field_simp [hh.ne']; ring
    exact ((div_le_iff₀ hh).mp (by linarith)).trans_eq (mul_comm _ _)

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {φ : Ω → ℝ} (hφ_meas : AEStronglyMeasurable φ P)
    (hφ_sq : Integrable (fun ω ↦ (φ ω) ^ 2) P) : (∫ ω, φ ω ∂P) ^ 2 ≤ ∫ ω, (φ ω) ^ 2 ∂P := by
  have hφ_int : Integrable φ P := ((integrable_const (1 : ℝ)).add hφ_sq).mono' hφ_meas
    (ae_of_all _ fun ω ↦ by
      rw [Pi.add_apply, Real.norm_eq_abs]; nlinarith [sq_nonneg (|φ ω| - 1), sq_abs (φ ω)])
  let I := ∫ ω, φ ω ∂P
  have hnn : 0 ≤ ∫ ω, ((φ ω) ^ 2 - (2 * I) * φ ω + I ^ 2) ∂P := integral_nonneg (μ := P)
    fun ω ↦ show (0 : ℝ) ≤ (φ ω) ^ 2 - (2 * I) * φ ω + I ^ 2 by nlinarith [sq_nonneg (φ ω - I)]
  rw [integral_add (f := fun ω ↦ (φ ω) ^ 2 - (2 * I) * φ ω) (g := fun _ ↦ I ^ 2)
      (hφ_sq.sub (hφ_int.const_mul (2 * I))) (integrable_const (I ^ 2)),
    integral_sub hφ_sq (hφ_int.const_mul (2 * I)), integral_const_mul, integral_const,
    probReal_univ, smul_eq_mul, one_mul] at hnn
  change 0 ≤ (∫ ω, (φ ω) ^ 2 ∂P) - 2 * I * I + I ^ 2 at hnn; nlinarith

private lemma lintegral_brownian_increment_sq_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsStandardBrownianVec B P)
    {a s h : ℝ} (ha : 0 ≤ a) (has : a ≤ s) (hsh : s - a ≤ h) :
    ∫⁻ ω, ENNReal.ofReal (‖√2 • (B s ω - B a ω)‖ ^ 2) ∂P ≤ ENNReal.ofReal (2 * (d : ℝ) * h) := by
  let I₁ : Matrix (Fin d) (Fin d) ℝ := 1
  have hM1 : ∀ v : EuclideanSpace ℝ (Fin d), Matrix.toEuclideanLin I₁ v = v := fun v ↦ by
    ext i; simp [I₁, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  have hmem2 : MemLp (fun ω ↦ ‖B s ω - B a ω‖) 2 P := by
    rw [show (fun ω ↦ ‖B s ω - B a ω‖) = fun ω ↦ ‖Matrix.toEuclideanLin I₁ (B s ω - B a ω)‖
      from by ext ω; rw [hM1]]
    simpa only [ENNReal.ofReal_ofNat] using hB.memLp_norm_toEuclideanLin_sub I₁ ha has two_pos
  have hint_sq : Integrable (fun ω ↦ ‖B s ω - B a ω‖ ^ 2) P := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hmem2.aestronglyMeasurable).mp hmem2
  have hint_eq : ∫ ω, ‖B s ω - B a ω‖ ^ 2 ∂P = (d : ℝ) * (s - a) := by
    rw [show (fun ω ↦ ‖B s ω - B a ω‖ ^ 2) = fun ω ↦ ‖Matrix.toEuclideanLin I₁ (B s ω - B a ω)‖ ^ 2
      from by ext ω; rw [hM1], hB.integral_norm_toEuclideanLin_sub_sq I₁ ha has,
      Matrix.transpose_one, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin]
  rw [show (fun ω ↦ ENNReal.ofReal (‖√2 • (B s ω - B a ω)‖ ^ 2)) =
      fun ω ↦ ENNReal.ofReal (2 * ‖B s ω - B a ω‖ ^ 2) from funext fun ω ↦ by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt zero_le_two],
    ← ofReal_integral_eq_lintegral_ofReal (hint_sq.const_mul 2) (.of_forall fun _ ↦ by positivity),
    integral_const_mul, hint_eq]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [show (0 : ℝ) ≤ 2 * (d : ℝ) by positivity])

private lemma step_drift_error_l1_le_of_meas {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ L h : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hh : 0 < h) (hh_le : h ≤ 1 / L) (hf_diff : Differentiable ℝ f)
    (hf_sc : StrongConvexOn Set.univ μ f) (hf_lip : LipschitzWith ⟨L, hL.le⟩ (gradient f))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsStandardBrownianVec B P) {y0 : Ω → EuclideanSpace ℝ (Fin d)} (hy0_meas : Measurable y0)
    (hy0 : HasLaw y0 (MeasureTheory.gibbsMeasure (volume : Measure _) 1 f) P)
    (hIndep : IndepFun y0 (fun ω (s : ℝ) ↦ B s ω) P) (m : ℕ) :
    let a : ℝ := (m : ℝ) * h; let b : ℝ := ((m : ℝ) + 1) * h
    let V : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      ∫ s in a..b, (gradient f (langevinFlow f B y0 s ω) - gradient f (langevinFlow f B y0 a ω))
    Integrable (fun ω ↦ ‖V ω‖) P ∧ ∫ ω, ‖V ω‖ ∂P ≤ 5 * h * L * √(h * (d : ℝ)) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  intro a b V; have ha : 0 ≤ a := by positivity
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hba : b - a = h := by dsimp [a, b]; ring
  let y := langevinFlow f B y0; have hy_cont := continuous_langevinFlow f hB.continuous_path y0
  have hy_meas :=
    measurable_langevinFlow hL.le hf_lip hB.continuous_path hB.measurable_eval hy0_meas
  have hV_meas : Measurable V := measurable_intervalIntegral_of_continuous inferInstance
    (fun ω ↦ (hf_lip.continuous.comp (hy_cont ω)).sub continuous_const)
    (fun s ↦ (hf_lip.continuous.measurable.comp (hy_meas s)).sub
      (hf_lip.continuous.measurable.comp (hy_meas a))) a b
  have hlip_neg : LipschitzWith ⟨L, hL.le⟩ (fun x ↦ -gradient f x) := hf_lip.neg
  let F1 : ℝ → Ω → ℝ≥0∞ := fun r ω ↦ ENNReal.ofReal (‖gradient f (y r ω)‖ ^ 2)
  let F2 : ℝ → Ω → ℝ≥0∞ := fun s ω ↦ ENNReal.ofReal (‖√2 • (B s ω - B a ω)‖ ^ 2)
  have hpt_V : ∀ ω, ENNReal.ofReal (‖V ω‖ ^ 2) ≤
      ENNReal.ofReal (2 * h ^ 3 * L ^ 2) * (∫⁻ r in Ioc a b, F1 r ω) +
      ENNReal.ofReal (2 * h * L ^ 2) * (∫⁻ s in Ioc a b, F2 s ω) := fun ω ↦ by
    let W : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ √2 • (B s ω - B a ω)
    have hcg : Continuous (fun s ↦ gradient f (y s ω) - gradient f (y a ω)) :=
      (hf_lip.continuous.comp (hy_cont ω)).sub continuous_const
    have hc_gn : Continuous (fun r ↦ ‖gradient f (y r ω)‖ ^ 2) :=
      (hf_lip.continuous.comp (hy_cont ω)).norm.pow 2
    have hc_W : Continuous (fun s ↦ ‖W s‖ ^ 2) :=
      (((hB.continuous_path ω).sub continuous_const).const_smul √2).norm.pow 2
    have h2 : ‖V ω‖ ^ 2 ≤ h * ∫ s in a..b, ‖gradient f (y s ω) - gradient f (y a ω)‖ ^ 2 := by
      simpa only [hba] using (pow_le_pow_left₀ (norm_nonneg _)
        (intervalIntegral.norm_integral_le_integral_norm hab) 2).trans
        (sq_intervalIntegral_le_of_continuous hcg.norm hab)
    have h3 : ∫ s in a..b, ‖gradient f (y s ω) - gradient f (y a ω)‖ ^ 2 ≤
        L ^ 2 * ∫ s in a..b, ‖y s ω - y a ω‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab ((hcg.norm.pow 2).intervalIntegrable a b)
        ((continuous_const.mul (((hy_cont ω).sub continuous_const).norm.pow 2)).intervalIntegrable
          a b) fun s _ ↦ ?_
      have hn : ‖gradient f (y s ω) - gradient f (y a ω)‖ ≤ L * ‖y s ω - y a ω‖ :=
        hf_lip.norm_sub_le _ _
      exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (by ring)
    have h4 : ∀ s ∈ Icc a b, ‖y s ω - y a ω‖ ^ 2 ≤
        2 * h * (∫ r in a..b, ‖gradient f (y r ω)‖ ^ 2) + 2 * ‖W s‖ ^ 2 := fun s hs ↦ by
      have hw_cont : Continuous (fun r : ℝ ↦ √2 • B r ω) :=
        (continuous_const : Continuous (fun _ : ℝ ↦ (√2 : ℝ))).smul (hB.continuous_path ω)
      have hflow_sub : y s ω - y a ω = -(∫ r in a..s, gradient f (y r ω)) + W s := by
        dsimp [y, langevinFlow, W]; rw [pathwiseFlow_sub_eq_integral hlip_neg hw_cont (y0 ω) a s,
          intervalIntegral.integral_neg, smul_sub]
      have hgrad_sq : ‖-(∫ r in a..s, gradient f (y r ω))‖ ^ 2 ≤
          h * ∫ r in a..b, ‖gradient f (y r ω)‖ ^ 2 := by
        rw [norm_neg]; refine ((pow_le_pow_left₀ (norm_nonneg _)
          (intervalIntegral.norm_integral_le_integral_norm hs.1) 2).trans
          (sq_intervalIntegral_le_of_continuous
            (hf_lip.continuous.comp (hy_cont ω)).norm hs.1)).trans
          (mul_le_mul (by linarith [hs.2, hba]) ?_
            (intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ sq_nonneg _) hh.le)
        rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hab]
        exact setIntegral_mono_set hc_gn.integrableOn_Ioc (ae_of_all _ fun _ ↦ sq_nonneg _)
          (ae_of_all _ fun _ hx ↦ Ioc_subset_Ioc_right hs.2 hx)
      have htri := pow_le_pow_left₀ (norm_nonneg _)
        (norm_add_le (-(∫ r in a..s, gradient f (y r ω))) (W s)) 2
      rw [hflow_sub]; nlinarith [sq_nonneg (‖-(∫ r in a..s, gradient f (y r ω))‖ - ‖W s‖)]
    have h5 : ∫ s in a..b, ‖y s ω - y a ω‖ ^ 2 ≤
        2 * h ^ 2 * (∫ r in a..b, ‖gradient f (y r ω)‖ ^ 2) + 2 * ∫ s in a..b, ‖W s‖ ^ 2 :=
      ((intervalIntegral.integral_mono_on hab ((((hy_cont ω).sub continuous_const).norm.pow
          2).intervalIntegrable a b) (intervalIntegrable_const.add
          ((hc_W.const_mul 2).intervalIntegrable a b)) h4).trans_eq
        ((intervalIntegral.integral_add intervalIntegrable_const
          ((hc_W.const_mul 2).intervalIntegrable a b)).trans <| by
          rw [intervalIntegral.integral_const, smul_eq_mul, hba,
            intervalIntegral.integral_const_mul])).trans_eq (by ring)
    have hreal : ‖V ω‖ ^ 2 ≤ (2 * h ^ 3 * L ^ 2) * (∫ r in a..b, ‖gradient f (y r ω)‖ ^ 2) +
        (2 * h * L ^ 2) * (∫ s in a..b, ‖W s‖ ^ 2) := by
      have : 0 ≤ h * L ^ 2 := by positivity
      nlinarith [h2, h3, mul_le_mul_of_nonneg_left h5 this]
    refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
    rw [ENNReal.ofReal_add (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hab
          fun _ _ ↦ sq_nonneg _)) (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hab
          fun _ _ ↦ sq_nonneg _)), ENNReal.ofReal_mul (p := 2 * h ^ 3 * L ^ 2) (by positivity),
      ENNReal.ofReal_mul (p := 2 * h * L ^ 2) (by positivity)]
    simp_rw [intervalIntegral.integral_of_le hab]
    rw [ofReal_integral_eq_lintegral_ofReal hc_gn.integrableOn_Ioc (.of_forall fun _ ↦ sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hc_W.integrableOn_Ioc (.of_forall fun _ ↦ sq_nonneg _)]
  have hF1_meas : Measurable (Function.uncurry F1) :=
    ((hf_lip.continuous.measurable.comp
      (measurable_uncurry_of_continuous_of_measurable hy_cont hy_meas)).norm.pow_const
        2).ennreal_ofReal
  have hF2_meas : Measurable (Function.uncurry F2) := (((hB.measurable_uncurry.sub
    ((hB.measurable_eval a).comp measurable_snd)).const_smul √2).norm.pow_const 2).ennreal_ofReal
  have hmeas_I1 : Measurable (fun ω ↦ ∫⁻ r in Ioc a b, F1 r ω) := hF1_meas.lintegral_prod_left'
  have hmeas_I2 : Measurable (fun ω ↦ ∫⁻ s in Ioc a b, F2 s ω) := hF2_meas.lintegral_prod_left'
  have hbd1_r : ∀ r ∈ Ioc a b, ∫⁻ ω, F1 r ω ∂P ≤ ENNReal.ofReal (L * (d : ℝ)) := fun r hr ↦ by
    have hr_nn : 0 ≤ r := ha.trans hr.1.le
    have hlaw_r := ProbabilityTheory.hasLaw_pathwiseFlow_gibbsMeasure hμ hL.le hf_diff hf_sc
      hf_lip hB hy0 hIndep hr_nn
    have hgibbs_int := integrable_norm_gradient_sq_gibbsMeasure hμ hL.le hf_sc hf_lip
    rw [← hlaw_r.map_eq] at hgibbs_int
    have hint_r : Integrable (fun ω ↦ ‖gradient f (y r ω)‖ ^ 2) P := (integrable_map_measure
      (hf_lip.continuous.norm.pow 2).aestronglyMeasurable hlaw_r.aemeasurable).mp hgibbs_int
    rw [← ofReal_integral_eq_lintegral_ofReal hint_r (.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (integral_norm_gradient_sq_pathwiseFlow_le
      hμ hL.le hf_diff hf_sc hf_lip hB hy0 hIndep hr_nn)
  have hbd1 : ∫⁻ r in Ioc a b, (∫⁻ ω, F1 r ω ∂P) ≤ ENNReal.ofReal (h * L * (d : ℝ)) :=
    (setLIntegral_mono' measurableSet_Ioc hbd1_r).trans_eq <| by
      rw [setLIntegral_const, Real.volume_Ioc, hba, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
  have hbd2 : ∫⁻ s in Ioc a b, (∫⁻ ω, F2 s ω ∂P) ≤ ENNReal.ofReal (2 * (d : ℝ) * h ^ 2) :=
    (setLIntegral_mono' measurableSet_Ioc fun s hs ↦ lintegral_brownian_increment_sq_le
      hB ha hs.1.le (h := h) (by linarith [hs.2, hba])).trans_eq <| by
      rw [setLIntegral_const, Real.volume_Ioc, hba, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
  have hlhs_le : ∫⁻ ω, ENNReal.ofReal (‖V ω‖ ^ 2) ∂P ≤
      ENNReal.ofReal (25 * h ^ 3 * L ^ 2 * (d : ℝ)) := by
    have hs1 : ∫⁻ ω, ENNReal.ofReal (‖V ω‖ ^ 2) ∂P ≤
        ENNReal.ofReal (2 * h ^ 3 * L ^ 2) * (∫⁻ ω, (∫⁻ r in Ioc a b, F1 r ω) ∂P) +
        ENNReal.ofReal (2 * h * L ^ 2) * (∫⁻ ω, (∫⁻ s in Ioc a b, F2 s ω) ∂P) :=
      (lintegral_mono hpt_V).trans_eq (by
        rw [lintegral_add_left (hmeas_I1.const_mul _),
          lintegral_const_mul _ hmeas_I1, lintegral_const_mul _ hmeas_I2])
    rw [lintegral_lintegral_swap (μ := P) (ν := volume.restrict (Ioc a b)) (f := fun ω r ↦ F1 r ω)
          (hF1_meas.comp measurable_swap).aemeasurable,
        lintegral_lintegral_swap (μ := P) (ν := volume.restrict (Ioc a b)) (f := fun ω s ↦ F2 s ω)
          (hF2_meas.comp measurable_swap).aemeasurable] at hs1
    refine hs1.trans ((add_le_add (mul_le_mul_right hbd1 _) (mul_le_mul_right hbd2 _)).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hhL : h * L ≤ 1 := (le_div_iff₀ hL).mp (by simpa [one_div] using hh_le)
    have hpow4 : h ^ 4 * L ^ 3 * (d : ℝ) ≤ h ^ 3 * L ^ 2 * (d : ℝ) :=
      (mul_le_of_le_one_left (by positivity) hhL).trans_eq' (by ring)
    nlinarith [show (0 : ℝ) ≤ h ^ 3 * L ^ 2 * (d : ℝ) by positivity]
  have hint_sq : Integrable (fun ω ↦ ‖V ω‖ ^ 2) P :=
    ⟨(hV_meas.norm.pow_const 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (.of_forall fun _ ↦ sq_nonneg _)).mpr (hlhs_le.trans_lt ENNReal.ofReal_lt_top)⟩
  have hint_norm : Integrable (fun ω ↦ ‖V ω‖) P := ((integrable_const (1 : ℝ)).add hint_sq).mono'
    hV_meas.norm.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Pi.add_apply, Real.norm_of_nonneg (norm_nonneg _)]; nlinarith [sq_nonneg (‖V ω‖ - 1)])
  have hreal_sq_le : ∫ ω, ‖V ω‖ ^ 2 ∂P ≤ 25 * h ^ 3 * L ^ 2 * (d : ℝ) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal hint_sq (.of_forall fun _ ↦ sq_nonneg _)]; exact hlhs_le
  exact ⟨hint_norm, le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    ((sq_integral_le_integral_sq hV_meas.norm.aestronglyMeasurable hint_sq).trans
      (hreal_sq_le.trans_eq (by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring)))⟩

/-- **Proposition 2 (`thm:disyz`)**: quantitative $L^1$ bound between synchronous coupled classical
LMC `lmcSingle f h z0 B m` and the stationary overdamped Langevin SDE flow
`langevinFlow f B y0 (m * h)`. -/
theorem lmc_dist_stationary_langevin_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ L h : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hh : 0 < h) (hh_le : h ≤ 1 / L) (hf_diff : Differentiable ℝ f)
    (hf_sc : StrongConvexOn Set.univ μ f) (hf_lip : LipschitzWith ⟨L, hL.le⟩ (gradient f))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsStandardBrownianVec B P) {z0 y0 : Ω → EuclideanSpace ℝ (Fin d)}
    (hz0 : AEMeasurable z0 P)
    (hy0 : HasLaw y0 (MeasureTheory.gibbsMeasure (volume : Measure _) 1 f) P)
    (hIndep : IndepFun y0 (fun ω (s : ℝ) ↦ B s ω) P)
    (hInt0 : Integrable (fun ω ↦ ‖z0 ω - y0 ω‖) P) (m : ℕ) :
    Integrable (fun ω ↦ ‖lmcSingle f h z0 B m ω - langevinFlow f B y0 ((m : ℝ) * h) ω‖) P ∧
      ∫ ω, ‖lmcSingle f h z0 B m ω - langevinFlow f B y0 ((m : ℝ) * h) ω‖ ∂P ≤
        Real.exp (-μ * h * (m : ℝ) / 2) * (∫ ω, ‖z0 ω - y0 ω‖ ∂P) +
          5 * (L / μ) * √(h * (d : ℝ)) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hz : ∀ ω, ‖lmcSingle f h z0 B m ω - langevinFlow f B y0 ((m : ℝ) * h) ω‖ = 0 :=
      fun ω ↦ by simp [Subsingleton.elim (lmcSingle f h z0 B m ω)
        (langevinFlow f B y0 ((m : ℝ) * h) ω)]
    simp_rw [hz]
    refine ⟨integrable_zero _ _ _, ?_⟩
    simp only [integral_zero, Nat.cast_zero, mul_zero, Real.sqrt_zero, add_zero]
    exact mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ norm_nonneg _)
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hsmooth : TauCeti.HasLipschitzGrad L f (gradient f) := ⟨hL.le, fun y ↦ by
      convert hasGradientAt_iff_hasFDerivAt.mp (hf_diff y).hasGradientAt using 1
      ext v; simp [coe_innerSL_apply], fun u v ↦ hf_lip.norm_sub_le u v⟩
    have hμL : μ ≤ L := hf_sc.le_of_hasLipschitzGrad hsmooth
    have hh_2L : h ≤ 2 / (μ + L) := hh_le.trans
      (by rw [le_div_iff₀ (by positivity), one_div_mul_eq_div, div_le_iff₀ hL]; linarith [hμL])
    have hmh : μ * h ≤ 1 :=
      (mul_le_mul_of_nonneg_left hh_le hμ.le).trans (by rw [mul_one_div, div_le_one hL]; exact hμL)
    have h1mh : 0 ≤ 1 - μ * h := sub_nonneg.mpr hmh
    let y0' := hy0.aemeasurable.mk y0; have hy0'_ae : y0 =ᵐ[P] y0' := hy0.aemeasurable.ae_eq_mk
    have hlip_neg : LipschitzWith ⟨L, hL.le⟩ (fun x ↦ -gradient f x) := hf_lip.neg
    let D : ℕ → Ω → ℝ := fun k ω ↦ ‖lmcSingle f h z0 B k ω - langevinFlow f B y0 ((k : ℝ) * h) ω‖
    have hstep_rec : ∀ k : ℕ, Integrable (D k) P ∧ ∫ ω, D k ω ∂P ≤
        (1 - μ * h) ^ k * (∫ ω, ‖z0 ω - y0 ω‖ ∂P) + 5 * (L / μ) * √(h * (d : ℝ)) := by
      intro k; induction k with
      | zero =>
        have hD0 : D 0 = fun ω ↦ ‖z0 ω - y0 ω‖ := funext fun ω ↦ by simp [D]
        refine ⟨hD0 ▸ hInt0, ?_⟩
        rw [hD0, pow_zero, one_mul]; exact le_add_of_nonneg_right (by positivity)
      | succ k ih =>
        obtain ⟨ih_int, ih_le⟩ := ih; let a : ℝ := (k : ℝ) * h; let b : ℝ := ((k : ℝ) + 1) * h
        let V : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∫ s in a..b,
          (gradient f (langevinFlow f B y0 s ω) - gradient f (langevinFlow f B y0 a ω))
        let V' : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∫ s in a..b,
          (gradient f (langevinFlow f B y0' s ω) - gradient f (langevinFlow f B y0' a ω))
        have ⟨hV'_int, hV_le'⟩ := step_drift_error_l1_le_of_meas hμ hL hh hh_le hf_diff hf_sc hf_lip
          hB hy0.aemeasurable.measurable_mk (hy0.congr hy0'_ae.symm) (hIndep.congr hy0'_ae .rfl) k
        have hV_ae : (fun ω ↦ ‖V ω‖) =ᵐ[P] fun ω ↦ ‖V' ω‖ :=
          hy0'_ae.mono fun ω hω ↦ by dsimp only [V, V', langevinFlow]; simp_rw [hω]
        have hV_int : Integrable (fun ω ↦ ‖V ω‖) P := hV'_int.congr hV_ae.symm
        have hV_le : ∫ ω, ‖V ω‖ ∂P ≤ 5 * h * L * √(h * (d : ℝ)) :=
          (integral_congr_ae hV_ae).trans_le hV_le'
        have hpt : ∀ ω, D (k + 1) ω ≤ (1 - μ * h) * D k ω + ‖V ω‖ := fun ω ↦ by
          have hw_cont : Continuous (fun r : ℝ ↦ √2 • B r ω) :=
            (continuous_const : Continuous (fun _ : ℝ ↦ (√2 : ℝ))).smul (hB.continuous_path ω)
          have hflow_sub : langevinFlow f B y0 b ω - langevinFlow f B y0 a ω =
              -(∫ s in a..b, gradient f (langevinFlow f B y0 s ω)) + √2 • (B b ω - B a ω) := by
            dsimp [langevinFlow]; rw [pathwiseFlow_sub_eq_integral hlip_neg hw_cont (y0 ω) a b,
              intervalIntegral.integral_neg, smul_sub]
          have hV_eq : V ω = (∫ s in a..b, gradient f (langevinFlow f B y0 s ω)) -
              h • gradient f (langevinFlow f B y0 a ω) := by
            have hcg : Continuous (fun s ↦ gradient f (langevinFlow f B y0 s ω)) :=
              hf_lip.continuous.comp (continuous_langevinFlow f hB.continuous_path y0 ω)
            dsimp [V]; rw [intervalIntegral.integral_sub (hcg.intervalIntegrable a b)
              intervalIntegrable_const, intervalIntegral.integral_const,
              show b - a = h by dsimp [a, b]; ring]
          have hsplit : lmcSingle f h z0 B (k + 1) ω -
                langevinFlow f B y0 (((k + 1 : ℕ) : ℝ) * h) ω =
              ((lmcSingle f h z0 B k ω - h • gradient f (lmcSingle f h z0 B k ω)) -
                (langevinFlow f B y0 a ω - h • gradient f (langevinFlow f B y0 a ω))) + V ω := by
            rw [show ((k + 1 : ℕ) : ℝ) * h = b by push_cast; rfl, lmcSingle_succ,
              show langevinFlow f B y0 b ω = langevinFlow f B y0 a ω +
                (langevinFlow f B y0 b ω - langevinFlow f B y0 a ω) by abel, hflow_sub, hV_eq]; abel
          have hgrad := TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad
            hμ hL hf_sc hsmooth hh.le hh_2L hmh (lmcSingle f h z0 B k ω) (langevinFlow f B y0 a ω)
          dsimp [D]; rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add hgrad le_rfl)
        have hy' : AEMeasurable (fun ω ↦ langevinFlow f B y0' (((k + 1 : ℕ) : ℝ) * h) ω) P :=
          (measurable_langevinFlow hL.le hf_lip hB.continuous_path hB.measurable_eval
            hy0.aemeasurable.measurable_mk (((k + 1 : ℕ) : ℝ) * h)).aemeasurable
        have hy_ae : (fun ω ↦ langevinFlow f B y0' (((k + 1 : ℕ) : ℝ) * h) ω) =ᵐ[P]
            fun ω ↦ langevinFlow f B y0 (((k + 1 : ℕ) : ℝ) * h) ω :=
          hy0'_ae.mono fun ω hω ↦ by dsimp only [langevinFlow]; rw [hω]
        have hae_meas : AEStronglyMeasurable (D (k + 1)) P := ((aemeasurable_lmcSingle
          hf_lip.continuous.measurable h hz0 hB.measurable_eval (k + 1)).sub
          (hy'.congr hy_ae)).norm.aestronglyMeasurable
        have hint_next : Integrable (D (k + 1)) P := ((ih_int.const_mul (1 - μ * h)).add
          hV_int).mono' hae_meas (ae_of_all _ fun ω ↦ by
            rw [Pi.add_apply, Real.norm_of_nonneg (norm_nonneg _)]; exact hpt ω)
        refine ⟨hint_next, ?_⟩
        have hmono := integral_mono hint_next ((ih_int.const_mul (1 - μ * h)).add hV_int) hpt
        rw [Pi.add_def, integral_add (ih_int.const_mul _) hV_int, integral_const_mul] at hmono
        have h2 : (1 - μ * h) * (5 * (L / μ) * √(h * (d : ℝ))) + 5 * h * L * √(h * (d : ℝ)) =
            5 * (L / μ) * √(h * (d : ℝ)) := by field_simp [hμ.ne']; ring
        refine hmono.trans ((add_le_add (mul_le_mul_of_nonneg_left ih_le h1mh) hV_le).trans_eq ?_)
        rw [mul_add, ← mul_assoc, ← pow_succ', add_assoc, h2]
    obtain ⟨hm_int, hm_le⟩ := hstep_rec m; refine ⟨hm_int, hm_le.trans ?_⟩
    have h1 : (1 - μ * h) ^ m ≤ (Real.exp (-μ * h)) ^ m :=
      pow_le_pow_left₀ h1mh (by linarith [Real.add_one_le_exp (-μ * h)]) m
    have h2 : (Real.exp (-μ * h)) ^ m = Real.exp (-μ * h * (m : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hpow_le : (1 - μ * h) ^ m ≤ Real.exp (-μ * h * (m : ℝ) / 2) :=
      h1.trans (h2 ▸ Real.exp_le_exp.mpr (by linarith [show 0 ≤ μ * h * (m : ℝ) by positivity]))
    have hInt0_nn : 0 ≤ ∫ ω, ‖z0 ω - y0 ω‖ ∂P := integral_nonneg fun _ ↦ norm_nonneg _
    gcongr

/-! ### Optimal $W_1$ Coupling and $N$-Particle Coupled Langevin Space -/

private lemma exists_optimal_w1_coupling {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hf_sc : StrongConvexOn Set.univ μ f) {q0 : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure q0] (hq0 : TauCeti.HasFiniteMoment 1 q0) :
    let E := EuclideanSpace ℝ (Fin d)
    let pGibbs := MeasureTheory.gibbsMeasure (volume : Measure E) 1 f
    ∃ γ : Measure (E × E), TauCeti.IsCoupling γ q0 pGibbs ∧
      Integrable (fun z : E × E ↦ ‖z.1 - z.2‖) γ ∧
      ∫ z : E × E, ‖z.1 - z.2‖ ∂γ = (TauCeti.wassersteinEDist 1 q0 pGibbs).toReal := by
  intro E pGibbs
  have : IsProbabilityMeasure pGibbs := isProbabilityMeasure_gibbsMeasure_of_strongConvexOn hμ hf_sc
  have hpGibbs_mom := hasFiniteMoment_one_gibbsMeasure_of_strongConvexOn hμ hf_sc (f := f)
  obtain ⟨γ, hγ_coup, hγ_eq⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    one_ne_zero ENNReal.one_ne_top q0 pGibbs ⟨q0.prod pGibbs, TauCeti.isCoupling_prod q0 pGibbs⟩
  have : IsProbabilityMeasure γ := hγ_coup.isProbabilityMeasure
  have hint_norm : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖) γ := by
    rw [show (fun z : E × E ↦ ‖z.1 - z.2‖) = fun z ↦ ‖z.2 - z.1‖ from
      funext fun z ↦ norm_sub_rev _ _]
    exact (memLp_one_iff_integrable.mp (TauCeti.memLp_sub_of_hasFiniteMoment
      (by rwa [hγ_coup.fst_eq]) (by rwa [hγ_coup.snd_eq]))).norm
  have hof := ofReal_integral_eq_lintegral_ofReal hint_norm (.of_forall fun _ ↦ norm_nonneg _)
  rw [(lintegral_congr fun z ↦ by rw [eNorm_eq_self, edist_dist, dist_eq_norm]).symm.trans
    (eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable).symm, hγ_eq] at hof
  exact ⟨γ, hγ_coup, hint_norm,
    by rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), hof]⟩

private lemma isStandardBrownianVec_comp_measurePreserving {d : ℕ} {Ω₀ Ω₁ : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] {P₀ : Measure Ω₀} {P₁ : Measure Ω₁} {φ : Ω₁ → Ω₀}
    (hφ : MeasurePreserving φ P₁ P₀) {B₀ : ℝ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hB₀ : IsStandardBrownianVec B₀ P₀) : IsStandardBrownianVec (fun t ω₁ ↦ B₀ t (φ ω₁)) P₁ := by
  have : IsProbabilityMeasure P₀ := hB₀.isProbabilityMeasure
  have : IsProbabilityMeasure P₁ := ⟨by rw [← Set.preimage_univ (f := φ),
    hφ.measure_preimage MeasurableSet.univ.nullMeasurableSet, measure_univ]⟩
  refine ⟨fun ω₁ ↦ hB₀.init_zero (φ ω₁), fun ω₁ ↦ hB₀.continuous_path (φ ω₁),
    fun t ↦ (hB₀.measurable_eval t).comp hφ.measurable, fun i ↦ ⟨fun I ↦ by
      simpa only [Function.comp_def] using ((hB₀.coord_preBrownian i).hasLaw I).comp hφ.hasLaw⟩, ?_⟩
  have hmeas : ∀ i : Fin d, Measurable (fun (η : Ω₀) (t : ℝ≥0) ↦ B₀ t η i) := fun i ↦ .of_eval
    fun t ↦ (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hB₀.measurable_eval t)
  change iIndepFun (fun i ↦ (fun (η : Ω₀) (t : ℝ≥0) ↦ B₀ t η i) ∘ φ) P₁
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ ((hmeas i).comp hφ.measurable).aemeasurable]
  have hlhs : P₁.map (fun ω₁ (i : Fin d) (t : ℝ≥0) ↦ B₀ t (φ ω₁) i) =
      P₀.map (fun η (i : Fin d) (t : ℝ≥0) ↦ B₀ t η i) := by
    rw [← hφ.map_eq, Measure.map_map (.of_eval hmeas) hφ.measurable]; rfl
  change P₁.map (fun ω₁ (i : Fin d) (t : ℝ≥0) ↦ B₀ t (φ ω₁) i) = _
  rw [hlhs, hB₀.coord_indep.map_fun_eq_pi_map fun i ↦ (hmeas i).aemeasurable]
  congr 1; funext i; rw [← hφ.map_eq, Measure.map_map (hmeas i) hφ.measurable]

private lemma iIndep_blockSigma_of_pairwise_disjoint {Ω α ι β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} {Z : α → Ω → β} (hZ_indep : iIndepFun Z P)
    (hZ : ∀ a, Measurable (Z a)) {S : ι → Set α} (hS : Pairwise (fun i j ↦ Disjoint (S i) (S j))) :
    iIndep (fun i ↦ TauCeti.Probability.blockSigma Z (S i)) P := by
  classical
  have hP : IsProbabilityMeasure P := hZ_indep.isProbabilityMeasure
  rw [iIndep_iff]; intro t A hA; induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hms : MeasurableSet[TauCeti.Probability.blockSigma Z (⋃ i ∈ s, S i)] (⋂ i ∈ s, A i) :=
      Finset.measurableSet_biInter s fun i hi ↦ (TauCeti.Probability.blockSigma_mono
        (Set.subset_biUnion_of_mem hi)) _ (hA i (Finset.mem_insert_of_mem hi))
    have hdj : Disjoint (S a) (⋃ i ∈ s, S i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦ hS (fun hEq ↦ ha (hEq ▸ hi))
    rw [Finset.set_biInter_insert, Finset.prod_insert ha,
      (Indep_iff _ _ P).1 (TauCeti.Probability.indep_blockSigma_of_disjoint hZ_indep hZ hdj) _ _
        (hA a (Finset.mem_insert_self a s)) hms, ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)]

private lemma iIndepFun_prod_of_slices {Ω ι α β : Type*} [MeasurableSpace Ω] [Finite ι]
    [MeasurableSpace β] {P : Measure Ω} {Y : ι → α → Ω → β}
    (hY_slices : iIndepFun (fun i ω a ↦ Y i a ω) P)
    (hY_inner : ∀ i, iIndepFun (fun a ω ↦ Y i a ω) P) :
    iIndepFun (fun p : α × ι ↦ fun ω ↦ Y p.2 p.1 ω) P := by
  classical
  let _ := Fintype.ofFinite ι
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  let T : ι → Finset α := fun i ↦ (S.filter (·.2 = i)).image Prod.fst
  let E : ι → Set (α → β) := fun i ↦ ⋂ a ∈ T i, (fun f : α → β ↦ f a) ⁻¹' sets (a, i)
  have hmem : ∀ {i a}, a ∈ T i → (a, i) ∈ S := fun {i a} ha ↦ by
    rcases Finset.mem_image.mp ha with ⟨⟨a', j⟩, hp, rfl⟩
    obtain rfl : j = i := (Finset.mem_filter.mp hp).2; exact (Finset.mem_filter.mp hp).1
  have hE_meas : ∀ i ∈ (Finset.univ : Finset ι), MeasurableSet (E i) := fun i _ ↦
    Finset.measurableSet_biInter _ fun a ha ↦ (hsets _ (hmem ha)).preimage (measurable_pi_apply a)
  have hpre : ∀ i : ι, (fun ω a ↦ Y i a ω) ⁻¹' E i = ⋂ a ∈ T i, (Y i a) ⁻¹' sets (a, i) :=
    fun _ ↦ by ext ω; simp only [Set.mem_preimage, Set.mem_iInter, E]
  have hinter : (⋂ p ∈ S, (Y p.2 p.1) ⁻¹' sets p) =
      ⋂ i ∈ (Finset.univ : Finset ι), (fun ω a ↦ Y i a ω) ⁻¹' E i := by
    ext ω; simp only [Set.mem_iInter, Set.mem_preimage, hpre, Finset.mem_univ, forall_true_left]
    exact ⟨fun h i a ha ↦ h (a, i) (hmem ha),
      fun h p hpS ↦ h p.2 p.1 (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, rfl⟩, rfl⟩)⟩
  have hterm : ∀ i : ι, P ((fun ω a ↦ Y i a ω) ⁻¹' E i) =
      ∏ p ∈ S.filter (·.2 = i), P ((Y p.2 p.1) ⁻¹' sets p) := fun i ↦ by
    rw [hpre i, (hY_inner i).measure_inter_preimage_eq_mul (T i) fun a ha ↦ hsets _ (hmem ha),
      Finset.prod_image fun p₁ hp₁ p₂ hp₂ hp1 ↦
        Prod.ext hp1 ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)]
    exact Finset.prod_congr rfl fun ⟨_, j⟩ hp ↦ by
      obtain rfl : j = i := (Finset.mem_filter.mp hp).2; rfl
  rw [hinter, hY_slices.measure_inter_preimage_eq_mul Finset.univ hE_meas]; simp_rw [hterm]
  rw [← Finset.prod_biUnion fun _ _ _ _ hij ↦ Finset.disjoint_left.mpr fun _ hi hj ↦
      hij (((Finset.mem_filter.mp hi).2).symm.trans (Finset.mem_filter.mp hj).2),
    ← show S = Finset.univ.biUnion (fun i : ι ↦ S.filter (·.2 = i)) from by ext p; simp]

private lemma iIndepFun_brownian_increments {d : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} {B₀ : ℝ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hB₀ : IsStandardBrownianVec B₀ P₀) {h : ℝ} (hh : 0 < h) :
    iIndepFun (fun (m : ℕ) (ω₀ : Ω₀) ↦
      (1 / √h) • (B₀ (((m : ℝ) + 1) * h) ω₀ - B₀ ((m : ℝ) * h) ω₀)) P₀ := by
  let Δ : Fin d → ℕ → Ω₀ → ℝ := fun j m ω₀ ↦ B₀ (((m : ℝ) + 1) * h) ω₀ j - B₀ ((m : ℝ) * h) ω₀ j
  have hΔ_slices : iIndepFun (fun j ω₀ m ↦ Δ j m ω₀) P₀ := hB₀.coord_indep.comp
    (fun _ f (m : ℕ) ↦ f ⟨((m : ℝ) + 1) * h, by positivity⟩ - f ⟨(m : ℝ) * h, by positivity⟩)
    fun _ ↦ measurable_pi_iff.mpr fun m : ℕ ↦
      (measurable_pi_apply (⟨((m : ℝ) + 1) * h, by positivity⟩ : ℝ≥0)).sub
        (measurable_pi_apply (⟨(m : ℝ) * h, by positivity⟩ : ℝ≥0))
  have hΔ_inner : ∀ j : Fin d, iIndepFun (fun m ω₀ ↦ Δ j m ω₀) P₀ := fun j ↦ by
    let t : ℕ → ℝ≥0 := fun m ↦ ⟨(m : ℝ) * h, mul_nonneg (Nat.cast_nonneg m) hh.le⟩
    convert hasIndepIncrements_iff_nat.mp (hB₀.coord_preBrownian j).hasIndepIncrements t
      (fun a b hab ↦ Subtype.mk_le_mk.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hh.le))
      using 3 with m ω₀; dsimp [t, Δ]; push_cast; rfl
  have hΔ_meas : ∀ p : ℕ × Fin d, Measurable (fun ω₀ ↦ Δ p.2 p.1 ω₀) := fun p ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) p.2).measurable.comp (hB₀.measurable_eval _)).sub
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) p.2).measurable.comp (hB₀.measurable_eval _))
  rw [iIndepFun_iff_iIndep]
  refine iIndep_of_iIndep_of_le (iIndep_blockSigma_of_pairwise_disjoint
    (iIndepFun_prod_of_slices hΔ_slices hΔ_inner) hΔ_meas (S := fun m ↦ {p : ℕ × Fin d | p.1 = m})
    fun a b hab ↦ Set.disjoint_left.mpr fun p ha hb ↦ hab (ha.symm.trans hb)) fun m ↦ ?_
  rw [← measurable_iff_comap_le, show (fun ω₀ ↦ (1 / √h) • (B₀ (((m : ℝ) + 1) * h) ω₀ -
      B₀ ((m : ℝ) * h) ω₀)) = WithLp.toLp 2 ∘ (fun ω₀ (j : Fin d) ↦ (1 / √h) * Δ j m ω₀) from
      by ext ω₀ j; rfl]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
    ((@measurable_pi_iff _ _ _ (TauCeti.Probability.blockSigma (fun p : ℕ × Fin d ↦ Δ p.2 p.1)
      {p | p.1 = m}) _ _).mpr fun j ↦ (@measurable_const _ _ _
        (TauCeti.Probability.blockSigma _ _) _).mul
          (TauCeti.Probability.measurable_blockSigma_of_mem
            (Z := fun p : ℕ × Fin d ↦ Δ p.2 p.1) (i := (m, j)) rfl))

private lemma iIndepFun_option_prod {Ω₁ α β : Type*} [MeasurableSpace Ω₁] [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {P₀ : Measure Ω₁} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure P₀] {g : α → β} {Y : ℕ → Ω₁ → β} (hY_indep : iIndepFun Y P₀) :
    iIndepFun (fun p : Option ℕ ↦ fun ω : α × Ω₁ ↦
      match p with | none => g ω.1 | some m => Y m ω.2) (μ.prod P₀) := by
  let Z : Option ℕ → α × Ω₁ → β := fun p ω ↦ match p with | none => g ω.1 | some m => Y m ω.2
  change iIndepFun Z (μ.prod P₀)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  let Sn : Finset ℕ := S.preimage some (Option.some_injective ℕ).injOn
  have hSn : ∀ m, m ∈ Sn ↔ some m ∈ S := fun _ ↦ Finset.mem_preimage
  let A₀ : Set α := if none ∈ S then g ⁻¹' sets none else Set.univ
  have hinter : (⋂ p ∈ S, Z p ⁻¹' sets p) = A₀ ×ˢ (⋂ m ∈ Sn, Y m ⁻¹' sets (some m)) := by
    ext ⟨a, ω⟩; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, A₀, hSn]
    refine ⟨fun h ↦ ⟨?_, fun m hm ↦ h (some m) hm⟩, fun ⟨ha, hb⟩ p hp ↦ ?_⟩
    · by_cases h0 : none ∈ S <;> [simpa only [h0, ↓reduceIte, Set.mem_preimage] using h none h0;
        simp only [h0, ↓reduceIte, Set.mem_univ]]
    · rcases p with _ | m
      · simpa only [hp, ↓reduceIte, Set.mem_preimage] using ha
      · exact hb m hp
  have hSn_prod : ∏ m ∈ Sn, P₀ (Y m ⁻¹' sets (some m)) =
      ∏ m ∈ Sn, (μ.prod P₀) (Z (some m) ⁻¹' sets (some m)) := Finset.prod_congr rfl fun m _ ↦ by
    rw [show Z (some m) ⁻¹' sets (some m) = Set.univ ×ˢ (Y m ⁻¹' sets (some m)) from by
      ext ⟨a, ω⟩; simp [Z], Measure.prod_prod, measure_univ, one_mul]
  rw [congrArg (μ.prod P₀) hinter, Measure.prod_prod,
    hY_indep.measure_inter_preimage_eq_mul Sn fun m hm ↦ hsets (some m) ((hSn m).mp hm), hSn_prod]
  by_cases h0 : none ∈ S
  · have hA₀ : μ A₀ = (μ.prod P₀) (Z none ⁻¹' sets none) := by
      rw [show Z none ⁻¹' sets none = (g ⁻¹' sets none) ×ˢ Set.univ from by ext ⟨a, ω⟩; simp [Z],
        Measure.prod_prod, measure_univ, mul_one]; simp [A₀, h0]
    rw [show S = insert none (Sn.map ⟨some, Option.some_injective _⟩) from by
        ext (_ | m) <;> simp [h0, hSn], Finset.prod_insert (by simp), Finset.prod_map, hA₀]; rfl
  · simp only [A₀, h0, ↓reduceIte, measure_univ, one_mul]
    rw [show S = Sn.map ⟨some, Option.some_injective _⟩ from by ext (_ | m) <;> simp [h0, hSn],
      Finset.prod_map]; rfl

/-- **Existence of an $N$-particle coupled system**: constructs a probability space carrying i.i.d.
$W_1$-optimal pairs `(x0 i, y0 i)` and independent Brownian motions `B i` jointly independent of
`(x0, y0)` yielding `IsParticleNoise q0 x0 ξ P` and `lmcPos = lmcSingle` particlewise. -/
theorem exists_coupled_cEnLMC_langevin {d N : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hf_sc : StrongConvexOn Set.univ μ f)
    {q0 : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure q0]
    (hq0 : TauCeti.HasFiniteMoment 1 q0) {h : ℝ} (hh : 0 < h) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (x0 y0 : Fin N → Ω → EuclideanSpace ℝ (Fin d))
      (B : Fin N → ℝ → Ω → EuclideanSpace ℝ (Fin d)),
      let ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d) :=
        fun m i ω ↦ (1 / √h) • (B i (((m : ℝ) + 1) * h) ω - B i ((m : ℝ) * h) ω)
      IsParticleNoise q0 x0 ξ P ∧
      (∀ i, IsStandardBrownianVec (B i) P) ∧
      (∀ i, HasLaw (y0 i) (MeasureTheory.gibbsMeasure (volume : Measure _) 1 f) P) ∧
      (∀ i, IndepFun (y0 i) (fun ω (s : ℝ) ↦ B i s ω) P) ∧
      iIndepFun (fun (i : Fin N) ω ↦ (y0 i ω, fun s : ℝ ↦ B i s ω)) P ∧
      (∀ i, Integrable (fun ω ↦ ‖x0 i ω - y0 i ω‖) P) ∧
      (∀ i, ∫ ω, ‖x0 i ω - y0 i ω‖ ∂P = (TauCeti.wassersteinEDist 1 q0
        (MeasureTheory.gibbsMeasure (volume : Measure _) 1 f)).toReal) ∧
      (∀ m i ω, lmcPos f h (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i =
        lmcSingle f h (x0 i) (B i) m ω) := by
  obtain ⟨μcoup, hμ_coup, hint_norm, hint_eq⟩ := exists_optimal_w1_coupling hμ hf_sc hq0
  have : IsProbabilityMeasure μcoup := hμ_coup.isProbabilityMeasure
  obtain ⟨Ω₀, mΩ₀, P₀, B₀, hB₀⟩ := exists_isStandardBrownianVec d; let _ : MeasurableSpace Ω₀ := mΩ₀
  have : IsProbabilityMeasure P₀ := hB₀.isProbabilityMeasure
  let E := EuclideanSpace ℝ (Fin d); let Ω₁ := (E × E) × Ω₀
  let P₁ : Measure Ω₁ := μcoup.prod P₀
  let Ω := Fin N → Ω₁
  let P : Measure Ω := Measure.pi (fun _ ↦ P₁)
  let x0 : Fin N → Ω → E := fun i ω ↦ (ω i).1.1; let y0 : Fin N → Ω → E := fun i ω ↦ (ω i).1.2
  let B : Fin N → ℝ → Ω → E := fun i t ω ↦ B₀ t (ω i).2
  let ξ : ℕ → Fin N → Ω → E := fun m i ω ↦
    (1 / √h) • (B i (((m : ℝ) + 1) * h) ω - B i ((m : ℝ) * h) ω)
  have hmp_i : ∀ i : Fin N, MeasurePreserving (fun ω : Ω ↦ ω i) P P₁ := measurePreserving_eval _
  have h1_mp : ∀ i : Fin N, MeasurePreserving (fun ω : Ω ↦ (ω i).1) P μcoup :=
    fun i ↦ measurePreserving_fst.comp (hmp_i i)
  have hB : ∀ i, IsStandardBrownianVec (B i) P :=
    fun i ↦ isStandardBrownianVec_comp_measurePreserving (measurePreserving_snd.comp (hmp_i i)) hB₀
  have hx0_meas : ∀ i, Measurable (x0 i) := fun i ↦ measurable_fst.comp (h1_mp i).measurable
  have hξ_meas : ∀ m i, Measurable (ξ m i) := fun m i ↦
    (((hB i).measurable_eval _).sub ((hB i).measurable_eval _)).const_smul (1 / √h)
  have hx0_law : ∀ i, HasLaw (x0 i) q0 P := fun i ↦ by
    rw [← hμ_coup.fst_eq]; exact (hasLaw_map measurable_fst.aemeasurable).comp (h1_mp i).hasLaw
  have hy0_law : ∀ i, HasLaw (y0 i) (MeasureTheory.gibbsMeasure (volume : Measure _) 1 f) P :=
    fun i ↦ by
      rw [← hμ_coup.snd_eq]
      exact (hasLaw_map measurable_snd.aemeasurable).comp (h1_mp i).hasLaw
  have hξ_law : ∀ m i, HasLaw (ξ m i) (stdGaussian E) P := fun m i ↦ by
    have hsub := (hB i).hasLaw_sub_smul_stdGaussian (s := (m : ℝ) * h) (t := ((m : ℝ) + 1) * h)
      (by positivity) (by linarith)
    rw [show ((m : ℝ) + 1) * h - (m : ℝ) * h = h by ring] at hsub
    have hm : Measurable (fun ω ↦ B i (((m : ℝ) + 1) * h) ω - B i ((m : ℝ) * h) ω) :=
      ((hB i).measurable_eval _).sub ((hB i).measurable_eval _)
    refine ⟨(hξ_meas m i).aemeasurable, ?_⟩
    change P.map ((fun v : E ↦ (1 / √h) • v) ∘ _) = stdGaussian E
    rw [← Measure.map_map (by fun_prop) hm, hsub.map_eq,
      Measure.map_map (by fun_prop) (by fun_prop),
      show (fun v : E ↦ (1 / √h) • v) ∘ (fun x : E ↦ √h • x) = id from funext fun x ↦ by
        simp [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hh).ne'], Measure.map_id]
  let X₁ : Option ℕ → Ω₁ → E := fun p ω₁ ↦ match p with
    | none => ω₁.1.1 | some m => (1 / √h) • (B₀ (((m : ℝ) + 1) * h) ω₁.2 - B₀ ((m : ℝ) * h) ω₁.2)
  have hX₁_meas : ∀ p, Measurable (X₁ p) := by
    rintro (_ | m)
    · exact measurable_fst.comp measurable_fst
    · exact (((hB₀.measurable_eval _).comp measurable_snd).sub
        ((hB₀.measurable_eval _).comp measurable_snd)).const_smul (1 / √h)
  have hX₁_indep : iIndepFun X₁ P₁ := iIndepFun_option_prod (iIndepFun_brownian_increments hB₀ hh)
  have hPN_indep : iIndepFun (particleNoiseFamily x0 ξ) P := by
    change iIndepFun (fun p : Option ℕ × Fin N ↦ fun ω : Ω ↦ X₁ p.1 (ω p.2)) P
    refine iIndepFun_prod_of_slices (Y := fun (i : Fin N) (a : Option ℕ) (ω : Ω) ↦ X₁ a (ω i))
      ((iIndepFun_pi (X := fun _ : Fin N ↦ (id : Ω₁ → Ω₁)) fun _ ↦ aemeasurable_id).comp
        (fun _ ω₁ a ↦ X₁ a ω₁) fun _ ↦ measurable_pi_iff.mpr hX₁_meas) fun i ↦ ?_
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro T sets hsets
    have hm := Finset.measurableSet_biInter T fun a ha ↦ (hsets a ha).preimage (hX₁_meas a)
    have hL : P (⋂ a ∈ T, (fun ω ↦ X₁ a (ω i)) ⁻¹' sets a) = P₁ (⋂ a ∈ T, X₁ a ⁻¹' sets a) := by
      rw [show (⋂ a ∈ T, (fun ω ↦ X₁ a (ω i)) ⁻¹' sets a) =
          (fun ω : Ω ↦ ω i) ⁻¹' (⋂ a ∈ T, X₁ a ⁻¹' sets a) from by ext ω; simp,
        (hmp_i i).measure_preimage hm.nullMeasurableSet]
    have hR : ∏ a ∈ T, P ((fun ω ↦ X₁ a (ω i)) ⁻¹' sets a) = ∏ a ∈ T, P₁ (X₁ a ⁻¹' sets a) :=
      Finset.prod_congr rfl fun a ha ↦ (hmp_i i).measure_preimage
        ((hsets a ha).preimage (hX₁_meas a)).nullMeasurableSet
    exact hL.trans ((hX₁_indep.measure_inter_preimage_eq_mul T hsets).trans hR.symm)
  have hB₀_meas : Measurable (fun (ω₀ : Ω₀) (s : ℝ) ↦ B₀ s ω₀) := .of_eval hB₀.measurable_eval
  have hyB_indep : ∀ i, IndepFun (y0 i) (fun ω (s : ℝ) ↦ B i s ω) P := fun i ↦ by
    refine (indepFun_iff_hasLaw_prodMk_prod (hy0_law i)
      ((hasLaw_map hB₀_meas.aemeasurable).comp (measurePreserving_snd.comp (hmp_i i)).hasLaw)).mpr
      ⟨((measurable_snd.comp (h1_mp i).measurable).prodMk
        (hB₀_meas.comp (measurePreserving_snd.comp (hmp_i i)).measurable)).aemeasurable, ?_⟩
    have hmap : P.map (fun ω ↦ (y0 i ω, fun s ↦ B i s ω)) =
        P₁.map (Prod.map (Prod.snd : E × E → E) (fun ω₀ s ↦ B₀ s ω₀)) := by
      change P.map (Prod.map (Prod.snd : E × E → E) (fun ω₀ s ↦ B₀ s ω₀) ∘ fun ω : Ω ↦ ω i) = _
      rw [← Measure.map_map (measurable_snd.prodMap hB₀_meas) (measurable_pi_apply i),
        (hmp_i i).map_eq]
    change P.map (fun ω ↦ (y0 i ω, fun s ↦ B i s ω)) = _
    rw [hmap, ← Measure.map_prod_map μcoup P₀ measurable_snd hB₀_meas]
    congr 1; exact hμ_coup.snd_eq
  refine ⟨Ω, inferInstance, P, x0, y0, B, (isParticleNoise_iff q0 x0 ξ P).mpr
      ⟨inferInstance, hx0_meas, hξ_meas, hx0_law, hξ_law, hPN_indep⟩, hB, hy0_law, hyB_indep,
    (iIndepFun_pi (X := fun _ : Fin N ↦ (id : Ω₁ → Ω₁)) fun _ ↦ aemeasurable_id).comp
      (fun _ ω₁ ↦ (ω₁.1.2, fun s : ℝ ↦ B₀ s ω₁.2))
      (fun _ ↦ (measurable_snd.comp measurable_fst).prodMk (hB₀_meas.comp measurable_snd)),
    fun i ↦ (h1_mp i).hasLaw.integrable_fun_comp hint_norm,
    fun i ↦ ((h1_mp i).hasLaw.integral_comp (f := fun z : E × E ↦ ‖z.1 - z.2‖) (by fun_prop)).trans
      hint_eq,
    fun m i ω ↦ by rw [lmcPos_eq_single, ← lmcSingle_eq_lmcPosSingle f hh (x0 i) (B i) m ω]⟩

/-- $W_1$-optimal coupled version of `lmc_dist_stationary_langevin_le`, certifying joint
independence of `(z0, y0)` (and hence both `z0` and `y0`) from the driving Brownian motion `B`. -/
theorem lmc_dist_stationary_langevin_w1_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ L h : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hh : 0 < h) (hh_le : h ≤ 1 / L) (hf_diff : Differentiable ℝ f)
    (hf_sc : StrongConvexOn Set.univ μ f) (hf_lip : LipschitzWith ⟨L, hL.le⟩ (gradient f))
    {q0 : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure q0]
    (hq0 : TauCeti.HasFiniteMoment 1 q0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (B : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (z0 y0 : Ω → EuclideanSpace ℝ (Fin d)),
      IsStandardBrownianVec B P ∧ HasLaw z0 q0 P ∧
      HasLaw y0 (MeasureTheory.gibbsMeasure (volume : Measure _) 1 f) P ∧
      IndepFun (fun ω ↦ (z0 ω, y0 ω)) (fun ω (s : ℝ) ↦ B s ω) P ∧
      IndepFun z0 (fun ω (s : ℝ) ↦ B s ω) P ∧
      IndepFun y0 (fun ω (s : ℝ) ↦ B s ω) P ∧
      ∀ m : ℕ,
        Integrable (fun ω ↦ ‖lmcSingle f h z0 B m ω - langevinFlow f B y0 ((m : ℝ) * h) ω‖) P ∧
        ∫ ω, ‖lmcSingle f h z0 B m ω - langevinFlow f B y0 ((m : ℝ) * h) ω‖ ∂P ≤
          Real.exp (-μ * h * (m : ℝ) / 2) * (TauCeti.wassersteinEDist 1 q0
            (MeasureTheory.gibbsMeasure (volume : Measure _) 1 f)).toReal +
            5 * (L / μ) * √(h * (d : ℝ)) := by
  obtain ⟨μcoup, hμ_coup, hint_norm, hint_eq⟩ := exists_optimal_w1_coupling hμ hf_sc hq0
  have : IsProbabilityMeasure μcoup := hμ_coup.isProbabilityMeasure
  obtain ⟨Ω₀, mΩ₀, P₀, B₀, hB₀⟩ := exists_isStandardBrownianVec d; let _ : MeasurableSpace Ω₀ := mΩ₀
  have : IsProbabilityMeasure P₀ := hB₀.isProbabilityMeasure
  let E := EuclideanSpace ℝ (Fin d); let Ω := (E × E) × Ω₀; let P : Measure Ω := μcoup.prod P₀
  let z0 : Ω → E := fun ω ↦ ω.1.1; let y0 : Ω → E := fun ω ↦ ω.1.2
  let B : ℝ → Ω → E := fun s ω ↦ B₀ s ω.2
  have hB : IsStandardBrownianVec B P :=
    isStandardBrownianVec_comp_measurePreserving measurePreserving_snd hB₀
  have hz0_law : HasLaw z0 q0 P := by
    rw [← hμ_coup.fst_eq]
    exact (hasLaw_map measurable_fst.aemeasurable).comp measurePreserving_fst.hasLaw
  have hy0_law : HasLaw y0 (MeasureTheory.gibbsMeasure (volume : Measure _) 1 f) P := by
    rw [← hμ_coup.snd_eq]
    exact (hasLaw_map measurable_snd.aemeasurable).comp measurePreserving_fst.hasLaw
  have hB₀_meas : Measurable (fun (ω₀ : Ω₀) (s : ℝ) ↦ B₀ s ω₀) := .of_eval hB₀.measurable_eval
  have hpair_indep : IndepFun (fun ω : Ω ↦ (z0 ω, y0 ω)) (fun ω (s : ℝ) ↦ B s ω) P := by
    refine (indepFun_iff_hasLaw_prodMk_prod measurePreserving_fst.hasLaw
      ((hasLaw_map hB₀_meas.aemeasurable).comp measurePreserving_snd.hasLaw)).mpr
      ⟨(measurable_fst.prodMk (hB₀_meas.comp measurable_snd)).aemeasurable, ?_⟩
    change (μcoup.prod P₀).map (Prod.map id (fun ω₀ s ↦ B₀ s ω₀)) =
      μcoup.prod (P₀.map (fun ω₀ s ↦ B₀ s ω₀))
    rw [← Measure.map_prod_map μcoup P₀ measurable_id hB₀_meas, Measure.map_id]
  have hzB_indep : IndepFun z0 (fun ω (s : ℝ) ↦ B s ω) P :=
    hpair_indep.comp measurable_fst measurable_id
  have hyB_indep : IndepFun y0 (fun ω (s : ℝ) ↦ B s ω) P :=
    hpair_indep.comp measurable_snd measurable_id
  have hInt : Integrable (fun ω ↦ ‖z0 ω - y0 ω‖) P :=
    measurePreserving_fst.hasLaw.integrable_fun_comp hint_norm
  have hInt_eq : ∫ ω, ‖z0 ω - y0 ω‖ ∂P = (TauCeti.wassersteinEDist 1 q0
      (MeasureTheory.gibbsMeasure (volume : Measure _) 1 f)).toReal :=
    (measurePreserving_fst.hasLaw.integral_comp (f := fun z : E × E ↦ ‖z.1 - z.2‖)
      (by fun_prop)).trans hint_eq
  refine ⟨Ω, inferInstance, P, B, z0, y0, hB, hz0_law, hy0_law, hpair_indep, hzB_indep,
    hyB_indep, fun m ↦ ?_⟩
  have hres := lmc_dist_stationary_langevin_le hμ hL hh hh_le hf_diff hf_sc hf_lip hB
    hz0_law.aemeasurable hy0_law hyB_indep hInt m
  rwa [hInt_eq] at hres

/-! ### Lemma B.1 (`lem:largeN`): Repaired Bound and `d = 1` Counterexample -/

/-- Lebesgue volume `ω_d = vol(B_1(0))` of the unit open Euclidean ball in `ℝ^d`. -/
def unitBallVol (d : ℕ) : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal

/-- Definitional expansion of `unitBallVol`. -/
theorem unitBallVol_def (d : ℕ) :
    unitBallVol d = (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := (rfl)

/-- Nonnegativity of `unitBallVol d`. -/
theorem unitBallVol_nonneg (d : ℕ) : 0 ≤ unitBallVol d := ENNReal.toReal_nonneg

private lemma unitBallVol_eq_div_gamma {d : ℕ} (hd : 0 < d) :
    unitBallVol d = √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hvol := EuclideanSpace.volume_ball (Fin d) (0 : EuclideanSpace ℝ (Fin d)) 1
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul] at hvol
  rw [unitBallVol_def, hvol, ENNReal.toReal_ofReal]
  have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (d : ℝ) / 2 + 1); positivity

/-- Strict positivity of `unitBallVol d` for every `d : ℕ`. -/
theorem unitBallVol_pos (d : ℕ) : 0 < unitBallVol d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [unitBallVol_def, show Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1 = Set.univ from
        Set.eq_univ_of_forall fun x ↦ by simp [Subsingleton.elim x 0],
      ← show (WithLp.ofLp : EuclideanSpace ℝ (Fin 0) → Fin 0 → ℝ) ⁻¹' Set.univ = Set.univ from rfl,
      (PiLp.volume_preserving_ofLp (Fin 0)).measure_preimage MeasurableSet.univ.nullMeasurableSet,
      Measure.volume_pi_eq_dirac, measure_univ, ENNReal.toReal_one]; exact zero_lt_one
  · rw [unitBallVol_eq_div_gamma hd]
    have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (d : ℝ) / 2 + 1); positivity

/-- Closed-form value `unitBallVol 1 = 2`. -/
theorem unitBallVol_one : unitBallVol 1 = 2 := by
  rw [unitBallVol_eq_div_gamma one_pos, Nat.cast_one, pow_one, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'; field_simp [hpi]

private lemma volume_ball_eq_ofReal_mul_unitBallVol {d : ℕ} (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (r ^ d * unitBallVol d) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [EuclideanSpace.volume_ball (Fin d) x r, Fintype.card_fin, ← unitBallVol_eq_div_gamma hd,
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr d)]

private lemma tendsto_one_sub_pow_exp {a : ℝ} {b : ℕ → ℝ} {M : ℕ → ℕ}
    (hb_lim : Tendsto b atTop (𝓝 0)) (hmb_lim : Tendsto (fun k ↦ (M k : ℝ) * b k) atTop (𝓝 a)) :
    Tendsto (fun k ↦ (1 - b k) ^ M k) atTop (𝓝 (Real.exp (-a))) := by
  let g : ℝ → ℝ := fun t ↦ if t = 0 then -1 else Real.log (1 - t) / t
  have hg0 : g 0 = -1 := ite_eq_left rfl
  have hg_cont : ContinuousAt g 0 := by
    have hslope : Tendsto (fun t : ℝ ↦ Real.log (1 - t) / t) (𝓝[≠] 0) (𝓝 (-1)) := by
      have hd0 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1) 0 := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_log (by norm_num : (1 : ℝ) - 0 ≠ 0)).comp 0
            ((hasDerivAt_id 0).const_sub 1)
      have ht := hasDerivAt_iff_tendsto_slope_zero.mp hd0
      simp only [zero_add, sub_zero, Real.log_one, smul_eq_mul, ← div_eq_inv_mul] at ht
      exact ht
    rw [Metric.continuousAt_iff, hg0]; intro ε hε
    obtain ⟨δ, hδ, hδ_lim⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope ε hε
    exact ⟨δ, hδ, fun {t} ht ↦ by
      by_cases ht0 : t = 0 <;> [simpa [g, ht0] using hε; simpa [g, ht0] using hδ_lim ht0 ht]⟩
  have hlog_lim : Tendsto (fun k ↦ (M k : ℝ) * Real.log (1 - b k)) atTop (𝓝 (-a)) := by
    have heq : (fun k ↦ ((M k : ℝ) * b k) * (g ∘ b) k) = fun k ↦ (M k : ℝ) * Real.log (1 - b k) :=
      funext fun k ↦ by
        dsimp [g]; by_cases hk : b k = 0 <;> [simp [hk]; (simp [hk]; field_simp [hk])]
    have hmul := hmb_lim.mul (hg0 ▸ hg_cont.tendsto.comp hb_lim)
    rwa [mul_neg, mul_one, heq] at hmul
  refine (Real.continuous_exp.continuousAt.tendsto.comp hlog_lim).congr' ?_
  filter_upwards [hb_lim.eventually (Iio_mem_nhds one_pos)] with k hk
  dsimp [Function.comp_apply]; rw [← Real.log_pow, Real.exp_log (pow_pos (sub_pos.mpr hk) _)]

private lemma integrable_one_sub_ball_pow {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (r : ℝ) (n : ℕ) :
    Integrable (fun x ↦ (1 - μ.real (Metric.ball x r)) ^ n) μ := by
  let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := {q | ‖q.2 - q.1‖ < r}
  have hS : MeasurableSet S :=
    measurableSet_lt (measurable_snd.sub measurable_fst).norm measurable_const
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ μ.real (Metric.ball x r)) := by
    simp only [measureReal_def, show ∀ x, μ (Metric.ball x r) = μ (Prod.mk x ⁻¹' S) from fun x ↦
      congrArg μ (by ext y; simp [S, Metric.mem_ball, dist_eq_norm])]
    exact (measurable_measure_prodMk_left hS).ennreal_toReal
  exact (integrable_const (1 : ℝ)).mono'
    ((measurable_const.sub hm).pow_const n).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      have h0 : 0 ≤ 1 - μ.real (Metric.ball x r) := sub_nonneg.mpr measureReal_le_one
      rw [Real.norm_of_nonneg (pow_nonneg h0 _)]
      exact pow_le_one₀ h0 (sub_le_self _ measureReal_nonneg))

private lemma cond_no_neighbor_prob_eq {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {Y : Fin (n + 1) → Ω → EuclideanSpace ℝ (Fin d)} (hY_ind : iIndepFun Y P)
    (hY_law : ∀ j, HasLaw (Y j) μ P) (hY_meas : ∀ j, Measurable (Y j)) {r : ℝ} :
    P.real {ω | ∀ j : Fin n, r ≤ ‖Y j.succ ω - Y 0 ω‖} =
      ∫ x : EuclideanSpace ℝ (Fin d), (1 - μ.real (Metric.ball x r)) ^ n ∂μ := by
  have : IsProbabilityMeasure P := (hY_law 0).isProbabilityMeasure
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ EuclideanSpace ℝ (Fin d)) 0
  let Y' : Ω → Fin (n + 1) → EuclideanSpace ℝ (Fin d) := fun ω j ↦ Y j ω
  have hY_m : Measurable Y' := measurable_pi_iff.mpr hY_meas
  have hΦ_map : P.map (e ∘ Y') = μ.prod (Measure.pi fun _ : Fin n ↦ μ) := by
    rw [← Measure.map_map e.measurable hY_m, (hY_ind.map_fun_eq_pi_map fun j ↦
        (hY_law j).aemeasurable).trans (congrArg Measure.pi (funext fun j ↦ (hY_law j).map_eq)),
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).map_eq]
  let A : Set (EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d))) :=
    {p | ∀ j : Fin n, r ≤ ‖p.2 j - p.1‖}
  have hA_meas : MeasurableSet A := by
    rw [show A = ⋂ j : Fin n, {p | r ≤ ‖p.2 j - p.1‖} from by ext p; simp [A]]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le measurable_const
      (((@measurable_pi_apply (Fin n) (fun _ ↦ EuclideanSpace ℝ (Fin d)) _ j).comp
        measurable_snd).sub measurable_fst).norm
  rw [show {ω | ∀ j : Fin n, r ≤ ‖Y j.succ ω - Y 0 ω‖} = (e ∘ Y') ⁻¹' A from rfl,
    ← map_measureReal_apply (e.measurable.comp hY_m) hA_meas, hΦ_map, measureReal_def,
    Measure.prod_apply hA_meas, ← integral_toReal (measurable_measure_prodMk_left
      hA_meas).aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
  congr 1 with x
  rw [show Prod.mk x ⁻¹' A = Set.pi Set.univ (fun _ : Fin n ↦ (Metric.ball x r)ᶜ) from by
      ext z; simp [A, Metric.mem_ball, dist_eq_norm],
    Measure.pi_pi, Finset.prod_const, Finset.card_fin, ENNReal.toReal_pow, ← measureReal_def,
    probReal_compl_eq_one_sub measurableSet_ball]

private lemma prob_filter_ge_two_eq {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {Y : Fin (n + 1) → Ω → EuclideanSpace ℝ (Fin d)} (hY_ind : iIndepFun Y P)
    (hY_law : ∀ j, HasLaw (Y j) μ P) (hY_meas : ∀ j, Measurable (Y j)) {r : ℝ} (hr : 0 < r) :
    P.real {ω | 1 + 1 ≤ (Finset.univ.filter (fun i : Fin (n + 1) ↦ ‖Y i ω - Y 0 ω‖ < r)).card} =
      1 - ∫ x : EuclideanSpace ℝ (Fin d), (1 - μ.real (Metric.ball x r)) ^ n ∂μ := by
  have : IsProbabilityMeasure P := (hY_law 0).isProbabilityMeasure
  have hiff : ∀ v : Fin (n + 1) → EuclideanSpace ℝ (Fin d),
      1 + 1 ≤ (Finset.univ.filter (fun i ↦ ‖v i - v 0‖ < r)).card ↔
        ¬ ∀ j : Fin n, r ≤ ‖v j.succ - v 0‖ :=
    fun v ↦ let F := Finset.univ.filter (fun i : Fin (n + 1) ↦ ‖v i - v 0‖ < r); ⟨fun h hA ↦ by
      obtain ⟨i, hi, hi0⟩ := Finset.exists_mem_ne (h : 1 < F.card) 0
      have hsucc : (⟨i.1 - 1, by omega⟩ : Fin n).succ = i :=
        Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero fun h0 ↦ hi0 (Fin.ext h0)))
      linarith [(Finset.mem_filter.mp hi).2, hsucc ▸ hA ⟨i.1 - 1, by omega⟩], fun h ↦ by
      obtain ⟨j, hj⟩ := not_forall.mp h
      simpa [Finset.card_pair (Fin.succ_ne_zero j).symm] using Finset.card_le_card
        (Finset.insert_subset_iff.mpr ⟨by simp [F, hr], Finset.singleton_subset_iff.mpr
          (by simpa [F] using lt_of_not_ge hj)⟩ : ({0, j.succ} : Finset (Fin (n + 1))) ⊆ F)⟩
  have hA_meas : MeasurableSet {ω | ∀ j : Fin n, r ≤ ‖Y j.succ ω - Y 0 ω‖} := by
    rw [show {ω | ∀ j : Fin n, r ≤ ‖Y j.succ ω - Y 0 ω‖} = ⋂ j : Fin n,
      {ω | r ≤ ‖Y j.succ ω - Y 0 ω‖} from by ext ω; simp]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_le measurable_const ((hY_meas j.succ).sub (hY_meas 0)).norm
  rw [show {ω | 1 + 1 ≤ (Finset.univ.filter (fun i : Fin (n + 1) ↦
        ‖Y i ω - Y 0 ω‖ < r)).card} = {ω | ∀ j : Fin n, r ≤ ‖Y j.succ ω - Y 0 ω‖}ᶜ from
      Set.ext fun ω ↦ hiff (fun i ↦ Y i ω), probReal_compl_eq_one_sub hA_meas,
    cond_no_neighbor_prob_eq hY_ind hY_law hY_meas]

private lemma neighbor_count_step_prob_le {d : ℕ} (hd : 0 < d) {M r : ℝ} (hM : 0 ≤ M)
    (hr : 0 < r) {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp_le : ∀ x, p x ≤ M)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ_eq : μ = volume.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hB_lt : M * r ^ d * unitBallVol d < 1) {N : ℕ} (hN : 1 ≤ N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_ind : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) μ P) :
    P.real {ω | d + 1 ≤ (Finset.univ.filter (fun i : Fin N ↦ ‖X i ω - X ⟨0, hN⟩ ω‖ < r)).card} ≤
      1 - (1 - M * r ^ d * unitBallVol d) ^ (N - 1) := by
  rcases N with _ | n; · exact absurd hN (by decide)
  have : IsProbabilityMeasure P := (hX_law 0).isProbabilityMeasure
  let X' : Fin (n + 1) → Ω → EuclideanSpace ℝ (Fin d) := fun i ↦ (hX_law i).aemeasurable.mk (X i)
  have hX'_ae : ∀ i, X i =ᵐ[P] X' i := fun i ↦ (hX_law i).aemeasurable.ae_eq_mk
  have hEE'_ae :
      {ω | d + 1 ≤ (Finset.univ.filter (fun i : Fin (n + 1) ↦ ‖X i ω - X 0 ω‖ < r)).card} =ᵐ[P]
      {ω | d + 1 ≤ (Finset.univ.filter (fun i : Fin (n + 1) ↦ ‖X' i ω - X' 0 ω‖ < r)).card} :=
    (ae_all_iff.mpr hX'_ae).mono fun ω hall ↦ by simp [hall]
  let B : ℝ := M * r ^ d * unitBallVol d
  have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg hM (pow_nonneg hr.le d)) (unitBallVol_nonneg d)
  have hq_le : ∀ x, μ.real (Metric.ball x r) ≤ B := fun x ↦ by
    rw [hμ_eq, measureReal_def, withDensity_apply _ measurableSet_ball]
    have h1 : ∫⁻ y in Metric.ball x r, ENNReal.ofReal (p y) ≤ ENNReal.ofReal B :=
      (setLIntegral_mono' measurableSet_ball fun y _ ↦ ENNReal.ofReal_le_ofReal (hp_le y)).trans_eq
        (by rw [setLIntegral_const, volume_ball_eq_ofReal_mul_unitBallVol hd x hr.le,
              ← ENNReal.ofReal_mul hM]; congr 1; dsimp [B]; ring)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq (ENNReal.toReal_ofReal hB_nn)
  have hlow_int : (1 - B) ^ n ≤ ∫ x, (1 - μ.real (Metric.ball x r)) ^ n ∂μ :=
    (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul] : (1 - B) ^ n =
      ∫ _ : EuclideanSpace ℝ (Fin d), (1 - B) ^ n ∂μ).trans_le (integral_mono (integrable_const _)
        (integrable_one_sub_ball_pow μ r n) fun x ↦ pow_le_pow_left₀ (sub_nonneg.mpr hB_lt.le)
          (sub_le_sub_left (hq_le x) 1) n)
  calc P.real {ω | d + 1 ≤
          (Finset.univ.filter (fun i : Fin (n + 1) ↦ ‖X i ω - X ⟨0, hN⟩ ω‖ < r)).card}
      = P.real {ω | d + 1 ≤
          (Finset.univ.filter (fun i : Fin (n + 1) ↦ ‖X' i ω - X' 0 ω‖ < r)).card} :=
        measureReal_congr hEE'_ae
    _ ≤ P.real {ω | 1 + 1 ≤
          (Finset.univ.filter (fun i : Fin (n + 1) ↦ ‖X' i ω - X' 0 ω‖ < r)).card} :=
        measureReal_mono fun ω h ↦ Nat.le_trans (by omega) h
    _ = 1 - ∫ x, (1 - μ.real (Metric.ball x r)) ^ n ∂μ := prob_filter_ge_two_eq
        ((iIndepFun_congr hX'_ae).mp hX_ind) (fun j ↦ (hX_law j).congr (hX'_ae j).symm)
        (fun i ↦ (hX_law i).aemeasurable.measurable_mk) hr
    _ ≤ 1 - (1 - B) ^ n := sub_le_sub_left hlow_int 1

/-- **Repaired Lemma B.1 (`lem:largeN`)** under standard Lean axioms only (generalizing
`0 < c` and measurability of `p`, since `0 ≤ c` follows from `hN_lim` and integrability follows
from `hp_int`). -/
theorem neighbor_count_limsup_le_repaired {d : ℕ} (hd : 0 < d) {M c : ℝ} (hM : 0 ≤ M)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp_nonneg : ∀ x, 0 ≤ p x) (hp_le : ∀ x, p x ≤ M)
    (hp_int : ∫ x, p x = 1) {η : ℕ → ℝ} (hη_pos : ∀ k, 0 < η k) (hη_lim : Tendsto η atTop (𝓝 0))
    {N : ℕ → ℕ} (hN_pos : ∀ k, 1 ≤ N k)
    (hN_lim : Tendsto (fun k ↦ (N k : ℝ) * η k ^ d) atTop (𝓝 c))
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    {X : ∀ k, Fin (N k) → Ω k → EuclideanSpace ℝ (Fin d)}
    (hX_ind : ∀ k, iIndepFun (X k) (P k))
    (hX_law : ∀ k i, HasLaw (X k i) (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) (P k)) :
    Filter.limsup (fun k ↦ (P k).real {ω | d + 1 ≤
        (Finset.univ.filter (fun i : Fin (N k) ↦
          ‖X k i ω - X k ⟨0, hN_pos k⟩ ω‖ < η k)).card}) Filter.atTop ≤
      1 - Real.exp (-c * M * unitBallVol d) := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.withDensity fun x ↦ ENNReal.ofReal (p x)
  have hp_intable : Integrable p volume := by by_contra h0; simp [integral_undef h0] at hp_int
  have hμ_prob : IsProbabilityMeasure μ := ⟨by rw [withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hp_intable (.of_forall hp_nonneg),
    hp_int, ENNReal.ofReal_one]⟩
  let B : ℕ → ℝ := fun k ↦ M * η k ^ d * unitBallVol d
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    simpa [B, zero_pow hd.ne'] using (tendsto_const_nhds.mul (hη_lim.pow d)).mul tendsto_const_nhds
  have hNB_lim : Tendsto (fun k ↦ ((N k - 1 : ℕ) : ℝ) * B k) atTop (𝓝 (c * M * unitBallVol d)) := by
    have hN1 : Tendsto (fun k ↦ ((N k - 1 : ℕ) : ℝ) * η k ^ d) atTop (𝓝 c) := by
      rw [show (fun k ↦ ((N k - 1 : ℕ) : ℝ) * η k ^ d) = fun k ↦ (N k : ℝ) * η k ^ d - η k ^ d from
        funext fun k ↦ by rw [Nat.cast_sub (hN_pos k), Nat.cast_one]; ring]
      simpa [zero_pow hd.ne'] using hN_lim.sub (hη_lim.pow d)
    have hmul := hN1.mul (tendsto_const_nhds (x := M * unitBallVol d))
    simpa only [show ∀ k, ((N k - 1 : ℕ) : ℝ) * η k ^ d * (M * unitBallVol d) =
      ((N k - 1 : ℕ) : ℝ) * B k from fun k ↦ by dsimp [B]; ring, mul_assoc] using hmul
  have hpow_lim : Tendsto (fun k ↦ 1 - (1 - B k) ^ (N k - 1)) atTop
      (𝓝 (1 - Real.exp (-c * M * unitBallVol d))) := by
    simpa only [mul_assoc, neg_mul] using
      tendsto_const_nhds.sub (tendsto_one_sub_pow_exp hB_lim hNB_lim)
  have hev_le : ∀ᶠ k in atTop, (P k).real {ω | d + 1 ≤ (Finset.univ.filter (fun i : Fin (N k) ↦
        ‖X k i ω - X k ⟨0, hN_pos k⟩ ω‖ < η k)).card} ≤ 1 - (1 - B k) ^ (N k - 1) := by
    filter_upwards [hB_lim.eventually (Iio_mem_nhds one_pos)] with k hkB
    exact neighbor_count_step_prob_le hd hM (hη_pos k) hp_le rfl hkB
      (hN_pos k) (hX_ind k) (hX_law k)
  exact (Filter.limsup_le_limsup hev_le (isCoboundedUnder_le_of_eventually_le atTop
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)) hpow_lim.isBoundedUnder_le).trans_eq
    hpow_lim.limsup_eq

/-- When `unitBallVol d ≤ 1`, `neighbor_count_limsup_le_repaired` recovers `1 - exp (-c * M)`. -/
theorem neighbor_count_limsup_le_literal_of_unitBallVol_le_one {d : ℕ} (hd : 0 < d) {M c : ℝ}
    (hM : 0 ≤ M) (hvol : unitBallVol d ≤ 1)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp_nonneg : ∀ x, 0 ≤ p x)
    (hp_le : ∀ x, p x ≤ M) (hp_int : ∫ x, p x = 1)
    {η : ℕ → ℝ} (hη_pos : ∀ k, 0 < η k) (hη_lim : Tendsto η atTop (𝓝 0))
    {N : ℕ → ℕ} (hN_pos : ∀ k, 1 ≤ N k)
    (hN_lim : Tendsto (fun k ↦ (N k : ℝ) * η k ^ d) atTop (𝓝 c))
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    {X : ∀ k, Fin (N k) → Ω k → EuclideanSpace ℝ (Fin d)}
    (hX_ind : ∀ k, iIndepFun (X k) (P k))
    (hX_law : ∀ k i, HasLaw (X k i) (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) (P k)) :
    Filter.limsup (fun k ↦ (P k).real {ω | d + 1 ≤
        (Finset.univ.filter (fun i : Fin (N k) ↦
          ‖X k i ω - X k ⟨0, hN_pos k⟩ ω‖ < η k)).card}) Filter.atTop ≤
      1 - Real.exp (-c * M) := by
  have hc0 : 0 ≤ c := ge_of_tendsto hN_lim (.of_forall fun k ↦
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hη_pos k).le d))
  refine (neighbor_count_limsup_le_repaired hd hM hp_nonneg hp_le hp_int
    hη_pos hη_lim hN_pos hN_lim hX_ind hX_law).trans ?_
  have hexp : Real.exp (-c * M) ≤ Real.exp (-c * M * unitBallVol d) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hc0 hM])
  linarith

private def d1Equiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
private lemma d1Equiv_apply (x : EuclideanSpace ℝ (Fin 1)) : d1Equiv x = x 0 := rfl
private def d1UnifPdf : EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun x ↦ if x 0 ∈ Icc (0 : ℝ) 1 then 1 else 0
private lemma d1Unif_preimage {T : Set ℝ} (hT : MeasurableSet T) :
    (volume.withDensity fun y ↦ ENNReal.ofReal (d1UnifPdf y)) (d1Equiv ⁻¹' T) =
      volume (T ∩ Icc (0 : ℝ) 1) := by
  have hof : (fun y : EuclideanSpace ℝ (Fin 1) ↦ ENNReal.ofReal (d1UnifPdf y)) =
      (d1Equiv ⁻¹' Icc (0 : ℝ) 1).indicator (fun _ ↦ 1) := by
    ext y; dsimp [d1UnifPdf]; rw [← d1Equiv_apply]
    by_cases hy : d1Equiv y ∈ Icc (0 : ℝ) 1 <;> simp [hy]
  rw [withDensity_apply _ (hT.preimage d1Equiv.measurable), hof, setLIntegral_indicator
      (measurableSet_Icc.preimage d1Equiv.measurable), setLIntegral_one, ← Set.preimage_inter,
    Set.inter_comm]
  exact ((volume_preserving_funUnique (Fin 1) ℝ).comp
    (PiLp.volume_preserving_ofLp (Fin 1))).measure_preimage
      (hT.inter measurableSet_Icc).nullMeasurableSet

private lemma d1Unif_ball_bounds {r : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin 1)) :
    let μ := (volume : Measure (EuclideanSpace ℝ (Fin 1))).withDensity
      fun y ↦ ENNReal.ofReal (d1UnifPdf y)
    μ.real (Metric.ball x r) ≤ 2 * r ∧
      (x 0 ∈ Icc r (1 - r) → μ.real (Metric.ball x r) = 2 * r) := by
  intro μ; dsimp only [μ]
  have hball_eq : Metric.ball x r = d1Equiv ⁻¹' Ioo (x 0 - r) (x 0 + r) := by
    ext y; have hns : ‖y - x‖ = |y 0 - x 0| := by
      have hsq : ‖y - x‖ ^ 2 = |y 0 - x 0| ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [PiLp.sub_apply, sq_abs]
      nlinarith [norm_nonneg (y - x), abs_nonneg (y 0 - x 0)]
    simp only [Metric.mem_ball, dist_eq_norm, hns, Set.mem_preimage, d1Equiv_apply, Set.mem_Ioo,
      abs_sub_lt_iff]
    exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
  rw [measureReal_def, hball_eq, d1Unif_preimage measurableSet_Ioo]
  refine ⟨(ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono
      (Set.inter_subset_left (t := Icc (0 : ℝ) 1))).trans_eq (by rw [Real.volume_Ioo,
        show (x 0 + r) - (x 0 - r) = 2 * r by ring]))).trans_eq
        (ENNReal.toReal_ofReal (by positivity)),
    fun hx ↦ ?_⟩
  have hsub : Ioo (x 0 - r) (x 0 + r) ⊆ Icc (0 : ℝ) 1 :=
    fun t ht ↦ ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩
  rw [Set.inter_eq_left.mpr hsub, Real.volume_Ioo, show (x 0 + r) - (x 0 - r) = 2 * r by ring,
    ENNReal.toReal_ofReal (by positivity)]

/-- **Counterexample refuting the literal bound of Lemma B.1 (`lem:largeN`)**: for `d = 1`
(`unitBallVol 1 = 2`), `M = 1`, `c = 1`, uniform density on `[0, 1]`, `η k = 1 / (k + 3)`, and
`N k = k + 3`, the neighbor-count probability converges to `1 - exp (-2) > 1 - exp (-1)`. -/
theorem neighbor_count_literal_counterexample :
    ∃ (p : EuclideanSpace ℝ (Fin 1) → ℝ) (η : ℕ → ℝ) (N : ℕ → ℕ)
      (hN_pos : ∀ k, 1 ≤ N k)
      (Ω : ℕ → Type) (_ : ∀ k, MeasurableSpace (Ω k)) (P : ∀ k, Measure (Ω k))
      (X : ∀ k, Fin (N k) → Ω k → EuclideanSpace ℝ (Fin 1)),
      Measurable p ∧ (∀ x, 0 ≤ p x) ∧ (∀ x, p x ≤ 1) ∧ (∫ x, p x = 1) ∧
      (∀ k, 0 < η k) ∧ Tendsto η atTop (𝓝 0) ∧
      (∀ k, (N k : ℝ) * η k ^ 1 = 1) ∧ Tendsto (fun k ↦ (N k : ℝ) * η k ^ 1) atTop (𝓝 1) ∧
      (∀ k, iIndepFun (X k) (P k)) ∧
      (∀ k i, HasLaw (X k i) (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) (P k)) ∧
      Tendsto (fun k ↦ (P k).real {ω | 1 + 1 ≤ (Finset.univ.filter (fun i : Fin (N k) ↦
        ‖X k i ω - X k ⟨0, hN_pos k⟩ ω‖ < η k)).card}) atTop (𝓝 (1 - Real.exp (-2))) ∧
      1 - Real.exp (-(1 : ℝ) * 1) < Filter.limsup (fun k ↦ (P k).real {ω | 1 + 1 ≤
        (Finset.univ.filter (fun i : Fin (N k) ↦
          ‖X k i ω - X k ⟨0, hN_pos k⟩ ω‖ < η k)).card}) Filter.atTop := by
  let E₁ := EuclideanSpace ℝ (Fin 1)
  let μ : Measure E₁ := volume.withDensity fun x ↦ ENNReal.ofReal (d1UnifPdf x)
  have hint : ∫ x, d1UnifPdf x = 1 := by
    rw [show d1UnifPdf = fun x ↦ ((Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) (d1Equiv x) from
        funext fun x ↦ by simp [d1UnifPdf, d1Equiv_apply, Set.indicator_apply],
      ((volume_preserving_funUnique (Fin 1) ℝ).comp
        (PiLp.volume_preserving_ofLp (Fin 1))).integral_comp'
        ((Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))), integral_indicator measurableSet_Icc,
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal zero_le_one]
  have hnn : ∀ x, 0 ≤ d1UnifPdf x := fun x ↦ by dsimp [d1UnifPdf]; split_ifs <;> norm_num
  have hpi : Integrable d1UnifPdf volume := by by_contra h0; simp [integral_undef h0] at hint
  have hμ_prob : IsProbabilityMeasure μ := ⟨by rw [withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hpi (.of_forall hnn), hint,
    ENNReal.ofReal_one]⟩
  let η : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 3); let N : ℕ → ℕ := fun k ↦ k + 3
  have hN_pos : ∀ k, 1 ≤ N k := fun k ↦ Nat.succ_le_of_lt (Nat.succ_pos (k + 2))
  have hη_pos : ∀ k, 0 < η k := fun k ↦ by dsimp [η]; positivity
  have hη_lim : Tendsto η atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hN_eq : ∀ k, (N k : ℝ) * η k ^ 1 = 1 := fun k ↦ by
    dsimp [N, η]; rw [pow_one, one_div]; push_cast; exact mul_inv_cancel₀ (by positivity)
  let Ω : ℕ → Type := fun k ↦ Fin (N k) → E₁
  let P : ∀ k, Measure (Ω k) := fun k ↦ Measure.pi fun _ ↦ μ
  let X : ∀ k, Fin (N k) → Ω k → E₁ := fun _ i ω ↦ ω i
  have h12_nn : ∀ k, 0 ≤ 1 - 2 * η k := fun k ↦ by
    dsimp [η]; rw [sub_nonneg, mul_one_div, div_le_one (by positivity)]; linarith
  have hlow : ∀ k, (1 - 2 * η k) ^ (k + 2) ≤
      ∫ x : E₁, (1 - μ.real (Metric.ball x (η k))) ^ (k + 2) ∂μ := fun k ↦
    (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul] :
      (1 - 2 * η k) ^ (k + 2) = ∫ _ : E₁, (1 - 2 * η k) ^ (k + 2) ∂μ).trans_le
      (integral_mono (integrable_const _) (integrable_one_sub_ball_pow μ (η k) (k + 2)) fun x ↦
        pow_le_pow_left₀ (h12_nn k) (sub_le_sub_left (d1Unif_ball_bounds (hη_pos k).le x).1 1) _)
  have hupp : ∀ k, ∫ x : E₁, (1 - μ.real (Metric.ball x (η k))) ^ (k + 2) ∂μ ≤
      (1 - 2 * η k) ^ (k + 2) + 2 * η k := fun k ↦ by
    let S : Set E₁ := {x : E₁ | x 0 ∈ Icc (η k) (1 - η k)}ᶜ
    have hSm : MeasurableSet S :=
      (measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 0).measurable).compl
    have hintS : Integrable (S.indicator (fun _ ↦ (1 : ℝ))) μ := (integrable_const 1).indicator hSm
    have hm := integral_mono (integrable_one_sub_ball_pow μ (η k) (k + 2))
      ((integrable_const ((1 - 2 * η k) ^ (k + 2))).add hintS) fun x ↦ by
        dsimp only [Pi.add_apply]; by_cases hx : x 0 ∈ Icc (η k) (1 - η k)
        · rw [(d1Unif_ball_bounds (hη_pos k).le x).2 hx,
            Set.indicator_of_notMem (by simpa [S] using hx), add_zero]
        · rw [Set.indicator_of_mem (by simpa [S] using hx)]
          have h0 : 0 ≤ 1 - μ.real (Metric.ball x (η k)) := sub_nonneg.mpr measureReal_le_one
          have h1 : (1 - μ.real (Metric.ball x (η k))) ^ (k + 2) ≤ 1 :=
            pow_le_one₀ h0 (sub_le_self _ measureReal_nonneg)
          linarith [pow_nonneg (h12_nn k) (k + 2)]
    dsimp only [Pi.add_apply] at hm
    rw [integral_add (integrable_const _) hintS, integral_const, integral_indicator hSm,
      setIntegral_const, probReal_univ, smul_eq_mul, smul_eq_mul, one_mul, mul_one] at hm
    have hbad : μ.real S ≤ 2 * η k := by
      rw [measureReal_def, show S = d1Equiv ⁻¹' (Icc (η k) (1 - η k))ᶜ from rfl,
        d1Unif_preimage measurableSet_Icc.compl]
      have hsub : (Icc (η k) (1 - η k))ᶜ ∩ Icc (0 : ℝ) 1 ⊆ Ico 0 (η k) ∪ Ioc (1 - η k) 1 :=
        fun t ⟨hn, ht⟩ ↦ if h : t < η k then Or.inl ⟨ht.1, h⟩
          else Or.inr ⟨by linarith [not_and.mp hn (not_lt.mp h)], ht.2⟩
      have hvol_le : volume ((Icc (η k) (1 - η k))ᶜ ∩ Icc (0 : ℝ) 1) ≤ ENNReal.ofReal (2 * η k) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans <| by
          rw [Real.volume_Ico, Real.volume_Ioc, sub_zero, show 1 - (1 - η k) = η k by ring,
            ← ENNReal.ofReal_add (hη_pos k).le (hη_pos k).le]
          exact ENNReal.ofReal_le_ofReal (by linarith))
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    exact hm.trans (add_le_add le_rfl hbad)
  have hexp_lim : Tendsto (fun k ↦ (1 - 2 * η k) ^ (k + 2)) atTop (𝓝 (Real.exp (-2))) := by
    have hmb : Tendsto (fun k ↦ ((k + 2 : ℕ) : ℝ) * (2 * η k)) atTop (𝓝 2) := by
      rw [show (fun k ↦ ((k + 2 : ℕ) : ℝ) * (2 * η k)) = fun k : ℕ ↦ 2 - 2 / ((k : ℝ) + 3) from
        funext fun k ↦ by
          dsimp [η]; push_cast
          have hne : (k : ℝ) + 3 ≠ 0 := by positivity
          field_simp [hne]; ring]
      simpa only [sub_zero] using (tendsto_const_nhds (x := (2 : ℝ))).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (3 : ℝ)))))
    exact tendsto_one_sub_pow_exp (by simpa using tendsto_const_nhds.mul hη_lim) hmb
  have hprob_eq : ∀ k : ℕ, (P k).real {ω | 1 + 1 ≤ (Finset.univ.filter (fun i : Fin (N k) ↦
      ‖X k i ω - X k ⟨0, hN_pos k⟩ ω‖ < η k)).card} =
      1 - ∫ x : E₁, (1 - μ.real (Metric.ball x (η k))) ^ (k + 2) ∂μ := fun k ↦
    prob_filter_ge_two_eq (n := k + 2)
      (iIndepFun_pi (X := fun _ ↦ (id : E₁ → E₁)) fun _ ↦ aemeasurable_id)
      (fun j ↦ (measurePreserving_eval (fun _ : Fin (k + 3) ↦ μ) j).hasLaw)
      (fun j ↦ measurable_pi_apply j) (hη_pos k)
  have hprob_lim : Tendsto (fun k ↦ (P k).real {ω | 1 + 1 ≤ (Finset.univ.filter (fun i : Fin (N k) ↦
      ‖X k i ω - X k ⟨0, hN_pos k⟩ ω‖ < η k)).card}) atTop (𝓝 (1 - Real.exp (-2))) := by
    simp_rw [hprob_eq]
    exact tendsto_const_nhds.sub (tendsto_of_tendsto_of_tendsto_of_le_of_le hexp_lim
      (by simpa using hexp_lim.add (tendsto_const_nhds.mul hη_lim)) hlow hupp)
  refine ⟨d1UnifPdf, η, N, hN_pos, Ω, inferInstance, P, X,
    Measurable.ite (measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 0).measurable)
      measurable_const measurable_const,
    hnn, fun x ↦ by dsimp [d1UnifPdf]; split_ifs <;> norm_num, hint,
    hη_pos, hη_lim, hN_eq, tendsto_const_nhds.congr (fun k ↦ (hN_eq k).symm),
    fun k ↦ iIndepFun_pi (X := fun _ : Fin (N k) ↦ (id : E₁ → E₁)) (fun _ ↦ aemeasurable_id),
    fun k i ↦ (measurePreserving_eval (fun _ : Fin (N k) ↦ μ) i).hasLaw, hprob_lim, ?_⟩
  rw [hprob_lim.limsup_eq]; linarith [Real.exp_lt_exp.mpr (by norm_num : (-2 : ℝ) < -(1 : ℝ) * 1)]

end

end Papers.arxiv_2102_04279
