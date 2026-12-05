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

public import Papers.arxiv_2108_07356.DistanceTracking
public import Papers.arxiv_2108_07356.Freedman
public import Papers.arxiv_2108_07356.NormSubgaussianCond

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Equilibrium Distance Tracking with High Probability (`arxiv-2108.07356`)

High-probability constant-step distance tracking bounds for decision-dependent proximal stochastic
gradient under sub-Gaussian drift and norm-sub-Gaussian gradient noise, formalizing Joshua Cutler,
Dmitriy Drusvyatskiy, and Zaid Harchaoui, *Stochastic Optimization under Distributional Drift*
(`arXiv:2108.07356`, JMLR 24(147):1–56, 2023) under standard Lean axioms.

## Main declarations

* `unitDir`, `norm_unitDir_le_one`, `inner_unitDir_mul_norm`, `stronglyMeasurable_unitDir`,
  `dist_recursion_unit_dir`: normalized displacement direction and one-step squared-distance
  inequality in the step-size regime `η t ≤ 1 / (2 * L)`.
* `setLIntegral_exp_random_scale_le`, `mgf_recursive_control_lintegral_weight`,
  `mgf_recursive_control`: conditional sub-Gaussian moment generating function bound under random
  nonnegative scales and recursive moment generating function control for scalar processes.
* `high_prob_dist_tracking_precise_shift`, `high_prob_dist_tracking_precise_of_measurable_zero`,
  `high_prob_dist_tracking_precise_six`, `high_prob_dist_tracking_precise`: constant-step
  high-probability distance tracking with explicit Jin et al. constant `c = 6` (both for
  `ℱ t₀`-measurable random initial states and under `IsStochasticFramework`) as well as the
  universal `c ≥ 1` form.
* `high_prob_dist_tracking_shift`, `high_prob_dist_tracking_of_measurable_zero`,
  `high_prob_dist_tracking_explicit`, `high_prob_dist_tracking`: consolidated single-constant
  high-probability distance tracking guarantees (`c = 288` and universal `∃ c > 0`).

## Source correspondence

From `main.tex` (`arXiv:2108.07356`):

* Section 5.2 (`HPtrackdec`, `ineq:HPtrackdec`): `high_prob_dist_tracking_shift`,
  `high_prob_dist_tracking_of_measurable_zero`, `high_prob_dist_tracking_explicit`,
  `high_prob_dist_tracking`.
* Section 6.2 (`onestep`, `proprec`, `MGFrec`, `HPtrack1`): `unitDir`, `dist_recursion_unit_dir`,
  `mgf_recursive_control_lintegral_weight`, `mgf_recursive_control`,
  `high_prob_dist_tracking_precise_shift`, `high_prob_dist_tracking_precise_of_measurable_zero`,
  `high_prob_dist_tracking_precise_six`, `high_prob_dist_tracking_precise`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2108_07356

open VariationalAnalysis (InGamma0)

/-! ### Normalized Direction and One-Step Inequality -/

section UnitDirection

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Normalized direction `‖u‖⁻¹ • u` of a vector `u : H`, equal to `(1 / ‖u‖) • u` for `u ≠ 0`
and `0` at `u = 0`. -/
def unitDir (u : H) : H :=
  ‖u‖⁻¹ • u

/-- Unapplied defining formula for `unitDir`. -/
theorem unitDir_def : (unitDir : H → H) = fun u ↦ ‖u‖⁻¹ • u := by rfl

/-- Pointwise formula `unitDir u = ‖u‖⁻¹ • u`. -/
theorem unitDir_eq_inv_norm_smul (u : H) : unitDir u = ‖u‖⁻¹ • u := by rfl

@[simp, grind =]
theorem unitDir_zero : unitDir (0 : H) = 0 := by
  rw [unitDir_eq_inv_norm_smul, smul_zero]

/-- On nonzero vectors, `unitDir u = (1 / ‖u‖) • u`. -/
theorem unitDir_of_ne_zero {u : H} (hu : u ≠ 0) : unitDir u = (1 / ‖u‖) • u := by
  let _ := hu
  rw [unitDir_eq_inv_norm_smul, one_div]

/-- Every nonzero vector has unit normalized direction `‖unitDir u‖ = 1`. -/
theorem norm_unitDir_eq_one {u : H} (hu : u ≠ 0) : ‖unitDir u‖ = 1 := by
  rw [unitDir_eq_inv_norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg u)),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]

/-- The norm of `unitDir u` never exceeds `1`. -/
theorem norm_unitDir_le_one (u : H) : ‖unitDir u‖ ≤ 1 := by
  by_cases hu : u = 0
  · simp [hu]
  · exact (norm_unitDir_eq_one hu).le

/-- Polar decomposition `‖u‖ • unitDir u = u`. -/
theorem unitDir_smul_norm (u : H) : ‖u‖ • unitDir u = u := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [unitDir_eq_inv_norm_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hu), one_smul]

/-- Inner product decomposition `⟪z, unitDir u⟫_ℝ * ‖u‖ = ⟪z, u⟫_ℝ`. -/
theorem inner_unitDir_mul_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z u : E) : ⟪z, unitDir u⟫_ℝ * ‖u‖ = ⟪z, u⟫_ℝ := by
  rw [mul_comm, ← inner_smul_right, unitDir_smul_norm]

/-- Strong measurability of `unitDir ∘ w` with respect to any `σ`-algebra `m` whenever `w` is
strongly `m`-measurable. -/
theorem stronglyMeasurable_unitDir {Ω : Type*} {m : MeasurableSpace Ω} {w : Ω → H}
    (hw : StronglyMeasurable[m] w) : StronglyMeasurable[m] (fun ω ↦ unitDir (w ω)) := by
  let _ : MeasurableSpace Ω := m
  simp_rw [unitDir_eq_inv_norm_smul]
  exact hw.norm.measurable.inv.stronglyMeasurable.smul hw

end UnitDirection

section OneStepUnitDir

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Pointwise one-step squared-distance recursion in the step-size regime `η t ≤ 1 / (2 * L)`,
expressing the linear noise term via the normalized direction `unitDir (x t - xBar t)`. -/
theorem dist_recursion_unit_dir {μ L γ : ℝ} {f : ℕ → H → H → ℝ} {gradf : ℕ → H → H → H}
    {r : ℕ → H → EReal} {η : ℕ → ℝ} {g x xBar z : ℕ → H}
    (hrun : IsPSGRun r η g x) {t : ℕ}
    (hf : ∀ y, IsSmoothStronglyConvex μ L (f t y) (gradf t y))
    (hr : InGamma0 (r t)) (hγ0 : 0 ≤ γ) (hγμ : γ < μ)
    (hγ : ∀ x' y u, ‖gradf t x' u - gradf t y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : xBar t = eqPoint (f t) (r t))
    (hη : η t ≤ 1 / (2 * L)) (hz : z t = gradf t (x t) (x t) - g t) :
    let μBar := μ - γ
    ‖x (t + 1) - xBar (t + 1)‖ ^ 2 ≤
      (1 - μBar * η t) * ‖x t - xBar t‖ ^ 2 +
        2 * η t * ⟪z t, unitDir (x t - xBar t)⟫_ℝ * ‖x t - xBar t‖ +
        2 * η t ^ 2 * ‖z t‖ ^ 2 +
        (2 / (μBar * η t)) * ‖xBar t - xBar (t + 1)‖ ^ 2 := by
  intro μBar
  by_cases hsub : Subsingleton H
  · simp [Subsingleton.elim (x (t + 1) - xBar (t + 1)) 0, Subsingleton.elim (x t - xBar t) 0,
      Subsingleton.elim (z t) 0, Subsingleton.elim (xBar t - xBar (t + 1)) 0]
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.1 hsub
    have hμL : μ ≤ L := (hf 0).mu_le_L
    have hL_pos : 0 < L := (hf 0).pos_L
    have hη_pos : 0 < η t := hrun.pos_step t
    have hμBar_pos : 0 < μBar := sub_pos.2 hγμ
    have hη_lt : η t < 1 / L := hη.trans_lt (by
      rw [one_div_lt_one_div (mul_pos two_pos hL_pos) hL_pos]; linarith)
    have hrec := dist_recursion hrun hf hr hγ0 hγμ hγ hxBar hη_lt hz
    dsimp only at hrec
    have hLη : L * η t ≤ 1 / 2 := by
      have hm := mul_le_mul_of_nonneg_left hη hL_pos.le
      linarith [show L * (1 / (2 * L)) = 1 / 2 by field_simp [hL_pos.ne']]
    have h1L_pos : 0 < 1 - L * η t := by linarith
    have hcoef_z : η t ^ 2 / (1 - L * η t) ≤ 2 * η t ^ 2 := by
      rw [div_le_iff₀ h1L_pos]; nlinarith [sq_nonneg (η t)]
    have hμBar_η : μBar * η t ≤ 1 := by
      have hμBar_le : μBar ≤ L := by simp only [μBar]; linarith
      nlinarith
    have hcoef_d : 1 + 1 / (μBar * η t) ≤ 2 / (μBar * η t) := by
      have hinv : 1 ≤ 1 / (μBar * η t) := (one_le_div (mul_pos hμBar_pos hη_pos)).2 hμBar_η
      linarith [show 2 / (μBar * η t) = 1 / (μBar * η t) + 1 / (μBar * η t) by ring]
    have hin : 2 * η t * ⟪z t, unitDir (x t - xBar t)⟫_ℝ * ‖x t - xBar t‖ =
        2 * η t * ⟪z t, x t - xBar t⟫_ℝ := by rw [mul_assoc, inner_unitDir_mul_norm]
    linarith [mul_le_mul_of_nonneg_right hcoef_z (sq_nonneg ‖z t‖),
      mul_le_mul_of_nonneg_right hcoef_d (sq_nonneg ‖xBar t - xBar (t + 1)‖)]

end OneStepUnitDir

/-! ### Recursive Control on the Moment Generating Function -/

section RecursiveMGF

private lemma aemeasurable_of_integrable_exp_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {c : ℝ} {Y : Ω → ℝ} (hc : c ≠ 0)
    (hint : Integrable (fun ω ↦ Real.exp (c * Y ω)) P) :
    AEMeasurable Y P := by
  have heq : Y = fun ω ↦ c⁻¹ * Real.log (Real.exp (c * Y ω)) := by
    ext ω; rw [Real.log_exp, inv_mul_cancel_left₀ hc]
  rw [heq]
  exact hint.aemeasurable.log.const_mul c⁻¹

private lemma setLIntegral_exp_le_const_of_condExp_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ) {f : Ω → ℝ} {B : ℝ}
    (hf_nn : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f P)
    (hce : P[f | m] ≤ᵐ[P] fun _ ↦ B) {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫⁻ ω in s, ENNReal.ofReal (f ω) ∂P ≤ ∫⁻ _ in s, ENNReal.ofReal B ∂P := by
  have hf_ae : 0 ≤ᵐ[P] f := ae_of_all P hf_nn
  have hce_nn : 0 ≤ᵐ[P] P[f | m] := condExp_nonneg hf_ae
  have h1 := ofReal_integral_eq_lintegral_ofReal (hf_int.integrableOn (s := s))
    (ae_restrict_of_ae hf_ae)
  have h2 := ofReal_integral_eq_lintegral_ofReal
    ((integrable_condExp (m := m) (f := f)).integrableOn (s := s)) (ae_restrict_of_ae hce_nn)
  rw [← h1, ← setIntegral_condExp hm hf_int hs, h2]
  exact setLIntegral_mono_ae' (hm s hs) (hce.mono fun _ hω _ ↦ ENNReal.ofReal_le_ofReal hω)

/-- Conditional sub-Gaussian set Lebesgue integral bound under a random nonnegative `m`-measurable
scale `W`: if `∫⁻ ω in s, ofReal (exp (u * D ω)) ∂P ≤ ∫⁻ ω in s, ofReal (exp (u^2 * σ^2 / 2)) ∂P`
holds for every deterministic `u ≥ 0` and `m`-measurable set `s`, then the same inequality holds
with `u` replaced by `W ω`. -/
theorem setLIntegral_exp_random_scale_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ) {W D : Ω → ℝ} {σ : ℝ}
    (hW_meas : Measurable[m] W) (hW_nn : ∀ ω, 0 ≤ W ω) (hD_meas : AEMeasurable D P)
    (hD_mgf : ∀ u : ℝ, 0 ≤ u → ∀ s : Set Ω, MeasurableSet[m] s →
      ∫⁻ ω in s, ENNReal.ofReal (Real.exp (u * D ω)) ∂P ≤
        ∫⁻ _ in s, ENNReal.ofReal (Real.exp (u ^ 2 * σ ^ 2 / 2)) ∂P)
    {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫⁻ ω in s, ENNReal.ofReal (Real.exp (W ω * D ω)) ∂P ≤
      ∫⁻ ω in s, ENNReal.ofReal (Real.exp (W ω ^ 2 * σ ^ 2 / 2)) ∂P := by
  have hW_mΩ : Measurable W := hW_meas.mono hm le_rfl
  let f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (W ω * D ω))
  let g : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (W ω ^ 2 * σ ^ 2 / 2))
  have hf_ae : AEMeasurable f P := ((hW_mΩ.aemeasurable.mul hD_meas).exp).ennreal_ofReal
  have hstep_n : ∀ {A : Set Ω}, MeasurableSet[m] A → ∀ n : ℕ,
      ∫⁻ ω in A, f ω ∂P ≤
        ∫⁻ ω in A, ENNReal.ofReal (Real.exp ((W ω + 1 / (2 : ℝ) ^ n) ^ 2 * σ ^ 2 / 2)) ∂P := by
    intro A hA n
    let gn : Ω → ℝ≥0∞ :=
      fun ω ↦ ENNReal.ofReal (Real.exp ((W ω + 1 / (2 : ℝ) ^ n) ^ 2 * σ ^ 2 / 2))
    let S : ℕ → Set Ω := fun k ↦
      A ∩ {ω | (k : ℝ) ≤ (2 : ℝ) ^ n * W ω ∧ (2 : ℝ) ^ n * W ω < ((k + 1 : ℕ) : ℝ)}
    have hS_meas : ∀ k, MeasurableSet[m] (S k) := fun k ↦ by
      let _ : MeasurableSpace Ω := m
      exact hA.inter
        ((measurableSet_Ico : MeasurableSet (Set.Ico (k : ℝ) ((k + 1 : ℕ) : ℝ))).preimage
          (measurable_const.mul hW_meas))
    have hS_disj : Pairwise fun i j ↦ Disjoint (S i) (S j) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro ω hωi hωj
      rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
      · linarith [hωi.2.2, hωj.2.1, (by exact_mod_cast hlt : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ))]
      · linarith [hωj.2.2, hωi.2.1, (by exact_mod_cast hgt : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ))]
    have hS_union : (⋃ k : ℕ, S k) = A := by
      ext ω
      simp only [Set.mem_iUnion, S, Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨fun ⟨_, hωA, _⟩ ↦ hωA, fun hωA ↦ ?_⟩
      have hnn : 0 ≤ (2 : ℝ) ^ n * W ω := mul_nonneg (by positivity) (hW_nn ω)
      refine ⟨⌊(2 : ℝ) ^ n * W ω⌋₊, hωA, Nat.floor_le hnn, ?_⟩
      simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((2 : ℝ) ^ n * W ω)
    have hslice : ∀ k : ℕ, ∫⁻ ω in S k, f ω ∂P ≤ ∫⁻ ω in S k, gn ω ∂P := fun k ↦ by
      set δ : ℝ := 1 / (2 : ℝ) ^ n
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hδ_pos : 0 < δ := by positivity
      set a : ℝ := (k : ℝ) * δ
      set b : ℝ := ((k + 1 : ℕ) : ℝ) * δ
      have ha_nn : 0 ≤ a := by positivity
      have hb_nn : 0 ≤ b := by positivity
      have hab : a ≤ b := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hδ_pos.le
      have hb_sub_a : b - a = δ := by simp only [a, b, Nat.cast_add, Nat.cast_one]; ring
      let θ : Ω → ℝ := fun ω ↦ (b - W ω) / δ
      let η' : Ω → ℝ := fun ω ↦ (W ω - a) / δ
      have hbounds : ∀ {ω}, ω ∈ S k →
          a ≤ W ω ∧ W ω ≤ b ∧ b ≤ W ω + 1 / (2 : ℝ) ^ n ∧ 0 ≤ θ ω ∧ 0 ≤ η' ω ∧ θ ω + η' ω = 1 := by
        intro ω hω
        have haW : a ≤ W ω := by
          have hdiv := div_le_div_of_nonneg_right hω.2.1 h2n_pos.le
          have heq : (2 : ℝ) ^ n * W ω / (2 : ℝ) ^ n = W ω := mul_div_cancel_left₀ _ h2n_pos.ne'
          linarith [show (k : ℝ) / (2 : ℝ) ^ n = a by simp only [a, δ]; ring]
        have hWb : W ω ≤ b := by
          have hdiv := div_le_div_of_nonneg_right hω.2.2.le h2n_pos.le
          have heq : (2 : ℝ) ^ n * W ω / (2 : ℝ) ^ n = W ω := mul_div_cancel_left₀ _ h2n_pos.ne'
          linarith [show ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n = b by simp only [b, δ]; ring]
        have hbW : b ≤ W ω + 1 / (2 : ℝ) ^ n := by dsimp only [δ] at hb_sub_a; linarith
        refine ⟨haW, hWb, hbW, div_nonneg (sub_nonneg.2 hWb) hδ_pos.le,
          div_nonneg (sub_nonneg.2 haW) hδ_pos.le, ?_⟩
        simp only [θ, η']
        rw [← add_div, show (b - W ω) + (W ω - a) = b - a by ring, hb_sub_a, div_self hδ_pos.ne']
      let w₁ : Ω → ℝ≥0∞ := (S k).indicator fun ω ↦ ENNReal.ofReal (θ ω)
      let w₂ : Ω → ℝ≥0∞ := (S k).indicator fun ω ↦ ENNReal.ofReal (η' ω)
      have hw₁_meas : Measurable[m] w₁ := by
        let _ : MeasurableSpace Ω := m
        exact (ENNReal.measurable_ofReal.comp
          ((measurable_const.sub hW_meas).div_const δ)).indicator (hS_meas k)
      have hw₂_meas : Measurable[m] w₂ := by
        let _ : MeasurableSpace Ω := m
        exact (ENNReal.measurable_ofReal.comp
          ((hW_meas.sub measurable_const).div_const δ)).indicator (hS_meas k)
      have hpt_conv : ∀ ω, (S k).indicator f ω ≤
          w₁ ω * ENNReal.ofReal (Real.exp (a * D ω)) +
            w₂ ω * ENNReal.ofReal (Real.exp (b * D ω)) := fun ω ↦ by
        by_cases hω : ω ∈ S k
        · rcases hbounds hω with ⟨_, _, _, hθ_nn, hη_nn, hsum1⟩
          simp only [hω, Set.indicator_of_mem, w₁, w₂, f]
          have hcomb : θ ω • (a * D ω) + η' ω • (b * D ω) = W ω * D ω := by
            simp only [θ, η', smul_eq_mul]
            calc ((b - W ω) / δ) * (a * D ω) + ((W ω - a) / δ) * (b * D ω)
                = (W ω * (b - a) / δ) * D ω := by ring
              _ = W ω * D ω := by rw [hb_sub_a, mul_div_cancel_right₀ _ hδ_pos.ne']
          have hconv := convexOn_exp.2 (mem_univ (a * D ω)) (mem_univ (b * D ω)) hθ_nn hη_nn hsum1
          rw [hcomb] at hconv
          simp only [smul_eq_mul] at hconv
          rw [← ENNReal.ofReal_mul hθ_nn, ← ENNReal.ofReal_mul hη_nn,
            ← ENNReal.ofReal_add (mul_nonneg hθ_nn (Real.exp_pos _).le)
              (mul_nonneg hη_nn (Real.exp_pos _).le)]
          exact ENNReal.ofReal_le_ofReal hconv
        · simp [hω, w₁, w₂]
      have hfa_ae : AEMeasurable (fun ω ↦ ENNReal.ofReal (Real.exp (a * D ω))) P :=
        ((hD_meas.const_mul a).exp).ennreal_ofReal
      have hfb_ae : AEMeasurable (fun ω ↦ ENNReal.ofReal (Real.exp (b * D ω))) P :=
        ((hD_meas.const_mul b).exp).ennreal_ofReal
      have h1 := lintegral_mul_le_of_setLIntegral_le hm hw₁_meas hfa_ae
        measurable_const.aemeasurable (hD_mgf a ha_nn)
      have h2 := lintegral_mul_le_of_setLIntegral_le hm hw₂_meas hfb_ae
        measurable_const.aemeasurable (hD_mgf b hb_nn)
      have hw₁a_ae : AEMeasurable (fun ω ↦ w₁ ω * ENNReal.ofReal (Real.exp (a * D ω))) P :=
        (hw₁_meas.mono hm le_rfl).aemeasurable.mul hfa_ae
      have hw₁g_ae :
          AEMeasurable (fun ω ↦ w₁ ω * ENNReal.ofReal (Real.exp (a ^ 2 * σ ^ 2 / 2))) P :=
        (hw₁_meas.mono hm le_rfl).aemeasurable.mul measurable_const.aemeasurable
      have hpt_rhs : ∀ ω,
          w₁ ω * ENNReal.ofReal (Real.exp (a ^ 2 * σ ^ 2 / 2)) +
              w₂ ω * ENNReal.ofReal (Real.exp (b ^ 2 * σ ^ 2 / 2)) ≤
            (S k).indicator gn ω := fun ω ↦ by
        by_cases hω : ω ∈ S k
        · rcases hbounds hω with ⟨_, _, hbW, hθ_nn, hη_nn, hsum1⟩
          simp only [hω, Set.indicator_of_mem, w₁, w₂, gn]
          have hexp_a : Real.exp (a ^ 2 * σ ^ 2 / 2) ≤
              Real.exp ((W ω + 1 / (2 : ℝ) ^ n) ^ 2 * σ ^ 2 / 2) :=
            Real.exp_le_exp.2 (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha_nn (hab.trans hbW) 2) (sq_nonneg σ))
              zero_le_two)
          have hexp_b : Real.exp (b ^ 2 * σ ^ 2 / 2) ≤
              Real.exp ((W ω + 1 / (2 : ℝ) ^ n) ^ 2 * σ ^ 2 / 2) :=
            Real.exp_le_exp.2 (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb_nn hbW 2) (sq_nonneg σ))
              zero_le_two)
          set E := ENNReal.ofReal (Real.exp ((W ω + 1 / (2 : ℝ) ^ n) ^ 2 * σ ^ 2 / 2))
          calc ENNReal.ofReal (θ ω) * ENNReal.ofReal (Real.exp (a ^ 2 * σ ^ 2 / 2)) +
                ENNReal.ofReal (η' ω) * ENNReal.ofReal (Real.exp (b ^ 2 * σ ^ 2 / 2))
              ≤ ENNReal.ofReal (θ ω) * E + ENNReal.ofReal (η' ω) * E :=
                add_le_add (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hexp_a) zero_le)
                  (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hexp_b) zero_le)
            _ = E := by
                rw [← add_mul, ← ENNReal.ofReal_add hθ_nn hη_nn, hsum1, ENNReal.ofReal_one, one_mul]
        · simp [hω, w₁, w₂]
      rw [← lintegral_indicator (hm _ (hS_meas k)), ← lintegral_indicator (hm _ (hS_meas k))]
      calc ∫⁻ ω, (S k).indicator f ω ∂P
          ≤ ∫⁻ ω, (w₁ ω * ENNReal.ofReal (Real.exp (a * D ω)) +
              w₂ ω * ENNReal.ofReal (Real.exp (b * D ω))) ∂P := lintegral_mono hpt_conv
        _ = (∫⁻ ω, w₁ ω * ENNReal.ofReal (Real.exp (a * D ω)) ∂P) +
              ∫⁻ ω, w₂ ω * ENNReal.ofReal (Real.exp (b * D ω)) ∂P := lintegral_add_left' hw₁a_ae _
        _ ≤ (∫⁻ ω, w₁ ω * ENNReal.ofReal (Real.exp (a ^ 2 * σ ^ 2 / 2)) ∂P) +
              ∫⁻ ω, w₂ ω * ENNReal.ofReal (Real.exp (b ^ 2 * σ ^ 2 / 2)) ∂P := add_le_add h1 h2
        _ = ∫⁻ ω, (w₁ ω * ENNReal.ofReal (Real.exp (a ^ 2 * σ ^ 2 / 2)) +
              w₂ ω * ENNReal.ofReal (Real.exp (b ^ 2 * σ ^ 2 / 2))) ∂P :=
            (lintegral_add_left' hw₁g_ae _).symm
        _ ≤ ∫⁻ ω, (S k).indicator gn ω ∂P := lintegral_mono hpt_rhs
    conv_lhs => rw [← hS_union]
    conv_rhs => rw [← hS_union]
    rw [lintegral_iUnion (fun k ↦ hm _ (hS_meas k)) hS_disj f,
      lintegral_iUnion (fun k ↦ hm _ (hS_meas k)) hS_disj gn]
    exact tsum_le_tsum hslice
  let sM : ℕ → Set Ω := fun M ↦ s ∩ {ω | W ω ≤ (M : ℝ)}
  have hsM_meas : ∀ M, MeasurableSet[m] (sM M) := fun M ↦ by
    let _ : MeasurableSpace Ω := m
    exact hs.inter (measurableSet_Iic.preimage hW_meas)
  have hsM_bound : ∀ M : ℕ, ∫⁻ ω in sM M, f ω ∂P ≤ ∫⁻ ω in s, g ω ∂P := fun M ↦ by
    let gn : ℕ → Ω → ℝ≥0∞ :=
      fun n ω ↦ ENNReal.ofReal (Real.exp ((W ω + 1 / (2 : ℝ) ^ n) ^ 2 * σ ^ 2 / 2))
    have hgn_meas : ∀ n, Measurable (gn n) := fun n ↦
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        ((((hW_mΩ.add measurable_const).pow_const 2).mul_const (σ ^ 2)).div_const 2))
    have hgn_anti : Antitone gn := by
      intro n₁ n₂ hn ω
      dsimp only [gn]
      have hpow : (2 : ℝ) ^ n₁ ≤ (2 : ℝ) ^ n₂ := pow_le_pow_right₀ one_le_two hn
      have hinv : 1 / (2 : ℝ) ^ n₂ ≤ 1 / (2 : ℝ) ^ n₁ :=
        one_div_le_one_div_of_le (by positivity) hpow
      have hnn : 0 ≤ W ω + 1 / (2 : ℝ) ^ n₂ := add_nonneg (hW_nn ω) (by positivity)
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn (by linarith) 2) (sq_nonneg σ))
        zero_le_two))
    have hgn0_fin : ∫⁻ ω in sM M, gn 0 ω ∂P ≠ ⊤ := by
      have hbd : ∀ ω ∈ sM M,
          gn 0 ω ≤ ENNReal.ofReal (Real.exp (((M : ℝ) + 1) ^ 2 * σ ^ 2 / 2)) := by
        intro ω hω
        dsimp only [gn]
        rw [pow_zero, div_one]
        have hWM : W ω + 1 ≤ (M : ℝ) + 1 := add_le_add_left hω.2 1
        have hnn : 0 ≤ W ω + 1 := add_nonneg (hW_nn ω) zero_le_one
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn hWM 2) (sq_nonneg σ)) zero_le_two))
      have hle : ∫⁻ ω in sM M, gn 0 ω ∂P ≤
          ENNReal.ofReal (Real.exp (((M : ℝ) + 1) ^ 2 * σ ^ 2 / 2)) * P (sM M) := by
        rw [← setLIntegral_const (sM M)]
        exact setLIntegral_mono' (hm _ (hsM_meas M)) hbd
      exact ne_top_of_le_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P (sM M))) hle
    have hiInf_eq : ∀ ω, (⨅ n : ℕ, gn n ω) = g ω := fun ω ↦ by
      have htend_half : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa only [one_div_pow] using
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)
      have hcont : Continuous (fun x : ℝ ↦
          ENNReal.ofReal (Real.exp ((W ω + x) ^ 2 * σ ^ 2 / 2))) :=
        ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
          ((((continuous_const.add continuous_id).pow 2).mul continuous_const).div_const 2))
      have htend : Tendsto (fun n : ℕ ↦ gn n ω) atTop (𝓝 (g ω)) := by
        have hcomp := (hcont.tendsto 0).comp htend_half
        simpa only [Function.comp_def, gn, g, add_zero] using hcomp
      exact tendsto_nhds_unique (tendsto_atTop_iInf fun i j hij ↦ hgn_anti hij ω) htend
    have hlim : ∫⁻ ω in sM M, g ω ∂P = ⨅ n : ℕ, ∫⁻ ω in sM M, gn n ω ∂P := by
      simpa only [iInf_apply, hiInf_eq] using
        lintegral_iInf (μ := P.restrict (sM M)) hgn_meas hgn_anti hgn0_fin
    have hle_sM : ∫⁻ ω in sM M, f ω ∂P ≤ ∫⁻ ω in sM M, g ω ∂P := by
      rw [hlim]
      exact le_iInf fun n ↦ hstep_n (hsM_meas M) n
    exact hle_sM.trans (lintegral_mono' (Measure.restrict_mono Set.inter_subset_left le_rfl) le_rfl)
  have hind_ae : ∀ M, AEMeasurable ((sM M).indicator f) P :=
    fun M ↦ hf_ae.indicator (hm _ (hsM_meas M))
  have hind_mono : ∀ᵐ ω ∂P, Monotone (fun M ↦ (sM M).indicator f ω) :=
    ae_of_all P fun ω M₁ M₂ hM ↦ by
      by_cases h1 : ω ∈ sM M₁
      · have hM_cast : (M₁ : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast hM
        have h2 : ω ∈ sM M₂ := ⟨h1.1, h1.2.trans hM_cast⟩
        simp [h1, h2]
      · simp [h1]
  have hind_sup : ∀ ω, (⨆ M : ℕ, (sM M).indicator f ω) = s.indicator f ω := fun ω ↦ by
    by_cases hω : ω ∈ s
    · simp only [hω, Set.indicator_of_mem]
      refine le_antisymm (iSup_le fun M ↦ Set.indicator_le_self _ _ ω) ?_
      obtain ⟨M, hM⟩ := exists_nat_ge (W ω)
      have hmem : ω ∈ sM M := ⟨hω, hM⟩
      exact le_trans (by simp [hmem]) (le_iSup (fun k : ℕ ↦ (sM k).indicator f ω) M)
    · have hnot : ∀ M, ω ∉ sM M := fun M hM ↦ hω hM.1
      simp [hω, hnot]
  rw [← lintegral_indicator (hm _ hs)]
  have hsup_eq : ∫⁻ ω, s.indicator f ω ∂P = ⨆ M : ℕ, ∫⁻ ω in sM M, f ω ∂P := by
    simp_rw [← hind_sup]
    rw [lintegral_iSup' hind_ae hind_mono]
    exact iSup_congr fun M ↦ lintegral_indicator (hm _ (hsM_meas M)) f
  rw [hsup_eq]
  exact iSup_le hsM_bound

/-- Weighted Lebesgue-integral recursive control on the moment generating function: for any
`m`-measurable weight `W₀ : Ω → ℝ≥0∞` and scalar variables satisfying
`V_next ≤ α * V_cur + D * √V_cur + X + κ` with conditional sub-Gaussian `D` and conditional
sub-exponential `X` given `m`, the weighted exponential moment contracts when
`0 ≤ lam ≤ min ((1 - α) / (2 * σ_d ^ 2)) (1 / (2 * ν))`. -/
theorem mgf_recursive_control_lintegral_weight {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ) {W₀ : Ω → ℝ≥0∞}
    {V_cur V_next D X : Ω → ℝ} {α κ σ_d ν lam : ℝ}
    (hW₀ : Measurable[m] W₀)
    (hV_nn : ∀ ω, 0 ≤ V_cur ω) (hV_meas : Measurable[m] V_cur)
    (hrec : ∀ ω, V_next ω ≤ α * V_cur ω + D ω * Real.sqrt (V_cur ω) + X ω + κ)
    (hα : α ≤ 1) (hσ : 0 < σ_d) (hν : 0 < ν)
    (hD : ∀ u : ℝ, 0 ≤ u →
      Integrable (fun ω ↦ Real.exp (u * D ω)) P ∧
        P[fun ω ↦ Real.exp (u * D ω) | m] ≤ᵐ[P] fun _ ↦ Real.exp (u ^ 2 * σ_d ^ 2 / 2))
    (hX : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / ν →
      Integrable (fun ω ↦ Real.exp (u * X ω)) P ∧
        P[fun ω ↦ Real.exp (u * X ω) | m] ≤ᵐ[P] fun _ ↦ Real.exp (u * ν))
    (hlam0 : 0 ≤ lam) (hlam_le : lam ≤ min ((1 - α) / (2 * σ_d ^ 2)) (1 / (2 * ν))) :
    ∫⁻ ω, W₀ ω * ENNReal.ofReal (Real.exp (lam * V_next ω)) ∂P ≤
      ENNReal.ofReal (Real.exp (lam * (ν + κ))) *
        ∫⁻ ω, W₀ ω * ENNReal.ofReal (Real.exp (lam * ((1 + α) / 2) * V_cur ω)) ∂P := by
  have _ := hα
  have hlam_σ : lam ≤ (1 - α) / (2 * σ_d ^ 2) := hlam_le.trans (min_le_left _ _)
  have hlam_ν : lam ≤ 1 / (2 * ν) := hlam_le.trans (min_le_right _ _)
  have h2lam_ν : 2 * lam ≤ 1 / ν := by
    linarith [show 2 * (1 / (2 * ν)) = 1 / ν by field_simp [hν.ne']]
  have hD_meas : AEMeasurable D P :=
    aemeasurable_of_integrable_exp_mul one_ne_zero (hD 1 zero_le_one).1
  have hX_meas : AEMeasurable X P :=
    aemeasurable_of_integrable_exp_mul (one_div_pos.2 hν).ne'
      (hX (1 / ν) (by positivity) le_rfl).1
  have hV_mΩ : Measurable V_cur := hV_meas.mono hm le_rfl
  let A_bd : Ω → ℝ := fun ω ↦ Real.exp (lam ^ 2 * σ_d ^ 2 * V_cur ω)
  set B_bd : ℝ := Real.exp (lam * ν)
  have hA_pos : ∀ ω, 0 < A_bd ω := fun _ ↦ Real.exp_pos _
  have hB_pos : 0 < B_bd := Real.exp_pos _
  let U : Ω → ℝ≥0∞ := fun ω ↦
    W₀ ω * ENNReal.ofReal (Real.exp (lam * κ + lam * α * V_cur ω))
  let U₁ : Ω → ℝ≥0∞ := fun ω ↦ U ω * ENNReal.ofReal (B_bd / (2 * A_bd ω))
  let U₂ : Ω → ℝ≥0∞ := fun ω ↦ U ω * ENNReal.ofReal (A_bd ω / (2 * B_bd))
  have hU_meas : Measurable[m] U := by
    let _ : MeasurableSpace Ω := m
    exact hW₀.mul (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.add (measurable_const.mul hV_meas))))
  have hA_meas : Measurable[m] A_bd := by
    let _ : MeasurableSpace Ω := m
    exact Real.continuous_exp.measurable.comp (measurable_const.mul hV_meas)
  have hU₁_meas : Measurable[m] U₁ := by
    let _ : MeasurableSpace Ω := m
    exact hU_meas.mul (ENNReal.measurable_ofReal.comp
      (measurable_const.div (measurable_const.mul hA_meas)))
  have hU₂_meas : Measurable[m] U₂ := by
    let _ : MeasurableSpace Ω := m
    exact hU_meas.mul (ENNReal.measurable_ofReal.comp (hA_meas.div_const (2 * B_bd)))
  let fD : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (2 * lam * Real.sqrt (V_cur ω) * D ω))
  let gD : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (A_bd ω ^ 2)
  let fX : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (2 * lam * X ω))
  let gX : Ω → ℝ≥0∞ := fun _ ↦ ENNReal.ofReal (B_bd ^ 2)
  have hpt_amgm : ∀ ω,
      W₀ ω * ENNReal.ofReal (Real.exp (lam * V_next ω)) ≤
        U₁ ω * fD ω + U₂ ω * fX ω := fun ω ↦ by
    set a := Real.exp (lam * D ω * Real.sqrt (V_cur ω))
    set b := Real.exp (lam * X ω)
    have hexp_rec : Real.exp (lam * V_next ω) ≤
        Real.exp (lam * κ + lam * α * V_cur ω) * (a * b) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left (hrec ω) hlam0])
    have hamgm : a * b ≤ (B_bd / (2 * A_bd ω)) * a ^ 2 + (A_bd ω / (2 * B_bd)) * b ^ 2 := by
      have hsq : 0 ≤ (a / A_bd ω - b / B_bd) ^ 2 := sq_nonneg _
      have hpos : 0 < (A_bd ω * B_bd) / 2 := div_pos (mul_pos (hA_pos ω) hB_pos) two_pos
      have hmul := mul_le_mul_of_nonneg_left hsq hpos.le
      have hident : ((A_bd ω * B_bd) / 2) * (a / A_bd ω - b / B_bd) ^ 2 =
          (B_bd / (2 * A_bd ω)) * a ^ 2 + (A_bd ω / (2 * B_bd)) * b ^ 2 - a * b := by
        have hAne : A_bd ω ≠ 0 := (hA_pos ω).ne'
        have hBne : B_bd ≠ 0 := hB_pos.ne'
        field_simp [hAne, hBne]; ring
      linarith
    have ha2 : a ^ 2 = Real.exp (2 * lam * Real.sqrt (V_cur ω) * D ω) := by
      dsimp only [a]; rw [sq, ← Real.exp_add]; congr 1; ring
    have hb2 : b ^ 2 = Real.exp (2 * lam * X ω) := by
      dsimp only [b]; rw [sq, ← Real.exp_add]; congr 1; ring
    have h1_nn : 0 ≤ B_bd / (2 * A_bd ω) := div_nonneg hB_pos.le (mul_pos two_pos (hA_pos ω)).le
    have h2_nn : 0 ≤ A_bd ω / (2 * B_bd) := div_nonneg (hA_pos ω).le (mul_pos two_pos hB_pos).le
    have hc_nn : 0 ≤ Real.exp (lam * κ + lam * α * V_cur ω) := (Real.exp_pos _).le
    calc W₀ ω * ENNReal.ofReal (Real.exp (lam * V_next ω))
        ≤ W₀ ω * ENNReal.ofReal (Real.exp (lam * κ + lam * α * V_cur ω) * (a * b)) :=
          mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hexp_rec) zero_le
      _ = U ω * ENNReal.ofReal (a * b) := by
          rw [ENNReal.ofReal_mul hc_nn, ← mul_assoc]
      _ ≤ U ω * ENNReal.ofReal ((B_bd / (2 * A_bd ω)) * a ^ 2 + (A_bd ω / (2 * B_bd)) * b ^ 2) :=
          mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hamgm) zero_le
      _ = U₁ ω * fD ω + U₂ ω * fX ω := by
          rw [ENNReal.ofReal_add (mul_nonneg h1_nn (sq_nonneg a)) (mul_nonneg h2_nn (sq_nonneg b)),
            ENNReal.ofReal_mul h1_nn, ENNReal.ofReal_mul h2_nn, mul_add]
          simp only [U₁, U₂, fD, fX, ha2, hb2, mul_assoc]
  have hfD_ae : AEMeasurable fD P :=
    (((hV_mΩ.sqrt.const_mul (2 * lam)).aemeasurable.mul hD_meas).exp).ennreal_ofReal
  have hgD_ae : AEMeasurable gD P :=
    (((hA_meas.mono hm le_rfl).pow_const 2).ennreal_ofReal).aemeasurable
  have hfX_ae : AEMeasurable fX P :=
    ((hX_meas.const_mul (2 * lam)).exp).ennreal_ofReal
  have hgX_ae : AEMeasurable gX P := measurable_const.aemeasurable
  have hD_set : ∀ s : Set Ω, MeasurableSet[m] s → ∫⁻ ω in s, fD ω ∂P ≤ ∫⁻ ω in s, gD ω ∂P := by
    intro s hs
    let W_sc : Ω → ℝ := fun ω ↦ 2 * lam * Real.sqrt (V_cur ω)
    have hW_meas : Measurable[m] W_sc := by
      let _ : MeasurableSpace Ω := m
      exact measurable_const.mul (Real.continuous_sqrt.measurable.comp hV_meas)
    have hW_nn : ∀ ω, 0 ≤ W_sc ω := fun ω ↦ mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    have hrand := setLIntegral_exp_random_scale_le hm hW_meas hW_nn hD_meas (σ := σ_d)
      (fun u hu t ht ↦ setLIntegral_exp_le_of_condExp_le hm (hD u hu).1 (hD u hu).2 ht) hs
    refine hrand.trans_eq (setLIntegral_congr_fun (hm s hs) fun ω _ ↦ ?_)
    dsimp only [W_sc, gD, A_bd]
    congr 1
    rw [sq (Real.exp _), ← Real.exp_add]
    congr 1
    have hsq_rt : Real.sqrt (V_cur ω) ^ 2 = V_cur ω := Real.sq_sqrt (hV_nn ω)
    linear_combination 2 * lam ^ 2 * σ_d ^ 2 * hsq_rt
  have hX_set : ∀ s : Set Ω, MeasurableSet[m] s → ∫⁻ ω in s, fX ω ∂P ≤ ∫⁻ ω in s, gX ω ∂P := by
    intro s hs
    have h2X := hX (2 * lam) (by positivity) h2lam_ν
    have hbase := setLIntegral_exp_le_const_of_condExp_le hm (fun _ ↦ (Real.exp_pos _).le)
      h2X.1 h2X.2 hs
    refine hbase.trans_eq (setLIntegral_congr_fun (hm s hs) fun _ _ ↦ ?_)
    dsimp only [gX, B_bd]
    congr 1
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have h1 := lintegral_mul_le_of_setLIntegral_le hm hU₁_meas hfD_ae hgD_ae hD_set
  have h2 := lintegral_mul_le_of_setLIntegral_le hm hU₂_meas hfX_ae hgX_ae hX_set
  have hU₁f_ae : AEMeasurable (fun ω ↦ U₁ ω * fD ω) P :=
    (hU₁_meas.mono hm le_rfl).aemeasurable.mul hfD_ae
  have hU₁g_ae : AEMeasurable (fun ω ↦ U₁ ω * gD ω) P :=
    (hU₁_meas.mono hm le_rfl).aemeasurable.mul hgD_ae
  have hcomb_pt : ∀ ω, U₁ ω * gD ω + U₂ ω * gX ω ≤
      ENNReal.ofReal (Real.exp (lam * (ν + κ))) *
        (W₀ ω * ENNReal.ofReal (Real.exp (lam * ((1 + α) / 2) * V_cur ω))) := fun ω ↦ by
    have hAne : A_bd ω ≠ 0 := (hA_pos ω).ne'
    have hBne : B_bd ≠ 0 := hB_pos.ne'
    have h1_nn : 0 ≤ B_bd / (2 * A_bd ω) := div_nonneg hB_pos.le (mul_pos two_pos (hA_pos ω)).le
    have h2_nn : 0 ≤ A_bd ω / (2 * B_bd) := div_nonneg (hA_pos ω).le (mul_pos two_pos hB_pos).le
    have hAB_nn : 0 ≤ A_bd ω * B_bd / 2 := div_nonneg (mul_nonneg (hA_pos ω).le hB_pos.le)
      zero_le_two
    have halg1 : (B_bd / (2 * A_bd ω)) * A_bd ω ^ 2 = A_bd ω * B_bd / 2 := by field_simp [hAne]
    have halg2 : (A_bd ω / (2 * B_bd)) * B_bd ^ 2 = A_bd ω * B_bd / 2 := by field_simp [hBne]
    have hsum_AB : U₁ ω * gD ω + U₂ ω * gX ω = U ω * ENNReal.ofReal (A_bd ω * B_bd) := by
      simp only [U₁, U₂, gD, gX, mul_assoc]
      rw [← ENNReal.ofReal_mul h1_nn, ← ENNReal.ofReal_mul h2_nn, halg1, halg2, ← mul_add,
        ← ENNReal.ofReal_add hAB_nn hAB_nn, add_halves]
    rw [hsum_AB]
    simp only [U, A_bd, B_bd]
    rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
    have hexp_le : Real.exp (lam * κ + lam * α * V_cur ω + (lam ^ 2 * σ_d ^ 2 * V_cur ω + lam * ν))
        ≤ Real.exp (lam * (ν + κ)) * Real.exp (lam * ((1 + α) / 2) * V_cur ω) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hlam_σ' : 2 * lam * σ_d ^ 2 ≤ 1 - α := by
        have hm := (le_div_iff₀ (by positivity : 0 < 2 * σ_d ^ 2)).1 hlam_σ
        linarith
      have hcoef : α + lam * σ_d ^ 2 ≤ (1 + α) / 2 := by linarith
      have hprod := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcoef hlam0) (hV_nn ω)
      linarith
    calc W₀ ω * ENNReal.ofReal
          (Real.exp (lam * κ + lam * α * V_cur ω + (lam ^ 2 * σ_d ^ 2 * V_cur ω + lam * ν)))
        ≤ W₀ ω * ENNReal.ofReal
            (Real.exp (lam * (ν + κ)) * Real.exp (lam * ((1 + α) / 2) * V_cur ω)) :=
          mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hexp_le) zero_le
      _ = ENNReal.ofReal (Real.exp (lam * (ν + κ))) *
            (W₀ ω * ENNReal.ofReal (Real.exp (lam * ((1 + α) / 2) * V_cur ω))) := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le]; ring
  have hRHS_ae : AEMeasurable
      (fun ω ↦ W₀ ω * ENNReal.ofReal (Real.exp (lam * ((1 + α) / 2) * V_cur ω))) P :=
    (hW₀.mono hm le_rfl).aemeasurable.mul
      (((hV_mΩ.const_mul (lam * ((1 + α) / 2))).exp).ennreal_ofReal).aemeasurable
  calc ∫⁻ ω, W₀ ω * ENNReal.ofReal (Real.exp (lam * V_next ω)) ∂P
      ≤ ∫⁻ ω, (U₁ ω * fD ω + U₂ ω * fX ω) ∂P := lintegral_mono hpt_amgm
    _ = (∫⁻ ω, U₁ ω * fD ω ∂P) + ∫⁻ ω, U₂ ω * fX ω ∂P := lintegral_add_left' hU₁f_ae _
    _ ≤ (∫⁻ ω, U₁ ω * gD ω ∂P) + ∫⁻ ω, U₂ ω * gX ω ∂P := add_le_add h1 h2
    _ = ∫⁻ ω, (U₁ ω * gD ω + U₂ ω * gX ω) ∂P := (lintegral_add_left' hU₁g_ae _).symm
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * (ν + κ))) *
          (W₀ ω * ENNReal.ofReal (Real.exp (lam * ((1 + α) / 2) * V_cur ω))) ∂P :=
        lintegral_mono hcomb_pt
    _ = ENNReal.ofReal (Real.exp (lam * (ν + κ))) *
          ∫⁻ ω, W₀ ω * ENNReal.ofReal (Real.exp (lam * ((1 + α) / 2) * V_cur ω)) ∂P :=
        lintegral_const_mul'' _ hRHS_ae

/-- Recursive control on the moment generating function of a scalar stochastic process `(V t)`
satisfying `V (t + 1) ≤ α t * V t + D t * √(V t) + X t + κ t` where `V t ≥ 0` is `ℋ t`-measurable,
`D t` is conditionally sub-Gaussian with parameter `σ t > 0`, and `X t` is conditionally
sub-exponential with parameter `ν t > 0`: for `0 ≤ lam ≤ min ((1 - α t)/(2 * σ t^2)) (1/(2 * ν t))`,
integrability of `exp (lam * ((1 + α t) / 2) * V t)` implies integrability of `exp (lam * V (t+1))`
and `𝔼[exp (lam * V (t + 1))] ≤ exp (lam * (ν t + κ t)) * 𝔼[exp (lam * ((1 + α t) / 2) * V t)]`. -/
theorem mgf_recursive_control {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℋ : Filtration ℕ mΩ}
    {V D X : ℕ → Ω → ℝ} {α κ σ ν : ℕ → ℝ} {t : ℕ} {lam : ℝ}
    (hV_nn : ∀ ω, 0 ≤ V t ω) (hV_meas : Measurable[ℋ t] (V t))
    (hV_succ : AEMeasurable (V (t + 1)) P)
    (hrec : ∀ ω, V (t + 1) ω ≤ α t * V t ω + D t ω * Real.sqrt (V t ω) + X t ω + κ t)
    (hα : α t ≤ 1) (hσ : 0 < σ t) (hν : 0 < ν t)
    (hD : ∀ u : ℝ, 0 ≤ u →
      Integrable (fun ω ↦ Real.exp (u * D t ω)) P ∧
        P[fun ω ↦ Real.exp (u * D t ω) | ℋ t] ≤ᵐ[P] fun _ ↦ Real.exp (u ^ 2 * σ t ^ 2 / 2))
    (hX : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / ν t →
      Integrable (fun ω ↦ Real.exp (u * X t ω)) P ∧
        P[fun ω ↦ Real.exp (u * X t ω) | ℋ t] ≤ᵐ[P] fun _ ↦ Real.exp (u * ν t))
    (hlam0 : 0 ≤ lam) (hlam_le : lam ≤ min ((1 - α t) / (2 * σ t ^ 2)) (1 / (2 * ν t)))
    (hV_int : Integrable (fun ω ↦ Real.exp (lam * ((1 + α t) / 2) * V t ω)) P) :
    Integrable (fun ω ↦ Real.exp (lam * V (t + 1) ω)) P ∧
      ∫ ω, Real.exp (lam * V (t + 1) ω) ∂P ≤
        Real.exp (lam * (ν t + κ t)) * ∫ ω, Real.exp (lam * ((1 + α t) / 2) * V t ω) ∂P := by
  have h1_meas : Measurable[ℋ t] (fun _ : Ω ↦ (1 : ℝ≥0∞)) := by
    let _ : MeasurableSpace Ω := ℋ t
    exact measurable_const
  have hlint := mgf_recursive_control_lintegral_weight (ℋ.le t) h1_meas hV_nn hV_meas
    hrec hα hσ hν hD hX hlam0 hlam_le
  simp only [one_mul] at hlint
  have hrhs_eq := ofReal_integral_eq_lintegral_ofReal hV_int
    (ae_of_all P fun _ ↦ (Real.exp_pos _).le)
  rw [← hrhs_eq] at hlint
  have hrhs_lt : ENNReal.ofReal (Real.exp (lam * (ν t + κ t))) *
      ENNReal.ofReal (∫ ω, Real.exp (lam * ((1 + α t) / 2) * V t ω) ∂P) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hint_succ : Integrable (fun ω ↦ Real.exp (lam * V (t + 1) ω)) P := by
    refine ⟨((hV_succ.const_mul lam).exp).aestronglyMeasurable, ?_⟩
    have hfin : (∫⁻ ω, ‖Real.exp (lam * V (t + 1) ω)‖ₑ ∂P) =
        ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * V (t + 1) ω)) ∂P :=
      lintegral_congr_ae (ae_of_all _ fun _ ↦ Real.eNorm_eq_ofReal (Real.exp_pos _).le)
    rw [HasFiniteIntegral, hfin]
    exact hlint.trans_lt hrhs_lt
  refine ⟨hint_succ, ?_⟩
  have hlhs_eq := ofReal_integral_eq_lintegral_ofReal hint_succ
    (ae_of_all P fun _ ↦ (Real.exp_pos _).le)
  rw [← hlhs_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hlint
  have hint_nn : 0 ≤ ∫ ω, Real.exp (lam * ((1 + α t) / 2) * V t ω) ∂P :=
    integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le),
    ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le hint_nn)] at hto

end RecursiveMGF

/-! ### High-Probability Constant-Step Distance Tracking -/

section HighProbTracking

private lemma nonempty_of_prob {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] : Nonempty Ω := by
  by_contra! h
  exact IsProbabilityMeasure.ne_zero P (Measure.eq_zero_of_isEmpty P)

private lemma condExp_exp_add_le_of_subexp {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Y₁ Y₂ : Ω → ℝ} {ν₁ ν₂ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (h₁ : ∀ s : ℝ, 0 ≤ s → s ≤ 1 / ν₁ →
      Integrable (fun ω ↦ Real.exp (s * Y₁ ω)) P ∧
        P[fun ω ↦ Real.exp (s * Y₁ ω) | m] ≤ᵐ[P] fun _ ↦ Real.exp (s * ν₁))
    (h₂ : ∀ s : ℝ, 0 ≤ s → s ≤ 1 / ν₂ →
      Integrable (fun ω ↦ Real.exp (s * Y₂ ω)) P ∧
        P[fun ω ↦ Real.exp (s * Y₂ ω) | m] ≤ᵐ[P] fun _ ↦ Real.exp (s * ν₂))
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1 / (ν₁ + ν₂)) :
    Integrable (fun ω ↦ Real.exp (lam * (Y₁ ω + Y₂ ω))) P ∧
      P[fun ω ↦ Real.exp (lam * (Y₁ ω + Y₂ ω)) | m] ≤ᵐ[P]
        fun _ ↦ Real.exp (lam * (ν₁ + ν₂)) := by
  set ν := ν₁ + ν₂
  have hν : 0 < ν := add_pos hν₁ hν₂
  set θ₁ := ν₁ / ν
  set θ₂ := ν₂ / ν
  have hθ₁ : 0 < θ₁ := div_pos hν₁ hν
  have hθ₂ : 0 < θ₂ := div_pos hν₂ hν
  have hθ_sum : θ₁ + θ₂ = 1 := by simp only [θ₁, θ₂]; rw [← add_div, div_self hν.ne']
  set s₁ := lam * ν / ν₁
  set s₂ := lam * ν / ν₂
  have hlamν : lam * ν ≤ 1 := (le_div_iff₀ hν).1 hlam1
  have hp₁ := h₁ s₁ (by positivity) (div_le_div_of_nonneg_right hlamν hν₁.le)
  have hp₂ := h₂ s₂ (by positivity) (div_le_div_of_nonneg_right hlamν hν₂.le)
  have hY₁_ae : AEMeasurable Y₁ P :=
    aemeasurable_of_integrable_exp_mul (one_div_pos.2 hν₁).ne'
      (h₁ (1 / ν₁) (by positivity) le_rfl).1
  have hY₂_ae : AEMeasurable Y₂ P :=
    aemeasurable_of_integrable_exp_mul (one_div_pos.2 hν₂).ne'
      (h₂ (1 / ν₂) (by positivity) le_rfl).1
  have hpt : ∀ ω, Real.exp (lam * (Y₁ ω + Y₂ ω)) ≤
      θ₁ * Real.exp (s₁ * Y₁ ω) + θ₂ * Real.exp (s₂ * Y₂ ω) := fun ω ↦ by
    have hcomb : θ₁ • (s₁ * Y₁ ω) + θ₂ • (s₂ * Y₂ ω) = lam * (Y₁ ω + Y₂ ω) := by
      simp only [θ₁, θ₂, s₁, s₂, smul_eq_mul]
      field_simp [hν.ne', hν₁.ne', hν₂.ne']
    have hconv := convexOn_exp.2 (mem_univ (s₁ * Y₁ ω)) (mem_univ (s₂ * Y₂ ω))
      hθ₁.le hθ₂.le hθ_sum
    rw [hcomb] at hconv
    simpa only [smul_eq_mul] using hconv
  let dom₁ : Ω → ℝ := fun ω ↦ θ₁ * Real.exp (s₁ * Y₁ ω)
  let dom₂ : Ω → ℝ := fun ω ↦ θ₂ * Real.exp (s₂ * Y₂ ω)
  have hdom_int : Integrable (dom₁ + dom₂) P := (hp₁.1.const_mul θ₁).add (hp₂.1.const_mul θ₂)
  have hint : Integrable (fun ω ↦ Real.exp (lam * (Y₁ ω + Y₂ ω))) P := by
    refine hdom_int.mono' ((((hY₁_ae.add hY₂_ae).const_mul lam).exp).aestronglyMeasurable)
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hpt ω
  refine ⟨hint, ?_⟩
  have hmono := condExp_mono hint hdom_int (ae_of_all P hpt) (m := m)
  have hadd := condExp_add (hp₁.1.const_mul θ₁) (hp₂.1.const_mul θ₂) m
  have hsm₁ := condExp_smul θ₁ (fun ω ↦ Real.exp (s₁ * Y₁ ω)) m (μ := P)
  have hsm₂ := condExp_smul θ₂ (fun ω ↦ Real.exp (s₂ * Y₂ ω)) m (μ := P)
  have hs₁ν : s₁ * ν₁ = lam * ν := div_mul_cancel₀ _ hν₁.ne'
  have hs₂ν : s₂ * ν₂ = lam * ν := div_mul_cancel₀ _ hν₂.ne'
  filter_upwards [hmono, hadd, hsm₁, hsm₂, hp₁.2, hp₂.2] with ω hmω haω hs1ω hs2ω hp1ω hp2ω
  have hstep1 : P[dom₁ + dom₂ | m] ω =
      θ₁ * P[fun ω' ↦ Real.exp (s₁ * Y₁ ω') | m] ω +
        θ₂ * P[fun ω' ↦ Real.exp (s₂ * Y₂ ω') | m] ω := by
    rw [haω, Pi.add_apply]
    change P[θ₁ • fun ω' ↦ Real.exp (s₁ * Y₁ ω') | m] ω +
        P[θ₂ • fun ω' ↦ Real.exp (s₂ * Y₂ ω') | m] ω = _
    rw [hs1ω, hs2ω]; rfl
  have hle1 : θ₁ * P[fun ω' ↦ Real.exp (s₁ * Y₁ ω') | m] ω ≤ θ₁ * Real.exp (lam * ν) := by
    rw [← hs₁ν]; exact mul_le_mul_of_nonneg_left hp1ω hθ₁.le
  have hle2 : θ₂ * P[fun ω' ↦ Real.exp (s₂ * Y₂ ω') | m] ω ≤ θ₂ * Real.exp (lam * ν) := by
    rw [← hs₂ν]; exact mul_le_mul_of_nonneg_left hp2ω hθ₂.le
  calc P[fun ω' ↦ Real.exp (lam * (Y₁ ω' + Y₂ ω')) | m] ω
      ≤ P[dom₁ + dom₂ | m] ω := hmω
    _ = θ₁ * P[fun ω' ↦ Real.exp (s₁ * Y₁ ω') | m] ω +
          θ₂ * P[fun ω' ↦ Real.exp (s₂ * Y₂ ω') | m] ω := hstep1
    _ ≤ (θ₁ + θ₂) * Real.exp (lam * ν) := by linarith
    _ = Real.exp (lam * ν) := by rw [hθ_sum, one_mul]

private lemma sum_geom_le_inv_one_sub {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (m : ℕ) :
    ∑ j ∈ Finset.range m, ρ ^ (m - 1 - j) ≤ 1 / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ1
  rw [le_div_iff₀ h1ρ]
  have hid : ∀ k : ℕ, (∑ j ∈ Finset.range k, ρ ^ (k - 1 - j)) * (1 - ρ) = 1 - ρ ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : ∑ j ∈ Finset.range (k + 1), ρ ^ (k + 1 - 1 - j) =
          ρ * (∑ j ∈ Finset.range k, ρ ^ (k - 1 - j)) + 1 := by
        rw [Finset.sum_range_succ, Finset.mul_sum, show k + 1 - 1 - k = 0 by omega, pow_zero]
        refine congrArg (· + 1) (Finset.sum_congr rfl fun j hj ↦ ?_)
        have hjk : j < k := Finset.mem_range.1 hj
        rw [show k + 1 - 1 - j = (k - 1 - j) + 1 by omega, pow_succ']
      rw [hsplit]
      calc (ρ * ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) + 1) * (1 - ρ)
          = ρ * ((∑ j ∈ Finset.range k, ρ ^ (k - 1 - j)) * (1 - ρ)) + (1 - ρ) := by ring
        _ = ρ * (1 - ρ ^ k) + (1 - ρ) := by rw [ih]
        _ = 1 - ρ ^ (k + 1) := by rw [pow_succ']; ring
  rw [hid m]
  linarith [pow_nonneg hρ0 m]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Shifted high-probability distance tracking bound over an interval `[t₀, t₀ + m)` where `η`
equals a constant `η₀ ∈ (0, 1 / (2 * L)]`, allowing arbitrary `ℱ t₀`-measurable initial states
`x t₀` and `xBar t₀` (without requiring `ℱ 0 = ⊥`) and establishing explicit constant `c = 6`. -/
theorem high_prob_dist_tracking_precise_shift {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ η₀ : ℝ} {f : Ω → ℕ → H → H → ℝ}
    {gradf : Ω → ℕ → H → H → H} {r : ℕ → H → EReal} {η : ℕ → ℝ}
    {x g xBar z : ℕ → Ω → H} {t₀ m : ℕ} {δ : ℝ}
    (hf : ∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y))
    (hr : ∀ t, InGamma0 (r t)) (hγ0 : 0 ≤ γ) (hγμ : γ < μ)
    (hγ : ∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ t ω, xBar t ω = eqPoint (f ω t) (r t))
    (hrun : ∀ ω, IsPSGRun r η (fun t ↦ g t ω) (fun t ↦ x t ω))
    (hx_meas : ∀ t, StronglyMeasurable[ℱ t] (x t))
    (hxBar_meas : ∀ t, StronglyMeasurable[ℱ t] (xBar t))
    (hz_mds : IsMartingaleDifference z ℱ P)
    (hz_eq : ∀ t ω, z t ω = gradf ω t (x t ω) (x t ω) - g t ω)
    (hsubg : HasSubgaussianDriftNoise P ℱ xBar z ΔBar σ)
    (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ 1 / (2 * L))
    (hη_eq : ∀ s < m, η (t₀ + s) = η₀)
    (hδ : δ ∈ Set.Ioo 0 1) :
    let μBar := μ - γ
    1 - δ ≤ P.real {ω | ‖x (t₀ + m) ω - xBar (t₀ + m) ω‖ ^ 2 ≤
      (1 - μBar * η₀ / 2) ^ m * ‖x t₀ ω - xBar t₀ ω‖ ^ 2 +
        (8 * η₀ * (6 * σ) ^ 2 / μBar + 4 * (ΔBar / (μBar * η₀)) ^ 2) *
          Real.log (Real.exp 1 / δ)} := by
  intro μBar
  have hμBar_pos : 0 < μBar := sub_pos.2 hγμ
  have hΔ_pos : 0 < ΔBar := hsubg.1
  have hσ_pos : 0 < σ := hsubg.2.1
  have hδ_pos : 0 < δ := hδ.1
  have hδ_lt1 : δ < 1 := hδ.2
  have hexp1_gt : 1 < Real.exp 1 / δ :=
    (one_lt_div hδ_pos).2 (hδ_lt1.trans (by linarith [Real.add_one_le_exp (1 : ℝ)]))
  have hlog_pos : 0 < Real.log (Real.exp 1 / δ) := Real.log_pos hexp1_gt
  set ν_tot : ℝ := 8 * η₀ * (6 * σ) ^ 2 / μBar + 4 * (ΔBar / (μBar * η₀)) ^ 2
  have hν_tot_pos : 0 < ν_tot := by positivity
  by_cases hsub : Subsingleton H
  · have huniv : {ω | ‖x (t₀ + m) ω - xBar (t₀ + m) ω‖ ^ 2 ≤
        (1 - μBar * η₀ / 2) ^ m * ‖x t₀ ω - xBar t₀ ω‖ ^ 2 +
          ν_tot * Real.log (Real.exp 1 / δ)} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true,
        Subsingleton.elim (x (t₀ + m) ω) (xBar (t₀ + m) ω),
        Subsingleton.elim (x t₀ ω) (xBar t₀ ω), sub_self, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
      exact (mul_pos hν_tot_pos hlog_pos).le
    rw [huniv, probReal_univ]; linarith
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.1 hsub
    obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_prob P
    have hμL : μ ≤ L := (hf ω₀ 0 0).mu_le_L
    have hL_pos : 0 < L := (hf ω₀ 0 0).pos_L
    have hLη : L * η₀ ≤ 1 / 2 := by
      have hm := mul_le_mul_of_nonneg_left hη₀_le hL_pos.le
      linarith [show L * (1 / (2 * L)) = 1 / 2 by field_simp [hL_pos.ne']]
    have hμBar_le : μBar ≤ L := by simp only [μBar]; linarith
    have hμBar_η : μBar * η₀ ≤ 1 / 2 := by nlinarith
    set ρ : ℝ := 1 - μBar * η₀ / 2
    have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
    have hρ_lt1 : ρ < 1 := by dsimp only [ρ]; linarith [mul_pos hμBar_pos hη₀_pos]
    set σ_step : ℝ := 2 * η₀ * (6 * σ)
    set ν_step : ℝ := 2 * η₀ ^ 2 * (6 * σ ^ 2) + 2 * ΔBar ^ 2 / (μBar * η₀)
    have hσ_step_pos : 0 < σ_step := by positivity
    have hν_step_pos : 0 < ν_step := by positivity
    set lam : ℝ := 1 / ν_tot
    have hlam_pos : 0 < lam := one_div_pos.2 hν_tot_pos
    have hlam_bound : lam ≤ min ((1 - (1 - μBar * η₀)) / (2 * σ_step ^ 2)) (1 / (2 * ν_step)) := by
      refine le_min ?_ ?_
      · have h1 : (1 - (1 - μBar * η₀)) / (2 * σ_step ^ 2) =
            μBar / (8 * η₀ * (6 * σ) ^ 2) := by
          dsimp only [σ_step]; field_simp [hη₀_pos.ne', hσ_pos.ne']; ring
        rw [h1, show lam = 1 / ν_tot from rfl]
        have hle_ν : 8 * η₀ * (6 * σ) ^ 2 / μBar ≤ ν_tot := by
          dsimp only [ν_tot]; exact le_add_of_nonneg_right (by positivity)
        have hdiv := one_div_le_one_div_of_le
          (by positivity : 0 < 8 * η₀ * (6 * σ) ^ 2 / μBar) hle_ν
        rwa [one_div_div] at hdiv
      · dsimp only [lam]
        refine one_div_le_one_div_of_le (mul_pos two_pos hν_step_pos) ?_
        have hfac : 2 * ν_step =
            (μBar * η₀) * (4 * η₀ * 6 * σ ^ 2 / μBar + 4 * (ΔBar / (μBar * η₀)) ^ 2) := by
          dsimp only [ν_step]; field_simp [hμBar_pos.ne', hη₀_pos.ne']; ring
        have hinner_nn : 0 ≤ 4 * η₀ * 6 * σ ^ 2 / μBar + 4 * (ΔBar / (μBar * η₀)) ^ 2 := by
          positivity
        have hinner_le : 4 * η₀ * 6 * σ ^ 2 / μBar + 4 * (ΔBar / (μBar * η₀)) ^ 2 ≤ ν_tot := by
          dsimp only [ν_tot]
          have hnum : 4 * η₀ * 6 * σ ^ 2 ≤ 8 * η₀ * (6 * σ) ^ 2 := by nlinarith [sq_nonneg σ]
          exact add_le_add_left (div_le_div_of_nonneg_right hnum hμBar_pos.le) _
        calc 2 * ν_step
            ≤ 1 * (4 * η₀ * 6 * σ ^ 2 / μBar + 4 * (ΔBar / (μBar * η₀)) ^ 2) := by
              rw [hfac]; exact mul_le_mul_of_nonneg_right (by linarith) hinner_nn
          _ ≤ ν_tot := by rw [one_mul]; exact hinner_le
    let V : ℕ → Ω → ℝ := fun k ω ↦ ‖x (t₀ + k) ω - xBar (t₀ + k) ω‖ ^ 2
    have hV_meas : ∀ k, Measurable[ℱ (t₀ + k)] (V k) := fun k ↦ by
      let _ : MeasurableSpace Ω := ℱ (t₀ + k)
      exact (((hx_meas (t₀ + k)).sub (hxBar_meas (t₀ + k))).norm.measurable).pow_const 2
    let W₀ : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (-lam * ρ ^ m * V 0 ω))
    have hW₀_meas_0 : Measurable[ℱ t₀] W₀ := by
      let _ : MeasurableSpace Ω := ℱ t₀
      have hV0 : Measurable[ℱ t₀] (V 0) := by simpa only [Nat.add_zero] using hV_meas 0
      exact ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul hV0))
    have hz_sm : ∀ t, StronglyMeasurable (z t) := fun t ↦
      (hz_mds.stronglyMeasurable_succ t).mono (ℱ.le (t + 1))
    have hz_tail : ∀ t, ProbabilityTheory.HasCondSubWeibullTail (ℱ t) (fun ω ↦ ‖z t ω‖) P 2
        (σ / Real.sqrt 2) 2 := fun t ↦
      hasCondSubWeibullTail_norm_of_condExp_indicator_le (ℱ.le t) (hz_sm t).norm.measurable
        hσ_pos (hsubg.2.2.2 t)
    have hind : ∀ k ≤ m,
        ∫⁻ ω, W₀ ω * ENNReal.ofReal (Real.exp (lam * ρ ^ (m - k) * V k ω)) ∂P ≤
          ENNReal.ofReal
            (Real.exp (lam * ν_step * ∑ j ∈ Finset.range k, ρ ^ (m - 1 - j))) := by
      intro k
      induction k with
      | zero =>
        intro _
        have h1 : ∀ ω, W₀ ω * ENNReal.ofReal (Real.exp (lam * ρ ^ m * V 0 ω)) = 1 := fun ω ↦ by
          simp only [W₀, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          rw [show -lam * ρ ^ m * V 0 ω + lam * ρ ^ m * V 0 ω = 0 by ring, Real.exp_zero,
            ENNReal.ofReal_one]
        simp_rw [Nat.sub_zero, h1]
        simp
      | succ k ih =>
        intro hk
        have hk_lt : k < m := Nat.lt_of_succ_le hk
        set tk := t₀ + k
        have hηk : η tk = η₀ := hη_eq k hk_lt
        set lam_k := lam * ρ ^ (m - (k + 1))
        have hlam_k_nn : 0 ≤ lam_k := by positivity
        have hlam_k_le :
            lam_k ≤ min ((1 - (1 - μBar * η₀)) / (2 * σ_step ^ 2)) (1 / (2 * ν_step)) :=
          (mul_le_of_le_one_right hlam_pos.le (pow_le_one₀ hρ_pos.le hρ_lt1.le)).trans hlam_bound
        let Dk : Ω → ℝ := fun ω ↦ 2 * η₀ * ⟪z tk ω, unitDir (x tk ω - xBar tk ω)⟫_ℝ
        let Xk : Ω → ℝ := fun ω ↦
          2 * η₀ ^ 2 * ‖z tk ω‖ ^ 2 + (2 / (μBar * η₀)) * ‖xBar tk ω - xBar (tk + 1) ω‖ ^ 2
        have hrec_k : ∀ ω, V (k + 1) ω ≤
            (1 - μBar * η₀) * V k ω + Dk ω * Real.sqrt (V k ω) + Xk ω + 0 := fun ω ↦ by
          have hon := dist_recursion_unit_dir (xBar := fun s ↦ xBar s ω) (z := fun s ↦ z s ω)
            (hrun ω) (hf ω tk) (hr tk) hγ0 hγμ (hγ ω tk) (hxBar tk ω) (by rwa [hηk])
            (hz_eq tk ω)
          dsimp only at hon
          rw [hηk] at hon
          have hrt : Real.sqrt (V k ω) = ‖x tk ω - xBar tk ω‖ := Real.sqrt_sq (norm_nonneg _)
          have hVk1 : V (k + 1) ω = ‖x (tk + 1) ω - xBar (tk + 1) ω‖ ^ 2 := by
            dsimp only [V, tk]; rw [Nat.add_assoc]
          rw [hVk1, hrt]
          dsimp only [V, Dk, Xk, tk, μBar] at hon ⊢
          linarith
        have hu_sm : StronglyMeasurable[ℱ tk] (fun ω ↦ unitDir (x tk ω - xBar tk ω)) :=
          stronglyMeasurable_unitDir ((hx_meas tk).sub (hxBar_meas tk))
        have hDk : ∀ u : ℝ, 0 ≤ u →
            Integrable (fun ω ↦ Real.exp (u * Dk ω)) P ∧
              P[fun ω ↦ Real.exp (u * Dk ω) | ℱ tk] ≤ᵐ[P]
                fun _ ↦ Real.exp (u ^ 2 * σ_step ^ 2 / 2) := fun u _ ↦ by
          have heq : (fun ω ↦ Real.exp (u * Dk ω)) =
              fun ω ↦ Real.exp ((2 * η₀ * u) * ⟪z tk ω, unitDir (x tk ω - xBar tk ω)⟫_ℝ) := by
            ext ω; dsimp only [Dk]; congr 1; ring
          have hrhs : (2 * η₀ * u) ^ 2 * (6 * σ) ^ 2 / 2 = u ^ 2 * σ_step ^ 2 / 2 := by
            dsimp only [σ_step]; ring
          rw [heq, ← hrhs]
          exact ⟨integrable_exp_mul_inner (ℱ.le tk) (hz_sm tk) (hz_mds.condExp_ae_eq_zero tk)
              (hz_tail tk) (2 * η₀ * u) hu_sm (fun _ ↦ norm_unitDir_le_one _),
            condExp_exp_mul_inner_le (ℱ.le tk) (hz_sm tk) (hz_mds.condExp_ae_eq_zero tk)
              (hz_tail tk) (2 * η₀ * u) hu_sm (fun _ ↦ norm_unitDir_le_one _)⟩
        have hXk : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / ν_step →
            Integrable (fun ω ↦ Real.exp (u * Xk ω)) P ∧
              P[fun ω ↦ Real.exp (u * Xk ω) | ℱ tk] ≤ᵐ[P] fun _ ↦ Real.exp (u * ν_step) := by
          intro u hu0 hu1
          set ν₁ := 2 * η₀ ^ 2 * (6 * σ ^ 2)
          set ν₂ := 2 * ΔBar ^ 2 / (μBar * η₀)
          have hν₁ : 0 < ν₁ := by positivity
          have hν₂ : 0 < ν₂ := by positivity
          refine condExp_exp_add_le_of_subexp (Y₁ := fun ω ↦ 2 * η₀ ^ 2 * ‖z tk ω‖ ^ 2)
            (Y₂ := fun ω ↦ (2 / (μBar * η₀)) * ‖xBar tk ω - xBar (tk + 1) ω‖ ^ 2)
            hν₁ hν₂ ?_ ?_ hu0 hu1
          · intro s hs0 hs1
            have hs_sc : 2 * η₀ ^ 2 * s ≤ (6 * σ ^ 2)⁻¹ := by
              have hm := (le_div_iff₀ hν₁).1 hs1
              rw [inv_eq_one_div, le_div_iff₀ (by positivity : 0 < 6 * σ ^ 2)]
              linarith [show (2 * η₀ ^ 2 * s) * (6 * σ ^ 2) = s * ν₁ by dsimp only [ν₁]; ring]
            have heq : (fun ω ↦ Real.exp (s * (2 * η₀ ^ 2 * ‖z tk ω‖ ^ 2))) =
                fun ω ↦ Real.exp ((2 * η₀ ^ 2 * s) * ‖z tk ω‖ ^ 2) := by ext ω; congr 1; ring
            have hrhs : (2 * η₀ ^ 2 * s) * (6 * σ ^ 2) = s * ν₁ := by dsimp only [ν₁]; ring
            rw [heq, ← hrhs]
            exact ⟨integrable_exp_norm_sq (ℱ.le tk) (hz_sm tk).norm.aemeasurable (hz_tail tk)
                (by positivity) hs_sc,
              condExp_exp_norm_sq_le (ℱ.le tk) (hz_sm tk).norm.aemeasurable (hz_tail tk)
                (by positivity) hs_sc⟩
          · intro s hs0 hs1
            set s' := s * (2 / (μBar * η₀))
            have hs'0 : 0 ≤ s' := by positivity
            have hs'1 : s' ≤ (ΔBar ^ 2)⁻¹ := by
              have hm := (le_div_iff₀ hν₂).1 hs1
              rw [inv_eq_one_div, le_div_iff₀ (by positivity : 0 < ΔBar ^ 2)]
              linarith [show s' * ΔBar ^ 2 = s * ν₂ by
                dsimp only [s', ν₂]; field_simp [hμBar_pos.ne', hη₀_pos.ne']]
            have heq : (fun ω ↦ Real.exp (s * ((2 / (μBar * η₀)) *
                ‖xBar tk ω - xBar (tk + 1) ω‖ ^ 2))) =
                fun ω ↦ Real.exp (s' * ‖xBar tk ω - xBar (tk + 1) ω‖ ^ 2) := by
              ext ω; dsimp only [s']; congr 1; ring
            have hrhs : s' * ΔBar ^ 2 = s * ν₂ := by
              dsimp only [s', ν₂]; field_simp [hμBar_pos.ne', hη₀_pos.ne']
            rw [heq, ← hrhs]
            exact hsubg.2.2.1 tk s' hs'0 hs'1
        have hW₀_tk : Measurable[ℱ tk] W₀ :=
          hW₀_meas_0.mono (ℱ.mono (Nat.le_add_right t₀ k)) le_rfl
        have hstep := mgf_recursive_control_lintegral_weight (ℱ.le tk) hW₀_tk
          (fun _ ↦ sq_nonneg _) (hV_meas k) hrec_k
          (by linarith [mul_pos hμBar_pos hη₀_pos]) hσ_step_pos hν_step_pos hDk hXk
          hlam_k_nn hlam_k_le
        have hexp_shift : lam_k * ((1 + (1 - μBar * η₀)) / 2) = lam * ρ ^ (m - k) := by
          have h1 : (1 + (1 - μBar * η₀)) / 2 = ρ := by dsimp only [ρ]; ring
          rw [h1, show m - k = (m - (k + 1)) + 1 by omega, pow_succ]
          dsimp only [lam_k]; ring
        rw [add_zero, hexp_shift] at hstep
        refine hstep.trans ((mul_le_mul_of_nonneg_left (ih hk_lt.le) zero_le).trans_eq ?_)
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        rw [Finset.sum_range_succ, mul_add, add_comm]
        dsimp only [lam_k]
        rw [show m - (k + 1) = m - 1 - k by omega]; ring
    have hm_mgf := hind m le_rfl
    simp only [Nat.sub_self, pow_zero, mul_one] at hm_mgf
    have hsum_bd : lam * ν_step * (∑ j ∈ Finset.range m, ρ ^ (m - 1 - j)) ≤ 1 := by
      have hgeom := sum_geom_le_inv_one_sub hρ_pos.le hρ_lt1 m
      have h1ρ : 1 / (1 - ρ) = 2 / (μBar * η₀) := by
        dsimp only [ρ]; field_simp [hμBar_pos.ne', hη₀_pos.ne']; ring
      rw [h1ρ] at hgeom
      have hprod_le : ν_step * (∑ j ∈ Finset.range m, ρ ^ (m - 1 - j)) ≤
          ν_step * (2 / (μBar * η₀)) :=
        mul_le_mul_of_nonneg_left hgeom hν_step_pos.le
      have hν_prod : ν_step * (2 / (μBar * η₀)) ≤ ν_tot := by
        have hId : ν_step * (2 / (μBar * η₀)) =
            4 * η₀ * 6 * σ ^ 2 / μBar + 4 * (ΔBar / (μBar * η₀)) ^ 2 := by
          dsimp only [ν_step]; field_simp [hμBar_pos.ne', hη₀_pos.ne']; ring
        rw [hId]
        dsimp only [ν_tot]
        have hnum : 4 * η₀ * 6 * σ ^ 2 ≤ 8 * η₀ * (6 * σ) ^ 2 := by nlinarith [sq_nonneg σ]
        exact add_le_add_left (div_le_div_of_nonneg_right hnum hμBar_pos.le) _
      dsimp only [lam]
      rw [mul_assoc, one_div_mul_eq_div, div_le_one hν_tot_pos]
      exact hprod_le.trans hν_prod
    have hmgf_e : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * (V m ω - ρ ^ m * V 0 ω))) ∂P ≤
        ENNReal.ofReal (Real.exp 1) := by
      have hcongr : ∀ ω, ENNReal.ofReal (Real.exp (lam * (V m ω - ρ ^ m * V 0 ω))) =
          W₀ ω * ENNReal.ofReal (Real.exp (lam * V m ω)) := fun ω ↦ by
        simp only [W₀, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring
      simp_rw [hcongr]
      exact hm_mgf.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hsum_bd))
    set B : ℝ := ν_tot * Real.log (Real.exp 1 / δ)
    set E : Set Ω := {ω | V m ω ≤ ρ ^ m * V 0 ω + B}
    have hVm_mΩ : Measurable (V m) := (hV_meas m).mono (ℱ.le (t₀ + m)) le_rfl
    have hV0_mΩ : Measurable (V 0) := (hV_meas 0).mono (ℱ.le (t₀ + 0)) le_rfl
    have hE_meas : MeasurableSet E :=
      measurableSet_le hVm_mΩ ((measurable_const.mul hV0_mΩ).add measurable_const)
    have hEc_le : ENNReal.ofReal (Real.exp 1 / δ) * P Eᶜ ≤ ENNReal.ofReal (Real.exp 1) := by
      rw [← setLIntegral_const Eᶜ]
      refine (setLIntegral_mono' hE_meas.compl fun ω hω ↦ ?_).trans
        ((lintegral_mono' Measure.restrict_le_self le_rfl).trans hmgf_e)
      have hgt : ρ ^ m * V 0 ω + B < V m ω := not_le.1 hω
      have hlamB : lam * B = Real.log (Real.exp 1 / δ) := by
        dsimp only [lam, B]; field_simp [hν_tot_pos.ne']
      have hexp_eq : Real.exp (lam * B) = Real.exp 1 / δ := by
        rw [hlamB, Real.exp_log (div_pos (Real.exp_pos 1) hδ_pos)]
      rw [← hexp_eq]
      exact ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hlam_pos.le))
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hEc_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_pos (Real.exp_pos 1) hδ_pos).le,
      ENNReal.toReal_ofReal (Real.exp_pos 1).le, ← measureReal_def] at hto
    have hP_Ec : P.real Eᶜ ≤ δ := by
      have hm := mul_le_mul_of_nonneg_left hto hδ_pos.le
      have h1 : δ * (Real.exp 1 / δ * P.real Eᶜ) = Real.exp 1 * P.real Eᶜ := by
        field_simp [hδ_pos.ne']
      rw [h1, mul_comm δ (Real.exp 1)] at hm
      exact le_of_mul_le_mul_left hm (Real.exp_pos 1)
    have hcompl := measureReal_compl (μ := P) hE_meas
    rw [probReal_univ] at hcompl
    change 1 - δ ≤ P.real E
    linarith

/-- Constant-step high-probability distance tracking with random `ℱ 0`-measurable initial states
`x 0` and `xBar 0` (without requiring `ℱ 0 = ⊥`) and explicit constant `c = 6`. -/
theorem high_prob_dist_tracking_precise_of_measurable_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ η : ℝ} {f : Ω → ℕ → H → H → ℝ}
    {gradf : Ω → ℕ → H → H → H} {r : ℕ → H → EReal}
    {x g xBar z : ℕ → Ω → H}
    (hf : ∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y))
    (hr : ∀ t, InGamma0 (r t)) (hγ0 : 0 ≤ γ) (hγμ : γ < μ)
    (hγ : ∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ t ω, xBar t ω = eqPoint (f ω t) (r t))
    (hrun : ∀ ω, IsPSGRun r (fun _ ↦ η) (fun t ↦ g t ω) (fun t ↦ x t ω))
    (hx_meas : ∀ t, StronglyMeasurable[ℱ t] (x t))
    (hxBar_meas : ∀ t, StronglyMeasurable[ℱ t] (xBar t))
    (hz_mds : IsMartingaleDifference z ℱ P)
    (hz_eq : ∀ t ω, z t ω = gradf ω t (x t ω) (x t ω) - g t ω)
    (hsubg : HasSubgaussianDriftNoise P ℱ xBar z ΔBar σ)
    (hη_le : η ≤ 1 / (2 * L)) (t : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    let μBar := μ - γ
    1 - δ ≤ P.real {ω | ‖x t ω - xBar t ω‖ ^ 2 ≤
      (1 - μBar * η / 2) ^ t * ‖x 0 ω - xBar 0 ω‖ ^ 2 +
        (8 * η * (6 * σ) ^ 2 / μBar + 4 * (ΔBar / (μBar * η)) ^ 2) *
          Real.log (Real.exp 1 / δ)} := by
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_prob P
  simpa only [Nat.zero_add] using
    high_prob_dist_tracking_precise_shift (t₀ := 0) (m := t) hf hr hγ0 hγμ hγ hxBar hrun
      hx_meas hxBar_meas hz_mds hz_eq hsubg ((hrun ω₀).pos_step 0) hη_le (fun _ _ ↦ rfl) hδ

/-- High-probability constant-step distance tracking under `IsStochasticFramework` and
`HasSubgaussianDriftNoise` with explicit Jin et al. constant `c = 6` and step size
`η ≤ 1 / (2 * L)`. -/
theorem high_prob_dist_tracking_precise_six {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ η : ℝ} {f : Ω → ℕ → H → H → ℝ}
    {gradf : Ω → ℕ → H → H → H} {r : ℕ → H → EReal}
    {x g xBar z : ℕ → Ω → H}
    (hf : ∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y))
    (hr : ∀ t, InGamma0 (r t)) (hγ0 : 0 ≤ γ) (hγμ : γ < μ)
    (hγ : ∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ t ω, xBar t ω = eqPoint (f ω t) (r t))
    (hrun : ∀ ω, IsPSGRun r (fun _ ↦ η) (fun t ↦ g t ω) (fun t ↦ x t ω))
    (hsf : IsStochasticFramework P ℱ x xBar z)
    (hz_eq : ∀ t ω, z t ω = gradf ω t (x t ω) (x t ω) - g t ω)
    (hsubg : HasSubgaussianDriftNoise P ℱ xBar z ΔBar σ)
    (hη_le : η ≤ 1 / (2 * L)) (t : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    let μBar := μ - γ
    1 - δ ≤ P.real {ω | ‖x t ω - xBar t ω‖ ^ 2 ≤
      (1 - μBar * η / 2) ^ t * ‖x 0 ω - xBar 0 ω‖ ^ 2 +
        (8 * η * (6 * σ) ^ 2 / μBar + 4 * (ΔBar / (μBar * η)) ^ 2) *
          Real.log (Real.exp 1 / δ)} :=
  high_prob_dist_tracking_precise_of_measurable_zero hf hr hγ0 hγμ hγ hxBar hrun
    hsf.stronglyMeasurable_x hsf.stronglyMeasurable_xBar hsf.isMartingaleDifference
    hz_eq hsubg hη_le t hδ

/-- Shifted consolidated high-probability distance tracking bound with explicit constant `288`
over an interval `[t₀, t₀ + m)` where `η` equals `η₀ ∈ (0, 1 / (2 * L)]`, allowing arbitrary
`ℱ t₀`-measurable initial states `x t₀` and `xBar t₀`. -/
theorem high_prob_dist_tracking_shift {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ η₀ : ℝ} {f : Ω → ℕ → H → H → ℝ}
    {gradf : Ω → ℕ → H → H → H} {r : ℕ → H → EReal} {η : ℕ → ℝ}
    {x g xBar z : ℕ → Ω → H} {t₀ m : ℕ} {δ : ℝ}
    (hf : ∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y))
    (hr : ∀ t, InGamma0 (r t)) (hγ0 : 0 ≤ γ) (hγμ : γ < μ)
    (hγ : ∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ t ω, xBar t ω = eqPoint (f ω t) (r t))
    (hrun : ∀ ω, IsPSGRun r η (fun t ↦ g t ω) (fun t ↦ x t ω))
    (hx_meas : ∀ t, StronglyMeasurable[ℱ t] (x t))
    (hxBar_meas : ∀ t, StronglyMeasurable[ℱ t] (xBar t))
    (hz_mds : IsMartingaleDifference z ℱ P)
    (hz_eq : ∀ t ω, z t ω = gradf ω t (x t ω) (x t ω) - g t ω)
    (hsubg : HasSubgaussianDriftNoise P ℱ xBar z ΔBar σ)
    (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ 1 / (2 * L))
    (hη_eq : ∀ s < m, η (t₀ + s) = η₀)
    (hδ : δ ∈ Set.Ioo 0 1) :
    let μBar := μ - γ
    1 - δ ≤ P.real {ω | ‖x (t₀ + m) ω - xBar (t₀ + m) ω‖ ^ 2 ≤
      (1 - μBar * η₀ / 2) ^ m * ‖x t₀ ω - xBar t₀ ω‖ ^ 2 +
        288 * (η₀ * σ ^ 2 / μBar + (ΔBar / (μBar * η₀)) ^ 2) *
          Real.log (Real.exp 1 / δ)} := by
  intro μBar
  have hbase := high_prob_dist_tracking_precise_shift hf hr hγ0 hγμ hγ hxBar hrun
    hx_meas hxBar_meas hz_mds hz_eq hsubg hη₀_pos hη₀_le hη_eq hδ
  dsimp only at hbase
  refine hbase.trans (measureReal_mono fun ω hω ↦ ?_)
  change _ ≤ _ at hω ⊢
  have hexp1_gt : 1 < Real.exp 1 / δ :=
    (one_lt_div hδ.1).2 (hδ.2.trans (by linarith [Real.add_one_le_exp (1 : ℝ)]))
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 / δ) := (Real.log_pos hexp1_gt).le
  have hcoef : 8 * η₀ * (6 * σ) ^ 2 / μBar + 4 * (ΔBar / (μBar * η₀)) ^ 2 ≤
      288 * (η₀ * σ ^ 2 / μBar + (ΔBar / (μBar * η₀)) ^ 2) := by
    have h1 : 8 * η₀ * (6 * σ) ^ 2 / μBar = 288 * (η₀ * σ ^ 2 / μBar) := by ring
    linarith [sq_nonneg (ΔBar / (μBar * η₀))]
  exact hω.trans (add_le_add_right (mul_le_mul_of_nonneg_right hcoef hlog_nn) _)

/-- Consolidated constant-step high-probability distance tracking bound with explicit constant
`288` for `ℱ 0`-measurable random initial states (without requiring `ℱ 0 = ⊥`). -/
theorem high_prob_dist_tracking_of_measurable_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ η : ℝ} {f : Ω → ℕ → H → H → ℝ}
    {gradf : Ω → ℕ → H → H → H} {r : ℕ → H → EReal}
    {x g xBar z : ℕ → Ω → H}
    (hf : ∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y))
    (hr : ∀ t, InGamma0 (r t)) (hγ0 : 0 ≤ γ) (hγμ : γ < μ)
    (hγ : ∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ t ω, xBar t ω = eqPoint (f ω t) (r t))
    (hrun : ∀ ω, IsPSGRun r (fun _ ↦ η) (fun t ↦ g t ω) (fun t ↦ x t ω))
    (hx_meas : ∀ t, StronglyMeasurable[ℱ t] (x t))
    (hxBar_meas : ∀ t, StronglyMeasurable[ℱ t] (xBar t))
    (hz_mds : IsMartingaleDifference z ℱ P)
    (hz_eq : ∀ t ω, z t ω = gradf ω t (x t ω) (x t ω) - g t ω)
    (hsubg : HasSubgaussianDriftNoise P ℱ xBar z ΔBar σ)
    (hη_le : η ≤ 1 / (2 * L)) (t : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    let μBar := μ - γ
    1 - δ ≤ P.real {ω | ‖x t ω - xBar t ω‖ ^ 2 ≤
      (1 - μBar * η / 2) ^ t * ‖x 0 ω - xBar 0 ω‖ ^ 2 +
        288 * (η * σ ^ 2 / μBar + (ΔBar / (μBar * η)) ^ 2) *
          Real.log (Real.exp 1 / δ)} := by
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_prob P
  simpa only [Nat.zero_add] using
    high_prob_dist_tracking_shift (t₀ := 0) (m := t) hf hr hγ0 hγμ hγ hxBar hrun
      hx_meas hxBar_meas hz_mds hz_eq hsubg ((hrun ω₀).pos_step 0) hη_le (fun _ _ ↦ rfl) hδ

/-- Consolidated constant-step high-probability distance tracking under `IsStochasticFramework`
and `HasSubgaussianDriftNoise` with explicit absolute constant `288`. -/
theorem high_prob_dist_tracking_explicit {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ η : ℝ} {f : Ω → ℕ → H → H → ℝ}
    {gradf : Ω → ℕ → H → H → H} {r : ℕ → H → EReal}
    {x g xBar z : ℕ → Ω → H}
    (hf : ∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y))
    (hr : ∀ t, InGamma0 (r t)) (hγ0 : 0 ≤ γ) (hγμ : γ < μ)
    (hγ : ∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ t ω, xBar t ω = eqPoint (f ω t) (r t))
    (hrun : ∀ ω, IsPSGRun r (fun _ ↦ η) (fun t ↦ g t ω) (fun t ↦ x t ω))
    (hsf : IsStochasticFramework P ℱ x xBar z)
    (hz_eq : ∀ t ω, z t ω = gradf ω t (x t ω) (x t ω) - g t ω)
    (hsubg : HasSubgaussianDriftNoise P ℱ xBar z ΔBar σ)
    (hη_le : η ≤ 1 / (2 * L)) (t : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    let μBar := μ - γ
    1 - δ ≤ P.real {ω | ‖x t ω - xBar t ω‖ ^ 2 ≤
      (1 - μBar * η / 2) ^ t * ‖x 0 ω - xBar 0 ω‖ ^ 2 +
        288 * (η * σ ^ 2 / μBar + (ΔBar / (μBar * η)) ^ 2) *
          Real.log (Real.exp 1 / δ)} :=
  high_prob_dist_tracking_of_measurable_zero hf hr hγ0 hγμ hγ hxBar hrun
    hsf.stronglyMeasurable_x hsf.stronglyMeasurable_xBar hsf.isMartingaleDifference
    hz_eq hsubg hη_le t hδ

end HighProbTracking

section UniversalConstantForms

universe u v

/-- Universal absolute-constant high-probability distance tracking bound with separate noise and
drift coefficients: there exists an absolute constant `c ≥ 1` (`c = 6`) independent of all spaces,
distributions, and problem parameters such that for every constant-step trajectory with
`η ≤ 1 / (2 * L)`, `t : ℕ`, and `δ ∈ (0, 1)`, the squared tracking error is bounded by
`(1 - μBar * η / 2)^t * ‖x 0 - xBar 0‖^2 + (8 * η * (c * σ)^2 / μBar + 4 * (ΔBar / (μBar * η))^2)
* log (e / δ)` with probability at least `1 - δ`. -/
theorem high_prob_dist_tracking_precise :
    ∃ c : ℝ, 1 ≤ c ∧
      ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        {Ω : Type v} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ η : ℝ} {f : Ω → ℕ → H → H → ℝ}
        {gradf : Ω → ℕ → H → H → H} {r : ℕ → H → EReal}
        {x g xBar z : ℕ → Ω → H},
        (∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y)) →
        (∀ t, InGamma0 (r t)) → 0 ≤ γ → γ < μ →
        (∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖) →
        (∀ t ω, xBar t ω = eqPoint (f ω t) (r t)) →
        (∀ ω, IsPSGRun r (fun _ ↦ η) (fun t ↦ g t ω) (fun t ↦ x t ω)) →
        IsStochasticFramework P ℱ x xBar z →
        (∀ t ω, z t ω = gradf ω t (x t ω) (x t ω) - g t ω) →
        HasSubgaussianDriftNoise P ℱ xBar z ΔBar σ →
        η ≤ 1 / (2 * L) →
        ∀ (t : ℕ) {δ : ℝ}, δ ∈ Set.Ioo 0 1 →
          1 - δ ≤ P.real {ω | ‖x t ω - xBar t ω‖ ^ 2 ≤
            (1 - (μ - γ) * η / 2) ^ t * ‖x 0 ω - xBar 0 ω‖ ^ 2 +
              (8 * η * (c * σ) ^ 2 / (μ - γ) + 4 * (ΔBar / ((μ - γ) * η)) ^ 2) *
                Real.log (Real.exp 1 / δ)} := by
  refine ⟨6, by norm_num, ?_⟩
  intro H _ _ _ Ω mΩ P _ ℱ μ L γ ΔBar σ η f gradf r x g xBar z
    hf hr hγ0 hγμ hγ hxBar hrun hsf hz_eq hsubg hη_le t δ hδ
  exact high_prob_dist_tracking_precise_six hf hr hγ0 hγμ hγ hxBar hrun hsf hz_eq hsubg hη_le t hδ

/-- Universal absolute-constant high-probability distance tracking bound: there exists an absolute
constant `c > 0` (`c = 288`) independent of all spaces, distributions, and problem parameters such
that for every constant-step trajectory with `η ≤ 1 / (2 * L)`, `t : ℕ`, and `δ ∈ (0, 1)`,
`‖x t - xBar t‖^2 ≤ (1 - μBar * η / 2)^t * ‖x 0 - xBar 0‖^2 + c * (η * σ^2 / μBar +
(ΔBar / (μBar * η))^2) * log (e / δ)` holds with probability at least `1 - δ`. -/
theorem high_prob_dist_tracking :
    ∃ c : ℝ, 0 < c ∧
      ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        {Ω : Type v} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ η : ℝ} {f : Ω → ℕ → H → H → ℝ}
        {gradf : Ω → ℕ → H → H → H} {r : ℕ → H → EReal}
        {x g xBar z : ℕ → Ω → H},
        (∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y)) →
        (∀ t, InGamma0 (r t)) → 0 ≤ γ → γ < μ →
        (∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖) →
        (∀ t ω, xBar t ω = eqPoint (f ω t) (r t)) →
        (∀ ω, IsPSGRun r (fun _ ↦ η) (fun t ↦ g t ω) (fun t ↦ x t ω)) →
        IsStochasticFramework P ℱ x xBar z →
        (∀ t ω, z t ω = gradf ω t (x t ω) (x t ω) - g t ω) →
        HasSubgaussianDriftNoise P ℱ xBar z ΔBar σ →
        η ≤ 1 / (2 * L) →
        ∀ (t : ℕ) {δ : ℝ}, δ ∈ Set.Ioo 0 1 →
          1 - δ ≤ P.real {ω | ‖x t ω - xBar t ω‖ ^ 2 ≤
            (1 - (μ - γ) * η / 2) ^ t * ‖x 0 ω - xBar 0 ω‖ ^ 2 +
              c * (η * σ ^ 2 / (μ - γ) + (ΔBar / ((μ - γ) * η)) ^ 2) *
                Real.log (Real.exp 1 / δ)} := by
  refine ⟨288, by norm_num, ?_⟩
  intro H _ _ _ Ω mΩ P _ ℱ μ L γ ΔBar σ η f gradf r x g xBar z
    hf hr hγ0 hγμ hγ hxBar hrun hsf hz_eq hsubg hη_le t δ hδ
  exact high_prob_dist_tracking_explicit hf hr hγ0 hγμ hγ hxBar hrun hsf hz_eq hsubg hη_le t hδ

end UniversalConstantForms

end Papers.arxiv_2108_07356

end
