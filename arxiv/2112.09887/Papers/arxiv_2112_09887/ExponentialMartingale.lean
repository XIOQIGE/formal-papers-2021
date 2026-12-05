module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: González, M., Martín-Chávez, P., del
   Puerto, I, "Diffusion approximation of controlled branching processes using limit theorems
   for random step processes", arXiv:2112.09887, https://arxiv.org/abs/2112.09887, DOI:
   https://doi.org/10.1080/15326349.2022.2066131. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.SquaredBesselCIR.FellerLaplace
public import PaperLib.Probability.SkorokhodSpace.Convergence
public import Papers.arxiv_2112_09887.Tightness

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Feller Exponential Martingale Identification and Skorokhod Weak Convergence

This module establishes the discrete-to-continuous Feller exponential martingale limit
identification and full Skorokhod weak convergence of the rescaled critical controlled branching
process step processes $W_{n+1}$ (`ControlledBranchingProcess.rescaledStepProcess`) and
$\mathcal{M}_{n+1}$ (`IsCriticalCBP.martingaleStepProcess`) in $D([0, \infty), \mathbb{R})$
(`ProbabilityTheory.SkorokhodSpace ℝ`) from Section 3 of González, Martín-Chávez, and del Puerto
(`arXiv:2112.09887`, *Stochastic Models* 39(1), 2023, 232–248), under standard Lean axioms:

1. `IsCriticalCBP.tendsto_integral_fellerExpMartingale_diff`: discrete-to-continuous Feller
   exponential martingale limit via space-time telescoping, backward Kolmogorov PDE, Taylor
   remainder estimates, and Ispány–Pap conditions (i)–(iii).
2. `IsCriticalCBP.fellerExpIdentity_of_tendsto_rescaledStepProcess`: every subsequential weak
   limit of $W_{n+1}$ satisfies the Feller exponential transition identity.
3. `IsCriticalCBP.tendstoInDistribution_rescaledStepProcess_of_fellerExpIdentity`: full Skorokhod
   weak convergence of $W_{n+1}$.
4. `psiInvLimit` and
   `IsCriticalCBP.tendstoInDistribution_martingaleStepProcess_of_fellerExpIdentity`: full Skorokhod
   weak convergence of $\mathcal{M}_{n+1}$ via the extended continuous mapping theorem.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2112_09887

/-! ### 1. Continuous drift-removal map on `SkorokhodSpace ℝ` -/

/-- Continuous drift-removal map $\Psi^{-1}(f)(t) = f(t) - \alpha t$ on
`ProbabilityTheory.SkorokhodSpace ℝ`. -/
def psiInvLimit (α : ℝ) (f : SkorokhodSpace ℝ) : SkorokhodSpace ℝ :=
  f - SkorokhodSpace.ofContinuous
    ⟨fun t : ℝ≥0 ↦ α * (t : ℝ), continuous_const.mul NNReal.continuous_coe⟩

/-- Function-level unfolding of `psiInvLimit`. -/
theorem psiInvLimit_def (α : ℝ) :
    psiInvLimit α = fun f ↦ f - SkorokhodSpace.ofContinuous
      ⟨fun t : ℝ≥0 ↦ α * (t : ℝ), continuous_const.mul NNReal.continuous_coe⟩ := by rfl

/-- Pointwise evaluation of `psiInvLimit`. -/
@[simp, grind =]
theorem psiInvLimit_apply (α : ℝ) (f : SkorokhodSpace ℝ) (t : ℝ≥0) :
    psiInvLimit α f t = f t - α * (t : ℝ) := by rfl

namespace IsCriticalCBP

open ControlledBranchingProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable {cbp : ControlledBranchingProcess Ω P}

/-! ### 2. Analytic Lipschitz and Taylor-splitting helpers for `fellerLaplaceSpaceTime` -/

private lemma abs_fellerLaplaceSpaceTime_sub_time_le {a c t lam r₁ r₂ x : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hlam : 0 ≤ lam) (hr : r₁ ≤ r₂) (hr₂t : r₂ ≤ t) (hx : 0 ≤ x) :
    |fellerLaplaceSpaceTime a c t lam r₂ x - fellerLaplaceSpaceTime a c t lam r₁ x| ≤
      (a + c) * lam * (r₂ - r₁) := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · simp
  · have hd : ∀ s ∈ Icc r₁ r₂, HasDerivAt (fun u ↦ fellerLaplaceSpaceTime a c t lam u x)
        (deriv (fun u ↦ fellerLaplaceSpaceTime a c t lam u x) s) s := fun s hs ↦ by
      have h := hasDerivAt_fellerLaplaceSpaceTime_time (c := c) (x := x) ha hlam (hs.2.trans hr₂t)
      rw [h.deriv]; exact h
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun u ↦ fellerLaplaceSpaceTime a c t lam u x)
      (deriv (fun u ↦ fellerLaplaceSpaceTime a c t lam u x)) hlt
      (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hd s (Ioo_subset_Icc_self hs))
    have hdiff : fellerLaplaceSpaceTime a c t lam r₂ x - fellerLaplaceSpaceTime a c t lam r₁ x =
        deriv (fun u ↦ fellerLaplaceSpaceTime a c t lam u x) ξ * (r₂ - r₁) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
    exact mul_le_mul_of_nonneg_right
      (abs_deriv_fellerLaplaceSpaceTime_time_le ha hc hlam (hξ.2.le.trans hr₂t) hx)
      (sub_nonneg.mpr hr)

private lemma abs_fellerLaplacePsi_sub_le {a t lam r₁ r₂ : ℝ}
    (ha : 0 ≤ a) (hlam : 0 ≤ lam) (hr : r₁ ≤ r₂) (hr₂t : r₂ ≤ t) :
    |fellerLaplacePsi a (t - r₂) lam - fellerLaplacePsi a (t - r₁) lam| ≤
      a * lam ^ 2 * (r₂ - r₁) := by
  have hd1 : 1 ≤ 1 + a * lam * (t - r₁) := by nlinarith [mul_nonneg ha hlam]
  have hd2 : 1 ≤ 1 + a * lam * (t - r₂) := by nlinarith [mul_nonneg ha hlam]
  have h1pos : 0 < 1 + a * lam * (t - r₁) := by linarith
  have h2pos : 0 < 1 + a * lam * (t - r₂) := by linarith
  have hsub : 0 ≤ r₂ - r₁ := sub_nonneg.mpr hr
  have hnum : 0 ≤ a * lam ^ 2 * (r₂ - r₁) := by positivity
  have heq : fellerLaplacePsi a (t - r₂) lam - fellerLaplacePsi a (t - r₁) lam =
      a * lam ^ 2 * (r₂ - r₁) / ((1 + a * lam * (t - r₂)) * (1 + a * lam * (t - r₁))) := by
    simp only [fellerLaplacePsi_apply]; rw [div_sub_div _ _ h2pos.ne' h1pos.ne']; congr 1; ring
  rw [heq, abs_of_nonneg (div_nonneg hnum (mul_pos h2pos h1pos).le)]
  exact div_le_self hnum (by nlinarith)

private lemma abs_deriv_space_sub_time_le {a c t lam r₁ r₂ x : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hlam : 0 ≤ lam) (hr : r₁ ≤ r₂) (hr₂t : r₂ ≤ t) (hx : 0 ≤ x) :
    |deriv (fun y ↦ fellerLaplaceSpaceTime a c t lam r₂ y) x -
        deriv (fun y ↦ fellerLaplaceSpaceTime a c t lam r₁ y) x| ≤
      (2 * a + c) * lam ^ 2 * (r₂ - r₁) := by
  rw [(hasDerivAt_fellerLaplaceSpaceTime_space a c t lam r₂ x).deriv,
    (hasDerivAt_fellerLaplaceSpaceTime_space a c t lam r₁ x).deriv]
  set ψ₁ := fellerLaplacePsi a (t - r₁) lam
  set ψ₂ := fellerLaplacePsi a (t - r₂) lam
  set F₁ := fellerLaplaceSpaceTime a c t lam r₁ x
  set F₂ := fellerLaplaceSpaceTime a c t lam r₂ x
  have hsub : 0 ≤ r₂ - r₁ := sub_nonneg.mpr hr
  rw [show -ψ₂ * F₂ - -ψ₁ * F₁ = -(ψ₂ - ψ₁) * F₂ - ψ₁ * (F₂ - F₁) by ring]
  have hF₂ : |F₂| ≤ 1 := abs_fellerLaplaceSpaceTime_le ha hc hlam hr₂t hx
  have hψ₁ : |ψ₁| ≤ lam := by
    rw [abs_of_nonneg (fellerLaplacePsi_nonneg ha (by linarith) hlam)]
    exact fellerLaplacePsi_le ha (by linarith) hlam
  have hψd : |ψ₂ - ψ₁| ≤ a * lam ^ 2 * (r₂ - r₁) := abs_fellerLaplacePsi_sub_le ha hlam hr hr₂t
  have hFd : |F₂ - F₁| ≤ (a + c) * lam * (r₂ - r₁) :=
    abs_fellerLaplaceSpaceTime_sub_time_le ha hc hlam hr hr₂t hx
  have h1 : |-(ψ₂ - ψ₁) * F₂| ≤ a * lam ^ 2 * (r₂ - r₁) := by
    rw [abs_mul, abs_neg]; exact (mul_le_mul hψd hF₂ (abs_nonneg _) (by positivity)).trans_eq
      (mul_one _)
  have h2 : |ψ₁ * (F₂ - F₁)| ≤ (a + c) * lam ^ 2 * (r₂ - r₁) := by
    rw [abs_mul]; exact (mul_le_mul hψ₁ hFd (abs_nonneg _) hlam).trans_eq (by ring)
  linarith [abs_sub (-(ψ₂ - ψ₁) * F₂) (ψ₁ * (F₂ - F₁))]

private lemma abs_deriv_deriv_space_sub_time_le {a c t lam r₁ r₂ x : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hlam : 0 ≤ lam) (hr : r₁ ≤ r₂) (hr₂t : r₂ ≤ t) (hx : 0 ≤ x) :
    |deriv (deriv (fun y ↦ fellerLaplaceSpaceTime a c t lam r₂ y)) x -
        deriv (deriv (fun y ↦ fellerLaplaceSpaceTime a c t lam r₁ y)) x| ≤
      (3 * a + c) * lam ^ 3 * (r₂ - r₁) := by
  rw [(hasDerivAt_deriv_fellerLaplaceSpaceTime_space a c t lam r₂ x).deriv,
    (hasDerivAt_deriv_fellerLaplaceSpaceTime_space a c t lam r₁ x).deriv]
  set ψ₁ := fellerLaplacePsi a (t - r₁) lam
  set ψ₂ := fellerLaplacePsi a (t - r₂) lam
  set F₁ := fellerLaplaceSpaceTime a c t lam r₁ x
  set F₂ := fellerLaplaceSpaceTime a c t lam r₂ x
  have hsub : 0 ≤ r₂ - r₁ := sub_nonneg.mpr hr
  rw [show ψ₂ ^ 2 * F₂ - ψ₁ ^ 2 * F₁ = (ψ₂ - ψ₁) * (ψ₂ + ψ₁) * F₂ + ψ₁ ^ 2 * (F₂ - F₁) by ring]
  have hF₂ : |F₂| ≤ 1 := abs_fellerLaplaceSpaceTime_le ha hc hlam hr₂t hx
  have hψ₁_nn : 0 ≤ ψ₁ := fellerLaplacePsi_nonneg ha (by linarith) hlam
  have hψ₂_nn : 0 ≤ ψ₂ := fellerLaplacePsi_nonneg ha (by linarith) hlam
  have hψ₁_le : ψ₁ ≤ lam := fellerLaplacePsi_le ha (by linarith) hlam
  have hψ₂_le : ψ₂ ≤ lam := fellerLaplacePsi_le ha (by linarith) hlam
  have hψd : |ψ₂ - ψ₁| ≤ a * lam ^ 2 * (r₂ - r₁) := abs_fellerLaplacePsi_sub_le ha hlam hr hr₂t
  have hFd : |F₂ - F₁| ≤ (a + c) * lam * (r₂ - r₁) :=
    abs_fellerLaplaceSpaceTime_sub_time_le ha hc hlam hr hr₂t hx
  have hsum_le : |ψ₂ + ψ₁| ≤ 2 * lam := by
    rw [abs_of_nonneg (add_nonneg hψ₂_nn hψ₁_nn)]; linarith
  have h1 : |(ψ₂ - ψ₁) * (ψ₂ + ψ₁) * F₂| ≤ 2 * a * lam ^ 3 * (r₂ - r₁) := by
    rw [abs_mul, abs_mul]
    have h1a := mul_le_mul hψd hsum_le (abs_nonneg _) (by positivity)
    exact (mul_le_mul h1a hF₂ (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h2 : |ψ₁ ^ 2 * (F₂ - F₁)| ≤ (a + c) * lam ^ 3 * (r₂ - r₁) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ψ₁)]
    exact (mul_le_mul (sq_le_sq' (by linarith) hψ₁_le) hFd (abs_nonneg _)
      (sq_nonneg lam)).trans_eq (by ring)
  linarith [abs_add_le ((ψ₂ - ψ₁) * (ψ₂ + ψ₁) * F₂) (ψ₁ ^ 2 * (F₂ - F₁))]

private lemma min_space_taylor_split {lam θ N c M : ℝ}
    (hlam : 0 ≤ lam) (hθ : 0 < θ) (hN : 0 < N) (hc : 0 ≤ c) (hcN : c ≤ N * (θ / 2)) :
    min (lam ^ 2 * ((M + c) / N) ^ 2) (lam ^ 3 / 6 * |(M + c) / N| ^ 3) ≤
      (lam ^ 3 / 6) * θ * ((M + c) / N) ^ 2 +
        (4 * lam ^ 2 / N ^ 2) * (if N * (θ / 2) < |M| then M ^ 2 else 0) := by
  by_cases hbig : θ < |(M + c) / N|
  · refine (min_le_left _ _).trans ?_
    have htri : |M + c| ≤ |M| + c := by simpa [abs_of_nonneg hc] using abs_add_le M c
    have hM_gt : N * (θ / 2) < |M| := by
      rw [abs_div, abs_of_pos hN, lt_div_iff₀ hN] at hbig; linarith
    simp only [hM_gt, ↓reduceIte]
    have hMc_sq : (M + c) ^ 2 ≤ 4 * M ^ 2 := by
      calc (M + c) ^ 2 = |M + c| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * |M|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
        _ = 4 * M ^ 2 := by rw [mul_pow, sq_abs]; ring
    have hterm : lam ^ 2 * ((M + c) / N) ^ 2 ≤ (4 * lam ^ 2 / N ^ 2) * M ^ 2 := by
      rw [div_pow, show (4 * lam ^ 2 / N ^ 2) * M ^ 2 = lam ^ 2 * (4 * M ^ 2 / N ^ 2) by ring]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hMc_sq (sq_nonneg N))
        (sq_nonneg lam)
    linarith [show 0 ≤ (lam ^ 3 / 6) * θ * ((M + c) / N) ^ 2 by positivity]
  · refine (min_le_right _ _).trans ?_
    have hle : |(M + c) / N| ≤ θ := not_lt.mp hbig
    have hcube : |(M + c) / N| ^ 3 ≤ θ * ((M + c) / N) ^ 2 := by
      calc |(M + c) / N| ^ 3 = |(M + c) / N| * |(M + c) / N| ^ 2 := by ring
        _ ≤ θ * |(M + c) / N| ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        _ = θ * ((M + c) / N) ^ 2 := by rw [sq_abs]
    have hterm : lam ^ 3 / 6 * |(M + c) / N| ^ 3 ≤ (lam ^ 3 / 6) * θ * ((M + c) / N) ^ 2 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcube (by positivity)
    have hite_nn : 0 ≤ (4 * lam ^ 2 / N ^ 2) * (if N * (θ / 2) < |M| then M ^ 2 else 0) := by
      split_ifs <;> positivity
    linarith

/-! ### 3. Conditional expectation, measurability, and single-step telescoping bounds -/

private lemma integrable_controlVar_gen_pred' (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] (k : ℕ) :
    Integrable (fun ω ↦ cbp.controlVar (cbp.gen (k - 1) ω)) P := by
  obtain ⟨C₁, _, hC₁⟩ := hcrit.exists_controlVar_le_linear
  refine Integrable.mono'
    ((((hcrit.memLp_genReal (k - 1)).integrable one_le_two).const_mul C₁).add
      (integrable_const (cbp.controlVar 0)))
    ((measurable_from_top : Measurable cbp.controlVar).comp
      (cbp.measurable_gen (k - 1))).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (cbp.controlVar_nonneg _)]; simp only [Pi.add_apply]
  rcases eq_or_ne (cbp.gen (k - 1) ω) 0 with h0 | hne
  · simp [h0, genReal_def]
  · have hle := hC₁ (cbp.gen (k - 1) ω) (Nat.one_le_iff_ne_zero.mpr hne)
    rw [← genReal_def] at hle; linarith [cbp.controlVar_nonneg 0]

private lemma integrable_of_bounded [IsProbabilityMeasure P] {f : Ω → ℝ} {B : ℝ}
    (hf : StronglyMeasurable f) (hbd : ∀ ω, |f ω| ≤ B) : Integrable f P :=
  (integrable_const B).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hbd ω)

private lemma integrable_mul_of_bounded {H Y : Ω → ℝ} {B : ℝ}
    (hH_meas : StronglyMeasurable H) (hH_bd : ∀ ω, |H ω| ≤ B) (hY : Integrable Y P) :
    Integrable (fun ω ↦ H ω * Y ω) P :=
  (hY.norm.const_mul (max B 0)).mono' (hH_meas.aestronglyMeasurable.mul hY.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hH_bd ω).trans (le_max_left B 0)) (norm_nonneg _))

private lemma integral_mul_martingaleDiff_eq_zero (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] {k : ℕ} (hk : 1 ≤ k) {H : Ω → ℝ} {B : ℝ}
    (hH_meas : Measurable[cbp.natFiltration (k - 1)] H) (hH_bd : ∀ ω, |H ω| ≤ B) :
    ∫ ω, H ω * hcrit.martingaleDiff k ω ∂P = 0 := by
  have hY := (hcrit.memLp_martingaleDiff k).integrable one_le_two
  have hHY : Integrable (H * hcrit.martingaleDiff k) P := integrable_mul_of_bounded
    (hH_meas.stronglyMeasurable.mono (cbp.natFiltration.le (k - 1))) hH_bd hY
  change ∫ ω, (H * hcrit.martingaleDiff k) ω ∂P = 0
  rw [← integral_condExp (cbp.natFiltration.le (k - 1)),
    integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hH_meas.stronglyMeasurable hHY hY)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hcrit.condExp_martingaleDiff_eq_zero k hk] with ω hω
  rw [Pi.mul_apply, hω, Pi.zero_apply, mul_zero]

private lemma integral_mul_martingaleDiff_sq_eq (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] {k : ℕ} (hk : 1 ≤ k) {H : Ω → ℝ} {B : ℝ}
    (hH_meas : Measurable[cbp.natFiltration (k - 1)] H) (hH_bd : ∀ ω, |H ω| ≤ B) :
    ∫ ω, H ω * (hcrit.martingaleDiff k ω) ^ 2 ∂P =
      ∫ ω, H ω * (cbp.offspringVar * cbp.controlMean (cbp.gen (k - 1) ω) +
        cbp.offspringMean ^ 2 * cbp.controlVar (cbp.gen (k - 1) ω)) ∂P := by
  have hY := (hcrit.memLp_martingaleDiff k).integrable_sq
  have hHY : Integrable (H * fun ω ↦ (hcrit.martingaleDiff k ω) ^ 2) P := integrable_mul_of_bounded
    (hH_meas.stronglyMeasurable.mono (cbp.natFiltration.le (k - 1))) hH_bd hY
  change ∫ ω, (H * fun ω ↦ (hcrit.martingaleDiff k ω) ^ 2) ω ∂P = _
  rw [← integral_condExp (cbp.natFiltration.le (k - 1)),
    integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hH_meas.stronglyMeasurable hHY hY)]
  refine integral_congr_ae ?_
  filter_upwards [hcrit.condExp_martingaleDiff_sq_eq k hk] with ω hω
  rw [Pi.mul_apply, hω]

private lemma measurable_pastExp {r : ℕ} {t : Fin r → ℝ≥0} {s : ℝ≥0} {m : Fin r → ℝ}
    (hti : ∀ i, t i ≤ s) (n : ℕ) :
    Measurable[cbp.natFiltration ⌊((n : ℝ) + 1) * (s : ℝ)⌋₊]
      (fun ω ↦ Real.exp (- ∑ i, m i * cbp.rescaledStepProcess n ω (t i))) := by
  refine Real.continuous_exp.measurable.comp (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).neg
  have hfl : ⌊((n : ℝ) + 1) * (t i : ℝ)⌋₊ ≤ ⌊((n : ℝ) + 1) * (s : ℝ)⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hti i)) (by positivity))
  have hgen := (cbp.measurable_genReal_natFiltration ⌊((n : ℝ) + 1) * (t i : ℝ)⌋₊).mono
    (cbp.natFiltration.mono hfl) le_rfl
  have heq : (fun ω ↦ m i * cbp.rescaledStepProcess n ω (t i)) =
      fun ω ↦ (m i * (1 / ((n : ℝ) + 1))) * cbp.genReal ⌊((n : ℝ) + 1) * (t i : ℝ)⌋₊ ω := by
    ext ω; simp [cbp.rescaledStepProcess_apply, mul_assoc]
  rw [heq]; exact measurable_const.mul hgen

private lemma measurable_feller_derivs {a c u lam r_val : ℝ} (ha : 0 ≤ a) (hlam : 0 ≤ lam)
    (hr : r_val ≤ u) (N : ℝ) (j : ℕ) :
    Measurable[cbp.natFiltration j]
      (fun ω ↦ fellerLaplaceSpaceTime a c u lam r_val ((1 / N) * cbp.genReal j ω)) ∧
    Measurable[cbp.natFiltration j]
      (fun ω ↦ deriv (fun w ↦ fellerLaplaceSpaceTime a c u lam w
        ((1 / N) * cbp.genReal j ω)) r_val) ∧
    Measurable[cbp.natFiltration j]
      (fun ω ↦ deriv (fun y ↦ fellerLaplaceSpaceTime a c u lam r_val y)
        ((1 / N) * cbp.genReal j ω)) ∧
    Measurable[cbp.natFiltration j]
      (fun ω ↦ deriv (deriv (fun y ↦ fellerLaplaceSpaceTime a c u lam r_val y))
        ((1 / N) * cbp.genReal j ω)) := by
  have hx : Measurable[cbp.natFiltration j] (fun ω ↦ (1 / N) * cbp.genReal j ω) :=
    measurable_const.mul (cbp.measurable_genReal_natFiltration j)
  have hF : Measurable[cbp.natFiltration j]
      (fun ω ↦ fellerLaplaceSpaceTime a c u lam r_val ((1 / N) * cbp.genReal j ω)) := by
    simp_rw [fellerLaplaceSpaceTime_apply]
    exact measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul hx))
  refine ⟨hF, ?_, ?_, ?_⟩
  · have heq : (fun ω ↦ deriv (fun w ↦ fellerLaplaceSpaceTime a c u lam w
        ((1 / N) * cbp.genReal j ω)) r_val) =
        fun ω ↦ (c * fellerLaplacePsi a (u - r_val) lam -
          a * ((1 / N) * cbp.genReal j ω) * fellerLaplacePsi a (u - r_val) lam ^ 2) *
          fellerLaplaceSpaceTime a c u lam r_val ((1 / N) * cbp.genReal j ω) :=
      funext fun _ ↦ (hasDerivAt_fellerLaplaceSpaceTime_time ha hlam hr).deriv
    rw [heq]; exact (measurable_const.sub ((measurable_const.mul hx).mul measurable_const)).mul hF
  · have heq : (fun ω ↦ deriv (fun y ↦ fellerLaplaceSpaceTime a c u lam r_val y)
        ((1 / N) * cbp.genReal j ω)) =
        fun ω ↦ -fellerLaplacePsi a (u - r_val) lam *
          fellerLaplaceSpaceTime a c u lam r_val ((1 / N) * cbp.genReal j ω) :=
      funext fun _ ↦ (hasDerivAt_fellerLaplaceSpaceTime_space a c u lam r_val _).deriv
    rw [heq]; exact measurable_const.mul hF
  · have heq : (fun ω ↦ deriv (deriv (fun y ↦ fellerLaplaceSpaceTime a c u lam r_val y))
        ((1 / N) * cbp.genReal j ω)) =
        fun ω ↦ fellerLaplacePsi a (u - r_val) lam ^ 2 *
          fellerLaplaceSpaceTime a c u lam r_val ((1 / N) * cbp.genReal j ω) :=
      funext fun _ ↦ (hasDerivAt_deriv_fellerLaplaceSpaceTime_space a c u lam r_val _).deriv
    rw [heq]; exact measurable_const.mul hF

private lemma abs_integral_step_le (hcrit : IsCriticalCBP cbp) [IsProbabilityMeasure P]
    {u : ℝ≥0} {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ)
    {n k : ℕ} (hk1 : 1 ≤ k) (hku : k ≤ ⌊((n : ℝ) + 1) * (u : ℝ)⌋₊)
    {g : Ω → ℝ} (hg_meas : Measurable[cbp.natFiltration (k - 1)] g)
    (hg_bd : ∀ ω, |g ω| ≤ 1) (hcN : hcrit.α ≤ ((n : ℝ) + 1) * (θ / 2)) :
    let a := cbp.offspringVar * cbp.offspringMean⁻¹ / 2
    let c := hcrit.α
    let N : ℝ := (n : ℝ) + 1
    let rk : ℝ := (k : ℝ) / N
    let rk1 : ℝ := ((k - 1 : ℕ) : ℝ) / N
    let xk : Ω → ℝ := fun ω ↦ (1 / N) * cbp.genReal k ω
    let xk1 : Ω → ℝ := fun ω ↦ (1 / N) * cbp.genReal (k - 1) ω
    |∫ ω, g ω * (fellerLaplaceSpaceTime a c (u : ℝ) lam rk (xk ω) -
        fellerLaplaceSpaceTime a c (u : ℝ) lam rk1 (xk1 ω)) ∂P| ≤
      (2 * (a + c) ^ 2 * lam ^ 2 + c * (2 * a + c) * lam ^ 2 +
          lam ^ 2 * (a * c + c ^ 2 / 2)) / N ^ 2 +
        ((3 * a + c) * lam ^ 3 / (2 * N) + (lam ^ 3 / 6) * θ) *
          (∫ ω, ((hcrit.martingaleDiff k ω + c) / N) ^ 2 ∂P) +
        (lam ^ 2 * cbp.offspringMean ^ 2 / (2 * N ^ 2)) *
          (∫ ω, cbp.controlVar (cbp.gen (k - 1) ω) ∂P) +
        (4 * lam ^ 2 / N ^ 2) *
          (∫ ω, (hcrit.martingaleDiff k ω) ^ 2 *
            Set.indicator {ω' | N * (θ / 2) < |hcrit.martingaleDiff k ω'|} 1 ω ∂P) := by
  intro a c N rk rk1 xk xk1
  have ha : 0 ≤ a := div_nonneg
    (mul_nonneg cbp.offspringVar_nonneg (inv_nonneg.mpr hcrit.offspringMean_pos.le)) zero_le_two
  have hc : 0 ≤ c := hcrit.α_pos.le
  have hN : 0 < N := by dsimp only [N]; positivity
  have hrk_le_u : rk ≤ (u : ℝ) := by
    rw [div_le_iff₀ hN]
    have h1 : (k : ℝ) ≤ (⌊N * (u : ℝ)⌋₊ : ℝ) := Nat.cast_le.mpr hku
    have h2 : (⌊N * (u : ℝ)⌋₊ : ℝ) ≤ N * (u : ℝ) :=
      Nat.floor_le (mul_nonneg hN.le (NNReal.coe_nonneg u))
    linarith
  have hrk_sub : rk - rk1 = 1 / N := by
    dsimp only [rk, rk1]; rw [Nat.cast_sub hk1, Nat.cast_one]; field_simp [hN.ne']; ring
  have hrk1_le : rk1 ≤ rk := by linarith [show (0 : ℝ) < 1 / N by positivity]
  have hrk1_le_u : rk1 ≤ (u : ℝ) := hrk1_le.trans hrk_le_u
  have hxk_nn : ∀ ω, 0 ≤ xk ω := fun ω ↦ mul_nonneg (by positivity) (cbp.genReal_nonneg k ω)
  have hxk1_nn : ∀ ω, 0 ≤ xk1 ω := fun ω ↦
    mul_nonneg (by positivity) (cbp.genReal_nonneg (k - 1) ω)
  have hdx : ∀ ω, xk ω - xk1 ω = (hcrit.martingaleDiff k ω + c) / N := fun ω ↦ by
    dsimp only [xk, xk1, c]; rw [hcrit.martingaleDiff_def]; ring
  let F : ℝ → ℝ → ℝ := fellerLaplaceSpaceTime a c (u : ℝ) lam
  let Fr : ℝ → ℝ → ℝ := fun r x ↦ deriv (fun w ↦ F w x) r
  let Fx : ℝ → ℝ → ℝ := fun r x ↦ deriv (fun y ↦ F r y) x
  let Fxx : ℝ → ℝ → ℝ := fun r x ↦ deriv (deriv (fun y ↦ F r y)) x
  let Hconst : Ω → ℝ := fun ω ↦
    g ω * (Fr rk1 (xk1 ω) / N + c * Fx rk1 (xk1 ω) / N + c ^ 2 * Fxx rk1 (xk1 ω) / (2 * N ^ 2))
  let Hlin : Ω → ℝ := fun ω ↦ g ω * (Fx rk (xk1 ω) / N + c * Fxx rk1 (xk1 ω) / N ^ 2)
  let Hquad : Ω → ℝ := fun ω ↦ g ω * (Fxx rk1 (xk1 ω) / (2 * N ^ 2))
  let L : Ω → ℝ := fun ω ↦
    (Hconst ω + Hlin ω * hcrit.martingaleDiff k ω) + Hquad ω * (hcrit.martingaleDiff k ω) ^ 2
  let Rem : Ω → ℝ := fun ω ↦ g ω * (F rk (xk ω) - F rk1 (xk1 ω)) - L ω
  obtain ⟨hFk_k_meas, -, -, -⟩ := measurable_feller_derivs (cbp := cbp) (c := c) ha hlam.le
    hrk_le_u N k
  obtain ⟨-, -, hFx_k_meas, -⟩ := measurable_feller_derivs (cbp := cbp) (c := c) ha hlam.le
    hrk_le_u N (k - 1)
  obtain ⟨hFk1_meas, hFr_meas, hFx_k1_meas, hFxx_k1_meas⟩ :=
    measurable_feller_derivs (cbp := cbp) (c := c) ha hlam.le hrk1_le_u N (k - 1)
  have hHlin_meas : Measurable[cbp.natFiltration (k - 1)] Hlin :=
    hg_meas.mul ((hFx_k_meas.div_const N).add
      ((measurable_const.mul hFxx_k1_meas).div_const (N ^ 2)))
  have hHquad_meas : Measurable[cbp.natFiltration (k - 1)] Hquad :=
    hg_meas.mul (hFxx_k1_meas.div_const (2 * N ^ 2))
  have hHconst_meas : Measurable[cbp.natFiltration (k - 1)] Hconst :=
    hg_meas.mul (((hFr_meas.div_const N).add ((measurable_const.mul hFx_k1_meas).div_const N)).add
      ((measurable_const.mul hFxx_k1_meas).div_const (2 * N ^ 2)))
  have hHlin_bd : ∀ ω, |Hlin ω| ≤ lam / N + c * lam ^ 2 / N ^ 2 := fun ω ↦ by
    dsimp only [Hlin]; rw [abs_mul]
    have h1 : |Fx rk (xk1 ω) / N| ≤ lam / N := by
      rw [abs_div, abs_of_pos hN]
      exact div_le_div_of_nonneg_right
        (abs_deriv_fellerLaplaceSpaceTime_space_le ha hc hlam.le hrk_le_u (hxk1_nn ω)) hN.le
    have h2 : |c * Fxx rk1 (xk1 ω) / N ^ 2| ≤ c * lam ^ 2 / N ^ 2 := by
      rw [abs_div, abs_mul, abs_of_nonneg hc, abs_of_pos (sq_pos_of_pos hN)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (abs_deriv_deriv_fellerLaplaceSpaceTime_space_le ha hc hlam.le hrk1_le_u (hxk1_nn ω)) hc)
        (sq_nonneg N)
    exact (mul_le_mul (hg_bd ω) ((abs_add_le _ _).trans (add_le_add h1 h2)) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  have hHquad_bd : ∀ ω, |Hquad ω| ≤ lam ^ 2 / (2 * N ^ 2) := fun ω ↦ by
    dsimp only [Hquad]; rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * N ^ 2)]
    exact (mul_le_mul (hg_bd ω) (div_le_div_of_nonneg_right
      (abs_deriv_deriv_fellerLaplaceSpaceTime_space_le ha hc hlam.le hrk1_le_u (hxk1_nn ω))
      (by positivity)) (div_nonneg (abs_nonneg _) (by positivity)) zero_le_one).trans_eq (one_mul _)
  have hHconst_int : Integrable Hconst P := by
    refine integrable_of_bounded (B := (a + c) * lam / N + c * lam / N +
      c ^ 2 * lam ^ 2 / (2 * N ^ 2)) (hHconst_meas.stronglyMeasurable.mono
        (cbp.natFiltration.le (k - 1))) fun ω ↦ ?_
    dsimp only [Hconst]; rw [abs_mul]
    have h1 : |Fr rk1 (xk1 ω) / N| ≤ (a + c) * lam / N := by
      rw [abs_div, abs_of_pos hN]
      exact div_le_div_of_nonneg_right
        (abs_deriv_fellerLaplaceSpaceTime_time_le ha hc hlam.le hrk1_le_u (hxk1_nn ω)) hN.le
    have h2 : |c * Fx rk1 (xk1 ω) / N| ≤ c * lam / N := by
      rw [abs_div, abs_mul, abs_of_nonneg hc, abs_of_pos hN]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (abs_deriv_fellerLaplaceSpaceTime_space_le ha hc hlam.le hrk1_le_u (hxk1_nn ω)) hc) hN.le
    have h3 : |c ^ 2 * Fxx rk1 (xk1 ω) / (2 * N ^ 2)| ≤ c ^ 2 * lam ^ 2 / (2 * N ^ 2) := by
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg c), abs_of_pos (by positivity : 0 < 2 * N ^ 2)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (abs_deriv_deriv_fellerLaplaceSpaceTime_space_le ha hc hlam.le hrk1_le_u (hxk1_nn ω))
        (sq_nonneg c)) (by positivity)
    exact (mul_le_mul (hg_bd ω) ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add h1 h2)) h3)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hint_lin : Integrable (fun ω ↦ Hlin ω * hcrit.martingaleDiff k ω) P :=
    integrable_mul_of_bounded (hHlin_meas.stronglyMeasurable.mono (cbp.natFiltration.le (k - 1)))
      hHlin_bd ((hcrit.memLp_martingaleDiff k).integrable one_le_two)
  have hint_quad : Integrable (fun ω ↦ Hquad ω * (hcrit.martingaleDiff k ω) ^ 2) P :=
    integrable_mul_of_bounded (hHquad_meas.stronglyMeasurable.mono (cbp.natFiltration.le (k - 1)))
      hHquad_bd (hcrit.memLp_martingaleDiff k).integrable_sq
  have hint_cl : Integrable (fun ω ↦ Hconst ω + Hlin ω * hcrit.martingaleDiff k ω) P :=
    hHconst_int.add hint_lin
  have hint_L : Integrable L P := hint_cl.add hint_quad
  have hint_diff : Integrable (fun ω ↦ g ω * (F rk (xk ω) - F rk1 (xk1 ω))) P :=
    integrable_of_bounded (B :=
      2) ((hg_meas.stronglyMeasurable.mono (cbp.natFiltration.le (k - 1))).mul
      ((hFk_k_meas.stronglyMeasurable.mono (cbp.natFiltration.le k)).sub
        (hFk1_meas.stronglyMeasurable.mono (cbp.natFiltration.le (k - 1))))) fun ω ↦ by
      rw [abs_mul]
      have h1 := abs_fellerLaplaceSpaceTime_le ha hc hlam.le hrk_le_u (hxk_nn ω)
      have h2 := abs_fellerLaplaceSpaceTime_le ha hc hlam.le hrk1_le_u (hxk1_nn ω)
      exact (mul_le_mul (hg_bd ω) (by linarith [abs_sub (F rk (xk ω)) (F rk1 (xk1 ω))])
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hint_Rem : Integrable Rem P := hint_diff.sub hint_L
  -- Bound on ∫ L via conditional expectation + backward Kolmogorov PDE
  have hL_bd : |∫ ω, L ω ∂P| ≤
      (lam ^ 2 * (a * c + c ^ 2 / 2)) / N ^ 2 +
        (lam ^ 2 * cbp.offspringMean ^ 2 / (2 * N ^ 2)) *
          (∫ ω, cbp.controlVar (cbp.gen (k - 1) ω) ∂P) := by
    have hint_ctrl_sum : Integrable (fun ω ↦ Hquad ω *
        (cbp.offspringVar * cbp.controlMean (cbp.gen (k - 1) ω) +
          cbp.offspringMean ^ 2 * cbp.controlVar (cbp.gen (k - 1) ω))) P := by
      have hint_cm : Integrable (fun ω ↦ cbp.controlMean (cbp.gen (k - 1) ω)) P := by
        have heq : (fun ω ↦ cbp.controlMean (cbp.gen (k - 1) ω)) =
            fun ω ↦ (cbp.genReal (k - 1) ω + hcrit.α) * cbp.offspringMean⁻¹ := by
          ext ω; rw [hcrit.controlMean_eq, genReal_def]
        rw [heq]; exact (((hcrit.memLp_genReal (k - 1)).integrable one_le_two).add
          (integrable_const _)).mul_const _
      exact integrable_mul_of_bounded
        (hHquad_meas.stronglyMeasurable.mono (cbp.natFiltration.le (k - 1))) hHquad_bd
        ((hint_cm.const_mul _).add ((hcrit.integrable_controlVar_gen_pred' k).const_mul _))
    have hL_eval : ∫ ω, L ω ∂P = ∫ ω, (Hconst ω + Hquad ω *
        (cbp.offspringVar * cbp.controlMean (cbp.gen (k - 1) ω) +
          cbp.offspringMean ^ 2 * cbp.controlVar (cbp.gen (k - 1) ω))) ∂P := by
      dsimp only [L]
      rw [integral_add hint_cl hint_quad, integral_add hHconst_int hint_lin,
        hcrit.integral_mul_martingaleDiff_eq_zero hk1 hHlin_meas hHlin_bd, add_zero,
        hcrit.integral_mul_martingaleDiff_sq_eq hk1 hHquad_meas hHquad_bd,
        ← integral_add hHconst_int hint_ctrl_sum]
    have hpde_simp : ∀ ω, Hconst ω + Hquad ω *
        (cbp.offspringVar * cbp.controlMean (cbp.gen (k - 1) ω) +
          cbp.offspringMean ^ 2 * cbp.controlVar (cbp.gen (k - 1) ω)) =
        g ω * Fxx rk1 (xk1 ω) * ((a * c + c ^ 2 / 2) / N ^ 2 +
          cbp.offspringMean ^ 2 / (2 * N ^ 2) * cbp.controlVar (cbp.gen (k - 1) ω)) := by
      intro ω
      have hpde : Fr rk1 (xk1 ω) + c * Fx rk1 (xk1 ω) + a * xk1 ω * Fxx rk1 (xk1 ω) = 0 :=
        fellerLaplaceSpaceTime_pde ha hlam.le hrk1_le_u
      have hcm : cbp.controlMean (cbp.gen (k - 1) ω) = (N * xk1 ω + c) * cbp.offspringMean⁻¹ := by
        rw [hcrit.controlMean_eq]
        have : (cbp.gen (k - 1) ω : ℝ) = N * xk1 ω := by
          dsimp only [xk1, genReal]; field_simp [hN.ne']
        rw [this]
      dsimp only [Hconst, Hquad]; rw [hcm]
      have hkey : Fr rk1 (xk1 ω) / N + c * Fx rk1 (xk1 ω) / N +
          c ^ 2 * Fxx rk1 (xk1 ω) / (2 * N ^ 2) +
          Fxx rk1 (xk1 ω) / (2 * N ^ 2) *
            (cbp.offspringVar * ((N * xk1 ω + c) * cbp.offspringMean⁻¹) +
              cbp.offspringMean ^ 2 * cbp.controlVar (cbp.gen (k - 1) ω)) =
          (Fr rk1 (xk1 ω) + c * Fx rk1 (xk1 ω) + a * xk1 ω * Fxx rk1 (xk1 ω)) / N +
          Fxx rk1 (xk1 ω) * ((a * c + c ^ 2 / 2) / N ^ 2 +
            cbp.offspringMean ^ 2 / (2 * N ^ 2) * cbp.controlVar (cbp.gen (k - 1) ω)) := by
        dsimp only [a]; field_simp [hN.ne', hcrit.offspringMean_pos.ne']; ring
      calc g ω * _ + g ω * _ * _
          = g ω * (Fr rk1 (xk1 ω) / N + c * Fx rk1 (xk1 ω) / N +
              c ^ 2 * Fxx rk1 (xk1 ω) / (2 * N ^ 2) +
              Fxx rk1 (xk1 ω) / (2 * N ^ 2) *
                (cbp.offspringVar * ((N * xk1 ω + c) * cbp.offspringMean⁻¹) +
                  cbp.offspringMean ^ 2 * cbp.controlVar (cbp.gen (k - 1) ω))) := by ring
        _ = g ω * _ := by rw [hkey]
        _ = _ := by rw [hpde, zero_div, zero_add]; ring
    rw [hL_eval]; simp_rw [hpde_simp]
    refine (abs_integral_le_integral_abs).trans ?_
    have hint_rem : Integrable (fun ω ↦ g ω * Fxx rk1 (xk1 ω) * ((a * c + c ^ 2 / 2) / N ^ 2 +
        cbp.offspringMean ^ 2 / (2 * N ^ 2) * cbp.controlVar (cbp.gen (k - 1) ω))) P := by
      have heq : (fun ω ↦ Hconst ω + Hquad ω *
          (cbp.offspringVar * cbp.controlMean (cbp.gen (k - 1) ω) +
            cbp.offspringMean ^ 2 * cbp.controlVar (cbp.gen (k - 1) ω))) =
          fun ω ↦ g ω * Fxx rk1 (xk1 ω) * ((a * c + c ^ 2 / 2) / N ^ 2 +
            cbp.offspringMean ^ 2 / (2 * N ^ 2) * cbp.controlVar (cbp.gen (k - 1) ω)) :=
        funext hpde_simp
      rw [← heq]; exact hHconst_int.add hint_ctrl_sum
    have hint_ν := hcrit.integrable_controlVar_gen_pred' k
    calc ∫ ω, |g ω * Fxx rk1 (xk1 ω) * ((a * c + c ^ 2 / 2) / N ^ 2 +
            cbp.offspringMean ^ 2 / (2 * N ^ 2) * cbp.controlVar (cbp.gen (k - 1) ω))| ∂P
        ≤ ∫ ω, ((lam ^ 2 * (a * c + c ^ 2 / 2)) / N ^ 2 +
            (lam ^ 2 * cbp.offspringMean ^ 2 / (2 * N ^ 2)) *
              cbp.controlVar (cbp.gen (k - 1) ω)) ∂P := by
          refine integral_mono hint_rem.abs
            ((integrable_const _).add (hint_ν.const_mul _)) fun ω ↦ ?_
          have hpos : 0 ≤ (a * c + c ^ 2 / 2) / N ^ 2 +
              cbp.offspringMean ^ 2 / (2 * N ^ 2) * cbp.controlVar (cbp.gen (k - 1) ω) :=
            add_nonneg (by positivity) (mul_nonneg (by positivity) (cbp.controlVar_nonneg _))
          rw [abs_mul, abs_mul, abs_of_nonneg hpos]
          have h1 : |g ω| * |Fxx rk1 (xk1 ω)| ≤ lam ^ 2 :=
            (mul_le_mul (hg_bd ω) (abs_deriv_deriv_fellerLaplaceSpaceTime_space_le ha hc hlam.le
              hrk1_le_u (hxk1_nn ω)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          exact (mul_le_mul_of_nonneg_right h1 hpos).trans_eq (by ring)
      _ = _ := by
          rw [integral_add (integrable_const _) (hint_ν.const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul]
  -- Pointwise bound on Rem (time Taylor + space Taylor + Fx/Fxx time shifts)
  have hint_sq : Integrable (fun ω ↦ ((hcrit.martingaleDiff k ω + c) / N) ^ 2) P := by
    have heq : (fun ω ↦ ((hcrit.martingaleDiff k ω + c) / N) ^ 2) =
        fun ω ↦ ((1 / N) * (hcrit.martingaleDiff k ω + c)) ^ 2 := funext fun _ ↦ by ring
    rw [heq]
    exact (((hcrit.memLp_martingaleDiff k).add (memLp_const c)).const_mul (1 / N)).integrable_sq
  have hint_ind : Integrable (fun ω ↦ (hcrit.martingaleDiff k ω) ^ 2 *
      Set.indicator {ω' | N * (θ / 2) < |hcrit.martingaleDiff k ω'|} 1 ω) P :=
    integrable_mul_indicator_one (hcrit.memLp_martingaleDiff k).integrable_sq
      (measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (hcrit.measurable_martingaleDiff k)))
  have hRem_bd : |∫ ω, Rem ω ∂P| ≤
      (2 * (a + c) ^ 2 * lam ^ 2 + c * (2 * a + c) * lam ^ 2) / N ^ 2 +
        ((3 * a + c) * lam ^ 3 / (2 * N) + (lam ^ 3 / 6) * θ) *
          (∫ ω, ((hcrit.martingaleDiff k ω + c) / N) ^ 2 ∂P) +
        (4 * lam ^ 2 / N ^ 2) *
          (∫ ω, (hcrit.martingaleDiff k ω) ^ 2 *
            Set.indicator {ω' | N * (θ / 2) < |hcrit.martingaleDiff k ω'|} 1 ω ∂P) := by
    refine (abs_integral_le_integral_abs).trans ?_
    have hint_c_sq : Integrable (fun ω ↦
        (2 * (a + c) ^ 2 * lam ^ 2 + c * (2 * a + c) * lam ^ 2) / N ^ 2 +
        ((3 * a + c) * lam ^ 3 / (2 * N) + (lam ^ 3 / 6) * θ) *
          ((hcrit.martingaleDiff k ω + c) / N) ^ 2) P :=
      (integrable_const _).add (hint_sq.const_mul _)
    calc ∫ ω, |Rem ω| ∂P
        ≤ ∫ ω, (((2 * (a + c) ^ 2 * lam ^ 2 + c * (2 * a + c) * lam ^ 2) / N ^ 2 +
            ((3 * a + c) * lam ^ 3 / (2 * N) + (lam ^ 3 / 6) * θ) *
              ((hcrit.martingaleDiff k ω + c) / N) ^ 2) +
            (4 * lam ^ 2 / N ^ 2) * ((hcrit.martingaleDiff k ω) ^ 2 *
              Set.indicator {ω' | N * (θ / 2) < |hcrit.martingaleDiff k ω'|} 1 ω)) ∂P := by
          refine integral_mono hint_Rem.abs (hint_c_sq.add (hint_ind.const_mul _)) fun ω ↦ ?_
          set p1 := F rk (xk1 ω) - F rk1 (xk1 ω) - Fr rk1 (xk1 ω) * (1 / N)
          set p2 := F rk (xk ω) - F rk (xk1 ω) - Fx rk (xk1 ω) * (xk ω - xk1 ω) -
            (1 / 2) * Fxx rk (xk1 ω) * (xk ω - xk1 ω) ^ 2
          set p3 := (Fx rk (xk1 ω) - Fx rk1 (xk1 ω)) * (c / N)
          set p4 := (1 / 2) * (Fxx rk (xk1 ω) - Fxx rk1 (xk1 ω)) * (xk ω - xk1 ω) ^ 2
          have hRem_eq : Rem ω = g ω * (p1 + p2 + p3 + p4) := by
            dsimp only [Rem, L, Hconst, Hlin, Hquad, p1, p2, p3, p4]; rw [hdx ω]; ring
          have hp1 : |p1| ≤ (2 * (a + c) ^ 2 * lam ^ 2) / N ^ 2 := by
            have ht := abs_fellerLaplaceSpaceTime_time_taylor_le ha hc hlam.le hrk1_le hrk_le_u
              (hxk1_nn ω)
            rw [hrk_sub] at ht; exact ht.trans_eq (by ring)
          have hp2 : |p2| ≤ (lam ^ 3 / 6) * θ * ((hcrit.martingaleDiff k ω + c) / N) ^ 2 +
              (4 * lam ^ 2 / N ^ 2) * ((hcrit.martingaleDiff k ω) ^ 2 *
                Set.indicator {ω' | N * (θ / 2) < |hcrit.martingaleDiff k ω'|} 1 ω) := by
            have hs := abs_fellerLaplaceSpaceTime_space_taylor_le ha hc hlam.le hrk_le_u
              (hxk1_nn ω) (hxk_nn ω)
            have hsp := min_space_taylor_split hlam.le hθ hN hc hcN (M := hcrit.martingaleDiff k ω)
            have hind : (if N * (θ / 2) < |hcrit.martingaleDiff k ω| then
                (hcrit.martingaleDiff k ω) ^ 2 else 0) =
                (hcrit.martingaleDiff k ω) ^ 2 *
                  Set.indicator {ω' | N * (θ / 2) < |hcrit.martingaleDiff k ω'|} 1 ω := by
              by_cases hm : N * (θ / 2) < |hcrit.martingaleDiff k ω| <;> simp [hm]
            rw [hind] at hsp; dsimp only [p2, F, Fx, Fxx]; rw [hdx ω] at hs ⊢; exact hs.trans hsp
          have hp3 : |p3| ≤ (c * (2 * a + c) * lam ^ 2) / N ^ 2 := by
            dsimp only [p3]; rw [abs_mul, abs_of_nonneg (div_nonneg hc hN.le)]
            have hd := abs_deriv_space_sub_time_le ha hc hlam.le hrk1_le hrk_le_u (hxk1_nn ω)
            rw [hrk_sub] at hd
            exact (mul_le_mul_of_nonneg_right hd (div_nonneg hc hN.le)).trans_eq (by ring)
          have hp4 : |p4| ≤ ((3 * a + c) * lam ^ 3 / (2 * N)) *
              ((hcrit.martingaleDiff k ω + c) / N) ^ 2 := by
            dsimp only [p4]
            rw [hdx ω, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
              abs_of_nonneg (sq_nonneg ((hcrit.martingaleDiff k ω + c) / N))]
            have hd := abs_deriv_deriv_space_sub_time_le ha hc hlam.le hrk1_le hrk_le_u (hxk1_nn ω)
            rw [hrk_sub] at hd
            exact (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hd (by norm_num)) (sq_nonneg _)).trans_eq (by ring)
          rw [hRem_eq, abs_mul]
          have hsum_le : |p1 + p2 + p3 + p4| ≤ |p1| + |p2| + |p3| + |p4| := by
            linarith [abs_add_le (p1 + p2 + p3) p4, abs_add_le (p1 + p2) p3, abs_add_le p1 p2]
          have halg : (2 * (a + c) ^ 2 * lam ^ 2) / N ^ 2 +
              ((lam ^ 3 / 6) * θ * ((hcrit.martingaleDiff k ω + c) / N) ^ 2 +
                (4 * lam ^ 2 / N ^ 2) * ((hcrit.martingaleDiff k ω) ^ 2 *
                  Set.indicator {ω' | N * (θ / 2) < |hcrit.martingaleDiff k ω'|} 1 ω)) +
              (c * (2 * a + c) * lam ^ 2) / N ^ 2 +
              ((3 * a + c) * lam ^ 3 / (2 * N)) * ((hcrit.martingaleDiff k ω + c) / N) ^ 2 =
              ((2 * (a + c) ^ 2 * lam ^ 2 + c * (2 * a + c) * lam ^ 2) / N ^ 2 +
                ((3 * a + c) * lam ^ 3 / (2 * N) + (lam ^ 3 / 6) * θ) *
                  ((hcrit.martingaleDiff k ω + c) / N) ^ 2) +
              (4 * lam ^ 2 / N ^ 2) * ((hcrit.martingaleDiff k ω) ^ 2 *
                Set.indicator {ω' | N * (θ / 2) < |hcrit.martingaleDiff k ω'|} 1 ω) := by ring
          exact (mul_le_mul (hg_bd ω) (by linarith) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = _ := by
          rw [integral_add hint_c_sq (hint_ind.const_mul _),
            integral_add (integrable_const _) (hint_sq.const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
  have hsplit : (fun ω ↦ g ω * (F rk (xk ω) - F rk1 (xk1 ω))) = fun ω ↦ Rem ω + L ω :=
    funext fun ω ↦ by dsimp only [Rem]; ring
  rw [hsplit, integral_add hint_Rem hint_L]
  have hsum_alg : (2 * (a + c) ^ 2 * lam ^ 2 + c * (2 * a + c) * lam ^ 2) / N ^ 2 +
      (lam ^ 2 * (a * c + c ^ 2 / 2)) / N ^ 2 =
      (2 * (a + c) ^ 2 * lam ^ 2 + c * (2 * a + c) * lam ^ 2 +
        lam ^ 2 * (a * c + c ^ 2 / 2)) / N ^ 2 := by ring
  linarith [abs_add_le (∫ ω, Rem ω ∂P) (∫ ω, L ω ∂P)]

private lemma exists_uniform_bound_sum_delta_sq (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] (u : ℝ≥0) :
    ∃ CΔ : ℝ, 0 ≤ CΔ ∧ ∀ n : ℕ,
      ∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * (u : ℝ)⌋₊,
        ∫ ω, ((hcrit.martingaleDiff k ω + hcrit.α) / ((n : ℝ) + 1)) ^ 2 ∂P ≤ CΔ := by
  obtain ⟨M₁, M₂, hM₁, hM₂, hM⟩ := hcrit.integral_martingaleDiff_sq_le
  refine ⟨(u : ℝ) * (2 * M₁ + 2 * hcrit.α ^ 2 + 2 * M₂ * (u : ℝ)), by positivity, fun n ↦ ?_⟩
  let N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by dsimp only [N]; positivity
  have hN1 : 1 ≤ N := by dsimp only [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let ku : ℕ := ⌊N * (u : ℝ)⌋₊
  have hku_le : (ku : ℝ) ≤ N * (u : ℝ) := Nat.floor_le (mul_nonneg hN.le (NNReal.coe_nonneg u))
  have hterm : ∀ k ∈ Finset.Icc 1 ku,
      ∫ ω, ((hcrit.martingaleDiff k ω + hcrit.α) / N) ^ 2 ∂P ≤
        (2 * M₁ + 2 * hcrit.α ^ 2 + 2 * M₂ * (N * (u : ℝ))) / N ^ 2 := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hku' : (k : ℝ) ≤ N * (u : ℝ) :=
      ((Nat.cast_le (α := ℝ)).mpr (Finset.mem_Icc.mp hk).2).trans hku_le
    have hpt : ∀ ω, ((hcrit.martingaleDiff k ω + hcrit.α) / N) ^ 2 ≤
        (2 / N ^ 2) * (hcrit.martingaleDiff k ω) ^ 2 + (2 * hcrit.α ^ 2) / N ^ 2 := fun ω ↦ by
      rw [div_pow]
      have hdiv := div_le_div_of_nonneg_right
        (show (hcrit.martingaleDiff k ω + hcrit.α) ^ 2 ≤
          2 * (hcrit.martingaleDiff k ω) ^ 2 + 2 * hcrit.α ^ 2 by
            nlinarith [sq_nonneg (hcrit.martingaleDiff k ω - hcrit.α)]) (sq_nonneg N)
      linarith [show (2 * (hcrit.martingaleDiff k ω) ^ 2 + 2 * hcrit.α ^ 2) / N ^ 2 =
        (2 / N ^ 2) * (hcrit.martingaleDiff k ω) ^ 2 + (2 * hcrit.α ^ 2) / N ^ 2 by ring]
    have hint_l : Integrable (fun ω ↦ ((hcrit.martingaleDiff k ω + hcrit.α) / N) ^ 2) P := by
      have heq : (fun ω ↦ ((hcrit.martingaleDiff k ω + hcrit.α) / N) ^ 2) =
          fun ω ↦ ((1 / N) * (hcrit.martingaleDiff k ω + hcrit.α)) ^ 2 := funext fun _ ↦ by ring
      rw [heq]
      exact (((hcrit.memLp_martingaleDiff k).add (memLp_const hcrit.α)).const_mul
        (1 / N)).integrable_sq
    calc ∫ ω, ((hcrit.martingaleDiff k ω + hcrit.α) / N) ^ 2 ∂P
        ≤ ∫ ω, ((2 / N ^ 2) * (hcrit.martingaleDiff k ω) ^ 2 + (2 * hcrit.α ^ 2) / N ^ 2) ∂P :=
          integral_mono hint_l
            (((hcrit.memLp_martingaleDiff k).integrable_sq.const_mul _).add (integrable_const _))
            hpt
      _ = (2 / N ^ 2) * (∫ ω, (hcrit.martingaleDiff k ω) ^ 2 ∂P) + (2 * hcrit.α ^ 2) / N ^ 2 := by
          rw [integral_add ((hcrit.memLp_martingaleDiff k).integrable_sq.const_mul _)
            (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
      _ ≤ (2 / N ^ 2) * (M₁ + M₂ * ((k - 1 : ℕ) : ℝ)) + (2 * hcrit.α ^ 2) / N ^ 2 := by
          gcongr; exact hM k hk1
      _ ≤ (2 * M₁ + 2 * hcrit.α ^ 2 + 2 * M₂ * (N * (u : ℝ))) / N ^ 2 := by
          have hksub : ((k - 1 : ℕ) : ℝ) ≤ N * (u : ℝ) :=
            ((Nat.cast_le (α := ℝ)).mpr (Nat.sub_le k 1)).trans hku'
          have hdiv := div_le_div_of_nonneg_right
            (show 2 * (M₁ + M₂ * ((k - 1 : ℕ) : ℝ)) + 2 * hcrit.α ^ 2 ≤
              2 * M₁ + 2 * hcrit.α ^ 2 + 2 * M₂ * (N * (u : ℝ)) by nlinarith) (sq_nonneg N)
          linarith [show (2 * (M₁ + M₂ * ((k - 1 : ℕ) : ℝ)) + 2 * hcrit.α ^ 2) / N ^ 2 =
            (2 / N ^ 2) * (M₁ + M₂ * ((k - 1 : ℕ) : ℝ)) + (2 * hcrit.α ^ 2) / N ^ 2 by ring]
  calc ∑ k ∈ Finset.Icc 1 ku, ∫ ω, ((hcrit.martingaleDiff k ω + hcrit.α) / N) ^ 2 ∂P
      ≤ ∑ _ ∈ Finset.Icc 1 ku, (2 * M₁ + 2 * hcrit.α ^ 2 + 2 * M₂ * (N * (u : ℝ))) / N ^ 2 :=
        Finset.sum_le_sum hterm
    _ = (ku : ℝ) * ((2 * M₁ + 2 * hcrit.α ^ 2 + 2 * M₂ * (N * (u : ℝ))) / N ^ 2) := by
        simp [Nat.card_Icc]
    _ ≤ (N * (u : ℝ)) * ((2 * M₁ + 2 * hcrit.α ^ 2 + 2 * M₂ * (N * (u : ℝ))) / N ^ 2) := by gcongr
    _ ≤ (u : ℝ) * (2 * M₁ + 2 * hcrit.α ^ 2 + 2 * M₂ * (u : ℝ)) := by
        rw [show (N * (u : ℝ)) * ((2 * M₁ + 2 * hcrit.α ^ 2 + 2 * M₂ * (N * (u : ℝ))) / N ^ 2) =
            (u : ℝ) * ((2 * M₁ + 2 * hcrit.α ^ 2) / N + 2 * M₂ * (u : ℝ)) by field_simp [hN.ne']]
        have hdiv : (2 * M₁ + 2 * hcrit.α ^ 2) / N ≤ 2 * M₁ + 2 * hcrit.α ^ 2 :=
          div_le_self (by positivity) hN1
        gcongr

private lemma sum_Icc_sub_succ {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc (a + 1) b, (f k - f (k - 1)) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
  | succ m hm ih =>
    have hsplit : Finset.Icc (a + 1) (m + 1) = insert (m + 1) (Finset.Icc (a + 1) m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring

/-! ### 4. Main discrete Feller exponential martingale limit theorem -/

/-- **Discrete-to-continuous Feller exponential martingale limit**: for any critical CBP and any
finite past grid $t_1, \dots, t_r \le s \le u$, nonnegative weights $m_i \ge 0$, and $\lambda > 0$,
$$E\Bigl[e^{-\sum_i m_i W_{n+1}(t_i)} \bigl(e^{-\lambda W_{n+1}(u)} -
\Phi_{a,c}(u - s, \lambda)\, e^{-\psi_a(u - s, \lambda) W_{n+1}(s)}\bigr)\Bigr] \to 0$$
as $n \to \infty$, where $a = \frac{\sigma^2}{2m}$ and $c = \alpha$. -/
theorem tendsto_integral_fellerExpMartingale_diff (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] (r : ℕ) (t : Fin r → ℝ≥0) (s u : ℝ≥0) (hsu : s ≤ u)
    (lam : ℝ) (hlam : 0 < lam) (m : Fin r → ℝ) (hti : ∀ i, t i ≤ s) (hm : ∀ i, 0 ≤ m i) :
    let a := cbp.offspringVar * cbp.offspringMean⁻¹ / 2
    let c := hcrit.α
    Tendsto (fun n : ℕ ↦
      ∫ ω, Real.exp (- ∑ i, m i * cbp.rescaledStepProcess n ω (t i)) *
          (Real.exp (-lam * cbp.rescaledStepProcess n ω u) -
            fellerLaplaceFactor a c ((u : ℝ) - s) lam *
              Real.exp (-fellerLaplacePsi a ((u : ℝ) - s) lam *
                cbp.rescaledStepProcess n ω s)) ∂P)
      atTop (𝓝 0) := by
  intro a c
  have ha : 0 ≤ a := div_nonneg
    (mul_nonneg cbp.offspringVar_nonneg (inv_nonneg.mpr hcrit.offspringMean_pos.le)) zero_le_two
  have hc : 0 ≤ c := hcrit.α_pos.le
  obtain ⟨CΔ, hCΔ_nn, hCΔ⟩ := hcrit.exists_uniform_bound_sum_delta_sq u
  let F : ℝ → ℝ → ℝ := fellerLaplaceSpaceTime a c (u : ℝ) lam
  let C_inv : ℝ := 2 * (a + c) * lam +
    (u : ℝ) * (2 * (a + c) ^ 2 * lam ^ 2 + c * (2 * a + c) * lam ^ 2 +
      lam ^ 2 * (a * c + c ^ 2 / 2)) + ((3 * a + c) * lam ^ 3 / 2) * CΔ
  let C_θ : ℝ := (lam ^ 3 / 6) * CΔ
  have hCθ_nn : 0 ≤ C_θ := by dsimp only [C_θ]; positivity
  rw [Metric.tendsto_atTop]; intro ε hε
  let θ : ℝ := ε / (2 * (C_θ + 1))
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have hCθ_lt : C_θ * θ < ε / 2 := by
    dsimp only [θ]
    rw [show C_θ * (ε / (2 * (C_θ + 1))) = (ε / 2) * (C_θ / (C_θ + 1)) by
      field_simp [show C_θ + 1 ≠ 0 by linarith]]
    have h2 : C_θ / (C_θ + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    nlinarith
  let rem : ℕ → ℝ := fun n ↦ C_inv * (1 / ((n : ℝ) + 1)) +
    (lam ^ 2 * cbp.offspringMean ^ 2 / 2) * (∫ ω, (1 / ((n : ℝ) + 1) ^ 2) *
      (∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * (u : ℝ)⌋₊, cbp.controlVar (cbp.gen (k - 1) ω)) ∂P) +
    (4 * lam ^ 2) * (∫ ω, (1 / ((n : ℝ) + 1) ^ 2) *
      (∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * (u : ℝ)⌋₊, (hcrit.martingaleDiff k ω) ^ 2 *
        Set.indicator {ω' | ((n : ℝ) + 1) * (θ / 2) < |hcrit.martingaleDiff k ω'|} 1 ω) ∂P)
  have hrem_tend : Tendsto rem atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ C_inv * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C_inv
    have h2 := (hcrit.tendsto_expectation_sum_controlVar_div_sq
      (NNReal.coe_nonneg u)).const_mul (lam ^ 2 * cbp.offspringMean ^ 2 / 2)
    have h3 := (hcrit.tendsto_expectation_martingaleDiff_sq_indicator
      (NNReal.coe_nonneg u) (half_pos hθ)).const_mul (4 * lam ^ 2)
    simpa [rem] using (h1.add h2).add h3
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hrem_tend) (ε / 2) (half_pos hε)
  refine ⟨max N₁ ⌈2 * c / θ⌉₊, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : ⌈2 * c / θ⌉₊ ≤ n := (le_max_right _ _).trans hn
  let N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by dsimp only [N]; positivity
  have hcN : c ≤ N * (θ / 2) := by
    have h1 : 2 * c / θ ≤ (n : ℝ) := (Nat.le_ceil _).trans ((Nat.cast_le (α := ℝ)).mpr hn2)
    have h2 : 2 * c ≤ (n : ℝ) * θ := (div_le_iff₀ hθ).mp h1
    dsimp only [N]; nlinarith
  let ks : ℕ := ⌊N * (s : ℝ)⌋₊
  let ku : ℕ := ⌊N * (u : ℝ)⌋₊
  have hks_le_ku : ks ≤ ku :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hsu) hN.le)
  have hku_le : (ku : ℝ) ≤ N * (u : ℝ) := Nat.floor_le (mul_nonneg hN.le (NNReal.coe_nonneg u))
  let g : Ω → ℝ := fun ω ↦ Real.exp (- ∑ i, m i * cbp.rescaledStepProcess n ω (t i))
  have hg_meas : Measurable[cbp.natFiltration ks] g := measurable_pastExp hti n
  have hg_mΩ : StronglyMeasurable g := hg_meas.stronglyMeasurable.mono (cbp.natFiltration.le ks)
  have hg_bd : ∀ ω, |g ω| ≤ 1 := fun ω ↦ by
    dsimp only [g]; rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hm i) (cbp.rescaledStepProcess_nonneg n ω (t i)))
  let x : ℕ → Ω → ℝ := fun k ω ↦ (1 / N) * cbp.genReal k ω
  have hx_nn : ∀ k ω, 0 ≤ x k ω := fun k ω ↦ mul_nonneg (by positivity) (cbp.genReal_nonneg k ω)
  have hint_bd : ∀ (r₁ r₂ : ℝ) (j₁ j₂ : ℕ), r₁ ≤ (u : ℝ) → r₂ ≤ (u : ℝ) →
      Integrable (fun ω ↦ g ω * (F r₁ (x j₁ ω) - F r₂ (x j₂ ω))) P := fun r₁ r₂ j₁ j₂ hr₁ hr₂ ↦ by
    have hm1 := (measurable_feller_derivs (cbp := cbp) (c := c) ha hlam.le hr₁ N j₁).1
    have hm2 := (measurable_feller_derivs (cbp := cbp) (c := c) ha hlam.le hr₂ N j₂).1
    refine integrable_of_bounded (B := 2) (hg_mΩ.mul
      ((hm1.stronglyMeasurable.mono (cbp.natFiltration.le j₁)).sub
        (hm2.stronglyMeasurable.mono (cbp.natFiltration.le j₂)))) fun ω ↦ ?_
    rw [abs_mul]
    have h1 := abs_fellerLaplaceSpaceTime_le (x := x j₁ ω) ha hc hlam.le hr₁ (hx_nn j₁ ω)
    have h2 := abs_fellerLaplaceSpaceTime_le (x := x j₂ ω) ha hc hlam.le hr₂ (hx_nn j₂ ω)
    exact (mul_le_mul (hg_bd ω) (by linarith [abs_sub (F r₁ (x j₁ ω)) (F r₂ (x j₂ ω))])
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hbd_time : ∀ (r₁ r₂ : ℝ) (j : ℕ), r₁ ≤ r₂ → r₂ ≤ (u : ℝ) → r₂ - r₁ ≤ 1 / N →
      |∫ ω, g ω * (F r₂ (x j ω) - F r₁ (x j ω)) ∂P| ≤ (a + c) * lam * (1 / N) :=
    fun r₁ r₂ j hr₁₂ hr₂u hsub ↦ by
      refine (abs_integral_le_integral_abs).trans ?_
      calc ∫ ω, |g ω * (F r₂ (x j ω) - F r₁ (x j ω))| ∂P
          ≤ ∫ _, (a + c) * lam * (1 / N) ∂P := by
            refine integral_mono (hint_bd r₂ r₁ j j hr₂u (hr₁₂.trans hr₂u)).abs
              (integrable_const _) fun ω ↦ ?_
            rw [abs_mul]
            have hd := (abs_fellerLaplaceSpaceTime_sub_time_le ha hc hlam.le hr₁₂ hr₂u
              (hx_nn j ω)).trans (mul_le_mul_of_nonneg_left hsub (by positivity))
            exact (mul_le_mul (hg_bd ω) hd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        _ = (a + c) * lam * (1 / N) := by simp
  have hrks_le_s : (ks : ℝ) / N ≤ (s : ℝ) := by
    rw [div_le_iff₀ hN]; linarith [Nat.floor_le (mul_nonneg hN.le (NNReal.coe_nonneg s))]
  have hrku_le_u : (ku : ℝ) / N ≤ (u : ℝ) := by rw [div_le_iff₀ hN]; linarith
  have hs_sub : (s : ℝ) - (ks : ℝ) / N ≤ 1 / N := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN]; linarith [Nat.lt_floor_add_one (N * (s : ℝ))]
  have hu_sub : (u : ℝ) - (ku : ℝ) / N ≤ 1 / N := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN]; linarith [Nat.lt_floor_add_one (N * (u : ℝ))]
  have htarget_eq : (fun ω ↦ Real.exp (- ∑ i, m i * cbp.rescaledStepProcess n ω (t i)) *
        (Real.exp (-lam * cbp.rescaledStepProcess n ω u) -
          fellerLaplaceFactor a c ((u : ℝ) - s) lam *
            Real.exp (-fellerLaplacePsi a ((u : ℝ) - s) lam *
              cbp.rescaledStepProcess n ω s))) =
      fun ω ↦ (g ω * (F (u : ℝ) (x ku ω) - F ((ku : ℝ) / N) (x ku ω)) -
          g ω * (F (s : ℝ) (x ks ω) - F ((ks : ℝ) / N) (x ks ω))) +
        ∑ k ∈ Finset.Icc (ks + 1) ku,
          g ω * (F ((k : ℝ) / N) (x k ω) - F (((k - 1 : ℕ) : ℝ) / N) (x (k - 1) ω)) := by
    ext ω
    rw [← Finset.mul_sum, sum_Icc_sub_succ (f := fun k ↦ F ((k : ℝ) / N) (x k ω)) hks_le_ku]
    have hFu : F (u : ℝ) (x ku ω) = Real.exp (-lam * cbp.rescaledStepProcess n ω u) := by
      dsimp only [F, x, ku, N]; rw [fellerLaplaceSpaceTime_self, cbp.rescaledStepProcess_apply]
    have hFs : F (s : ℝ) (x ks ω) = fellerLaplaceFactor a c ((u : ℝ) - s) lam *
        Real.exp (-fellerLaplacePsi a ((u : ℝ) - s) lam * cbp.rescaledStepProcess n ω s) := by
      dsimp only [F, x, ks, N]; rw [fellerLaplaceSpaceTime_apply, cbp.rescaledStepProcess_apply]
    rw [hFu, hFs]; ring
  have hint_steps : ∀ k ∈ Finset.Icc (ks + 1) ku,
      Integrable (fun ω ↦ g ω *
        (F ((k : ℝ) / N) (x k ω) - F (((k - 1 : ℕ) : ℝ) / N) (x (k - 1) ω))) P := fun k hk ↦ by
    have hk_le : (k : ℝ) / N ≤ (u : ℝ) := by
      rw [div_le_iff₀ hN]
      have : (k : ℝ) ≤ (ku : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2
      linarith
    have hk1_le : ((k - 1 : ℕ) : ℝ) / N ≤ (u : ℝ) :=
      (div_le_div_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr (Nat.sub_le k 1)) hN.le).trans hk_le
    exact hint_bd _ _ _ _ hk_le hk1_le
  have hint_bu := hint_bd (u : ℝ) ((ku : ℝ) / N) ku ku le_rfl hrku_le_u
  have hint_bs := hint_bd (s : ℝ) ((ks : ℝ) / N) ks ks (NNReal.coe_le_coe.mpr hsu)
    (hrks_le_s.trans (NNReal.coe_le_coe.mpr hsu))
  have hint_bsub : Integrable (fun ω ↦ g ω * (F (u : ℝ) (x ku ω) - F ((ku : ℝ) / N) (x ku ω)) -
      g ω * (F (s : ℝ) (x ks ω) - F ((ks : ℝ) / N) (x ks ω))) P := hint_bu.sub hint_bs
  rw [htarget_eq, integral_add hint_bsub (integrable_finsetSum _ hint_steps),
    integral_sub hint_bu hint_bs, integral_finsetSum _ hint_steps]
  have hbu_le := hbd_time ((ku : ℝ) / N) (u : ℝ) ku hrku_le_u le_rfl hu_sub
  have hbs_le := hbd_time ((ks : ℝ) / N) (s : ℝ) ks hrks_le_s (NNReal.coe_le_coe.mpr hsu) hs_sub
  have hsub_icc : Finset.Icc (ks + 1) ku ⊆ Finset.Icc 1 ku := fun k hk ↦
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega, (Finset.mem_Icc.mp hk).2⟩
  have hstep_sum : |∑ k ∈ Finset.Icc (ks + 1) ku,
        ∫ ω, g ω * (F ((k : ℝ) / N) (x k ω) - F (((k - 1 : ℕ) : ℝ) / N) (x (k - 1) ω)) ∂P| ≤
      ∑ k ∈ Finset.Icc 1 ku,
        ((2 * (a + c) ^ 2 * lam ^ 2 + c * (2 * a + c) * lam ^ 2 +
            lam ^ 2 * (a * c + c ^ 2 / 2)) / N ^ 2 +
          ((3 * a + c) * lam ^ 3 / (2 * N) + (lam ^ 3 / 6) * θ) *
            (∫ ω, ((hcrit.martingaleDiff k ω + c) / N) ^ 2 ∂P) +
          (lam ^ 2 * cbp.offspringMean ^ 2 / (2 * N ^ 2)) *
            (∫ ω, cbp.controlVar (cbp.gen (k - 1) ω) ∂P) +
          (4 * lam ^ 2 / N ^ 2) *
            (∫ ω, (hcrit.martingaleDiff k ω) ^ 2 *
              Set.indicator {ω' | N * (θ / 2) < |hcrit.martingaleDiff k ω'|} 1 ω ∂P)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun k hk ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_icc fun k _ _ ↦ by
        have h1 : 0 ≤ ∫ ω, ((hcrit.martingaleDiff k ω + c) / N) ^ 2 ∂P :=
          integral_nonneg fun _ ↦ sq_nonneg _
        have h2 : 0 ≤ ∫ ω, cbp.controlVar (cbp.gen (k - 1) ω) ∂P :=
          integral_nonneg fun _ ↦ cbp.controlVar_nonneg _
        have h3 : 0 ≤ ∫ ω, (hcrit.martingaleDiff k ω) ^ 2 *
            Set.indicator {ω' | N * (θ / 2) < |hcrit.martingaleDiff k ω'|} 1 ω ∂P :=
          integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _)
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        positivity)
    have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hks_le : ks ≤ k - 1 := by have := (Finset.mem_Icc.mp hk).1; omega
    exact hcrit.abs_integral_step_le hlam hθ hk1 (Finset.mem_Icc.mp hk).2
      (hg_meas.mono (cbp.natFiltration.mono hks_le) le_rfl) hg_bd hcN
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hstep_sum
  have hpiece1 : ∑ _ ∈ Finset.Icc 1 ku,
      (2 * (a + c) ^ 2 * lam ^ 2 + c * (2 * a + c) * lam ^ 2 +
        lam ^ 2 * (a * c + c ^ 2 / 2)) / N ^ 2 ≤
      (u : ℝ) * (2 * (a + c) ^ 2 * lam ^ 2 + c * (2 * a + c) * lam ^ 2 +
        lam ^ 2 * (a * c + c ^ 2 / 2)) * (1 / N) := by
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hku_le (by positivity)).trans_eq (by field_simp [hN.ne'])
  have hpiece2 : ((3 * a + c) * lam ^ 3 / (2 * N) + (lam ^ 3 / 6) * θ) *
      (∑ k ∈ Finset.Icc 1 ku, ∫ ω, ((hcrit.martingaleDiff k ω + c) / N) ^ 2 ∂P) ≤
      ((3 * a + c) * lam ^ 3 / 2) * CΔ * (1 / N) + C_θ * θ :=
    (mul_le_mul_of_nonneg_left (hCΔ n) (by positivity)).trans_eq (by dsimp only [C_θ]; ring)
  have hpiece3 : (lam ^ 2 * cbp.offspringMean ^ 2 / (2 * N ^ 2)) *
      (∑ k ∈ Finset.Icc 1 ku, ∫ ω, cbp.controlVar (cbp.gen (k - 1) ω) ∂P) =
      (lam ^ 2 * cbp.offspringMean ^ 2 / 2) * (∫ ω, (1 / N ^ 2) *
        (∑ k ∈ Finset.Icc 1 ku, cbp.controlVar (cbp.gen (k - 1) ω)) ∂P) := by
    rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hcrit.integrable_controlVar_gen_pred' k]
    ring
  have hpiece4 : (4 * lam ^ 2 / N ^ 2) *
      (∑ k ∈ Finset.Icc 1 ku, ∫ ω, (hcrit.martingaleDiff k ω) ^ 2 *
        Set.indicator {ω' | N * (θ / 2) < |hcrit.martingaleDiff k ω'|} 1 ω ∂P) =
      (4 * lam ^ 2) * (∫ ω, (1 / N ^ 2) *
        (∑ k ∈ Finset.Icc 1 ku, (hcrit.martingaleDiff k ω) ^ 2 *
          Set.indicator {ω' | N * (θ / 2) < |hcrit.martingaleDiff k ω'|} 1 ω) ∂P) := by
    have hint_ind : ∀ k ∈ Finset.Icc 1 ku, Integrable (fun ω ↦ (hcrit.martingaleDiff k ω) ^ 2 *
        Set.indicator {ω' | N * (θ / 2) < |hcrit.martingaleDiff k ω'|} 1 ω) P := fun k _ ↦
      integrable_mul_indicator_one (hcrit.memLp_martingaleDiff k).integrable_sq
        (measurableSet_lt measurable_const
          (continuous_abs.measurable.comp (hcrit.measurable_martingaleDiff k)))
    rw [integral_const_mul, integral_finsetSum _ hint_ind]
    ring
  have hrem_lt : rem n < ε / 2 := by
    have hd := hN₁ n hn1; rw [Real.dist_eq, sub_zero] at hd; exact (le_abs_self _).trans_lt hd
  have htri_all := abs_add_le
    ((∫ ω, g ω * (F (u : ℝ) (x ku ω) - F ((ku : ℝ) / N) (x ku ω)) ∂P) -
      (∫ ω, g ω * (F (s : ℝ) (x ks ω) - F ((ks : ℝ) / N) (x ks ω)) ∂P))
    (∑ k ∈ Finset.Icc (ks + 1) ku,
      ∫ ω, g ω * (F ((k : ℝ) / N) (x k ω) - F (((k - 1 : ℕ) : ℝ) / N) (x (k - 1) ω)) ∂P)
  have htri_b := abs_sub
    (∫ ω, g ω * (F (u : ℝ) (x ku ω) - F ((ku : ℝ) / N) (x ku ω)) ∂P)
    (∫ ω, g ω * (F (s : ℝ) (x ks ω) - F ((ks : ℝ) / N) (x ks ω)) ∂P)
  have htot : (a + c) * lam * (1 / N) + (a + c) * lam * (1 / N) +
      ((u : ℝ) * (2 * (a + c) ^ 2 * lam ^ 2 + c * (2 * a + c) * lam ^ 2 +
        lam ^ 2 * (a * c + c ^ 2 / 2)) * (1 / N) +
      (((3 * a + c) * lam ^ 3 / 2) * CΔ * (1 / N) + C_θ * θ) +
      (lam ^ 2 * cbp.offspringMean ^ 2 / 2) * (∫ ω, (1 / N ^ 2) *
        (∑ k ∈ Finset.Icc 1 ku, cbp.controlVar (cbp.gen (k - 1) ω)) ∂P) +
      (4 * lam ^ 2) * (∫ ω, (1 / N ^ 2) *
        (∑ k ∈ Finset.Icc 1 ku, (hcrit.martingaleDiff k ω) ^ 2 *
          Set.indicator {ω' | N * (θ / 2) < |hcrit.martingaleDiff k ω'|} 1 ω) ∂P)) =
      rem n + C_θ * θ := by dsimp only [rem, C_inv, N, ku]; ring
  linarith

/-! ### 5. Subsequential Feller identity and full weak convergence of $W_{n+1}$ -/

private lemma tendsto_integral_of_tendsto_of_ae_continuousAt'
    {μs : ℕ → ProbabilityMeasure (SkorokhodSpace ℝ)} {ν : ProbabilityMeasure (SkorokhodSpace ℝ)}
    (hlim : Tendsto μs atTop (𝓝 ν)) {f : SkorokhodSpace ℝ → ℝ} {M : ℝ}
    (hf_meas : Measurable f) (hf_bd : ∀ x, |f x| ≤ M)
    (hf_cont : ∀ᵐ x ∂(ν : Measure (SkorokhodSpace ℝ)), ContinuousAt f x) :
    Tendsto (fun j ↦ ∫ x, f x ∂(μs j : Measure (SkorokhodSpace ℝ))) atTop
      (𝓝 (∫ x, f x ∂(ν : Measure (SkorokhodSpace ℝ)))) := by
  let _ : PseudoMetricSpace (SkorokhodSpace ℝ) :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric (SkorokhodSpace ℝ)
  have hmap : Tendsto (fun j ↦ (μs j).map f) atTop (𝓝 (ν.map f)) :=
    ProbabilityMeasure.tendsto_map_seq_of_ae_tendsto (Φn := fun _ ↦ f) (Φ := f) hlim
      (fun _ ↦ hf_meas.aemeasurable) hf_meas.aemeasurable
      (hf_cont.mono fun x hx u hu ↦ hx.tendsto.comp hu)
  let clamp : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun y : ℝ ↦ max (-M) (min M y),
        continuous_const.max (continuous_const.min continuous_id)⟩ (2 * M) fun y₁ y₂ ↦ by
      change |max (-M) (min M y₁) - max (-M) (min M y₂)| ≤ 2 * M
      have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hf_bd 0)
      rw [abs_le]
      exact ⟨by linarith [le_max_left (-M) (min M y₁),
          max_le (by linarith : -M ≤ M) (min_le_left M y₂)],
        by linarith [le_max_left (-M) (min M y₂),
          max_le (by linarith : -M ≤ M) (min_le_left M y₁)]⟩
  have hclamp_eq : ∀ x, clamp (f x) = f x := fun x ↦ by
    have hbd := abs_le.mp (hf_bd x)
    change max (-M) (min M (f x)) = f x; rw [min_eq_right hbd.2, max_eq_right hbd.1]
  have hrew : ∀ (μ : ProbabilityMeasure (SkorokhodSpace ℝ)),
      ∫ y, clamp y ∂((μ.map f : ProbabilityMeasure ℝ) : Measure ℝ) =
        ∫ x, f x ∂(μ : Measure (SkorokhodSpace ℝ)) := fun μ ↦ by
    rw [ProbabilityMeasure.toMeasure_map, integral_map hf_meas.aemeasurable
      clamp.continuous.aestronglyMeasurable]; simp_rw [hclamp_eq]
  simpa only [hrew] using (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hmap) clamp

/-- **Subsequential limit Feller exponential transition identity**: every subsequential weak limit
$\nu$ of `cbp.rescaledStepProcess` in `SkorokhodSpace ℝ` satisfies the Feller exponential
transition identity with diffusion parameter $a = \sigma^2 m^{-1} / 2$ and drift $c = \alpha$. -/
theorem fellerExpIdentity_of_tendsto_rescaledStepProcess (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {ν : ProbabilityMeasure (SkorokhodSpace ℝ)}
    (hlim : Tendsto (fun j ↦
      @Measure.toProbabilityMeasure _ _ (P.map (cbp.rescaledStepProcess (φ j)))
        ((Measure.isProbabilityMeasure_map_iff
          (cbp.measurable_rescaledStepProcess (φ j)).aemeasurable).mpr inferInstance))
      atTop (𝓝 ν)) :
    ∀ (r : ℕ) (t : Fin r → ℝ≥0) (s u : ℝ≥0) (lam : ℝ) (m : Fin r → ℝ),
      s ≤ u → 0 < lam → (∀ i, t i ≤ s) → (∀ i, 0 ≤ m i) →
      ∫ x, Real.exp (- ∑ i, m i * x (t i)) * Real.exp (-lam * x u)
          ∂(ν : Measure (SkorokhodSpace ℝ)) =
        fellerLaplaceFactor (cbp.offspringVar * cbp.offspringMean⁻¹ / 2) hcrit.α
            ((u : ℝ) - s) lam *
          ∫ x, Real.exp (- ∑ i, m i * x (t i)) *
            Real.exp (-fellerLaplacePsi (cbp.offspringVar * cbp.offspringMean⁻¹ / 2)
              ((u : ℝ) - s) lam * x s) ∂(ν : Measure (SkorokhodSpace ℝ)) := by
  intro r t s u lam m hsu hlam hti hm
  obtain ⟨hcont, _, hnonneg⟩ :=
    hcrit.ae_continuous_nonneg_zero_of_tendsto_rescaledStepProcess hφ hlim
  let a : ℝ := cbp.offspringVar * cbp.offspringMean⁻¹ / 2
  let c : ℝ := hcrit.α
  have ha : 0 ≤ a := div_nonneg
    (mul_nonneg cbp.offspringVar_nonneg (inv_nonneg.mpr hcrit.offspringMean_pos.le)) zero_le_two
  have hus : 0 ≤ (u : ℝ) - (s : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hsu)
  let Φ : ℝ := fellerLaplaceFactor a c ((u : ℝ) - s) lam
  let ψ : ℝ := fellerLaplacePsi a ((u : ℝ) - s) lam
  have hΦ_nn : 0 ≤ Φ := (fellerLaplaceFactor_pos ha hus hlam.le).le
  have hΦ_le : Φ ≤ 1 := fellerLaplaceFactor_le_one ha hcrit.α_pos.le hus hlam.le
  have hψ_nn : 0 ≤ ψ := fellerLaplacePsi_nonneg ha hus hlam.le
  let f₁ : SkorokhodSpace ℝ → ℝ := fun x ↦
    Real.exp (- ∑ i, m i * max (x (t i)) 0) * Real.exp (-lam * max (x u) 0)
  let f₂ : SkorokhodSpace ℝ → ℝ := fun x ↦
    Real.exp (- ∑ i, m i * max (x (t i)) 0) * Real.exp (-ψ * max (x s) 0)
  let f : SkorokhodSpace ℝ → ℝ := fun x ↦ f₁ x - Φ * f₂ x
  have hpast_meas : Measurable (fun x : SkorokhodSpace ℝ ↦
      Real.exp (- ∑ i, m i * max (x (t i)) 0)) :=
    Real.continuous_exp.measurable.comp (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul ((SkorokhodSpace.measurable_eval (t i)).max measurable_const)).neg
  have hf₁_meas : Measurable f₁ := hpast_meas.mul (Real.continuous_exp.measurable.comp
    (measurable_const.mul ((SkorokhodSpace.measurable_eval u).max measurable_const)))
  have hf₂_meas : Measurable f₂ := hpast_meas.mul (Real.continuous_exp.measurable.comp
    (measurable_const.mul ((SkorokhodSpace.measurable_eval s).max measurable_const)))
  have hf_meas : Measurable f := hf₁_meas.sub (measurable_const.mul hf₂_meas)
  have hprod_bd : ∀ (v : ℝ) (τ : ℝ≥0), 0 ≤ v → ∀ x : SkorokhodSpace ℝ,
      |Real.exp (- ∑ i, m i * max (x (t i)) 0) * Real.exp (-v * max (x τ) 0)| ≤ 1 :=
    fun v τ hv x ↦ by
      rw [abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
      have h1 : Real.exp (- ∑ i, m i * max (x (t i)) 0) ≤ 1 := Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hm i) (le_max_right _ _)))
      have h2 : Real.exp (-v * max (x τ) 0) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [le_max_right (x τ) 0])
      exact (mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one).trans_eq (mul_one _)
  have hf₁_bd : ∀ x, |f₁ x| ≤ 1 := hprod_bd lam u hlam.le
  have hf₂_bd : ∀ x, |f₂ x| ≤ 1 := hprod_bd ψ s hψ_nn
  have hf_bd : ∀ x, |f x| ≤ 2 := fun x ↦ by
    dsimp only [f]
    have h2 : |Φ * f₂ x| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hΦ_nn]
      exact (mul_le_mul hΦ_le (hf₂_bd x) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
    linarith [abs_sub (f₁ x) (Φ * f₂ x), hf₁_bd x]
  have hf_cont : ∀ᵐ x ∂(ν : Measure (SkorokhodSpace ℝ)), ContinuousAt f x := by
    refine hcont.mono fun x hx ↦ ?_
    have heval : ∀ τ : ℝ≥0, ContinuousAt (fun y : SkorokhodSpace ℝ ↦ max (y τ) 0) x := fun τ ↦
      (SkorokhodSpace.continuousAt_eval_of_continuousAt (hx.continuousAt (x := τ))).max
        continuousAt_const
    have hsum_c : ContinuousAt (fun y : SkorokhodSpace ℝ ↦ ∑ i, m i * max (y (t i)) 0) x := by
      classical
      refine Finset.induction_on Finset.univ (by simpa using continuousAt_const) fun i s hi ih ↦ ?_
      simpa [Finset.sum_insert hi] using (continuousAt_const.fun_mul (heval (t i))).fun_add ih
    have hpast : ContinuousAt (fun y : SkorokhodSpace ℝ ↦
        Real.exp (- ∑ i, m i * max (y (t i)) 0)) x :=
      Real.continuous_exp.continuousAt.comp hsum_c.neg
    exact (hpast.mul (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul (heval u)))).sub
      (continuousAt_const.mul
        (hpast.mul (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul (heval s)))))
  have h1 := tendsto_integral_of_tendsto_of_ae_continuousAt' hlim hf_meas hf_bd hf_cont
  have h2 : Tendsto (fun j ↦ ∫ x, f x ∂((@Measure.toProbabilityMeasure _ _
        (P.map (cbp.rescaledStepProcess (φ j)))
        ((Measure.isProbabilityMeasure_map_iff
          (cbp.measurable_rescaledStepProcess (φ j)).aemeasurable).mpr inferInstance) :
        ProbabilityMeasure (SkorokhodSpace ℝ)) : Measure (SkorokhodSpace ℝ))) atTop (𝓝 0) := by
    refine ((hcrit.tendsto_integral_fellerExpMartingale_diff r t s u hsu lam hlam m hti hm).comp
      hφ.tendsto_atTop).congr fun j ↦ ?_
    rw [Function.comp_def, Measure.coe_toProbabilityMeasure,
      integral_map (cbp.measurable_rescaledStepProcess (φ j)).aemeasurable
        hf_meas.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    have hnn := cbp.rescaledStepProcess_nonneg (φ j) ω
    dsimp only [f, f₁, f₂, Φ, ψ, a, c]; simp_rw [max_eq_left (hnn _)]; ring
  have hint_zero : ∫ x, f x ∂(ν : Measure (SkorokhodSpace ℝ)) = 0 := tendsto_nhds_unique h1 h2
  have hf₁_int : Integrable f₁ (ν : Measure (SkorokhodSpace ℝ)) :=
    (integrable_const 1).mono' hf₁_meas.aestronglyMeasurable (Eventually.of_forall hf₁_bd)
  have hf₂_int : Integrable f₂ (ν : Measure (SkorokhodSpace ℝ)) :=
    (integrable_const 1).mono' hf₂_meas.aestronglyMeasurable (Eventually.of_forall hf₂_bd)
  have hsub_zero : ∫ x, f₁ x ∂(ν : Measure (SkorokhodSpace ℝ)) =
      Φ * ∫ x, f₂ x ∂(ν : Measure (SkorokhodSpace ℝ)) := by
    have h := hint_zero; dsimp only [f] at h
    rw [integral_sub hf₁_int (hf₂_int.const_mul Φ), integral_const_mul] at h; linarith
  have heq₁ : (fun x : SkorokhodSpace ℝ ↦
      Real.exp (- ∑ i, m i * x (t i)) * Real.exp (-lam * x u)) =ᵐ[(ν : Measure (SkorokhodSpace ℝ))]
      f₁ := hnonneg.mono fun x hx ↦ by dsimp only [f₁]; simp_rw [max_eq_left (hx _)]
  have heq₂ : (fun x : SkorokhodSpace ℝ ↦
      Real.exp (- ∑ i, m i * x (t i)) * Real.exp (-ψ * x s)) =ᵐ[(ν : Measure (SkorokhodSpace ℝ))]
      f₂ := hnonneg.mono fun x hx ↦ by dsimp only [f₂]; simp_rw [max_eq_left (hx _)]
  rw [integral_congr_ae heq₁, integral_congr_ae heq₂]
  exact hsub_zero

private lemma measurableSet_forall_nonneg :
    MeasurableSet {x : SkorokhodSpace ℝ | ∀ t : ℝ≥0, 0 ≤ x t} := by
  have heq : {x : SkorokhodSpace ℝ | ∀ t : ℝ≥0, 0 ≤ x t} =
      ⋂ q : ℚ≥0, {x : SkorokhodSpace ℝ | 0 ≤ x (q : ℝ≥0)} := by
    ext x; simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h q ↦ h (q : ℝ≥0), fun h t ↦ ?_⟩
    by_contra hlt; push Not at hlt
    obtain ⟨δ, hδ, hxδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp (x.isRightContinuous t)
      ((-x t) / 2) (by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (t : ℝ) < (t : ℝ) + δ by linarith)
    let q' : ℚ≥0 := ⟨q, by exact_mod_cast (NNReal.coe_nonneg t).trans hq1.le⟩
    have ht_lt : t < (q' : ℝ≥0) := by rw [← NNReal.coe_lt_coe]; exact hq1
    have hdist : dist (q' : ℝ≥0) t < δ := by
      rw [NNReal.dist_eq, abs_of_pos (by change 0 < (q : ℝ) - (t : ℝ); linarith)]
      change (q : ℝ) - (t : ℝ) < δ; linarith
    have hclose := hxδ ht_lt hdist
    rw [Real.dist_eq] at hclose
    linarith [(abs_lt.mp hclose).2, h q']
  rw [heq]
  have : Countable ℚ≥0 :=
    Function.Injective.countable (f := fun q : ℚ≥0 ↦ (q : ℚ)) (fun _ _ h ↦ NNRat.coe_inj.mp h)
  exact MeasurableSet.iInter fun q ↦
    measurableSet_le measurable_const (SkorokhodSpace.measurable_eval (q : ℝ≥0))

/-- **Full Skorokhod weak convergence of $W_{n+1}$**: for any probability space $(\Omega', P')$
and Borel-measurable $W : \Omega' \to D([0, \infty), \mathbb{R})$ starting at $0$ a.s.,
nonnegative a.s., and satisfying the Feller exponential transition identity with
$a = \sigma^2 m^{-1} / 2$ and $c = \alpha$, the rescaled step processes `cbp.rescaledStepProcess`
converge in distribution to $W$ in `ProbabilityTheory.SkorokhodSpace ℝ`. -/
theorem tendstoInDistribution_rescaledStepProcess_of_fellerExpIdentity
    (hcrit : IsCriticalCBP cbp) [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → SkorokhodSpace ℝ} (hW : Measurable W)
    (hW0 : ∀ᵐ ω' ∂P', W ω' 0 = 0)
    (hW_nn : ∀ᵐ ω' ∂P', ∀ t : ℝ≥0, 0 ≤ W ω' t)
    (hW_id : ∀ (r : ℕ) (t : Fin r → ℝ≥0) (s u : ℝ≥0) (lam : ℝ) (m : Fin r → ℝ),
      s ≤ u → 0 < lam → (∀ i, t i ≤ s) → (∀ i, 0 ≤ m i) →
      ∫ x, Real.exp (- ∑ i, m i * x (t i)) * Real.exp (-lam * x u) ∂(P'.map W) =
        fellerLaplaceFactor (cbp.offspringVar * cbp.offspringMean⁻¹ / 2) hcrit.α
            ((u : ℝ) - s) lam *
          ∫ x, Real.exp (- ∑ i, m i * x (t i)) *
            Real.exp (-fellerLaplacePsi (cbp.offspringVar * cbp.offspringMean⁻¹ / 2)
              ((u : ℝ) - s) lam * x s) ∂(P'.map W)) :
    TendstoInDistribution cbp.rescaledStepProcess atTop W (fun _ ↦ P) P' := by
  refine tendstoInDistribution_skorokhod_of_isTightMeasureSet_of_subseq_eq
    (fun n ↦ (cbp.measurable_rescaledStepProcess n).aemeasurable) hW.aemeasurable
    hcrit.isTightMeasureSet_rescaledStepProcess fun φ ν hφ hlim ↦ ?_
  have : IsProbabilityMeasure (P'.map W) :=
    (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).mpr inferInstance
  obtain ⟨_, hν0, hν_nn⟩ :=
    hcrit.ae_continuous_nonneg_zero_of_tendsto_rescaledStepProcess hφ hlim
  have ha : 0 ≤ cbp.offspringVar * cbp.offspringMean⁻¹ / 2 := div_nonneg
    (mul_nonneg cbp.offspringVar_nonneg (inv_nonneg.mpr hcrit.offspringMean_pos.le)) zero_le_two
  exact measure_eq_of_feller_exp_martingale ha hν0
    ((ae_map_iff hW.aemeasurable
      ((SkorokhodSpace.measurable_eval 0) (measurableSet_singleton 0))).mpr hW0)
    hν_nn ((ae_map_iff hW.aemeasurable measurableSet_forall_nonneg).mpr hW_nn)
    (hcrit.fellerExpIdentity_of_tendsto_rescaledStepProcess hφ hlim) hW_id

/-! ### 6. Full Skorokhod weak convergence of $\mathcal{M}_{n+1}$ -/

private noncomputable def psiInvSeq (α : ℝ) (n : ℕ) (f : SkorokhodSpace ℝ) :
    SkorokhodSpace ℝ :=
  f - ⟨fun t : ℝ≥0 ↦ (⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1) * α,
    isCadlag_floor_mul (fun k : ℕ ↦ (k : ℝ) / ((n : ℝ) + 1) * α) (by positivity)⟩

private lemma measurable_sub_skorokhod (g : SkorokhodSpace ℝ) :
    Measurable (fun f : SkorokhodSpace ℝ ↦ f - g) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (fun f : SkorokhodSpace ℝ ↦ f - g)
    (inferInstance : MeasurableSpace (SkorokhodSpace ℝ)) ≤
    (inferInstance : MeasurableSpace (SkorokhodSpace ℝ))
  conv_lhs =>
    rw [SkorokhodSpace.instMeasurableSpace_eq_cylindricalMeasurableSpace,
      SkorokhodSpace.cylindricalMeasurableSpace_def]
  rw [MeasurableSpace.comap_iSup, iSup_le_iff]
  intro t
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  exact (SkorokhodSpace.measurable_eval t).sub measurable_const

private lemma isClosed_setOf_continuous :
    IsClosed {f : SkorokhodSpace ℝ | Continuous (f : ℝ≥0 → ℝ)} := by
  rw [← closure_subset_iff_isClosed]; intro f hf
  change Continuous (f : ℝ≥0 → ℝ); rw [continuous_iff_continuousAt]; intro t₀
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  let T : ℝ≥0 := t₀ + 2
  have hmem : {y : SkorokhodSpace ℝ | ∃ γ : SkorokhodSpace.TimeChange,
      SkorokhodSpace.skorokhodCostAt f y T γ < min 1 (ε / 3)} ∈ 𝓝 f :=
    (SkorokhodSpace.nhds_hasBasis f).mem_of_mem (i := (T, min 1 (ε / 3)))
      (lt_min zero_lt_one (by positivity))
  obtain ⟨y, ⟨γ, hγ⟩, hy_cont⟩ := mem_closure_iff_nhds.mp hf _ hmem
  have hγ_td : SkorokhodSpace.timeDistortion γ T < 1 :=
    ((SkorokhodSpace.timeDistortion_le_skorokhodCostAt f y T γ).trans_lt hγ).trans_le
      (min_le_left _ _)
  have hγ_ds : SkorokhodSpace.distSupAt f y γ T < ε / 3 :=
    ((SkorokhodSpace.distSupAt_le_skorokhodCostAt f y T γ).trans_lt hγ).trans_le
      (min_le_right _ _)
  let s₀ : ℝ≥0 := γ.symm t₀
  have hs₀_lt : s₀ < T := by
    by_contra hnot; push Not at hnot
    have hle : γ T ≤ t₀ := by simpa [s₀] using γ.monotone hnot
    have hdist : |(γ T : ℝ) - (T : ℝ)| < 1 :=
      (SkorokhodSpace.abs_coe_sub_le_timeDistortion γ le_rfl).trans_lt hγ_td
    have hT_coe : (T : ℝ) = (t₀ : ℝ) + 2 := by dsimp only [T]; push_cast; ring
    have hle' : (γ T : ℝ) ≤ (t₀ : ℝ) := NNReal.coe_le_coe.mpr hle
    linarith [(abs_lt.mp hdist).1]
  have hU_nhds : {t : ℝ≥0 | γ.symm t < T} ∈ 𝓝 t₀ :=
    (isOpen_lt γ.symm.continuous continuous_const).mem_nhds hs₀_lt
  have hV_nhds : ∀ᶠ t in 𝓝 t₀, dist (y (γ.symm t)) (y s₀) < ε / 3 :=
    (Metric.tendsto_nhds.mp (hy_cont.comp γ.symm.continuous).continuousAt) (ε / 3) (by positivity)
  filter_upwards [hU_nhds, hV_nhds] with t htU htV
  have h1 : dist (f t) (y (γ.symm t)) < ε / 3 := by
    have hEq : f t = f (γ (γ.symm t)) := by rw [γ.apply_symm_apply]
    rw [hEq]; exact (SkorokhodSpace.dist_le_distSupAt f y γ (le_of_lt htU)).trans_lt hγ_ds
  have h2 : dist (y s₀) (f t₀) < ε / 3 := by
    rw [dist_comm]
    have hEq : f t₀ = f (γ s₀) := by rw [γ.apply_symm_apply]
    rw [hEq]; exact (SkorokhodSpace.dist_le_distSupAt f y γ hs₀_lt.le).trans_lt hγ_ds
  linarith [dist_triangle (f t) (y (γ.symm t)) (f t₀),
    dist_triangle (y (γ.symm t)) (y s₀) (f t₀)]

/-- **Full Skorokhod weak convergence of $\mathcal{M}_{n+1}$**: under the same hypotheses on $W$
together with almost-sure path continuity of $W$, the martingale step processes
`hcrit.martingaleStepProcess` converge in distribution to `psiInvLimit hcrit.α ∘ W` in
`ProbabilityTheory.SkorokhodSpace ℝ`. -/
theorem tendstoInDistribution_martingaleStepProcess_of_fellerExpIdentity
    (hcrit : IsCriticalCBP cbp) [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → SkorokhodSpace ℝ} (hW : Measurable W)
    (hW_cont : ∀ᵐ ω' ∂P', Continuous (W ω' : ℝ≥0 → ℝ))
    (hW0 : ∀ᵐ ω' ∂P', W ω' 0 = 0)
    (hW_nn : ∀ᵐ ω' ∂P', ∀ t : ℝ≥0, 0 ≤ W ω' t)
    (hW_id : ∀ (r : ℕ) (t : Fin r → ℝ≥0) (s u : ℝ≥0) (lam : ℝ) (m : Fin r → ℝ),
      s ≤ u → 0 < lam → (∀ i, t i ≤ s) → (∀ i, 0 ≤ m i) →
      ∫ x, Real.exp (- ∑ i, m i * x (t i)) * Real.exp (-lam * x u) ∂(P'.map W) =
        fellerLaplaceFactor (cbp.offspringVar * cbp.offspringMean⁻¹ / 2) hcrit.α
            ((u : ℝ) - s) lam *
          ∫ x, Real.exp (- ∑ i, m i * x (t i)) *
            Real.exp (-fellerLaplacePsi (cbp.offspringVar * cbp.offspringMean⁻¹ / 2)
              ((u : ℝ) - s) lam * x s) ∂(P'.map W)) :
    TendstoInDistribution hcrit.martingaleStepProcess atTop
      (fun ω' ↦ psiInvLimit hcrit.α (W ω')) (fun _ ↦ P) P' := by
  have hW_conv := hcrit.tendstoInDistribution_rescaledStepProcess_of_fellerExpIdentity
    hW hW0 hW_nn hW_id
  have hcomp := SkorokhodSpace.tendstoInDistribution_comp_seq
    (Φn := psiInvSeq hcrit.α) (Φ := psiInvLimit hcrit.α)
    (C := {f : SkorokhodSpace ℝ | Continuous (f : ℝ≥0 → ℝ)})
    hW_conv (fun n ↦ measurable_sub_skorokhod _) (measurable_sub_skorokhod _)
    isClosed_setOf_continuous.measurableSet hW_cont (fun _ hf ↦ hf) fun f _ fn hfn ↦ by
      rw [SkorokhodSpace.tendstoLocallyUniformly_iff_forall_Iic] at hfn ⊢
      intro T ε hε
      have hdrift : ∀ᶠ n : ℕ in atTop, hcrit.α / ((n : ℝ) + 1) < ε / 2 := by
        have h0 : Tendsto (fun n : ℕ ↦ hcrit.α / ((n : ℝ) + 1)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul hcrit.α
        exact h0.eventually (gt_mem_nhds (half_pos hε))
      filter_upwards [hfn T (ε / 2) (half_pos hε), hdrift] with n hfn_n hdn t ht
      change dist (fn n t - (⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1) * hcrit.α)
        (f t - hcrit.α * (t : ℝ)) < ε
      rw [Real.dist_eq, show (fn n t - (⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1) * hcrit.α) -
          (f t - hcrit.α * (t : ℝ)) = (fn n t - f t) +
            ((t : ℝ) - (⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1)) * hcrit.α by ring]
      have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hfl_nn : 0 ≤ (t : ℝ) - (⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1) := by
        rw [sub_nonneg, div_le_iff₀ hN]
        linarith [Nat.floor_le (show 0 ≤ ((n : ℝ) + 1) * (t : ℝ) by positivity)]
      have hfl_le : (t : ℝ) - (⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1) ≤
          1 / ((n : ℝ) + 1) := by
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN]
        linarith [Nat.lt_floor_add_one (((n : ℝ) + 1) * (t : ℝ))]
      have h2 : |((t : ℝ) - (⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1)) * hcrit.α| ≤
          hcrit.α / ((n : ℝ) + 1) := by
        rw [abs_of_nonneg (mul_nonneg hfl_nn hcrit.α_pos.le)]
        exact (mul_le_mul_of_nonneg_right hfl_le hcrit.α_pos.le).trans_eq (by ring)
      have h1 : |fn n t - f t| < ε / 2 := by simpa [Real.dist_eq] using hfn_n t ht
      linarith [abs_add_le (fn n t - f t)
        (((t : ℝ) - (⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1)) * hcrit.α)]
  have hfun_eq : (fun n ↦ psiInvSeq hcrit.α n ∘ cbp.rescaledStepProcess n) =
      hcrit.martingaleStepProcess := by
    funext n ω; ext t; rw [Function.comp_apply, hcrit.martingaleStepProcess_apply_eq]; rfl
  rwa [hfun_eq] at hcomp

end IsCriticalCBP

end Papers.arxiv_2112_09887
