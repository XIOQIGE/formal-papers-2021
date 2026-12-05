module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shisheng Cui, Barbara Franci,
Sergio Grammatico, Uday V. Shanbhag, Mathias Staudigl, "A relaxed-inertial
forward-backward-forward algorithm for Stochastic Generalized Nash equilibrium
seeking", arXiv:2103.13115 (v1), https://arxiv.org/abs/2103.13115.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md.
-/

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Papers.arxiv_2103_13115.FundamentalRecursion
public import Papers.arxiv_2103_13115.StochasticAlgorithm

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.Holder

/-!
# Centered Stochastic Errors, Stochastic Recursions, and Global Almost-Sure Convergence

Formalizes the centered stochastic forward-evaluation errors $U_k$, $W_k$, and $\mathtt{e}_k =
W_k - U_k$, the perturbation increments $\Delta M_k$ and $\Delta N_k(p)$, their conditional moment,
martingale-difference, and almost-sure summability properties, the stochastic forms of Lemma 4
and Lemma 5 (Fundamental Recursion), the conditional Lyapunov inequality for
$H_k(p)$ along non-decreasing inertial schedules, and Theorem 1 establishing
global almost-sure convergence of the distributed `RISFBF` iterates to a variational GNE (and a GNE
under Standing Assumption 2) without monotonicity on $(\alpha_k)_k$, for Sections III, V.A, and V.B
of Shisheng Cui, Barbara Franci, Sergio Grammatico, Uday V. Shanbhag, and Mathias Staudigl, *"A
relaxed-inertial forward-backward-forward algorithm for Stochastic Generalized Nash equilibrium
seeking"* (`arXiv:2103.13115v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_13115.risfbfU`, `Papers.arxiv_2103_13115.risfbfW`,
  `Papers.arxiv_2103_13115.risfbfCombinedErr`, `Papers.arxiv_2103_13115.risfbfDeltaM`,
  `Papers.arxiv_2103_13115.risfbfDeltaN`.
- `Papers.arxiv_2103_13115.condExp_risfbfA_ae_eq`,
  `Papers.arxiv_2103_13115.risfbfU_ae_eq_stochasticError`,
  `Papers.arxiv_2103_13115.condExp_risfbfB_ae_eq`,
  `Papers.arxiv_2103_13115.risfbfW_ae_eq_stochasticError`,
  `Papers.arxiv_2103_13115.condExp_risfbfU_ae_eq_zero`,
  `Papers.arxiv_2103_13115.condExp_risfbfW_ae_eq_zero`,
  `Papers.arxiv_2103_13115.condExp_risfbfDeltaN_ae_eq_zero`,
  `Papers.arxiv_2103_13115.ae_summable_condExp_metricNorm_risfbfU_sq`,
  `Papers.arxiv_2103_13115.ae_summable_condExp_metricNorm_risfbfW_sq`,
  `Papers.arxiv_2103_13115.ae_summable_condExp_risfbfDeltaM`.
- `Papers.arxiv_2103_13115.stochastic_lemma_yzg`,
  `Papers.arxiv_2103_13115.stochastic_fundamental_recursion_anchor`,
  `Papers.arxiv_2103_13115.stochastic_fundamental_recursion`,
  `Papers.arxiv_2103_13115.condExp_paperLyapunovH_step_le_of_monotone`.
- `Papers.arxiv_2103_13115.risfbf_tendsto_zeroSet_rv`,
  `Papers.arxiv_2103_13115.risfbf_tendsto_isVariationalGNE`,
  `Papers.arxiv_2103_13115.risfbf_tendsto_isVariationalGNE_const_init`,
  `Papers.arxiv_2103_13115.risfbf_tendsto_isGNE`,
  `Papers.arxiv_2103_13115.risfbf_tendsto_isGNE_const_init`.

## Source correspondence

Anchored to `Fast-main_v8.tex`:
- Section V.A (line 1003) and Section V.B (Eq. (20), Eq. (21), lines 1089–1097,
  1265–1268): `risfbfU`, `risfbfW`, `risfbfCombinedErr`, `risfbfDeltaM`, `risfbfDeltaN`, and their
  conditional moment, martingale-difference, and almost-sure summability lemmas.
- Lemma 4 (Eq. (19), lines 1033–1056): `stochastic_lemma_yzg`.
- Lemma 5 (Fundamental Recursion, lines 1099–1267): `stochastic_fundamental_recursion_anchor`,
  `stochastic_fundamental_recursion`, `condExp_paperLyapunovH_step_le_of_monotone`.
- Theorem 1 (lines 825–831 and 1268–1274): `risfbf_tendsto_zeroSet_rv`,
  `risfbf_tendsto_isVariationalGNE`, `risfbf_tendsto_isVariationalGNE_const_init`,
  `risfbf_tendsto_isGNE`, `risfbf_tendsto_isGNE_const_init`.

## Formalization notes

In `arXiv:2103.13115v1`, Theorem 1 (line 826) writes
$\lambda_{\min}(\Psi) \in (0, \frac{1 - \nu}{2 \ell_V})$ instead of $\lambda_{\min}(\Psi)^{-1} \in
(0, \frac{1 - \nu}{2 \ell_V})$, i.e. $2 \ell_V / (1 - \nu) < \lambda_{\min}(\Psi)$ as used in
Section V.B (line 1186). Line 1091 omits the $\Psi^{-1}$ subscript on
$\|\mathtt{e}_k\|_{\Psi^{-1}}^2$ in $\Delta M_k$ (supplied in lines 1120 and 1218), and line 1238
assumes $(\alpha_k)_k$ is non-decreasing when telescoping $H_k(p)$ whereas Theorem 1 assumes only
$0 < \alpha_k \le \bar{\alpha} < 1$; global almost-sure convergence is proved here without
monotonicity via `anchoredLyapunovE`.
-/

public section

namespace Papers.arxiv_2103_13115

open Filter MeasureTheory MonotoneOperator ProbabilityTheory Set Topology
open scoped InnerProductSpace NNReal

/-! ### Centered stochastic error processes and perturbation increments -/

section CenteredErrors
variable {N : ℕ} {d : Fin N → ℕ} {m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {Θ : ℕ → Type*} [∀ k, MeasurableSpace (Θ k)]
  (G : CoupledCompositeGame N d m) (W : Matrix (Fin N) (Fin N) ℝ) (s : AgentStepSizes N)
  (fEst : (k : ℕ) → CollectivePrimalSpace d → Θ k → CollectivePrimalSpace d) (α ρ : ℕ → ℝ)
  (x₀ xPrev₀ : Ω → PrimalDualSpace d m) (ξ η : (k : ℕ) → Ω → Θ k) (P : Measure Ω)

/-- Centered first-stage forward-evaluation error
$U_k(\omega) = \mathcal{A}_k(\omega) - \mathbb{E}[\mathcal{A}_k \mid \mathcal{F}_k](\omega)$. -/
noncomputable def risfbfU (k : ℕ) (ω : Ω) : PrimalDualSpace d m :=
  risfbfA G W s fEst α ρ x₀ xPrev₀ ξ η k ω -
    (P[risfbfA G W s fEst α ρ x₀ xPrev₀ ξ η k | risfbfSigmaF x₀ xPrev₀ ξ η k]) ω

/-- Definitional unfolding of `risfbfU`. -/
theorem risfbfU_def (k : ℕ) :
    risfbfU G W s fEst α ρ x₀ xPrev₀ ξ η P k = fun ω ↦ risfbfA G W s fEst α ρ x₀ xPrev₀ ξ η k ω -
      (P[risfbfA G W s fEst α ρ x₀ xPrev₀ ξ η k | risfbfSigmaF x₀ xPrev₀ ξ η k]) ω := by rfl

/-- Centered second-stage forward-evaluation error
$W_k(\omega) = \mathcal{B}_k(\omega) - \mathbb{E}[\mathcal{B}_k \mid \mathcal{G}_k](\omega)$. -/
noncomputable def risfbfW (k : ℕ) (ω : Ω) : PrimalDualSpace d m :=
  risfbfB G W s fEst α ρ x₀ xPrev₀ ξ η k ω -
    (P[risfbfB G W s fEst α ρ x₀ xPrev₀ ξ η k | risfbfSigmaG x₀ xPrev₀ ξ η k]) ω

/-- Definitional unfolding of `risfbfW`. -/
theorem risfbfW_def (k : ℕ) :
    risfbfW G W s fEst α ρ x₀ xPrev₀ ξ η P k = fun ω ↦ risfbfB G W s fEst α ρ x₀ xPrev₀ ξ η k ω -
      (P[risfbfB G W s fEst α ρ x₀ xPrev₀ ξ η k | risfbfSigmaG x₀ xPrev₀ ξ η k]) ω := by rfl

/-- Combined two-stage stochastic error $\mathtt{e}_k(\omega) = W_k(\omega) - U_k(\omega)$. -/
noncomputable def risfbfCombinedErr (k : ℕ) (ω : Ω) : PrimalDualSpace d m :=
  risfbfW G W s fEst α ρ x₀ xPrev₀ ξ η P k ω - risfbfU G W s fEst α ρ x₀ xPrev₀ ξ η P k ω

/-- Definitional unfolding of `risfbfCombinedErr`. -/
theorem risfbfCombinedErr_def (k : ℕ) :
    risfbfCombinedErr G W s fEst α ρ x₀ xPrev₀ ξ η P k =
      fun ω ↦ risfbfW G W s fEst α ρ x₀ xPrev₀ ξ η P k ω -
        risfbfU G W s fEst α ρ x₀ xPrev₀ ξ η P k ω := by rfl

/-- Quadratic stochastic-error increment process $\Delta M_k(\omega)$ along `RISFBF`. -/
noncomputable def risfbfDeltaM [NeZero N] (ν : ℝ) (ℓ : ℝ≥0) (k : ℕ) (ω : Ω) : ℝ :=
  fundamentalDeltaM s ν (precondLipschitzConst G W ℓ s) (ρ k)
    (risfbfU G W s fEst α ρ x₀ xPrev₀ ξ η P k ω) (risfbfW G W s fEst α ρ x₀ xPrev₀ ξ η P k ω)

/-- Definitional unfolding of `risfbfDeltaM`. -/
theorem risfbfDeltaM_def [NeZero N] (ν : ℝ) (ℓ : ℝ≥0) (k : ℕ) :
    risfbfDeltaM G W s fEst α ρ x₀ xPrev₀ ξ η P ν ℓ k =
      fun ω ↦ fundamentalDeltaM s ν (precondLipschitzConst G W ℓ s) (ρ k)
        (risfbfU G W s fEst α ρ x₀ xPrev₀ ξ η P k ω)
        (risfbfW G W s fEst α ρ x₀ xPrev₀ ξ η P k ω) := by rfl

/-- Inner-product martingale-difference increment
$\Delta N_k(p)(\omega) = 2 \rho_k \langle W_k(\omega), p - Y_k(\omega) \rangle$. -/
noncomputable def risfbfDeltaN (p : PrimalDualSpace d m) (k : ℕ) (ω : Ω) : ℝ :=
  fundamentalDeltaN (ρ k) (risfbfW G W s fEst α ρ x₀ xPrev₀ ξ η P k ω)
    (risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω) p

/-- Definitional unfolding of `risfbfDeltaN`. -/
theorem risfbfDeltaN_def (p : PrimalDualSpace d m) (k : ℕ) :
    risfbfDeltaN G W s fEst α ρ x₀ xPrev₀ ξ η P p k =
      fun ω ↦ fundamentalDeltaN (ρ k) (risfbfW G W s fEst α ρ x₀ xPrev₀ ξ η P k ω)
        (risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω) p := by rfl

end CenteredErrors

/-! ### Conditional moment, martingale-difference, and summability properties -/

section ConditionalMomentsHelpers
variable {N : ℕ} {d : Fin N → ℕ} {m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma memLp_distributedForwardOp_comp [IsFiniteMeasure P]
    {G : CoupledCompositeGame N d m} (W : Matrix (Fin N) (Fin N) ℝ) {ℓ : ℝ≥0}
    (h4 : G.IsStandingAssumption4 ℓ) {f : Ω → PrimalDualSpace d m} (hf : MemLp f 2 P) :
    MemLp (fun ω ↦ distributedForwardOp G W (f ω)) 2 P := by
  have hlip := lipschitzWith_distributedForwardOp (W := W) h4
  exact ((memLp_const ‖distributedForwardOp G W 0‖).add
    (hf.norm.const_mul (forwardLipschitzConst G W ℓ : ℝ))).mono'
    ((continuous_distributedForwardOp h4).comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ by
      change ‖distributedForwardOp G W (f ω)‖ ≤
        ‖distributedForwardOp G W 0‖ + (forwardLipschitzConst G W ℓ : ℝ) * ‖f ω‖
      have hd := hlip.dist_le_mul (f ω) 0; simp only [dist_eq_norm, sub_zero] at hd
      linarith [norm_le_insert' (distributedForwardOp G W (f ω)) (distributedForwardOp G W 0)])

private lemma condExp_stochasticForwardOp_ae_eq [IsProbabilityMeasure P] {Θ : ℕ → Type*}
    {G : CoupledCompositeGame N d m} {W : Matrix (Fin N) (Fin N) ℝ} {ℓ : ℝ≥0}
    {fEst : (k : ℕ) → CollectivePrimalSpace d → Θ k → CollectivePrimalSpace d}
    {mSub : MeasurableSpace Ω} (hmSub : mSub ≤ mΩ) (h4 : G.IsStandingAssumption4 ℓ)
    {k : ℕ} {v : Ω → PrimalDualSpace d m} {θ : Ω → Θ k}
    (hv_meas : Measurable[mSub] v) (hv_lp : MemLp v 2 P)
    (herr_lp : MemLp (fun ω ↦ stochasticError G W fEst k (v ω) (θ ω)) 2 P)
    (herr_zero : P[fun ω ↦ stochasticError G W fEst k (v ω) (θ ω) | mSub] =ᵐ[P] 0) :
    P[fun ω ↦ stochasticForwardOp G W fEst k (v ω) (θ ω) | mSub] =ᵐ[P]
      fun ω ↦ distributedForwardOp G W (v ω) := by
  have hV_int := (memLp_distributedForwardOp_comp W h4 hv_lp).integrable one_le_two
  have herr_int := herr_lp.integrable one_le_two
  have hV_sm : StronglyMeasurable[mSub] (fun ω ↦ distributedForwardOp G W (v ω)) :=
    ((continuous_distributedForwardOp h4).measurable.comp hv_meas).stronglyMeasurable
  rw [show (fun ω ↦ stochasticForwardOp G W fEst k (v ω) (θ ω)) =
    (fun ω ↦ distributedForwardOp G W (v ω)) + fun ω ↦ stochasticError G W fEst k (v ω) (θ ω) by
      ext ω; simp [stochasticError_def]]
  filter_upwards [condExp_add hV_int herr_int mSub, herr_zero] with ω hadd hz
  rw [Pi.add_apply] at hadd
  rw [hadd, condExp_of_stronglyMeasurable hmSub hV_sm hV_int, hz, Pi.zero_apply, add_zero]

private lemma sigmaFinite_trim_of_le [IsFiniteMeasure P] {mSub : MeasurableSpace Ω}
    (hmSub : mSub ≤ mΩ) : SigmaFinite (P.trim hmSub) := by
  let : IsFiniteMeasure (P.trim hmSub) :=
    ⟨by rw [trim_measurableSet_eq hmSub MeasurableSet.univ]; exact measure_lt_top P univ⟩
  infer_instance

private lemma integrable_metricNorm_sq_of_memLp
    {M : PrimalDualSpace d m →L[ℝ] PrimalDualSpace d m} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) {f : Ω → PrimalDualSpace d m} (hf : MemLp f 2 P) :
    Integrable (fun ω ↦ metricNorm M (f ω) ^ 2) P :=
  (((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).const_mul lMax).mono'
    (((continuous_metricNorm M).pow 2).comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), metricNorm_sq hM]; exact hM.le_upper (f ω))

private def twoStepFiltration (mSub : MeasurableSpace Ω) (hmSub : mSub ≤ mΩ) : Filtration ℕ mΩ where
  seq | 0 => mSub | _ + 1 => mΩ
  mono' i j _ := by
    cases i with | zero => cases j <;> [rfl; exact hmSub] | succ _ => cases j <;> [omega; rfl]
  le' | 0 => hmSub | _ + 1 => le_rfl

private lemma ae_summable_of_condExp_sq_le {S : ℕ → ℕ} (h6 : IsStandingAssumption6 S) {c σ : ℝ}
    {mSeq : ℕ → MeasurableSpace Ω} {g : ℕ → Ω → ℝ} (hg_nn : ∀ k ω, 0 ≤ g k ω)
    (hce_le : ∀ k, P[g k | mSeq k] ≤ᵐ[P] fun _ ↦ c * (σ ^ 2 / (S k : ℝ))) :
    ∀ᵐ ω ∂P, Summable (fun k ↦ (P[g k | mSeq k]) ω) := by
  have hall : ∀ k : ℕ, ∀ᵐ ω ∂P,
      0 ≤ (P[g k | mSeq k]) ω ∧ (P[g k | mSeq k]) ω ≤ (c * σ ^ 2) * ((1 : ℝ) / (S k : ℝ)) :=
    fun k ↦ by
      filter_upwards [condExp_nonneg (f := g k) (Filter.Eventually.of_forall (hg_nn k)),
        hce_le k] with ω hnn hle
      exact ⟨hnn, hle.trans_eq (by ring)⟩
  filter_upwards [ae_all_iff.mpr hall] with ω hω
  exact Summable.of_nonneg_of_le (fun k ↦ (hω k).1) (fun k ↦ (hω k).2)
    (h6.summable_one_div.mul_left _)

private lemma fundamentalDeltaM_le_add_sq [NeZero N] {s : AgentStepSizes N} (hs : s.IsPositive)
    {ν ℓVPsi ρk ρMax : ℝ} (hν0 : 0 ≤ ν) (hν3 : ν ≤ 3) (hℓ : 0 ≤ ℓVPsi)
    (hρ0 : 0 ≤ ρk) (hρMax : ρk ≤ ρMax) (u w : PrimalDualSpace d m) :
    fundamentalDeltaM s ν ℓVPsi ρk u w ≤
      ((2 * (3 - ν) / (1 + ℓVPsi) + ν) * ρMax) *
        (metricNorm (invPrecondOp d m s) u ^ 2 + metricNorm (invPrecondOp d m s) w ^ 2) := by
  rw [fundamentalDeltaM_def]
  have hMinv := isMetricOperator_invPrecondOp (d := d) (m := m) hs
  have h3ν : 0 ≤ 3 - ν := sub_nonneg.mpr hν3
  have h1ℓ : 0 < 1 + ℓVPsi := by linarith
  have hρMax0 : 0 ≤ ρMax := hρ0.trans hρMax
  set uN := metricNorm (invPrecondOp d m s) u; set wN := metricNorm (invPrecondOp d m s) w
  have htri : metricNorm (invPrecondOp d m s) (w - u) ≤ wN + uN := by
    simpa [sub_eq_add_neg, metricNorm_neg] using metricNorm_add_le hMinv w (-u)
  have hsq : metricNorm (invPrecondOp d m s) (w - u) ^ 2 ≤ 2 * uN ^ 2 + 2 * wN ^ 2 := by
    nlinarith [pow_le_pow_left₀ (metricNorm_nonneg _ _) htri 2, sq_nonneg (wN - uN)]
  have hc1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hρMax h3ν) h1ℓ.le
  have hring : ((2 * (3 - ν) / (1 + ℓVPsi) + ν) * ρMax) * (uN ^ 2 + wN ^ 2) -
      ((3 - ν) * ρMax / (1 + ℓVPsi) * (2 * uN ^ 2 + 2 * wN ^ 2) + ν * ρMax * uN ^ 2) =
      ν * ρMax * wN ^ 2 := by ring
  linarith [mul_le_mul_of_nonneg_left hsq (div_nonneg (mul_nonneg h3ν hρ0) h1ℓ.le),
    mul_le_mul_of_nonneg_right hc1 (add_nonneg (mul_nonneg zero_le_two (sq_nonneg uN))
      (mul_nonneg zero_le_two (sq_nonneg wN))),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρMax hν0) (sq_nonneg uN),
    mul_nonneg hν0 (mul_nonneg hρMax0 (sq_nonneg wN))]

end ConditionalMomentsHelpers

section ConditionalMoments
variable {N : ℕ} {d : Fin N → ℕ} {m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {Θ : ℕ → Type*} [∀ k, MeasurableSpace (Θ k)]
  {G : CoupledCompositeGame N d m} {W : Matrix (Fin N) (Fin N) ℝ} {s : AgentStepSizes N}
  {fEst : (k : ℕ) → CollectivePrimalSpace d → Θ k → CollectivePrimalSpace d} {α ρ : ℕ → ℝ}
  {x₀ xPrev₀ : Ω → PrimalDualSpace d m} {ξ η : (k : ℕ) → Ω → Θ k} {ℓ : ℝ≥0} {S : ℕ → ℕ} {σ : ℝ}

/-- Conditional expectation $\mathbb{E}[\mathcal{A}_k \mid \mathcal{F}_k] = V(Z_k)$ a.s. -/
theorem condExp_risfbfA_ae_eq (h1 : G.IsStandingAssumption1) (h4 : G.IsStandingAssumption4 ℓ)
    (hs : s.IsPositive) (h7 : IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ)
    (hx₀_lp : MemLp x₀ 2 P) (hxPrev₀_lp : MemLp xPrev₀ 2 P) (k : ℕ) :
    P[risfbfA G W s fEst α ρ x₀ xPrev₀ ξ η k | risfbfSigmaF x₀ xPrev₀ ξ η k] =ᵐ[P]
      fun ω ↦ distributedForwardOp G W (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) := by
  obtain ⟨_, hx₀, hxPrev₀, hξ, hη, hfEst, hξ7, _⟩ := isStandingAssumption7_iff.mp h7
  have hZ_meas := measurable_risfbfZ W α ρ x₀ xPrev₀ ξ η h1 hs hfEst k
  have hZ_lp := memLp_risfbfZ α ρ h1 h4 hs h7 hx₀_lp hxPrev₀_lp k
  obtain ⟨herr_lp, herr_zero, _⟩ := hξ7 k _ hZ_meas hZ_lp
  rw [show risfbfA G W s fEst α ρ x₀ xPrev₀ ξ η k = _ from
    funext (risfbfA_eq G W s fEst α ρ x₀ xPrev₀ ξ η k)]
  exact condExp_stochasticForwardOp_ae_eq (risfbfSigmaF_le hx₀ hxPrev₀ hξ hη k) h4 hZ_meas hZ_lp
    herr_lp herr_zero

/-- Almost-sure identification $U_k = \varepsilon_k(Z_k, \xi_k)$ with `stochasticError`. -/
theorem risfbfU_ae_eq_stochasticError (h1 : G.IsStandingAssumption1)
    (h4 : G.IsStandingAssumption4 ℓ) (hs : s.IsPositive)
    (h7 : IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ)
    (hx₀_lp : MemLp x₀ 2 P) (hxPrev₀_lp : MemLp xPrev₀ 2 P) (k : ℕ) :
    risfbfU G W s fEst α ρ x₀ xPrev₀ ξ η P k =ᵐ[P]
      fun ω ↦ stochasticError G W fEst k (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) (ξ k ω) := by
  filter_upwards [condExp_risfbfA_ae_eq (α := α) (ρ := ρ) h1 h4 hs h7 hx₀_lp hxPrev₀_lp k]
    with ω hce
  dsimp only [risfbfU]; rw [hce, risfbfA_eq, stochasticError_def]

/-- Conditional expectation $\mathbb{E}[\mathcal{B}_k \mid \mathcal{G}_k] = V(Y_k)$ a.s. -/
theorem condExp_risfbfB_ae_eq (h1 : G.IsStandingAssumption1) (h4 : G.IsStandingAssumption4 ℓ)
    (hs : s.IsPositive) (h7 : IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ)
    (hx₀_lp : MemLp x₀ 2 P) (hxPrev₀_lp : MemLp xPrev₀ 2 P) (k : ℕ) :
    P[risfbfB G W s fEst α ρ x₀ xPrev₀ ξ η k | risfbfSigmaG x₀ xPrev₀ ξ η k] =ᵐ[P]
      fun ω ↦ distributedForwardOp G W (risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω) := by
  obtain ⟨_, hx₀, hxPrev₀, hξ, hη, hfEst, _, hη7⟩ := isStandingAssumption7_iff.mp h7
  have hY_meas := measurable_risfbfY W α ρ x₀ xPrev₀ ξ η h1 hs hfEst k
  have hY_lp := memLp_risfbfY α ρ h1 h4 hs h7 hx₀_lp hxPrev₀_lp k
  obtain ⟨herr_lp, herr_zero, _⟩ := hη7 k _ hY_meas hY_lp
  rw [show risfbfB G W s fEst α ρ x₀ xPrev₀ ξ η k = _ from
    funext (risfbfB_eq G W s fEst α ρ x₀ xPrev₀ ξ η k)]
  exact condExp_stochasticForwardOp_ae_eq (risfbfSigmaG_le hx₀ hxPrev₀ hξ hη k) h4 hY_meas hY_lp
    herr_lp herr_zero

/-- Almost-sure identification $W_k = \varepsilon_k(Y_k, \eta_k)$ with `stochasticError`. -/
theorem risfbfW_ae_eq_stochasticError (h1 : G.IsStandingAssumption1)
    (h4 : G.IsStandingAssumption4 ℓ) (hs : s.IsPositive)
    (h7 : IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ)
    (hx₀_lp : MemLp x₀ 2 P) (hxPrev₀_lp : MemLp xPrev₀ 2 P) (k : ℕ) :
    risfbfW G W s fEst α ρ x₀ xPrev₀ ξ η P k =ᵐ[P]
      fun ω ↦ stochasticError G W fEst k (risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω) (η k ω) := by
  filter_upwards [condExp_risfbfB_ae_eq (α := α) (ρ := ρ) h1 h4 hs h7 hx₀_lp hxPrev₀_lp k]
    with ω hce
  dsimp only [risfbfW]; rw [hce, risfbfB_eq, stochasticError_def]

/-- Square-integrability $U_k \in L^2(P)$ of the centered first-stage error. -/
theorem memLp_risfbfU (h1 : G.IsStandingAssumption1) (h4 : G.IsStandingAssumption4 ℓ)
    (hs : s.IsPositive) (h7 : IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ)
    (hx₀_lp : MemLp x₀ 2 P) (hxPrev₀_lp : MemLp xPrev₀ 2 P) (k : ℕ) :
    MemLp (risfbfU G W s fEst α ρ x₀ xPrev₀ ξ η P k) 2 P := by
  obtain ⟨_, _, _, _, _, hfEst, hξ7, _⟩ := isStandingAssumption7_iff.mp h7
  exact (hξ7 k _ (measurable_risfbfZ W α ρ x₀ xPrev₀ ξ η h1 hs hfEst k)
    (memLp_risfbfZ α ρ h1 h4 hs h7 hx₀_lp hxPrev₀_lp k)).1.ae_eq
    (risfbfU_ae_eq_stochasticError h1 h4 hs h7 hx₀_lp hxPrev₀_lp k).symm

/-- Square-integrability $W_k \in L^2(P)$ of the centered second-stage error. -/
theorem memLp_risfbfW (h1 : G.IsStandingAssumption1) (h4 : G.IsStandingAssumption4 ℓ)
    (hs : s.IsPositive) (h7 : IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ)
    (hx₀_lp : MemLp x₀ 2 P) (hxPrev₀_lp : MemLp xPrev₀ 2 P) (k : ℕ) :
    MemLp (risfbfW G W s fEst α ρ x₀ xPrev₀ ξ η P k) 2 P := by
  obtain ⟨_, _, _, _, _, hfEst, _, hη7⟩ := isStandingAssumption7_iff.mp h7
  exact (hη7 k _ (measurable_risfbfY W α ρ x₀ xPrev₀ ξ η h1 hs hfEst k)
    (memLp_risfbfY α ρ h1 h4 hs h7 hx₀_lp hxPrev₀_lp k)).1.ae_eq
    (risfbfW_ae_eq_stochasticError h1 h4 hs h7 hx₀_lp hxPrev₀_lp k).symm

/-- Conditional centeredness $\mathbb{E}[U_k \mid \mathcal{F}_k] = 0$ almost surely. -/
theorem condExp_risfbfU_ae_eq_zero (h1 : G.IsStandingAssumption1) (h4 : G.IsStandingAssumption4 ℓ)
    (hs : s.IsPositive) (h7 : IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ)
    (hx₀_lp : MemLp x₀ 2 P) (hxPrev₀_lp : MemLp xPrev₀ 2 P) (k : ℕ) :
    P[risfbfU G W s fEst α ρ x₀ xPrev₀ ξ η P k | risfbfSigmaF x₀ xPrev₀ ξ η k] =ᵐ[P] 0 := by
  obtain ⟨_, _, _, _, _, hfEst, hξ7, _⟩ := isStandingAssumption7_iff.mp h7
  exact (condExp_congr_ae (risfbfU_ae_eq_stochasticError h1 h4 hs h7 hx₀_lp hxPrev₀_lp k)).trans
    (hξ7 k _ (measurable_risfbfZ W α ρ x₀ xPrev₀ ξ η h1 hs hfEst k)
      (memLp_risfbfZ α ρ h1 h4 hs h7 hx₀_lp hxPrev₀_lp k)).2.1

/-- Mid-stage conditional centeredness $\mathbb{E}[W_k \mid \mathcal{G}_k] = 0$ almost surely. -/
theorem condExp_risfbfW_sigmaG_ae_eq_zero (h1 : G.IsStandingAssumption1)
    (h4 : G.IsStandingAssumption4 ℓ) (hs : s.IsPositive)
    (h7 : IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ)
    (hx₀_lp : MemLp x₀ 2 P) (hxPrev₀_lp : MemLp xPrev₀ 2 P) (k : ℕ) :
    P[risfbfW G W s fEst α ρ x₀ xPrev₀ ξ η P k | risfbfSigmaG x₀ xPrev₀ ξ η k] =ᵐ[P] 0 := by
  obtain ⟨_, _, _, _, _, hfEst, _, hη7⟩ := isStandingAssumption7_iff.mp h7
  exact (condExp_congr_ae (risfbfW_ae_eq_stochasticError h1 h4 hs h7 hx₀_lp hxPrev₀_lp k)).trans
    (hη7 k _ (measurable_risfbfY W α ρ x₀ xPrev₀ ξ η h1 hs hfEst k)
      (memLp_risfbfY α ρ h1 h4 hs h7 hx₀_lp hxPrev₀_lp k)).2.1

/-- Pre-sample conditional centeredness $\mathbb{E}[W_k \mid \mathcal{F}_k] = 0$ almost surely. -/
theorem condExp_risfbfW_ae_eq_zero (h1 : G.IsStandingAssumption1) (h4 : G.IsStandingAssumption4 ℓ)
    (hs : s.IsPositive) (h7 : IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ)
    (hx₀_lp : MemLp x₀ 2 P) (hxPrev₀_lp : MemLp xPrev₀ 2 P) (k : ℕ) :
    P[risfbfW G W s fEst α ρ x₀ xPrev₀ ξ η P k | risfbfSigmaF x₀ xPrev₀ ξ η k] =ᵐ[P] 0 := by
  obtain ⟨_, hx₀, hxPrev₀, hξ, hη, _, _, _⟩ := isStandingAssumption7_iff.mp h7
  have hmG := risfbfSigmaG_le hx₀ hxPrev₀ hξ hη k
  let : SigmaFinite (P.trim hmG) := sigmaFinite_trim_of_le hmG
  exact (condExp_condExp_of_le (f := risfbfW G W s fEst α ρ x₀ xPrev₀ ξ η P k)
    (risfbfSigmaF_le_G x₀ xPrev₀ ξ η k) hmG).symm.trans
    ((condExp_congr_ae (condExp_risfbfW_sigmaG_ae_eq_zero h1 h4 hs h7 hx₀_lp hxPrev₀_lp k)).trans
      (by simp only [condExp_zero]; rfl))

private lemma isMartingaleDifference_risfbfW_twoStep (h1 : G.IsStandingAssumption1)
    (h4 : G.IsStandingAssumption4 ℓ) (hs : s.IsPositive)
    (h7 : IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ)
    (hx₀_lp : MemLp x₀ 2 P) (hxPrev₀_lp : MemLp xPrev₀ 2 P)
    {hx₀ : Measurable x₀} {hxPrev₀ : Measurable xPrev₀}
    {hξ : ∀ j, Measurable (ξ j)} {hη : ∀ j, Measurable (η j)} (k : ℕ) :
    IsMartingaleDifference (Nat.rec (risfbfW G W s fEst α ρ x₀ xPrev₀ ξ η P k) fun _ _ ↦ 0)
      (twoStepFiltration (risfbfSigmaG x₀ xPrev₀ ξ η k)
        (risfbfSigmaG_le hx₀ hxPrev₀ hξ hη k)) P := by
  obtain ⟨_, _, _, _, _, hfEst, _, _⟩ := isStandingAssumption7_iff.mp h7
  have hmF1 := risfbfSigmaF_le hx₀ hxPrev₀ hξ hη (k + 1)
  have hB := (measurable_risfbfB W α ρ x₀ xPrev₀ ξ η h1 hs hfEst k).stronglyMeasurable
  have hce := (stronglyMeasurable_condExp (μ := P) (m := risfbfSigmaG x₀ xPrev₀ ξ η k)
    (f := risfbfB G W s fEst α ρ x₀ xPrev₀ ξ η k)).mono (risfbfSigmaG_le_succ x₀ xPrev₀ ξ η k)
  refine isMartingaleDifference_iff.mpr ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · cases n with | zero => exact (hB.sub hce).mono hmF1 | succ _ => exact stronglyMeasurable_zero
  · cases n with
    | zero => exact (memLp_risfbfW h1 h4 hs h7 hx₀_lp hxPrev₀_lp k).integrable one_le_two
    | succ _ => exact integrable_zero _ _ _
  · cases n with
    | zero => exact condExp_risfbfW_sigmaG_ae_eq_zero h1 h4 hs h7 hx₀_lp hxPrev₀_lp k
    | succ _ => simp only [condExp_zero]; rfl

/-- Integrability of the inner-product increment $\Delta N_k(p)$. -/
theorem integrable_risfbfDeltaN (h1 : G.IsStandingAssumption1) (h4 : G.IsStandingAssumption4 ℓ)
    (hs : s.IsPositive) (h7 : IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ)
    (hx₀_lp : MemLp x₀ 2 P) (hxPrev₀_lp : MemLp xPrev₀ 2 P) (p : PrimalDualSpace d m) (k : ℕ) :
    Integrable (risfbfDeltaN G W s fEst α ρ x₀ xPrev₀ ξ η P p k) P := by
  obtain ⟨_, hx₀, hxPrev₀, hξ, hη, _, _, _⟩ := isStandingAssumption7_iff.mp h7
  have hmd := isMartingaleDifference_risfbfW_twoStep (α := α) (ρ := ρ) h1 h4 hs h7 hx₀_lp hxPrev₀_lp
    (hx₀ := hx₀) (hxPrev₀ := hxPrev₀) (hξ := hξ) (hη := hη) k
  have hinn := hmd.integrable_inner_right (n := 0)
    (memLp_risfbfW (α := α) (ρ := ρ) h1 h4 hs h7 hx₀_lp hxPrev₀_lp k)
    ((memLp_const p).sub (memLp_risfbfY α ρ h1 h4 hs h7 hx₀_lp hxPrev₀_lp k))
  exact (hinn.const_mul (2 * ρ k)).congr (Filter.Eventually.of_forall fun ω ↦ by
    simp [risfbfDeltaN_def, fundamentalDeltaN_def])

/-- Conditional centeredness $\mathbb{E}[\Delta N_k(p) \mid \mathcal{F}_k] = 0$ almost surely. -/
theorem condExp_risfbfDeltaN_ae_eq_zero (h1 : G.IsStandingAssumption1)
    (h4 : G.IsStandingAssumption4 ℓ) (hs : s.IsPositive)
    (h7 : IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ)
    (hx₀_lp : MemLp x₀ 2 P) (hxPrev₀_lp : MemLp xPrev₀ 2 P) (p : PrimalDualSpace d m) (k : ℕ) :
    P[risfbfDeltaN G W s fEst α ρ x₀ xPrev₀ ξ η P p k | risfbfSigmaF x₀ xPrev₀ ξ η k] =ᵐ[P] 0 := by
  obtain ⟨_, hx₀, hxPrev₀, hξ, hη, hfEst, _, _⟩ := isStandingAssumption7_iff.mp h7
  have hmG := risfbfSigmaG_le hx₀ hxPrev₀ hξ hη k
  let : SigmaFinite (P.trim hmG) := sigmaFinite_trim_of_le hmG
  have hmd := isMartingaleDifference_risfbfW_twoStep (α := α) (ρ := ρ) h1 h4 hs h7 hx₀_lp hxPrev₀_lp
    (hx₀ := hx₀) (hxPrev₀ := hxPrev₀) (hξ := hξ) (hη := hη) k
  have hpY_sm : StronglyMeasurable[risfbfSigmaG x₀ xPrev₀ ξ η k]
      (fun ω ↦ p - risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω) :=
    (measurable_const.sub (measurable_risfbfY W α ρ x₀ xPrev₀ ξ η h1 hs hfEst k)).stronglyMeasurable
  let innFn : Ω → ℝ := fun ω ↦ ⟪risfbfW G W s fEst α ρ x₀ xPrev₀ ξ η P k ω,
    p - risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω⟫_ℝ
  have hG0 : P[risfbfDeltaN G W s fEst α ρ x₀ xPrev₀ ξ η P p k |
      risfbfSigmaG x₀ xPrev₀ ξ η k] =ᵐ[P] 0 := by
    rw [show risfbfDeltaN G W s fEst α ρ x₀ xPrev₀ ξ η P p k = (2 * ρ k) • innFn by
      ext ω; simp [innFn, risfbfDeltaN_def, fundamentalDeltaN_def]]
    filter_upwards [condExp_smul (2 * ρ k) innFn (risfbfSigmaG x₀ xPrev₀ ξ η k),
      hmd.condExp_inner_right_ae_eq_zero (n := 0) hpY_sm
        (memLp_risfbfW (α := α) (ρ := ρ) h1 h4 hs h7 hx₀_lp hxPrev₀_lp k)
        ((memLp_const p).sub (memLp_risfbfY α ρ h1 h4 hs h7 hx₀_lp hxPrev₀_lp k))] with ω hs1 hz
    change P[innFn | risfbfSigmaG x₀ xPrev₀ ξ η k] ω = 0 at hz
    simp only [Pi.smul_apply, Pi.zero_apply] at hs1 ⊢; rw [hs1, hz, smul_zero]
  exact (condExp_condExp_of_le (f := risfbfDeltaN G W s fEst α ρ x₀ xPrev₀ ξ η P p k)
    (risfbfSigmaF_le_G x₀ xPrev₀ ξ η k) hmG).symm.trans
    ((condExp_congr_ae hG0).trans (by simp only [condExp_zero]; rfl))

/-- Martingale-difference property of `risfbfDeltaN` with respect to `risfbfFiltrationF`. -/
theorem isMartingaleDifference_risfbfDeltaN (h1 : G.IsStandingAssumption1)
    (h4 : G.IsStandingAssumption4 ℓ) (hs : s.IsPositive)
    (h7 : IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ)
    (hx₀_lp : MemLp x₀ 2 P) (hxPrev₀_lp : MemLp xPrev₀ 2 P)
    (hx₀ : Measurable x₀) (hxPrev₀ : Measurable xPrev₀)
    (hξ : ∀ k, Measurable (ξ k)) (hη : ∀ k, Measurable (η k)) (p : PrimalDualSpace d m) :
    IsMartingaleDifference (risfbfDeltaN G W s fEst α ρ x₀ xPrev₀ ξ η P p)
      (risfbfFiltrationF hx₀ hxPrev₀ hξ hη) P := by
  obtain ⟨_, _, _, _, _, hfEst, _, _⟩ := isStandingAssumption7_iff.mp h7
  refine isMartingaleDifference_iff.mpr
    ⟨fun k ↦ ?_, fun k ↦ integrable_risfbfDeltaN (α := α) (ρ := ρ) h1 h4 hs h7 hx₀_lp hxPrev₀_lp p
        k,
      fun k ↦ by
        rw [risfbfFiltrationF_apply]
        exact condExp_risfbfDeltaN_ae_eq_zero (α := α) (ρ := ρ) h1 h4 hs h7 hx₀_lp hxPrev₀_lp p k⟩
  rw [risfbfFiltrationF_apply, show risfbfDeltaN G W s fEst α ρ x₀ xPrev₀ ξ η P p k =
    fun ω ↦ (2 * ρ k) * ⟪risfbfB G W s fEst α ρ x₀ xPrev₀ ξ η k ω -
      (P[risfbfB G W s fEst α ρ x₀ xPrev₀ ξ η k | risfbfSigmaG x₀ xPrev₀ ξ η k]) ω,
      p - risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω⟫_ℝ by
      ext ω; simp [risfbfDeltaN_def, fundamentalDeltaN_def, risfbfW_def]]
  have hW_sm := ((measurable_risfbfB W α ρ x₀ xPrev₀ ξ η h1 hs hfEst k).stronglyMeasurable).sub
    ((stronglyMeasurable_condExp (μ := P) (m := risfbfSigmaG x₀ xPrev₀ ξ η k)
      (f := risfbfB G W s fEst α ρ x₀ xPrev₀ ξ η k)).mono (risfbfSigmaG_le_succ x₀ xPrev₀ ξ η k))
  have hpY_sm : StronglyMeasurable[risfbfSigmaF x₀ xPrev₀ ξ η (k + 1)]
      (fun ω ↦ p - risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω) := by
    let : MeasurableSpace Ω := risfbfSigmaF x₀ xPrev₀ ξ η (k + 1)
    exact (measurable_const.sub ((measurable_risfbfY W α ρ x₀ xPrev₀ ξ η h1 hs hfEst k).mono
      (risfbfSigmaG_le_succ x₀ xPrev₀ ξ η k) le_rfl)).stronglyMeasurable
  exact (hW_sm.inner hpY_sm).const_mul (2 * ρ k)

omit [IsProbabilityMeasure P] in
private lemma condExp_metricNorm_sq_le_of_ae_eq [NeZero N] (hs : s.IsPositive)
    {mSub : MeasurableSpace Ω} {u e : Ω → PrimalDualSpace d m} {c : ℝ}
    (hu_lp : MemLp u 2 P) (he_lp : MemLp e 2 P) (hue : u =ᵐ[P] e)
    (hvar : P[fun ω ↦ ‖e ω‖ ^ 2 | mSub] ≤ᵐ[P] fun _ ↦ c) :
    P[fun ω ↦ metricNorm (invPrecondOp d m s) (u ω) ^ 2 | mSub] ≤ᵐ[P]
      fun _ ↦ (s.minEigenvalue)⁻¹ * c := by
  have hMinv := isMetricOperator_invPrecondOp (d := d) (m := m) hs
  have hinv_nn : 0 ≤ (s.minEigenvalue)⁻¹ := inv_nonneg.mpr (AgentStepSizes.minEigenvalue_pos hs).le
  have hu_int := integrable_metricNorm_sq_of_memLp hMinv hu_lp
  have he_int : Integrable (fun ω ↦ ‖e ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm he_lp.aestronglyMeasurable).mp he_lp
  have hpt : (fun ω ↦ metricNorm (invPrecondOp d m s) (u ω) ^ 2) ≤ᵐ[P]
      (s.minEigenvalue)⁻¹ • fun ω ↦ ‖e ω‖ ^ 2 := by
    filter_upwards [hue] with ω hω
    simp only [Pi.smul_apply, smul_eq_mul]; rw [hω, metricNorm_sq hMinv]; exact hMinv.le_upper (e ω)
  filter_upwards [condExp_mono hu_int (he_int.smul (s.minEigenvalue)⁻¹) hpt,
    condExp_smul (s.minEigenvalue)⁻¹ (fun ω ↦ ‖e ω‖ ^ 2) mSub, hvar] with ω h1 h2 h3
  rw [h2, Pi.smul_apply, smul_eq_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left h3 hinv_nn)

/-- Conditional second-moment bound $\mathbb{E}[\|U_k\|_{\Psi^{-1}}^2 \mid \mathcal{F}_k] \le
\lambda_{\min}(\Psi)^{-1} \sigma^2 / S_k$ almost surely. -/
theorem condExp_metricNorm_risfbfU_sq_le [NeZero N] (h1 : G.IsStandingAssumption1)
    (h4 : G.IsStandingAssumption4 ℓ) (hs : s.IsPositive)
    (h7 : IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ)
    (hx₀_lp : MemLp x₀ 2 P) (hxPrev₀_lp : MemLp xPrev₀ 2 P) (k : ℕ) :
    P[fun ω ↦ metricNorm (invPrecondOp d m s) (risfbfU G W s fEst α ρ x₀ xPrev₀ ξ η P k ω) ^ 2 |
        risfbfSigmaF x₀ xPrev₀ ξ η k] ≤ᵐ[P]
      fun _ ↦ (s.minEigenvalue)⁻¹ * (σ ^ 2 / (S k : ℝ)) := by
  obtain ⟨_, _, _, _, _, hfEst, hξ7, _⟩ := isStandingAssumption7_iff.mp h7
  obtain ⟨he_lp, _, hvar⟩ := hξ7 k _ (measurable_risfbfZ W α ρ x₀ xPrev₀ ξ η h1 hs hfEst k)
    (memLp_risfbfZ α ρ h1 h4 hs h7 hx₀_lp hxPrev₀_lp k)
  exact condExp_metricNorm_sq_le_of_ae_eq hs
    (memLp_risfbfU (α := α) (ρ := ρ) h1 h4 hs h7 hx₀_lp hxPrev₀_lp k) he_lp
    (risfbfU_ae_eq_stochasticError h1 h4 hs h7 hx₀_lp hxPrev₀_lp k) hvar

/-- Conditional second-moment bound $\mathbb{E}[\|W_k\|_{\Psi^{-1}}^2 \mid \mathcal{F}_k] \le
\lambda_{\min}(\Psi)^{-1} \sigma^2 / S_k$ almost surely. -/
theorem condExp_metricNorm_risfbfW_sq_le [NeZero N] (h1 : G.IsStandingAssumption1)
    (h4 : G.IsStandingAssumption4 ℓ) (hs : s.IsPositive)
    (h7 : IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ)
    (hx₀_lp : MemLp x₀ 2 P) (hxPrev₀_lp : MemLp xPrev₀ 2 P) (k : ℕ) :
    P[fun ω ↦ metricNorm (invPrecondOp d m s) (risfbfW G W s fEst α ρ x₀ xPrev₀ ξ η P k ω) ^ 2 |
        risfbfSigmaF x₀ xPrev₀ ξ η k] ≤ᵐ[P]
      fun _ ↦ (s.minEigenvalue)⁻¹ * (σ ^ 2 / (S k : ℝ)) := by
  obtain ⟨_, hx₀, hxPrev₀, hξ, hη, hfEst, _, hη7⟩ := isStandingAssumption7_iff.mp h7
  have hmF := risfbfSigmaF_le hx₀ hxPrev₀ hξ hη k
  have hmG := risfbfSigmaG_le hx₀ hxPrev₀ hξ hη k
  let : SigmaFinite (P.trim hmG) := sigmaFinite_trim_of_le hmG
  obtain ⟨he_lp, _, hvar⟩ := hη7 k _ (measurable_risfbfY W α ρ x₀ xPrev₀ ξ η h1 hs hfEst k)
    (memLp_risfbfY α ρ h1 h4 hs h7 hx₀_lp hxPrev₀_lp k)
  let wSq : Ω → ℝ := fun ω ↦
    metricNorm (invPrecondOp d m s) (risfbfW G W s fEst α ρ x₀ xPrev₀ ξ η P k ω) ^ 2
  have hG_le : P[wSq | risfbfSigmaG x₀ xPrev₀ ξ η k] ≤ᵐ[P]
      fun _ ↦ (s.minEigenvalue)⁻¹ * (σ ^ 2 / (S k : ℝ)) :=
    condExp_metricNorm_sq_le_of_ae_eq hs
      (memLp_risfbfW (α := α) (ρ := ρ) h1 h4 hs h7 hx₀_lp hxPrev₀_lp k) he_lp
      (risfbfW_ae_eq_stochasticError h1 h4 hs h7 hx₀_lp hxPrev₀_lp k) hvar
  filter_upwards [(condExp_condExp_of_le (f := wSq) (risfbfSigmaF_le_G x₀ xPrev₀ ξ η k) hmG).symm,
    condExp_mono integrable_condExp (integrable_const _) hG_le] with ω htower hle
  rw [htower]; exact hle.trans_eq (by rw [condExp_const hmF])

/-- Almost-sure summability of $(\mathbb{E}[\|U_k\|_{\Psi^{-1}}^2 \mid \mathcal{F}_k])_{k \in
\mathbb{N}}$ under Standing Assumptions 6 and 7. -/
theorem ae_summable_condExp_metricNorm_risfbfU_sq [NeZero N] (h1 : G.IsStandingAssumption1)
    (h4 : G.IsStandingAssumption4 ℓ) (h6 : IsStandingAssumption6 S) (hs : s.IsPositive)
    (h7 : IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ)
    (hx₀_lp : MemLp x₀ 2 P) (hxPrev₀_lp : MemLp xPrev₀ 2 P) :
    ∀ᵐ ω ∂P, Summable (fun k ↦
      (P[fun ω' ↦ metricNorm (invPrecondOp d m s)
        (risfbfU G W s fEst α ρ x₀ xPrev₀ ξ η P k ω') ^ 2 | risfbfSigmaF x₀ xPrev₀ ξ η k]) ω) :=
  ae_summable_of_condExp_sq_le h6 (fun _ _ ↦ sq_nonneg _)
    (condExp_metricNorm_risfbfU_sq_le h1 h4 hs h7 hx₀_lp hxPrev₀_lp)

/-- Almost-sure summability of $(\mathbb{E}[\|W_k\|_{\Psi^{-1}}^2 \mid \mathcal{F}_k])_{k \in
\mathbb{N}}$ under Standing Assumptions 6 and 7. -/
theorem ae_summable_condExp_metricNorm_risfbfW_sq [NeZero N] (h1 : G.IsStandingAssumption1)
    (h4 : G.IsStandingAssumption4 ℓ) (h6 : IsStandingAssumption6 S) (hs : s.IsPositive)
    (h7 : IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ)
    (hx₀_lp : MemLp x₀ 2 P) (hxPrev₀_lp : MemLp xPrev₀ 2 P) :
    ∀ᵐ ω ∂P, Summable (fun k ↦
      (P[fun ω' ↦ metricNorm (invPrecondOp d m s)
        (risfbfW G W s fEst α ρ x₀ xPrev₀ ξ η P k ω') ^ 2 | risfbfSigmaF x₀ xPrev₀ ξ η k]) ω) :=
  ae_summable_of_condExp_sq_le h6 (fun _ _ ↦ sq_nonneg _)
    (condExp_metricNorm_risfbfW_sq_le h1 h4 hs h7 hx₀_lp hxPrev₀_lp)

/-- Integrability of the quadratic perturbation increment $\Delta M_k$. -/
theorem integrable_risfbfDeltaM [NeZero N] (h1 : G.IsStandingAssumption1)
    (h4 : G.IsStandingAssumption4 ℓ) (hs : s.IsPositive)
    (h7 : IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ)
    (hx₀_lp : MemLp x₀ 2 P) (hxPrev₀_lp : MemLp xPrev₀ 2 P) (ν : ℝ) (k : ℕ) :
    Integrable (risfbfDeltaM G W s fEst α ρ x₀ xPrev₀ ξ η P ν ℓ k) P := by
  have hMinv := isMetricOperator_invPrecondOp (d := d) (m := m) hs
  have hU := memLp_risfbfU (α := α) (ρ := ρ) h1 h4 hs h7 hx₀_lp hxPrev₀_lp k
  have hW := memLp_risfbfW (α := α) (ρ := ρ) h1 h4 hs h7 hx₀_lp hxPrev₀_lp k
  have h1_int := (integrable_metricNorm_sq_of_memLp hMinv (hW.sub hU)).const_mul
    ((3 - ν) * ρ k / (1 + precondLipschitzConst G W ℓ s))
  have h2_int := (integrable_metricNorm_sq_of_memLp hMinv hU).const_mul (ν * ρ k)
  exact (h1_int.add h2_int).congr (Filter.Eventually.of_forall fun ω ↦ by
    simp [risfbfDeltaM_def, fundamentalDeltaM_def])

/-- Almost-sure summability of $(\mathbb{E}[\Delta M_k \mid \mathcal{F}_k])_{k \in \mathbb{N}}$
for bounded $0 \le \rho_k \le \rho_{\max}$ and $\nu \in [0, 3]$. -/
theorem ae_summable_condExp_risfbfDeltaM [NeZero N] (h1 : G.IsStandingAssumption1)
    (h4 : G.IsStandingAssumption4 ℓ) (h6 : IsStandingAssumption6 S) (hs : s.IsPositive)
    (h7 : IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ)
    (hx₀_lp : MemLp x₀ 2 P) (hxPrev₀_lp : MemLp xPrev₀ 2 P)
    {ν ρMax : ℝ} (hν0 : 0 ≤ ν) (hν3 : ν ≤ 3)
    (hρ0 : ∀ k, 0 ≤ ρ k) (hρ_ub : ∀ k, ρ k ≤ ρMax) :
    ∀ᵐ ω ∂P, Summable (fun k ↦
      (P[risfbfDeltaM G W s fEst α ρ x₀ xPrev₀ ξ η P ν ℓ k |
        risfbfSigmaF x₀ xPrev₀ ξ η k]) ω) := by
  have hMinv := isMetricOperator_invPrecondOp (d := d) (m := m) hs
  have hℓ := precondLipschitzConst_nonneg (G := G) (W := W) (ℓ := ℓ) hs
  let cMax : ℝ := (2 * (3 - ν) / (1 + precondLipschitzConst G W ℓ s) + ν) * ρMax
  have hall : ∀ k : ℕ, ∀ᵐ ω ∂P,
      0 ≤ (P[risfbfDeltaM G W s fEst α ρ x₀ xPrev₀ ξ η P ν ℓ k |
          risfbfSigmaF x₀ xPrev₀ ξ η k]) ω ∧
        (P[risfbfDeltaM G W s fEst α ρ x₀ xPrev₀ ξ η P ν ℓ k |
          risfbfSigmaF x₀ xPrev₀ ξ η k]) ω ≤
          cMax * ((P[fun ω' ↦ metricNorm (invPrecondOp d m s)
              (risfbfU G W s fEst α ρ x₀ xPrev₀ ξ η P k ω') ^ 2 |
              risfbfSigmaF x₀ xPrev₀ ξ η k]) ω +
            (P[fun ω' ↦ metricNorm (invPrecondOp d m s)
              (risfbfW G W s fEst α ρ x₀ xPrev₀ ξ η P k ω') ^ 2 |
              risfbfSigmaF x₀ xPrev₀ ξ η k]) ω) := fun k ↦ by
    let uSq : Ω → ℝ := fun ω ↦
      metricNorm (invPrecondOp d m s) (risfbfU G W s fEst α ρ x₀ xPrev₀ ξ η P k ω) ^ 2
    let wSq : Ω → ℝ := fun ω ↦
      metricNorm (invPrecondOp d m s) (risfbfW G W s fEst α ρ x₀ xPrev₀ ξ η P k ω) ^ 2
    have hU_int := integrable_metricNorm_sq_of_memLp hMinv
      (memLp_risfbfU (α := α) (ρ := ρ) h1 h4 hs h7 hx₀_lp hxPrev₀_lp k)
    have hW_int := integrable_metricNorm_sq_of_memLp hMinv
      (memLp_risfbfW (α := α) (ρ := ρ) h1 h4 hs h7 hx₀_lp hxPrev₀_lp k)
    have hM_int := integrable_risfbfDeltaM (α := α) (ρ := ρ) h1 h4 hs h7 hx₀_lp hxPrev₀_lp ν k
    have hpt_nn : 0 ≤ᵐ[P] risfbfDeltaM G W s fEst α ρ x₀ xPrev₀ ξ η P ν ℓ k :=
      Filter.Eventually.of_forall fun _ ↦
        show (0 : ℝ) ≤ _ from fundamentalDeltaM_nonneg s hν0 hν3 hℓ (hρ0 k) _ _
    have hpt_le : risfbfDeltaM G W s fEst α ρ x₀ xPrev₀ ξ η P ν ℓ k ≤ᵐ[P] cMax • (uSq + wSq) :=
      Filter.Eventually.of_forall fun ω ↦
        show _ ≤ cMax * (uSq ω + wSq ω) from
          fundamentalDeltaM_le_add_sq hs hν0 hν3 hℓ (hρ0 k) (hρ_ub k) _ _
    filter_upwards [condExp_nonneg hpt_nn, condExp_mono hM_int ((hU_int.add hW_int).smul cMax)
        hpt_le, condExp_smul cMax (uSq + wSq) (risfbfSigmaF x₀ xPrev₀ ξ η k),
      condExp_add hU_int hW_int (risfbfSigmaF x₀ xPrev₀ ξ η k)] with ω hnn hle hsm hadd
    rw [hsm, Pi.smul_apply, smul_eq_mul, hadd, Pi.add_apply] at hle; exact ⟨hnn, hle⟩
  filter_upwards [ae_all_iff.mpr hall,
    ae_summable_condExp_metricNorm_risfbfU_sq h1 h4 h6 hs h7 hx₀_lp hxPrev₀_lp,
    ae_summable_condExp_metricNorm_risfbfW_sq h1 h4 h6 hs h7 hx₀_lp hxPrev₀_lp] with ω hω hSU hSW
  exact Summable.of_nonneg_of_le (fun k ↦ (hω k).1) (fun k ↦ (hω k).2)
    ((hSU.add hSW).mul_left cMax)

end ConditionalMoments

/-! ### Stochastic Lemma 4, stochastic Lemma 5, and monotone-$\alpha_k$ Lyapunov inequality -/

section StochasticRecursionsHelpers
variable {N : ℕ} {d : Fin N → ℕ} {m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma integrable_metricResidualPsi_sq [NeZero N] [IsFiniteMeasure P]
    {G : CoupledCompositeGame N d m} (W : Matrix (Fin N) (Fin N) ℝ) {s : AgentStepSizes N}
    {ℓ : ℝ≥0} (h1 : G.IsStandingAssumption1) (h4 : G.IsStandingAssumption4 ℓ) (hs : s.IsPositive)
    {z : Ω → PrimalDualSpace d m} (hz : MemLp z 2 P) :
    Integrable (fun ω ↦ metricResidualPsi G W s (z ω) ^ 2) P := by
  have hM := isMetricOperator_precondOp (d := d) (m := m) hs
  have harg := hz.sub ((invPrecondOp d m s).comp_memLp' (memLp_distributedForwardOp_comp W h4 hz))
  have hc : 0 < Real.sqrt s.minEigenvalue := Real.sqrt_pos.mpr (AgentStepSizes.minEigenvalue_pos hs)
  let lipC := Real.sqrt s.maxEigenvalue / Real.sqrt s.minEigenvalue
  have hres_lp : MemLp (fun ω ↦ warpedResolvent G s (z ω - invPrecondOp d m s
      (distributedForwardOp G W (z ω)))) 2 P :=
    ((memLp_const ‖warpedResolvent G s 0‖).add (harg.norm.const_mul lipC)).mono'
      ((continuous_warpedResolvent h1 hs).comp_aestronglyMeasurable harg.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ by
        set u := z ω - invPrecondOp d m s (distributedForwardOp G W (z ω))
        change ‖warpedResolvent G s u‖ ≤ ‖warpedResolvent G s 0‖ + lipC * ‖u‖
        have hlow := sqrt_lower_mul_norm_le_metricNorm hM
          (warpedResolvent G s u - warpedResolvent G s 0)
        have hne := metricNorm_warpedResolvent_sub_le h1 hs u 0; rw [sub_zero] at hne
        have hupp := metricNorm_le_sqrt_upper_mul_norm hM u
        have hsub : ‖warpedResolvent G s u - warpedResolvent G s 0‖ ≤ lipC * ‖u‖ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]; linarith
        linarith [norm_le_insert' (warpedResolvent G s u) (warpedResolvent G s 0)])
  rw [show (fun ω ↦ metricResidualPsi G W s (z ω) ^ 2) = fun ω ↦ metricNorm (precondOp d m s)
    (z ω - warpedResolvent G s (z ω - invPrecondOp d m s (distributedForwardOp G W (z ω)))) ^ 2 by
      ext ω; rw [metricResidualPsi_def]]
  exact integrable_metricNorm_sq_of_memLp hM (hz.sub hres_lp)

private lemma integrable_paperLyapunovH_comp [IsFiniteMeasure P]
    {M : PrimalDualSpace d m →L[ℝ] PrimalDualSpace d m} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (ν ℓVPsi a r : ℝ) (p : PrimalDualSpace d m)
    {x xPrev : Ω → PrimalDualSpace d m} (hx : MemLp x 2 P) (hPrev : MemLp xPrev 2 P) :
    Integrable (fun ω ↦ paperLyapunovH M ν ℓVPsi a r (x ω) (xPrev ω) p) P := by
  simp only [paperLyapunovH_def]
  exact ((integrable_metricNorm_sq_of_memLp hM (hx.sub (memLp_const p))).sub
    ((integrable_metricNorm_sq_of_memLp hM (hPrev.sub (memLp_const p))).const_mul a)).add
    ((integrable_metricNorm_sq_of_memLp hM (hx.sub hPrev)).const_mul
      ((1 - a) * ((3 - ν) / (2 * r * (1 + ℓVPsi)) - 1)))

private lemma stronglyMeasurable_paperLyapunovH_comp {mSub : MeasurableSpace Ω}
    (M : PrimalDualSpace d m →L[ℝ] PrimalDualSpace d m) (ν ℓVPsi a r : ℝ)
    (p : PrimalDualSpace d m) {x xPrev : Ω → PrimalDualSpace d m}
    (hx : Measurable[mSub] x) (hPrev : Measurable[mSub] xPrev) :
    StronglyMeasurable[mSub] (fun ω ↦ paperLyapunovH M ν ℓVPsi a r (x ω) (xPrev ω) p) := by
  let : MeasurableSpace Ω := mSub; simp only [paperLyapunovH_def]
  exact (((((continuous_metricNorm M).pow 2).measurable.comp (hx.sub measurable_const)).sub
    ((((continuous_metricNorm M).pow 2).measurable.comp (hPrev.sub measurable_const)).const_mul
      a)).add
    ((((continuous_metricNorm M).pow 2).measurable.comp (hx.sub hPrev)).const_mul
      ((1 - a) * ((3 - ν) / (2 * r * (1 + ℓVPsi)) - 1)))).stronglyMeasurable

private lemma condExp_lyapunov_step_le [IsFiniteMeasure P] {mSub : MeasurableSpace Ω}
    (hmSub : mSub ≤ mΩ) {LNext LCur diss mFn nFn : Ω → ℝ} {c : ℝ}
    (hLNext_int : Integrable LNext P) (hLCur_int : Integrable LCur P)
    (hdiss_int : Integrable diss P) (hm_int : Integrable mFn P) (hn_int : Integrable nFn P)
    (hLCur_sm : StronglyMeasurable[mSub] LCur) (hdiss_sm : StronglyMeasurable[mSub] diss)
    (hn_zero : P[nFn | mSub] =ᵐ[P] 0)
    (hpt : ∀ᵐ ω ∂P, LNext ω ≤ LCur ω - diss ω + c * mFn ω + c * nFn ω) :
    P[LNext | mSub] ≤ᵐ[P] fun ω ↦ LCur ω - diss ω + c * (P[mFn | mSub]) ω := by
  let : SigmaFinite (P.trim hmSub) := sigmaFinite_trim_of_le hmSub
  have hsub_int := hLCur_int.sub hdiss_int; have hsub_sm := hLCur_sm.sub hdiss_sm
  have hpt' : LNext ≤ᵐ[P] ((LCur - diss) + c • mFn) + c • nFn :=
    hpt.mono fun ω hω ↦ by simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; exact
      hω
  filter_upwards [condExp_mono hLNext_int ((hsub_int.add (hm_int.smul c)).add (hn_int.smul c)) hpt',
    condExp_add (hsub_int.add (hm_int.smul c)) (hn_int.smul c) mSub,
    condExp_add hsub_int (hm_int.smul c) mSub, condExp_smul c mFn mSub, condExp_smul c nFn mSub,
    hn_zero] with ω hle ha1 ha2 hsM hsN hN0
  rw [ha1, Pi.add_apply, ha2, Pi.add_apply, condExp_of_stronglyMeasurable hmSub hsub_sm hsub_int,
    Pi.sub_apply, hsM, Pi.smul_apply, smul_eq_mul, hsN, Pi.smul_apply, hN0, Pi.zero_apply,
    smul_zero, add_zero] at hle
  exact hle

end StochasticRecursionsHelpers

section StochasticRecursions
variable {N : ℕ} {d : Fin N → ℕ} {m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {Θ : ℕ → Type*} [∀ k, MeasurableSpace (Θ k)]
  {G : CoupledCompositeGame N d m} {W : Matrix (Fin N) (Fin N) ℝ} {s : AgentStepSizes N}
  {fEst : (k : ℕ) → CollectivePrimalSpace d → Θ k → CollectivePrimalSpace d} {α ρ : ℕ → ℝ}
  {x₀ xPrev₀ : Ω → PrimalDualSpace d m} {ξ η : (k : ℕ) → Ω → Θ k} {ℓ : ℝ≥0} {S : ℕ → ℕ} {σ : ℝ}

/-- Stochastic inexact warped-resolvent residual bound along `RISFBF`:
$-\|Z_k - Y_k\|_\Psi^2 \le \|U_k\|_{\Psi^{-1}}^2 - \frac{1}{2} r_\Psi(Z_k)^2$ almost surely. -/
theorem stochastic_lemma_yzg (h1 : G.IsStandingAssumption1) (h4 : G.IsStandingAssumption4 ℓ)
    (hs : s.IsPositive) (h7 : IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ)
    (hx₀_lp : MemLp x₀ 2 P) (hxPrev₀_lp : MemLp xPrev₀ 2 P) (k : ℕ) :
    ∀ᵐ ω ∂P, -metricNorm (precondOp d m s)
        (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω -
          risfbfY G W s fEst α ρ x₀ xPrev₀ ξ η k ω) ^ 2 ≤
      metricNorm (invPrecondOp d m s) (risfbfU G W s fEst α ρ x₀ xPrev₀ ξ η P k ω) ^ 2 -
        (1 / 2) * metricResidualPsi G W s (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) ^ 2 := by
  filter_upwards [risfbfU_ae_eq_stochasticError (α := α) (ρ := ρ) h1 h4 hs h7 hx₀_lp hxPrev₀_lp k]
    with ω hU
  rw [hU, stochasticError_def, ← risfbfA_eq, risfbfY_eq]
  exact neg_metricNorm_sub_warpedResolvent_sq_le (W := W) h1 hs _ _

/-- Stochastic pre-Young anchor inequality along `RISFBF` for any $p \in \mathrm{zer}(V + T)$,
$\nu \ge 0$ with $2 \ell_{V,\Psi} \le 1 - \nu$, and $\rho_k > 0$. -/
theorem stochastic_fundamental_recursion_anchor [NeZero N] (h1 : G.IsStandingAssumption1)
    (h4 : G.IsStandingAssumption4 ℓ) (h5 : IsStandingAssumption5 W) (hs : s.IsPositive)
    (h7 : IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ)
    (hx₀_lp : MemLp x₀ 2 P) (hxPrev₀_lp : MemLp xPrev₀ 2 P)
    {p : PrimalDualSpace d m} (hp : p ∈ zeroSet (distributedInclusionOp G W))
    {ν : ℝ} (hν0 : 0 ≤ ν) (hStepBound : 2 * precondLipschitzConst G W ℓ s ≤ 1 - ν)
    {k : ℕ} (hρ : 0 < ρ k) :
    ∀ᵐ ω ∂P, metricNorm (precondOp d m s)
        (risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η (k + 1) ω - p) ^ 2 ≤
      metricNorm (precondOp d m s) (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω - p) ^ 2 -
        ((3 - ν) / (2 * ρ k * (1 + precondLipschitzConst G W ℓ s)) - 1) *
          metricNorm (precondOp d m s) (risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η (k + 1) ω -
            risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) ^ 2 -
        (ν * ρ k / 2) * metricResidualPsi G W s (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) ^ 2 +
        (risfbfDeltaM G W s fEst α ρ x₀ xPrev₀ ξ η P ν ℓ k ω +
          risfbfDeltaN G W s fEst α ρ x₀ xPrev₀ ξ η P p k ω) := by
  filter_upwards [risfbfU_ae_eq_stochasticError (α := α) (ρ := ρ) h1 h4 hs h7 hx₀_lp hxPrev₀_lp k,
    risfbfW_ae_eq_stochasticError (α := α) (ρ := ρ) h1 h4 hs h7 hx₀_lp hxPrev₀_lp k] with ω hU hW
  have hdet := fundamental_recursion_anchor h1 h4 h5 hs hp hν0 hStepBound hρ
    (risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k ω) (risfbfPrev G W s fEst α ρ x₀ xPrev₀ ξ η k ω)
    (risfbfA G W s fEst α ρ x₀ xPrev₀ ξ η k ω) (risfbfB G W s fEst α ρ x₀ xPrev₀ ξ η k ω) (α k)
  dsimp only at hdet
  rw [← risfbfZ_eq, ← risfbfY_eq, ← risfbfR_eq_add, ← risfbfX_succ_eq_risfbfR] at hdet
  dsimp only [risfbfDeltaM, risfbfDeltaN]
  rw [hU, hW, stochasticError_def, stochasticError_def, ← risfbfA_eq, ← risfbfB_eq]; exact hdet

/-- Stochastic fundamental recursion along `RISFBF` for any $p \in \mathrm{zer}(V + T)$. -/
theorem stochastic_fundamental_recursion [NeZero N] (h1 : G.IsStandingAssumption1)
    (h4 : G.IsStandingAssumption4 ℓ) (h5 : IsStandingAssumption5 W) (hs : s.IsPositive)
    (h7 : IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ)
    (hx₀_lp : MemLp x₀ 2 P) (hxPrev₀_lp : MemLp xPrev₀ 2 P)
    {p : PrimalDualSpace d m} (hp : p ∈ zeroSet (distributedInclusionOp G W))
    {ν : ℝ} (hν0 : 0 ≤ ν) (hStepBound : 2 * precondLipschitzConst G W ℓ s ≤ 1 - ν)
    {k : ℕ} (hρ : 0 < ρ k) (hα : 0 ≤ α k)
    (hρ_ub : 2 * ρ k * (1 + precondLipschitzConst G W ℓ s) ≤ 3 - ν) :
    ∀ᵐ ω ∂P, metricNorm (precondOp d m s)
        (risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η (k + 1) ω - p) ^ 2 ≤
      (1 + α k) * metricNorm (precondOp d m s)
          (risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k ω - p) ^ 2 -
        α k * metricNorm (precondOp d m s)
          (risfbfPrev G W s fEst α ρ x₀ xPrev₀ ξ η k ω - p) ^ 2 +
        risfbfDeltaM G W s fEst α ρ x₀ xPrev₀ ξ η P ν ℓ k ω +
        risfbfDeltaN G W s fEst α ρ x₀ xPrev₀ ξ η P p k ω -
        (ν * ρ k / 2) * metricResidualPsi G W s (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) ^ 2 +
        α k * metricNorm (precondOp d m s) (risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k ω -
            risfbfPrev G W s fEst α ρ x₀ xPrev₀ ξ η k ω) ^ 2 *
          (2 * α k + (3 - ν) * (1 - α k) / (2 * ρ k * (1 + precondLipschitzConst G W ℓ s))) -
        (1 - α k) * ((3 - ν) / (2 * ρ k * (1 + precondLipschitzConst G W ℓ s)) - 1) *
          metricNorm (precondOp d m s) (risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η (k + 1) ω -
            risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k ω) ^ 2 := by
  filter_upwards [risfbfU_ae_eq_stochasticError (α := α) (ρ := ρ) h1 h4 hs h7 hx₀_lp hxPrev₀_lp k,
    risfbfW_ae_eq_stochasticError (α := α) (ρ := ρ) h1 h4 hs h7 hx₀_lp hxPrev₀_lp k] with ω hU hW
  have hdet := fundamental_recursion h1 h4 h5 hs hp hν0 hStepBound hρ hα hρ_ub
    (risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k ω) (risfbfPrev G W s fEst α ρ x₀ xPrev₀ ξ η k ω)
    (risfbfA G W s fEst α ρ x₀ xPrev₀ ξ η k ω) (risfbfB G W s fEst α ρ x₀ xPrev₀ ξ η k ω)
  dsimp only at hdet
  rw [← risfbfZ_eq, ← risfbfY_eq, ← risfbfR_eq_add, ← risfbfX_succ_eq_risfbfR] at hdet
  dsimp only [risfbfDeltaM, risfbfDeltaN]
  rw [hU, hW, stochasticError_def, stochasticError_def, ← risfbfA_eq, ← risfbfB_eq]; exact hdet

/-- Conditional Lyapunov inequality $\mathbb{E}[H_{k+1}(p) \mid \mathcal{F}_k] \le H_k(p) -
\delta_k + \mathbb{E}[\Delta M_k \mid \mathcal{F}_k]$ almost surely along a non-decreasing inertial
schedule $\alpha_k \le \alpha_{k+1}$. -/
theorem condExp_paperLyapunovH_step_le_of_monotone [NeZero N] (h1 : G.IsStandingAssumption1)
    (h4 : G.IsStandingAssumption4 ℓ) (h5 : IsStandingAssumption5 W) (hs : s.IsPositive)
    (h7 : IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ)
    (hx₀_lp : MemLp x₀ 2 P) (hxPrev₀_lp : MemLp xPrev₀ 2 P)
    {p : PrimalDualSpace d m} (hp : p ∈ zeroSet (distributedInclusionOp G W))
    {ν αBar : ℝ} (hν : ν ∈ Ioo 0 1) (hαBar : αBar ∈ Ico 0 1)
    (hStepBound : 2 * precondLipschitzConst G W ℓ s ≤ 1 - ν)
    (hα : ∀ j, α j ∈ Icc 0 αBar) {k : ℕ} (hmono : α k ≤ α (k + 1)) :
    let ℓVPsi := precondLipschitzConst G W ℓ s
    let ρSched := fun j ↦ risfbfRho ν αBar ℓVPsi (α j)
    let HProc := fun j ω ↦ paperLyapunovH (precondOp d m s) ν ℓVPsi (α j) (ρSched j)
      (risfbfX G W s fEst α ρSched x₀ xPrev₀ ξ η j ω)
      (risfbfPrev G W s fEst α ρSched x₀ xPrev₀ ξ η j ω) p
    let δk := fun ω ↦ (ν * ρSched k / 2) *
        metricResidualPsi G W s (risfbfZ G W s fEst α ρSched x₀ xPrev₀ ξ η k ω) ^ 2 -
      (2 * α k ^ 2 + (1 - α k) * (1 - (3 - ν) * (1 - α k) / (2 * ρSched k * (1 + ℓVPsi)))) *
        metricNorm (precondOp d m s) (risfbfX G W s fEst α ρSched x₀ xPrev₀ ξ η k ω -
          risfbfPrev G W s fEst α ρSched x₀ xPrev₀ ξ η k ω) ^ 2
    P[HProc (k + 1) | risfbfSigmaF x₀ xPrev₀ ξ η k] ≤ᵐ[P]
      fun ω ↦ HProc k ω - δk ω +
        (P[risfbfDeltaM G W s fEst α ρSched x₀ xPrev₀ ξ η P ν ℓ k |
          risfbfSigmaF x₀ xPrev₀ ξ η k]) ω := by
  intro ℓVPsi ρSched HProc δk
  obtain ⟨_, hx₀, hxPrev₀, hξ, hη, hfEst, _, _⟩ := isStandingAssumption7_iff.mp h7
  have hM := isMetricOperator_precondOp (d := d) (m := m) hs
  have hℓ : 0 ≤ ℓVPsi := precondLipschitzConst_nonneg hs
  have hρ_ub : 2 * ρSched k * (1 + ℓVPsi) ≤ 3 - ν := by
    have h := (le_div_iff₀ (by linarith : 0 < 2 * (1 + ℓVPsi))).mp
      (risfbfRho_upper_bound hν hαBar hℓ (hα k))
    dsimp only [ρSched]; linarith
  have hH_int : ∀ j, Integrable (HProc j) P := fun j ↦
    integrable_paperLyapunovH_comp hM ν ℓVPsi (α j) (ρSched j) p
      (memLp_risfbfX α ρSched h1 h4 hs h7 hx₀_lp hxPrev₀_lp j)
      (memLp_risfbfPrev α ρSched h1 h4 hs h7 hx₀_lp hxPrev₀_lp j)
  have hXk := memLp_risfbfX α ρSched h1 h4 hs h7 hx₀_lp hxPrev₀_lp k
  have hPk := memLp_risfbfPrev α ρSched h1 h4 hs h7 hx₀_lp hxPrev₀_lp k
  have hZk := memLp_risfbfZ α ρSched h1 h4 hs h7 hx₀_lp hxPrev₀_lp k
  have hδ_int : Integrable δk P :=
    ((integrable_metricResidualPsi_sq W h1 h4 hs hZk).const_mul _).sub
      ((integrable_metricNorm_sq_of_memLp hM (hXk.sub hPk)).const_mul _)
  have hXm := measurable_risfbfX W α ρSched x₀ xPrev₀ ξ η h1 hs hfEst k
  have hPm := measurable_risfbfPrev W α ρSched x₀ xPrev₀ ξ η h1 hs hfEst k
  have hZm := measurable_risfbfZ W α ρSched x₀ xPrev₀ ξ η h1 hs hfEst k
  have hH_sm := stronglyMeasurable_paperLyapunovH_comp (precondOp d m s) ν ℓVPsi (α k) (ρSched k) p
    hXm hPm
  have hδ_sm : StronglyMeasurable[risfbfSigmaF x₀ xPrev₀ ξ η k] δk := by
    let : MeasurableSpace Ω := risfbfSigmaF x₀ xPrev₀ ξ η k
    exact (((((continuous_metricResidualPsi h1 h4 hs).pow 2).measurable.comp hZm).const_mul _).sub
      ((((continuous_metricNorm _).pow 2).measurable.comp (hXm.sub hPm)).const_mul
        _)).stronglyMeasurable
  have hstep := condExp_lyapunov_step_le (risfbfSigmaF_le hx₀ hxPrev₀ hξ hη k) (c := 1)
    (hH_int (k + 1)) (hH_int k) hδ_int
    (integrable_risfbfDeltaM (α := α) (ρ := ρSched) h1 h4 hs h7 hx₀_lp hxPrev₀_lp ν k)
    (integrable_risfbfDeltaN (α := α) (ρ := ρSched) h1 h4 hs h7 hx₀_lp hxPrev₀_lp p k)
    hH_sm hδ_sm
    (condExp_risfbfDeltaN_ae_eq_zero (α := α) (ρ := ρSched) h1 h4 hs h7 hx₀_lp hxPrev₀_lp p k) ?_
  · simpa only [one_mul] using hstep
  · filter_upwards [stochastic_fundamental_recursion (α := α) (ρ := ρSched) h1 h4 h5 hs h7
      hx₀_lp hxPrev₀_lp hp hν.1.le hStepBound (risfbfRho_pos hν hαBar hℓ (α k)) (hα k).1 hρ_ub]
      with ω hrec
    have hp_step := paperLyapunovH_step_le_of_monotone (M := precondOp d m s) hν hαBar hℓ hα hmono
      (xNext := risfbfX G W s fEst α ρSched x₀ xPrev₀ ξ η (k + 1) ω)
      (x := risfbfX G W s fEst α ρSched x₀ xPrev₀ ξ η k ω)
      (xPrev := risfbfPrev G W s fEst α ρSched x₀ xPrev₀ ξ η k ω) (p := p)
      (dissTerm := (ν * ρSched k / 2) *
        metricResidualPsi G W s (risfbfZ G W s fEst α ρSched x₀ xPrev₀ ξ η k ω) ^ 2)
      (noiseTerm := risfbfDeltaM G W s fEst α ρSched x₀ xPrev₀ ξ η P ν ℓ k ω +
        risfbfDeltaN G W s fEst α ρSched x₀ xPrev₀ ξ η P p k ω) (by linarith)
    dsimp only [HProc, δk]; rw [risfbfPrev_succ]; linarith

end StochasticRecursions

/-! ### Theorem 1: Global almost-sure convergence without inertial monotonicity -/

section GlobalConvergenceHelpers
variable {N : ℕ} {d : Fin N → ℕ} {m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma precondLipschitz_step_bound [NeZero N] {G : CoupledCompositeGame N d m}
    {W : Matrix (Fin N) (Fin N) ℝ} {ℓ : ℝ≥0} {s : AgentStepSizes N} {ν : ℝ}
    (hs : s.IsPositive) (hν : ν ∈ Ioo 0 1)
    (hStep : 2 * (forwardLipschitzConst G W ℓ : ℝ) / (1 - ν) ≤ s.minEigenvalue) :
    2 * precondLipschitzConst G W ℓ s ≤ 1 - ν := by
  have h1ν : 0 < 1 - ν := sub_pos.mpr hν.2
  have hmin : 0 < s.minEigenvalue := AgentStepSizes.minEigenvalue_pos hs
  have hmul := (div_le_iff₀ h1ν).mp hStep
  rw [precondLipschitzConst_def, ← mul_div_assoc, div_le_iff₀ hmin]; linarith

private lemma tendsto_of_sq_tendsto_zero {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    (hsq : Tendsto (fun k ↦ u k ^ 2) atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) := by
  have h0 := Real.continuous_sqrt.tendsto 0; rw [Real.sqrt_zero] at h0
  exact (h0.comp hsq).congr fun k ↦ Real.sqrt_sq (hu k)

private lemma integrable_anchoredLyapunovE_comp [IsFiniteMeasure P]
    {M : PrimalDualSpace d m →L[ℝ] PrimalDualSpace d m} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (ν αBar : ℝ) (α : ℕ → ℝ) (p : PrimalDualSpace d m) (k : ℕ)
    {x xPrev : Ω → PrimalDualSpace d m} (hx : MemLp x 2 P) (hPrev : MemLp xPrev 2 P) :
    Integrable (fun ω ↦ anchoredLyapunovE M ν αBar α (x ω) (xPrev ω) p k) P := by
  simp only [anchoredLyapunovE_def]
  exact (integrable_metricNorm_sq_of_memLp hM
    ((hx.sub (memLp_const p)).add ((hx.sub hPrev).const_smul (inertialAnchorCoeff α k)))).add
    ((integrable_metricNorm_sq_of_memLp hM (hx.sub hPrev)).const_mul
      (2 * αBar / (1 - αBar) * inertialAnchorCoeff α k -
        inertialAnchorCoeff α k ^ 2 + anchoredStepEps ν αBar))

private lemma stronglyMeasurable_anchoredLyapunovE_comp {mSub : MeasurableSpace Ω}
    (M : PrimalDualSpace d m →L[ℝ] PrimalDualSpace d m) (ν αBar : ℝ) (α : ℕ → ℝ)
    (p : PrimalDualSpace d m) (k : ℕ) {x xPrev : Ω → PrimalDualSpace d m}
    (hx : Measurable[mSub] x) (hPrev : Measurable[mSub] xPrev) :
    StronglyMeasurable[mSub] (fun ω ↦ anchoredLyapunovE M ν αBar α (x ω) (xPrev ω) p k) := by
  let : MeasurableSpace Ω := mSub; simp only [anchoredLyapunovE_def]
  exact (((((continuous_metricNorm M).pow 2).measurable.comp
    ((hx.sub measurable_const).add ((hx.sub hPrev).const_smul (inertialAnchorCoeff α k)))).add
    ((((continuous_metricNorm M).pow 2).measurable.comp (hx.sub hPrev)).const_mul
      (2 * αBar / (1 - αBar) * inertialAnchorCoeff α k -
        inertialAnchorCoeff α k ^ 2 + anchoredStepEps ν αBar)))).stronglyMeasurable

end GlobalConvergenceHelpers

section GlobalConvergence
variable {N : ℕ} [NeZero N] {d : Fin N → ℕ} {m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {Θ : ℕ → Type*} [∀ k, MeasurableSpace (Θ k)]
  {G : CoupledCompositeGame N d m} {W : Matrix (Fin N) (Fin N) ℝ} {ℓ : ℝ≥0}
  {S : ℕ → ℕ} {s : AgentStepSizes N}
  {fEst : (k : ℕ) → CollectivePrimalSpace d → Θ k → CollectivePrimalSpace d}
  {ξ η : (k : ℕ) → Ω → Θ k} {σ ν αBar : ℝ} {α : ℕ → ℝ}

private lemma ae_step_residual_and_anchoredLyapunovE_tendsto
    {x₀ xPrev₀ : Ω → PrimalDualSpace d m}
    (h1 : G.IsStandingAssumption1) (h4 : G.IsStandingAssumption4 ℓ) (h5 : IsStandingAssumption5 W)
    (h6 : IsStandingAssumption6 S) (hs : s.IsPositive)
    (h7 : IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ)
    (hx₀_lp : MemLp x₀ 2 P) (hxPrev₀_lp : MemLp xPrev₀ 2 P)
    (hν : ν ∈ Ioo 0 1) (hStep : 2 * precondLipschitzConst G W ℓ s ≤ 1 - ν)
    (hαBar : αBar ∈ Ico 0 1) (hα : ∀ k, α k ∈ Icc 0 αBar)
    {ρ : ℕ → ℝ} (hρ_eq : ρ = fun k ↦ risfbfRho ν αBar (precondLipschitzConst G W ℓ s) (α k))
    {p : PrimalDualSpace d m} (hp : p ∈ zeroSet (distributedInclusionOp G W)) :
    (∀ᵐ ω ∂P, Tendsto (fun k ↦ metricNorm (precondOp d m s)
          (risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k ω -
            risfbfPrev G W s fEst α ρ x₀ xPrev₀ ξ η k ω)) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ metricResidualPsi G W s
          (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω)) atTop (𝓝 0)) ∧
      ∀ᵐ ω ∂P, ∃ L : ℝ, Tendsto
        (fun k ↦ anchoredLyapunovE (precondOp d m s) ν αBar α
          (risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k ω)
          (risfbfPrev G W s fEst α ρ x₀ xPrev₀ ξ η k ω) p k) atTop (𝓝 L) := by
  subst hρ_eq
  obtain ⟨_, hx₀, hxPrev₀, hξ, hη, hfEst, _, _⟩ := isStandingAssumption7_iff.mp h7
  let ℱ := risfbfFiltrationF hx₀ hxPrev₀ hξ hη
  set ℓVPsi := precondLipschitzConst G W ℓ s
  set ρ := fun k ↦ risfbfRho ν αBar ℓVPsi (α k)
  have hM := isMetricOperator_precondOp (d := d) (m := m) hs
  have hℓ : 0 ≤ ℓVPsi := precondLipschitzConst_nonneg hs
  have hStepHalf : 2 * ℓVPsi ≤ 1 - ν / 2 := by linarith [hν.1]
  let EProc : ℕ → Ω → ℝ := fun k ω ↦ anchoredLyapunovE (precondOp d m s) ν αBar α
    (risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k ω)
    (risfbfPrev G W s fEst α ρ x₀ xPrev₀ ξ η k ω) p k
  let θ : ℕ → Ω → ℝ := fun k ω ↦ (anchoredStepEps ν αBar / 2) *
      metricNorm (precondOp d m s) (risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k ω -
        risfbfPrev G W s fEst α ρ x₀ xPrev₀ ξ η k ω) ^ 2 +
    (1 + inertialAnchorCoeff α (k + 1)) * ((ν / 2) * ρ k / 2 *
      metricResidualPsi G W s (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) ^ 2)
  let ηProc : ℕ → Ω → ℝ := fun k ω ↦ (1 + inertialAnchorCoeff α (k + 1)) *
    (P[risfbfDeltaM G W s fEst α ρ x₀ xPrev₀ ξ η P (ν / 2) ℓ k | risfbfSigmaF x₀ xPrev₀ ξ η k]) ω
  have hE_sm : ∀ k, StronglyMeasurable[risfbfSigmaF x₀ xPrev₀ ξ η k] (EProc k) := fun k ↦
    stronglyMeasurable_anchoredLyapunovE_comp (precondOp d m s) ν αBar α p k
      (measurable_risfbfX W α ρ x₀ xPrev₀ ξ η h1 hs hfEst k)
      (measurable_risfbfPrev W α ρ x₀ xPrev₀ ξ η h1 hs hfEst k)
  have hθ_sm : ∀ k, StronglyMeasurable[risfbfSigmaF x₀ xPrev₀ ξ η k] (θ k) := fun k ↦ by
    let : MeasurableSpace Ω := risfbfSigmaF x₀ xPrev₀ ξ η k
    have hXm := measurable_risfbfX W α ρ x₀ xPrev₀ ξ η h1 hs hfEst k
    have hPm := measurable_risfbfPrev W α ρ x₀ xPrev₀ ξ η h1 hs hfEst k
    have hZm := measurable_risfbfZ W α ρ x₀ xPrev₀ ξ η h1 hs hfEst k
    exact (((((continuous_metricNorm _).pow 2).measurable.comp (hXm.sub hPm)).const_mul _).add
      (((((continuous_metricResidualPsi h1 h4 hs).pow 2).measurable.comp hZm).const_mul
        _).const_mul _)).stronglyMeasurable
  have hE_adp : StronglyAdapted ℱ EProc := fun k ↦ by rw [risfbfFiltrationF_apply]; exact hE_sm k
  have hθ_adp : StronglyAdapted ℱ θ := fun k ↦ by rw [risfbfFiltrationF_apply]; exact hθ_sm k
  have hη_adp : StronglyAdapted ℱ ηProc := fun k ↦ by
    rw [risfbfFiltrationF_apply]
    exact (stronglyMeasurable_condExp (μ := P) (m := risfbfSigmaF x₀ xPrev₀ ξ η k)
      (f := risfbfDeltaM G W s fEst α ρ x₀ xPrev₀ ξ η P (ν / 2) ℓ k)).const_mul _
  have hE_int : ∀ k, Integrable (EProc k) P := fun k ↦
    integrable_anchoredLyapunovE_comp hM ν αBar α p k
      (memLp_risfbfX α ρ h1 h4 hs h7 hx₀_lp hxPrev₀_lp k)
      (memLp_risfbfPrev α ρ h1 h4 hs h7 hx₀_lp hxPrev₀_lp k)
  have hθ_int : ∀ k, Integrable (θ k) P := fun k ↦
    ((integrable_metricNorm_sq_of_memLp hM
      ((memLp_risfbfX α ρ h1 h4 hs h7 hx₀_lp hxPrev₀_lp k).sub
        (memLp_risfbfPrev α ρ h1 h4 hs h7 hx₀_lp hxPrev₀_lp k))).const_mul _).add
      (((integrable_metricResidualPsi_sq W h1 h4 hs
        (memLp_risfbfZ α ρ h1 h4 hs h7 hx₀_lp hxPrev₀_lp k)).const_mul _).const_mul _)
  have hE_nn : ∀ k, 0 ≤ᵐ[P] EProc k := fun k ↦ Filter.Eventually.of_forall fun _ ↦
    show (0 : ℝ) ≤ _ from anchoredLyapunovE_nonneg _ hν hαBar hα _ _ p k
  have hθ_nn : ∀ k, 0 ≤ᵐ[P] θ k := fun k ↦ Filter.Eventually.of_forall fun _ ↦ by
    change (0 : ℝ) ≤ _; dsimp only [θ]
    have := (anchoredStepEps_pos hν hαBar).le; have := inertialAnchorCoeff_nonneg hα (k + 1)
    have := (risfbfRho_pos hν hαBar hℓ (α k)).le; have := hν.1.le; positivity
  have hΔM_nn : ∀ k, ∀ᵐ ω ∂P, 0 ≤
      (P[risfbfDeltaM G W s fEst α ρ x₀ xPrev₀ ξ η P (ν / 2) ℓ k |
        risfbfSigmaF x₀ xPrev₀ ξ η k]) ω := fun k ↦
    condExp_nonneg (Filter.Eventually.of_forall fun _ ↦ show (0 : ℝ) ≤ _ from
      fundamentalDeltaM_nonneg s (by linarith [hν.1]) (by linarith [hν.2]) hℓ
        (risfbfRho_pos hν hαBar hℓ (α k)).le _ _)
  have hη_nn : ∀ k, 0 ≤ᵐ[P] ηProc k := fun k ↦ (hΔM_nn k).mono fun _ hω ↦
    mul_nonneg (by linarith [inertialAnchorCoeff_nonneg hα (k + 1)]) hω
  have hη_sum : ∀ᵐ ω ∂P, Summable (fun k ↦ ηProc k ω) := by
    have hc_le : ∀ k, 1 + inertialAnchorCoeff α (k + 1) ≤ 1 + αBar / (1 - αBar) :=
      fun k ↦ add_le_add_right (inertialAnchorCoeff_le hαBar hα (k + 1)) 1
    have hΔM_sum := ae_summable_condExp_risfbfDeltaM (α := α) (ρ := ρ) h1 h4 h6 hs h7
      hx₀_lp hxPrev₀_lp (ν := ν / 2) (ρMax := (3 - ν) / (2 * (1 + ℓVPsi)))
      (by linarith [hν.1]) (by linarith [hν.2])
      (fun k ↦ (risfbfRho_pos hν hαBar hℓ (α k)).le)
      (fun k ↦ risfbfRho_upper_bound hν hαBar hℓ (hα k))
    filter_upwards [ae_all_iff.mpr hΔM_nn, hΔM_sum] with ω hnn hsum
    exact Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (by linarith [inertialAnchorCoeff_nonneg hα (k + 1)]) (hnn k))
      (fun k ↦ mul_le_mul_of_nonneg_right (hc_le k) (hnn k))
      (hsum.mul_left (1 + αBar / (1 - αBar)))
  obtain ⟨hθ_sum, hE_conv⟩ := robbins_siegmund (χ := fun _ _ ↦ 0) hE_adp hθ_adp hη_adp
    (fun _ ↦ stronglyMeasurable_const) hE_int hE_nn hθ_nn hη_nn
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ le_rfl) hη_sum
    (Filter.Eventually.of_forall fun _ ↦ summable_zero) fun k ↦ by
      rw [risfbfFiltrationF_apply]
      have hce := condExp_lyapunov_step_le (risfbfSigmaF_le hx₀ hxPrev₀ hξ hη k)
        (c := 1 + inertialAnchorCoeff α (k + 1)) (hE_int (k + 1)) (hE_int k) (hθ_int k)
        (integrable_risfbfDeltaM (α := α) (ρ := ρ) h1 h4 hs h7 hx₀_lp hxPrev₀_lp (ν / 2) k)
        (integrable_risfbfDeltaN (α := α) (ρ := ρ) h1 h4 hs h7 hx₀_lp hxPrev₀_lp p k)
        (hE_sm k) (hθ_sm k)
        (condExp_risfbfDeltaN_ae_eq_zero (α := α) (ρ := ρ) h1 h4 hs h7 hx₀_lp hxPrev₀_lp p k) ?_
      · exact hce.mono fun ω hω ↦ by dsimp only [ηProc]; linarith
      · filter_upwards [stochastic_fundamental_recursion_anchor (α := α) (ρ := ρ) h1 h4 h5 hs h7
          hx₀_lp hxPrev₀_lp hp (by linarith [hν.1] : 0 ≤ ν / 2) hStepHalf
          (risfbfRho_pos hν hαBar hℓ (α k))] with ω hanch
        have hstep := anchoredLyapunovE_step_le hM hν hαBar hℓ hα (k := k)
          (xNext := risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η (k + 1) ω)
          (x := risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k ω)
          (xPrev := risfbfPrev G W s fEst α ρ x₀ xPrev₀ ξ η k ω) (p := p)
          (dissTerm := (ν / 2) * ρ k / 2 *
            metricResidualPsi G W s (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) ^ 2)
          (noiseTerm := risfbfDeltaM G W s fEst α ρ x₀ xPrev₀ ξ η P (ν / 2) ℓ k ω +
            risfbfDeltaN G W s fEst α ρ x₀ xPrev₀ ξ η P p k ω)
          (by dsimp only [ρ, ℓVPsi] at hanch ⊢; rw [← risfbfZ_eq]; exact hanch)
        dsimp only [EProc, θ]; rw [risfbfPrev_succ]; linarith
  refine ⟨?_, hE_conv.mono fun _ ⟨L, _, hL⟩ ↦ ⟨L, hL⟩⟩
  let ρMin := (3 - ν) * (1 - αBar) ^ 2 / (4 * (1 + ℓVPsi))
  have hρMin_pos : 0 < ρMin := div_pos
    (mul_pos (by linarith [hν.2]) (sq_pos_of_pos (by linarith [hαBar.2]))) (by linarith)
  have hε_pos : 0 < anchoredStepEps ν αBar / 2 := half_pos (anchoredStepEps_pos hν hαBar)
  have hc_res_pos : 0 < (ν / 4) * ρMin := mul_pos (by linarith [hν.1]) hρMin_pos
  filter_upwards [hθ_sum] with ω hω_sum
  have hθ_zero := hω_sum.tendsto_atTop_zero
  refine ⟨tendsto_of_sq_tendsto_zero (fun _ ↦ metricNorm_nonneg _ _) <|
      squeeze_zero (g := fun k ↦ θ k ω / (anchoredStepEps ν αBar / 2)) (fun _ ↦ sq_nonneg _)
        (fun k ↦ (le_div_iff₀' hε_pos).mpr (by
          dsimp only [θ]
          have hb := inertialAnchorCoeff_nonneg hα (k + 1)
          have hρk := (risfbfRho_pos hν hαBar hℓ (α k)).le
          have h2_nn : 0 ≤ (1 + inertialAnchorCoeff α (k + 1)) * ((ν / 2) * ρ k / 2 *
            metricResidualPsi G W s (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω) ^ 2) :=
            mul_nonneg (by linarith) (mul_nonneg (div_nonneg (mul_nonneg (half_pos hν.1).le hρk)
              zero_le_two) (sq_nonneg _))
          linarith))
        (by simpa only [zero_div] using hθ_zero.div_const (anchoredStepEps ν αBar / 2)),
    tendsto_of_sq_tendsto_zero (fun _ ↦ metricResidualPsi_nonneg _) <|
      squeeze_zero (g := fun k ↦ θ k ω / ((ν / 4) * ρMin)) (fun _ ↦ sq_nonneg _)
        (fun k ↦ (le_div_iff₀' hc_res_pos).mpr (by
          dsimp only [θ]
          have hb := inertialAnchorCoeff_nonneg hα (k + 1)
          have hρ_lb : ρMin ≤ ρ k := risfbfRho_lower_bound hν hαBar hℓ (hα k)
          have hρk : 0 ≤ ρ k := hρMin_pos.le.trans hρ_lb
          have h1_nn : 0 ≤ (anchoredStepEps ν αBar / 2) * metricNorm (precondOp d m s)
            (risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k ω -
              risfbfPrev G W s fEst α ρ x₀ xPrev₀ ξ η k ω) ^ 2 :=
            mul_nonneg hε_pos.le (sq_nonneg _)
          have hcoef : (ν / 4) * ρMin ≤ (1 + inertialAnchorCoeff α (k + 1)) * ((ν / 2) * ρ k / 2) :=
            by nlinarith [hν.1, mul_nonneg hb (div_nonneg (mul_nonneg (half_pos hν.1).le hρk)
              zero_le_two)]
          have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg
            (metricResidualPsi G W s (risfbfZ G W s fEst α ρ x₀ xPrev₀ ξ η k ω)))
          linarith))
        (by simpa only [zero_div] using hθ_zero.div_const ((ν / 4) * ρMin))⟩

/-- Global almost-sure primal-dual convergence of `risfbfX` to a measurable random variable valued
everywhere in $\mathrm{zer}(V + T)$ for any inertial schedule $0 \le \alpha_k \le \bar{\alpha} < 1$
and sharp step-size bound $2 \ell_V / (1 - \nu) \le \lambda_{\min}(\Psi)$. -/
theorem risfbf_tendsto_zeroSet_rv {x₀ xPrev₀ : Ω → PrimalDualSpace d m}
    (h1 : G.IsStandingAssumption1) (h3 : G.IsStandingAssumption3)
    (h4 : G.IsStandingAssumption4 ℓ) (h5 : IsStandingAssumption5 W)
    (h6 : IsStandingAssumption6 S) (hs : s.IsPositive)
    (h7 : IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ)
    (hx₀_lp : MemLp x₀ 2 P) (hxPrev₀_lp : MemLp xPrev₀ 2 P) (hν : ν ∈ Ioo 0 1)
    (hStep : 2 * (forwardLipschitzConst G W ℓ : ℝ) / (1 - ν) ≤ s.minEigenvalue)
    (hαBar : αBar ∈ Ico 0 1) (hα : ∀ k, α k ∈ Icc 0 αBar) :
    let ρ := fun k ↦ risfbfRho ν αBar (precondLipschitzConst G W ℓ s) (α k)
    ∃ xInf : Ω → PrimalDualSpace d m,
      Measurable xInf ∧ (∀ ω, xInf ω ∈ zeroSet (distributedInclusionOp G W)) ∧
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k ω) atTop (𝓝 (xInf ω)) := by
  classical
  intro ρ
  obtain ⟨_, hx₀, hxPrev₀, hξ, hη, hfEst, _, _⟩ := isStandingAssumption7_iff.mp h7
  have hStepPsi := precondLipschitz_step_bound hs hν hStep
  have hM := isMetricOperator_precondOp (d := d) (m := m) hs
  let ZSet := zeroSet (distributedInclusionOp G W)
  have hZSet_closed : IsClosed ZSet := isClosed_zeroSet_distributedInclusionOp h1 h4 h5
  obtain ⟨p₀, hp₀⟩ := nonempty_zeroSet_distributedInclusionOp h1 h3 h4 h5
  obtain ⟨D, hD_cnt, hD_sub, hD_dense⟩ := exists_countable_dense_subset_of_nonempty ZSet
  have hp₀_rs := (ae_step_residual_and_anchoredLyapunovE_tendsto h1 h4 h5 h6 hs h7 hx₀_lp hxPrev₀_lp
    hν hStepPsi hαBar hα (ρ := ρ) rfl hp₀).1
  have hD_conv : ∀ᵐ ω ∂P, ∀ p ∈ D, ∃ L : ℝ, Tendsto
      (fun k ↦ anchoredLyapunovE (precondOp d m s) ν αBar α
        (risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k ω)
        (risfbfPrev G W s fEst α ρ x₀ xPrev₀ ξ η k ω) p k) atTop (𝓝 L) :=
    (ae_ball_iff hD_cnt).mpr fun p hpD ↦
      (ae_step_residual_and_anchoredLyapunovE_tendsto h1 h4 h5 h6 hs h7 hx₀_lp hxPrev₀_lp hν
        hStepPsi hαBar hα (ρ := ρ) rfl (hD_sub hpD)).2
  have hconv_ae : ∀ᵐ ω ∂P, ∃ xStar ∈ ZSet,
      Tendsto (fun k ↦ risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k ω) atTop (𝓝 xStar) := by
    filter_upwards [hp₀_rs, hD_conv] with ω ⟨hStepZero, hrZero⟩ hD_ω
    obtain ⟨xStar, hxStar, hX, _⟩ := tendsto_primalDual_of_anchoredLyapunovE_convergent G W s hM
      ⟨p₀, hp₀⟩ hD_dense hαBar hα (fun k ↦ risfbfZ_eq G W s fEst α ρ x₀ xPrev₀ ξ η k ω)
      (continuous_metricResidualPsi h1 h4 hs)
      (fun _ ↦ metricResidualPsi_eq_zero_iff_mem_zeroSet h1 hs) hD_ω hStepZero hrZero
    exact ⟨xStar, hxStar, hX⟩
  let xLim : Ω → PrimalDualSpace d m :=
    fun ω ↦ limUnder atTop (fun k ↦ risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k ω)
  have hxLim_ae : ∀ᵐ ω ∂P, xLim ω ∈ ZSet ∧
      Tendsto (fun k ↦ risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k ω) atTop (𝓝 (xLim ω)) :=
    hconv_ae.mono fun ω ⟨xStar, hxStar, hX⟩ ↦
      have heq : xLim ω = xStar := hX.limUnder_eq
      ⟨heq ▸ hxStar, heq ▸ hX⟩
  have hxLim_aesm : AEStronglyMeasurable xLim P :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ ((measurable_risfbfX W α ρ x₀ xPrev₀ ξ η h1 hs hfEst k).mono
        (risfbfSigmaF_le hx₀ hxPrev₀ hξ hη k) le_rfl).aestronglyMeasurable)
      (hxLim_ae.mono fun _ h ↦ h.2)
  let xMk : Ω → PrimalDualSpace d m := hxLim_aesm.mk xLim
  have hxMk_meas : Measurable xMk := hxLim_aesm.stronglyMeasurable_mk.measurable
  let xInf : Ω → PrimalDualSpace d m := fun ω ↦ if xMk ω ∈ ZSet then xMk ω else p₀
  refine ⟨xInf, Measurable.ite (hZSet_closed.measurableSet.preimage hxMk_meas)
    hxMk_meas measurable_const, fun ω ↦ ?_, ?_⟩
  · dsimp only [xInf]; split_ifs with hω
    · exact hω
    · exact hp₀
  · filter_upwards [hxLim_ae, hxLim_aesm.ae_eq_mk] with ω ⟨hmem, hconv⟩ hmk
    change xLim ω = xMk ω at hmk
    have hω : xMk ω ∈ ZSet := hmk ▸ hmem
    dsimp only [xInf]; rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hω hnot, ← hmk]; exact hconv

/-- Global almost-sure convergence of the primal strategy iterates $\mathbf{u}_k = \Pi_{\mathbf{u}}
(X_k)$ of the distributed `RISFBF` algorithm to a measurable variational generalized Nash
equilibrium under $2 \ell_V / (1 - \nu) < \lambda_{\min}(\Psi)$ and $0 < \alpha_k \le \bar{\alpha}
< 1$. -/
theorem risfbf_tendsto_isVariationalGNE {x₀ xPrev₀ : Ω → PrimalDualSpace d m}
    (h1 : G.IsStandingAssumption1) (h3 : G.IsStandingAssumption3)
    (h4 : G.IsStandingAssumption4 ℓ) (h5 : IsStandingAssumption5 W)
    (h6 : IsStandingAssumption6 S) (hs : s.IsPositive)
    (h7 : IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ)
    (hx₀_lp : MemLp x₀ 2 P) (hxPrev₀_lp : MemLp xPrev₀ 2 P) (hν : ν ∈ Ioo 0 1)
    (hStep : 2 * (forwardLipschitzConst G W ℓ : ℝ) / (1 - ν) < s.minEigenvalue)
    (hαBar : αBar < 1) (hα : ∀ k, 0 < α k ∧ α k ≤ αBar) :
    let ρ := fun k ↦ risfbfRho ν αBar (precondLipschitzConst G W ℓ s) (α k)
    ∃ uInf : Ω → CollectivePrimalSpace d,
      Measurable uInf ∧ (∀ ω, G.IsVariationalGNE (uInf ω)) ∧
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ primalProj d m (risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k ω))
        atTop (𝓝 (uInf ω)) := by
  intro ρ
  obtain ⟨xInf, hx_meas, hx_zero, hx_conv⟩ := risfbf_tendsto_zeroSet_rv h1 h3 h4 h5 h6 hs h7
    hx₀_lp hxPrev₀_lp hν hStep.le ⟨((hα 0).1.trans_le (hα 0).2).le, hαBar⟩
    (fun k ↦ ⟨(hα k).1.le, (hα k).2⟩)
  exact ⟨fun ω ↦ primalProj d m (xInf ω), (primalProj d m).continuous.measurable.comp hx_meas,
    fun ω ↦ isVariationalGNE_primalProj_of_mem_zeroSet h5 (hx_zero ω),
    hx_conv.mono fun ω hω ↦ ((primalProj d m).continuous.tendsto (xInf ω)).comp hω⟩

/-- Deterministic-initialization specialization of `risfbf_tendsto_isVariationalGNE` for fixed
initial primal-dual vectors $x_0, x_{\mathrm{prev},0} \in \mathsf{X}$. -/
theorem risfbf_tendsto_isVariationalGNE_const_init {x₀ xPrev₀ : PrimalDualSpace d m}
    (h1 : G.IsStandingAssumption1) (h3 : G.IsStandingAssumption3)
    (h4 : G.IsStandingAssumption4 ℓ) (h5 : IsStandingAssumption5 W)
    (h6 : IsStandingAssumption6 S) (hs : s.IsPositive)
    (h7 : IsStandingAssumption7 G W fEst S (fun _ ↦ x₀) (fun _ ↦ xPrev₀) ξ η P σ)
    (hν : ν ∈ Ioo 0 1)
    (hStep : 2 * (forwardLipschitzConst G W ℓ : ℝ) / (1 - ν) < s.minEigenvalue)
    (hαBar : αBar < 1) (hα : ∀ k, 0 < α k ∧ α k ≤ αBar) :
    let ρ := fun k ↦ risfbfRho ν αBar (precondLipschitzConst G W ℓ s) (α k)
    ∃ uInf : Ω → CollectivePrimalSpace d,
      Measurable uInf ∧ (∀ ω, G.IsVariationalGNE (uInf ω)) ∧
      ∀ᵐ ω ∂P, Tendsto
        (fun k ↦ primalProj d m (risfbfX G W s fEst α ρ (fun _ ↦ x₀) (fun _ ↦ xPrev₀) ξ η k ω))
        atTop (𝓝 (uInf ω)) :=
  risfbf_tendsto_isVariationalGNE h1 h3 h4 h5 h6 hs h7 (memLp_const x₀) (memLp_const xPrev₀) hν
    hStep hαBar hα

/-- Under Standing Assumptions 1–7, the primal `RISFBF` iterates converge almost surely to a
measurable random strategy profile that is everywhere both a variational GNE and a GNE. -/
theorem risfbf_tendsto_isGNE {x₀ xPrev₀ : Ω → PrimalDualSpace d m}
    (h1 : G.IsStandingAssumption1) (h2 : G.IsStandingAssumption2)
    (h3 : G.IsStandingAssumption3) (h4 : G.IsStandingAssumption4 ℓ)
    (h5 : IsStandingAssumption5 W) (h6 : IsStandingAssumption6 S) (hs : s.IsPositive)
    (h7 : IsStandingAssumption7 G W fEst S x₀ xPrev₀ ξ η P σ)
    (hx₀_lp : MemLp x₀ 2 P) (hxPrev₀_lp : MemLp xPrev₀ 2 P) (hν : ν ∈ Ioo 0 1)
    (hStep : 2 * (forwardLipschitzConst G W ℓ : ℝ) / (1 - ν) < s.minEigenvalue)
    (hαBar : αBar < 1) (hα : ∀ k, 0 < α k ∧ α k ≤ αBar) :
    let ρ := fun k ↦ risfbfRho ν αBar (precondLipschitzConst G W ℓ s) (α k)
    ∃ uInf : Ω → CollectivePrimalSpace d,
      Measurable uInf ∧ (∀ ω, G.IsVariationalGNE (uInf ω) ∧ G.IsGNE (uInf ω)) ∧
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ primalProj d m (risfbfX G W s fEst α ρ x₀ xPrev₀ ξ η k ω))
        atTop (𝓝 (uInf ω)) := by
  intro ρ
  obtain ⟨uInf, hu_meas, hu_vGNE, hu_conv⟩ := risfbf_tendsto_isVariationalGNE h1 h3 h4 h5 h6 hs h7
    hx₀_lp hxPrev₀_lp hν hStep hαBar hα
  exact ⟨uInf, hu_meas, fun ω ↦ ⟨hu_vGNE ω, (hu_vGNE ω).isGNE h2⟩, hu_conv⟩

/-- Deterministic-initialization specialization of `risfbf_tendsto_isGNE` for fixed initial
primal-dual vectors $x_0, x_{\mathrm{prev},0} \in \mathsf{X}$. -/
theorem risfbf_tendsto_isGNE_const_init {x₀ xPrev₀ : PrimalDualSpace d m}
    (h1 : G.IsStandingAssumption1) (h2 : G.IsStandingAssumption2)
    (h3 : G.IsStandingAssumption3) (h4 : G.IsStandingAssumption4 ℓ)
    (h5 : IsStandingAssumption5 W) (h6 : IsStandingAssumption6 S) (hs : s.IsPositive)
    (h7 : IsStandingAssumption7 G W fEst S (fun _ ↦ x₀) (fun _ ↦ xPrev₀) ξ η P σ)
    (hν : ν ∈ Ioo 0 1)
    (hStep : 2 * (forwardLipschitzConst G W ℓ : ℝ) / (1 - ν) < s.minEigenvalue)
    (hαBar : αBar < 1) (hα : ∀ k, 0 < α k ∧ α k ≤ αBar) :
    let ρ := fun k ↦ risfbfRho ν αBar (precondLipschitzConst G W ℓ s) (α k)
    ∃ uInf : Ω → CollectivePrimalSpace d,
      Measurable uInf ∧ (∀ ω, G.IsVariationalGNE (uInf ω) ∧ G.IsGNE (uInf ω)) ∧
      ∀ᵐ ω ∂P, Tendsto
        (fun k ↦ primalProj d m (risfbfX G W s fEst α ρ (fun _ ↦ x₀) (fun _ ↦ xPrev₀) ξ η k ω))
        atTop (𝓝 (uInf ω)) :=
  risfbf_tendsto_isGNE h1 h2 h3 h4 h5 h6 hs h7 (memLp_const x₀) (memLp_const xPrev₀) hν hStep hαBar
    hα

end GlobalConvergence

end Papers.arxiv_2103_13115
