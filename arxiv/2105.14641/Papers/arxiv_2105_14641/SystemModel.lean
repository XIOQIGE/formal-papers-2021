module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Kumar, Mark F. Flanagan, Derrick
   Wing Kwan Ng, Le-Nam Tran, "On the Secrecy Rate under Statistical QoS Provisioning for
   RIS-Assisted MISO Wiretap Channel", arXiv:2105.14641 (v1), https://arxiv.org/abs/2105.14641.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# RIS-Assisted MISO Wiretap Channel: System Model and Effective Secrecy Rate

This module formalizes Section II (System Model and Problem Formulation) and the path-loss
model of Section IV of Kumar, Flanagan, Ng, and Tran (`arXiv:2105.14641v1`).

## Main declarations

- `normalizedChannel`, `effectiveChannelBob`, `effectiveChannelEve`: noise-normalized and
  end-to-end effective channel vectors (`\hat{\mathbf{h}}`, `\mathbf{z}_b(\boldsymbol{\theta})`,
  `\mathbf{z}_e(\boldsymbol{\theta})`).
- `effectiveRow`, `channelGramBob`, `channelGramEve`: `1 × N` effective row channels and
  rank-1 Hermitian Gram matrices `\mathbf{Z}_b(\boldsymbol{\theta})`,
  `\mathbf{Z}_e(\boldsymbol{\theta})`.
- `feasibleBeamformers`, `feasiblePhaseShifts`: transmit power ball
  `\mathcal{S}_w = \{\mathbf{w} \mid \Vert\mathbf{w}\Vert^2 \le P\}` and unit-modulus RIS phase
  torus `\mathcal{S}_\theta = \{\boldsymbol{\theta} \mid \lvert\theta_l\rvert = 1\}`.
- `sinrRatio`, `achievableSecrecyRate`, `effectiveSecrecyRate`: instantaneous SINR ratio
  `f(\mathbf{w}, \boldsymbol{\theta})`, achievable secrecy rate
  `R_s(\mathbf{w}, \boldsymbol{\theta})`, and statistical-QoS effective secrecy rate `E_s`.
- `sinrRatio_pos`, `sinrRatio_eq_gram`, `continuous_sinrRatio`, `sinrRatio_bddAbove_on_feasible`,
  `isCompact_feasibleBeamformers`, `isCompact_feasiblePhaseShifts`,
  `achievableSecrecyRate_le_iff`, `effectiveSecrecyRate_const`,
  `effectiveSecrecyRate_antitone_theta`, `effectiveSecrecyRate_mono`,
  `effectiveSecrecyRate_le_of_pointwise_sinrRatio_le`, `tendsto_effectiveSecrecyRate_nhdsGT_zero`.
- `pathLossDb`, `pathLossLinear`, `risLinkDistances`: Section IV path-loss model and link
  distances.

## Source correspondence

`Draft_Vaibhav_v5.tex`:
- Section II, `\label{eq:RxSignal}`–`\label{eq:fDef}` (lines 269–342): channel model, ASR,
  ESR, feasible sets `\mathcal{S}_w`, `\mathcal{S}_\theta`, and optimization objective `f`.
- Section IV, line 625 and `\label{Table-SysParameters}` (lines 634–671): path-loss equation
  and benchmark geometry.

## Formalization Notes

None.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2105_14641

/-! ### Channel Normalization, Effective Channels, and Gram Matrices -/

section Channels

variable {N N_ris : ℕ}

/-- Noise-normalized channel vector `\hat{\mathbf{h}} = \mathbf{h} / \sigma` (Section II). -/
noncomputable def normalizedChannel {m : ℕ} (h : Fin m → ℂ) (σ : ℝ) : Fin m → ℂ :=
  fun i ↦ h i / (σ : ℂ)

theorem normalizedChannel_def {m : ℕ} (h : Fin m → ℂ) (σ : ℝ) :
    normalizedChannel h σ = fun i ↦ h i / (σ : ℂ) := by
  unfold normalizedChannel; rfl

@[simp]
theorem normalizedChannel_apply {m : ℕ} (h : Fin m → ℂ) (σ : ℝ) (i : Fin m) :
    normalizedChannel h σ i = h i / (σ : ℂ) := by
  unfold normalizedChannel; rfl

/-- Effective normalized channel vector `\mathbf{z}_b(\boldsymbol{\theta})` at Bob:
`\hat{\mathbf{h}}_{ib} \mathrm{diag}(\boldsymbol{\theta}) \mathbf{H}_{ai} + \hat{\mathbf{h}}_{ab}`
(Section II, following `\label{eq:ASR_Def}`). -/
def effectiveChannelBob (H_ai : Matrix (Fin N_ris) (Fin N) ℂ) (h_ib_hat : Fin N_ris → ℂ)
    (h_ab_hat : Fin N → ℂ) (θ : Fin N_ris → ℂ) : Fin N → ℂ :=
  ((Matrix.diagonal θ *ᵥ h_ib_hat) ᵥ* H_ai) + h_ab_hat

theorem effectiveChannelBob_def (H_ai : Matrix (Fin N_ris) (Fin N) ℂ) (h_ib_hat : Fin N_ris → ℂ)
    (h_ab_hat : Fin N → ℂ) (θ : Fin N_ris → ℂ) :
    effectiveChannelBob H_ai h_ib_hat h_ab_hat θ =
      ((Matrix.diagonal θ *ᵥ h_ib_hat) ᵥ* H_ai) + h_ab_hat := by
  unfold effectiveChannelBob; rfl

@[simp]
theorem effectiveChannelBob_apply (H_ai : Matrix (Fin N_ris) (Fin N) ℂ) (h_ib_hat : Fin N_ris → ℂ)
    (h_ab_hat : Fin N → ℂ) (θ : Fin N_ris → ℂ) (j : Fin N) :
    effectiveChannelBob H_ai h_ib_hat h_ab_hat θ j =
      (∑ l : Fin N_ris, h_ib_hat l * θ l * H_ai l j) + h_ab_hat j := by
  simp only [effectiveChannelBob, Pi.add_apply, Matrix.vecMul, dotProduct,
    Matrix.mulVec_diagonal]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Effective normalized channel vector `\mathbf{z}_e(\boldsymbol{\theta})` at Eve:
`\hat{\mathbf{h}}_{ie} \mathrm{diag}(\boldsymbol{\theta}) \mathbf{H}_{ai} + \hat{\mathbf{h}}_{ae}`
(Section II, following `\label{eq:ASR_Def}`). -/
def effectiveChannelEve (H_ai : Matrix (Fin N_ris) (Fin N) ℂ) (h_ie_hat : Fin N_ris → ℂ)
    (h_ae_hat : Fin N → ℂ) (θ : Fin N_ris → ℂ) : Fin N → ℂ :=
  ((Matrix.diagonal θ *ᵥ h_ie_hat) ᵥ* H_ai) + h_ae_hat

theorem effectiveChannelEve_def (H_ai : Matrix (Fin N_ris) (Fin N) ℂ) (h_ie_hat : Fin N_ris → ℂ)
    (h_ae_hat : Fin N → ℂ) (θ : Fin N_ris → ℂ) :
    effectiveChannelEve H_ai h_ie_hat h_ae_hat θ =
      ((Matrix.diagonal θ *ᵥ h_ie_hat) ᵥ* H_ai) + h_ae_hat := by
  unfold effectiveChannelEve; rfl

@[simp]
theorem effectiveChannelEve_apply (H_ai : Matrix (Fin N_ris) (Fin N) ℂ) (h_ie_hat : Fin N_ris → ℂ)
    (h_ae_hat : Fin N → ℂ) (θ : Fin N_ris → ℂ) (j : Fin N) :
    effectiveChannelEve H_ai h_ie_hat h_ae_hat θ j =
      (∑ l : Fin N_ris, h_ie_hat l * θ l * H_ai l j) + h_ae_hat j :=
  effectiveChannelBob_apply H_ai h_ie_hat h_ae_hat θ j

/-- `1 × N` row-matrix view of an effective channel vector
`\mathbf{z} \in \mathbb{C}^{1 \times N}`. -/
def effectiveRow (z : Fin N → ℂ) : Matrix (Fin 1) (Fin N) ℂ :=
  Matrix.of fun _ j ↦ z j

theorem effectiveRow_def (z : Fin N → ℂ) :
    effectiveRow z = Matrix.of fun _ j ↦ z j := by
  unfold effectiveRow; rfl

@[simp]
theorem effectiveRow_apply (z : Fin N → ℂ) (i : Fin 1) (j : Fin N) :
    effectiveRow z i j = z j := by
  unfold effectiveRow; rfl

/-- Rank-1 Hermitian Gram matrix
`\mathbf{Z}_b(\boldsymbol{\theta}) = \mathbf{z}_b^\dagger \mathbf{z}_b`
(Section III.A, following `\label{eq:OptProbGivenTheta}`). -/
def channelGramBob (H_ai : Matrix (Fin N_ris) (Fin N) ℂ) (h_ib_hat : Fin N_ris → ℂ)
    (h_ab_hat : Fin N → ℂ) (θ : Fin N_ris → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  let z := effectiveChannelBob H_ai h_ib_hat h_ab_hat θ
  (effectiveRow z)ᴴ * effectiveRow z

theorem channelGramBob_def (H_ai : Matrix (Fin N_ris) (Fin N) ℂ) (h_ib_hat : Fin N_ris → ℂ)
    (h_ab_hat : Fin N → ℂ) (θ : Fin N_ris → ℂ) :
    channelGramBob H_ai h_ib_hat h_ab_hat θ =
      (effectiveRow (effectiveChannelBob H_ai h_ib_hat h_ab_hat θ))ᴴ *
        effectiveRow (effectiveChannelBob H_ai h_ib_hat h_ab_hat θ) := by
  unfold channelGramBob; rfl

/-- Rank-1 Hermitian Gram matrix
`\mathbf{Z}_e(\boldsymbol{\theta}) = \mathbf{z}_e^\dagger \mathbf{z}_e`
(Section III.A, following `\label{eq:OptProbGivenTheta}`). -/
def channelGramEve (H_ai : Matrix (Fin N_ris) (Fin N) ℂ) (h_ie_hat : Fin N_ris → ℂ)
    (h_ae_hat : Fin N → ℂ) (θ : Fin N_ris → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  let z := effectiveChannelEve H_ai h_ie_hat h_ae_hat θ
  (effectiveRow z)ᴴ * effectiveRow z

theorem channelGramEve_def (H_ai : Matrix (Fin N_ris) (Fin N) ℂ) (h_ie_hat : Fin N_ris → ℂ)
    (h_ae_hat : Fin N → ℂ) (θ : Fin N_ris → ℂ) :
    channelGramEve H_ai h_ie_hat h_ae_hat θ =
      (effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ))ᴴ *
        effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ) := by
  unfold channelGramEve; rfl

theorem effectiveRow_conjTranspose_mul_self (z : Fin N → ℂ) :
    (effectiveRow z)ᴴ * effectiveRow z = Matrix.vecMulVec (star z) z := by
  ext i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply]

theorem channelGramBob_posSemidef (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat : Fin N_ris → ℂ) (h_ab_hat : Fin N → ℂ) (θ : Fin N_ris → ℂ) :
    (channelGramBob H_ai h_ib_hat h_ab_hat θ).PosSemidef := by
  rw [channelGramBob_def]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem channelGramEve_posSemidef (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ie_hat : Fin N_ris → ℂ) (h_ae_hat : Fin N → ℂ) (θ : Fin N_ris → ℂ) :
    (channelGramEve H_ai h_ie_hat h_ae_hat θ).PosSemidef := by
  rw [channelGramEve_def]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem quadForm_effectiveRow_gram (z w : Fin N → ℂ) :
    star w ⬝ᵥ (((effectiveRow z)ᴴ * effectiveRow z) *ᵥ w) = (‖z ⬝ᵥ w‖ ^ 2 : ℂ) := by
  have h1 : star w ⬝ᵥ (((effectiveRow z)ᴴ * effectiveRow z) *ᵥ w) =
      star (z ⬝ᵥ w) * (z ⬝ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
      effectiveRow_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      star_sum, star_mul']
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ac_rfl
  rw [h1, mul_comm]
  calc (z ⬝ᵥ w) * star (z ⬝ᵥ w)
      = (Complex.normSq (z ⬝ᵥ w) : ℂ) := Complex.mul_conj (z ⬝ᵥ w)
    _ = (‖z ⬝ᵥ w‖ ^ 2 : ℂ) := by rw [Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

theorem re_inner_effectiveRow_gram (z : Fin N → ℂ) (w : EuclideanSpace ℂ (Fin N)) :
    RCLike.re ⟪w, ((effectiveRow z)ᴴ * effectiveRow z).toEuclideanLin w⟫_ℂ =
      ‖z ⬝ᵥ w.ofLp‖ ^ 2 := by
  have hinner : ⟪w, ((effectiveRow z)ᴴ * effectiveRow z).toEuclideanLin w⟫_ℂ =
      star w.ofLp ⬝ᵥ (((effectiveRow z)ᴴ * effectiveRow z) *ᵥ w.ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [hinner, quadForm_effectiveRow_gram, ← Complex.ofReal_pow]
  exact RCLike.ofReal_re (K := ℂ) _

end Channels

/-! ### Feasible Sets, SINR Ratio, ASR, and Effective Secrecy Rate -/

section ObjectiveAndRates

variable {N N_ris : ℕ}

/-- Feasible beamforming set `\mathcal{S}_w = \{\mathbf{w} \mid \Vert\mathbf{w}\Vert^2 \le P\}`. -/
def feasibleBeamformers (N : ℕ) (P : ℝ) : Set (EuclideanSpace ℂ (Fin N)) :=
  {w | ‖w‖ ^ 2 ≤ P}

theorem feasibleBeamformers_def (N : ℕ) (P : ℝ) :
    feasibleBeamformers N P = {w | ‖w‖ ^ 2 ≤ P} := by
  unfold feasibleBeamformers; rfl

@[simp]
theorem mem_feasibleBeamformers_iff {P : ℝ} {w : EuclideanSpace ℂ (Fin N)} :
    w ∈ feasibleBeamformers N P ↔ ‖w‖ ^ 2 ≤ P := Iff.rfl

/-- Feasible RIS phase-shift set
`\mathcal{S}_\theta = \{\boldsymbol{\theta} \mid \lvert\theta_l\rvert = 1\}`. -/
def feasiblePhaseShifts (N_ris : ℕ) : Set (Fin N_ris → ℂ) :=
  {θ | ∀ l : Fin N_ris, ‖θ l‖ = 1}

theorem feasiblePhaseShifts_def (N_ris : ℕ) :
    feasiblePhaseShifts N_ris = {θ | ∀ l : Fin N_ris, ‖θ l‖ = 1} := by
  unfold feasiblePhaseShifts; rfl

@[simp]
theorem mem_feasiblePhaseShifts_iff {θ : Fin N_ris → ℂ} :
    θ ∈ feasiblePhaseShifts N_ris ↔ ∀ l : Fin N_ris, ‖θ l‖ = 1 := Iff.rfl

theorem feasibleBeamformers_eq_closedBall {P : ℝ} (hP : 0 ≤ P) :
    feasibleBeamformers N P =
      Metric.closedBall (0 : EuclideanSpace ℂ (Fin N)) (Real.sqrt P) := by
  ext w
  simp only [mem_feasibleBeamformers_iff, Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro hw
    rw [← Real.sqrt_sq (norm_nonneg w)]
    exact Real.sqrt_le_sqrt hw
  · intro hw
    calc ‖w‖ ^ 2 ≤ Real.sqrt P ^ 2 := by gcongr
      _ = P := Real.sq_sqrt hP

theorem isCompact_feasibleBeamformers (N : ℕ) (P : ℝ) :
    IsCompact (feasibleBeamformers N P) := by
  by_cases hP : 0 ≤ P
  · rw [feasibleBeamformers_eq_closedBall hP]
    exact isCompact_closedBall 0 (Real.sqrt P)
  · have hemp : feasibleBeamformers N P = ∅ := by
      ext w
      simp only [mem_feasibleBeamformers_iff, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (lt_of_not_ge hP) (sq_nonneg _)
    rw [hemp]
    exact isCompact_empty

theorem nonempty_feasibleBeamformers {P : ℝ} (hP : 0 ≤ P) :
    (feasibleBeamformers N P).Nonempty :=
  ⟨0, by simp [hP]⟩

theorem feasiblePhaseShifts_eq_pi (N_ris : ℕ) :
    feasiblePhaseShifts N_ris =
      Set.pi Set.univ fun _ : Fin N_ris ↦ Metric.sphere (0 : ℂ) 1 := by
  ext θ
  simp [feasiblePhaseShifts]

theorem isCompact_feasiblePhaseShifts (N_ris : ℕ) :
    IsCompact (feasiblePhaseShifts N_ris) := by
  rw [feasiblePhaseShifts_eq_pi]
  exact isCompact_univ_pi fun _ ↦ isCompact_sphere (0 : ℂ) 1

theorem nonempty_feasiblePhaseShifts (N_ris : ℕ) :
    (feasiblePhaseShifts N_ris).Nonempty :=
  ⟨fun _ ↦ 1, fun _ ↦ norm_one⟩

/-- Secrecy SINR ratio objective
`f(\mathbf{w}, \boldsymbol{\theta}) =
\frac{1 + \lvert\mathbf{z}_b(\boldsymbol{\theta})\mathbf{w}\rvert^2}
{1 + \lvert\mathbf{z}_e(\boldsymbol{\theta})\mathbf{w}\rvert^2}`. -/
noncomputable def sinrRatio (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) : ℝ :=
  (1 + ‖effectiveChannelBob H_ai h_ib_hat h_ab_hat θ ⬝ᵥ w.ofLp‖ ^ 2) /
    (1 + ‖effectiveChannelEve H_ai h_ie_hat h_ae_hat θ ⬝ᵥ w.ofLp‖ ^ 2)

theorem sinrRatio_def (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) :
    sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ =
      (1 + ‖effectiveChannelBob H_ai h_ib_hat h_ab_hat θ ⬝ᵥ w.ofLp‖ ^ 2) /
        (1 + ‖effectiveChannelEve H_ai h_ie_hat h_ae_hat θ ⬝ᵥ w.ofLp‖ ^ 2) := by
  unfold sinrRatio; rfl

theorem sinrRatio_pos (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) :
    0 < sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ := by
  unfold sinrRatio
  positivity

theorem sinrRatio_eq_gram (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) :
    sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ =
      (1 + RCLike.re ⟪w, (channelGramBob H_ai h_ib_hat h_ab_hat θ).toEuclideanLin w⟫_ℂ) /
        (1 + RCLike.re ⟪w, (channelGramEve H_ai h_ie_hat h_ae_hat θ).toEuclideanLin w⟫_ℂ) := by
  rw [sinrRatio_def, channelGramBob_def, channelGramEve_def,
    re_inner_effectiveRow_gram, re_inner_effectiveRow_gram]

theorem continuous_effectiveChannelBob (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat : Fin N_ris → ℂ) (h_ab_hat : Fin N → ℂ) :
    Continuous (effectiveChannelBob H_ai h_ib_hat h_ab_hat) := by
  unfold effectiveChannelBob
  fun_prop

theorem continuous_effectiveChannelEve (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ie_hat : Fin N_ris → ℂ) (h_ae_hat : Fin N → ℂ) :
    Continuous (effectiveChannelEve H_ai h_ie_hat h_ae_hat) :=
  continuous_effectiveChannelBob H_ai h_ie_hat h_ae_hat

theorem continuous_sinrRatio (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ) :
    Continuous (fun p : EuclideanSpace ℂ (Fin N) × (Fin N_ris → ℂ) ↦
      sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat p.1 p.2) := by
  unfold sinrRatio effectiveChannelBob effectiveChannelEve
  refine Continuous.div ?_ ?_ fun p ↦ by positivity
  · fun_prop
  · fun_prop

theorem sinrRatio_bddAbove_on_feasible (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ) (P : ℝ) :
    BddAbove (Set.image (fun p : EuclideanSpace ℂ (Fin N) × (Fin N_ris → ℂ) ↦
      sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat p.1 p.2)
      (feasibleBeamformers N P ×ˢ feasiblePhaseShifts N_ris)) :=
  ((isCompact_feasibleBeamformers N P).prod (isCompact_feasiblePhaseShifts N_ris)).bddAbove_image
    (continuous_sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat).continuousOn

/-- Achievable secrecy rate (ASR, in bps/Hz)
`R_s(\mathbf{w}, \boldsymbol{\theta}) = \log_2 f(\mathbf{w}, \boldsymbol{\theta})`. -/
noncomputable def achievableSecrecyRate (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) : ℝ :=
  Real.logb 2 (sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ)

theorem achievableSecrecyRate_def (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (θ : Fin N_ris → ℂ) :
    achievableSecrecyRate H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ =
      Real.logb 2 (sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ) := by
  unfold achievableSecrecyRate; rfl

/-- Maximizing `R_s(\mathbf{w}, \boldsymbol{\theta})` is strictly equivalent to maximizing
`f(\mathbf{w}, \boldsymbol{\theta})` (Section II). -/
theorem achievableSecrecyRate_le_iff (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (w₁ w₂ : EuclideanSpace ℂ (Fin N)) (θ₁ θ₂ : Fin N_ris → ℂ) :
    achievableSecrecyRate H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w₁ θ₁ ≤
        achievableSecrecyRate H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w₂ θ₂ ↔
      sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w₁ θ₁ ≤
        sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w₂ θ₂ := by
  exact Real.logb_le_logb (by norm_num)
    (sinrRatio_pos H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w₁ θ₁)
    (sinrRatio_pos H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w₂ θ₂)

/-- Effective secrecy rate (ESR, in bps/Hz) under statistical QoS exponent `\vartheta > 0`,
coherence time `T > 0`, and bandwidth `\mathcal{B} > 0`:
`E_s = -\frac{1}{\vartheta T \mathcal{B}} \ln \mathbb{E}[\exp(-\vartheta T \mathcal{B} R^*)]`. -/
noncomputable def effectiveSecrecyRate {Ω : Type*} [MeasureTheory.MeasureSpace Ω]
    (ϑ T B : ℝ) (R : Ω → ℝ) : ℝ :=
  -(1 / (ϑ * T * B)) * Real.log (∫ ω, Real.exp (-(ϑ * T * B) * R ω))

theorem effectiveSecrecyRate_def {Ω : Type*} [MeasureTheory.MeasureSpace Ω]
    (ϑ T B : ℝ) (R : Ω → ℝ) :
    effectiveSecrecyRate ϑ T B R =
      -(1 / (ϑ * T * B)) * Real.log (∫ ω, Real.exp (-(ϑ * T * B) * R ω)) := by
  unfold effectiveSecrecyRate; rfl

/-- Deterministic / constant-channel specialization: when `R` is constant on a probability space,
`E_s` reduces identically to `R`. -/
theorem effectiveSecrecyRate_const {Ω : Type*} [MeasureTheory.MeasureSpace Ω]
    [MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume : MeasureTheory.Measure Ω)]
    {ϑ T B c : ℝ} (hϑ : ϑ ≠ 0) (hT : T ≠ 0) (hB : B ≠ 0) :
    effectiveSecrecyRate ϑ T B (fun _ : Ω ↦ c) = c := by
  rw [effectiveSecrecyRate_def, MeasureTheory.integral_const, MeasureTheory.probReal_univ,
    one_smul, Real.log_exp]
  have hprod : ϑ * T * B ≠ 0 := mul_ne_zero (mul_ne_zero hϑ hT) hB
  field_simp [hprod]

/-- Monotonicity of effective secrecy rate with respect to the delay QoS exponent `\vartheta > 0`
(Section II, lines 327–330 & Section IV, lines 731–735): stricter delay requirements (larger
`\vartheta`) yield lower or equal effective secrecy rate `E_s`. -/
theorem effectiveSecrecyRate_antitone_theta {Ω : Type*} [MeasureTheory.MeasureSpace Ω]
    [MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume : MeasureTheory.Measure Ω)]
    {ϑ₁ ϑ₂ T B : ℝ} (hϑ₁ : 0 < ϑ₁) (hϑ₁₂ : ϑ₁ ≤ ϑ₂) (hT : 0 < T) (hB : 0 < B)
    {R : Ω → ℝ}
    (hint₁ : MeasureTheory.Integrable (fun ω ↦ Real.exp (-(ϑ₁ * T * B) * R ω)))
    (hint₂ : MeasureTheory.Integrable (fun ω ↦ Real.exp (-(ϑ₂ * T * B) * R ω))) :
    effectiveSecrecyRate ϑ₂ T B R ≤ effectiveSecrecyRate ϑ₁ T B R := by
  have hϑ₂ : 0 < ϑ₂ := lt_of_lt_of_le hϑ₁ hϑ₁₂
  set s₁ := ϑ₁ * T * B
  set s₂ := ϑ₂ * T * B
  have hs₁ : 0 < s₁ := mul_pos (mul_pos hϑ₁ hT) hB
  have hs₂ : 0 < s₂ := mul_pos (mul_pos hϑ₂ hT) hB
  have hs₁₂ : s₁ ≤ s₂ := by
    dsimp [s₁, s₂]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hϑ₁₂ hT.le) hB.le
  set p := s₂ / s₁
  have hp : 1 ≤ p := (one_le_div hs₁).mpr hs₁₂
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ p) :=
    convexOn_rpow hp
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.Ici (0 : ℝ)) :=
    (Real.continuous_rpow_const (le_trans zero_le_one hp)).continuousOn
  have hpow_eq : (fun ω ↦ (Real.exp (-s₁ * R ω)) ^ p) = (fun ω ↦ Real.exp (-s₂ * R ω)) := by
    ext ω
    rw [← Real.exp_mul]
    congr 1
    dsimp [p]
    have hs₁_ne : s₁ ≠ 0 := hs₁.ne'
    field_simp [hs₁_ne]
  have hjensen : (∫ ω, Real.exp (-s₁ * R ω)) ^ p ≤ ∫ ω, Real.exp (-s₂ * R ω) := by
    rw [← hpow_eq]
    have hint_comp : MeasureTheory.Integrable
        ((fun x : ℝ ↦ x ^ p) ∘ fun ω ↦ Real.exp (-s₁ * R ω)) := by
      simpa only [Function.comp_def, hpow_eq] using hint₂
    exact hconv.map_integral_le hcont isClosed_Ici
      (Filter.Eventually.of_forall fun ω ↦ Real.exp_nonneg _) hint₁ hint_comp
  have hpos₁ : 0 < ∫ ω, Real.exp (-s₁ * R ω) := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg
      (fun ω ↦ Real.exp_nonneg _) hint₁]
    have hsupp : Function.support (fun ω ↦ Real.exp (-s₁ * R ω)) = Set.univ := by
      ext ω; simp [Real.exp_ne_zero]
    rw [hsupp, MeasureTheory.measure_univ]
    exact zero_lt_one
  have hlog : p * Real.log (∫ ω, Real.exp (-s₁ * R ω)) ≤
      Real.log (∫ ω, Real.exp (-s₂ * R ω)) := by
    rw [← Real.log_rpow hpos₁]
    exact Real.log_le_log (Real.rpow_pos_of_pos hpos₁ p) hjensen
  rw [effectiveSecrecyRate_def, effectiveSecrecyRate_def]
  change -(1 / s₂) * Real.log (∫ ω, Real.exp (-s₂ * R ω)) ≤
    -(1 / s₁) * Real.log (∫ ω, Real.exp (-s₁ * R ω))
  have hs₂_ne : s₂ ≠ 0 := hs₂.ne'
  have hs₁_ne : s₁ ≠ 0 := hs₁.ne'
  have hmul : (1 / s₂) * (p * Real.log (∫ ω, Real.exp (-s₁ * R ω))) =
      (1 / s₁) * Real.log (∫ ω, Real.exp (-s₁ * R ω)) := by
    dsimp [p]
    field_simp [hs₁_ne, hs₂_ne]
  have hdiv : (1 / s₂) * (p * Real.log (∫ ω, Real.exp (-s₁ * R ω))) ≤
      (1 / s₂) * Real.log (∫ ω, Real.exp (-s₂ * R ω)) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  linarith

/-- Monotonicity of effective secrecy rate with respect to the instantaneous rate
(Section II): higher instantaneous secrecy rate `R_1 \le R_2` almost
surely yields higher or equal effective secrecy rate `E_s(R_1) \le E_s(R_2)`. -/
theorem effectiveSecrecyRate_mono {Ω : Type*} [MeasureTheory.MeasureSpace Ω]
    [MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume : MeasureTheory.Measure Ω)]
    {ϑ T B : ℝ} (hϑ : 0 < ϑ) (hT : 0 < T) (hB : 0 < B)
    {R₁ R₂ : Ω → ℝ}
    (hint₁ : MeasureTheory.Integrable (fun ω ↦ Real.exp (-(ϑ * T * B) * R₁ ω)))
    (hint₂ : MeasureTheory.Integrable (fun ω ↦ Real.exp (-(ϑ * T * B) * R₂ ω)))
    (hle : ∀ᵐ ω, R₁ ω ≤ R₂ ω) :
    effectiveSecrecyRate ϑ T B R₁ ≤ effectiveSecrecyRate ϑ T B R₂ := by
  set s := ϑ * T * B
  have hs : 0 < s := mul_pos (mul_pos hϑ hT) hB
  have hexp_le : (fun ω ↦ Real.exp (-s * R₂ ω)) ≤ᵐ[MeasureTheory.volume]
      fun ω ↦ Real.exp (-s * R₁ ω) := by
    filter_upwards [hle] with ω hω
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hint_le : ∫ ω, Real.exp (-s * R₂ ω) ≤ ∫ ω, Real.exp (-s * R₁ ω) :=
    MeasureTheory.integral_mono_ae hint₂ hint₁ hexp_le
  have hpos₂ : 0 < ∫ ω, Real.exp (-s * R₂ ω) := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg
      (fun ω ↦ Real.exp_nonneg _) hint₂]
    have hsupp : Function.support (fun ω ↦ Real.exp (-s * R₂ ω)) = Set.univ := by
      ext ω; simp [Real.exp_ne_zero]
    rw [hsupp, MeasureTheory.measure_univ]
    exact zero_lt_one
  have hlog : Real.log (∫ ω, Real.exp (-s * R₂ ω)) ≤
      Real.log (∫ ω, Real.exp (-s * R₁ ω)) :=
    Real.log_le_log hpos₂ hint_le
  rw [effectiveSecrecyRate_def, effectiveSecrecyRate_def]
  change -(1 / s) * Real.log (∫ ω, Real.exp (-s * R₁ ω)) ≤
    -(1 / s) * Real.log (∫ ω, Real.exp (-s * R₂ ω))
  have hinv_pos : 0 < 1 / s := one_div_pos.mpr hs
  nlinarith

/-- Reduction of effective secrecy rate maximization to per-realization SINR ratio maximization
(Section II, lines 330–345): any policy `(w_2, \theta_2)` that
pointwise dominates `(w_1, \theta_1)` in the instantaneous SINR ratio `f` achieves higher or
equal effective secrecy rate `E_s`. -/
theorem effectiveSecrecyRate_le_of_pointwise_sinrRatio_le {Ω : Type*} [MeasureTheory.MeasureSpace Ω]
    [MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume : MeasureTheory.Measure Ω)]
    {ϑ T B : ℝ} (hϑ : 0 < ϑ) (hT : 0 < T) (hB : 0 < B)
    (H_ai : Ω → Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Ω → Fin N_ris → ℂ)
    (h_ab_hat h_ae_hat : Ω → Fin N → ℂ)
    (w₁ w₂ : Ω → EuclideanSpace ℂ (Fin N))
    (θ₁ θ₂ : Ω → Fin N_ris → ℂ)
    (hint₁ : MeasureTheory.Integrable (fun ω ↦
      Real.exp (-(ϑ * T * B) *
        achievableSecrecyRate (H_ai ω) (h_ib_hat ω) (h_ie_hat ω)
          (h_ab_hat ω) (h_ae_hat ω) (w₁ ω) (θ₁ ω))))
    (hint₂ : MeasureTheory.Integrable (fun ω ↦
      Real.exp (-(ϑ * T * B) *
        achievableSecrecyRate (H_ai ω) (h_ib_hat ω) (h_ie_hat ω)
          (h_ab_hat ω) (h_ae_hat ω) (w₂ ω) (θ₂ ω))))
    (hle : ∀ ω,
      sinrRatio (H_ai ω) (h_ib_hat ω) (h_ie_hat ω) (h_ab_hat ω) (h_ae_hat ω) (w₁ ω) (θ₁ ω) ≤
        sinrRatio (H_ai ω) (h_ib_hat ω) (h_ie_hat ω) (h_ab_hat ω) (h_ae_hat ω) (w₂ ω) (θ₂ ω)) :
    effectiveSecrecyRate ϑ T B (fun ω ↦
      achievableSecrecyRate (H_ai ω) (h_ib_hat ω) (h_ie_hat ω)
        (h_ab_hat ω) (h_ae_hat ω) (w₁ ω) (θ₁ ω)) ≤
    effectiveSecrecyRate ϑ T B (fun ω ↦
      achievableSecrecyRate (H_ai ω) (h_ib_hat ω) (h_ie_hat ω)
        (h_ab_hat ω) (h_ae_hat ω) (w₂ ω) (θ₂ ω)) :=
  effectiveSecrecyRate_mono hϑ hT hB hint₁ hint₂
    (Filter.Eventually.of_forall fun ω ↦
      (achievableSecrecyRate_le_iff (H_ai ω) (h_ib_hat ω) (h_ie_hat ω)
        (h_ab_hat ω) (h_ae_hat ω) (w₁ ω) (w₂ ω) (θ₁ ω) (θ₂ ω)).mpr (hle ω))

/-- Small-delay asymptotic limit (Section II, lines 329–330): as the statistical QoS exponent
`\vartheta \to 0^+`, the effective secrecy rate converges to the ergodic achievable secrecy rate
`\mathbb{E}[R]`. -/
theorem tendsto_effectiveSecrecyRate_nhdsGT_zero {Ω : Type*} [MeasureTheory.MeasureSpace Ω]
    [MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume : MeasureTheory.Measure Ω)]
    {T B : ℝ} (hT : 0 < T) (hB : 0 < B) {R : Ω → ℝ}
    (hR_meas : MeasureTheory.AEStronglyMeasurable R MeasureTheory.volume)
    (hR_bdd : ∃ M : ℝ, ∀ ω, |R ω| ≤ M) :
    Filter.Tendsto (fun ϑ ↦ effectiveSecrecyRate ϑ T B R)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ ω, R ω)) := by
  obtain ⟨M, hM⟩ := hR_bdd
  have hF_meas : ∀ᶠ s in nhds (0 : ℝ),
      MeasureTheory.AEStronglyMeasurable (fun ω ↦ Real.exp (-s * R ω)) MeasureTheory.volume :=
    Filter.Eventually.of_forall fun s ↦
      Real.continuous_exp.comp_aestronglyMeasurable (hR_meas.const_mul (-s))
  have hF_int : MeasureTheory.Integrable
      (fun ω ↦ Real.exp (-(0 : ℝ) * R ω)) MeasureTheory.volume := by
    have h1 : (fun ω ↦ Real.exp (-(0 : ℝ) * R ω)) = fun _ ↦ (1 : ℝ) := by
      ext ω; simp
    rw [h1]
    exact MeasureTheory.integrable_const (1 : ℝ)
  have hF'_meas : MeasureTheory.AEStronglyMeasurable
      (fun ω ↦ -R ω * Real.exp (-(0 : ℝ) * R ω)) MeasureTheory.volume :=
    hR_meas.neg.mul
      (Real.continuous_exp.comp_aestronglyMeasurable (hR_meas.const_mul (-(0 : ℝ))))
  have h_bound : ∀ᵐ ω ∂MeasureTheory.volume, ∀ s ∈ Metric.ball (0 : ℝ) 1,
      ‖-R ω * Real.exp (-s * R ω)‖ ≤ M * Real.exp M := by
    refine Filter.Eventually.of_forall fun ω s hs ↦ ?_
    have hs1 : |s| < 1 := by simpa [Real.dist_eq] using hs
    have hRω : |R ω| ≤ M := hM ω
    have hM0 : 0 ≤ M := le_trans (abs_nonneg (R ω)) hRω
    have hexp_le : Real.exp (-s * R ω) ≤ Real.exp M := by
      apply Real.exp_le_exp.mpr
      have habs : |-s * R ω| ≤ M := by
        rw [abs_mul, abs_neg]
        calc |s| * |R ω| ≤ 1 * M := mul_le_mul hs1.le hRω (abs_nonneg _) zero_le_one
          _ = M := one_mul M
      exact (le_abs_self _).trans habs
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hRω hexp_le (Real.exp_nonneg _) hM0
  have h_diff : ∀ᵐ ω ∂MeasureTheory.volume, ∀ s ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Real.exp (-t * R ω)) (-R ω * Real.exp (-s * R ω)) s := by
    refine Filter.Eventually.of_forall fun ω s _ ↦ ?_
    have hlin : HasDerivAt (fun t : ℝ ↦ -t * R ω) (-R ω) s := by
      simpa using (hasDerivAt_id s).neg.mul_const (R ω)
    simpa [mul_comm] using hlin.exp
  have hφ : HasDerivAt (fun s : ℝ ↦ ∫ ω, Real.exp (-s * R ω))
      (∫ ω, -R ω * Real.exp (-(0 : ℝ) * R ω)) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 zero_lt_one)
      hF_meas hF_int hF'_meas h_bound (MeasureTheory.integrable_const (M * Real.exp M)) h_diff).2
  have hφ0 : (∫ ω, Real.exp (-(0 : ℝ) * R ω)) = 1 := by simp
  have hφ'0 : (∫ ω, -R ω * Real.exp (-(0 : ℝ) * R ω)) = -(∫ ω, R ω) := by
    simp [MeasureTheory.integral_neg]
  have hg : HasDerivAt (fun s : ℝ ↦ Real.log (∫ ω, Real.exp (-s * R ω)))
      (-(∫ ω, R ω)) 0 := by
    have hlog := (Real.hasDerivAt_log (by rw [hφ0]; exact one_ne_zero)).comp (0 : ℝ) hφ
    rw [hφ0, hφ'0, inv_one, one_mul] at hlog
    exact hlog
  have hslope := hg.tendsto_slope_zero_right
  have hscale : Filter.Tendsto (fun ϑ : ℝ ↦ ϑ * T * B)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun ϑ : ℝ ↦ ϑ * T * B) :=
        (continuous_id.mul continuous_const).mul continuous_const
      have hc := hcont.continuousWithinAt (s := Set.Ioi 0) (x := 0)
      rw [ContinuousWithinAt, zero_mul, zero_mul] at hc
      exact hc
    · filter_upwards [eventually_mem_nhdsWithin] with ϑ hϑ
      exact mul_pos (mul_pos hϑ hT) hB
  have hcomp := (hslope.comp hscale).neg
  dsimp only [Function.comp_def] at hcomp
  have heq : (fun ϑ : ℝ ↦ -((ϑ * T * B)⁻¹ •
      (Real.log (∫ ω, Real.exp (-(0 + ϑ * T * B) * R ω)) -
        Real.log (∫ ω, Real.exp (-(0 : ℝ) * R ω))))) =
      fun ϑ ↦ effectiveSecrecyRate ϑ T B R := by
    ext ϑ
    rw [effectiveSecrecyRate_def, hφ0]
    simp [one_div]
  rw [heq, neg_neg] at hcomp
  exact hcomp

end ObjectiveAndRates

/-! ### Section IV Path-Loss Model and Benchmark Geometry -/

section PathLoss

/-- Logarithmic path loss in dB:
`\mathrm{PL}(d) = \mathrm{PL}_{\mathrm{ref}} - 10 \xi \log_{10}(d / d_{\mathrm{ref}})`
(Section IV, line 625). -/
noncomputable def pathLossDb (plRef ξ d dRef : ℝ) : ℝ :=
  plRef - 10 * ξ * Real.logb 10 (d / dRef)

theorem pathLossDb_def (plRef ξ d dRef : ℝ) :
    pathLossDb plRef ξ d dRef = plRef - 10 * ξ * Real.logb 10 (d / dRef) := by
  unfold pathLossDb; rfl

/-- Linear path-loss gain `10^{\mathrm{PL}(d) / 10}`. -/
noncomputable def pathLossLinear (plRef ξ d dRef : ℝ) : ℝ :=
  (10 : ℝ) ^ (pathLossDb plRef ξ d dRef / 10)

theorem pathLossLinear_pos (plRef ξ d dRef : ℝ) :
    0 < pathLossLinear plRef ξ d dRef :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- Horizontal/vertical link distances `(d_{ab}, d_{ae}, d_{ib}, d_{ie})` from Table I footnote:
Bob and Eve lie on a horizontal line at vertical offset `d_v` parallel to the Alice–RIS line of
length `d_{ai}`. -/
noncomputable def risLinkDistances (d_ai d_ab_h d_ae_h d_v : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (Real.sqrt (d_ab_h ^ 2 + d_v ^ 2),
   Real.sqrt (d_ae_h ^ 2 + d_v ^ 2),
   Real.sqrt ((d_ai - d_ab_h) ^ 2 + d_v ^ 2),
   Real.sqrt ((d_ai - d_ae_h) ^ 2 + d_v ^ 2))

end PathLoss

end Papers.arxiv_2105_14641
