module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Klibanov, V. A. Khoa, A. V. Smirnov,
   L. H. Nguyen, G. W. Bidney, L. H. Nguyen, A. J. Sullivan, V. N. Astratov, "Convexification
   inversion method for nonlinear SAR imaging with experimentally collected data",
   arXiv:2103.10431 (v1), https://arxiv.org/abs/2103.10431. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_10431.StrictConvexity

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Accuracy Estimate of the Tikhonov Minimizer (Theorem 4.4)

This module formalizes Section 4.2's noise-level parameter choice `\eqref{3.24}`–`\eqref{3.25}` and
accuracy estimate Theorem 4.4 (``, `\eqref{3.26}`–`\eqref{3.27}`) of
`arXiv:2103.10431v1` under standard Lean axioms, for both the shifted functional minimizer
`shiftedTikhonovMinimizer` and the original Tikhonov minimizer `tikhonovMinimizer`.

## Main declarations

* `Papers.arxiv_2103_10431.accuracyExponent`: Hölder convergence exponent
  `\rho = \frac{1}{2} \min\{\omega, 1\} \in (0, \frac{1}{2}]` with
  `\omega = (\beta (\widetilde{T} - 4 b) + \mu) / (2 (2 \beta b - \mu))`.
* `Papers.arxiv_2103_10431.sigmaLam`, `Papers.arxiv_2103_10431.sigmaGamma`: noise-dependent
  Carleman and regularization parameters `\lambda(\sigma)` (`\eqref{3.24}`) and `\gamma(\sigma)`
  (`\eqref{3.25}`).
* `Papers.arxiv_2103_10431.accuracyConst`, `Papers.arxiv_2103_10431.accuracyExpThreshold`:
  explicit positive accuracy constant `K(b, \widetilde{T}, \beta, \mu, M)` and threshold `\sigma_0`.
* `Papers.arxiv_2103_10431.shiftedMinimizer_accuracy_estimate`: `O(\sigma^\rho)` accuracy
  estimate in `H^1(R_{\beta,\mu,b})` and `L^2(0, 2\beta b - \mu)` for `W_{\min} + F` on
  `B_0(2M)` with uniform threshold `\sigma_0` depending only on `(b, \widetilde{T}, \beta, \mu, M)`.
* `Papers.arxiv_2103_10431.tikhonovMinimizer_accuracy_estimate_explicit`,
  `Papers.arxiv_2103_10431.tikhonovMinimizer_accuracy_estimate`: Theorem 4.4 (``)
  establishing `\eqref{3.26}`–`\eqref{3.27}` for `V_{\min,\lambda,\gamma}` on `B(M, q_0, q_1)`.

## Source correspondence

* `ex_article.tex` (`arXiv:2103.10431v1`), Section 4.2:
  noise model `\eqref{Vstart}`, `\eqref{3.23}`, shifted functional (lines 898–956), and Theorem 4.4
  (``, `\eqref{3.24}`–`\eqref{3.27}`, lines 958–994).

## Formalization notes

None in the mathematical content of Theorem 4.4 (`ex_article.tex` line 963 writes `\alpha` in
`\alpha(\widetilde{T} - 4 b)` as a symbol slip for `\beta`, since `\beta` is the Carleman weight
parameter in `\eqref{3.24}`–`\eqref{3.27}` and `2(2\beta b - \mu)`).
-/

public section
noncomputable section

namespace Papers.arxiv_2103_10431

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

local notation "Plane2" => WithLp 2 (ℝ × ℝ)
local notation "rectH(" b ", " T ", " k ")" => WkpHilbert (rectOpens b T) k
local notation "shCast(" k1 ", " k2 ")" => WkpHilbert.castOrderLECLM (by decide : k1 ≤ k2)
local notation "edgeLp(" c ")" => Lp ℝ 2 (volume.restrict (Ioo 0 c))

/-! ### Noise-dependent parameters `λ(σ)`, `γ(σ)` and Hölder exponent `ρ` -/

/-- Hölder exponent `ρ = (1 / 2) * min ((β (Ttilde - 4 b) + μ) / (2 (2 β b - μ))) 1` of
Theorem 4.4. -/
def accuracyExponent (b Ttilde β μ : ℝ) : ℝ :=
  (1 / 2) * min ((β * (Ttilde - 4 * b) + μ) / (2 * (2 * β * b - μ))) 1

/-- Unfolded formula for `accuracyExponent`. -/
theorem accuracyExponent_def (b Ttilde β μ : ℝ) :
    accuracyExponent b Ttilde β μ =
      (1 / 2) * min ((β * (Ttilde - 4 * b) + μ) / (2 * (2 * β * b - μ))) 1 := by rfl

/-- Strict positivity of `accuracyExponent` when `4 b ≤ Ttilde`, `0 < β`, `0 < μ < 2 β b`. -/
theorem accuracyExponent_pos {b Ttilde β μ : ℝ} (hT4 : 4 * b ≤ Ttilde) (hβ0 : 0 < β)
    (hμ0 : 0 < μ) (hμ : μ < 2 * β * b) : 0 < accuracyExponent b Ttilde β μ := by
  have hΔ : 0 < 2 * β * b - μ := by linarith
  have hnum : 0 < β * (Ttilde - 4 * b) + μ := by nlinarith
  have hω : 0 < (β * (Ttilde - 4 * b) + μ) / (2 * (2 * β * b - μ)) := div_pos hnum (by linarith)
  rw [accuracyExponent_def]
  exact mul_pos (by norm_num) (lt_min hω zero_lt_one)

/-- Upper bound `accuracyExponent b Ttilde β μ ≤ 1 / 2`. -/
theorem accuracyExponent_le_half (b Ttilde β μ : ℝ) : accuracyExponent b Ttilde β μ ≤ 1 / 2 := by
  rw [accuracyExponent_def]
  nlinarith [min_le_right ((β * (Ttilde - 4 * b) + μ) / (2 * (2 * β * b - μ))) 1]

/-- Carleman parameter `λ(σ) = ln (σ ^ (-(1 / (2 (2 β b - μ)))))` from `\eqref{3.24}`. -/
def sigmaLam (b β μ σ : ℝ) : ℝ :=
  Real.log (σ ^ (-(1 / (2 * (2 * β * b - μ)))))

/-- Unfolded formula for `sigmaLam`. -/
theorem sigmaLam_def (b β μ σ : ℝ) :
    sigmaLam b β μ σ = Real.log (σ ^ (-(1 / (2 * (2 * β * b - μ))))) := by rfl

/-- Logarithmic evaluation `sigmaLam b β μ σ = -(1 / (2 (2 β b - μ))) * log σ` for `0 < σ`. -/
theorem sigmaLam_eq {b β μ σ : ℝ} (hσ : 0 < σ) :
    sigmaLam b β μ σ = -(1 / (2 * (2 * β * b - μ))) * Real.log σ := by
  rw [sigmaLam_def, Real.log_rpow hσ]

/-- Exponential identity `exp (-2 * sigmaLam b β μ σ * (2 β b - μ)) = σ` for `0 < σ` and
`μ < 2 β b`. -/
theorem exp_neg_two_mul_sigmaLam_mul {b β μ σ : ℝ} (hσ : 0 < σ) (hμ : μ < 2 * β * b) :
    Real.exp (-2 * sigmaLam b β μ σ * (2 * β * b - μ)) = σ := by
  have hΔ : 2 * β * b - μ ≠ 0 := by linarith
  have harg : -2 * sigmaLam b β μ σ * (2 * β * b - μ) = Real.log σ := by
    rw [sigmaLam_eq hσ]; field_simp
  rw [harg, Real.exp_log hσ]

/-- Lower bound `lam2 ≤ sigmaLam b β μ σ` from `σ ≤ exp (-2 (2 β b - μ) lam2)`. -/
theorem le_sigmaLam_of_le {b β μ σ lam2 : ℝ} (hσ : 0 < σ) (hμ : μ < 2 * β * b)
    (hle : σ ≤ Real.exp (-2 * (2 * β * b - μ) * lam2)) : lam2 ≤ sigmaLam b β μ σ := by
  have hΔ : 0 < 2 * β * b - μ := by linarith
  have hlog : Real.log σ ≤ -2 * (2 * β * b - μ) * lam2 := (Real.log_le_iff_le_exp hσ).2 hle
  rw [sigmaLam_eq hσ]
  have hmul := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 1 / (2 * (2 * β * b - μ)) by
    positivity)
  have heq : 1 / (2 * (2 * β * b - μ)) * (-2 * (2 * β * b - μ) * lam2) = -lam2 := by
    field_simp [hΔ.ne']
  have heq2 : 1 / (2 * (2 * β * b - μ)) * Real.log σ =
      -(-(1 / (2 * (2 * β * b - μ))) * Real.log σ) := by ring
  linarith

/-- Strict lower bound `lam2 < sigmaLam b β μ σ` from `σ < exp (-2 (2 β b - μ) lam2)`. -/
theorem lt_sigmaLam_of_lt {b β μ σ lam2 : ℝ} (hσ : 0 < σ) (hμ : μ < 2 * β * b)
    (hlt : σ < Real.exp (-2 * (2 * β * b - μ) * lam2)) : lam2 < sigmaLam b β μ σ := by
  have hΔ : 0 < 2 * β * b - μ := by linarith
  have hlog : Real.log σ < -2 * (2 * β * b - μ) * lam2 := (Real.log_lt_iff_lt_exp hσ).2 hlt
  rw [sigmaLam_eq hσ]
  have hmul := mul_lt_mul_of_pos_left hlog (show (0 : ℝ) < 1 / (2 * (2 * β * b - μ)) by
    positivity)
  have heq : 1 / (2 * (2 * β * b - μ)) * (-2 * (2 * β * b - μ) * lam2) = -lam2 := by
    field_simp [hΔ.ne']
  have heq2 : 1 / (2 * (2 * β * b - μ)) * Real.log σ =
      -(-(1 / (2 * (2 * β * b - μ))) * Real.log σ) := by ring
  linarith

/-- Regularization parameter `γ(σ) = 2 * exp (-sigmaLam b β μ σ * β * Ttilde)` from
`\eqref{3.25}`. -/
def sigmaGamma (b Ttilde β μ σ : ℝ) : ℝ :=
  2 * Real.exp (-sigmaLam b β μ σ * β * Ttilde)

/-- Unfolded formula for `sigmaGamma`. -/
theorem sigmaGamma_def (b Ttilde β μ σ : ℝ) :
    sigmaGamma b Ttilde β μ σ = 2 * Real.exp (-sigmaLam b β μ σ * β * Ttilde) := by rfl

/-- Power-law representation `sigmaGamma = 2 * σ ^ (β Ttilde / (2 (2 β b - μ)))` from
`\eqref{3.25}`. -/
theorem sigmaGamma_eq_rpow {b Ttilde β μ σ : ℝ} (hσ : 0 < σ) (hμ : μ < 2 * β * b) :
    sigmaGamma b Ttilde β μ σ = 2 * σ ^ ((β * Ttilde) / (2 * (2 * β * b - μ))) := by
  have hΔ : 2 * β * b - μ ≠ 0 := by linarith
  rw [sigmaGamma_def, sigmaLam_eq hσ, Real.rpow_def_of_pos hσ]
  congr 2
  field_simp

/-- Uniform exponential noise threshold `σ_exp(b, Ttilde, β, μ, M) ∈ (0, 1 / 2]` ensuring
`λ(σ) > λ₁(R, 3 M, β)` for all `σ ∈ (0, σ_exp)`. -/
def accuracyExpThreshold {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β μ M : ℝ) : ℝ :=
  min (1 / 2)
    (Real.exp (-2 * (2 * β * b - μ) * strictConvexityThreshold hb hT (3 * M) β))

/-- Strict positivity of `accuracyExpThreshold`. -/
theorem accuracyExpThreshold_pos {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β μ M : ℝ) : 0 < accuracyExpThreshold hb hT β μ M :=
  lt_min (by norm_num) (Real.exp_pos _)

/-- Upper bound `accuracyExpThreshold ≤ 1 / 2`. -/
theorem accuracyExpThreshold_le_half {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β μ M : ℝ) : accuracyExpThreshold hb hT β μ M ≤ 1 / 2 :=
  min_le_left _ _

/-- Threshold inequality `λ₂ ≤ sigmaLam b β μ (accuracyExpThreshold hb hT β μ M)`. -/
theorem strictConvexityThreshold_le_sigmaLam_accuracyExpThreshold {b Ttilde : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) {β μ : ℝ} (hμ : μ < 2 * β * b) (M : ℝ) :
    strictConvexityThreshold hb hT (3 * M) β ≤
      sigmaLam b β μ (accuracyExpThreshold hb hT β μ M) :=
  le_sigmaLam_of_le (accuracyExpThreshold_pos hb hT β μ M) hμ (min_le_right _ _)

/-- Strict threshold inequality `λ₂ < sigmaLam b β μ σ` for `σ ∈ Ioo 0 (accuracyExpThreshold)`. -/
theorem strictConvexityThreshold_lt_sigmaLam_of_mem_Ioo {b Ttilde β μ M σ : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hμ : μ < 2 * β * b)
    (hσ : σ ∈ Ioo 0 (accuracyExpThreshold hb hT β μ M)) :
    strictConvexityThreshold hb hT (3 * M) β < sigmaLam b β μ σ :=
  lt_sigmaLam_of_lt hσ.1 hμ (hσ.2.trans_le (min_le_right _ _))

/-- Regularization range `sigmaGamma ∈ [2 exp (-λ β Ttilde), 1)` whenever `λ₂ ≤ sigmaLam`. -/
theorem sigmaGamma_mem_Ico {b Ttilde β μ M σ : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (hβ0 : 0 < β) (hlam : strictConvexityThreshold hb hT M β ≤ sigmaLam b β μ σ) :
    sigmaGamma b Ttilde β μ σ ∈ Ico (2 * Real.exp (-sigmaLam b β μ σ * β * Ttilde)) 1 :=
  ⟨le_rfl, two_mul_exp_neg_lt_one_of_strictConvexityThreshold hb hT hβ0 hlam⟩

/-! ### Explicit accuracy constant and core Bregman accuracy estimate -/

private def accuracyCoreSqConst {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β μ M_adm : ℝ) : ℝ :=
  let C₂ := c2EmbedConst hb hT
  let C_S := 3 * C₂ + 8 * C₂ ^ 2 * M_adm
  (b * Ttilde * C_S ^ 2 + 2 * M_adm ^ 2) / strictConvexityConst b β μ

private theorem accuracyCoreSqConst_pos {b Ttilde β μ M_adm : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (hβ0 : 0 < β) (hβ : β < 1 / 2) (hμ : μ < 2 * β * b) (hM : 0 ≤ M_adm) :
    0 < accuracyCoreSqConst hb hT β μ M_adm := by
  have hC₂ := c2EmbedConst_pos hb hT
  have hK := strictConvexityConst_pos hβ0 hβ hμ
  dsimp only [accuracyCoreSqConst]
  positivity

private def accuracyConstOfRadius {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β μ M_adm : ℝ) : ℝ :=
  let R := Real.sqrt (accuracyCoreSqConst hb hT β μ M_adm)
  max (R + 1) (4 * R + 4 * Real.sqrt (Ttilde⁻¹ + 1))

private theorem accuracyConstOfRadius_mono {b Ttilde β μ M₁ M₂ : ℝ} (hb : 0 < b)
    (hT : 0 < Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2) (hμ : μ < 2 * β * b)
    (hM1 : 0 ≤ M₁) (hM12 : M₁ ≤ M₂) :
    accuracyConstOfRadius hb hT β μ M₁ ≤ accuracyConstOfRadius hb hT β μ M₂ := by
  have hC₂ : 0 ≤ c2EmbedConst hb hT := (c2EmbedConst_pos hb hT).le
  have hK : 0 < strictConvexityConst b β μ := strictConvexityConst_pos hβ0 hβ hμ
  have hsq : accuracyCoreSqConst hb hT β μ M₁ ≤ accuracyCoreSqConst hb hT β μ M₂ := by
    dsimp only [accuracyCoreSqConst]; gcongr
  have hrt : Real.sqrt (accuracyCoreSqConst hb hT β μ M₁) ≤
      Real.sqrt (accuracyCoreSqConst hb hT β μ M₂) := Real.sqrt_le_sqrt hsq
  dsimp only [accuracyConstOfRadius]; gcongr

/-- Explicit positive accuracy constant `K(b, Ttilde, β, μ, M)` for Theorem 4.4 (``)
and `shiftedMinimizer_accuracy_estimate`. -/
def accuracyConst {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) (β μ M : ℝ) : ℝ :=
  let C₂ := c2EmbedConst hb hT
  let C_S := 3 * C₂ + 8 * C₂ ^ 2 * (3 * M)
  let R := Real.sqrt ((b * Ttilde * C_S ^ 2 + 2 * (3 * M) ^ 2) / strictConvexityConst b β μ)
  max (R + 1) (4 * R + 4 * Real.sqrt (Ttilde⁻¹ + 1))

/-- Unfolded formula for `accuracyConst`. -/
theorem accuracyConst_def {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) (β μ M : ℝ) :
    accuracyConst hb hT β μ M =
      let C₂ := c2EmbedConst hb hT
      let C_S := 3 * C₂ + 8 * C₂ ^ 2 * (3 * M)
      let R := Real.sqrt ((b * Ttilde * C_S ^ 2 + 2 * (3 * M) ^ 2) / strictConvexityConst b β μ)
      max (R + 1) (4 * R + 4 * Real.sqrt (Ttilde⁻¹ + 1)) := by rfl

private theorem accuracyConst_eq_ofRadius {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β μ M : ℝ) : accuracyConst hb hT β μ M = accuracyConstOfRadius hb hT β μ (3 * M) := rfl

/-- Strict positivity of `accuracyConst`. -/
theorem accuracyConst_pos {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) (β μ M : ℝ) :
    0 < accuracyConst hb hT β μ M := by
  rw [accuracyConst_def]
  exact lt_max_iff.2 (Or.inl (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one))

private theorem rpow_le_rpow_of_le_one {σ x y : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hxy : x ≤ y) : σ ^ y ≤ σ ^ x :=
  Real.rpow_le_rpow_of_exponent_ge hσ0 hσ1 hxy

private theorem sigma_accuracyCoreEstimate {b Ttilde β μ M_adm σ : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hT_ge : 2 * b ≤ Ttilde) (hT4 : 4 * b ≤ Ttilde)
    (hβ0 : 0 < β) (hβ : β < 1 / 2) (hμ0 : 0 < μ) (hμ : μ < 2 * β * b) (hM : 0 < M_adm)
    (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hlam : strictConvexityThreshold hb hT M_adm β ≤ sigmaLam b β μ σ)
    {q₀ q₁ : edgeLp(Ttilde)} {Vmin Vtilde Vs : rectH(b, Ttilde, 4)}
    (hVmin_mem : Vmin ∈ admClosedBall hb hT M_adm q₀ q₁)
    (hVtilde_mem : Vtilde ∈ admClosedBall hb hT M_adm q₀ q₁)
    (hVmin_var : 0 ≤ tikhonovFDeriv hb hT β (sigmaLam b β μ σ) (sigmaGamma b Ttilde β μ σ)
      Vmin (Vtilde - Vmin))
    (hVs_norm : ‖Vs‖ ≤ M_adm)
    (hVs_pde : ∀ x ∈ rectOpens b Ttilde, nonlinearDiffOp hb hT Vs x = 0)
    (hdist : ‖Vtilde - Vs‖ ≤ σ) :
    let K := accuracyConstOfRadius hb hT β μ M_adm
    let ρ := accuracyExponent b Ttilde β μ
    ‖WkpHilbert.restrictCLM (triangleOpens_le_rectOpens hβ0 hβ hμ0 hT_ge) 1
        (shCast(1, 4) (Vmin - Vs))‖ ≤ K * σ ^ ρ ∧
      ‖restrictEdgeLpCLM (c := 2 * β * b - μ) (by nlinarith)
        (recoveredPotential hb hT Vmin - recoveredPotential hb hT Vs)‖ ≤ K * σ ^ ρ := by
  intro K ρ
  set lam := sigmaLam b β μ σ
  set γ := sigmaGamma b Ttilde β μ σ
  set Δ := 2 * β * b - μ
  have hΔ : 0 < Δ := by dsimp only [Δ]; linarith
  have hγ_mem : γ ∈ Ico (2 * Real.exp (-lam * β * Ttilde)) 1 :=
    sigmaGamma_mem_Ico hb hT hβ0 hlam
  have hlam1 : 1 ≤ lam := (one_le_strictConvexityThreshold hb hT M_adm β).trans hlam
  have hlam0 : 0 ≤ lam := by linarith
  have hρ_pos : 0 < ρ := accuracyExponent_pos hT4 hβ0 hμ0 hμ
  have hρ_half : ρ ≤ 1 / 2 := accuracyExponent_le_half b Ttilde β μ
  have h2ρ_le1 : 2 * ρ ≤ 1 := by linarith
  have hVtilde_norm : ‖Vtilde‖ ≤ M_adm :=
    ((mem_admClosedBall_iff hb hT M_adm q₀ q₁).1 hVtilde_mem).2.2.2
  let C₂ := c2EmbedConst hb hT
  let C_S := 3 * C₂ + 8 * C₂ ^ 2 * M_adm
  have hC₂_nn : 0 ≤ C₂ := (c2EmbedConst_pos hb hT).le
  have hC_S_nn : 0 ≤ C_S := by positivity
  have hJ_Vtilde : tikhonovCost hb hT β lam γ Vtilde ≤
      (b * Ttilde * C_S ^ 2) * σ ^ 2 + γ * M_adm ^ 2 := by
    rw [tikhonovCost_def]
    have hint : ∫ x in (rectOpens b Ttilde : Set Plane2),
          (nonlinearDiffOp hb hT Vtilde x) ^ 2 * carlemanWeight β lam x ≤
        (b * Ttilde * C_S ^ 2) * σ ^ 2 := by
      have hi_nn : 0 ≤ ∫ x in (rectOpens b Ttilde : Set Plane2),
          (nonlinearDiffOp hb hT Vtilde x) ^ 2 * carlemanWeight β lam x :=
        setIntegral_nonneg (rectOpens b Ttilde).isOpen.measurableSet
          fun x _ ↦ mul_nonneg (sq_nonneg _) (carlemanWeight_pos β lam x).le
      rw [← Real.norm_of_nonneg hi_nn]
      have hbnd := norm_setIntegral_le_of_norm_le_const
        ((isBounded_rectOpens b Ttilde).measure_lt_top (μ := (volume : Measure Plane2)))
        (f := fun x ↦ (nonlinearDiffOp hb hT Vtilde x) ^ 2 * carlemanWeight β lam x)
        (C := C_S ^ 2 * σ ^ 2) fun x hx ↦ by
          have hsub := abs_nonlinearDiffOp_sub_le hb hT hVtilde_norm hVs_norm x
          rw [hVs_pde x hx, sub_zero] at hsub
          have habs_le : |nonlinearDiffOp hb hT Vtilde x| ≤ C_S * σ :=
            hsub.trans (mul_le_mul_of_nonneg_left hdist hC_S_nn)
          have hsq : (nonlinearDiffOp hb hT Vtilde x) ^ 2 ≤ (C_S * σ) ^ 2 := by
            have := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 habs_le
            rwa [sq_abs] at this
          have hcw : carlemanWeight β lam x ≤ 1 :=
            carlemanWeight_le_one_on_closure hb hT hβ0.le hlam0 (subset_closure hx)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
            abs_of_pos (carlemanWeight_pos β lam x)]
          exact ((mul_le_mul hsq hcw (carlemanWeight_pos β lam x).le (by positivity)).trans_eq
            (by ring))
      rw [volume_real_rectOpens hb hT] at hbnd
      exact hbnd.trans_eq (by ring)
    have hreg : γ * ‖Vtilde‖ ^ 2 ≤ γ * M_adm ^ 2 := by
      have hγ_nn : 0 ≤ γ := (by positivity : 0 ≤ 2 * Real.exp (-lam * β * Ttilde)).trans hγ_mem.1
      have hsq : ‖Vtilde‖ ^ 2 ≤ M_adm ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) hM.le).2 hVtilde_norm
      exact mul_le_mul_of_nonneg_left hsq hγ_nn
    exact add_le_add hint hreg
  have hK_pos : 0 < strictConvexityConst b β μ := strictConvexityConst_pos hβ0 hβ hμ
  set triDiff := WkpHilbert.restrictCLM (triangleOpens_le_rectOpens hβ0 hβ hμ0 hT_ge) 1
    (shCast(1, 4) (Vtilde - Vmin))
  set botDiff := WkpHilbert.restrictCLM
    (intervalOpens_le_right (c := 2 * β * b - μ) (by nlinarith)) 1
    (traceBottomH1CLM hb hT (shCast(2, 4) (Vtilde - Vmin)))
  have hbreg_full := strictConvexity_bregman_fderiv_bound hb hT hT_ge hβ0 hβ hμ0 hμ hM
    hlam hγ_mem hVmin_mem hVtilde_mem
  have hbreg_drop : strictConvexityConst b β μ * σ * (‖triDiff‖ ^ 2 + ‖botDiff‖ ^ 2) ≤
      (b * Ttilde * C_S ^ 2) * σ ^ 2 + γ * M_adm ^ 2 := by
    have hexp_σ : Real.exp (-2 * lam * (2 * β * b - μ)) = σ :=
      exp_neg_two_mul_sigmaLam_mul hσ0 hμ
    have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ_mem.1
    have hreg_nn : 0 ≤ (γ / 2) * ‖Vtilde - Vmin‖ ^ 2 := by positivity
    have hJ_min_nn : 0 ≤ tikhonovCost hb hT β lam γ Vmin :=
      tikhonovCost_nonneg hb hT β lam hγ_pos.le Vmin
    have hlhs_eq : strictConvexityConst b β μ * σ * (‖triDiff‖ ^ 2 + ‖botDiff‖ ^ 2) =
        strictConvexityConst b β μ * Real.exp (-2 * lam * (2 * β * b - μ)) * ‖triDiff‖ ^ 2 +
          strictConvexityConst b β μ * Real.exp (-2 * lam * (2 * β * b - μ)) *
            ‖botDiff‖ ^ 2 := by
      rw [hexp_σ]; ring
    rw [hlhs_eq]
    linarith [hJ_Vtilde]
  have hσ_rpow1 : σ ≤ σ ^ (2 * ρ) := by
    simpa [Real.rpow_one] using rpow_le_rpow_of_le_one hσ0 hσ1.le h2ρ_le1
  have hγ_div : γ / σ ≤ 2 * σ ^ (2 * ρ) := by
    have hγ_pow : γ = 2 * σ ^ ((β * Ttilde) / (2 * Δ)) := sigmaGamma_eq_rpow hσ0 hμ
    have hsub_pow : σ ^ ((β * Ttilde) / (2 * Δ)) / σ = σ ^ ((β * Ttilde) / (2 * Δ) - 1) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hσ0, sub_eq_add_neg]
    have hexp_ge : 2 * ρ ≤ (β * Ttilde) / (2 * Δ) - 1 := by
      have hmin : 2 * ρ ≤ (β * (Ttilde - 4 * b) + μ) / (2 * (2 * β * b - μ)) := by
        dsimp only [ρ]; rw [accuracyExponent_def]
        linarith [min_le_left ((β * (Ttilde - 4 * b) + μ) / (2 * (2 * β * b - μ))) 1]
      have h2Δ : 2 * (2 * β * b - μ) ≠ 0 := by linarith
      have hdiff : (β * Ttilde) / (2 * Δ) - 1 =
          (β * (Ttilde - 4 * b) + μ) / (2 * (2 * β * b - μ)) + μ / (2 * Δ) := by
        dsimp only [Δ]; rw [div_sub_one h2Δ, ← add_div]; congr 1; ring
      have hμ_nn : 0 ≤ μ / (2 * Δ) := by positivity
      linarith
    rw [hγ_pow, mul_div_assoc, hsub_pow]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_le_one hσ0 hσ1.le hexp_ge) (by norm_num)
  have hsum_sq : ‖triDiff‖ ^ 2 + ‖botDiff‖ ^ 2 ≤
      accuracyCoreSqConst hb hT β μ M_adm * σ ^ (2 * ρ) := by
    have hKσ : 0 < strictConvexityConst b β μ * σ := mul_pos hK_pos hσ0
    have h1 : ‖triDiff‖ ^ 2 + ‖botDiff‖ ^ 2 ≤
        ((b * Ttilde * C_S ^ 2) * σ ^ 2 + γ * M_adm ^ 2) / (strictConvexityConst b β μ * σ) := by
      rw [le_div_iff₀ hKσ, mul_comm]
      exact hbreg_drop
    have hdiv_eq : ((b * Ttilde * C_S ^ 2) * σ ^ 2 + γ * M_adm ^ 2) /
          (strictConvexityConst b β μ * σ) =
        ((b * Ttilde * C_S ^ 2) * σ + (γ / σ) * M_adm ^ 2) / strictConvexityConst b β μ := by
      field_simp [hK_pos.ne', hσ0.ne']
    have hnum_le : (b * Ttilde * C_S ^ 2) * σ + (γ / σ) * M_adm ^ 2 ≤
        (b * Ttilde * C_S ^ 2 + 2 * M_adm ^ 2) * σ ^ (2 * ρ) := by
      have hc1 : 0 ≤ b * Ttilde * C_S ^ 2 := by positivity
      have hterm1 := mul_le_mul_of_nonneg_left hσ_rpow1 hc1
      have hterm2 := mul_le_mul_of_nonneg_right hγ_div (sq_nonneg M_adm)
      linarith
    rw [hdiv_eq] at h1
    refine h1.trans ((div_le_div_of_nonneg_right hnum_le hK_pos.le).trans_eq ?_)
    dsimp only [accuracyCoreSqConst, C_S, C₂]; ring
  have hsqrt_pow : Real.sqrt (σ ^ (2 * ρ)) = σ ^ ρ := by
    have hrhs : σ ^ (2 * ρ) = (σ ^ ρ) ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_mul hσ0.le]; congr 1; ring
    rw [hrhs, Real.sqrt_sq (Real.rpow_nonneg hσ0.le ρ)]
  have htri_diff : ‖triDiff‖ ≤ Real.sqrt (accuracyCoreSqConst hb hT β μ M_adm) * σ ^ ρ := by
    have hsq : ‖triDiff‖ ^ 2 ≤ accuracyCoreSqConst hb hT β μ M_adm * σ ^ (2 * ρ) :=
      (le_add_of_nonneg_right (sq_nonneg ‖botDiff‖)).trans hsum_sq
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul
      (accuracyCoreSqConst_pos hb hT hβ0 hβ hμ hM.le).le, hsqrt_pow] at hrt
    exact hrt
  have hbot_diff : ‖botDiff‖ ≤ Real.sqrt (accuracyCoreSqConst hb hT β μ M_adm) * σ ^ ρ := by
    have hsq : ‖botDiff‖ ^ 2 ≤ accuracyCoreSqConst hb hT β μ M_adm * σ ^ (2 * ρ) :=
      (le_add_of_nonneg_left (sq_nonneg ‖triDiff‖)).trans hsum_sq
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul
      (accuracyCoreSqConst_pos hb hT hβ0 hβ hμ hM.le).le, hsqrt_pow] at hrt
    exact hrt
  have hσ_rpow_ρ : σ ≤ σ ^ ρ := by
    simpa [Real.rpow_one] using rpow_le_rpow_of_le_one hσ0 hσ1.le (by linarith : ρ ≤ 1)
  have hcb : 2 * β * b - μ ≤ b := by nlinarith
  refine ⟨?_, ?_⟩
  · have hsplit : Vmin - Vs = -(Vtilde - Vmin) + (Vtilde - Vs) := by abel
    have hT_pert : ‖WkpHilbert.restrictCLM (triangleOpens_le_rectOpens hβ0 hβ hμ0 hT_ge) 1
        (shCast(1, 4) (Vtilde - Vs))‖ ≤ σ :=
      ((WkpHilbert.norm_restrictCLM_le _ 1 _).trans
        (WkpHilbert.norm_castOrderLECLM_le _ _)).trans hdist
    have hK_tri : Real.sqrt (accuracyCoreSqConst hb hT β μ M_adm) + 1 ≤ K := le_max_left _ _
    have hle : ‖WkpHilbert.restrictCLM (triangleOpens_le_rectOpens hβ0 hβ hμ0 hT_ge) 1
          (shCast(1, 4) (Vmin - Vs))‖ ≤
        (Real.sqrt (accuracyCoreSqConst hb hT β μ M_adm) + 1) * σ ^ ρ := by
      rw [hsplit, map_add, map_neg, map_add, map_neg]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg]
      exact (add_le_add htri_diff (hT_pert.trans hσ_rpow_ρ)).trans_eq (by ring)
    exact hle.trans (mul_le_mul_of_nonneg_right hK_tri (Real.rpow_nonneg hσ0.le ρ))
  · have hsplit : Vmin - Vs = -(Vtilde - Vmin) + (Vtilde - Vs) := by abel
    have h1 : ‖restrictEdgeLpCLM hcb (recoveredPotential hb hT (Vtilde - Vmin))‖ ≤ 4 * ‖botDiff‖ :=
      norm_restrictEdgeLpCLM_recoveredPotential_le_traceBottomH1 hb hT hcb _
    have h2 : ‖restrictEdgeLpCLM hcb (recoveredPotential hb hT (Vtilde - Vs))‖ ≤
        4 * Real.sqrt (Ttilde⁻¹ + 1) * σ :=
      (norm_restrictEdgeLpCLM_recoveredPotential_le hb hT hcb _).trans
        (mul_le_mul_of_nonneg_left hdist (by positivity))
    have hK_pot : 4 * Real.sqrt (accuracyCoreSqConst hb hT β μ M_adm) +
        4 * Real.sqrt (Ttilde⁻¹ + 1) ≤ K := le_max_right _ _
    have hle : ‖restrictEdgeLpCLM hcb
          (recoveredPotential hb hT Vmin - recoveredPotential hb hT Vs)‖ ≤
        (4 * Real.sqrt (accuracyCoreSqConst hb hT β μ M_adm) +
          4 * Real.sqrt (Ttilde⁻¹ + 1)) * σ ^ ρ := by
      rw [← recoveredPotential_sub, hsplit, recoveredPotential_add,
        ← neg_one_smul ℝ (Vtilde - Vmin), recoveredPotential_smul, neg_one_smul,
        map_add, map_neg]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg]
      have h1' := h1.trans (mul_le_mul_of_nonneg_left hbot_diff (by norm_num))
      have h2' := h2.trans (mul_le_mul_of_nonneg_left hσ_rpow_ρ (by positivity))
      exact (add_le_add h1' h2').trans_eq (by ring)
    exact hle.trans (mul_le_mul_of_nonneg_right hK_pot (Real.rpow_nonneg hσ0.le ρ))

/-! ### Shifted-functional accuracy estimate (`J̃_{λ, γ}` on `B_0(2 M)`) -/

/-- Uniform accuracy estimate for the shifted-functional minimizer
`W_{\min} = shiftedTikhonovMinimizer` on `zeroClosedBall (2 M)` with noise threshold
`accuracyExpThreshold` depending only on `(b, Ttilde, β, μ, M)`. -/
theorem shiftedMinimizer_accuracy_estimate {b Ttilde β μ M σ : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hT4 : 4 * b ≤ Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hμ0 : 0 < μ) (hμ : μ < 2 * β * b) (hM : 0 < M)
    (hσ : σ ∈ Ioo 0 (accuracyExpThreshold hb hT β μ M))
    {q₀ q₁ q₀s q₁s : edgeLp(Ttilde)} {F Fs Vs : rectH(b, Ttilde, 4)}
    (hF : F ∈ admBall hb hT M q₀ q₁) (hFs : Fs ∈ admBall hb hT M q₀s q₁s)
    (hVs : Vs ∈ admBall hb hT M q₀s q₁s)
    (hVs_pde : ∀ x ∈ rectOpens b Ttilde, nonlinearDiffOp hb hT Vs x = 0)
    (hdist : ‖F - Fs‖ < σ) :
    let hT_ge : 2 * b ≤ Ttilde := by linarith
    let lam := sigmaLam b β μ σ
    let γ := sigmaGamma b Ttilde β μ σ
    have hlam : strictConvexityThreshold hb hT (3 * M) β ≤ lam :=
      (strictConvexityThreshold_lt_sigmaLam_of_mem_Ioo hb hT hμ hσ).le
    have hγ : γ ∈ Ico (2 * Real.exp (-lam * β * Ttilde)) 1 :=
      sigmaGamma_mem_Ico hb hT hβ0
        ((strictConvexityThreshold_mono_radius hb hT hβ0 hβ (by linarith : M ≤ 3 * M)).trans hlam)
    let Wmin := shiftedTikhonovMinimizer hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ
      (admBall_subset_admClosedBall hb hT M q₀ q₁ hF)
    let Vrec := Wmin + F
    ‖WkpHilbert.restrictCLM (triangleOpens_le_rectOpens hβ0 hβ hμ0 hT_ge) 1
        (shCast(1, 4) (Vrec - Vs))‖ ≤
      accuracyConst hb hT β μ M * σ ^ accuracyExponent b Ttilde β μ ∧
    ‖restrictEdgeLpCLM (c := 2 * β * b - μ) (b := b) (by nlinarith)
        (recoveredPotential hb hT Vrec - recoveredPotential hb hT Vs)‖ ≤
      accuracyConst hb hT β μ M * σ ^ accuracyExponent b Ttilde β μ := by
  intro hT_ge lam γ hlam hγ Wmin Vrec
  have hσ1 : σ < 1 :=
    hσ.2.trans_le ((accuracyExpThreshold_le_half hb hT β μ M).trans (by norm_num))
  have hF_cl := admBall_subset_admClosedBall hb hT M q₀ q₁ hF
  have hFs_cl := admBall_subset_admClosedBall hb hT M q₀s q₁s hFs
  have hVs_cl := admBall_subset_admClosedBall hb hT M q₀s q₁s hVs
  have hWmin_mem := shiftedTikhonovMinimizer_mem hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hF_cl
  have hWs_mem : Vs - Fs ∈ zeroClosedBall hb hT (2 * M) :=
    sub_mem_zeroClosedBall_of_mem_admClosedBall hb hT hFs_cl hVs_cl
  have hVrec_mem : Vrec ∈ admClosedBall hb hT (3 * M) q₀ q₁ :=
    add_mem_admClosedBall_of_mem_zeroClosedBall hb hT hWmin_mem hF_cl
  have hVtilde_mem : (Vs - Fs) + F ∈ admClosedBall hb hT (3 * M) q₀ q₁ :=
    add_mem_admClosedBall_of_mem_zeroClosedBall hb hT hWs_mem hF_cl
  have hdiff_eq : (Vs - Fs + F) - Vrec = (Vs - Fs) - Wmin := by dsimp only [Vrec]; module
  have hvar : 0 ≤ tikhonovFDeriv hb hT β lam γ Vrec ((Vs - Fs + F) - Vrec) := by
    rw [hdiff_eq]
    exact shiftedTikhonovMinimizer_variational_ineq hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hF_cl
      hWs_mem
  have hVs_norm : ‖Vs‖ ≤ 3 * M := by
    linarith [((mem_admBall_iff hb hT M q₀s q₁s).1 hVs).2.2.2]
  have hVtilde_dist : ‖((Vs - Fs) + F) - Vs‖ ≤ σ := by
    rw [show ((Vs - Fs) + F) - Vs = F - Fs by module]; exact hdist.le
  exact sigma_accuracyCoreEstimate hb hT hT_ge hT4 hβ0 hβ hμ0 hμ (by positivity : 0 < 3 * M)
    hσ.1 hσ1 hlam hVrec_mem hVtilde_mem hvar hVs_norm hVs_pde hVtilde_dist

/-! ### Theorem 4.4 (``): accuracy estimate for `tikhonovMinimizer` -/

/-- Explicit Theorem 4.4 (``): `O(σ ^ ρ)` Hölder accuracy estimates `\eqref{3.26}`
and `\eqref{3.27}` for `tikhonovMinimizer` with explicit constant `accuracyConst hb hT β μ M` and
exponent `accuracyExponent b Ttilde β μ`. -/
theorem tikhonovMinimizer_accuracy_estimate_explicit {b Ttilde β μ M σ : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hT4 : 4 * b ≤ Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hμ0 : 0 < μ) (hμ : μ < 2 * β * b) (hM : 0 < M)
    {q₀ q₁ q₀s q₁s : edgeLp(Ttilde)} {F Fs Vs : rectH(b, Ttilde, 4)}
    (hF : F ∈ admBall hb hT M q₀ q₁) (hFs : Fs ∈ admBall hb hT M q₀s q₁s)
    (hVs : Vs ∈ admBall hb hT M q₀s q₁s)
    (hVs_pde : ∀ x ∈ rectOpens b Ttilde, nonlinearDiffOp hb hT Vs x = 0)
    (hσ : σ ∈ Ioo 0 (min (accuracyExpThreshold hb hT β μ M) (M - ‖Vs‖)))
    (hdist : ‖F - Fs‖ < σ) :
    let hT_ge : 2 * b ≤ Ttilde := by linarith
    let lam := sigmaLam b β μ σ
    let γ := sigmaGamma b Ttilde β μ σ
    have hlam₂ : strictConvexityThreshold hb hT (3 * M) β < lam :=
      strictConvexityThreshold_lt_sigmaLam_of_mem_Ioo hb hT hμ
        ⟨hσ.1, hσ.2.trans_le (min_le_left _ _)⟩
    have hlam : strictConvexityThreshold hb hT M β ≤ lam :=
      ((strictConvexityThreshold_mono_radius hb hT hβ0 hβ (by linarith : M ≤ 3 * M)).trans
        hlam₂.le)
    have hγ : γ ∈ Ico (2 * Real.exp (-lam * β * Ttilde)) 1 :=
      sigmaGamma_mem_Ico hb hT hβ0 hlam
    have hne : (admClosedBall hb hT M q₀ q₁).Nonempty :=
      ⟨F, admBall_subset_admClosedBall hb hT M q₀ q₁ hF⟩
    let Vmin := tikhonovMinimizer hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hne
    ‖WkpHilbert.restrictCLM (triangleOpens_le_rectOpens hβ0 hβ hμ0 hT_ge) 1
        (shCast(1, 4) (Vmin - Vs))‖ ≤
      accuracyConst hb hT β μ M * σ ^ accuracyExponent b Ttilde β μ ∧
    ‖restrictEdgeLpCLM (c := 2 * β * b - μ) (b := b) (by nlinarith)
        (recoveredPotential hb hT Vmin - recoveredPotential hb hT Vs)‖ ≤
      accuracyConst hb hT β μ M * σ ^ accuracyExponent b Ttilde β μ := by
  intro hT_ge lam γ hlam₂ hlam hγ hne Vmin
  have hσ_exp : σ ∈ Ioo 0 (accuracyExpThreshold hb hT β μ M) :=
    ⟨hσ.1, hσ.2.trans_le (min_le_left _ _)⟩
  have hσ1 : σ < 1 :=
    hσ_exp.2.trans_le ((accuracyExpThreshold_le_half hb hT β μ M).trans (by norm_num))
  have hσ_gap : σ < M - ‖Vs‖ := hσ.2.trans_le (min_le_right _ _)
  have hF_cl := admBall_subset_admClosedBall hb hT M q₀ q₁ hF
  have hFs_cl := admBall_subset_admClosedBall hb hT M q₀s q₁s hFs
  have hVs_cl := admBall_subset_admClosedBall hb hT M q₀s q₁s hVs
  let Vtilde := Vs + (F - Fs)
  have hVtilde_norm : ‖Vtilde‖ < M := (norm_add_le Vs (F - Fs)).trans_lt (by linarith)
  have hdiff_h04 : Vs - Fs ∈ h04Submodule hb hT :=
    sub_mem_h04Submodule_of_mem_admClosedBall hb hT hFs_cl hVs_cl
  have hVtilde_eq : Vtilde = F + (Vs - Fs) := by dsimp only [Vtilde]; module
  have hVtilde_ball : Vtilde ∈ admBall hb hT M q₀ q₁ := by
    rw [hVtilde_eq]
    exact add_mem_admBall_of_mem_h04Submodule hb hT hF_cl hdiff_h04 (hVtilde_eq ▸ hVtilde_norm)
  have hVtilde_mem := admBall_subset_admClosedBall hb hT M q₀ q₁ hVtilde_ball
  have hVmin_mem := tikhonovMinimizer_mem hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hne
  have hvar := tikhonovMinimizer_variational_ineq hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hne
    hVtilde_mem
  have hVtilde_dist : ‖Vtilde - Vs‖ ≤ σ := by
    rw [show Vtilde - Vs = F - Fs by dsimp only [Vtilde]; module]; exact hdist.le
  have hVs_norm_le : ‖Vs‖ ≤ M := (((mem_admBall_iff hb hT M q₀s q₁s).1 hVs).2.2.2).le
  have hcore := sigma_accuracyCoreEstimate hb hT hT_ge hT4 hβ0 hβ hμ0 hμ hM hσ.1 hσ1 hlam
    hVmin_mem hVtilde_mem hvar hVs_norm_le hVs_pde hVtilde_dist
  have hK_mono : accuracyConstOfRadius hb hT β μ M ≤ accuracyConst hb hT β μ M := by
    rw [accuracyConst_eq_ofRadius]
    exact accuracyConstOfRadius_mono hb hT hβ0 hβ hμ hM.le (by linarith)
  have hrpow_nn : 0 ≤ σ ^ accuracyExponent b Ttilde β μ :=
    Real.rpow_nonneg hσ.1.le _
  exact ⟨hcore.1.trans (mul_le_mul_of_nonneg_right hK_mono hrpow_nn),
    hcore.2.trans (mul_le_mul_of_nonneg_right hK_mono hrpow_nn)⟩

/-- **Theorem 4.4 (``, Accuracy estimate of the minimizer)**: existence of a
uniform accuracy constant `K(b, Ttilde, β, μ, M) > 0` and sufficiently small noise threshold
`σ₀ ∈ (0, 1)` with `λ(σ₀) ≥ λ₁(R, 3 M, β)` yielding `\eqref{3.26}` and `\eqref{3.27}` for
`V_{\min, \lambda, \gamma}` and `p_{\min, \lambda, \gamma}` on `R_{β, μ, b}` and
`(0, 2 β b - μ)`. -/
theorem tikhonovMinimizer_accuracy_estimate {b Ttilde β μ M : ℝ}
    (hb : 0 < b) (hT4 : 4 * b ≤ Ttilde) (hβ0 : 0 < β) (hβ : β < 1 / 2)
    (hμ0 : 0 < μ) (hμ : μ < 2 * β * b) (hM : 0 < M) :
    let hT : 0 < Ttilde := by linarith
    let hT_ge : 2 * b ≤ Ttilde := by linarith
    ∃ K > (0 : ℝ), ∀ {q₀s q₁s : edgeLp(Ttilde)} {Vs : rectH(b, Ttilde, 4)},
      Vs ∈ admBall hb hT M q₀s q₁s →
      (∀ x ∈ rectOpens b Ttilde, nonlinearDiffOp hb hT Vs x = 0) →
      ∃ σ₀ ∈ Ioo (0 : ℝ) 1,
        strictConvexityThreshold hb hT (3 * M) β ≤ sigmaLam b β μ σ₀ ∧
        ∀ ⦃σ : ℝ⦄, σ ∈ Ioo 0 σ₀ →
          ∀ {q₀ q₁ : edgeLp(Ttilde)} {F Fs : rectH(b, Ttilde, 4)},
            F ∈ admBall hb hT M q₀ q₁ →
            Fs ∈ admBall hb hT M q₀s q₁s →
            ‖F - Fs‖ < σ →
            let lam := sigmaLam b β μ σ
            let γ := sigmaGamma b Ttilde β μ σ
            strictConvexityThreshold hb hT (3 * M) β < lam ∧
            ∃ (hlam : strictConvexityThreshold hb hT M β ≤ lam)
              (hγ : γ ∈ Ico (2 * Real.exp (-lam * β * Ttilde)) 1)
              (hne : (admClosedBall hb hT M q₀ q₁).Nonempty),
              let Vmin := tikhonovMinimizer hb hT hT_ge hβ0 hβ hμ0 hμ hM hlam hγ hne
              ‖WkpHilbert.restrictCLM (triangleOpens_le_rectOpens hβ0 hβ hμ0 hT_ge) 1
                  (shCast(1, 4) (Vmin - Vs))‖ ≤
                K * σ ^ accuracyExponent b Ttilde β μ ∧
              ‖restrictEdgeLpCLM (c := 2 * β * b - μ) (b := b) (by nlinarith)
                  (recoveredPotential hb hT Vmin - recoveredPotential hb hT Vs)‖ ≤
                K * σ ^ accuracyExponent b Ttilde β μ := by
  intro hT hT_ge
  refine ⟨accuracyConst hb hT β μ M, accuracyConst_pos hb hT β μ M,
    fun {q₀s q₁s Vs} hVs hVs_pde ↦ ?_⟩
  let σ₀ := min (accuracyExpThreshold hb hT β μ M) (M - ‖Vs‖)
  have hσ₀_pos : 0 < σ₀ := lt_min (accuracyExpThreshold_pos hb hT β μ M)
    (sub_pos.2 (((mem_admBall_iff hb hT M q₀s q₁s).1 hVs).2.2.2))
  have hσ₀_lt1 : σ₀ < 1 :=
    (min_le_left _ _).trans_lt ((accuracyExpThreshold_le_half hb hT β μ M).trans_lt (by norm_num))
  have hlam_σ₀ : strictConvexityThreshold hb hT (3 * M) β ≤ sigmaLam b β μ σ₀ :=
    le_sigmaLam_of_le hσ₀_pos hμ
      ((min_le_left _ _).trans (min_le_right _ _))
  refine ⟨σ₀, ⟨hσ₀_pos, hσ₀_lt1⟩, hlam_σ₀, fun σ hσ {q₀ q₁ F Fs} hF hFs hdist ↦ ?_⟩
  have hlam₂ : strictConvexityThreshold hb hT (3 * M) β < sigmaLam b β μ σ :=
    strictConvexityThreshold_lt_sigmaLam_of_mem_Ioo hb hT hμ
      ⟨hσ.1, hσ.2.trans_le (min_le_left _ _)⟩
  have hlam : strictConvexityThreshold hb hT M β ≤ sigmaLam b β μ σ :=
    ((strictConvexityThreshold_mono_radius hb hT hβ0 hβ (by linarith : M ≤ 3 * M)).trans
      hlam₂.le)
  have hγ : sigmaGamma b Ttilde β μ σ ∈
      Ico (2 * Real.exp (-sigmaLam b β μ σ * β * Ttilde)) 1 :=
    sigmaGamma_mem_Ico hb hT hβ0 hlam
  have hne : (admClosedBall hb hT M q₀ q₁).Nonempty :=
    ⟨F, admBall_subset_admClosedBall hb hT M q₀ q₁ hF⟩
  exact ⟨hlam₂, hlam, hγ, hne, tikhonovMinimizer_accuracy_estimate_explicit hb hT hT4 hβ0 hβ hμ0
    hμ hM hF hFs hVs hVs_pde hσ hdist⟩

end Papers.arxiv_2103_10431

