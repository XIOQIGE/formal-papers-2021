module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arunava Naha, André Teixeira,
   Anders Ahlén, Subhrakanti Dey, "Quickest Detection of Deception Attacks in Networked
   Control Systems with Physical Watermarking", arXiv:2101.01466 (v1),
   https://arxiv.org/abs/2101.01466. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01466.SylvesterSeries
public import Papers.arxiv_2101_01466.WatermarkedFilter

/-!
# MIMO Watermarking Detection Definitions, Stationary Covariances, and KLD Functionals

Shared definitions and algebraic API lemmas for the multiple-input multiple-output (MIMO) sequential
attack detection theory of `arXiv:2101.01466v1` (Subsection IV-A), consumed across the MIMO CUSUM,
stationary moment, Kullback–Leibler divergence, MISO specialization, and benchmark modules.

## Main declarations

- **Conditional & Joint Innovation Parameters**:
  `Papers.«arxiv-2101.01466».optCusumCondMean`, `Papers.«arxiv-2101.01466».normalJointCov`,
  `Papers.«arxiv-2101.01466».attackJointCov`.
- **Post-Attack Stationary Cross-Covariance & Lyapunov Covariances**:
  `Papers.«arxiv-2101.01466».attackStateObsZeroCov`,
  `Papers.«arxiv-2101.01466».attackStateObsCrossCov`,
  `Papers.«arxiv-2101.01466».paperAttackStateObsCrossCov`,
  `Papers.«arxiv-2101.01466».attackStateCovZ`, `Papers.«arxiv-2101.01466».paperAttackStateCovZ`,
  `Papers.«arxiv-2101.01466».attackStateCovE`, `Papers.«arxiv-2101.01466».attackInnovCov`,
  `Papers.«arxiv-2101.01466».paperAttackInnovCov`.
- **Closed-Form Kullback–Leibler Divergence Functionals**:
  `Papers.«arxiv-2101.01466».optCusumExpectedKLD`, `Papers.«arxiv-2101.01466».suboptCusumKLD`.

## Source correspondence

Compiled source `physical_watermarking_vector_case.tex`:
- `\label{th:opt_cusum}`, `\label{eqn:f_mean_attack_dept}`: `optCusumCondMean`.
- `\label{cor:subopt_cusum}`, `\label{eqn:sgima_sq_gamma_e}`,
  `\label{eqn:sgima_sq_gamma_e_attack}`: `normalJointCov`, `attackJointCov`.
- `\label{lemma:sigma_gammas}`, `\label{eqn:sigma_gamma_attack}`–`\label{eqn:ExFxF_th1p2}`:
  `attackStateObsZeroCov`, `attackStateObsCrossCov`, `paperAttackStateObsCrossCov`,
  `attackStateCovZ`, `paperAttackStateCovZ`, `attackStateCovE`, `attackInnovCov`,
  `paperAttackInnovCov`.
- `\label{th:th_kld}`, `\label{eqn:opt_kld}`, `\label{eqn:subopt_kld}`:
  `optCusumExpectedKLD`, `suboptCusumKLD`.

## Formalization notes

- In `\label{lemma:sigma_gammas}` (`\label{eqn:Exz1_original}`) and Appendix C
  (`\label{eqn:Ezz_k0}`), the derivation equates $\mathbb{E}[z_{k-k_0} z_k^\top]$ with
  $\mathbb{E}[z_k z_{k-k_0}^\top] = A_a^{k_0} E_{zz}(0)$, whereas
  $\mathbb{E}[z_{k-k_0} z_k^\top] = E_{zz}(0) (A_a^\top)^{k_0}$. Both the repaired cross-covariance
  `attackStateObsCrossCov` (and induced `attackStateCovZ`, `attackInnovCov`) and the paper's series
  `paperAttackStateObsCrossCov` (and induced `paperAttackStateCovZ`, `paperAttackInnovCov`) are
  defined here; they coincide whenever $A_a E_{zz}(0) = E_{zz}(0) A_a^\top$, and their divergence on
  asymmetric MIMO attacks is proved in `MimoMoments.lean`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix

namespace Papers.arxiv_2101_01466

section CondAndJointParams
variable {nx np nm : Type*}

/-- Dependent innovation mean vector $\mu_{\widetilde{\gamma}_{k+1} \mid \text{past}}$ from
`\label{eqn:f_mean_attack_dept}`: uses `(y k, xhat k)` before the attack (`k + 1 < ν`) and
`(z k, xhatF k)` from the attack onset onward (`ν ≤ k + 1`), where `k` indexes the 0-based
innovation `kalmanInnovSeq ... k` (corresponding to time instant `k + 1`). -/
def optCusumCondMean [Fintype nx] [Fintype np] [Fintype nm]
    (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ) (L : Matrix np nx ℝ)
    (Aa : Matrix nm nm ℝ) (y z : ℕ → nm → ℝ) (xhat xhatF : ℕ → nx → ℝ)
    (e : ℕ → np → ℝ) (ν k : ℕ) : nm → ℝ :=
  if k + 1 < ν then
    Aa *ᵥ y k - (C * (A + B * L)) *ᵥ xhat k - (C * B) *ᵥ e k
  else
    Aa *ᵥ z k - (C * (A + B * L)) *ᵥ xhatF k - (C * B) *ᵥ e k

/-- Definitional unfolding of `optCusumCondMean`. -/
theorem optCusumCondMean_def [Fintype nx] [Fintype np] [Fintype nm]
    (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ) (L : Matrix np nx ℝ)
    (Aa : Matrix nm nm ℝ) (y z : ℕ → nm → ℝ) (xhat xhatF : ℕ → nx → ℝ)
    (e : ℕ → np → ℝ) (ν k : ℕ) :
    optCusumCondMean A B C L Aa y z xhat xhatF e ν k =
      if k + 1 < ν then
        Aa *ᵥ y k - (C * (A + B * L)) *ᵥ xhat k - (C * B) *ᵥ e k
      else
        Aa *ᵥ z k - (C * (A + B * L)) *ᵥ xhatF k - (C * B) *ᵥ e k := by rfl

@[simp, grind =]
lemma optCusumCondMean_of_lt [Fintype nx] [Fintype np] [Fintype nm]
    (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ) (L : Matrix np nx ℝ)
    (Aa : Matrix nm nm ℝ) (y z : ℕ → nm → ℝ) (xhat xhatF : ℕ → nx → ℝ)
    (e : ℕ → np → ℝ) {ν k : ℕ} (hk : k + 1 < ν) :
    optCusumCondMean A B C L Aa y z xhat xhatF e ν k =
      Aa *ᵥ y k - (C * (A + B * L)) *ᵥ xhat k - (C * B) *ᵥ e k := by
  simp [optCusumCondMean, hk]

@[simp, grind =]
lemma optCusumCondMean_of_le [Fintype nx] [Fintype np] [Fintype nm]
    (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ) (L : Matrix np nx ℝ)
    (Aa : Matrix nm nm ℝ) (y z : ℕ → nm → ℝ) (xhat xhatF : ℕ → nx → ℝ)
    (e : ℕ → np → ℝ) {ν k : ℕ} (hk : ν ≤ k + 1) :
    optCusumCondMean A B C L Aa y z xhat xhatF e ν k =
      Aa *ᵥ z k - (C * (A + B * L)) *ᵥ xhatF k - (C * B) *ᵥ e k := by
  simp [optCusumCondMean, Nat.not_lt.mpr hk]

/-- Pre-attack joint covariance matrix $\Sigma_{\gamma_e} = \mathrm{diag}(\Sigma_\gamma, \Sigma_e)$
of $(\gamma_k, e_{k-1})$ in `\label{eqn:sgima_sq_gamma_e}`. -/
def normalJointCov (Sγ : Matrix nm nm ℝ) (Se : Matrix np np ℝ) : Matrix (nm ⊕ np) (nm ⊕ np) ℝ :=
  Matrix.fromBlocks Sγ 0 0 Se

/-- Definitional unfolding of `normalJointCov`. -/
theorem normalJointCov_def (Sγ : Matrix nm nm ℝ) (Se : Matrix np np ℝ) :
    normalJointCov Sγ Se = Matrix.fromBlocks Sγ 0 0 Se := by rfl

/-- Post-attack joint covariance matrix $\Sigma_{\widetilde{\gamma}_e}$ of
$(\widetilde{\gamma}_k, e_{k-1})$ with off-diagonal cross-covariance $-C B \Sigma_e$ and
$-\Sigma_e B^\top C^\top$ in `\label{eqn:sgima_sq_gamma_e_attack}`. -/
def attackJointCov [Fintype nx] [Fintype np]
    (C : Matrix nm nx ℝ) (B : Matrix nx np ℝ)
    (Sγ_tilde : Matrix nm nm ℝ) (Se : Matrix np np ℝ) : Matrix (nm ⊕ np) (nm ⊕ np) ℝ :=
  Matrix.fromBlocks Sγ_tilde (-(C * B * Se)) (-(Se * Bᵀ * Cᵀ)) Se

/-- Definitional unfolding of `attackJointCov`. -/
theorem attackJointCov_def [Fintype nx] [Fintype np]
    (C : Matrix nm nx ℝ) (B : Matrix nx np ℝ)
    (Sγ_tilde : Matrix nm nm ℝ) (Se : Matrix np np ℝ) :
    attackJointCov C B Sγ_tilde Se =
      Matrix.fromBlocks Sγ_tilde (-(C * B * Se)) (-(Se * Bᵀ * Cᵀ)) Se := by rfl

end CondAndJointParams

section StationaryWatermarkStateCov
variable {nx np nm : Type*} [Fintype nx] [DecidableEq nx] [Fintype np] [Fintype nm]

/-- Stationary watermark-driven filtered-state covariance component $\Sigma_{x^F e}$ solving
`\label{eqn:ExFxF_th1p2}`. -/
noncomputable def attackStateCovE
    (calA : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ)
    (K : Matrix nx nm ℝ) (Se : Matrix np np ℝ) : Matrix nx nx ℝ :=
  Matrix.steinSeries calAᵀ ((1 - K * C) * B * Se * Bᵀ * (1 - K * C)ᵀ)

/-- Definitional unfolding of `attackStateCovE`. -/
theorem attackStateCovE_def
    (calA : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ)
    (K : Matrix nx nm ℝ) (Se : Matrix np np ℝ) :
    attackStateCovE calA B C K Se =
      Matrix.steinSeries calAᵀ ((1 - K * C) * B * Se * Bᵀ * (1 - K * C)ᵀ) := by rfl

end StationaryWatermarkStateCov

section StationaryAttackCovariances
variable {nx np nm : Type*} [Fintype nx] [DecidableEq nx] [Fintype np] [Fintype nm] [DecidableEq nm]

/-- Same-epoch stationary cross-covariance $E_{xz}(0) = \mathbb{E}[\hat{x}^F_{k|k} z_k^\top] =
\sum_{i=0}^\infty \mathcal{A}^i K E_{zz}(0) (A_a^\top)^i$. -/
noncomputable def attackStateObsZeroCov
    (calA : Matrix nx nx ℝ) (K : Matrix nx nm ℝ) (Aa Ezz0 : Matrix nm nm ℝ) : Matrix nx nm ℝ :=
  Matrix.rectSteinSeries calA Aaᵀ (K * Ezz0)

/-- Definitional unfolding of `attackStateObsZeroCov`. -/
theorem attackStateObsZeroCov_def
    (calA : Matrix nx nx ℝ) (K : Matrix nx nm ℝ) (Aa Ezz0 : Matrix nm nm ℝ) :
    attackStateObsZeroCov calA K Aa Ezz0 = Matrix.rectSteinSeries calA Aaᵀ (K * Ezz0) := by rfl

/-- Repaired lag-one stationary cross-covariance
$E_{xz}(-1) = \mathbb{E}[\hat{x}^F_{k-1|k-1} z_k^\top] =
\sum_{i=0}^\infty \mathcal{A}^i K E_{zz}(0) (A_a^\top)^{i+1}$. -/
noncomputable def attackStateObsCrossCov
    (calA : Matrix nx nx ℝ) (K : Matrix nx nm ℝ) (Aa Ezz0 : Matrix nm nm ℝ) : Matrix nx nm ℝ :=
  ∑' i : ℕ, (calA ^ i) * K * Ezz0 * (Aaᵀ ^ (i + 1))

/-- Definitional unfolding of `attackStateObsCrossCov`. -/
theorem attackStateObsCrossCov_def
    (calA : Matrix nx nx ℝ) (K : Matrix nx nm ℝ) (Aa Ezz0 : Matrix nm nm ℝ) :
    attackStateObsCrossCov calA K Aa Ezz0 =
      ∑' i : ℕ, (calA ^ i) * K * Ezz0 * (Aaᵀ ^ (i + 1)) := by rfl

/-- Literally printed lag-one cross-covariance series
$\sum_{i=0}^\infty \mathcal{A}^i K A_a^{i+1} E_{zz}(0)$ with un-transposed `Aa ^ (i + 1)`
preceding `Ezz0` (agrees with `attackStateObsCrossCov` whenever
$A_a E_{zz}(0) = E_{zz}(0) A_a^\top$). -/
noncomputable def paperAttackStateObsCrossCov
    (calA : Matrix nx nx ℝ) (K : Matrix nx nm ℝ) (Aa Ezz0 : Matrix nm nm ℝ) : Matrix nx nm ℝ :=
  ∑' i : ℕ, (calA ^ i) * K * (Aa ^ (i + 1)) * Ezz0

/-- Definitional unfolding of `paperAttackStateObsCrossCov`. -/
theorem paperAttackStateObsCrossCov_def
    (calA : Matrix nx nx ℝ) (K : Matrix nx nm ℝ) (Aa Ezz0 : Matrix nm nm ℝ) :
    paperAttackStateObsCrossCov calA K Aa Ezz0 =
      ∑' i : ℕ, (calA ^ i) * K * (Aa ^ (i + 1)) * Ezz0 := by rfl

/-- Stationary fake-observation-driven filtered-state covariance component $\Sigma_{x^F z}$ solving
`\label{eqn:ExFxF_th1p1}` with the true cross-covariance `Exz = attackStateObsCrossCov`. -/
noncomputable def attackStateCovZ
    (calA : Matrix nx nx ℝ) (K : Matrix nx nm ℝ) (Aa Ezz0 : Matrix nm nm ℝ) : Matrix nx nx ℝ :=
  let Exz := attackStateObsCrossCov calA K Aa Ezz0
  Matrix.steinSeries calAᵀ (K * Ezz0 * Kᵀ + calA * Exz * Kᵀ + (calA * Exz * Kᵀ)ᵀ)

/-- Definitional unfolding of `attackStateCovZ`. -/
theorem attackStateCovZ_def
    (calA : Matrix nx nx ℝ) (K : Matrix nx nm ℝ) (Aa Ezz0 : Matrix nm nm ℝ) :
    attackStateCovZ calA K Aa Ezz0 =
      let Exz := attackStateObsCrossCov calA K Aa Ezz0
      Matrix.steinSeries calAᵀ (K * Ezz0 * Kᵀ + calA * Exz * Kᵀ + (calA * Exz * Kᵀ)ᵀ) := by rfl

/-- Counterpart of `attackStateCovZ` evaluated on `paperAttackStateObsCrossCov`. -/
noncomputable def paperAttackStateCovZ
    (calA : Matrix nx nx ℝ) (K : Matrix nx nm ℝ) (Aa Ezz0 : Matrix nm nm ℝ) : Matrix nx nx ℝ :=
  let Exz := paperAttackStateObsCrossCov calA K Aa Ezz0
  Matrix.steinSeries calAᵀ (K * Ezz0 * Kᵀ + calA * Exz * Kᵀ + (calA * Exz * Kᵀ)ᵀ)

/-- Definitional unfolding of `paperAttackStateCovZ`. -/
theorem paperAttackStateCovZ_def
    (calA : Matrix nx nx ℝ) (K : Matrix nx nm ℝ) (Aa Ezz0 : Matrix nm nm ℝ) :
    paperAttackStateCovZ calA K Aa Ezz0 =
      let Exz := paperAttackStateObsCrossCov calA K Aa Ezz0
      Matrix.steinSeries calAᵀ (K * Ezz0 * Kᵀ + calA * Exz * Kᵀ + (calA * Exz * Kᵀ)ᵀ) := by rfl

/-- Stationary post-attack innovation covariance matrix $\Sigma_{\widetilde{\gamma}}$
computed using the repaired lag-one cross-covariance `attackStateObsCrossCov`. -/
noncomputable def attackInnovCov
    (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ)
    (K : Matrix nx nm ℝ) (L : Matrix np nx ℝ)
    (Aa Ezz0 : Matrix nm nm ℝ) (Se : Matrix np np ℝ) : Matrix nm nm ℝ :=
  let calA := attackFilterMatrix A B C K L
  let Exz := attackStateObsCrossCov calA K Aa Ezz0
  let Sxz := attackStateCovZ calA K Aa Ezz0
  let Sxe := attackStateCovE calA B C K Se
  let F := C * (A + B * L)
  Ezz0 - F * Exz - (F * Exz)ᵀ + C * B * Se * Bᵀ * Cᵀ + F * Sxz * Fᵀ + F * Sxe * Fᵀ

/-- Definitional unfolding of `attackInnovCov`. -/
theorem attackInnovCov_def
    (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ)
    (K : Matrix nx nm ℝ) (L : Matrix np nx ℝ)
    (Aa Ezz0 : Matrix nm nm ℝ) (Se : Matrix np np ℝ) :
    attackInnovCov A B C K L Aa Ezz0 Se =
      let calA := attackFilterMatrix A B C K L
      let Exz := attackStateObsCrossCov calA K Aa Ezz0
      let Sxz := attackStateCovZ calA K Aa Ezz0
      let Sxe := attackStateCovE calA B C K Se
      let F := C * (A + B * L)
      Ezz0 - F * Exz - (F * Exz)ᵀ + C * B * Se * Bᵀ * Cᵀ + F * Sxz * Fᵀ + F * Sxe * Fᵀ := by rfl

/-- Literal expression of `\label{eqn:sigma_gamma_attack}` evaluated with
`paperAttackStateObsCrossCov` (`\label{eqn:Exz1_original}`). -/
noncomputable def paperAttackInnovCov
    (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ)
    (K : Matrix nx nm ℝ) (L : Matrix np nx ℝ)
    (Aa Ezz0 : Matrix nm nm ℝ) (Se : Matrix np np ℝ) : Matrix nm nm ℝ :=
  let calA := attackFilterMatrix A B C K L
  let Exz := paperAttackStateObsCrossCov calA K Aa Ezz0
  let Sxz := paperAttackStateCovZ calA K Aa Ezz0
  let Sxe := attackStateCovE calA B C K Se
  let F := C * (A + B * L)
  Ezz0 - F * Exz - (F * Exz)ᵀ + C * B * Se * Bᵀ * Cᵀ + F * Sxz * Fᵀ + F * Sxe * Fᵀ

/-- Definitional unfolding of `paperAttackInnovCov`. -/
theorem paperAttackInnovCov_def
    (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ)
    (K : Matrix nx nm ℝ) (L : Matrix np nx ℝ)
    (Aa Ezz0 : Matrix nm nm ℝ) (Se : Matrix np np ℝ) :
    paperAttackInnovCov A B C K L Aa Ezz0 Se =
      let calA := attackFilterMatrix A B C K L
      let Exz := paperAttackStateObsCrossCov calA K Aa Ezz0
      let Sxz := paperAttackStateCovZ calA K Aa Ezz0
      let Sxe := attackStateCovE calA B C K Se
      let F := C * (A + B * L)
      Ezz0 - F * Exz - (F * Exz)ᵀ + C * B * Se * Bᵀ * Cᵀ + F * Sxz * Fᵀ + F * Sxe * Fᵀ := by rfl

end StationaryAttackCovariances

section KldFunctionals
variable {nx np nm : Type*} [Fintype nm] [DecidableEq nm]

/-- Closed-form expected Kullback–Leibler divergence
$\frac{1}{2}\{\mathrm{tr}(\Sigma_\gamma^{-1} \Sigma_{\widetilde{\gamma}}) - m -
\log(|\mathbf{Q}_a| / |\Sigma_\gamma|)\}$ under the optimal CUSUM test (`\label{eqn:opt_kld}`). -/
noncomputable def optCusumExpectedKLD (Sγ Sγ_tilde Qa : Matrix nm nm ℝ) : ℝ :=
  2⁻¹ * ((Sγ⁻¹ * Sγ_tilde).trace - (Fintype.card nm : ℝ) - Real.log (Qa.det / Sγ.det))

/-- Definitional unfolding of `optCusumExpectedKLD`. -/
theorem optCusumExpectedKLD_def (Sγ Sγ_tilde Qa : Matrix nm nm ℝ) :
    optCusumExpectedKLD Sγ Sγ_tilde Qa =
      2⁻¹ * ((Sγ⁻¹ * Sγ_tilde).trace - (Fintype.card nm : ℝ) - Real.log (Qa.det / Sγ.det)) := by rfl

/-- Closed-form Kullback–Leibler divergence
$\frac{1}{2}\{\mathrm{tr}(\Sigma_\gamma^{-1} \Sigma_{\widetilde{\gamma}}) - m -
\log(|\Sigma_{\widetilde{\gamma}} - C B \Sigma_e B^\top C^\top| / |\Sigma_\gamma|)\}$ under the
sub-optimal CUSUM test (`\label{eqn:subopt_kld}`). -/
noncomputable def suboptCusumKLD [Fintype nx] [Fintype np]
    (C : Matrix nm nx ℝ) (B : Matrix nx np ℝ)
    (Sγ Sγ_tilde : Matrix nm nm ℝ) (Se : Matrix np np ℝ) : ℝ :=
  2⁻¹ * ((Sγ⁻¹ * Sγ_tilde).trace - (Fintype.card nm : ℝ) -
    Real.log ((Sγ_tilde - C * B * Se * Bᵀ * Cᵀ).det / Sγ.det))

/-- Definitional unfolding of `suboptCusumKLD`. -/
theorem suboptCusumKLD_def [Fintype nx] [Fintype np]
    (C : Matrix nm nx ℝ) (B : Matrix nx np ℝ)
    (Sγ Sγ_tilde : Matrix nm nm ℝ) (Se : Matrix np np ℝ) :
    suboptCusumKLD C B Sγ Sγ_tilde Se =
      2⁻¹ * ((Sγ⁻¹ * Sγ_tilde).trace - (Fintype.card nm : ℝ) -
        Real.log ((Sγ_tilde - C * B * Se * Bᵀ * Cᵀ).det / Sγ.det)) := by rfl

end KldFunctionals

end Papers.arxiv_2101_01466
