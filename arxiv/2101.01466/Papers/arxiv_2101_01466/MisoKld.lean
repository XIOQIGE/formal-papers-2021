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

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2101_01466.LqgCost
public import Papers.arxiv_2101_01466.MimoDefs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# MISO Deception Attack Stationary Variance, Closed-Form KLD, and Attacker Power Convexity

Lean 4 formalization of the multiple-input single-output (`nm = Fin 1`) scalar AR(1) deception
attack model, unit discrete-time Lyapunov matrices $\Sigma^z_{x^F}$ and
$\Sigma^e_{x^F} = \mathcal{L}_e$, scalar attack gain $M_z \ge 1 - \rho^2 > 0$, watermark
information-gain matrices $M_{ev}$ and $M_e = H_{\mathrm{KLD}}$, closed-form optimal and
sub-optimal CUSUM Kullback–Leibler divergences, and strict convexity and stealthy attacker
variance characterization in $\sigma_z^2$ from `arXiv:2101.01466v1` (Subsection IV-B and
Appendix F), proved under standard Lean axioms.

## Main declarations

- **Scalar AR(1) MISO Attack Model**: `misoAa`, `misoQa`, `misoEzz0`, `isSchurStable_misoAa`,
  `attackObsCov_misoAa`, `pow_misoAa_mul_attackObsCov`.
- **Unit Lyapunov Matrices, Gains & Unconditional Positivity of $M_z$**: `misoStateCovZUnit`,
  `misoStateCovEUnit`, `misoStateCovZUnit_lyapunov`, `eq_misoStateCovZUnit_of_lyapunov`,
  `misoStateCovEUnit_lyapunov`, `eq_misoStateCovEUnit_of_lyapunov`, `misoAttackGainMz`,
  `one_sub_sq_le_misoAttackGainMz`, `misoAttackGainMz_pos`, `misoWatermarkCoreMev`,
  `misoWatermarkGainMe`, `posSemidef_misoWatermarkCoreMev`, `posSemidef_misoWatermarkGainMe`,
  `trace_misoWatermarkCoreMev_mul_nonneg`, `misoNormalInnovVar`, `misoAttackInnovVar`,
  `misoAttackInnovVar_sub_direct_eq`.
- **MISO Post-Attack Variance & Closed-Form CUSUM KLDs**: `attackStateObsCrossCov_miso`,
  `attackStateCovZ_miso`, `attackInnovCov_miso`, `paperAttackInnovCov_miso_eq`, `misoOptKld`,
  `misoSuboptKld`, `miso_optCusumExpectedKLD_eq`, `miso_suboptCusumKLD_eq`.
- **Strict Convexity & Stealthy Attacker Minimizers in $\sigma_z^2$**:
  `hasDerivAt_misoOptKld_sigmaZSq`, `hasDerivAt_deriv_misoOptKld_sigmaZSq`,
  `hasDerivAt_misoSuboptKld_sigmaZSq`, `hasDerivAt_deriv_misoSuboptKld_sigmaZSq`,
  `strictConvexOn_misoOptKld_sigmaZSq`, `strictConvexOn_misoSuboptKld_sigmaZSq`,
  `misoOptStealthyVar`, `misoOptKld_min_iff`, `misoSuboptStealthyVar`, `misoSuboptKld_min_iff`,
  `strictMonoOn_misoSuboptKld_sigmaZSq_of_le`.

## Source correspondence

Compiled source `physical_watermarking_vector_case.tex`:
- `\label{subsec:miso_system}`, `\label{eqn:attack_model_miso}`, `\label{eqn:fake_meas_params}`:
  `misoAa`, `misoQa`, `misoEzz0`, `isSchurStable_misoAa`, `attackObsCov_misoAa`,
  `pow_misoAa_mul_attackObsCov`.
- `\label{le:kld_miso}`, `\label{eqn:opt_kld_miso}`, `\label{eqn:subopt_kld_miso}`,
  `\label{eqn:sigma_sq_attack_th}`, `\label{eqn:M1}`, `\label{eqn:M2}`, `\label{eqn:Sigma_xz}`,
  `\label{eqn:Sigma_xe}`, `\label{apdx:kld_miso}`, `\label{eqn:Exz_miso_apn}`,
  `\label{eqn:sigma_gamma_sq_attack_apm_part1}`–`\label{eqn:Me_apn}`: `misoStateCovZUnit`,
  `misoStateCovEUnit`, `misoAttackGainMz`, `one_sub_sq_le_misoAttackGainMz`,
  `misoAttackGainMz_pos`, `misoWatermarkCoreMev`, `misoWatermarkGainMe`, `misoNormalInnovVar`,
  `misoAttackInnovVar`, `attackStateObsCrossCov_miso`, `attackStateCovZ_miso`,
  `attackInnovCov_miso`, `misoOptKld`, `misoSuboptKld`, `miso_optCusumExpectedKLD_eq`,
  `miso_suboptCusumKLD_eq`.
- Remark following `\label{le:kld_miso}`: `hasDerivAt_misoOptKld_sigmaZSq`,
  `hasDerivAt_deriv_misoOptKld_sigmaZSq`, `hasDerivAt_misoSuboptKld_sigmaZSq`,
  `hasDerivAt_deriv_misoSuboptKld_sigmaZSq`, `strictConvexOn_misoOptKld_sigmaZSq`,
  `strictConvexOn_misoSuboptKld_sigmaZSq`, `misoOptStealthyVar`, `misoOptKld_min_iff`,
  `misoSuboptStealthyVar`, `misoSuboptKld_min_iff`, `strictMonoOn_misoSuboptKld_sigmaZSq_of_le`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix

namespace Papers.arxiv_2101_01466

section PrivateHelpers

private lemma posSemidef_conj_transpose {n m : Type*} [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS.conjTranspose_mul_mul_same M

private lemma posSemidef_mul_transpose_self {n m : Type*} [Fintype m]
    (M : Matrix n m ℝ) : (M * Mᵀ).PosSemidef := by
  classical
  simpa using posSemidef_conj_transpose Mᵀ (Matrix.PosSemidef.one (n := m) (R := ℝ))

open scoped MatrixOrder in
private lemma trace_mul_nonneg_of_psd {n : Type*} [Fintype n]
    {H Se : Matrix n n ℝ} (hH : H.PosSemidef) (hSe : Se.PosSemidef) : 0 ≤ (H * Se).trace := by
  classical
  let S : Matrix n n ℝ := CFC.sqrt Se
  have hS_symm : S.IsSymm :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Se)).isHermitian.isSymm
  have hS_sq : S * S = Se := CFC.sqrt_mul_sqrt_self Se (Matrix.nonneg_iff_posSemidef.mpr hSe)
  have htr : (H * Se).trace = (Sᵀ * H * S).trace := by
    rw [← hS_sq, ← Matrix.mul_assoc, Matrix.trace_mul_comm, hS_symm.eq, Matrix.mul_assoc]
  rw [htr, Matrix.trace]
  exact Finset.sum_nonneg fun i _ ↦ (posSemidef_conj_transpose S hH).diag_nonneg

private lemma matrix_fin_one_eq_smul_one (M : Matrix (Fin 1) (Fin 1) ℝ) :
    M = (M 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp

private lemma transpose_fin_one (M : Matrix (Fin 1) (Fin 1) ℝ) : Mᵀ = M := by
  ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; rfl

private lemma trace_direct_watermark_fin_one {nx np : Type*} [Fintype nx] [Fintype np]
    (B : Matrix nx np ℝ) (C : Matrix (Fin 1) nx ℝ) (Se : Matrix np np ℝ) :
    ((Bᵀ * Cᵀ * C * B) * Se).trace = (C * B * Se * Bᵀ * Cᵀ) 0 0 := by
  have htr : (C * B * Se * Bᵀ * Cᵀ).trace = (C * B * Se * Bᵀ * Cᵀ) 0 0 := by simp [Matrix.trace]
  have h1 : (Bᵀ * Cᵀ * C * B) * Se = (C * B)ᵀ * ((C * B) * Se) := by
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  have h2 : C * B * Se * Bᵀ * Cᵀ = ((C * B) * Se) * (C * B)ᵀ := by
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [← htr, h1, h2, Matrix.trace_mul_comm]

end PrivateHelpers

/-! ### Scalar AR(1) Deception Attack Model for MISO Systems -/

section MisoAttackModel

/-- Scalar AR(1) deception transition matrix $A_a = \rho I_1$ on `Fin 1`. -/
def misoAa (ρ : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := ρ • 1

/-- Definitional unfolding of `misoAa`. -/
theorem misoAa_def (ρ : ℝ) : misoAa ρ = ρ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

@[simp, grind =] lemma misoAa_apply (ρ : ℝ) (i j : Fin 1) : misoAa ρ i j = ρ := by
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, misoAa_def]; simp

@[simp, grind =] lemma misoAa_transpose (ρ : ℝ) : (misoAa ρ)ᵀ = misoAa ρ :=
  transpose_fin_one (misoAa ρ)

/-- Scalar AR(1) deception innovation variance matrix $Q_a = (1 - \rho^2) \sigma_z^2 I_1$. -/
def misoQa (ρ σz_sq : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := ((1 - ρ ^ 2) * σz_sq) • 1

/-- Definitional unfolding of `misoQa`. -/
theorem misoQa_def (ρ σz_sq : ℝ) :
    misoQa ρ σz_sq = ((1 - ρ ^ 2) * σz_sq) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

@[simp, grind =] lemma misoQa_apply (ρ σz_sq : ℝ) (i j : Fin 1) :
    misoQa ρ σz_sq i j = (1 - ρ ^ 2) * σz_sq := by
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, misoQa_def]; simp

/-- Stationary scalar fake-measurement variance matrix $E_{zz}(0) = \sigma_z^2 I_1$. -/
def misoEzz0 (σz_sq : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := σz_sq • 1

/-- Definitional unfolding of `misoEzz0`. -/
theorem misoEzz0_def (σz_sq : ℝ) :
    misoEzz0 σz_sq = σz_sq • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

@[simp, grind =] lemma misoEzz0_apply (σz_sq : ℝ) (i j : Fin 1) : misoEzz0 σz_sq i j = σz_sq := by
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, misoEzz0_def]; simp

/-- When $|\rho| < 1$, the MISO attack transition matrix `misoAa ρ` is Schur stable. -/
theorem isSchurStable_misoAa {ρ : ℝ} (hρ : |ρ| < 1) : (misoAa ρ).IsSchurStable := by
  rw [misoAa_def]; exact Matrix.isSchurStable_smul_one hρ

/-- For $|\rho| < 1$, `attackObsCov (misoAa ρ) (misoQa ρ σz_sq) = misoEzz0 σz_sq`. -/
theorem attackObsCov_misoAa {ρ : ℝ} (hρ : |ρ| < 1) (σz_sq : ℝ) :
    attackObsCov (misoAa ρ) (misoQa ρ σz_sq) = misoEzz0 σz_sq := by
  symm; refine eq_attackObsCov_of_lyapunov (isSchurStable_misoAa hρ) ?_
  ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [Matrix.mul_apply]; ring

/-- Lag-$k_0$ autocovariance $(A_a^{k_0}) E_{zz}(0) = (\rho^{k_0} \sigma_z^2) I_1$ for
$|\rho| < 1$. -/
theorem pow_misoAa_mul_attackObsCov {ρ : ℝ} (hρ : |ρ| < 1) (σz_sq : ℝ) (k₀ : ℕ) :
    (misoAa ρ ^ k₀) * attackObsCov (misoAa ρ) (misoQa ρ σz_sq) =
      (ρ ^ k₀ * σz_sq) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [attackObsCov_misoAa hρ, misoAa_def, misoEzz0_def, smul_pow, one_pow,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]

end MisoAttackModel

/-! ### Unit Lyapunov Matrices, Gain Matrices, and Unconditional Positivity of $M_z$ -/

section MisoLyapunovAndGains
variable {nx np : Type*} [Fintype nx] [DecidableEq nx]

/-- Unit fake-measurement filtered-state Lyapunov matrix $\Sigma^z_{x^F}$. -/
noncomputable def misoStateCovZUnit (calA : Matrix nx nx ℝ) (K : Matrix nx (Fin 1) ℝ) (ρ : ℝ) :
    Matrix nx nx ℝ :=
  let J := (1 - ρ • calA)⁻¹ * K
  Matrix.steinSeries calAᵀ (K * Kᵀ + ρ • (calA * J * Kᵀ) + (ρ • (calA * J * Kᵀ))ᵀ)

/-- Definitional unfolding of `misoStateCovZUnit`. -/
theorem misoStateCovZUnit_def (calA : Matrix nx nx ℝ) (K : Matrix nx (Fin 1) ℝ) (ρ : ℝ) :
    misoStateCovZUnit calA K ρ =
      let J := (1 - ρ • calA)⁻¹ * K
      Matrix.steinSeries calAᵀ (K * Kᵀ + ρ • (calA * J * Kᵀ) + (ρ • (calA * J * Kᵀ))ᵀ) := by rfl

/-- Unit watermark filtered-state observability Gramian $\Sigma^e_{x^F} = \mathcal{L}_e$. -/
noncomputable def misoStateCovEUnit [Fintype np] (calA A : Matrix nx nx ℝ)
    (B : Matrix nx np ℝ) (C : Matrix (Fin 1) nx ℝ) (L : Matrix np nx ℝ) : Matrix nx nx ℝ :=
  Matrix.steinSeries calA ((A + B * L)ᵀ * Cᵀ * C * (A + B * L))

/-- Definitional unfolding of `misoStateCovEUnit`. -/
theorem misoStateCovEUnit_def [Fintype np] (calA A : Matrix nx nx ℝ)
    (B : Matrix nx np ℝ) (C : Matrix (Fin 1) nx ℝ) (L : Matrix np nx ℝ) :
    misoStateCovEUnit calA A B C L =
      Matrix.steinSeries calA ((A + B * L)ᵀ * Cᵀ * C * (A + B * L)) := by rfl

/-- Discrete Lyapunov equation for `misoStateCovZUnit` under Schur stability of `calA`. -/
theorem misoStateCovZUnit_lyapunov {calA : Matrix nx nx ℝ} (hcalA : calA.IsSchurStable)
    (K : Matrix nx (Fin 1) ℝ) (ρ : ℝ) :
    let J := (1 - ρ • calA)⁻¹ * K
    calA * misoStateCovZUnit calA K ρ * calAᵀ - misoStateCovZUnit calA K ρ +
      (K * Kᵀ + ρ • (calA * J * Kᵀ) + (ρ • (calA * J * Kᵀ))ᵀ) = 0 := by
  intro J
  have h := hcalA.transpose.steinLinearMap_steinSeries
    (K * Kᵀ + ρ • (calA * J * Kᵀ) + (ρ • (calA * J * Kᵀ))ᵀ)
  rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose, ← misoStateCovZUnit_def] at h
  rw [← neg_eq_zero]; convert sub_eq_zero.mpr h using 1; abel

/-- Uniqueness of `misoStateCovZUnit` as the Lyapunov solution when `calA` is Schur stable. -/
theorem eq_misoStateCovZUnit_of_lyapunov {calA X : Matrix nx nx ℝ} (hcalA : calA.IsSchurStable)
    {K : Matrix nx (Fin 1) ℝ} {ρ : ℝ}
    (hX : calA * X * calAᵀ - X + (K * Kᵀ + ρ • (calA * ((1 - ρ • calA)⁻¹ * K) * Kᵀ) +
      (ρ • (calA * ((1 - ρ • calA)⁻¹ * K) * Kᵀ))ᵀ) = 0) :
    X = misoStateCovZUnit calA K ρ := by
  rw [misoStateCovZUnit_def]; refine hcalA.transpose.eq_steinSeries_of_steinLinearMap_eq ?_
  rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose]; refine sub_eq_iff_eq_add.mpr ?_
  set W := K * Kᵀ + ρ • (calA * ((1 - ρ • calA)⁻¹ * K) * Kᵀ) +
    (ρ • (calA * ((1 - ρ • calA)⁻¹ * K) * Kᵀ))ᵀ
  exact sub_eq_zero.mp (by rw [show X - (W + calA * X * calAᵀ) = -(calA * X * calAᵀ - X + W) by
    abel, hX, neg_zero])

/-- Discrete Lyapunov equation for `misoStateCovEUnit` ($\Sigma^e_{x^F} = \mathcal{L}_e$). -/
theorem misoStateCovEUnit_lyapunov [Fintype np] {calA : Matrix nx nx ℝ}
    (hcalA : calA.IsSchurStable) (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (L : Matrix np nx ℝ) :
    calAᵀ * misoStateCovEUnit calA A B C L * calA - misoStateCovEUnit calA A B C L +
      (A + B * L)ᵀ * Cᵀ * C * (A + B * L) = 0 := by
  have h := hcalA.steinLinearMap_steinSeries ((A + B * L)ᵀ * Cᵀ * C * (A + B * L))
  rw [Matrix.steinLinearMap_apply, ← misoStateCovEUnit_def] at h
  rw [← neg_eq_zero]; convert sub_eq_zero.mpr h using 1; abel

/-- Uniqueness of `misoStateCovEUnit` as the Lyapunov solution when `calA` is Schur stable. -/
theorem eq_misoStateCovEUnit_of_lyapunov [Fintype np] {calA A X : Matrix nx nx ℝ}
    {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ} {L : Matrix np nx ℝ}
    (hcalA : calA.IsSchurStable)
    (hX : calAᵀ * X * calA - X + (A + B * L)ᵀ * Cᵀ * C * (A + B * L) = 0) :
    X = misoStateCovEUnit calA A B C L := by
  rw [misoStateCovEUnit_def]; refine hcalA.eq_steinSeries_of_steinLinearMap_eq ?_
  rw [Matrix.steinLinearMap_apply]; refine sub_eq_iff_eq_add.mpr ?_
  set W := (A + B * L)ᵀ * Cᵀ * C * (A + B * L)
  exact sub_eq_zero.mp (by rw [show X - (W + calAᵀ * X * calA) = -(calAᵀ * X * calA - X + W) by
    abel, hX, neg_zero])

/-- Positive semidefiniteness of `misoStateCovEUnit` when `calA` is Schur stable. -/
theorem posSemidef_misoStateCovEUnit [Fintype np] {calA : Matrix nx nx ℝ}
    (hcalA : calA.IsSchurStable) (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (L : Matrix np nx ℝ) :
    (misoStateCovEUnit calA A B C L).PosSemidef := by
  rw [misoStateCovEUnit_def]
  have heq : (A + B * L)ᵀ * Cᵀ * C * (A + B * L) =
      (C * (A + B * L))ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * (C * (A + B * L)) := by
    simp [Matrix.mul_assoc]
  exact hcalA.posSemidef_steinSeries
    (heq ▸ posSemidef_conj_transpose (C * (A + B * L)) Matrix.PosSemidef.one)

/-- Algebraic decomposition $\Sigma^z_{x^F} = \rho^2 J J^\top +
(1 - \rho^2)\,\mathrm{steinSeries}(\mathcal{A}^\top, J J^\top)$ for
$J = (I - \rho \mathcal{A})^{-1} K$ when $\mathcal{A}$ is Schur stable and $|\rho| \le 1$. -/
theorem misoStateCovZUnit_eq_add_steinSeries {calA : Matrix nx nx ℝ} (hcalA : calA.IsSchurStable)
    (K : Matrix nx (Fin 1) ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    let J := (1 - ρ • calA)⁻¹ * K
    misoStateCovZUnit calA K ρ =
      (ρ ^ 2) • (J * Jᵀ) + (1 - ρ ^ 2) • Matrix.steinSeries calAᵀ (J * Jᵀ) := by
  intro J
  have hdet : IsUnit ((1 : Matrix nx nx ℝ) - ρ • calA).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_isSchurStable hcalA hρ)
  have hK : K = J - ρ • (calA * J) := by
    have hmul : ((1 : Matrix nx nx ℝ) - ρ • calA) * J = K := by
      dsimp only [J]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul] at hmul; exact hmul.symm
  have hW : K * Kᵀ + ρ • (calA * J * Kᵀ) + (ρ • (calA * J * Kᵀ))ᵀ =
      (ρ ^ 2) • Matrix.steinLinearMap calAᵀ (J * Jᵀ) + (1 - ρ ^ 2) • (J * Jᵀ) := by
    have hXJT : calA * (J * Jᵀ) * calAᵀ = (calA * J) * (calA * J)ᵀ := by
      rw [Matrix.transpose_mul (M := calA) (N := J)]; simp only [Matrix.mul_assoc]
    rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose, hXJT]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply,
      Matrix.mul_apply, Fin.sum_univ_one, smul_eq_mul, hK]; ring
  symm; rw [misoStateCovZUnit_def]
  refine hcalA.transpose.eq_steinSeries_of_steinLinearMap_eq ?_
  rw [map_add, map_smul, map_smul, hcalA.transpose.steinLinearMap_steinSeries, ← hW]

/-- Scalar MISO post-attack observation-variance gain $M_z$. -/
noncomputable def misoAttackGainMz [Fintype np]
    (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix (Fin 1) nx ℝ)
    (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ) (ρ : ℝ) : ℝ :=
  let calA := attackFilterMatrix A B C K L
  1 - 2 * ρ * (C * (A + B * L) * (1 - ρ • calA)⁻¹ * K) 0 0 +
    (C * (A + B * L) * misoStateCovZUnit calA K ρ * (A + B * L)ᵀ * Cᵀ) 0 0

/-- Definitional unfolding of `misoAttackGainMz`. -/
theorem misoAttackGainMz_def [Fintype np]
    (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix (Fin 1) nx ℝ)
    (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ) (ρ : ℝ) :
    misoAttackGainMz A B C K L ρ =
      let calA := attackFilterMatrix A B C K L
      1 - 2 * ρ * (C * (A + B * L) * (1 - ρ • calA)⁻¹ * K) 0 0 +
        (C * (A + B * L) * misoStateCovZUnit calA K ρ * (A + B * L)ᵀ * Cᵀ) 0 0 := by rfl

/-- **Sharp lower bound $M_z \ge 1 - \rho^2$**: whenever $\mathcal{A}$ is Schur stable and
$|\rho| \le 1$, `1 - ρ ^ 2 ≤ misoAttackGainMz A B C K L ρ`. -/
theorem one_sub_sq_le_misoAttackGainMz [Fintype np]
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ}
    {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ} {ρ : ℝ}
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hρ : |ρ| ≤ 1) :
    1 - ρ ^ 2 ≤ misoAttackGainMz A B C K L ρ := by
  let calA := attackFilterMatrix A B C K L
  let J := (1 - ρ • calA)⁻¹ * K; let F := C * (A + B * L); let t : ℝ := (F * J) 0 0
  have hρ_sq : ρ ^ 2 ≤ 1 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  have hsub_psd : (misoStateCovZUnit calA K ρ - J * Jᵀ).PosSemidef := by
    have hdiff : misoStateCovZUnit calA K ρ - J * Jᵀ =
        (1 - ρ ^ 2) • (Matrix.steinSeries calAᵀ (J * Jᵀ) - J * Jᵀ) := by
      rw [misoStateCovZUnit_eq_add_steinSeries hcalA K hρ]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hdiff]
    exact (hcalA.transpose.posSemidef_steinSeries_sub_self
      (posSemidef_mul_transpose_self J)).smul (sub_nonneg.mpr hρ_sq)
  have hdiag : 0 ≤ (F * (misoStateCovZUnit calA K ρ - J * Jᵀ) * Fᵀ) 0 0 := by
    have heq : F * (misoStateCovZUnit calA K ρ - J * Jᵀ) * Fᵀ =
        Fᵀᵀ * (misoStateCovZUnit calA K ρ - J * Jᵀ) * Fᵀ := by rw [Matrix.transpose_transpose]
    exact (heq ▸ posSemidef_conj_transpose Fᵀ hsub_psd).diag_nonneg
  have hquad_ge : t ^ 2 ≤ (F * misoStateCovZUnit calA K ρ * Fᵀ) 0 0 := by
    have hFJ : (F * (J * Jᵀ) * Fᵀ) 0 0 = t ^ 2 := by
      have hassoc : F * (J * Jᵀ) * Fᵀ = (F * J) * (F * J)ᵀ := by
        rw [Matrix.transpose_mul (M := F) (N := J)]; simp only [Matrix.mul_assoc]
      rw [hassoc, Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply]; dsimp only [t]; ring
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, hFJ] at hdiag; linarith
  have hF_tr : C * (A + B * L) * misoStateCovZUnit calA K ρ * (A + B * L)ᵀ * Cᵀ =
      F * misoStateCovZUnit calA K ρ * Fᵀ := by
    dsimp only [F]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  have ht_eq : (C * (A + B * L) * (1 - ρ • calA)⁻¹ * K) 0 0 = t := by
    dsimp only [t, F, J]; simp only [Matrix.mul_assoc]
  rw [misoAttackGainMz_def]
  change 1 - ρ ^ 2 ≤ 1 - 2 * ρ * (C * (A + B * L) * (1 - ρ • calA)⁻¹ * K) 0 0 +
    (C * (A + B * L) * misoStateCovZUnit calA K ρ * (A + B * L)ᵀ * Cᵀ) 0 0
  rw [ht_eq, hF_tr]; nlinarith [sq_nonneg (t - ρ)]

/-- **Unconditional strict positivity $M_z > 0$** under Schur stability of $\mathcal{A}$ and
$|\rho| < 1$. -/
theorem misoAttackGainMz_pos [Fintype np]
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ}
    {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ} {ρ : ℝ}
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hρ : |ρ| < 1) :
    0 < misoAttackGainMz A B C K L ρ := by
  have hρ_sq : ρ ^ 2 < 1 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  exact (sub_pos.mpr hρ_sq).trans_le (one_sub_sq_le_misoAttackGainMz hcalA hρ.le)

/-- Filtered-state watermark core matrix $M_{ev} = B^\top (I - K C)^\top \Sigma^e_{x^F}
(I - K C) B$. -/
noncomputable def misoWatermarkCoreMev [Fintype np] (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ) : Matrix np np ℝ :=
  Bᵀ * (1 - K * C)ᵀ * misoStateCovEUnit (attackFilterMatrix A B C K L) A B C L * (1 - K * C) * B

/-- Definitional unfolding of `misoWatermarkCoreMev`. -/
theorem misoWatermarkCoreMev_def [Fintype np] (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ) :
    misoWatermarkCoreMev A B C K L =
      Bᵀ * (1 - K * C)ᵀ * misoStateCovEUnit (attackFilterMatrix A B C K L) A B C L *
        (1 - K * C) * B := by rfl

/-- Total MISO watermark KLD-gain matrix $M_e = H_{\mathrm{KLD}} = M_{ev} + B^\top C^\top C B$. -/
noncomputable def misoWatermarkGainMe [Fintype np] (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ) : Matrix np np ℝ :=
  misoWatermarkCoreMev A B C K L + Bᵀ * Cᵀ * C * B

/-- Definitional unfolding of `misoWatermarkGainMe`. -/
theorem misoWatermarkGainMe_def [Fintype np] (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ) :
    misoWatermarkGainMe A B C K L = misoWatermarkCoreMev A B C K L + Bᵀ * Cᵀ * C * B := by rfl

@[simp, grind =] lemma misoWatermarkGainMe_sub_direct [Fintype np] (A : Matrix nx nx ℝ)
    (B : Matrix nx np ℝ) (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ) :
    misoWatermarkGainMe A B C K L - Bᵀ * Cᵀ * C * B = misoWatermarkCoreMev A B C K L :=
  add_sub_cancel_right _ _

/-- Positive semidefiniteness of `misoWatermarkCoreMev` when $\mathcal{A}$ is Schur stable. -/
theorem posSemidef_misoWatermarkCoreMev [Fintype np]
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ}
    {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ}
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) :
    (misoWatermarkCoreMev A B C K L).PosSemidef := by
  have heq : misoWatermarkCoreMev A B C K L =
      ((1 - K * C) * B)ᵀ * misoStateCovEUnit (attackFilterMatrix A B C K L) A B C L *
        ((1 - K * C) * B) := by
    rw [misoWatermarkCoreMev_def, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [heq]; exact posSemidef_conj_transpose _ (posSemidef_misoStateCovEUnit hcalA A B C L)

/-- Positive semidefiniteness of `misoWatermarkGainMe` ($M_e = H_{\mathrm{KLD}}$). -/
theorem posSemidef_misoWatermarkGainMe [Fintype np]
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ}
    {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ}
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) :
    (misoWatermarkGainMe A B C K L).PosSemidef := by
  rw [misoWatermarkGainMe_def]
  have heq : Bᵀ * Cᵀ * C * B = (C * B)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * (C * B) := by
    simp [Matrix.mul_assoc]
  exact (posSemidef_misoWatermarkCoreMev hcalA).add
    (heq ▸ posSemidef_conj_transpose (C * B) Matrix.PosSemidef.one)

/-- Nonnegativity $\mathrm{tr}(M_{ev} \Sigma_e) \ge 0$ for $\Sigma_e \ge 0$ under Schur stability
of $\mathcal{A}$. -/
theorem trace_misoWatermarkCoreMev_mul_nonneg [Fintype np]
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ}
    {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ} {Se : Matrix np np ℝ}
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hSe : Se.PosSemidef) :
    0 ≤ (misoWatermarkCoreMev A B C K L * Se).trace :=
  trace_mul_nonneg_of_psd (posSemidef_misoWatermarkCoreMev hcalA) hSe

omit [DecidableEq nx] in
/-- Pre-attack scalar innovation variance $\sigma_\gamma^2 = C P C^\top + R$ on `Fin 1`. -/
def misoNormalInnovVar (C : Matrix (Fin 1) nx ℝ) (R : Matrix (Fin 1) (Fin 1) ℝ)
    (P : Matrix nx nx ℝ) : ℝ := kalmanInnovCov C R P 0 0

omit [DecidableEq nx] in
/-- Definitional unfolding of `misoNormalInnovVar`. -/
theorem misoNormalInnovVar_def (C : Matrix (Fin 1) nx ℝ) (R : Matrix (Fin 1) (Fin 1) ℝ)
    (P : Matrix nx nx ℝ) : misoNormalInnovVar C R P = kalmanInnovCov C R P 0 0 := by rfl

omit [DecidableEq nx] in
/-- Strict positivity $\sigma_\gamma^2 > 0$ when $P \ge 0$ and $R > 0$. -/
theorem misoNormalInnovVar_pos {C : Matrix (Fin 1) nx ℝ} {R : Matrix (Fin 1) (Fin 1) ℝ}
    {P : Matrix nx nx ℝ} (hP : P.PosSemidef) (hR : R.PosDef) :
    0 < misoNormalInnovVar C R P := by
  rw [misoNormalInnovVar_def, ← lqrControlHessian_transpose_eq_kalmanInnovCov]
  exact (Matrix.posDef_lqrControlHessian Cᵀ hR hP).diag_pos

/-- Post-attack scalar innovation variance $\sigma_{\widetilde{\gamma}}^2 =
M_z \sigma_z^2 + \mathrm{tr}(M_e \Sigma_e)$ for MISO systems. -/
noncomputable def misoAttackInnovVar [Fintype np] (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ)
    (ρ σz_sq : ℝ) (Se : Matrix np np ℝ) : ℝ :=
  misoAttackGainMz A B C K L ρ * σz_sq + (misoWatermarkGainMe A B C K L * Se).trace

/-- Definitional unfolding of `misoAttackInnovVar`. -/
theorem misoAttackInnovVar_def [Fintype np] (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ)
    (ρ σz_sq : ℝ) (Se : Matrix np np ℝ) :
    misoAttackInnovVar A B C K L ρ σz_sq Se =
      misoAttackGainMz A B C K L ρ * σz_sq + (misoWatermarkGainMe A B C K L * Se).trace := by rfl

/-- Direct-feedthrough cancellation $\sigma_{\widetilde{\gamma}}^2 -
(C B \Sigma_e B^\top C^\top)_{0,0} = M_z \sigma_z^2 + \mathrm{tr}(M_{ev} \Sigma_e)$. -/
theorem misoAttackInnovVar_sub_direct_eq [Fintype np] (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ)
    (ρ σz_sq : ℝ) (Se : Matrix np np ℝ) :
    misoAttackInnovVar A B C K L ρ σz_sq Se - (C * B * Se * Bᵀ * Cᵀ) 0 0 =
      misoAttackGainMz A B C K L ρ * σz_sq + (misoWatermarkCoreMev A B C K L * Se).trace := by
  rw [misoAttackInnovVar_def, misoWatermarkGainMe_def, Matrix.add_mul, Matrix.trace_add,
    trace_direct_watermark_fin_one]; ring

end MisoLyapunovAndGains

/-! ### Closed-Form MISO Post-Attack Variance and CUSUM Kullback–Leibler Divergences -/

section MisoKldClosedForm
variable {nx np : Type*} [Fintype nx] [DecidableEq nx]

/-- Closed-form MISO lag-one cross-covariance $E_{xz}(-1) =
(\rho \sigma_z^2)(I - \rho \mathcal{A})^{-1} K$ for $|\rho| \le 1$. -/
theorem attackStateObsCrossCov_miso {calA : Matrix nx nx ℝ} (hcalA : calA.IsSchurStable)
    (K : Matrix nx (Fin 1) ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1) (σz_sq : ℝ) :
    attackStateObsCrossCov calA K (misoAa ρ) (misoEzz0 σz_sq) =
      (ρ * σz_sq) • ((1 - ρ • calA)⁻¹ * K) := by
  have hKE : K * misoEzz0 σz_sq * misoAa ρ = (ρ * σz_sq) • K := by
    rw [misoEzz0_def, misoAa_def, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
      Matrix.mul_one, smul_smul]
  rw [attackStateObsCrossCov_def, misoAa_transpose, tsum_pow_mul_mul_pow_succ, hKE,
    rectSteinSeries_smul_middle, misoAa_def, rectSteinSeries_smul_one_right hcalA K hρ]

/-- Closed-form MISO fake-observation filtered-state covariance
$\Sigma_{x^F z} = \sigma_z^2 \Sigma^z_{x^F}$ for $|\rho| \le 1$. -/
theorem attackStateCovZ_miso {calA : Matrix nx nx ℝ} (hcalA : calA.IsSchurStable)
    (K : Matrix nx (Fin 1) ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1) (σz_sq : ℝ) :
    attackStateCovZ calA K (misoAa ρ) (misoEzz0 σz_sq) =
      σz_sq • misoStateCovZUnit calA K ρ := by
  rw [attackStateCovZ_def, misoStateCovZUnit_def]; dsimp only
  rw [attackStateObsCrossCov_miso hcalA K hρ σz_sq]
  let J := (1 - ρ • calA)⁻¹ * K
  have hM : K * misoEzz0 σz_sq * Kᵀ + calA * ((ρ * σz_sq) • J) * Kᵀ +
      (calA * ((ρ * σz_sq) • J) * Kᵀ)ᵀ =
      σz_sq • (K * Kᵀ + ρ • (calA * J * Kᵀ) + (ρ • (calA * J * Kᵀ))ᵀ) := by
    have h1 : K * misoEzz0 σz_sq * Kᵀ = σz_sq • (K * Kᵀ) := by
      rw [misoEzz0_def, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    have h2 : calA * ((ρ * σz_sq) • J) * Kᵀ = σz_sq • (ρ • (calA * J * Kᵀ)) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm σz_sq ρ]
    rw [h1, h2, Matrix.transpose_smul, smul_add, smul_add]
  rw [hM, ← hcalA.transpose.steinLinearEquiv_symm_apply, map_smul,
    hcalA.transpose.steinLinearEquiv_symm_apply]

/-- Trace-duality identity $M_t = \mathrm{tr}(M_e \Sigma_e)$ under Schur stability of
$\mathcal{A}$. -/
theorem trace_misoWatermarkGainMe_eq [Fintype np]
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ}
    {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ}
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (Se : Matrix np np ℝ) :
    let calA := attackFilterMatrix A B C K L
    (C * (A + B * L) * attackStateCovE calA B C K Se * (A + B * L)ᵀ * Cᵀ +
      C * B * Se * Bᵀ * Cᵀ) 0 0 = (misoWatermarkGainMe A B C K L * Se).trace := by
  intro calA; let F := C * (A + B * L); let G := (1 - K * C) * B
  have h1 : (F * attackStateCovE calA B C K Se * (A + B * L)ᵀ * Cᵀ) 0 0 =
      (misoWatermarkCoreMev A B C K L * Se).trace := by
    have htr : (F * attackStateCovE calA B C K Se * (A + B * L)ᵀ * Cᵀ).trace =
        (F * attackStateCovE calA B C K Se * (A + B * L)ᵀ * Cᵀ) 0 0 := by simp [Matrix.trace]
    have hF_tr : F * attackStateCovE calA B C K Se * (A + B * L)ᵀ * Cᵀ =
        F * (attackStateCovE calA B C K Se * Fᵀ) := by
      dsimp only [F]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    have hFtF : Fᵀ * F = (A + B * L)ᵀ * Cᵀ * C * (A + B * L) := by
      dsimp only [F]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    have hGSe : (1 - K * C) * B * Se * Bᵀ * (1 - K * C)ᵀ = (G * Se) * Gᵀ := by
      dsimp only [G]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    have hMev : misoWatermarkCoreMev A B C K L * Se =
        Gᵀ * (misoStateCovEUnit calA A B C L * (G * Se)) := by
      rw [misoWatermarkCoreMev_def]; dsimp only [G, calA]; rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [← htr, hF_tr, Matrix.trace_mul_comm F, Matrix.mul_assoc, Matrix.trace_mul_comm _ (Fᵀ * F),
      hFtF, attackStateCovE_def, trace_mul_steinSeries_transpose hcalA, ← misoStateCovEUnit_def,
      hGSe, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ Gᵀ, hMev]
  rw [Matrix.add_apply, h1, ← trace_direct_watermark_fin_one B C Se, ← Matrix.trace_add,
    ← Matrix.add_mul, ← misoWatermarkGainMe_def]

/-- **MISO Post-Attack Innovation Covariance**: for $|\rho| \le 1$ and Schur-stable $\mathcal{A}$,
`attackInnovCov` equals `misoAttackInnovVar A B C K L ρ σz_sq Se • 1`. -/
theorem attackInnovCov_miso [Fintype np]
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ}
    {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ} {ρ : ℝ}
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hρ : |ρ| ≤ 1)
    (σz_sq : ℝ) (Se : Matrix np np ℝ) :
    attackInnovCov A B C K L (misoAa ρ) (misoEzz0 σz_sq) Se =
      misoAttackInnovVar A B C K L ρ σz_sq Se • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [matrix_fin_one_eq_smul_one (attackInnovCov A B C K L (misoAa ρ) (misoEzz0 σz_sq) Se)]
  congr 1; rw [attackInnovCov_def]; dsimp only
  let calA := attackFilterMatrix A B C K L; let F := C * (A + B * L)
  rw [attackStateObsCrossCov_miso hcalA K hρ σz_sq, attackStateCovZ_miso hcalA K hρ σz_sq]
  have htr_FExz : ((F * ((ρ * σz_sq) • ((1 - ρ • calA)⁻¹ * K)))ᵀ) 0 0 =
      (F * ((ρ * σz_sq) • ((1 - ρ • calA)⁻¹ * K))) 0 0 := by rw [transpose_fin_one]
  have hFExz : (F * ((ρ * σz_sq) • ((1 - ρ • calA)⁻¹ * K))) 0 0 =
      ρ * σz_sq * (C * (A + B * L) * (1 - ρ • calA)⁻¹ * K) 0 0 := by
    dsimp only [F]
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    simp only [Matrix.mul_assoc]
  have hFSxz : (F * (σz_sq • misoStateCovZUnit calA K ρ) * Fᵀ) 0 0 =
      σz_sq * (C * (A + B * L) * misoStateCovZUnit calA K ρ * (A + B * L)ᵀ * Cᵀ) 0 0 := by
    dsimp only [F]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hMt := trace_misoWatermarkGainMe_eq hcalA Se
  have hFSxe : (F * attackStateCovE calA B C K Se * Fᵀ) 0 0 =
      (C * (A + B * L) * attackStateCovE calA B C K Se * (A + B * L)ᵀ * Cᵀ) 0 0 := by
    dsimp only [F]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  simp only [Matrix.add_apply, Matrix.sub_apply] at hMt ⊢
  rw [htr_FExz, hFExz, hFSxz, hFSxe, misoEzz0_apply, misoAttackInnovVar_def, misoAttackGainMz_def]
  linarith

/-- On MISO systems (`Fin 1`), `paperAttackInnovCov` agrees identically with `attackInnovCov`. -/
theorem paperAttackInnovCov_miso_eq [Fintype np] (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ)
    (ρ σz_sq : ℝ) (Se : Matrix np np ℝ) :
    paperAttackInnovCov A B C K L (misoAa ρ) (misoEzz0 σz_sq) Se =
      attackInnovCov A B C K L (misoAa ρ) (misoEzz0 σz_sq) Se := by
  have hExz : paperAttackStateObsCrossCov (attackFilterMatrix A B C K L) K (misoAa ρ)
      (misoEzz0 σz_sq) =
      attackStateObsCrossCov (attackFilterMatrix A B C K L) K (misoAa ρ) (misoEzz0 σz_sq) := by
    rw [paperAttackStateObsCrossCov_def, attackStateObsCrossCov_def, misoAa_transpose]
    refine tsum_congr fun i ↦ ?_
    rw [misoAa_def, misoEzz0_def, smul_pow, one_pow, Matrix.mul_smul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, smul_smul, mul_comm]
  rw [paperAttackInnovCov_def, attackInnovCov_def]; dsimp only
  rw [paperAttackStateCovZ_def, attackStateCovZ_def]; dsimp only; rw [hExz]

/-- Scalar closed-form expected KLD under the optimal MISO CUSUM test. -/
noncomputable def misoOptKld [Fintype np] (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ)
    (R : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix nx nx ℝ) (ρ σz_sq : ℝ) (Se : Matrix np np ℝ) : ℝ :=
  2⁻¹ * (misoAttackInnovVar A B C K L ρ σz_sq Se / misoNormalInnovVar C R P - 1 -
    Real.log ((1 - ρ ^ 2) * σz_sq / misoNormalInnovVar C R P))

/-- Definitional unfolding of `misoOptKld`. -/
theorem misoOptKld_def [Fintype np] (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ)
    (R : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix nx nx ℝ) (ρ σz_sq : ℝ) (Se : Matrix np np ℝ) :
    misoOptKld A B C K L R P ρ σz_sq Se =
      2⁻¹ * (misoAttackInnovVar A B C K L ρ σz_sq Se / misoNormalInnovVar C R P - 1 -
        Real.log ((1 - ρ ^ 2) * σz_sq / misoNormalInnovVar C R P)) := by rfl

/-- Scalar closed-form KLD under the sub-optimal MISO CUSUM test. -/
noncomputable def misoSuboptKld [Fintype np] (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ)
    (R : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix nx nx ℝ) (ρ σz_sq : ℝ) (Se : Matrix np np ℝ) : ℝ :=
  2⁻¹ * (misoAttackInnovVar A B C K L ρ σz_sq Se / misoNormalInnovVar C R P - 1 -
    Real.log ((misoAttackInnovVar A B C K L ρ σz_sq Se -
      (C * B * Se * Bᵀ * Cᵀ) 0 0) / misoNormalInnovVar C R P))

/-- Definitional unfolding of `misoSuboptKld`. -/
theorem misoSuboptKld_def [Fintype np] (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ)
    (R : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix nx nx ℝ) (ρ σz_sq : ℝ) (Se : Matrix np np ℝ) :
    misoSuboptKld A B C K L R P ρ σz_sq Se =
      2⁻¹ * (misoAttackInnovVar A B C K L ρ σz_sq Se / misoNormalInnovVar C R P - 1 -
        Real.log ((misoAttackInnovVar A B C K L ρ σz_sq Se -
          (C * B * Se * Bᵀ * Cᵀ) 0 0) / misoNormalInnovVar C R P)) := by rfl

/-- **Closed-Form Optimal MISO CUSUM Expected KLD**: on `Fin 1`, `optCusumExpectedKLD` reduces
to `misoOptKld` with strictly positive logarithm argument. -/
theorem miso_optCusumExpectedKLD_eq [Fintype np]
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ}
    {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ} {R : Matrix (Fin 1) (Fin 1) ℝ}
    {P : Matrix nx nx ℝ} {ρ σz_sq : ℝ} (Se : Matrix np np ℝ)
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hρ : |ρ| < 1)
    (hσz : 0 < σz_sq) (hSγ : 0 < misoNormalInnovVar C R P) :
    0 < (1 - ρ ^ 2) * σz_sq / misoNormalInnovVar C R P ∧
      optCusumExpectedKLD (kalmanInnovCov C R P)
        (attackInnovCov A B C K L (misoAa ρ) (misoEzz0 σz_sq) Se) (misoQa ρ σz_sq) =
        misoOptKld A B C K L R P ρ σz_sq Se := by
  have hρ_sq : ρ ^ 2 < 1 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  refine ⟨div_pos (mul_pos (sub_pos.mpr hρ_sq) hσz) hSγ, ?_⟩
  let σγ := misoNormalInnovVar C R P
  have hSγ_mat : kalmanInnovCov C R P = σγ • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    matrix_fin_one_eq_smul_one (kalmanInnovCov C R P)
  have hSγ_inv : (kalmanInnovCov C R P)⁻¹ = σγ⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hSγ_mat, matrix_inv_smul_real hSγ.ne', inv_one]
  rw [optCusumExpectedKLD_def, attackInnovCov_miso hcalA hρ.le, hSγ_inv, hSγ_mat, misoQa_def,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, Nat.cast_one, smul_eq_mul, mul_one,
    Matrix.det_fin_one, Matrix.det_fin_one, misoOptKld_def]
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, σγ]; ring

/-- **Closed-Form Sub-Optimal MISO CUSUM KLD**: on `Fin 1`, `suboptCusumKLD` reduces to
`misoSuboptKld` with strictly positive logarithm argument. -/
theorem miso_suboptCusumKLD_eq [Fintype np]
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ}
    {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ} {R : Matrix (Fin 1) (Fin 1) ℝ}
    {P : Matrix nx nx ℝ} {ρ σz_sq : ℝ} {Se : Matrix np np ℝ}
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hρ : |ρ| < 1)
    (hσz : 0 < σz_sq) (hSγ : 0 < misoNormalInnovVar C R P) (hSe : Se.PosSemidef) :
    0 < (misoAttackInnovVar A B C K L ρ σz_sq Se - (C * B * Se * Bᵀ * Cᵀ) 0 0) /
          misoNormalInnovVar C R P ∧
      suboptCusumKLD C B (kalmanInnovCov C R P)
        (attackInnovCov A B C K L (misoAa ρ) (misoEzz0 σz_sq) Se) Se =
        misoSuboptKld A B C K L R P ρ σz_sq Se := by
  have hnum_pos : 0 < misoAttackInnovVar A B C K L ρ σz_sq Se - (C * B * Se * Bᵀ * Cᵀ) 0 0 := by
    rw [misoAttackInnovVar_sub_direct_eq]
    exact add_pos_of_pos_of_nonneg (mul_pos (misoAttackGainMz_pos hcalA hρ) hσz)
      (trace_misoWatermarkCoreMev_mul_nonneg hcalA hSe)
  refine ⟨div_pos hnum_pos hSγ, ?_⟩
  let σγ := misoNormalInnovVar C R P
  have hSγ_mat : kalmanInnovCov C R P = σγ • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    matrix_fin_one_eq_smul_one (kalmanInnovCov C R P)
  have hSγ_inv : (kalmanInnovCov C R P)⁻¹ = σγ⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hSγ_mat, matrix_inv_smul_real hSγ.ne', inv_one]
  rw [suboptCusumKLD_def, attackInnovCov_miso hcalA hρ.le, hSγ_inv, hSγ_mat,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, Nat.cast_one, smul_eq_mul, mul_one,
    Matrix.det_fin_one, Matrix.det_fin_one, misoSuboptKld_def]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, σγ]
  ring

end MisoKldClosedForm

/-! ### Strict Convexity and Stealthy Attacker Variance Minimizers in $\sigma_z^2$ -/

section AttackerPowerConvexity
variable {nx np : Type*} [Fintype nx] [DecidableEq nx] [Fintype np]

/-- First derivative of `misoOptKld` with respect to $\sigma_z^2 > 0$. -/
theorem hasDerivAt_misoOptKld_sigmaZSq
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ}
    {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ} {R : Matrix (Fin 1) (Fin 1) ℝ}
    {P : Matrix nx nx ℝ} {ρ s : ℝ} (Se : Matrix np np ℝ)
    (hρ : |ρ| < 1) (hSγ : 0 < misoNormalInnovVar C R P) (hs : 0 < s) :
    HasDerivAt (fun x ↦ misoOptKld A B C K L R P ρ x Se)
      (2⁻¹ * (misoAttackGainMz A B C K L ρ / misoNormalInnovVar C R P - s⁻¹)) s := by
  have hρ_sq : ρ ^ 2 < 1 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  let Mz := misoAttackGainMz A B C K L ρ; let σγ := misoNormalInnovVar C R P
  have hσγ_ne : σγ ≠ 0 := hSγ.ne'
  have hlin : HasDerivAt (fun x ↦ misoAttackInnovVar A B C K L ρ x Se / σγ - 1) (Mz / σγ) s := by
    simpa [misoAttackInnovVar_def, Mz, mul_one] using ((((hasDerivAt_id s).const_mul Mz).add_const
      (misoWatermarkGainMe A B C K L * Se).trace).div_const σγ).sub_const 1
  have hlog : HasDerivAt (fun x ↦ Real.log ((1 - ρ ^ 2) * x / σγ)) s⁻¹ s := by
    have hcx : HasDerivAt (fun x ↦ (1 - ρ ^ 2) * x / σγ) ((1 - ρ ^ 2) / σγ) s := by
      simpa [mul_one] using ((hasDerivAt_id s).const_mul (1 - ρ ^ 2)).div_const σγ
    exact (hcx.log (div_pos (mul_pos (sub_pos.mpr hρ_sq) hs) hSγ).ne').congr_deriv (by
      rw [div_div_div_cancel_right₀ hσγ_ne, div_mul_cancel_left₀ (sub_pos.mpr hρ_sq).ne'])
  exact (hlin.sub hlog).const_mul 2⁻¹

/-- Positive second derivative $\frac{1}{2 s^2} > 0$ of `misoOptKld` in $s = \sigma_z^2 > 0$. -/
theorem hasDerivAt_deriv_misoOptKld_sigmaZSq (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ)
    (R : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix nx nx ℝ) (ρ : ℝ) {s : ℝ} (hs : 0 < s) :
    0 < 2⁻¹ * (s ^ 2)⁻¹ ∧
      HasDerivAt (fun x ↦ 2⁻¹ * (misoAttackGainMz A B C K L ρ / misoNormalInnovVar C R P - x⁻¹))
        (2⁻¹ * (s ^ 2)⁻¹) s := by
  refine ⟨by positivity, ?_⟩
  convert ((hasDerivAt_const s (misoAttackGainMz A B C K L ρ / misoNormalInnovVar C R P)).sub
    (hasDerivAt_inv hs.ne')).const_mul 2⁻¹ using 1; ring

/-- First derivative of `misoSuboptKld` with respect to $\sigma_z^2 > 0$. -/
theorem hasDerivAt_misoSuboptKld_sigmaZSq
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ}
    {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ} {R : Matrix (Fin 1) (Fin 1) ℝ}
    {P : Matrix nx nx ℝ} {ρ s : ℝ} {Se : Matrix np np ℝ}
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hρ : |ρ| < 1)
    (hSγ : 0 < misoNormalInnovVar C R P) (hSe : Se.PosSemidef) (hs : 0 < s) :
    let Mz := misoAttackGainMz A B C K L ρ
    let c₁ := (misoWatermarkCoreMev A B C K L * Se).trace
    HasDerivAt (fun x ↦ misoSuboptKld A B C K L R P ρ x Se)
      (2⁻¹ * (Mz / misoNormalInnovVar C R P - Mz / (Mz * s + c₁))) s := by
  intro Mz c₁; let σγ := misoNormalInnovVar C R P; have hσγ_ne : σγ ≠ 0 := hSγ.ne'
  have hden : 0 < Mz * s + c₁ := add_pos_of_pos_of_nonneg
    (mul_pos (misoAttackGainMz_pos hcalA hρ) hs) (trace_misoWatermarkCoreMev_mul_nonneg hcalA hSe)
  have hlin : HasDerivAt (fun x ↦ misoAttackInnovVar A B C K L ρ x Se / σγ - 1) (Mz / σγ) s := by
    simpa [misoAttackInnovVar_def, Mz, mul_one] using ((((hasDerivAt_id s).const_mul Mz).add_const
      (misoWatermarkGainMe A B C K L * Se).trace).div_const σγ).sub_const 1
  have hlog : HasDerivAt (fun x ↦ Real.log ((misoAttackInnovVar A B C K L ρ x Se -
      (C * B * Se * Bᵀ * Cᵀ) 0 0) / σγ)) (Mz / (Mz * s + c₁)) s := by
    have hinner : HasDerivAt (fun x ↦ (Mz * x + c₁) / σγ) (Mz / σγ) s := by
      simpa [mul_one] using (((hasDerivAt_id s).const_mul Mz).add_const c₁).div_const σγ
    have hraw := hinner.log (div_pos hden hSγ).ne'
    have hfun : (fun x : ℝ ↦ Real.log ((Mz * x + c₁) / σγ)) =
        fun x ↦ Real.log ((misoAttackInnovVar A B C K L ρ x Se -
          (C * B * Se * Bᵀ * Cᵀ) 0 0) / σγ) := by
      ext x; rw [misoAttackInnovVar_sub_direct_eq]
    rw [hfun] at hraw
    exact hraw.congr_deriv (div_div_div_cancel_right₀ hσγ_ne Mz (Mz * s + c₁))
  exact (hlin.sub hlog).const_mul 2⁻¹

/-- Positive second derivative $\frac{1}{2} M_z^2 / (M_z s + \mathrm{tr}(M_{ev}\Sigma_e))^2 > 0$
of `misoSuboptKld` in $s = \sigma_z^2 > 0$. -/
theorem hasDerivAt_deriv_misoSuboptKld_sigmaZSq
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ}
    {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ} (R : Matrix (Fin 1) (Fin 1) ℝ)
    (P : Matrix nx nx ℝ) {ρ s : ℝ} {Se : Matrix np np ℝ}
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hρ : |ρ| < 1)
    (hSe : Se.PosSemidef) (hs : 0 < s) :
    let Mz := misoAttackGainMz A B C K L ρ
    let c₁ := (misoWatermarkCoreMev A B C K L * Se).trace
    0 < 2⁻¹ * (Mz ^ 2 / (Mz * s + c₁) ^ 2) ∧
      HasDerivAt (fun x ↦ 2⁻¹ * (Mz / misoNormalInnovVar C R P - Mz / (Mz * x + c₁)))
        (2⁻¹ * (Mz ^ 2 / (Mz * s + c₁) ^ 2)) s := by
  intro Mz c₁
  have hMz : 0 < Mz := misoAttackGainMz_pos hcalA hρ
  have hden : 0 < Mz * s + c₁ :=
    add_pos_of_pos_of_nonneg (mul_pos hMz hs) (trace_misoWatermarkCoreMev_mul_nonneg hcalA hSe)
  refine ⟨by positivity, ?_⟩
  have hinner : HasDerivAt (fun x ↦ Mz * x + c₁) Mz s := by
    simpa using ((hasDerivAt_id s).const_mul Mz).add_const c₁
  have hquot : HasDerivAt (fun x ↦ Mz / (Mz * x + c₁)) (-(Mz ^ 2) / (Mz * s + c₁) ^ 2) s := by
    simp_rw [div_eq_mul_inv]; convert (hinner.inv hden.ne').const_mul Mz using 1; ring
  convert ((hasDerivAt_const s (Mz / misoNormalInnovVar C R P)).sub hquot).const_mul 2⁻¹ using 1
  ring

/-- **Strict convexity of `misoOptKld` in $\sigma_z^2 \in (0, \infty)$**. -/
theorem strictConvexOn_misoOptKld_sigmaZSq
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ}
    {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ} {R : Matrix (Fin 1) (Fin 1) ℝ}
    {P : Matrix nx nx ℝ} {ρ : ℝ} (Se : Matrix np np ℝ)
    (hρ : |ρ| < 1) (hSγ : 0 < misoNormalInnovVar C R P) :
    StrictConvexOn ℝ (Ioi 0) (fun s ↦ misoOptKld A B C K L R P ρ s Se) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0)
    (fun s hs ↦ (hasDerivAt_misoOptKld_sigmaZSq Se hρ hSγ hs).continuousAt.continuousWithinAt) ?_
  rw [isOpen_Ioi.interior_eq]; intro s₁ hs₁ s₂ hs₂ hlt
  rw [(hasDerivAt_misoOptKld_sigmaZSq Se hρ hSγ hs₁).deriv,
    (hasDerivAt_misoOptKld_sigmaZSq Se hρ hSγ hs₂).deriv]
  linarith [inv_strictAnti₀ hs₁ hlt]

/-- **Strict convexity of `misoSuboptKld` in $\sigma_z^2 \in (0, \infty)$**. -/
theorem strictConvexOn_misoSuboptKld_sigmaZSq
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ}
    {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ} {R : Matrix (Fin 1) (Fin 1) ℝ}
    {P : Matrix nx nx ℝ} {ρ : ℝ} {Se : Matrix np np ℝ}
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hρ : |ρ| < 1)
    (hSγ : 0 < misoNormalInnovVar C R P) (hSe : Se.PosSemidef) :
    StrictConvexOn ℝ (Ioi 0) (fun s ↦ misoSuboptKld A B C K L R P ρ s Se) := by
  have hMz : 0 < misoAttackGainMz A B C K L ρ := misoAttackGainMz_pos hcalA hρ
  have hc₁ : 0 ≤ (misoWatermarkCoreMev A B C K L * Se).trace :=
    trace_misoWatermarkCoreMev_mul_nonneg hcalA hSe
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0)
    (fun s hs ↦ (hasDerivAt_misoSuboptKld_sigmaZSq hcalA hρ hSγ hSe hs).continuousAt
      |>.continuousWithinAt) ?_
  rw [isOpen_Ioi.interior_eq]; intro s₁ hs₁ s₂ hs₂ hlt
  rw [(hasDerivAt_misoSuboptKld_sigmaZSq hcalA hρ hSγ hSe hs₁).deriv,
    (hasDerivAt_misoSuboptKld_sigmaZSq hcalA hρ hSγ hSe hs₂).deriv]
  have hd₁ : 0 < misoAttackGainMz A B C K L ρ * s₁ +
      (misoWatermarkCoreMev A B C K L * Se).trace :=
    add_pos_of_pos_of_nonneg (mul_pos hMz hs₁) hc₁
  linarith [div_lt_div_of_pos_left hMz hd₁ (by nlinarith : misoAttackGainMz A B C K L ρ * s₁ +
    (misoWatermarkCoreMev A B C K L * Se).trace < misoAttackGainMz A B C K L ρ * s₂ +
      (misoWatermarkCoreMev A B C K L * Se).trace)]

/-- Stealthy attacker variance $\sigma_z^{*2} = \sigma_\gamma^2 / M_z$ minimizing optimal MISO
CUSUM expected KLD (independent of $\Sigma_e$). -/
noncomputable def misoOptStealthyVar (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ)
    (R : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix nx nx ℝ) (ρ : ℝ) : ℝ :=
  misoNormalInnovVar C R P / misoAttackGainMz A B C K L ρ

/-- Definitional unfolding of `misoOptStealthyVar`. -/
theorem misoOptStealthyVar_def (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ)
    (R : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix nx nx ℝ) (ρ : ℝ) :
    misoOptStealthyVar A B C K L R P ρ =
      misoNormalInnovVar C R P / misoAttackGainMz A B C K L ρ := by rfl

/-- **Unique global minimizer of optimal MISO CUSUM expected KLD**: $\sigma_z^{*2} =
\sigma_\gamma^2 / M_z > 0$ uniquely minimizes `misoOptKld` over $\sigma_z^2 > 0$. -/
theorem misoOptKld_min_iff
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ}
    {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ} {R : Matrix (Fin 1) (Fin 1) ℝ}
    {P : Matrix nx nx ℝ} {ρ : ℝ} (Se : Matrix np np ℝ)
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hρ : |ρ| < 1)
    (hSγ : 0 < misoNormalInnovVar C R P) :
    let s_opt := misoOptStealthyVar A B C K L R P ρ
    0 < s_opt ∧
      (∀ s > 0, misoOptKld A B C K L R P ρ s_opt Se ≤ misoOptKld A B C K L R P ρ s Se) ∧
      ∀ s > 0, misoOptKld A B C K L R P ρ s Se = misoOptKld A B C K L R P ρ s_opt Se ↔
        s = s_opt := by
  intro s_opt
  have hMz : 0 < misoAttackGainMz A B C K L ρ := misoAttackGainMz_pos hcalA hρ
  have hρ_sq : ρ ^ 2 < 1 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  have hs_opt : 0 < s_opt := div_pos hSγ hMz
  have hstrict : ∀ {s : ℝ}, 0 < s → s ≠ s_opt →
      misoOptKld A B C K L R P ρ s_opt Se < misoOptKld A B C K L R P ρ s Se := fun {s} hs hne ↦ by
    have hlog_eq : Real.log ((1 - ρ ^ 2) * s / misoNormalInnovVar C R P) -
        Real.log ((1 - ρ ^ 2) * s_opt / misoNormalInnovVar C R P) = Real.log (s / s_opt) := by
      rw [← Real.log_div (div_pos (mul_pos (sub_pos.mpr hρ_sq) hs) hSγ).ne'
        (div_pos (mul_pos (sub_pos.mpr hρ_sq) hs_opt) hSγ).ne']
      congr 1; field_simp [hSγ.ne', (sub_pos.mpr hρ_sq).ne']
    have hlin_eq : (misoAttackGainMz A B C K L ρ * s + (misoWatermarkGainMe A B C K L * Se).trace) /
          misoNormalInnovVar C R P -
        (misoAttackGainMz A B C K L ρ * s_opt + (misoWatermarkGainMe A B C K L * Se).trace) /
          misoNormalInnovVar C R P = s / s_opt - 1 := by
      dsimp only [s_opt]; rw [misoOptStealthyVar_def]; field_simp [hSγ.ne', hMz.ne']; ring
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hs hs_opt)
      (fun h1 ↦ hne ((div_eq_one_iff_eq hs_opt.ne').mp h1))
    rw [misoOptKld_def, misoOptKld_def, misoAttackInnovVar_def, misoAttackInnovVar_def]; linarith
  refine ⟨hs_opt, fun s hs ↦ ?_, fun s hs ↦ ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
  · by_cases h : s = s_opt
    · rw [h]
    · exact (hstrict hs h).le
  · by_contra hne; exact (hstrict hs hne).ne' heq

/-- Stealthy attacker variance
$\sigma_z^{*2} = (\sigma_\gamma^2 - \mathrm{tr}((M_e - B^\top C^\top C B)\Sigma_e)) / M_z$
for the sub-optimal MISO CUSUM test. -/
noncomputable def misoSuboptStealthyVar (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ)
    (R : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix nx nx ℝ) (ρ : ℝ) (Se : Matrix np np ℝ) : ℝ :=
  (misoNormalInnovVar C R P -
    ((misoWatermarkGainMe A B C K L - Bᵀ * Cᵀ * C * B) * Se).trace) /
    misoAttackGainMz A B C K L ρ

/-- Definitional unfolding of `misoSuboptStealthyVar`. -/
theorem misoSuboptStealthyVar_def (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (C : Matrix (Fin 1) nx ℝ) (K : Matrix nx (Fin 1) ℝ) (L : Matrix np nx ℝ)
    (R : Matrix (Fin 1) (Fin 1) ℝ) (P : Matrix nx nx ℝ) (ρ : ℝ) (Se : Matrix np np ℝ) :
    misoSuboptStealthyVar A B C K L R P ρ Se =
      (misoNormalInnovVar C R P -
        ((misoWatermarkGainMe A B C K L - Bᵀ * Cᵀ * C * B) * Se).trace) /
        misoAttackGainMz A B C K L ρ := by rfl

/-- **Sub-optimal MISO CUSUM interior-minimizer regime**: when
$\mathrm{tr}((M_e - B^\top C^\top C B)\Sigma_e) < \sigma_\gamma^2$, `misoSuboptStealthyVar` is
strictly positive and uniquely minimizes `misoSuboptKld` on $(0, \infty)$. -/
theorem misoSuboptKld_min_iff
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ}
    {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ} {R : Matrix (Fin 1) (Fin 1) ℝ}
    {P : Matrix nx nx ℝ} {ρ : ℝ} {Se : Matrix np np ℝ}
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hρ : |ρ| < 1)
    (hSγ : 0 < misoNormalInnovVar C R P) (hSe : Se.PosSemidef)
    (hlt_var : ((misoWatermarkGainMe A B C K L - Bᵀ * Cᵀ * C * B) * Se).trace <
      misoNormalInnovVar C R P) :
    let s_sub := misoSuboptStealthyVar A B C K L R P ρ Se
    0 < s_sub ∧
      (∀ s > 0, misoSuboptKld A B C K L R P ρ s_sub Se ≤ misoSuboptKld A B C K L R P ρ s Se) ∧
      ∀ s > 0, misoSuboptKld A B C K L R P ρ s Se = misoSuboptKld A B C K L R P ρ s_sub Se ↔
        s = s_sub := by
  intro s_sub
  let Mz := misoAttackGainMz A B C K L ρ; let σγ := misoNormalInnovVar C R P
  let c₁ := (misoWatermarkCoreMev A B C K L * Se).trace
  have hMz : 0 < Mz := misoAttackGainMz_pos hcalA hρ; have hσγ_ne : σγ ≠ 0 := hSγ.ne'
  have hc₁ : 0 ≤ c₁ := trace_misoWatermarkCoreMev_mul_nonneg hcalA hSe
  have hc₁_lt : c₁ < σγ := by simpa [c₁, σγ] using hlt_var
  have hs_sub_eq : s_sub = (σγ - c₁) / Mz := by
    dsimp only [s_sub]; rw [misoSuboptStealthyVar_def, misoWatermarkGainMe_sub_direct]
  have hs_sub : 0 < s_sub := hs_sub_eq ▸ div_pos (sub_pos.mpr hc₁_lt) hMz
  have hstrict : ∀ {s : ℝ}, 0 < s → s ≠ s_sub →
      misoSuboptKld A B C K L R P ρ s_sub Se < misoSuboptKld A B C K L R P ρ s Se :=
    fun {s} hs hne ↦ by
      have hsub_at_opt : (misoAttackInnovVar A B C K L ρ s_sub Se -
          (C * B * Se * Bᵀ * Cᵀ) 0 0) / σγ = 1 := by
        rw [misoAttackInnovVar_sub_direct_eq]; change (Mz * s_sub + c₁) / σγ = 1
        rw [hs_sub_eq, mul_div_cancel₀ _ hMz.ne', sub_add_cancel, div_self hσγ_ne]
      have hlin_eq : (Mz * s + (misoWatermarkGainMe A B C K L * Se).trace) / σγ -
          (Mz * s_sub + (misoWatermarkGainMe A B C K L * Se).trace) / σγ =
          (Mz * s + c₁) / σγ - 1 := by
        rw [hs_sub_eq, mul_div_cancel₀ _ hMz.ne']; field_simp [hσγ_ne]; ring
      let u := (Mz * s + c₁) / σγ
      have hu_ne : u ≠ 1 := fun hu1 ↦ hne (by
        have hnum : Mz * s + c₁ = σγ := (div_eq_one_iff_eq hσγ_ne).mp hu1
        rw [hs_sub_eq]; field_simp [hMz.ne']; linarith)
      have hlt := Real.log_lt_sub_one_of_pos
        (div_pos (add_pos_of_pos_of_nonneg (mul_pos hMz hs) hc₁) hSγ) hu_ne
      rw [misoSuboptKld_def, misoSuboptKld_def, hsub_at_opt, Real.log_one,
        misoAttackInnovVar_sub_direct_eq, misoAttackInnovVar_def, misoAttackInnovVar_def]
      change 2⁻¹ * ((Mz * s_sub + (misoWatermarkGainMe A B C K L * Se).trace) / σγ - 1 - 0) <
        2⁻¹ * ((Mz * s + (misoWatermarkGainMe A B C K L * Se).trace) / σγ - 1 - Real.log u)
      linarith
  refine ⟨hs_sub, fun s hs ↦ ?_, fun s hs ↦ ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
  · by_cases h : s = s_sub
    · rw [h]
    · exact (hstrict hs h).le
  · by_contra hne; exact (hstrict hs hne).ne' heq

/-- **Sub-optimal MISO CUSUM monotone-increasing defense regime**: when
$\mathrm{tr}((M_e - B^\top C^\top C B)\Sigma_e) \ge \sigma_\gamma^2$, `misoSuboptKld` is strictly
increasing with respect to $\sigma_z^2 \in (0, \infty)$. -/
theorem strictMonoOn_misoSuboptKld_sigmaZSq_of_le
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {C : Matrix (Fin 1) nx ℝ}
    {K : Matrix nx (Fin 1) ℝ} {L : Matrix np nx ℝ} {R : Matrix (Fin 1) (Fin 1) ℝ}
    {P : Matrix nx nx ℝ} {ρ : ℝ} {Se : Matrix np np ℝ}
    (hcalA : (attackFilterMatrix A B C K L).IsSchurStable) (hρ : |ρ| < 1)
    (hSγ : 0 < misoNormalInnovVar C R P)
    (hle_var : misoNormalInnovVar C R P ≤
      ((misoWatermarkGainMe A B C K L - Bᵀ * Cᵀ * C * B) * Se).trace) :
    StrictMonoOn (fun s ↦ misoSuboptKld A B C K L R P ρ s Se) (Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  let Mz := misoAttackGainMz A B C K L ρ; let σγ := misoNormalInnovVar C R P
  let c₁ := (misoWatermarkCoreMev A B C K L * Se).trace
  have hMz : 0 < Mz := misoAttackGainMz_pos hcalA hρ; have hσγ_ne : σγ ≠ 0 := hSγ.ne'
  have hc₁_ge : σγ ≤ c₁ := by simpa [c₁, σγ] using hle_var
  let x₁ := Mz * s₁ + c₁; let x₂ := Mz * s₂ + c₁
  have hx₁_gt : σγ < x₁ := by linarith [mul_pos hMz hs₁]
  have hx₁_pos : 0 < x₁ := hSγ.trans hx₁_gt
  have hx_lt : x₁ < x₂ := by linarith [mul_lt_mul_of_pos_left hlt hMz]
  have hx₂_pos : 0 < x₂ := hx₁_pos.trans hx_lt
  have hlog_diff : Real.log (x₂ / σγ) - Real.log (x₁ / σγ) = Real.log (x₂ / x₁) := by
    rw [← Real.log_div (div_pos hx₂_pos hSγ).ne' (div_pos hx₁_pos hSγ).ne']
    congr 1; field_simp [hσγ_ne]
  have hlog_lt : Real.log (x₂ / x₁) < Mz * (s₂ - s₁) / x₁ :=
    (Real.log_lt_sub_one_of_pos (div_pos hx₂_pos hx₁_pos)
      ((one_lt_div hx₁_pos |>.mpr hx_lt).ne')).trans_eq (by
        have hx₁_ne : x₁ ≠ 0 := hx₁_pos.ne'
        field_simp [hx₁_ne]; dsimp only [x₁, x₂]; ring)
  have hdiv_lt : Mz * (s₂ - s₁) / x₁ < Mz * (s₂ - s₁) / σγ :=
    div_lt_div_of_pos_left (mul_pos hMz (sub_pos.mpr hlt)) hSγ hx₁_gt
  dsimp only
  rw [misoSuboptKld_def, misoSuboptKld_def, misoAttackInnovVar_sub_direct_eq,
    misoAttackInnovVar_sub_direct_eq, misoAttackInnovVar_def, misoAttackInnovVar_def]
  change 2⁻¹ * ((Mz * s₁ + (misoWatermarkGainMe A B C K L * Se).trace) / σγ - 1 -
      Real.log (x₁ / σγ)) <
    2⁻¹ * ((Mz * s₂ + (misoWatermarkGainMe A B C K L * Se).trace) / σγ - 1 -
      Real.log (x₂ / σγ))
  have hlin_diff : (Mz * s₂ + (misoWatermarkGainMe A B C K L * Se).trace) / σγ -
      (Mz * s₁ + (misoWatermarkGainMe A B C K L * Se).trace) / σγ = Mz * (s₂ - s₁) / σγ := by
    field_simp [hσγ_ne]; ring
  linarith

end AttackerPowerConvexity

end Papers.arxiv_2101_01466

end
