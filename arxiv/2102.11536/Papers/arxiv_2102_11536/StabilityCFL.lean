module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pouria Behnoudfar, Gabriele Loli, Alessandro Reali, Giancarlo Sangalli, Victor M. Calo,
"Explicit high-order generalized-alpha methods for isogeometric analysis of structural dynamics",
arXiv:2102.11536 (v1), https://arxiv.org/abs/2102.11536, DOI: 10.1016/j.cma.2021.114344.
Original paper copyright (c) 2021 Pouria Behnoudfar, Gabriele Loli, Alessandro Reali,
Giancarlo Sangalli, Victor M. Calo, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2102_11536.Defs

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Stability Analysis, Bifurcation Limits, and CFL Conditions

This module formalizes under standard Lean axioms the spectral stability analysis, low-frequency
eigenvalue limits, cubic characteristic polynomials, bifurcation limits, critical CFL limits,
one-parameter dissipation-controlled family, and order-independence of the stability region for the
explicit high-order generalized-$\alpha$ schemes of Behnoudfar et al.

## Main declarations

- `stabilityBlock1`, `stabilityBlock2`, `limitBlock1`, `limitBlock2`,
  `stabilityBlock1_zero`, `stabilityBlock2_zero`,
  `tendsto_stabilityBlock1_zero`, `tendsto_stabilityBlock2_zero`,
  `det_scalar_sub_limitBlock1`, `det_scalar_sub_limitBlock2`, `lowFreqSpectralBound_iff`
- `charPolyBlock1`, `charPolyBlock2`, `two_mul_alpha_mul_det_stabilityBlock1`,
  `two_mul_alpha_mul_det_stabilityBlock2`
- `bifurcationLimit1`, `bifurcationLimit2`, `paramAlpha1`, `paramAlpha2`, `paramBeta1`,
  `paramBeta2`, `charPolyBlock1_at_bifurcationLimit1`, `charPolyBlock2_at_bifurcationLimit2`,
  `bifurcationLimit1_neg_eq_bifurcationLimit2`, `paramAlpha1_neg_eq_paramAlpha2`,
  `charPolyBlock1_neg_roots_at_bifurcation`
- `paramAlpha1_ge_half`, `paramAlpha2_ge_half`, `bifurcationLimit1_bounds`,
  `bifurcationLimit2_bounds`, `bifurcationLimit2_le_diag`, `bifurcationLimit1_neg_le_diag`
- `stabilityLimit1`, `stabilityLimit2`, `exactStabilityLimit1`, `exactStabilityLimit2`,
  `charPolyBlock1_at_stabilityLimit1`, `charPolyBlock2_at_stabilityLimit2`,
  `oneParamFourthOrderParams`, `oneParamHighOrderParams`, `stabilityLimit1_zero`,
  `stabilityLimit2_zero`, `exactStabilityLimit1_zero`, `exactStabilityLimit2_zero`,
  `tendsto_stabilityLimit2_diag`, `exactStabilityLimit2_diag_eq`,
  `tendsto_exactStabilityLimit2_diag`
- `highOrderStageBlock`, `highOrderBifurcationLimit`, `highOrderStabilityLimit`,
  `highOrderExactStabilityLimit`, `orderIndependent_bifurcationLimits`,
  `orderIndependent_stabilityLimits`, `orderIndependent_exactStabilityLimits`,
  `orderIndependent_stageBlocks`

## Source correspondence

- `Explicitrev4.tex` (Section 3.2, Eqs. (20)–(21)):
  `limitBlock1`, `limitBlock2`, `stabilityBlock1_zero`, `stabilityBlock2_zero`,
  `tendsto_stabilityBlock1_zero`, `tendsto_stabilityBlock2_zero`, `det_scalar_sub_limitBlock1`,
  `det_scalar_sub_limitBlock2`, `lowFreqSpectralBound_iff`.
- `Explicitrev4.tex` (Eq. (22)): `charPolyBlock1`, `charPolyBlock2`,
  `two_mul_alpha_mul_det_stabilityBlock1`, `two_mul_alpha_mul_det_stabilityBlock2`.
- `Explicitrev4.tex` (Eqs. (24)–(25), Figure 1, Eq. (35)):
  `bifurcationLimit1`, `bifurcationLimit2`, `paramAlpha1`, `paramAlpha2`, `paramBeta1`,
  `paramBeta2`, `charPolyBlock1_at_bifurcationLimit1`, `charPolyBlock2_at_bifurcationLimit2`,
  `bifurcationLimit1_neg_eq_bifurcationLimit2`, `paramAlpha1_neg_eq_paramAlpha2`,
  `charPolyBlock1_neg_roots_at_bifurcation`, admissibility bounds, `bifurcationLimit2_le_diag`,
  `bifurcationLimit1_neg_le_diag`.
- `Explicitrev4.tex` (Eq. (27), Eq. (36)): `stabilityLimit1`, `stabilityLimit2`,
  `exactStabilityLimit1`, `exactStabilityLimit2`, `charPolyBlock1_at_stabilityLimit1`,
  `charPolyBlock2_at_stabilityLimit2`, `oneParamFourthOrderParams`, `oneParamHighOrderParams`,
  `stabilityLimit1_zero`, `stabilityLimit2_zero`, `exactStabilityLimit1_zero`,
  `exactStabilityLimit2_zero`, `tendsto_stabilityLimit2_diag`, `exactStabilityLimit2_diag_eq`,
  `tendsto_exactStabilityLimit2_diag`, `highOrderExactStabilityLimit`,
  `orderIndependent_bifurcationLimits`, `orderIndependent_stabilityLimits`,
  `orderIndependent_exactStabilityLimits`, `orderIndependent_stageBlocks`.
-/

public section

namespace Papers.arxiv_2102_11536

open scoped Matrix Topology
open Filter

/-! ### 1. Diagonal Amplification Blocks and Low-Frequency Limit ($\Theta \to 0$) -/

/-- First $3 \times 3$ diagonal block $\Lambda_1(\alpha_1, \beta_1, \gamma_1, \Theta)$ of the
amplification matrix in terms of $\Theta = \tau^2 \lambda$. -/
def stabilityBlock1 {R : Type*} [Field R] (alpha1 beta1 gamma1 theta : R) :
    Matrix (Fin 3) (Fin 3) R :=
  alpha1⁻¹ • !![alpha1 - beta1 * theta, alpha1 - beta1 * theta,
                  (1 / 2 : R) * (alpha1 - beta1 * (theta + 2));
                -(gamma1 * theta), alpha1 - gamma1 * theta,
                  alpha1 - gamma1 / 2 * (theta + 2);
                -theta, -theta, alpha1 - 1 - theta / 2]

/-- Definitional unfolding of `stabilityBlock1`. -/
lemma stabilityBlock1_def {R : Type*} [Field R] (alpha1 beta1 gamma1 theta : R) :
    stabilityBlock1 alpha1 beta1 gamma1 theta =
      alpha1⁻¹ • !![alpha1 - beta1 * theta, alpha1 - beta1 * theta,
                      (1 / 2 : R) * (alpha1 - beta1 * (theta + 2));
                    -(gamma1 * theta), alpha1 - gamma1 * theta,
                      alpha1 - gamma1 / 2 * (theta + 2);
                    -theta, -theta, alpha1 - 1 - theta / 2] := by
  unfold stabilityBlock1
  rfl

/-- Second $3 \times 3$ diagonal block $\Lambda_2(\alpha_2, \beta_2, \gamma_2, \Theta)$ of the
amplification matrix in terms of $\Theta = \tau^2 \lambda$. -/
def stabilityBlock2 {R : Type*} [Field R] (alpha2 beta2 gamma2 theta : R) :
    Matrix (Fin 3) (Fin 3) R :=
  alpha2⁻¹ • !![alpha2 - beta2 * theta, alpha2, alpha2 / 2 - beta2;
                -(gamma2 * theta), alpha2, alpha2 - gamma2;
                -theta, 0, alpha2 - 1]

/-- Definitional unfolding of `stabilityBlock2`. -/
lemma stabilityBlock2_def {R : Type*} [Field R] (alpha2 beta2 gamma2 theta : R) :
    stabilityBlock2 alpha2 beta2 gamma2 theta =
      alpha2⁻¹ • !![alpha2 - beta2 * theta, alpha2, alpha2 / 2 - beta2;
                    -(gamma2 * theta), alpha2, alpha2 - gamma2;
                    -theta, 0, alpha2 - 1] := by
  unfold stabilityBlock2
  rfl

/-- Low-frequency limit ($\Theta = \tau^2 \lambda \to 0$) of the first diagonal block
$\Lambda_1$. -/
def limitBlock1 {R : Type*} [Field R] (alpha1 beta1 gamma1 : R) :
    Matrix (Fin 3) (Fin 3) R :=
  !![1, 1, 1 / 2 - beta1 / alpha1;
     0, 1, 1 - gamma1 / alpha1;
     0, 0, 1 - 1 / alpha1]

/-- Definitional unfolding of `limitBlock1`. -/
lemma limitBlock1_def {R : Type*} [Field R] (alpha1 beta1 gamma1 : R) :
    limitBlock1 alpha1 beta1 gamma1 =
      !![1, 1, 1 / 2 - beta1 / alpha1;
         0, 1, 1 - gamma1 / alpha1;
         0, 0, 1 - 1 / alpha1] := by
  unfold limitBlock1
  rfl

/-- Low-frequency limit ($\Theta = \tau^2 \lambda \to 0$) of the second diagonal block
$\Lambda_2$. -/
def limitBlock2 {R : Type*} [Field R] (alpha2 beta2 gamma2 : R) :
    Matrix (Fin 3) (Fin 3) R :=
  !![1, 1, 1 / 2 - beta2 / alpha2;
     0, 1, 1 - gamma2 / alpha2;
     0, 0, 1 - 1 / alpha2]

/-- Definitional unfolding of `limitBlock2`. -/
lemma limitBlock2_def {R : Type*} [Field R] (alpha2 beta2 gamma2 : R) :
    limitBlock2 alpha2 beta2 gamma2 =
      !![1, 1, 1 / 2 - beta2 / alpha2;
         0, 1, 1 - gamma2 / alpha2;
         0, 0, 1 - 1 / alpha2] := by
  unfold limitBlock2
  rfl

/-- Evaluating `stabilityBlock1` at $\Theta = 0$ yields `limitBlock1` whenever $\alpha_1 \ne 0$. -/
theorem stabilityBlock1_zero {R : Type*} [Field R] [CharZero R] {alpha1 : R} (halpha : alpha1 ≠ 0)
    (beta1 gamma1 : R) :
    stabilityBlock1 alpha1 beta1 gamma1 0 = limitBlock1 alpha1 beta1 gamma1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stabilityBlock1, limitBlock1, div_eq_inv_mul] <;>
    field_simp [halpha]

/-- Evaluating `stabilityBlock2` at $\Theta = 0$ yields `limitBlock2` whenever $\alpha_2 \ne 0$. -/
theorem stabilityBlock2_zero {R : Type*} [Field R] {alpha2 : R} (halpha : alpha2 ≠ 0)
    (beta2 gamma2 : R) :
    stabilityBlock2 alpha2 beta2 gamma2 0 = limitBlock2 alpha2 beta2 gamma2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stabilityBlock2, limitBlock2, div_eq_inv_mul] <;>
    field_simp [halpha]

/-- Topological low-frequency limit $\lim_{\Theta \to 0} \Lambda_1(\alpha_1, \beta_1, \gamma_1,
\Theta) = \Lambda_1^{(0)}$ whenever $\alpha_1 \ne 0$ (`Explicitrev4.tex`, `\label{sec:anal}`,
`\label{eq:zero}`, line 426). -/
theorem tendsto_stabilityBlock1_zero {R : Type*} [Field R] [CharZero R]
    [TopologicalSpace R] [IsTopologicalRing R] {alpha1 : R} (halpha : alpha1 ≠ 0)
    (beta1 gamma1 : R) :
    Tendsto (stabilityBlock1 alpha1 beta1 gamma1) (nhds 0)
      (nhds (limitBlock1 alpha1 beta1 gamma1)) := by
  have hcont : Continuous (stabilityBlock1 alpha1 beta1 gamma1) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [stabilityBlock1, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one] <;>
      fun_prop
  simpa [stabilityBlock1_zero halpha beta1 gamma1] using hcont.tendsto 0

/-- Topological low-frequency limit $\lim_{\Theta \to 0} \Lambda_2(\alpha_2, \beta_2, \gamma_2,
\Theta) = \Lambda_2^{(0)}$ whenever $\alpha_2 \ne 0$ (`Explicitrev4.tex`, `\label{sec:anal}`,
`\label{eq:zero}`, line 426). -/
theorem tendsto_stabilityBlock2_zero {R : Type*} [Field R]
    [TopologicalSpace R] [IsTopologicalRing R] {alpha2 : R} (halpha : alpha2 ≠ 0)
    (beta2 gamma2 : R) :
    Tendsto (stabilityBlock2 alpha2 beta2 gamma2) (nhds 0)
      (nhds (limitBlock2 alpha2 beta2 gamma2)) := by
  have hcont : Continuous (stabilityBlock2 alpha2 beta2 gamma2) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [stabilityBlock2, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one] <;>
      fun_prop
  simpa [stabilityBlock2_zero halpha beta2 gamma2] using hcont.tendsto 0

/-- Characteristic polynomial factorization $\det(\mu I - \Lambda_1^{(0)}) =
(\mu - 1)^2 (\mu - (1 - 1/\alpha_1))$ in the low-frequency limit $\Theta \to 0$. -/
theorem det_scalar_sub_limitBlock1 {R : Type*} [Field R] (alpha1 beta1 gamma1 mu : R) :
    Matrix.det (Matrix.scalar (Fin 3) mu - limitBlock1 alpha1 beta1 gamma1) =
      (mu - 1) ^ 2 * (mu - (1 - 1 / alpha1)) := by
  have hdet : Matrix.det (Matrix.scalar (Fin 3) mu - limitBlock1 alpha1 beta1 gamma1) =
      mu ^ 3 - (3 - 1 / alpha1) * mu ^ 2 + (3 - 2 / alpha1) * mu - (1 - 1 / alpha1) := by
    simp [Matrix.det_fin_three, limitBlock1]
    ring
  rw [hdet]
  ring

/-- Characteristic polynomial factorization $\det(\mu I - \Lambda_2^{(0)}) =
(\mu - 1)^2 (\mu - (1 - 1/\alpha_2))$ in the low-frequency limit $\Theta \to 0$. -/
theorem det_scalar_sub_limitBlock2 {R : Type*} [Field R] (alpha2 beta2 gamma2 mu : R) :
    Matrix.det (Matrix.scalar (Fin 3) mu - limitBlock2 alpha2 beta2 gamma2) =
      (mu - 1) ^ 2 * (mu - (1 - 1 / alpha2)) := by
  have hdet : Matrix.det (Matrix.scalar (Fin 3) mu - limitBlock2 alpha2 beta2 gamma2) =
      mu ^ 3 - (3 - 1 / alpha2) * mu ^ 2 + (3 - 2 / alpha2) * mu - (1 - 1 / alpha2) := by
    simp [Matrix.det_fin_three, limitBlock2]
    ring
  rw [hdet]
  ring

/-- Characteristic polynomial factorization of the $6 \times 6$ block upper-triangular
low-frequency limit matrix (`Explicitrev4.tex`, `\label{eq:t0}`, line 446): for any upper
off-diagonal coupling block $\Xi$, $\det(\mu I - \mathrm{fromBlocks}(\Lambda_1^{(0)}, \Xi, 0,
\Lambda_2^{(0)})) = (\mu - 1)^4 (\mu - (1 - 1/\alpha_1)) (\mu - (1 - 1/\alpha_2))$. -/
theorem det_scalar_sub_limitBlock_fromBlocks {R : Type*} [Field R]
    (alpha1 beta1 gamma1 alpha2 beta2 gamma2 mu : R) (Xi : Matrix (Fin 3) (Fin 3) R) :
    Matrix.det (Matrix.scalar (Fin 3 ⊕ Fin 3) mu -
      Matrix.fromBlocks (limitBlock1 alpha1 beta1 gamma1) Xi 0
        (limitBlock2 alpha2 beta2 gamma2)) =
      (mu - 1) ^ 4 * (mu - (1 - 1 / alpha1)) * (mu - (1 - 1 / alpha2)) := by
  have hdiag : Matrix.scalar (Fin 3 ⊕ Fin 3) mu =
      Matrix.fromBlocks (Matrix.scalar (Fin 3) mu) 0 0 (Matrix.scalar (Fin 3) mu) := by
    rw [Matrix.scalar_apply, Matrix.scalar_apply, Matrix.fromBlocks_diagonal]
    congr 1
    ext x
    cases x <;> rfl
  rw [hdiag, sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
  simp only [zero_add, neg_zero]
  rw [← sub_eq_add_neg, ← sub_eq_add_neg,
    Matrix.det_fromBlocks_zero₂₁, det_scalar_sub_limitBlock1, det_scalar_sub_limitBlock2]
  ring

/-- Low-frequency spectral radius condition: for $\alpha > 0$, the spurious eigenvalue
$1 - 1/\alpha$ satisfies $|1 - 1/\alpha| \le 1$ if and only if $\alpha \ge 1/2$. -/
theorem lowFreqSpectralBound_iff {alpha : ℝ} (halpha : 0 < alpha) :
    |1 - 1 / alpha| ≤ 1 ↔ 1 / 2 ≤ alpha := by
  rw [abs_le]
  constructor
  · rintro ⟨h1, _⟩
    have hinv : 1 / alpha ≤ 2 := by linarith
    rw [div_le_iff₀ halpha] at hinv
    linarith
  · intro hhalf
    have hpos : 0 < 1 / alpha := one_div_pos.mpr halpha
    have hle : 1 / alpha ≤ 2 := by
      rw [div_le_iff₀ halpha]
      linarith
    constructor <;> linarith

/-! ### 2. Characteristic Polynomials of the Diagonal Blocks -/

/-- Explicit scaled cubic characteristic polynomial $2\alpha_1 \det(\lambda I - \Lambda_1)$ of
the first diagonal block $\Lambda_1$. -/
def charPolyBlock1 {R : Type*} [CommRing R] (alpha1 beta1 gamma1 theta lam : R) : R :=
  2 * alpha1 * lam ^ 3 +
    lam ^ 2 * (theta * (2 * beta1 + 2 * gamma1 + 1) - 6 * alpha1 + 2) +
    lam * (theta * (-4 * beta1 - 2 * gamma1 + 1) + 6 * alpha1 - 4) +
    (2 * beta1 * theta - 2 * alpha1 + 2)

/-- Definitional unfolding of `charPolyBlock1`. -/
lemma charPolyBlock1_def {R : Type*} [CommRing R] (alpha1 beta1 gamma1 theta lam : R) :
    charPolyBlock1 alpha1 beta1 gamma1 theta lam =
      2 * alpha1 * lam ^ 3 +
        lam ^ 2 * (theta * (2 * beta1 + 2 * gamma1 + 1) - 6 * alpha1 + 2) +
        lam * (theta * (-4 * beta1 - 2 * gamma1 + 1) + 6 * alpha1 - 4) +
        (2 * beta1 * theta - 2 * alpha1 + 2) := by
  unfold charPolyBlock1
  rfl

/-- Explicit scaled cubic characteristic polynomial $2\alpha_2 \det(\lambda I - \Lambda_2)$ of
the second diagonal block $\Lambda_2$. -/
def charPolyBlock2 {R : Type*} [CommRing R] (alpha2 beta2 gamma2 theta lam : R) : R :=
  2 * alpha2 * lam ^ 3 +
    lam ^ 2 * (2 * theta * beta2 - 6 * alpha2 + 2) +
    lam * (theta * (-4 * beta2 + 2 * gamma2 + 1) + 6 * alpha2 - 4) +
    (theta * (2 * beta2 + 1 - 2 * gamma2) - 2 * alpha2 + 2)

/-- Definitional unfolding of `charPolyBlock2`. -/
lemma charPolyBlock2_def {R : Type*} [CommRing R] (alpha2 beta2 gamma2 theta lam : R) :
    charPolyBlock2 alpha2 beta2 gamma2 theta lam =
      2 * alpha2 * lam ^ 3 +
        lam ^ 2 * (2 * theta * beta2 - 6 * alpha2 + 2) +
        lam * (theta * (-4 * beta2 + 2 * gamma2 + 1) + 6 * alpha2 - 4) +
        (theta * (2 * beta2 + 1 - 2 * gamma2) - 2 * alpha2 + 2) := by
  unfold charPolyBlock2
  rfl

/-- Exact determinant identity $2\alpha_1 \det(\lambda I - \Lambda_1) = \mathrm{charPolyBlock1}$
for $\alpha_1 \ne 0$. -/
theorem two_mul_alpha_mul_det_stabilityBlock1 {R : Type*} [Field R] [CharZero R] {alpha1 : R}
    (halpha : alpha1 ≠ 0) (beta1 gamma1 theta lam : R) :
    2 * alpha1 * Matrix.det (Matrix.scalar (Fin 3) lam -
      stabilityBlock1 alpha1 beta1 gamma1 theta) =
      charPolyBlock1 alpha1 beta1 gamma1 theta lam := by
  simp [Matrix.det_fin_three, stabilityBlock1, charPolyBlock1]
  field_simp [halpha]
  ring

/-- Exact determinant identity $2\alpha_2 \det(\lambda I - \Lambda_2) = \mathrm{charPolyBlock2}$
for $\alpha_2 \ne 0$. -/
theorem two_mul_alpha_mul_det_stabilityBlock2 {R : Type*} [Field R] [CharZero R] {alpha2 : R}
    (halpha : alpha2 ≠ 0) (beta2 gamma2 theta lam : R) :
    2 * alpha2 * Matrix.det (Matrix.scalar (Fin 3) lam -
      stabilityBlock2 alpha2 beta2 gamma2 theta) =
      charPolyBlock2 alpha2 beta2 gamma2 theta lam := by
  simp [Matrix.det_fin_three, stabilityBlock2, charPolyBlock2]
  field_simp [halpha]
  ring

/-! ### 3. Bifurcation Limits, Algorithmic Parameters, and Exact Factorizations -/

/-- Bifurcation limit $\Omega_{b1}(\rho_{b1}, \rho_{s1}) =
2 - 2\rho_{b1} - \rho_{s1} + \rho_{s1} \rho_{b1}^2$ for the first block. -/
def bifurcationLimit1 {R : Type*} [Ring R] (rhob rhos : R) : R :=
  2 - 2 * rhob - rhos + rhos * rhob ^ 2

/-- Definitional unfolding of `bifurcationLimit1`. -/
lemma bifurcationLimit1_def {R : Type*} [Ring R] (rhob rhos : R) :
    bifurcationLimit1 rhob rhos = 2 - 2 * rhob - rhos + rhos * rhob ^ 2 := by
  unfold bifurcationLimit1
  rfl

/-- Bifurcation limit $\Omega_{b2}(\rho_{b2}, \rho_{s2}) =
2 + 2\rho_{b2} + \rho_{s2} - \rho_{s2} \rho_{b2}^2$ for the second block. -/
def bifurcationLimit2 {R : Type*} [Ring R] (rhob rhos : R) : R :=
  2 + 2 * rhob + rhos - rhos * rhob ^ 2

/-- Definitional unfolding of `bifurcationLimit2`. -/
lemma bifurcationLimit2_def {R : Type*} [Ring R] (rhob rhos : R) :
    bifurcationLimit2 rhob rhos = 2 + 2 * rhob + rhos - rhos * rhob ^ 2 := by
  unfold bifurcationLimit2
  rfl

/-- Inertial parameter $\alpha_1(\rho_{b1}, \rho_{s1}) =
\frac{2 - (1 + \rho_{b1})\rho_{s1}}{(-1 + \rho_{b1})(-1 + \rho_{s1})}$. -/
def paramAlpha1 {R : Type*} [Field R] (rhob rhos : R) : R :=
  (2 - (1 + rhob) * rhos) / ((-1 + rhob) * (-1 + rhos))

/-- Definitional unfolding of `paramAlpha1`. -/
lemma paramAlpha1_def {R : Type*} [Field R] (rhob rhos : R) :
    paramAlpha1 rhob rhos = (2 - (1 + rhob) * rhos) / ((-1 + rhob) * (-1 + rhos)) := by
  unfold paramAlpha1
  rfl

/-- Inertial parameter $\alpha_2(\rho_{b2}, \rho_{s2}) =
\frac{2 + (1 - \rho_{b2})\rho_{s2}}{(1 + \rho_{b2})(1 + \rho_{s2})}$. -/
def paramAlpha2 {R : Type*} [Field R] (rhob rhos : R) : R :=
  (2 + (1 - rhob) * rhos) / ((1 + rhob) * (1 + rhos))

/-- Definitional unfolding of `paramAlpha2`. -/
lemma paramAlpha2_def {R : Type*} [Field R] (rhob rhos : R) :
    paramAlpha2 rhob rhos = (2 + (1 - rhob) * rhos) / ((1 + rhob) * (1 + rhos)) := by
  unfold paramAlpha2
  rfl

/-- Displacement correction parameter $\beta_1(\rho_{b1}, \rho_{s1})$ for the first block. -/
def paramBeta1 {R : Type*} [Field R] (rhob rhos : R) : R :=
  ((1 + rhob) * (-1 + rhob * rhos) ^ 2) /
    ((-1 + rhob) ^ 2 * (-1 + rhos) * (-2 + rhos + rhob * rhos))

/-- Definitional unfolding of `paramBeta1`. -/
lemma paramBeta1_def {R : Type*} [Field R] (rhob rhos : R) :
    paramBeta1 rhob rhos =
      ((1 + rhob) * (-1 + rhob * rhos) ^ 2) /
        ((-1 + rhob) ^ 2 * (-1 + rhos) * (-2 + rhos + rhob * rhos)) := by
  unfold paramBeta1
  rfl

/-- Displacement correction parameter $\beta_2(\rho_{b2}, \rho_{s2})$ for the second block. -/
def paramBeta2 {R : Type*} [Field R] (rhob rhos : R) : R :=
  (-5 - 3 * rhob - 4 * rhos + 2 * rhob * rhos + 2 * rhob ^ 2 * rhos -
      rhos ^ 2 + rhob * rhos ^ 2) /
    ((1 + rhob) ^ 2 * (-2 - 3 * rhos + rhob * rhos - rhos ^ 2 + rhob * rhos ^ 2))

/-- Definitional unfolding of `paramBeta2`. -/
lemma paramBeta2_def {R : Type*} [Field R] (rhob rhos : R) :
    paramBeta2 rhob rhos =
      (-5 - 3 * rhob - 4 * rhos + 2 * rhob * rhos + 2 * rhob ^ 2 * rhos -
          rhos ^ 2 + rhob * rhos ^ 2) /
        ((1 + rhob) ^ 2 * (-2 - 3 * rhos + rhob * rhos - rhos ^ 2 + rhob * rhos ^ 2)) := by
  unfold paramBeta2
  rfl

/-- **Exact bifurcation polynomial factorization for Block 1**: at $\Theta = \Omega_{b1}$ and
$\gamma_1 = \alpha_1 - 1/2$ ($\alpha_{f1} = 1$), `charPolyBlock1` factors identically as
$2\alpha_1 (\lambda - \rho_{b1})^2 (\lambda - \rho_{s1})$. -/
theorem charPolyBlock1_at_bifurcationLimit1 {R : Type*} [Field R] [CharZero R] {rhob1 rhos1 : R}
    (hb : rhob1 ≠ 1) (hs : rhos1 ≠ 1) (hnum : 2 - (1 + rhob1) * rhos1 ≠ 0) (lam : R) :
    let alpha1 := paramAlpha1 rhob1 rhos1
    let beta1 := paramBeta1 rhob1 rhos1
    charPolyBlock1 alpha1 beta1 (alpha1 - 1 / 2) (bifurcationLimit1 rhob1 rhos1) lam =
      2 * alpha1 * (lam - rhob1) ^ 2 * (lam - rhos1) := by
  have hb' : -1 + rhob1 ≠ 0 := by
    intro h
    apply hb
    linear_combination h
  have hs' : -1 + rhos1 ≠ 0 := by
    intro h
    apply hs
    linear_combination h
  have hden : -2 + rhos1 + rhob1 * rhos1 ≠ 0 := by
    intro h
    apply hnum
    linear_combination -h
  dsimp only
  simp only [charPolyBlock1, paramAlpha1, paramBeta1, bifurcationLimit1]
  field_simp [hb', hs', hden]
  ring

/-- **Exact bifurcation polynomial factorization for Block 2**: at $\Theta = \Omega_{b2}$ and
$\gamma_2 = \alpha_2 + 1/2$ ($\alpha_{f2} = 0$), `charPolyBlock2` factors identically as
$2\alpha_2 (\lambda + \rho_{b2})^2 (\lambda + \rho_{s2})$. -/
theorem charPolyBlock2_at_bifurcationLimit2 {R : Type*} [Field R] [CharZero R] {rhob2 rhos2 : R}
    (hb : 1 + rhob2 ≠ 0) (hs : 1 + rhos2 ≠ 0) (hnum : 2 + (1 - rhob2) * rhos2 ≠ 0) (lam : R) :
    let alpha2 := paramAlpha2 rhob2 rhos2
    let beta2 := paramBeta2 rhob2 rhos2
    charPolyBlock2 alpha2 beta2 (alpha2 + 1 / 2) (bifurcationLimit2 rhob2 rhos2) lam =
      2 * alpha2 * (lam + rhob2) ^ 2 * (lam + rhos2) := by
  have hfac : -2 - 3 * rhos2 + rhob2 * rhos2 - rhos2 ^ 2 + rhob2 * rhos2 ^ 2 =
      -((1 + rhos2) * (2 + (1 - rhob2) * rhos2)) := by ring
  dsimp only
  simp only [charPolyBlock2, paramAlpha2, paramBeta2, bifurcationLimit2]
  rw [hfac]
  field_simp [hb, hs, hnum]
  ring

/-- Sign-duality identity between the Block-1 and Block-2 bifurcation limits:
$\Omega_{b1}(-\rho_b, -\rho_s) = \Omega_{b2}(\rho_b, \rho_s)$. -/
theorem bifurcationLimit1_neg_eq_bifurcationLimit2 {R : Type*} [CommRing R] (rhob rhos : R) :
    bifurcationLimit1 (-rhob) (-rhos) = bifurcationLimit2 rhob rhos := by
  rw [bifurcationLimit1_def, bifurcationLimit2_def]
  ring

/-- Sign-duality identity between the Block-1 and Block-2 inertial parameters:
$\alpha_1(-\rho_b, -\rho_s) = \alpha_2(\rho_b, \rho_s)$. -/
theorem paramAlpha1_neg_eq_paramAlpha2 {R : Type*} [Field R] (rhob rhos : R) :
    paramAlpha1 (-rhob) (-rhos) = paramAlpha2 rhob rhos := by
  rw [paramAlpha1_def, paramAlpha2_def]
  have hnum : 2 - (1 + -rhob) * -rhos = 2 + (1 - rhob) * rhos := by ring
  have hden : (-1 + -rhob) * (-1 + -rhos) = (1 + rhob) * (1 + rhos) := by ring
  rw [hnum, hden]

/-- **Sign-dual Block-1 bifurcation factorization**: under the sign-negated parameters
$(-\rho_{b1}, -\rho_{s1})$ (matching eq. `\label{eq:root}`, line 473, and Figures 1–2
`rho1var.pdf`, `rho2var.pdf`, `rhon.pdf`, where $\Omega_{b1}$ coincides with $\Omega_{b2}$),
evaluating `charPolyBlock1` at $\Theta = \Omega_{b1}(-\rho_{b1}, -\rho_{s1}) =
\Omega_{b2}(\rho_{b1}, \rho_{s1})$ with $\gamma_1 = \alpha_1 - 1/2$ yields the negative-root
factorization $2\alpha_1 (\lambda + \rho_{b1})^2 (\lambda + \rho_{s1})$. -/
theorem charPolyBlock1_neg_roots_at_bifurcation {R : Type*} [Field R] [CharZero R]
    {rhob1 rhos1 : R} (hb : 1 + rhob1 ≠ 0) (hs : 1 + rhos1 ≠ 0)
    (hnum : 2 + (1 - rhob1) * rhos1 ≠ 0) (lam : R) :
    let alpha1 := paramAlpha1 (-rhob1) (-rhos1)
    let beta1 := paramBeta1 (-rhob1) (-rhos1)
    charPolyBlock1 alpha1 beta1 (alpha1 - 1 / 2)
        (bifurcationLimit1 (-rhob1) (-rhos1)) lam =
      2 * alpha1 * (lam + rhob1) ^ 2 * (lam + rhos1) := by
  have hb' : -rhob1 ≠ 1 := by
    intro h
    apply hb
    linear_combination -h
  have hs' : -rhos1 ≠ 1 := by
    intro h
    apply hs
    linear_combination -h
  have hnum' : 2 - (1 + -rhob1) * -rhos1 ≠ 0 := by
    convert hnum using 1
    ring
  simpa [sub_neg_eq_add] using charPolyBlock1_at_bifurcationLimit1 hb' hs' hnum' lam

/-- Admissibility bound $\alpha_1 \ge 1/2$ for $0 \le \rho_s \le \rho_b < 1$. -/
theorem paramAlpha1_ge_half {rhob rhos : ℝ} (hs0 : 0 ≤ rhos) (hsb : rhos ≤ rhob)
    (hb1 : rhob < 1) :
    1 / 2 ≤ paramAlpha1 rhob rhos := by
  rw [paramAlpha1_def]
  have hden : 0 < (-1 + rhob) * (-1 + rhos) := by nlinarith
  rw [le_div_iff₀ hden]
  nlinarith

/-- Admissibility bound $\alpha_2 \ge 1/2$ for $0 \le \rho_s \le \rho_b < 1$. -/
theorem paramAlpha2_ge_half {rhob rhos : ℝ} (hs0 : 0 ≤ rhos) (hsb : rhos ≤ rhob)
    (hb1 : rhob < 1) :
    1 / 2 ≤ paramAlpha2 rhob rhos := by
  rw [paramAlpha2_def]
  have hden : 0 < (1 + rhob) * (1 + rhos) := by nlinarith
  rw [le_div_iff₀ hden]
  nlinarith

/-- Bifurcation limit bounds $0 \le \Omega_{b1}(\rho_b, \rho_s) \le 2$ for
$0 \le \rho_s \le \rho_b < 1$. -/
theorem bifurcationLimit1_bounds {rhob rhos : ℝ} (hs0 : 0 ≤ rhos) (hsb : rhos ≤ rhob)
    (hb1 : rhob < 1) :
    0 ≤ bifurcationLimit1 rhob rhos ∧ bifurcationLimit1 rhob rhos ≤ 2 := by
  rw [bifurcationLimit1_def]
  constructor
  · have hfac : 2 - 2 * rhob - rhos + rhos * rhob ^ 2 =
        (1 - rhob) * (2 - rhos * (1 + rhob)) := by ring
    have hprod : rhos * (1 + rhob) ≤ 2 := by nlinarith
    rw [hfac]
    nlinarith
  · nlinarith [sq_nonneg rhob]

/-- Bifurcation limit bounds $2 \le \Omega_{b2}(\rho_b, \rho_s) \le 4$ for
$0 \le \rho_s \le \rho_b < 1$. -/
theorem bifurcationLimit2_bounds {rhob rhos : ℝ} (hs0 : 0 ≤ rhos) (hsb : rhos ≤ rhob)
    (hb1 : rhob < 1) :
    2 ≤ bifurcationLimit2 rhob rhos ∧ bifurcationLimit2 rhob rhos ≤ 4 := by
  rw [bifurcationLimit2_def]
  constructor
  · nlinarith [sq_nonneg rhob]
  · have hdiff : 4 - (2 + 2 * rhob + rhos - rhos * rhob ^ 2) =
        (1 - rhob) ^ 2 + (1 - rhos) * (1 - rhob ^ 2) := by ring
    have hnonneg : 0 ≤ (1 - rhob) ^ 2 + (1 - rhos) * (1 - rhob ^ 2) := by
      nlinarith [sq_nonneg (1 - rhob)]
    linarith

/-- For $0 \le \rho_s \le \rho_b \le 1$, the second bifurcation limit is maximized along the
diagonal $\rho_s = \rho_b$: $\Omega_{b2}(\rho_b, \rho_s) \le \Omega_{b2}(\rho_b, \rho_b)$. -/
theorem bifurcationLimit2_le_diag {rhob rhos : ℝ} (hs0 : 0 ≤ rhos) (hsb : rhos ≤ rhob)
    (hb1 : rhob ≤ 1) :
    bifurcationLimit2 rhob rhos ≤ bifurcationLimit2 rhob rhob := by
  have hb0 : 0 ≤ rhob := le_trans hs0 hsb
  have h1 : 0 ≤ (1 - rhob) * (1 + rhob) := mul_nonneg (by linarith) (by linarith)
  have hnonneg : 0 ≤ (rhob - rhos) * ((1 - rhob) * (1 + rhob)) := mul_nonneg (by linarith) h1
  have hdiff : bifurcationLimit2 rhob rhob - bifurcationLimit2 rhob rhos =
      (rhob - rhos) * ((1 - rhob) * (1 + rhob)) := by
    rw [bifurcationLimit2_def, bifurcationLimit2_def]
    ring
  linarith

/-- For $0 \le \rho_s \le \rho_b \le 1$, the sign-dual first bifurcation limit is maximized along
the diagonal $\rho_s = \rho_b$:
$\Omega_{b1}(-\rho_b, -\rho_s) \le \Omega_{b1}(-\rho_b, -\rho_b)$. -/
theorem bifurcationLimit1_neg_le_diag {rhob rhos : ℝ} (hs0 : 0 ≤ rhos) (hsb : rhos ≤ rhob)
    (hb1 : rhob ≤ 1) :
    bifurcationLimit1 (-rhob) (-rhos) ≤ bifurcationLimit1 (-rhob) (-rhob) := by
  simpa only [bifurcationLimit1_neg_eq_bifurcationLimit2] using
    bifurcationLimit2_le_diag hs0 hsb hb1

/-! ### 4. Critical Stability Limits and One-Parameter Family -/

/-- Critical stability limit $\Omega_{s1}(\rho_{b1}, \rho_{s1})$ for the first block. -/
def stabilityLimit1 {R : Type*} [Field R] (rhob rhos : R) : R :=
  (4 * (1 - rhob) * (2 - rhob * rhos - rhos) * (3 + rhob - rhos - 3 * rhob * rhos)) /
    (2 * (5 - rhob ^ 2) + (5 - 13 * rhob - rhob ^ 2 - rhob ^ 3) * rhos -
      (1 + rhob) ^ 3 * rhos ^ 2)

/-- Definitional unfolding of `stabilityLimit1`. -/
lemma stabilityLimit1_def {R : Type*} [Field R] (rhob rhos : R) :
    stabilityLimit1 rhob rhos =
      (4 * (1 - rhob) * (2 - rhob * rhos - rhos) * (3 + rhob - rhos - 3 * rhob * rhos)) /
        (2 * (5 - rhob ^ 2) + (5 - 13 * rhob - rhob ^ 2 - rhob ^ 3) * rhos -
          (1 + rhob) ^ 3 * rhos ^ 2) := by
  unfold stabilityLimit1
  rfl

/-- Critical stability limit $\Omega_{s2}(\rho_{b2}, \rho_{s2})$ for the second block. -/
def stabilityLimit2 {R : Type*} [Field R] (rhob rhos : R) : R :=
  (4 * (1 + rhob) * (2 - rhob * rhos + rhos) * (3 - rhob + rhos - 3 * rhob * rhos)) /
    (2 * (5 - rhob ^ 2) + (5 - 13 * rhob - rhob ^ 2 + rhob ^ 3) * rhos -
      (1 - rhob) ^ 3 * rhos ^ 2)

/-- Definitional unfolding of `stabilityLimit2`. -/
lemma stabilityLimit2_def {R : Type*} [Field R] (rhob rhos : R) :
    stabilityLimit2 rhob rhos =
      (4 * (1 + rhob) * (2 - rhob * rhos + rhos) * (3 - rhob + rhos - 3 * rhob * rhos)) /
        (2 * (5 - rhob ^ 2) + (5 - 13 * rhob - rhob ^ 2 + rhob ^ 3) * rhos -
          (1 - rhob) ^ 3 * rhos ^ 2) := by
  unfold stabilityLimit2
  rfl

/-- At $\lambda_1 = 1$ with $\gamma_1 = \alpha_1 - 1/2$, `charPolyBlock1` evaluates identically to
$2\Theta$. -/
theorem charPolyBlock1_at_one {R : Type*} [Field R] [CharZero R] (alpha1 beta1 theta : R) :
    charPolyBlock1 alpha1 beta1 (alpha1 - 1 / 2) theta 1 = 2 * theta := by
  simp only [charPolyBlock1]
  ring

/-- At $\lambda_2 = 1$ with $\gamma_2 = \alpha_2 + 1/2$, `charPolyBlock2` evaluates identically to
$2\Theta$. -/
theorem charPolyBlock2_at_one {R : Type*} [Field R] [CharZero R] (alpha2 beta2 theta : R) :
    charPolyBlock2 alpha2 beta2 (alpha2 + 1 / 2) theta 1 = 2 * theta := by
  simp only [charPolyBlock2]
  ring

/-- Exact critical stability limit $\Omega_{s1}^{\mathrm{exact}}(\rho_{b1}, \rho_{s1})$ solving
$\mathrm{charPolyBlock1}(\alpha_1, \beta_1, \alpha_1 - 1/2, \Theta, -1) = 0$
(`Explicitrev4.tex`, line 515; agrees with `stabilityLimit1` when $\rho_{s1} = 0$, whereas line
520 prints opposite signs on the $\rho_{s1}$ and $\rho_{s1}^2$ denominator terms). -/
def exactStabilityLimit1 {R : Type*} [Field R] (rhob rhos : R) : R :=
  (4 * (1 - rhob) * (2 - rhob * rhos - rhos) * (3 + rhob - rhos - 3 * rhob * rhos)) /
    (2 * (5 - rhob ^ 2) - (5 + 13 * rhob - rhob ^ 2 - rhob ^ 3) * rhos +
      (1 + rhob) ^ 3 * rhos ^ 2)

/-- Definitional unfolding of `exactStabilityLimit1`. -/
lemma exactStabilityLimit1_def {R : Type*} [Field R] (rhob rhos : R) :
    exactStabilityLimit1 rhob rhos =
      (4 * (1 - rhob) * (2 - rhob * rhos - rhos) * (3 + rhob - rhos - 3 * rhob * rhos)) /
        (2 * (5 - rhob ^ 2) - (5 + 13 * rhob - rhob ^ 2 - rhob ^ 3) * rhos +
          (1 + rhob) ^ 3 * rhos ^ 2) := by
  unfold exactStabilityLimit1
  rfl

/-- Exact critical stability limit $\Omega_{s2}^{\mathrm{exact}}(\rho_{b2}, \rho_{s2})$ solving
$\mathrm{charPolyBlock2}(\alpha_2, \beta_2, \alpha_2 + 1/2, \Theta, -1) = 0$
(`Explicitrev4.tex`, line 515; differs from `stabilityLimit2` in line 522 only by the sign of
the final denominator term $+(1 - \rho_{b2})^3 \rho_{s2}^2$). -/
def exactStabilityLimit2 {R : Type*} [Field R] (rhob rhos : R) : R :=
  (4 * (1 + rhob) * (2 - rhob * rhos + rhos) * (3 - rhob + rhos - 3 * rhob * rhos)) /
    (2 * (5 - rhob ^ 2) + (5 - 13 * rhob - rhob ^ 2 + rhob ^ 3) * rhos +
      (1 - rhob) ^ 3 * rhos ^ 2)

/-- Definitional unfolding of `exactStabilityLimit2`. -/
lemma exactStabilityLimit2_def {R : Type*} [Field R] (rhob rhos : R) :
    exactStabilityLimit2 rhob rhos =
      (4 * (1 + rhob) * (2 - rhob * rhos + rhos) * (3 - rhob + rhos - 3 * rhob * rhos)) /
        (2 * (5 - rhob ^ 2) + (5 - 13 * rhob - rhob ^ 2 + rhob ^ 3) * rhos +
          (1 - rhob) ^ 3 * rhos ^ 2) := by
  unfold exactStabilityLimit2
  rfl

/-- When $\rho_{s1} = 0$, `exactStabilityLimit1` agrees identically with `stabilityLimit1`. -/
theorem exactStabilityLimit1_zero_rhos {R : Type*} [Field R] (rhob1 : R) :
    exactStabilityLimit1 rhob1 0 = stabilityLimit1 rhob1 0 := by
  simp only [exactStabilityLimit1, stabilityLimit1]
  ring

/-- When $\rho_{s2} = 0$, `exactStabilityLimit2` agrees identically with `stabilityLimit2`. -/
theorem exactStabilityLimit2_zero_rhos {R : Type*} [Field R] (rhob2 : R) :
    exactStabilityLimit2 rhob2 0 = stabilityLimit2 rhob2 0 := by
  simp only [exactStabilityLimit2, stabilityLimit2]
  ring

/-- **Exact critical stability limit root for Block 1**: at $\Theta =
\Omega_{s1}^{\mathrm{exact}}(\rho_{b1}, \rho_{s1})$ with $\gamma_1 = \alpha_1 - 1/2$,
`charPolyBlock1` vanishes identically at $\lambda_1 = -1$. -/
theorem charPolyBlock1_at_exactStabilityLimit1 {R : Type*} [Field R] [CharZero R]
    {rhob1 rhos1 : R} (hb : rhob1 ≠ 1) (hs : rhos1 ≠ 1)
    (hnum : 2 - (1 + rhob1) * rhos1 ≠ 0)
    (hden : 2 * (5 - rhob1 ^ 2) - (5 + 13 * rhob1 - rhob1 ^ 2 - rhob1 ^ 3) * rhos1 +
      (1 + rhob1) ^ 3 * rhos1 ^ 2 ≠ 0) :
    let alpha1 := paramAlpha1 rhob1 rhos1
    let beta1 := paramBeta1 rhob1 rhos1
    charPolyBlock1 alpha1 beta1 (alpha1 - 1 / 2)
      (exactStabilityLimit1 rhob1 rhos1) (-1) = 0 := by
  have hb' : -1 + rhob1 ≠ 0 := by
    intro h
    apply hb
    linear_combination h
  have hs' : -1 + rhos1 ≠ 0 := by
    intro h
    apply hs
    linear_combination h
  have h1 : -2 + rhos1 + rhob1 * rhos1 ≠ 0 := by
    intro h
    apply hnum
    linear_combination -h
  have hden' : 2 * (5 - rhob1 ^ 2) - rhos1 * (5 + rhob1 * 13 - rhob1 ^ 2 - rhob1 ^ 3) +
      (1 + rhob1) ^ 3 * rhos1 ^ 2 ≠ 0 := by
    convert hden using 1
    ring
  dsimp only
  simp only [charPolyBlock1, paramAlpha1, paramBeta1, exactStabilityLimit1]
  field_simp [hb', hs', h1, hden']
  ring

/-- **Exact critical stability limit root for Block 2**: at $\Theta =
\Omega_{s2}^{\mathrm{exact}}(\rho_{b2}, \rho_{s2})$ with $\gamma_2 = \alpha_2 + 1/2$,
`charPolyBlock2` vanishes identically at $\lambda_2 = -1$. -/
theorem charPolyBlock2_at_exactStabilityLimit2 {R : Type*} [Field R] [CharZero R]
    {rhob2 rhos2 : R} (hb : 1 + rhob2 ≠ 0) (hs : 1 + rhos2 ≠ 0)
    (hnum : 2 + (1 - rhob2) * rhos2 ≠ 0)
    (hden : 2 * (5 - rhob2 ^ 2) + (5 - 13 * rhob2 - rhob2 ^ 2 + rhob2 ^ 3) * rhos2 +
      (1 - rhob2) ^ 3 * rhos2 ^ 2 ≠ 0) :
    let alpha2 := paramAlpha2 rhob2 rhos2
    let beta2 := paramBeta2 rhob2 rhos2
    charPolyBlock2 alpha2 beta2 (alpha2 + 1 / 2)
      (exactStabilityLimit2 rhob2 rhos2) (-1) = 0 := by
  have hfac : -2 - 3 * rhos2 + rhob2 * rhos2 - rhos2 ^ 2 + rhob2 * rhos2 ^ 2 =
      -((1 + rhos2) * (2 + (1 - rhob2) * rhos2)) := by ring
  have hden' : 2 * (5 - rhob2 ^ 2) + rhos2 * (5 - rhob2 * 13 - rhob2 ^ 2 + rhob2 ^ 3) +
      (1 - rhob2) ^ 3 * rhos2 ^ 2 ≠ 0 := by
    convert hden using 1
    ring
  dsimp only
  simp only [charPolyBlock2, paramAlpha2, paramBeta2, exactStabilityLimit2]
  rw [hfac]
  field_simp [hb, hs, hnum, hden']
  ring

/-- **Critical stability limit root for Block 1 at $\rho_{s1} = 0$**: at $\Theta =
\Omega_{s1}(\rho_{b1}, 0)$ with $\gamma_1 = \alpha_1 - 1/2$, `charPolyBlock1` vanishes at
$\lambda_1 = -1$ (`Explicitrev4.tex`, line 515). -/
theorem charPolyBlock1_at_stabilityLimit1 {R : Type*} [Field R] [CharZero R] {rhob1 : R}
    (hb : rhob1 ≠ 1) (hden : 5 - rhob1 ^ 2 ≠ 0) :
    let alpha1 := paramAlpha1 rhob1 0
    let beta1 := paramBeta1 rhob1 0
    charPolyBlock1 alpha1 beta1 (alpha1 - 1 / 2) (stabilityLimit1 rhob1 0) (-1) = 0 := by
  have hden0 : 2 * (5 - rhob1 ^ 2) - (5 + 13 * rhob1 - rhob1 ^ 2 - rhob1 ^ 3) * (0 : R) +
      (1 + rhob1) ^ 3 * (0 : R) ^ 2 ≠ 0 := by
    simpa using mul_ne_zero (two_ne_zero (α := R)) hden
  have h := charPolyBlock1_at_exactStabilityLimit1 hb (zero_ne_one (α := R))
    (by norm_num) hden0
  simpa only [exactStabilityLimit1_zero_rhos] using h

/-- **Critical stability limit root for Block 2 at $\rho_{s2} = 0$**: at $\Theta =
\Omega_{s2}(\rho_{b2}, 0)$ with $\gamma_2 = \alpha_2 + 1/2$, `charPolyBlock2` vanishes at
$\lambda_2 = -1$ (`Explicitrev4.tex`, line 515). -/
theorem charPolyBlock2_at_stabilityLimit2 {R : Type*} [Field R] [CharZero R] {rhob2 : R}
    (hb : 1 + rhob2 ≠ 0) (hden : 5 - rhob2 ^ 2 ≠ 0) :
    let alpha2 := paramAlpha2 rhob2 0
    let beta2 := paramBeta2 rhob2 0
    charPolyBlock2 alpha2 beta2 (alpha2 + 1 / 2) (stabilityLimit2 rhob2 0) (-1) = 0 := by
  have hden0 : 2 * (5 - rhob2 ^ 2) + (5 - 13 * rhob2 - rhob2 ^ 2 + rhob2 ^ 3) * (0 : R) +
      (1 - rhob2) ^ 3 * (0 : R) ^ 2 ≠ 0 := by
    simpa using mul_ne_zero (two_ne_zero (α := R)) hden
  have h := charPolyBlock2_at_exactStabilityLimit2 hb (by norm_num) (by norm_num) hden0
  simpa only [exactStabilityLimit2_zero_rhos] using h

/-- Concrete rational witness showing that for $\rho_{s1} \ne 0$ (here $\rho_{b1} = \rho_{s1} =
1/5$), the printed formula $\Omega_{s1}$ in `Explicitrev4.tex` line 520 does not annihilate
`charPolyBlock1` at $\lambda_1 = \pm 1$ due to the denominator sign typos. -/
theorem exists_charPolyBlock1_ne_zero_at_stabilityLimit1 :
    ∃ (rhob rhos : ℚ), 0 ≤ rhos ∧ rhos ≤ rhob ∧ rhob < 1 ∧
      charPolyBlock1 (paramAlpha1 rhob rhos) (paramBeta1 rhob rhos)
        (paramAlpha1 rhob rhos - 1 / 2) (stabilityLimit1 rhob rhos) (-1) ≠ 0 ∧
      charPolyBlock1 (paramAlpha1 rhob rhos) (paramBeta1 rhob rhos)
        (paramAlpha1 rhob rhos - 1 / 2) (stabilityLimit1 rhob rhos) 1 ≠ 0 := by
  refine ⟨1 / 5, 1 / 5, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · norm_num [charPolyBlock1, paramAlpha1, paramBeta1, stabilityLimit1]
  · norm_num [charPolyBlock1, paramAlpha1, paramBeta1, stabilityLimit1]

/-- Concrete rational witness showing that for $\rho_{s2} \ne 0$ and $\rho_{b2} \ne 1$ (here
$\rho_{b2} = \rho_{s2} = 1/5$), the printed formula $\Omega_{s2}$ in `Explicitrev4.tex` line 522
does not annihilate `charPolyBlock2` at $\lambda_2 = \pm 1$ due to the sign typo on
$(1 - \rho_{b2})^3 \rho_{s2}^2$. -/
theorem exists_charPolyBlock2_ne_zero_at_stabilityLimit2 :
    ∃ (rhob rhos : ℚ), 0 ≤ rhos ∧ rhos ≤ rhob ∧ rhob < 1 ∧
      charPolyBlock2 (paramAlpha2 rhob rhos) (paramBeta2 rhob rhos)
        (paramAlpha2 rhob rhos + 1 / 2) (stabilityLimit2 rhob rhos) (-1) ≠ 0 ∧
      charPolyBlock2 (paramAlpha2 rhob rhos) (paramBeta2 rhob rhos)
        (paramAlpha2 rhob rhos + 1 / 2) (stabilityLimit2 rhob rhos) 1 ≠ 0 := by
  refine ⟨1 / 5, 1 / 5, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · norm_num [charPolyBlock2, paramAlpha2, paramBeta2, stabilityLimit2]
  · norm_num [charPolyBlock2, paramAlpha2, paramBeta2, stabilityLimit2]

/-- Along the diagonal $\rho_{b2} = \rho_{s2} = \rho$ with $\rho \ne 1$, the second critical
stability limit simplifies after cancelling $(1 - \rho)$ to
$\frac{12(1 + \rho)^3(2 - \rho)}{10 + 15\rho - \rho^2 + \rho^3 - \rho^4}$. -/
theorem stabilityLimit2_diag_eq {R : Type*} [Field R] {rho : R} (hrho : rho ≠ 1) :
    stabilityLimit2 rho rho =
      (12 * (1 + rho) ^ 3 * (2 - rho)) /
        (10 + 15 * rho - rho ^ 2 + rho ^ 3 - rho ^ 4) := by
  have h1 : 1 - rho ≠ 0 := sub_ne_zero.mpr hrho.symm
  rw [stabilityLimit2_def]
  have hnum : 4 * (1 + rho) * (2 - rho * rho + rho) * (3 - rho + rho - 3 * rho * rho) =
      (1 - rho) * (12 * (1 + rho) ^ 3 * (2 - rho)) := by ring
  have hden : 2 * (5 - rho ^ 2) + (5 - 13 * rho - rho ^ 2 + rho ^ 3) * rho -
      (1 - rho) ^ 3 * rho ^ 2 =
      (1 - rho) * (10 + 15 * rho - rho ^ 2 + rho ^ 3 - rho ^ 4) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ h1]

/-- Along the diagonal $\rho_{b2} = \rho_{s2} = \rho$ with $\rho \ne 1$, the exact second critical
stability limit simplifies after cancelling $(1 - \rho)$ to
$\frac{12(1 + \rho)^3(2 - \rho)}{10 + 15\rho + \rho^2 - 3\rho^3 + \rho^4}$. -/
theorem exactStabilityLimit2_diag_eq {R : Type*} [Field R] {rho : R} (hrho : rho ≠ 1) :
    exactStabilityLimit2 rho rho =
      (12 * (1 + rho) ^ 3 * (2 - rho)) /
        (10 + 15 * rho + rho ^ 2 - 3 * rho ^ 3 + rho ^ 4) := by
  have h1 : 1 - rho ≠ 0 := sub_ne_zero.mpr hrho.symm
  rw [exactStabilityLimit2_def]
  have hnum : 4 * (1 + rho) * (2 - rho * rho + rho) * (3 - rho + rho - 3 * rho * rho) =
      (1 - rho) * (12 * (1 + rho) ^ 3 * (2 - rho)) := by ring
  have hden : 2 * (5 - rho ^ 2) + (5 - 13 * rho - rho ^ 2 + rho ^ 3) * rho +
      (1 - rho) ^ 3 * rho ^ 2 =
      (1 - rho) * (10 + 15 * rho + rho ^ 2 - 3 * rho ^ 3 + rho ^ 4) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ h1]

/-- Sign-duality identity between the Block-1 and Block-2 exact critical stability limits:
$\Omega_{s1}^{\mathrm{exact}}(-\rho_b, -\rho_s) = \Omega_{s2}^{\mathrm{exact}}(\rho_b, \rho_s)$. -/
theorem exactStabilityLimit1_neg_eq_exactStabilityLimit2 {R : Type*} [Field R] (rhob rhos : R) :
    exactStabilityLimit1 (-rhob) (-rhos) = exactStabilityLimit2 rhob rhos := by
  rw [exactStabilityLimit1_def, exactStabilityLimit2_def]
  have hnum : 4 * (1 - -rhob) * (2 - -rhob * -rhos - -rhos) *
      (3 + -rhob - -rhos - 3 * -rhob * -rhos) =
      4 * (1 + rhob) * (2 - rhob * rhos + rhos) * (3 - rhob + rhos - 3 * rhob * rhos) := by
    ring
  have hden : 2 * (5 - (-rhob) ^ 2) -
      (5 + 13 * -rhob - (-rhob) ^ 2 - (-rhob) ^ 3) * -rhos +
      (1 + -rhob) ^ 3 * (-rhos) ^ 2 =
      2 * (5 - rhob ^ 2) + (5 - 13 * rhob - rhob ^ 2 + rhob ^ 3) * rhos +
        (1 - rhob) ^ 3 * rhos ^ 2 := by
    ring
  rw [hnum, hden]

/-- One-parameter fourth-order explicit generalized-$\alpha$ parameters obtained by setting
$\rho_{b1} = \rho_{b2} = \rho_{s1} = \rho_{s2} = \rho$, $\alpha_{f1} = 1$, $\alpha_{f2} = 0$,
and $\gamma_m = \frac{1}{2} - \alpha_{fm} + \alpha_m$. -/
def oneParamFourthOrderParams {R : Type*} [Field R] (rho tau : R) : FourthOrderParams R where
  alpha1 := paramAlpha1 rho rho
  alpha2 := paramAlpha2 rho rho
  alphaF1 := 1
  alphaF2 := 0
  beta1 := paramBeta1 rho rho
  beta2 := paramBeta2 rho rho
  gamma1 := 1 / 2 - 1 + paramAlpha1 rho rho
  gamma2 := 1 / 2 - 0 + paramAlpha2 rho rho
  tau := tau

/-- Definitional unfolding of `oneParamFourthOrderParams`. -/
lemma oneParamFourthOrderParams_def {R : Type*} [Field R] (rho tau : R) :
    oneParamFourthOrderParams rho tau =
      { alpha1 := paramAlpha1 rho rho
        alpha2 := paramAlpha2 rho rho
        alphaF1 := 1
        alphaF2 := 0
        beta1 := paramBeta1 rho rho
        beta2 := paramBeta2 rho rho
        gamma1 := 1 / 2 - 1 + paramAlpha1 rho rho
        gamma2 := 1 / 2 - 0 + paramAlpha2 rho rho
        tau := tau } := by
  unfold oneParamFourthOrderParams
  rfl

/-- One-parameter $2k$-th order explicit generalized-$\alpha$ parameters obtained by setting
$\rho_{bm} = \rho_{sm} = \rho$ for all $m$, $\alpha_{fj} = 1$ ($j < k - 1$),
$\alpha_{f,k-1} = 0$, and $\gamma_m = \frac{1}{2} - \alpha_{fm} + \alpha_m$. -/
def oneParamHighOrderParams (k : ℕ) {R : Type*} [Field R] (rho tau : R) :
    HighOrderParams k R where
  alpha := fun j ↦ if j.1 + 1 < k then paramAlpha1 rho rho else paramAlpha2 rho rho
  alphaF := fun j ↦ if j.1 + 1 < k then 1 else 0
  beta := fun j ↦ if j.1 + 1 < k then paramBeta1 rho rho else paramBeta2 rho rho
  gamma := fun j ↦
    1 / 2 - (if j.1 + 1 < k then (1 : R) else 0) +
      (if j.1 + 1 < k then paramAlpha1 rho rho else paramAlpha2 rho rho)
  tau := tau

/-- Definitional unfolding of `oneParamHighOrderParams`. -/
lemma oneParamHighOrderParams_def (k : ℕ) {R : Type*} [Field R] (rho tau : R) :
    oneParamHighOrderParams k rho tau =
      { alpha := fun j ↦ if j.1 + 1 < k then paramAlpha1 rho rho else paramAlpha2 rho rho
        alphaF := fun j ↦ if j.1 + 1 < k then 1 else 0
        beta := fun j ↦ if j.1 + 1 < k then paramBeta1 rho rho else paramBeta2 rho rho
        gamma := fun j ↦
          1 / 2 - (if j.1 + 1 < k then (1 : R) else 0) +
            (if j.1 + 1 < k then paramAlpha1 rho rho else paramAlpha2 rho rho)
        tau := tau } := by
  unfold oneParamHighOrderParams
  rfl

/-- Every member of the one-parameter fourth-order family satisfies
`FourthOrderParams.IsFourthOrder`. -/
theorem oneParamFourthOrderParams_isFourthOrder {R : Type*} [Field R] (rho tau : R) :
    (oneParamFourthOrderParams rho tau).IsFourthOrder :=
  ⟨rfl, rfl⟩

/-- Every member of the one-parameter $2k$-th order family satisfies
`HighOrderParams.IsOrder2k`. -/
theorem oneParamHighOrderParams_isOrder2k (k : ℕ) {R : Type*} [Field R] (rho tau : R) :
    (oneParamHighOrderParams k rho tau).IsOrder2k :=
  fun _ ↦ rfl

/-- Specializing `oneParamHighOrderParams` to $k = 2$ agrees identically with
`(oneParamFourthOrderParams rho tau).toHighOrder`. -/
theorem oneParamFourthOrderParams_toHighOrder {R : Type*} [Field R] (rho tau : R) :
    (oneParamFourthOrderParams rho tau).toHighOrder = oneParamHighOrderParams 2 rho tau := by
  ext j
  · fin_cases j <;> rfl
  · fin_cases j <;> rfl
  · fin_cases j <;> rfl
  · fin_cases j <;> rfl
  · rfl

/-- Along the diagonal $\rho_{b1} = \rho_{s1} = \rho$, the first bifurcation limit simplifies to
$\Omega_{b1}(\rho, \rho) = (1 - \rho)^2 (2 + \rho)$. -/
theorem bifurcationLimit1_diag {R : Type*} [CommRing R] (rho : R) :
    bifurcationLimit1 rho rho = (1 - rho) ^ 2 * (2 + rho) := by
  rw [bifurcationLimit1_def]
  ring

/-- Along the diagonal $\rho_{b2} = \rho_{s2} = \rho$, the second bifurcation limit simplifies to
$\Omega_{b2}(\rho, \rho) = (1 + \rho)^2 (2 - \rho)$. -/
theorem bifurcationLimit2_diag {R : Type*} [CommRing R] (rho : R) :
    bifurcationLimit2 rho rho = (1 + rho) ^ 2 * (2 - rho) := by
  rw [bifurcationLimit2_def]
  ring

/-- On $[0, 1)$, the second bifurcation limit never exceeds the second critical stability limit:
$\Omega_{b2}(\rho, \rho) \le \Omega_{s2}(\rho, \rho)$. -/
theorem bifurcationLimit2_le_stabilityLimit2_diag {rho : ℝ} (hrho0 : 0 ≤ rho) (hrho1 : rho < 1) :
    bifurcationLimit2 rho rho ≤ stabilityLimit2 rho rho := by
  rw [bifurcationLimit2_diag, stabilityLimit2_diag_eq hrho1.ne]
  have hden : 0 < 10 + 15 * rho - rho ^ 2 + rho ^ 3 - rho ^ 4 := by
    have h1 : rho ^ 2 ≤ rho := by nlinarith
    have h2 : rho ^ 4 ≤ rho ^ 3 := by nlinarith
    linarith
  rw [le_div_iff₀ hden]
  have hdiff : 12 * (1 + rho) ^ 3 * (2 - rho) -
      (1 + rho) ^ 2 * (2 - rho) * (10 + 15 * rho - rho ^ 2 + rho ^ 3 - rho ^ 4) =
      (1 + rho) ^ 2 * (2 - rho) *
        ((1 - rho) ^ 2 * (1 + rho ^ 2) + (1 - rho) * (1 - rho ^ 2)) := by ring
  have hnonneg : 0 ≤ (1 + rho) ^ 2 * (2 - rho) *
      ((1 - rho) ^ 2 * (1 + rho ^ 2) + (1 - rho) * (1 - rho ^ 2)) := by
    have ha : 0 ≤ (1 - rho) ^ 2 * (1 + rho ^ 2) := by positivity
    have hb : 0 ≤ (1 - rho) * (1 - rho ^ 2) := by nlinarith
    have hc : 0 ≤ (1 + rho) ^ 2 * (2 - rho) := by nlinarith
    positivity
  linarith

/-- On $[0, 1)$, the second bifurcation limit never exceeds the exact second critical stability
limit: $\Omega_{b2}(\rho, \rho) \le \Omega_{s2}^{\mathrm{exact}}(\rho, \rho)$. -/
theorem bifurcationLimit2_le_exactStabilityLimit2_diag {rho : ℝ} (hrho0 : 0 ≤ rho)
    (hrho1 : rho < 1) :
    bifurcationLimit2 rho rho ≤ exactStabilityLimit2 rho rho := by
  rw [bifurcationLimit2_diag, exactStabilityLimit2_diag_eq hrho1.ne]
  have hden : 0 < 10 + 15 * rho + rho ^ 2 - 3 * rho ^ 3 + rho ^ 4 := by
    have hsq : rho ^ 2 ≤ 1 := by nlinarith
    have hcube : rho ^ 3 ≤ rho := by nlinarith
    have h2 : 0 ≤ rho ^ 2 := by positivity
    have h4 : 0 ≤ rho ^ 4 := by positivity
    linarith
  rw [le_div_iff₀ hden]
  have hdiff : 12 * (1 + rho) ^ 3 * (2 - rho) -
      (1 + rho) ^ 2 * (2 - rho) * (10 + 15 * rho + rho ^ 2 - 3 * rho ^ 3 + rho ^ 4) =
      (1 + rho) ^ 2 * (2 - rho) * (1 - rho) ^ 2 * (2 + rho - rho ^ 2) := by ring
  have hnonneg : 0 ≤ (1 + rho) ^ 2 * (2 - rho) * (1 - rho) ^ 2 * (2 + rho - rho ^ 2) := by
    have ha : 0 ≤ 2 - rho := by linarith
    have hb : 0 ≤ 2 + rho - rho ^ 2 := by nlinarith
    positivity
  linarith

/-- At $\rho = 0$ (maximal high-frequency dissipation), $\Omega_{s1}(0, 0) = 12/5$. -/
theorem stabilityLimit1_zero {R : Type*} [Field R] [CharZero R] :
    stabilityLimit1 (0 : R) 0 = 12 / 5 := by
  rw [stabilityLimit1_def]
  norm_num

/-- At $\rho = 0$ (maximal high-frequency dissipation), $\Omega_{s2}(0, 0) = 12/5$. -/
theorem stabilityLimit2_zero {R : Type*} [Field R] [CharZero R] :
    stabilityLimit2 (0 : R) 0 = 12 / 5 := by
  rw [stabilityLimit2_def]
  norm_num

/-- At $\rho = 0$ (maximal high-frequency dissipation), $\Omega_{s1}^{\mathrm{exact}}(0, 0) =
12/5$. -/
theorem exactStabilityLimit1_zero {R : Type*} [Field R] [CharZero R] :
    exactStabilityLimit1 (0 : R) 0 = 12 / 5 := by
  rw [exactStabilityLimit1_def]
  norm_num

/-- At $\rho = 0$ (maximal high-frequency dissipation), $\Omega_{s2}^{\mathrm{exact}}(0, 0) =
12/5$. -/
theorem exactStabilityLimit2_zero {R : Type*} [Field R] [CharZero R] :
    exactStabilityLimit2 (0 : R) 0 = 12 / 5 := by
  rw [exactStabilityLimit2_def]
  norm_num

/-- **Central-difference CFL limit ($\rho \to 1^-$)**: as $\rho \to 1^-$, the critical
stability limit $\Omega_{s2}(\rho, \rho)$ converges to $4$, recovering the classical second-order
central-difference stability limit. -/
theorem tendsto_stabilityLimit2_diag :
    Tendsto (fun rho : ℝ ↦ stabilityLimit2 rho rho) (nhdsWithin 1 (Set.Iio 1)) (nhds 4) := by
  let g : ℝ → ℝ := fun rho ↦
    (12 * (1 + rho) ^ 3 * (2 - rho)) / (10 + 15 * rho - rho ^ 2 + rho ^ 3 - rho ^ 4)
  have hcongr : ∀ rho ∈ Set.Iio (1 : ℝ), g rho = stabilityLimit2 rho rho := fun rho hrho ↦
    (stabilityLimit2_diag_eq (ne_of_lt hrho)).symm
  refine tendsto_nhdsWithin_congr hcongr (tendsto_nhdsWithin_of_tendsto_nhds ?_)
  have hcont : ContinuousAt g 1 := by
    refine ContinuousAt.div₀ ?_ ?_ (by norm_num)
    · fun_prop
    · fun_prop
  simpa [g, show (12 * (1 + (1 : ℝ)) ^ 3 * (2 - 1)) /
      (10 + 15 * 1 - 1 ^ 2 + 1 ^ 3 - 1 ^ 4) = 4 by norm_num] using hcont.tendsto

/-- **Central-difference CFL limit for the exact stability bound ($\rho \to 1^-$)**: as
$\rho \to 1^-$, the exact critical stability limit $\Omega_{s2}^{\mathrm{exact}}(\rho, \rho)$
converges to $4$, recovering the classical second-order central-difference stability limit. -/
theorem tendsto_exactStabilityLimit2_diag :
    Tendsto (fun rho : ℝ ↦ exactStabilityLimit2 rho rho)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 4) := by
  let g : ℝ → ℝ := fun rho ↦
    (12 * (1 + rho) ^ 3 * (2 - rho)) / (10 + 15 * rho + rho ^ 2 - 3 * rho ^ 3 + rho ^ 4)
  have hcongr : ∀ rho ∈ Set.Iio (1 : ℝ), g rho = exactStabilityLimit2 rho rho := fun rho hrho ↦
    (exactStabilityLimit2_diag_eq (ne_of_lt hrho)).symm
  refine tendsto_nhdsWithin_congr hcongr (tendsto_nhdsWithin_of_tendsto_nhds ?_)
  have hcont : ContinuousAt g 1 := by
    refine ContinuousAt.div₀ ?_ ?_ (by norm_num)
    · fun_prop
    · fun_prop
  simpa [g, show (12 * (1 + (1 : ℝ)) ^ 3 * (2 - 1)) /
      (10 + 15 * 1 + 1 ^ 2 - 3 * 1 ^ 3 + 1 ^ 4) = 4 by norm_num] using hcont.tendsto

/-! ### 5. Order-Independence of the Stability Region ($k \ge 2$) -/

/-- Stage-$j$ diagonal amplification block $\boldsymbol{\Lambda}_j$ ($j \in \{0, \dots, k-1\}$) of
the $2k$-th order scheme (`\label{eq:HOblock}`). -/
def highOrderStageBlock (k : ℕ) {R : Type*} [Field R] (p : HighOrderParams k R) (theta : R)
    (j : Fin k) : Matrix (Fin 3) (Fin 3) R :=
  if j.1 + 1 < k then
    stabilityBlock1 (p.alpha j) (p.beta j) (p.gamma j) theta
  else
    stabilityBlock2 (p.alpha j) (p.beta j) (p.gamma j) theta

/-- Definitional unfolding of `highOrderStageBlock`. -/
lemma highOrderStageBlock_def (k : ℕ) {R : Type*} [Field R] (p : HighOrderParams k R) (theta : R)
    (j : Fin k) :
    highOrderStageBlock k p theta j =
      if j.1 + 1 < k then
        stabilityBlock1 (p.alpha j) (p.beta j) (p.gamma j) theta
      else
        stabilityBlock2 (p.alpha j) (p.beta j) (p.gamma j) theta := by
  unfold highOrderStageBlock
  rfl

/-- Stage-$j$ bifurcation limit $\Omega_{bj}$ ($j \in \{0, \dots, k-1\}$) of the $2k$-th order
scheme. -/
def highOrderBifurcationLimit (k : ℕ) {R : Type*} [Ring R] (rhob rhos : Fin k → R)
    (j : Fin k) : R :=
  if j.1 + 1 < k then
    bifurcationLimit1 (rhob j) (rhos j)
  else
    bifurcationLimit2 (rhob j) (rhos j)

/-- Definitional unfolding of `highOrderBifurcationLimit`. -/
lemma highOrderBifurcationLimit_def (k : ℕ) {R : Type*} [Ring R] (rhob rhos : Fin k → R)
    (j : Fin k) :
    highOrderBifurcationLimit k rhob rhos j =
      if j.1 + 1 < k then
        bifurcationLimit1 (rhob j) (rhos j)
      else
        bifurcationLimit2 (rhob j) (rhos j) := by
  unfold highOrderBifurcationLimit
  rfl

/-- Stage-$j$ critical stability limit $\Omega_{sj}$ ($j \in \{0, \dots, k-1\}$) of the $2k$-th
order scheme. -/
def highOrderStabilityLimit (k : ℕ) {R : Type*} [Field R] (rhob rhos : Fin k → R)
    (j : Fin k) : R :=
  if j.1 + 1 < k then
    stabilityLimit1 (rhob j) (rhos j)
  else
    stabilityLimit2 (rhob j) (rhos j)

/-- Definitional unfolding of `highOrderStabilityLimit`. -/
lemma highOrderStabilityLimit_def (k : ℕ) {R : Type*} [Field R] (rhob rhos : Fin k → R)
    (j : Fin k) :
    highOrderStabilityLimit k rhob rhos j =
      if j.1 + 1 < k then
        stabilityLimit1 (rhob j) (rhos j)
      else
        stabilityLimit2 (rhob j) (rhos j) := by
  unfold highOrderStabilityLimit
  rfl

/-- Stage-$j$ exact critical stability limit $\Omega_{sj}^{\mathrm{exact}}$
($j \in \{0, \dots, k-1\}$) of the $2k$-th order scheme. -/
def highOrderExactStabilityLimit (k : ℕ) {R : Type*} [Field R] (rhob rhos : Fin k → R)
    (j : Fin k) : R :=
  if j.1 + 1 < k then
    exactStabilityLimit1 (rhob j) (rhos j)
  else
    exactStabilityLimit2 (rhob j) (rhos j)

/-- Definitional unfolding of `highOrderExactStabilityLimit`. -/
lemma highOrderExactStabilityLimit_def (k : ℕ) {R : Type*} [Field R] (rhob rhos : Fin k → R)
    (j : Fin k) :
    highOrderExactStabilityLimit k rhob rhos j =
      if j.1 + 1 < k then
        exactStabilityLimit1 (rhob j) (rhos j)
      else
        exactStabilityLimit2 (rhob j) (rhos j) := by
  unfold highOrderExactStabilityLimit
  rfl

/-- **Order-independence of bifurcation limits**: for every $k \ge 2$, the set of stage
bifurcation limits of the $2k$-th order scheme coincides identically with
$\{\Omega_{b1}(\rho, \rho), \Omega_{b2}(\rho, \rho)\}$ of the $k = 2$ fourth-order scheme. -/
theorem orderIndependent_bifurcationLimits {k : ℕ} (hk : 2 ≤ k) {R : Type*} [Ring R] (rho : R) :
    Set.range (highOrderBifurcationLimit k (fun _ ↦ rho) (fun _ ↦ rho)) =
      {bifurcationLimit1 rho rho, bifurcationLimit2 rho rho} := by
  ext x
  simp only [Set.mem_range, highOrderBifurcationLimit, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    split_ifs <;> simp
  · rintro (rfl | rfl)
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simp [show 0 + 1 < k by omega]
    · refine ⟨⟨k - 1, by omega⟩, ?_⟩
      simp [show ¬(k - 1 + 1 < k) by omega]

/-- **Order-independence of critical CFL limits**: for every $k \ge 2$, the set of stage
critical stability limits of the $2k$-th order scheme coincides identically with
$\{\Omega_{s1}(\rho, \rho), \Omega_{s2}(\rho, \rho)\}$ of the $k = 2$ fourth-order scheme. -/
theorem orderIndependent_stabilityLimits {k : ℕ} (hk : 2 ≤ k) {R : Type*} [Field R] (rho : R) :
    Set.range (highOrderStabilityLimit k (fun _ ↦ rho) (fun _ ↦ rho)) =
      {stabilityLimit1 rho rho, stabilityLimit2 rho rho} := by
  ext x
  simp only [Set.mem_range, highOrderStabilityLimit, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    split_ifs <;> simp
  · rintro (rfl | rfl)
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simp [show 0 + 1 < k by omega]
    · refine ⟨⟨k - 1, by omega⟩, ?_⟩
      simp [show ¬(k - 1 + 1 < k) by omega]

/-- **Order-independence of exact critical CFL limits**: for every $k \ge 2$, the set of stage
exact critical stability limits of the $2k$-th order scheme coincides identically with
$\{\Omega_{s1}^{\mathrm{exact}}(\rho, \rho), \Omega_{s2}^{\mathrm{exact}}(\rho, \rho)\}$ of the
$k = 2$ fourth-order scheme. -/
theorem orderIndependent_exactStabilityLimits {k : ℕ} (hk : 2 ≤ k) {R : Type*} [Field R]
    (rho : R) :
    Set.range (highOrderExactStabilityLimit k (fun _ ↦ rho) (fun _ ↦ rho)) =
      {exactStabilityLimit1 rho rho, exactStabilityLimit2 rho rho} := by
  ext x
  simp only [Set.mem_range, highOrderExactStabilityLimit, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    split_ifs <;> simp
  · rintro (rfl | rfl)
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simp [show 0 + 1 < k by omega]
    · refine ⟨⟨k - 1, by omega⟩, ?_⟩
      simp [show ¬(k - 1 + 1 < k) by omega]

/-- **Order-independence of amplification blocks and spectrum**: for every $k \ge 2$, the set of
diagonal amplification blocks of the $2k$-th order one-parameter scheme coincides identically
with that of the $k = 2$ fourth-order scheme. -/
theorem orderIndependent_stageBlocks {k : ℕ} (hk : 2 ≤ k) {R : Type*} [Field R]
    (rho tau theta : R) :
    Set.range (highOrderStageBlock k (oneParamHighOrderParams k rho tau) theta) =
      Set.range (highOrderStageBlock 2 (oneParamHighOrderParams 2 rho tau) theta) := by
  have hrange : ∀ m : ℕ, 2 ≤ m →
      Set.range (highOrderStageBlock m (oneParamHighOrderParams m rho tau) theta) =
        {stabilityBlock1 (paramAlpha1 rho rho) (paramBeta1 rho rho)
            (1 / 2 - 1 + paramAlpha1 rho rho) theta,
          stabilityBlock2 (paramAlpha2 rho rho) (paramBeta2 rho rho)
            (1 / 2 - 0 + paramAlpha2 rho rho) theta} := by
    intro m hm
    ext M
    simp only [Set.mem_range, highOrderStageBlock, oneParamHighOrderParams,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      split_ifs <;> simp
    · rintro (rfl | rfl)
      · refine ⟨⟨0, by omega⟩, ?_⟩
        simp [show 0 + 1 < m by omega]
      · refine ⟨⟨m - 1, by omega⟩, ?_⟩
        simp [show ¬(m - 1 + 1 < m) by omega]
  rw [hrange k hk, hrange 2 le_rfl]

/-- Concrete rational counterexample showing that at the block-1 bifurcation limit $\Theta =
\Omega_{b1}$, the characteristic polynomial of $\Lambda_1$ vanishes at $+\rho_{b1}$ and
$+\rho_{s1}$ rather than $-\rho_{b1}$ and $-\rho_{s1}$ (here $\rho_{b1} = 1/2$,
$\rho_{s1} = 1/3$, and evaluating at $\lambda = -\rho_{b1} = -1/2$ yields $-15/2 \ne 0$). -/
theorem exists_charPolyBlock1_ne_neg_roots_at_bifurcation :
    ∃ (rhob rhos : ℚ), 0 ≤ rhos ∧ rhos ≤ rhob ∧ rhob < 1 ∧
      charPolyBlock1 (paramAlpha1 rhob rhos) (paramBeta1 rhob rhos)
        (paramAlpha1 rhob rhos - 1 / 2) (bifurcationLimit1 rhob rhos) (-rhob) ≠ 0 ∧
      charPolyBlock1 (paramAlpha1 rhob rhos) (paramBeta1 rhob rhos)
        (paramAlpha1 rhob rhos - 1 / 2) (bifurcationLimit1 rhob rhos) rhob = 0 := by
  refine ⟨1 / 2, 1 / 3, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · norm_num [charPolyBlock1, paramAlpha1, paramBeta1, bifurcationLimit1]
  · norm_num [charPolyBlock1, paramAlpha1, paramBeta1, bifurcationLimit1]

end Papers.arxiv_2102_11536
