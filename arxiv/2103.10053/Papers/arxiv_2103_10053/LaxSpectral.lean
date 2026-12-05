module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Deng, Zhenyun Qin, "Soliton resolution
   for the Harry Dym equation with weighted Sobolev initial data", arXiv:2103.10053 (v1),
   https://arxiv.org/abs/2103.10053. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_10053.Defs
public import TauCeti.LinearAlgebra.Matrix.Pauli
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lax Pairs, Gauge Transformations, Scattering Relations, and Refutation of Assumption 1

This module formalizes Section 2 and Section 3 of Lin Deng and Zhenyun Qin, *"Soliton resolution
for the Harry Dym equation with weighted Sobolev initial data"* (`arXiv:2103.10053v1`), covering:

1. The Pauli matrices $\sigma_1, \sigma_2, \sigma_3$, the scalar and $2 \times 2$ matrix Lax pairs
   (2.1)–(2.2), tracelessness, and exact zero-curvature equivalence with the transformed Harry Dym
   equation (1.4).
2. The $\lambda = 0$ gauge transformation (2.3)–(2.4), including both a literal-formula
   counterexample and the sharp repaired identity for the missing factor of $\lambda$ in $V_0$
   (`HDE.tex:161`).
3. The $\lambda = \infty$ gauge transformation (2.6)–(2.12), the gauge transition matrix
   $G = P D P^{-1}$ (2.21), scattering matrix unimodularity and reflection bounds (2.18)–(2.19),
   Section 3 reconstruction formulas (3.11) and (3.19), and jump matrix factorizations (3.13) and
   Section 4 (`HDE.tex:611–632`).
4. **Refutation of Assumption 1 (`\label{assump}`, `HDE.tex:311–317`)**:
   - Sturm–Liouville / Wadati–Konno–Ichikawa integration-by-parts positivity on
     $\psi_{xx} = -\lambda^2 (1 + q_0(x)) \psi$ under $q_0(x) \ge -1$ forces $\lambda^2 > 0$
     ($\mathrm{Im}\lambda = 0$, $\lambda \ne 0$) for every non-trivial $C^2$ bound state,
     refuting the existence of any upper-half-plane discrete spectrum
     $\Lambda \subseteq \mathbb{C}_+$ or zeros of the Jost Wronskian
     $a(\lambda) = \det(\Psi_-^{(1)}, \Psi_+^{(2)})$ in $\mathbb{C}_+$.
   - Unimodularity $\det s(\lambda) = |a(\lambda)|^2 - |b(\lambda)|^2 = 1$ on $\mathbb{R}$ forces
     $\|a(\lambda)\| \ge 1$ everywhere on $\mathbb{R}$, refuting $a \in H^{1,1}(\mathbb{R})$ for all
     $N \ge 0$.
   - The explicit cusp-soliton profile $\tanh^{-4}(\xi) - 1$ cited in (7.8) (`HDE.tex:1203`) has a
     fourth-order pole at $\xi = 0$ and fails to belong to $H^{1,1}(\mathbb{R})$.

## Main declarations

- `Papers.«arxiv-2103.10053».sigma1`, `sigma2`, `sigma3`: Pauli matrices via `TauCeti.pauli`.
- `Papers.«arxiv-2103.10053».laxM`, `laxN`, `zeroCurvature_laxM_laxN`,
  `zeroCurvature_laxM_laxN_eq_zero_iff`: matrix Lax pair (2.2) and zero-curvature compatibility.
- `Papers.«arxiv-2103.10053».laxU0_gauge_identity`,
  `Papers.«arxiv-2103.10053».refute_laxV0Literal_gauge_identity`,
  `Papers.«arxiv-2103.10053».laxV0Repaired_gauge_identity`: $\lambda = 0$ gauge identities and
  repaired temporal matrix $V_0$ for (2.3) (`HDE.tex:161`).
- `Papers.«arxiv-2103.10053».laxU_gauge_identity`,
  `Papers.«arxiv-2103.10053».laxV_gauge_identity`: $\lambda = \infty$ gauge identities (2.7).
- `Papers.«arxiv-2103.10053».gaugeG_eq_mul`, `reconstructPotential_gaugeG`,
  `jumpHat_factor_outer`, `jumpHat_factor_inner`: gauge bridge (2.21), reconstruction (3.11), and
  jump factorizations.
- `Papers.«arxiv-2103.10053».wki_boundState_eigenvalue_real_nonzero`,
  `Papers.«arxiv-2103.10053».refute_wki_upperHalfPlane_boundState`,
  `Papers.«arxiv-2103.10053».refute_jost_wronskian_zero_upperHalfPlane`,
  `Papers.«arxiv-2103.10053».refute_assumption1_scattering`: disproofs of Assumption 1 and
  $\mathbb{C}_+$ soliton eigenvalues under all standing Section 1–2 hypotheses.
- `Papers.«arxiv-2103.10053».not_memWeightedH11_cuspSolitonProfile`: non-membership of the cited
  cusp-soliton profile (7.8) in $H^{1,1}(\mathbb{R})$.

## Source correspondence

- Pauli matrices (`HDE.tex:105–115`): `sigma1`, `sigma2`, `sigma3`.
- Lax pairs `\label{Lax pair 1}`–`\label{Lax pair 2}` (`HDE.tex:117–140`): `laxM`, `laxN`,
  `zeroCurvature_laxM_laxN`.
- Gauge at $\lambda = 0$ `\label{Lax pair 3}`–`\label{Lax pair 4}` (`HDE.tex:148–173`):
  `gaugeP`, `gaugePInv`, `laxU0`, `laxV0Literal`, `laxV0Repaired`.
- Gauge at $\lambda = \infty$ `\label{Lax pair 5}`–`\label{Lax pair 6}` (`HDE.tex:203–257`):
  `gaugeD`, `laxU`, `laxV`.
- Scattering matrix `\label{sm}`–`\label{adet}` (`HDE.tex:294–310`) and `Assumption 1`
  `\label{assump}` (`HDE.tex:311–317`): `scatteringMatrix`, `reflectionCoeff`,
  `refute_assumption1_scattering`.
- Gauge bridge and RHP reconstruction (`HDE.tex:332, 419, 429, 611–632`): `gaugeG`,
  `reconstructPotential_gaugeG`, `jumpHat`.
-/

public section

namespace Papers.arxiv_2103_10053

open Complex MeasureTheory Matrix Set

/-! ### Pauli matrices and $2 \times 2$ Lie commutator -/

/-- First Pauli matrix $\sigma_1 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ (`HDE.tex:106`),
defined via `TauCeti.pauli`. -/
noncomputable def sigma1 : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![1, 0, 0]

/-- Second Pauli matrix $\sigma_2 = \begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$ (`HDE.tex:109`),
defined via `TauCeti.pauli`. -/
noncomputable def sigma2 : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 1, 0]

/-- Third Pauli matrix $\sigma_3 = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ (`HDE.tex:112`),
defined via `TauCeti.pauli`. -/
noncomputable def sigma3 : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 0, 1]

theorem sigma1_eq_of : sigma1 = Matrix.of ![![(0 : ℂ), 1], ![1, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigma1, TauCeti.pauli_apply]

theorem sigma2_eq_of : sigma2 = Matrix.of ![![(0 : ℂ), -I], ![I, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigma2, TauCeti.pauli_apply]

theorem sigma3_eq_of : sigma3 = Matrix.of ![![(1 : ℂ), 0], ![0, -1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigma3, TauCeti.pauli_apply]

/-- Matrix commutator $\hat{\sigma}_3(A) = [\sigma_3, A] = \sigma_3 A - A \sigma_3$ appearing in
(2.4) and (2.12) (`HDE.tex:170, 254`). -/
noncomputable def adSigma3 (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  sigma3 * A - A * sigma3

theorem adSigma3_def (A : Matrix (Fin 2) (Fin 2) ℂ) :
    adSigma3 A = sigma3 * A - A * sigma3 := by
  rfl

/-! ### Lax pair (2.1)–(2.2) and zero-curvature compatibility -/

/-- Spatial Lax matrix $M(\lambda, u) = \begin{pmatrix} 0 & 1 \\ -\lambda^2 u^2 & 0 \end{pmatrix}$
from (2.2) (`HDE.tex:132–135`). -/
noncomputable def laxM (lam : ℂ) (u : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(0 : ℂ), 1], ![-lam ^ 2 * (u : ℂ) ^ 2, 0]]

/-- Temporal Lax matrix $N(\lambda, u, (1/u)_x, (1/u)_{xx})$ from (2.2) (`HDE.tex:136–139`). -/
noncomputable def laxN (lam : ℂ) (u invUx invUxx : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of
    ![![-2 * lam ^ 2 * (invUx : ℂ), 4 * lam ^ 2 / (u : ℂ)],
      ![-4 * lam ^ 4 * (u : ℂ) - 2 * lam ^ 2 * (invUxx : ℂ), 2 * lam ^ 2 * (invUx : ℂ)]]

@[simp]
theorem trace_laxM (lam : ℂ) (u : ℝ) : (laxM lam u).trace = 0 := by
  simp [laxM, Matrix.trace, Fin.sum_univ_two]

@[simp]
theorem trace_laxN (lam : ℂ) (u invUx invUxx : ℝ) : (laxN lam u invUx invUxx).trace = 0 := by
  simp [laxN, Matrix.trace, Fin.sum_univ_two]

/-- Equivalence between the scalar spatial spectral ODE $\psi_{xx} = -\lambda^2 u^2 \psi$ in (2.1)
and the first-order $2 \times 2$ system $\varphi_x = M \varphi$ for $\varphi = (\psi, \psi_x)^T$
in (2.2) (`HDE.tex:119, 126`). -/
theorem scalar_lax_x_iff_matrix_lax_x (lam : ℂ) (u : ℝ) (ψ ψx ψxx : ℂ) :
    ![ψx, ψxx] = laxM lam u *ᵥ ![ψ, ψx] ↔ ψxx = -lam ^ 2 * (u : ℂ) ^ 2 * ψ := by
  constructor
  · intro h
    have h1 := congrFun h 1
    simpa [laxM, mulVec, dotProduct, Fin.sum_univ_two] using h1
  · intro h
    ext i
    fin_cases i <;> simp [laxM, mulVec, dotProduct, Fin.sum_univ_two, h]

/-- Exact zero-curvature identity for the Harry Dym Lax pair (2.2) (`HDE.tex:125–140`):
when $(1/u)_x = -u_x / u^2$, the curvature $M_t - N_x + [M, N]$ has single non-vanishing entry
$-\lambda^2 (2 u u_t - 2 (1/u)_{xxx})$. -/
theorem zeroCurvature_laxM_laxN {lam : ℂ} {u ux ut invUx invUxx invUxxx : ℝ}
    (hu : u ≠ 0) (hinvUx : invUx = -ux / u ^ 2) :
    Matrix.of ![![(0 : ℂ), 0], ![-lam ^ 2 * (2 * (u : ℂ) * (ut : ℂ)), 0]] -
        Matrix.of
          ![![-2 * lam ^ 2 * (invUxx : ℂ), 4 * lam ^ 2 * (invUx : ℂ)],
            ![-4 * lam ^ 4 * (ux : ℂ) - 2 * lam ^ 2 * (invUxxx : ℂ),
              2 * lam ^ 2 * (invUxx : ℂ)]] +
        (laxM lam u * laxN lam u invUx invUxx - laxN lam u invUx invUxx * laxM lam u) =
      Matrix.of
        ![![(0 : ℂ), 0],
          ![-lam ^ 2 * ((2 * (u : ℂ) * (ut : ℂ)) - 2 * (invUxxx : ℂ)), 0]] := by
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  have hinvC : (invUx : ℂ) = -(ux : ℂ) / (u : ℂ) ^ 2 := by
    rw [hinvUx]
    push_cast
    rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [laxM, laxN, hinvC] <;>
    field_simp [huC] <;> ring

/-- For $\lambda \ne 0$ and $u \ne 0$, the Lax zero-curvature equation holds if and only if
$2 u u_t - 2 (1/u)_{xxx} = 0$, i.e., $(u^2)_t - 2 (1/u)_{xxx} = 0$ (`HDE.tex:90, 125–140`). -/
theorem zeroCurvature_laxM_laxN_eq_zero_iff {lam : ℂ} {u ux ut invUx invUxx invUxxx : ℝ}
    (hlam : lam ≠ 0) (hu : u ≠ 0) (hinvUx : invUx = -ux / u ^ 2) :
    (Matrix.of ![![(0 : ℂ), 0], ![-lam ^ 2 * (2 * (u : ℂ) * (ut : ℂ)), 0]] -
        Matrix.of
          ![![-2 * lam ^ 2 * (invUxx : ℂ), 4 * lam ^ 2 * (invUx : ℂ)],
            ![-4 * lam ^ 4 * (ux : ℂ) - 2 * lam ^ 2 * (invUxxx : ℂ),
              2 * lam ^ 2 * (invUxx : ℂ)]] +
        (laxM lam u * laxN lam u invUx invUxx - laxN lam u invUx invUxx * laxM lam u) = 0) ↔
      2 * u * ut - 2 * invUxxx = 0 := by
  rw [zeroCurvature_laxM_laxN hu hinvUx]
  constructor
  · intro h
    have h10 : -lam ^ 2 * ((2 * (u : ℂ) * (ut : ℂ)) - 2 * (invUxxx : ℂ)) = 0 := by
      simpa using congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 1 0) h
    have hmul : lam ^ 2 * ((2 * (u : ℂ) * (ut : ℂ)) - 2 * (invUxxx : ℂ)) = 0 := by
      linear_combination -h10
    have hrhs : (2 * (u : ℂ) * (ut : ℂ)) - 2 * (invUxxx : ℂ) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hlam)
    have hreal : ((2 * u * ut - 2 * invUxxx : ℝ) : ℂ) = 0 := by
      push_cast
      exact hrhs
    exact Complex.ofReal_eq_zero.mp hreal
  · intro h
    have hC : (2 * (u : ℂ) * (ut : ℂ)) - 2 * (invUxxx : ℂ) = 0 := by
      exact_mod_cast h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hC]

/-! ### Gauge transformation (1) at $\lambda = 0$ and repair of $V_0$ (`HDE.tex:146–173`) -/

/-- Inverse gauge matrix
$P^{-1}(\lambda) = \begin{pmatrix} 1 & 1 \\ -i\lambda & i\lambda \end{pmatrix}$ from (2.3) and
(2.6) (`HDE.tex:156, 207`). -/
noncomputable def gaugePInv (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(1 : ℂ), 1], ![-I * lam, I * lam]]

/-- Gauge matrix
$P(\lambda) = \frac{1}{2}\begin{pmatrix} 1 & i/\lambda \\ 1 & -i/\lambda \end{pmatrix}$ inverting
`gaugePInv` for $\lambda \ne 0$ (`HDE.tex:156`). -/
noncomputable def gaugeP (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(1 / 2 : ℂ), I / (2 * lam)], ![(1 / 2 : ℂ), -I / (2 * lam)]]

theorem gaugeP_mul_gaugePInv {lam : ℂ} (hlam : lam ≠ 0) :
    gaugeP lam * gaugePInv lam = 1 := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [gaugeP, gaugePInv]; field_simp [hlam]; ring_nf; simp [I_sq]; norm_num
  · simp [gaugeP, gaugePInv]; field_simp [hlam]; ring_nf; simp [I_sq]
  · simp [gaugeP, gaugePInv]; field_simp [hlam]; ring_nf; simp [I_sq]
  · simp [gaugeP, gaugePInv]; field_simp [hlam]; ring_nf; simp [I_sq]; norm_num

theorem gaugePInv_mul_gaugeP {lam : ℂ} (hlam : lam ≠ 0) :
    gaugePInv lam * gaugeP lam = 1 := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [gaugeP, gaugePInv]
    norm_num
  · simp [gaugeP, gaugePInv]
    ring
  · simp [gaugeP, gaugePInv]
  · simp [gaugeP, gaugePInv]
    field_simp [hlam]
    ring_nf
    simp [I_sq]

/-- Spatial potential matrix $U_0 = \frac{\lambda q}{2}(\sigma_2 - i\sigma_3)$ at $\lambda = 0$
from (2.3) (`HDE.tex:160`). -/
noncomputable def laxU0 (lam : ℂ) (q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((lam * (q : ℂ)) / 2) • (sigma2 - I • sigma3)

/-- Literal printed temporal matrix $V_0(x, t, \lambda)$ from (2.3) (`HDE.tex:161`), which omits
the factor of $\lambda$ on $(1/u)_{xx}(\sigma_2 - i\sigma_3)$. -/
noncomputable def laxV0Literal (lam : ℂ) (q u invUx invUxx : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 * lam ^ 3) • (((q / u : ℝ) : ℂ) • sigma2 - I • ((u⁻¹ + u - 2 : ℝ) : ℂ) • sigma3) -
    (2 * lam ^ 2 * (invUx : ℂ)) • sigma1 +
    (invUxx : ℂ) • (sigma2 - I • sigma3)

/-- Repaired temporal matrix $V_0^{\mathrm{rep}}(x, t, \lambda)$ for (2.3) (`HDE.tex:161`),
restoring the factor $\lambda$ on $\lambda (1/u)_{xx}(\sigma_2 - i\sigma_3)$. -/
noncomputable def laxV0Repaired (lam : ℂ) (q u invUx invUxx : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 * lam ^ 3) • (((q / u : ℝ) : ℂ) • sigma2 - I • ((u⁻¹ + u - 2 : ℝ) : ℂ) • sigma3) -
    (2 * lam ^ 2 * (invUx : ℂ)) • sigma1 +
    (lam * (invUxx : ℂ)) • (sigma2 - I • sigma3)

/-- Exact spatial $\lambda = 0$ gauge identity (2.3a) (`HDE.tex:149, 160`):
$P M P^{-1} + i\lambda \sigma_3 = U_0$ when $q = u^2 - 1$ and $\lambda \ne 0$. -/
theorem laxU0_gauge_identity {lam : ℂ} (hlam : lam ≠ 0) (u : ℝ) :
    gaugeP lam * laxM lam u * gaugePInv lam + (I * lam) • sigma3 =
      laxU0 lam (u ^ 2 - 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gaugeP, gaugePInv, laxM, laxU0, sigma2_eq_of, sigma3_eq_of] <;>
    field_simp [hlam] <;>
    ring

/-- Repaired temporal $\lambda = 0$ gauge identity (2.3b) (`HDE.tex:150, 161`):
$P N P^{-1} + 4 i \lambda^3 \sigma_3 = V_0^{\mathrm{rep}}$ when $q = u^2 - 1$, $\lambda \ne 0$,
and $u \ne 0$. -/
theorem laxV0Repaired_gauge_identity {lam : ℂ} (hlam : lam ≠ 0) {u : ℝ} (hu : u ≠ 0)
    (invUx invUxx : ℝ) :
    gaugeP lam * laxN lam u invUx invUxx * gaugePInv lam + (4 * I * lam ^ 3) • sigma3 =
      laxV0Repaired lam (u ^ 2 - 1) u invUx invUxx := by
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gaugeP, gaugePInv, laxN, laxV0Repaired, sigma1_eq_of, sigma2_eq_of, sigma3_eq_of] <;>
    field_simp [hlam, huC] <;> ring_nf <;> simp [I_sq] <;> ring

/-- Literal-formula counterexample for $V_0$ in (2.3) (`HDE.tex:161`): whenever
$\lambda \notin \{0, 1\}$, $u \ne 0$, and $(1/u)_{xx} \ne 0$, the printed matrix `laxV0Literal`
differs from the gauged Lax operator $P N P^{-1} + 4 i \lambda^3 \sigma_3$. -/
theorem refute_laxV0Literal_gauge_identity {lam : ℂ} (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    {u invUx invUxx : ℝ} (hu : u ≠ 0) (hinvUxx : invUxx ≠ 0) :
    gaugeP lam * laxN lam u invUx invUxx * gaugePInv lam + (4 * I * lam ^ 3) • sigma3 ≠
      laxV0Literal lam (u ^ 2 - 1) u invUx invUxx := by
  rw [laxV0Repaired_gauge_identity hlam0 hu invUx invUxx]
  intro heq
  have hsub : (laxV0Repaired lam (u ^ 2 - 1) u invUx invUxx -
      laxV0Literal lam (u ^ 2 - 1) u invUx invUxx) 0 0 = 0 := by
    simp [heq]
  have heval : (laxV0Repaired lam (u ^ 2 - 1) u invUx invUxx -
      laxV0Literal lam (u ^ 2 - 1) u invUx invUxx) 0 0 = (lam - 1) * (invUxx : ℂ) * (-I) := by
    simp [laxV0Repaired, laxV0Literal, sigma1_eq_of, sigma2_eq_of, sigma3_eq_of]
    ring
  rw [heval] at hsub
  rcases mul_eq_zero.mp hsub with h12 | hI
  · rcases mul_eq_zero.mp h12 with hlam_sub | hxx
    · exact hlam1 (sub_eq_zero.mp hlam_sub)
    · exact hinvUxx (Complex.ofReal_eq_zero.mp hxx)
  · exact I_ne_zero (neg_eq_zero.mp hI)

/-- Public non-vacuity witness for the hypotheses of `refute_laxV0Literal_gauge_identity`. -/
theorem nonvacuity_laxV0Literal_hypotheses :
    ∃ (lam : ℂ) (u invUx invUxx : ℝ),
      lam ≠ 0 ∧ lam ≠ 1 ∧ 0 < u ∧ invUxx ≠ 0 ∧
      gaugeP lam * laxN lam u invUx invUxx * gaugePInv lam + (4 * I * lam ^ 3) • sigma3 ≠
        laxV0Literal lam (u ^ 2 - 1) u invUx invUxx := by
  refine ⟨2, 1, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  exact refute_laxV0Literal_gauge_identity (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### Gauge transformation (2) at $\lambda = \infty$, scattering, and reconstruction -/

/-- Diagonal amplitude gauge matrix
$D(u) = \begin{pmatrix} \sqrt{u} & 0 \\ 0 & 1/\sqrt{u} \end{pmatrix}$ from (2.6)
(`HDE.tex:210–213`). -/
noncomputable def gaugeD (u : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(Real.sqrt u : ℂ), 0], ![0, ((Real.sqrt u)⁻¹ : ℂ)]]

/-- Inverse diagonal gauge matrix $D(u)^{-1}$ (`HDE.tex:210`). -/
noncomputable def gaugeDInv (u : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![((Real.sqrt u)⁻¹ : ℂ), 0], ![0, (Real.sqrt u : ℂ)]]

theorem gaugeD_mul_gaugeDInv {u : ℝ} (hu : 0 < u) : gaugeD u * gaugeDInv u = 1 := by
  have hs : (Real.sqrt u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hu).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gaugeD, gaugeDInv, hs]

/-- Spatial potential matrix $U = \frac{q_x}{4 u^2} \sigma_1$ at $\lambda = \infty$ from (2.7)
(`HDE.tex:225`). -/
noncomputable def laxU (qx u : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((qx / (4 * u ^ 2) : ℝ) : ℂ) • sigma1

/-- Temporal potential matrix $V(x, t, \lambda)$ at $\lambda = \infty$ from (2.7)
(`HDE.tex:226`). -/
noncomputable def laxV (lam : ℂ) (u invUx invUxx invUxxx : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-2 * lam ^ 2 * (invUx : ℂ)) • sigma1 +
    lam • (((u⁻¹ * invUxx : ℝ) : ℂ) • sigma2 - (I / 2) • ((invUx ^ 2 : ℝ) : ℂ) • sigma3) +
    ((invUxxx / (2 * u ^ 2) : ℝ) : ℂ) • sigma1

/-- Symmetry $\sigma_1 U(x, t) \sigma_1 = U(x, t)$ underlying the Jost symmetry (2.16)
(`HDE.tex:285`). -/
theorem sigma1_mul_laxU_mul_sigma1 (qx u : ℝ) :
    sigma1 * laxU qx u * sigma1 = laxU qx u := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [laxU, sigma1_eq_of]

/-- Exact spatial $\lambda = \infty$ gauge identity (2.7a) (`HDE.tex:218, 225`):
for $\Phi = P D \varphi$ with $q_x = 2 u u_x$, $u > 0$, and $\lambda \ne 0$,
$((P D)_x + P D M)(P D)^{-1} + i\lambda u \sigma_3 = U$. -/
theorem laxU_gauge_identity {lam : ℂ} (hlam : lam ≠ 0) {u ux : ℝ} (hu : 0 < u) :
    let dSqrt : ℂ := ((ux / (2 * Real.sqrt u) : ℝ) : ℂ)
    let dInvSqrt : ℂ := ((-ux / (2 * u * Real.sqrt u) : ℝ) : ℂ)
    let Dx : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![dSqrt, 0], ![0, dInvSqrt]]
    (gaugeP lam * Dx + gaugeP lam * gaugeD u * laxM lam u) * (gaugeDInv u * gaugePInv lam) +
        (I * lam * (u : ℂ)) • sigma3 =
      laxU (2 * u * ux) u := by
  have hs_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hsC : (Real.sqrt u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have hsq : (Real.sqrt u : ℂ) ^ 2 = (u : ℂ) := by
    exact_mod_cast Real.sq_sqrt hu.le
  have hsq4 : (Real.sqrt u : ℂ) ^ 4 = (u : ℂ) ^ 2 := by
    linear_combination ((Real.sqrt u : ℂ) ^ 2 + (u : ℂ)) * hsq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gaugeP, gaugePInv, gaugeD, gaugeDInv, laxM, laxU, sigma1_eq_of, sigma3_eq_of] <;>
    field_simp [hlam, hsC, huC] <;> ring_nf <;> simp [I_sq, hsq, hsq4] <;> ring

/-- Exact temporal $\lambda = \infty$ gauge identity (2.7b) (`HDE.tex:219, 226`):
along solutions of the transformed Harry Dym equation $u_t = \frac{1}{u}(1/u)_{xxx}$ with $u > 0$
and $\lambda \ne 0$, $((P D)_t + P D N)(P D)^{-1} + i[\lambda(\frac{1}{u}(1/u)_{xx} -
\frac{1}{2}((1/u)_x)^2) + 4\lambda^3]\sigma_3 = V$. -/
theorem laxV_gauge_identity {lam : ℂ} (hlam : lam ≠ 0) {u invUx invUxx invUxxx : ℝ}
    (hu : 0 < u) :
    let ut : ℝ := u⁻¹ * invUxxx
    let dSqrt : ℂ := ((ut / (2 * Real.sqrt u) : ℝ) : ℂ)
    let dInvSqrt : ℂ := ((-ut / (2 * u * Real.sqrt u) : ℝ) : ℂ)
    let Dt : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![dSqrt, 0], ![0, dInvSqrt]]
    let diagCoeff : ℂ :=
      I * (lam * (((u⁻¹ * invUxx - (1 / 2 : ℝ) * invUx ^ 2 : ℝ) : ℂ)) + 4 * lam ^ 3)
    (gaugeP lam * Dt + gaugeP lam * gaugeD u * laxN lam u invUx invUxx) *
          (gaugeDInv u * gaugePInv lam) + diagCoeff • sigma3 =
      laxV lam u invUx invUxx invUxxx := by
  have hs_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hsC : (Real.sqrt u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have hsq : (Real.sqrt u : ℂ) ^ 2 = (u : ℂ) := by
    exact_mod_cast Real.sq_sqrt hu.le
  have hsq4 : (Real.sqrt u : ℂ) ^ 4 = (u : ℂ) ^ 2 := by
    linear_combination ((Real.sqrt u : ℂ) ^ 2 + (u : ℂ)) * hsq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gaugeP, gaugePInv, gaugeD, gaugeDInv, laxN, laxV, sigma1_eq_of, sigma2_eq_of,
      sigma3_eq_of] <;>
    field_simp [hlam, hsC, huC] <;> ring_nf <;> simp [I_sq, hsq, hsq4] <;> ring

/-- Real-axis scattering matrix
$s(\lambda) = \begin{pmatrix} a & \bar{b} \\ b & \bar{a} \end{pmatrix}$ from (2.18)
(`HDE.tex:294–297`). -/
noncomputable def scatteringMatrix (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![a, starRingEnd ℂ b], ![b, starRingEnd ℂ a]]

/-- Reflection coefficient $r(\lambda) = b(\lambda) / a(\lambda)$ (`HDE.tex:309`). -/
noncomputable def reflectionCoeff (a b : ℂ) : ℂ :=
  b / a

/-- Determinant identity $\det s(\lambda) = |a|^2 - |b|^2$ on $\mathbb{R}$ (`HDE.tex:299`). -/
theorem det_scatteringMatrix (a b : ℂ) :
    (scatteringMatrix a b).det = (Complex.normSq a : ℂ) - (Complex.normSq b : ℂ) := by
  simp only [scatteringMatrix, Matrix.det_fin_two, of_apply, cons_val_zero, cons_val_one]
  rw [Complex.mul_conj, mul_comm (starRingEnd ℂ b) b, Complex.mul_conj]

/-- Unimodularity $\det s(\lambda) = 1$ on $\mathbb{R}$ forces $1 \le \|a(\lambda)\|$ and strict
contraction $\|r(\lambda)\|^2 < 1$ with $1 - \|r(\lambda)\|^2 = \|a(\lambda)\|^{-2} > 0$
(`HDE.tex:299, 309, 560`). -/
theorem norm_one_le_and_reflection_lt_one_of_det_eq_one {a b : ℂ}
    (hdet : (scatteringMatrix a b).det = 1) :
    1 ≤ ‖a‖ ∧ ‖reflectionCoeff a b‖ ^ 2 < 1 ∧
      1 - ‖reflectionCoeff a b‖ ^ 2 = (‖a‖ ^ 2)⁻¹ := by
  have hreal : Complex.normSq a - Complex.normSq b = 1 := by
    have hC := (det_scatteringMatrix a b).symm.trans hdet
    exact_mod_cast hC
  have hb_nonneg : 0 ≤ Complex.normSq b := Complex.normSq_nonneg b
  have ha_sq : 1 ≤ Complex.normSq a := by linarith
  have ha_norm_sq : Complex.normSq a = ‖a‖ ^ 2 := Complex.normSq_eq_norm_sq a
  have hb_norm_sq : Complex.normSq b = ‖b‖ ^ 2 := Complex.normSq_eq_norm_sq b
  have ha_ge : 1 ≤ ‖a‖ := by
    nlinarith [norm_nonneg a, ha_sq, ha_norm_sq]
  have ha_pos : 0 < ‖a‖ ^ 2 := by linarith
  have hr_sq : ‖reflectionCoeff a b‖ ^ 2 = ‖b‖ ^ 2 / ‖a‖ ^ 2 := by
    rw [reflectionCoeff, norm_div, div_pow]
  have h1mr : 1 - ‖reflectionCoeff a b‖ ^ 2 = (‖a‖ ^ 2)⁻¹ := by
    rw [hr_sq]
    field_simp [ha_pos.ne']
    linarith [hreal, ha_norm_sq, hb_norm_sq]
  have hr_lt : ‖reflectionCoeff a b‖ ^ 2 < 1 := by
    have hinv_pos : 0 < (‖a‖ ^ 2)⁻¹ := inv_pos.mpr ha_pos
    linarith [h1mr, hinv_pos]
  exact ⟨ha_ge, hr_lt, h1mr⟩

/-- Gauge bridge matrix
$G(u) = \frac{1}{2}\begin{pmatrix} \sqrt{u} + 1/\sqrt{u} & \sqrt{u} - 1/\sqrt{u} \\
\sqrt{u} - 1/\sqrt{u} & \sqrt{u} + 1/\sqrt{u} \end{pmatrix}$ from (2.21) (`HDE.tex:332`). -/
noncomputable def gaugeG (u : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) •
    Matrix.of
      ![![(Real.sqrt u : ℂ) + ((Real.sqrt u)⁻¹ : ℂ),
          (Real.sqrt u : ℂ) - ((Real.sqrt u)⁻¹ : ℂ)],
        ![(Real.sqrt u : ℂ) - ((Real.sqrt u)⁻¹ : ℂ),
          (Real.sqrt u : ℂ) + ((Real.sqrt u)⁻¹ : ℂ)]]

/-- Exact factorization $G(u) = P(\lambda) D(u) P(\lambda)^{-1}$ from (2.21) (`HDE.tex:332`),
independent of $\lambda \ne 0$. -/
theorem gaugeG_eq_mul {lam : ℂ} (hlam : lam ≠ 0) (u : ℝ) :
    gaugeP lam * gaugeD u * gaugePInv lam = gaugeG u := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gaugeP, gaugePInv, gaugeD, gaugeG] <;>
    field_simp [hlam] <;> ring_nf <;> simp [I_sq] <;> ring

/-- Potential reconstruction identity $q = (\mu_1 \mu_2)^2 - 1$ at $\lambda = 0$ from (3.8)–(3.11)
and (3.19) (`HDE.tex:406–420, 479`), where $(\mu_1, \mu_2) = (1, 1) G(u)$ and $u = \sqrt{1 + q}$. -/
theorem reconstructPotential_gaugeG {q : ℝ} (hq : 0 < 1 + q) :
    let u := Real.sqrt (1 + q)
    let μ₁ := gaugeG u 0 0 + gaugeG u 1 0
    let μ₂ := gaugeG u 0 1 + gaugeG u 1 1
    (μ₁ * μ₂) ^ 2 - 1 = (q : ℂ) := by
  have hu_pos : 0 < Real.sqrt (1 + q) := Real.sqrt_pos.mpr hq
  have hsq1 : (Real.sqrt (Real.sqrt (1 + q)) : ℂ) ^ 2 = (Real.sqrt (1 + q) : ℂ) := by
    exact_mod_cast Real.sq_sqrt hu_pos.le
  have hsq2 : (Real.sqrt (1 + q) : ℂ) ^ 2 = 1 + (q : ℂ) := by
    exact_mod_cast Real.sq_sqrt hq.le
  dsimp
  have hsum1 : gaugeG (Real.sqrt (1 + q)) 0 0 + gaugeG (Real.sqrt (1 + q)) 1 0 =
      (Real.sqrt (Real.sqrt (1 + q)) : ℂ) := by
    simp [gaugeG]
    ring
  have hsum2 : gaugeG (Real.sqrt (1 + q)) 0 1 + gaugeG (Real.sqrt (1 + q)) 1 1 =
      (Real.sqrt (Real.sqrt (1 + q)) : ℂ) := by
    simp [gaugeG]
    ring
  rw [hsum1, hsum2]
  calc
    ((Real.sqrt (Real.sqrt (1 + q)) : ℂ) * (Real.sqrt (Real.sqrt (1 + q)) : ℂ)) ^ 2 - 1
      = ((Real.sqrt (Real.sqrt (1 + q)) : ℂ) ^ 2) ^ 2 - 1 := by ring
    _ = (Real.sqrt (1 + q) : ℂ) ^ 2 - 1 := by rw [hsq1]
    _ = (q : ℂ) := by rw [hsq2]; ring

/-- Real-axis Riemann–Hilbert jump matrix $\hat{J}(y, t, \lambda)$ from (3.13) (`HDE.tex:429`). -/
noncomputable def jumpHat (r phaseExp : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of
    ![![(1 : ℂ) - ‖r‖ ^ 2, -starRingEnd ℂ r * phaseExp⁻¹],
      ![r * phaseExp, 1]]

/-- Upper-lower factorization of $\hat{J}$ for $|\lambda| > \lambda_0$ (`HDE.tex:612–619`). -/
theorem jumpHat_factor_outer (r phaseExp : ℂ) (hp : phaseExp ≠ 0) :
    jumpHat r phaseExp =
      Matrix.of ![![(1 : ℂ), -starRingEnd ℂ r * phaseExp⁻¹], ![0, 1]] *
        Matrix.of ![![(1 : ℂ), 0], ![r * phaseExp, 1]] := by
  have hnorm : (starRingEnd ℂ r) * r = (‖r‖ ^ 2 : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have hcancel : (starRingEnd ℂ r * phaseExp⁻¹) * (r * phaseExp) = (‖r‖ : ℂ) ^ 2 := by
    calc
      (starRingEnd ℂ r * phaseExp⁻¹) * (r * phaseExp) =
          (starRingEnd ℂ r * r) * (phaseExp⁻¹ * phaseExp) := by ring
      _ = (‖r‖ : ℂ) ^ 2 * 1 := by rw [hnorm, inv_mul_cancel₀ hp]
      _ = (‖r‖ : ℂ) ^ 2 := mul_one _
  ext i j
  fin_cases i <;> fin_cases j
  · simp [jumpHat]
    linear_combination hcancel
  · simp [jumpHat]
  · simp [jumpHat]
  · simp [jumpHat]

/-- Lower-diagonal-upper factorization of $\hat{J}$ for $|\lambda| < \lambda_0$ when $|r| < 1$
(`HDE.tex:620–632`). -/
theorem jumpHat_factor_inner (r phaseExp : ℂ) (hp : phaseExp ≠ 0) (hr : ‖r‖ ^ 2 ≠ 1) :
    let d : ℂ := 1 - (‖r‖ ^ 2 : ℂ)
    jumpHat r phaseExp =
      Matrix.of ![![(1 : ℂ), 0], ![(r / d) * phaseExp, 1]] *
        Matrix.of ![![d, 0], ![0, d⁻¹]] *
        Matrix.of ![![(1 : ℂ), -(starRingEnd ℂ r / d) * phaseExp⁻¹], ![0, 1]] := by
  have hd : (1 : ℂ) - (‖r‖ : ℂ) ^ 2 ≠ 0 := by
    intro h0
    apply hr
    have hR : (1 : ℝ) - ‖r‖ ^ 2 = 0 := by exact_mod_cast h0
    linarith
  have hnorm : r * (starRingEnd ℂ r) = (‖r‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have hcancel :
      (r / (1 - (‖r‖ : ℂ) ^ 2) * phaseExp * (1 - (‖r‖ : ℂ) ^ 2)) *
        (-(starRingEnd ℂ r / (1 - (‖r‖ : ℂ) ^ 2)) * phaseExp⁻¹) +
        (1 - (‖r‖ : ℂ) ^ 2)⁻¹ = 1 := by
    have hp_inv : phaseExp * phaseExp⁻¹ = 1 := mul_inv_cancel₀ hp
    calc
      (r / (1 - (‖r‖ : ℂ) ^ 2) * phaseExp * (1 - (‖r‖ : ℂ) ^ 2)) *
          (-(starRingEnd ℂ r / (1 - (‖r‖ : ℂ) ^ 2)) * phaseExp⁻¹) +
          (1 - (‖r‖ : ℂ) ^ 2)⁻¹
        = -((r * starRingEnd ℂ r) * (phaseExp * phaseExp⁻¹) *
            ((1 - (‖r‖ : ℂ) ^ 2) / (1 - (‖r‖ : ℂ) ^ 2))) /
            (1 - (‖r‖ : ℂ) ^ 2) + (1 - (‖r‖ : ℂ) ^ 2)⁻¹ := by ring
      _ = -((‖r‖ : ℂ) ^ 2 * 1 * 1) / (1 - (‖r‖ : ℂ) ^ 2) +
            (1 - (‖r‖ : ℂ) ^ 2)⁻¹ := by rw [hnorm, hp_inv, div_self hd]
      _ = (1 - (‖r‖ : ℂ) ^ 2) / (1 - (‖r‖ : ℂ) ^ 2) := by
          rw [inv_eq_one_div]
          ring
      _ = 1 := div_self hd
  ext i j
  fin_cases i <;> fin_cases j
  · simp [jumpHat]
  · simp [jumpHat]
    field_simp [hp, hd]
  · simp [jumpHat]
    field_simp [hp, hd]
  · simp [jumpHat]
    linear_combination -hcancel

/-! ### Refutation of Assumption 1 and $\mathbb{C}_+$ Discrete Spectrum -/

/-- Sturm–Liouville / Wadati–Konno–Ichikawa positivity theorem for the spatial Lax spectral ODE
$\psi''(x) = -\lambda^2 (1 + q_0(x)) \psi(x)$ (`HDE.tex:119`): under the standing lower bound
$q_0(x) \ge -1$, every non-identically-zero $C^2$ bound state vanishing at $\pm\infty$ with
square-integrable derivative and weighted $L^2$ norm satisfies $\lambda^2 \in (0, +\infty)$, hence
$\mathrm{Im}\lambda = 0$ and $\lambda \ne 0$. -/
theorem wki_boundState_eigenvalue_real_nonzero {q₀ : ℝ → ℝ} {lam : ℂ} {ψ ψ' ψ'' : ℝ → ℂ}
    (hq_ge : ∀ x : ℝ, -1 ≤ q₀ x)
    (hψ_deriv : ∀ x : ℝ, HasDerivAt ψ (ψ' x) x)
    (hψ'_deriv : ∀ x : ℝ, HasDerivAt ψ' (ψ'' x) x)
    (hψ'_cont : Continuous ψ')
    (hode : ∀ x : ℝ, ψ'' x = -lam ^ 2 * ((1 + q₀ x : ℝ) : ℂ) * ψ x)
    (hψ_nontriv : ∃ x₀ : ℝ, ψ x₀ ≠ 0)
    (hψ_top : Filter.Tendsto ψ Filter.atTop (nhds 0))
    (hflux_bot : Filter.Tendsto (fun x : ℝ ↦ starRingEnd ℂ (ψ x) * ψ' x) Filter.atBot (nhds 0))
    (hflux_top : Filter.Tendsto (fun x : ℝ ↦ starRingEnd ℂ (ψ x) * ψ' x) Filter.atTop (nhds 0))
    (hint_dψ : Integrable (fun x : ℝ ↦ ‖ψ' x‖ ^ 2) volume)
    (hint_wψ : Integrable (fun x : ℝ ↦ (1 + q₀ x) * ‖ψ x‖ ^ 2) volume) :
    lam.im = 0 ∧ lam ≠ 0 := by
  let flux : ℝ → ℂ := fun x ↦ starRingEnd ℂ (ψ x) * ψ' x
  let flux' : ℝ → ℂ := fun x ↦
    ((‖ψ' x‖ ^ 2 : ℝ) : ℂ) - lam ^ 2 * (((1 + q₀ x) * ‖ψ x‖ ^ 2 : ℝ) : ℂ)
  have hflux_deriv : ∀ x : ℝ, HasDerivAt flux (flux' x) x := by
    intro x
    have hconj : HasDerivAt (fun y : ℝ ↦ starRingEnd ℂ (ψ y)) (starRingEnd ℂ (ψ' x)) x :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt x (hψ_deriv x)
    have hprod := hconj.mul (hψ'_deriv x)
    refine hprod.congr_deriv ?_
    rw [hode x]
    have h1 : starRingEnd ℂ (ψ' x) * ψ' x = ((‖ψ' x‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : starRingEnd ℂ (ψ x) * (-lam ^ 2 * ((1 + q₀ x : ℝ) : ℂ) * ψ x) =
        -lam ^ 2 * (((1 + q₀ x) * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      calc
        starRingEnd ℂ (ψ x) * (-lam ^ 2 * ((1 + q₀ x : ℝ) : ℂ) * ψ x)
          = -lam ^ 2 * ((1 + q₀ x : ℝ) : ℂ) * (ψ x * starRingEnd ℂ (ψ x)) := by ring
        _ = -lam ^ 2 * ((1 + q₀ x : ℝ) : ℂ) * ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        _ = -lam ^ 2 * (((1 + q₀ x) * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    simp only [flux', h1, h2]
    ring
  have hint_flux' : Integrable flux' volume :=
    hint_dψ.ofReal.sub (hint_wψ.ofReal.const_mul (lam ^ 2))
  have hint_zero : (∫ x : ℝ, flux' x) = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hflux_deriv hint_flux' hflux_bot hflux_top
  let A : ℝ := ∫ x : ℝ, ‖ψ' x‖ ^ 2
  let B : ℝ := ∫ x : ℝ, (1 + q₀ x) * ‖ψ x‖ ^ 2
  have hAB : (A : ℂ) = lam ^ 2 * (B : ℂ) := by
    have hA_int : (∫ x : ℝ, ((‖ψ' x‖ ^ 2 : ℝ) : ℂ)) = (A : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hint_dψ
    have hB_int : (∫ x : ℝ, (((1 + q₀ x) * ‖ψ x‖ ^ 2 : ℝ) : ℂ)) = (B : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hint_wψ
    have hsub := integral_sub hint_dψ.ofReal (hint_wψ.ofReal.const_mul (lam ^ 2))
    have hlin : (∫ x : ℝ, flux' x) = (A : ℂ) - lam ^ 2 * (B : ℂ) := by
      calc
        (∫ x : ℝ, flux' x) =
            (∫ x : ℝ, ((‖ψ' x‖ ^ 2 : ℝ) : ℂ)) -
              ∫ x : ℝ, lam ^ 2 * (((1 + q₀ x) * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := hsub
        _ = (A : ℂ) - lam ^ 2 * (B : ℂ) := by
            rw [hA_int, integral_const_mul, hB_int]
    exact sub_eq_zero.mp (hlin.symm.trans hint_zero)
  have hA_pos : 0 < A := by
    have hA_nonneg : 0 ≤ A := integral_nonneg fun x ↦ sq_nonneg ‖ψ' x‖
    refine lt_of_le_of_ne hA_nonneg fun hA0 ↦ ?_
    have hψ'_zero : ∀ x : ℝ, ψ' x = 0 := by
      intro x₁
      by_contra hx₁
      have hc_pos : 0 < ‖ψ' x₁‖ ^ 2 / 2 := by
        have hn : 0 < ‖ψ' x₁‖ := norm_pos_iff.mpr hx₁
        positivity
      have hcont_sq : Continuous (fun x : ℝ ↦ ‖ψ' x‖ ^ 2) := (continuous_norm.comp hψ'_cont).pow 2
      have hlt_self : ‖ψ' x₁‖ ^ 2 / 2 < ‖ψ' x₁‖ ^ 2 := by linarith [hc_pos]
      have hnhds : {x : ℝ | ‖ψ' x₁‖ ^ 2 / 2 < ‖ψ' x‖ ^ 2} ∈ nhds x₁ :=
        (isOpen_lt continuous_const hcont_sq).mem_nhds hlt_self
      rcases Metric.mem_nhds_iff.mp hnhds with ⟨δ, hδ_pos, hball⟩
      have hsub : Icc x₁ (x₁ + δ / 2) ⊆ Metric.ball x₁ δ := fun y hy ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hy.1])]
        linarith [hy.2]
      have hle1 : ∫ _x in Icc x₁ (x₁ + δ / 2), (‖ψ' x₁‖ ^ 2 / 2) ≤
          ∫ x in Icc x₁ (x₁ + δ / 2), ‖ψ' x‖ ^ 2 := by
        refine setIntegral_mono_on (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
          hint_dψ.integrableOn measurableSet_Icc fun y hy ↦ le_of_lt (hball (hsub hy))
      have hle2 : ∫ x in Icc x₁ (x₁ + δ / 2), ‖ψ' x‖ ^ 2 ≤ A :=
        setIntegral_le_integral hint_dψ (Filter.Eventually.of_forall fun y ↦ sq_nonneg ‖ψ' y‖)
      have hconst_int : ∫ _x in Icc x₁ (x₁ + δ / 2), (‖ψ' x₁‖ ^ 2 / 2) =
          (δ / 2) * (‖ψ' x₁‖ ^ 2 / 2) := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
        ring
      have hpos_prod : 0 < (δ / 2) * (‖ψ' x₁‖ ^ 2 / 2) := by positivity
      linarith [hA0, hle1, hle2, hconst_int, hpos_prod]
    rcases hψ_nontriv with ⟨x₀, hx₀⟩
    have hconst_ψ : ∀ R : ℝ, x₀ ≤ R → ψ R = ψ x₀ := by
      intro R hR
      have hd0 : ∀ y ∈ Set.uIcc x₀ R, HasDerivAt ψ 0 y := fun y _ ↦ by
        simpa [hψ'_zero y] using hψ_deriv y
      have hint0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd0 intervalIntegrable_const
      simp only [intervalIntegral.integral_zero] at hint0
      exact sub_eq_zero.mp hint0.symm
    have htend : Filter.Tendsto ψ Filter.atTop (nhds (ψ x₀)) :=
      tendsto_const_nhds.congr'
        ((Filter.eventually_ge_atTop x₀).mono fun R hR ↦ (hconst_ψ R hR).symm)
    exact hx₀ (tendsto_nhds_unique htend hψ_top)
  have hB_nonneg : 0 ≤ B :=
    integral_nonneg fun x ↦ mul_nonneg (by linarith [hq_ge x]) (sq_nonneg ‖ψ x‖)
  have hB_ne : B ≠ 0 := by
    intro hB0
    rw [hB0, Complex.ofReal_zero, mul_zero] at hAB
    exact hA_pos.ne' (Complex.ofReal_eq_zero.mp hAB)
  have hB_pos : 0 < B := lt_of_le_of_ne hB_nonneg hB_ne.symm
  have him : (lam ^ 2 * (B : ℂ)).im = 0 := by
    rw [← hAB, Complex.ofReal_im]
  have hre : A = (lam ^ 2 * (B : ℂ)).re := by
    simpa using congrArg Complex.re hAB
  have hsq_im : (lam ^ 2 * (B : ℂ)).im = 2 * lam.re * lam.im * B := by
    have hlam2 : lam ^ 2 = lam * lam := sq lam
    rw [hlam2]
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hsq_re : (lam ^ 2 * (B : ℂ)).re = (lam.re ^ 2 - lam.im ^ 2) * B := by
    have hlam2 : lam ^ 2 = lam * lam := sq lam
    rw [hlam2]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hsq_im] at him
  rw [hsq_re] at hre
  have hprod0 : lam.re = 0 ∨ lam.im = 0 := by
    have h12 : 2 * lam.re * lam.im = 0 :=
      (mul_eq_zero.mp him).resolve_right hB_pos.ne'
    rcases mul_eq_zero.mp h12 with h2re | him0
    · exact Or.inl ((mul_eq_zero.mp h2re).resolve_left two_ne_zero)
    · exact Or.inr him0
  rcases hprod0 with hre0 | him0
  · rw [hre0] at hre
    have hle0 : (0 ^ 2 - lam.im ^ 2) * B ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg lam.im]) hB_pos.le
    linarith
  · refine ⟨him0, ?_⟩
    intro hlam0
    rw [hlam0] at hAB
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hAB
    exact hA_pos.ne' (Complex.ofReal_eq_zero.mp hAB)

private lemma integrable_weighted_norm_sq_of_memWeightedH11 {q₀ : ℝ → ℝ} {ψ ψ' : ℝ → ℂ}
    (hq_H11 : MemWeightedH11 q₀)
    (hψ_deriv : ∀ x : ℝ, HasDerivAt ψ (ψ' x) x)
    (hψ_bot : Filter.Tendsto ψ Filter.atBot (nhds 0))
    (hψ_top : Filter.Tendsto ψ Filter.atTop (nhds 0))
    (hint_ψ : Integrable (fun x : ℝ ↦ ‖ψ x‖ ^ 2) volume) :
    Integrable (fun x : ℝ ↦ (1 + q₀ x) * ‖ψ x‖ ^ 2) volume := by
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun x ↦ (hψ_deriv x).continuousAt
  have hbot1 : ∀ᶠ x in Filter.atBot, ‖ψ x‖ < 1 :=
    (Metric.tendsto_nhds.mp hψ_bot 1 one_pos).mono fun x hx ↦ by simpa using hx
  have htop1 : ∀ᶠ x in Filter.atTop, ‖ψ x‖ < 1 :=
    (Metric.tendsto_nhds.mp hψ_top 1 one_pos).mono fun x hx ↦ by simpa using hx
  rcases Filter.mem_atBot_sets.mp hbot1 with ⟨A, hA⟩
  rcases Filter.mem_atTop_sets.mp htop1 with ⟨B, hB⟩
  let a := min A (-1)
  let b := max B 1
  obtain ⟨M, hM⟩ := isCompact_Icc (a := a) (b := b) |>.exists_bound_of_continuousOn
    (continuous_norm.comp hψ_cont).continuousOn
  let C : ℝ := max (M ^ 2) 1
  have hbound : ∀ x : ℝ, ‖ψ x‖ ^ 2 ≤ C := by
    intro x
    by_cases hxa : x ≤ a
    · have hlt : ‖ψ x‖ < 1 := hA x (le_trans hxa (min_le_left A (-1)))
      have hsq : ‖ψ x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (ψ x)]
      exact le_trans hsq (le_max_right (M ^ 2) 1)
    · by_cases hxb : b ≤ x
      · have hlt : ‖ψ x‖ < 1 := hB x (le_trans (le_max_left B 1) hxb)
        have hsq : ‖ψ x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (ψ x)]
        exact le_trans hsq (le_max_right (M ^ 2) 1)
      · push Not at hxa hxb
        have hxIcc : x ∈ Icc a b := ⟨hxa.le, hxb.le⟩
        have hleM : ‖ψ x‖ ≤ M := by simpa using hM x hxIcc
        have hsq : ‖ψ x‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg (ψ x)) hleM 2
        exact le_trans hsq (le_max_left (M ^ 2) 1)
  have hint_q : Integrable q₀ volume := integrable_of_memWeightedH11 hq_H11
  have hint_qψ : Integrable (fun x : ℝ ↦ q₀ x * ‖ψ x‖ ^ 2) volume := by
    refine (hint_q.norm.const_mul C).mono'
      (hint_q.aestronglyMeasurable.mul
        ((continuous_norm.comp hψ_cont).pow 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖ψ x‖), ← Real.norm_eq_abs]
    calc
      ‖q₀ x‖ * ‖ψ x‖ ^ 2 ≤ ‖q₀ x‖ * C :=
        mul_le_mul_of_nonneg_left (hbound x) (norm_nonneg (q₀ x))
      _ = C * ‖q₀ x‖ := mul_comm _ _
  have heq : (fun x : ℝ ↦ (1 + q₀ x) * ‖ψ x‖ ^ 2) =
      fun x : ℝ ↦ ‖ψ x‖ ^ 2 + q₀ x * ‖ψ x‖ ^ 2 := by
    ext x
    ring
  rw [heq]
  exact hint_ψ.add hint_qψ

/-- **Disproof of `Assumption 1` (bullet 1 — upper-half-plane WKI discrete spectrum)**:
under all standing Section 1–2 hypotheses on $q_0$ (`IsStandingInitialPotential q₀`), no spectral
parameter $\lambda \in \mathbb{C}_+$ ($\mathrm{Im}\lambda > 0$) admits a non-trivial
$C^2 \cap H^1(\mathbb{R})$ bound state of the Harry Dym Lax spectral problem
$\psi_{xx} = -\lambda^2 (1 + q_0(x)) \psi$ (`HDE.tex:119, 311–317`). -/
theorem refute_wki_upperHalfPlane_boundState {q₀ : ℝ → ℝ}
    (hq₀ : IsStandingInitialPotential q₀)
    {lam : ℂ} (hlam_pos : 0 < lam.im) :
    ¬ ∃ (ψ ψ' ψ'' : ℝ → ℂ),
        (∀ x : ℝ, HasDerivAt ψ (ψ' x) x) ∧
        (∀ x : ℝ, HasDerivAt ψ' (ψ'' x) x) ∧
        Continuous ψ' ∧
        (∀ x : ℝ, ψ'' x = -lam ^ 2 * ((1 + q₀ x : ℝ) : ℂ) * ψ x) ∧
        (∃ x₀ : ℝ, ψ x₀ ≠ 0) ∧
        Filter.Tendsto ψ Filter.atBot (nhds 0) ∧
        Filter.Tendsto ψ Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun x : ℝ ↦ starRingEnd ℂ (ψ x) * ψ' x) Filter.atBot (nhds 0) ∧
        Filter.Tendsto (fun x : ℝ ↦ starRingEnd ℂ (ψ x) * ψ' x) Filter.atTop (nhds 0) ∧
        Integrable (fun x : ℝ ↦ ‖ψ x‖ ^ 2) volume ∧
        Integrable (fun x : ℝ ↦ ‖ψ' x‖ ^ 2) volume := by
  rcases (isStandingInitialPotential_def q₀).mp hq₀ with ⟨hq_H11, hq_ge, _⟩
  rintro ⟨ψ, ψ', ψ'', hd1, hd2, hcont, hode, hnontriv, hbot, htop, hfbot, hftop, hint0, hint1⟩
  have hint2 : Integrable (fun x : ℝ ↦ (1 + q₀ x) * ‖ψ x‖ ^ 2) volume :=
    integrable_weighted_norm_sq_of_memWeightedH11 hq_H11 hd1 hbot htop hint0
  have ⟨him0, _⟩ := wki_boundState_eigenvalue_real_nonzero hq_ge hd1 hd2 hcont hode hnontriv
    htop hfbot hftop hint1 hint2
  exact hlam_pos.ne' him0

/-- **Disproof of `Assumption 1` (bullet 1 — Jost Wronskian zeros $a(\lambda) = 0$ in
$\mathbb{C}_+$)**: if $(\psi_-, \psi_-')$ and $(\psi_+, \psi_+')$ are the left and right Lax
solutions associated via $\Phi = P D \varphi$ to Jost columns $\Psi_-^{(1)}, \Psi_+^{(2)}$ at
$\lambda \in \mathbb{C}_+$ (`HDE.tex:203, 233, 301`), they cannot be non-trivially linearly
dependent ($\psi_- = \gamma \psi_+$ with $\gamma \ne 0$). -/
theorem refute_jost_wronskian_zero_upperHalfPlane {q₀ : ℝ → ℝ}
    (hq₀ : IsStandingInitialPotential q₀) {lam : ℂ} (hlam_pos : 0 < lam.im)
    {ψMinus ψMinus' ψMinus'' ψPlus ψPlus' : ℝ → ℂ} {γ : ℂ} (hγ : γ ≠ 0)
    (h_dep : ∀ x : ℝ, ψMinus x = γ * ψPlus x ∧ ψMinus' x = γ * ψPlus' x)
    (hd1 : ∀ x : ℝ, HasDerivAt ψMinus (ψMinus' x) x)
    (hd2 : ∀ x : ℝ, HasDerivAt ψMinus' (ψMinus'' x) x)
    (hcont : Continuous ψMinus')
    (hode : ∀ x : ℝ, ψMinus'' x = -lam ^ 2 * ((1 + q₀ x : ℝ) : ℂ) * ψMinus x)
    (hnontriv_plus : ∃ x₀ : ℝ, ψPlus x₀ ≠ 0)
    (hminus_bot : Filter.Tendsto ψMinus Filter.atBot (nhds 0))
    (hplus_top : Filter.Tendsto ψPlus Filter.atTop (nhds 0))
    (hminus_flux_bot : Filter.Tendsto (fun x : ℝ ↦ starRingEnd ℂ (ψMinus x) * ψMinus' x)
      Filter.atBot (nhds 0))
    (hplus_flux_top : Filter.Tendsto (fun x : ℝ ↦ starRingEnd ℂ (ψPlus x) * ψPlus' x)
      Filter.atTop (nhds 0))
    (hint0 : Integrable (fun x : ℝ ↦ ‖ψMinus x‖ ^ 2) volume)
    (hint1 : Integrable (fun x : ℝ ↦ ‖ψMinus' x‖ ^ 2) volume) :
    False := by
  rcases hnontriv_plus with ⟨x₀, hx₀⟩
  have hnontriv_minus : ∃ x₀ : ℝ, ψMinus x₀ ≠ 0 :=
    ⟨x₀, by rw [(h_dep x₀).1]; exact mul_ne_zero hγ hx₀⟩
  have htop : Filter.Tendsto ψMinus Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun x : ℝ ↦ γ * ψPlus x) Filter.atTop (nhds (γ * 0)) :=
      hplus_top.const_mul γ
    simpa [mul_zero, (funext fun x ↦ (h_dep x).1).symm] using hmul
  have hftop : Filter.Tendsto (fun x : ℝ ↦ starRingEnd ℂ (ψMinus x) * ψMinus' x)
      Filter.atTop (nhds 0) := by
    have heq : (fun x : ℝ ↦ starRingEnd ℂ (ψMinus x) * ψMinus' x) =
        fun x : ℝ ↦ (starRingEnd ℂ γ * γ) * (starRingEnd ℂ (ψPlus x) * ψPlus' x) := by
      ext x
      rw [(h_dep x).1, (h_dep x).2, map_mul]
      ring
    rw [heq]
    simpa using hplus_flux_top.const_mul (starRingEnd ℂ γ * γ)
  exact refute_wki_upperHalfPlane_boundState hq₀ hlam_pos
    ⟨ψMinus, ψMinus', ψMinus'', hd1, hd2, hcont, hode, hnontriv_minus, hminus_bot, htop,
      hminus_flux_bot, hftop, hint0, hint1⟩

/-- Unimodularity $\det s(\lambda) = 1$ on $\mathbb{R}$ (`HDE.tex:283, 294–299`) precludes
$a \in H^{1,1}(\mathbb{R})$ (`Assumption 1`, bullet 2, `HDE.tex:315`). -/
theorem not_memWeightedH11_of_det_scatteringMatrix_eq_one {a b : ℝ → ℂ}
    (hdet : ∀ lam : ℝ, (scatteringMatrix (a lam) (b lam)).det = 1) :
    ¬ MemWeightedH11 a := by
  refine not_memWeightedH11_of_const_le_norm one_pos fun lam ↦ ?_
  exact (norm_one_le_and_reflection_lt_one_of_det_eq_one (hdet lam)).1

/-- **Disproof of `Assumption 1` (`\label{assump}`, `HDE.tex:311–317`)**:
for every initial potential $q_0$ satisfying all standing Section 1 hypotheses
(`IsStandingInitialPotential q₀`), both parts of `Assumption 1` fail:
(1) no $\lambda \in \mathbb{C}_+$ admits a non-trivial $C^2 \cap H^1(\mathbb{R})$ WKI bound state
    of $\psi_{xx} = -\lambda^2 (1 + q_0(x)) \psi$ (hence $\Lambda = \emptyset$, refuting $N \ge 1$
    soliton discrete spectrum), and
(2) no real-axis scattering functions $a, b : \mathbb{R} \to \mathbb{C}$ satisfying
    $\det s(\lambda) = 1$ can satisfy $a \in H^{1,1}(\mathbb{R})$ (even when $N = 0$). -/
theorem refute_assumption1_scattering {q₀ : ℝ → ℝ} (hq₀ : IsStandingInitialPotential q₀) :
    (∀ lam : ℂ, 0 < lam.im →
      ¬ ∃ (ψ ψ' ψ'' : ℝ → ℂ),
          (∀ x : ℝ, HasDerivAt ψ (ψ' x) x) ∧
          (∀ x : ℝ, HasDerivAt ψ' (ψ'' x) x) ∧
          Continuous ψ' ∧
          (∀ x : ℝ, ψ'' x = -lam ^ 2 * ((1 + q₀ x : ℝ) : ℂ) * ψ x) ∧
          (∃ x₀ : ℝ, ψ x₀ ≠ 0) ∧
          Filter.Tendsto ψ Filter.atBot (nhds 0) ∧
          Filter.Tendsto ψ Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun x : ℝ ↦ starRingEnd ℂ (ψ x) * ψ' x) Filter.atBot (nhds 0) ∧
          Filter.Tendsto (fun x : ℝ ↦ starRingEnd ℂ (ψ x) * ψ' x) Filter.atTop (nhds 0) ∧
          Integrable (fun x : ℝ ↦ ‖ψ x‖ ^ 2) volume ∧
          Integrable (fun x : ℝ ↦ ‖ψ' x‖ ^ 2) volume) ∧
    (∀ a b : ℝ → ℂ,
      (∀ lam : ℝ, (scatteringMatrix (a lam) (b lam)).det = 1) → ¬ MemWeightedH11 a) :=
  ⟨fun _ hlam ↦ refute_wki_upperHalfPlane_boundState hq₀ hlam,
    fun _ _ hdet ↦ not_memWeightedH11_of_det_scatteringMatrix_eq_one hdet⟩

private lemma hasDerivAt_real_tanh (t : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh t)⁻¹ ^ 2) t := by
  have hch_ne : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have hdiv : HasDerivAt (fun y : ℝ ↦ Real.sinh y / Real.cosh y)
      ((Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t) / Real.cosh t ^ 2) t :=
    (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hch_ne
  have heq : Real.tanh = fun y : ℝ ↦ Real.sinh y / Real.cosh y :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  refine hdiv.congr_deriv ?_
  have hid : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
  field_simp [hch_ne]
  linear_combination hid

/-- Non-membership of the explicit cusp-soliton profile $x \mapsto (\tanh x)^{-4} - 1$ from (7.8)
(`HDE.tex:1203`) in $H^{1,1}(\mathbb{R})$, owing to its non-integrable $x^{-4}$ singularity at
$x = 0$. -/
theorem not_memWeightedH11_cuspSolitonProfile :
    ¬ MemWeightedH11 (fun x : ℝ ↦ (Real.tanh x)⁻¹ ^ 4 - 1) := by
  intro hH11
  have hint : Integrable (fun x : ℝ ↦ (Real.tanh x)⁻¹ ^ 4 - 1) volume :=
    integrable_of_memWeightedH11 hH11
  have htan_le : ∀ x : ℝ, 0 ≤ x → Real.tanh x ≤ x := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | _
    · simp
    · have hd : ∀ t ∈ Set.uIcc 0 x,
          HasDerivAt (fun y : ℝ ↦ y - Real.tanh y) (1 - (Real.cosh t)⁻¹ ^ 2) t := fun t _ ↦
        (hasDerivAt_id' t).sub (hasDerivAt_real_tanh t)
      have hcont : Continuous (fun t : ℝ ↦ 1 - (Real.cosh t)⁻¹ ^ 2) :=
        continuous_const.sub ((Real.continuous_cosh.inv₀ fun y ↦ (Real.cosh_pos y).ne').pow 2)
      have hftc : ∫ t in (0 : ℝ)..x, (1 - (Real.cosh t)⁻¹ ^ 2) = (x - Real.tanh x) - 0 := by
        simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)
      have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..x, (1 - (Real.cosh t)⁻¹ ^ 2) := by
        refine intervalIntegral.integral_nonneg hx fun t _ ↦ ?_
        have hc : 1 ≤ Real.cosh t := Real.one_le_cosh t
        have hinv : (Real.cosh t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
        have hinv0 : 0 ≤ (Real.cosh t)⁻¹ := inv_nonneg.mpr (Real.cosh_pos t).le
        have hsq : (Real.cosh t)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ hinv0 hinv
        linarith
      linarith
  have hinv_int : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioc (0 : ℝ) (1 / 2)) volume := by
    have hsub_int : IntegrableOn (fun x : ℝ ↦ ((Real.tanh x)⁻¹ ^ 4 - 1) + 1)
        (Ioc (0 : ℝ) (1 / 2)) volume :=
      hint.integrableOn.add ((integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).mono_set
        Ioc_subset_Icc_self)
    refine hsub_int.mono' measurable_inv.aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ?_
    have hx_pos : 0 < x := hx.1
    have hx_half : x ≤ 1 / 2 := hx.2
    have hsh_pos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx_pos
    have hch_pos : 0 < Real.cosh x := Real.cosh_pos x
    have hth_pos : 0 < Real.tanh x := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos hsh_pos hch_pos
    have hth_le : Real.tanh x ≤ x := htan_le x hx_pos.le
    have hinv_ge : x⁻¹ ≤ (Real.tanh x)⁻¹ := inv_anti₀ hth_pos hth_le
    have hx_inv_ge1 : 1 ≤ x⁻¹ := (one_le_inv₀ hx_pos).mpr (by linarith)
    have hp4 : x⁻¹ ≤ x⁻¹ ^ 4 := by
      have hx2 : 1 ≤ x⁻¹ ^ 2 := by nlinarith
      nlinarith
    have hth4 : x⁻¹ ^ 4 ≤ (Real.tanh x)⁻¹ ^ 4 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hx_pos.le) hinv_ge 4
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos)]
    linarith
  let M : ℝ := ∫ x in Ioc (0 : ℝ) (1 / 2), x⁻¹
  let ε : ℝ := (1 / 2 : ℝ) * Real.exp (-(max M 0 + 1))
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < 1 / 2 := by
    have hexp : Real.exp (-(max M 0 + 1)) < Real.exp 0 :=
      Real.exp_lt_exp.mpr (by linarith [le_max_left M 0, le_max_right M 0])
    rw [Real.exp_zero] at hexp
    dsimp [ε]
    linarith
  have hftc_log : ∫ x in ε..(1 / 2 : ℝ), x⁻¹ = Real.log (1 / 2) - Real.log ε := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ ?_) ?_
    · rw [Set.uIcc_of_le hε_lt.le] at hx
      exact Real.hasDerivAt_log (by linarith [hx.1, hε_pos])
    · refine (ContinuousOn.inv₀ (continuous_id'.continuousOn) fun x hx ↦ ?_).intervalIntegrable
      rw [Set.uIcc_of_le hε_lt.le] at hx
      linarith [hx.1, hε_pos]
  have hval : Real.log (1 / 2) - Real.log ε = max M 0 + 1 := by
    dsimp [ε]
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hle_M : ∫ x in ε..(1 / 2 : ℝ), x⁻¹ ≤ M := by
    rw [intervalIntegral.integral_of_le hε_lt.le]
    refine setIntegral_mono_set hinv_int ?_ ?_
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ inv_nonneg.mpr hx.1.le
    · exact Filter.Eventually.of_forall fun x hx ↦ ⟨lt_trans hε_pos hx.1, hx.2⟩
  linarith [hftc_log, hval, hle_M, le_max_left M 0]

end Papers.arxiv_2103_10053
