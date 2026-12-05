module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Partha Guha, Sudip Garai, "Integrable
   modulation, curl forces and parametric Kapitza equation with trapping and escaping",
   arXiv:2104.06319 (v1), https://arxiv.org/abs/2104.06319. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Eisenhart–Duval Lift and Differential-Form Characterization of Modulated Oscillators

This module formalizes Section 2.1 of Partha Guha and Sudip Garai, *"Integrable modulation, curl
forces and parametric Kapitza equation with trapping and escaping"* (`arXiv:2104.06319v1`), under
standard Lean axioms.

## Main definitions and results

* `timeDepOscillatorHamiltonian`, `extendedPhaseHamiltonian`,
  `extendedPhaseHamiltonian_pv_one`: the time-dependent harmonic oscillator Hamiltonian and its
  null Eisenhart–Duval lift Hamiltonian on extended phase space.
* `eisenhartCovariantMetric`, `eisenhartContravariantMetric`,
  `eisenhartCovariantMetric_mul_contravariant`, `eisenhartContravariantMetric_mul_covariant`,
  `det_eisenhartCovariantMetric`, `eisenhartLineElement`, `eisenhartLineElement_eq_quadratic`,
  `extendedPhaseHamiltonian_eq_quadratic`: the $3 \times 3$ covariant and contravariant Lorentzian
  metric matrices on $(t, v, q)$-spacetime, their mutual inversion and determinant, and their
  quadratic form representations of the line element and extended Hamiltonian.
* `dq_sq_expansion`, `lambdaDtCoeff`, `lambdaDqCoeff`, `eisenhartLambdaEval`,
  `eisenhartLineElement_transformed`: the coordinate scaling $q = \tilde{q} y(t)$, expansion of
  $dq^2$, the 1-form $\lambda$, and the transformed Eisenhart–Duval metric decomposition.
* `eisenhartLambdaForm`, `eisenhartLambdaForm_apply`, `partialSnd_lambdaDtCoeff`,
  `partialFst_lambdaDqCoeff`, `curl_eisenhartLambda`, `extDeriv_eisenhartLambdaForm_basis`,
  `prop_2_1_curl_eq_zero_iff`, `prop_2_1_forall_qTilde_curl_eq_zero_iff`,
  `prop_2_1_extDeriv_eq_zero_iff`: the canonical Mathlib differential 1-form $\lambda$ on
  $\mathbb{R} \times \mathbb{R}$, its exterior derivative $d\lambda$, and Proposition 2.1
  characterizing closedness $d\lambda = 0$ by the Sturm–Liouville equation
  $\frac{d}{dt}(m(t)\dot{y}(t)) + m(t)\omega(t)^2 y(t) = 0$.
* `sturmLiouville_inv_omega_eq`, `sturmLiouville_inv_omega_iff`: recovery of the
  Bartuccelli–Gentile integrable modulated oscillator equation when $m(t) = 1 / \omega(t)$.
* `bigLambdaDtCoeff`, `bigLambdaDqCoeff`, `eisenhartBigLambdaEval`, `eisenhartBigLambdaForm`,
  `eisenhartLineElement_nonlinear_transformed`, `curl_eisenhartBigLambda`,
  `bigLambda_curl_eq_zero_iff`, `extDeriv_eisenhartBigLambdaForm_eq_zero_iff`,
  `extDeriv_eisenhartBigLambdaForm_eq_zero_iff_comp`,
  `extDeriv_eisenhartLambdaForm_cos_eq_zero`: the nonlinear coordinate scaling
  $q = Q F(y(t))$, the generalized 1-form $\Lambda$, its transformed line element and closedness
  equivalence, and a concrete harmonic non-vacuity witness.
-/

@[expose] public section

namespace Papers.arxiv_2104_06319

open Matrix

/-! ### 1. Eisenhart–Duval Lift Hamiltonian and Lorentzian Metric -/

/-- Time-dependent harmonic oscillator Hamiltonian
$H(t, q, p_q) = \frac{p_q^2}{2 m(t)} + \frac{1}{2} m(t) \omega(t)^2 q^2$. -/
noncomputable def timeDepOscillatorHamiltonian (m ω : ℝ → ℝ) (t q pq : ℝ) : ℝ :=
  pq ^ 2 / (2 * m t) + (1 / 2) * m t * (ω t) ^ 2 * q ^ 2

/-- Extended phase-space null Hamiltonian
$\mathcal{H}(t, q, p_t, p_v, p_q) = 2 p_t p_v + \frac{p_q^2}{m(t)} + m(t) \omega(t)^2 q^2 p_v^2$. -/
noncomputable def extendedPhaseHamiltonian (m ω : ℝ → ℝ) (t q pt pv pq : ℝ) : ℝ :=
  2 * pt * pv + pq ^ 2 / m t + m t * (ω t) ^ 2 * q ^ 2 * pv ^ 2

/-- Projective reduction of the extended phase-space Hamiltonian at $p_v = 1$:
$\mathcal{H}(t, q, p_t, 1, p_q) = 2 (H(t, q, p_q) + p_t)$. -/
theorem extendedPhaseHamiltonian_pv_one (m ω : ℝ → ℝ) (t q pt pq : ℝ) :
    extendedPhaseHamiltonian m ω t q pt 1 pq =
      2 * (timeDepOscillatorHamiltonian m ω t q pq + pt) := by
  simp only [extendedPhaseHamiltonian, timeDepOscillatorHamiltonian]
  ring

/-- Covariant $3 \times 3$ Eisenhart–Duval Lorentzian metric matrix $g_{\mu\nu}$ in coordinates
$(t, v, q)$ indexed by `0, 1, 2`. -/
def eisenhartCovariantMetric (m ω : ℝ → ℝ) (t q : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -m t * (ω t) ^ 2 * q ^ 2
    | 0, 1 => 1
    | 1, 0 => 1
    | 2, 2 => m t
    | _, _ => 0

/-- Contravariant $3 \times 3$ Eisenhart–Duval inverse metric matrix $g^{\mu\nu}$ in coordinates
$(t, v, q)$ indexed by `0, 1, 2`. -/
noncomputable def eisenhartContravariantMetric (m ω : ℝ → ℝ) (t q : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => m t * (ω t) ^ 2 * q ^ 2
    | 2, 2 => 1 / m t
    | _, _ => 0

/-- The covariant Eisenhart–Duval metric matrix $g_{\mu\nu}$ is symmetric. -/
theorem isSymm_eisenhartCovariantMetric (m ω : ℝ → ℝ) (t q : ℝ) :
    (eisenhartCovariantMetric m ω t q).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The contravariant Eisenhart–Duval metric matrix $g^{\mu\nu}$ is symmetric. -/
theorem isSymm_eisenhartContravariantMetric (m ω : ℝ → ℝ) (t q : ℝ) :
    (eisenhartContravariantMetric m ω t q).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- When $m(t) \neq 0$, the covariant and contravariant Eisenhart–Duval metric matrices are right
inverses: $g_{\mu\alpha} g^{\alpha\nu} = \delta_\mu^\nu$. -/
theorem eisenhartCovariantMetric_mul_contravariant (m ω : ℝ → ℝ) (t q : ℝ) (hm : m t ≠ 0) :
    eisenhartCovariantMetric m ω t q * eisenhartContravariantMetric m ω t q = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [eisenhartCovariantMetric, eisenhartContravariantMetric, hm]

/-- When $m(t) \neq 0$, the contravariant and covariant Eisenhart–Duval metric matrices are left
inverses: $g^{\mu\alpha} g_{\alpha\nu} = \delta^\mu_\nu$. -/
theorem eisenhartContravariantMetric_mul_covariant (m ω : ℝ → ℝ) (t q : ℝ) (hm : m t ≠ 0) :
    eisenhartContravariantMetric m ω t q * eisenhartCovariantMetric m ω t q = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [eisenhartCovariantMetric, eisenhartContravariantMetric, hm]

/-- The determinant of the covariant Eisenhart–Duval metric matrix is $\det(g_{\mu\nu}) = -m(t)$,
confirming its non-degenerate Lorentzian signature whenever $m(t) > 0$. -/
theorem det_eisenhartCovariantMetric (m ω : ℝ → ℝ) (t q : ℝ) :
    (eisenhartCovariantMetric m ω t q).det = -m t := by
  rw [Matrix.det_fin_three]
  simp [eisenhartCovariantMetric]

/-- The determinant of the contravariant Eisenhart–Duval metric matrix is
$\det(g^{\mu\nu}) = -1 / m(t)$. -/
theorem det_eisenhartContravariantMetric (m ω : ℝ → ℝ) (t q : ℝ) :
    (eisenhartContravariantMetric m ω t q).det = -(1 / m t) := by
  rw [Matrix.det_fin_three]
  simp [eisenhartContravariantMetric]

/-- Eisenhart–Duval spacetime line element
$ds^2 = 2 dt\,dv + m(t) dq^2 - m(t) \omega(t)^2 q^2 dt^2$. -/
def eisenhartLineElement (m ω : ℝ → ℝ) (t q dt dv dq : ℝ) : ℝ :=
  2 * dt * dv + m t * dq ^ 2 - m t * (ω t) ^ 2 * q ^ 2 * dt ^ 2

/-- The Eisenhart–Duval line element equals the quadratic form of `eisenhartCovariantMetric`
evaluated on the displacement vector $(dt, dv, dq)$. -/
theorem eisenhartLineElement_eq_quadratic (m ω : ℝ → ℝ) (t q dt dv dq : ℝ) :
    eisenhartLineElement m ω t q dt dv dq =
      dotProduct ![dt, dv, dq] ((eisenhartCovariantMetric m ω t q).mulVec ![dt, dv, dq]) := by
  simp only [eisenhartLineElement, dotProduct, mulVec, Fin.sum_univ_three,
    eisenhartCovariantMetric, of_apply, cons_val_zero, cons_val_one, cons_val_two,
    head_cons, tail_cons]
  ring

/-- Double-sum component formula $ds^2 = \sum_{\mu,\nu} g_{\mu\nu} dx^\mu dx^\nu$ for the
Eisenhart–Duval line element. -/
theorem eisenhartLineElement_eq_sum (m ω : ℝ → ℝ) (t q dt dv dq : ℝ) :
    eisenhartLineElement m ω t q dt dv dq =
      ∑ i : Fin 3, ∑ j : Fin 3,
        eisenhartCovariantMetric m ω t q i j * ![dt, dv, dq] i * ![dt, dv, dq] j := by
  simp only [eisenhartLineElement, Fin.sum_univ_three, eisenhartCovariantMetric, of_apply,
    cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons]
  ring

/-- The extended phase-space Hamiltonian equals the quadratic form of
`eisenhartContravariantMetric` evaluated on the covector $(p_t, p_v, p_q)$. -/
theorem extendedPhaseHamiltonian_eq_quadratic (m ω : ℝ → ℝ) (t q pt pv pq : ℝ) :
    extendedPhaseHamiltonian m ω t q pt pv pq =
      dotProduct ![pt, pv, pq] ((eisenhartContravariantMetric m ω t q).mulVec ![pt, pv, pq]) := by
  simp only [extendedPhaseHamiltonian, dotProduct, mulVec, Fin.sum_univ_three,
    eisenhartContravariantMetric, of_apply, cons_val_zero, cons_val_one, cons_val_two,
    head_cons, tail_cons]
  ring

/-- Double-sum component formula $\mathcal{H} = \sum_{\mu,\nu} g^{\mu\nu} p_\mu p_\nu$ for the
extended phase-space Hamiltonian. -/
theorem extendedPhaseHamiltonian_eq_sum (m ω : ℝ → ℝ) (t q pt pv pq : ℝ) :
    extendedPhaseHamiltonian m ω t q pt pv pq =
      ∑ i : Fin 3, ∑ j : Fin 3,
        eisenhartContravariantMetric m ω t q i j * ![pt, pv, pq] i * ![pt, pv, pq] j := by
  simp only [extendedPhaseHamiltonian, Fin.sum_univ_three, eisenhartContravariantMetric,
    of_apply, cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons]
  ring

/-! ### 2. Coordinate Scaling $\tilde{q} = q / y(t)$ and the 1-Form $\lambda$ -/

/-- Chain-rule differential of the scaled coordinate $q(t) = \tilde{q}(t) y(t)$:
$\dot{q}(t) = y(t) \dot{\tilde{q}}(t) + \tilde{q}(t) \dot{y}(t)$. -/
theorem hasDerivAt_scaledCoord (qTilde y : ℝ → ℝ) (t dqTilde : ℝ)
    (hq : HasDerivAt qTilde dqTilde t) (hy : HasDerivAt y (deriv y t) t) :
    HasDerivAt (fun s ↦ qTilde s * y s) (y t * dqTilde + qTilde t * deriv y t) t := by
  convert hq.mul hy using 1
  ring

/-- Algebraic expansion of the squared differential
$dq^2 = (y(t)\,d\tilde{q} + \tilde{q}\dot{y}(t)\,dt)^2 =
y(t)^2 d\tilde{q}^2 + 2 y(t)\dot{y}(t)\tilde{q}\,d\tilde{q}\,dt + \tilde{q}^2 \dot{y}(t)^2 dt^2$. -/
theorem dq_sq_expansion (y : ℝ → ℝ) (t qTilde dt dqTilde : ℝ) :
    (y t * dqTilde + qTilde * deriv y t * dt) ^ 2 =
      (y t) ^ 2 * dqTilde ^ 2 + 2 * y t * deriv y t * qTilde * dqTilde * dt +
        qTilde ^ 2 * (deriv y t) ^ 2 * dt ^ 2 := by
  ring

/-- Coefficient of $dt$ in the Eisenhart–Duval 1-form $\lambda$ on the $(t, \tilde{q})$-plane:
$\lambda_t(t, \tilde{q}) = \frac{1}{2} m(t) \tilde{q}^2 (\dot{y}(t)^2 - y(t)^2 \omega(t)^2)$. -/
noncomputable def lambdaDtCoeff (m ω y : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2) * m p.1 * p.2 ^ 2 * ((deriv y p.1) ^ 2 - (y p.1) ^ 2 * (ω p.1) ^ 2)

/-- Coefficient of $d\tilde{q}$ in the Eisenhart–Duval 1-form $\lambda$ on the
$(t, \tilde{q})$-plane:
$\lambda_{\tilde{q}}(t, \tilde{q}) = m(t) y(t) \dot{y}(t) \tilde{q}$. -/
noncomputable def lambdaDqCoeff (m y : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  m p.1 * y p.1 * deriv y p.1 * p.2

/-- Evaluated Eisenhart–Duval 1-form
$\lambda = m(t) y(t) \dot{y}(t) \tilde{q}\,d\tilde{q} +
\frac{1}{2} m(t) \tilde{q}^2 (\dot{y}(t)^2 - y(t)^2 \omega(t)^2)\,dt$. -/
noncomputable def eisenhartLambdaEval (m ω y : ℝ → ℝ) (t qTilde dt dqTilde : ℝ) : ℝ :=
  lambdaDqCoeff m y (t, qTilde) * dqTilde + lambdaDtCoeff m ω y (t, qTilde) * dt

/-- Transformed Eisenhart–Duval line element under $q = \tilde{q} y(t)$ and
$dq = y(t)\,d\tilde{q} + \tilde{q}\dot{y}(t)\,dt$:
$ds^2 = 2 dt\,(dv + \lambda) + m(t) y(t)^2 d\tilde{q}^2$. -/
theorem eisenhartLineElement_transformed (m ω y : ℝ → ℝ) (t qTilde dt dv dqTilde : ℝ) :
    eisenhartLineElement m ω t (qTilde * y t) dt dv (y t * dqTilde + qTilde * deriv y t * dt) =
      2 * dt * (dv + eisenhartLambdaEval m ω y t qTilde dt dqTilde) +
        m t * (y t) ^ 2 * dqTilde ^ 2 := by
  simp only [eisenhartLineElement, eisenhartLambdaEval, lambdaDqCoeff, lambdaDtCoeff]
  ring

/-! ### 3. Canonical Differential 1-Form $\lambda$ and Proposition 2.1 -/

/-- Helper constructor for a planar differential 1-form
$P(t, \tilde{q})\,dt + Q(t, \tilde{q})\,d\tilde{q}$ on $\mathbb{R} \times \mathbb{R}$ as a
Mathlib `ContinuousAlternatingMap`. -/
private noncomputable def planarOneForm (P Q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1)
    (P p • ContinuousLinearMap.fst ℝ ℝ ℝ + Q p • ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp]
private theorem planarOneForm_apply (P Q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (v : Fin 1 → ℝ × ℝ) :
    planarOneForm P Q p v = P p * (v 0).1 + Q p * (v 0).2 := by
  simp [planarOneForm]

/-- If `P` and `Q` are differentiable at `p`, then `planarOneForm P Q` is differentiable at `p`. -/
private theorem differentiableAt_planarOneForm {P Q : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hP : DifferentiableAt ℝ P p) (hQ : DifferentiableAt ℝ Q p) :
    DifferentiableAt ℝ (planarOneForm P Q) p := by
  have hclm : DifferentiableAt ℝ
      (fun q ↦ P q • ContinuousLinearMap.fst ℝ ℝ ℝ + Q q • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hP.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
      (hQ.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
  exact (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ) (0 : Fin 1)).differentiableAt.comp p hclm

/-- Exterior derivative of `planarOneForm P Q` evaluated on the standard basis pair
`![(1, 0), (0, 1)]` equals the planar curl `partialFst Q p - partialSnd P p`. -/
private theorem extDeriv_planarOneForm_basis {P Q : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hω : DifferentiableAt ℝ (planarOneForm P Q) p) :
    extDeriv (planarOneForm P Q) p ![(1, 0), (0, 1)] = partialFst Q p - partialSnd P p := by
  rw [extDeriv_apply hω, Fin.sum_univ_two]
  have h0_eq : (fun q ↦ planarOneForm P Q q ((0 : Fin 2).removeNth ![(1, 0), (0, 1)])) = Q := by
    ext q
    simp
  have h1_eq : (fun q ↦ planarOneForm P Q q ((1 : Fin 2).removeNth ![(1, 0), (0, 1)])) = P := by
    ext q
    simp [Fin.removeNth]
  have hQ_diff : DifferentiableAt ℝ Q p := by
    rw [← h0_eq]
    exact hω.continuousAlternatingMap_apply fun _ ↦ differentiableAt_const _
  have hP_diff : DifferentiableAt ℝ P p := by
    rw [← h1_eq]
    exact hω.continuousAlternatingMap_apply fun _ ↦ differentiableAt_const _
  rw [h0_eq, h1_eq]
  simp only [Fin.val_zero, pow_zero, one_smul, cons_val_zero, Fin.val_one, pow_one, neg_smul,
    cons_val_one, ← hQ_diff.hasFDerivAt.partialFst_eq, ← hP_diff.hasFDerivAt.partialSnd_eq]
  ring

/-- Every continuous alternating 2-form on $\mathbb{R} \times \mathbb{R}$ is determined on any
pair of vectors by its value on the standard basis `![(1, 0), (0, 1)]`. -/
private theorem continuousAlternatingMap_fin2_prod_apply
    (α : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 2 → ℝ × ℝ) :
    α v = ((v 0).1 * (v 1).2 - (v 0).2 * (v 1).1) * α ![(1, 0), (0, 1)] := by
  have hv : v = ![v 0, v 1] := by
    ext1 i
    fin_cases i <;> rfl
  have hdecomp (x : ℝ × ℝ) : x = x.1 • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have h2_add (e a b : ℝ × ℝ) : α ![e, a + b] = α ![e, a] + α ![e, b] := by
    have h := α.map_update_add ![e, a] 1 a b
    have huab : Function.update ![e, a] 1 (a + b) = ![e, a + b] := by ext1 i; fin_cases i <;> rfl
    have hua : Function.update ![e, a] 1 a = ![e, a] := by ext1 i; fin_cases i <;> rfl
    have hub : Function.update ![e, a] 1 b = ![e, b] := by ext1 i; fin_cases i <;> rfl
    rwa [huab, hua, hub] at h
  have h2_smul (e : ℝ × ℝ) (c : ℝ) (a : ℝ × ℝ) : α ![e, c • a] = c * α ![e, a] := by
    have h := α.map_update_smul ![e, a] 1 c a
    have huca : Function.update ![e, a] 1 (c • a) = ![e, c • a] := by ext1 i; fin_cases i <;> rfl
    have hua : Function.update ![e, a] 1 a = ![e, a] := by ext1 i; fin_cases i <;> rfl
    rw [huca, hua, smul_eq_mul] at h
    exact h
  have h00 : α ![(1, 0), (1, 0)] = 0 :=
    α.map_eq_zero_of_eq ![(1, 0), (1, 0)] (i := 0) (j := 1) rfl (by decide)
  have h11 : α ![(0, 1), (0, 1)] = 0 :=
    α.map_eq_zero_of_eq ![(0, 1), (0, 1)] (i := 0) (j := 1) rfl (by decide)
  have h10 : α ![(0, 1), (1, 0)] = -α ![(1, 0), (0, 1)] := by
    have hsum : α ![(1, 0) + (0, 1), (1, 0) + (0, 1)] = 0 :=
      α.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
    rw [α.vecCons_add, h2_add, h2_add, h00, h11] at hsum
    linarith
  have hv0 : v 0 = (v 0).1 • ((1 : ℝ), (0 : ℝ)) + (v 0).2 • ((0 : ℝ), (1 : ℝ)) := hdecomp (v 0)
  have hv1 : v 1 = (v 1).1 • ((1 : ℝ), (0 : ℝ)) + (v 1).2 • ((0 : ℝ), (1 : ℝ)) := hdecomp (v 1)
  calc
    α v = α ![v 0, v 1] := by rw [← hv]
    _ = α ![(v 0).1 • (1, 0) + (v 0).2 • (0, 1), v 1] := by rw [← hv0]
    _ = (v 0).1 * α ![(1, 0), v 1] + (v 0).2 * α ![(0, 1), v 1] := by
      rw [α.vecCons_add, α.vecCons_smul, α.vecCons_smul, smul_eq_mul, smul_eq_mul]
    _ = (v 0).1 * α ![(1, 0), (v 1).1 • (1, 0) + (v 1).2 • (0, 1)] +
          (v 0).2 * α ![(0, 1), (v 1).1 • (1, 0) + (v 1).2 • (0, 1)] := by rw [← hv1]
    _ = ((v 0).1 * (v 1).2 - (v 0).2 * (v 1).1) * α ![(1, 0), (0, 1)] := by
      rw [h2_add, h2_add, h2_smul, h2_smul, h2_smul, h2_smul, h00, h11, h10]
      ring

/-- A continuous alternating 2-form on $\mathbb{R} \times \mathbb{R}$ vanishes if and only if its
value on the standard basis `![(1, 0), (0, 1)]` vanishes. -/
private theorem continuousAlternatingMap_fin2_prod_eq_zero_iff
    (α : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ) :
    α = 0 ↔ α ![(1, 0), (0, 1)] = 0 := by
  constructor
  · intro h
    simp [h]
  · intro h
    ext v
    rw [continuousAlternatingMap_fin2_prod_apply, h, mul_zero, ContinuousAlternatingMap.coe_zero,
      Pi.zero_apply]

/-- Canonical Mathlib differential 1-form $\lambda$ on the $(t, \tilde{q})$-plane
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def eisenhartLambdaForm (m ω y : ℝ → ℝ) (p : ℝ × ℝ) :
    (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1)
    (lambdaDtCoeff m ω y p • ContinuousLinearMap.fst ℝ ℝ ℝ +
      lambdaDqCoeff m y p • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Evaluating `eisenhartLambdaForm` at `(t, qTilde)` on the tangent vector `(dt, dqTilde)`
recovers `eisenhartLambdaEval`. -/
@[simp]
theorem eisenhartLambdaForm_apply (m ω y : ℝ → ℝ) (t qTilde dt dqTilde : ℝ) :
    eisenhartLambdaForm m ω y (t, qTilde) (fun _ ↦ (dt, dqTilde)) =
      eisenhartLambdaEval m ω y t qTilde dt dqTilde := by
  simp [eisenhartLambdaForm, eisenhartLambdaEval, add_comm]

/-- Partial derivative $\partial_{\tilde{q}} \lambda_t$ of the $dt$-component of $\lambda$:
$\frac{\partial \lambda_t}{\partial \tilde{q}}(t, \tilde{q}) =
m(t) \tilde{q} (\dot{y}(t)^2 - y(t)^2 \omega(t)^2)$. -/
theorem partialSnd_lambdaDtCoeff (m ω y : ℝ → ℝ) (t qTilde : ℝ) :
    partialSnd (lambdaDtCoeff m ω y) (t, qTilde) =
      m t * qTilde * ((deriv y t) ^ 2 - (y t) ^ 2 * (ω t) ^ 2) := by
  rw [partialSnd_def]
  have hd : HasDerivAt (fun q : ℝ ↦
      (1 / 2) * m t * q ^ 2 * ((deriv y t) ^ 2 - (y t) ^ 2 * (ω t) ^ 2))
      (m t * qTilde * ((deriv y t) ^ 2 - (y t) ^ 2 * (ω t) ^ 2)) qTilde := by
    have hpow : HasDerivAt (fun q : ℝ ↦ q ^ 2) (2 * qTilde ^ (2 - 1) * 1) qTilde :=
      (hasDerivAt_id qTilde).pow 2
    have hmul := ((hpow.const_mul ((1 / 2) * m t)).mul_const
      ((deriv y t) ^ 2 - (y t) ^ 2 * (ω t) ^ 2))
    convert hmul using 1
    ring
  exact hd.deriv

/-- Partial derivative $\partial_t \lambda_{\tilde{q}}$ of the $d\tilde{q}$-component of $\lambda$:
$\frac{\partial \lambda_{\tilde{q}}}{\partial t}(t, \tilde{q}) =
\left(\frac{d}{dt}(m(t)\dot{y}(t))\,y(t) + m(t)\dot{y}(t)^2\right)\tilde{q}$. -/
theorem partialFst_lambdaDqCoeff (m y : ℝ → ℝ) (t qTilde : ℝ)
    (hy : HasDerivAt y (deriv y t) t)
    (hmy : HasDerivAt (fun s ↦ m s * deriv y s) (deriv (fun s ↦ m s * deriv y s) t) t) :
    partialFst (lambdaDqCoeff m y) (t, qTilde) =
      (deriv (fun s ↦ m s * deriv y s) t * y t + m t * (deriv y t) ^ 2) * qTilde := by
  rw [partialFst_def]
  have hd : HasDerivAt (fun s : ℝ ↦ (m s * deriv y s) * y s * qTilde)
      ((deriv (fun s ↦ m s * deriv y s) t * y t + m t * (deriv y t) ^ 2) * qTilde) t := by
    convert (hmy.mul hy).mul_const qTilde using 1
    ring
  have heq : (fun s : ℝ ↦ lambdaDqCoeff m y (s, qTilde)) =
      fun s : ℝ ↦ (m s * deriv y s) * y s * qTilde := by
    ext s
    simp only [lambdaDqCoeff]
    ring
  rw [heq]
  exact hd.deriv

/-- Planar curl (exterior derivative coefficient) of $\lambda$: the $m(t)\dot{y}(t)^2 \tilde{q}$
terms cancel identically, leaving
$y(t) \tilde{q} \left(\frac{d}{dt}(m(t)\dot{y}(t)) + m(t)\omega(t)^2 y(t)\right)$. -/
theorem curl_eisenhartLambda (m ω y : ℝ → ℝ) (t qTilde : ℝ)
    (hy : HasDerivAt y (deriv y t) t)
    (hmy : HasDerivAt (fun s ↦ m s * deriv y s) (deriv (fun s ↦ m s * deriv y s) t) t) :
    partialFst (lambdaDqCoeff m y) (t, qTilde) - partialSnd (lambdaDtCoeff m ω y) (t, qTilde) =
      y t * qTilde * (deriv (fun s ↦ m s * deriv y s) t + m t * (ω t) ^ 2 * y t) := by
  rw [partialFst_lambdaDqCoeff m y t qTilde hy hmy, partialSnd_lambdaDtCoeff m ω y t qTilde]
  ring

/-- The exterior derivative `extDeriv (eisenhartLambdaForm m ω y) (t, qTilde)` evaluated on the
standard basis `![(1, 0), (0, 1)]` equals the planar curl
`partialFst (lambdaDqCoeff m y) (t, qTilde) - partialSnd (lambdaDtCoeff m ω y) (t, qTilde)`. -/
theorem extDeriv_eisenhartLambdaForm_basis_eq_curl (m ω y : ℝ → ℝ) (t qTilde : ℝ)
    (hω : DifferentiableAt ℝ (eisenhartLambdaForm m ω y) (t, qTilde)) :
    extDeriv (eisenhartLambdaForm m ω y) (t, qTilde) ![(1, 0), (0, 1)] =
      partialFst (lambdaDqCoeff m y) (t, qTilde) -
        partialSnd (lambdaDtCoeff m ω y) (t, qTilde) :=
  extDeriv_planarOneForm_basis hω

/-- Explicit exterior derivative formula for `eisenhartLambdaForm` on the standard basis
`![(1, 0), (0, 1)]` (eqs. 2.19 / 314–316). -/
theorem extDeriv_eisenhartLambdaForm_basis (m ω y : ℝ → ℝ) (t qTilde : ℝ)
    (hω : DifferentiableAt ℝ (eisenhartLambdaForm m ω y) (t, qTilde))
    (hy : HasDerivAt y (deriv y t) t)
    (hmy : HasDerivAt (fun s ↦ m s * deriv y s) (deriv (fun s ↦ m s * deriv y s) t) t) :
    extDeriv (eisenhartLambdaForm m ω y) (t, qTilde) ![(1, 0), (0, 1)] =
      y t * qTilde * (deriv (fun s ↦ m s * deriv y s) t + m t * (ω t) ^ 2 * y t) := by
  rw [extDeriv_eisenhartLambdaForm_basis_eq_curl m ω y t qTilde hω,
    curl_eisenhartLambda m ω y t qTilde hy hmy]

/-- **Proposition 2.1** (planar curl form at non-zero $\tilde{q}$): for $y(t) \neq 0$ and
$\tilde{q} \neq 0$, the planar curl of $\lambda$ vanishes at $(t, \tilde{q})$ if and only if $y$
satisfies the Sturm–Liouville equation
$\frac{d}{dt}(m(t)\dot{y}(t)) + m(t)\omega(t)^2 y(t) = 0$. -/
theorem prop_2_1_curl_eq_zero_iff (m ω y : ℝ → ℝ) (t qTilde : ℝ)
    (hy : HasDerivAt y (deriv y t) t)
    (hmy : HasDerivAt (fun s ↦ m s * deriv y s) (deriv (fun s ↦ m s * deriv y s) t) t)
    (hyt : y t ≠ 0) (hq : qTilde ≠ 0) :
    partialFst (lambdaDqCoeff m y) (t, qTilde) - partialSnd (lambdaDtCoeff m ω y) (t, qTilde) = 0 ↔
      deriv (fun s ↦ m s * deriv y s) t + m t * (ω t) ^ 2 * y t = 0 := by
  rw [curl_eisenhartLambda m ω y t qTilde hy hmy, mul_eq_zero, mul_eq_zero]
  simp [hyt, hq]

/-- **Proposition 2.1** (quantified over all $\tilde{q} \in \mathbb{R}$): for $y(t) \neq 0$, the
planar curl of $\lambda$ vanishes for all $\tilde{q}$ at time $t$ if and only if
$\frac{d}{dt}(m(t)\dot{y}(t)) + m(t)\omega(t)^2 y(t) = 0$. -/
theorem prop_2_1_forall_qTilde_curl_eq_zero_iff (m ω y : ℝ → ℝ) (t : ℝ)
    (hy : HasDerivAt y (deriv y t) t)
    (hmy : HasDerivAt (fun s ↦ m s * deriv y s) (deriv (fun s ↦ m s * deriv y s) t) t)
    (hyt : y t ≠ 0) :
    (∀ qTilde, partialFst (lambdaDqCoeff m y) (t, qTilde) -
        partialSnd (lambdaDtCoeff m ω y) (t, qTilde) = 0) ↔
      deriv (fun s ↦ m s * deriv y s) t + m t * (ω t) ^ 2 * y t = 0 := by
  constructor
  · intro h
    exact (prop_2_1_curl_eq_zero_iff m ω y t 1 hy hmy hyt one_ne_zero).mp (h 1)
  · intro h qTilde
    rw [curl_eisenhartLambda m ω y t qTilde hy hmy, h, mul_zero]

/-- **Proposition 2.1** (Mathlib `extDeriv` form): for $y(t) \neq 0$ and $\tilde{q} \neq 0$, the
differential 1-form $\lambda$ is closed at $(t, \tilde{q})$ (`extDeriv (eisenhartLambdaForm m ω y)
(t, qTilde) = 0`) if and only if $\frac{d}{dt}(m(t)\dot{y}(t)) + m(t)\omega(t)^2 y(t) = 0$. -/
theorem prop_2_1_extDeriv_eq_zero_iff (m ω y : ℝ → ℝ) (t qTilde : ℝ)
    (hω : DifferentiableAt ℝ (eisenhartLambdaForm m ω y) (t, qTilde))
    (hy : HasDerivAt y (deriv y t) t)
    (hmy : HasDerivAt (fun s ↦ m s * deriv y s) (deriv (fun s ↦ m s * deriv y s) t) t)
    (hyt : y t ≠ 0) (hq : qTilde ≠ 0) :
    extDeriv (eisenhartLambdaForm m ω y) (t, qTilde) = 0 ↔
      deriv (fun s ↦ m s * deriv y s) t + m t * (ω t) ^ 2 * y t = 0 := by
  rw [continuousAlternatingMap_fin2_prod_eq_zero_iff,
    extDeriv_eisenhartLambdaForm_basis_eq_curl m ω y t qTilde hω,
    prop_2_1_curl_eq_zero_iff m ω y t qTilde hy hmy hyt hq]

/-! ### 4. Recovery of the Bartuccelli–Gentile Modulated Oscillator for $m(t) = 1/\omega(t)$ -/

/-- When $m(t) = \omega(t)^{-1}$ and $\omega(t) \neq 0$, the Sturm–Liouville operator from
Proposition 2.1 simplifies to the Bartuccelli–Gentile modulated oscillator operator
$\frac{d}{dt}\left(\frac{\dot{y}(t)}{\omega(t)}\right) + \omega(t) y(t)$. -/
theorem sturmLiouville_inv_omega_eq (ω y : ℝ → ℝ) (t : ℝ) (hω : ω t ≠ 0) :
    deriv (fun s ↦ (ω s)⁻¹ * deriv y s) t + (ω t)⁻¹ * (ω t) ^ 2 * y t =
      deriv (fun s ↦ deriv y s / ω s) t + ω t * y t := by
  have hfun : (fun s ↦ (ω s)⁻¹ * deriv y s) = fun s ↦ deriv y s / ω s := by
    ext s
    ring
  have hterm : (ω t)⁻¹ * (ω t) ^ 2 * y t = ω t * y t := by
    calc
      (ω t)⁻¹ * (ω t) ^ 2 * y t = ((ω t)⁻¹ * ω t) * (ω t * y t) := by ring
      _ = 1 * (ω t * y t) := by rw [inv_mul_cancel₀ hω]
      _ = ω t * y t := one_mul _
  rw [hfun, hterm]

/-- Equivalence of the Sturm–Liouville closedness equation for $m(t) = \omega(t)^{-1}$ with the
Bartuccelli–Gentile integrable modulated oscillator equation
$\frac{d}{dt}\left(\frac{\dot{y}(t)}{\omega(t)}\right) + \omega(t) y(t) = 0$. -/
theorem sturmLiouville_inv_omega_iff (ω y : ℝ → ℝ) (t : ℝ) (hω : ω t ≠ 0) :
    deriv (fun s ↦ (ω s)⁻¹ * deriv y s) t + (ω t)⁻¹ * (ω t) ^ 2 * y t = 0 ↔
      deriv (fun s ↦ deriv y s / ω s) t + ω t * y t = 0 := by
  rw [sturmLiouville_inv_omega_eq ω y t hω]

/-! ### 5. Nonlinear Generalization $\tilde{q} = q / F(y(t))$ and the 1-Form $\Lambda$ -/

/-- Coefficient of $dt$ in the generalized 1-form $\Lambda$ under $q = Q \cdot F(y(t))$:
$\Lambda_t(t, Q) = \frac{1}{2} m(t) Q^2
\left(F'(y(t))^2 \dot{y}(t)^2 - F(y(t))^2 \omega(t)^2\right)$. -/
noncomputable def bigLambdaDtCoeff (m ω F y : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2) * m p.1 * p.2 ^ 2 *
    ((deriv F (y p.1)) ^ 2 * (deriv y p.1) ^ 2 - (F (y p.1)) ^ 2 * (ω p.1) ^ 2)

/-- Coefficient of $dQ$ in the generalized 1-form $\Lambda$ under $q = Q \cdot F(y(t))$:
$\Lambda_Q(t, Q) = m(t) F(y(t)) F'(y(t)) \dot{y}(t) Q$. -/
noncomputable def bigLambdaDqCoeff (m F y : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  m p.1 * F (y p.1) * deriv F (y p.1) * deriv y p.1 * p.2

/-- Evaluated generalized 1-form
$\Lambda = m(t) F(y(t)) F'(y(t)) \dot{y}(t) Q\,dQ +
\frac{1}{2} m(t) Q^2 \left(F'(y(t))^2 \dot{y}(t)^2 - F(y(t))^2 \omega(t)^2\right) dt$. -/
noncomputable def eisenhartBigLambdaEval (m ω F y : ℝ → ℝ) (t Q dt dQ : ℝ) : ℝ :=
  bigLambdaDqCoeff m F y (t, Q) * dQ + bigLambdaDtCoeff m ω F y (t, Q) * dt

/-- Canonical Mathlib differential 1-form $\Lambda$ on the $(t, Q)$-plane
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def eisenhartBigLambdaForm (m ω F y : ℝ → ℝ) (p : ℝ × ℝ) :
    (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1)
    (bigLambdaDtCoeff m ω F y p • ContinuousLinearMap.fst ℝ ℝ ℝ +
      bigLambdaDqCoeff m F y p • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Evaluating `eisenhartBigLambdaForm` at `(t, Q)` on the tangent vector `(dt, dQ)` recovers
`eisenhartBigLambdaEval`. -/
@[simp]
theorem eisenhartBigLambdaForm_apply (m ω F y : ℝ → ℝ) (t Q dt dQ : ℝ) :
    eisenhartBigLambdaForm m ω F y (t, Q) (fun _ ↦ (dt, dQ)) =
      eisenhartBigLambdaEval m ω F y t Q dt dQ := by
  simp [eisenhartBigLambdaForm, eisenhartBigLambdaEval, add_comm]

/-- Transformed Eisenhart–Duval line element under the nonlinear scaling $q = Q \cdot F(y(t))$ and
$dq = F(y(t))\,dQ + Q F'(y(t))\dot{y}(t)\,dt$ (eq. 2.21):
$ds^2 = 2 dt\,(dv + \Lambda) + m(t) F(y(t))^2 dQ^2$. -/
theorem eisenhartLineElement_nonlinear_transformed (m ω F y : ℝ → ℝ) (t Q dt dv dQ : ℝ) :
    eisenhartLineElement m ω t (Q * F (y t)) dt dv
        (F (y t) * dQ + Q * deriv F (y t) * deriv y t * dt) =
      2 * dt * (dv + eisenhartBigLambdaEval m ω F y t Q dt dQ) +
        m t * (F (y t)) ^ 2 * dQ ^ 2 := by
  simp only [eisenhartLineElement, eisenhartBigLambdaEval, bigLambdaDqCoeff, bigLambdaDtCoeff]
  ring

/-- Partial derivative $\partial_Q \Lambda_t$ of the $dt$-component of $\Lambda$. -/
theorem partialSnd_bigLambdaDtCoeff (m ω F y : ℝ → ℝ) (t Q : ℝ) :
    partialSnd (bigLambdaDtCoeff m ω F y) (t, Q) =
      m t * Q * ((deriv F (y t)) ^ 2 * (deriv y t) ^ 2 - (F (y t)) ^ 2 * (ω t) ^ 2) := by
  rw [partialSnd_def]
  have hd : HasDerivAt (fun q : ℝ ↦
      (1 / 2) * m t * q ^ 2 *
        ((deriv F (y t)) ^ 2 * (deriv y t) ^ 2 - (F (y t)) ^ 2 * (ω t) ^ 2))
      (m t * Q * ((deriv F (y t)) ^ 2 * (deriv y t) ^ 2 - (F (y t)) ^ 2 * (ω t) ^ 2)) Q := by
    have hpow : HasDerivAt (fun q : ℝ ↦ q ^ 2) (2 * Q ^ (2 - 1) * 1) Q :=
      (hasDerivAt_id Q).pow 2
    have hmul := ((hpow.const_mul ((1 / 2) * m t)).mul_const
      ((deriv F (y t)) ^ 2 * (deriv y t) ^ 2 - (F (y t)) ^ 2 * (ω t) ^ 2))
    convert hmul using 1
    ring
  exact hd.deriv

/-- Partial derivative $\partial_t \Lambda_Q$ of the $dQ$-component of $\Lambda$. -/
theorem partialFst_bigLambdaDqCoeff (m F y : ℝ → ℝ) (t Q : ℝ)
    (hFy : HasDerivAt (fun s ↦ F (y s)) (deriv F (y t) * deriv y t) t)
    (hmFy : HasDerivAt (fun s ↦ m s * deriv F (y s) * deriv y s)
      (deriv (fun s ↦ m s * deriv F (y s) * deriv y s) t) t) :
    partialFst (bigLambdaDqCoeff m F y) (t, Q) =
      (deriv (fun s ↦ m s * deriv F (y s) * deriv y s) t * F (y t) +
        m t * (deriv F (y t)) ^ 2 * (deriv y t) ^ 2) * Q := by
  rw [partialFst_def]
  have hd : HasDerivAt (fun s : ℝ ↦ (m s * deriv F (y s) * deriv y s) * F (y s) * Q)
      ((deriv (fun s ↦ m s * deriv F (y s) * deriv y s) t * F (y t) +
        m t * (deriv F (y t)) ^ 2 * (deriv y t) ^ 2) * Q) t := by
    convert (hmFy.mul hFy).mul_const Q using 1
    ring
  have heq : (fun s : ℝ ↦ bigLambdaDqCoeff m F y (s, Q)) =
      fun s : ℝ ↦ (m s * deriv F (y s) * deriv y s) * F (y s) * Q := by
    ext s
    simp only [bigLambdaDqCoeff]
    ring
  rw [heq]
  exact hd.deriv

/-- Planar curl of the generalized 1-form $\Lambda$:
$\partial_t \Lambda_Q - \partial_Q \Lambda_t =
F(y(t)) Q \left(\frac{d}{dt}(m(t) F'(y(t)) \dot{y}(t)) + m(t)\omega(t)^2 F(y(t))\right)$. -/
theorem curl_eisenhartBigLambda (m ω F y : ℝ → ℝ) (t Q : ℝ)
    (hFy : HasDerivAt (fun s ↦ F (y s)) (deriv F (y t) * deriv y t) t)
    (hmFy : HasDerivAt (fun s ↦ m s * deriv F (y s) * deriv y s)
      (deriv (fun s ↦ m s * deriv F (y s) * deriv y s) t) t) :
    partialFst (bigLambdaDqCoeff m F y) (t, Q) - partialSnd (bigLambdaDtCoeff m ω F y) (t, Q) =
      F (y t) * Q *
        (deriv (fun s ↦ m s * deriv F (y s) * deriv y s) t + m t * (ω t) ^ 2 * F (y t)) := by
  rw [partialFst_bigLambdaDqCoeff m F y t Q hFy hmFy, partialSnd_bigLambdaDtCoeff m ω F y t Q]
  ring

/-- Exterior derivative of `eisenhartBigLambdaForm` on the standard basis `![(1, 0), (0, 1)]`. -/
theorem extDeriv_eisenhartBigLambdaForm_basis (m ω F y : ℝ → ℝ) (t Q : ℝ)
    (hΛ : DifferentiableAt ℝ (eisenhartBigLambdaForm m ω F y) (t, Q))
    (hFy : HasDerivAt (fun s ↦ F (y s)) (deriv F (y t) * deriv y t) t)
    (hmFy : HasDerivAt (fun s ↦ m s * deriv F (y s) * deriv y s)
      (deriv (fun s ↦ m s * deriv F (y s) * deriv y s) t) t) :
    extDeriv (eisenhartBigLambdaForm m ω F y) (t, Q) ![(1, 0), (0, 1)] =
      F (y t) * Q *
        (deriv (fun s ↦ m s * deriv F (y s) * deriv y s) t + m t * (ω t) ^ 2 * F (y t)) :=
  (extDeriv_planarOneForm_basis hΛ).trans (curl_eisenhartBigLambda m ω F y t Q hFy hmFy)

/-- Closedness equivalence for the generalized 1-form $\Lambda$ in terms of `partialFst` and
`partialSnd` (eq. 2.22): when $F(y(t)) \neq 0$ and $Q \neq 0$, the planar curl of $\Lambda$
vanishes if and only if $\frac{d}{dt}(m(t) F'(y(t)) \dot{y}(t)) + m(t)\omega(t)^2 F(y(t)) = 0$. -/
theorem bigLambda_curl_eq_zero_iff (m ω F y : ℝ → ℝ) (t Q : ℝ)
    (hFy : HasDerivAt (fun s ↦ F (y s)) (deriv F (y t) * deriv y t) t)
    (hmFy : HasDerivAt (fun s ↦ m s * deriv F (y s) * deriv y s)
      (deriv (fun s ↦ m s * deriv F (y s) * deriv y s) t) t)
    (hFt : F (y t) ≠ 0) (hQ : Q ≠ 0) :
    partialFst (bigLambdaDqCoeff m F y) (t, Q) -
        partialSnd (bigLambdaDtCoeff m ω F y) (t, Q) = 0 ↔
      deriv (fun s ↦ m s * deriv F (y s) * deriv y s) t + m t * (ω t) ^ 2 * F (y t) = 0 := by
  rw [curl_eisenhartBigLambda m ω F y t Q hFy hmFy, mul_eq_zero, mul_eq_zero]
  simp [hFt, hQ]

/-- Closedness equivalence for `eisenhartBigLambdaForm` via Mathlib's `extDeriv` (eq. 2.22):
when $F(y(t)) \neq 0$ and $Q \neq 0$, `extDeriv (eisenhartBigLambdaForm m ω F y) (t, Q) = 0` holds
if and only if $\frac{d}{dt}(m(t) F'(y(t)) \dot{y}(t)) + m(t)\omega(t)^2 F(y(t)) = 0$. -/
theorem extDeriv_eisenhartBigLambdaForm_eq_zero_iff (m ω F y : ℝ → ℝ) (t Q : ℝ)
    (hΛ : DifferentiableAt ℝ (eisenhartBigLambdaForm m ω F y) (t, Q))
    (hFy : HasDerivAt (fun s ↦ F (y s)) (deriv F (y t) * deriv y t) t)
    (hmFy : HasDerivAt (fun s ↦ m s * deriv F (y s) * deriv y s)
      (deriv (fun s ↦ m s * deriv F (y s) * deriv y s) t) t)
    (hFt : F (y t) ≠ 0) (hQ : Q ≠ 0) :
    extDeriv (eisenhartBigLambdaForm m ω F y) (t, Q) = 0 ↔
      deriv (fun s ↦ m s * deriv F (y s) * deriv y s) t + m t * (ω t) ^ 2 * F (y t) = 0 := by
  rw [continuousAlternatingMap_fin2_prod_eq_zero_iff,
    extDeriv_eisenhartBigLambdaForm_basis m ω F y t Q hΛ hFy hmFy, mul_eq_zero, mul_eq_zero]
  simp [hFt, hQ]

/-- Chain-rule identity equating the expanded Sturm–Liouville operator
$\frac{d}{dt}(m(t) F'(y(t)) \dot{y}(t)) + m(t)\omega(t)^2 F(y(t))$ with the composite form
$\frac{d}{dt}(m(t) \frac{d}{dt}(F(y(t)))) + m(t)\omega(t)^2 F(y(t))$ (eq. 2.22). -/
theorem bigLambda_sturmLiouville_comp_eq (m ω F y : ℝ → ℝ) (t : ℝ)
    (hF : ∀ s, DifferentiableAt ℝ F (y s)) (hy : ∀ s, DifferentiableAt ℝ y s) :
    deriv (fun s ↦ m s * deriv F (y s) * deriv y s) t + m t * (ω t) ^ 2 * F (y t) =
      deriv (fun s ↦ m s * deriv (F ∘ y) s) t + m t * (ω t) ^ 2 * F (y t) := by
  have hfun : (fun s ↦ m s * deriv F (y s) * deriv y s) =
      fun s ↦ m s * deriv (F ∘ y) s := by
    ext s
    rw [deriv_comp s (hF s) (hy s), mul_assoc]
  rw [hfun]

/-- Closedness equivalence for `eisenhartBigLambdaForm` in composite derivative form
$\frac{d}{dt}(m(t) \dot{F}(y(t))) + m(t)\omega(t)^2 F(y(t)) = 0$ (second equation in eq. 2.22). -/
theorem extDeriv_eisenhartBigLambdaForm_eq_zero_iff_comp (m ω F y : ℝ → ℝ) (t Q : ℝ)
    (hΛ : DifferentiableAt ℝ (eisenhartBigLambdaForm m ω F y) (t, Q))
    (hF : ∀ s, DifferentiableAt ℝ F (y s)) (hy : ∀ s, DifferentiableAt ℝ y s)
    (hmFy : HasDerivAt (fun s ↦ m s * deriv F (y s) * deriv y s)
      (deriv (fun s ↦ m s * deriv F (y s) * deriv y s) t) t)
    (hFt : F (y t) ≠ 0) (hQ : Q ≠ 0) :
    extDeriv (eisenhartBigLambdaForm m ω F y) (t, Q) = 0 ↔
      deriv (fun s ↦ m s * deriv (F ∘ y) s) t + m t * (ω t) ^ 2 * F (y t) = 0 := by
  have hFy : HasDerivAt (fun s ↦ F (y s)) (deriv F (y t) * deriv y t) t :=
    (hF t).hasDerivAt.comp t (hy t).hasDerivAt
  rw [extDeriv_eisenhartBigLambdaForm_eq_zero_iff m ω F y t Q hΛ hFy hmFy hFt hQ,
    bigLambda_sturmLiouville_comp_eq m ω F y t hF hy]

/-! ### 6. Concrete Non-Vacuity Witness: Harmonic Solution $y(t) = \cos(\omega_0 t)$ -/

private theorem deriv_cos_mul_const (ω₀ s : ℝ) :
    deriv (fun u : ℝ ↦ Real.cos (ω₀ * u)) s = -ω₀ * Real.sin (ω₀ * s) := by
  have hd : HasDerivAt (fun u : ℝ ↦ Real.cos (ω₀ * u)) (-ω₀ * Real.sin (ω₀ * s)) s := by
    have h1 : HasDerivAt (fun u : ℝ ↦ ω₀ * u) ω₀ s := by
      simpa using (hasDerivAt_id s).const_mul ω₀
    convert h1.cos using 1
    ring
  exact hd.deriv

/-- Concrete non-vacuity theorem: for constant mass $m(t) = 1 / \omega_0$, constant frequency
$\omega(t) = \omega_0 > 0$, and harmonic solution $y(t) = \cos(\omega_0 t)$, the Eisenhart–Duval
differential 1-form $\lambda$ is closed (`extDeriv ... = 0`) at every point
$(t, \tilde{q}) \in \mathbb{R} \times \mathbb{R}$. -/
theorem extDeriv_eisenhartLambdaForm_cos_eq_zero (ω₀ t qTilde : ℝ) (hω₀ : 0 < ω₀) :
    extDeriv
      (eisenhartLambdaForm (fun _ ↦ 1 / ω₀) (fun _ ↦ ω₀) (fun s ↦ Real.cos (ω₀ * s)))
      (t, qTilde) = 0 := by
  set m : ℝ → ℝ := fun _ ↦ 1 / ω₀
  set ω : ℝ → ℝ := fun _ ↦ ω₀
  set y : ℝ → ℝ := fun s ↦ Real.cos (ω₀ * s)
  have hω0 : ω₀ ≠ 0 := ne_of_gt hω₀
  have hdy : ∀ s, deriv y s = -ω₀ * Real.sin (ω₀ * s) := fun s ↦ deriv_cos_mul_const ω₀ s
  have hhy : ∀ s, HasDerivAt y (deriv y s) s := by
    intro s
    rw [hdy s]
    have h1 : HasDerivAt (fun u : ℝ ↦ ω₀ * u) ω₀ s := by
      simpa using (hasDerivAt_id s).const_mul ω₀
    convert h1.cos using 1
    ring
  have hmy_eq : (fun s ↦ m s * deriv y s) = fun s ↦ -Real.sin (ω₀ * s) := by
    ext s
    simp only [m, hdy s]
    field_simp [hω0]
  have hsin : HasDerivAt (fun s ↦ -Real.sin (ω₀ * s)) (-ω₀ * Real.cos (ω₀ * t)) t := by
    have h1 : HasDerivAt (fun u : ℝ ↦ ω₀ * u) ω₀ t := by
      simpa using (hasDerivAt_id t).const_mul ω₀
    convert h1.sin.neg using 1
    ring
  have hhmy : HasDerivAt (fun s ↦ m s * deriv y s)
      (deriv (fun s ↦ m s * deriv y s) t) t := by
    rw [hmy_eq, hsin.deriv]
    exact hsin
  have hP_eq : lambdaDtCoeff m ω y = fun p : ℝ × ℝ ↦
      (1 / 2) * (1 / ω₀) * p.2 ^ 2 *
        ((-ω₀ * Real.sin (ω₀ * p.1)) ^ 2 - (Real.cos (ω₀ * p.1)) ^ 2 * ω₀ ^ 2) := by
    ext p
    simp [lambdaDtCoeff, m, ω, y, hdy p.1]
  have hQ_eq : lambdaDqCoeff m y = fun p : ℝ × ℝ ↦
      (1 / ω₀) * Real.cos (ω₀ * p.1) * (-ω₀ * Real.sin (ω₀ * p.1)) * p.2 := by
    ext p
    simp [lambdaDqCoeff, m, y, hdy p.1]
  have hP_diff : DifferentiableAt ℝ (lambdaDtCoeff m ω y) (t, qTilde) := by
    rw [hP_eq]
    fun_prop
  have hQ_diff : DifferentiableAt ℝ (lambdaDqCoeff m y) (t, qTilde) := by
    rw [hQ_eq]
    fun_prop
  have hω_diff : DifferentiableAt ℝ (eisenhartLambdaForm m ω y) (t, qTilde) :=
    differentiableAt_planarOneForm hP_diff hQ_diff
  rw [continuousAlternatingMap_fin2_prod_eq_zero_iff,
    extDeriv_eisenhartLambdaForm_basis m ω y t qTilde hω_diff (hhy t) hhmy]
  have hSL : deriv (fun s ↦ m s * deriv y s) t + m t * (ω t) ^ 2 * y t = 0 := by
    rw [hmy_eq, hsin.deriv]
    simp only [m, ω, y]
    field_simp [hω0]
    ring
  rw [hSL, mul_zero]

end Papers.arxiv_2104_06319
