module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Rabinovich, R. Sengupta, E. Campos, V.
   Akshay, J. Biamonte, "Progress towards analytically optimal angles in quantum approximate
   optimisation", arXiv:2109.11566 (v1), https://arxiv.org/abs/2109.11566, DOI:
   https://doi.org/10.3390/math10152601. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11566.Symmetry

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Single-Layer ($p = 1$) QAOA Overlap Formulas, Operator Derivatives, and Linear Relation

This module formalizes Section 3 of `arXiv:2109.11566v1`
(`QAOA.tex`):
1. Explicit single-layer overlap formulas Eq. (20) (`\eqref{g_explicit}`, `QAOA.tex:L235`),
   Eq. (8) (`\eqref{algebraic_overlap}`, `QAOA.tex:L158`), and Eq. (21) (`\eqref{g2_beta}`,
   `QAOA.tex:L245`).
2. Exact operator derivatives Eq. (10) (`\eqref{d_gamma}`), Eq. (11) (`\eqref{g_gamma}`), Eq. (13),
   `[H_x, P]` commutator compensation Eq. (14) (`\eqref{d_beta}`), Eq. (15) (`\eqref{A_gamma}`),
   and the explicit evaluation Eq. (18) ($A \sqrt{2^n} = -n \cos^{n-1}\beta\, e^{-i\beta}$,
   `QAOA.tex:L174-216`).
3. Remark 7 (`\label{trivial_solutions}`, `QAOA.tex:L226-230`): all three vanishing cases
   ($\sin(\gamma/2) = 0$, $\cos\beta = 0$ for $n \ge 1$, or $g_1 = 0$) satisfy
   $|g_1(\gamma, \beta)| \le 2^{-n/2}$, whereas for $n \ge 1$ the point $\beta_* = \pi/(n+2)$,
   $\gamma_* = \pi - 2\beta_*$ achieves $|g_1| > 2^{-n/2}$; plus Remark 8 (`QAOA.tex:L232-240`)
   complex phase alignment.
4. Existence of single-layer maximizers and **Theorem 6** (`\label{linear_relation}`,
   `QAOA.tex:L163-224`) across all domains: $\gamma = \pi - 2\beta$ on $[0, \pi)^2$,
   $\gamma = \pi - 2\beta \lor \gamma = 3\pi - 2\beta$ on $[0, 2\pi) \times [0, \pi)$, and
   $e^{i(\gamma + 2\beta)} = -1$ on $\mathbb{R}^2$, together with $n = 1$ twin-maximizer and
   $n = 0$ sharpness witnesses.

## Main declarations

- `Papers.arxiv_2109_11566.qaoaOverlapOne_eq_explicit`,
  `Papers.arxiv_2109_11566.normSq_qaoaOverlapOne_eq_algebraic`,
  `Papers.arxiv_2109_11566.normSq_qaoaOverlapOne_linear_mul_two_pow`:
  Eqs. (20) (`\eqref{g_explicit}`), (8) (`\eqref{algebraic_overlap}`), and (21)
  (`\eqref{g2_beta}`).
- `Papers.arxiv_2109_11566.qaoaOverlapOne_d_gamma_eq`,
  `Papers.arxiv_2109_11566.qaoaOverlapOne_g_gamma_of_deriv_eq_zero`,
  `Papers.arxiv_2109_11566.qaoaOverlapOne_A_gamma_of_deriv_eq_zero`,
  `Papers.arxiv_2109_11566.mixerCommutatorOverlap_mul_sqrt`:
  operator derivative equations Eqs. (10), (11), (15), and (18) (`\eqref{d_gamma}`,
  `\eqref{g_gamma}`, `\eqref{A_gamma}`, `QAOA.tex:L215-216`).
- `Papers.arxiv_2109_11566.norm_qaoaOverlapOne_le_zero_of_sin_half_eq_zero`,
  `Papers.arxiv_2109_11566.norm_qaoaOverlapOne_le_zero_of_cos_eq_zero`,
  `Papers.arxiv_2109_11566.exists_strictly_better_than_zero`:
  Remark 7 and strict non-triviality bound.
- `Papers.arxiv_2109_11566.exists_isRestrictedOptOne`,
  `Papers.arxiv_2109_11566.linear_relation`,
  `Papers.arxiv_2109_11566.linear_relation_global`,
  `Papers.arxiv_2109_11566.linear_relation_unrestricted`:
  maximizer existence and Theorem 6.

## Source correspondence

- `QAOA.tex:L157-160` (Eq. (8), `\eqref{algebraic_overlap}`):
  `normSq_qaoaOverlapOne_mul_two_pow`, `normSq_qaoaOverlapOne_eq_algebraic`.
- `QAOA.tex:L163-224` (Theorem 6 `\label{linear_relation}` and Eqs. (9)--(19), `\eqref{d_gamma}`,
  `\eqref{g_gamma}`, `\eqref{d_beta}`, `\eqref{A_gamma}`): `qaoaOverlapOne_d_gamma_eq`,
  `qaoaOverlapOne_g_gamma_of_deriv_eq_zero`, `qaoaMixerHamiltonian_comp_diagPhaseUnitary`,
  `qaoaOverlapOne_d_beta_eq`, `qaoaOverlapOne_A_gamma_of_deriv_eq_zero`, `mixerCommutatorOverlap`,
  `mixerCommutatorOverlap_mul_sqrt`, `linear_relation`, `linear_relation_global`,
  `linear_relation_unrestricted`, `linear_relation_n_one_twin_witness`,
  `linear_relation_n_zero_counterexample`.
- `QAOA.tex:L226-248` (Remark 7 `\label{trivial_solutions}`, Remark 8, Eq. (20)
  `\eqref{g_explicit}`, and Eq. (21) `\eqref{g2_beta}`):
  `norm_qaoaOverlapOne_le_zero_of_sin_half_eq_zero`,
  `norm_qaoaOverlapOne_le_zero_of_cos_eq_zero`, `norm_qaoaOverlapOne_le_zero_of_eq_zero`,
  `exists_strictly_better_than_zero`, `norm_add_exp_neg_I_le`,
  `exists_gamma_norm_add_exp_neg_I_eq`, `qaoaOverlapOne_eq_explicit`,
  `qaoaOverlapOne_eq_explicit_div`, `normSq_qaoaOverlapOne_linear_mul_two_pow`.

## Formalization Notes

- In `QAOA.tex:L218`, the branch identity $\arg A = \pi - \beta$ can differ by $\pi$ when
  $\cos^{n-1}\beta < 0$; algebraic elimination of the real nonzero factor $-n\cos^{n-1}\beta$ in
  Eq. (15) (`\eqref{A_gamma}`) directly yields $e^{i(\gamma + 2\beta)} = -1$ without branch-cut
  ambiguity. For $n = 1$, $(3\pi/2, 3\pi/4) \in [0, 2\pi) \times [0, \pi)$ is a valid global
  maximizer satisfying $\gamma = 3\pi - 2\beta$ rather than $\pi - 2\beta$ (whereas inside the
  reduced domain $[0, \pi)^2$, $\gamma = \pi - 2\beta$ holds unconditionally); see
  `linear_relation_n_one_twin_witness`.
-/

public section

open scoped BigOperators InnerProductSpace
open QuantumInformation

namespace Papers.arxiv_2109_11566

section ExplicitFormulas

variable {n : ℕ}

/-- Explicit single-layer overlap formula:
$g_1^{(t)}(\gamma, \beta)\sqrt{2^n} = e^{-i\gamma}\cos^n\beta + (e^{-in\beta} - \cos^n\beta)$. -/
theorem qaoaOverlapOne_eq_explicit (t : Fin n → Bool) (γ β : ℝ) :
    qaoaOverlapOne t γ β * (Real.sqrt (2 ^ n) : ℂ) =
      Complex.exp (-Complex.I * γ) * (Complex.cos β) ^ n +
        (Complex.exp (-Complex.I * n * β) - (Complex.cos β) ^ n) := by
  have hsqrt_ne : (Real.sqrt (2 ^ n) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]
    exact ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hinv_mul : ((Real.sqrt (2 ^ n) : ℝ)⁻¹ : ℂ) * (Real.sqrt (2 ^ n) : ℂ) = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀]
    · simp
    · exact ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  rw [qaoaOverlapOne_eq_zeroBitstring, qaoaOverlapOne_eq_inner,
    diagPhaseUnitary_targetIndicator_eq, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.smul_apply, targetProjector_eq_inner_smul_ket, inner_ket_plusState, map_add,
    map_smul, map_smul, qaoaMixerUnitary_plusState, inner_add_right, inner_smul_right,
    inner_smul_right, inner_smul_right, inner_ket_plusState, inner_ket_qaoaMixerUnitary_self]
  calc (Complex.exp (-Complex.I * ↑n * ↑β) * ((Real.sqrt (2 ^ n) : ℝ)⁻¹ : ℂ) +
          (Complex.exp (-Complex.I * ↑γ) - 1) *
            (((Real.sqrt (2 ^ n) : ℝ)⁻¹ : ℂ) * Complex.cos ↑β ^ n)) *
        (Real.sqrt (2 ^ n) : ℂ)
      = Complex.exp (-Complex.I * ↑n * ↑β) *
            (((Real.sqrt (2 ^ n) : ℝ)⁻¹ : ℂ) * (Real.sqrt (2 ^ n) : ℂ)) +
          (Complex.exp (-Complex.I * ↑γ) - 1) * Complex.cos ↑β ^ n *
            (((Real.sqrt (2 ^ n) : ℝ)⁻¹ : ℂ) * (Real.sqrt (2 ^ n) : ℂ)) := by ring
    _ = Complex.exp (-Complex.I * ↑n * ↑β) * 1 +
          (Complex.exp (-Complex.I * ↑γ) - 1) * Complex.cos ↑β ^ n * 1 := by rw [hinv_mul]
    _ = Complex.exp (-Complex.I * ↑γ) * Complex.cos ↑β ^ n +
          (Complex.exp (-Complex.I * ↑n * ↑β) - Complex.cos ↑β ^ n) := by ring

/-- Division form of the explicit single-layer overlap formula:
$g_1^{(t)}(\gamma, \beta) = (e^{-i\gamma}\cos^n\beta + (e^{-in\beta} - \cos^n\beta)) /
\sqrt{2^n}$. -/
theorem qaoaOverlapOne_eq_explicit_div (t : Fin n → Bool) (γ β : ℝ) :
    qaoaOverlapOne t γ β =
      (Complex.exp (-Complex.I * γ) * (Complex.cos β) ^ n +
          (Complex.exp (-Complex.I * n * β) - (Complex.cos β) ^ n)) /
        (Real.sqrt (2 ^ n) : ℂ) := by
  have hsqrt_ne : (Real.sqrt (2 ^ n) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]
    exact ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  exact eq_div_of_mul_eq hsqrt_ne (qaoaOverlapOne_eq_explicit t γ β)

private lemma complex_exp_neg_I_mul_real (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
  rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma complex_exp_I_mul_real (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
  rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

/-- Squared modulus identity for the single-layer overlap cleared of $2^n$:
$|g_1^{(t)}(\gamma, \beta)|^2 2^n =
1 + 2\cos^n\beta(\cos(\gamma - n\beta) - \cos(n\beta)) + 2\cos^{2n}\beta(1 - \cos\gamma)$. -/
theorem normSq_qaoaOverlapOne_mul_two_pow (t : Fin n → Bool) (γ β : ℝ) :
    ‖qaoaOverlapOne t γ β‖ ^ 2 * (2 ^ n : ℝ) =
      1 + 2 * Real.cos β ^ n * (Real.cos (γ - n * β) - Real.cos (n * β)) +
        2 * Real.cos β ^ (2 * n) * (1 - Real.cos γ) := by
  have hnorm_lhs : ‖qaoaOverlapOne t γ β * (Real.sqrt (2 ^ n) : ℂ)‖ ^ 2 =
      ‖qaoaOverlapOne t γ β‖ ^ 2 * (2 ^ n : ℝ) := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp
  rw [← hnorm_lhs, qaoaOverlapOne_eq_explicit, ← Complex.normSq_eq_norm_sq]
  have hpow : (Complex.cos (β : ℂ)) ^ n = ((Real.cos β ^ n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, Complex.ofReal_pow]
  have harg : -Complex.I * (n : ℕ) * (β : ℂ) = -Complex.I * (((n : ℝ) * β : ℝ) : ℂ) := by
    push_cast; ring
  rw [hpow, harg, complex_exp_neg_I_mul_real γ, complex_exp_neg_I_mul_real ((n : ℝ) * β)]
  set c := Real.cos β ^ n
  have hre : (((Real.cos γ : ℂ) - Complex.I * (Real.sin γ : ℂ)) * (c : ℂ) +
      (((Real.cos ((n : ℝ) * β) : ℂ) - Complex.I * (Real.sin ((n : ℝ) * β) : ℂ)) - (c : ℂ))).re =
      Real.cos γ * c + Real.cos (n * β) - c := by
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him : (((Real.cos γ : ℂ) - Complex.I * (Real.sin γ : ℂ)) * (c : ℂ) +
      (((Real.cos ((n : ℝ) * β) : ℂ) - Complex.I * (Real.sin ((n : ℝ) * β) : ℂ)) - (c : ℂ))).im =
      -(Real.sin γ * c + Real.sin (n * β)) := by
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [Complex.normSq_apply, hre, him]
  have hcos_sub : Real.cos (γ - n * β) =
      Real.cos γ * Real.cos (n * β) + Real.sin γ * Real.sin (n * β) :=
    Real.cos_sub γ (n * β)
  have h1 : Real.cos γ ^ 2 + Real.sin γ ^ 2 = 1 := Real.cos_sq_add_sin_sq γ
  have h2 : Real.cos (n * β) ^ 2 + Real.sin (n * β) ^ 2 = 1 := Real.cos_sq_add_sin_sq (n * β)
  have hc2 : c ^ 2 = Real.cos β ^ (2 * n) := by
    dsimp [c]; rw [← pow_mul, mul_comm n 2]
  rw [← hc2, hcos_sub]
  linear_combination c ^ 2 * h1 + h2

/-- Closed-form trigonometric expression for the squared single-layer overlap:
$|g_1^{(t)}(\gamma, \beta)|^2 = 2^{-n}[1 + 2\cos^n\beta(\cos(\gamma - n\beta) - \cos(n\beta)) +
2\cos^{2n}\beta(1 - \cos\gamma)]$. -/
theorem normSq_qaoaOverlapOne_eq_algebraic (t : Fin n → Bool) (γ β : ℝ) :
    ‖qaoaOverlapOne t γ β‖ ^ 2 =
      (1 + 2 * Real.cos β ^ n * (Real.cos (γ - n * β) - Real.cos (n * β)) +
          2 * Real.cos β ^ (2 * n) * (1 - Real.cos γ)) /
        (2 ^ n : ℝ) := by
  have h2 : (2 ^ n : ℝ) ≠ 0 := by positivity
  exact eq_div_of_mul_eq h2 (normSq_qaoaOverlapOne_mul_two_pow t γ β)

/-- Exact squared overlap identity along the linear relation $\gamma = \pi - 2\beta$:
$|g_1^{(t)}(\pi - 2\beta, \beta)|^2 2^n = 1 + 4\cos^{n+1}\beta(\cos^{n+1}\beta -
\cos((n+1)\beta))$. -/
theorem normSq_qaoaOverlapOne_linear_mul_two_pow (t : Fin n → Bool) (β : ℝ) :
    ‖qaoaOverlapOne t (Real.pi - 2 * β) β‖ ^ 2 * (2 ^ n : ℝ) =
      1 + 4 * Real.cos β ^ (n + 1) * (Real.cos β ^ (n + 1) - Real.cos ((n + 1) * β)) := by
  have hphase_norm : ‖Complex.exp (-Complex.I * (β : ℂ))‖ = 1 := by
    rw [show -Complex.I * (β : ℂ) = ((-β : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hnorm_lhs : ‖Complex.exp (-Complex.I * (β : ℂ)) *
        (qaoaOverlapOne t (Real.pi - 2 * β) β * (Real.sqrt (2 ^ n) : ℂ))‖ ^ 2 =
      ‖qaoaOverlapOne t (Real.pi - 2 * β) β‖ ^ 2 * (2 ^ n : ℝ) := by
    rw [norm_mul, hphase_norm, one_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
    simp
  have hexp_pi : Complex.exp (-Complex.I * ((Real.pi - 2 * β : ℝ) : ℂ)) =
      -Complex.exp (2 * Complex.I * (β : ℂ)) := by
    rw [show -Complex.I * ((Real.pi - 2 * β : ℝ) : ℂ) =
        -(Real.pi * Complex.I) + 2 * Complex.I * (β : ℂ) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  have hcos_sum : -Complex.exp (Complex.I * (β : ℂ)) - Complex.exp (-Complex.I * (β : ℂ)) =
      -2 * Complex.cos (β : ℂ) := by
    rw [complex_exp_I_mul_real, complex_exp_neg_I_mul_real, ← Complex.ofReal_cos]
    ring
  have hprod : Complex.exp (-Complex.I * (β : ℂ)) *
      (qaoaOverlapOne t (Real.pi - 2 * β) β * (Real.sqrt (2 ^ n) : ℂ)) =
      Complex.exp (-Complex.I * (((n + 1 : ℕ) : ℝ) * β : ℝ)) -
        2 * (Complex.cos (β : ℂ)) ^ (n + 1) := by
    rw [qaoaOverlapOne_eq_explicit, hexp_pi]
    calc Complex.exp (-Complex.I * ↑β) *
          (-Complex.exp (2 * Complex.I * ↑β) * Complex.cos ↑β ^ n +
            (Complex.exp (-Complex.I * ↑n * ↑β) - Complex.cos ↑β ^ n))
        = (Complex.exp (-Complex.I * ↑β) * Complex.exp (-Complex.I * ↑n * ↑β)) +
            (- (Complex.exp (-Complex.I * ↑β) * Complex.exp (2 * Complex.I * ↑β)) -
              Complex.exp (-Complex.I * ↑β)) * Complex.cos ↑β ^ n := by ring
      _ = Complex.exp (-Complex.I * (((n + 1 : ℕ) : ℝ) * β : ℝ)) +
            (-Complex.exp (Complex.I * ↑β) - Complex.exp (-Complex.I * ↑β)) *
              Complex.cos ↑β ^ n := by
          congr 1
          · rw [← Complex.exp_add]; congr 1; push_cast; ring
          · rw [← Complex.exp_add]
            have heq : -Complex.I * (β : ℂ) + 2 * Complex.I * (β : ℂ) = Complex.I * (β : ℂ) := by
              ring
            rw [heq]
      _ = Complex.exp (-Complex.I * (((n + 1 : ℕ) : ℝ) * β : ℝ)) -
            2 * Complex.cos ↑β ^ (n + 1) := by
          rw [hcos_sum, pow_succ']; ring
  rw [← hnorm_lhs, hprod, ← Complex.normSq_eq_norm_sq,
    complex_exp_neg_I_mul_real (((n + 1 : ℕ) : ℝ) * β)]
  have hpow : (Complex.cos (β : ℂ)) ^ (n + 1) = ((Real.cos β ^ (n + 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, Complex.ofReal_pow]
  rw [hpow]
  have h2re : (2 : ℂ).re = 2 := rfl
  have h2im : (2 : ℂ).im = 0 := rfl
  have hre : (((Real.cos (((n + 1 : ℕ) : ℝ) * β) : ℂ) -
        Complex.I * (Real.sin (((n + 1 : ℕ) : ℝ) * β) : ℂ)) -
      2 * ((Real.cos β ^ (n + 1) : ℝ) : ℂ)).re =
      Real.cos ((n + 1) * β) - 2 * Real.cos β ^ (n + 1) := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, h2re, h2im]
    push_cast
    ring
  have him : (((Real.cos (((n + 1 : ℕ) : ℝ) * β) : ℂ) -
        Complex.I * (Real.sin (((n + 1 : ℕ) : ℝ) * β) : ℂ)) -
      2 * ((Real.cos β ^ (n + 1) : ℝ) : ℂ)).im =
      -Real.sin ((n + 1) * β) := by
    simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, h2re, h2im]
    push_cast
    ring
  rw [Complex.normSq_apply, hre, him]
  have hid : Real.cos ((n + 1) * β) ^ 2 + Real.sin ((n + 1) * β) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq ((n + 1) * β)
  linear_combination hid

end ExplicitFormulas

section OperatorDerivativesAndCommutators

variable {n : ℕ}

/-- The commutator matrix element $A(\beta) = \langle +^{\otimes n} | [P, H_x] e^{i\beta H_x} |
0^n \rangle$. -/
noncomputable def mixerCommutatorOverlap (n : ℕ) (β : ℝ) : ℂ :=
  ⟪plusState n,
    commutatorOp (targetProjector zeroBitstring) qaoaMixerHamiltonian
      (qaoaMixerUnitary (-β) (ket zeroBitstring))⟫_ℂ

/-- Definitional expansion of `mixerCommutatorOverlap`. -/
lemma mixerCommutatorOverlap_def (n : ℕ) (β : ℝ) :
    mixerCommutatorOverlap n β =
      ⟪plusState n,
        commutatorOp (targetProjector zeroBitstring) qaoaMixerHamiltonian
          (qaoaMixerUnitary (-β) (ket zeroBitstring))⟫_ℂ := by
  rfl

/-- Exact evaluation of $A\sqrt{2^n}$:
$A(\beta)\sqrt{2^n} = -n\cos^{n-1}\beta\, e^{-i\beta}$ for $n \ge 1$. -/
theorem mixerCommutatorOverlap_mul_sqrt (hn : 1 ≤ n) (β : ℝ) :
    mixerCommutatorOverlap n β * (Real.sqrt (2 ^ n) : ℂ) =
      -(n : ℂ) * (Complex.cos β) ^ (n - 1) * Complex.exp (-Complex.I * β) := by
  have hinv_mul : ((Real.sqrt (2 ^ n) : ℝ)⁻¹ : ℂ) * (Real.sqrt (2 ^ n) : ℂ) = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀]
    · simp
    · exact ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hA : mixerCommutatorOverlap n β =
      ((Real.sqrt (2 ^ n) : ℝ)⁻¹ : ℂ) *
        ⟪ket (zeroBitstring (n := n)),
          (qaoaMixerHamiltonian (n := n) -
              (n : ℂ) • (LinearMap.id : QubitSpace n →ₗ[ℂ] QubitSpace n))
            (qaoaMixerUnitary (-β) (ket zeroBitstring))⟫_ℂ := by
    rw [mixerCommutatorOverlap_def, commutatorOp_apply, inner_sub_right]
    conv_lhs =>
      rhs
      rw [← isSymmetric_qaoaMixerHamiltonian _ _, qaoaMixerHamiltonian_plusState, inner_smul_left]
    rw [← (isSymmetric_targetProjector zeroBitstring) _ _,
      ← (isSymmetric_targetProjector zeroBitstring) (plusState n),
      targetProjector_eq_inner_smul_ket, inner_ket_plusState, inner_smul_left, inner_smul_left]
    simp only [Complex.conj_ofReal, map_inv₀, map_natCast, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, inner_sub_right, inner_smul_right]
    ring
  rw [hA, mul_comm ((Real.sqrt (2 ^ n) : ℝ)⁻¹ : ℂ), mul_assoc, hinv_mul, mul_one,
    inner_ket_zero_mixer_sub_exp_ket_zero hn β]

private lemma qaoaMixerUnitary_neg_apply (β : ℝ) (ψ : QubitSpace n) :
    qaoaMixerUnitary (-β) (qaoaMixerUnitary β ψ) = ψ := by
  rw [← LinearMap.comp_apply, ← qaoaMixerUnitary_add, neg_add_cancel, qaoaMixerUnitary_zero,
    LinearMap.id_apply]

private lemma diagPhaseUnitary_neg_apply (γ : ℝ) (f : (Fin n → Bool) → ℝ) (ψ : QubitSpace n) :
    diagPhaseUnitary (-γ) f (diagPhaseUnitary γ f ψ) = ψ := by
  rw [← LinearMap.comp_apply, ← diagPhaseUnitary_add_left, neg_add_cancel,
    diagPhaseUnitary_zero_left, LinearMap.id_apply]

private lemma diagPhaseUnitary_self_neg_apply (γ : ℝ) (f : (Fin n → Bool) → ℝ) (ψ : QubitSpace n) :
    diagPhaseUnitary γ f (diagPhaseUnitary (-γ) f ψ) = ψ := by
  rw [← LinearMap.comp_apply, ← diagPhaseUnitary_add_left, add_neg_cancel,
    diagPhaseUnitary_zero_left, LinearMap.id_apply]

private lemma hasDerivAt_normSq_of_complex {f : ℝ → ℂ} {f' : ℂ} {x₀ : ℝ}
    (hf : HasDerivAt f f' x₀) :
    HasDerivAt (fun x ↦ ‖f x‖ ^ 2) (2 * (starRingEnd ℂ (f x₀) * f').re) x₀ := by
  have hre : HasDerivAt (fun x ↦ (f x).re) f'.re x₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x₀ hf
  have him : HasDerivAt (fun x ↦ (f x).im) f'.im x₀ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x₀ hf
  have hsum := (hre.pow 2).add (him.pow 2)
  have hsum2 : HasDerivAt (fun x ↦ ‖f x‖ ^ 2)
      ((2 : ℝ) * (f x₀).re ^ (2 - 1) * f'.re + (2 : ℝ) * (f x₀).im ^ (2 - 1) * f'.im) x₀ :=
    hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      change ‖f x‖ ^ 2 = (f x).re ^ 2 + (f x).im ^ 2
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq])
  refine hsum2.congr_deriv ?_
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma hasDerivAt_qaoaOverlapOne_gamma (t : Fin n → Bool) (γ β : ℝ) :
    HasDerivAt (fun γ' ↦ qaoaOverlapOne t γ' β)
      (-Complex.I * ⟪ket zeroBitstring, qaoaMixerUnitary β (diagPhaseUnitary γ
        (targetIndicator zeroBitstring) (targetProjector zeroBitstring (plusState n)))⟫_ℂ) γ := by
  have heq : (fun γ' : ℝ ↦ qaoaOverlapOne t γ' β) =
      (fun γ' : ℝ ↦ Complex.exp (-Complex.I * (γ' : ℂ)) *
          ((Complex.cos β) ^ n / (Real.sqrt (2 ^ n) : ℂ)) +
        (Complex.exp (-Complex.I * n * β) - (Complex.cos β) ^ n) /
          (Real.sqrt (2 ^ n) : ℂ)) := by
    funext γ'
    rw [qaoaOverlapOne_eq_explicit_div]
    ring
  rw [heq]
  have hlin : HasDerivAt (fun γ' : ℝ ↦ -Complex.I * (γ' : ℂ)) (-Complex.I) γ := by
    simpa using ((hasDerivAt_id (γ : ℂ)).comp_ofReal).const_mul (-Complex.I)
  have hexp := (hlin.cexp.mul_const ((Complex.cos β) ^ n / (Real.sqrt (2 ^ n) : ℂ))).add_const
    ((Complex.exp (-Complex.I * n * β) - (Complex.cos β) ^ n) / (Real.sqrt (2 ^ n) : ℂ))
  refine hexp.congr_deriv ?_
  rw [targetProjector_eq_inner_smul_ket, inner_ket_plusState, map_smul, diagPhaseUnitary_ket,
    targetIndicator_self, Complex.ofReal_one, mul_one, map_smul, map_smul,
    inner_smul_right, inner_smul_right, inner_ket_qaoaMixerUnitary_self,
    div_eq_mul_inv, ← Complex.ofReal_inv]
  ring

/-- Operator derivative identity with respect to $\gamma$:
$\langle 0^n | e^{-i\beta H_x} e^{-i\gamma P} P |+\rangle^{\otimes n} g^* =
\langle +^{\otimes n} | P e^{i\gamma P} e^{i\beta H_x} | 0^n \rangle g$. -/
theorem qaoaOverlapOne_d_gamma_eq (t : Fin n → Bool) {γ β : ℝ}
    (hderiv : deriv (fun γ' ↦ ‖qaoaOverlapOne t γ' β‖ ^ 2) γ = 0) :
    ⟪ket zeroBitstring, qaoaMixerUnitary β (diagPhaseUnitary γ (targetIndicator zeroBitstring)
        (targetProjector zeroBitstring (plusState n)))⟫_ℂ *
      starRingEnd ℂ (qaoaOverlapOne t γ β) =
      ⟪plusState n, targetProjector zeroBitstring (diagPhaseUnitary (-γ)
        (targetIndicator zeroBitstring) (qaoaMixerUnitary (-β) (ket zeroBitstring)))⟫_ℂ *
      qaoaOverlapOne t γ β := by
  have hd := hasDerivAt_normSq_of_complex (hasDerivAt_qaoaOverlapOne_gamma t γ β)
  rw [hd.deriv] at hderiv
  set z := ⟪ket zeroBitstring, qaoaMixerUnitary β (diagPhaseUnitary γ
    (targetIndicator zeroBitstring) (targetProjector zeroBitstring (plusState n)))⟫_ℂ *
    starRingEnd ℂ (qaoaOverlapOne t γ β)
  have him : z.im = 0 := by
    have hmul : (2 : ℝ) * (starRingEnd ℂ (qaoaOverlapOne t γ β) *
        (-Complex.I * ⟪ket zeroBitstring, qaoaMixerUnitary β (diagPhaseUnitary γ
          (targetIndicator zeroBitstring) (targetProjector zeroBitstring (plusState n)))⟫_ℂ)).re =
        0 := hderiv
    have hre0 : (Complex.I * z).re = 0 := by
      have hre : (starRingEnd ℂ (qaoaOverlapOne t γ β) *
          (-Complex.I * ⟪ket zeroBitstring, qaoaMixerUnitary β (diagPhaseUnitary γ
            (targetIndicator zeroBitstring) (targetProjector zeroBitstring (plusState n)))⟫_ℂ)).re =
          -(Complex.I * z).re := by
        dsimp [z]
        simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
          Complex.I_re, Complex.I_im]
        ring
      linarith
    simpa using hre0
  have hconj : z = starRingEnd ℂ z := by
    refine Complex.ext rfl ?_
    rw [Complex.conj_im, him, neg_zero]
  have hadj : starRingEnd ℂ ⟪ket zeroBitstring, qaoaMixerUnitary β (diagPhaseUnitary γ
      (targetIndicator zeroBitstring) (targetProjector zeroBitstring (plusState n)))⟫_ℂ =
      ⟪plusState n, targetProjector zeroBitstring (diagPhaseUnitary (-γ)
        (targetIndicator zeroBitstring) (qaoaMixerUnitary (-β) (ket zeroBitstring)))⟫_ℂ := by
    rw [inner_conj_symm, ← inner_qaoaMixerUnitary (-β), qaoaMixerUnitary_neg_apply,
      ← inner_diagPhaseUnitary (-γ) (targetIndicator zeroBitstring), diagPhaseUnitary_neg_apply,
      (isSymmetric_targetProjector zeroBitstring) _ _]
  rw [hconj]
  simp only [z, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, hadj]

/-- Phase stationarity relation for $\gamma$: $g e^{i\gamma} = g^* e^{-i\gamma}$ whenever
$\partial_\gamma |g|^2 = 0$ and $\cos^n\beta \ne 0$. -/
theorem qaoaOverlapOne_g_gamma_of_deriv_eq_zero (t : Fin n → Bool) {γ β : ℝ}
    (hderiv : deriv (fun γ' ↦ ‖qaoaOverlapOne t γ' β‖ ^ 2) γ = 0)
    (hcos : Real.cos β ^ n ≠ 0) :
    qaoaOverlapOne t γ β * Complex.exp (Complex.I * γ) =
      starRingEnd ℂ (qaoaOverlapOne t γ β) * Complex.exp (-Complex.I * γ) := by
  have hd := qaoaOverlapOne_d_gamma_eq t hderiv
  have hL : ⟪ket zeroBitstring, qaoaMixerUnitary β (diagPhaseUnitary γ
      (targetIndicator zeroBitstring) (targetProjector zeroBitstring (plusState n)))⟫_ℂ =
      Complex.exp (-Complex.I * γ) * ((Real.cos β ^ n / Real.sqrt (2 ^ n) : ℝ) : ℂ) := by
    rw [targetProjector_eq_inner_smul_ket, inner_ket_plusState, map_smul, diagPhaseUnitary_ket,
      targetIndicator_self, Complex.ofReal_one, mul_one, map_smul, map_smul, inner_smul_right,
      inner_smul_right, inner_ket_qaoaMixerUnitary_self, ← Complex.ofReal_cos,
      ← Complex.ofReal_pow, mul_left_comm]
    congr 1
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_comm, ← div_eq_mul_inv]
  have hR : ⟪plusState n, targetProjector zeroBitstring (diagPhaseUnitary (-γ)
      (targetIndicator zeroBitstring) (qaoaMixerUnitary (-β) (ket zeroBitstring)))⟫_ℂ =
      Complex.exp (Complex.I * γ) * ((Real.cos β ^ n / Real.sqrt (2 ^ n) : ℝ) : ℂ) := by
    rw [← (isSymmetric_targetProjector zeroBitstring) _ _,
      targetProjector_eq_inner_smul_ket, inner_ket_plusState, inner_smul_left,
      ← inner_diagPhaseUnitary γ (targetIndicator zeroBitstring),
      diagPhaseUnitary_self_neg_apply, diagPhaseUnitary_ket, targetIndicator_self,
      Complex.ofReal_one, mul_one, inner_smul_left, inner_ket_qaoaMixerUnitary_self,
      Complex.ofReal_neg, Complex.cos_neg, ← Complex.ofReal_cos, ← Complex.ofReal_pow]
    have hconj_inv : starRingEnd ℂ ((Real.sqrt (2 ^ n) : ℝ)⁻¹ : ℂ) =
        ((Real.sqrt (2 ^ n) : ℝ)⁻¹ : ℂ) := by simp
    have hconj_exp : starRingEnd ℂ (Complex.exp (-Complex.I * (γ : ℂ))) =
        Complex.exp (Complex.I * (γ : ℂ)) := by
      rw [← Complex.exp_conj]; simp
    rw [hconj_inv, hconj_exp, mul_left_comm]
    congr 1
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_comm, ← div_eq_mul_inv]
  rw [hL, hR] at hd
  have hcoeff_ne : ((Real.cos β ^ n / Real.sqrt (2 ^ n) : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]
    exact div_ne_zero hcos (Real.sqrt_pos.mpr (by positivity)).ne'
  have hmul : (qaoaOverlapOne t γ β * Complex.exp (Complex.I * γ) -
      starRingEnd ℂ (qaoaOverlapOne t γ β) * Complex.exp (-Complex.I * γ)) *
      ((Real.cos β ^ n / Real.sqrt (2 ^ n) : ℝ) : ℂ) = 0 := by
    linear_combination -hd
  rcases mul_eq_zero.mp hmul with heq | hc
  · exact sub_eq_zero.mp heq
  · exact absurd hc hcoeff_ne

/-- Commutator compensation identity:
$H_x V_0(\gamma) = V_0(\gamma) H_x + (e^{-i\gamma} - 1)[H_x, P_0]$. -/
lemma qaoaMixerHamiltonian_comp_diagPhaseUnitary (γ : ℝ) :
    (qaoaMixerHamiltonian (n := n)) ∘ₗ diagPhaseUnitary γ (targetIndicator zeroBitstring) =
      diagPhaseUnitary γ (targetIndicator zeroBitstring) ∘ₗ qaoaMixerHamiltonian +
        (Complex.exp (-Complex.I * γ) - 1) •
          commutatorOp qaoaMixerHamiltonian (targetProjector zeroBitstring) := by
  rw [diagPhaseUnitary_targetIndicator_eq]
  ext ψ
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.smul_apply, map_add, map_smul, commutatorOp_apply, smul_sub]
  abel_nf

private lemma hasDerivAt_qaoaMixerUnitary_at (β : ℝ) (ψ : QubitSpace n) :
    HasDerivAt (fun β' ↦ qaoaMixerUnitary β' ψ)
      (-Complex.I • qaoaMixerUnitary β (qaoaMixerHamiltonian ψ)) β := by
  let L : QubitSpace n →L[ℂ] QubitSpace n := (qaoaMixerUnitary β).toContinuousLinearMap
  have h0 : HasDerivAt (fun h : ℝ ↦ qaoaMixerUnitary (β + h) ψ)
      (-Complex.I • qaoaMixerUnitary β (qaoaMixerHamiltonian ψ)) 0 := by
    have hcomp := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_qaoaMixerUnitary ψ)
    have hcomp2 : HasDerivAt (fun h : ℝ ↦ qaoaMixerUnitary (β + h) ψ)
        ((L.restrictScalars ℝ) (-Complex.I • qaoaMixerHamiltonian ψ)) 0 :=
      hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun h ↦ by
        simp [L, qaoaMixerUnitary_add])
    refine hcomp2.congr_deriv ?_
    simp [L]
  have h0' : HasDerivAt (fun h : ℝ ↦ qaoaMixerUnitary (β + h) ψ)
      (-Complex.I • qaoaMixerUnitary β (qaoaMixerHamiltonian ψ)) (β - β) := by
    simpa [sub_self] using h0
  have hs := h0'.scomp (h := fun x : ℝ ↦ x - β) β ((hasDerivAt_id' β).sub_const β)
  refine (hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun β' ↦ ?_)).congr_deriv
    (by simp)
  simp

private lemma hasDerivAt_qaoaOverlapOne_beta (t : Fin n → Bool) (γ β : ℝ) :
    HasDerivAt (fun β' ↦ qaoaOverlapOne t γ β')
      (-Complex.I * ⟪ket zeroBitstring, qaoaMixerUnitary β (qaoaMixerHamiltonian
        (diagPhaseUnitary γ (targetIndicator zeroBitstring) (plusState n)))⟫_ℂ) β := by
  let L : QubitSpace n →L[ℝ] ℂ :=
    { toFun := fun ψ ↦ ⟪ket zeroBitstring, ψ⟫_ℂ
      map_add' := fun ψ φ ↦ inner_add_right _ _ _
      map_smul' := fun r ψ ↦ by
        simpa [Complex.coe_smul] using inner_smul_right (ket zeroBitstring) ψ (r : ℂ)
      cont := Continuous.inner continuous_const continuous_id }
  have hcomp := L.hasFDerivAt.comp_hasDerivAt β
    (hasDerivAt_qaoaMixerUnitary_at β (diagPhaseUnitary γ (targetIndicator zeroBitstring)
      (plusState n)))
  have hcomp2 : HasDerivAt (fun β' ↦ qaoaOverlapOne t γ β')
      (L (-Complex.I • qaoaMixerUnitary β (qaoaMixerHamiltonian
        (diagPhaseUnitary γ (targetIndicator zeroBitstring) (plusState n))))) β :=
    hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun β' ↦ by
      simp only [Function.comp_apply, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, L]
      rw [qaoaOverlapOne_eq_zeroBitstring, qaoaOverlapOne_eq_inner])
  refine hcomp2.congr_deriv ?_
  change ⟪ket zeroBitstring, -Complex.I • qaoaMixerUnitary β (qaoaMixerHamiltonian
      (diagPhaseUnitary γ (targetIndicator zeroBitstring) (plusState n)))⟫_ℂ = _
  rw [inner_smul_right]

/-- Operator derivative identity with respect to $\beta$:
$\langle 0^n | e^{-i\beta H_x} H_x e^{-i\gamma P} |+\rangle^{\otimes n} g^* =
\langle +^{\otimes n} | e^{i\gamma P} H_x e^{i\beta H_x} | 0^n \rangle g$. -/
theorem qaoaOverlapOne_d_beta_eq (t : Fin n → Bool) {γ β : ℝ}
    (hderiv : deriv (fun β' ↦ ‖qaoaOverlapOne t γ β'‖ ^ 2) β = 0) :
    ⟪ket zeroBitstring, qaoaMixerUnitary β (qaoaMixerHamiltonian
        (diagPhaseUnitary γ (targetIndicator zeroBitstring) (plusState n)))⟫_ℂ *
      starRingEnd ℂ (qaoaOverlapOne t γ β) =
      ⟪plusState n, diagPhaseUnitary (-γ) (targetIndicator zeroBitstring)
        (qaoaMixerHamiltonian (qaoaMixerUnitary (-β) (ket zeroBitstring)))⟫_ℂ *
      qaoaOverlapOne t γ β := by
  have hd := hasDerivAt_normSq_of_complex (hasDerivAt_qaoaOverlapOne_beta t γ β)
  rw [hd.deriv] at hderiv
  set w := ⟪ket zeroBitstring, qaoaMixerUnitary β (qaoaMixerHamiltonian
    (diagPhaseUnitary γ (targetIndicator zeroBitstring) (plusState n)))⟫_ℂ *
    starRingEnd ℂ (qaoaOverlapOne t γ β)
  have him : w.im = 0 := by
    have hre0 : (Complex.I * w).re = 0 := by
      have hre : (starRingEnd ℂ (qaoaOverlapOne t γ β) *
          (-Complex.I * ⟪ket zeroBitstring, qaoaMixerUnitary β (qaoaMixerHamiltonian
            (diagPhaseUnitary γ (targetIndicator zeroBitstring) (plusState n)))⟫_ℂ)).re =
          -(Complex.I * w).re := by
        dsimp [w]
        simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
          Complex.I_re, Complex.I_im]
        ring
      linarith
    simpa using hre0
  have hconj : w = starRingEnd ℂ w := by
    refine Complex.ext rfl ?_
    rw [Complex.conj_im, him, neg_zero]
  have hadj : starRingEnd ℂ ⟪ket zeroBitstring, qaoaMixerUnitary β (qaoaMixerHamiltonian
      (diagPhaseUnitary γ (targetIndicator zeroBitstring) (plusState n)))⟫_ℂ =
      ⟪plusState n, diagPhaseUnitary (-γ) (targetIndicator zeroBitstring)
        (qaoaMixerHamiltonian (qaoaMixerUnitary (-β) (ket zeroBitstring)))⟫_ℂ := by
    rw [inner_conj_symm, ← inner_qaoaMixerUnitary (-β), qaoaMixerUnitary_neg_apply,
      isSymmetric_qaoaMixerHamiltonian _ _,
      ← inner_diagPhaseUnitary (-γ) (targetIndicator zeroBitstring), diagPhaseUnitary_neg_apply]
  rw [hconj]
  simp only [w, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, hadj]

/-- Eliminated $\beta$-stationarity relation: $-g A = g^* A^* e^{-i\gamma}$ whenever
$\partial_\beta |g|^2 = 0$ and $e^{i\gamma} - 1 \ne 0$. -/
theorem qaoaOverlapOne_A_gamma_of_deriv_eq_zero (t : Fin n → Bool) {γ β : ℝ}
    (hderiv : deriv (fun β' ↦ ‖qaoaOverlapOne t γ β'‖ ^ 2) β = 0)
    (hphase : Complex.exp (Complex.I * γ) - 1 ≠ 0) :
    -qaoaOverlapOne t γ β * mixerCommutatorOverlap n β =
      starRingEnd ℂ (qaoaOverlapOne t γ β) * starRingEnd ℂ (mixerCommutatorOverlap n β) *
        Complex.exp (-Complex.I * γ) := by
  have hd := qaoaOverlapOne_d_beta_eq t hderiv
  have hLHS_id : ⟪ket zeroBitstring, qaoaMixerUnitary β (qaoaMixerHamiltonian
      (diagPhaseUnitary γ (targetIndicator zeroBitstring) (plusState n)))⟫_ℂ =
      (n : ℂ) * qaoaOverlapOne t γ β +
        (Complex.exp (-Complex.I * γ) - 1) * starRingEnd ℂ (mixerCommutatorOverlap n β) := by
    have hcomp := LinearMap.congr_fun (qaoaMixerHamiltonian_comp_diagPhaseUnitary (n := n) γ)
      (plusState n)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      qaoaMixerHamiltonian_plusState, map_smul] at hcomp
    rw [hcomp, map_add, map_smul, map_smul, inner_add_right, inner_smul_right,
      inner_smul_right, ← qaoaOverlapOne_eq_inner, ← qaoaOverlapOne_eq_zeroBitstring]
    congr 2
    rw [← inner_qaoaMixerUnitary (-β), qaoaMixerUnitary_neg_apply, mixerCommutatorOverlap_def,
      inner_conj_symm]
    have hsym_comm : ∀ ψ φ : QubitSpace n,
        ⟪ψ, commutatorOp qaoaMixerHamiltonian (targetProjector zeroBitstring) φ⟫_ℂ =
          ⟪commutatorOp (targetProjector zeroBitstring) qaoaMixerHamiltonian ψ, φ⟫_ℂ := by
      intro ψ φ
      rw [commutatorOp_apply, commutatorOp_apply, inner_sub_right, inner_sub_left,
        ← isSymmetric_qaoaMixerHamiltonian _ _, ← (isSymmetric_targetProjector zeroBitstring) _ _,
        ← (isSymmetric_targetProjector zeroBitstring) _ _, ← isSymmetric_qaoaMixerHamiltonian _ _]
    exact hsym_comm _ _
  have hRHS_id : ⟪plusState n, diagPhaseUnitary (-γ) (targetIndicator zeroBitstring)
      (qaoaMixerHamiltonian (qaoaMixerUnitary (-β) (ket zeroBitstring)))⟫_ℂ =
      (n : ℂ) * starRingEnd ℂ (qaoaOverlapOne t γ β) +
        (Complex.exp (Complex.I * γ) - 1) * mixerCommutatorOverlap n β := by
    have hconj_e : starRingEnd ℂ (Complex.exp (-Complex.I * (γ : ℂ))) =
        Complex.exp (Complex.I * (γ : ℂ)) := by
      rw [← Complex.exp_conj]; simp
    have htmp : ⟪plusState n, diagPhaseUnitary (-γ) (targetIndicator zeroBitstring)
        (qaoaMixerHamiltonian (qaoaMixerUnitary (-β) (ket zeroBitstring)))⟫_ℂ =
        starRingEnd ℂ ⟪ket zeroBitstring, qaoaMixerUnitary β (qaoaMixerHamiltonian
          (diagPhaseUnitary γ (targetIndicator zeroBitstring) (plusState n)))⟫_ℂ := by
      rw [inner_conj_symm]
      conv_rhs =>
        rw [← inner_qaoaMixerUnitary (-β), qaoaMixerUnitary_neg_apply,
          isSymmetric_qaoaMixerHamiltonian _ _,
          ← inner_diagPhaseUnitary (-γ) (targetIndicator zeroBitstring),
          diagPhaseUnitary_neg_apply]
    rw [htmp, hLHS_id]
    simp only [map_add, map_mul, map_sub, map_one, map_natCast, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    rw [hconj_e]
  rw [hLHS_id, hRHS_id] at hd
  have hdiff : (Complex.exp (-Complex.I * γ) - 1) * starRingEnd ℂ (mixerCommutatorOverlap n β) *
        starRingEnd ℂ (qaoaOverlapOne t γ β) =
      (Complex.exp (Complex.I * γ) - 1) * mixerCommutatorOverlap n β * qaoaOverlapOne t γ β := by
    linear_combination hd
  have hexp_fac : Complex.exp (-Complex.I * (γ : ℂ)) - 1 =
      -Complex.exp (-Complex.I * (γ : ℂ)) * (Complex.exp (Complex.I * (γ : ℂ)) - 1) := by
    have hmul : Complex.exp (-Complex.I * (γ : ℂ)) * Complex.exp (Complex.I * (γ : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    linear_combination hmul
  rw [hexp_fac] at hdiff
  have hfactored : (Complex.exp (Complex.I * γ) - 1) *
      (-qaoaOverlapOne t γ β * mixerCommutatorOverlap n β -
        starRingEnd ℂ (qaoaOverlapOne t γ β) * starRingEnd ℂ (mixerCommutatorOverlap n β) *
          Complex.exp (-Complex.I * γ)) = 0 := by
    linear_combination hdiff
  rcases mul_eq_zero.mp hfactored with hp | heq
  · exact absurd hp hphase
  · exact sub_eq_zero.mp heq

end OperatorDerivativesAndCommutators

section TrivialSolutionsAndAlignment

variable {n : ℕ}

/-- Trivial-angle bound for $\sin(\gamma/2) = 0$: if $\sin(\gamma/2) = 0$, then
$|g_1^{(t)}(\gamma, \beta)| \le |g_1^{(t)}(0, 0)| = 2^{-n/2}$. -/
theorem norm_qaoaOverlapOne_le_zero_of_sin_half_eq_zero (t : Fin n → Bool) {γ β : ℝ}
    (hγ : Real.sin (γ / 2) = 0) :
    ‖qaoaOverlapOne t γ β‖ ≤ ‖qaoaOverlapOne t 0 0‖ := by
  have hexp_one : Complex.exp (-Complex.I * (γ : ℂ)) = 1 := by
    have hhalf : Real.cos (γ / 2) ^ 2 = 1 := by
      have hid := Real.cos_sq_add_sin_sq (γ / 2)
      rw [hγ] at hid
      linarith
    have hcos : Real.cos γ = 1 := by
      rw [show γ = 2 * (γ / 2) by ring, Real.cos_two_mul, hhalf]; ring
    have hsin : Real.sin γ = 0 := by
      rw [show γ = 2 * (γ / 2) by ring, Real.sin_two_mul, hγ]; ring
    rw [complex_exp_neg_I_mul_real, hcos, hsin]
    simp
  have hg := qaoaOverlapOne_eq_explicit_div t γ β
  rw [hexp_one, one_mul, add_sub_cancel] at hg
  have hnum : ‖Complex.exp (-Complex.I * (n : ℕ) * (β : ℂ))‖ = 1 := by
    rw [show -Complex.I * (n : ℕ) * (β : ℂ) = ((-(n * β) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [hg, norm_div, qaoaOverlapOne_zero, norm_inv, hnum, one_div]

/-- Trivial-angle bound for $\cos\beta = 0$: for $n \ge 1$, if $\cos\beta = 0$, then
$|g_1^{(t)}(\gamma, \beta)| \le |g_1^{(t)}(0, 0)| = 2^{-n/2}$. -/
theorem norm_qaoaOverlapOne_le_zero_of_cos_eq_zero (hn : 1 ≤ n) (t : Fin n → Bool) {γ β : ℝ}
    (hβ : Real.cos β = 0) :
    ‖qaoaOverlapOne t γ β‖ ≤ ‖qaoaOverlapOne t 0 0‖ := by
  have hcos_c : (Complex.cos (β : ℂ)) ^ n = 0 := by
    rw [← Complex.ofReal_cos, hβ, Complex.ofReal_zero, zero_pow (by omega)]
  have hg := qaoaOverlapOne_eq_explicit_div t γ β
  rw [hcos_c, mul_zero, zero_add, sub_zero] at hg
  have hnum : ‖Complex.exp (-Complex.I * (n : ℕ) * (β : ℂ))‖ = 1 := by
    rw [show -Complex.I * (n : ℕ) * (β : ℂ) = ((-(n * β) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [hg, norm_div, qaoaOverlapOne_zero, norm_inv, hnum, one_div]

/-- Zero-overlap bound: if $g_1^{(t)}(\gamma, \beta) = 0$, then
$|g_1^{(t)}(\gamma, \beta)| \le |g_1^{(t)}(0, 0)|$. -/
theorem norm_qaoaOverlapOne_le_zero_of_eq_zero (t : Fin n → Bool) {γ β : ℝ}
    (hg : qaoaOverlapOne t γ β = 0) :
    ‖qaoaOverlapOne t γ β‖ ≤ ‖qaoaOverlapOne t 0 0‖ := by
  rw [hg, norm_zero]
  exact norm_nonneg _

/-- Strict non-triviality witness: for every $n \ge 1$, the point $\beta_* = \pi/(n+2)$,
$\gamma_* = \pi - 2\beta_*$ lies in $(0, \pi) \times (0, \pi/2)$ and strictly beats
$|g_1(0, 0)| = 2^{-n/2}$. -/
theorem exists_strictly_better_than_zero (hn : 1 ≤ n) (t : Fin n → Bool) :
    let β₀ : ℝ := Real.pi / ((n : ℝ) + 2)
    let γ₀ : ℝ := Real.pi - 2 * β₀
    γ₀ ∈ Set.Ioo 0 Real.pi ∧ β₀ ∈ Set.Ioo 0 (Real.pi / 2) ∧
      ‖qaoaOverlapOne t 0 0‖ < ‖qaoaOverlapOne t γ₀ β₀‖ := by
  intro β₀ γ₀
  have hnpos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hβ_pos : 0 < β₀ := by dsimp [β₀]; positivity
  have hβ_lt : β₀ < Real.pi / 2 := by
    dsimp [β₀]
    exact div_lt_div_of_pos_left Real.pi_pos zero_lt_two (by linarith)
  have hγ_pos : 0 < γ₀ := by dsimp [γ₀]; linarith
  have hγ_lt : γ₀ < Real.pi := by dsimp [γ₀]; linarith
  have hcos_pos : 0 < Real.cos β₀ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hβ_lt⟩
  have hcos_np1 : Real.cos (((n + 1 : ℕ) : ℝ) * β₀) = -Real.cos β₀ := by
    have harg : ((n + 1 : ℕ) : ℝ) * β₀ = Real.pi - β₀ := by
      dsimp [β₀]
      have hden : (n : ℝ) + 2 ≠ 0 := by linarith
      field_simp
      push_cast
      ring
    rw [harg, Real.cos_pi_sub]
  have hsq_gt : 1 < ‖qaoaOverlapOne t γ₀ β₀‖ ^ 2 * (2 ^ n : ℝ) := by
    dsimp [γ₀]
    rw [normSq_qaoaOverlapOne_linear_mul_two_pow]
    have hsimp : ((n : ℝ) + 1) * β₀ = ((n + 1 : ℕ) : ℝ) * β₀ := by push_cast; ring
    rw [hsimp, hcos_np1, sub_neg_eq_add]
    have hpow_pos : 0 < Real.cos β₀ ^ (n + 1) := pow_pos hcos_pos _
    nlinarith
  have hzero_sq : ‖qaoaOverlapOne t 0 0‖ ^ 2 * (2 ^ n : ℝ) = 1 := by
    rw [qaoaOverlapOne_zero, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs]
    have hsqrt_sq : Real.sqrt (2 ^ n : ℝ) ^ 2 = (2 ^ n : ℝ) := Real.sq_sqrt (by positivity)
    norm_cast at hsqrt_sq ⊢
    rw [hsqrt_sq]
    exact inv_mul_cancel₀ (by positivity)
  have hnorm_sq_lt : ‖qaoaOverlapOne t 0 0‖ ^ 2 < ‖qaoaOverlapOne t γ₀ β₀‖ ^ 2 := by
    have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    nlinarith
  have hnorm_lt : ‖qaoaOverlapOne t 0 0‖ < ‖qaoaOverlapOne t γ₀ β₀‖ := by
    nlinarith [norm_nonneg (qaoaOverlapOne t 0 0), norm_nonneg (qaoaOverlapOne t γ₀ β₀)]
  exact ⟨⟨hγ_pos, hγ_lt⟩, ⟨hβ_pos, hβ_lt⟩, hnorm_lt⟩

/-- Complex phase-alignment upper bound: $|A e^{-i\gamma} + B| \le |A| + |B|$ for all
$A, B \in \mathbb{C}$ and $\gamma \in \mathbb{R}$. -/
theorem norm_add_exp_neg_I_le (A B : ℂ) (γ : ℝ) :
    ‖A * Complex.exp (-Complex.I * γ) + B‖ ≤ ‖A‖ + ‖B‖ := by
  have hexp : ‖Complex.exp (-Complex.I * (γ : ℂ))‖ = 1 := by
    rw [show -Complex.I * (γ : ℂ) = ((-γ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  calc ‖A * Complex.exp (-Complex.I * γ) + B‖
      ≤ ‖A * Complex.exp (-Complex.I * γ)‖ + ‖B‖ := norm_add_le _ _
    _ = ‖A‖ + ‖B‖ := by rw [norm_mul, hexp, mul_one]

/-- Complex phase-alignment attainment: for any $A, B \in \mathbb{C}$, there exists
$\gamma \in [0, 2\pi)$ such that $|A e^{-i\gamma} + B| = |A| + |B|$. -/
theorem exists_gamma_norm_add_exp_neg_I_eq (A B : ℂ) :
    ∃ γ ∈ Set.Ico 0 (2 * Real.pi),
      ‖A * Complex.exp (-Complex.I * γ) + B‖ = ‖A‖ + ‖B‖ := by
  by_cases hA : A = 0
  · subst hA
    exact ⟨0, ⟨le_rfl, by positivity⟩, by simp⟩
  by_cases hB : B = 0
  · subst hB
    exact ⟨0, ⟨le_rfl, by positivity⟩, by simp⟩
  let θ : ℝ := A.arg - B.arg
  let k : ℤ := ⌊θ / (2 * Real.pi)⌋
  let γ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hγ_mem : γ ∈ Set.Ico 0 (2 * Real.pi) := by
    refine ⟨?_, ?_⟩
    · have hle := Int.floor_le (θ / (2 * Real.pi))
      nlinarith [mul_le_mul_of_nonneg_right hle h2pi.le, div_mul_cancel₀ θ h2pi.ne']
    · have hlt := Int.lt_floor_add_one (θ / (2 * Real.pi))
      nlinarith [mul_lt_mul_of_pos_right hlt h2pi, div_mul_cancel₀ θ h2pi.ne']
  refine ⟨γ, hγ_mem, ?_⟩
  have hA_eq : A = (‖A‖ : ℂ) * Complex.exp ((A.arg : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I A).symm
  have hB_eq : B = (‖B‖ : ℂ) * Complex.exp ((B.arg : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I B).symm
  have hphase : Complex.exp ((A.arg : ℂ) * Complex.I) * Complex.exp (-Complex.I * (γ : ℂ)) =
      Complex.exp ((B.arg : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    have hdiff : (A.arg : ℂ) * Complex.I + -Complex.I * (γ : ℂ) =
        (B.arg : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp [γ, θ]; push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  calc ‖A * Complex.exp (-Complex.I * γ) + B‖
      = ‖((‖A‖ : ℂ) * Complex.exp ((A.arg : ℂ) * Complex.I)) *
            Complex.exp (-Complex.I * γ) +
          (‖B‖ : ℂ) * Complex.exp ((B.arg : ℂ) * Complex.I)‖ := by
          conv_lhs => rw [hA_eq, hB_eq]
    _ = ‖((‖A‖ + ‖B‖ : ℝ) : ℂ) * Complex.exp ((B.arg : ℂ) * Complex.I)‖ := by
          congr 1; rw [mul_assoc, hphase]; push_cast; ring
    _ = ‖((‖A‖ + ‖B‖ : ℝ) : ℂ)‖ * ‖Complex.exp ((B.arg : ℂ) * Complex.I)‖ := norm_mul _ _
    _ = ‖A‖ + ‖B‖ := by
          rw [Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (add_nonneg (norm_nonneg A) (norm_nonneg B))]

end TrivialSolutionsAndAlignment

section LinearRelation

variable {n : ℕ}

private lemma re_complex_exp_I (θ : ℝ) :
    (Complex.exp (Complex.I * (θ : ℂ))).re = Real.cos θ := by
  rw [complex_exp_I_mul_real, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, zero_mul, mul_zero, sub_zero, add_zero]

private lemma im_complex_exp_I (θ : ℝ) :
    (Complex.exp (Complex.I * (θ : ℂ))).im = Real.sin θ := by
  rw [complex_exp_I_mul_real]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma unrestricted_opt_exp_eq_neg_one (hn : 1 ≤ n) {t : Fin n → Bool} {γ β : ℝ}
    (hopt : IsUnrestrictedOptOne t γ β) :
    Complex.exp (Complex.I * ((γ + 2 * β : ℝ) : ℂ)) = -1 := by
  have hopt' : ∀ γ' β' : ℝ, ‖qaoaOverlapOne t γ' β'‖ ≤ ‖qaoaOverlapOne t γ β‖ :=
    (isUnrestrictedOptOne_iff t γ β).mp hopt
  have hgt : ‖qaoaOverlapOne t 0 0‖ < ‖qaoaOverlapOne t γ β‖ := by
    obtain ⟨_, _, hbet⟩ := exists_strictly_better_than_zero hn t
    exact lt_of_lt_of_le hbet (hopt' _ _)
  have hsin_ne : Real.sin (γ / 2) ≠ 0 := by
    intro h0
    exact absurd (norm_qaoaOverlapOne_le_zero_of_sin_half_eq_zero t h0) (not_le_of_gt hgt)
  have hcos_ne : Real.cos β ≠ 0 := by
    intro h0
    exact absurd (norm_qaoaOverlapOne_le_zero_of_cos_eq_zero hn t h0) (not_le_of_gt hgt)
  have hg_ne : qaoaOverlapOne t γ β ≠ 0 := by
    intro h0
    exact absurd (norm_qaoaOverlapOne_le_zero_of_eq_zero t h0) (not_le_of_gt hgt)
  have hexp_ne : Complex.exp (Complex.I * γ) - 1 ≠ 0 := by
    intro h0
    have hexp1 : Complex.exp (Complex.I * (γ : ℂ)) = 1 := sub_eq_zero.mp h0
    have hre : Real.cos γ = 1 := by
      have h1 := congrArg Complex.re hexp1
      rwa [re_complex_exp_I, Complex.one_re] at h1
    have hsq : Real.sin (γ / 2) ^ 2 = 0 := by
      have hc : Real.cos γ = Real.cos (γ / 2) ^ 2 - Real.sin (γ / 2) ^ 2 := by
        rw [← Real.cos_two_mul']; ring_nf
      linarith [Real.cos_sq_add_sin_sq (γ / 2)]
    exact hsin_ne (sq_eq_zero_iff.mp hsq)
  have hd_gamma : deriv (fun γ' ↦ ‖qaoaOverlapOne t γ' β‖ ^ 2) γ = 0 := by
    have hmax : IsLocalMax (fun γ' ↦ ‖qaoaOverlapOne t γ' β‖ ^ 2) γ := by
      refine IsMaxOn.isLocalMax ?_ Filter.univ_mem
      intro γ' _
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hopt' γ' β)
    exact hmax.deriv_eq_zero
  have hd_beta : deriv (fun β' ↦ ‖qaoaOverlapOne t γ β'‖ ^ 2) β = 0 := by
    have hmax : IsLocalMax (fun β' ↦ ‖qaoaOverlapOne t γ β'‖ ^ 2) β := by
      refine IsMaxOn.isLocalMax ?_ Filter.univ_mem
      intro β' _
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hopt' γ β')
    exact hmax.deriv_eq_zero
  have hgg := qaoaOverlapOne_g_gamma_of_deriv_eq_zero t hd_gamma (pow_ne_zero n hcos_ne)
  have hAg := qaoaOverlapOne_A_gamma_of_deriv_eq_zero t hd_beta hexp_ne
  have hA_conj : -Complex.exp (-Complex.I * γ) * mixerCommutatorOverlap n β =
      starRingEnd ℂ (mixerCommutatorOverlap n β) := by
    have hstep : qaoaOverlapOne t γ β *
        (-Complex.exp (-Complex.I * γ) * mixerCommutatorOverlap n β -
          starRingEnd ℂ (mixerCommutatorOverlap n β)) = 0 := by
      have heq1 : starRingEnd ℂ (qaoaOverlapOne t γ β) * Complex.exp (-Complex.I * γ) =
          qaoaOverlapOne t γ β * Complex.exp (Complex.I * γ) := hgg.symm
      have hexp_inv :
          Complex.exp (-Complex.I * (γ : ℂ)) * Complex.exp (Complex.I * (γ : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      calc qaoaOverlapOne t γ β *
            (-Complex.exp (-Complex.I * γ) * mixerCommutatorOverlap n β -
              starRingEnd ℂ (mixerCommutatorOverlap n β))
          = Complex.exp (-Complex.I * γ) *
              (-qaoaOverlapOne t γ β * mixerCommutatorOverlap n β) -
              (qaoaOverlapOne t γ β * Complex.exp (Complex.I * γ)) *
                starRingEnd ℂ (mixerCommutatorOverlap n β) * Complex.exp (-Complex.I * γ) := by
              linear_combination qaoaOverlapOne t γ β *
                starRingEnd ℂ (mixerCommutatorOverlap n β) * hexp_inv
        _ = Complex.exp (-Complex.I * γ) *
              (starRingEnd ℂ (qaoaOverlapOne t γ β) *
                starRingEnd ℂ (mixerCommutatorOverlap n β) * Complex.exp (-Complex.I * γ)) -
              (starRingEnd ℂ (qaoaOverlapOne t γ β) * Complex.exp (-Complex.I * γ)) *
                starRingEnd ℂ (mixerCommutatorOverlap n β) * Complex.exp (-Complex.I * γ) := by
              rw [hAg, heq1]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hstep with hg0 | hsub
    · exact absurd hg0 hg_ne
    · exact sub_eq_zero.mp hsub
  have hA_mul := congrArg (· * (Real.sqrt (2 ^ n) : ℂ)) hA_conj
  have hsqrt_conj : starRingEnd ℂ (Real.sqrt (2 ^ n) : ℂ) = (Real.sqrt (2 ^ n) : ℂ) := by
    simp
  have hA_val := mixerCommutatorOverlap_mul_sqrt hn β
  have hA_star : starRingEnd ℂ (mixerCommutatorOverlap n β) * (Real.sqrt (2 ^ n) : ℂ) =
      -(n : ℂ) * (Complex.cos β) ^ (n - 1) * Complex.exp (Complex.I * β) := by
    calc starRingEnd ℂ (mixerCommutatorOverlap n β) * (Real.sqrt (2 ^ n) : ℂ)
        = starRingEnd ℂ (mixerCommutatorOverlap n β * (Real.sqrt (2 ^ n) : ℂ)) := by
          rw [map_mul, hsqrt_conj]
      _ = starRingEnd ℂ (-(n : ℂ) * (Complex.cos β) ^ (n - 1) *
            Complex.exp (-Complex.I * β)) := by rw [hA_val]
      _ = -(n : ℂ) * (Complex.cos β) ^ (n - 1) * Complex.exp (Complex.I * β) := by
          have hc : starRingEnd ℂ (Complex.cos (β : ℂ)) = Complex.cos (β : ℂ) := by
            rw [← Complex.ofReal_cos, Complex.conj_ofReal]
          have he : starRingEnd ℂ (Complex.exp (-Complex.I * (β : ℂ))) =
              Complex.exp (Complex.I * (β : ℂ)) := by
            rw [← Complex.exp_conj]; simp
          simp only [map_mul, map_neg, map_natCast, map_pow, hc, he]
  rw [mul_assoc, hA_val, hA_star] at hA_mul
  have hr_ne : (-(n : ℂ) * (Complex.cos (β : ℂ)) ^ (n - 1)) ≠ 0 := by
    refine mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))) ?_
    refine pow_ne_zero _ ?_
    rw [← Complex.ofReal_cos]
    exact Complex.ofReal_ne_zero.mpr hcos_ne
  have hfac : (-(n : ℂ) * (Complex.cos (β : ℂ)) ^ (n - 1)) *
      (-Complex.exp (-Complex.I * γ) * Complex.exp (-Complex.I * β) -
        Complex.exp (Complex.I * β)) = 0 := by
    linear_combination hA_mul
  rcases mul_eq_zero.mp hfac with hr0 | hexp_eq
  · exact absurd hr0 hr_ne
  · have heq : -Complex.exp (-Complex.I * (γ : ℂ)) * Complex.exp (-Complex.I * (β : ℂ)) =
        Complex.exp (Complex.I * (β : ℂ)) := sub_eq_zero.mp hexp_eq
    have hmul := congrArg (· * (-Complex.exp (Complex.I * ((γ + β : ℝ) : ℂ)))) heq
    calc Complex.exp (Complex.I * ((γ + 2 * β : ℝ) : ℂ))
        = Complex.exp (Complex.I * (β : ℂ)) * Complex.exp (Complex.I * ((γ + β : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
      _ = -(Complex.exp (Complex.I * (β : ℂ)) *
            (-Complex.exp (Complex.I * ((γ + β : ℝ) : ℂ)))) := by ring
      _ = -((-Complex.exp (-Complex.I * (γ : ℂ)) * Complex.exp (-Complex.I * (β : ℂ))) *
            (-Complex.exp (Complex.I * ((γ + β : ℝ) : ℂ)))) := by rw [← hmul]
      _ = -(Complex.exp (-Complex.I * (γ : ℂ)) * Complex.exp (-Complex.I * (β : ℂ)) *
            Complex.exp (Complex.I * ((γ + β : ℝ) : ℂ))) := by ring
      _ = -1 := by
          have h1 : Complex.exp (-Complex.I * (γ : ℂ)) * Complex.exp (-Complex.I * (β : ℂ)) *
              Complex.exp (Complex.I * ((γ + β : ℝ) : ℂ)) = 1 := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            have h0 : -Complex.I * (γ : ℂ) + -Complex.I * (β : ℂ) +
                Complex.I * ((γ + β : ℝ) : ℂ) = 0 := by push_cast; ring
            rw [h0, Complex.exp_zero]
          rw [h1]

private lemma exists_int_two_pi_of_exp_eq_neg_one {θ : ℝ}
    (h : Complex.exp (Complex.I * (θ : ℂ)) = -1) :
    ∃ k : ℤ, θ = Real.pi + 2 * (k : ℝ) * Real.pi := by
  have h1 : Complex.exp (Complex.I * ((θ - Real.pi : ℝ) : ℂ)) = 1 := by
    rw [show Complex.I * ((θ - Real.pi : ℝ) : ℂ) =
        Complex.I * (θ : ℂ) + (-(Real.pi * Complex.I)) by push_cast; ring,
      Complex.exp_add, h, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
  refine ⟨k, ?_⟩
  rw [Complex.ofReal_sub] at hk
  have hk_eq : ((θ - Real.pi : ℝ) : ℂ) * Complex.I =
      ((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination hk
  have hmul : ((θ - Real.pi : ℝ) : ℂ) = ((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) :=
    mul_right_cancel₀ Complex.I_ne_zero hk_eq
  have hreal : θ - Real.pi = 2 * (k : ℝ) * Real.pi := Complex.ofReal_injective hmul
  linarith

/-- Single-layer linear parameter relation on $[0, \pi) \times [0, \pi)$: for any $n \ge 1$, every
single-layer optimal parameter pair $(\gamma, \beta) \in [0, \pi) \times [0, \pi)$ satisfies
$\gamma = \pi - 2\beta$. -/
theorem linear_relation (hn : 1 ≤ n) {t : Fin n → Bool} {γ β : ℝ}
    (hopt : IsRestrictedOptOne t γ β) :
    γ = Real.pi - 2 * β := by
  have hunr := isUnrestrictedOptOne_of_isRestrictedOptOne hopt
  obtain ⟨k, hk⟩ := exists_int_two_pi_of_exp_eq_neg_one (unrestricted_opt_exp_eq_neg_one hn hunr)
  rw [isRestrictedOptOne_iff] at hopt
  have hγ := hopt.1
  have hβ := hopt.2.1
  have hk_lt : (k : ℝ) < (1 : ℤ) := by norm_num; nlinarith [Real.pi_pos, hγ.2, hβ.2]
  have hk_gt : (-1 : ℤ) < (k : ℝ) := by norm_num; nlinarith [Real.pi_pos, hγ.1, hβ.1]
  have hk_int_lt : k < 1 := Int.cast_lt.mp hk_lt
  have hk_int_gt : -1 < k := Int.cast_lt.mp hk_gt
  have hk0 : k = 0 := by omega
  subst hk0
  simp only [Int.cast_zero] at hk
  linarith

/-- Single-layer linear parameter relation on the full fundamental domain
$[0, 2\pi) \times [0, \pi)$: for $n \ge 1$, any global optimizer satisfies
$\gamma = \pi - 2\beta$ or $\gamma = 3\pi - 2\beta$. -/
theorem linear_relation_global (hn : 1 ≤ n) {t : Fin n → Bool} {γ β : ℝ}
    (hopt : IsGlobalOptOne t γ β) :
    γ = Real.pi - 2 * β ∨ γ = 3 * Real.pi - 2 * β := by
  rw [isGlobalOptOne_iff] at hopt
  have hunr := (isGlobalOptOne_iff_isUnrestrictedOptOne hopt.1 hopt.2.1).mp
    ((isGlobalOptOne_iff t γ β).mpr hopt)
  obtain ⟨k, hk⟩ := exists_int_two_pi_of_exp_eq_neg_one (unrestricted_opt_exp_eq_neg_one hn hunr)
  have hγ := hopt.1
  have hβ := hopt.2.1
  have hk_lt : (k : ℝ) < (2 : ℤ) := by norm_num; nlinarith [Real.pi_pos, hγ.2, hβ.2]
  have hk_gt : (-1 : ℤ) < (k : ℝ) := by norm_num; nlinarith [Real.pi_pos, hγ.1, hβ.1]
  have hk_int_lt : k < 2 := Int.cast_lt.mp hk_lt
  have hk_int_gt : -1 < k := Int.cast_lt.mp hk_gt
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl
  · left; simp only [Int.cast_zero] at hk; linarith
  · right; simp only [Int.cast_one] at hk; linarith

/-- Single-layer linear parameter relation on unrestricted $\mathbb{R}^2$: for $n \ge 1$, any
unrestricted single-layer optimizer satisfies $e^{i(\gamma + 2\beta)} = -1$, equivalently
$\gamma = \pi - 2\beta + 2k\pi$ for some $k \in \mathbb{Z}$. -/
theorem linear_relation_unrestricted (hn : 1 ≤ n) {t : Fin n → Bool} {γ β : ℝ}
    (hopt : IsUnrestrictedOptOne t γ β) :
    Complex.exp (Complex.I * ((γ + 2 * β : ℝ) : ℂ)) = -1 ∧
      ∃ k : ℤ, γ = Real.pi - 2 * β + 2 * (k : ℝ) * Real.pi := by
  have hexp := unrestricted_opt_exp_eq_neg_one hn hopt
  obtain ⟨k, hk⟩ := exists_int_two_pi_of_exp_eq_neg_one hexp
  exact ⟨hexp, k, by linarith⟩

/-- For $n \ge 1$, every restricted maximizer $(\gamma, \beta)$ lies strictly in the interior
$(0, \pi) \times (0, \pi/2)$. -/
theorem isRestrictedOptOne_mem_Ioo (hn : 1 ≤ n) {t : Fin n → Bool} {γ β : ℝ}
    (hopt : IsRestrictedOptOne t γ β) :
    γ ∈ Set.Ioo 0 Real.pi ∧ β ∈ Set.Ioo 0 (Real.pi / 2) := by
  have hlin := linear_relation hn hopt
  have hgt : ‖qaoaOverlapOne t 0 0‖ < ‖qaoaOverlapOne t γ β‖ := by
    obtain ⟨_, _, hbet⟩ := exists_strictly_better_than_zero hn t
    exact lt_of_lt_of_le hbet
      ((isUnrestrictedOptOne_iff t γ β).mp (isUnrestrictedOptOne_of_isRestrictedOptOne hopt) _ _)
  have hsin_ne : Real.sin (γ / 2) ≠ 0 := by
    intro h0
    exact absurd (norm_qaoaOverlapOne_le_zero_of_sin_half_eq_zero t h0) (not_le_of_gt hgt)
  have hcos_ne : Real.cos β ≠ 0 := by
    intro h0
    exact absurd (norm_qaoaOverlapOne_le_zero_of_cos_eq_zero hn t h0) (not_le_of_gt hgt)
  rw [isRestrictedOptOne_iff] at hopt
  have hγ_pos : 0 < γ := by
    refine lt_of_le_of_ne hopt.1.1 fun h0 ↦ hsin_ne ?_
    simp [← h0]
  have hβ_pos : 0 < β := by
    refine lt_of_le_of_ne hopt.2.1.1 fun h0 ↦ ?_
    have : γ = Real.pi := by linarith [hlin, h0]
    exact absurd this hopt.1.2.ne
  have hβ_le : β ≤ Real.pi / 2 := by linarith [hlin, hopt.1.1]
  have hβ_lt : β < Real.pi / 2 := by
    refine lt_of_le_of_ne hβ_le fun hpi2 ↦ hcos_ne ?_
    rw [hpi2, Real.cos_pi_div_two]
  exact ⟨⟨hγ_pos, hopt.1.2⟩, ⟨hβ_pos, hβ_lt⟩⟩

/-- Every $n$-qubit target admits a restricted single-layer QAOA optimizer in
$[0, \pi) \times [0, \pi)$. -/
theorem exists_isRestrictedOptOne (t : Fin n → Bool) :
    ∃ γ β : ℝ, IsRestrictedOptOne t γ β := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨0, 0, (isRestrictedOptOne_iff t 0 0).mpr ?_⟩
    refine ⟨⟨le_rfl, Real.pi_pos⟩, ⟨le_rfl, Real.pi_pos⟩, fun γ' _ β' _ ↦ ?_⟩
    have hnorm1 : ‖qaoaOverlapOne t 0 0‖ = 1 := by
      simp [qaoaOverlapOne_zero]
    rw [hnorm1, qaoaOverlapOne_def]
    exact norm_qaoaOverlap_le_one t ![γ'] ![β']
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    let K : Set (ℝ × ℝ) := Set.Icc 0 Real.pi ×ˢ Set.Icc 0 Real.pi
    have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hK_ne : K.Nonempty := ⟨(0, 0), ⟨le_rfl, Real.pi_pos.le⟩, ⟨le_rfl, Real.pi_pos.le⟩⟩
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ ‖qaoaOverlapOne t p.1 p.2‖) K :=
      (continuous_norm.comp (continuous_qaoaOverlapOne t)).continuousOn
    obtain ⟨⟨γ₀, β₀⟩, hmem, hmax⟩ := hK_compact.exists_isMaxOn hK_ne hcont
    have hunr' : ∀ γ' β' : ℝ, ‖qaoaOverlapOne t γ' β'‖ ≤ ‖qaoaOverlapOne t γ₀ β₀‖ := by
      intro γ' β'
      obtain ⟨γ₁, hγ₁, β₁, hβ₁, heq⟩ := exists_reduced_pair_of_real t γ' β'
      rw [heq]
      exact hmax (a := (γ₁, β₁)) ⟨hγ₁, ⟨hβ₁.1, hβ₁.2.le⟩⟩
    have hunr : IsUnrestrictedOptOne t γ₀ β₀ := (isUnrestrictedOptOne_iff t γ₀ β₀).mpr hunr'
    have hgt : ‖qaoaOverlapOne t 0 0‖ < ‖qaoaOverlapOne t γ₀ β₀‖ := by
      obtain ⟨_, _, hbet⟩ := exists_strictly_better_than_zero hn t
      exact lt_of_lt_of_le hbet (hunr' _ _)
    have hsin_ne : Real.sin (γ₀ / 2) ≠ 0 := by
      intro h0
      exact absurd (norm_qaoaOverlapOne_le_zero_of_sin_half_eq_zero t h0) (not_le_of_gt hgt)
    have hcos_ne : Real.cos β₀ ≠ 0 := by
      intro h0
      exact absurd (norm_qaoaOverlapOne_le_zero_of_cos_eq_zero hn t h0) (not_le_of_gt hgt)
    have hβ_lt : β₀ < Real.pi := by
      refine lt_of_le_of_ne hmem.2.2 fun hpi ↦ ?_
      have hzero_shift : ‖qaoaOverlapOne t γ₀ β₀‖ = ‖qaoaOverlapOne t γ₀ 0‖ := by
        simpa [hpi] using norm_qaoaOverlapOne_shift_periods t γ₀ 0 0 1
      have hgt0 : ‖qaoaOverlapOne t 0 0‖ < ‖qaoaOverlapOne t γ₀ 0‖ := hzero_shift ▸ hgt
      have hexp := unrestricted_opt_exp_eq_neg_one hn hunr
      have hexp' : Complex.exp (Complex.I * ((γ₀ + 2 * Real.pi : ℝ) : ℂ)) = -1 := by
        rw [← hpi]; exact hexp
      have hγ_pi : Complex.exp (Complex.I * (γ₀ : ℂ)) = -1 := by
        rw [show Complex.I * ((γ₀ + 2 * Real.pi : ℝ) : ℂ) =
            Complex.I * (γ₀ : ℂ) + (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one] at hexp'
        exact hexp'
      have hcosγ : Real.cos γ₀ = -1 := by
        have h1 := congrArg Complex.re hγ_pi
        rwa [re_complex_exp_I, Complex.neg_re, Complex.one_re] at h1
      have hsinγ : Real.sin γ₀ = 0 := by
        have h1 := congrArg Complex.im hγ_pi
        rwa [im_complex_exp_I, Complex.neg_im, Complex.one_im, neg_zero] at h1
      have hcos0 : ‖qaoaOverlapOne t γ₀ 0‖ = ‖qaoaOverlapOne t 0 0‖ := by
        have hre : Complex.exp (-Complex.I * (γ₀ : ℂ)) = -1 := by
          rw [complex_exp_neg_I_mul_real, hcosγ, hsinγ]; simp
        have hg := qaoaOverlapOne_eq_explicit_div t γ₀ 0
        rw [hre] at hg
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.cos_zero, one_pow,
          mul_one, sub_self, add_zero] at hg
        rw [hg, norm_div, norm_neg, norm_one, qaoaOverlapOne_zero, norm_inv, one_div]
      linarith
    have hγ_lt : γ₀ < Real.pi := by
      refine lt_of_le_of_ne hmem.1.2 fun hpi ↦ ?_
      have hexp := unrestricted_opt_exp_eq_neg_one hn hunr
      have h2β : Complex.exp (Complex.I * ((2 * β₀ : ℝ) : ℂ)) = 1 := by
        have hsplit : Complex.I * ((γ₀ + 2 * β₀ : ℝ) : ℂ) =
            Real.pi * Complex.I + Complex.I * ((2 * β₀ : ℝ) : ℂ) := by
          rw [hpi]; push_cast; ring
        rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I] at hexp
        linear_combination -hexp
      have hre : Real.cos (2 * β₀) = 1 := by
        have h1 := congrArg Complex.re h2β
        rwa [re_complex_exp_I, Complex.one_re] at h1
      have hsin_sq : Real.sin β₀ ^ 2 = 0 := by
        have hc : Real.cos (2 * β₀) = Real.cos β₀ ^ 2 - Real.sin β₀ ^ 2 := Real.cos_two_mul' β₀
        linarith [Real.cos_sq_add_sin_sq β₀]
      have hsin0 : Real.sin β₀ = 0 := sq_eq_zero_iff.mp hsin_sq
      have hcos_pm : Real.cos β₀ = 1 ∨ Real.cos β₀ = -1 :=
        sq_eq_one_iff.mp (by linarith [Real.cos_sq_add_sin_sq β₀, hsin0])
      have hβ0 : β₀ = 0 := by
        refine le_antisymm (le_of_not_gt fun hpos ↦ ?_) hmem.2.1
        have hlt_pi := hβ_lt
        have hcos_lt : Real.cos β₀ < 1 := by
          have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hlt_pi.le⟩ hpos
          simpa using this
        have hcos_gt : -1 < Real.cos β₀ := by
          have := Real.strictAntiOn_cos ⟨hpos.le, hlt_pi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hlt_pi
          simpa using this
        rcases hcos_pm with h | h <;> linarith
      have hg_pi0 : ‖qaoaOverlapOne t γ₀ β₀‖ = ‖qaoaOverlapOne t 0 0‖ := by
        have hg := qaoaOverlapOne_eq_explicit_div t γ₀ β₀
        have hexp_pi : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
          rw [show -Complex.I * (Real.pi : ℂ) = -(Real.pi * Complex.I) by ring,
            Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
        rw [hpi, hβ0] at hg
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.cos_zero, one_pow,
          mul_one, sub_self, add_zero] at hg
        rw [hexp_pi] at hg
        rw [hpi, hβ0, hg, norm_div, norm_neg, norm_one, qaoaOverlapOne_zero, norm_inv, one_div]
      linarith
    exact ⟨γ₀, β₀, (isRestrictedOptOne_iff t γ₀ β₀).mpr
      ⟨⟨hmem.1.1, hγ_lt⟩, ⟨hmem.2.1, hβ_lt⟩, fun γ' _ β' _ ↦ hunr' γ' β'⟩⟩

/-- Twin global maximizer witness at $n = 1$: both $(\pi/2, \pi/4)$ (satisfying
$\gamma = \pi - 2\beta$) and $(3\pi/2, 3\pi/4)$ (satisfying $\gamma = 3\pi - 2\beta$) attain
$|g_1| = 1$ inside $[0, 2\pi) \times [0, \pi)$. -/
theorem linear_relation_n_one_twin_witness (t : Fin 1 → Bool) :
    IsGlobalOptOne t (Real.pi / 2) (Real.pi / 4) ∧
      IsGlobalOptOne t (3 * Real.pi / 2) (3 * Real.pi / 4) ∧
      (3 * Real.pi / 2 : ℝ) ≠ Real.pi - 2 * (3 * Real.pi / 4) := by
  have hopt1 : IsGlobalOptOne t (Real.pi / 2) (Real.pi / 4) := by
    rw [isGlobalOptOne_iff]
    refine ⟨⟨by positivity, by linarith [Real.pi_pos]⟩,
      ⟨by positivity, by linarith [Real.pi_pos]⟩, fun γ' _ β' _ ↦ ?_⟩
    have hg := qaoaOverlapOne_eq_explicit_div t (Real.pi / 2) (Real.pi / 4)
    have hexp_g : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
      rw [complex_exp_neg_I_mul_real, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    have hexp_b : Complex.exp (-Complex.I * (1 : ℕ) * ((Real.pi / 4 : ℝ) : ℂ)) =
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) - Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
      have harg : -Complex.I * (1 : ℕ) * ((Real.pi / 4 : ℝ) : ℂ) =
          -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) := by simp
      rw [harg, complex_exp_neg_I_mul_real, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hcos_b : Complex.cos ((Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cos, Real.cos_pi_div_four]
    rw [hexp_g, hexp_b, hcos_b, pow_one, pow_one] at hg
    have hnum : -Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) +
        ((((Real.sqrt 2 / 2 : ℝ) : ℂ) - Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) -
          ((Real.sqrt 2 / 2 : ℝ) : ℂ)) = -Complex.I * (Real.sqrt 2 : ℂ) := by
      push_cast; ring
    have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      simp only [ne_eq, Complex.ofReal_eq_zero]
      exact (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hnorm1 : ‖qaoaOverlapOne t (Real.pi / 2) (Real.pi / 4)‖ = 1 := by
      rw [hg, hnum, mul_div_cancel_right₀ _ hsqrt_ne, norm_neg, Complex.norm_I]
    rw [hnorm1, qaoaOverlapOne_def]
    exact norm_qaoaOverlap_le_one t ![γ'] ![β']
  have hopt2 : IsGlobalOptOne t (3 * Real.pi / 2) (3 * Real.pi / 4) := by
    have heq_inv : (3 * Real.pi / 2 : ℝ) = 2 * Real.pi - Real.pi / 2 := by ring
    have heq_inv_b : (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 := by ring
    rw [isGlobalOptOne_iff]
    refine ⟨⟨by positivity, by linarith [Real.pi_pos]⟩,
      ⟨by positivity, by linarith [Real.pi_pos]⟩, fun γ' hγ' β' hβ' ↦ ?_⟩
    rw [heq_inv, heq_inv_b, norm_qaoaOverlapOne_inversion]
    exact ((isGlobalOptOne_iff t _ _).mp hopt1).2.2 γ' hγ' β' hβ'
  exact ⟨hopt1, hopt2, by linarith [Real.pi_pos]⟩

/-- Boundary sharpness witness at $n = 0$: `linear_relation` requires $n \ge 1$, since for $n = 0$
every parameter pair is optimal (`|g_1| = 1`), including $(0, \pi/4)$ where
$\gamma \ne \pi - 2\beta$. -/
theorem linear_relation_n_zero_counterexample (t : Fin 0 → Bool) :
    IsRestrictedOptOne t 0 (Real.pi / 4) ∧ (0 : ℝ) ≠ Real.pi - 2 * (Real.pi / 4) := by
  refine ⟨(isRestrictedOptOne_iff t 0 (Real.pi / 4)).mpr
      ⟨⟨le_rfl, Real.pi_pos⟩, ⟨by positivity, by linarith [Real.pi_pos]⟩, fun γ' _ β' _ ↦ ?_⟩,
    by linarith [Real.pi_pos]⟩
  have hg : qaoaOverlapOne t 0 (Real.pi / 4) = 1 := by
    simpa using qaoaOverlapOne_eq_explicit_div t 0 (Real.pi / 4)
  rw [hg, norm_one, qaoaOverlapOne_def]
  exact norm_qaoaOverlap_le_one t ![γ'] ![β']

end LinearRelation

end Papers.arxiv_2109_11566
