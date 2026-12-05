module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Bagchi, Rahul Ghosh, "Dirac
   Hamiltonian in a supersymmetric framework", arXiv:2101.03922,
   https://arxiv.org/abs/2101.03922, DOI: https://doi.org/10.1063/5.0043854. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03922.SQMOperators
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Dirac Hamiltonian with Scalar and Pseudoscalar Potentials

This module formalizes Section 3 ("Dirac equation with scalar and pseudoscalar potentials") of
Bijan Bagchi and Rahul Ghosh, *Dirac Hamiltonian in a supersymmetric framework*
(`main.tex`, lines 137--217).

It defines the general one-dimensional stationary Dirac Hamiltonian $H_D$ with electrostatic,
scalar, pseudoscalar, and spatial-component potentials $V, S, W, U$, together with its cyclic
Pauli permutations $H_D^{(2)}$ and $H_D^{(3)}$, and proves the $U(1)$ gauge/phase elimination of
$U(x)$. Setting $V = U = 0$, it formalizes the reduced $2 \times 2$ matrix differential operator
$H_D$, constructs the second-degree polynomial quasi-Hamiltonian
$\mathcal{K} = H_D^2 + 2\gamma H_D + (\delta - m_0^2 c^4) I_2$, derives its four explicit matrix
elements $\mathcal{K}_{11}, \mathcal{K}_{12}, \mathcal{K}_{21}, \mathcal{K}_{22}$ for $C^2$
spinors and differentiable potentials, specializes to the perfect-square case
$\delta = \gamma^2 + m_0^2 c^4$ with $\mathcal{K}' = (H_D + \gamma I_2)^2$, establishes the
manifestly supersymmetric diagonal reduction when $S(x) = S_0$ and $\gamma = 0$, and provides a
concrete non-degenerate Gaussian spinor witness for $W(x) = x$.

## Main declarations

- `Papers.arxiv_2101_03922.dirac1DFullOp`, `Papers.arxiv_2101_03922.dirac1DCyclic2Op`,
  `Papers.arxiv_2101_03922.dirac1DCyclic3Op`: general 1D Dirac Hamiltonian $H_D$ and its cyclic
  Pauli permutations $H_D^{(2)}$ and $H_D^{(3)}$.
- `Papers.arxiv_2101_03922.dirac1DGaugePhase`,
  `Papers.arxiv_2101_03922.dirac1DGaugeTransform`,
  `Papers.arxiv_2101_03922.dirac1DFullOp_gauge_elim`: unitary phase transformation eliminating
  the $U(x)\sigma_x$ potential term.
- `Papers.arxiv_2101_03922.dirac1DOp`, `Papers.arxiv_2101_03922.dirac1DFullOp_eq_dirac1DOp`:
  reduced $2 \times 2$ Dirac operator with $V = U = 0$.
- `Papers.arxiv_2101_03922.dirac1DQuasiPolyOp`, `Papers.arxiv_2101_03922.dirac1DQuasiOp`,
  `Papers.arxiv_2101_03922.dirac1DQuasi11`, `Papers.arxiv_2101_03922.dirac1DQuasi12`,
  `Papers.arxiv_2101_03922.dirac1DQuasi21`, `Papers.arxiv_2101_03922.dirac1DQuasi22`,
  `Papers.arxiv_2101_03922.dirac1DQuasiOp_apply_zero`,
  `Papers.arxiv_2101_03922.dirac1DQuasiOp_apply_one`: quasi-Hamiltonian $\mathcal{K}$ and its
  explicit $2 \times 2$ matrix-operator components.
- `Papers.arxiv_2101_03922.dirac1DQuasiPerfectOp`,
  `Papers.arxiv_2101_03922.dirac1DQuasiOp_perfect_sq`,
  `Papers.arxiv_2101_03922.dirac1DQuasiOp_sqm_diag_zero`,
  `Papers.arxiv_2101_03922.dirac1DQuasiOp_sqm_diag_one`,
  `Papers.arxiv_2101_03922.dirac1DWitness_quasiOp_eval`: perfect-square specialization
  $\mathcal{K}' = (H_D + \gamma I_2)^2$, diagonal SQM reduction for constant $S = S_0$ and
  $\gamma = 0$, and concrete harmonic-superpotential spinor witness.

## Source correspondence

Corresponds to `main.tex` Section 3 (lines 137--217):
- Eq. (3.1) and lines 143--151: `dirac1DFullOp`, `dirac1DCyclic2Op`, `dirac1DCyclic3Op`,
  `dirac1DGaugePhase`, `dirac1DGaugeTransform`, `dirac1DFullOp_gauge_elim`.
- Eqs. (3.2)--(3.3) (lines 157--164): `dirac1DOp`, `dirac1DFullOp_eq_dirac1DOp`.
- Eqs. (3.4)--(3.10) (lines 169--192): `dirac1DQuasiPolyOp`,
  `dirac1DQuasiPolyOp_eq_shifted_sq`, `dirac1DQuasiOp`, `dirac1DQuasi11`, `dirac1DQuasi12`,
  `dirac1DQuasi21`, `dirac1DQuasi22`, `dirac1DQuasiOp_apply_zero`, `dirac1DQuasiOp_apply_one`.
- Eqs. (3.11)--(3.17) (lines 195--216): `dirac1DQuasiPerfectOp`, `dirac1DQuasiOp_perfect_sq`,
  `dirac1DQuasiPerfect11_eq`, `dirac1DQuasiPerfect12_eq`, `dirac1DQuasiPerfect21_eq`,
  `dirac1DQuasiPerfect22_eq`, `dirac1DQuasiOp_sqm_diag_zero`, `dirac1DQuasiOp_sqm_diag_one`,
  `dirac1DWitness_quasiOp_eval`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_03922

/-! ### Spinor Derivatives -/

/-- Componentwise spatial derivative $\partial \Psi(x)$ of a two-component spinor field
$\Psi : \mathbb{R} \to \mathrm{Fin}\,2 \to \mathbb{C}$. -/
noncomputable def spinorDeriv (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ) : Fin 2 → ℂ :=
  fun j => deriv (fun t => Ψ t j) x

/-- Definitional expansion of `spinorDeriv`. -/
lemma spinorDeriv_def (Ψ : ℝ → Fin 2 → ℂ) :
    spinorDeriv Ψ = fun x j => deriv (fun t => Ψ t j) x :=
  rfl

/-- Pointwise evaluation of `spinorDeriv`. -/
@[simp, grind =]
lemma spinorDeriv_apply (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ) (j : Fin 2) :
    spinorDeriv Ψ x j = deriv (fun t => Ψ t j) x :=
  rfl

/-! ### General 1D Dirac Hamiltonian, Cyclic Alternatives, and Gauge Transformation -/

/-- General one-dimensional stationary Dirac Hamiltonian:
$H_D = -i\hbar c \sigma_x \partial + V(x)I_2 + W(x)\sigma_y + (m_0 c^2 + S(x))\sigma_z +
U(x)\sigma_x$. -/
noncomputable def dirac1DFullOp (m₀ c ℏ : ℝ) (V S W U : ℝ → ℝ)
    (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ) : Fin 2 → ℂ :=
  (-Complex.I * (ℏ : ℂ) * (c : ℂ)) • Matrix.mulVec pauliXℂ (spinorDeriv Ψ x) +
    ((V x : ℂ)) • Matrix.mulVec 1 (Ψ x) +
    ((W x : ℂ)) • Matrix.mulVec pauliYℂ (Ψ x) +
    (((m₀ * c ^ 2 + S x : ℝ) : ℂ)) • Matrix.mulVec pauliZℂ (Ψ x) +
    ((U x : ℂ)) • Matrix.mulVec pauliXℂ (Ψ x)

/-- Definitional expansion of `dirac1DFullOp`. -/
lemma dirac1DFullOp_def (m₀ c ℏ : ℝ) (V S W U : ℝ → ℝ) :
    dirac1DFullOp m₀ c ℏ V S W U = fun Ψ x =>
      (-Complex.I * (ℏ : ℂ) * (c : ℂ)) • Matrix.mulVec pauliXℂ (spinorDeriv Ψ x) +
        ((V x : ℂ)) • Matrix.mulVec 1 (Ψ x) +
        ((W x : ℂ)) • Matrix.mulVec pauliYℂ (Ψ x) +
        (((m₀ * c ^ 2 + S x : ℝ) : ℂ)) • Matrix.mulVec pauliZℂ (Ψ x) +
        ((U x : ℂ)) • Matrix.mulVec pauliXℂ (Ψ x) :=
  rfl

/-- Upper spinor component ($i = 0$) of `dirac1DFullOp`. -/
@[simp, grind =]
lemma dirac1DFullOp_apply_zero (m₀ c ℏ : ℝ) (V S W U : ℝ → ℝ)
    (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    dirac1DFullOp m₀ c ℏ V S W U Ψ x 0 =
      -Complex.I * (ℏ : ℂ) * (c : ℂ) * deriv (fun t => Ψ t 1) x +
        ((V x : ℂ)) * Ψ x 0 - Complex.I * (W x : ℂ) * Ψ x 1 +
        (((m₀ * c ^ 2 + S x : ℝ) : ℂ)) * Ψ x 0 + ((U x : ℂ)) * Ψ x 1 := by
  simp only [dirac1DFullOp, Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, pauliXℂ_apply_zero_zero, pauliXℂ_apply_zero_one,
    pauliYℂ_apply_zero_zero, pauliYℂ_apply_zero_one, pauliZℂ_apply_zero_zero,
    pauliZℂ_apply_zero_one, Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true,
    Matrix.one_apply_ne, spinorDeriv_apply, smul_eq_mul]
  ring

/-- Lower spinor component ($i = 1$) of `dirac1DFullOp`. -/
@[simp, grind =]
lemma dirac1DFullOp_apply_one (m₀ c ℏ : ℝ) (V S W U : ℝ → ℝ)
    (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    dirac1DFullOp m₀ c ℏ V S W U Ψ x 1 =
      -Complex.I * (ℏ : ℂ) * (c : ℂ) * deriv (fun t => Ψ t 0) x +
        ((V x : ℂ)) * Ψ x 1 + Complex.I * (W x : ℂ) * Ψ x 0 -
        (((m₀ * c ^ 2 + S x : ℝ) : ℂ)) * Ψ x 1 + ((U x : ℂ)) * Ψ x 0 := by
  simp only [dirac1DFullOp, Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, pauliXℂ_apply_one_zero, pauliXℂ_apply_one_one,
    pauliYℂ_apply_one_zero, pauliYℂ_apply_one_one, pauliZℂ_apply_one_zero,
    pauliZℂ_apply_one_one, Matrix.one_apply_eq, ne_eq, one_ne_zero, not_false_eq_true,
    Matrix.one_apply_ne, spinorDeriv_apply, smul_eq_mul]
  ring

/-- Second cyclic alternative for the one-dimensional Dirac Hamiltonian:
$H_D^{(2)} = -i\hbar c \sigma_y \partial + V(x)I_2 + W(x)\sigma_z + (m_0 c^2 + S(x))\sigma_x$. -/
noncomputable def dirac1DCyclic2Op (m₀ c ℏ : ℝ) (V S W : ℝ → ℝ)
    (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ) : Fin 2 → ℂ :=
  (-Complex.I * (ℏ : ℂ) * (c : ℂ)) • Matrix.mulVec pauliYℂ (spinorDeriv Ψ x) +
    ((V x : ℂ)) • Matrix.mulVec 1 (Ψ x) +
    ((W x : ℂ)) • Matrix.mulVec pauliZℂ (Ψ x) +
    (((m₀ * c ^ 2 + S x : ℝ) : ℂ)) • Matrix.mulVec pauliXℂ (Ψ x)

/-- Definitional expansion of `dirac1DCyclic2Op`. -/
lemma dirac1DCyclic2Op_def (m₀ c ℏ : ℝ) (V S W : ℝ → ℝ) :
    dirac1DCyclic2Op m₀ c ℏ V S W = fun Ψ x =>
      (-Complex.I * (ℏ : ℂ) * (c : ℂ)) • Matrix.mulVec pauliYℂ (spinorDeriv Ψ x) +
        ((V x : ℂ)) • Matrix.mulVec 1 (Ψ x) +
        ((W x : ℂ)) • Matrix.mulVec pauliZℂ (Ψ x) +
        (((m₀ * c ^ 2 + S x : ℝ) : ℂ)) • Matrix.mulVec pauliXℂ (Ψ x) :=
  rfl

/-- Upper spinor component ($i = 0$) of `dirac1DCyclic2Op`. -/
@[simp, grind =]
lemma dirac1DCyclic2Op_apply_zero (m₀ c ℏ : ℝ) (V S W : ℝ → ℝ)
    (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    dirac1DCyclic2Op m₀ c ℏ V S W Ψ x 0 =
      -(ℏ : ℂ) * (c : ℂ) * deriv (fun t => Ψ t 1) x +
        (((V x + W x : ℝ) : ℂ)) * Ψ x 0 +
        (((m₀ * c ^ 2 + S x : ℝ) : ℂ)) * Ψ x 1 := by
  simp only [dirac1DCyclic2Op, Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, pauliXℂ_apply_zero_zero, pauliXℂ_apply_zero_one,
    pauliYℂ_apply_zero_zero, pauliYℂ_apply_zero_one, pauliZℂ_apply_zero_zero,
    pauliZℂ_apply_zero_one, Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true,
    Matrix.one_apply_ne, spinorDeriv_apply, smul_eq_mul]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  push_cast
  linear_combination (↑ℏ * ↑c * deriv (fun t => Ψ t 1) x) * hI

/-- Lower spinor component ($i = 1$) of `dirac1DCyclic2Op`. -/
@[simp, grind =]
lemma dirac1DCyclic2Op_apply_one (m₀ c ℏ : ℝ) (V S W : ℝ → ℝ)
    (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    dirac1DCyclic2Op m₀ c ℏ V S W Ψ x 1 =
      (ℏ : ℂ) * (c : ℂ) * deriv (fun t => Ψ t 0) x +
        (((V x - W x : ℝ) : ℂ)) * Ψ x 1 +
        (((m₀ * c ^ 2 + S x : ℝ) : ℂ)) * Ψ x 0 := by
  simp only [dirac1DCyclic2Op, Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, pauliXℂ_apply_one_zero, pauliXℂ_apply_one_one,
    pauliYℂ_apply_one_zero, pauliYℂ_apply_one_one, pauliZℂ_apply_one_zero,
    pauliZℂ_apply_one_one, Matrix.one_apply_eq, ne_eq, one_ne_zero, not_false_eq_true,
    Matrix.one_apply_ne, spinorDeriv_apply, smul_eq_mul]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  push_cast
  linear_combination -(↑ℏ * ↑c * deriv (fun t => Ψ t 0) x) * hI

/-- Third cyclic alternative for the one-dimensional Dirac Hamiltonian:
$H_D^{(3)} = -i\hbar c \sigma_z \partial + V(x)I_2 + W(x)\sigma_x + (m_0 c^2 + S(x))\sigma_y$. -/
noncomputable def dirac1DCyclic3Op (m₀ c ℏ : ℝ) (V S W : ℝ → ℝ)
    (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ) : Fin 2 → ℂ :=
  (-Complex.I * (ℏ : ℂ) * (c : ℂ)) • Matrix.mulVec pauliZℂ (spinorDeriv Ψ x) +
    ((V x : ℂ)) • Matrix.mulVec 1 (Ψ x) +
    ((W x : ℂ)) • Matrix.mulVec pauliXℂ (Ψ x) +
    (((m₀ * c ^ 2 + S x : ℝ) : ℂ)) • Matrix.mulVec pauliYℂ (Ψ x)

/-- Definitional expansion of `dirac1DCyclic3Op`. -/
lemma dirac1DCyclic3Op_def (m₀ c ℏ : ℝ) (V S W : ℝ → ℝ) :
    dirac1DCyclic3Op m₀ c ℏ V S W = fun Ψ x =>
      (-Complex.I * (ℏ : ℂ) * (c : ℂ)) • Matrix.mulVec pauliZℂ (spinorDeriv Ψ x) +
        ((V x : ℂ)) • Matrix.mulVec 1 (Ψ x) +
        ((W x : ℂ)) • Matrix.mulVec pauliXℂ (Ψ x) +
        (((m₀ * c ^ 2 + S x : ℝ) : ℂ)) • Matrix.mulVec pauliYℂ (Ψ x) :=
  rfl

/-- Upper spinor component ($i = 0$) of `dirac1DCyclic3Op`. -/
@[simp, grind =]
lemma dirac1DCyclic3Op_apply_zero (m₀ c ℏ : ℝ) (V S W : ℝ → ℝ)
    (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    dirac1DCyclic3Op m₀ c ℏ V S W Ψ x 0 =
      -Complex.I * (ℏ : ℂ) * (c : ℂ) * deriv (fun t => Ψ t 0) x +
        ((V x : ℂ)) * Ψ x 0 +
        ((W x : ℂ) - Complex.I * (((m₀ * c ^ 2 + S x : ℝ) : ℂ))) * Ψ x 1 := by
  simp only [dirac1DCyclic3Op, Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, pauliXℂ_apply_zero_zero, pauliXℂ_apply_zero_one,
    pauliYℂ_apply_zero_zero, pauliYℂ_apply_zero_one, pauliZℂ_apply_zero_zero,
    pauliZℂ_apply_zero_one, Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true,
    Matrix.one_apply_ne, spinorDeriv_apply, smul_eq_mul]
  ring

/-- Lower spinor component ($i = 1$) of `dirac1DCyclic3Op`. -/
@[simp, grind =]
lemma dirac1DCyclic3Op_apply_one (m₀ c ℏ : ℝ) (V S W : ℝ → ℝ)
    (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    dirac1DCyclic3Op m₀ c ℏ V S W Ψ x 1 =
      Complex.I * (ℏ : ℂ) * (c : ℂ) * deriv (fun t => Ψ t 1) x +
        ((V x : ℂ)) * Ψ x 1 +
        ((W x : ℂ) + Complex.I * (((m₀ * c ^ 2 + S x : ℝ) : ℂ))) * Ψ x 0 := by
  simp only [dirac1DCyclic3Op, Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, pauliXℂ_apply_one_zero, pauliXℂ_apply_one_one,
    pauliYℂ_apply_one_zero, pauliYℂ_apply_one_one, pauliZℂ_apply_one_zero,
    pauliZℂ_apply_one_one, Matrix.one_apply_eq, ne_eq, one_ne_zero, not_false_eq_true,
    Matrix.one_apply_ne, spinorDeriv_apply, smul_eq_mul]
  ring

/-- Unitary $U(1)$ gauge phase $\exp\!\left(-\frac{i}{\hbar c}\int_{x_0}^x U(t)\,dt\right)$
used to eliminate the spatial potential $U(x)\sigma_x$ from $H_D$. -/
noncomputable def dirac1DGaugePhase (c ℏ : ℝ) (U : ℝ → ℝ) (x₀ x : ℝ) : ℂ :=
  Complex.exp (-Complex.I / ((ℏ : ℂ) * (c : ℂ)) * ((∫ t in x₀..x, U t : ℝ) : ℂ))

/-- Definitional expansion of `dirac1DGaugePhase`. -/
lemma dirac1DGaugePhase_def (c ℏ : ℝ) (U : ℝ → ℝ) (x₀ : ℝ) :
    dirac1DGaugePhase c ℏ U x₀ = fun x =>
      Complex.exp (-Complex.I / ((ℏ : ℂ) * (c : ℂ)) * ((∫ t in x₀..x, U t : ℝ) : ℂ)) :=
  rfl

/-- Pointwise evaluation of `dirac1DGaugePhase`. -/
@[simp, grind =]
lemma dirac1DGaugePhase_apply (c ℏ : ℝ) (U : ℝ → ℝ) (x₀ x : ℝ) :
    dirac1DGaugePhase c ℏ U x₀ x =
      Complex.exp (-Complex.I / ((ℏ : ℂ) * (c : ℂ)) * ((∫ t in x₀..x, U t : ℝ) : ℂ)) :=
  rfl

/-- The gauge phase factor `dirac1DGaugePhase` lies on the complex unit circle. -/
lemma norm_dirac1DGaugePhase (c ℏ : ℝ) (U : ℝ → ℝ) (x₀ x : ℝ) :
    ‖dirac1DGaugePhase c ℏ U x₀ x‖ = 1 := by
  have harg : -Complex.I / ((ℏ : ℂ) * (c : ℂ)) * ((∫ t in x₀..x, U t : ℝ) : ℂ) =
      (((-(∫ t in x₀..x, U t) / (ℏ * c) : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [dirac1DGaugePhase, harg, Complex.norm_exp_ofReal_mul_I]

/-- Local $U(1)$ gauge transformation $\Psi(x) = \exp\!\left(-\frac{i}{\hbar c}\int_{x_0}^x
U(t)\,dt\right)\Phi(x)$ acting on a two-component spinor $\Phi$. -/
noncomputable def dirac1DGaugeTransform (c ℏ : ℝ) (U : ℝ → ℝ) (x₀ : ℝ)
    (Φ : ℝ → Fin 2 → ℂ) (x : ℝ) : Fin 2 → ℂ :=
  dirac1DGaugePhase c ℏ U x₀ x • Φ x

/-- Definitional expansion of `dirac1DGaugeTransform`. -/
lemma dirac1DGaugeTransform_def (c ℏ : ℝ) (U : ℝ → ℝ) (x₀ : ℝ) :
    dirac1DGaugeTransform c ℏ U x₀ = fun Φ x => dirac1DGaugePhase c ℏ U x₀ x • Φ x :=
  rfl

/-- Pointwise evaluation of `dirac1DGaugeTransform`. -/
@[simp, grind =]
lemma dirac1DGaugeTransform_apply (c ℏ : ℝ) (U : ℝ → ℝ) (x₀ : ℝ)
    (Φ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    dirac1DGaugeTransform c ℏ U x₀ Φ x = dirac1DGaugePhase c ℏ U x₀ x • Φ x :=
  rfl

private lemma hasDerivAt_dirac1DGaugePhase (c ℏ : ℝ) {U : ℝ → ℝ}
    (hU : Continuous U) (x₀ x : ℝ) :
    HasDerivAt (dirac1DGaugePhase c ℏ U x₀)
      ((-Complex.I / ((ℏ : ℂ) * (c : ℂ)) * (U x : ℂ)) * dirac1DGaugePhase c ℏ U x₀ x) x := by
  have hint : HasDerivAt (fun t => ∫ s in x₀..t, U s) (U x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hU.intervalIntegrable x₀ x) (hU.stronglyMeasurableAtFilter _ _) hU.continuousAt
  have hexpArg : HasDerivAt
      (fun t => -Complex.I / ((ℏ : ℂ) * (c : ℂ)) * ((∫ s in x₀..t, U s : ℝ) : ℂ))
      (-Complex.I / ((ℏ : ℂ) * (c : ℂ)) * (U x : ℂ)) x :=
    hint.ofReal_comp.const_mul (-Complex.I / ((ℏ : ℂ) * (c : ℂ)))
  exact hexpArg.cexp.congr_deriv (by dsimp [dirac1DGaugePhase]; ring)

private lemma deriv_dirac1DGaugeTransform_comp (c ℏ : ℝ) {U : ℝ → ℝ}
    (hU : Continuous U) (x₀ x : ℝ) {Φ : ℝ → Fin 2 → ℂ} (j : Fin 2)
    (hΦ : DifferentiableAt ℝ (fun t => Φ t j) x) :
    deriv (fun t => dirac1DGaugeTransform c ℏ U x₀ Φ t j) x =
      dirac1DGaugePhase c ℏ U x₀ x *
        ((-Complex.I / ((ℏ : ℂ) * (c : ℂ)) * (U x : ℂ)) * Φ x j +
          deriv (fun t => Φ t j) x) := by
  have hmul := (hasDerivAt_dirac1DGaugePhase c ℏ hU x₀ x).mul hΦ.hasDerivAt
  change deriv (dirac1DGaugePhase c ℏ U x₀ * fun t => Φ t j) x = _
  rw [hmul.deriv]
  ring

/-- Gauge/phase elimination of the $U(x)\sigma_x$ potential term: for $\hbar \ne 0$, $c \ne 0$,
continuous $U : \mathbb{R} \to \mathbb{R}$, and a differentiable spinor $\Phi$, setting
$\Psi(x) = \exp\!\left(-\frac{i}{\hbar c}\int_{x_0}^x U(t)\,dt\right)\Phi(x)$ transforms
$H_D[V, S, W, U]\Psi$ covariantly into
$\exp\!\left(-\frac{i}{\hbar c}\int_{x_0}^x U(t)\,dt\right) H_D[V, S, W, 0]\Phi$. -/
theorem dirac1DFullOp_gauge_elim (m₀ c ℏ : ℝ) (hc : c ≠ 0) (hℏ : ℏ ≠ 0)
    (V S W U : ℝ → ℝ) (hU : Continuous U) (x₀ x : ℝ)
    (Φ : ℝ → Fin 2 → ℂ) (hΦ : ∀ j, DifferentiableAt ℝ (fun t => Φ t j) x) (i : Fin 2) :
    dirac1DFullOp m₀ c ℏ V S W U (dirac1DGaugeTransform c ℏ U x₀ Φ) x i =
      Complex.exp (-Complex.I / ((ℏ : ℂ) * (c : ℂ)) * ((∫ t in x₀..x, U t : ℝ) : ℂ)) *
        dirac1DFullOp m₀ c ℏ V S W 0 Φ x i := by
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  fin_cases i
  · change dirac1DFullOp m₀ c ℏ V S W U (dirac1DGaugeTransform c ℏ U x₀ Φ) x 0 =
      Complex.exp (-Complex.I / ((ℏ : ℂ) * (c : ℂ)) * ((∫ t in x₀..x, U t : ℝ) : ℂ)) *
        dirac1DFullOp m₀ c ℏ V S W 0 Φ x 0
    rw [dirac1DFullOp_apply_zero, dirac1DFullOp_apply_zero,
      deriv_dirac1DGaugeTransform_comp c ℏ hU x₀ x 1 (hΦ 1)]
    simp only [dirac1DGaugeTransform, dirac1DGaugePhase, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, Complex.ofReal_zero]
    field_simp [hℏC, hcC]
    linear_combination (↑(U x) * Φ x 1) * hI
  · change dirac1DFullOp m₀ c ℏ V S W U (dirac1DGaugeTransform c ℏ U x₀ Φ) x 1 =
      Complex.exp (-Complex.I / ((ℏ : ℂ) * (c : ℂ)) * ((∫ t in x₀..x, U t : ℝ) : ℂ)) *
        dirac1DFullOp m₀ c ℏ V S W 0 Φ x 1
    rw [dirac1DFullOp_apply_one, dirac1DFullOp_apply_one,
      deriv_dirac1DGaugeTransform_comp c ℏ hU x₀ x 0 (hΦ 0)]
    simp only [dirac1DGaugeTransform, dirac1DGaugePhase, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, Complex.ofReal_zero]
    field_simp [hℏC, hcC]
    linear_combination (↑(U x) * Φ x 0) * hI

/-! ### Reduced $2 \times 2$ Dirac Operator ($V = U = 0$) -/

/-- Reduced $2 \times 2$ matrix differential Dirac operator $H_D$ with $V = 0$ and $U = 0$:
$$H_D = \begin{pmatrix} m_0 c^2 + S & -i\hbar c \partial - iW \\ -i\hbar c \partial + iW &
-m_0 c^2 - S \end{pmatrix}.$$ -/
noncomputable def dirac1DOp (m₀ c ℏ : ℝ) (S W : ℝ → ℝ)
    (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ) : Fin 2 → ℂ :=
  fun i => match i with
    | 0 => (((m₀ * c ^ 2 + S x : ℝ) : ℂ)) * Ψ x 0 -
        Complex.I * (ℏ : ℂ) * (c : ℂ) * deriv (fun t => Ψ t 1) x -
        Complex.I * (W x : ℂ) * Ψ x 1
    | 1 => -Complex.I * (ℏ : ℂ) * (c : ℂ) * deriv (fun t => Ψ t 0) x +
        Complex.I * (W x : ℂ) * Ψ x 0 -
        (((m₀ * c ^ 2 + S x : ℝ) : ℂ)) * Ψ x 1

/-- Definitional expansion of `dirac1DOp`. -/
lemma dirac1DOp_def (m₀ c ℏ : ℝ) (S W : ℝ → ℝ) :
    dirac1DOp m₀ c ℏ S W = fun Ψ x i => match i with
      | 0 => (((m₀ * c ^ 2 + S x : ℝ) : ℂ)) * Ψ x 0 -
          Complex.I * (ℏ : ℂ) * (c : ℂ) * deriv (fun t => Ψ t 1) x -
          Complex.I * (W x : ℂ) * Ψ x 1
      | 1 => -Complex.I * (ℏ : ℂ) * (c : ℂ) * deriv (fun t => Ψ t 0) x +
          Complex.I * (W x : ℂ) * Ψ x 0 -
          (((m₀ * c ^ 2 + S x : ℝ) : ℂ)) * Ψ x 1 :=
  rfl

/-- Upper spinor component ($i = 0$) of `dirac1DOp`. -/
@[simp, grind =]
lemma dirac1DOp_apply_zero (m₀ c ℏ : ℝ) (S W : ℝ → ℝ) (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    dirac1DOp m₀ c ℏ S W Ψ x 0 =
      (((m₀ * c ^ 2 + S x : ℝ) : ℂ)) * Ψ x 0 -
        Complex.I * (ℏ : ℂ) * (c : ℂ) * deriv (fun t => Ψ t 1) x -
        Complex.I * (W x : ℂ) * Ψ x 1 :=
  rfl

/-- Lower spinor component ($i = 1$) of `dirac1DOp`. -/
@[simp, grind =]
lemma dirac1DOp_apply_one (m₀ c ℏ : ℝ) (S W : ℝ → ℝ) (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    dirac1DOp m₀ c ℏ S W Ψ x 1 =
      -Complex.I * (ℏ : ℂ) * (c : ℂ) * deriv (fun t => Ψ t 0) x +
        Complex.I * (W x : ℂ) * Ψ x 0 -
        (((m₀ * c ^ 2 + S x : ℝ) : ℂ)) * Ψ x 1 :=
  rfl

/-- Setting $V = 0$ and $U = 0$ in `dirac1DFullOp` recovers `dirac1DOp`. -/
theorem dirac1DFullOp_eq_dirac1DOp (m₀ c ℏ : ℝ) (S W : ℝ → ℝ) :
    dirac1DFullOp m₀ c ℏ 0 S W 0 = dirac1DOp m₀ c ℏ S W := by
  ext Ψ x i
  fin_cases i
  · change dirac1DFullOp m₀ c ℏ 0 S W 0 Ψ x 0 = dirac1DOp m₀ c ℏ S W Ψ x 0
    simp; ring
  · change dirac1DFullOp m₀ c ℏ 0 S W 0 Ψ x 1 = dirac1DOp m₀ c ℏ S W Ψ x 1
    simp

/-- Pointwise additivity of `dirac1DOp` at $x$ for spinors differentiable at $x$. -/
lemma dirac1DOp_add (m₀ c ℏ : ℝ) (S W : ℝ → ℝ) {Ψ Φ : ℝ → Fin 2 → ℂ} {x : ℝ}
    (hΨ : ∀ j, DifferentiableAt ℝ (fun t => Ψ t j) x)
    (hΦ : ∀ j, DifferentiableAt ℝ (fun t => Φ t j) x) :
    dirac1DOp m₀ c ℏ S W (Ψ + Φ) x =
      dirac1DOp m₀ c ℏ S W Ψ x + dirac1DOp m₀ c ℏ S W Φ x := by
  ext i
  fin_cases i
  · change dirac1DOp m₀ c ℏ S W (Ψ + Φ) x 0 =
      dirac1DOp m₀ c ℏ S W Ψ x 0 + dirac1DOp m₀ c ℏ S W Φ x 0
    simp only [dirac1DOp_apply_zero, Pi.add_apply]; rw [deriv_fun_add (hΨ 1) (hΦ 1)]; ring
  · change dirac1DOp m₀ c ℏ S W (Ψ + Φ) x 1 =
      dirac1DOp m₀ c ℏ S W Ψ x 1 + dirac1DOp m₀ c ℏ S W Φ x 1
    simp only [dirac1DOp_apply_one, Pi.add_apply]; rw [deriv_fun_add (hΨ 0) (hΦ 0)]; ring

/-- Pointwise $\mathbb{C}$-homogeneity of `dirac1DOp` at $x$ for spinors differentiable at $x$. -/
lemma dirac1DOp_smul (m₀ c ℏ : ℝ) (S W : ℝ → ℝ) (α : ℂ) {Ψ : ℝ → Fin 2 → ℂ} {x : ℝ}
    (hΨ : ∀ j, DifferentiableAt ℝ (fun t => Ψ t j) x) :
    dirac1DOp m₀ c ℏ S W (α • Ψ) x = α • dirac1DOp m₀ c ℏ S W Ψ x := by
  ext i
  fin_cases i
  · change dirac1DOp m₀ c ℏ S W (α • Ψ) x 0 = (α • dirac1DOp m₀ c ℏ S W Ψ x) 0
    simp only [dirac1DOp_apply_zero, Pi.smul_apply, smul_eq_mul]
    rw [deriv_const_mul α (hΨ 1)]; ring
  · change dirac1DOp m₀ c ℏ S W (α • Ψ) x 1 = (α • dirac1DOp m₀ c ℏ S W Ψ x) 1
    simp only [dirac1DOp_apply_one, Pi.smul_apply, smul_eq_mul]
    rw [deriv_const_mul α (hΨ 0)]; ring

/-! ### Quasi-Hamiltonian $\mathcal{K}$ and Explicit $2 \times 2$ Matrix Components -/

/-- Unshifted second-degree polynomial operator $H_D^2 + 2\gamma H_D + \delta I_2$ in $H_D$. -/
noncomputable def dirac1DQuasiPolyOp (m₀ c ℏ : ℝ) (S W : ℝ → ℝ) (γ δ : ℝ)
    (Ψ : ℝ → Fin 2 → ℂ) : ℝ → Fin 2 → ℂ :=
  dirac1DOp m₀ c ℏ S W (dirac1DOp m₀ c ℏ S W Ψ) +
    (2 * (γ : ℂ)) • dirac1DOp m₀ c ℏ S W Ψ + ((δ : ℂ)) • Ψ

/-- Definitional expansion of `dirac1DQuasiPolyOp`. -/
lemma dirac1DQuasiPolyOp_def (m₀ c ℏ : ℝ) (S W : ℝ → ℝ) (γ δ : ℝ) :
    dirac1DQuasiPolyOp m₀ c ℏ S W γ δ = fun Ψ =>
      dirac1DOp m₀ c ℏ S W (dirac1DOp m₀ c ℏ S W Ψ) +
        (2 * (γ : ℂ)) • dirac1DOp m₀ c ℏ S W Ψ + ((δ : ℂ)) • Ψ :=
  rfl

/-- Pointwise evaluation of `dirac1DQuasiPolyOp`. -/
@[simp, grind =]
lemma dirac1DQuasiPolyOp_apply (m₀ c ℏ : ℝ) (S W : ℝ → ℝ) (γ δ : ℝ)
    (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    dirac1DQuasiPolyOp m₀ c ℏ S W γ δ Ψ x =
      dirac1DOp m₀ c ℏ S W (dirac1DOp m₀ c ℏ S W Ψ) x +
        (2 * (γ : ℂ)) • dirac1DOp m₀ c ℏ S W Ψ x + ((δ : ℂ)) • Ψ x :=
  rfl

/-- Completing the square on the quadratic polynomial in $H_D$: when $\gamma = a$ and
$\delta = a^2 + d$, $H_D^2 + 2\gamma H_D + \delta I_2 = (H_D + a I_2)^2 + d I_2$. -/
theorem dirac1DQuasiPolyOp_eq_shifted_sq (m₀ c ℏ : ℝ) (S W : ℝ → ℝ)
    (γ δ a d : ℝ) (hγ : γ = a) (hδ : δ = a ^ 2 + d)
    (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ)
    (hΨ : ∀ j, DifferentiableAt ℝ (fun t => Ψ t j) x)
    (hHΨ : ∀ j, DifferentiableAt ℝ (fun t => dirac1DOp m₀ c ℏ S W Ψ t j) x) :
    dirac1DQuasiPolyOp m₀ c ℏ S W γ δ Ψ x =
      (dirac1DOp m₀ c ℏ S W (dirac1DOp m₀ c ℏ S W Ψ + (a : ℂ) • Ψ) +
        (a : ℂ) • (dirac1DOp m₀ c ℏ S W Ψ + (a : ℂ) • Ψ) + (d : ℂ) • Ψ) x := by
  subst hγ hδ
  have hsmul : ∀ j, DifferentiableAt ℝ (fun t => ((γ : ℂ) • Ψ) t j) x :=
    fun j => (hΨ j).const_mul (γ : ℂ)
  simp only [dirac1DQuasiPolyOp, Pi.add_apply, Pi.smul_apply]
  rw [dirac1DOp_add m₀ c ℏ S W hHΨ hsmul, dirac1DOp_smul m₀ c ℏ S W (γ : ℂ) hΨ]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_pow]
  ring

/-- Mass-shifted quasi-Hamiltonian
$\mathcal{K} = H_D^2 + 2\gamma H_D + (\delta - m_0^2 c^4) I_2$. -/
noncomputable def dirac1DQuasiOp (m₀ c ℏ : ℝ) (S W : ℝ → ℝ) (γ δ : ℝ)
    (Ψ : ℝ → Fin 2 → ℂ) : ℝ → Fin 2 → ℂ :=
  dirac1DOp m₀ c ℏ S W (dirac1DOp m₀ c ℏ S W Ψ) +
    (2 * (γ : ℂ)) • dirac1DOp m₀ c ℏ S W Ψ +
    (((δ - m₀ ^ 2 * c ^ 4 : ℝ) : ℂ)) • Ψ

/-- Definitional expansion of `dirac1DQuasiOp`. -/
lemma dirac1DQuasiOp_def (m₀ c ℏ : ℝ) (S W : ℝ → ℝ) (γ δ : ℝ) :
    dirac1DQuasiOp m₀ c ℏ S W γ δ = fun Ψ =>
      dirac1DOp m₀ c ℏ S W (dirac1DOp m₀ c ℏ S W Ψ) +
        (2 * (γ : ℂ)) • dirac1DOp m₀ c ℏ S W Ψ +
        (((δ - m₀ ^ 2 * c ^ 4 : ℝ) : ℂ)) • Ψ :=
  rfl

/-- Pointwise evaluation of `dirac1DQuasiOp`. -/
@[simp, grind =]
lemma dirac1DQuasiOp_apply (m₀ c ℏ : ℝ) (S W : ℝ → ℝ) (γ δ : ℝ)
    (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    dirac1DQuasiOp m₀ c ℏ S W γ δ Ψ x =
      dirac1DOp m₀ c ℏ S W (dirac1DOp m₀ c ℏ S W Ψ) x +
        (2 * (γ : ℂ)) • dirac1DOp m₀ c ℏ S W Ψ x +
        (((δ - m₀ ^ 2 * c ^ 4 : ℝ) : ℂ)) • Ψ x :=
  rfl

/-- Diagonal $(1, 1)$ matrix differential operator entry $\mathcal{K}_{11}$. -/
noncomputable def dirac1DQuasi11 (m₀ c ℏ : ℝ) (S W : ℝ → ℝ) (γ δ : ℝ)
    (ψ₁ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((ℏ : ℂ) ^ 2 * (c : ℂ) ^ 2) * deriv (deriv ψ₁) x +
    (((W x ^ 2 + ℏ * c * deriv W x + 2 * (m₀ * c ^ 2 + γ) * S x +
      S x ^ 2 + 2 * γ * m₀ * c ^ 2 + δ : ℝ) : ℂ)) * ψ₁ x

/-- Definitional expansion of `dirac1DQuasi11`. -/
lemma dirac1DQuasi11_def (m₀ c ℏ : ℝ) (S W : ℝ → ℝ) (γ δ : ℝ) :
    dirac1DQuasi11 m₀ c ℏ S W γ δ = fun ψ₁ x =>
      -((ℏ : ℂ) ^ 2 * (c : ℂ) ^ 2) * deriv (deriv ψ₁) x +
        (((W x ^ 2 + ℏ * c * deriv W x + 2 * (m₀ * c ^ 2 + γ) * S x +
          S x ^ 2 + 2 * γ * m₀ * c ^ 2 + δ : ℝ) : ℂ)) * ψ₁ x :=
  rfl

/-- Pointwise evaluation of `dirac1DQuasi11`. -/
@[simp, grind =]
lemma dirac1DQuasi11_apply (m₀ c ℏ : ℝ) (S W : ℝ → ℝ) (γ δ : ℝ)
    (ψ₁ : ℝ → ℂ) (x : ℝ) :
    dirac1DQuasi11 m₀ c ℏ S W γ δ ψ₁ x =
      -((ℏ : ℂ) ^ 2 * (c : ℂ) ^ 2) * deriv (deriv ψ₁) x +
        (((W x ^ 2 + ℏ * c * deriv W x + 2 * (m₀ * c ^ 2 + γ) * S x +
          S x ^ 2 + 2 * γ * m₀ * c ^ 2 + δ : ℝ) : ℂ)) * ψ₁ x :=
  rfl

/-- Off-diagonal $(1, 2)$ matrix differential operator entry $\mathcal{K}_{12}$. -/
noncomputable def dirac1DQuasi12 (c ℏ : ℝ) (S W : ℝ → ℝ) (γ : ℝ)
    (ψ₂ : ℝ → ℂ) (x : ℝ) : ℂ :=
  Complex.I * (ℏ : ℂ) * (c : ℂ) * ((deriv S x : ℝ) : ℂ) * ψ₂ x -
    2 * Complex.I * (γ : ℂ) * ((ℏ : ℂ) * (c : ℂ) * deriv ψ₂ x + (W x : ℂ) * ψ₂ x)

/-- Definitional expansion of `dirac1DQuasi12`. -/
lemma dirac1DQuasi12_def (c ℏ : ℝ) (S W : ℝ → ℝ) (γ : ℝ) :
    dirac1DQuasi12 c ℏ S W γ = fun ψ₂ x =>
      Complex.I * (ℏ : ℂ) * (c : ℂ) * ((deriv S x : ℝ) : ℂ) * ψ₂ x -
        2 * Complex.I * (γ : ℂ) * ((ℏ : ℂ) * (c : ℂ) * deriv ψ₂ x + (W x : ℂ) * ψ₂ x) :=
  rfl

/-- Pointwise evaluation of `dirac1DQuasi12`. -/
@[simp, grind =]
lemma dirac1DQuasi12_apply (c ℏ : ℝ) (S W : ℝ → ℝ) (γ : ℝ)
    (ψ₂ : ℝ → ℂ) (x : ℝ) :
    dirac1DQuasi12 c ℏ S W γ ψ₂ x =
      Complex.I * (ℏ : ℂ) * (c : ℂ) * ((deriv S x : ℝ) : ℂ) * ψ₂ x -
        2 * Complex.I * (γ : ℂ) * ((ℏ : ℂ) * (c : ℂ) * deriv ψ₂ x + (W x : ℂ) * ψ₂ x) :=
  rfl

/-- Off-diagonal $(2, 1)$ matrix differential operator entry $\mathcal{K}_{21}$. -/
noncomputable def dirac1DQuasi21 (c ℏ : ℝ) (S W : ℝ → ℝ) (γ : ℝ)
    (ψ₁ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -Complex.I * (ℏ : ℂ) * (c : ℂ) * ((deriv S x : ℝ) : ℂ) * ψ₁ x -
    2 * Complex.I * (γ : ℂ) * ((ℏ : ℂ) * (c : ℂ) * deriv ψ₁ x - (W x : ℂ) * ψ₁ x)

/-- Definitional expansion of `dirac1DQuasi21`. -/
lemma dirac1DQuasi21_def (c ℏ : ℝ) (S W : ℝ → ℝ) (γ : ℝ) :
    dirac1DQuasi21 c ℏ S W γ = fun ψ₁ x =>
      -Complex.I * (ℏ : ℂ) * (c : ℂ) * ((deriv S x : ℝ) : ℂ) * ψ₁ x -
        2 * Complex.I * (γ : ℂ) * ((ℏ : ℂ) * (c : ℂ) * deriv ψ₁ x - (W x : ℂ) * ψ₁ x) :=
  rfl

/-- Pointwise evaluation of `dirac1DQuasi21`. -/
@[simp, grind =]
lemma dirac1DQuasi21_apply (c ℏ : ℝ) (S W : ℝ → ℝ) (γ : ℝ)
    (ψ₁ : ℝ → ℂ) (x : ℝ) :
    dirac1DQuasi21 c ℏ S W γ ψ₁ x =
      -Complex.I * (ℏ : ℂ) * (c : ℂ) * ((deriv S x : ℝ) : ℂ) * ψ₁ x -
        2 * Complex.I * (γ : ℂ) * ((ℏ : ℂ) * (c : ℂ) * deriv ψ₁ x - (W x : ℂ) * ψ₁ x) :=
  rfl

/-- Diagonal $(2, 2)$ matrix differential operator entry $\mathcal{K}_{22}$. -/
noncomputable def dirac1DQuasi22 (m₀ c ℏ : ℝ) (S W : ℝ → ℝ) (γ δ : ℝ)
    (ψ₂ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((ℏ : ℂ) ^ 2 * (c : ℂ) ^ 2) * deriv (deriv ψ₂) x +
    (((W x ^ 2 - ℏ * c * deriv W x + 2 * (m₀ * c ^ 2 - γ) * S x +
      S x ^ 2 - 2 * γ * m₀ * c ^ 2 + δ : ℝ) : ℂ)) * ψ₂ x

/-- Definitional expansion of `dirac1DQuasi22`. -/
lemma dirac1DQuasi22_def (m₀ c ℏ : ℝ) (S W : ℝ → ℝ) (γ δ : ℝ) :
    dirac1DQuasi22 m₀ c ℏ S W γ δ = fun ψ₂ x =>
      -((ℏ : ℂ) ^ 2 * (c : ℂ) ^ 2) * deriv (deriv ψ₂) x +
        (((W x ^ 2 - ℏ * c * deriv W x + 2 * (m₀ * c ^ 2 - γ) * S x +
          S x ^ 2 - 2 * γ * m₀ * c ^ 2 + δ : ℝ) : ℂ)) * ψ₂ x :=
  rfl

/-- Pointwise evaluation of `dirac1DQuasi22`. -/
@[simp, grind =]
lemma dirac1DQuasi22_apply (m₀ c ℏ : ℝ) (S W : ℝ → ℝ) (γ δ : ℝ)
    (ψ₂ : ℝ → ℂ) (x : ℝ) :
    dirac1DQuasi22 m₀ c ℏ S W γ δ ψ₂ x =
      -((ℏ : ℂ) ^ 2 * (c : ℂ) ^ 2) * deriv (deriv ψ₂) x +
        (((W x ^ 2 - ℏ * c * deriv W x + 2 * (m₀ * c ^ 2 - γ) * S x +
          S x ^ 2 - 2 * γ * m₀ * c ^ 2 + δ : ℝ) : ℂ)) * ψ₂ x :=
  rfl

private lemma hasDerivAt_realFun_mul_spinor {f : ℝ → ℝ} {ψ : ℝ → ℂ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hψ : DifferentiableAt ℝ ψ x) :
    HasDerivAt (fun t => (f t : ℂ) * ψ t)
      (((deriv f x : ℝ) : ℂ) * ψ x + (f x : ℂ) * deriv ψ x) x :=
  hf.hasDerivAt.ofReal_comp.mul hψ.hasDerivAt

private lemma hasDerivAt_I_realFun_mul_spinor {f : ℝ → ℝ} {ψ : ℝ → ℂ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hψ : DifferentiableAt ℝ ψ x) :
    HasDerivAt (fun t => Complex.I * (f t : ℂ) * ψ t)
      (Complex.I * (((deriv f x : ℝ) : ℂ) * ψ x + (f x : ℂ) * deriv ψ x)) x := by
  simpa [mul_assoc] using (hasDerivAt_realFun_mul_spinor hf hψ).const_mul Complex.I

private lemma deriv_dirac1DOp_zero (m₀ c ℏ : ℝ) {S W : ℝ → ℝ} {Ψ : ℝ → Fin 2 → ℂ} {x : ℝ}
    (hS : DifferentiableAt ℝ S x) (hW : DifferentiableAt ℝ W x)
    (hΨ0 : DifferentiableAt ℝ (fun t => Ψ t 0) x)
    (hΨ1 : DifferentiableAt ℝ (fun t => Ψ t 1) x)
    (hdΨ1 : DifferentiableAt ℝ (deriv (fun t => Ψ t 1)) x) :
    deriv (fun t => dirac1DOp m₀ c ℏ S W Ψ t 0) x =
      ((deriv S x : ℝ) : ℂ) * Ψ x 0 +
        (((m₀ * c ^ 2 + S x : ℝ) : ℂ)) * deriv (fun t => Ψ t 0) x -
        Complex.I * (ℏ : ℂ) * (c : ℂ) * deriv (deriv (fun t => Ψ t 1)) x -
        Complex.I * (((deriv W x : ℝ) : ℂ) * Ψ x 1 + (W x : ℂ) * deriv (fun t => Ψ t 1) x) := by
  have hM : DifferentiableAt ℝ (fun t => m₀ * c ^ 2 + S t) x := hS.const_add _
  have h1 := hasDerivAt_realFun_mul_spinor hM hΨ0
  have h2 := hdΨ1.hasDerivAt.const_mul (Complex.I * (ℏ : ℂ) * (c : ℂ))
  have h3 := hasDerivAt_I_realFun_mul_spinor hW hΨ1
  have htot : HasDerivAt (fun t =>
      (((m₀ * c ^ 2 + S t : ℝ) : ℂ)) * Ψ t 0 -
        Complex.I * (ℏ : ℂ) * (c : ℂ) * deriv (fun s => Ψ s 1) t -
        Complex.I * (W t : ℂ) * Ψ t 1) _ x := (h1.sub h2).sub h3
  change deriv (fun t =>
    (((m₀ * c ^ 2 + S t : ℝ) : ℂ)) * Ψ t 0 -
      Complex.I * (ℏ : ℂ) * (c : ℂ) * deriv (fun s => Ψ s 1) t -
      Complex.I * (W t : ℂ) * Ψ t 1) x = _
  rw [htot.deriv, deriv_const_add]

private lemma deriv_dirac1DOp_one (m₀ c ℏ : ℝ) {S W : ℝ → ℝ} {Ψ : ℝ → Fin 2 → ℂ} {x : ℝ}
    (hS : DifferentiableAt ℝ S x) (hW : DifferentiableAt ℝ W x)
    (hΨ0 : DifferentiableAt ℝ (fun t => Ψ t 0) x)
    (hΨ1 : DifferentiableAt ℝ (fun t => Ψ t 1) x)
    (hdΨ0 : DifferentiableAt ℝ (deriv (fun t => Ψ t 0)) x) :
    deriv (fun t => dirac1DOp m₀ c ℏ S W Ψ t 1) x =
      -Complex.I * (ℏ : ℂ) * (c : ℂ) * deriv (deriv (fun t => Ψ t 0)) x +
        Complex.I * (((deriv W x : ℝ) : ℂ) * Ψ x 0 + (W x : ℂ) * deriv (fun t => Ψ t 0) x) -
        (((deriv S x : ℝ) : ℂ) * Ψ x 1 +
          (((m₀ * c ^ 2 + S x : ℝ) : ℂ)) * deriv (fun t => Ψ t 1) x) := by
  have hM : DifferentiableAt ℝ (fun t => m₀ * c ^ 2 + S t) x := hS.const_add _
  have h1 := hdΨ0.hasDerivAt.const_mul (-Complex.I * (ℏ : ℂ) * (c : ℂ))
  have h2 := hasDerivAt_I_realFun_mul_spinor hW hΨ0
  have h3 := hasDerivAt_realFun_mul_spinor hM hΨ1
  have htot : HasDerivAt (fun t =>
      -Complex.I * (ℏ : ℂ) * (c : ℂ) * deriv (fun s => Ψ s 0) t +
        Complex.I * (W t : ℂ) * Ψ t 0 -
        (((m₀ * c ^ 2 + S t : ℝ) : ℂ)) * Ψ t 1) _ x := (h1.add h2).sub h3
  change deriv (fun t =>
    -Complex.I * (ℏ : ℂ) * (c : ℂ) * deriv (fun s => Ψ s 0) t +
      Complex.I * (W t : ℂ) * Ψ t 0 -
      (((m₀ * c ^ 2 + S t : ℝ) : ℂ)) * Ψ t 1) x = _
  rw [htot.deriv, deriv_const_add]

/-- Upper spinor component ($i = 0$) of the quasi-Hamiltonian:
$(\mathcal{K}\Psi)_0(x) = \mathcal{K}_{11}\psi_1(x) + \mathcal{K}_{12}\psi_2(x)$. -/
theorem dirac1DQuasiOp_apply_zero (m₀ c ℏ : ℝ) (S W : ℝ → ℝ) (γ δ x : ℝ)
    (hS : DifferentiableAt ℝ S x) (hW : DifferentiableAt ℝ W x)
    (Ψ : ℝ → Fin 2 → ℂ)
    (hΨ : ∀ j, DifferentiableAt ℝ (fun t => Ψ t j) x)
    (hdΨ : ∀ j, DifferentiableAt ℝ (deriv (fun t => Ψ t j)) x) :
    dirac1DQuasiOp m₀ c ℏ S W γ δ Ψ x 0 =
      dirac1DQuasi11 m₀ c ℏ S W γ δ (fun t => Ψ t 0) x +
        dirac1DQuasi12 c ℏ S W γ (fun t => Ψ t 1) x := by
  simp only [dirac1DQuasiOp, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    dirac1DOp_apply_zero, dirac1DQuasi11, dirac1DQuasi12]
  rw [deriv_dirac1DOp_one m₀ c ℏ hS hW (hΨ 0) (hΨ 1) (hdΨ 0)]
  simp only [dirac1DOp_apply_one]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Lower spinor component ($i = 1$) of the quasi-Hamiltonian:
$(\mathcal{K}\Psi)_1(x) = \mathcal{K}_{21}\psi_1(x) + \mathcal{K}_{22}\psi_2(x)$. -/
theorem dirac1DQuasiOp_apply_one (m₀ c ℏ : ℝ) (S W : ℝ → ℝ) (γ δ x : ℝ)
    (hS : DifferentiableAt ℝ S x) (hW : DifferentiableAt ℝ W x)
    (Ψ : ℝ → Fin 2 → ℂ)
    (hΨ : ∀ j, DifferentiableAt ℝ (fun t => Ψ t j) x)
    (hdΨ : ∀ j, DifferentiableAt ℝ (deriv (fun t => Ψ t j)) x) :
    dirac1DQuasiOp m₀ c ℏ S W γ δ Ψ x 1 =
      dirac1DQuasi21 c ℏ S W γ (fun t => Ψ t 0) x +
        dirac1DQuasi22 m₀ c ℏ S W γ δ (fun t => Ψ t 1) x := by
  simp only [dirac1DQuasiOp, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    dirac1DOp_apply_one, dirac1DQuasi21, dirac1DQuasi22]
  rw [deriv_dirac1DOp_zero m₀ c ℏ hS hW (hΨ 0) (hΨ 1) (hdΨ 1)]
  simp only [dirac1DOp_apply_zero]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ### Perfect-Square Case $\delta = \gamma^2 + m_0^2 c^4$ and Manifestly SQM Reduction -/

/-- Shifted-square operator $\mathcal{K}' = (H_D + \gamma I_2)^2$. -/
noncomputable def dirac1DQuasiPerfectOp (m₀ c ℏ : ℝ) (S W : ℝ → ℝ) (γ : ℝ)
    (Ψ : ℝ → Fin 2 → ℂ) : ℝ → Fin 2 → ℂ :=
  dirac1DOp m₀ c ℏ S W (dirac1DOp m₀ c ℏ S W Ψ + (γ : ℂ) • Ψ) +
    (γ : ℂ) • (dirac1DOp m₀ c ℏ S W Ψ + (γ : ℂ) • Ψ)

/-- Definitional expansion of `dirac1DQuasiPerfectOp`. -/
lemma dirac1DQuasiPerfectOp_def (m₀ c ℏ : ℝ) (S W : ℝ → ℝ) (γ : ℝ) :
    dirac1DQuasiPerfectOp m₀ c ℏ S W γ = fun Ψ =>
      dirac1DOp m₀ c ℏ S W (dirac1DOp m₀ c ℏ S W Ψ + (γ : ℂ) • Ψ) +
        (γ : ℂ) • (dirac1DOp m₀ c ℏ S W Ψ + (γ : ℂ) • Ψ) :=
  rfl

/-- Pointwise evaluation of `dirac1DQuasiPerfectOp`. -/
@[simp, grind =]
lemma dirac1DQuasiPerfectOp_apply (m₀ c ℏ : ℝ) (S W : ℝ → ℝ) (γ : ℝ)
    (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    dirac1DQuasiPerfectOp m₀ c ℏ S W γ Ψ x =
      dirac1DOp m₀ c ℏ S W (dirac1DOp m₀ c ℏ S W Ψ + (γ : ℂ) • Ψ) x +
        (γ : ℂ) • (dirac1DOp m₀ c ℏ S W Ψ x + (γ : ℂ) • Ψ x) :=
  rfl

/-- Perfect-square specialization: setting $\delta = \gamma^2 + m_0^2 c^4$ turns $\mathcal{K}$
into $\mathcal{K}' = (H_D + \gamma I_2)^2$. -/
theorem dirac1DQuasiOp_perfect_sq (m₀ c ℏ : ℝ) (S W : ℝ → ℝ) (γ : ℝ)
    (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ)
    (hΨ : ∀ j, DifferentiableAt ℝ (fun t => Ψ t j) x)
    (hHΨ : ∀ j, DifferentiableAt ℝ (fun t => dirac1DOp m₀ c ℏ S W Ψ t j) x) :
    dirac1DQuasiOp m₀ c ℏ S W γ (γ ^ 2 + m₀ ^ 2 * c ^ 4) Ψ x =
      dirac1DQuasiPerfectOp m₀ c ℏ S W γ Ψ x := by
  have hsmul : ∀ j, DifferentiableAt ℝ (fun t => ((γ : ℂ) • Ψ) t j) x :=
    fun j => (hΨ j).const_mul (γ : ℂ)
  simp only [dirac1DQuasiOp, dirac1DQuasiPerfectOp, Pi.add_apply, Pi.smul_apply]
  rw [dirac1DOp_add m₀ c ℏ S W hHΨ hsmul, dirac1DOp_smul m₀ c ℏ S W (γ : ℂ) hΨ]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_pow, Complex.ofReal_mul]
  ring

/-- Perfect-square formula for $\mathcal{K}'_{11}$. -/
lemma dirac1DQuasiPerfect11_eq (m₀ c ℏ : ℝ) (S W : ℝ → ℝ) (γ : ℝ)
    (ψ₁ : ℝ → ℂ) (x : ℝ) :
    dirac1DQuasi11 m₀ c ℏ S W γ (γ ^ 2 + m₀ ^ 2 * c ^ 4) ψ₁ x =
      -((ℏ : ℂ) ^ 2 * (c : ℂ) ^ 2) * deriv (deriv ψ₁) x +
        (((W x ^ 2 + ℏ * c * deriv W x + (S x + m₀ * c ^ 2 + γ) ^ 2 : ℝ) : ℂ)) * ψ₁ x := by
  simp only [dirac1DQuasi11]; push_cast; ring

/-- Perfect-square formula for $\mathcal{K}'_{12}$. -/
lemma dirac1DQuasiPerfect12_eq (c ℏ : ℝ) (S W : ℝ → ℝ) (γ : ℝ)
    (ψ₂ : ℝ → ℂ) (x : ℝ) :
    dirac1DQuasi12 c ℏ S W γ ψ₂ x =
      Complex.I * (ℏ : ℂ) * (c : ℂ) *
        (((deriv S x : ℝ) : ℂ) * ψ₂ x - 2 * (γ : ℂ) * deriv ψ₂ x) -
        2 * Complex.I * (γ : ℂ) * (W x : ℂ) * ψ₂ x := by
  simp only [dirac1DQuasi12]; ring

/-- Perfect-square formula for $\mathcal{K}'_{21}$. -/
lemma dirac1DQuasiPerfect21_eq (c ℏ : ℝ) (S W : ℝ → ℝ) (γ : ℝ)
    (ψ₁ : ℝ → ℂ) (x : ℝ) :
    dirac1DQuasi21 c ℏ S W γ ψ₁ x =
      -Complex.I * (ℏ : ℂ) * (c : ℂ) *
        (((deriv S x : ℝ) : ℂ) * ψ₁ x + 2 * (γ : ℂ) * deriv ψ₁ x) +
        2 * Complex.I * (γ : ℂ) * (W x : ℂ) * ψ₁ x := by
  simp only [dirac1DQuasi21]; ring

/-- Perfect-square formula for $\mathcal{K}'_{22}$. -/
lemma dirac1DQuasiPerfect22_eq (m₀ c ℏ : ℝ) (S W : ℝ → ℝ) (γ : ℝ)
    (ψ₂ : ℝ → ℂ) (x : ℝ) :
    dirac1DQuasi22 m₀ c ℏ S W γ (γ ^ 2 + m₀ ^ 2 * c ^ 4) ψ₂ x =
      -((ℏ : ℂ) ^ 2 * (c : ℂ) ^ 2) * deriv (deriv ψ₂) x +
        (((W x ^ 2 - ℏ * c * deriv W x + (S x + m₀ * c ^ 2 - γ) ^ 2 : ℝ) : ℂ)) * ψ₂ x := by
  simp only [dirac1DQuasi22]; push_cast; ring

/-- Mass-shifted energy constant $\mathcal{E}_0 = (m_0 c^2 + S_0)^2$. -/
def dirac1DSQMEnergyShift (m₀ c S₀ : ℝ) : ℝ :=
  (m₀ * c ^ 2 + S₀) ^ 2

/-- Definitional expansion of `dirac1DSQMEnergyShift`. -/
lemma dirac1DSQMEnergyShift_def :
    dirac1DSQMEnergyShift = fun m₀ c S₀ => (m₀ * c ^ 2 + S₀) ^ 2 :=
  rfl

/-- Pointwise evaluation of `dirac1DSQMEnergyShift`. -/
@[simp, grind =]
lemma dirac1DSQMEnergyShift_apply (m₀ c S₀ : ℝ) :
    dirac1DSQMEnergyShift m₀ c S₀ = (m₀ * c ^ 2 + S₀) ^ 2 :=
  rfl

/-- For constant $S(x) = S_0$ and $\gamma = 0$, $\mathcal{K}'_{12}$ vanishes identically. -/
lemma dirac1DQuasi12_const_zero (c ℏ S₀ : ℝ) (W : ℝ → ℝ) (ψ₂ : ℝ → ℂ) (x : ℝ) :
    dirac1DQuasi12 c ℏ (fun _ => S₀) W 0 ψ₂ x = 0 := by
  simp [dirac1DQuasi12]

/-- For constant $S(x) = S_0$ and $\gamma = 0$, $\mathcal{K}'_{21}$ vanishes identically. -/
lemma dirac1DQuasi21_const_zero (c ℏ S₀ : ℝ) (W : ℝ → ℝ) (ψ₁ : ℝ → ℂ) (x : ℝ) :
    dirac1DQuasi21 c ℏ (fun _ => S₀) W 0 ψ₁ x = 0 := by
  simp [dirac1DQuasi21]

/-- Manifestly supersymmetric diagonal reduction of the upper component: for constant scalar
potential $S(x) = S_0$, $\gamma = 0$, and $\delta = m_0^2 c^4$,
$(\mathcal{K}\Psi)_0(x) = -c^2 \hbar^2 \psi_1''(x) + (W(x)^2 + \hbar c W'(x) + \mathcal{E}_0)
\psi_1(x)$ with $\mathcal{E}_0 = (m_0 c^2 + S_0)^2$. -/
theorem dirac1DQuasiOp_sqm_diag_zero (m₀ c ℏ S₀ : ℝ) (W : ℝ → ℝ) (x : ℝ)
    (hW : DifferentiableAt ℝ W x) (Ψ : ℝ → Fin 2 → ℂ)
    (hΨ : ∀ j, DifferentiableAt ℝ (fun t => Ψ t j) x)
    (hdΨ : ∀ j, DifferentiableAt ℝ (deriv (fun t => Ψ t j)) x) :
    dirac1DQuasiOp m₀ c ℏ (fun _ => S₀) W 0 (m₀ ^ 2 * c ^ 4) Ψ x 0 =
      -((c : ℂ) ^ 2 * (ℏ : ℂ) ^ 2) * deriv (deriv (fun t => Ψ t 0)) x +
        (((W x ^ 2 + ℏ * c * deriv W x + dirac1DSQMEnergyShift m₀ c S₀ : ℝ) : ℂ)) * Ψ x 0 := by
  have hδ : (0 : ℝ) ^ 2 + m₀ ^ 2 * c ^ 4 = m₀ ^ 2 * c ^ 4 := by ring
  rw [dirac1DQuasiOp_apply_zero m₀ c ℏ (fun _ => S₀) W 0 (m₀ ^ 2 * c ^ 4) x
      (differentiableAt_const S₀) hW Ψ hΨ hdΨ,
    dirac1DQuasi12_const_zero, add_zero, ← hδ, dirac1DQuasiPerfect11_eq, dirac1DSQMEnergyShift]
  push_cast; ring

/-- Manifestly supersymmetric diagonal reduction of the lower component: for constant scalar
potential $S(x) = S_0$, $\gamma = 0$, and $\delta = m_0^2 c^4$,
$(\mathcal{K}\Psi)_1(x) = -c^2 \hbar^2 \psi_2''(x) + (W(x)^2 - \hbar c W'(x) + \mathcal{E}_0)
\psi_2(x)$ with $\mathcal{E}_0 = (m_0 c^2 + S_0)^2$. -/
theorem dirac1DQuasiOp_sqm_diag_one (m₀ c ℏ S₀ : ℝ) (W : ℝ → ℝ) (x : ℝ)
    (hW : DifferentiableAt ℝ W x) (Ψ : ℝ → Fin 2 → ℂ)
    (hΨ : ∀ j, DifferentiableAt ℝ (fun t => Ψ t j) x)
    (hdΨ : ∀ j, DifferentiableAt ℝ (deriv (fun t => Ψ t j)) x) :
    dirac1DQuasiOp m₀ c ℏ (fun _ => S₀) W 0 (m₀ ^ 2 * c ^ 4) Ψ x 1 =
      -((c : ℂ) ^ 2 * (ℏ : ℂ) ^ 2) * deriv (deriv (fun t => Ψ t 1)) x +
        (((W x ^ 2 - ℏ * c * deriv W x + dirac1DSQMEnergyShift m₀ c S₀ : ℝ) : ℂ)) * Ψ x 1 := by
  have hδ : (0 : ℝ) ^ 2 + m₀ ^ 2 * c ^ 4 = m₀ ^ 2 * c ^ 4 := by ring
  rw [dirac1DQuasiOp_apply_one m₀ c ℏ (fun _ => S₀) W 0 (m₀ ^ 2 * c ^ 4) x
      (differentiableAt_const S₀) hW Ψ hΨ hdΨ,
    dirac1DQuasi21_const_zero, zero_add, ← hδ, dirac1DQuasiPerfect22_eq, dirac1DSQMEnergyShift]
  push_cast; ring

/-! ### Concrete Non-Degenerate Gaussian Spinor Witness ($W(x) = x$) -/

/-- Concrete smooth Gaussian two-component spinor $\Psi(x) = \begin{pmatrix} e^{-x^2/2} \\
e^{-x^2/2} \end{pmatrix}$ used as a non-degenerate witness for $W(x) = x$. -/
noncomputable def dirac1DWitnessSpinor (x : ℝ) : Fin 2 → ℂ :=
  fun _ => (Real.exp (-x ^ 2 / 2) : ℂ)

/-- Definitional expansion of `dirac1DWitnessSpinor`. -/
lemma dirac1DWitnessSpinor_def :
    dirac1DWitnessSpinor = fun x _ => (Real.exp (-x ^ 2 / 2) : ℂ) :=
  rfl

/-- Pointwise evaluation of `dirac1DWitnessSpinor`. -/
@[simp, grind =]
lemma dirac1DWitnessSpinor_apply (x : ℝ) (i : Fin 2) :
    dirac1DWitnessSpinor x i = (Real.exp (-x ^ 2 / 2) : ℂ) :=
  rfl

private lemma hasDerivAt_gaussianHalf (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2 / 2)) (-x * Real.exp (-x ^ 2 / 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
    convert ((hasDerivAt_pow 2 x).neg.div_const (2 : ℝ)) using 1; ring
  simpa [mul_comm] using h1.exp

private lemma deriv_gaussianHalf_eq :
    deriv (fun t : ℝ => (Real.exp (-t ^ 2 / 2) : ℂ)) =
      fun t : ℝ => -(t : ℂ) * (Real.exp (-t ^ 2 / 2) : ℂ) := by
  ext t
  rw [(hasDerivAt_gaussianHalf t).ofReal_comp.deriv]
  push_cast; ring

private lemma hasDerivAt_deriv_gaussianHalf (x : ℝ) :
    HasDerivAt (deriv (fun t : ℝ => (Real.exp (-t ^ 2 / 2) : ℂ)))
      (((x ^ 2 - 1 : ℝ) : ℂ) * (Real.exp (-x ^ 2 / 2) : ℂ)) x := by
  rw [deriv_gaussianHalf_eq]
  have h1 : HasDerivAt (fun t : ℝ => -(t : ℂ)) (-1 : ℂ) x :=
    (hasDerivAt_id x).ofReal_comp.neg
  have h2 : HasDerivAt (fun t : ℝ => (Real.exp (-t ^ 2 / 2) : ℂ))
      ((-x * Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) x :=
    (hasDerivAt_gaussianHalf x).ofReal_comp
  convert h1.mul h2 using 1
  push_cast; ring

/-- Non-degeneracy of `dirac1DWitnessSpinor`: $\Psi(x) \ne 0$ for every $x \in \mathbb{R}$. -/
lemma dirac1DWitnessSpinor_ne_zero (x : ℝ) : dirac1DWitnessSpinor x ≠ 0 := by
  intro h
  exact Real.exp_ne_zero (-x ^ 2 / 2) (Complex.ofReal_eq_zero.mp (congrFun h 0))

/-- Concrete non-degenerate witness for the diagonal SQM reduction with harmonic superpotential
$W(x) = x$ and $m_0 = 1, c = 1, \hbar = 1, S_0 = 0$: on $\Psi(x) = (e^{-x^2/2}, e^{-x^2/2})^T$,
the quasi-Hamiltonian evaluates to $(\mathcal{K}\Psi)(x) = (3 e^{-x^2/2}, e^{-x^2/2})^T$, which is
everywhere nonzero. -/
theorem dirac1DWitness_quasiOp_eval (x : ℝ) :
    dirac1DQuasiOp 1 1 1 (fun _ => 0) (fun t => t) 0 1 dirac1DWitnessSpinor x 0 =
        3 * (Real.exp (-x ^ 2 / 2) : ℂ) ∧
      dirac1DQuasiOp 1 1 1 (fun _ => 0) (fun t => t) 0 1 dirac1DWitnessSpinor x 1 =
        (Real.exp (-x ^ 2 / 2) : ℂ) ∧
      dirac1DQuasiOp 1 1 1 (fun _ => 0) (fun t => t) 0 1 dirac1DWitnessSpinor x ≠ 0 := by
  have hΨ : ∀ j, DifferentiableAt ℝ (fun t => dirac1DWitnessSpinor t j) x :=
    fun _ => (hasDerivAt_gaussianHalf x).ofReal_comp.differentiableAt
  have hdΨ : ∀ j, DifferentiableAt ℝ (deriv (fun t => dirac1DWitnessSpinor t j)) x :=
    fun _ => (hasDerivAt_deriv_gaussianHalf x).differentiableAt
  have hd2 : deriv (deriv (fun t : ℝ => (Real.exp (-t ^ 2 / 2) : ℂ))) x =
      (((x ^ 2 - 1 : ℝ) : ℂ) * (Real.exp (-x ^ 2 / 2) : ℂ)) :=
    (hasDerivAt_deriv_gaussianHalf x).deriv
  have h0 : dirac1DQuasiOp 1 1 1 (fun _ => 0) (fun t => t) 0 1 dirac1DWitnessSpinor x 0 =
      3 * (Real.exp (-x ^ 2 / 2) : ℂ) := by
    have hdiag := dirac1DQuasiOp_sqm_diag_zero 1 1 1 0 (fun t : ℝ => t) x differentiableAt_id
      dirac1DWitnessSpinor hΨ hdΨ
    have h1eq : (1 : ℝ) ^ 2 * (1 : ℝ) ^ 4 = 1 := by norm_num
    rw [h1eq] at hdiag
    rw [hdiag]
    simp only [dirac1DSQMEnergyShift_apply, dirac1DWitnessSpinor_apply, deriv_id'']
    rw [hd2]; push_cast; ring
  have h1 : dirac1DQuasiOp 1 1 1 (fun _ => 0) (fun t => t) 0 1 dirac1DWitnessSpinor x 1 =
      (Real.exp (-x ^ 2 / 2) : ℂ) := by
    have hdiag := dirac1DQuasiOp_sqm_diag_one 1 1 1 0 (fun t : ℝ => t) x differentiableAt_id
      dirac1DWitnessSpinor hΨ hdΨ
    have h1eq : (1 : ℝ) ^ 2 * (1 : ℝ) ^ 4 = 1 := by norm_num
    rw [h1eq] at hdiag
    rw [hdiag]
    simp only [dirac1DSQMEnergyShift_apply, dirac1DWitnessSpinor_apply, deriv_id'']
    rw [hd2]; push_cast; ring
  refine ⟨h0, h1, ?_⟩
  intro hzero
  have hcomp := congrFun hzero 1
  rw [h1] at hcomp
  exact Real.exp_ne_zero (-x ^ 2 / 2) (Complex.ofReal_eq_zero.mp hcomp)

end Papers.arxiv_2101_03922
