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
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Supersymmetric Quantum Mechanics: Ground State, Intertwining, and Isospectrality

This module formalizes the unbroken ground state, normalizability analysis, intertwining
relations, and spectral double degeneracy of Section 2 ("Principles of SQM") of Bijan Bagchi and
Rahul Ghosh, *Dirac Hamiltonian in a supersymmetric framework*
(`main.tex`, lines 124--136).

It defines the unbroken ground-state wavefunction $\psi_0^+(x)$ and spinor $|0\rangle =
(\psi_0^+, 0)^{\mathsf{T}}$, proves supercharge and Hamiltonian annihilation, refutes the
one-sided $x \to +\infty$ ground-state normalizability claim via $W \equiv 1$, establishes the
repaired bilateral-coercivity $L^2$-normalizability theorem, derives the factored and
$C^3$-differential intertwining identities $\mathcal{L}\mathcal{H}_+ = \mathcal{H}_-\mathcal{L}$
and $\mathcal{H}_+\mathcal{L}^\dagger = \mathcal{L}^\dagger\mathcal{H}_-$ with isospectral
double degeneracy of $\mathcal{H}$, and constructs concrete harmonic-oscillator witnesses
($W(x) = x$, $m = 1/2$, $\hbar = 1$) in $L^2(\mathbb{R}, \mathbb{C})$.

## Main declarations

- `Papers.arxiv_2101_03922.sqmGroundState`, `Papers.arxiv_2101_03922.sqmGroundSpinor`,
  `Papers.arxiv_2101_03922.sqmLowerOp_sqmGroundState_eq_zero`,
  `Papers.arxiv_2101_03922.eq_sqmGroundState_of_sqmLowerOp_eq_zero`,
  `Papers.arxiv_2101_03922.sqmLowerOp_eq_zero_iff_eq_sqmGroundState`,
  `Papers.arxiv_2101_03922.sqmLowerOp_ker_one_dim`,
  `Papers.arxiv_2101_03922.not_both_memLp_sqmLowerOp_sqmRaiseOp`,
  `Papers.arxiv_2101_03922.sqmSupercharge_groundState_eq_zero`,
  `Papers.arxiv_2101_03922.sqmHamiltonian_groundState_eq_zero`,
  `Papers.arxiv_2101_03922.erratum_sqm_groundState_not_memLp`,
  `Papers.arxiv_2101_03922.memLp_sqmGroundState_of_bilateral_coercive`: unbroken ground state,
  forward uniqueness and non-degeneracy of $\ker \mathcal{L}$, mutual $L^2(\mathbb{R})$ exclusion
  between $\ker \mathcal{L}$ and $\ker \mathcal{L}^\dagger$, annihilation by
  $\mathcal{L}, Q, Q^\dagger, \mathcal{H}$, refutation of the one-sided $x \to +\infty$
  normalizability claim, and repaired bilateral-growth $L^2$-normalizability theorem.
- `Papers.arxiv_2101_03922.sqmLowerOp_comp_sqmPlusOp`,
  `Papers.arxiv_2101_03922.sqmPlusOp_comp_sqmRaiseOp`,
  `Papers.arxiv_2101_03922.sqmLowerOp_sqmSchrodingerOp_true`,
  `Papers.arxiv_2101_03922.sqmSchrodingerOp_true_sqmRaiseOp`,
  `Papers.arxiv_2101_03922.sqmPlusOp_isospectral_and_double_degeneracy`,
  `Papers.arxiv_2101_03922.sqmSchrodingerOp_isospectral_and_double_degeneracy`,
  `Papers.arxiv_2101_03922.sqmSchrodingerOp_true_sqmRaiseOp_of_eigen`: factored and differential
  intertwining, isospectrality, and double degeneracy.
- `Papers.arxiv_2101_03922.harmonicGroundState`,
  `Papers.arxiv_2101_03922.harmonicExcitedState`,
  `Papers.arxiv_2101_03922.harmonicGroundState_witness`,
  `Papers.arxiv_2101_03922.harmonicExcitedState_witness`: concrete harmonic-oscillator
  witnesses ($W(x) = x$, $m = 1/2$, $\hbar = 1$) in $L^2(\mathbb{R}, \mathbb{C})$.

## Source correspondence

Corresponds to `main.tex` Section 2 (lines 124--135):
- Eq. (2.11) and lines 124--128: `sqmGroundState`, `sqmGroundSpinor`,
  `sqmLowerOp_sqmGroundState_eq_zero`, `eq_sqmGroundState_of_sqmLowerOp_eq_zero`,
  `sqmLowerOp_eq_zero_iff_eq_sqmGroundState`, `sqmLowerOp_ker_one_dim`,
  `not_both_memLp_sqmLowerOp_sqmRaiseOp`, `sqmSupercharge_groundState_eq_zero`,
  `sqmHamiltonian_groundState_eq_zero`, `memLp_sqmGroundState_of_bilateral_coercive`.
- Eq. (2.12) and lines 129--134: `sqmLowerOp_comp_sqmPlusOp`, `sqmPlusOp_comp_sqmRaiseOp`,
  `sqmLowerOp_sqmSchrodingerOp_true`, `sqmSchrodingerOp_true_sqmRaiseOp`,
  `sqmPlusOp_isospectral_and_double_degeneracy`,
  `sqmSchrodingerOp_isospectral_and_double_degeneracy`,
  `sqmSchrodingerOp_true_sqmRaiseOp_of_eigen`.

## Formalization Notes

1. **Erratum 2.2** (`main.tex` line 128): the source claims ground-state normalizability whenever
   $\int^x W(t)\,dt \to +\infty$ as $x \to +\infty$, ignoring the $x \to -\infty$ tail. Disproved
   for $W \equiv 1$ in `Papers.arxiv_2101_03922.erratum_sqm_groundState_not_memLp` and repaired
   via bilateral coercivity $c|x| - B \le \int_{x_0}^x W(t)\,dt$ in
   `Papers.arxiv_2101_03922.memLp_sqmGroundState_of_bilateral_coercive`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff

namespace Papers.arxiv_2101_03922

section GroundState

/-- Unbroken ground-state wavefunction
$\psi_0^+(x) = C \exp\!\left(-\frac{\sqrt{2m}}{\hbar}\int_{x_0}^x W(t)\,dt\right)$. -/
noncomputable def sqmGroundState (m ℏ : ℝ) (W : ℝ → ℝ) (x₀ : ℝ) (C : ℂ) (x : ℝ) : ℂ :=
  C * Complex.exp (-((Real.sqrt (2 * m) / ℏ : ℝ) : ℂ) * ((∫ t in x₀..x, W t : ℝ) : ℂ))

/-- Definitional expansion of `sqmGroundState`. -/
lemma sqmGroundState_def (m ℏ : ℝ) (W : ℝ → ℝ) (x₀ : ℝ) (C : ℂ) :
    sqmGroundState m ℏ W x₀ C = fun x ↦
      C * Complex.exp (-((Real.sqrt (2 * m) / ℏ : ℝ) : ℂ) * ((∫ t in x₀..x, W t : ℝ) : ℂ)) := rfl

/-- Pointwise evaluation of `sqmGroundState`. -/
@[simp, grind =] lemma sqmGroundState_apply (m ℏ : ℝ) (W : ℝ → ℝ) (x₀ : ℝ) (C : ℂ) (x : ℝ) :
    sqmGroundState m ℏ W x₀ C x =
      C * Complex.exp (-((Real.sqrt (2 * m) / ℏ : ℝ) : ℂ) * ((∫ t in x₀..x, W t : ℝ) : ℂ)) := rfl

/-- Two-component spinor ground state $|0\rangle = (\psi_0^+, 0)^{\mathsf{T}}$ associated with
the $\mathcal{H}_+$ sector in unbroken SQM. -/
noncomputable def sqmGroundSpinor (m ℏ : ℝ) (W : ℝ → ℝ) (x₀ : ℝ) (C : ℂ) (x : ℝ)
    (i : Fin 2) : ℂ :=
  match i with
  | 0 => sqmGroundState m ℏ W x₀ C x
  | 1 => 0

/-- Definitional expansion of `sqmGroundSpinor`. -/
lemma sqmGroundSpinor_def (m ℏ : ℝ) (W : ℝ → ℝ) (x₀ : ℝ) (C : ℂ) :
    sqmGroundSpinor m ℏ W x₀ C = fun x i ↦
      match i with
      | 0 => sqmGroundState m ℏ W x₀ C x
      | 1 => 0 := rfl

/-- Pointwise evaluation of `sqmGroundSpinor`. -/
lemma sqmGroundSpinor_apply (m ℏ : ℝ) (W : ℝ → ℝ) (x₀ : ℝ) (C : ℂ) (x : ℝ) (i : Fin 2) :
    sqmGroundSpinor m ℏ W x₀ C x i =
      match i with
      | 0 => sqmGroundState m ℏ W x₀ C x
      | 1 => 0 := rfl

/-- Upper component of `sqmGroundSpinor` equals `sqmGroundState`. -/
@[simp, grind =] lemma sqmGroundSpinor_apply_zero (m ℏ : ℝ) (W : ℝ → ℝ) (x₀ : ℝ) (C : ℂ)
    (x : ℝ) :
    sqmGroundSpinor m ℏ W x₀ C x 0 = sqmGroundState m ℏ W x₀ C x := rfl

/-- Lower component of `sqmGroundSpinor` vanishes identically. -/
@[simp, grind =] lemma sqmGroundSpinor_apply_one (m ℏ : ℝ) (W : ℝ → ℝ) (x₀ : ℝ) (C : ℂ)
    (x : ℝ) :
    sqmGroundSpinor m ℏ W x₀ C x 1 = 0 := rfl

private lemma continuous_sqmGroundState {m ℏ : ℝ} {W : ℝ → ℝ} (hW : Continuous W)
    (x₀ : ℝ) (C : ℂ) :
    Continuous (sqmGroundState m ℏ W x₀ C) := by
  have hint : Continuous (fun x : ℝ ↦ ∫ t in x₀..x, W t) := by
    rw [continuous_iff_continuousAt]
    exact fun x ↦ (hW.integral_hasStrictDerivAt x₀ x).hasDerivAt.continuousAt
  refine continuous_const.mul (Complex.continuous_exp.comp ?_)
  exact continuous_const.mul (Complex.continuous_ofReal.comp hint)

private lemma hasDerivAt_sqmGroundState (m ℏ : ℝ) {W : ℝ → ℝ} (hW : Continuous W)
    (x₀ : ℝ) (C : ℂ) (x : ℝ) :
    HasDerivAt (sqmGroundState m ℏ W x₀ C)
      (-((Real.sqrt (2 * m) / ℏ : ℝ) : ℂ) * (W x : ℂ) * sqmGroundState m ℏ W x₀ C x) x := by
  have hI : HasDerivAt (fun u ↦ ∫ t in x₀..u, W t) (W x) x :=
    (hW.integral_hasStrictDerivAt x₀ x).hasDerivAt
  have hIc : HasDerivAt (fun u ↦ ((∫ t in x₀..u, W t : ℝ) : ℂ)) (W x : ℂ) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hI
  have harg : HasDerivAt
      (fun u ↦ -((Real.sqrt (2 * m) / ℏ : ℝ) : ℂ) * ((∫ t in x₀..u, W t : ℝ) : ℂ))
      (-((Real.sqrt (2 * m) / ℏ : ℝ) : ℂ) * (W x : ℂ)) x :=
    hIc.const_mul _
  simpa [sqmGroundState_def, mul_assoc, mul_left_comm, mul_comm] using harg.cexp.const_mul C

/-- The lowering operator annihilates the unbroken ground state:
$\mathcal{L}\psi_0^+ = 0$ whenever $m > 0$, $\hbar \ne 0$, and $W$ is continuous. -/
theorem sqmLowerOp_sqmGroundState_eq_zero {m ℏ : ℝ} {W : ℝ → ℝ} (hm : 0 < m) (hℏ : ℏ ≠ 0)
    (hW : Continuous W) (x₀ : ℝ) (C : ℂ) :
    sqmLowerOp m ℏ W (sqmGroundState m ℏ W x₀ C) = 0 := by
  ext x
  have hsqrt : Real.sqrt (2 * m) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hprod : ((ℏ / Real.sqrt (2 * m) : ℝ) : ℂ) * ((Real.sqrt (2 * m) / ℏ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp [hsqrt, hℏ]
  rw [sqmLowerOp_apply, (hasDerivAt_sqmGroundState m ℏ hW x₀ C x).deriv]
  simp only [Pi.zero_apply]
  linear_combination -((W x : ℂ) * sqmGroundState m ℏ W x₀ C x) * hprod

/-- Forward uniqueness of the unbroken ground state: any differentiable solution $\psi$ of
$\mathcal{L}\psi = 0$ is proportional to $\exp\!\left(-\frac{\sqrt{2m}}{\hbar}\int_{x_0}^x
W(t)\,dt\right)$ with constant $\psi(x_0)$. -/
theorem eq_sqmGroundState_of_sqmLowerOp_eq_zero {m ℏ : ℝ} {W : ℝ → ℝ} {ψ : ℝ → ℂ}
    (hm : 0 < m) (hℏ : ℏ ≠ 0) (hW : Continuous W) (hψ : Differentiable ℝ ψ)
    (hL : sqmLowerOp m ℏ W ψ = 0) (x₀ : ℝ) :
    ψ = sqmGroundState m ℏ W x₀ (ψ x₀) := by
  let k : ℂ := ((Real.sqrt (2 * m) / ℏ : ℝ) : ℂ)
  let F : ℝ → ℂ := fun x ↦ Complex.exp (k * ((∫ t in x₀..x, W t : ℝ) : ℂ)) * ψ x
  have hsqrt : Real.sqrt (2 * m) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hprod : k * ((ℏ / Real.sqrt (2 * m) : ℝ) : ℂ) = 1 := by
    dsimp only [k]
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp [hsqrt, hℏ]
  have hF_hasDeriv : ∀ x : ℝ, HasDerivAt F 0 x := by
    intro x
    have hI : HasDerivAt (fun u ↦ ∫ t in x₀..u, W t) (W x) x :=
      (hW.integral_hasStrictDerivAt x₀ x).hasDerivAt
    have hIc : HasDerivAt (fun u ↦ ((∫ t in x₀..u, W t : ℝ) : ℂ)) (W x : ℂ) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hI
    have hE : HasDerivAt (fun u ↦ Complex.exp (k * ((∫ t in x₀..u, W t : ℝ) : ℂ)))
        (Complex.exp (k * ((∫ t in x₀..x, W t : ℝ) : ℂ)) * (k * (W x : ℂ))) x :=
      (hIc.const_mul k).cexp
    have hmul := hE.mul (hψ x).hasDerivAt
    have hLx : ((ℏ / Real.sqrt (2 * m) : ℝ) : ℂ) * deriv ψ x + (W x : ℂ) * ψ x = 0 := by
      simpa [sqmLowerOp_apply] using congrFun hL x
    convert hmul using 1
    linear_combination -Complex.exp (k * ((∫ t in x₀..x, W t : ℝ) : ℂ)) * k * hLx +
      Complex.exp (k * ((∫ t in x₀..x, W t : ℝ) : ℂ)) * deriv ψ x * hprod
  have hF_const : ∀ x : ℝ, F x = F x₀ := fun x ↦
    is_const_of_deriv_eq_zero (fun u ↦ (hF_hasDeriv u).differentiableAt)
      (fun u ↦ (hF_hasDeriv u).deriv) x x₀
  ext x
  have hFx := hF_const x
  have hFx₀ : F x₀ = ψ x₀ := by simp [F]
  rw [hFx₀] at hFx
  rw [sqmGroundState_apply]
  have hexp_inv : Complex.exp (-(k * ((∫ t in x₀..x, W t : ℝ) : ℂ))) *
      Complex.exp (k * ((∫ t in x₀..x, W t : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hneg : -(k * ((∫ t in x₀..x, W t : ℝ) : ℂ)) =
      -k * ((∫ t in x₀..x, W t : ℝ) : ℂ) := by ring
  calc
    ψ x = (Complex.exp (-(k * ((∫ t in x₀..x, W t : ℝ) : ℂ))) *
        Complex.exp (k * ((∫ t in x₀..x, W t : ℝ) : ℂ))) * ψ x := by rw [hexp_inv, one_mul]
    _ = Complex.exp (-(k * ((∫ t in x₀..x, W t : ℝ) : ℂ))) * F x := by dsimp only [F]; ring
    _ = Complex.exp (-(k * ((∫ t in x₀..x, W t : ℝ) : ℂ))) * ψ x₀ := by rw [hFx]
    _ = ψ x₀ * Complex.exp (-k * ((∫ t in x₀..x, W t : ℝ) : ℂ)) := by rw [hneg, mul_comm]

/-- Equivalence characterizing the kernel of $\mathcal{L}$: for $m > 0$, $\hbar \ne 0$,
continuous $W$, and differentiable $\psi$, $\mathcal{L}\psi = 0$ if and only if
$\psi = \mathrm{sqmGroundState}\,m\,\hbar\,W\,x_0\,(\psi\,x_0)$. -/
theorem sqmLowerOp_eq_zero_iff_eq_sqmGroundState {m ℏ : ℝ} {W : ℝ → ℝ} {ψ : ℝ → ℂ}
    (hm : 0 < m) (hℏ : ℏ ≠ 0) (hW : Continuous W) (hψ : Differentiable ℝ ψ) (x₀ : ℝ) :
    sqmLowerOp m ℏ W ψ = 0 ↔ ψ = sqmGroundState m ℏ W x₀ (ψ x₀) :=
  ⟨fun hL ↦ eq_sqmGroundState_of_sqmLowerOp_eq_zero hm hℏ hW hψ hL x₀,
    fun h ↦ h ▸ sqmLowerOp_sqmGroundState_eq_zero hm hℏ hW x₀ (ψ x₀)⟩

/-- Non-degeneracy of the unbroken ground state in $\ker \mathcal{L}$: any two differentiable
solutions $\psi_1, \psi_2$ of $\mathcal{L}\psi = 0$ with $\psi_1(x_0) \ne 0$ are scalar multiples
of each other. -/
theorem sqmLowerOp_ker_one_dim {m ℏ : ℝ} {W : ℝ → ℝ} {ψ₁ ψ₂ : ℝ → ℂ}
    (hm : 0 < m) (hℏ : ℏ ≠ 0) (hW : Continuous W)
    (hψ₁ : Differentiable ℝ ψ₁) (hψ₂ : Differentiable ℝ ψ₂)
    (hL₁ : sqmLowerOp m ℏ W ψ₁ = 0) (hL₂ : sqmLowerOp m ℏ W ψ₂ = 0)
    (x₀ : ℝ) (hne : ψ₁ x₀ ≠ 0) :
    ψ₂ = fun x ↦ (ψ₂ x₀ / ψ₁ x₀) * ψ₁ x := by
  have h1 := eq_sqmGroundState_of_sqmLowerOp_eq_zero hm hℏ hW hψ₁ hL₁ x₀
  have h2 := eq_sqmGroundState_of_sqmLowerOp_eq_zero hm hℏ hW hψ₂ hL₂ x₀
  ext x
  rw [congrFun h1 x, congrFun h2 x, sqmGroundState_apply, sqmGroundState_apply]
  field_simp [hne]

/-- Mutual exclusion of $L^2(\mathbb{R})$ normalizability between $\ker \mathcal{L}$ and
$\ker \mathcal{L}^\dagger$: nonzero differentiable solutions of $\mathcal{L}\psi_+ = 0$ and
$\mathcal{L}^\dagger\psi_- = 0$ cannot both belong to $L^2(\mathbb{R}, \mathbb{C})$, ensuring
that the unbroken zero-energy ground state of $\mathcal{H}$ is non-degenerate. -/
theorem not_both_memLp_sqmLowerOp_sqmRaiseOp {m ℏ : ℝ} {W : ℝ → ℝ} {ψPlus ψMinus : ℝ → ℂ}
    (hm : 0 < m) (hℏ : ℏ ≠ 0) (hW : Continuous W)
    (hψPlus : Differentiable ℝ ψPlus) (hψMinus : Differentiable ℝ ψMinus)
    (hL : sqmLowerOp m ℏ W ψPlus = 0) (hR : sqmRaiseOp m ℏ W ψMinus = 0)
    (hPlusNe : ψPlus ≠ 0) (hMinusNe : ψMinus ≠ 0) :
    ¬ (MemLp ψPlus 2 volume ∧ MemLp ψMinus 2 volume) := by
  have hsqrt : Real.sqrt (2 * m) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hc_ne : ((ℏ / Real.sqrt (2 * m) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_ne_zero hℏ hsqrt)
  have hprod_deriv : ∀ x : ℝ, deriv (fun t ↦ ψPlus t * ψMinus t) x = 0 := by
    intro x
    have hmul : deriv (fun t ↦ ψPlus t * ψMinus t) x =
        deriv ψPlus x * ψMinus x + ψPlus x * deriv ψMinus x :=
      ((hψPlus x).hasDerivAt.mul (hψMinus x).hasDerivAt).deriv
    have hLx : ((ℏ / Real.sqrt (2 * m) : ℝ) : ℂ) * deriv ψPlus x + (W x : ℂ) * ψPlus x = 0 := by
      simpa [sqmLowerOp_apply] using congrFun hL x
    have hRx :
        -((ℏ / Real.sqrt (2 * m) : ℝ) : ℂ) * deriv ψMinus x + (W x : ℂ) * ψMinus x = 0 := by
      simpa [sqmRaiseOp_apply] using congrFun hR x
    apply mul_left_cancel₀ hc_ne
    rw [mul_zero, hmul]
    linear_combination ψMinus x * hLx - ψPlus x * hRx
  obtain ⟨x₀, hxMinus⟩ : ∃ x₀ : ℝ, ψMinus x₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hMinusNe (funext h)
  have hxPlus : ψPlus x₀ ≠ 0 := by
    intro h0
    have heq := eq_sqmGroundState_of_sqmLowerOp_eq_zero hm hℏ hW hψPlus hL x₀
    rw [h0] at heq
    apply hPlusNe
    ext x
    rw [congrFun heq x, sqmGroundState_apply, zero_mul]
    rfl
  have hconst : ∀ x : ℝ, ψPlus x * ψMinus x = ψPlus x₀ * ψMinus x₀ := fun x ↦
    is_const_of_deriv_eq_zero (hψPlus.mul hψMinus) hprod_deriv x x₀
  rintro ⟨hmemPlus, hmemMinus⟩
  have hintPlus : Integrable (fun x : ℝ ↦ ‖ψPlus x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hψPlus.continuous.aestronglyMeasurable).mp hmemPlus
  have hintMinus : Integrable (fun x : ℝ ↦ ‖ψMinus x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hψMinus.continuous.aestronglyMeasurable).mp hmemMinus
  have hsum : Integrable (fun x : ℝ ↦ ‖ψPlus x‖ ^ 2 + ‖ψMinus x‖ ^ 2) volume :=
    hintPlus.add hintMinus
  set δ : ℝ := 2 * ‖ψPlus x₀ * ψMinus x₀‖
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact mul_pos two_pos (norm_pos_iff.mpr (mul_ne_zero hxPlus hxMinus))
  have hlt : volume {x : ℝ | δ ≤ ‖ψPlus x‖ ^ 2 + ‖ψMinus x‖ ^ 2} < ⊤ :=
    hsum.measure_ge_lt_top hδ
  have huniv : {x : ℝ | δ ≤ ‖ψPlus x‖ ^ 2 + ‖ψMinus x‖ ^ 2} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hnorm : ‖ψPlus x‖ * ‖ψMinus x‖ = ‖ψPlus x₀ * ψMinus x₀‖ := by rw [← norm_mul, hconst x]
    have hsq : 0 ≤ (‖ψPlus x‖ - ‖ψMinus x‖) ^ 2 := sq_nonneg _
    dsimp only [δ]
    nlinarith
  rw [huniv] at hlt
  exact absurd hlt (by simp)

/-- Unbroken SQM supercharge annihilation: $Q|0\rangle = 0$ and $Q^\dagger|0\rangle = 0$ for the
spinor ground state $|0\rangle = (\psi_0^+, 0)^{\mathsf{T}}$ whenever $m > 0$, $\hbar \ne 0$,
and $W$ is continuous. -/
theorem sqmSupercharge_groundState_eq_zero {m ℏ : ℝ} {W : ℝ → ℝ} (hm : 0 < m) (hℏ : ℏ ≠ 0)
    (hW : Continuous W) (x₀ : ℝ) (C : ℂ) :
    sqmSupercharge m ℏ W (sqmGroundSpinor m ℏ W x₀ C) = 0 ∧
      sqmSuperchargeAdj m ℏ W (sqmGroundSpinor m ℏ W x₀ C) = 0 := by
  refine ⟨?_, ?_⟩
  · ext x i
    fin_cases i
    · exact sqmSupercharge_apply_zero m ℏ W _ x
    · change sqmSupercharge m ℏ W (sqmGroundSpinor m ℏ W x₀ C) x 1 = 0
      rw [sqmSupercharge_apply_one]
      have h0 : (fun y ↦ sqmGroundSpinor m ℏ W x₀ C y 0) = sqmGroundState m ℏ W x₀ C := rfl
      rw [h0, sqmLowerOp_sqmGroundState_eq_zero hm hℏ hW x₀ C]
      rfl
  · ext x i
    fin_cases i
    · change sqmSuperchargeAdj m ℏ W (sqmGroundSpinor m ℏ W x₀ C) x 0 = 0
      rw [sqmSuperchargeAdj_apply_zero]
      have h0 : (fun y ↦ sqmGroundSpinor m ℏ W x₀ C y 1) = (0 : ℝ → ℂ) := rfl
      rw [h0, sqmRaiseOp_zero]
      rfl
    · exact sqmSuperchargeAdj_apply_one m ℏ W _ x

/-- The SUSY Hamiltonian annihilates the unbroken ground-state spinor: $\mathcal{H}|0\rangle = 0$
whenever $m > 0$, $\hbar \ne 0$, and $W$ is continuous. -/
theorem sqmHamiltonian_groundState_eq_zero {m ℏ : ℝ} {W : ℝ → ℝ} (hm : 0 < m) (hℏ : ℏ ≠ 0)
    (hW : Continuous W) (x₀ : ℝ) (C : ℂ) :
    sqmHamiltonian m ℏ W (sqmGroundSpinor m ℏ W x₀ C) = 0 := by
  have hQ := sqmSupercharge_groundState_eq_zero hm hℏ hW x₀ C
  rw [sqmHamiltonian_def, hQ.1, hQ.2]
  ext x i
  fin_cases i <;> simp

/-- **One-sided integrability counterexample**: For the constant superpotential $W \equiv 1$ with
$m = 1/2$, $\hbar = 1$, $x_0 = 0$, and $C = 1$, we have $\int_0^x W(t)\,dt = x \to +\infty$ as
$x \to +\infty$, yet the ground-state wavefunction $\psi_0^+(x) = e^{-x}$ is not
$L^2$-normalizable on $\mathbb{R}$. -/
theorem erratum_sqm_groundState_not_memLp :
    let W : ℝ → ℝ := fun _ ↦ 1
    Tendsto (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, W t) atTop atTop ∧
      ¬ MemLp (sqmGroundState (1 / 2) 1 W 0 1) 2 volume := by
  intro W
  have hint : ∀ x : ℝ, ∫ t in (0 : ℝ)..x, W t = x := fun x ↦ by simp [W]
  refine ⟨tendsto_id.congr (fun x ↦ (hint x).symm), ?_⟩
  intro hmem
  have hcont : Continuous (sqmGroundState (1 / 2) 1 W 0 1) :=
    continuous_sqmGroundState continuous_const 0 1
  have hint_sq : Integrable (fun x : ℝ ↦ ‖sqmGroundState (1 / 2) 1 W 0 1 x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mp hmem
  have hlt : volume {x : ℝ | (1 : ℝ) ≤ ‖sqmGroundState (1 / 2) 1 W 0 1 x‖ ^ 2} < ⊤ :=
    hint_sq.measure_ge_lt_top one_pos
  have hsub : Set.Iic (0 : ℝ) ⊆
      {x : ℝ | (1 : ℝ) ≤ ‖sqmGroundState (1 / 2) 1 W 0 1 x‖ ^ 2} := by
    intro x hx
    have hx0 : x ≤ 0 := mem_Iic.mp hx
    have hnorm : ‖sqmGroundState (1 / 2) 1 W 0 1 x‖ = Real.exp (-x) := by
      simp [sqmGroundState_apply, hint, Complex.norm_exp]
    rw [mem_ofPred_eq, hnorm]
    have hexp1 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    nlinarith
  exact absurd ((measure_mono hsub).trans_lt hlt) (by simp [Real.volume_Iic])

private lemma integrable_exp_neg_mul_abs {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : ℝ ↦ Real.exp (-(r * |x|))) volume := by
  have hpos : IntegrableOn (fun x : ℝ ↦ Real.exp (-(r * |x|))) (Ioi 0) volume := by
    refine (integrableOn_exp_mul_Ioi (a := -r) (by linarith) 0).congr_fun ?_ measurableSet_Ioi
    intro x hx
    dsimp only
    rw [abs_of_pos (mem_Ioi.mp hx), neg_mul]
  have hneg : IntegrableOn (fun x : ℝ ↦ Real.exp (-(r * |x|))) (Iic 0) volume := by
    refine (integrableOn_exp_mul_Iic (a := r) hr 0).congr_fun ?_ measurableSet_Iic
    intro x hx
    dsimp only
    rw [abs_of_nonpos (mem_Iic.mp hx), mul_neg, neg_neg]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact integrableOn_union.mpr ⟨hneg, hpos⟩

/-- Repaired $L^2$-normalizability theorem for the unbroken ground state: if $m > 0$, $\hbar > 0$,
$W$ is continuous, and the antiderivative satisfies a bilateral linear coercivity bound
$c|x| - B \le \int_{x_0}^x W(t)\,dt$ for some $c > 0$ and $B \in \mathbb{R}$, then
$\psi_0^+ \in L^2(\mathbb{R}, \mathbb{C})$. -/
theorem memLp_sqmGroundState_of_bilateral_coercive {m ℏ : ℝ} {W : ℝ → ℝ} (hm : 0 < m)
    (hℏ : 0 < ℏ) (hW : Continuous W) (x₀ : ℝ) (C : ℂ) {c : ℝ} (hc : 0 < c) (B : ℝ)
    (hcoerc : ∀ x : ℝ, c * |x| - B ≤ ∫ t in x₀..x, W t) :
    MemLp (sqmGroundState m ℏ W x₀ C) 2 volume := by
  have hcont : Continuous (sqmGroundState m ℏ W x₀ C) := continuous_sqmGroundState hW x₀ C
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  let k : ℝ := Real.sqrt (2 * m) / ℏ
  have hk : 0 < k := div_pos (Real.sqrt_pos.mpr (by positivity)) hℏ
  let M : ℝ := (‖C‖ * Real.exp (k * B)) ^ 2
  have hdom_int : Integrable (fun x : ℝ ↦ M * Real.exp (-(2 * k * c * |x|))) volume := by
    refine ((integrable_exp_neg_mul_abs (by positivity : 0 < 2 * k * c)).const_mul M).congr
      (.of_forall fun x ↦ ?_)
    ring_nf
  refine hdom_int.mono' (hcont.norm.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  have hbound : -k * (∫ t in x₀..x, W t) ≤ k * B - k * c * |x| := by
    linarith [mul_le_mul_of_nonneg_left (hcoerc x) hk.le]
  have hnorm_sq : ‖sqmGroundState m ℏ W x₀ C x‖ ^ 2 =
      ‖C‖ ^ 2 * Real.exp (-2 * k * (∫ t in x₀..x, W t)) := by
    rw [sqmGroundState_apply, norm_mul, mul_pow, Complex.norm_exp]
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    rw [← Real.exp_nat_mul]
    congr 2
    dsimp [k]
    ring
  rw [Real.norm_of_nonneg (sq_nonneg _), hnorm_sq]
  calc
    ‖C‖ ^ 2 * Real.exp (-2 * k * (∫ t in x₀..x, W t))
        ≤ ‖C‖ ^ 2 * Real.exp (2 * (k * B - k * c * |x|)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg _)
    _ = M * Real.exp (-(2 * k * c * |x|)) := by
          dsimp [M]
          rw [mul_pow, ← Real.exp_nat_mul, mul_assoc (‖C‖ ^ 2), ← Real.exp_add]
          congr 2
          push_cast
          ring

end GroundState

section Intertwining

/-- Factored algebraic intertwining $\mathcal{L} \mathcal{H}_+ = \mathcal{H}_- \mathcal{L}$. -/
theorem sqmLowerOp_comp_sqmPlusOp (m ℏ : ℝ) (W : ℝ → ℝ) (ψ : ℝ → ℂ) :
    sqmLowerOp m ℏ W (sqmPlusOp m ℏ W ψ) = sqmMinusOp m ℏ W (sqmLowerOp m ℏ W ψ) :=
  rfl

/-- Factored algebraic intertwining $\mathcal{H}_+ \mathcal{L}^\dagger = \mathcal{L}^\dagger
\mathcal{H}_-$. -/
theorem sqmPlusOp_comp_sqmRaiseOp (m ℏ : ℝ) (W : ℝ → ℝ) (ψ : ℝ → ℂ) :
    sqmPlusOp m ℏ W (sqmRaiseOp m ℏ W ψ) = sqmRaiseOp m ℏ W (sqmMinusOp m ℏ W ψ) :=
  rfl

private lemma contDiff_firstOrder_op (c : ℂ) {W : ℝ → ℝ} {ψ : ℝ → ℂ}
    (hW : ContDiff ℝ 2 W) (hψ : ContDiff ℝ 3 ψ) :
    ContDiff ℝ 2 (fun x ↦ c * deriv ψ x + (W x : ℂ) * ψ x) := by
  have hψ' : ContDiff ℝ ((2 : ℕ∞ω) + 1) ψ := by
    simpa [show ((2 : ℕ∞ω) + 1) = 3 by norm_num] using hψ
  have hWc : ContDiff ℝ 2 (fun x ↦ (W x : ℂ)) := Complex.ofRealCLM.contDiff.comp hW
  exact (contDiff_const.mul hψ'.deriv').add (hWc.mul (hψ.of_le (by norm_num)))

/-- Differential Schrödinger intertwining $\mathcal{L}\mathcal{H}_+ = \mathcal{H}_-\mathcal{L}$
for $m > 0$, $W \in C^2(\mathbb{R})$, and $\psi \in C^3(\mathbb{R})$. -/
theorem sqmLowerOp_sqmSchrodingerOp_true {m ℏ : ℝ} {W : ℝ → ℝ} {Λ : ℝ} {ψ : ℝ → ℂ}
    (hm : 0 < m) (hW : ContDiff ℝ 2 W) (hψ : ContDiff ℝ 3 ψ) :
    sqmLowerOp m ℏ W (sqmSchrodingerOp true m ℏ W Λ ψ) =
      sqmSchrodingerOp false m ℏ W Λ (sqmLowerOp m ℏ W ψ) := by
  have hWdiff : ∀ x, DifferentiableAt ℝ W x := fun x ↦
    (hW.differentiable (by norm_num)).differentiableAt
  have hψ2 : ∀ x, ContDiffAt ℝ 2 ψ x := fun x ↦ (hψ.of_le (by norm_num)).contDiffAt
  have hLψ2 : ∀ x, ContDiffAt ℝ 2 (sqmLowerOp m ℏ W ψ) x := fun x ↦
    (contDiff_firstOrder_op _ hW hψ).contDiffAt
  have h1 : sqmSchrodingerOp true m ℏ W Λ ψ = sqmPlusOp m ℏ W ψ := by
    ext x; exact (sqmPlusOp_eq_sqmSchrodingerOp hm (hWdiff x) (hψ2 x)).symm
  have h2 : sqmMinusOp m ℏ W (sqmLowerOp m ℏ W ψ) =
      sqmSchrodingerOp false m ℏ W Λ (sqmLowerOp m ℏ W ψ) := by
    ext x; exact sqmMinusOp_eq_sqmSchrodingerOp hm (hWdiff x) (hLψ2 x)
  rw [h1, sqmLowerOp_comp_sqmPlusOp, h2]

/-- Differential Schrödinger intertwining $\mathcal{H}_+\mathcal{L}^\dagger = \mathcal{L}^\dagger
\mathcal{H}_-$ for $m > 0$, $W \in C^2(\mathbb{R})$, and $\psi \in C^3(\mathbb{R})$. -/
theorem sqmSchrodingerOp_true_sqmRaiseOp {m ℏ : ℝ} {W : ℝ → ℝ} {Λ : ℝ} {ψ : ℝ → ℂ}
    (hm : 0 < m) (hW : ContDiff ℝ 2 W) (hψ : ContDiff ℝ 3 ψ) :
    sqmSchrodingerOp true m ℏ W Λ (sqmRaiseOp m ℏ W ψ) =
      sqmRaiseOp m ℏ W (sqmSchrodingerOp false m ℏ W Λ ψ) := by
  have hWdiff : ∀ x, DifferentiableAt ℝ W x := fun x ↦
    (hW.differentiable (by norm_num)).differentiableAt
  have hψ2 : ∀ x, ContDiffAt ℝ 2 ψ x := fun x ↦ (hψ.of_le (by norm_num)).contDiffAt
  have hRψ2 : ∀ x, ContDiffAt ℝ 2 (sqmRaiseOp m ℏ W ψ) x := fun x ↦
    (contDiff_firstOrder_op _ hW hψ).contDiffAt
  have h1 : sqmPlusOp m ℏ W (sqmRaiseOp m ℏ W ψ) =
      sqmSchrodingerOp true m ℏ W Λ (sqmRaiseOp m ℏ W ψ) := by
    ext x; exact sqmPlusOp_eq_sqmSchrodingerOp hm (hWdiff x) (hRψ2 x)
  have h2 : sqmSchrodingerOp false m ℏ W Λ ψ = sqmMinusOp m ℏ W ψ := by
    ext x; exact (sqmMinusOp_eq_sqmSchrodingerOp hm (hWdiff x) (hψ2 x)).symm
  rw [← h1, sqmPlusOp_comp_sqmRaiseOp, h2]

private lemma linearIndependent_disjoint_spinor {ψ φ : ℝ → ℂ} (hψ : ψ ≠ 0) (hφ : φ ≠ 0) :
    LinearIndependent ℂ
      ![(fun x ↦ fun | 0 => ψ x | 1 => 0 : ℝ → Fin 2 → ℂ),
        (fun x ↦ fun | 0 => 0 | 1 => φ x : ℝ → Fin 2 → ℂ)] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hfun := fun x j ↦ congr_fun (congr_fun hc x) j
  rw [Fin.sum_univ_two] at hfun
  fin_cases i
  · by_contra hc0
    apply hψ
    ext x
    have hx := hfun x 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero, Pi.zero_apply] at hx
    exact (mul_eq_zero.mp hx).resolve_left hc0
  · by_contra hc1
    apply hφ
    ext x
    have hx := hfun x 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_add, Pi.zero_apply] at hx
    exact (mul_eq_zero.mp hx).resolve_left hc1

/-- If $\psi \ne 0$ is an eigenstate of $\mathcal{H}_+ = \mathcal{L}^\dagger\mathcal{L}$ with
nonzero eigenvalue $E \ne 0$, then $\mathcal{L}\psi \ne 0$. -/
theorem sqmLowerOp_ne_zero_of_sqmPlusOp_eigen {m ℏ : ℝ} {W : ℝ → ℝ} {E : ℂ} {ψ : ℝ → ℂ}
    (hE : E ≠ 0) (hψ_ne : ψ ≠ 0) (heig : sqmPlusOp m ℏ W ψ = fun x ↦ E * ψ x) :
    sqmLowerOp m ℏ W ψ ≠ 0 := by
  intro hzero
  have hplus0 : sqmPlusOp m ℏ W ψ = 0 := by
    ext x; simp [hzero]
  apply hψ_ne
  ext x
  have hx := congr_fun (hplus0.symm.trans heig) x
  simp only [Pi.zero_apply] at hx
  exact (mul_eq_zero.mp hx.symm).resolve_left hE

/-- If $\varphi \ne 0$ is an eigenstate of $\mathcal{H}_- = \mathcal{L}\mathcal{L}^\dagger$ with
nonzero eigenvalue $E \ne 0$, then $\mathcal{L}^\dagger\varphi \ne 0$. -/
theorem sqmRaiseOp_ne_zero_of_sqmMinusOp_eigen {m ℏ : ℝ} {W : ℝ → ℝ} {E : ℂ} {φ : ℝ → ℂ}
    (hE : E ≠ 0) (hφ_ne : φ ≠ 0) (heig : sqmMinusOp m ℏ W φ = fun x ↦ E * φ x) :
    sqmRaiseOp m ℏ W φ ≠ 0 := by
  intro hzero
  have hminus0 : sqmMinusOp m ℏ W φ = 0 := by
    ext x; simp [hzero]
  apply hφ_ne
  ext x
  have hx := congr_fun (hminus0.symm.trans heig) x
  simp only [Pi.zero_apply] at hx
  exact (mul_eq_zero.mp hx.symm).resolve_left hE

/-- Factored isospectrality and double degeneracy of $\mathcal{H}$: any nonzero eigenstate
$\psi \ne 0$ of $\mathcal{H}_+ = \mathcal{L}^\dagger\mathcal{L}$ with eigenvalue $E \ne 0$ produces
a nonzero partner eigenstate $\varphi = \mathcal{L}\psi \ne 0$ of $\mathcal{H}_-$ with the same
eigenvalue $E$ and two $\mathbb{C}$-linearly independent spinor eigenvectors
$\Psi_1 = (\psi, 0)^{\mathsf{T}}$ and $\Psi_2 = (0, \mathcal{L}\psi)^{\mathsf{T}}$ of
$\mathcal{H}$. -/
theorem sqmPlusOp_isospectral_and_double_degeneracy {m ℏ : ℝ} {W : ℝ → ℝ} {E : ℂ}
    {ψ : ℝ → ℂ} (hE : E ≠ 0) (hψ_ne : ψ ≠ 0)
    (heig : sqmPlusOp m ℏ W ψ = fun x ↦ E * ψ x) :
    let φ := sqmLowerOp m ℏ W ψ
    let Ψ₁ : ℝ → Fin 2 → ℂ := fun x ↦ fun | 0 => ψ x | 1 => 0
    let Ψ₂ : ℝ → Fin 2 → ℂ := fun x ↦ fun | 0 => 0 | 1 => φ x
    φ ≠ 0 ∧ (sqmMinusOp m ℏ W φ = fun x ↦ E * φ x) ∧
      (sqmHamiltonian m ℏ W Ψ₁ = fun x i ↦ E * Ψ₁ x i) ∧
      (sqmHamiltonian m ℏ W Ψ₂ = fun x i ↦ E * Ψ₂ x i) ∧
      LinearIndependent ℂ ![Ψ₁, Ψ₂] := by
  intro φ Ψ₁ Ψ₂
  have hφ_ne : φ ≠ 0 := sqmLowerOp_ne_zero_of_sqmPlusOp_eigen hE hψ_ne heig
  have hφ_eig : sqmMinusOp m ℏ W φ = fun x ↦ E * φ x := by
    calc
      sqmMinusOp m ℏ W φ = sqmLowerOp m ℏ W (sqmPlusOp m ℏ W ψ) :=
        (sqmLowerOp_comp_sqmPlusOp m ℏ W ψ).symm
      _ = sqmLowerOp m ℏ W (fun x ↦ E * ψ x) := by rw [heig]
      _ = fun x ↦ E * φ x := sqmLowerOp_const_mul m ℏ W E ψ
  have hΨ₁ : sqmHamiltonian m ℏ W Ψ₁ = fun x i ↦ E * Ψ₁ x i := by
    ext x i
    fin_cases i
    · change sqmHamiltonian m ℏ W Ψ₁ x 0 = E * Ψ₁ x 0
      rw [sqmHamiltonian_apply_zero]
      exact congr_fun heig x
    · change sqmHamiltonian m ℏ W Ψ₁ x 1 = E * Ψ₁ x 1
      rw [sqmHamiltonian_apply_one]
      have h1 : (fun y ↦ Ψ₁ y 1) = (0 : ℝ → ℂ) := rfl
      rw [h1, sqmMinusOp_zero]
      simp [Ψ₁]
  have hΨ₂ : sqmHamiltonian m ℏ W Ψ₂ = fun x i ↦ E * Ψ₂ x i := by
    ext x i
    fin_cases i
    · change sqmHamiltonian m ℏ W Ψ₂ x 0 = E * Ψ₂ x 0
      rw [sqmHamiltonian_apply_zero]
      have h0 : (fun y ↦ Ψ₂ y 0) = (0 : ℝ → ℂ) := rfl
      rw [h0, sqmPlusOp_zero]
      simp [Ψ₂]
    · change sqmHamiltonian m ℏ W Ψ₂ x 1 = E * Ψ₂ x 1
      rw [sqmHamiltonian_apply_one]
      exact congr_fun hφ_eig x
  exact ⟨hφ_ne, hφ_eig, hΨ₁, hΨ₂, linearIndependent_disjoint_spinor hψ_ne hφ_ne⟩

/-- Differential Schrödinger isospectrality and double degeneracy of $\mathcal{H}$: under $m > 0$,
$W \in C^2(\mathbb{R})$, and $\psi \in C^3(\mathbb{R})$, any nonzero eigenstate $\psi \ne 0$ of
$\mathcal{H}_+$ with $E \ne 0$ produces a $C^2$ nonzero eigenstate $\varphi = \mathcal{L}\psi$ of
$\mathcal{H}_-$ with eigenvalue $E$ and two $\mathbb{C}$-linearly independent eigenvectors of
$\mathcal{H}$. -/
theorem sqmSchrodingerOp_isospectral_and_double_degeneracy {m ℏ : ℝ} {W : ℝ → ℝ} {Λ : ℝ}
    {E : ℂ} {ψ : ℝ → ℂ} (hm : 0 < m) (hW : ContDiff ℝ 2 W) (hψ : ContDiff ℝ 3 ψ)
    (hE : E ≠ 0) (hψ_ne : ψ ≠ 0)
    (heig : sqmSchrodingerOp true m ℏ W Λ ψ = fun x ↦ E * ψ x) :
    let φ := sqmLowerOp m ℏ W ψ
    let Ψ₁ : ℝ → Fin 2 → ℂ := fun x ↦ fun | 0 => ψ x | 1 => 0
    let Ψ₂ : ℝ → Fin 2 → ℂ := fun x ↦ fun | 0 => 0 | 1 => φ x
    φ ≠ 0 ∧ ContDiff ℝ 2 φ ∧ (sqmSchrodingerOp false m ℏ W Λ φ = fun x ↦ E * φ x) ∧
      (sqmHamiltonian m ℏ W Ψ₁ = fun x i ↦ E * Ψ₁ x i) ∧
      (sqmHamiltonian m ℏ W Ψ₂ = fun x i ↦ E * Ψ₂ x i) ∧
      LinearIndependent ℂ ![Ψ₁, Ψ₂] := by
  intro φ Ψ₁ Ψ₂
  have heig_plus : sqmPlusOp m ℏ W ψ = fun x ↦ E * ψ x := by
    ext x
    rw [sqmPlusOp_eq_sqmSchrodingerOp hm ((hW.differentiable (by norm_num)).differentiableAt)
      ((hψ.of_le (by norm_num)).contDiffAt)]
    exact congr_fun heig x
  have hfac := sqmPlusOp_isospectral_and_double_degeneracy hE hψ_ne heig_plus
  have hφ_c2 : ContDiff ℝ 2 φ := contDiff_firstOrder_op _ hW hψ
  have hφ_sch : sqmSchrodingerOp false m ℏ W Λ φ = fun x ↦ E * φ x := by
    ext x
    rw [← sqmMinusOp_eq_sqmSchrodingerOp hm ((hW.differentiable (by norm_num)).differentiableAt)
      hφ_c2.contDiffAt]
    exact congr_fun hfac.2.1 x
  exact ⟨hfac.1, hφ_c2, hφ_sch, hfac.2.2.1, hfac.2.2.2.1, hfac.2.2.2.2⟩

/-- Reverse Schrödinger isospectrality: under $m > 0$, $W \in C^2(\mathbb{R})$, and
$\varphi \in C^3(\mathbb{R})$, any nonzero eigenstate $\varphi \ne 0$ of $\mathcal{H}_-$ with
$E \ne 0$ produces a $C^2$ nonzero eigenstate $\mathcal{L}^\dagger\varphi$ of $\mathcal{H}_+$
with the same eigenvalue $E$. -/
theorem sqmSchrodingerOp_true_sqmRaiseOp_of_eigen {m ℏ : ℝ} {W : ℝ → ℝ} {Λ : ℝ} {E : ℂ}
    {φ : ℝ → ℂ} (hm : 0 < m) (hW : ContDiff ℝ 2 W) (hφ : ContDiff ℝ 3 φ)
    (hE : E ≠ 0) (hφ_ne : φ ≠ 0)
    (heig : sqmSchrodingerOp false m ℏ W Λ φ = fun x ↦ E * φ x) :
    sqmRaiseOp m ℏ W φ ≠ 0 ∧ ContDiff ℝ 2 (sqmRaiseOp m ℏ W φ) ∧
      sqmSchrodingerOp true m ℏ W Λ (sqmRaiseOp m ℏ W φ) =
        fun x ↦ E * sqmRaiseOp m ℏ W φ x := by
  have heig_minus : sqmMinusOp m ℏ W φ = fun x ↦ E * φ x := by
    ext x
    rw [sqmMinusOp_eq_sqmSchrodingerOp hm ((hW.differentiable (by norm_num)).differentiableAt)
      ((hφ.of_le (by norm_num)).contDiffAt)]
    exact congr_fun heig x
  have hR_ne : sqmRaiseOp m ℏ W φ ≠ 0 := sqmRaiseOp_ne_zero_of_sqmMinusOp_eigen hE hφ_ne heig_minus
  have hR_c2 : ContDiff ℝ 2 (sqmRaiseOp m ℏ W φ) := contDiff_firstOrder_op _ hW hφ
  have hR_eig : sqmSchrodingerOp true m ℏ W Λ (sqmRaiseOp m ℏ W φ) =
      fun x ↦ E * sqmRaiseOp m ℏ W φ x := by
    calc
      sqmSchrodingerOp true m ℏ W Λ (sqmRaiseOp m ℏ W φ)
          = sqmRaiseOp m ℏ W (sqmSchrodingerOp false m ℏ W Λ φ) :=
        sqmSchrodingerOp_true_sqmRaiseOp hm hW hφ
      _ = sqmRaiseOp m ℏ W (fun x ↦ E * φ x) := by rw [heig]
      _ = fun x ↦ E * sqmRaiseOp m ℏ W φ x := sqmRaiseOp_const_mul m ℏ W E φ
  exact ⟨hR_ne, hR_c2, hR_eig⟩

end Intertwining

section HarmonicWitness

/-- Ground-state wavefunction $\psi_0(x) = e^{-x^2/2}$ for the harmonic superpotential
$W(x) = x$ at $m = 1/2$, $\hbar = 1$, $x_0 = 0$, $C = 1$. -/
noncomputable def harmonicGroundState (x : ℝ) : ℂ :=
  sqmGroundState (1 / 2) 1 id 0 1 x

/-- Definitional expansion of `harmonicGroundState`. -/
lemma harmonicGroundState_def :
    harmonicGroundState = sqmGroundState (1 / 2) 1 id 0 1 := rfl

/-- Pointwise evaluation of `harmonicGroundState`. -/
@[simp, grind =] lemma harmonicGroundState_apply (x : ℝ) :
    harmonicGroundState x = sqmGroundState (1 / 2) 1 id 0 1 x := rfl

/-- Closed-form Gaussian evaluation $\psi_0(x) = \exp(-x^2 / 2)$ for `harmonicGroundState`. -/
lemma harmonicGroundState_eq_exp (x : ℝ) :
    harmonicGroundState x = Complex.exp (-((x ^ 2 / 2 : ℝ) : ℂ)) := by
  have hint : ∫ t in (0 : ℝ)..x, (t : ℝ) = x ^ 2 / 2 := by simp [integral_id]
  simp [harmonicGroundState_apply, sqmGroundState_apply, hint]

/-- First excited wavefunction $\psi_1(x) = x e^{-x^2/2}$ of $\mathcal{H}_+$ for the harmonic
superpotential $W(x) = x$ at $m = 1/2$, $\hbar = 1$. -/
noncomputable def harmonicExcitedState (x : ℝ) : ℂ :=
  (x : ℂ) * harmonicGroundState x

/-- Definitional expansion of `harmonicExcitedState`. -/
lemma harmonicExcitedState_def :
    harmonicExcitedState = fun x : ℝ ↦ (x : ℂ) * harmonicGroundState x := rfl

/-- Pointwise evaluation of `harmonicExcitedState`. -/
@[simp, grind =] lemma harmonicExcitedState_apply (x : ℝ) :
    harmonicExcitedState x = (x : ℂ) * harmonicGroundState x := rfl

private lemma hasDerivAt_ofReal_id (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
  convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t) using 1
  · rfl
  · simp

private lemma harmonicGroundState_contDiff : ContDiff ℝ 3 harmonicGroundState := by
  have hfun : harmonicGroundState = fun x : ℝ ↦ Complex.exp (-((x ^ 2 / 2 : ℝ) : ℂ)) := by
    ext x; exact harmonicGroundState_eq_exp x
  rw [hfun]
  have hpoly : ContDiff ℝ 3 (fun x : ℝ ↦ -((x ^ 2 / 2 : ℝ) : ℂ)) :=
    ContDiff.neg (Complex.ofRealCLM.contDiff.comp ((contDiff_id.pow 2).div_const 2))
  exact hpoly.cexp

private lemma harmonicGroundState_deriv (x : ℝ) :
    deriv harmonicGroundState x = -(x : ℂ) * harmonicGroundState x := by
  have hd := hasDerivAt_sqmGroundState (1 / 2) 1 continuous_id 0 1 x
  simpa [harmonicGroundState_def, show (2 : ℝ) * (1 / 2) = 1 by norm_num] using hd.deriv

/-- Concrete non-degenerate unbroken ground-state witness for the harmonic superpotential
$W(x) = x$ at $m = 1/2$, $\hbar = 1$: $\mathcal{L}\psi_0 = 0$, $\psi_0 \in L^2(\mathbb{R})$,
$\psi_0(0) = 1 \ne 0$, and the spinor ground state satisfies $Q|0\rangle = Q^\dagger|0\rangle = 0$
and $\mathcal{H}|0\rangle = 0$. -/
theorem harmonicGroundState_witness :
    sqmLowerOp (1 / 2) 1 id harmonicGroundState = 0 ∧
      MemLp harmonicGroundState 2 volume ∧
      harmonicGroundState 0 = 1 ∧
      harmonicGroundState 0 ≠ 0 ∧
      sqmSupercharge (1 / 2) 1 id (sqmGroundSpinor (1 / 2) 1 id 0 1) = 0 ∧
      sqmSuperchargeAdj (1 / 2) 1 id (sqmGroundSpinor (1 / 2) 1 id 0 1) = 0 ∧
      sqmHamiltonian (1 / 2) 1 id (sqmGroundSpinor (1 / 2) 1 id 0 1) = 0 := by
  have hm : (0 : ℝ) < 1 / 2 := by norm_num
  have hℏ : (1 : ℝ) ≠ 0 := one_ne_zero
  have hL : sqmLowerOp (1 / 2) 1 id harmonicGroundState = 0 :=
    sqmLowerOp_sqmGroundState_eq_zero hm hℏ continuous_id 0 1
  have hcoerc : ∀ x : ℝ, (1 : ℝ) * |x| - (1 / 2 : ℝ) ≤ ∫ t in (0 : ℝ)..x, (t : ℝ) := by
    intro x
    simp only [integral_id, zero_pow (by norm_num : 2 ≠ 0), sub_zero]
    nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  have hLp : MemLp harmonicGroundState 2 volume :=
    memLp_sqmGroundState_of_bilateral_coercive hm one_pos continuous_id 0 1 one_pos (1 / 2) hcoerc
  have hval : harmonicGroundState 0 = 1 := by simp
  have hne : harmonicGroundState 0 ≠ 0 := by rw [hval]; exact one_ne_zero
  have hQ := sqmSupercharge_groundState_eq_zero hm hℏ continuous_id 0 1
  have hH := sqmHamiltonian_groundState_eq_zero hm hℏ continuous_id 0 1
  exact ⟨hL, hLp, hval, hne, hQ.1, hQ.2, hH⟩

/-- Concrete $E = 2 \ne 0$ excited-state double-degeneracy witness for the harmonic superpotential
$W(x) = x$ at $m = 1/2$, $\hbar = 1$: $\psi_1(x) = x e^{-x^2/2} \in C^3 \cap L^2(\mathbb{R})$
satisfies $\mathcal{H}_+\psi_1 = 2\psi_1$, $\mathcal{L}\psi_1 = \psi_0 \in L^2(\mathbb{R})$,
$\mathcal{H}_-(\mathcal{L}\psi_1) = 2\mathcal{L}\psi_1$, and $(\psi_1, 0)^{\mathsf{T}},
(0, \mathcal{L}\psi_1)^{\mathsf{T}}$ are $\mathbb{C}$-linearly independent $E = 2$
eigenvectors of $\mathcal{H}$. -/
theorem harmonicExcitedState_witness (Λ : ℝ) :
    let Ψ₁ : ℝ → Fin 2 → ℂ := fun x ↦ fun | 0 => harmonicExcitedState x | 1 => 0
    let Ψ₂ : ℝ → Fin 2 → ℂ :=
      fun x ↦ fun | 0 => 0 | 1 => sqmLowerOp (1 / 2) 1 id harmonicExcitedState x
    ContDiff ℝ 3 harmonicExcitedState ∧
      MemLp harmonicExcitedState 2 volume ∧
      harmonicExcitedState ≠ 0 ∧
      sqmSchrodingerOp true (1 / 2) 1 id Λ harmonicExcitedState =
        (fun x ↦ (2 : ℂ) * harmonicExcitedState x) ∧
      sqmLowerOp (1 / 2) 1 id harmonicExcitedState = harmonicGroundState ∧
      MemLp (sqmLowerOp (1 / 2) 1 id harmonicExcitedState) 2 volume ∧
      sqmSchrodingerOp false (1 / 2) 1 id Λ (sqmLowerOp (1 / 2) 1 id harmonicExcitedState) =
        (fun x ↦ (2 : ℂ) * sqmLowerOp (1 / 2) 1 id harmonicExcitedState x) ∧
      (sqmHamiltonian (1 / 2) 1 id Ψ₁ = fun x i ↦ (2 : ℂ) * Ψ₁ x i) ∧
      (sqmHamiltonian (1 / 2) 1 id Ψ₂ = fun x i ↦ (2 : ℂ) * Ψ₂ x i) ∧
      LinearIndependent ℂ ![Ψ₁, Ψ₂] := by
  intro Ψ₁ Ψ₂
  have hm : (0 : ℝ) < 1 / 2 := by norm_num
  have hW : ContDiff ℝ 2 (id : ℝ → ℝ) := contDiff_id
  have hψ1_c3 : ContDiff ℝ 3 harmonicExcitedState := by
    rw [harmonicExcitedState_def]
    exact (Complex.ofRealCLM.contDiff.comp contDiff_id).mul harmonicGroundState_contDiff
  have hcont1 : Continuous harmonicExcitedState := hψ1_c3.continuous
  have hLp1 : MemLp harmonicExcitedState 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hcont1.aestronglyMeasurable]
    have hdom_int :
        Integrable (fun x : ℝ ↦ (2 * Real.exp (1 / 2)) * Real.exp (-(1 * |x|))) volume :=
      (integrable_exp_neg_mul_abs one_pos).const_mul (2 * Real.exp (1 / 2))
    refine hdom_int.mono' (hcont1.norm.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    have hnorm : ‖harmonicExcitedState x‖ ^ 2 = x ^ 2 * Real.exp (-(x ^ 2)) := by
      rw [harmonicExcitedState_apply, harmonicGroundState_eq_exp, norm_mul, mul_pow,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_exp]
      simp only [Complex.neg_re, Complex.ofReal_re, ← Real.exp_nat_mul]
      congr 2; ring
    rw [Real.norm_of_nonneg (sq_nonneg _), hnorm]
    have hpoly : x ^ 2 ≤ 2 * Real.exp (x ^ 2 / 2) := by
      linarith [Real.add_one_le_exp (x ^ 2 / 2)]
    have hcoerc : -(x ^ 2 / 2) ≤ 1 / 2 - 1 * |x| := by
      nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    calc
      x ^ 2 * Real.exp (-(x ^ 2))
          ≤ 2 * Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2)) :=
            mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ = 2 * Real.exp (-(x ^ 2 / 2)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ 2 * Real.exp (1 / 2 - 1 * |x|) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcoerc) (by norm_num)
      _ = (2 * Real.exp (1 / 2)) * Real.exp (-(1 * |x|)) := by
            rw [sub_eq_add_neg, Real.exp_add]; ring
  have hψ1_ne : harmonicExcitedState ≠ 0 := by
    intro h0
    have hx1 := congr_fun h0 1
    simp only [harmonicExcitedState_apply, harmonicGroundState_eq_exp, Complex.ofReal_one, one_mul,
      one_pow, Pi.zero_apply] at hx1
    exact Complex.exp_ne_zero _ hx1
  have hLψ1 : sqmLowerOp (1 / 2) 1 id harmonicExcitedState = harmonicGroundState := by
    ext x
    have hc : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := hasDerivAt_ofReal_id x
    have hg : HasDerivAt harmonicGroundState (-(x : ℂ) * harmonicGroundState x) x := by
      simpa [harmonicGroundState_def, show (2 : ℝ) * (1 / 2) = 1 by norm_num] using
        hasDerivAt_sqmGroundState (1 / 2) 1 continuous_id 0 1 x
    have hd : deriv harmonicExcitedState x =
        harmonicGroundState x - (x : ℂ) ^ 2 * harmonicGroundState x := by
      have hmul := (hc.mul hg).deriv
      change deriv harmonicExcitedState x = _ at hmul
      rw [hmul]
      ring
    simp only [sqmLowerOp_apply, hd, harmonicExcitedState_apply, id_eq,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.sqrt_one, div_one, Complex.ofReal_one, one_mul]
    ring
  have hplus1 : sqmPlusOp (1 / 2) 1 id harmonicExcitedState =
      fun x ↦ (2 : ℂ) * harmonicExcitedState x := by
    ext x
    simp only [sqmPlusOp_apply, hLψ1, sqmRaiseOp_apply, harmonicGroundState_deriv,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.sqrt_one, div_one, Complex.ofReal_one,
      id_eq, harmonicExcitedState_apply]
    ring
  have hsch1 : sqmSchrodingerOp true (1 / 2) 1 id Λ harmonicExcitedState =
      fun x ↦ (2 : ℂ) * harmonicExcitedState x := by
    ext x
    rw [← sqmPlusOp_eq_sqmSchrodingerOp hm differentiableAt_id
      ((hψ1_c3.of_le (by norm_num)).contDiffAt)]
    exact congr_fun hplus1 x
  have hiso := sqmSchrodingerOp_isospectral_and_double_degeneracy hm hW hψ1_c3
    (by norm_num : (2 : ℂ) ≠ 0) hψ1_ne hsch1
  have hLp0 : MemLp (sqmLowerOp (1 / 2) 1 id harmonicExcitedState) 2 volume := by
    rw [hLψ1]
    exact harmonicGroundState_witness.2.1
  exact ⟨hψ1_c3, hLp1, hψ1_ne, hsch1, hLψ1, hLp0, hiso.2.2.1, hiso.2.2.2.1, hiso.2.2.2.2.1,
    hiso.2.2.2.2.2⟩

end HarmonicWitness

end Papers.arxiv_2101_03922
