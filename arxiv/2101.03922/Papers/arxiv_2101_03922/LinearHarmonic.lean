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

public import PaperLib.Analysis.SpecialFunctions.HarmonicOscillator
public import Papers.arxiv_2101_03922.PlanarDiracSeparated
public import Papers.arxiv_2101_03922.SQMOperators
public import Papers.arxiv_2101_03922.SQMSpectrum

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Isochronous Potentials: Linear Landau-Gauge Harmonic Oscillator

This module formalizes Section 5.1 ("Isochronous potentials", linear vector potential) of Bijan
Bagchi and Rahul Ghosh, *Dirac Hamiltonian in a supersymmetric framework*
(`main.tex`, lines 281--299, Eqs. 5.1--5.3) under standard Lean
axioms.

A planar electron in the linear Landau-gauge vector potential $\vec{A} = (0, \lambda x + \mu, 0)$
gives rise to the affine superpotential $W(x) = \frac{\omega}{2} x + \kappa$ with
$\omega = 2 e \lambda / c$ and $\kappa = \hbar k + e \mu / c$, matching the SQM partner-potential
structure of Section 2 (Eq. 2.10) and the separated planar Dirac operators $\mathcal{K}_{22}$ and
$H_-$ of Section 4 (Eqs. 4.9 and 4.15). The resulting shifted harmonic oscillator Hamiltonian
$$H_{ho} = -\hbar^2 \partial^2 + \frac{\omega^2}{4}\left(x + \frac{2\kappa}{\omega}\right)^2
  - \frac{\hbar\omega}{2}$$
is diagonalized by shifted physicists' Hermite eigenfunctions on $\mathbb{R}$ with exact
eigenvalues $\mathcal{E}_n = \hbar \omega n$ ($n \in \mathbb{N}$), unit $L^2(\mathbb{R})$
orthonormality, and an unbroken SQM ground state annihilated by $\mathcal{L}$.

## Main declarations

- `Papers.arxiv_2101_03922.linearVectorPot`, `Papers.arxiv_2101_03922.linearFreq`,
  `Papers.arxiv_2101_03922.linearShift`, `Papers.arxiv_2101_03922.linearSuperpot`,
  `Papers.arxiv_2101_03922.linearSuperpot_eq_planar`,
  `Papers.arxiv_2101_03922.sqmPartnerPot_linearSuperpot`: linear Landau-gauge potential,
  frequency/shift parameters, affine superpotential, and SQM partner-potential identities.
- `Papers.arxiv_2101_03922.linearHarmonicOp`,
  `Papers.arxiv_2101_03922.linearHarmonicOp_eq_sqmSchrodingerOp`,
  `Papers.arxiv_2101_03922.planarSchrodingerMinusOp_linearVectorPot`,
  `Papers.arxiv_2101_03922.planarQuasiK22_linearVectorPot_planeWave`: shifted harmonic
  oscillator Hamiltonian $H_{ho}$ and operator bridges to $\mathcal{H}_+$, $H_-$, and
  $\mathcal{K}_{22}$.
- `Papers.arxiv_2101_03922.linearHarmonicEigenfun`,
  `Papers.arxiv_2101_03922.linearHarmonicEigenfunℂ`,
  `Papers.arxiv_2101_03922.linearHarmonicEigenfun_eq_physicistsHermite`,
  `Papers.arxiv_2101_03922.contDiff_linearHarmonicEigenfunℂ`,
  `Papers.arxiv_2101_03922.linearHarmonicOp_eigenfun`,
  `Papers.arxiv_2101_03922.linearHarmonicOp_eigenfun_hbar_one`,
  `Papers.arxiv_2101_03922.planarSchrodingerMinusOp_linearVectorPot_eigenfun`,
  `Papers.arxiv_2101_03922.planarQuasiK22_linearVectorPot_eigenfun`,
  `Papers.arxiv_2101_03922.integral_linearHarmonicEigenfun_mul`,
  `Papers.arxiv_2101_03922.integral_linearHarmonicEigenfun_sq`,
  `Papers.arxiv_2101_03922.memLp_linearHarmonicEigenfunℂ`,
  `Papers.arxiv_2101_03922.linearHarmonicEigenfunℂ_ne_zero`,
  `Papers.arxiv_2101_03922.linearHarmonic_groundState_eq_sqmGroundState`: shifted Hermite
  eigenfunctions, smoothness, exact spectrum $\hbar \omega n$, $L^2(\mathbb{R})$ orthonormality,
  and unbroken SQM ground-state identification.
- `Papers.arxiv_2101_03922.erratum_linearHarmonic_eigenvalue_hbar`: compiling counterexample
  to the $\hbar$-omitted eigenvalue formula $\mathcal{E}_n = \omega n$ at $\hbar = 2$.

## Source correspondence

Corresponds to `main.tex` Section 5 (lines 281--299):
- Eq. (5.1) (line 286): `linearVectorPot`.
- Eq. (5.2) (lines 291--293): `linearFreq`, `linearShift`, `linearSuperpot`,
  `linearSuperpot_eq_planar`, `sqmPartnerPot_linearSuperpot`.
- Eq. (5.3) (lines 296--297): `linearHarmonicOp`, `linearHarmonicOp_eq_sqmSchrodingerOp`,
  `planarSchrodingerMinusOp_linearVectorPot`, `planarQuasiK22_linearVectorPot_planeWave`.
- Line 298: `linearHarmonicEigenfun`, `linearHarmonicEigenfunℂ`,
  `linearHarmonicEigenfun_eq_physicistsHermite`, `linearHarmonicOp_eigenfun`,
  `linearHarmonicOp_eigenfun_hbar_one`, `integral_linearHarmonicEigenfun_mul`,
  `integral_linearHarmonicEigenfun_sq`, `memLp_linearHarmonicEigenfunℂ`,
  `linearHarmonic_groundState_eq_sqmGroundState`.

## Formalization Notes

1. **Erratum 5.1** (`main.tex` line 298): Eq. (5.3) retains $\hbar$ explicitly in
   $H_{ho} = -\hbar^2\partial^2 + \frac{\omega^2}{4}(x + 2\kappa/\omega)^2 -
   \frac{\hbar\omega}{2}$, whose eigenvalues are $\mathcal{E}_n = \hbar\omega n$, whereas line 298
   writes $\mathcal{E}_n = \omega n$ (valid only at $\hbar = 1$). Disproved at $\hbar = 2,
   \omega = 1, \kappa = 0, n = 1$ in
   `Papers.arxiv_2101_03922.erratum_linearHarmonic_eigenvalue_hbar` and proved in general in
   `Papers.arxiv_2101_03922.linearHarmonicOp_eigenfun` (with the $\hbar = 1$ specialization in
   `Papers.arxiv_2101_03922.linearHarmonicOp_eigenfun_hbar_one`).
-/

public section

open MeasureTheory PaperLib

namespace Papers.arxiv_2101_03922

section LinearPotential

/-- Linear Landau-gauge magnetic vector potential component $A_y(x) = \lambda x + \mu$. -/
def linearVectorPot (lam μ x : ℝ) : ℝ :=
  lam * x + μ

/-- Definitional expansion of `linearVectorPot`. -/
lemma linearVectorPot_def (lam μ : ℝ) :
    linearVectorPot lam μ = fun x ↦ lam * x + μ :=
  funext fun x ↦ linearVectorPot.eq_1 lam μ x

/-- Pointwise evaluation of `linearVectorPot`. -/
@[simp, grind =] lemma linearVectorPot_apply (lam μ x : ℝ) :
    linearVectorPot lam μ x = lam * x + μ :=
  linearVectorPot.eq_1 lam μ x

/-- Cyclotron frequency parameter $\omega = \frac{2 e \lambda}{c}$ associated with the linear
Landau-gauge potential $A_y(x) = \lambda x + \mu$. -/
noncomputable def linearFreq (e c lam : ℝ) : ℝ :=
  2 * e * lam / c

/-- Definitional expansion of `linearFreq`. -/
lemma linearFreq_def :
    linearFreq = fun e c lam ↦ 2 * e * lam / c :=
  funext fun e ↦ funext fun c ↦ funext fun lam ↦ linearFreq.eq_1 e c lam

/-- Pointwise evaluation of `linearFreq`. -/
@[simp, grind =] lemma linearFreq_apply (e c lam : ℝ) :
    linearFreq e c lam = 2 * e * lam / c :=
  linearFreq.eq_1 e c lam

/-- Momentum-offset parameter $\kappa = \hbar k + \frac{e \mu}{c}$ associated with the linear
Landau-gauge potential $A_y(x) = \lambda x + \mu$. -/
noncomputable def linearShift (ℏ k e c μ : ℝ) : ℝ :=
  ℏ * k + e * μ / c

/-- Definitional expansion of `linearShift`. -/
lemma linearShift_def :
    linearShift = fun ℏ k e c μ ↦ ℏ * k + e * μ / c :=
  funext fun ℏ ↦ funext fun k ↦ funext fun e ↦ funext fun c ↦ funext fun μ ↦
    linearShift.eq_1 ℏ k e c μ

/-- Pointwise evaluation of `linearShift`. -/
@[simp, grind =] lemma linearShift_apply (ℏ k e c μ : ℝ) :
    linearShift ℏ k e c μ = ℏ * k + e * μ / c :=
  linearShift.eq_1 ℏ k e c μ

/-- Affine harmonic-oscillator superpotential $W(x) = \frac{\omega}{2} x + \kappa$. -/
noncomputable def linearSuperpot (ω κ x : ℝ) : ℝ :=
  (ω / 2) * x + κ

/-- Definitional expansion of `linearSuperpot`. -/
lemma linearSuperpot_def (ω κ : ℝ) :
    linearSuperpot ω κ = fun x ↦ (ω / 2) * x + κ :=
  funext fun x ↦ linearSuperpot.eq_1 ω κ x

/-- Pointwise evaluation of `linearSuperpot`. -/
@[simp, grind =] lemma linearSuperpot_apply (ω κ x : ℝ) :
    linearSuperpot ω κ x = (ω / 2) * x + κ :=
  linearSuperpot.eq_1 ω κ x

/-- Derivative of the linear Landau-gauge vector potential: $A_y'(x) = \lambda$. -/
lemma deriv_linearVectorPot (lam μ x : ℝ) :
    deriv (linearVectorPot lam μ) x = lam := by
  have h : HasDerivAt (linearVectorPot lam μ) lam x := by
    rw [linearVectorPot_def]
    simpa using ((hasDerivAt_id x).const_mul lam).add_const μ
  exact h.deriv

/-- Derivative of the affine superpotential: $W'(x) = \frac{\omega}{2}$. -/
lemma deriv_linearSuperpot (ω κ x : ℝ) :
    deriv (linearSuperpot ω κ) x = ω / 2 := by
  have h : HasDerivAt (linearSuperpot ω κ) (ω / 2) x := by
    rw [linearSuperpot_def]
    simpa using ((hasDerivAt_id x).const_mul (ω / 2)).add_const κ
  exact h.deriv

/-- Continuity of the affine superpotential $W(x) = \frac{\omega}{2} x + \kappa$. -/
lemma continuous_linearSuperpot (ω κ : ℝ) : Continuous (linearSuperpot ω κ) := by
  rw [linearSuperpot_def]
  exact (continuous_const.mul continuous_id).add continuous_const

/-- Identification of the affine superpotential $W(x) = \frac{\omega}{2} x + \kappa$ with the
planar Dirac magnetic superpotential $\hbar k + \frac{e}{c} A_y(x)$ for $A_y(x) = \lambda x + \mu$
whenever $c \ne 0$. -/
theorem linearSuperpot_eq_planar {e c lam ℏ k μ : ℝ} (hc : c ≠ 0) (x : ℝ) :
    linearSuperpot (linearFreq e c lam) (linearShift ℏ k e c μ) x =
      ℏ * k + e * linearVectorPot lam μ x / c := by
  simp only [linearSuperpot_apply, linearFreq_apply, linearShift_apply, linearVectorPot_apply]
  field_simp [hc]
  ring

/-- Supersymmetric partner potentials $V_\pm(x)$ at $m = \frac{1}{2}$ and $\Lambda = 0$ for the
affine superpotential $W(x) = \frac{\omega}{2} x + \kappa$ ($\omega \ne 0$):
$V_\pm(x) = \frac{\omega^2}{4}\left(x + \frac{2\kappa}{\omega}\right)^2 \mp
\frac{\hbar\omega}{2}$. -/
theorem sqmPartnerPot_linearSuperpot {ω : ℝ} (hω : ω ≠ 0) (ℏ κ x : ℝ) :
    sqmPartnerPot true (1 / 2) ℏ (linearSuperpot ω κ) 0 x =
        (ω ^ 2 / 4) * (x + 2 * κ / ω) ^ 2 - ℏ * ω / 2 ∧
      sqmPartnerPot false (1 / 2) ℏ (linearSuperpot ω κ) 0 x =
        (ω ^ 2 / 4) * (x + 2 * κ / ω) ^ 2 + ℏ * ω / 2 := by
  have hsqrt : Real.sqrt (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  constructor
  · rw [sqmPartnerPot_true, linearSuperpot_apply, deriv_linearSuperpot, hsqrt]
    field_simp [hω]
    ring
  · rw [sqmPartnerPot_false, linearSuperpot_apply, deriv_linearSuperpot, hsqrt]
    field_simp [hω]
    ring

end LinearPotential

section HarmonicHamiltonian

/-- Shifted harmonic oscillator Hamiltonian operator
$H_{ho}\psi(x) = -\hbar^2 \psi''(x) + \left(\frac{\omega^2}{4}
\left(x + \frac{2\kappa}{\omega}\right)^2 - \frac{\hbar\omega}{2}\right)\psi(x)$. -/
noncomputable def linearHarmonicOp (ℏ ω κ : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((ℏ ^ 2 : ℝ) : ℂ) * deriv (deriv ψ) x +
    (((ω ^ 2 / 4) * (x + 2 * κ / ω) ^ 2 - ℏ * ω / 2 : ℝ) : ℂ) * ψ x

/-- Definitional expansion of `linearHarmonicOp`. -/
lemma linearHarmonicOp_def (ℏ ω κ : ℝ) :
    linearHarmonicOp ℏ ω κ = fun ψ x ↦
      -((ℏ ^ 2 : ℝ) : ℂ) * deriv (deriv ψ) x +
        (((ω ^ 2 / 4) * (x + 2 * κ / ω) ^ 2 - ℏ * ω / 2 : ℝ) : ℂ) * ψ x :=
  funext fun ψ ↦ funext fun x ↦ linearHarmonicOp.eq_1 ℏ ω κ ψ x

/-- Pointwise evaluation of `linearHarmonicOp`. -/
@[simp, grind =] lemma linearHarmonicOp_apply (ℏ ω κ : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    linearHarmonicOp ℏ ω κ ψ x =
      -((ℏ ^ 2 : ℝ) : ℂ) * deriv (deriv ψ) x +
        (((ω ^ 2 / 4) * (x + 2 * κ / ω) ^ 2 - ℏ * ω / 2 : ℝ) : ℂ) * ψ x :=
  linearHarmonicOp.eq_1 ℏ ω κ ψ x

/-- Identification of `linearHarmonicOp` with the upper SQM Schrödinger operator
$\mathcal{H}_+$ at $m = \frac{1}{2}$, $\Lambda = 0$, and $W(x) = \frac{\omega}{2} x + \kappa$
whenever $\omega \ne 0$. -/
theorem linearHarmonicOp_eq_sqmSchrodingerOp {ω : ℝ} (hω : ω ≠ 0) (ℏ κ : ℝ)
    (ψ : ℝ → ℂ) (x : ℝ) :
    linearHarmonicOp ℏ ω κ ψ x =
      sqmSchrodingerOp true (1 / 2) ℏ (linearSuperpot ω κ) 0 ψ x := by
  have hpot := (sqmPartnerPot_linearSuperpot hω ℏ κ x).1
  have h2m : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
  have hit : iteratedDeriv 2 ψ x = deriv (deriv ψ) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [linearHarmonicOp_apply, sqmSchrodingerOp_apply, hpot, h2m, div_one, hit]
  simp

/-- Bridge from the disentangled lower planar Schrödinger operator $H_-$ with linear vector
potential $A_y(x) = \lambda x + \mu$ to the harmonic oscillator Hamiltonian $H_{ho}$:
$H_- \psi(x) = c^2 H_{ho} \psi(x)$ whenever $c \ne 0$ and $e \lambda \ne 0$. -/
theorem planarSchrodingerMinusOp_linearVectorPot {e c lam : ℝ} (hc : c ≠ 0) (hel : e * lam ≠ 0)
    (ℏ k μ : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    planarSchrodingerMinusOp e c ℏ k (linearVectorPot lam μ) ψ x =
      ((c ^ 2 : ℝ) : ℂ) *
        linearHarmonicOp ℏ (linearFreq e c lam) (linearShift ℏ k e c μ) ψ x := by
  have he : e ≠ 0 := left_ne_zero_of_mul hel
  have hlam : lam ≠ 0 := right_ne_zero_of_mul hel
  have hpot_eq :
      (c * ℏ * k + e * linearVectorPot lam μ x) ^ 2 -
          e * c * ℏ * deriv (linearVectorPot lam μ) x =
        c ^ 2 * ((linearFreq e c lam ^ 2 / 4) *
          (x + 2 * linearShift ℏ k e c μ / linearFreq e c lam) ^ 2 -
            ℏ * linearFreq e c lam / 2) := by
    rw [linearVectorPot_apply, deriv_linearVectorPot, linearFreq_apply, linearShift_apply]
    field_simp [hc, he, hlam]
    ring
  simp only [planarSchrodingerMinusOp_apply, linearHarmonicOp_apply]
  rw [hpot_eq]
  push_cast
  ring

/-- Bridge from the planar Dirac quasi-Hamiltonian component $\mathcal{K}_{22}$ (at constant
scalar potential $S \equiv S_0$ and $\gamma = 0$) acting on a plane wave $e^{iky}\psi(x)$ in the
linear vector potential $A_y(x) = \lambda x + \mu$ to the shifted harmonic oscillator Hamiltonian
$H_{ho}$:
$\mathcal{K}_{22}(e^{iky}\psi)(x, y) = e^{iky}\left(v_F^2 H_{ho}\psi(x) + (S_0^2 + \delta)\psi(x)
\right)$ whenever $c \ne 0$ and $e \lambda \ne 0$. -/
theorem planarQuasiK22_linearVectorPot_planeWave {vF e c lam : ℝ} (hc : c ≠ 0) (hel : e * lam ≠ 0)
    (ℏ k S₀ μ δ : ℝ) (ψ : ℝ → ℂ) (x y : ℝ) :
    planarQuasiK22 vF e c ℏ (fun _ ↦ S₀) (linearVectorPot lam μ) 0 δ
        (fun u v ↦ Complex.exp (Complex.I * (k : ℂ) * (v : ℂ)) * ψ u) x y =
      Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) *
        (((vF ^ 2 : ℝ) : ℂ) *
            linearHarmonicOp ℏ (linearFreq e c lam) (linearShift ℏ k e c μ) ψ x +
          ((S₀ ^ 2 + δ : ℝ) : ℂ) * ψ x) := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  rw [planarQuasiK22_planeWave_eq_schrodingerMinus hc,
    planarSchrodingerMinusOp_linearVectorPot hc hel]
  have hscale : ((vF / c : ℝ) : ℂ) ^ 2 * ((c ^ 2 : ℝ) : ℂ) = ((vF ^ 2 : ℝ) : ℂ) := by
    push_cast
    field_simp [hcC]
  rw [← mul_assoc (((vF / c : ℝ) : ℂ) ^ 2), hscale]

end HarmonicHamiltonian

section HarmonicSpectrum

private lemma rpow_sq_half {a : ℝ} (ha : 0 ≤ a) : (a ^ 2) ^ (1 / 2 : ℝ) = a := by
  rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha]
  norm_num

private lemma rpow_sq_quarter {a : ℝ} (ha : 0 ≤ a) : (a ^ 2) ^ (1 / 4 : ℝ) = Real.sqrt a := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast a 2, ← Real.rpow_mul ha]
  norm_num

private lemma rpow_sq_eighth {a : ℝ} (ha : 0 ≤ a) :
    (a ^ 2) ^ (1 / 8 : ℝ) = a ^ (1 / 4 : ℝ) := by
  rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha]
  norm_num

/-- Real-valued $n$-th shifted harmonic oscillator eigenfunction associated with $H_{ho}$,
obtained by shifting and rescaling `Real.harmonicOscillatorEigenfun` with stiffness parameter
$\alpha = \left(\frac{\omega}{2\hbar}\right)^2$ and center $-\frac{2\kappa}{\omega}$. -/
noncomputable def linearHarmonicEigenfun (ℏ ω κ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.harmonicOscillatorEigenfun ((ω / (2 * ℏ)) ^ 2) n (x + 2 * κ / ω)

/-- Definitional expansion of `linearHarmonicEigenfun`. -/
lemma linearHarmonicEigenfun_def (ℏ ω κ : ℝ) (n : ℕ) :
    linearHarmonicEigenfun ℏ ω κ n = fun x ↦
      Real.harmonicOscillatorEigenfun ((ω / (2 * ℏ)) ^ 2) n (x + 2 * κ / ω) :=
  funext fun x ↦ linearHarmonicEigenfun.eq_1 ℏ ω κ n x

/-- Pointwise evaluation of `linearHarmonicEigenfun`. -/
@[simp, grind =] lemma linearHarmonicEigenfun_apply (ℏ ω κ : ℝ) (n : ℕ) (x : ℝ) :
    linearHarmonicEigenfun ℏ ω κ n x =
      Real.harmonicOscillatorEigenfun ((ω / (2 * ℏ)) ^ 2) n (x + 2 * κ / ω) :=
  linearHarmonicEigenfun.eq_1 ℏ ω κ n x

/-- Complexified $n$-th shifted harmonic oscillator eigenfunction
$\psi_n : \mathbb{R} \to \mathbb{C}$ associated with $H_{ho}$. -/
noncomputable def linearHarmonicEigenfunℂ (ℏ ω κ : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  (linearHarmonicEigenfun ℏ ω κ n x : ℂ)

/-- Definitional expansion of `linearHarmonicEigenfunℂ`. -/
lemma linearHarmonicEigenfunℂ_def (ℏ ω κ : ℝ) (n : ℕ) :
    linearHarmonicEigenfunℂ ℏ ω κ n = fun x ↦ (linearHarmonicEigenfun ℏ ω κ n x : ℂ) :=
  funext fun x ↦ linearHarmonicEigenfunℂ.eq_1 ℏ ω κ n x

/-- Pointwise evaluation of `linearHarmonicEigenfunℂ`. -/
@[simp, grind =] lemma linearHarmonicEigenfunℂ_apply (ℏ ω κ : ℝ) (n : ℕ) (x : ℝ) :
    linearHarmonicEigenfunℂ ℏ ω κ n x = (linearHarmonicEigenfun ℏ ω κ n x : ℂ) :=
  linearHarmonicEigenfunℂ.eq_1 ℏ ω κ n x

/-- Explicit representation of `linearHarmonicEigenfun` in terms of `Polynomial.physicistsHermite`
and the shifted Gaussian for $\hbar > 0$ and $\omega > 0$:
$\psi_n(x) = (2^n n! \sqrt{\pi})^{-1/2}\left(\frac{\omega}{2\hbar}\right)^{1/4}
\exp\!\left(-\frac{\omega}{4\hbar}\left(x + \frac{2\kappa}{\omega}\right)^2\right)
H_n\!\left(\sqrt{\frac{\omega}{2\hbar}}\left(x + \frac{2\kappa}{\omega}\right)\right)$. -/
theorem linearHarmonicEigenfun_eq_physicistsHermite {ℏ ω : ℝ} (hℏ : 0 < ℏ) (hω : 0 < ω)
    (κ : ℝ) (n : ℕ) (x : ℝ) :
    linearHarmonicEigenfun ℏ ω κ n x =
      (2 ^ n * (n.factorial : ℝ) * Real.sqrt Real.pi) ^ (-1 / 2 : ℝ) *
        (ω / (2 * ℏ)) ^ (1 / 4 : ℝ) *
        Real.exp (-(ω / (4 * ℏ) * (x + 2 * κ / ω) ^ 2)) *
        Polynomial.aeval (Real.sqrt (ω / (2 * ℏ)) * (x + 2 * κ / ω))
          (Polynomial.physicistsHermite n) := by
  have ha : 0 < ω / (2 * ℏ) := by positivity
  have hα : 0 < (ω / (2 * ℏ)) ^ 2 := by positivity
  rw [linearHarmonicEigenfun_apply, Real.harmonicOscillatorEigenfun_eq_physicistsHermite hα,
    rpow_sq_eighth ha.le, rpow_sq_half ha.le, rpow_sq_quarter ha.le]
  congr 2
  congr 1
  ring

/-- Every real-valued shifted harmonic oscillator eigenfunction is smooth ($C^\infty$). -/
theorem contDiff_linearHarmonicEigenfun (ℏ ω κ : ℝ) (n : ℕ) :
    ContDiff ℝ ⊤ (linearHarmonicEigenfun ℏ ω κ n) := by
  rw [linearHarmonicEigenfun_def]
  exact (Real.contDiff_harmonicOscillatorEigenfun ((ω / (2 * ℏ)) ^ 2) n).comp
    (contDiff_id.add contDiff_const)

/-- Every complexified shifted harmonic oscillator eigenfunction is smooth ($C^\infty$). -/
theorem contDiff_linearHarmonicEigenfunℂ (ℏ ω κ : ℝ) (n : ℕ) :
    ContDiff ℝ ⊤ (linearHarmonicEigenfunℂ ℏ ω κ n) := by
  rw [linearHarmonicEigenfunℂ_def]
  exact Complex.ofRealCLM.contDiff.comp (contDiff_linearHarmonicEigenfun ℏ ω κ n)

private lemma deriv_ofReal_smooth {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x : ℝ) :
    deriv (fun u : ℝ ↦ (f u : ℂ)) x = ((deriv f x : ℝ) : ℂ) :=
  (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hf x).hasDerivAt).deriv

private lemma deriv2_linearHarmonicEigenfunℂ (ℏ ω κ : ℝ) (n : ℕ) (x : ℝ) :
    deriv (deriv (linearHarmonicEigenfunℂ ℏ ω κ n)) x =
      ((deriv (deriv (Real.harmonicOscillatorEigenfun ((ω / (2 * ℏ)) ^ 2) n))
        (x + 2 * κ / ω) : ℝ) : ℂ) := by
  set α : ℝ := (ω / (2 * ℏ)) ^ 2
  set a : ℝ := 2 * κ / ω
  have hf_cd : ContDiff ℝ ⊤ (linearHarmonicEigenfun ℏ ω κ n) :=
    contDiff_linearHarmonicEigenfun ℏ ω κ n
  have hf_diff : Differentiable ℝ (linearHarmonicEigenfun ℏ ω κ n) :=
    hf_cd.differentiable (by simp)
  have hf'_diff : Differentiable ℝ (deriv (linearHarmonicEigenfun ℏ ω κ n)) :=
    ((hf_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ ⊤)).deriv').differentiable one_ne_zero
  have hd1_ℂ : deriv (linearHarmonicEigenfunℂ ℏ ω κ n) =
      fun u ↦ ((deriv (linearHarmonicEigenfun ℏ ω κ n) u : ℝ) : ℂ) := by
    ext u
    rw [linearHarmonicEigenfunℂ_def]
    exact deriv_ofReal_smooth hf_diff u
  have hd2_ℂ : deriv (deriv (linearHarmonicEigenfunℂ ℏ ω κ n)) x =
      ((deriv (deriv (linearHarmonicEigenfun ℏ ω κ n)) x : ℝ) : ℂ) := by
    rw [hd1_ℂ]
    exact deriv_ofReal_smooth hf'_diff x
  have hd1_ℝ : deriv (linearHarmonicEigenfun ℏ ω κ n) =
      fun u ↦ deriv (Real.harmonicOscillatorEigenfun α n) (u + a) := by
    ext u
    rw [linearHarmonicEigenfun_def]
    exact deriv_comp_add_const (Real.harmonicOscillatorEigenfun α n) a u
  have hd2_ℝ : deriv (deriv (linearHarmonicEigenfun ℏ ω κ n)) x =
      deriv (deriv (Real.harmonicOscillatorEigenfun α n)) (x + a) := by
    rw [hd1_ℝ]
    exact deriv_comp_add_const (deriv (Real.harmonicOscillatorEigenfun α n)) a x
  rw [hd2_ℂ, hd2_ℝ]

/-- **Exact eigenvalue equation for $H_{ho}$.** For $\hbar > 0$, $\omega > 0$, $\kappa \in
\mathbb{R}$, and $n \in \mathbb{N}$, the shifted Hermite eigenfunction $\psi_n$ satisfies
$H_{ho}\psi_n(x) = \hbar \omega n\,\psi_n(x)$ pointwise on $\mathbb{R}$. -/
theorem linearHarmonicOp_eigenfun {ℏ ω : ℝ} (hℏ : 0 < ℏ) (hω : 0 < ω) (κ : ℝ) (n : ℕ) (x : ℝ) :
    linearHarmonicOp ℏ ω κ (linearHarmonicEigenfunℂ ℏ ω κ n) x =
      ((ℏ * ω * (n : ℝ) : ℝ) : ℂ) * linearHarmonicEigenfunℂ ℏ ω κ n x := by
  set α : ℝ := (ω / (2 * ℏ)) ^ 2
  set ζ : ℝ := x + 2 * κ / ω
  have ha : 0 < ω / (2 * ℏ) := by positivity
  have hα : 0 < α := by positivity
  have hode := Real.harmonicOscillatorEigenfun_ode hα n ζ
  rw [Real.harmonicOscillatorEigenvalue_def, rpow_sq_half ha.le] at hode
  have hreal :
      -(ℏ ^ 2) * deriv (deriv (Real.harmonicOscillatorEigenfun α n)) ζ +
          ((ω ^ 2 / 4) * ζ ^ 2 - ℏ * ω / 2) * Real.harmonicOscillatorEigenfun α n ζ =
        (ℏ * ω * (n : ℝ)) * Real.harmonicOscillatorEigenfun α n ζ := by
    have hscaled := congrArg (ℏ ^ 2 * ·) hode
    have hcoeff1 : ℏ ^ 2 * α = ω ^ 2 / 4 := by
      dsimp only [α]
      field_simp [hℏ.ne']
      ring
    have hcoeff2 : ℏ ^ 2 * (ω / (2 * ℏ) * (2 * (n : ℝ) + 1)) =
        ℏ * ω * (n : ℝ) + ℏ * ω / 2 := by
      field_simp [hℏ.ne']
    linear_combination hscaled -
      (ζ ^ 2 * Real.harmonicOscillatorEigenfun α n ζ) * hcoeff1 +
      (Real.harmonicOscillatorEigenfun α n ζ) * hcoeff2
  rw [linearHarmonicOp_apply, deriv2_linearHarmonicEigenfunℂ, linearHarmonicEigenfunℂ_apply,
    linearHarmonicEigenfun_apply]
  exact_mod_cast hreal

/-- Natural-units specialization ($\hbar = 1$): for $\omega > 0$, $\kappa \in \mathbb{R}$, and
$n \in \mathbb{N}$, $H_{ho}\psi_n(x) = \omega n\,\psi_n(x)$. -/
theorem linearHarmonicOp_eigenfun_hbar_one {ω : ℝ} (hω : 0 < ω) (κ : ℝ) (n : ℕ) (x : ℝ) :
    linearHarmonicOp 1 ω κ (linearHarmonicEigenfunℂ 1 ω κ n) x =
      ((ω * (n : ℝ) : ℝ) : ℂ) * linearHarmonicEigenfunℂ 1 ω κ n x := by
  simpa only [one_mul] using linearHarmonicOp_eigenfun one_pos hω κ n x

/-- Exact Landau-level eigenfunctions of the disentangled lower planar Schrödinger operator $H_-$
for the linear Landau-gauge vector potential $A_y(x) = \lambda x + \mu$: when $c \ne 0$,
$\hbar > 0$, and $\omega = \frac{2 e \lambda}{c} > 0$, the shifted Hermite states satisfy
$H_- \psi_n(x) = 2 e c \lambda \hbar n\,\psi_n(x)$. -/
theorem planarSchrodingerMinusOp_linearVectorPot_eigenfun {e c lam ℏ : ℝ}
    (hc : c ≠ 0) (hℏ : 0 < ℏ) (hω : 0 < linearFreq e c lam) (k μ : ℝ) (n : ℕ) (x : ℝ) :
    planarSchrodingerMinusOp e c ℏ k (linearVectorPot lam μ)
        (linearHarmonicEigenfunℂ ℏ (linearFreq e c lam) (linearShift ℏ k e c μ) n) x =
      ((2 * e * c * lam * ℏ * (n : ℝ) : ℝ) : ℂ) *
        linearHarmonicEigenfunℂ ℏ (linearFreq e c lam) (linearShift ℏ k e c μ) n x := by
  have hel : e * lam ≠ 0 := by
    intro h0
    have hfreq : linearFreq e c lam = 0 := by
      rw [linearFreq_apply, mul_assoc, h0, mul_zero, zero_div]
    exact hω.ne' hfreq
  rw [planarSchrodingerMinusOp_linearVectorPot hc hel, linearHarmonicOp_eigenfun hℏ hω,
    ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_mul, linearFreq_apply]
  congr 1
  field_simp [hc]

/-- Exact plane-wave Landau-level eigenfunctions of the planar Dirac quasi-Hamiltonian block
$\mathcal{K}_{22}$ (at constant scalar potential $S \equiv S_0$ and $\gamma = 0$) for the linear
vector potential $A_y(x) = \lambda x + \mu$. -/
theorem planarQuasiK22_linearVectorPot_eigenfun {vF e c lam ℏ : ℝ}
    (hc : c ≠ 0) (hℏ : 0 < ℏ) (hω : 0 < linearFreq e c lam) (k S₀ μ δ : ℝ) (n : ℕ) (x y : ℝ) :
    let ψ := linearHarmonicEigenfunℂ ℏ (linearFreq e c lam) (linearShift ℏ k e c μ) n
    planarQuasiK22 vF e c ℏ (fun _ ↦ S₀) (linearVectorPot lam μ) 0 δ
        (fun u v ↦ Complex.exp (Complex.I * (k : ℂ) * (v : ℂ)) * ψ u) x y =
      ((vF ^ 2 * (ℏ * linearFreq e c lam * (n : ℝ)) + S₀ ^ 2 + δ : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) * ψ x) := by
  intro ψ
  have hel : e * lam ≠ 0 := by
    intro h0
    have hfreq : linearFreq e c lam = 0 := by
      rw [linearFreq_apply, mul_assoc, h0, mul_zero, zero_div]
    exact hω.ne' hfreq
  rw [planarQuasiK22_linearVectorPot_planeWave hc hel, linearHarmonicOp_eigenfun hℏ hω]
  push_cast
  ring

/-- **$L^2(\mathbb{R})$-orthonormality** of the shifted harmonic oscillator eigenfunctions:
for $\hbar > 0$, $\omega > 0$, and $\kappa \in \mathbb{R}$,
$\int_{\mathbb{R}} \psi_j(x)\psi_k(x)\,dx = \delta_{jk}$. -/
theorem integral_linearHarmonicEigenfun_mul {ℏ ω : ℝ} (hℏ : 0 < ℏ) (hω : 0 < ω) (κ : ℝ)
    (j k : ℕ) :
    ∫ x : ℝ, linearHarmonicEigenfun ℏ ω κ j x * linearHarmonicEigenfun ℏ ω κ k x =
      if j = k then 1 else 0 := by
  have hα : 0 < (ω / (2 * ℏ)) ^ 2 := by positivity
  simp only [linearHarmonicEigenfun_apply]
  rw [integral_add_right_eq_self
    (fun u : ℝ ↦ Real.harmonicOscillatorEigenfun ((ω / (2 * ℏ)) ^ 2) j u *
      Real.harmonicOscillatorEigenfun ((ω / (2 * ℏ)) ^ 2) k u) (2 * κ / ω)]
  exact Real.integral_harmonicOscillatorEigenfun_mul hα j k

/-- Unit $L^2(\mathbb{R})$ normalization of every shifted harmonic oscillator eigenfunction:
$\int_{\mathbb{R}} \psi_n(x)^2\,dx = 1$ for $\hbar > 0$ and $\omega > 0$. -/
theorem integral_linearHarmonicEigenfun_sq {ℏ ω : ℝ} (hℏ : 0 < ℏ) (hω : 0 < ω) (κ : ℝ)
    (n : ℕ) :
    ∫ x : ℝ, (linearHarmonicEigenfun ℏ ω κ n x) ^ 2 = 1 := by
  simpa only [pow_two, ite_true] using integral_linearHarmonicEigenfun_mul hℏ hω κ n n

/-- Square-integrability of every complexified shifted harmonic oscillator eigenfunction in
$L^2(\mathbb{R}, \mathbb{C})$ for $\hbar > 0$ and $\omega > 0$. -/
theorem memLp_linearHarmonicEigenfunℂ {ℏ ω : ℝ} (hℏ : 0 < ℏ) (hω : 0 < ω) (κ : ℝ) (n : ℕ) :
    MemLp (linearHarmonicEigenfunℂ ℏ ω κ n) 2 volume := by
  have hα : 0 < (ω / (2 * ℏ)) ^ 2 := by positivity
  have hcont : Continuous (linearHarmonicEigenfunℂ ℏ ω κ n) :=
    (contDiff_linearHarmonicEigenfunℂ ℏ ω κ n).continuous
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  have hint : Integrable
      (fun x : ℝ ↦
        Real.harmonicOscillatorEigenfun ((ω / (2 * ℏ)) ^ 2) n (x + 2 * κ / ω) *
          Real.harmonicOscillatorEigenfun ((ω / (2 * ℏ)) ^ 2) n (x + 2 * κ / ω)) volume :=
    (Real.integrable_harmonicOscillatorEigenfun_mul hα n n).comp_add_right (2 * κ / ω)
  refine hint.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [linearHarmonicEigenfunℂ_apply, linearHarmonicEigenfun_apply, pow_two]

/-- Every shifted harmonic oscillator eigenfunction is nonzero for $\hbar > 0$ and
$\omega > 0$. -/
theorem linearHarmonicEigenfunℂ_ne_zero {ℏ ω : ℝ} (hℏ : 0 < ℏ) (hω : 0 < ω) (κ : ℝ) (n : ℕ) :
    linearHarmonicEigenfunℂ ℏ ω κ n ≠ 0 := by
  intro h0
  have hreal0 : ∀ x : ℝ, linearHarmonicEigenfun ℏ ω κ n x = 0 := fun x ↦ by
    have hx := congr_fun h0 x
    simpa [linearHarmonicEigenfunℂ_apply] using hx
  have hint0 : ∫ x : ℝ, (linearHarmonicEigenfun ℏ ω κ n x) ^ 2 = 0 := by
    simp only [hreal0, zero_pow two_ne_zero, integral_zero]
  have hint1 := integral_linearHarmonicEigenfun_sq hℏ hω κ n
  linarith

private lemma integral_linearSuperpot {ω : ℝ} (hω : ω ≠ 0) (κ x : ℝ) :
    ∫ t in (-2 * κ / ω)..x, linearSuperpot ω κ t = (ω / 4) * (x + 2 * κ / ω) ^ 2 := by
  let F : ℝ → ℝ := fun t ↦ (ω / 4) * (t + 2 * κ / ω) ^ 2
  have hderiv : ∀ t ∈ Set.uIcc (-2 * κ / ω) x, HasDerivAt F (linearSuperpot ω κ t) t := by
    intro t _
    have hlin : HasDerivAt (fun u : ℝ ↦ u + 2 * κ / ω) 1 t := (hasDerivAt_id t).add_const _
    have hsq : HasDerivAt (fun u : ℝ ↦ (u + 2 * κ / ω) ^ 2) (2 * (t + 2 * κ / ω)) t := by
      simpa using hlin.fun_pow 2
    convert hsq.const_mul (ω / 4) using 1
    rw [linearSuperpot_apply]
    field_simp [hω]
    ring
  have hint : IntervalIntegrable (linearSuperpot ω κ) volume (-2 * κ / ω) x :=
    (continuous_linearSuperpot ω κ).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  have hzero : (-2 * κ / ω) + 2 * κ / ω = 0 := by ring
  rw [hzero]
  ring

/-- **Unbroken SQM ground-state identification.** For $\hbar > 0$, $\omega > 0$, and
$\kappa \in \mathbb{R}$, the $n = 0$ shifted harmonic oscillator eigenfunction coincides with the
unbroken SQM ground state anchored at the turning center $x_0 = -\frac{2\kappa}{\omega}$ with
normalization constant $\left(\frac{\omega}{2\pi\hbar}\right)^{1/4}$, and is annihilated by the
SQM lowering operator $\mathcal{L}$. -/
theorem linearHarmonic_groundState_eq_sqmGroundState {ℏ ω : ℝ} (hℏ : 0 < ℏ) (hω : 0 < ω)
    (κ : ℝ) :
    linearHarmonicEigenfunℂ ℏ ω κ 0 =
        sqmGroundState (1 / 2) ℏ (linearSuperpot ω κ) (-2 * κ / ω)
          (((ω / (2 * Real.pi * ℏ)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ∧
      sqmLowerOp (1 / 2) ℏ (linearSuperpot ω κ) (linearHarmonicEigenfunℂ ℏ ω κ 0) = 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnorm :
      (Real.sqrt Real.pi) ^ (-1 / 2 : ℝ) * (ω / (2 * ℏ)) ^ (1 / 4 : ℝ) =
        (ω / (2 * Real.pi * ℏ)) ^ (1 / 4 : ℝ) := by
    have hpi_rpow : (Real.sqrt Real.pi) ^ (-1 / 2 : ℝ) = Real.pi⁻¹ ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hpi.le, Real.inv_rpow hpi.le,
        ← Real.rpow_neg hpi.le]
      congr 1
      norm_num
    rw [hpi_rpow, ← Real.mul_rpow (inv_nonneg.mpr hpi.le) (by positivity)]
    congr 1
    field_simp [hpi.ne', hℏ.ne']
  have heq :
      linearHarmonicEigenfunℂ ℏ ω κ 0 =
        sqmGroundState (1 / 2) ℏ (linearSuperpot ω κ) (-2 * κ / ω)
          (((ω / (2 * Real.pi * ℏ)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by
    ext x
    rw [linearHarmonicEigenfunℂ_apply, linearHarmonicEigenfun_eq_physicistsHermite hℏ hω κ 0 x,
      Polynomial.aeval_physicistsHermite_zero, sqmGroundState_apply,
      integral_linearSuperpot hω.ne' κ x]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, mul_one,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.sqrt_one]
    rw [hnorm, Complex.ofReal_mul, Complex.ofReal_exp]
    congr 2
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hℏ.ne']
  refine ⟨heq, ?_⟩
  rw [heq]
  exact sqmLowerOp_sqmGroundState_eq_zero (by norm_num : (0 : ℝ) < 1 / 2) hℏ.ne'
    (continuous_linearSuperpot ω κ) (-2 * κ / ω) _

end HarmonicSpectrum

section EigenvalueErratum

/-- **Eigenvalue $\hbar$-factor discrepancy**: at $\hbar = 2$, $\omega = 1$, $\kappa = 0$, and
$n = 1$, the first excited eigenfunction $\psi_1$ of $H_{ho}$ is nonzero and satisfies
$H_{ho}\psi_1 = 2\psi_1$ (matching $\mathcal{E}_n = \hbar\omega n$), whereas the $\hbar$-omitted
eigenvalue formula $\mathcal{E}_n = \omega n = 1$ fails. -/
theorem erratum_linearHarmonic_eigenvalue_hbar :
    linearHarmonicEigenfunℂ 2 1 0 1 ≠ 0 ∧
      (∀ x : ℝ,
        linearHarmonicOp 2 1 0 (linearHarmonicEigenfunℂ 2 1 0 1) x =
          (2 : ℂ) * linearHarmonicEigenfunℂ 2 1 0 1 x) ∧
      ¬ (∀ x : ℝ,
        linearHarmonicOp 2 1 0 (linearHarmonicEigenfunℂ 2 1 0 1) x =
          (1 * 1 : ℂ) * linearHarmonicEigenfunℂ 2 1 0 1 x) := by
  have hne : linearHarmonicEigenfunℂ 2 1 0 1 ≠ 0 :=
    linearHarmonicEigenfunℂ_ne_zero two_pos one_pos 0 1
  have heig : ∀ x : ℝ,
      linearHarmonicOp 2 1 0 (linearHarmonicEigenfunℂ 2 1 0 1) x =
        (2 : ℂ) * linearHarmonicEigenfunℂ 2 1 0 1 x := fun x ↦ by
    simpa using linearHarmonicOp_eigenfun two_pos one_pos 0 1 x
  refine ⟨hne, heig, ?_⟩
  intro hbad
  apply hne
  ext x
  have h1 := heig x
  have h2 := hbad x
  have hsub : ((2 : ℂ) - 1 * 1) * linearHarmonicEigenfunℂ 2 1 0 1 x = 0 := by
    linear_combination h2 - h1
  have hcoeff : ((2 : ℂ) - 1 * 1) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp hsub).resolve_left hcoeff

end EigenvalueErratum

end Papers.arxiv_2101_03922
