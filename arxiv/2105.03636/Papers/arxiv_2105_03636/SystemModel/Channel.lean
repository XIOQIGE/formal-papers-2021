module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Placido Mursia, Francesco Devoti, Vincenzo
   Sciancalepore, Xavier Costa-Pérez, "RISe of Flight: RIS-Empowered UAV Communications for
   Robust and Reliable Air-to-Ground Networks", arXiv:2105.03636 (v1),
   https://arxiv.org/abs/2105.03636. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2105_03636.SystemModel.Geometry

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# UAV-RIS Plane-Wave Phase Shifts, Cascaded Channel Model, and Instantaneous SNR

This module formalizes the incoming and outgoing plane-wave array phase shifts, spatial
frequencies, array response vectors, cascaded line-of-sight BS-RIS-target channel model, passive
RIS constraints with polar amplitude/phase recovery, and instantaneous SNR factorization for
`arXiv:2105.03636v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_03636.propDir`, `Papers.arxiv_2105_03636.phiRPlaneWave`,
  `Papers.arxiv_2105_03636.vR`, `Papers.arxiv_2105_03636.phiR`,
  `Papers.arxiv_2105_03636.phiTPlaneWave`, `Papers.arxiv_2105_03636.vT`,
  `Papers.arxiv_2105_03636.phiT`, `Papers.arxiv_2105_03636.aR`,
  `Papers.arxiv_2105_03636.aT`: propagation unit vector, matrix-product and spatial-frequency
  plane-wave phase shifts, pure-yaw equivalence, pitch/roll discrepancy analysis, and
  unit-modulus receiving and reflecting array response vectors.
- `Papers.arxiv_2105_03636.channelBSRIS`, `Papers.arxiv_2105_03636.channelRISTarget`,
  `Papers.arxiv_2105_03636.effectiveChannel`, `Papers.arxiv_2105_03636.receivedSignal`,
  `Papers.arxiv_2105_03636.IsPassiveRISMatrix`, `Papers.arxiv_2105_03636.IsPassiveRISVec`,
  `Papers.arxiv_2105_03636.risAmplitude`, `Papers.arxiv_2105_03636.risPhase`,
  `Papers.arxiv_2105_03636.risPhasePos`, `Papers.arxiv_2105_03636.snr`,
  `Papers.arxiv_2105_03636.snr_eq_factored`, `Papers.arxiv_2105_03636.snr_diagonal_eq`:
  BS-to-RIS and RIS-to-target channels, scalar cascaded channel and received baseband signal,
  passive RIS diagonal constraints with polar amplitude/phase recovery, and instantaneous SNR
  factorization.

## Source correspondence

- Section III (``, `main.tex` lines 292–368,
  `\eqref{eq:channel_bs_ris}`, `\eqref{eq:channel_ris_w}`): incoming and outgoing plane-wave phase
  shifts $\phi_i^R, \phi_i^T$, spatial frequencies $\boldsymbol{v}_R, \boldsymbol{v}_T$, array
  responses $\boldsymbol{a}_R, \boldsymbol{a}_T$, cascaded channels
  $\boldsymbol{G}, \boldsymbol{h}$, baseband received signal $y$, and passive RIS diagonal
  constraints.
- Section IV.A (``, `main.tex` lines 380–398, `\eqref{eq:snr_2}`, Problem `P_1`
  ``): instantaneous SNR factorization (`snr_eq_factored`, `snr_diagonal_eq`).

## Formalization Notes

- **Section III (`main.tex` lines 294–341 of `arXiv:2105.03636v1`)**: The 3D matrix-product phase
  expressions (`phiRPlaneWave`, `phiTPlaneWave`) coincide with the decoupled spatial-frequency
  expressions (`phiR`, `phiT`) under pure yaw $\psi_x = \psi_y = 0$
  (`phiRPlaneWave_eq_phiR_of_roll_pitch_zero`, `phiTPlaneWave_eq_phiT_of_roll_pitch_zero`), whereas
  for nonzero roll or pitch the $(3,1)$ entry $-\cos\psi_x\sin\psi_y\cos\psi_z +
  \sin\psi_x\sin\psi_z$ of $\boldsymbol{R}(\boldsymbol{r})$ produces a nonzero discrepancy
  (`exists_phiRPlaneWave_ne_phiR`, `exists_phiTPlaneWave_ne_phiT`).
-/

public section

namespace Papers.arxiv_2105_03636

noncomputable section

open scoped Matrix ComplexConjugate

/-! ### 4. Plane-wave phase shifts, spatial frequencies, and array responses -/

section PlaneWaveAndArrayResponse

/-- Normalized propagation direction vector $\boldsymbol{k} = \boldsymbol{q} / \|\boldsymbol{q}\|$
from the base station at the origin towards the RIS center $\boldsymbol{q}$. -/
def propDir (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖q‖⁻¹ • q

/-- Unfolding identity for `propDir`. -/
theorem propDir_def (q : EuclideanSpace ℝ (Fin 3)) : propDir q = ‖q‖⁻¹ • q := by rfl

@[simp]
theorem propDir_zero : propDir 0 = 0 := by simp [propDir]

/-- For any nonzero RIS position $\boldsymbol{q} \neq 0$, the propagation direction vector has unit
Euclidean norm. -/
theorem norm_propDir {q : EuclideanSpace ℝ (Fin 3)} (hq : q ≠ 0) : ‖propDir q‖ = 1 := by
  rw [propDir_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]

/-- In spherical coordinates with positive radial distance $r > 0$, the propagation direction
equals the unit radial vector `sphericalVec 1 θ φ`. -/
theorem propDir_sphericalVec {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    propDir (sphericalVec r θ φ) = sphericalVec 1 θ φ := by
  rw [propDir_def, norm_sphericalVec hr.le, smul_sphericalVec, inv_mul_cancel₀ hr.ne']

/-- Incoming BS-to-RIS plane-wave phase shift defined directly by the 3D matrix-product formula
$\frac{2\pi}{\lambda} \boldsymbol{k}^{\mathrm{T}} \boldsymbol{R}(\boldsymbol{r})
\begin{bmatrix} \boldsymbol{I}_2 & \boldsymbol{0} \\ \boldsymbol{0}^{\mathrm{T}} & 0 \end{bmatrix}
\boldsymbol{c}^{(\Omega)}_i$. -/
def phiRPlaneWave (lam : ℝ) (q : EuclideanSpace ℝ (Fin 3)) (r : Fin 3 → ℝ)
    (cOmega : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (2 * Real.pi / lam) *
    dotProduct (propDir q).ofLp ((rotMatrix r * planarProjMatrix) *ᵥ cOmega.ofLp)

/-- Unfolding identity for `phiRPlaneWave`. -/
theorem phiRPlaneWave_def (lam : ℝ) (q : EuclideanSpace ℝ (Fin 3)) (r : Fin 3 → ℝ)
    (cOmega : EuclideanSpace ℝ (Fin 3)) :
    phiRPlaneWave lam q r cOmega =
      (2 * Real.pi / lam) *
        dotProduct (propDir q).ofLp ((rotMatrix r * planarProjMatrix) *ᵥ cOmega.ofLp) := by rfl

/-- `phiRPlaneWave` depends only on the $(x, y)$-plane projection of $\boldsymbol{c}^{(\Omega)}_i$,
ignoring its $z$-coordinate. -/
theorem phiRPlaneWave_planarEmbed_planarProj (lam : ℝ) (q : EuclideanSpace ℝ (Fin 3))
    (r : Fin 3 → ℝ) (cOmega : EuclideanSpace ℝ (Fin 3)) :
    phiRPlaneWave lam q r (planarEmbed (planarProj cOmega)) = phiRPlaneWave lam q r cOmega := by
  have hproj : planarProjMatrix *ᵥ (planarEmbed (planarProj cOmega)).ofLp =
      planarProjMatrix *ᵥ cOmega.ofLp := by
    ext i
    fin_cases i <;>
      simp [planarProjMatrix_def, planarEmbed_apply_zero, planarEmbed_apply_one,
        planarProj_apply_zero, planarProj_apply_one, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp only [phiRPlaneWave_def, ← Matrix.mulVec_mulVec, hproj]

/-- Exact spherical-coordinate expansion of the matrix-product phase `phiRPlaneWave` when
$\boldsymbol{q} = \mathrm{sphericalVec}(d, \theta_R, \phi_R)$ with $d > 0$. -/
theorem phiRPlaneWave_sphericalVec {d : ℝ} (hd : 0 < d) (lam θR φR : ℝ) (r : Fin 3 → ℝ)
    (cOmega : EuclideanSpace ℝ (Fin 3)) :
    phiRPlaneWave lam (sphericalVec d θR φR) r cOmega =
      (2 * Real.pi / lam) *
        ((Real.cos θR *
            (Real.cos φR * Real.cos (r 1) * Real.cos (r 2) +
              Real.sin φR *
                (Real.sin (r 0) * Real.sin (r 1) * Real.cos (r 2) +
                  Real.cos (r 0) * Real.sin (r 2))) +
          Real.sin θR *
            (-Real.cos (r 0) * Real.sin (r 1) * Real.cos (r 2) +
              Real.sin (r 0) * Real.sin (r 2))) * cOmega 0 +
        (Real.cos θR *
            (-Real.cos φR * Real.cos (r 1) * Real.sin (r 2) +
              Real.sin φR *
                (-Real.sin (r 0) * Real.sin (r 1) * Real.sin (r 2) +
                  Real.cos (r 0) * Real.cos (r 2))) +
          Real.sin θR *
            (Real.cos (r 0) * Real.sin (r 1) * Real.sin (r 2) +
              Real.sin (r 0) * Real.cos (r 2))) * cOmega 1) := by
  rw [phiRPlaneWave_def, propDir_sphericalVec hd, ← Matrix.mulVec_mulVec, rotMatrix_eq_of,
    planarProjMatrix_def]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    sphericalVec_apply_zero, sphericalVec_apply_one, sphericalVec_apply_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Two-dimensional spatial-frequency vector $\boldsymbol{v}_R(\boldsymbol{q}, \boldsymbol{r})$ on
the RIS surface corresponding to the incoming signal at elevation $\theta_R$, azimuth $\phi_R$,
wavelength $\lambda$, and orientation perturbation
$\boldsymbol{r} = [\psi_x, \psi_y, \psi_z]^{\mathrm{T}}$. -/
def vR (lam θR φR : ℝ) (r : Fin 3 → ℝ) : Fin 2 → ℝ :=
  ![(2 * Real.pi / lam) *
      (Real.cos θR * Real.cos (φR - r 2) * Real.cos (r 1) + Real.sin θR * Real.sin (r 1)),
    (2 * Real.pi / lam) *
      (Real.cos θR * Real.sin (φR - r 2) * Real.cos (r 0) + Real.sin θR * Real.sin (r 0))]

/-- Unfolding identity for `vR`. -/
theorem vR_def (lam θR φR : ℝ) (r : Fin 3 → ℝ) :
    vR lam θR φR r =
      ![(2 * Real.pi / lam) *
          (Real.cos θR * Real.cos (φR - r 2) * Real.cos (r 1) + Real.sin θR * Real.sin (r 1)),
        (2 * Real.pi / lam) *
          (Real.cos θR * Real.sin (φR - r 2) * Real.cos (r 0) + Real.sin θR * Real.sin (r 0))] :=
  by rfl

@[simp]
theorem vR_apply_zero (lam θR φR : ℝ) (r : Fin 3 → ℝ) :
    vR lam θR φR r 0 =
      (2 * Real.pi / lam) *
        (Real.cos θR * Real.cos (φR - r 2) * Real.cos (r 1) + Real.sin θR * Real.sin (r 1)) :=
  by rfl

@[simp]
theorem vR_apply_one (lam θR φR : ℝ) (r : Fin 3 → ℝ) :
    vR lam θR φR r 1 =
      (2 * Real.pi / lam) *
        (Real.cos θR * Real.sin (φR - r 2) * Real.cos (r 0) + Real.sin θR * Real.sin (r 0)) :=
  by rfl

/-- Incoming spatial-frequency phase shift
$\phi_i^R = \boldsymbol{v}_R(\boldsymbol{q}, \boldsymbol{r})^{\mathrm{T}}
\overline{\boldsymbol{c}}^{(\Omega)}_i$ on a planar RIS element
$\overline{\boldsymbol{c}}^{(\Omega)}_i$. -/
def phiR (lam θR φR : ℝ) (r : Fin 3 → ℝ) (cBar : Fin 2 → ℝ) : ℝ :=
  dotProduct (vR lam θR φR r) cBar

/-- Unfolding identity for `phiR`. -/
theorem phiR_def (lam θR φR : ℝ) (r : Fin 3 → ℝ) (cBar : Fin 2 → ℝ) :
    phiR lam θR φR r cBar = dotProduct (vR lam θR φR r) cBar := by rfl

/-- Explicit two-coordinate expansion of `phiR`. -/
theorem phiR_eq_add (lam θR φR : ℝ) (r : Fin 3 → ℝ) (cBar : Fin 2 → ℝ) :
    phiR lam θR φR r cBar = vR lam θR φR r 0 * cBar 0 + vR lam θR φR r 1 * cBar 1 := by
  rw [phiR_def, dotProduct, Fin.sum_univ_two]

/-- Under pure yaw rotation ($\psi_x = 0$ and $\psi_y = 0$), the 3D matrix-product phase
`phiRPlaneWave` and the spatial-frequency phase `phiR` coincide identically for all wavelengths,
angles, yaw perturbations, and RIS element coordinates. -/
theorem phiRPlaneWave_eq_phiR_of_roll_pitch_zero {d : ℝ} (hd : 0 < d) (lam θR φR : ℝ)
    {r : Fin 3 → ℝ} (hr0 : r 0 = 0) (hr1 : r 1 = 0) (cOmega : EuclideanSpace ℝ (Fin 3)) :
    phiRPlaneWave lam (sphericalVec d θR φR) r cOmega =
      phiR lam θR φR r (planarProj cOmega).ofLp := by
  rw [phiRPlaneWave_sphericalVec hd, phiR_eq_add, vR_apply_zero, vR_apply_one,
    hr0, hr1, Real.cos_sub, Real.sin_sub]
  simp only [Real.cos_zero, Real.sin_zero, planarProj_apply_zero, planarProj_apply_one]
  change _ =
    (2 * Real.pi / lam) *
        (Real.cos θR * (Real.cos φR * Real.cos (r 2) + Real.sin φR * Real.sin (r 2)) * 1 +
          Real.sin θR * 0) * cOmega 0 +
      (2 * Real.pi / lam) *
        (Real.cos θR * (Real.sin φR * Real.cos (r 2) - Real.cos φR * Real.sin (r 2)) * 1 +
          Real.sin θR * 0) * cOmega 1
  ring

/-- Concrete physical counterexample demonstrating that for nonzero pitch perturbation
($\lambda = 1$, $d = 100$, $\theta_R = \pi / 4$, $\phi_R = 0$,
$\boldsymbol{r} = [0, \pi / 6, 0]^{\mathrm{T}}$, and planar RIS element
$\boldsymbol{c}^{(\Omega)} = [1, 0, 0]^{\mathrm{T}}$), the matrix-product phase `phiRPlaneWave`
strictly differs from the spatial-frequency formula `phiR`. -/
theorem phiRPlaneWave_ne_phiR_example :
    let q := sphericalVec 100 (Real.pi / 4) 0
    let r : Fin 3 → ℝ := ![0, Real.pi / 6, 0]
    let cOmega : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    phiRPlaneWave 1 q r cOmega ≠ phiR 1 (Real.pi / 4) 0 r (planarProj cOmega).ofLp := by
  have hd : (0 : ℝ) < 100 := by norm_num
  dsimp only
  intro h
  rw [phiRPlaneWave_sphericalVec hd, phiR_eq_add, vR_apply_zero, vR_apply_one] at h
  have hc0 : (WithLp.toLp 2 ![1, 0, (0 : ℝ)] : EuclideanSpace ℝ (Fin 3)) 0 = 1 := rfl
  have hc1 : (WithLp.toLp 2 ![1, 0, (0 : ℝ)] : EuclideanSpace ℝ (Fin 3)) 1 = 0 := rfl
  have hp0 : (planarProj (WithLp.toLp 2 ![1, 0, (0 : ℝ)])).ofLp 0 = 1 := by
    rw [planarProj_apply_zero]
    rfl
  have hp1 : (planarProj (WithLp.toLp 2 ![1, 0, (0 : ℝ)])).ofLp 1 = 0 := by
    rw [planarProj_apply_one]
    rfl
  have hr0 : (![0, Real.pi / 6, 0] : Fin 3 → ℝ) 0 = 0 := rfl
  have hr1 : (![0, Real.pi / 6, 0] : Fin 3 → ℝ) 1 = Real.pi / 6 := rfl
  have hr2 : (![0, Real.pi / 6, 0] : Fin 3 → ℝ) 2 = 0 := rfl
  rw [hp0, hp1, hc0, hc1, hr0, hr1, hr2] at h
  simp only [sub_zero, mul_zero, add_zero, mul_one, div_one, Real.cos_zero, Real.sin_zero,
    Real.sin_pi_div_four, Real.sin_pi_div_six] at h
  have hprod : Real.pi * (√2 / 2) = 0 := by linarith
  have hpos : 0 < Real.pi * (√2 / 2) := by positivity
  exact hpos.ne' hprod

/-- Existence of strictly physical UAV-RIS parameters ($\lambda > 0$, $d > 0$,
$0 < \theta_R < \pi / 2$, and a nonzero element $\boldsymbol{c}^{(\Omega)}$ lying in the RIS
$(x, y)$-plane with $c^{(\Omega)}_z = 0$) for which `phiRPlaneWave` and `phiR` disagree. -/
theorem exists_phiRPlaneWave_ne_phiR :
    ∃ (lam d θR φR : ℝ) (r : Fin 3 → ℝ) (cOmega : EuclideanSpace ℝ (Fin 3)),
      0 < lam ∧ 0 < d ∧ 0 < θR ∧ θR < Real.pi / 2 ∧ cOmega ≠ 0 ∧ cOmega 2 = 0 ∧
      phiRPlaneWave lam (sphericalVec d θR φR) r cOmega ≠
        phiR lam θR φR r (planarProj cOmega).ofLp := by
  let cOmega : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  refine ⟨1, 100, Real.pi / 4, 0, ![0, Real.pi / 6, 0], cOmega,
    by norm_num, by norm_num, by linarith [Real.pi_pos], by linarith [Real.pi_pos], ?_, rfl,
    phiRPlaneWave_ne_phiR_example⟩
  intro hc
  have h0 : cOmega 0 = 0 := by rw [hc]; rfl
  norm_num [cOmega] at h0

/-- Outgoing RIS-to-target plane-wave phase shift defined directly by the 3D matrix-product
formula $\frac{2\pi}{\lambda} \boldsymbol{k}_T^{\mathrm{T}} \boldsymbol{R}(\boldsymbol{r})
\begin{bmatrix} \boldsymbol{I}_2 & \boldsymbol{0} \\ \boldsymbol{0}^{\mathrm{T}} & 0 \end{bmatrix}
\boldsymbol{c}^{(\Omega)}_i$ along the RIS-to-target propagation direction
$\boldsymbol{k}_T = (\boldsymbol{w} - \boldsymbol{q}) / \|\boldsymbol{w} - \boldsymbol{q}\|$. -/
def phiTPlaneWave (lam : ℝ) (q w : EuclideanSpace ℝ (Fin 3)) (r : Fin 3 → ℝ)
    (cOmega : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (2 * Real.pi / lam) *
    dotProduct (propDir (w - q)).ofLp ((rotMatrix r * planarProjMatrix) *ᵥ cOmega.ofLp)

/-- Unfolding identity for `phiTPlaneWave`. -/
theorem phiTPlaneWave_def (lam : ℝ) (q w : EuclideanSpace ℝ (Fin 3)) (r : Fin 3 → ℝ)
    (cOmega : EuclideanSpace ℝ (Fin 3)) :
    phiTPlaneWave lam q w r cOmega =
      (2 * Real.pi / lam) *
        dotProduct (propDir (w - q)).ofLp ((rotMatrix r * planarProjMatrix) *ᵥ cOmega.ofLp) :=
  by rfl

/-- `phiTPlaneWave` equals `phiRPlaneWave` evaluated at the relative displacement
$\boldsymbol{w} - \boldsymbol{q}$. -/
theorem phiTPlaneWave_eq_phiRPlaneWave (lam : ℝ) (q w : EuclideanSpace ℝ (Fin 3))
    (r : Fin 3 → ℝ) (cOmega : EuclideanSpace ℝ (Fin 3)) :
    phiTPlaneWave lam q w r cOmega = phiRPlaneWave lam (w - q) r cOmega := by rfl

/-- Two-dimensional spatial-frequency vector $\boldsymbol{v}_T(\boldsymbol{q}, \boldsymbol{w},
\boldsymbol{r})$ on the RIS surface when reflecting the signal towards target elevation $\theta_T$
and azimuth $\phi_T$. -/
def vT (lam θT φT : ℝ) (r : Fin 3 → ℝ) : Fin 2 → ℝ :=
  ![(2 * Real.pi / lam) *
      (Real.cos θT * Real.cos (φT - r 2) * Real.cos (r 1) + Real.sin θT * Real.sin (r 1)),
    (2 * Real.pi / lam) *
      (Real.cos θT * Real.sin (φT - r 2) * Real.cos (r 0) + Real.sin θT * Real.sin (r 0))]

/-- Unfolding identity for `vT`. -/
theorem vT_def (lam θT φT : ℝ) (r : Fin 3 → ℝ) :
    vT lam θT φT r =
      ![(2 * Real.pi / lam) *
          (Real.cos θT * Real.cos (φT - r 2) * Real.cos (r 1) + Real.sin θT * Real.sin (r 1)),
        (2 * Real.pi / lam) *
          (Real.cos θT * Real.sin (φT - r 2) * Real.cos (r 0) + Real.sin θT * Real.sin (r 0))] :=
  by rfl

@[simp]
theorem vT_apply_zero (lam θT φT : ℝ) (r : Fin 3 → ℝ) :
    vT lam θT φT r 0 =
      (2 * Real.pi / lam) *
        (Real.cos θT * Real.cos (φT - r 2) * Real.cos (r 1) + Real.sin θT * Real.sin (r 1)) :=
  by rfl

@[simp]
theorem vT_apply_one (lam θT φT : ℝ) (r : Fin 3 → ℝ) :
    vT lam θT φT r 1 =
      (2 * Real.pi / lam) *
        (Real.cos θT * Real.sin (φT - r 2) * Real.cos (r 0) + Real.sin θT * Real.sin (r 0)) :=
  by rfl

/-- `vT` shares the exact angular parameterization of `vR` evaluated at $(\theta_T, \phi_T)$. -/
theorem vT_eq_vR (lam θT φT : ℝ) (r : Fin 3 → ℝ) : vT lam θT φT r = vR lam θT φT r := by rfl

/-- Reflecting spatial-frequency phase shift
$\phi_i^T = \boldsymbol{v}_T(\boldsymbol{q}, \boldsymbol{w}, \boldsymbol{r})^{\mathrm{T}}
\overline{\boldsymbol{c}}^{(\Omega)}_i$ towards a target direction $(\theta_T, \phi_T)$. -/
def phiT (lam θT φT : ℝ) (r : Fin 3 → ℝ) (cBar : Fin 2 → ℝ) : ℝ :=
  dotProduct (vT lam θT φT r) cBar

/-- Unfolding identity for `phiT`. -/
theorem phiT_def (lam θT φT : ℝ) (r : Fin 3 → ℝ) (cBar : Fin 2 → ℝ) :
    phiT lam θT φT r cBar = dotProduct (vT lam θT φT r) cBar := by rfl

/-- Explicit two-coordinate expansion of `phiT`. -/
theorem phiT_eq_add (lam θT φT : ℝ) (r : Fin 3 → ℝ) (cBar : Fin 2 → ℝ) :
    phiT lam θT φT r cBar = vT lam θT φT r 0 * cBar 0 + vT lam θT φT r 1 * cBar 1 := by
  rw [phiT_def, dotProduct, Fin.sum_univ_two]

/-- `phiT` equals `phiR` evaluated at the target angles $(\theta_T, \phi_T)$. -/
theorem phiT_eq_phiR (lam θT φT : ℝ) (r : Fin 3 → ℝ) (cBar : Fin 2 → ℝ) :
    phiT lam θT φT r cBar = phiR lam θT φT r cBar := by rfl

/-- Under pure yaw rotation ($\psi_x = 0$ and $\psi_y = 0$), the outgoing 3D matrix-product phase
`phiTPlaneWave` and the spatial-frequency phase `phiT` coincide identically whenever
$\boldsymbol{w} - \boldsymbol{q} = \mathrm{sphericalVec}(d, \theta_T, \phi_T)$ with $d > 0$. -/
theorem phiTPlaneWave_eq_phiT_of_roll_pitch_zero {d : ℝ} (hd : 0 < d) (lam θT φT : ℝ)
    {q w : EuclideanSpace ℝ (Fin 3)} (hwq : w - q = sphericalVec d θT φT)
    {r : Fin 3 → ℝ} (hr0 : r 0 = 0) (hr1 : r 1 = 0) (cOmega : EuclideanSpace ℝ (Fin 3)) :
    phiTPlaneWave lam q w r cOmega = phiT lam θT φT r (planarProj cOmega).ofLp := by
  rw [phiTPlaneWave_eq_phiRPlaneWave, hwq,
    phiRPlaneWave_eq_phiR_of_roll_pitch_zero hd lam θT φT hr0 hr1 cOmega, phiT_eq_phiR]

/-- Existence of strictly physical UAV-RIS target parameters ($\lambda > 0$, $d > 0$,
$-\pi / 2 < \theta_T < 0$, and a nonzero planar element $\boldsymbol{c}^{(\Omega)}$ with
$c^{(\Omega)}_z = 0$) for which `phiTPlaneWave` and `phiT` disagree. -/
theorem exists_phiTPlaneWave_ne_phiT :
    ∃ (lam d θT φT : ℝ) (q w : EuclideanSpace ℝ (Fin 3)) (r : Fin 3 → ℝ)
      (cOmega : EuclideanSpace ℝ (Fin 3)),
      0 < lam ∧ 0 < d ∧ -(Real.pi / 2) < θT ∧ θT < 0 ∧
      w - q = sphericalVec d θT φT ∧ cOmega ≠ 0 ∧ cOmega 2 = 0 ∧
      phiTPlaneWave lam q w r cOmega ≠ phiT lam θT φT r (planarProj cOmega).ofLp := by
  let q : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 100 * Real.sin (Real.pi / 4)]
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![100 * Real.cos (Real.pi / 4), 0, 0]
  let r : Fin 3 → ℝ := ![0, Real.pi / 6, 0]
  let cOmega : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have hwq : w - q = sphericalVec 100 (-(Real.pi / 4)) 0 := by
    ext i
    fin_cases i <;>
      simp [q, w, sphericalVec_apply_zero, sphericalVec_apply_one, sphericalVec_apply_two,
        Real.cos_neg, Real.sin_neg]
  have hc_ne : cOmega ≠ 0 := by
    intro hc
    have h0 : cOmega 0 = 0 := by rw [hc]; rfl
    norm_num [cOmega] at h0
  refine ⟨1, 100, -(Real.pi / 4), 0, q, w, r, cOmega, by norm_num, by norm_num,
    by linarith [Real.pi_pos], by linarith [Real.pi_pos], hwq, hc_ne, rfl, ?_⟩
  have hd : (0 : ℝ) < 100 := by norm_num
  intro h
  rw [phiTPlaneWave_eq_phiRPlaneWave, hwq, phiRPlaneWave_sphericalVec hd, phiT_eq_add,
    vT_apply_zero, vT_apply_one] at h
  have hc0 : cOmega 0 = 1 := rfl
  have hc1 : cOmega 1 = 0 := rfl
  have hp0 : (planarProj cOmega).ofLp 0 = 1 := by
    rw [planarProj_apply_zero]
    rfl
  have hp1 : (planarProj cOmega).ofLp 1 = 0 := by
    rw [planarProj_apply_one]
    rfl
  have hr0 : r 0 = 0 := rfl
  have hr1 : r 1 = Real.pi / 6 := rfl
  have hr2 : r 2 = 0 := rfl
  rw [hp0, hp1, hc0, hc1, hr0, hr1, hr2] at h
  simp only [sub_zero, mul_zero, add_zero, mul_one, div_one, Real.cos_neg, Real.sin_neg,
    Real.cos_zero, Real.sin_zero, Real.sin_pi_div_four, Real.sin_pi_div_six] at h
  have hprod : Real.pi * (√2 / 2) = 0 := by linarith
  have hpos : 0 < Real.pi * (√2 / 2) := by positivity
  exact hpos.ne' hprod

/-- Trigonometric expansion of the pairwise reflected-minus-incident phase difference between two
planar RIS elements `cBar₁` and `cBar₂` in terms of directional cosines. -/
theorem phiT_sub_phiR_sub (lam θR φR θT φT : ℝ) (r : Fin 3 → ℝ) (cBar₁ cBar₂ : Fin 2 → ℝ) :
    (phiT lam θT φT r cBar₁ - phiR lam θR φR r cBar₁) -
        (phiT lam θT φT r cBar₂ - phiR lam θR φR r cBar₂) =
      (2 * Real.pi / lam) *
        ((((Real.cos θT * Real.cos φT - Real.cos θR * Real.cos φR) * Real.cos (r 2) +
            (Real.cos θT * Real.sin φT - Real.cos θR * Real.sin φR) * Real.sin (r 2)) *
            Real.cos (r 1) +
          (Real.sin θT - Real.sin θR) * Real.sin (r 1)) * (cBar₁ 0 - cBar₂ 0)) +
      (2 * Real.pi / lam) *
        ((((Real.cos θT * Real.sin φT - Real.cos θR * Real.sin φR) * Real.cos (r 2) -
            (Real.cos θT * Real.cos φT - Real.cos θR * Real.cos φR) * Real.sin (r 2)) *
            Real.cos (r 0) +
          (Real.sin θT - Real.sin θR) * Real.sin (r 0)) * (cBar₁ 1 - cBar₂ 1)) := by
  simp only [phiT_eq_add, phiR_eq_add, vT_apply_zero, vT_apply_one, vR_apply_zero, vR_apply_one,
    Real.cos_sub, Real.sin_sub]
  ring

/-- Receiving array response vector
$\boldsymbol{a}_R(\boldsymbol{q}, \boldsymbol{r}) \in \mathbb{C}^N$ at the RIS, with entries
$[\boldsymbol{a}_R]_i = e^{-j \phi_i^R(\boldsymbol{q}, \boldsymbol{r})}$. -/
def aR {N : ℕ} (lam θR φR : ℝ) (r : Fin 3 → ℝ) (cBar : Fin N → Fin 2 → ℝ) : Fin N → ℂ :=
  fun i ↦ Complex.exp (-Complex.I * (phiR lam θR φR r (cBar i) : ℂ))

/-- Unfolding identity for `aR`. -/
theorem aR_def {N : ℕ} (lam θR φR : ℝ) (r : Fin 3 → ℝ) (cBar : Fin N → Fin 2 → ℝ) :
    aR lam θR φR r cBar = fun i ↦ Complex.exp (-Complex.I * (phiR lam θR φR r (cBar i) : ℂ)) :=
  by rfl

@[simp]
theorem aR_apply {N : ℕ} (lam θR φR : ℝ) (r : Fin 3 → ℝ) (cBar : Fin N → Fin 2 → ℝ)
    (i : Fin N) :
    aR lam θR φR r cBar i = Complex.exp (-Complex.I * (phiR lam θR φR r (cBar i) : ℂ)) :=
  by rfl

/-- Reflecting array response vector
$\boldsymbol{a}_T(\boldsymbol{q}, \boldsymbol{w}, \boldsymbol{r}) \in \mathbb{C}^N$ at the RIS,
with entries
$[\boldsymbol{a}_T]_i = e^{-j \phi_i^T(\boldsymbol{q}, \boldsymbol{w}, \boldsymbol{r})}$. -/
def aT {N : ℕ} (lam θT φT : ℝ) (r : Fin 3 → ℝ) (cBar : Fin N → Fin 2 → ℝ) : Fin N → ℂ :=
  fun i ↦ Complex.exp (-Complex.I * (phiT lam θT φT r (cBar i) : ℂ))

/-- Unfolding identity for `aT`. -/
theorem aT_def {N : ℕ} (lam θT φT : ℝ) (r : Fin 3 → ℝ) (cBar : Fin N → Fin 2 → ℝ) :
    aT lam θT φT r cBar = fun i ↦ Complex.exp (-Complex.I * (phiT lam θT φT r (cBar i) : ℂ)) :=
  by rfl

@[simp]
theorem aT_apply {N : ℕ} (lam θT φT : ℝ) (r : Fin 3 → ℝ) (cBar : Fin N → Fin 2 → ℝ)
    (i : Fin N) :
    aT lam θT φT r cBar i = Complex.exp (-Complex.I * (phiT lam θT φT r (cBar i) : ℂ)) :=
  by rfl

/-- Every entry of the receiving array response vector `aR` has unit modulus. -/
theorem norm_aR_apply {N : ℕ} (lam θR φR : ℝ) (r : Fin 3 → ℝ) (cBar : Fin N → Fin 2 → ℝ)
    (i : Fin N) :
    ‖aR lam θR φR r cBar i‖ = 1 := by
  have harg : -Complex.I * (phiR lam θR φR r (cBar i) : ℂ) =
      ((-phiR lam θR φR r (cBar i) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [aR_apply, harg]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Every entry of the reflecting array response vector `aT` has unit modulus. -/
theorem norm_aT_apply {N : ℕ} (lam θT φT : ℝ) (r : Fin 3 → ℝ) (cBar : Fin N → Fin 2 → ℝ)
    (i : Fin N) :
    ‖aT lam θT φT r cBar i‖ = 1 := by
  have harg : -Complex.I * (phiT lam θT φT r (cBar i) : ℂ) =
      ((-phiT lam θT φT r (cBar i) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [aT_apply, harg]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Squared Euclidean norm of the receiving array response vector equals the number of RIS
elements $N$. -/
theorem sum_norm_aR_sq {N : ℕ} (lam θR φR : ℝ) (r : Fin 3 → ℝ) (cBar : Fin N → Fin 2 → ℝ) :
    (∑ i : Fin N, ‖aR lam θR φR r cBar i‖ ^ 2) = N := by
  simp only [norm_aR_apply, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- Squared Euclidean norm of the reflecting array response vector equals the number of RIS
elements $N$. -/
theorem sum_norm_aT_sq {N : ℕ} (lam θT φT : ℝ) (r : Fin 3 → ℝ) (cBar : Fin N → Fin 2 → ℝ) :
    (∑ i : Fin N, ‖aT lam θT φT r cBar i‖ ^ 2) = N := by
  simp only [norm_aT_apply, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- Conjugate-product alignment identity $a_{T, i}^* a_{R, i} = e^{j(\phi_i^T - \phi_i^R)}$. -/
theorem star_aT_mul_aR_apply {N : ℕ} (lam θR φR θT φT : ℝ) (r : Fin 3 → ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i : Fin N) :
    star (aT lam θT φT r cBar i) * aR lam θR φR r cBar i =
      Complex.exp
        (Complex.I * ((phiT lam θT φT r (cBar i) - phiR lam θR φR r (cBar i) : ℝ) : ℂ)) := by
  rw [aT_apply, aR_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_sub]
  ring

end PlaneWaveAndArrayResponse

/-! ### 5. Cascaded BS-RIS-target channel, passive RIS constraints, and instantaneous SNR -/

section CascadedChannelAndSNR

/-- Rank-one BS-to-RIS channel matrix
$\boldsymbol{G}(\boldsymbol{q}, \boldsymbol{r}) = \sqrt{\beta_1(\boldsymbol{q})}
\boldsymbol{a}_R(\boldsymbol{q}, \boldsymbol{r}) \boldsymbol{a}_{BS}^{\mathrm{H}}(\boldsymbol{q})
\in \mathbb{C}^{N \times M}$. -/
def channelBSRIS {N M : ℕ} (β₀ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) (aRVec : Fin N → ℂ)
    (aBS : Fin M → ℂ) : Matrix (Fin N) (Fin M) ℂ :=
  (Real.sqrt (beta1 β₀ q) : ℂ) • Matrix.vecMulVec aRVec (star aBS)

/-- Unfolding identity for `channelBSRIS`. -/
theorem channelBSRIS_def {N M : ℕ} (β₀ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) (aRVec : Fin N → ℂ)
    (aBS : Fin M → ℂ) :
    channelBSRIS β₀ q aRVec aBS =
      (Real.sqrt (beta1 β₀ q) : ℂ) • Matrix.vecMulVec aRVec (star aBS) := by rfl

@[simp]
theorem channelBSRIS_apply {N M : ℕ} (β₀ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) (aRVec : Fin N → ℂ)
    (aBS : Fin M → ℂ) (i : Fin N) (m : Fin M) :
    channelBSRIS β₀ q aRVec aBS i m =
      (Real.sqrt (beta1 β₀ q) : ℂ) * (aRVec i * star (aBS m)) := by
  simp [channelBSRIS, Matrix.vecMulVec_apply]

/-- Applying `channelBSRIS` to a BS precoding vector `v` factors out the inner product
$\boldsymbol{a}_{BS}^{\mathrm{H}} \boldsymbol{v}$. -/
theorem channelBSRIS_mulVec {N M : ℕ} (β₀ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) (aRVec : Fin N → ℂ)
    (aBS v : Fin M → ℂ) :
    channelBSRIS β₀ q aRVec aBS *ᵥ v =
      ((Real.sqrt (beta1 β₀ q) : ℂ) * dotProduct (star aBS) v) • aRVec := by
  ext i
  simp only [Matrix.mulVec, dotProduct, channelBSRIS_apply, Pi.smul_apply, Pi.star_apply,
    smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- RIS-to-target channel vector
$\boldsymbol{h}(\boldsymbol{q}, \boldsymbol{w}, \boldsymbol{r}) =
\sqrt{\beta_2(\boldsymbol{q}, \boldsymbol{w})}
\boldsymbol{a}_T(\boldsymbol{q}, \boldsymbol{w}, \boldsymbol{r}) \in \mathbb{C}^N$. -/
def channelRISTarget {N : ℕ} (β₀ : ℝ) (q w : EuclideanSpace ℝ (Fin 3)) (aTVec : Fin N → ℂ) :
    Fin N → ℂ :=
  fun i ↦ (Real.sqrt (beta2 β₀ q w) : ℂ) * aTVec i

/-- Unfolding identity for `channelRISTarget`. -/
theorem channelRISTarget_def {N : ℕ} (β₀ : ℝ) (q w : EuclideanSpace ℝ (Fin 3))
    (aTVec : Fin N → ℂ) :
    channelRISTarget β₀ q w aTVec = fun i ↦ (Real.sqrt (beta2 β₀ q w) : ℂ) * aTVec i := by rfl

@[simp]
theorem channelRISTarget_apply {N : ℕ} (β₀ : ℝ) (q w : EuclideanSpace ℝ (Fin 3))
    (aTVec : Fin N → ℂ) (i : Fin N) :
    channelRISTarget β₀ q w aTVec i = (Real.sqrt (beta2 β₀ q w) : ℂ) * aTVec i := by rfl

/-- Complex conjugation of `channelRISTarget` leaves the real path-loss amplitude factor
invariant. -/
theorem star_channelRISTarget {N : ℕ} (β₀ : ℝ) (q w : EuclideanSpace ℝ (Fin 3))
    (aTVec : Fin N → ℂ) :
    star (channelRISTarget β₀ q w aTVec) = (Real.sqrt (beta2 β₀ q w) : ℂ) • star aTVec := by
  ext i
  simp [channelRISTarget]

/-- Effective scalar cascaded BS-RIS-target channel gain
$\boldsymbol{h}^{\mathrm{H}} \boldsymbol{\Theta} \boldsymbol{G} \boldsymbol{v}$. -/
def effectiveChannel {N M : ℕ} (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (v : Fin M → ℂ) : ℂ :=
  dotProduct (star h) (Θ *ᵥ (G *ᵥ v))

/-- Unfolding identity for `effectiveChannel`. -/
theorem effectiveChannel_def {N M : ℕ} (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (v : Fin M → ℂ) :
    effectiveChannel h Θ G v = dotProduct (star h) (Θ *ᵥ (G *ᵥ v)) := by rfl

/-- Factorization of the effective scalar cascaded channel into path-loss amplitudes, RIS array
gain $\boldsymbol{a}_T^{\mathrm{H}} \boldsymbol{\Theta} \boldsymbol{a}_R$, and BS beamforming gain
$\boldsymbol{a}_{BS}^{\mathrm{H}} \boldsymbol{v}$. -/
theorem effectiveChannel_channelBSRIS_channelRISTarget {N M : ℕ} (β₀ : ℝ)
    (q w : EuclideanSpace ℝ (Fin 3)) (aTVec aRVec : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (aBS v : Fin M → ℂ) :
    effectiveChannel (channelRISTarget β₀ q w aTVec) Θ (channelBSRIS β₀ q aRVec aBS) v =
      (Real.sqrt (beta2 β₀ q w) : ℂ) * (Real.sqrt (beta1 β₀ q) : ℂ) *
        (dotProduct (star aTVec) (Θ *ᵥ aRVec) * dotProduct (star aBS) v) := by
  rw [effectiveChannel_def, channelBSRIS_mulVec, star_channelRISTarget, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

/-- Baseband received signal
$y(\boldsymbol{q}, \boldsymbol{w}, \boldsymbol{r}, \boldsymbol{\Theta}, \boldsymbol{v}) =
\boldsymbol{h}^{\mathrm{H}} \boldsymbol{\Theta} \boldsymbol{G} \boldsymbol{v} s + n$ for
transmitted symbol $s \in \mathbb{C}$ and additive noise sample $n \in \mathbb{C}$. -/
def receivedSignal {N M : ℕ} (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (v : Fin M → ℂ) (s n : ℂ) : ℂ :=
  effectiveChannel h Θ G v * s + n

/-- Unfolding identity for `receivedSignal`. -/
theorem receivedSignal_def {N M : ℕ} (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (v : Fin M → ℂ) (s n : ℂ) :
    receivedSignal h Θ G v s n = effectiveChannel h Θ G v * s + n := by rfl

@[simp]
theorem receivedSignal_zero_noise {N M : ℕ} (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (v : Fin M → ℂ) (s : ℂ) :
    receivedSignal h Θ G v s 0 = effectiveChannel h Θ G v * s := by
  rw [receivedSignal_def, add_zero]

/-- Passive RIS matrix constraint requiring $\boldsymbol{\Theta} \in \mathbb{C}^{N \times N}$ to be
diagonal with non-amplifying reflection magnitudes $|[\boldsymbol{\Theta}]_{ii}|^2 \leq 1$. -/
def IsPassiveRISMatrix {N : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  Θ.IsDiag ∧ ∀ i : Fin N, ‖Θ i i‖ ^ 2 ≤ 1

/-- Unfolding equivalence for `IsPassiveRISMatrix`. -/
theorem isPassiveRISMatrix_iff {N : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ) :
    IsPassiveRISMatrix Θ ↔ Θ.IsDiag ∧ ∀ i : Fin N, ‖Θ i i‖ ^ 2 ≤ 1 := by rfl

/-- Passive RIS diagonal-vector constraint $|\theta_i|^2 \leq 1$ for all
$i \in \{1, \ldots, N\}$. -/
def IsPassiveRISVec {N : ℕ} (θ : Fin N → ℂ) : Prop :=
  ∀ i : Fin N, ‖θ i‖ ^ 2 ≤ 1

/-- Unfolding equivalence for `IsPassiveRISVec`. -/
theorem isPassiveRISVec_iff {N : ℕ} (θ : Fin N → ℂ) :
    IsPassiveRISVec θ ↔ ∀ i : Fin N, ‖θ i‖ ^ 2 ≤ 1 := by rfl

/-- A diagonal RIS matrix $\mathrm{diag}(\boldsymbol{\theta})$ is passive if and only if its
diagonal vector $\boldsymbol{\theta}$ satisfies `IsPassiveRISVec`. -/
@[simp]
theorem isPassiveRISMatrix_diagonal_iff {N : ℕ} (θ : Fin N → ℂ) :
    IsPassiveRISMatrix (Matrix.diagonal θ) ↔ IsPassiveRISVec θ := by
  simp [IsPassiveRISMatrix, IsPassiveRISVec, Matrix.isDiag_diagonal]

/-- Every passive RIS matrix is realized as `Matrix.diagonal θ` for a passive vector `θ`. -/
theorem IsPassiveRISMatrix.exists_eq_diagonal {N : ℕ} {Θ : Matrix (Fin N) (Fin N) ℂ}
    (hΘ : IsPassiveRISMatrix Θ) :
    ∃ θ : Fin N → ℂ, IsPassiveRISVec θ ∧ Θ = Matrix.diagonal θ := by
  exact ⟨Matrix.diag Θ, hΘ.2, (Matrix.IsDiag.diagonal_diag hΘ.1).symm⟩

/-- Pointwise norm bound `‖θ i‖ ≤ 1` for any passive RIS vector `θ`. -/
theorem IsPassiveRISVec.norm_le_one {N : ℕ} {θ : Fin N → ℂ} (hθ : IsPassiveRISVec θ) (i : Fin N) :
    ‖θ i‖ ≤ 1 := by
  have hsq : ‖θ i‖ ^ 2 ≤ 1 ^ 2 := by simpa using hθ i
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Pointwise entrywise norm bound `‖Θ i j‖ ≤ 1` for any passive RIS matrix `Θ`. -/
theorem IsPassiveRISMatrix.norm_entry_le_one {N : ℕ} {Θ : Matrix (Fin N) (Fin N) ℂ}
    (hΘ : IsPassiveRISMatrix Θ) (i j : Fin N) :
    ‖Θ i j‖ ≤ 1 := by
  by_cases hij : i = j
  · subst hij
    have hsq : ‖Θ i i‖ ^ 2 ≤ 1 ^ 2 := by simpa using hΘ.2 i
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  · rw [hΘ.1 hij, norm_zero]
    exact zero_le_one

theorem isPassiveRISMatrix_zero {N : ℕ} : IsPassiveRISMatrix (0 : Matrix (Fin N) (Fin N) ℂ) := by
  exact ⟨Matrix.isDiag_zero, fun _ ↦ by simp⟩

theorem isPassiveRISMatrix_one {N : ℕ} : IsPassiveRISMatrix (1 : Matrix (Fin N) (Fin N) ℂ) := by
  exact ⟨Matrix.isDiag_one, fun _ ↦ by simp⟩

theorem isPassiveRISVec_zero {N : ℕ} : IsPassiveRISVec (0 : Fin N → ℂ) := by
  intro _
  simp

/-- Pure phase-shift RIS vector $\theta_i = e^{j \varphi_i}$ satisfies `IsPassiveRISVec`. -/
theorem isPassiveRISVec_exp_I_mul {N : ℕ} (φ : Fin N → ℝ) :
    IsPassiveRISVec (fun i ↦ Complex.exp (Complex.I * (φ i : ℂ))) := by
  intro i
  dsimp only
  rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- Recovered RIS absorption/reflection amplitude $\alpha_\ell = |[\boldsymbol{\Theta}]_{\ell\ell}|$
for the $\ell$-th element. -/
def risAmplitude {N : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ) (ℓ : Fin N) : ℝ :=
  ‖Θ ℓ ℓ‖

/-- Unfolding identity for `risAmplitude`. -/
theorem risAmplitude_def {N : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ) (ℓ : Fin N) :
    risAmplitude Θ ℓ = ‖Θ ℓ ℓ‖ := by rfl

/-- Recovered RIS phase shift $\theta_\ell = \angle [\boldsymbol{\Theta}]_{\ell\ell}$ in
$(-\pi, \pi]$ for the $\ell$-th element. -/
def risPhase {N : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ) (ℓ : Fin N) : ℝ :=
  Complex.arg (Θ ℓ ℓ)

/-- Unfolding identity for `risPhase`. -/
theorem risPhase_def {N : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ) (ℓ : Fin N) :
    risPhase Θ ℓ = Complex.arg (Θ ℓ ℓ) := by rfl

theorem risAmplitude_nonneg {N : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ) (ℓ : Fin N) :
    0 ≤ risAmplitude Θ ℓ := by
  exact norm_nonneg _

/-- For a passive RIS matrix, every recovered amplitude satisfies $\alpha_\ell \leq 1$. -/
theorem risAmplitude_le_one_of_isPassiveRISMatrix {N : ℕ} {Θ : Matrix (Fin N) (Fin N) ℂ}
    (hΘ : IsPassiveRISMatrix Θ) (ℓ : Fin N) :
    risAmplitude Θ ℓ ≤ 1 := by
  exact hΘ.norm_entry_le_one ℓ ℓ

/-- Polar reconstruction identity $\alpha_\ell e^{j \theta_\ell} = [\boldsymbol{\Theta}]_{\ell\ell}$
recovering each RIS diagonal coefficient from `risAmplitude` and `risPhase`. -/
theorem risAmplitude_mul_exp_risPhase {N : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ) (ℓ : Fin N) :
    (risAmplitude Θ ℓ : ℂ) * Complex.exp (Complex.I * (risPhase Θ ℓ : ℂ)) = Θ ℓ ℓ := by
  rw [risAmplitude_def, risPhase_def, mul_comm Complex.I]
  exact Complex.norm_mul_exp_arg_mul_I (Θ ℓ ℓ)

/-- Any diagonal RIS matrix is completely reconstructed from its recovered amplitudes and phases. -/
theorem eq_diagonal_risAmplitude_mul_exp_risPhase {N : ℕ} {Θ : Matrix (Fin N) (Fin N) ℂ}
    (hΘ : Θ.IsDiag) :
    Matrix.diagonal
        (fun ℓ ↦ (risAmplitude Θ ℓ : ℂ) * Complex.exp (Complex.I * (risPhase Θ ℓ : ℂ))) = Θ := by
  have hdiag : (fun ℓ ↦ (risAmplitude Θ ℓ : ℂ) * Complex.exp (Complex.I * (risPhase Θ ℓ : ℂ))) =
      Matrix.diag Θ := by
    ext ℓ
    exact risAmplitude_mul_exp_risPhase Θ ℓ
  rw [hdiag]
  exact Matrix.IsDiag.diagonal_diag hΘ

/-- Recovered RIS phase shift $\theta_\ell \in (0, 2\pi]$ shifted from `Complex.arg` to the
positive interval $(0, 2\pi]$ specified in Section III of `arXiv:2105.03636v1`. -/
def risPhasePos {N : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ) (ℓ : Fin N) : ℝ :=
  if Complex.arg (Θ ℓ ℓ) ≤ 0 then Complex.arg (Θ ℓ ℓ) + 2 * Real.pi
  else Complex.arg (Θ ℓ ℓ)

/-- Unfolding identity for `risPhasePos`. -/
theorem risPhasePos_def {N : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ) (ℓ : Fin N) :
    risPhasePos Θ ℓ =
      if Complex.arg (Θ ℓ ℓ) ≤ 0 then Complex.arg (Θ ℓ ℓ) + 2 * Real.pi
      else Complex.arg (Θ ℓ ℓ) := by rfl

/-- Every positive-interval recovered RIS phase shift `risPhasePos Θ ℓ` lies in $(0, 2\pi]$. -/
theorem risPhasePos_mem_Ioc {N : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ) (ℓ : Fin N) :
    risPhasePos Θ ℓ ∈ Set.Ioc 0 (2 * Real.pi) := by
  rw [risPhasePos_def]
  have hlt : -Real.pi < Complex.arg (Θ ℓ ℓ) := Complex.neg_pi_lt_arg (Θ ℓ ℓ)
  have hle : Complex.arg (Θ ℓ ℓ) ≤ Real.pi := Complex.arg_le_pi (Θ ℓ ℓ)
  split_ifs with h
  · constructor <;> linarith [Real.pi_pos]
  · constructor <;> linarith [Real.pi_pos]

/-- Polar reconstruction identity
$\alpha_\ell e^{j \theta_\ell} = [\boldsymbol{\Theta}]_{\ell\ell}$ using the positive-interval
phase `risPhasePos`. -/
theorem risAmplitude_mul_exp_risPhasePos {N : ℕ} (Θ : Matrix (Fin N) (Fin N) ℂ) (ℓ : Fin N) :
    (risAmplitude Θ ℓ : ℂ) * Complex.exp (Complex.I * (risPhasePos Θ ℓ : ℂ)) = Θ ℓ ℓ := by
  rw [risPhasePos_def]
  split_ifs with h
  · have hexp :
        Complex.exp (Complex.I * ((Complex.arg (Θ ℓ ℓ) + 2 * Real.pi : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (Complex.arg (Θ ℓ ℓ) : ℂ)) := by
      have harg :
          Complex.I * ((Complex.arg (Θ ℓ ℓ) + 2 * Real.pi : ℝ) : ℂ) =
            Complex.I * (Complex.arg (Θ ℓ ℓ) : ℂ) + (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]
    exact risAmplitude_mul_exp_risPhase Θ ℓ
  · exact risAmplitude_mul_exp_risPhase Θ ℓ

/-- Any diagonal RIS matrix is completely reconstructed from its recovered amplitudes and
positive-interval phases `risPhasePos`. -/
theorem eq_diagonal_risAmplitude_mul_exp_risPhasePos {N : ℕ} {Θ : Matrix (Fin N) (Fin N) ℂ}
    (hΘ : Θ.IsDiag) :
    Matrix.diagonal
        (fun ℓ ↦ (risAmplitude Θ ℓ : ℂ) * Complex.exp (Complex.I * (risPhasePos Θ ℓ : ℂ))) =
      Θ := by
  have hdiag :
      (fun ℓ ↦ (risAmplitude Θ ℓ : ℂ) * Complex.exp (Complex.I * (risPhasePos Θ ℓ : ℂ))) =
        Matrix.diag Θ := by
    ext ℓ
    exact risAmplitude_mul_exp_risPhasePos Θ ℓ
  rw [hdiag]
  exact Matrix.IsDiag.diagonal_diag hΘ

/-- Instantaneous received signal-to-noise ratio
$\mathrm{SNR}(\boldsymbol{q}, \boldsymbol{w}, \boldsymbol{r}, \boldsymbol{\Theta}, \boldsymbol{v}) =
|\boldsymbol{h}^{\mathrm{H}} \boldsymbol{\Theta} \boldsymbol{G} \boldsymbol{v}|^2 / \sigma_n^2$
for noise variance $\sigma_n^2$. -/
def snr {N M : ℕ} (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (v : Fin M → ℂ) (σnSq : ℝ) : ℝ :=
  ‖effectiveChannel h Θ G v‖ ^ 2 / σnSq

/-- Unfolding identity for `snr`. -/
theorem snr_def {N M : ℕ} (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (v : Fin M → ℂ) (σnSq : ℝ) :
    snr h Θ G v σnSq = ‖effectiveChannel h Θ G v‖ ^ 2 / σnSq := by rfl

theorem snr_nonneg {N M : ℕ} (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin M) ℂ) (v : Fin M → ℂ) {σnSq : ℝ} (hσ : 0 ≤ σnSq) :
    0 ≤ snr h Θ G v σnSq := by
  exact div_nonneg (sq_nonneg _) hσ

/-- Factored instantaneous SNR identity:
$$
\frac{|\boldsymbol{h}^{\mathrm{H}} \boldsymbol{\Theta} \boldsymbol{G} \boldsymbol{v}|^2}{\sigma_n^2}
=
\frac{|\boldsymbol{a}_T^{\mathrm{H}} \boldsymbol{\Theta} \boldsymbol{a}_R \,
  \boldsymbol{a}_{BS}^{\mathrm{H}} \boldsymbol{v}|^2}
  {\|\boldsymbol{q}\|^2 \|\boldsymbol{q} - \boldsymbol{w}\|^2 \sigma_n^2 / \beta_0^2}.
$$ -/
theorem snr_eq_factored {N M : ℕ} {β₀ σnSq : ℝ} {q w : EuclideanSpace ℝ (Fin 3)}
    (hβ₀ : 0 ≤ β₀) (hq : q ≠ 0) (hqw : q ≠ w) (hσ : 0 < σnSq)
    (aTVec aRVec : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ) (aBS v : Fin M → ℂ) :
    snr (channelRISTarget β₀ q w aTVec) Θ (channelBSRIS β₀ q aRVec aBS) v σnSq =
      ‖dotProduct (star aTVec) (Θ *ᵥ aRVec) * dotProduct (star aBS) v‖ ^ 2 /
        (‖q‖ ^ 2 * ‖q - w‖ ^ 2 * σnSq / β₀ ^ 2) := by
  rw [snr_def, effectiveChannel_channelBSRIS_channelRISTarget]
  have hβ1_nonneg : 0 ≤ beta1 β₀ q := beta1_nonneg hβ₀ q
  have hβ2_nonneg : 0 ≤ beta2 β₀ q w := beta2_nonneg hβ₀ q w
  have hnorm :
      ‖(Real.sqrt (beta2 β₀ q w) : ℂ) * (Real.sqrt (beta1 β₀ q) : ℂ) *
          (dotProduct (star aTVec) (Θ *ᵥ aRVec) * dotProduct (star aBS) v)‖ ^ 2 =
        beta2 β₀ q w * beta1 β₀ q *
          ‖dotProduct (star aTVec) (Θ *ᵥ aRVec) * dotProduct (star aBS) v‖ ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow,
      Real.sq_sqrt hβ2_nonneg, Real.sq_sqrt hβ1_nonneg]
  rw [hnorm, beta1_eq, beta2_eq]
  rcases eq_or_lt_of_le hβ₀ with rfl | hβ₀_pos
  · simp
  · have hq_ne : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
    have hqw_ne : ‖q - w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hqw)
    have hσ_ne : σnSq ≠ 0 := hσ.ne'
    have hβ_ne : β₀ ≠ 0 := hβ₀_pos.ne'
    field_simp [hq_ne, hqw_ne, hσ_ne, hβ_ne]

/-- Bilinear form simplification for a diagonal RIS configuration matrix
$\boldsymbol{\Theta} = \mathrm{diag}(\boldsymbol{\theta})$:
$\boldsymbol{a}_T^{\mathrm{H}} \mathrm{diag}(\boldsymbol{\theta}) \boldsymbol{a}_R =
\sum_{i=1}^N a_{T, i}^* \theta_i a_{R, i}$. -/
theorem dotProduct_star_diagonal_mulVec {N : ℕ} (aTVec θ aRVec : Fin N → ℂ) :
    dotProduct (star aTVec) (Matrix.diagonal θ *ᵥ aRVec) =
      ∑ i : Fin N, star (aTVec i) * θ i * aRVec i := by
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Inner-product reorganization
$\boldsymbol{a}_T^{\mathrm{H}} \mathrm{diag}(\boldsymbol{\theta}) \boldsymbol{a}_R =
\boldsymbol{\theta}^{\mathrm{T}} \tilde{\boldsymbol{a}}$ where
$\tilde{a}_i = a_{T, i}^* a_{R, i}$. -/
theorem dotProduct_star_diagonal_mulVec_eq_dotProduct {N : ℕ} (aTVec θ aRVec : Fin N → ℂ) :
    dotProduct (star aTVec) (Matrix.diagonal θ *ᵥ aRVec) =
      dotProduct θ (fun i ↦ star (aTVec i) * aRVec i) := by
  rw [dotProduct_star_diagonal_mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Factored instantaneous SNR for a diagonal RIS matrix $\mathrm{diag}(\boldsymbol{\theta})$,
separating the BS beamforming gain $|\boldsymbol{a}_{BS}^{\mathrm{H}} \boldsymbol{v}|^2$ and the
RIS array gain $|\sum_{i=1}^N a_{T, i}^* \theta_i a_{R, i}|^2$. -/
theorem snr_diagonal_eq {N M : ℕ} {β₀ σnSq : ℝ} {q w : EuclideanSpace ℝ (Fin 3)}
    (hβ₀ : 0 ≤ β₀) (hq : q ≠ 0) (hqw : q ≠ w) (hσ : 0 < σnSq)
    (aTVec θ aRVec : Fin N → ℂ) (aBS v : Fin M → ℂ) :
    snr (channelRISTarget β₀ q w aTVec) (Matrix.diagonal θ)
        (channelBSRIS β₀ q aRVec aBS) v σnSq =
      ‖dotProduct (star aBS) v‖ ^ 2 *
        ‖∑ i : Fin N, star (aTVec i) * θ i * aRVec i‖ ^ 2 /
        (‖q‖ ^ 2 * ‖q - w‖ ^ 2 * σnSq / β₀ ^ 2) := by
  rw [snr_eq_factored hβ₀ hq hqw hσ, dotProduct_star_diagonal_mulVec, norm_mul, mul_pow, mul_comm]

/-- For any passive RIS matrix $\boldsymbol{\Theta}$ and unit-modulus array responses
$\boldsymbol{a}_T, \boldsymbol{a}_R$, the RIS array gain magnitude satisfies
$|\boldsymbol{a}_T^{\mathrm{H}} \boldsymbol{\Theta} \boldsymbol{a}_R| \leq N$. -/
theorem norm_dotProduct_passive_aT_aR_le {N : ℕ} {Θ : Matrix (Fin N) (Fin N) ℂ}
    (hΘ : IsPassiveRISMatrix Θ) (lam θR φR θT φT : ℝ) (r : Fin 3 → ℝ)
    (cBar : Fin N → Fin 2 → ℝ) :
    ‖dotProduct (star (aT lam θT φT r cBar)) (Θ *ᵥ aR lam θR φR r cBar)‖ ≤ N := by
  rcases hΘ.exists_eq_diagonal with ⟨θ, hθ, rfl⟩
  rw [dotProduct_star_diagonal_mulVec]
  calc
    ‖∑ i : Fin N, star (aT lam θT φT r cBar i) * θ i * aR lam θR φR r cBar i‖
      ≤ ∑ i : Fin N, ‖star (aT lam θT φT r cBar i) * θ i * aR lam θR φR r cBar i‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_mul, norm_mul, norm_star, norm_aT_apply, norm_aR_apply, one_mul, mul_one]
        exact hθ.norm_le_one i
    _ = N := by simp

end CascadedChannelAndSNR

end

end Papers.arxiv_2105_03636
