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

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Direction-Cosine Differences and Exact Gaussian Perturbation Correlation

This module formalizes under standard Lean axioms the differential phase geometry, independent
three-axis zero-mean Gaussian orientation perturbation measure, and exact spatial correlation matrix
$\widetilde{\mathbf{A}}$ for a UAV-mounted reconfigurable intelligent surface (RIS) in
`arXiv:2105.03636v1`.

## Main declarations

* `Papers.arxiv_2105_03636.eta1`, `eta2`, `eta3`: direction-cosine differences between the
  RIS-to-target and BS-to-RIS propagation paths.
* `Papers.arxiv_2105_03636.tildeV`, `tildePhi`, `tildeA`: differential spatial frequency,
  per-element differential phase, and unit-modulus differential array response vector.
* `Papers.arxiv_2105_03636.tildePhi_eq_phase_diff`, `tildePhi_sub_eq`: exact trigonometric
  equivalence with the incoming/reflected plane-wave phase difference and elementwise phase-
  difference expansion.
* `Papers.arxiv_2105_03636.perturbationMeasure`, `iIndepFun_perturbationMeasure`,
  `hasLaw_coord_perturbationMeasure`, `tildeAMatrix`: three-axis independent zero-mean Gaussian
  perturbation law on $\mathbb{R}^3$, coordinate independence and Gaussian marginals, and exact
  spatial correlation matrix $[\widetilde{\mathbf{A}}]_{i\ell} = \mathbb{E}[\tilde{a}_i
  \tilde{a}_\ell^*]$.
* `Papers.arxiv_2105_03636.isHermitian_tildeAMatrix`, `posSemidef_tildeAMatrix`,
  `posSemidef_conj_tildeAMatrix`, `expectation_norm_sq_dotProduct_tildeA`,
  `tildeAMatrix_zero_var`: Hermitian symmetry, positive semidefiniteness of both
  $\widetilde{\mathbf{A}}$ and $\widetilde{\mathbf{A}}^*$, quadratic-form and SDR trace
  identities, and zero-variance rank-one reduction.

## Source correspondence

* Section III, lines 205–208: independent zero-mean Gaussian roll, pitch, and yaw perturbations
  $\mathbf{r} = [\psi_x, \psi_y, \psi_z]^{\mathrm{T}}$ (`perturbationMeasure`,
  `iIndepFun_perturbationMeasure`, `hasLaw_coord_perturbationMeasure`).
* Section IV.B, lines 411–435: differential response $\tilde{a}_i = a_{T,i}^* a_{R,i}$,
  quadratic-form expectation $\mathbb{E}[|\boldsymbol{\theta}^{\mathrm{T}}\tilde{\mathbf{a}}|^2]
  = \boldsymbol{\theta}^{\mathrm{T}}\widetilde{\mathbf{A}}\boldsymbol{\theta}^*$, and exact phase-
  difference identity (`tildeA`, `tildeAMatrix`, `expectation_norm_sq_dotProduct_tildeA`,
  `tildePhi_sub_eq`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_03636

open MeasureTheory ProbabilityTheory Matrix
open scoped Real NNReal ComplexOrder

/-! ### Direction-Cosine Differences and Differential Phases -/

/-- First direction-cosine difference
$\eta_1 = \cos\theta_T \cos\phi_T - \cos\theta_R \cos\phi_R$ between the reflected RIS-to-target
and incoming BS-to-RIS propagation directions. -/
noncomputable def eta1 (θR φR θT φT : ℝ) : ℝ :=
  Real.cos θT * Real.cos φT - Real.cos θR * Real.cos φR

/-- Unfolding lemma for `eta1`. -/
theorem eta1_def (θR φR θT φT : ℝ) :
    eta1 θR φR θT φT = Real.cos θT * Real.cos φT - Real.cos θR * Real.cos φR := by
  rfl

/-- Second direction-cosine difference
$\eta_2 = \cos\theta_T \sin\phi_T - \cos\theta_R \sin\phi_R$ between the reflected RIS-to-target
and incoming BS-to-RIS propagation directions. -/
noncomputable def eta2 (θR φR θT φT : ℝ) : ℝ :=
  Real.cos θT * Real.sin φT - Real.cos θR * Real.sin φR

/-- Unfolding lemma for `eta2`. -/
theorem eta2_def (θR φR θT φT : ℝ) :
    eta2 θR φR θT φT = Real.cos θT * Real.sin φT - Real.cos θR * Real.sin φR := by
  rfl

/-- Third direction-cosine difference $\eta_3 = \sin\theta_T - \sin\theta_R$ in elevation. -/
noncomputable def eta3 (θR θT : ℝ) : ℝ :=
  Real.sin θT - Real.sin θR

/-- Unfolding lemma for `eta3`. -/
theorem eta3_def (θR θT : ℝ) :
    eta3 θR θT = Real.sin θT - Real.sin θR := by
  rfl

/-- `eta1` vanishes when incoming and reflected angles coincide. -/
@[simp]
theorem eta1_self (θ φ : ℝ) : eta1 θ φ θ φ = 0 := by
  simp [eta1]

/-- `eta2` vanishes when incoming and reflected angles coincide. -/
@[simp]
theorem eta2_self (θ φ : ℝ) : eta2 θ φ θ φ = 0 := by
  simp [eta2]

/-- `eta3` vanishes when incoming and reflected elevation angles coincide. -/
@[simp]
theorem eta3_self (θ : ℝ) : eta3 θ θ = 0 := by
  simp [eta3]

/-- Euclidean norm bound $\eta_1^2 + \eta_2^2 + \eta_3^2 \le 4$ from unit direction vectors. -/
theorem eta_sum_sq_le_four (θR φR θT φT : ℝ) :
    eta1 θR φR θT φT ^ 2 + eta2 θR φR θT φT ^ 2 + eta3 θR θT ^ 2 ≤ 4 := by
  have hR : (Real.cos θR * Real.cos φR) ^ 2 + (Real.cos θR * Real.sin φR) ^ 2 +
      Real.sin θR ^ 2 = 1 := by
    calc
      (Real.cos θR * Real.cos φR) ^ 2 + (Real.cos θR * Real.sin φR) ^ 2 + Real.sin θR ^ 2
        = Real.cos θR ^ 2 * (Real.cos φR ^ 2 + Real.sin φR ^ 2) + Real.sin θR ^ 2 := by ring
      _ = Real.cos θR ^ 2 + Real.sin θR ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = 1 := Real.cos_sq_add_sin_sq θR
  have hT : (Real.cos θT * Real.cos φT) ^ 2 + (Real.cos θT * Real.sin φT) ^ 2 +
      Real.sin θT ^ 2 = 1 := by
    calc
      (Real.cos θT * Real.cos φT) ^ 2 + (Real.cos θT * Real.sin φT) ^ 2 + Real.sin θT ^ 2
        = Real.cos θT ^ 2 * (Real.cos φT ^ 2 + Real.sin φT ^ 2) + Real.sin θT ^ 2 := by ring
      _ = Real.cos θT ^ 2 + Real.sin θT ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = 1 := Real.cos_sq_add_sin_sq θT
  have hsum :
      (eta1 θR φR θT φT ^ 2 + eta2 θR φR θT φT ^ 2 + eta3 θR θT ^ 2) +
        ((Real.cos θT * Real.cos φT + Real.cos θR * Real.cos φR) ^ 2 +
          (Real.cos θT * Real.sin φT + Real.cos θR * Real.sin φR) ^ 2 +
          (Real.sin θT + Real.sin θR) ^ 2) = 4 := by
    unfold eta1 eta2 eta3
    linear_combination 2 * hT + 2 * hR
  have hnonneg :
      0 ≤ (Real.cos θT * Real.cos φT + Real.cos θR * Real.cos φR) ^ 2 +
        (Real.cos θT * Real.sin φT + Real.cos θR * Real.sin φR) ^ 2 +
        (Real.sin θT + Real.sin θR) ^ 2 := by positivity
  linarith

/-- Differential spatial frequency vector $\tilde{\mathbf{v}}(\mathbf{r}) \in \mathbb{R}^2$ on the
RIS plane induced by orientation angles $\mathbf{r} = [\psi_x, \psi_y, \psi_z]^{\mathrm{T}}$ at
carrier wavelength `lam`. -/
noncomputable def tildeV (lam θR φR θT φT : ℝ) (r : Fin 3 → ℝ) : Fin 2 → ℝ :=
  ![(2 * Real.pi / lam) *
      ((eta1 θR φR θT φT * Real.cos (r 2) + eta2 θR φR θT φT * Real.sin (r 2)) * Real.cos (r 1) +
        eta3 θR θT * Real.sin (r 1)),
    (2 * Real.pi / lam) *
      ((eta2 θR φR θT φT * Real.cos (r 2) - eta1 θR φR θT φT * Real.sin (r 2)) * Real.cos (r 0) +
        eta3 θR θT * Real.sin (r 0))]

/-- First ($x$-axis) component of the differential spatial frequency `tildeV`. -/
@[simp]
theorem tildeV_zero (lam θR φR θT φT : ℝ) (r : Fin 3 → ℝ) :
    tildeV lam θR φR θT φT r 0 =
      (2 * Real.pi / lam) *
        ((eta1 θR φR θT φT * Real.cos (r 2) + eta2 θR φR θT φT * Real.sin (r 2)) *
          Real.cos (r 1) + eta3 θR θT * Real.sin (r 1)) := by
  rfl

/-- Second ($y$-axis) component of the differential spatial frequency `tildeV`. -/
@[simp]
theorem tildeV_one (lam θR φR θT φT : ℝ) (r : Fin 3 → ℝ) :
    tildeV lam θR φR θT φT r 1 =
      (2 * Real.pi / lam) *
        ((eta2 θR φR θT φT * Real.cos (r 2) - eta1 θR φR θT φT * Real.sin (r 2)) *
          Real.cos (r 0) + eta3 θR θT * Real.sin (r 0)) := by
  rfl

/-- Differential phase shift $\tilde{\phi}(\mathbf{r}, \overline{\mathbf{c}})
= \tilde{\mathbf{v}}(\mathbf{r})^{\mathrm{T}} \overline{\mathbf{c}}$ at two-dimensional RIS element
coordinates $\overline{\mathbf{c}} = [x, y]^{\mathrm{T}}$. -/
noncomputable def tildePhi (lam θR φR θT φT : ℝ) (r : Fin 3 → ℝ) (cBar : Fin 2 → ℝ) : ℝ :=
  dotProduct (tildeV lam θR φR θT φT r) cBar

/-- Unfolding lemma for `tildePhi`. -/
theorem tildePhi_def (lam θR φR θT φT : ℝ) (r : Fin 3 → ℝ) (cBar : Fin 2 → ℝ) :
    tildePhi lam θR φR θT φT r cBar = dotProduct (tildeV lam θR φR θT φT r) cBar := by
  rfl

/-- Explicit two-coordinate expansion of `tildePhi`. -/
theorem tildePhi_eq (lam θR φR θT φT : ℝ) (r : Fin 3 → ℝ) (cBar : Fin 2 → ℝ) :
    tildePhi lam θR φR θT φT r cBar =
      tildeV lam θR φR θT φT r 0 * cBar 0 + tildeV lam θR φR θT φT r 1 * cBar 1 := by
  simp [tildePhi, dotProduct, Fin.sum_univ_two]

/-- Exact trigonometric identity equating `tildePhi` to the difference $\phi^T - \phi^R$ between
the reflected RIS-to-target phase shift and the incoming BS-to-RIS phase shift. -/
theorem tildePhi_eq_phase_diff (lam θR φR θT φT : ℝ) (r : Fin 3 → ℝ) (cBar : Fin 2 → ℝ) :
    tildePhi lam θR φR θT φT r cBar =
      ((2 * Real.pi / lam) *
          (Real.cos θT * Real.cos (φT - r 2) * Real.cos (r 1) + Real.sin θT * Real.sin (r 1)) *
          cBar 0 +
        (2 * Real.pi / lam) *
          (Real.cos θT * Real.sin (φT - r 2) * Real.cos (r 0) + Real.sin θT * Real.sin (r 0)) *
          cBar 1) -
      ((2 * Real.pi / lam) *
          (Real.cos θR * Real.cos (φR - r 2) * Real.cos (r 1) + Real.sin θR * Real.sin (r 1)) *
          cBar 0 +
        (2 * Real.pi / lam) *
          (Real.cos θR * Real.sin (φR - r 2) * Real.cos (r 0) + Real.sin θR * Real.sin (r 0)) *
          cBar 1) := by
  rw [tildePhi_eq, tildeV_zero, tildeV_one, eta1, eta2, eta3,
    Real.cos_sub φT (r 2), Real.cos_sub φR (r 2),
    Real.sin_sub φT (r 2), Real.sin_sub φR (r 2)]
  ring

/-- Linearity of `tildePhi` with respect to RIS element coordinate differences. -/
theorem tildePhi_sub (lam θR φR θT φT : ℝ) (r : Fin 3 → ℝ) (c₁ c₂ : Fin 2 → ℝ) :
    tildePhi lam θR φR θT φT r c₁ - tildePhi lam θR φR θT φT r c₂ =
      tildePhi lam θR φR θT φT r (c₁ - c₂) := by
  simp [tildePhi, dotProduct_sub]

/-- Exact elementwise differential phase difference $\tilde{\phi}_i - \tilde{\phi}_\ell$ in terms
of the direction-cosine differences $\eta_1, \eta_2, \eta_3$ and element displacements
$(x_i - x_\ell, y_i - y_\ell)$. -/
theorem tildePhi_sub_eq {N : ℕ} (lam θR φR θT φT : ℝ) (r : Fin 3 → ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    tildePhi lam θR φR θT φT r (cBar i) - tildePhi lam θR φR θT φT r (cBar ℓ) =
      (2 * Real.pi / lam) *
        ((eta1 θR φR θT φT * Real.cos (r 2) + eta2 θR φR θT φT * Real.sin (r 2)) *
          Real.cos (r 1) + eta3 θR θT * Real.sin (r 1)) *
        (cBar i 0 - cBar ℓ 0) +
      (2 * Real.pi / lam) *
        ((eta2 θR φR θT φT * Real.cos (r 2) - eta1 θR φR θT φT * Real.sin (r 2)) *
          Real.cos (r 0) + eta3 θR θT * Real.sin (r 0)) *
        (cBar i 1 - cBar ℓ 1) := by
  rw [tildePhi_sub, tildePhi_eq, tildeV_zero, tildeV_one, Pi.sub_apply, Pi.sub_apply]

/-- Continuity of the differential phase `tildePhi` as a function of the orientation vector `r`. -/
@[fun_prop]
theorem continuous_tildePhi (lam θR φR θT φT : ℝ) (cBar : Fin 2 → ℝ) :
    Continuous (fun r : Fin 3 → ℝ ↦ tildePhi lam θR φR θT φT r cBar) := by
  simp only [tildePhi_eq, tildeV_zero, tildeV_one]
  fun_prop

/-- Unit-modulus differential array response vector
$\tilde{\mathbf{a}}(\mathbf{r}) \in \mathbb{C}^N$ with entries
$\tilde{a}_i = e^{j \tilde{\phi}_i(\mathbf{r})}$. -/
noncomputable def tildeA {N : ℕ} (lam θR φR θT φT : ℝ) (r : Fin 3 → ℝ)
    (cBar : Fin N → Fin 2 → ℝ) : Fin N → ℂ :=
  fun i ↦ Complex.exp (Complex.I * (tildePhi lam θR φR θT φT r (cBar i) : ℂ))

/-- Entrywise evaluation of `tildeA`. -/
@[simp]
theorem tildeA_apply {N : ℕ} (lam θR φR θT φT : ℝ) (r : Fin 3 → ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i : Fin N) :
    tildeA lam θR φR θT φT r cBar i =
      Complex.exp (Complex.I * (tildePhi lam θR φR θT φT r (cBar i) : ℂ)) := by
  rfl

/-- Continuity of each component of `tildeA` in the orientation vector `r`. -/
@[fun_prop]
theorem continuous_tildeA {N : ℕ} (lam θR φR θT φT : ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i : Fin N) :
    Continuous (fun r : Fin 3 → ℝ ↦ tildeA lam θR φR θT φT r cBar i) := by
  simp only [tildeA_apply]
  have hphi := continuous_tildePhi lam θR φR θT φT (cBar i)
  fun_prop

/-- Every entry of `tildeA` has unit modulus $|\tilde{a}_i| = 1$. -/
theorem norm_tildeA {N : ℕ} (lam θR φR θT φT : ℝ) (r : Fin 3 → ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i : Fin N) :
    ‖tildeA lam θR φR θT φT r cBar i‖ = 1 := by
  rw [tildeA_apply, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Factorization $\tilde{a}_i = a_{T,i}^* a_{R,i}$ whenever $\tilde{\phi}_i = \phi_i^T - \phi_i^R$
with $a_{R,i} = e^{-j\phi_i^R}$ and $a_{T,i} = e^{-j\phi_i^T}$. -/
theorem tildeA_eq_star_mul {N : ℕ} (lam θR φR θT φT : ℝ) (r : Fin 3 → ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i : Fin N) {φRi φTi : ℝ}
    (hφ : tildePhi lam θR φR θT φT r (cBar i) = φTi - φRi) :
    tildeA lam θR φR θT φT r cBar i =
      star (Complex.exp (-Complex.I * (φTi : ℂ))) * Complex.exp (-Complex.I * (φRi : ℂ)) := by
  rw [tildeA_apply, hφ, Complex.ofReal_sub, RCLike.star_def, ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg, ← Complex.exp_add]
  congr 1
  ring

/-- Product $\tilde{a}_i \tilde{a}_\ell^* = e^{j(\tilde{\phi}_i - \tilde{\phi}_\ell)}$. -/
theorem tildeA_mul_star_tildeA {N : ℕ} (lam θR φR θT φT : ℝ) (r : Fin 3 → ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    tildeA lam θR φR θT φT r cBar i * star (tildeA lam θR φR θT φT r cBar ℓ) =
      Complex.exp (Complex.I *
        ((tildePhi lam θR φR θT φT r (cBar i) - tildePhi lam θR φR θT φT r (cBar ℓ) : ℝ) : ℂ)) := by
  rw [tildeA_apply, tildeA_apply, RCLike.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add, Complex.ofReal_sub]
  congr 1
  ring

/-- Diagonal product $\tilde{a}_i \tilde{a}_i^* = 1$. -/
theorem tildeA_mul_star_self {N : ℕ} (lam θR φR θT φT : ℝ) (r : Fin 3 → ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i : Fin N) :
    tildeA lam θR φR θT φT r cBar i * star (tildeA lam θR φR θT φT r cBar i) = 1 := by
  rw [tildeA_mul_star_tildeA, sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

/-! ### Gaussian Orientation Perturbation Measure and Exact Correlation Matrix -/

/-- Joint probability distribution of the mutually independent zero-mean Gaussian orientation
perturbations $\mathbf{r} = [\psi_x, \psi_y, \psi_z]^{\mathrm{T}}$ with axis variances
$\sigma^2 = [\sigma_{\psi,x}^2, \sigma_{\psi,y}^2, \sigma_{\psi,z}^2]^{\mathrm{T}}$. -/
noncomputable def perturbationMeasure (σSq : Fin 3 → ℝ≥0) : Measure (Fin 3 → ℝ) :=
  Measure.pi (fun k ↦ gaussianReal 0 (σSq k))

/-- Unfolding lemma for `perturbationMeasure`. -/
theorem perturbationMeasure_def (σSq : Fin 3 → ℝ≥0) :
    perturbationMeasure σSq = Measure.pi (fun k ↦ gaussianReal 0 (σSq k)) := by
  rfl

/-- `perturbationMeasure σSq` is a probability measure for all nonnegative variance vectors. -/
instance instIsProbabilityMeasurePerturbationMeasure (σSq : Fin 3 → ℝ≥0) :
    IsProbabilityMeasure (perturbationMeasure σSq) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun k ↦ gaussianReal 0 (σSq k))))

/-- The three orientation perturbation coordinates $\psi_x, \psi_y, \psi_z$ are mutually independent
under `perturbationMeasure σSq`. -/
theorem iIndepFun_perturbationMeasure (σSq : Fin 3 → ℝ≥0) :
    ProbabilityTheory.iIndepFun (fun k (r : Fin 3 → ℝ) ↦ r k) (perturbationMeasure σSq) := by
  rw [perturbationMeasure_def]
  exact ProbabilityTheory.iIndepFun_pi (fun k ↦ aemeasurable_id)

/-- Each coordinate $r_k$ has the zero-mean univariate Gaussian marginal distribution
`gaussianReal 0 (σSq k)` under `perturbationMeasure σSq`. -/
theorem hasLaw_coord_perturbationMeasure (σSq : Fin 3 → ℝ≥0) (k : Fin 3) :
    ProbabilityTheory.HasLaw (fun r : Fin 3 → ℝ ↦ r k) (gaussianReal 0 (σSq k))
      (perturbationMeasure σSq) := by
  rw [perturbationMeasure_def]
  exact (MeasureTheory.measurePreserving_eval (fun k ↦ gaussianReal 0 (σSq k)) k).hasLaw

/-- When all three orientation variances vanish, `perturbationMeasure 0` reduces to the Dirac point
mass at zero rotation $\mathbf{r} = \mathbf{0}$. -/
@[simp]
theorem perturbationMeasure_zero :
    perturbationMeasure 0 = Measure.dirac 0 := by
  rw [perturbationMeasure_def]
  refine Measure.pi_eq fun s hs ↦ ?_
  simp only [Pi.zero_apply, gaussianReal_zero_var]
  by_cases h0 : ∀ k : Fin 3, (0 : ℝ) ∈ s k
  · have hmem : (0 : Fin 3 → ℝ) ∈ Set.univ.pi s := fun k _ ↦ h0 k
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Set.indicator_of_mem hmem, Pi.one_apply]
    symm
    refine Finset.prod_eq_one fun k _ ↦ ?_
    rw [Measure.dirac_apply' _ (hs k), Set.indicator_of_mem (h0 k), Pi.one_apply]
  · push Not at h0
    obtain ⟨k₀, hk₀⟩ := h0
    have hmem : (0 : Fin 3 → ℝ) ∉ Set.univ.pi s := fun h ↦ hk₀ (h k₀ trivial)
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Set.indicator_of_notMem hmem]
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
    rw [Measure.dirac_apply' _ (hs k₀), Set.indicator_of_notMem hk₀]

/-- Integrability of $\tilde{a}_i(\mathbf{r}) \tilde{a}_\ell^*(\mathbf{r})$ under the Gaussian
perturbation measure `perturbationMeasure σSq`. -/
theorem integrable_tildeA_mul_star {N : ℕ} (lam θR φR θT φT : ℝ) (σSq : Fin 3 → ℝ≥0)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    Integrable
      (fun r ↦ tildeA lam θR φR θT φT r cBar i * star (tildeA lam θR φR θT φT r cBar ℓ))
      (perturbationMeasure σSq) := by
  have hcont : Continuous
      (fun r ↦ tildeA lam θR φR θT φT r cBar i * star (tildeA lam θR φR θT φT r cBar ℓ)) :=
    (continuous_tildeA lam θR φR θT φT cBar i).mul (continuous_tildeA lam θR φR θT φT cBar ℓ).star
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun r ↦ ?_)
  rw [norm_mul, norm_star, norm_tildeA, norm_tildeA, mul_one]

/-- Exact spatial correlation matrix $\widetilde{\mathbf{A}} \in \mathbb{C}^{N \times N}$ with
entries $[\widetilde{\mathbf{A}}]_{i\ell} = \mathbb{E}[\tilde{a}_i \tilde{a}_\ell^*]$ under the
Gaussian orientation perturbation distribution `perturbationMeasure σSq`. -/
noncomputable def tildeAMatrix {N : ℕ} (lam θR φR θT φT : ℝ) (σSq : Fin 3 → ℝ≥0)
    (cBar : Fin N → Fin 2 → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i ℓ ↦
    ∫ r, tildeA lam θR φR θT φT r cBar i * star (tildeA lam θR φR θT φT r cBar ℓ)
      ∂(perturbationMeasure σSq)

/-- Unfolding lemma for `tildeAMatrix`. -/
theorem tildeAMatrix_def {N : ℕ} (lam θR φR θT φT : ℝ) (σSq : Fin 3 → ℝ≥0)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    tildeAMatrix lam θR φR θT φT σSq cBar i ℓ =
      ∫ r, tildeA lam θR φR θT φT r cBar i * star (tildeA lam θR φR θT φT r cBar ℓ)
        ∂(perturbationMeasure σSq) := by
  rfl

/-- Entrywise phase-difference expectation formula
$[\widetilde{\mathbf{A}}]_{i\ell} = \mathbb{E}[e^{j(\tilde{\phi}_i - \tilde{\phi}_\ell)}]$. -/
theorem tildeAMatrix_apply {N : ℕ} (lam θR φR θT φT : ℝ) (σSq : Fin 3 → ℝ≥0)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    tildeAMatrix lam θR φR θT φT σSq cBar i ℓ =
      ∫ r, Complex.exp (Complex.I *
        ((tildePhi lam θR φR θT φT r (cBar i) - tildePhi lam θR φR θT φT r (cBar ℓ) : ℝ) : ℂ))
        ∂(perturbationMeasure σSq) := by
  simp_rw [tildeAMatrix_def, tildeA_mul_star_tildeA]

/-- Every entry of `tildeAMatrix` has modulus at most $1$. -/
theorem norm_tildeAMatrix_le_one {N : ℕ} (lam θR φR θT φT : ℝ) (σSq : Fin 3 → ℝ≥0)
    (cBar : Fin N → Fin 2 → ℝ) (i ℓ : Fin N) :
    ‖tildeAMatrix lam θR φR θT φT σSq cBar i ℓ‖ ≤ 1 := by
  rw [tildeAMatrix_def]
  calc
    ‖∫ r, tildeA lam θR φR θT φT r cBar i * star (tildeA lam θR φR θT φT r cBar ℓ)
        ∂(perturbationMeasure σSq)‖
      ≤ ∫ r, ‖tildeA lam θR φR θT φT r cBar i * star (tildeA lam θR φR θT φT r cBar ℓ)‖
          ∂(perturbationMeasure σSq) := norm_integral_le_integral_norm _
    _ = ∫ _, (1 : ℝ) ∂(perturbationMeasure σSq) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
        dsimp only
        rw [norm_mul, norm_star, norm_tildeA, norm_tildeA, mul_one]
    _ = 1 := by simp

/-- Every diagonal entry of `tildeAMatrix` is equal to $1$. -/
@[simp]
theorem tildeAMatrix_diag {N : ℕ} (lam θR φR θT φT : ℝ) (σSq : Fin 3 → ℝ≥0)
    (cBar : Fin N → Fin 2 → ℝ) (i : Fin N) :
    tildeAMatrix lam θR φR θT φT σSq cBar i i = 1 := by
  rw [tildeAMatrix_def]
  simp only [tildeA_mul_star_self]
  simp

/-- The correlation matrix `tildeAMatrix` is Hermitian ($\widetilde{\mathbf{A}}^{\mathrm{H}}
= \widetilde{\mathbf{A}}$). -/
theorem isHermitian_tildeAMatrix {N : ℕ} (lam θR φR θT φT : ℝ) (σSq : Fin 3 → ℝ≥0)
    (cBar : Fin N → Fin 2 → ℝ) :
    (tildeAMatrix lam θR φR θT φT σSq cBar).IsHermitian := by
  refine IsHermitian.ext fun i ℓ ↦ ?_
  rw [tildeAMatrix_def, tildeAMatrix_def, RCLike.star_def, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
  dsimp only
  rw [← RCLike.star_def, star_mul', star_star, mul_comm]

/-- Entrywise complex conjugation of `tildeAMatrix` equals its transpose
($\widetilde{\mathbf{A}}^* = \widetilde{\mathbf{A}}^{\mathrm{T}}$). -/
theorem map_star_tildeAMatrix {N : ℕ} (lam θR φR θT φT : ℝ) (σSq : Fin 3 → ℝ≥0)
    (cBar : Fin N → Fin 2 → ℝ) :
    (tildeAMatrix lam θR φR θT φT σSq cBar).map star =
      (tildeAMatrix lam θR φR θT φT σSq cBar)ᵀ := by
  ext i ℓ
  simpa [transpose_apply] using
    (isHermitian_tildeAMatrix lam θR φR θT φT σSq cBar).apply ℓ i

/-- Hermitian quadratic form identity
$\mathbf{x}^{\mathrm{H}} \widetilde{\mathbf{A}} \mathbf{x}
= \mathbb{E}\big[\big|\sum_i x_i^* \tilde{a}_i(\mathbf{r})\big|^2\big]$ for all
$\mathbf{x} \in \mathbb{C}^N$. -/
theorem star_dotProduct_tildeAMatrix_mulVec {N : ℕ} (lam θR φR θT φT : ℝ) (σSq : Fin 3 → ℝ≥0)
    (cBar : Fin N → Fin 2 → ℝ) (x : Fin N → ℂ) :
    star x ⬝ᵥ (tildeAMatrix lam θR φR θT φT σSq cBar *ᵥ x) =
      ((∫ r, ‖∑ i : Fin N, star (x i) * tildeA lam θR φR θT φT r cBar i‖ ^ 2
        ∂(perturbationMeasure σSq) : ℝ) : ℂ) := by
  have hint_pair : ∀ i ℓ : Fin N,
      Integrable (fun r ↦ star (x i) *
        (tildeA lam θR φR θT φT r cBar i * star (tildeA lam θR φR θT φT r cBar ℓ)) * x ℓ)
        (perturbationMeasure σSq) := fun i ℓ ↦
    ((integrable_tildeA_mul_star lam θR φR θT φT σSq cBar i ℓ).const_mul (star (x i))).mul_const
      (x ℓ)
  have hint_row : ∀ i : Fin N,
      Integrable (fun r ↦ ∑ ℓ : Fin N, star (x i) *
        (tildeA lam θR φR θT φT r cBar i * star (tildeA lam θR φR θT φT r cBar ℓ)) * x ℓ)
        (perturbationMeasure σSq) := fun i ↦
    integrable_finsetSum _ fun ℓ _ ↦ hint_pair i ℓ
  calc
    star x ⬝ᵥ (tildeAMatrix lam θR φR θT φT σSq cBar *ᵥ x)
      = ∑ i : Fin N, ∑ ℓ : Fin N,
          star (x i) * tildeAMatrix lam θR φR θT φT σSq cBar i ℓ * x ℓ := by
        simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
    _ = ∑ i : Fin N, ∑ ℓ : Fin N,
          ∫ r, star (x i) *
            (tildeA lam θR φR θT φT r cBar i * star (tildeA lam θR φR θT φT r cBar ℓ)) * x ℓ
            ∂(perturbationMeasure σSq) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [tildeAMatrix_def, ← integral_const_mul, ← integral_mul_const]
    _ = ∫ r, (∑ i : Fin N, ∑ ℓ : Fin N,
          star (x i) *
            (tildeA lam θR φR θT φT r cBar i * star (tildeA lam θR φR θT φT r cBar ℓ)) * x ℓ)
          ∂(perturbationMeasure σSq) := by
        simp_rw [← integral_finsetSum _ fun ℓ _ ↦ hint_pair _ ℓ]
        rw [← integral_finsetSum _ fun i _ ↦ hint_row i]
    _ = ∫ r, ((‖∑ i : Fin N, star (x i) * tildeA lam θR φR θT φT r cBar i‖ ^ 2 : ℝ) : ℂ)
          ∂(perturbationMeasure σSq) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
        dsimp only
        have hnorm :
            ((‖∑ i : Fin N, star (x i) * tildeA lam θR φR θT φT r cBar i‖ ^ 2 : ℝ) : ℂ) =
              (∑ i : Fin N, star (x i) * tildeA lam θR φR θT φT r cBar i) *
                star (∑ ℓ : Fin N, star (x ℓ) * tildeA lam θR φR θT φT r cBar ℓ) := by
          rw [Complex.ofReal_pow, RCLike.star_def, ← Complex.mul_conj']
        rw [hnorm, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [star_mul', star_star]
        ring
    _ = ((∫ r, ‖∑ i : Fin N, star (x i) * tildeA lam θR φR θT φT r cBar i‖ ^ 2
          ∂(perturbationMeasure σSq) : ℝ) : ℂ) := integral_ofReal

/-- The spatial correlation matrix `tildeAMatrix` is positive semidefinite. -/
theorem posSemidef_tildeAMatrix {N : ℕ} (lam θR φR θT φT : ℝ) (σSq : Fin 3 → ℝ≥0)
    (cBar : Fin N → Fin 2 → ℝ) :
    (tildeAMatrix lam θR φR θT φT σSq cBar).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_tildeAMatrix lam θR φR θT φT σSq cBar) fun x ↦ ?_
  rw [star_dotProduct_tildeAMatrix_mulVec, Complex.zero_le_real]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- The entrywise conjugate correlation matrix $\widetilde{\mathbf{A}}^*$ is positive
semidefinite. -/
theorem posSemidef_conj_tildeAMatrix {N : ℕ} (lam θR φR θT φT : ℝ) (σSq : Fin 3 → ℝ≥0)
    (cBar : Fin N → Fin 2 → ℝ) :
    ((tildeAMatrix lam θR φR θT φT σSq cBar).map star).PosSemidef := by
  rw [map_star_tildeAMatrix]
  exact (posSemidef_tildeAMatrix lam θR φR θT φT σSq cBar).transpose

/-- Exact complex quadratic-form identity
$\boldsymbol{\theta}^{\mathrm{T}} \widetilde{\mathbf{A}} \boldsymbol{\theta}^*
= \mathbb{E}[|\boldsymbol{\theta}^{\mathrm{T}} \tilde{\mathbf{a}}(\mathbf{r})|^2]$. -/
theorem dotProduct_tildeAMatrix_mulVec_star {N : ℕ} (lam θR φR θT φT : ℝ) (σSq : Fin 3 → ℝ≥0)
    (cBar : Fin N → Fin 2 → ℝ) (θ : Fin N → ℂ) :
    dotProduct θ (tildeAMatrix lam θR φR θT φT σSq cBar *ᵥ star θ) =
      ((∫ r, ‖dotProduct θ (tildeA lam θR φR θT φT r cBar)‖ ^ 2
        ∂(perturbationMeasure σSq) : ℝ) : ℂ) := by
  simpa [star_star, dotProduct] using
    star_dotProduct_tildeAMatrix_mulVec lam θR φR θT φT σSq cBar (star θ)

/-- Real-valued expectation identity
$\mathbb{E}[|\boldsymbol{\theta}^{\mathrm{T}} \tilde{\mathbf{a}}(\mathbf{r})|^2]
= \mathrm{Re}(\boldsymbol{\theta}^{\mathrm{T}} \widetilde{\mathbf{A}} \boldsymbol{\theta}^*)$. -/
theorem expectation_norm_sq_dotProduct_tildeA {N : ℕ} (lam θR φR θT φT : ℝ) (σSq : Fin 3 → ℝ≥0)
    (cBar : Fin N → Fin 2 → ℝ) (θ : Fin N → ℂ) :
    ∫ r, ‖dotProduct θ (tildeA lam θR φR θT φT r cBar)‖ ^ 2 ∂(perturbationMeasure σSq) =
      (dotProduct θ (tildeAMatrix lam θR φR θT φT σSq cBar *ᵥ star θ)).re := by
  rw [dotProduct_tildeAMatrix_mulVec_star, Complex.ofReal_re]

/-- The quadratic form $\boldsymbol{\theta}^{\mathrm{T}} \widetilde{\mathbf{A}}
\boldsymbol{\theta}^*$ has zero imaginary part. -/
@[simp]
theorem im_dotProduct_tildeAMatrix_mulVec_star {N : ℕ} (lam θR φR θT φT : ℝ) (σSq : Fin 3 → ℝ≥0)
    (cBar : Fin N → Fin 2 → ℝ) (θ : Fin N → ℂ) :
    (dotProduct θ (tildeAMatrix lam θR φR θT φT σSq cBar *ᵥ star θ)).im = 0 := by
  rw [dotProduct_tildeAMatrix_mulVec_star, Complex.ofReal_im]

/-- Semidefinite-lifting trace identity
$\boldsymbol{\theta}^{\mathrm{T}} \widetilde{\mathbf{A}} \boldsymbol{\theta}^*
= \mathrm{tr}(\widetilde{\mathbf{A}}^* \, \boldsymbol{\theta}\boldsymbol{\theta}^{\mathrm{H}})$. -/
theorem dotProduct_tildeAMatrix_mulVec_star_eq_trace {N : ℕ} (lam θR φR θT φT : ℝ)
    (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) (θ : Fin N → ℂ) :
    dotProduct θ (tildeAMatrix lam θR φR θT φT σSq cBar *ᵥ star θ) =
      Matrix.trace ((tildeAMatrix lam θR φR θT φT σSq cBar).map star *
        Matrix.vecMulVec θ (star θ)) := by
  rw [map_star_tildeAMatrix]
  simp only [dotProduct, mulVec, Pi.star_apply, trace, diag_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp only [transpose_apply, vecMulVec_apply, Pi.star_apply]
  ring

/-- Zero-variance (perturbation-agnostic) specialization: when $\sigma^2 = \mathbf{0}$,
`tildeAMatrix` reduces to the rank-one outer product
$\tilde{\mathbf{a}}(\mathbf{0})\tilde{\mathbf{a}}(\mathbf{0})^{\mathrm{H}}$. -/
theorem tildeAMatrix_zero_var {N : ℕ} (lam θR φR θT φT : ℝ) (cBar : Fin N → Fin 2 → ℝ) :
    tildeAMatrix lam θR φR θT φT 0 cBar =
      Matrix.vecMulVec (tildeA lam θR φR θT φT 0 cBar) (star (tildeA lam θR φR θT φT 0 cBar)) := by
  ext i ℓ
  have hcont : Continuous
      (fun r ↦ tildeA lam θR φR θT φT r cBar i * star (tildeA lam θR φR θT φT r cBar ℓ)) :=
    (continuous_tildeA lam θR φR θT φT cBar i).mul (continuous_tildeA lam θR φR θT φT cBar ℓ).star
  rw [tildeAMatrix_def, perturbationMeasure_zero,
    integral_dirac' _ 0 hcont.stronglyMeasurable, vecMulVec_apply, Pi.star_apply]

end Papers.arxiv_2105_03636
