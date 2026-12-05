module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Ma, Yunqi Zhang, Hang Li, Junchang
   Sun, Jia Shi, Han Zhang, Chao Shen, Shiyin Li, "Covert Beamforming Design for Intelligent
   Reflecting Surface Assisted IoT Networks", arXiv:2109.00324 (v1),
   https://arxiv.org/abs/2109.00324. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.GaussianChannel
public import TauCeti.InformationTheory.KullbackLeibler.Pinsker
public import TauCeti.Probability.Distributions.Gaussian.Density
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# IRS-Assisted Covert IoT Network: System Model and Covert Constraints

This module formalizes Section II of Shuai Ma et al., *Covert Beamforming Design for Intelligent
Reflecting Surface Assisted IoT Networks* (`arXiv:2109.00324v1`), building on the canonical
complex Gaussian channel infrastructure in `PaperLib.InformationTheory.GaussianChannel` and
the total-variation / Pinsker infrastructure in `TauCeti`.

## Main declarations

* `pathLoss`, `ricianChannel`, `ulaSteeringVector`: Section II large-scale path-loss, Rician
  small-scale fading, and ULA steering-vector channel primitives.
* `IRSNetwork`, `irsDiag`, `UnitModulusPhase`, `PowerConstraint`: `N`-antenna Alice, `M`-unit
  IRS, single-antenna Bob and Willie parameters and feasibility predicates.
* `effectiveBobRow`, `effectiveWillieRow`, `effectiveBobGain`, `effectiveWillieGain`, `bobRate`:
  effective end-to-end channels (eqs. `(6)`, `(7)`, `(8)`) and Bob's rate linked to
  `InformationTheory.complexAWGNCapacityBits`.
* `willieVarNull`, `willieVarAlt`, `willieLawNull`, `willieLawAlt`, `willieLikelihood`,
  `willieLawNull_eq_withDensity`, `willieLawAlt_eq_withDensity`: Willie's hypothesis laws
  `p₀`, `p₁` and their complex Lebesgue densities (`\eqref{C_8}`).
* `detectionErrorProb`, `covertTV`, `detectionErrorProb_ge_one_sub_covertTV`,
  `iInf_detectionErrorProb_eq_one_sub_covertTV`, `covertTV_le_sqrt_half_klDiv_left`,
  `covertTV_le_sqrt_half_klDiv_right`, `toReal_klDiv_willieLawNull_willieLawAlt`,
  `toReal_klDiv_willieLawAlt_willieLawNull`, `one_sub_eps_le_detectionErrorProb_of_kl_null_alt`,
  `one_sub_eps_le_detectionErrorProb_of_kl_alt_null`: Willie's detection error probability
  (`\eqref{xi}`), TV minimax identity (`\eqref{C_7}`), Pinsker inequalities
  (`\eqref{C_3}`–`\eqref{C_4}`), exact KL formulas (`\eqref{C_5}`–`\eqref{C_6}`), and covertness
  sufficiency (`\eqref{Dp0p1}`).

## Errata notes

* Eq. `(1a)`–`(1b)` in the source writes `1 + K` instead of `1 + K_j` in the first square-root
  denominator; `ricianChannel` uses normalized weights `K / (1 + K)` and `1 / (1 + K)`.
* After eq. `(2b)`, the source writes `\lambda = d_r / 2 = d_t / 2` for half-wavelength array
  spacing (`d_r = d_t = \lambda / 2`); `ulaSteeringVector` accepts explicit `d` and `lam`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ComplexOrder Matrix RealInnerProductSpace

namespace Papers.arxiv_2109_00324

/-! ### 1. Channel Propagation Primitives -/

section ChannelPrimitives

/-- Large-scale path-loss amplitude factor
$\mathrm{PL} = \sqrt{\zeta_0 (d_0 / d)^\alpha}$. -/
noncomputable def pathLoss (ζ₀ d₀ d α : ℝ) : ℝ :=
  Real.sqrt (ζ₀ * (d₀ / d) ^ α)

/-- Definitional unfolding of `pathLoss`. -/
theorem pathLoss_def (ζ₀ d₀ d α : ℝ) :
    pathLoss ζ₀ d₀ d α = Real.sqrt (ζ₀ * (d₀ / d) ^ α) := by
  rfl

/-- `pathLoss` is always nonnegative. -/
theorem pathLoss_nonneg (ζ₀ d₀ d α : ℝ) : 0 ≤ pathLoss ζ₀ d₀ d α :=
  Real.sqrt_nonneg _

/-- `pathLoss` is strictly positive when `0 < ζ₀`, `0 < d₀`, and `0 < d`. -/
theorem pathLoss_pos {ζ₀ d₀ d : ℝ} (α : ℝ) (hζ : 0 < ζ₀) (hd₀ : 0 < d₀) (hd : 0 < d) :
    0 < pathLoss ζ₀ d₀ d α := by
  rw [pathLoss_def]
  exact Real.sqrt_pos.mpr (mul_pos hζ (Real.rpow_pos_of_pos (div_pos hd₀ hd) α))

/-- Rician fading matrix combination
$\sqrt{\frac{K}{1 + K}} \mathbf{H}^{\mathrm{LOS}} +
\sqrt{\frac{1}{1 + K}} \mathbf{H}^{\mathrm{NLOS}}$,
fixing the subscript omission `1 + K` vs `1 + K_j` in eqs. `(1a)`–`(1b)`. -/
noncomputable def ricianChannel {m n : Type*} (K : ℝ) (hLOS hNLOS : Matrix m n ℂ) :
    Matrix m n ℂ :=
  (Real.sqrt (K / (1 + K)) : ℂ) • hLOS + (Real.sqrt (1 / (1 + K)) : ℂ) • hNLOS

/-- Definitional unfolding of `ricianChannel`. -/
theorem ricianChannel_def {m n : Type*} (K : ℝ) (hLOS hNLOS : Matrix m n ℂ) :
    ricianChannel K hLOS hNLOS =
      (Real.sqrt (K / (1 + K)) : ℂ) • hLOS + (Real.sqrt (1 / (1 + K)) : ℂ) • hNLOS := by
  rfl

/-- The squared Rician LoS and NLoS amplitude weights sum to `1` whenever `0 ≤ K`. -/
theorem ricianChannel_weights_sq_sum {K : ℝ} (hK : 0 ≤ K) :
    Real.sqrt (K / (1 + K)) ^ 2 + Real.sqrt (1 / (1 + K)) ^ 2 = 1 := by
  have hden : 0 < 1 + K := by linarith
  rw [Real.sq_sqrt (div_nonneg hK hden.le), Real.sq_sqrt (div_nonneg zero_le_one hden.le)]
  field_simp [hden.ne']
  ring

/-- Uniform linear array (ULA) steering vector $\mathbf{a} \in \mathbb{C}^N$ from eq. `(2a)`–`(2b)`,
whose $k$-th entry (`0 ≤ k < N`) is
$\exp(-j \cdot 2\pi \frac{d}{\lambda} k \sin\varphi)$ after conjugate transpose. -/
noncomputable def ulaSteeringVector (d lam φ : ℝ) (N : ℕ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun k : Fin N ↦
    Complex.exp (-Complex.I * (((2 * Real.pi * (d / lam) * Real.sin φ * (k : ℕ)) : ℝ) : ℂ))

/-- Entry evaluation of `ulaSteeringVector`. -/
@[simp, grind =]
theorem ulaSteeringVector_apply (d lam φ : ℝ) (N : ℕ) (k : Fin N) :
    ulaSteeringVector d lam φ N k =
      Complex.exp
        (-Complex.I * (((2 * Real.pi * (d / lam) * Real.sin φ * (k : ℕ)) : ℝ) : ℂ)) := by
  rfl

/-- Every entry of `ulaSteeringVector` has unit modulus. -/
theorem norm_ulaSteeringVector_apply (d lam φ : ℝ) (N : ℕ) (k : Fin N) :
    ‖ulaSteeringVector d lam φ N k‖ = 1 := by
  rw [ulaSteeringVector_apply,
    show -Complex.I * (((2 * Real.pi * (d / lam) * Real.sin φ * (k : ℕ)) : ℝ) : ℂ) =
        ((-(2 * Real.pi * (d / lam) * Real.sin φ * (k : ℕ)) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Squared Euclidean norm of an `N`-element ULA steering vector equals `N`. -/
theorem norm_sq_ulaSteeringVector (d lam φ : ℝ) (N : ℕ) :
    ‖ulaSteeringVector d lam φ N‖ ^ 2 = N := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [norm_ulaSteeringVector_apply, one_pow, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, mul_one]

end ChannelPrimitives

/-! ### 2. IRS Covert Network Model and Effective Channels -/

section NetworkModel

/-- System parameters for the IRS-assisted covert communication network (Section II) with an
`N`-antenna Alice, an `M`-element IRS, a single-antenna Bob, and a single-antenna Willie. -/
structure IRSNetwork (N M : ℕ) where
  /-- Direct Alice-to-Bob channel $\mathbf{h}_{\mathrm{AB}} \in \mathbb{C}^N$. -/
  h_AB : EuclideanSpace ℂ (Fin N)
  /-- Direct Alice-to-Willie channel $\mathbf{h}_{\mathrm{AW}} \in \mathbb{C}^N$. -/
  h_AW : EuclideanSpace ℂ (Fin N)
  /-- IRS-to-Bob channel $\mathbf{h}_{\mathrm{IB}} \in \mathbb{C}^M$. -/
  h_IB : EuclideanSpace ℂ (Fin M)
  /-- IRS-to-Willie channel $\mathbf{h}_{\mathrm{IW}} \in \mathbb{C}^M$. -/
  h_IW : EuclideanSpace ℂ (Fin M)
  /-- Alice-to-IRS channel matrix $\mathbf{H}_{\mathrm{AI}} \in \mathbb{C}^{M \times N}$. -/
  H_AI : Matrix (Fin M) (Fin N) ℂ
  /-- Bob's receiver noise variance $\sigma_{\mathrm{b}}^2$. -/
  σB_sq : ℝ
  /-- Willie's receiver noise variance $\sigma_{\mathrm{w}}^2$. -/
  σW_sq : ℝ
  /-- Alice's maximum transmit power $P_{\mathrm{total}}$. -/
  P_total : ℝ

/-- Diagonal IRS phase-shift reflection matrix $\mathbf{Q} = \mathrm{diag}(\mathbf{q})$. -/
def irsDiag {M : ℕ} (q : Fin M → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal q

/-- Definitional unfolding of `irsDiag`. -/
theorem irsDiag_def {M : ℕ} (q : Fin M → ℂ) :
    irsDiag q = Matrix.diagonal q := by
  rfl

/-- Unit-modulus IRS reflection phase-shift constraint (`\eqref{qn}`):
`|q m| = 1` for all `m : Fin M`. -/
def UnitModulusPhase {M : ℕ} (q : Fin M → ℂ) : Prop :=
  ∀ m : Fin M, ‖q m‖ = 1

/-- Definitional unfolding of `UnitModulusPhase`. -/
theorem unitModulusPhase_def {M : ℕ} (q : Fin M → ℂ) :
    UnitModulusPhase q = ∀ m : Fin M, ‖q m‖ = 1 := by
  rfl

/-- `UnitModulusPhase` iff characterization. -/
@[simp, grind =]
theorem unitModulusPhase_iff {M : ℕ} {q : Fin M → ℂ} :
    UnitModulusPhase q ↔ ∀ m : Fin M, ‖q m‖ = 1 := by
  rfl

/-- Unit-modulus complex exponentials `θ ↦ fun m ↦ exp (j θ_m)` satisfy `UnitModulusPhase`. -/
theorem unitModulusPhase_exp {M : ℕ} (θ : Fin M → ℝ) :
    UnitModulusPhase (fun m ↦ Complex.exp (Complex.I * (θ m : ℂ))) := by
  rw [unitModulusPhase_iff]
  intro m
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I (θ m)

/-- Transmit power constraint (`(4)`): `‖w_b‖ ^ 2 ≤ P_total`. -/
def PowerConstraint {N : ℕ} (P_total : ℝ) (w_b : EuclideanSpace ℂ (Fin N)) : Prop :=
  ‖w_b‖ ^ 2 ≤ P_total

/-- Definitional unfolding of `PowerConstraint`. -/
theorem powerConstraint_def {N : ℕ} (P_total : ℝ) (w_b : EuclideanSpace ℂ (Fin N)) :
    PowerConstraint P_total w_b = (‖w_b‖ ^ 2 ≤ P_total) := by
  rfl

/-- `PowerConstraint` iff characterization. -/
@[simp, grind =]
theorem powerConstraint_iff {N : ℕ} {P_total : ℝ} {w_b : EuclideanSpace ℂ (Fin N)} :
    PowerConstraint P_total w_b ↔ ‖w_b‖ ^ 2 ≤ P_total := by
  rfl

/-- Euclidean squared norm in `EuclideanSpace ℂ (Fin N)` expressed via the matrix dot product
`(star w.ofLp ⬝ᵥ w.ofLp).re`. -/
theorem norm_sq_euclideanSpace_eq_re_star_dotProduct {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) :
    ‖w‖ ^ 2 = (star w.ofLp ⬝ᵥ w.ofLp).re := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Effective end-to-end channel row vector to Bob:
$\mathbf{t}_{\mathrm{B}}(\mathbf{q}) = \mathbf{h}_{\mathrm{IB}}^H \mathbf{Q}
\mathbf{H}_{\mathrm{AI}} + \mathbf{h}_{\mathrm{AB}}^H$. -/
def effectiveBobRow {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ) : Fin N → ℂ :=
  Matrix.vecMul (star net.h_IB.ofLp) (irsDiag q * net.H_AI) + star net.h_AB.ofLp

/-- Effective end-to-end channel row vector to Willie:
$\mathbf{t}_{\mathrm{W}}(\mathbf{q}) = \mathbf{h}_{\mathrm{IW}}^H \mathbf{Q}
\mathbf{H}_{\mathrm{AI}} + \mathbf{h}_{\mathrm{AW}}^H$. -/
def effectiveWillieRow {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ) : Fin N → ℂ :=
  Matrix.vecMul (star net.h_IW.ofLp) (irsDiag q * net.H_AI) + star net.h_AW.ofLp

/-- Definitional unfolding of `effectiveBobRow`. -/
theorem effectiveBobRow_def {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ) :
    effectiveBobRow net q =
      Matrix.vecMul (star net.h_IB.ofLp) (irsDiag q * net.H_AI) + star net.h_AB.ofLp := by
  rfl

/-- Definitional unfolding of `effectiveWillieRow`. -/
theorem effectiveWillieRow_def {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ) :
    effectiveWillieRow net q =
      Matrix.vecMul (star net.h_IW.ofLp) (irsDiag q * net.H_AI) + star net.h_AW.ofLp := by
  rfl

/-- Coordinate formula for `effectiveBobRow net q j`. -/
@[simp, grind =]
theorem effectiveBobRow_apply {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ) (j : Fin N) :
    effectiveBobRow net q j =
      (∑ i : Fin M, star (net.h_IB i) * q i * net.H_AI i j) + star (net.h_AB j) := by
  rw [effectiveBobRow_def]
  simp only [Pi.add_apply, Matrix.vecMul, dotProduct, Matrix.mul_apply, irsDiag_def,
    Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Pi.star_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change star (net.h_IB i) * (q i * net.H_AI i j) = star (net.h_IB i) * q i * net.H_AI i j
  ring

/-- Coordinate formula for `effectiveWillieRow net q j`. -/
@[simp, grind =]
theorem effectiveWillieRow_apply {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ) (j : Fin N) :
    effectiveWillieRow net q j =
      (∑ i : Fin M, star (net.h_IW i) * q i * net.H_AI i j) + star (net.h_AW j) := by
  rw [effectiveWillieRow_def]
  simp only [Pi.add_apply, Matrix.vecMul, dotProduct, Matrix.mul_apply, irsDiag_def,
    Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Pi.star_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change star (net.h_IW i) * (q i * net.H_AI i j) = star (net.h_IW i) * q i * net.H_AI i j
  ring

/-- Effective scalar complex channel gain at Bob,
$(\mathbf{h}_{\mathrm{IB}}^H \mathbf{Q} \mathbf{H}_{\mathrm{AI}} +
\mathbf{h}_{\mathrm{AB}}^H) \mathbf{w}_{\mathrm{b}}$. -/
def effectiveBobGain {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    (w_b : EuclideanSpace ℂ (Fin N)) : ℂ :=
  effectiveBobRow net q ⬝ᵥ w_b.ofLp

/-- Effective scalar complex channel gain at Willie,
$(\mathbf{h}_{\mathrm{IW}}^H \mathbf{Q} \mathbf{H}_{\mathrm{AI}} +
\mathbf{h}_{\mathrm{AW}}^H) \mathbf{w}_{\mathrm{b}}$. -/
def effectiveWillieGain {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    (w_b : EuclideanSpace ℂ (Fin N)) : ℂ :=
  effectiveWillieRow net q ⬝ᵥ w_b.ofLp

/-- Definitional unfolding of `effectiveBobGain`. -/
theorem effectiveBobGain_def {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    (w_b : EuclideanSpace ℂ (Fin N)) :
    effectiveBobGain net q w_b = effectiveBobRow net q ⬝ᵥ w_b.ofLp := by
  rfl

/-- Definitional unfolding of `effectiveWillieGain`. -/
theorem effectiveWillieGain_def {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    (w_b : EuclideanSpace ℂ (Fin N)) :
    effectiveWillieGain net q w_b = effectiveWillieRow net q ⬝ᵥ w_b.ofLp := by
  rfl

/-- Bilinear cascade form of `effectiveBobGain`:
`(star net.h_IB.ofLp) ⬝ᵥ (irsDiag q *ᵥ (net.H_AI *ᵥ w_b.ofLp)) + star net.h_AB.ofLp ⬝ᵥ w_b.ofLp`. -/
theorem effectiveBobGain_eq_cascade {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    (w_b : EuclideanSpace ℂ (Fin N)) :
    effectiveBobGain net q w_b =
      star net.h_IB.ofLp ⬝ᵥ (irsDiag q *ᵥ (net.H_AI *ᵥ w_b.ofLp)) +
        star net.h_AB.ofLp ⬝ᵥ w_b.ofLp := by
  rw [effectiveBobGain_def, effectiveBobRow_def, add_dotProduct, ← Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_mulVec]

/-- Bilinear cascade form of `effectiveWillieGain`:
`(star net.h_IW.ofLp) ⬝ᵥ (irsDiag q *ᵥ (net.H_AI *ᵥ w_b.ofLp)) + star net.h_AW.ofLp ⬝ᵥ w_b.ofLp`. -/
theorem effectiveWillieGain_eq_cascade {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    (w_b : EuclideanSpace ℂ (Fin N)) :
    effectiveWillieGain net q w_b =
      star net.h_IW.ofLp ⬝ᵥ (irsDiag q *ᵥ (net.H_AI *ᵥ w_b.ofLp)) +
        star net.h_AW.ofLp ⬝ᵥ w_b.ofLp := by
  rw [effectiveWillieGain_def, effectiveWillieRow_def, add_dotProduct, ← Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_mulVec]

/-- Bob's instantaneous achievable covert rate (`\eqref{rateb}`):
$R_{\mathrm{b}} = \log_2\!\left(1 + |t_{\mathrm{B}} \mathbf{w}_{\mathrm{b}}|^2 /
\sigma_{\mathrm{b}}^2\right)$. -/
noncomputable def bobRate {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    (w_b : EuclideanSpace ℂ (Fin N)) : ℝ :=
  Real.logb 2 (1 + ‖effectiveBobGain net q w_b‖ ^ 2 / net.σB_sq)

/-- Definitional unfolding of `bobRate`. -/
theorem bobRate_def {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    (w_b : EuclideanSpace ℂ (Fin N)) :
    bobRate net q w_b = Real.logb 2 (1 + ‖effectiveBobGain net q w_b‖ ^ 2 / net.σB_sq) := by
  rfl

/-- `bobRate` coincides with unit-power `InformationTheory.complexAWGNCapacityBits`. -/
@[simp, grind =]
theorem bobRate_eq_complexAWGNCapacityBits {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    (w_b : EuclideanSpace ℂ (Fin N)) :
    bobRate net q w_b =
      InformationTheory.complexAWGNCapacityBits (effectiveBobGain net q w_b) 1 net.σB_sq := by
  simp [bobRate_def, InformationTheory.complexAWGNCapacityBits_def]

/-- `bobRate` is nonnegative whenever `0 ≤ net.σB_sq`. -/
theorem bobRate_nonneg {N M : ℕ} (net : IRSNetwork N M) (hσ : 0 ≤ net.σB_sq) (q : Fin M → ℂ)
    (w_b : EuclideanSpace ℂ (Fin N)) :
    0 ≤ bobRate net q w_b := by
  rw [bobRate_eq_complexAWGNCapacityBits]
  exact InformationTheory.complexAWGNCapacityBits_nonneg zero_le_one hσ

/-- Monotone equivalence between `bobRate` and squared effective channel gain
`‖effectiveBobGain‖ ^ 2` when `0 < net.σB_sq`. -/
theorem bobRate_le_bobRate_iff {N M : ℕ} (net : IRSNetwork N M) (hσ : 0 < net.σB_sq)
    (q₁ q₂ : Fin M → ℂ) (w₁ w₂ : EuclideanSpace ℂ (Fin N)) :
    bobRate net q₁ w₁ ≤ bobRate net q₂ w₂ ↔
      ‖effectiveBobGain net q₁ w₁‖ ^ 2 ≤ ‖effectiveBobGain net q₂ w₂‖ ^ 2 := by
  have h1 : 0 < 1 + ‖effectiveBobGain net q₁ w₁‖ ^ 2 / net.σB_sq := by positivity
  have h2 : 0 < 1 + ‖effectiveBobGain net q₂ w₂‖ ^ 2 / net.σB_sq := by positivity
  rw [bobRate_def, bobRate_def, Real.logb_le_logb one_lt_two h1 h2]
  constructor
  · intro h
    have hdiv : ‖effectiveBobGain net q₁ w₁‖ ^ 2 / net.σB_sq ≤
        ‖effectiveBobGain net q₂ w₂‖ ^ 2 / net.σB_sq := by linarith
    exact (div_le_div_iff_of_pos_right hσ).mp hdiv
  · intro h
    gcongr

/-- For unit-power complex Gaussian signaling $x_{\mathrm{b}} \sim \mathcal{CN}(0, 1)$, Bob's
mutual information in bits across the effective scalar AWGN channel equals `bobRate`. -/
theorem bobRate_eq_channelMutualInfo {N M : ℕ} (net : IRSNetwork N M) (hσ : 0 < net.σB_sq)
    (q : Fin M → ℂ) (w_b : EuclideanSpace ℂ (Fin N)) :
    (InformationTheory.channelMutualInfo (InformationTheory.complexGaussian1D 0 1)
        (InformationTheory.complexAWGNKernel (effectiveBobGain net q w_b) net.σB_sq)).toReal /
        Real.log 2 =
      bobRate net q w_b := by
  rw [InformationTheory.toReal_channelMutualInfo_complexGaussian1D_complexAWGNKernel_div_log_two
      (effectiveBobGain net q w_b) zero_le_one hσ,
    bobRate_eq_complexAWGNCapacityBits]

end NetworkModel

/-! ### 3. Willie's Hypothesis Laws, Likelihood Densities, TV Identity, and Pinsker Bounds -/

section CovertConstraints

/-- Willie's received signal variance under $\mathcal{H}_0$: $\lambda_0 = \sigma_{\mathrm{w}}^2$. -/
def willieVarNull {N M : ℕ} (net : IRSNetwork N M) : ℝ :=
  net.σW_sq

/-- Willie's received signal variance under $\mathcal{H}_1$:
$\lambda_1 = |(\mathbf{h}_{\mathrm{IW}}^H \mathbf{Q} \mathbf{H}_{\mathrm{AI}} +
\mathbf{h}_{\mathrm{AW}}^H) \mathbf{w}_{\mathrm{b}}|^2 + \sigma_{\mathrm{w}}^2$. -/
noncomputable def willieVarAlt {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    (w_b : EuclideanSpace ℂ (Fin N)) : ℝ :=
  ‖effectiveWillieGain net q w_b‖ ^ 2 + net.σW_sq

/-- Definitional unfolding of `willieVarNull`. -/
theorem willieVarNull_def {N M : ℕ} (net : IRSNetwork N M) :
    willieVarNull net = net.σW_sq := by
  rfl

/-- Definitional unfolding of `willieVarAlt`. -/
theorem willieVarAlt_def {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    (w_b : EuclideanSpace ℂ (Fin N)) :
    willieVarAlt net q w_b = ‖effectiveWillieGain net q w_b‖ ^ 2 + net.σW_sq := by
  rfl

/-- `willieVarNull net ≤ willieVarAlt net q w_b`. -/
theorem willieVarNull_le_willieVarAlt {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    (w_b : EuclideanSpace ℂ (Fin N)) :
    willieVarNull net ≤ willieVarAlt net q w_b := by
  rw [willieVarNull_def, willieVarAlt_def]
  linarith [sq_nonneg ‖effectiveWillieGain net q w_b‖]

/-- `willieVarNull` is positive when `0 < net.σW_sq`. -/
theorem willieVarNull_pos {N M : ℕ} (net : IRSNetwork N M) (hσ : 0 < net.σW_sq) :
    0 < willieVarNull net :=
  hσ

/-- `willieVarAlt` is positive when `0 < net.σW_sq`. -/
theorem willieVarAlt_pos {N M : ℕ} (net : IRSNetwork N M) (hσ : 0 < net.σW_sq)
    (q : Fin M → ℂ) (w_b : EuclideanSpace ℂ (Fin N)) :
    0 < willieVarAlt net q w_b :=
  lt_of_lt_of_le (willieVarNull_pos net hσ) (willieVarNull_le_willieVarAlt net q w_b)

/-- Willie's received signal law $p_0 = \mathcal{CN}(0, \lambda_0)$ under $\mathcal{H}_0$. -/
noncomputable def willieLawNull {N M : ℕ} (net : IRSNetwork N M) : Measure ℂ :=
  InformationTheory.complexGaussian1D 0 (willieVarNull net)

/-- Willie's received signal law $p_1 = \mathcal{CN}(0, \lambda_1)$ under $\mathcal{H}_1$. -/
noncomputable def willieLawAlt {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    (w_b : EuclideanSpace ℂ (Fin N)) : Measure ℂ :=
  InformationTheory.complexGaussian1D 0 (willieVarAlt net q w_b)

/-- Definitional unfolding of `willieLawNull`. -/
theorem willieLawNull_def {N M : ℕ} (net : IRSNetwork N M) :
    willieLawNull net = InformationTheory.complexGaussian1D 0 (willieVarNull net) := by
  rfl

/-- Definitional unfolding of `willieLawAlt`. -/
theorem willieLawAlt_def {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    (w_b : EuclideanSpace ℂ (Fin N)) :
    willieLawAlt net q w_b = InformationTheory.complexGaussian1D 0 (willieVarAlt net q w_b) := by
  rfl

/-- `willieLawNull net` is a probability measure on `ℂ`. -/
instance isProbabilityMeasure_willieLawNull {N M : ℕ} (net : IRSNetwork N M) :
    IsProbabilityMeasure (willieLawNull net) := by
  rw [willieLawNull_def]
  infer_instance

/-- `willieLawAlt net q w_b` is a probability measure on `ℂ`. -/
instance isProbabilityMeasure_willieLawAlt {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    (w_b : EuclideanSpace ℂ (Fin N)) :
    IsProbabilityMeasure (willieLawAlt net q w_b) := by
  rw [willieLawAlt_def]
  infer_instance

/-- Under unit-power signaling $x_{\mathrm{b}} \sim \mathcal{CN}(0, 1)$, pushing through Willie's
effective AWGN kernel yields `willieLawAlt net q w_b`. -/
theorem willieLawAlt_eq_comp_awgn {N M : ℕ} (net : IRSNetwork N M) (hσ : 0 ≤ net.σW_sq)
    (q : Fin M → ℂ) (w_b : EuclideanSpace ℂ (Fin N)) :
    (InformationTheory.complexAWGNKernel (effectiveWillieGain net q w_b) net.σW_sq) ∘ₘ
        InformationTheory.complexGaussian1D 0 1 =
      willieLawAlt net q w_b := by
  rw [InformationTheory.comp_complexAWGNKernel_complexGaussian1D_zero _ zero_le_one hσ,
    one_mul, ← willieVarAlt_def, ← willieLawAlt_def]

/-- Complex proper circular Gaussian likelihood density (`\eqref{C_8}`):
$p(y; \lambda) = \frac{1}{\pi \lambda} \exp\!\left(-\frac{|y|^2}{\lambda}\right)$. -/
noncomputable def willieLikelihood (v : ℝ) (y : ℂ) : ℝ :=
  (Real.pi * v)⁻¹ * Real.exp (-‖y‖ ^ 2 / v)

/-- Definitional unfolding of `willieLikelihood`. -/
theorem willieLikelihood_def (v : ℝ) (y : ℂ) :
    willieLikelihood v y = (Real.pi * v)⁻¹ * Real.exp (-‖y‖ ^ 2 / v) := by
  rfl

/-- `willieLikelihood` is strictly positive whenever `0 < v`. -/
theorem willieLikelihood_pos {v : ℝ} (hv : 0 < v) (y : ℂ) :
    0 < willieLikelihood v y := by
  rw [willieLikelihood_def]
  exact mul_pos (inv_pos.mpr (mul_pos Real.pi_pos hv)) (Real.exp_pos _)

/-- `willieLikelihood` is measurable in `y : ℂ`. -/
theorem measurable_willieLikelihood (v : ℝ) : Measurable (willieLikelihood v) := by
  unfold willieLikelihood
  fun_prop

private theorem volume_preserving_complexToR2 :
    MeasurePreserving InformationTheory.complexToR2 (volume : Measure ℂ)
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  have hcomp : (InformationTheory.complexToR2 : ℂ → EuclideanSpace ℝ (Fin 2)) =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ∘ Complex.measurableEquivPi := by
    funext z
    ext i
    fin_cases i <;> simp [InformationTheory.complexToR2_apply]
  have hpi : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
      (volume : Measure (Fin 2 → ℝ)) (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2)).symm
  simpa only [hcomp] using hpi.comp Complex.volume_preserving_equiv_pi

private theorem multivariateGaussianPDFReal_complexToR2 {v : ℝ} (hv : 0 < v) (y : ℂ) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 ((v / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (InformationTheory.complexToR2 y) =
      willieLikelihood v y := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := (v / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hv2 : 0 < v / 2 := div_pos hv (by norm_num)
  have hdet : S.det = (v / 2) ^ 2 := by simp [S, Fintype.card_fin]
  have hS_inv : S⁻¹ = (v / 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [S]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ hv2.ne', one_smul]
  have hquad : ⟪InformationTheory.complexToR2 y,
      S⁻¹.toEuclideanLin (InformationTheory.complexToR2 y)⟫ =
      (2 / v) * ‖y‖ ^ 2 := by
    rw [hS_inv, map_smul, LinearMap.smul_apply, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.toLin_one, LinearMap.id_apply, real_inner_smul_right,
      InformationTheory.inner_complexToR2_self]
    field_simp [hv.ne']
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [sub_zero, hdet, hquad, Fintype.card_fin, willieLikelihood_def]
  have hcoef1 : (2 * Real.pi) ^ (-((2 : ℕ) : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
    norm_num [Real.rpow_neg_one]
  have hcoef2 : ((v / 2) ^ 2) ^ (-(1 : ℝ) / 2) = (v / 2)⁻¹ := by
    rw [← Real.rpow_natCast (v / 2) 2, ← Real.rpow_mul hv2.le]
    norm_num [Real.rpow_neg_one]
  rw [hcoef1, hcoef2]
  have hmul : (2 * Real.pi)⁻¹ * (v / 2)⁻¹ = (Real.pi * v)⁻¹ := by
    field_simp [Real.pi_pos.ne', hv.ne']
  have hexp : -(2 / v * ‖y‖ ^ 2) / 2 = -‖y‖ ^ 2 / v := by ring
  rw [hmul, hexp]

/-- Exact complex Lebesgue density of a centered scalar proper complex Gaussian (`\eqref{C_8}`):
for `0 < v`,
`complexGaussian1D 0 v = volume.withDensity (fun y ↦ ENNReal.ofReal (willieLikelihood v y))`. -/
theorem complexGaussian1D_zero_eq_withDensity {v : ℝ} (hv : 0 < v) :
    InformationTheory.complexGaussian1D 0 v =
      volume.withDensity fun y : ℂ ↦ ENNReal.ofReal (willieLikelihood v y) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := (v / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hS : S.PosDef := by
    have hdiag : S = Matrix.diagonal (fun _ : Fin 2 ↦ v / 2) := by
      ext i j
      by_cases hij : i = j <;> simp [S, hij]
    rw [hdiag]
    exact Matrix.PosDef.diagonal fun _ ↦ div_pos hv (by norm_num)
  have hmap : (InformationTheory.complexGaussian1D 0 v).map InformationTheory.complexToR2 =
      (volume.withDensity fun y : ℂ ↦ ENNReal.ofReal (willieLikelihood v y)).map
        InformationTheory.complexToR2 := by
    rw [InformationTheory.map_complexToR2_complexGaussian1D 0 hv.le,
      InformationTheory.complexToR2_zero,
      TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0,
      MeasurableEquiv.map_withDensity, volume_preserving_complexToR2.map_eq]
    congr 1
    funext x
    rw [TauCeti.Probability.multivariateGaussianPDF_def]
    dsimp only
    congr 1
    simpa only [MeasurableEquiv.apply_symm_apply] using
      multivariateGaussianPDFReal_complexToR2 hv (InformationTheory.complexToR2.symm x)
  exact MeasurableEquiv.map_measurableEquiv_injective InformationTheory.complexToR2 hmap

/-- Density formula (`\eqref{C_8}a`) for `willieLawNull net` when `0 < net.σW_sq`. -/
theorem willieLawNull_eq_withDensity {N M : ℕ} (net : IRSNetwork N M) (hσ : 0 < net.σW_sq) :
    willieLawNull net =
      volume.withDensity fun y : ℂ ↦ ENNReal.ofReal (willieLikelihood (willieVarNull net) y) :=
  complexGaussian1D_zero_eq_withDensity (willieVarNull_pos net hσ)

/-- Density formula (`\eqref{C_8}b`) for `willieLawAlt net q w_b` when `0 < net.σW_sq`. -/
theorem willieLawAlt_eq_withDensity {N M : ℕ} (net : IRSNetwork N M) (hσ : 0 < net.σW_sq)
    (q : Fin M → ℂ) (w_b : EuclideanSpace ℂ (Fin N)) :
    willieLawAlt net q w_b =
      volume.withDensity
        fun y : ℂ ↦ ENNReal.ofReal (willieLikelihood (willieVarAlt net q w_b) y) :=
  complexGaussian1D_zero_eq_withDensity (willieVarAlt_pos net hσ q w_b)

/-- Willie's binary hypothesis-testing detection error probability (`\eqref{xi}`) for decision
acceptance region `D₁ : Set ℂ` (deciding $\mathcal{D}_1$ when $y_{\mathrm{w}} \in D_1$ and
$\mathcal{D}_0$ otherwise):
$\xi(D_1) = p_0(D_1) + p_1(D_1^c)$. -/
noncomputable def detectionErrorProb (p₀ p₁ : Measure ℂ) (D₁ : Set ℂ) : ℝ :=
  p₀.real D₁ + p₁.real D₁ᶜ

/-- Definitional unfolding of `detectionErrorProb`. -/
theorem detectionErrorProb_def (p₀ p₁ : Measure ℂ) (D₁ : Set ℂ) :
    detectionErrorProb p₀ p₁ D₁ = p₀.real D₁ + p₁.real D₁ᶜ := by
  rfl

/-- Paper convention total-variation distance
$V_T(p_0, p_1) = \frac{1}{2} \|p_0 - p_1\|_{\mathrm{TV}} \in [0, 1]$ (`\eqref{C_7}`),
half of Mathlib's `MeasureTheory.tvDist`. -/
noncomputable def covertTV (p₀ p₁ : Measure ℂ) : ℝ :=
  MeasureTheory.tvDist p₀ p₁ / 2

/-- Definitional unfolding of `covertTV`. -/
theorem covertTV_def (p₀ p₁ : Measure ℂ) :
    covertTV p₀ p₁ = MeasureTheory.tvDist p₀ p₁ / 2 := by
  rfl

/-- `covertTV p₀ p₁` is symmetric. -/
theorem covertTV_comm (p₀ p₁ : Measure ℂ) :
    covertTV p₀ p₁ = covertTV p₁ p₀ := by
  rw [covertTV_def, covertTV_def, MeasureTheory.tvDist_comm]

/-- `covertTV p₀ p₁` is nonnegative. -/
theorem covertTV_nonneg (p₀ p₁ : Measure ℂ) : 0 ≤ covertTV p₀ p₁ :=
  div_nonneg MeasureTheory.tvDist_nonneg (by norm_num)

/-- Rewrite `detectionErrorProb p₀ p₁ D₁ = 1 - (p₁.real D₁ - p₀.real D₁)`. -/
theorem detectionErrorProb_eq_one_sub (p₀ p₁ : Measure ℂ) [IsProbabilityMeasure p₁]
    {D₁ : Set ℂ} (hD : MeasurableSet D₁) :
    detectionErrorProb p₀ p₁ D₁ = 1 - (p₁.real D₁ - p₀.real D₁) := by
  have hcompl : p₁.real D₁ᶜ = 1 - p₁.real D₁ := by
    rw [Measure.real, measure_compl hD (measure_ne_top p₁ D₁), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    rfl
  rw [detectionErrorProb_def, hcompl]
  ring

/-- Sharp eventwise excess bound `p₁.real s - p₀.real s ≤ covertTV p₀ p₁`. -/
theorem measureReal_sub_le_covertTV (p₀ p₁ : Measure ℂ) [IsProbabilityMeasure p₀]
    [IsProbabilityMeasure p₁] {s : Set ℂ} (hs : MeasurableSet s) :
    p₁.real s - p₀.real s ≤ covertTV p₀ p₁ := by
  by_cases hle : p₀ s ≤ p₁ s
  · have hsup : p₁ s - p₀ s ≤ ⨆ (A : Set ℂ) (_ : MeasurableSet A), p₁ A - p₀ A :=
      le_iSup₂ (f := fun (A : Set ℂ) (_ : MeasurableSet A) ↦ p₁ A - p₀ A) s hs
    have hev : (2 : ℝ≥0∞) * (p₁ s - p₀ s) ≤ MeasureTheory.etvDist p₀ p₁ := by
      rw [MeasureTheory.etvDist_comm,
        MeasureTheory.etvDist_eq_two_mul_iSup_sub (by simp : p₁ univ = p₀ univ)]
      gcongr
    have htr := ENNReal.toReal_mono (MeasureTheory.etvDist_ne_top p₀ p₁) hev
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_sub_of_le hle (measure_ne_top p₁ s)] at htr
    rw [covertTV_def, MeasureTheory.tvDist]
    change 2 * (p₁.real s - p₀.real s) ≤ (MeasureTheory.etvDist p₀ p₁).toReal at htr
    linarith
  · have hlt : p₁.real s - p₀.real s ≤ 0 := by
      have hreal : p₁.real s ≤ p₀.real s :=
        ENNReal.toReal_mono (measure_ne_top p₀ s) (le_of_not_ge hle)
      linarith
    exact hlt.trans (covertTV_nonneg p₀ p₁)

/-- For every measurable detector region `D₁`,
`1 - covertTV p₀ p₁ ≤ detectionErrorProb p₀ p₁ D₁`. -/
theorem detectionErrorProb_ge_one_sub_covertTV (p₀ p₁ : Measure ℂ) [IsProbabilityMeasure p₀]
    [IsProbabilityMeasure p₁] {D₁ : Set ℂ} (hD : MeasurableSet D₁) :
    1 - covertTV p₀ p₁ ≤ detectionErrorProb p₀ p₁ D₁ := by
  rw [detectionErrorProb_eq_one_sub p₀ p₁ hD]
  linarith [measureReal_sub_le_covertTV p₀ p₁ hD]

/-- Exact total-variation minimax identity (`\eqref{C_7}`):
$\inf_{D_1 \text{ measurable}} \xi(D_1) = 1 - V_T(p_0, p_1)$. -/
theorem iInf_detectionErrorProb_eq_one_sub_covertTV (p₀ p₁ : Measure ℂ) [IsProbabilityMeasure p₀]
    [IsProbabilityMeasure p₁] :
    (⨅ D₁ : {D : Set ℂ // MeasurableSet D}, detectionErrorProb p₀ p₁ D₁.1) =
      1 - covertTV p₀ p₁ := by
  let m : ℝ := ⨅ D₁ : {D : Set ℂ // MeasurableSet D}, detectionErrorProb p₀ p₁ D₁.1
  have hm_ge : 1 - covertTV p₀ p₁ ≤ m :=
    le_ciInf fun D₁ ↦ detectionErrorProb_ge_one_sub_covertTV p₀ p₁ D₁.2
  have hm_le_one : m ≤ 1 := by
    have hbd : BddBelow (Set.range fun D₁ : {D : Set ℂ // MeasurableSet D} ↦
        detectionErrorProb p₀ p₁ D₁.1) :=
      ⟨1 - covertTV p₀ p₁, by
        rintro _ ⟨D₁, rfl⟩; exact detectionErrorProb_ge_one_sub_covertTV p₀ p₁ D₁.2⟩
    have h0 := ciInf_le hbd ⟨∅, MeasurableSet.empty⟩
    have hdet0 : detectionErrorProb p₀ p₁ ∅ = 1 := by
      simp [detectionErrorProb_def]
    linarith
  have hm_sup : (⨆ (A : Set ℂ) (_ : MeasurableSet A), p₁ A - p₀ A) ≤ ENNReal.ofReal (1 - m) := by
    refine iSup₂_le fun A hA ↦ ?_
    by_cases hle : p₀ A ≤ p₁ A
    · have hbd : BddBelow (Set.range fun D₁ : {D : Set ℂ // MeasurableSet D} ↦
          detectionErrorProb p₀ p₁ D₁.1) :=
        ⟨1 - covertTV p₀ p₁, by
          rintro _ ⟨D₁, rfl⟩; exact detectionErrorProb_ge_one_sub_covertTV p₀ p₁ D₁.2⟩
      have hA_le : m ≤ 1 - (p₁.real A - p₀.real A) := by
        simpa only [detectionErrorProb_eq_one_sub p₀ p₁ hA] using ciInf_le hbd ⟨A, hA⟩
      have hsub : p₁ A - p₀ A = ENNReal.ofReal (p₁.real A - p₀.real A) := by
        rw [← ENNReal.ofReal_toReal (ENNReal.sub_ne_top (measure_ne_top p₁ A)),
          ENNReal.toReal_sub_of_le hle (measure_ne_top p₁ A)]
        rfl
      rw [hsub]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · have hzero : p₁ A - p₀ A = 0 := tsub_eq_zero_of_le (le_of_not_ge hle)
      rw [hzero]
      simp
  have hev : MeasureTheory.etvDist p₀ p₁ ≤ (2 : ℝ≥0∞) * ENNReal.ofReal (1 - m) := by
    rw [MeasureTheory.etvDist_comm,
      MeasureTheory.etvDist_eq_two_mul_iSup_sub (by simp : p₁ univ = p₀ univ)]
    gcongr
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hev
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (by linarith)] at htr
  change MeasureTheory.tvDist p₀ p₁ ≤ 2 * (1 - m) at htr
  have hm_le : m ≤ 1 - covertTV p₀ p₁ := by
    rw [covertTV_def]
    linarith
  exact le_antisymm hm_le hm_ge

/-- Pinsker's inequality (`\eqref{C_3}`):
$V_T(p_0, p_1) \le \sqrt{\frac{1}{2} D(p_0 \| p_1)}$. -/
theorem covertTV_le_sqrt_half_klDiv_left (p₀ p₁ : Measure ℂ) [IsProbabilityMeasure p₀]
    [IsProbabilityMeasure p₁] (hfin : klDiv p₀ p₁ ≠ ⊤) :
    covertTV p₀ p₁ ≤ Real.sqrt ((klDiv p₀ p₁).toReal / 2) := by
  have hpinsker := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := p₀) (ν := p₁)
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hfin) hpinsker
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at htr
  change MeasureTheory.tvDist p₀ p₁ ^ 2 ≤ 2 * (klDiv p₀ p₁).toReal at htr
  have hsq : covertTV p₀ p₁ ^ 2 ≤ (klDiv p₀ p₁).toReal / 2 := by
    rw [covertTV_def]
    linarith
  calc
    covertTV p₀ p₁ = Real.sqrt (covertTV p₀ p₁ ^ 2) := (Real.sqrt_sq (covertTV_nonneg p₀ p₁)).symm
    _ ≤ Real.sqrt ((klDiv p₀ p₁).toReal / 2) := Real.sqrt_le_sqrt hsq

/-- Pinsker's inequality (`\eqref{C_4}`):
$V_T(p_0, p_1) \le \sqrt{\frac{1}{2} D(p_1 \| p_0)}$. -/
theorem covertTV_le_sqrt_half_klDiv_right (p₀ p₁ : Measure ℂ) [IsProbabilityMeasure p₀]
    [IsProbabilityMeasure p₁] (hfin : klDiv p₁ p₀ ≠ ⊤) :
    covertTV p₀ p₁ ≤ Real.sqrt ((klDiv p₁ p₀).toReal / 2) := by
  rw [covertTV_comm]
  exact covertTV_le_sqrt_half_klDiv_left p₁ p₀ hfin

/-- Finiteness of $D(p_0 \| p_1)$ when `0 < net.σW_sq`. -/
theorem klDiv_willieLawNull_willieLawAlt_ne_top {N M : ℕ} (net : IRSNetwork N M)
    (hσ : 0 < net.σW_sq) (q : Fin M → ℂ) (w_b : EuclideanSpace ℂ (Fin N)) :
    klDiv (willieLawNull net) (willieLawAlt net q w_b) ≠ ⊤ :=
  InformationTheory.klDiv_complexGaussian1D_ne_top 0 0
    (willieVarNull_pos net hσ) (willieVarAlt_pos net hσ q w_b)

/-- Finiteness of $D(p_1 \| p_0)$ when `0 < net.σW_sq`. -/
theorem klDiv_willieLawAlt_willieLawNull_ne_top {N M : ℕ} (net : IRSNetwork N M)
    (hσ : 0 < net.σW_sq) (q : Fin M → ℂ) (w_b : EuclideanSpace ℂ (Fin N)) :
    klDiv (willieLawAlt net q w_b) (willieLawNull net) ≠ ⊤ :=
  InformationTheory.klDiv_complexGaussian1D_ne_top 0 0
    (willieVarAlt_pos net hσ q w_b) (willieVarNull_pos net hσ)

/-- Exact closed form (`\eqref{C_5}`) for $D(p_0 \| p_1)$:
$\ln(\lambda_1 / \lambda_0) + \lambda_0 / \lambda_1 - 1$. -/
theorem toReal_klDiv_willieLawNull_willieLawAlt {N M : ℕ} (net : IRSNetwork N M)
    (hσ : 0 < net.σW_sq) (q : Fin M → ℂ) (w_b : EuclideanSpace ℂ (Fin N)) :
    (klDiv (willieLawNull net) (willieLawAlt net q w_b)).toReal =
      Real.log (willieVarAlt net q w_b / willieVarNull net) +
        willieVarNull net / willieVarAlt net q w_b - 1 := by
  rw [willieLawNull_def, willieLawAlt_def,
    InformationTheory.toReal_klDiv_complexGaussian1D 0 0
      (willieVarNull_pos net hσ) (willieVarAlt_pos net hσ q w_b)]
  simp

/-- Exact closed form (`\eqref{C_6}`) for $D(p_1 \| p_0)$:
$\ln(\lambda_0 / \lambda_1) + \lambda_1 / \lambda_0 - 1$. -/
theorem toReal_klDiv_willieLawAlt_willieLawNull {N M : ℕ} (net : IRSNetwork N M)
    (hσ : 0 < net.σW_sq) (q : Fin M → ℂ) (w_b : EuclideanSpace ℂ (Fin N)) :
    (klDiv (willieLawAlt net q w_b) (willieLawNull net)).toReal =
      Real.log (willieVarNull net / willieVarAlt net q w_b) +
        willieVarAlt net q w_b / willieVarNull net - 1 := by
  rw [willieLawNull_def, willieLawAlt_def,
    InformationTheory.toReal_klDiv_complexGaussian1D 0 0
      (willieVarAlt_pos net hσ q w_b) (willieVarNull_pos net hσ)]
  simp

/-- Covertness sufficiency (`\eqref{Dp0p1}a`): if `0 ≤ ε` and
$D(p_0 \| p_1) \le 2\varepsilon^2$, then every measurable detector `D₁` at Willie suffers
detection error probability `ξ(D₁) ≥ 1 - ε`. -/
theorem one_sub_eps_le_detectionErrorProb_of_kl_null_alt {N M : ℕ} (net : IRSNetwork N M)
    (hσ : 0 < net.σW_sq) (q : Fin M → ℂ) (w_b : EuclideanSpace ℂ (Fin N)) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hkl : (klDiv (willieLawNull net) (willieLawAlt net q w_b)).toReal ≤ 2 * ε ^ 2)
    {D₁ : Set ℂ} (hD : MeasurableSet D₁) :
    1 - ε ≤ detectionErrorProb (willieLawNull net) (willieLawAlt net q w_b) D₁ := by
  have hpin := covertTV_le_sqrt_half_klDiv_left (willieLawNull net) (willieLawAlt net q w_b)
    (klDiv_willieLawNull_willieLawAlt_ne_top net hσ q w_b)
  have hhalf : (klDiv (willieLawNull net) (willieLawAlt net q w_b)).toReal / 2 ≤ ε ^ 2 := by
    linarith
  have htv : covertTV (willieLawNull net) (willieLawAlt net q w_b) ≤ ε :=
    hpin.trans ((Real.sqrt_le_sqrt hhalf).trans (by rw [Real.sqrt_sq hε]))
  have hdet := detectionErrorProb_ge_one_sub_covertTV (willieLawNull net)
    (willieLawAlt net q w_b) hD
  linarith

/-- Covertness sufficiency (`\eqref{Dp0p1}b`): if `0 ≤ ε` and
$D(p_1 \| p_0) \le 2\varepsilon^2$, then every measurable detector `D₁` at Willie suffers
detection error probability `ξ(D₁) ≥ 1 - ε`. -/
theorem one_sub_eps_le_detectionErrorProb_of_kl_alt_null {N M : ℕ} (net : IRSNetwork N M)
    (hσ : 0 < net.σW_sq) (q : Fin M → ℂ) (w_b : EuclideanSpace ℂ (Fin N)) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hkl : (klDiv (willieLawAlt net q w_b) (willieLawNull net)).toReal ≤ 2 * ε ^ 2)
    {D₁ : Set ℂ} (hD : MeasurableSet D₁) :
    1 - ε ≤ detectionErrorProb (willieLawNull net) (willieLawAlt net q w_b) D₁ := by
  have hpin := covertTV_le_sqrt_half_klDiv_right (willieLawNull net) (willieLawAlt net q w_b)
    (klDiv_willieLawAlt_willieLawNull_ne_top net hσ q w_b)
  have hhalf : (klDiv (willieLawAlt net q w_b) (willieLawNull net)).toReal / 2 ≤ ε ^ 2 := by
    linarith
  have htv : covertTV (willieLawNull net) (willieLawAlt net q w_b) ≤ ε :=
    hpin.trans ((Real.sqrt_le_sqrt hhalf).trans (by rw [Real.sqrt_sq hε]))
  have hdet := detectionErrorProb_ge_one_sub_covertTV (willieLawNull net)
    (willieLawAlt net q w_b) hD
  linarith

end CovertConstraints

end Papers.arxiv_2109_00324
