module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinrich Freistuhler, "Non-Existence and
   Existence of Shock Profiles in the Bemfica-Disconzi-Noronha Model", arXiv:2103.16661,
   https://arxiv.org/abs/2103.16661, DOI: https://doi.org/10.1103/PhysRevD.103.124045. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16661.RankineHugoniot
public import Papers.arxiv_2103_16661.CausalityAppendix
public import PaperLib.Dynamics.CenterManifoldReduction.Localization

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Small-Amplitude Center Manifold Coordinates and Spectral Decomposition

Coordinate change, spectral decomposition at the bifurcation point `ψ_* = (1 / √2)(√3, 1)`,
regularity and first-order linearization of the transformed augmented BDN profile ODE, and
localization of the 1+1D center manifold near `(ψ_*, 3 / 4)` for Section 3 (L501–585) of
`arXiv:2103.16661`.

## Main declarations

* `rVec`, `wStableVec`, `lamStar`, `cR`, `cZ`, `Mstar`, `B2_psiStar_det`, `isUnit_B2_psiStar`,
  `Mstar_mulVec_rVec`, `Mstar_mulVec_wStableVec`, `hasDerivAt_F2Qtilde_psiStar_fst`,
  `B2_psiStar_mulVec_sigmaDir`: exact bifurcation-point algebra and eigenvectors.
* `ellR`, `ellW`, `coordEquiv`: dual functionals and continuous linear equivalence
  `(EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] ((ℝ × ℝ) × ℝ)` rectifying the center-stable splitting.
* `bdnRawDomain`, `bdnCenterDomain`, `bdnRawField`, `bdnCenterField`, `bdnCenterAc`,
  `bdnCenterAh`, `bdnCenterFc`, `bdnCenterFh`: transformed augmented profile ODE, `C¹`
  regularity, zero-order/first-order vanishing, and semigroup estimates.
* `ellR_psiMinus_pos`, `ellR_psiPlus_neg`, `exists_smallAmplitude_centerManifold`: end-state
  coordinate signs and localized `C¹` center manifold containing `(ψ_-(q̃), q̃)` and
  `(ψ_+(q̃), q̃)` for small `q̃ - 3 / 4 > 0`.

## Source correspondence

`TWRFD_v270321.tex` (§3 L501–585).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_16661

open Filter Matrix Set Topology
open scoped NNReal

/-! ### 1. Bifurcation-Point Algebra and Eigenvectors at `psiStar` -/

section BifurcationAlgebra

/-- Right null vector `r = (3, 2 √3)` of `A2(ψ_*)` (§3 L555). -/
noncomputable def rVec : ℝ × ℝ := (3, 2 * Real.sqrt 3)

@[simp] theorem rVec_fst : rVec.1 = 3 := by rfl
@[simp] theorem rVec_snd : rVec.2 = 2 * Real.sqrt 3 := by rfl

/-- Stable eigenvector `w_s = (√3, 1)` of `(B2(ψ_*))⁻¹ ((4 / 3) A2(ψ_*))`. -/
noncomputable def wStableVec : ℝ × ℝ := (Real.sqrt 3, 1)

@[simp] theorem wStableVec_fst : wStableVec.1 = Real.sqrt 3 := by rfl
@[simp] theorem wStableVec_snd : wStableVec.2 = 1 := by rfl

/-- Negative eigenvalue `λ_* = -(4 √2) / (3 (3 μ + ν)) < 0` along `w_s`. -/
noncomputable def lamStar (μ ν : ℝ) : ℝ := -(4 * Real.sqrt 2) / (3 * (3 * μ + ν))

theorem lamStar_neg {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) : lamStar μ ν < 0 := by
  rw [lamStar, neg_div]
  exact neg_neg_iff_pos.mpr (div_pos (by positivity) (by positivity))

/-- Center parameter drift coefficient `c_r = -4 / (9 √3 η) < 0`. -/
noncomputable def cR (η : ℝ) : ℝ := -4 / (9 * Real.sqrt 3 * η)

theorem cR_neg {η : ℝ} (hη : 0 < η) : cR η < 0 := by
  rw [cR, neg_div]
  exact neg_neg_iff_pos.mpr (div_pos (by norm_num) (by positivity))

/-- Hyperbolic parameter drift coefficient `c_z = 4 / (9 (3 μ + ν))`. -/
noncomputable def cZ (μ ν : ℝ) : ℝ := 4 / (9 * (3 * μ + ν))

/-- Linearization matrix `M_* = (B2(ψ_*))⁻¹ ((4 / 3) A2(ψ_*))`. -/
noncomputable def Mstar (η μ ν : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (B2 η μ ν psiStar)⁻¹ * ((4 / 3 : ℝ) • A2 psiStar)

theorem psiStar_mem_futureCone : psiStar ∈ TauCeti.futureCone ℝ := by
  rw [← h1Curve_inv_sqrt_two]; exact h1Curve_mem_futureCone _ one_pos

theorem theta2_psiStar : theta2 psiStar = 1 := by
  have hsq : TauCeti.minkowskiNormSq psiStar = 1 := by
    rw [psiStar_def, TauCeti.minkowskiNormSq_smul, TauCeti.minkowskiNormSq_def]
    simp only [Real.norm_eq_abs, one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  rw [theta2_def, hsq, Real.sqrt_one, inv_one]

theorem velUV_psiStar : velUV psiStar = (Real.sqrt (3 / 2), Real.sqrt (1 / 2)) := by
  rw [velUV_apply, theta2_psiStar, one_mul, one_mul, psiStar_def]
  ext <;> dsimp only
  · rw [Prod.smul_fst, smul_eq_mul, Real.sqrt_div (by norm_num)]; ring
  · rw [Prod.smul_snd, smul_eq_mul, Real.sqrt_div (by norm_num), Real.sqrt_one]; ring

private lemma velUV_psiStar_fst : (velUV psiStar).1 = Real.sqrt 3 / Real.sqrt 2 := by
  rw [velUV_psiStar]; dsimp only; rw [Real.sqrt_div (by norm_num)]
private lemma velUV_psiStar_snd : (velUV psiStar).2 = 1 / Real.sqrt 2 := by
  rw [velUV_psiStar]; dsimp only; rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
private lemma velUV_psiStar_fst_sq : (velUV psiStar).1 ^ 2 = 3 / 2 := by
  rw [velUV_psiStar]; exact Real.sq_sqrt (by norm_num)
private lemma velUV_psiStar_snd_sq : (velUV psiStar).2 ^ 2 = 1 / 2 := by
  rw [velUV_psiStar]; exact Real.sq_sqrt (by norm_num)
private lemma velUV_psiStar_mul : (velUV psiStar).1 * (velUV psiStar).2 = Real.sqrt 3 / 2 := by
  rw [velUV_psiStar_fst, velUV_psiStar_snd, div_mul_div_comm, mul_one, ← sq,
    Real.sq_sqrt (by norm_num)]

theorem F2Qtilde_psiStar : F2Qtilde psiStar (3 / 4) = (0, 0) := by
  have h1 : (stressFlux2 psiStar).1 = (Real.sqrt (3 / 4))⁻¹ := by
    rw [stressFlux2_fst, theta2_psiStar, one_pow, mul_one, mul_assoc, velUV_psiStar_mul,
      Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      inv_div]
    field_simp [(by positivity : Real.sqrt 3 ≠ 0)]; rw [Real.sq_sqrt (by norm_num)]
  have h2 : (stressFlux2 psiStar).2 = 1 := by
    rw [stressFlux2_snd, theta2_psiStar, one_pow, mul_one, velUV_psiStar_snd_sq]; norm_num
  rw [F2Qtilde_def, F2_def, h1, h2]; simp

theorem B2_psiStar_det (η μ ν : ℝ) : (B2 η μ ν psiStar).det = -3 * η * (3 * μ + ν) := by
  rw [B2_det_eq_factorized η μ ν psiStar_mem_futureCone, velUV_psiStar_snd_sq, etaTilde_def]; ring

theorem B2_psiStar_det_neg {η μ ν : ℝ} (hη : 0 < η) (hμ : 0 < μ) (hν : 0 < ν) :
    (B2 η μ ν psiStar).det < 0 := by rw [B2_psiStar_det]; nlinarith

theorem isUnit_B2_psiStar {η μ ν : ℝ} (hη : 0 < η) (hμ : 0 < μ) (hν : 0 < ν) :
    IsUnit (B2 η μ ν psiStar) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (B2_psiStar_det_neg hη hμ hν).ne.isUnit

private lemma B2_psiStar_00 (η μ ν : ℝ) : B2 η μ ν psiStar 0 0 = η - 12 * μ - 4 * ν := by
  rw [B2_00, etaTilde_def, velUV_psiStar_fst_sq, velUV_psiStar_snd_sq]; ring
private lemma B2_psiStar_01 (η μ ν : ℝ) :
    B2 η μ ν psiStar 0 1 = Real.sqrt 3 * (-η + 6 * μ + 2 * ν) := by
  rw [B2_01, etaTilde_def, velUV_psiStar_mul, velUV_psiStar_fst_sq, velUV_psiStar_snd_sq]; ring
private lemma B2_psiStar_10 (η μ ν : ℝ) :
    B2 η μ ν psiStar 1 0 = Real.sqrt 3 * (-η + 6 * μ + 2 * ν) := by rw [B2_10, B2_psiStar_01]
private lemma B2_psiStar_11 (η μ ν : ℝ) : B2 η μ ν psiStar 1 1 = 3 * η - 9 * μ - 3 * ν := by
  have hu4 : (velUV psiStar).1 ^ 4 = 9 / 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, velUV_psiStar_fst_sq]; norm_num
  rw [B2_11, etaTilde_def, hu4, velUV_psiStar_fst_sq, velUV_psiStar_snd_sq]; ring
private lemma A2_psiStar_00 : A2 psiStar 0 0 = 8 / Real.sqrt 2 := by
  rw [A2_00, velUV_psiStar_fst_sq, velUV_psiStar_snd]; ring
private lemma A2_psiStar_01 : A2 psiStar 0 1 = -4 * Real.sqrt 3 / Real.sqrt 2 := by
  rw [A2_01, velUV_psiStar_snd_sq, velUV_psiStar_fst]; ring
private lemma A2_psiStar_10 : A2 psiStar 1 0 = -4 * Real.sqrt 3 / Real.sqrt 2 := by
  rw [A2_10, velUV_psiStar_snd_sq, velUV_psiStar_fst]; ring
private lemma A2_psiStar_11 : A2 psiStar 1 1 = 6 / Real.sqrt 2 := by
  rw [A2_11, velUV_psiStar_snd_sq, velUV_psiStar_snd]; ring

theorem A2_psiStar_mulVec_rVec : A2 psiStar *ᵥ ![rVec.1, rVec.2] = 0 := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, rVec_fst, rVec_snd, Pi.zero_apply, A2_psiStar_00, A2_psiStar_01]
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, rVec_fst, rVec_snd, Pi.zero_apply, A2_psiStar_10, A2_psiStar_11]
    ring

theorem Mstar_mulVec_rVec (η μ ν : ℝ) : Mstar η μ ν *ᵥ ![rVec.1, rVec.2] = 0 := by
  rw [Mstar, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, A2_psiStar_mulVec_rVec,
    smul_zero, Matrix.mulVec_zero]

private lemma A2_psiStar_mulVec_wStableVec :
    ((4 / 3 : ℝ) • A2 psiStar) *ᵥ ![wStableVec.1, wStableVec.2] =
      -(4 * Real.sqrt 2 / 3) • ![-2 * Real.sqrt 3, 3] := by
  rw [Matrix.smul_mulVec]; ext i; fin_cases i
  · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, wStableVec_fst, wStableVec_snd,
      A2_psiStar_00, A2_psiStar_01]
    field_simp [(by positivity : Real.sqrt 2 ≠ 0)]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, wStableVec_fst, wStableVec_snd,
      A2_psiStar_10, A2_psiStar_11]
    field_simp [(by positivity : Real.sqrt 2 ≠ 0)]; ring_nf
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; ring

private lemma B2_psiStar_mulVec_wStableVec (η μ ν : ℝ) :
    B2 η μ ν psiStar *ᵥ ![wStableVec.1, wStableVec.2] =
      (3 * μ + ν) • ![-2 * Real.sqrt 3, 3] := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, wStableVec_fst, wStableVec_snd, Pi.smul_apply, smul_eq_mul,
      B2_psiStar_00, B2_psiStar_01]
    ring
  · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, wStableVec_fst, wStableVec_snd, Pi.smul_apply, smul_eq_mul,
      B2_psiStar_10, B2_psiStar_11]
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring

theorem Mstar_mulVec_wStableVec {η μ ν : ℝ} (hη : 0 < η) (hμ : 0 < μ) (hν : 0 < ν) :
    Mstar η μ ν *ᵥ ![wStableVec.1, wStableVec.2] =
      lamStar μ ν • ![wStableVec.1, wStableVec.2] := by
  have heq : ((4 / 3 : ℝ) • A2 psiStar) *ᵥ ![wStableVec.1, wStableVec.2] =
      lamStar μ ν • (B2 η μ ν psiStar *ᵥ ![wStableVec.1, wStableVec.2]) := by
    rw [A2_psiStar_mulVec_wStableVec, B2_psiStar_mulVec_wStableVec, smul_smul, lamStar]
    congr 1; field_simp [(by positivity : 3 * μ + ν ≠ 0)]
  rw [Mstar, ← Matrix.mulVec_mulVec, heq, ← Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_B2_psiStar hη hμ hν)),
    Matrix.one_mulVec]

private lemma hasDerivAt_inv_sqrt_three_fourths :
    HasDerivAt (fun s : ℝ ↦ (Real.sqrt (3 / 4 + s))⁻¹) (-4 / (3 * Real.sqrt 3)) 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 3 / 4 + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (3 / 4 : ℝ)
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (3 / 4 + s))
      (1 / (2 * Real.sqrt (3 / 4 + 0))) 0 := by
    simpa using h1.sqrt (by norm_num : (3 / 4 : ℝ) + 0 ≠ 0)
  have hinv := hsqrt.inv (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3 / 4 + 0)).ne'
  refine hinv.congr_deriv ?_
  rw [add_zero, Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  field_simp [(by positivity : Real.sqrt 3 ≠ 0)]; ring_nf; rw [Real.sq_sqrt (by norm_num)]

theorem hasDerivAt_F2Qtilde_psiStar_fst :
    HasDerivAt (fun s ↦ (F2Qtilde psiStar (3 / 4 + s)).1) (-4 / (3 * Real.sqrt 3)) 0 := by
  refine ((hasDerivAt_inv_sqrt_three_fourths.const_sub
    (stressFlux2 psiStar).1).neg.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ ?_)).congr_deriv (by ring)
  simp [F2Qtilde_fst]

theorem B2_psiStar_mulVec_sigmaDir {η μ ν : ℝ} (hη : 0 < η) (hμ : 0 < μ) (hν : 0 < ν) :
    B2 η μ ν psiStar *ᵥ
        ![cR η * rVec.1 + cZ μ ν * wStableVec.1, cR η * rVec.2 + cZ μ ν * wStableVec.2] =
      ![-4 / (3 * Real.sqrt 3), 0] := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, rVec_fst, rVec_snd, wStableVec_fst, wStableVec_snd,
      B2_psiStar_00, B2_psiStar_01, cR, cZ]
    field_simp [hη.ne', (by positivity : Real.sqrt 3 ≠ 0), (by positivity : 3 * μ + ν ≠ 0)]
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, rVec_fst, rVec_snd, wStableVec_fst, wStableVec_snd,
      B2_psiStar_10, B2_psiStar_11, cR, cZ]
    field_simp [hη.ne', (by positivity : Real.sqrt 3 ≠ 0), (by positivity : 3 * μ + ν ≠ 0)]
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring

end BifurcationAlgebra

/-! ### 2. Dual Functionals and Center-Stable Coordinate Equivalence -/

section CoordEquiv

/-- Dual coordinate functional `ℓ_r(p) = (-p⁰ + √3 p¹) / 3` (`ℓ_r r = 1`, `ℓ_r w_s = 0`). -/
noncomputable def ellR (p : ℝ × ℝ) : ℝ := (-p.1 + Real.sqrt 3 * p.2) / 3
@[simp] theorem ellR_apply (p : ℝ × ℝ) : ellR p = (-p.1 + Real.sqrt 3 * p.2) / 3 := by rfl

/-- Dual coordinate functional `ℓ_w(p) = (2 √3 p⁰ - 3 p¹) / 3` (`ℓ_w r = 0`, `ℓ_w w_s = 1`). -/
noncomputable def ellW (p : ℝ × ℝ) : ℝ := (2 * Real.sqrt 3 * p.1 - 3 * p.2) / 3
@[simp] theorem ellW_apply (p : ℝ × ℝ) : ellW p = (2 * Real.sqrt 3 * p.1 - 3 * p.2) / 3 := by rfl

theorem ellR_sub (p q : ℝ × ℝ) : ellR (p - q) = ellR p - ellR q := by simp [ellR_apply]; ring
private lemma sq_sqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem ellR_rVec : ellR rVec = 1 := by
  rw [ellR_apply, rVec_fst, rVec_snd]; linear_combination (2 / 3 : ℝ) * sq_sqrt3
theorem ellR_wStableVec : ellR wStableVec = 0 := by
  rw [ellR_apply, wStableVec_fst, wStableVec_snd]; ring
theorem ellW_rVec : ellW rVec = 0 := by rw [ellW_apply, rVec_fst, rVec_snd]; ring
theorem ellW_wStableVec : ellW wStableVec = 1 := by
  rw [ellW_apply, wStableVec_fst, wStableVec_snd]; linear_combination (2 / 3 : ℝ) * sq_sqrt3
theorem ellR_psiStar : ellR psiStar = 0 := by
  rw [ellR_apply, psiStar_def]; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem rVec_wStableVec_reconstruct (p : ℝ × ℝ) : ellR p • rVec + ellW p • wStableVec = p := by
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    ellR_apply, ellW_apply, rVec_fst, rVec_snd, wStableVec_fst, wStableVec_snd]
  · linear_combination ((2 / 3 : ℝ) * p.1) * sq_sqrt3
  · linear_combination ((2 / 3 : ℝ) * p.2) * sq_sqrt3

/-- Continuous linear equivalence `(Ec × Eh) ≃L[ℝ] ((ℝ × ℝ) × ℝ)` with
`Ec = EuclideanSpace ℝ (Fin 2)` and `Eh = ℝ`, mapping `(zc, y)` (`x = zc 0`, `σ = zc 1`) to
`(x • r + (y - (c_z / λ_*) σ) • w_s, σ)`. -/
noncomputable def coordEquiv (μ ν : ℝ) : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] ((ℝ × ℝ) × ℝ) where
  toFun z := (z.1 0 • rVec + (z.2 - (cZ μ ν / lamStar μ ν) * z.1 1) • wStableVec, z.1 1)
  invFun p := (WithLp.toLp 2 ![ellR p.1, p.2], ellW p.1 + (cZ μ ν / lamStar μ ν) * p.2)
  map_add' z₁ z₂ := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, rVec_fst, rVec_snd, wStableVec_fst, wStableVec_snd] <;> ring
  map_smul' a z := by
    ext <;> simp only [RingHom.id_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      PiLp.smul_apply, smul_eq_mul] <;> ring
  left_inv z := by
    ext1
    · ext i; fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, ellR_apply, Prod.fst_add, Prod.smul_fst,
          Prod.snd_add, Prod.smul_snd, smul_eq_mul, rVec_fst, rVec_snd, wStableVec_fst,
          wStableVec_snd]
        linear_combination ((2 / 3 : ℝ) * z.1 0) * sq_sqrt3
      · rfl
    · simp only [ellW_apply, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
        smul_eq_mul, rVec_fst, rVec_snd, wStableVec_fst, wStableVec_snd]
      linear_combination ((2 / 3 : ℝ) * (z.2 - cZ μ ν / lamStar μ ν * z.1 1)) * sq_sqrt3
  right_inv p := by
    ext <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ellR_apply, ellW_apply,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      rVec_fst, rVec_snd, wStableVec_fst, wStableVec_snd]
    · linear_combination ((2 / 3 : ℝ) * p.1.1) * sq_sqrt3
    · linear_combination ((2 / 3 : ℝ) * p.1.2) * sq_sqrt3
  continuous_toFun := by
    have h0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.1 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_fst
    have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.1 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_fst
    exact ((h0.smul continuous_const).add
      ((continuous_snd.sub (continuous_const.mul h1)).smul continuous_const)).prodMk h1
  continuous_invFun := by
    have helR : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ ellR p.1) :=
      ((continuous_fst.comp continuous_fst).neg.add
        (continuous_const.mul (continuous_snd.comp continuous_fst))).div_const 3
    have helW : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ ellW p.1) :=
      ((continuous_const.mul (continuous_fst.comp continuous_fst)).sub
        (continuous_const.mul (continuous_snd.comp continuous_fst))).div_const 3
    have hvec : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ ![ellR p.1, p.2]) :=
      continuous_pi fun i ↦ by fin_cases i <;> [exact helR; exact continuous_snd]
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp hvec).prodMk
      (helW.add (continuous_const.mul continuous_snd))

@[simp] theorem coordEquiv_apply (μ ν : ℝ) (z : EuclideanSpace ℝ (Fin 2) × ℝ) :
    coordEquiv μ ν z =
      (z.1 0 • rVec + (z.2 - (cZ μ ν / lamStar μ ν) * z.1 1) • wStableVec, z.1 1) := by rfl

@[simp] theorem coordEquiv_symm_apply (μ ν : ℝ) (p : (ℝ × ℝ) × ℝ) :
    (coordEquiv μ ν).symm p =
      (WithLp.toLp 2 ![ellR p.1, p.2], ellW p.1 + (cZ μ ν / lamStar μ ν) * p.2) := by rfl

end CoordEquiv

/-! ### 3. Transformed Augmented BDN Field, Regularity, Linearization, and Spectral Bounds -/

section TransformedVectorField

/-- Open domain in `((ℝ × ℝ) × ℝ)` around `(0, 0)` where `psiStar + δψ ∈ TauCeti.futureCone ℝ`,
`det B2(psiStar + δψ) < 0`, and `0 < 3 / 4 + σ`. -/
def bdnRawDomain (η μ ν : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {p : (ℝ × ℝ) × ℝ | psiStar + p.1 ∈ TauCeti.futureCone ℝ ∧
    (B2 η μ ν (psiStar + p.1)).det < 0 ∧ 0 < 3 / 4 + p.2}

/-- Open domain in `EuclideanSpace ℝ (Fin 2) × ℝ` pulled back from `bdnRawDomain` via
`coordEquiv`. -/
noncomputable def bdnCenterDomain (η μ ν : ℝ) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  coordEquiv μ ν ⁻¹' bdnRawDomain η μ ν

theorem mem_bdnRawDomain_iff {η μ ν : ℝ} {p : (ℝ × ℝ) × ℝ} :
    p ∈ bdnRawDomain η μ ν ↔ psiStar + p.1 ∈ TauCeti.futureCone ℝ ∧
      (B2 η μ ν (psiStar + p.1)).det < 0 ∧ 0 < 3 / 4 + p.2 := Iff.rfl

theorem mem_bdnCenterDomain_iff {η μ ν : ℝ} {z : EuclideanSpace ℝ (Fin 2) × ℝ} :
    z ∈ bdnCenterDomain η μ ν ↔ coordEquiv μ ν z ∈ bdnRawDomain η μ ν := Iff.rfl

private lemma contDiffOn_B2_det (η μ ν : ℝ) :
    ContDiffOn ℝ 1 (fun ψ ↦ (B2 η μ ν ψ).det) (TauCeti.futureCone ℝ) := by
  have heq : (fun ψ ↦ (B2 η μ ν ψ).det) =
      fun ψ ↦ B2 η μ ν ψ 0 0 * B2 η μ ν ψ 1 1 - B2 η μ ν ψ 0 1 * B2 η μ ν ψ 1 0 := by
    ext ψ; exact Matrix.det_fin_two _
  rw [heq]
  exact ((contDiffOn_B2_entry η μ ν 0 0).mul (contDiffOn_B2_entry η μ ν 1 1)).sub
    ((contDiffOn_B2_entry η μ ν 0 1).mul (contDiffOn_B2_entry η μ ν 1 0))

theorem isOpen_bdnRawDomain (η μ ν : ℝ) : IsOpen (bdnRawDomain η μ ν) := by
  let S₁ : Set ((ℝ × ℝ) × ℝ) := {p | psiStar + p.1 ∈ TauCeti.futureCone ℝ}
  have hS₁ : IsOpen S₁ := isOpen_futureCone_real.preimage (continuous_const.add continuous_fst)
  have hcont_det : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ (B2 η μ ν (psiStar + p.1)).det) S₁ :=
    (contDiffOn_B2_det η μ ν).continuousOn.comp
      (continuous_const.add continuous_fst).continuousOn (fun _ hp ↦ hp)
  have hS₂ : IsOpen {p ∈ S₁ | (B2 η μ ν (psiStar + p.1)).det < 0} :=
    isOpen_iff_mem_nhds.2 fun p hp ↦ Filter.inter_mem (hS₁.mem_nhds hp.1)
      (((hcont_det p hp.1).continuousAt (hS₁.mem_nhds hp.1)).eventually (gt_mem_nhds hp.2))
  have hS₃ : IsOpen {p : (ℝ × ℝ) × ℝ | 0 < 3 / 4 + p.2} :=
    isOpen_lt continuous_const (continuous_const.add continuous_snd)
  convert hS₂.inter hS₃ using 1; ext p; simp [bdnRawDomain, S₁, and_assoc]

theorem zero_mem_bdnRawDomain {η μ ν : ℝ} (hη : 0 < η) (hμ : 0 < μ) (hν : 0 < ν) :
    (0 : (ℝ × ℝ) × ℝ) ∈ bdnRawDomain η μ ν :=
  ⟨by simpa using psiStar_mem_futureCone, by simpa using B2_psiStar_det_neg hη hμ hν, by norm_num⟩

theorem isOpen_bdnCenterDomain (η μ ν : ℝ) : IsOpen (bdnCenterDomain η μ ν) :=
  (isOpen_bdnRawDomain η μ ν).preimage (coordEquiv μ ν).continuous

theorem zero_mem_bdnCenterDomain {η μ ν : ℝ} (hη : 0 < η) (hμ : 0 < μ) (hν : 0 < ν) :
    (0 : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ bdnCenterDomain η μ ν := by
  rw [bdnCenterDomain, mem_preimage, map_zero]; exact zero_mem_bdnRawDomain hη hμ hν

/-- Shifted augmented profile ODE vector field on `(ℝ × ℝ) × ℝ`:
`(δψ, σ) ↦ ((B2 η μ ν (ψ_* + δψ))⁻¹ *ᵥ F2Qtilde (ψ_* + δψ) (3 / 4 + σ), 0)`. -/
noncomputable def bdnRawField (η μ ν : ℝ) (p : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  let v := (B2 η μ ν (psiStar + p.1))⁻¹ *ᵥ
    ![(F2Qtilde (psiStar + p.1) (3 / 4 + p.2)).1, (F2Qtilde (psiStar + p.1) (3 / 4 + p.2)).2]
  ((v 0, v 1), 0)

theorem bdnRawField_fst_vec (η μ ν : ℝ) (p : (ℝ × ℝ) × ℝ) :
    ![(bdnRawField η μ ν p).1.1, (bdnRawField η μ ν p).1.2] =
      (B2 η μ ν (psiStar + p.1))⁻¹ *ᵥ
        ![(F2Qtilde (psiStar + p.1) (3 / 4 + p.2)).1,
          (F2Qtilde (psiStar + p.1) (3 / 4 + p.2)).2] := by
  ext i; fin_cases i <;> rfl

@[simp] theorem bdnRawField_snd (η μ ν : ℝ) (p : (ℝ × ℝ) × ℝ) :
    (bdnRawField η μ ν p).2 = 0 := by rfl

/-- Transformed augmented profile ODE vector field on `Ec × Eh`. -/
noncomputable def bdnCenterField (η μ ν : ℝ) (z : EuclideanSpace ℝ (Fin 2) × ℝ) :
    EuclideanSpace ℝ (Fin 2) × ℝ :=
  (coordEquiv μ ν).symm (bdnRawField η μ ν (coordEquiv μ ν z))

theorem bdnCenterField_apply (η μ ν : ℝ) (z : EuclideanSpace ℝ (Fin 2) × ℝ) :
    bdnCenterField η μ ν z = (coordEquiv μ ν).symm (bdnRawField η μ ν (coordEquiv μ ν z)) := by rfl

/-- Center-subspace linear operator `Ac !₂[x, σ] = !₂[c_r * σ, 0]`. -/
noncomputable def bdnCenterAc (η : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := WithLp.toLp 2 ![cR η * z 1, 0]
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' a x := by ext i; fin_cases i <;> simp; ring
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp <|
    continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
      · exact continuous_const

@[simp] theorem bdnCenterAc_apply (η : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    bdnCenterAc η z = WithLp.toLp 2 ![cR η * z 1, 0] := by rfl

/-- Hyperbolic-subspace linear operator `Ah = λ_* • id` on `ℝ`. -/
noncomputable def bdnCenterAh (μ ν : ℝ) : ℝ →L[ℝ] ℝ :=
  lamStar μ ν • ContinuousLinearMap.id ℝ ℝ
@[simp] theorem bdnCenterAh_apply (μ ν y : ℝ) : bdnCenterAh μ ν y = lamStar μ ν * y := by rfl

/-- Center nonlinearity `f_c(z) = (bdnCenterField z).1 - Ac z.1`. -/
noncomputable def bdnCenterFc (η μ ν : ℝ) (z : EuclideanSpace ℝ (Fin 2) × ℝ) :
    EuclideanSpace ℝ (Fin 2) := (bdnCenterField η μ ν z).1 - bdnCenterAc η z.1

/-- Hyperbolic nonlinearity `f_h(z) = (bdnCenterField z).2 - Ah z.2`. -/
noncomputable def bdnCenterFh (η μ ν : ℝ) (z : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  (bdnCenterField η μ ν z).2 - bdnCenterAh μ ν z.2

theorem bdnCenterFc_apply_one (η μ ν : ℝ) (z : EuclideanSpace ℝ (Fin 2) × ℝ) :
    bdnCenterFc η μ ν z 1 = 0 := by simp [bdnCenterFc, bdnCenterField, bdnRawField_snd]

theorem coupledVectorField_bdnCenter (η μ ν : ℝ) :
    Dynamics.coupledVectorField (bdnCenterAc η) (bdnCenterAh μ ν)
        (bdnCenterFc η μ ν) (bdnCenterFh η μ ν) = bdnCenterField η μ ν := by
  ext z : 1; simp [Dynamics.coupledVectorField_apply, bdnCenterFc, bdnCenterFh]

theorem bdnCenterFc_zero {η μ ν : ℝ} : bdnCenterFc η μ ν 0 = 0 := by
  simp only [bdnCenterFc, bdnCenterField, bdnRawField, map_zero, Prod.fst_zero, Prod.snd_zero,
    add_zero, F2Qtilde_psiStar]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

theorem bdnCenterFh_zero {η μ ν : ℝ} : bdnCenterFh η μ ν 0 = 0 := by
  simp only [bdnCenterFh, bdnCenterField, bdnRawField, map_zero, Prod.fst_zero, Prod.snd_zero,
    add_zero, F2Qtilde_psiStar]
  simp [Matrix.mulVec, dotProduct]

private lemma inv_finTwo_eq {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det ≠ 0) :
    M⁻¹ = (M.det)⁻¹ • Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then M 1 1 else -M 0 1)
      else (if j = 0 then -M 1 0 else M 0 0) := by
  rw [Matrix.det_fin_two] at hdet; refine Matrix.inv_eq_left_inv ?_
  ext i j; fin_cases i <;> fin_cases j
  · suffices (M.det)⁻¹ * M 1 1 * M 0 0 + -((M.det)⁻¹ * M 0 1 * M 1 0) = 1 by
      simpa [Matrix.mul_apply, Fin.sum_univ_two]
    rw [Matrix.det_fin_two]; field_simp [hdet]; ring
  · suffices (M.det)⁻¹ * M 1 1 * M 0 1 + -((M.det)⁻¹ * M 0 1 * M 1 1) = 0 by
      simpa [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · suffices -((M.det)⁻¹ * M 1 0 * M 0 0) + (M.det)⁻¹ * M 0 0 * M 1 0 = 0 by
      simpa [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · suffices -((M.det)⁻¹ * M 1 0 * M 0 1) + (M.det)⁻¹ * M 0 0 * M 1 1 = 1 by
      simpa [Matrix.mul_apply, Fin.sum_univ_two]
    rw [Matrix.det_fin_two]; field_simp [hdet]; ring

private lemma contDiffOn_B2_inv_entry (η μ ν : ℝ) (i j : Fin 2) :
    ContDiffOn ℝ 1 (fun p : (ℝ × ℝ) × ℝ ↦ (B2 η μ ν (psiStar + p.1))⁻¹ i j)
      (bdnRawDomain η μ ν) := by
  let D := bdnRawDomain η μ ν
  have hshift : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ) × ℝ ↦ psiStar + p.1) D :=
    contDiffOn_const.add contDiff_fst.contDiffOn
  have hcone : MapsTo (fun p : (ℝ × ℝ) × ℝ ↦ psiStar + p.1) D (TauCeti.futureCone ℝ) :=
    fun _ hp ↦ hp.1
  have hB (a b : Fin 2) : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ) × ℝ ↦ B2 η μ ν (psiStar + p.1) a b) D :=
    (contDiffOn_B2_entry η μ ν a b).comp hshift hcone
  have hdet_inv : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ) × ℝ ↦ (B2 η μ ν (psiStar + p.1)).det⁻¹) D :=
    ((contDiffOn_B2_det η μ ν).comp hshift hcone).inv fun _ hp ↦ hp.2.1.ne
  let g : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ (B2 η μ ν (psiStar + p.1)).det⁻¹ *
    (if i = 0 then (if j = 0 then B2 η μ ν (psiStar + p.1) 1 1 else -B2 η μ ν (psiStar + p.1) 0 1)
     else (if j = 0 then -B2 η μ ν (psiStar + p.1) 1 0 else B2 η μ ν (psiStar + p.1) 0 0))
  have hg : ContDiffOn ℝ 1 g D := by
    fin_cases i <;> fin_cases j <;> simp only [g] <;>
      [exact hdet_inv.mul (hB 1 1); exact hdet_inv.mul (hB 0 1).neg;
       exact hdet_inv.mul (hB 1 0).neg; exact hdet_inv.mul (hB 0 0)]
  refine hg.congr fun p hp ↦ ?_; rw [inv_finTwo_eq hp.2.1.ne]; simp [g]

private lemma contDiffOn_bdnRawField (η μ ν : ℝ) :
    ContDiffOn ℝ 1 (bdnRawField η μ ν) (bdnRawDomain η μ ν) := by
  let D := bdnRawDomain η μ ν
  have hshift : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ) × ℝ ↦ psiStar + p.1) D :=
    contDiffOn_const.add contDiff_fst.contDiffOn
  have hcone : MapsTo (fun p : (ℝ × ℝ) × ℝ ↦ psiStar + p.1) D (TauCeti.futureCone ℝ) :=
    fun _ hp ↦ hp.1
  have hinv := contDiffOn_B2_inv_entry η μ ν
  have hF0 : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ) × ℝ ↦ F2 (psiStar + p.1) 0 0) D :=
    (contDiffOn_F2 0 0).comp hshift hcone
  have hqt : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ) × ℝ ↦ (Real.sqrt (3 / 4 + p.2))⁻¹) D := by
    have hs : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ) × ℝ ↦ 3 / 4 + p.2) D :=
      contDiffOn_const.add contDiff_snd.contDiffOn
    have hsqrt : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ) × ℝ ↦ Real.sqrt (3 / 4 + p.2)) D :=
      fun p hp ↦ ((ContDiffAt.sqrt contDiffAt_id hp.2.2.ne').comp p
        ((hs p hp).contDiffAt ((isOpen_bdnRawDomain η μ ν).mem_nhds hp))).contDiffWithinAt
    exact hsqrt.inv fun _ hp ↦ (Real.sqrt_pos.mpr hp.2.2).ne'
  have hF1 : ContDiffOn ℝ 1
      (fun p : (ℝ × ℝ) × ℝ ↦ (F2Qtilde (psiStar + p.1) (3 / 4 + p.2)).1) D :=
    ((contDiff_fst.contDiffOn.comp hF0 (mapsTo_univ _ _)).add hqt).congr fun _ _ ↦ by
      simp only [Function.comp_apply, F2_fst, F2Qtilde_fst]; ring
  have hF2 : ContDiffOn ℝ 1
      (fun p : (ℝ × ℝ) × ℝ ↦ (F2Qtilde (psiStar + p.1) (3 / 4 + p.2)).2) D :=
    ((contDiff_snd.contDiffOn.comp hF0 (mapsTo_univ _ _)).sub
      (contDiffOn_const (c := (1 : ℝ)))).congr fun _ _ ↦ by
      simp only [Function.comp_apply, F2_snd, F2Qtilde_snd, sub_zero]
  have hcoord (i : Fin 2) : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ) × ℝ ↦
      ((B2 η μ ν (psiStar + p.1))⁻¹ *ᵥ
        ![(F2Qtilde (psiStar + p.1) (3 / 4 + p.2)).1,
          (F2Qtilde (psiStar + p.1) (3 / 4 + p.2)).2]) i) D :=
    (((hinv i 0).mul hF1).add ((hinv i 1).mul hF2)).congr fun _ _ ↦ by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact (((hcoord 0).prodMk (hcoord 1)).prodMk (contDiffOn_const (c := (0 : ℝ)))).congr
    fun _ _ ↦ rfl

theorem contDiffOn_bdnCenterField (η μ ν : ℝ) :
    ContDiffOn ℝ 1 (bdnCenterField η μ ν) (bdnCenterDomain η μ ν) :=
  ((coordEquiv μ ν).symm.contDiff.contDiffOn).comp
    ((contDiffOn_bdnRawField η μ ν).comp ((coordEquiv μ ν).contDiff.contDiffOn)
      (mapsTo_preimage _ _)) (mapsTo_univ _ _)

theorem contDiffOn_bdnCenterFc (η μ ν : ℝ) :
    ContDiffOn ℝ 1 (bdnCenterFc η μ ν) (bdnCenterDomain η μ ν) :=
  (contDiff_fst.contDiffOn.comp (contDiffOn_bdnCenterField η μ ν) (mapsTo_univ _ _)).sub
    ((bdnCenterAc η).contDiff.contDiffOn.comp contDiff_fst.contDiffOn (mapsTo_univ _ _))

theorem contDiffOn_bdnCenterFh (η μ ν : ℝ) :
    ContDiffOn ℝ 1 (bdnCenterFh η μ ν) (bdnCenterDomain η μ ν) :=
  (contDiff_snd.contDiffOn.comp (contDiffOn_bdnCenterField η μ ν) (mapsTo_univ _ _)).sub
    ((bdnCenterAh μ ν).contDiff.contDiffOn.comp contDiff_snd.contDiffOn (mapsTo_univ _ _))

private noncomputable def bdnRawLin (η μ ν : ℝ) : ((ℝ × ℝ) × ℝ) →L[ℝ] ((ℝ × ℝ) × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p : (ℝ × ℝ) × ℝ ↦
        let v := Mstar η μ ν *ᵥ ![p.1.1, p.1.2]
        ((v 0, v 1) + p.2 • (cR η • rVec + cZ μ ν • wStableVec), 0)
      map_add' := fun p q ↦ by
        ext <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
      map_smul' := fun a p ↦ by
        ext <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring }

private lemma hasFDerivAt_bdnRawField_zero {η μ ν : ℝ} (hη : 0 < η) (hμ : 0 < μ) (hν : 0 < ν) :
    HasFDerivAt (bdnRawField η μ ν) (bdnRawLin η μ ν) 0 := by
  let D := bdnRawDomain η μ ν
  have h0D : (0 : (ℝ × ℝ) × ℝ) ∈ D := zero_mem_bdnRawDomain hη hμ hν
  let toCLM : (Fin 2 → Fin 2 → ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ ODE.prodMatrixCLM (Matrix.of M)
        map_add' := fun M₁ M₂ ↦ ContinuousLinearMap.ext fun q ↦ by
          ext <;> simp [ODE.prodMatrixCLM_apply] <;> ring
        map_smul' := fun a M ↦ ContinuousLinearMap.ext fun q ↦ by
          ext <;> simp [ODE.prodMatrixCLM_apply] <;> ring }
  let Fmat : ((ℝ × ℝ) × ℝ) → Fin 2 → Fin 2 → ℝ := fun p i j ↦ (B2 η μ ν (psiStar + p.1))⁻¹ i j
  have hFmat_cd : ContDiffOn ℝ 1 Fmat D :=
    contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ contDiffOn_B2_inv_entry η μ ν i j
  have hBinv_diff : DifferentiableAt ℝ (fun p ↦ toCLM (Fmat p)) 0 :=
    toCLM.differentiableAt.comp 0
      ((hFmat_cd.contDiffAt ((isOpen_bdnRawDomain η μ ν).mem_nhds h0D)).differentiableAt
        one_ne_zero)
  let G : ((ℝ × ℝ) × ℝ) → ℝ × ℝ := fun p ↦ F2Qtilde (psiStar + p.1) (3 / 4 + p.2)
  have hG0 : G 0 = 0 := by simp [G, F2Qtilde_psiStar]
  let dG : ((ℝ × ℝ) × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ODE.prodMatrixCLM ((4 / 3 : ℝ) • A2 psiStar)).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) +
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).smulRight (-4 / (3 * Real.sqrt 3), (0 : ℝ))
  have hG_deriv : HasFDerivAt G dG 0 := by
    have hshift0 : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ ↦ psiStar + p.1)
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) 0 := by
      simpa using (hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : (ℝ × ℝ) × ℝ))).const_add psiStar
    have hF_at : HasFDerivAt (fun p ↦ F2 p 0 0)
        (ODE.prodMatrixCLM ((4 / 3 : ℝ) • A2 psiStar)) (psiStar + (0 : (ℝ × ℝ) × ℝ).1) := by
      simpa [theta2_psiStar] using hasFDerivAt_F2 psiStar_mem_futureCone 0 0
    have hF2' : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ ↦ F2 (psiStar + p.1) 0 0)
        ((ODE.prodMatrixCLM ((4 / 3 : ℝ) • A2 psiStar)).comp
          (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) 0 :=
      HasFDerivAt.comp (g := fun p ↦ F2 p 0 0)
        (f := fun p : (ℝ × ℝ) × ℝ ↦ psiStar + p.1) 0 hF_at hshift0
    have hq_deriv : HasFDerivAt (fun p : (ℝ × ℝ) × ℝ ↦ ((Real.sqrt (3 / 4 + p.2))⁻¹, (-1 : ℝ)))
        ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).smulRight (-4 / (3 * Real.sqrt 3), (0 : ℝ))) 0 := by
      have h1 := hasDerivAt_inv_sqrt_three_fourths.comp_hasFDerivAt (0 : (ℝ × ℝ) × ℝ)
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : (ℝ × ℝ) × ℝ)))
      refine (h1.prodMk (hasFDerivAt_const (-1 : ℝ) 0)).congr_fderiv
        (ContinuousLinearMap.ext fun p ↦ Prod.ext (by simp [smul_eq_mul]; ring) (by simp))
    refine (hF2'.add hq_deriv).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
    ext <;> simp only [G, Pi.add_apply, F2Qtilde_fst, F2Qtilde_snd, F2_fst, F2_snd,
      Prod.fst_add, Prod.snd_add] <;> ring
  have hcomp := (hBinv_diff.hasFDerivAt).clm_apply hG_deriv
  have heq : (fun p ↦ (toCLM (Fmat p) (G p), (0 : ℝ))) = bdnRawField η μ ν := by
    funext p; ext <;> simp [toCLM, Fmat, G, bdnRawField, ODE.prodMatrixCLM_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
  rw [← heq]
  refine (hcomp.prodMk (hasFDerivAt_const (0 : ℝ) 0)).congr_fderiv
    (ContinuousLinearMap.ext fun p ↦ ?_)
  have hinv_dir : (B2 η μ ν psiStar)⁻¹ *ᵥ ![-4 / (3 * Real.sqrt 3), 0] =
      ![cR η * rVec.1 + cZ μ ν * wStableVec.1, cR η * rVec.2 + cZ μ ν * wStableVec.2] := by
    rw [← B2_psiStar_mulVec_sigmaDir hη hμ hν, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_B2_psiStar hη hμ hν)),
      Matrix.one_mulVec]
  have h0 : toCLM (Fmat 0) (dG p) =
      (((B2 η μ ν psiStar)⁻¹ *ᵥ ![(dG p).1, (dG p).2]) 0,
       ((B2 η μ ν psiStar)⁻¹ *ᵥ ![(dG p).1, (dG p).2]) 1) := by
    ext <;> simp [toCLM, Fmat, ODE.prodMatrixCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hdG : ![(dG p).1, (dG p).2] =
      ((4 / 3 : ℝ) • A2 psiStar) *ᵥ ![p.1.1, p.1.2] + p.2 • ![-4 / (3 * Real.sqrt 3), 0] := by
    ext i; fin_cases i <;>
      simp [dG, ODE.prodMatrixCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hM_mul : (B2 η μ ν psiStar)⁻¹ *ᵥ ![(dG p).1, (dG p).2] =
      Mstar η μ ν *ᵥ ![p.1.1, p.1.2] +
        p.2 • ![cR η * rVec.1 + cZ μ ν * wStableVec.1, cR η * rVec.2 + cZ μ ν * wStableVec.2] := by
    rw [hdG, Matrix.mulVec_add, Matrix.mulVec_smul, Mstar, ← Matrix.mulVec_mulVec, hinv_dir]
  ext <;> simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.comp_apply,
    zero_apply, Prod.fst_zero, Prod.snd_zero, hG0, map_zero, bdnRawLin,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, h0, hM_mul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] <;> ring

private lemma bdnCenterLin_eq {η μ ν : ℝ} (hη : 0 < η) (hμ : 0 < μ) (hν : 0 < ν) :
    ((coordEquiv μ ν).symm : ((ℝ × ℝ) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ)).comp
      ((bdnRawLin η μ ν).comp
        (coordEquiv μ ν : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ((ℝ × ℝ) × ℝ))) =
      (bdnCenterAc η).prodMap (bdnCenterAh μ ν) := by
  refine ContinuousLinearMap.ext fun z ↦ ?_
  have h1 : ![(coordEquiv μ ν z).1.1, (coordEquiv μ ν z).1.2] =
      z.1 0 • ![rVec.1, rVec.2] +
        (z.2 - (cZ μ ν / lamStar μ ν) * z.1 1) • ![wStableVec.1, wStableVec.2] := by
    ext i; fin_cases i <;> simp [coordEquiv_apply]
  have hM : Mstar η μ ν *ᵥ ![(coordEquiv μ ν z).1.1, (coordEquiv μ ν z).1.2] =
      (lamStar μ ν * z.2 - cZ μ ν * z.1 1) • ![wStableVec.1, wStableVec.2] := by
    have hlam_ne : lamStar μ ν ≠ 0 := (lamStar_neg hμ hν).ne
    rw [h1, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Mstar_mulVec_rVec,
      smul_zero, zero_add, Mstar_mulVec_wStableVec hη hμ hν, smul_smul]
    congr 1; field_simp [hlam_ne]
  have hraw1 : (bdnRawLin η μ ν (coordEquiv μ ν z)).1 =
      (cR η * z.1 1) • rVec + (lamStar μ ν * z.2) • wStableVec := by
    change (let v := Mstar η μ ν *ᵥ ![(coordEquiv μ ν z).1.1, (coordEquiv μ ν z).1.2]
      (v 0, v 1) + (coordEquiv μ ν z).2 • (cR η • rVec + cZ μ ν • wStableVec)) = _
    rw [hM]; dsimp only [coordEquiv_apply]
    ext <;> simp [rVec_fst, rVec_snd, wStableVec_fst, wStableVec_snd] <;> ring
  have hraw2 : (bdnRawLin η μ ν (coordEquiv μ ν z)).2 = 0 := rfl
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  change (coordEquiv μ ν).symm (bdnRawLin η μ ν (coordEquiv μ ν z)) =
    (bdnCenterAc η z.1, bdnCenterAh μ ν z.2)
  rw [coordEquiv_symm_apply, hraw1, hraw2]
  ext1
  · ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.toLp_apply, Matrix.cons_val_zero, bdnCenterAc_apply,
        ellR_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        rVec_fst, rVec_snd, wStableVec_fst, wStableVec_snd]
      linear_combination ((2 / 3 : ℝ) * (cR η * z.1 1)) * h3
    · simp
  · simp only [bdnCenterAh_apply, ellW_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, rVec_fst, rVec_snd, wStableVec_fst, wStableVec_snd]
    linear_combination ((2 / 3 : ℝ) * (lamStar μ ν * z.2)) * h3

theorem hasFDerivAt_bdnCenterField_zero {η μ ν : ℝ} (hη : 0 < η) (hμ : 0 < μ) (hν : 0 < ν) :
    HasFDerivAt (bdnCenterField η μ ν) ((bdnCenterAc η).prodMap (bdnCenterAh μ ν)) 0 := by
  have h1 := ((coordEquiv μ ν).symm.hasFDerivAt (x := bdnRawField η μ ν 0)).comp 0
    (hasFDerivAt_bdnRawField_zero hη hμ hν)
  have h2 : HasFDerivAt (fun x ↦ (coordEquiv μ ν).symm (bdnRawField η μ ν x))
      (((coordEquiv μ ν).symm : _ →L[ℝ] _).comp (bdnRawLin η μ ν)) (coordEquiv μ ν 0) := by
    rwa [map_zero]
  have hcomp := h2.comp (0 : EuclideanSpace ℝ (Fin 2) × ℝ) (coordEquiv μ ν).hasFDerivAt
  rwa [ContinuousLinearMap.comp_assoc, bdnCenterLin_eq hη hμ hν] at hcomp

theorem hasFDerivAt_bdnCenterFc_zero {η μ ν : ℝ} (hη : 0 < η) (hμ : 0 < μ) (hν : 0 < ν) :
    HasFDerivAt (bdnCenterFc η μ ν)
      (0 : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 := by
  have h1 := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt.comp 0
    (hasFDerivAt_bdnCenterField_zero hη hμ hν)
  have h2 := (bdnCenterAc η).hasFDerivAt.comp 0
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt
  exact (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun z ↦ by simp)

theorem hasFDerivAt_bdnCenterFh_zero {η μ ν : ℝ} (hη : 0 < η) (hμ : 0 < μ) (hν : 0 < ν) :
    HasFDerivAt (bdnCenterFh η μ ν) (0 : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ) 0 := by
  have h1 := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt.comp 0
    (hasFDerivAt_bdnCenterField_zero hη hμ hν)
  have h2 := (bdnCenterAh μ ν).hasFDerivAt.comp 0
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt
  exact (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun z ↦ by simp)

theorem bdnCenterAc_sq_eq_zero (η : ℝ) : bdnCenterAc η ^ 2 = 0 := by
  rw [sq]; refine ContinuousLinearMap.ext fun z ↦ ?_
  ext i; fin_cases i <;> simp [mul_apply_eq_comp, bdnCenterAc_apply]

theorem exp_smul_bdnCenterAc (η t : ℝ) :
    NormedSpace.exp (t • bdnCenterAc η) = 1 + t • bdnCenterAc η := by
  have hsq : (t • bdnCenterAc η) ^ 2 = 0 := by rw [smul_pow, bdnCenterAc_sq_eq_zero, smul_zero]
  have hpow (n : ℕ) (hn : 2 ≤ n) : (t • bdnCenterAc η) ^ n = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [pow_add, hsq, mul_zero]
  rw [← (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • bdnCenterAc η)).tsum_eq,
    tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro n hn; simp only [Finset.mem_range, not_lt] at hn; simp [hpow n hn]

theorem norm_exp_smul_bdnCenterAc_le (η : ℝ) {γ : ℝ} (hγ : 0 < γ) (t : ℝ) :
    ‖NormedSpace.exp (t • bdnCenterAc η)‖ ≤
      (1 + ‖bdnCenterAc η‖ / γ) * Real.exp (γ * |t|) := by
  rw [exp_smul_bdnCenterAc]
  have hnorm : ‖(1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) +
      t • bdnCenterAc η‖ ≤ 1 + ‖bdnCenterAc η‖ * |t| :=
    (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le
      (by rw [norm_smul, Real.norm_eq_abs, mul_comm]))
  have hlin : 1 + ‖bdnCenterAc η‖ * |t| ≤ (1 + ‖bdnCenterAc η‖ / γ) * (γ * |t| + 1) := by
    have hnonneg : 0 ≤ ‖bdnCenterAc η‖ / γ + γ * |t| := by positivity
    have hid : (1 + ‖bdnCenterAc η‖ / γ) * (γ * |t| + 1) - (1 + ‖bdnCenterAc η‖ * |t|) =
        ‖bdnCenterAc η‖ / γ + γ * |t| := by field_simp [hγ.ne']; ring
    linarith
  exact hnorm.trans (hlin.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)))

theorem norm_exp_smul_bdnCenterAh_stable_le {μ ν : ℝ} (_ : 0 < μ) (_ : 0 < ν)
    (t : ℝ) (_ : 0 ≤ t) (w : ℝ) :
    ‖NormedSpace.exp (t • bdnCenterAh μ ν) (ContinuousLinearMap.id ℝ ℝ w)‖ ≤
      1 * Real.exp (-(-lamStar μ ν) * t) * ‖w‖ := by
  have hsmul : t • bdnCenterAh μ ν = (t * lamStar μ ν) • (1 : ℝ →L[ℝ] ℝ) := by
    rw [bdnCenterAh, smul_smul]; rfl
  rw [hsmul, NormedSpace.exp_real_smul_one, ContinuousLinearMap.coe_id', id_eq,
    smul_apply, one_apply_eq_self, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), one_mul,
    show -(-lamStar μ ν) * t = t * lamStar μ ν by ring]

theorem norm_exp_smul_bdnCenterAh_unstable_le (μ ν t : ℝ) (_ : t ≤ 0) (w : ℝ) :
    ‖NormedSpace.exp (t • bdnCenterAh μ ν) (w - ContinuousLinearMap.id ℝ ℝ w)‖ ≤
      1 * Real.exp ((-lamStar μ ν) * t) * ‖w‖ := by
  simp only [ContinuousLinearMap.coe_id', id_eq, sub_self, map_zero, norm_zero]; positivity

end TransformedVectorField

/-! ### 4. End-State Coordinate Signs and Small-Amplitude Center Manifold Localization -/

section CenterManifoldLocalization

theorem ellR_h1Curve_one (v : ℝ) :
    ellR (h1Curve v 1) = (theta1 v 1)⁻¹ / 3 * (Real.sqrt 3 * v - Real.sqrt (1 + v ^ 2)) := by
  rw [ellR_apply, h1Curve_def, stateFromUV_def]; dsimp only; ring

theorem ellR_psiMinus_pos {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) : 0 < ellR (psiMinus qt) := by
  rw [psiMinus_def, ellR_h1Curve_one]
  have hth : 0 < (theta1 (vMinus qt) 1)⁻¹ := inv_pos.mpr (theta1_pos _ one_pos)
  have hv : 0 < vMinus qt := vMinus_pos hqt
  have hv2 : (1 / 2 : ℝ) < vMinus qt ^ 2 := by rw [vMinus_sq hqt]; exact half_lt_vMinusSq hqt
  have hsq : 1 + vMinus qt ^ 2 < (Real.sqrt 3 * vMinus qt) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
  have hdiff : 0 < Real.sqrt 3 * vMinus qt - Real.sqrt (1 + vMinus qt ^ 2) :=
    sub_pos.mpr (Real.sqrt_lt' (by positivity) |>.mpr hsq)
  positivity

theorem ellR_psiPlus_neg {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) : ellR (psiPlus qt) < 0 := by
  rw [psiPlus_def, ellR_h1Curve_one]
  have hth : 0 < (theta1 (vPlus qt) 1)⁻¹ := inv_pos.mpr (theta1_pos _ one_pos)
  have hv : 0 < vPlus qt := vPlus_pos hqt
  have hv2 : vPlus qt ^ 2 < (1 / 2 : ℝ) := by rw [vPlus_sq hqt]; exact vPlusSq_lt_half hqt
  have hsq : (Real.sqrt 3 * vPlus qt) ^ 2 < 1 + vPlus qt ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
  have hdiff : Real.sqrt 3 * vPlus qt - Real.sqrt (1 + vPlus qt ^ 2) < 0 :=
    sub_neg.mpr (Real.lt_sqrt_of_sq_lt hsq)
  exact mul_neg_of_pos_of_neg (by positivity) hdiff

private lemma tendsto_three_fourths_add :
    Tendsto (fun σ : ℝ ↦ 3 / 4 + σ) (𝓝[>] 0) (𝓝[>] (3 / 4 : ℝ)) := by
  have h : Tendsto (fun σ : ℝ ↦ 3 / 4 + σ) (𝓝 0) (𝓝 (3 / 4 : ℝ)) := by
    have h0 := (tendsto_const_nhds (x := (3 / 4 : ℝ))).add (tendsto_id (x := (𝓝 (0 : ℝ))))
    rwa [add_zero] at h0
  exact tendsto_nhdsWithin_iff.mpr ⟨h.mono_left nhdsWithin_le_nhds,
    by filter_upwards [self_mem_nhdsWithin] with σ hσ; exact lt_add_of_pos_right (3 / 4) hσ⟩

/-- Localized `C¹` center manifold setup for small-amplitude BDN shocks around `(ψ_*, 3 / 4)`:
produces `σ₀ ∈ (0, 1 / 4]`, cutoff radius `r > 0`, global Lipschitz bounds `L, Lh`, globally `C¹`
cutoff nonlinearities `fcTilde, fhTilde` and center manifold graph `h : Ec → ℝ`, and an open
neighborhood `U` of `0` inside `Ec` such that for all `σ ∈ (0, σ₀)`:
* `[x_+(3/4 + σ), x_-(3/4 + σ)] × {σ} ⊆ U`,
* `(x_±(3/4 + σ), σ)` maps via `h` onto the exact equilibria `(ψ_±(3/4 + σ), 3/4 + σ)`, and
* `g_σ(0) < 0` at the midpoint `x = 0`. -/
theorem exists_smallAmplitude_centerManifold {η μ ν : ℝ} (hη : 0 < η) (hμ : 0 < μ) (hν : 0 < ν) :
    ∃ (σ₀ r : ℝ) (L Lh : ℝ≥0)
      (fcTilde : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
      (fhTilde : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
      (h : EuclideanSpace ℝ (Fin 2) → ℝ)
      (U : Set (EuclideanSpace ℝ (Fin 2))),
      0 < σ₀ ∧ σ₀ ≤ 1 / 4 ∧ 0 < r ∧
      ContDiff ℝ 1 fcTilde ∧ ContDiff ℝ 1 fhTilde ∧
      fcTilde 0 = 0 ∧
      HasFDerivAt fcTilde (0 : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 ∧
      LipschitzWith L fcTilde ∧ LipschitzWith Lh h ∧
      ContDiff ℝ 1 h ∧ h 0 = 0 ∧ HasFDerivAt h (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 ∧
      IsOpen U ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ U ∧
      (∀ x ∈ U, ‖x‖ ^ 2 + ‖h x‖ ^ 2 ≤ r ^ 2 ∧
        (x, h x) ∈ bdnCenterDomain η μ ν ∧
        fcTilde (x, h x) = bdnCenterFc η μ ν (x, h x) ∧
        fhTilde (x, h x) = bdnCenterFh η μ ν (x, h x) ∧
        Dynamics.invarianceDefect (bdnCenterAc η) (bdnCenterAh μ ν)
          (bdnCenterFc η μ ν) (bdnCenterFh η μ ν) h (fderiv ℝ h x) x = 0) ∧
      (∀ σ ∈ Ioo 0 σ₀,
        let qt := 3 / 4 + σ
        let xM := ellR (psiMinus qt)
        let xP := ellR (psiPlus qt)
        xP < 0 ∧ 0 < xM ∧
        (∀ x ∈ Icc xP xM, WithLp.toLp 2 ![x, σ] ∈ U) ∧
        coordEquiv μ ν (WithLp.toLp 2 ![xM, σ], h (WithLp.toLp 2 ![xM, σ])) =
          (psiMinus qt - psiStar, σ) ∧
        coordEquiv μ ν (WithLp.toLp 2 ![xP, σ], h (WithLp.toLp 2 ![xP, σ])) =
          (psiPlus qt - psiStar, σ) ∧
        (Dynamics.reducedVectorField (bdnCenterAc η) fcTilde h (WithLp.toLp 2 ![0, σ])) 0 < 0) := by
  let α : ℝ := -lamStar μ ν
  have hα : 0 < α := neg_pos.mpr (lamStar_neg hμ hν)
  let γ : ℝ := α / 2; let ν' : ℝ := 2 * α / 3; let η' : ℝ := 5 * α / 6
  have hγ : 0 ≤ γ := by positivity
  have hγν : γ < ν' := by dsimp [γ, ν']; linarith
  have hνη' : ν' < η' := by dsimp [ν', η']; linarith
  have hη'α : η' < α := by dsimp [η']; linarith
  let Kc : ℝ := 1 + ‖bdnCenterAc η‖ / γ
  have hKc : 0 < Kc := by positivity
  have hc := norm_exp_smul_bdnCenterAc_le η (show 0 < γ by positivity)
  have hs := fun t ht w ↦ norm_exp_smul_bdnCenterAh_stable_le hμ hν t ht w
  have hu := fun t ht w ↦ norm_exp_smul_bdnCenterAh_unstable_le μ ν t ht w
  obtain ⟨r, L, fcTilde, fhTilde, h, U_cm, hr, hfcTilde_c1, hfhTilde_c1, hfcTilde0, _, _,
      hDfcTilde, hDfhTilde, hagree, _, hθν_half, _, h_cm_eq, hh_c1, hh0, hh', hU_cm_open,
      h0U_cm, hU_cm⟩ :=
    Dynamics.exists_local_c1_centerManifold_on_scales
      (bdnCenterAc η) (bdnCenterAh μ ν) (ContinuousLinearMap.id ℝ ℝ) (Commute.one_right _)
      hKc one_pos hγ hγν hνη' hη'α hc hs hu
      (isOpen_bdnCenterDomain η μ ν) (zero_mem_bdnCenterDomain hη hμ hν)
      (contDiffOn_bdnCenterFc η μ ν) (contDiffOn_bdnCenterFh η μ ν)
      bdnCenterFc_zero bdnCenterFh_zero
      (hasFDerivAt_bdnCenterFc_zero hη hμ hν) (hasFDerivAt_bdnCenterFh_zero hη hμ hν)
  have hfcTilde_lip := Dynamics.lipschitzWith_of_contDiff_one_norm_fderiv_le hfcTilde_c1 hDfcTilde
  have hfhTilde_lip := Dynamics.lipschitzWith_of_contDiff_one_norm_fderiv_le hfhTilde_c1 hDfhTilde
  have hθν : max (Kc * (L : ℝ) / (ν' - γ)) (2 * 1 * (L : ℝ) / (α - ν')) < 1 :=
    lt_of_le_of_lt hθν_half (by norm_num)
  have hh_graph := h_cm_eq hfcTilde_lip hfhTilde_lip hθν
  let Ch : ℝ := (2 * 1 * (L : ℝ) / (α - ν')) *
    (Kc / (1 - max (Kc * (L : ℝ) / (ν' - γ)) (2 * 1 * (L : ℝ) / (α - ν'))))
  let Lh : ℝ≥0 := Real.toNNReal Ch
  have hCh_nn : 0 ≤ Ch := mul_nonneg (div_nonneg (by positivity) (sub_pos.2 (hνη'.trans hη'α)).le)
    (div_nonneg hKc.le (sub_pos.2 hθν).le)
  have hh_lip : LipschitzWith Lh h := by
    refine LipschitzWith.of_dist_le_mul fun ξ ξ' ↦ ?_
    rw [Real.coe_toNNReal Ch hCh_nn, dist_eq_norm, dist_eq_norm, hh_graph]
    exact Dynamics.norm_centerManifoldGraph_sub_le (bdnCenterAc η) (bdnCenterAh μ ν)
      (ContinuousLinearMap.id ℝ ℝ) hKc.le hc zero_le_one hs hu hγ hγν (hνη'.trans hη'α)
      hfcTilde_lip hfhTilde_lip hθν ξ ξ'
  have hfcTilde' : HasFDerivAt fcTilde
      (0 : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 := by
    have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 2) × ℝ | ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < r ^ 2} :=
      isOpen_lt (((continuous_norm.comp continuous_fst).pow 2).add
        ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
    refine (hasFDerivAt_bdnCenterFc_zero hη hμ hν).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds (by simp [sq_pos_of_pos hr])] with w hw
    exact (hagree w hw.le).1
  let U : Set (EuclideanSpace ℝ (Fin 2)) := U_cm ∩ {x | ‖x‖ ^ 2 + ‖h x‖ ^ 2 < r ^ 2}
  have hU_open : IsOpen U := hU_cm_open.inter (isOpen_lt
    ((continuous_norm.pow 2).add ((continuous_norm.comp hh_c1.continuous).pow 2)) continuous_const)
  have h0U : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U := ⟨h0U_cm, by simp [hh0, sq_pos_of_pos hr]⟩
  have hU_prop : ∀ x ∈ U, ‖x‖ ^ 2 + ‖h x‖ ^ 2 ≤ r ^ 2 ∧ (x, h x) ∈ bdnCenterDomain η μ ν ∧
      fcTilde (x, h x) = bdnCenterFc η μ ν (x, h x) ∧
      fhTilde (x, h x) = bdnCenterFh η μ ν (x, h x) ∧
      Dynamics.invarianceDefect (bdnCenterAc η) (bdnCenterAh μ ν)
        (bdnCenterFc η μ ν) (bdnCenterFh η μ ν) h (fderiv ℝ h x) x = 0 := fun x hx ↦
    ⟨hx.2.le, (hU_cm x hx.1).1, (hagree (x, h x) hx.2.le).1,
      (hagree (x, h x) hx.2.le).2, (hU_cm x hx.1).2⟩
  obtain ⟨δU, hδU_pos, hδU_ball⟩ := Metric.isOpen_iff.1 hU_open 0 h0U
  have hlim_pair (φ : ℝ → ℝ × ℝ) (hφ : Tendsto φ (𝓝[>] (3 / 4 : ℝ)) (𝓝 psiStar)) :
      Tendsto (fun σ : ℝ ↦
        ‖((coordEquiv μ ν).symm (φ (3 / 4 + σ) - psiStar, σ)).1‖ ^ 2 +
        ‖((coordEquiv μ ν).symm (φ (3 / 4 + σ) - psiStar, σ)).2‖ ^ 2) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun σ : ℝ ↦ ellR (φ (3 / 4 + σ))) (𝓝[>] 0) (𝓝 0) := by
    have hdiff : Tendsto (fun σ : ℝ ↦ (φ (3 / 4 + σ) - psiStar, σ)) (𝓝[>] 0) (𝓝 (0, 0)) := by
      have h1 := (hφ.comp tendsto_three_fourths_add).sub (tendsto_const_nhds (x := psiStar))
      rw [sub_self] at h1
      exact h1.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
    have hlim : Tendsto (fun σ : ℝ ↦ (coordEquiv μ ν).symm (φ (3 / 4 + σ) - psiStar, σ))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, Prod.mk_zero_zero, map_zero] using
        ((coordEquiv μ ν).symm.continuous.tendsto (0, 0)).comp hdiff
    have hnorm : Continuous (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) :=
      ((continuous_norm.comp continuous_fst).pow 2).add
        ((continuous_norm.comp continuous_snd).pow 2)
    have hellR : Continuous ellR :=
      (continuous_fst.neg.add (continuous_snd.const_mul (Real.sqrt 3))).div_const 3
    refine ⟨by simpa only [Function.comp_def, Prod.fst_zero, Prod.snd_zero, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] using
        (hnorm.tendsto 0).comp hlim,
      by simpa only [Function.comp_def, ellR_psiStar] using
        (hellR.tendsto psiStar).comp (hφ.comp tendsto_three_fourths_add)⟩
  obtain ⟨hnorm_lim_M, hxM_lim⟩ := hlim_pair psiMinus tendsto_psiMinus_three_fourths
  obtain ⟨hnorm_lim_P, hxP_lim⟩ := hlim_pair psiPlus tendsto_psiPlus_three_fourths
  have hred_deriv := Dynamics.hasFDerivAt_reducedVectorField_zero (bdnCenterAc η) hh0 hh' hfcTilde'
  have hred0 := Dynamics.reducedVectorField_zero_of_apply_zero (bdnCenterAc η) hh0 hfcTilde0
  have hcR_pos : 0 < -cR η / 2 := div_pos (neg_pos.mpr (cR_neg hη)) zero_lt_two
  obtain ⟨ρ_g, hρ_g_pos, hρ_g_bd⟩ := Metric.eventually_nhds_iff.1 <|
    Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO_nhds_zero.1 hred_deriv) hcR_pos
  have hev_all := (hnorm_lim_M.eventually (Iio_mem_nhds (sq_pos_of_pos hr))).and
    ((hnorm_lim_P.eventually (Iio_mem_nhds (sq_pos_of_pos hr))).and
      ((hxM_lim.eventually (Metric.ball_mem_nhds 0 (half_pos hδU_pos))).and
       (hxP_lim.eventually (Metric.ball_mem_nhds 0 (half_pos hδU_pos)))))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_all
  obtain ⟨σ₁, hσ₁_pos, hσ₁_prop⟩ := hev_all
  let σ₀ : ℝ := min (min σ₁ (1 / 4)) (min (δU / 2) ρ_g)
  have hσ₀_pos : 0 < σ₀ :=
    lt_min (lt_min hσ₁_pos (by norm_num)) (lt_min (half_pos hδU_pos) hρ_g_pos)
  refine ⟨σ₀, r, L, Lh, fcTilde, fhTilde, h, U, hσ₀_pos,
    (min_le_left _ _).trans (min_le_right _ _), hr, hfcTilde_c1, hfhTilde_c1, hfcTilde0,
    hfcTilde', hfcTilde_lip, hh_lip, hh_c1, hh0, hh', hU_open, h0U, hU_prop, fun σ hσ ↦ ?_⟩
  have hσ_lt1 : σ < σ₁ := hσ.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hσ_ltδ : σ < δU / 2 := hσ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨hM_ball, hP_ball, hxM_bd, hxP_bd⟩ := hσ₁_prop
    (by simpa [Real.dist_eq, abs_of_pos hσ.1] using hσ_lt1) hσ.1
  have hqt : 3 / 4 + σ ∈ Ioo (3 / 4 : ℝ) 1 := ⟨by linarith [hσ.1], by
    linarith [hσ.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))]⟩
  have hU_interval : ∀ x ∈ Icc (ellR (psiPlus (3 / 4 + σ))) (ellR (psiMinus (3 / 4 + σ))),
      WithLp.toLp 2 ![x, σ] ∈ U := fun x hx ↦ hδU_ball <| by
    rw [Metric.mem_ball, dist_zero_right]; rw [dist_zero_right, Real.norm_eq_abs] at hxM_bd hxP_bd
    have hx_abs : |x| < δU / 2 := abs_lt.mpr
      ⟨by linarith [(abs_lt.mp hxP_bd).1, hx.1], by linarith [(abs_lt.mp hxM_bd).2, hx.2]⟩
    have hsq : ‖WithLp.toLp 2 ![x, σ]‖ ^ 2 < δU ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      nlinarith [abs_lt.mp hx_abs, hσ.1, hσ_ltδ]
    exact lt_of_pow_lt_pow_left₀ 2 hδU_pos.le hsq
  let eq_graph (ψeq : ℝ × ℝ) (hflux : stressFlux2 ψeq = ((Real.sqrt (3 / 4 + σ))⁻¹, 1))
      (hball : ‖((coordEquiv μ ν).symm (ψeq - psiStar, σ)).1‖ ^ 2 +
        ‖((coordEquiv μ ν).symm (ψeq - psiStar, σ)).2‖ ^ 2 < r ^ 2) :
      coordEquiv μ ν (WithLp.toLp 2 ![ellR ψeq, σ], h (WithLp.toLp 2 ![ellR ψeq, σ])) =
        (ψeq - psiStar, σ) := by
    let zeq : EuclideanSpace ℝ (Fin 2) × ℝ := (coordEquiv μ ν).symm (ψeq - psiStar, σ)
    have hzeq1 : zeq.1 = WithLp.toLp 2 ![ellR ψeq, σ] := by
      simp only [zeq, coordEquiv_symm_apply, ellR_sub, ellR_psiStar, sub_zero]
    have hraw0 : bdnRawField η μ ν (coordEquiv μ ν zeq) = 0 := by
      rw [ContinuousLinearEquiv.apply_symm_apply]
      ext <;> simp [bdnRawField, F2Qtilde_def, F2_def, hflux, Matrix.mulVec, dotProduct]
    have hcpl0 : Dynamics.coupledVectorField (bdnCenterAc η) (bdnCenterAh μ ν)
        fcTilde fhTilde zeq = 0 := by
      rw [Dynamics.coupledVectorField_apply, (hagree zeq hball.le).1, (hagree zeq hball.le).2,
        ← Dynamics.coupledVectorField_apply, coupledVectorField_bdnCenter, bdnCenterField,
        hraw0, map_zero]
    let ζ : Dynamics.ExpWeightedMap ν' (EuclideanSpace ℝ (Fin 2) × ℝ) :=
      Dynamics.ExpWeightedMap.mkOfBound (fun _ ↦ zeq) continuous_const ‖zeq‖ fun t ↦
        mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hγ.trans_lt hγν).le) (abs_nonneg t)))
    have hζ_eq := (Dynamics.eq_centerManifoldTrajectory_iff (bdnCenterAc η) (bdnCenterAh μ ν)
      (ContinuousLinearMap.id ℝ ℝ) hKc.le hc zero_le_one hs hu hγ hγν (hνη'.trans hη'α)
      hfcTilde_lip hfhTilde_lip hθν (Commute.one_right _) ζ).1 fun t ↦ by
      have hz_const : ∀ s : ℝ, ζ s = zeq := fun _ ↦ rfl
      rw [hz_const t, hcpl0]
      exact (hasDerivAt_const t zeq).congr_of_eventuallyEq (Eventually.of_forall hz_const)
    have h0 : zeq.2 = h zeq.1 := by
      have h' := congrArg (fun w : Dynamics.ExpWeightedMap ν' _ ↦ (w 0).2) hζ_eq
      rw [Dynamics.centerManifoldTrajectory_apply_zero, ← hh_graph] at h'; exact h'
    rw [← hzeq1, ← h0]; exact (coordEquiv μ ν).apply_symm_apply _
  refine ⟨ellR_psiPlus_neg hqt, ellR_psiMinus_pos hqt, hU_interval,
    eq_graph (psiMinus (3 / 4 + σ)) (stressFlux2_psiMinus hqt) hM_ball,
    eq_graph (psiPlus (3 / 4 + σ)) (stressFlux2_psiPlus hqt) hP_ball, ?_⟩
  let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, σ]
  have hx0_norm : ‖x0‖ = σ := (pow_left_inj₀ (norm_nonneg _) hσ.1.le two_ne_zero).mp <| by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x0, Real.norm_eq_abs]
  have hbd := hρ_g_bd <| by
    rw [dist_zero_right, hx0_norm]
    exact hσ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  simp only [zero_add, hred0, sub_zero, hx0_norm] at hbd
  have hcoord0 : |Dynamics.reducedVectorField (bdnCenterAc η) fcTilde h x0 0 -
      bdnCenterAc η x0 0| ≤ (-cR η / 2) * σ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using (PiLp.norm_apply_le
      (Dynamics.reducedVectorField (bdnCenterAc η) fcTilde h x0 - bdnCenterAc η x0) 0).trans hbd
  rw [show bdnCenterAc η x0 0 = cR η * σ by simp [x0]] at hcoord0
  have hle_half : Dynamics.reducedVectorField (bdnCenterAc η) fcTilde h x0 0 ≤ (cR η / 2) * σ :=
    (sub_le_iff_le_add'.mp (abs_le.mp hcoord0).2).trans_eq (by ring)
  exact lt_of_le_of_lt hle_half
    (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (cR_neg hη) zero_lt_two) hσ.1)
end CenterManifoldLocalization
end Papers.arxiv_2103_16661
