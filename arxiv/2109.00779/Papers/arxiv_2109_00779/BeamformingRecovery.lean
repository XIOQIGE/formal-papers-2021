module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Liu, Tianyao Huang, Yimin Liu,
   "Transmit Design for Joint MIMO Radar and Multiuser Communications with Transmit Covariance
   Constraint", arXiv:2109.00779 (v1), https://arxiv.org/abs/2109.00779. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2109_00779.BeamformingSINR
public import Papers.arxiv_2109_00779.SignalModel
public import Papers.arxiv_2109_00779.SimplexProjections

import PaperLib.Analysis.Matrix.SpectralFunction
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Transmit Beamforming SINR Balancing: Dual Gradient, Projected Iteration, and Recovery

This module formalizes the gradient-projection dual algorithm and primal precoder recovery in
Section III-B of Xiang Liu, Tianyao Huang, and Yimin Liu,
*Transmit Design for Joint MIMO Radar and Multiuser Communications with Transmit Covariance
Constraint* (`arXiv:2109.00779v1`), under standard Lean axioms, building on the conic
reformulation and Lagrange duality in `Papers.arxiv_2109_00779.BeamformingSINR`.

## Main declarations

* **Dual gradient and projected iteration (Section III-B, Eqs. (21)–(24))**:
  `Papers.arxiv_2109_00779.tbfDualGrad`, `Papers.arxiv_2109_00779.tbfDualGradCLM`,
  `Papers.arxiv_2109_00779.tbfDualStepDir`, `Papers.arxiv_2109_00779.tbfDualProjIter`,
  `Papers.arxiv_2109_00779.tbfDualDescentDir`, `Papers.arxiv_2109_00779.tbfDualLineIter`,
  `Papers.arxiv_2109_00779.tbfRecoverFu`.
* **Differentiability, fixed-point optimality, and primal recovery**:
  `Papers.arxiv_2109_00779.posDef_tbfDualMatrix_mul_conjTranspose_of_pos`,
  `Papers.arxiv_2109_00779.tbfDualGrad_eq_mul_re_dotProduct_inv_sqrt`,
  `Papers.arxiv_2109_00779.hasFDerivAt_tbfDualObj_of_posDef`,
  `Papers.arxiv_2109_00779.hasFDerivAt_tbfDualObj`,
  `Papers.arxiv_2109_00779.tbfDualObj_subgrad_le`,
  `Papers.arxiv_2109_00779.tbfDualStepDir_mem`,
  `Papers.arxiv_2109_00779.tbfDualProjIter_mem`,
  `Papers.arxiv_2109_00779.tbfDualLineIter_mem`,
  `Papers.arxiv_2109_00779.tbfDualGrad_dot_step_le`,
  `Papers.arxiv_2109_00779.tbfDualGrad_dot_descentDir_le`,
  `Papers.arxiv_2109_00779.tbfDualStepDir_eq_self_iff_variational`,
  `Papers.arxiv_2109_00779.isLeast_tbfDualObj_iff_tbfDualStepDir_eq_self`,
  `Papers.arxiv_2109_00779.tbfRecoverFu_mul_conjTranspose_eq_one`,
  `Papers.arxiv_2109_00779.tbfP3Feasible_tbfRecoverFu_of_isLeast`,
  `Papers.arxiv_2109_00779.recover_optimal_tbf_of_dual_min`,
  `Papers.arxiv_2109_00779.tbfDual_primal_recovery_witness_fin_two`.

## Source correspondence

Corresponds to Section III-B (Eqs. (21)–(24)) of `arXiv:2109.00779v1`.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2109_00779

/-! ### 1. Dual Gradient, Projected Iteration, and Primal Recovery -/

section GradientAndRecovery

/-- Dual gradient vector `[∇h(d)]_k = d_k⁻¹ * Re [(Dᴴ D)^{1/2}]_{k,k}`. -/
def tbfDualGrad {K r : ℕ} (u : Fin K → Fin r → ℂ) (d : Fin K → ℝ) (k : Fin K) : ℝ :=
  let D := tbfDualMatrix u d
  (d k)⁻¹ * ((CFC.sqrt (Dᴴ * D)) k k).re

/-- Definitional expansion of `tbfDualGrad`. -/
theorem tbfDualGrad_def {K r : ℕ} (u : Fin K → Fin r → ℂ) (d : Fin K → ℝ) (k : Fin K) :
    tbfDualGrad u d k =
      (d k)⁻¹ * ((CFC.sqrt ((tbfDualMatrix u d)ᴴ * tbfDualMatrix u d)) k k).re := by
  rw [tbfDualGrad]

/-- Continuous `ℝ`-linear functional `h ↦ ∑ k, tbfDualGrad u d k * h k` representing the Fréchet
differential of `tbfDualObj u` at `d`. -/
def tbfDualGradCLM {K r : ℕ} (u : Fin K → Fin r → ℂ) (d : Fin K → ℝ) : (Fin K → ℝ) →L[ℝ] ℝ where
  toFun h := ∑ k : Fin K, tbfDualGrad u d k * h k
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  cont := continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_apply k)

@[simp, grind =]
theorem tbfDualGradCLM_apply {K r : ℕ} (u : Fin K → Fin r → ℂ) (d h : Fin K → ℝ) :
    tbfDualGradCLM u d h = ∑ k : Fin K, tbfDualGrad u d k * h k := by
  rw [tbfDualGradCLM]
  rfl

/-- Single projected-gradient step onto `omega1 s` with step size `η`:
`projOmega1 s (d - η • tbfDualGrad u d)`. -/
def tbfDualStepDir {K r : ℕ} (u : Fin K → Fin r → ℂ) (s : Fin K → ℝ)
    (η : ℝ) (d : Fin K → ℝ) : Fin K → ℝ :=
  projOmega1 s (d - η • tbfDualGrad u d)

/-- Definitional expansion of `tbfDualStepDir`. -/
theorem tbfDualStepDir_def {K r : ℕ} (u : Fin K → Fin r → ℂ) (s : Fin K → ℝ)
    (η : ℝ) (d : Fin K → ℝ) :
    tbfDualStepDir u s η d = projOmega1 s (d - η • tbfDualGrad u d) := by
  rw [tbfDualStepDir]

/-- Projected gradient iteration `d_{n+1} = projOmega1 s (d_n - η • tbfDualGrad u d_n)`. -/
def tbfDualProjIter {K r : ℕ} (u : Fin K → Fin r → ℂ) (s : Fin K → ℝ)
    (η : ℝ) (d₀ : Fin K → ℝ) : ℕ → Fin K → ℝ
  | 0 => d₀
  | n + 1 => tbfDualStepDir u s η (tbfDualProjIter u s η d₀ n)

@[simp, grind =]
theorem tbfDualProjIter_zero {K r : ℕ} (u : Fin K → Fin r → ℂ) (s : Fin K → ℝ)
    (η : ℝ) (d₀ : Fin K → ℝ) :
    tbfDualProjIter u s η d₀ 0 = d₀ := by
  rw [tbfDualProjIter]

@[simp, grind =]
theorem tbfDualProjIter_succ {K r : ℕ} (u : Fin K → Fin r → ℂ) (s : Fin K → ℝ)
    (η : ℝ) (d₀ : Fin K → ℝ) (n : ℕ) :
    tbfDualProjIter u s η d₀ (n + 1) = tbfDualStepDir u s η (tbfDualProjIter u s η d₀ n) := by
  rw [tbfDualProjIter]

/-- Projected descent direction `Δ_d(d) = projOmega1 s (d - tbfDualGrad u d) - d`. -/
def tbfDualDescentDir {K r : ℕ} (u : Fin K → Fin r → ℂ) (s : Fin K → ℝ)
    (d : Fin K → ℝ) : Fin K → ℝ :=
  projOmega1 s (d - tbfDualGrad u d) - d

/-- Definitional expansion of `tbfDualDescentDir`. -/
theorem tbfDualDescentDir_def {K r : ℕ} (u : Fin K → Fin r → ℂ) (s : Fin K → ℝ)
    (d : Fin K → ℝ) :
    tbfDualDescentDir u s d = projOmega1 s (d - tbfDualGrad u d) - d := by
  rw [tbfDualDescentDir]

/-- Adding `tbfDualDescentDir u s d` to `d` yields the unit-step projection `tbfDualStepDir`. -/
theorem add_tbfDualDescentDir_eq_tbfDualStepDir {K r : ℕ} (u : Fin K → Fin r → ℂ)
    (s : Fin K → ℝ) (d : Fin K → ℝ) :
    d + tbfDualDescentDir u s d = tbfDualStepDir u s 1 d := by
  rw [tbfDualDescentDir_def, tbfDualStepDir_def, one_smul, add_sub_cancel]

/-- Vanishing of `tbfDualDescentDir u s d` characterizes fixed points of `tbfDualStepDir u s 1`. -/
theorem tbfDualDescentDir_eq_zero_iff {K r : ℕ} (u : Fin K → Fin r → ℂ)
    (s : Fin K → ℝ) (d : Fin K → ℝ) :
    tbfDualDescentDir u s d = 0 ↔ tbfDualStepDir u s 1 d = d := by
  rw [tbfDualDescentDir_def, tbfDualStepDir_def, one_smul, sub_eq_zero]

/-- Line-search projected-gradient iteration `d_{l+1} = d_l + α_l • Δ_d(d_l)` from
`\eqref{eq-gradient-descend}`. -/
def tbfDualLineIter {K r : ℕ} (u : Fin K → Fin r → ℂ) (s : Fin K → ℝ)
    (α : ℕ → ℝ) (d₀ : Fin K → ℝ) : ℕ → Fin K → ℝ
  | 0 => d₀
  | n + 1 =>
      let dn := tbfDualLineIter u s α d₀ n
      dn + α n • tbfDualDescentDir u s dn

@[simp, grind =]
theorem tbfDualLineIter_zero {K r : ℕ} (u : Fin K → Fin r → ℂ) (s : Fin K → ℝ)
    (α : ℕ → ℝ) (d₀ : Fin K → ℝ) :
    tbfDualLineIter u s α d₀ 0 = d₀ := by
  rw [tbfDualLineIter]

@[simp, grind =]
theorem tbfDualLineIter_succ {K r : ℕ} (u : Fin K → Fin r → ℂ) (s : Fin K → ℝ)
    (α : ℕ → ℝ) (d₀ : Fin K → ℝ) (n : ℕ) :
    tbfDualLineIter u s α d₀ (n + 1) =
      tbfDualLineIter u s α d₀ n + α n • tbfDualDescentDir u s (tbfDualLineIter u s α d₀ n) := by
  rw [tbfDualLineIter]

/-- Positive definiteness of `D * Dᴴ` for `D = tbfDualMatrix D.userVec d` when `∀ k, 0 < d k`. -/
theorem posDef_tbfDualMatrix_mul_conjTranspose_of_pos {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (D : SpectralDecomposition R_h) {d : Fin K → ℝ} (hd : ∀ k, 0 < d k) :
    (tbfDualMatrix D.userVec d * (tbfDualMatrix D.userVec d)ᴴ).PosDef := by
  let Dmat := tbfDualMatrix D.userVec d
  have hpsd : (Dmat * Dmatᴴ).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      Matrix.posSemidef_conjTranspose_mul_self Dmatᴴ
  rw [hpsd.posDef_iff_mulVec_injective]
  intro x y hxy
  rw [← sub_eq_zero]
  set z : Fin D.r → ℂ := x - y
  have hz : (Dmat * Dmatᴴ) *ᵥ z = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have h0 : (star z ⬝ᵥ ((Dmat * Dmatᴴ) *ᵥ z)).re = 0 := by rw [hz, dotProduct_zero, Complex.zero_re]
  have hdot : (star z ⬝ᵥ ((Dmat * Dmatᴴ) *ᵥ z)).re = ∑ k : Fin K, ‖(Dmatᴴ *ᵥ z) k‖ ^ 2 := by
    have hvec : star z ᵥ* Dmat = star (Dmatᴴ *ᵥ z) := by
      ext k
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
        Matrix.conjTranspose_apply, star_sum, star_mul, star_star, mul_comm]
    have heq : star z ⬝ᵥ ((Dmat * Dmatᴴ) *ᵥ z) = star (Dmatᴴ *ᵥ z) ⬝ᵥ (Dmatᴴ *ᵥ z) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec]
    rw [heq, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  rw [hdot] at h0
  refine D.forall_dotProduct_userVec_eq_zero z fun k ↦ ?_
  have hk0 : (Dmatᴴ *ᵥ z) k = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      sq_nonneg _).mp h0 k (Finset.mem_univ k)))
  have hyk : (Dmatᴴ *ᵥ z) k = (d k : ℂ) * (star (D.userVec k) ⬝ᵥ z) := by
    simp only [Dmat, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, tbfDualMatrix_apply,
      star_mul, Complex.star_def, Complex.conj_ofReal, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hyk, mul_eq_zero] at hk0
  exact hk0.resolve_left (Complex.ofReal_ne_zero.mpr (hd k).ne')

private lemma posDef_cfc_sqrt_of_posDef {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ} (hA : A.PosDef) :
    (CFC.sqrt A).PosDef := by
  let S := CFC.sqrt A
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hdet_sq : S.det * S.det = A.det := by rw [← Matrix.det_mul, hSS]
  have hA_det : A.det ≠ 0 := hA.det_pos.ne'
  have hS_det : S.det ≠ 0 := fun h ↦ hA_det (by rw [← hdet_sq, h, mul_zero])
  exact hS_psd.posDef_iff_det_ne_zero.mpr hS_det

/-- Exact gradient formula `tbfDualGrad u d k = d k * Re(u_kᴴ (D Dᴴ)^{-1/2} u_k)` when
`D * Dᴴ ≻ 0` and `d k ≠ 0`. -/
theorem tbfDualGrad_eq_mul_re_dotProduct_inv_sqrt {K r : ℕ} (u : Fin K → Fin r → ℂ)
    {d : Fin K → ℝ} (hDD : (tbfDualMatrix u d * (tbfDualMatrix u d)ᴴ).PosDef)
    {k : Fin K} (hdk : d k ≠ 0) :
    tbfDualGrad u d k =
      d k * (star (u k) ⬝ᵥ ((CFC.sqrt (tbfDualMatrix u d * (tbfDualMatrix u d)ᴴ))⁻¹ *ᵥ
        u k)).re := by
  let D := tbfDualMatrix u d
  let S := CFC.sqrt (D * Dᴴ)
  have hS_pd : S.PosDef := posDef_cfc_sqrt_of_posDef hDD
  have hSS : S * S = D * Dᴴ := CFC.sqrt_mul_sqrt_self _ hDD.posSemidef.nonneg
  have hS_det : IsUnit S.det := isUnit_iff_ne_zero.mpr hS_pd.det_pos.ne'
  let A : Matrix (Fin K) (Fin K) ℂ := Dᴴ * S⁻¹ * D
  have hA_psd : A.PosSemidef := hS_pd.inv.posSemidef.conjTranspose_mul_mul_same D
  have hAA : A * A = Dᴴ * D := by
    calc A * A = Dᴴ * (S⁻¹ * (D * Dᴴ) * S⁻¹) * D := by simp only [A, Matrix.mul_assoc]
      _ = Dᴴ * (S⁻¹ * (S * S) * S⁻¹) * D := by rw [hSS]
      _ = Dᴴ * ((S⁻¹ * S) * (S * S⁻¹)) * D := by simp only [Matrix.mul_assoc]
      _ = Dᴴ * D := by
            rw [Matrix.nonsing_inv_mul _ hS_det, Matrix.mul_nonsing_inv _ hS_det,
              Matrix.mul_one, Matrix.mul_one]
  have hsqrt_eq : CFC.sqrt (Dᴴ * D) = A := CFC.sqrt_unique hAA hA_psd.nonneg
  have hkk : A k k = (d k : ℂ) ^ 2 * (star (u k) ⬝ᵥ (S⁻¹ *ᵥ u k)) := by
    calc A k k = (Dᴴ * (S⁻¹ * D)) k k := by rw [show A = Dᴴ * (S⁻¹ * D) from Matrix.mul_assoc _ _ _]
      _ = ∑ i : Fin r, Dᴴ k i * (S⁻¹ *ᵥ D.col k) i := by
            simp only [Matrix.mul_apply, Matrix.mulVec, Matrix.col_apply, dotProduct]
      _ = ∑ i : Fin r, ((d k : ℂ) * star (u k i)) * ((d k : ℂ) * (S⁻¹ *ᵥ u k) i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hcol : D.col k = (d k : ℂ) • u k := tbfDualMatrix_col u d k
            rw [hcol, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
            simp only [D, Matrix.conjTranspose_apply, tbfDualMatrix_apply, star_mul,
              Complex.star_def, Complex.conj_ofReal]
            ring
      _ = (d k : ℂ) ^ 2 * (star (u k) ⬝ᵥ (S⁻¹ *ᵥ u k)) := by
            simp only [dotProduct, Pi.star_apply, Complex.star_def, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
  have hre : (A k k).re = d k ^ 2 * (star (u k) ⬝ᵥ (S⁻¹ *ᵥ u k)).re := by
    rw [hkk, show (d k : ℂ) ^ 2 = ((d k ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [tbfDualGrad_def, show CFC.sqrt ((tbfDualMatrix u d)ᴴ * tbfDualMatrix u d) = A from hsqrt_eq,
    hre]
  change (d k)⁻¹ * (d k ^ 2 * (star (u k) ⬝ᵥ S⁻¹ *ᵥ u k).re) =
    d k * (star (u k) ⬝ᵥ S⁻¹ *ᵥ u k).re
  field_simp [hdk]

/-- Fréchet derivative of `tbfDualObj u` at `d` when `(D * Dᴴ).PosDef` and `∀ k, d k ≠ 0`. -/
theorem hasFDerivAt_tbfDualObj_of_posDef {K r : ℕ} (u : Fin K → Fin r → ℂ)
    {d : Fin K → ℝ} (hDD : (tbfDualMatrix u d * (tbfDualMatrix u d)ᴴ).PosDef)
    (hd : ∀ k, d k ≠ 0) :
    HasFDerivAt (tbfDualObj u) (tbfDualGradCLM u d) d := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix (Fin r) (Fin r) ℂ) := Matrix.l2OpNormedAlgebraReal
  let D₀ := tbfDualMatrix u d
  let S := CFC.sqrt (D₀ * D₀ᴴ)
  let Gsa : (Fin K → ℝ) → selfAdjoint (Matrix (Fin r) (Fin r) ℂ) := fun x ↦
    ⟨tbfDualMatrix u x * (tbfDualMatrix u x)ᴴ,
      (Matrix.isHermitian_mul_conjTranspose_self _).isSelfAdjoint⟩
  let DGfun (h : Fin K → ℝ) : Matrix (Fin r) (Fin r) ℂ :=
    D₀ * (tbfDualMatrix u h)ᴴ + tbfDualMatrix u h * D₀ᴴ
  have hDG_sa (h : Fin K → ℝ) : IsSelfAdjoint (DGfun h) := by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
    simp only [DGfun, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    abel
  let DG : (Fin K → ℝ) →L[ℝ] selfAdjoint (Matrix (Fin r) (Fin r) ℂ) :=
    { toFun := fun h ↦ ⟨DGfun h, hDG_sa h⟩
      map_add' := fun h₁ h₂ ↦ Subtype.ext <| by
        simp only [DGfun, AddSubgroup.coe_add]
        have hD_add : tbfDualMatrix u (h₁ + h₂) = tbfDualMatrix u h₁ + tbfDualMatrix u h₂ := by
          ext j k; simp [Pi.add_apply, add_mul]
        rw [hD_add, Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul]
        abel
      map_smul' := fun c h ↦ Subtype.ext <| by
        have hcoe : ((c • ⟨DGfun h, hDG_sa h⟩ : selfAdjoint (Matrix (Fin r) (Fin r) ℂ)) :
            Matrix (Fin r) (Fin r) ℂ) = c • DGfun h := rfl
        rw [RingHom.id_apply, hcoe]
        have hD_smul : tbfDualMatrix u (c • h) = (c : ℂ) • tbfDualMatrix u h := by
          ext j k; simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
        have hmat : DGfun (c • h) = (c : ℂ) • DGfun h := by
          simp only [DGfun, hD_smul, Matrix.conjTranspose_smul, Complex.star_def,
            Complex.conj_ofReal, Matrix.mul_smul, Matrix.smul_mul, smul_add]
        dsimp only
        rw [hmat]
        ext i j
        simp [Complex.real_smul]
      cont := by
        refine Continuous.subtype_mk ?_ hDG_sa
        have hD_cont : Continuous (tbfDualMatrix u) := by
          refine continuous_matrix fun j k ↦ ?_
          have hfn : (fun a : Fin K → ℝ ↦ tbfDualMatrix u a j k) =
              fun a ↦ (a k : ℂ) * u k j := by
            ext a; simp [tbfDualMatrix_apply]
          rw [hfn]
          exact (Complex.continuous_ofReal.comp (continuous_apply k)).mul continuous_const
        exact (continuous_const.matrix_mul hD_cont.matrix_conjTranspose).add
          (hD_cont.matrix_mul continuous_const) }
  have hGsa_fderiv : HasFDerivAt Gsa DG d := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    let E (k : Fin K) : Matrix (Fin r) (Fin K) ℂ := tbfDualMatrix u (Pi.single k 1)
    let C : ℝ := ∑ k : Fin K, ∑ l : Fin K, ‖E k * (E l)ᴴ‖
    have hD_sum (h : Fin K → ℝ) : tbfDualMatrix u h = ∑ k : Fin K, (h k : ℂ) • E k := by
      ext j l
      simp only [tbfDualMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E,
        Pi.single_apply]
      rw [Finset.sum_eq_single l]
      · simp
      · intro k _ hkl; simp [Ne.symm hkl]
      · intro hl; exact (hl (Finset.mem_univ l)).elim
    have hrem (h : Fin K → ℝ) :
        ((Gsa (d + h) - Gsa d - DG h : selfAdjoint (Matrix (Fin r) (Fin r) ℂ)) :
            Matrix (Fin r) (Fin r) ℂ) =
          tbfDualMatrix u h * (tbfDualMatrix u h)ᴴ := by
      have hD_add : tbfDualMatrix u (d + h) = D₀ + tbfDualMatrix u h := by
        ext j k; simp [D₀, Pi.add_apply, add_mul]
      change tbfDualMatrix u (d + h) * (tbfDualMatrix u (d + h))ᴴ - D₀ * D₀ᴴ - DGfun h = _
      rw [hD_add, Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
      simp only [DGfun]
      abel
    have hbound (h : Fin K → ℝ) : ‖Gsa (d + h) - Gsa d - DG h‖ ≤ C * ‖h‖ ^ 2 := by
      have hnorm_eq : ‖Gsa (d + h) - Gsa d - DG h‖ =
          ‖tbfDualMatrix u h * (tbfDualMatrix u h)ᴴ‖ := by
        change ‖((Gsa (d + h) - Gsa d - DG h : selfAdjoint (Matrix (Fin r) (Fin r) ℂ)) :
            Matrix (Fin r) (Fin r) ℂ)‖ = _
        rw [hrem h]
      have hprod : (∑ k : Fin K, (h k : ℂ) • E k) * (∑ l : Fin K, (h l : ℂ) • E l)ᴴ =
          ∑ k : Fin K, ∑ l : Fin K, ((h k : ℂ) * (h l : ℂ)) • (E k * (E l)ᴴ) := by
        rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul]
      rw [hnorm_eq, hD_sum h, hprod]
      refine (norm_sum_le _ _).trans ?_
      have hterm_le : ∀ k : Fin K, ‖∑ l : Fin K, ((h k : ℂ) * (h l : ℂ)) • (E k * (E l)ᴴ)‖ ≤
          (∑ l : Fin K, ‖E k * (E l)ᴴ‖) * ‖h‖ ^ 2 := fun k ↦ by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun l _ ↦ ?_
        refine (norm_smul _ _).le.trans ?_
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_comm _ ‖E k * (E l)ᴴ‖, sq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (norm_le_pi_norm h k) (norm_le_pi_norm h l) (abs_nonneg _) (norm_nonneg _))
          (norm_nonneg _)
      exact (Finset.sum_le_sum fun k _ ↦ hterm_le k).trans (by simp [C, Finset.sum_mul])
    intro c hc
    have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hC_pos : 0 < C + 1 := by linarith
    filter_upwards [Metric.ball_mem_nhds (0 : Fin K → ℝ) (div_pos hc hC_pos)] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    refine (hbound h).trans ?_
    rw [sq, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
    calc C * ‖h‖ ≤ (C + 1) * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)
      _ ≤ (C + 1) * (c / (C + 1)) := mul_le_mul_of_nonneg_left hh.le hC_pos.le
      _ = c := mul_div_cancel₀ _ hC_pos.ne'
  have hf_c1 : ContDiffOn ℝ 1 Real.sqrt (Set.Ioi (0 : ℝ)) := fun x hx ↦
    (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt
  have hspec : spectrum ℝ (Gsa d : Matrix (Fin r) (Fin r) ℂ) ⊆ Set.Ioi (0 : ℝ) := by
    change spectrum ℝ (D₀ * D₀ᴴ) ⊆ Set.Ioi (0 : ℝ)
    rw [hDD.isHermitian.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    exact hDD.eigenvalues_pos i
  have htr_fderiv := Matrix.hasFDerivAt_traceSpectralFun_of_contDiffOn
    isOpen_Ioi (convex_Ioi (0 : ℝ)) hf_c1 hspec
  have hcomp := (RCLike.reCLM.hasFDerivAt.comp (Gsa d) htr_fderiv).comp d hGsa_fderiv
  have hfunc : ((RCLike.reCLM ∘ Matrix.traceSpectralFun Real.sqrt) ∘ Gsa) = tbfDualObj u := by
    ext x
    have hpsd : (tbfDualMatrix u x * (tbfDualMatrix u x)ᴴ).PosSemidef := by
      simpa only [Matrix.conjTranspose_conjTranspose] using
        Matrix.posSemidef_conjTranspose_mul_self (tbfDualMatrix u x)ᴴ
    dsimp only [Function.comp_def]
    rw [RCLike.reCLM_apply, Matrix.traceSpectralFun_def, tbfDualObj_def,
      CFC.sqrt_eq_real_sqrt _ hpsd.nonneg, cfcₙ_eq_cfc]
    rfl
  have hS_pd : S.PosDef := posDef_cfc_sqrt_of_posDef hDD
  have hS_det : IsUnit S.det := isUnit_iff_ne_zero.mpr hS_pd.det_pos.ne'
  have hcfc_deriv : cfc (deriv Real.sqrt) (D₀ * D₀ᴴ) = (1 / 2 : ℝ) • S⁻¹ := by
    have hcongr : cfc (deriv Real.sqrt) (D₀ * D₀ᴴ) =
        cfc (fun t : ℝ ↦ (2 * Real.sqrt t)⁻¹) (D₀ * D₀ᴴ) := by
      refine cfc_congr fun t ht ↦ ?_
      rw [(Real.hasDerivAt_sqrt (hspec ht).ne').deriv]
      ring
    rw [hcongr]
    have hprod : ((2 : ℝ) • S) * cfc (fun t : ℝ ↦ (2 * Real.sqrt t)⁻¹) (D₀ * D₀ᴴ) = 1 := by
      have h2S : (2 : ℝ) • S = cfc (fun t : ℝ ↦ 2 * Real.sqrt t) (D₀ * D₀ᴴ) := by
        have hS_cfc : S = cfc Real.sqrt (D₀ * D₀ᴴ) := by
          rw [show S = CFC.sqrt (D₀ * D₀ᴴ) by rfl, CFC.sqrt_eq_real_sqrt _ hDD.posSemidef.nonneg,
            cfcₙ_eq_cfc]
        rw [hS_cfc, ← cfc_smul (2 : ℝ) Real.sqrt (D₀ * D₀ᴴ)
          ((D₀ * D₀ᴴ).finite_real_spectrum.continuousOn _)]
        rfl
      rw [h2S, ← cfc_mul _ _ (D₀ * D₀ᴴ)
        ((D₀ * D₀ᴴ).finite_real_spectrum.continuousOn _)
        ((D₀ * D₀ᴴ).finite_real_spectrum.continuousOn _)]
      have hone : cfc (fun x : ℝ ↦ (2 * Real.sqrt x) * (2 * Real.sqrt x)⁻¹) (D₀ * D₀ᴴ) =
          cfc (fun _ : ℝ ↦ (1 : ℝ)) (D₀ * D₀ᴴ) := by
        refine cfc_congr fun t ht ↦ ?_
        have hpos : 0 < 2 * Real.sqrt t := by positivity [Real.sqrt_pos.mpr (hspec ht)]
        exact mul_inv_cancel₀ hpos.ne'
      rw [hone, cfc_const_one _ (D₀ * D₀ᴴ) hDD.isHermitian.isSelfAdjoint]
    have h2S_unit : IsUnit ((2 : ℝ) • S) := by
      have h2S_eq : (2 : ℝ) • S = (2 : ℂ) • S := by
        ext i j; simp [Complex.real_smul]
      rw [h2S_eq, Algebra.smul_def]
      exact (IsUnit.map (algebraMap ℂ (Matrix (Fin r) (Fin r) ℂ))
        (Ne.isUnit (by norm_num : (2 : ℂ) ≠ 0))).mul hS_pd.isUnit
    refine h2S_unit.mul_left_cancel (hprod.trans ?_)
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_nonsing_inv S hS_det]
    norm_num
  have hclm : ((RCLike.reCLM.comp (Matrix.traceSpectralGradCLM Real.sqrt (Gsa d))).comp DG) =
      tbfDualGradCLM u d := by
    ext h
    simp only [ContinuousLinearMap.comp_apply, RCLike.reCLM_apply,
      Matrix.traceSpectralGradCLM_apply]
    change (cfc (deriv Real.sqrt) (D₀ * D₀ᴴ) * DGfun h).trace.re = ∑ k, tbfDualGrad u d k * h k
    rw [hcfc_deriv]
    have hSinv_herm : (S⁻¹)ᴴ = S⁻¹ := (hS_pd.inv.isHermitian).eq
    have htr_re : (((1 / 2 : ℝ) • S⁻¹) * (D₀ * (tbfDualMatrix u h)ᴴ +
        tbfDualMatrix u h * D₀ᴴ)).trace.re =
        (D₀ᴴ * S⁻¹ * tbfDualMatrix u h).trace.re := by
      have h1 : (S⁻¹ * (D₀ * (tbfDualMatrix u h)ᴴ)).trace =
          star ((D₀ᴴ * S⁻¹ * tbfDualMatrix u h).trace) := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hSinv_herm, ← Matrix.mul_assoc S⁻¹ D₀ _,
          Matrix.trace_mul_comm (S⁻¹ * D₀) _]
      have h2 : (S⁻¹ * (tbfDualMatrix u h * D₀ᴴ)).trace =
          (D₀ᴴ * S⁻¹ * tbfDualMatrix u h).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
      rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add, h1, h2]
      simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_re, Complex.star_def, Complex.conj_re]
      ring
    rw [htr_re]
    have htr_sum : (D₀ᴴ * S⁻¹ * tbfDualMatrix u h).trace.re =
        ∑ k : Fin K, h k * (d k * (star (u k) ⬝ᵥ (S⁻¹ *ᵥ u k)).re) := by
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hterm : (D₀ᴴ * S⁻¹ * tbfDualMatrix u h) k k =
          ((h k : ℂ) * (d k : ℂ)) * (star (u k) ⬝ᵥ (S⁻¹ *ᵥ u k)) := by
        simp only [D₀, Matrix.mul_apply, Matrix.conjTranspose_apply, tbfDualMatrix_apply,
          Complex.star_def, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
          map_mul, Complex.conj_ofReal]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hterm, show (h k : ℂ) * (d k : ℂ) = ((h k * d k : ℝ) : ℂ) by push_cast; ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    rw [htr_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [tbfDualGrad_eq_mul_re_dotProduct_inv_sqrt u hDD (hd k)]
    ring
  rw [hfunc, hclm] at hcomp
  exact hcomp

/-- Fréchet derivative of `tbfDualObj D.userVec` at any strictly positive `d > 0` for
`D : SpectralDecomposition R_h`. -/
theorem hasFDerivAt_tbfDualObj {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (D : SpectralDecomposition R_h) {d : Fin K → ℝ} (hd : ∀ k, 0 < d k) :
    HasFDerivAt (tbfDualObj D.userVec) (tbfDualGradCLM D.userVec d) d :=
  hasFDerivAt_tbfDualObj_of_posDef D.userVec
    (posDef_tbfDualMatrix_mul_conjTranspose_of_pos D hd) (fun k ↦ (hd k).ne')

private lemma hasDerivAt_affine_line {K : ℕ} (d v : Fin K → ℝ) :
    HasDerivAt (fun θ : ℝ ↦ d + θ • v) v 0 := by
  have h1 : HasDerivAt (fun θ : ℝ ↦ θ • v) ((1 : ℝ) • v) 0 :=
    (hasDerivAt_id (0 : ℝ)).smul_const v
  simpa only [one_smul] using h1.const_add d

/-- First-order convexity (supporting-hyperplane) inequality for `tbfDualObj u` at any
differentiable point `d`. -/
theorem tbfDualObj_subgrad_le {K r : ℕ} (u : Fin K → Fin r → ℂ) {d : Fin K → ℝ}
    {g : (Fin K → ℝ) →L[ℝ] ℝ} (hg : HasFDerivAt (tbfDualObj u) g d) (y : Fin K → ℝ) :
    tbfDualObj u d + g (y - d) ≤ tbfDualObj u y := by
  let φ : ℝ → ℝ := fun θ ↦ tbfDualObj u (d + θ • (y - d))
  have hline : HasDerivAt (fun θ : ℝ ↦ d + θ • (y - d)) (y - d) 0 :=
    hasDerivAt_affine_line d (y - d)
  have hφ : HasDerivAt φ (g (y - d)) 0 := by
    have hg0 : HasFDerivAt (tbfDualObj u) g (d + (0 : ℝ) • (y - d)) := by
      simpa only [zero_smul, add_zero] using hg
    change HasDerivAt (tbfDualObj u ∘ fun θ : ℝ ↦ d + θ • (y - d)) (g (y - d)) 0
    exact hg0.comp_hasDerivAt 0 hline
  have htend : Filter.Tendsto (fun θ : ℝ ↦ θ⁻¹ • (φ θ - φ 0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (g (y - d))) := by
    simpa only [zero_add] using hφ.tendsto_slope_zero_right
  have hconv := convexOn_tbfDualObj u
  have hbound : ∀ᶠ θ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      θ⁻¹ • (φ θ - φ 0) ≤ tbfDualObj u y - tbfDualObj u d := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with θ hθ
    have hpt : d + θ • (y - d) = (1 - θ) • d + θ • y := by ext k; simp; ring
    have hcv := hconv.2 (Set.mem_univ d) (Set.mem_univ y)
      (sub_nonneg.mpr hθ.2.le) hθ.1.le (by ring)
    simp only [φ, zero_smul, add_zero, hpt, smul_eq_mul] at hcv ⊢
    rw [← div_eq_inv_mul, div_le_iff₀ hθ.1]
    linarith
  have hle : g (y - d) ≤ tbfDualObj u y - tbfDualObj u d := le_of_tendsto htend hbound
  linarith

/-- Every projected-gradient iterate `tbfDualStepDir` lies in `omega1 s` when `0 < K` and
`∀ k, 0 < s k`. -/
theorem tbfDualStepDir_mem {K r : ℕ} (hK : 0 < K) {s : Fin K → ℝ} (hs : ∀ k, 0 < s k)
    (u : Fin K → Fin r → ℂ) (η : ℝ) (d : Fin K → ℝ) :
    tbfDualStepDir u s η d ∈ omega1 s :=
  projOmega1_mem hK hs _

/-- All iterates of `tbfDualProjIter` remain in `omega1 s` when initialized in `omega1 s`. -/
theorem tbfDualProjIter_mem {K r : ℕ} (hK : 0 < K) {s : Fin K → ℝ} (hs : ∀ k, 0 < s k)
    (u : Fin K → Fin r → ℂ) (η : ℝ) {d₀ : Fin K → ℝ} (hd₀ : d₀ ∈ omega1 s) :
    ∀ n : ℕ, tbfDualProjIter u s η d₀ n ∈ omega1 s
  | 0 => hd₀
  | n + 1 => tbfDualStepDir_mem hK hs u η (tbfDualProjIter u s η d₀ n)

/-- All iterates of the line-search scheme `tbfDualLineIter` remain in `omega1 s` when
`d₀ ∈ omega1 s` and `α n ∈ [0, 1]` for all `n`. -/
theorem tbfDualLineIter_mem {K r : ℕ} (hK : 0 < K) {s : Fin K → ℝ} (hs : ∀ k, 0 < s k)
    (u : Fin K → Fin r → ℂ) {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1)
    {d₀ : Fin K → ℝ} (hd₀ : d₀ ∈ omega1 s) :
    ∀ n : ℕ, tbfDualLineIter u s α d₀ n ∈ omega1 s
  | 0 => hd₀
  | n + 1 => by
      have hdn := tbfDualLineIter_mem hK hs u hα hd₀ n
      have hp := projOmega1_mem hK hs (tbfDualLineIter u s α d₀ n -
        tbfDualGrad u (tbfDualLineIter u s α d₀ n))
      have hconv : tbfDualLineIter u s α d₀ (n + 1) =
          (1 - α n) • tbfDualLineIter u s α d₀ n +
            α n • projOmega1 s (tbfDualLineIter u s α d₀ n -
              tbfDualGrad u (tbfDualLineIter u s α d₀ n)) := by
        rw [tbfDualLineIter_succ, tbfDualDescentDir_def]
        ext k
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      rw [hconv]
      exact convex_omega1 s hdn hp (sub_nonneg.mpr (hα n).2) (hα n).1 (by ring)

/-- Gradient-projection descent inequality:
`∑ k, g k * (d' k - d k) ≤ -(1 / η) * ∑ k, (d' k - d k) ^ 2`. -/
theorem tbfDualGrad_dot_step_le {K r : ℕ} (hK : 0 < K) {s : Fin K → ℝ} (hs : ∀ k, 0 < s k)
    (u : Fin K → Fin r → ℂ) {η : ℝ} (hη : 0 < η) {d : Fin K → ℝ} (hd : d ∈ omega1 s) :
    let d' := tbfDualStepDir u s η d
    ∑ k : Fin K, tbfDualGrad u d k * (d' k - d k) ≤ - (1 / η) * ∑ k : Fin K, (d' k - d k) ^ 2 := by
  intro d'
  have hvar := ((projOmega1_eq_iff_variational hK hs (d - η • tbfDualGrad u d) d').mp rfl).2 d hd
  have hsum : ∑ k : Fin K, ((d k - η * tbfDualGrad u d k) - d' k) * (d k - d' k) =
      ∑ k : Fin K, (d' k - d k) ^ 2 + η * ∑ k : Fin K, tbfDualGrad u d k * (d' k - d k) := by
    have hterm (k : Fin K) : ((d k - η * tbfDualGrad u d k) - d' k) * (d k - d' k) =
        (d' k - d k) ^ 2 + η * (tbfDualGrad u d k * (d' k - d k)) := by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hvar
  rw [hsum] at hvar
  have hle : η * ∑ k : Fin K, tbfDualGrad u d k * (d' k - d k) ≤
      - ∑ k : Fin K, (d' k - d k) ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hη).le
  rw [← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul, inv_eq_one_div] at hmul
  linarith

/-- Descent property for `tbfDualDescentDir u s d`:
`∑ k, tbfDualGrad u d k * Δ_d k ≤ - ∑ k, (Δ_d k) ^ 2`. -/
theorem tbfDualGrad_dot_descentDir_le {K r : ℕ} (hK : 0 < K) {s : Fin K → ℝ} (hs : ∀ k, 0 < s k)
    (u : Fin K → Fin r → ℂ) {d : Fin K → ℝ} (hd : d ∈ omega1 s) :
    ∑ k : Fin K, tbfDualGrad u d k * tbfDualDescentDir u s d k ≤
      - ∑ k : Fin K, tbfDualDescentDir u s d k ^ 2 := by
  have h := tbfDualGrad_dot_step_le hK hs u one_pos hd
  simpa only [tbfDualStepDir_def, tbfDualDescentDir_def, one_smul, Pi.sub_apply, div_one,
    neg_mul, one_mul] using h

/-- Variational fixed-point characterization of `tbfDualStepDir u s η d = d` for `η > 0` and
`d ∈ omega1 s`. -/
theorem tbfDualStepDir_eq_self_iff_variational {K r : ℕ} (hK : 0 < K) {s : Fin K → ℝ}
    (hs : ∀ k, 0 < s k) (u : Fin K → Fin r → ℂ) {η : ℝ} (hη : 0 < η) {d : Fin K → ℝ}
    (hd : d ∈ omega1 s) :
    tbfDualStepDir u s η d = d ↔
      ∀ y ∈ omega1 s, 0 ≤ ∑ k : Fin K, tbfDualGrad u d k * (y k - d k) := by
  rw [tbfDualStepDir_def, projOmega1_eq_iff_variational hK hs]
  refine ⟨fun ⟨_, h⟩ y hy ↦ ?_, fun h ↦ ⟨hd, fun y hy ↦ ?_⟩⟩
  · have hy' := h y hy
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_sub_cancel_left, neg_mul] at hy'
    have hmul : - (η * ∑ k : Fin K, tbfDualGrad u d k * (y k - d k)) ≤ 0 := by
      simpa only [Finset.sum_neg_distrib, ← Finset.mul_sum, mul_assoc] using hy'
    exact (mul_nonneg_iff_of_pos_left hη).mp (neg_nonpos.mp hmul)
  · have hpos := mul_nonneg hη.le (h y hy)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_sub_cancel_left, neg_mul]
    simpa only [Finset.sum_neg_distrib, ← Finset.mul_sum, mul_assoc, neg_nonpos] using hpos

/-- Equivalence between global optimality on `omega1 s` and fixed points of `tbfDualStepDir` at any
strictly positive `d > 0` for `D : SpectralDecomposition R_h`. -/
theorem isLeast_tbfDualObj_iff_tbfDualStepDir_eq_self {K : ℕ} [Nonempty (Fin K)]
    {R_h : Matrix (Fin K) (Fin K) ℂ} (D : SpectralDecomposition R_h) {s : Fin K → ℝ}
    (hs : ∀ k, 0 < s k) {η : ℝ} (hη : 0 < η) {d : Fin K → ℝ} (hd : d ∈ omega1 s)
    (hd_pos : ∀ k, 0 < d k) :
    IsLeast {v : ℝ | ∃ y ∈ omega1 s, tbfDualObj D.userVec y = v} (tbfDualObj D.userVec d) ↔
      tbfDualStepDir D.userVec s η d = d := by
  have hK : 0 < K := Fin.pos_iff_nonempty.mpr ‹_›
  have hfderiv := hasFDerivAt_tbfDualObj D hd_pos
  rw [tbfDualStepDir_eq_self_iff_variational hK hs D.userVec hη hd]
  constructor
  · rintro ⟨-, hmin⟩ y hy
    let φ : ℝ → ℝ := fun θ ↦ tbfDualObj D.userVec (d + θ • (y - d))
    have hline : HasDerivAt (fun θ : ℝ ↦ d + θ • (y - d)) (y - d) 0 :=
      hasDerivAt_affine_line d (y - d)
    have hφ : HasDerivAt φ (tbfDualGradCLM D.userVec d (y - d)) 0 := by
      have hfderiv0 : HasFDerivAt (tbfDualObj D.userVec) (tbfDualGradCLM D.userVec d)
          (d + (0 : ℝ) • (y - d)) := by
        simpa only [zero_smul, add_zero] using hfderiv
      change HasDerivAt (tbfDualObj D.userVec ∘ fun θ : ℝ ↦ d + θ • (y - d))
        (tbfDualGradCLM D.userVec d (y - d)) 0
      exact hfderiv0.comp_hasDerivAt 0 hline
    have htend : Filter.Tendsto (fun θ : ℝ ↦ θ⁻¹ • (φ θ - φ 0))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (tbfDualGradCLM D.userVec d (y - d))) := by
      simpa only [zero_add] using hφ.tendsto_slope_zero_right
    have hbound : ∀ᶠ θ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 ≤ θ⁻¹ • (φ θ - φ 0) := by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with θ hθ
      have hpt : d + θ • (y - d) = (1 - θ) • d + θ • y := by ext k; simp; ring
      have hmem : d + θ • (y - d) ∈ omega1 s := by
        rw [hpt]
        exact convex_omega1 s hd hy (sub_nonneg.mpr hθ.2.le) hθ.1.le (by ring)
      have hle : tbfDualObj D.userVec d ≤ tbfDualObj D.userVec (d + θ • (y - d)) :=
        hmin ⟨_, hmem, rfl⟩
      simp only [φ, zero_smul, add_zero, smul_eq_mul]
      exact mul_nonneg (inv_pos.mpr hθ.1).le (sub_nonneg.mpr hle)
    have hge := ge_of_tendsto htend hbound
    simpa only [tbfDualGradCLM_apply, Pi.sub_apply] using hge
  · intro hvar
    refine ⟨⟨d, hd, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hsub := tbfDualObj_subgrad_le D.userVec hfderiv y
    have hvy := hvar y hy
    simp only [tbfDualGradCLM_apply, Pi.sub_apply] at hsub
    linarith

/-- Primal reduced precoder recovery formula `F_u = (D Dᴴ)^{-1/2} D`. -/
def tbfRecoverFu {K r : ℕ} (u : Fin K → Fin r → ℂ) (d : Fin K → ℝ) :
    Matrix (Fin r) (Fin K) ℂ :=
  let D := tbfDualMatrix u d
  (CFC.sqrt (D * Dᴴ))⁻¹ * D

/-- Definitional expansion of `tbfRecoverFu`. -/
theorem tbfRecoverFu_def {K r : ℕ} (u : Fin K → Fin r → ℂ) (d : Fin K → ℝ) :
    tbfRecoverFu u d =
      (CFC.sqrt (tbfDualMatrix u d * (tbfDualMatrix u d)ᴴ))⁻¹ * tbfDualMatrix u d := by
  rw [tbfRecoverFu]

/-- Unit-norm constraint equality `F_u * F_uᴴ = 1` for `F_u = tbfRecoverFu u d` when `D * Dᴴ ≻ 0`.
-/
theorem tbfRecoverFu_mul_conjTranspose_eq_one {K r : ℕ} (u : Fin K → Fin r → ℂ)
    {d : Fin K → ℝ} (hDD : (tbfDualMatrix u d * (tbfDualMatrix u d)ᴴ).PosDef) :
    tbfRecoverFu u d * (tbfRecoverFu u d)ᴴ = 1 := by
  let D := tbfDualMatrix u d
  let S := CFC.sqrt (D * Dᴴ)
  have hS_pd : S.PosDef := posDef_cfc_sqrt_of_posDef hDD
  have hSS : S * S = D * Dᴴ := CFC.sqrt_mul_sqrt_self _ hDD.posSemidef.nonneg
  have hSinv_herm : (S⁻¹)ᴴ = S⁻¹ := (hS_pd.inv.isHermitian).eq
  have hS_det : IsUnit S.det := isUnit_iff_ne_zero.mpr hS_pd.det_pos.ne'
  calc tbfRecoverFu u d * (tbfRecoverFu u d)ᴴ
      = S⁻¹ * (D * Dᴴ) * (S⁻¹)ᴴ := by
          dsimp only [D, S]
          rw [tbfRecoverFu_def, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
    _ = (S⁻¹ * S) * (S * S⁻¹) := by rw [hSinv_herm, ← hSS]; simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [Matrix.nonsing_inv_mul _ hS_det, Matrix.mul_nonsing_inv _ hS_det, Matrix.mul_one]

private lemma mul_tbfRecoverFu_col_dotProduct_eq_tbfDualGrad {K r : ℕ} (u : Fin K → Fin r → ℂ)
    {d : Fin K → ℝ} (hDD : (tbfDualMatrix u d * (tbfDualMatrix u d)ᴴ).PosDef)
    {k : Fin K} (hdk : d k ≠ 0) :
    (star (u k) ⬝ᵥ (tbfRecoverFu u d).col k).re = tbfDualGrad u d k := by
  let Dmat := tbfDualMatrix u d
  let S := CFC.sqrt (Dmat * Dmatᴴ)
  have hcol : (tbfRecoverFu u d).col k = (d k : ℂ) • (S⁻¹ *ᵥ u k) := by
    ext j
    simp only [tbfRecoverFu_def, Matrix.col_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Pi.smul_apply, smul_eq_mul, tbfDualMatrix_apply, S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hcol, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, ← tbfDualGrad_eq_mul_re_dotProduct_inv_sqrt u hDD hdk]

/-- Primal feasibility in `tbfP3Feasible` for `tbfRecoverFu D.userVec dStar` at a strictly positive
dual minimizer `dStar ∈ omega1 s`. -/
theorem tbfP3Feasible_tbfRecoverFu_of_isLeast {K : ℕ} [Nonempty (Fin K)]
    {R_h : Matrix (Fin K) (Fin K) ℂ} (D : SpectralDecomposition R_h) {s : Fin K → ℝ}
    (hs : ∀ k, 0 < s k) {dStar : Fin K → ℝ} (hdStar_mem : dStar ∈ omega1 s)
    (hdStar_pos : ∀ k, 0 < dStar k)
    (hmin : IsLeast {v : ℝ | ∃ y ∈ omega1 s, tbfDualObj D.userVec y = v}
      (tbfDualObj D.userVec dStar)) :
    tbfP3Feasible D.userVec s (tbfRecoverFu D.userVec dStar) (tbfDualObj D.userVec dStar) := by
  have hK : 0 < K := Fin.pos_iff_nonempty.mpr ‹_›
  have hDD := posDef_tbfDualMatrix_mul_conjTranspose_of_pos D hdStar_pos
  have hFu_one := tbfRecoverFu_mul_conjTranspose_eq_one D.userVec hDD
  rw [tbfP3Feasible_def]
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [hFu_one, sub_self]
    exact Matrix.PosSemidef.zero
  · let Dmat := tbfDualMatrix D.userVec dStar
    let S := CFC.sqrt (Dmat * Dmatᴴ)
    have hS_pd : S.PosDef := posDef_cfc_sqrt_of_posDef hDD
    have hSS : S * S = Dmat * Dmatᴴ := CFC.sqrt_mul_sqrt_self _ hDD.posSemidef.nonneg
    have hS_det : IsUnit S.det := isUnit_iff_ne_zero.mpr hS_pd.det_pos.ne'
    have hdot_eq := mul_tbfRecoverFu_col_dotProduct_eq_tbfDualGrad D.userVec hDD
      (hdStar_pos k).ne'
    have hsum_dg : ∑ i : Fin K, dStar i * tbfDualGrad D.userVec dStar i =
        tbfDualObj D.userVec dStar := by
      have htr : (Dmatᴴ * tbfRecoverFu D.userVec dStar).trace = S.trace := by
        calc (Dmatᴴ * tbfRecoverFu D.userVec dStar).trace
            = (Dmatᴴ * (S⁻¹ * Dmat)).trace := by rw [tbfRecoverFu_def]
          _ = (S⁻¹ * (Dmat * Dmatᴴ)).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
          _ = (S⁻¹ * S * S).trace := by rw [← hSS, Matrix.mul_assoc]
          _ = S.trace := by rw [Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mul]
      have hre : (Dmatᴴ * tbfRecoverFu D.userVec dStar).trace.re =
          ∑ i : Fin K, dStar i *
            (star (D.userVec i) ⬝ᵥ (tbfRecoverFu D.userVec dStar).col i).re :=
        trace_conjTranspose_tbfDualMatrix_mul D.userVec dStar (tbfRecoverFu D.userVec dStar)
      have hgrad_sum : ∑ i : Fin K, dStar i * tbfDualGrad D.userVec dStar i =
          (Dmatᴴ * tbfRecoverFu D.userVec dStar).trace.re := by
        rw [hre]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_tbfRecoverFu_col_dotProduct_eq_tbfDualGrad D.userVec hDD (hdStar_pos i).ne']
      rw [hgrad_sum, htr, tbfDualObj_def]
    have hfp := (isLeast_tbfDualObj_iff_tbfDualStepDir_eq_self D hs one_pos hdStar_mem
      hdStar_pos).mp hmin
    have hvar := (tbfDualStepDir_eq_self_iff_variational hK hs D.userVec one_pos
      hdStar_mem).mp hfp
    let y : Fin K → ℝ := fun i ↦ if i = k then (s k)⁻¹ else 0
    have hy_mem : y ∈ omega1 s := by
      refine ⟨fun i ↦ ?_, ?_⟩
      · dsimp [y]; split_ifs; exacts [inv_nonneg.mpr (hs k).le, le_rfl]
      · simp [y, Finset.sum_ite_eq', Finset.mem_univ, (hs k).ne']
    have hvy := hvar y hy_mem
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hvy
    have hy_sum : ∑ i : Fin K, tbfDualGrad D.userVec dStar i * y i =
        (s k)⁻¹ * tbfDualGrad D.userVec dStar k := by
      simp [y, Finset.sum_ite_eq', Finset.mem_univ, mul_comm]
    have hd_sum : ∑ i : Fin K, tbfDualGrad D.userVec dStar i * dStar i =
        tbfDualObj D.userVec dStar := by
      simpa only [mul_comm] using hsum_dg
    rw [hy_sum, hd_sum] at hvy
    have hle : tbfDualObj D.userVec dStar ≤ (s k)⁻¹ * tbfDualGrad D.userVec dStar k := by linarith
    rw [hdot_eq, ← le_div_iff₀ (hs k), div_eq_inv_mul]
    exact hle

/-- Full primal beamforming recovery from any strictly positive dual minimizer `dStar ∈ omega1 s`,
producing `(W_c, W_r)` satisfying `covConstraint R_o W_c W_r` and attaining the optimal worst
SINR `tStar ^ 2 / (1 - tStar ^ 2)`. -/
theorem recover_optimal_tbf_of_dual_min {M K : ℕ} [Nonempty (Fin K)]
    (H : Matrix (Fin K) (Fin M) ℂ) {R_o : Matrix (Fin M) (Fin M) ℂ} (hR_o : R_o.PosSemidef)
    (D : SpectralDecomposition (effectiveChannelCov H R_o)) {dStar : Fin K → ℝ}
    (hdStar_mem : dStar ∈ omega1 (totalRxPlusNoiseStd (effectiveChannelCov H R_o)))
    (hdStar_pos : ∀ k, 0 < dStar k)
    (hmin : IsLeast {v : ℝ | ∃ y ∈ omega1 (totalRxPlusNoiseStd (effectiveChannelCov H R_o)),
      tbfDualObj D.userVec y = v} (tbfDualObj D.userVec dStar)) :
    let FStar := D.userMatrix * tbfRecoverFu D.userVec dStar
    let W_c := recoverWc H R_o FStar
    let W_r := recoverWr R_o W_c
    let tStar := tbfDualObj D.userVec dStar
    covConstraint R_o W_c W_r ∧ tStar < 1 ∧
      worstSINR (tbfSINR (H * W_c) (H * W_r)) = tStar ^ 2 / (1 - tStar ^ 2) := by
  intro FStar W_c W_r tStar
  let R_h := effectiveChannelCov H R_o
  have hR_h : R_h.PosSemidef := posSemidef_effectiveChannelCov H hR_o
  have hs : ∀ k, 0 < totalRxPlusNoiseStd R_h k := fun k ↦ totalRxPlusNoiseStd_pos hR_h k
  have hP3 := (tbfP3Feasible_def _ _ _ _).mp
    (tbfP3Feasible_tbfRecoverFu_of_isLeast D hs hdStar_mem hdStar_pos hmin)
  have hFF : tbfFFConstraint R_h FStar :=
    (D.tbfFFConstraint_iff_exists_reduced FStar).mpr ⟨tbfRecoverFu D.userVec dStar, hP3.1, rfl⟩
  have hP2_re : ∀ k : Fin K, tStar * totalRxPlusNoiseStd R_h k ≤ (FStar k k).re := fun k ↦ by
    dsimp only [FStar, tStar]
    rw [← dotProduct_userVec_col_eq]
    exact hP3.2 k
  have hP2 : tbfP2Feasible R_h FStar tStar := (tbfP2Feasible_def R_h FStar tStar).mpr ⟨hFF, hP2_re⟩
  have ht0 : 0 ≤ tStar := tbfDualObj_nonneg D.userVec dStar
  have ht1 : tStar < 1 := tbfP2Feasible_lt_one hP2
  have hcov : covConstraint R_o W_c W_r := covConstraint_recoverWc_recoverWr H hR_o hFF
  have hden_t : 0 < 1 - tStar ^ 2 := by nlinarith
  have hP1_norm : ∀ k : Fin K,
      Real.sqrt ((tStar ^ 2 / (1 - tStar ^ 2)) / (1 + tStar ^ 2 / (1 - tStar ^ 2))) *
        totalRxPlusNoiseStd R_h k ≤ ‖FStar k k‖ := fun k ↦ by
    have hfrac :
        (tStar ^ 2 / (1 - tStar ^ 2)) / (1 + tStar ^ 2 / (1 - tStar ^ 2)) = tStar ^ 2 := by
      field_simp [hden_t.ne']; ring
    rw [hfrac, Real.sqrt_sq ht0]
    exact (hP2_re k).trans (Complex.re_le_norm (FStar k k))
  have hγ_nn : 0 ≤ tStar ^ 2 / (1 - tStar ^ 2) := div_nonneg (sq_nonneg tStar) hden_t.le
  have hFW : H * W_c = FStar := mul_recoverWc_eq H hR_o hFF
  have hpow : (H * W_c) * (H * W_c)ᴴ + (H * W_r) * (H * W_r)ᴴ = R_h := by
    dsimp only [R_h]
    rw [effectiveChannelCov_def, (covConstraint_iff R_o W_c W_r).mp hcov]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [add_comm]
  have hle : tStar ^ 2 / (1 - tStar ^ 2) ≤ worstSINR (tbfSINR (H * W_c) (H * W_r)) := by
    rw [worstSINR_def, Finset.le_inf'_iff]
    intro k _
    rw [tbfSINR_eq_tbfSINROfF hpow k, hFW,
      le_tbfSINROfF_iff ((tbfFFConstraint_def R_h FStar).mp hFF) hγ_nn]
    exact hP1_norm k
  have hend := strong_duality_tbf_endToEnd H hR_o D
  have ht_sInf : sInf {v : ℝ | ∃ d ∈ omega1 (totalRxPlusNoiseStd R_h),
      tbfDualObj D.userVec d = v} = tStar := hmin.csInf_eq
  have hsup_eq : sSup {v : ℝ | ∃ W_c W_r, covConstraint R_o W_c W_r ∧
      worstSINR (tbfSINR (H * W_c) (H * W_r)) = v} = tStar ^ 2 / (1 - tStar ^ 2) := by
    dsimp only [R_h] at ht_sInf
    simpa only [ht_sInf] using hend.2.2
  have hbdd : BddAbove {v : ℝ | ∃ W_c W_r, covConstraint R_o W_c W_r ∧
      worstSINR (tbfSINR (H * W_c) (H * W_r)) = v} := by
    obtain ⟨_, γStar, -, hgreatest⟩ := exists_isGreatest_tbfP1Feasible hR_h
    refine ⟨γStar, ?_⟩
    rintro v ⟨Wc', Wr', hcov', rfl⟩
    have hP1' : ∃ F', tbfP1Feasible R_h F' (worstSINR (tbfSINR (H * Wc') (H * Wr'))) := by
      have hmem : worstSINR (tbfSINR (H * Wc') (H * Wr')) ∈
          {v : ℝ | ∃ F γ, tbfReformFeasible R_h F γ ∧ worstSINR γ = v} :=
        ⟨H * Wc', tbfSINR (H * Wc') (H * Wr'), tbfReformFeasible_of_covConstraint H hcov', rfl⟩
      rwa [tbfReformFeasible_set_eq_tbfP1Feasible_set R_h] at hmem
    exact hgreatest.2 hP1'
  have hge : worstSINR (tbfSINR (H * W_c) (H * W_r)) ≤ tStar ^ 2 / (1 - tStar ^ 2) :=
    hsup_eq ▸ le_csSup hbdd ⟨W_c, W_r, hcov, rfl⟩
  exact ⟨hcov, ht1, le_antisymm hge hle⟩

end GradientAndRecovery

/-! ### 2. Concrete Non-Degenerate `M = K = 2` Sanity Witness -/

section Witness

private lemma dotProduct_conjTranspose_tbfDualMatrix_spectral {K : ℕ}
    {R_h : Matrix (Fin K) (Fin K) ℂ} (D : SpectralDecomposition R_h) (d : Fin K → ℝ) :
    (tbfDualMatrix D.userVec d)ᴴ * tbfDualMatrix D.userVec d =
      Matrix.diagonal (fun k ↦ (d k : ℂ)) * R_h * Matrix.diagonal (fun k ↦ (d k : ℂ)) := by
  ext k l
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tbfDualMatrix_apply,
    Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, star_mul, Complex.star_def,
    Complex.conj_ofReal]
  have hR : R_h k l = (D.userMatrix * D.userMatrixᴴ) k l := by
    rw [D.userMatrix_mul_conjTranspose_self]
  rw [hR]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [D.userVec_def, D.userVec_def]
  simp only [Complex.star_def, starRingEnd_self_apply]
  ring

private lemma fin2_symm_quad_form (x : Fin 2 → ℂ) :
    star x ⬝ᵥ !![((8 : ℝ) : ℂ), ((4 : ℝ) : ℂ); ((4 : ℝ) : ℂ), ((8 : ℝ) : ℂ)] *ᵥ x =
      ((4 * ‖x 0 + x 1‖ ^ 2 + 4 * ‖x 0‖ ^ 2 + 4 * ‖x 1‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring

private lemma posDef_fin2_symm_witness :
    (!![((8 : ℝ) : ℂ), ((4 : ℝ) : ℂ); ((4 : ℝ) : ℂ), ((8 : ℝ) : ℂ)]).PosDef := by
  let Q : Matrix (Fin 2) (Fin 2) ℂ :=
    !![((8 : ℝ) : ℂ), ((4 : ℝ) : ℂ); ((4 : ℝ) : ℂ), ((8 : ℝ) : ℂ)]
  have hQ_herm : Q.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q]
  have hQ_psd : Q.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hQ_herm, fun x ↦ ?_⟩
    rw [show Q = !![((8 : ℝ) : ℂ), ((4 : ℝ) : ℂ); ((4 : ℝ) : ℂ), ((8 : ℝ) : ℂ)] from rfl,
      fin2_symm_quad_form x, Complex.nonneg_iff]
    refine ⟨add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (by norm_num) (sq_nonneg _))) (mul_nonneg (by norm_num) (sq_nonneg _)), rfl⟩
  rw [hQ_psd.posDef_iff_mulVec_injective]
  intro x y hxy
  rw [← sub_eq_zero]
  set z : Fin 2 → ℂ := x - y
  have hz : Q *ᵥ z = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have h0 : (star z ⬝ᵥ Q *ᵥ z).re = 0 := by rw [hz, dotProduct_zero, Complex.zero_re]
  rw [show Q = !![((8 : ℝ) : ℂ), ((4 : ℝ) : ℂ); ((4 : ℝ) : ℂ), ((8 : ℝ) : ℂ)] from rfl,
    fin2_symm_quad_form z, Complex.ofReal_re] at h0
  have hx0 : ‖z 0‖ ^ 2 = 0 := by linarith [sq_nonneg ‖z 0 + z 1‖, sq_nonneg ‖z 1‖, sq_nonneg ‖z 0‖]
  have hx1 : ‖z 1‖ ^ 2 = 0 := by linarith [sq_nonneg ‖z 0 + z 1‖, sq_nonneg ‖z 1‖, sq_nonneg ‖z 0‖]
  ext i
  fin_cases i
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx0)
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx1)

/-- Concrete non-degenerate `M = K = 2` MIMO radar-communications sanity witness with non-diagonal
interfering channel `H = !![1, 1; 1, -1]`, positive definite `R_o = diagonal ![72, 8]`,
`R_h = !![80, 64; 64, 80]` (rank `2`), strictly positive dual optimum `dStar = ![1 / 18, 1 / 18]`
(`tStar = 8 / 9`, `tbfDualGrad = ![8, 8]`), fixed-point property for `tbfDualStepDir`, and exact
primal recovery achieving `worstSINR = 64 / 17`. -/
theorem tbfDual_primal_recovery_witness_fin_two :
    let H : Matrix (Fin 2) (Fin 2) ℂ :=
      !![((1 : ℝ) : ℂ), ((1 : ℝ) : ℂ); ((1 : ℝ) : ℂ), ((-1 : ℝ) : ℂ)]
    let R_o : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![((72 : ℝ) : ℂ), ((8 : ℝ) : ℂ)]
    let R_h := effectiveChannelCov H R_o
    let s := totalRxPlusNoiseStd R_h
    let dStar : Fin 2 → ℝ := ![1 / 18, 1 / 18]
    R_o.PosDef ∧ R_h.PosDef ∧
      (∀ k, s k = 9) ∧ dStar ∈ omega1 s ∧ (∀ k, 0 < dStar k) ∧
      ∀ D : SpectralDecomposition R_h,
        D.r = 2 ∧
        tbfDualObj D.userVec dStar = 8 / 9 ∧
        (∀ k, tbfDualGrad D.userVec dStar k = 8) ∧
        IsLeast {v : ℝ | ∃ y ∈ omega1 s, tbfDualObj D.userVec y = v} (tbfDualObj D.userVec dStar) ∧
        tbfDualStepDir D.userVec s 1 dStar = dStar ∧
        covConstraint R_o
            (recoverWc H R_o (D.userMatrix * tbfRecoverFu D.userVec dStar))
            (recoverWr R_o (recoverWc H R_o (D.userMatrix * tbfRecoverFu D.userVec dStar))) ∧
          worstSINR (tbfSINR
            (H * recoverWc H R_o (D.userMatrix * tbfRecoverFu D.userVec dStar))
            (H * recoverWr R_o (recoverWc H R_o (D.userMatrix * tbfRecoverFu D.userVec dStar)))) =
            64 / 17 := by
  intro H R_o R_h s dStar
  have hRo : R_o.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hRh_eq : R_h = !![((80 : ℝ) : ℂ), ((64 : ℝ) : ℂ); ((64 : ℝ) : ℂ), ((80 : ℝ) : ℂ)] := by
    dsimp only [R_h]
    rw [effectiveChannelCov_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [H, R_o, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_apply, Fin.sum_univ_two,
        Complex.star_def] <;>
      norm_num
  let Q : Matrix (Fin 2) (Fin 2) ℂ :=
    !![((8 : ℝ) : ℂ), ((4 : ℝ) : ℂ); ((4 : ℝ) : ℂ), ((8 : ℝ) : ℂ)]
  have hQ_pd : Q.PosDef := posDef_fin2_symm_witness
  have hQQ : Q * Q = R_h := by
    rw [hRh_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Q, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.sum_univ_two] <;> norm_num
  have hRh_pd : R_h.PosDef := by
    have hmul : (Qᴴ * (1 : Matrix (Fin 2) (Fin 2) ℂ) * Q).PosDef :=
      (Matrix.PosDef.one (R := ℂ)).conjTranspose_mul_mul_same
        (Matrix.mulVec_injective_of_isUnit hQ_pd.isUnit)
    simpa only [Matrix.mul_one, hQ_pd.isHermitian.eq, hQQ] using hmul
  have hs_eq : ∀ k : Fin 2, s k = 9 := by
    intro k
    have hdiag : (R_h k k).re = 80 := by
      rw [hRh_eq]; fin_cases k <;> simp
    rw [show s k = totalRxPlusNoiseStd R_h k from rfl, totalRxPlusNoiseStd_def, hdiag,
      show (80 : ℝ) + 1 = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs_pos : ∀ k : Fin 2, 0 < s k := fun k ↦ by rw [hs_eq k]; norm_num
  have hd_mem : dStar ∈ omega1 s := by
    refine ⟨fun k ↦ ?_, ?_⟩
    · fin_cases k <;> norm_num [dStar]
    · simp only [Fin.sum_univ_two, hs_eq, dStar, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  have hd_pos : ∀ k : Fin 2, 0 < dStar k := by
    intro k; fin_cases k <;> norm_num [dStar]
  refine ⟨hRo, hRh_pd, hs_eq, hd_mem, hd_pos, fun D ↦ ?_⟩
  have hDr : D.r = 2 := by
    have hfull : R_h.rank = 2 := by
      simpa only [Fintype.card_fin] using Matrix.rank_of_isUnit R_h hRh_pd.isUnit
    exact D.rank_eq.symm.trans hfull
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    (tbfDualMatrix D.userVec dStar)ᴴ * tbfDualMatrix D.userVec dStar
  have hA_eq : A = ((1 / 18 : ℝ) • Q) * ((1 / 18 : ℝ) • Q) := by
    calc A = Matrix.diagonal (fun k ↦ (dStar k : ℂ)) * R_h *
          Matrix.diagonal (fun k ↦ (dStar k : ℂ)) :=
          dotProduct_conjTranspose_tbfDualMatrix_spectral D dStar
      _ = ((1 / 18 : ℝ) • Q) * ((1 / 18 : ℝ) • Q) := by
            rw [← hQQ]
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp only [dStar, Q, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
                mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
                ↓reduceIte, Matrix.smul_apply, Complex.real_smul, Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.of_apply, Fin.sum_univ_two] <;>
              norm_num
  have hsqrtA : CFC.sqrt A = (1 / 18 : ℝ) • Q :=
    CFC.sqrt_unique hA_eq.symm (hQ_pd.smul (by norm_num)).posSemidef.nonneg
  have hobj : tbfDualObj D.userVec dStar = 8 / 9 := by
    rw [tbfDualObj_eq_trace_sqrt_conjTranspose_mul_self,
      show (tbfDualMatrix D.userVec dStar)ᴴ * tbfDualMatrix D.userVec dStar = A from rfl, hsqrtA]
    simp only [Q, Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, Complex.real_smul,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    norm_num
  have hgrad : ∀ k : Fin 2, tbfDualGrad D.userVec dStar k = 8 := by
    intro k
    rw [tbfDualGrad_def,
      show (tbfDualMatrix D.userVec dStar)ᴴ * tbfDualMatrix D.userVec dStar = A from rfl, hsqrtA]
    fin_cases k <;>
      simp only [dStar, Q, Matrix.smul_apply, Complex.real_smul, Matrix.of_apply, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im] <;> norm_num
  have hfp : tbfDualStepDir D.userVec s 1 dStar = dStar := by
    rw [tbfDualStepDir_eq_self_iff_variational (by norm_num) hs_pos D.userVec one_pos hd_mem]
    intro y hy
    have hsum_y : y 0 + y 1 = 1 / 9 := by
      have hy2 := hy.2
      simp only [Fin.sum_univ_two, hs_eq] at hy2
      linarith
    simp only [Fin.sum_univ_two, hgrad]
    have hdsum : dStar 0 + dStar 1 = 1 / 9 := by
      simp only [dStar, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    linarith
  have hleast : IsLeast {v : ℝ | ∃ y ∈ omega1 s, tbfDualObj D.userVec y = v}
      (tbfDualObj D.userVec dStar) :=
    (isLeast_tbfDualObj_iff_tbfDualStepDir_eq_self D hs_pos one_pos hd_mem hd_pos).mpr hfp
  have hrec := recover_optimal_tbf_of_dual_min H hRo.posSemidef D hd_mem hd_pos hleast
  refine ⟨hDr, hobj, hgrad, hleast, hfp, hrec.1, ?_⟩
  rw [hrec.2.2, hobj]
  norm_num

end Witness

end Papers.arxiv_2109_00779

end
