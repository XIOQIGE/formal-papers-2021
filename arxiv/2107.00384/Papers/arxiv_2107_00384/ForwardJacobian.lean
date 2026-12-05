module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A Buccini, P Díaz de Alba, "A variational
   non-linear constrained model for the inversion of FDEM data", arXiv:2107.00384,
   https://arxiv.org/abs/2107.00384, DOI: https://doi.org/10.1088/1361-6420/ac3c54. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2107_00384.ForwardModel

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Open-Orthant Differentiability and Jacobian of the FDEM Forward Operator

This module develops open-orthant Fréchet differentiability (`C¹`) and the explicit complex
Jacobian `J(σ)` of the layered-earth Frequency-Domain Electromagnetic (FDEM) forward operator
`fdemVec` on the open positive conductivity orthant `colConePos cfg.n`, building on
`Papers.«arxiv-2107.00384».ForwardModel`.

## Main declarations

* `differentiableAt_surfAdmLayer_of_pos`: open-orthant Fréchet differentiability of
  the upward surface admittance recursion `surfAdmLayer`.
* `differentiableAt_reflFactorGen_of_pos`,
  `continuousOn_fderiv_reflFactorGen_of_pos`: Fréchet differentiability and joint
  continuity of `fderiv` of `reflFactorGen` on `(colConePos n) × [0, ∞)`.
* `fdemJacobian`, `fdemJacobian_def`,
  `fdemJacobian_apply`: explicit `2 m_ρ m_h m_ω × n` complex Jacobian matrix `J(σ)`.
* `differentiableAt_fdemVec_of_pos`, `fderiv_fdemVec_eq_mulVec`,
  `continuousOn_fdemJacobian`, `continuousOn_fderiv_fdemVec`:
  open-orthant Fréchet differentiability, matrix-vector derivative formula, and continuous
  Jacobian for `fdemVec`.

## Source correspondence

* `paper.tex`:
  - Section 4.1 (`\label{gaussnewt}`, `\label{jacobian}`): open-orthant Fréchet differentiability
    and continuous complex Jacobian `J(σ)` of the 1D FDEM forward operator `M(σ)`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2107_00384

/-! ### Open-orthant Fréchet differentiability and continuous Jacobian -/

section DifferentiabilityAndJacobian

private lemma cosh_add_mul_I (α β : ℝ) :
    Complex.cosh ((α : ℂ) + (β : ℂ) * Complex.I) =
      ((Real.cosh α * Real.cos β : ℝ) : ℂ) +
        Complex.I * ((Real.sinh α * Real.sin β : ℝ) : ℂ) := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  push_cast
  ring

private lemma norm_sq_cosh_eq (z : ℂ) :
    ‖Complex.cosh z‖ ^ 2 = Real.sinh z.re ^ 2 + Real.cos z.im ^ 2 := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hz, cosh_add_mul_I]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, sub_zero, zero_add, Complex.add_im, Complex.mul_im,
    one_mul, add_zero]
  have h1 := Real.cosh_sq z.re
  have h2 := Real.sin_sq_add_cos_sq z.im
  nlinarith

private lemma sinh_re_le_norm_cosh (z : ℂ) :
    Real.sinh z.re ≤ ‖Complex.cosh z‖ := by
  have hsq : Real.sinh z.re ^ 2 ≤ ‖Complex.cosh z‖ ^ 2 := by
    rw [norm_sq_cosh_eq]; linarith [sq_nonneg (Real.cos z.im)]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

private lemma cosh_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : Complex.cosh z ≠ 0 := by
  have hle := sinh_re_le_norm_cosh z
  have hsinh : 0 < Real.sinh z.re := Real.sinh_pos_iff.mpr hz
  intro h0
  rw [h0, norm_zero] at hle
  linarith

private lemma hasFDerivAt_div_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℂ} {f' g' : E →L[ℝ] ℂ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hgnz : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) (((g x) ^ 2)⁻¹ • (g x • f' - f x • g')) x := by
  have hinv := (hasDerivAt_inv hgnz).comp_hasFDerivAt x hg
  refine (hf.mul hinv).congr_fderiv ?_
  ext v
  simp only [smul_apply, sub_apply, add_apply, Function.comp_def, smul_eq_mul]
  field_simp [hgnz]; ring

private lemma hasFDerivAt_tanh_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {f' : E →L[ℝ] ℂ} {x : E}
    (hf : HasFDerivAt f f' x) (hcosh : Complex.cosh (f x) ≠ 0) :
    HasFDerivAt (fun y ↦ Complex.tanh (f y)) ((Complex.cosh (f x) ^ 2)⁻¹ • f') x := by
  have hrew : (fun y ↦ Complex.tanh (f y)) = fun y ↦ Complex.sinh (f y) / Complex.cosh (f y) := by
    ext y; rw [Complex.tanh_eq_sinh_div_cosh]
  rw [hrew]
  refine (hasFDerivAt_div_complex ((Complex.hasDerivAt_sinh (f x)).comp_hasFDerivAt x hf)
    ((Complex.hasDerivAt_cosh (f x)).comp_hasFDerivAt x hf) hcosh).congr_fderiv ?_
  ext v
  simp only [smul_apply, sub_apply, Function.comp_def, smul_eq_mul]
  linear_combination ((Complex.cosh (f x) ^ 2)⁻¹ * f' v) * (Complex.cosh_sq_sub_sinh_sq (f x))

private def coordToComplexCLM (n : ℕ) (i : Fin n) : (Fin n → ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

private lemma norm_coordToComplexCLM_le (n : ℕ) (i : Fin n) : ‖coordToComplexCLM n i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  change ‖(v i : ℂ)‖ ≤ 1 * ‖v‖
  rw [Complex.norm_real, Real.norm_eq_abs, one_mul]
  exact norm_le_pi_norm v i

private lemma hasFDerivAt_propConst_coord {n : ℕ} (i : Fin n) {μᵢ ω : ℝ}
    (hμᵢ : 0 < μᵢ) (hω : 0 < ω) {s : Fin n → ℝ} (hs : s ∈ colConePos n) (lam : ℝ) :
    HasFDerivAt (fun s' : Fin n → ℝ ↦ propConst (s' i) μᵢ ω lam)
      (((Complex.I * ((μᵢ * ω : ℝ) : ℂ)) / (2 * propConst (s i) μᵢ ω lam)) •
        coordToComplexCLM n i) s := by
  have hmul_ne : s i * μᵢ * ω ≠ 0 := mul_ne_zero (mul_ne_zero (hs i).ne' hμᵢ.ne') hω.ne'
  let zf : (Fin n → ℝ) → ℂ := fun s' ↦
    ((lam ^ 2 : ℝ) : ℂ) + Complex.I * ((s' i * μᵢ * ω : ℝ) : ℂ)
  have hzf_deriv : HasFDerivAt zf ((Complex.I * ((μᵢ * ω : ℝ) : ℂ)) • coordToComplexCLM n i) s := by
    refine (((hasFDerivAt_const ((lam ^ 2 : ℝ) : ℂ) s).add
      (((Complex.I * ((μᵢ * ω : ℝ) : ℂ)) • coordToComplexCLM n i).hasFDerivAt)).congr_fderiv
        (zero_add _)).congr_of_eventuallyEq (Eventually.of_forall fun s' ↦ ?_)
    simp only [Pi.add_apply, smul_apply, coordToComplexCLM,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply,
      smul_eq_mul, zf]
    push_cast; ring
  have hz_slit : zf s ∈ Complex.slitPlane := propConst_mem_slitPlane (Or.inr hmul_ne)
  have hz_ne : zf s ≠ 0 := Complex.slitPlane_ne_zero hz_slit
  have hpow : HasStrictDerivAt (fun z : ℂ ↦ z ^ (1 / 2 : ℂ))
      ((1 / 2 : ℂ) * zf s ^ ((1 / 2 : ℂ) - 1)) (zf s) :=
    Complex.hasStrictDerivAt_cpow_const hz_slit
  have hcomp := hpow.hasDerivAt.comp_hasFDerivAt s hzf_deriv
  have hu_ne : propConst (s i) μᵢ ω lam ≠ 0 := propConst_ne_zero (Or.inr hmul_ne)
  have hpow_inv : (zf s) ^ ((1 / 2 : ℂ) - 1) = (propConst (s i) μᵢ ω lam)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [propConst_def]
    change (zf s) ^ ((1 / 2 : ℂ) - 1) * (zf s) ^ (1 / 2 : ℂ) = 1
    rw [← Complex.cpow_add _ _ hz_ne]; norm_num
  have hrew : (fun s' : Fin n → ℝ ↦ propConst (s' i) μᵢ ω lam) =
      (fun z : ℂ ↦ z ^ (1 / 2 : ℂ)) ∘ zf := by
    ext s'; rw [Function.comp_apply, propConst_def]
  rw [hrew]
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, hpow_inv]
  field_simp [hu_ne]

private lemma hasFDerivAt_charAdmLayer_coord {n : ℕ} (k : Fin n) (μk ω : ℝ)
    (hμk : 0 < μk) (hω : 0 < ω) {s : Fin n → ℝ} (hs : s ∈ colConePos n) (lam : ℝ) :
    HasFDerivAt (fun s' : Fin n → ℝ ↦ charAdmLayer (s' k) μk ω lam)
      (((2 * propConst (s k) μk ω lam)⁻¹) • coordToComplexCLM n k) s := by
  have hμω_ne : ((μk * ω : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hμk hω).ne'
  have hu_ne : propConst (s k) μk ω lam ≠ 0 :=
    propConst_ne_zero (Or.inr (mul_ne_zero (mul_ne_zero (hs k).ne' hμk.ne') hω.ne'))
  have h0 := (hasFDerivAt_propConst_coord k hμk hω hs lam).const_smul
    (Complex.I * ((μk * ω : ℝ) : ℂ))⁻¹
  refine (h0.congr_of_eventuallyEq (Eventually.of_forall fun s' ↦ ?_)).congr_fderiv ?_
  · dsimp only [Pi.smul_apply, smul_eq_mul]; rw [charAdmLayer_def, div_eq_inv_mul]
  · rw [smul_smul]; congr 1; field_simp [Complex.I_ne_zero, hμω_ne, hu_ne]

private lemma hasFDerivAt_and_continuousOn_surfAdmStep {n : ℕ} (k : Fin n) (dk μk ω : ℝ)
    (hdk : 0 < dk) (hμk : 0 < μk) (hω : 0 < ω)
    {S : Set ((Fin n → ℝ) × ℝ)} (hS : ∀ p ∈ S, p.1 ∈ colConePos n ∧ 0 ≤ p.2)
    {yNext : (Fin n → ℝ) × ℝ → ℂ} {yNext' : (Fin n → ℝ) × ℝ → ((Fin n → ℝ) →L[ℝ] ℂ)}
    (hy_diff : ∀ p ∈ S, HasFDerivAt (fun s' ↦ yNext (s', p.2)) (yNext' p) p.1)
    (hy_cont : ContinuousOn yNext S) (hy'_cont : ContinuousOn yNext' S)
    (hy_pas : ∀ p ∈ S, 0 < (Complex.I * (ω : ℂ) * yNext p).re) :
    (∀ p ∈ S, DifferentiableAt ℝ (fun s' ↦ surfAdmStep dk (s' k) μk ω p.2 (yNext (s', p.2))) p.1) ∧
      ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦
        fderiv ℝ (fun s' ↦ surfAdmStep dk (s' k) μk ω p.2 (yNext (s', p.2))) p.1) S := by
  have hp_cont : Continuous (fun p : (Fin n → ℝ) × ℝ ↦ (p.1 k, p.2)) :=
    ((continuous_apply k).comp continuous_fst).prodMk continuous_snd
  have hu_cont : ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦ propConst (p.1 k) μk ω p.2) S :=
    (continuousOn_propConst μk ω).comp hp_cont.continuousOn
      fun p hp ↦ Or.inr (mul_ne_zero (mul_ne_zero ((hS p hp).1 k).ne' hμk.ne') hω.ne')
  have hu_ne : ∀ p ∈ S, propConst (p.1 k) μk ω p.2 ≠ 0 := fun p hp ↦
    propConst_ne_zero (Or.inr (mul_ne_zero (mul_ne_zero ((hS p hp).1 k).ne' hμk.ne') hω.ne'))
  have hIμω_ne : Complex.I * ((μk * ω : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hμk hω).ne')
  have hcosh_ne : ∀ p ∈ S, Complex.cosh ((dk : ℂ) * propConst (p.1 k) μk ω p.2) ≠ 0 := by
    intro p hp; refine cosh_ne_zero_of_re_pos ?_
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos hdk (propConst_re_pos_and_abs_im_le
      (Or.inr (mul_ne_zero (mul_ne_zero ((hS p hp).1 k).ne' hμk.ne') hω.ne'))).1
  have hden_ne : ∀ p ∈ S,
      charAdmLayer (p.1 k) μk ω p.2 +
        yNext p * Complex.tanh ((dk : ℂ) * propConst (p.1 k) μk ω p.2) ≠ 0 := fun p hp ↦
    (re_I_mul_omega_mul_surfAdmStep_pos hdk hμk hω
      (Or.inr ⟨(hS p hp).2, mul_ne_zero (mul_ne_zero ((hS p hp).1 k).ne' hμk.ne') hω.ne'⟩)
      (hy_pas p hp)).1
  have hn_cont : ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦ charAdmLayer (p.1 k) μk ω p.2) S :=
    hu_cont.div continuousOn_const fun _ _ ↦ hIμω_ne
  have hn'_cont : ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦
      ((2 * propConst (p.1 k) μk ω p.2)⁻¹) • coordToComplexCLM n k) S :=
    ((continuousOn_const.mul hu_cont).inv₀ fun p hp ↦
      mul_ne_zero two_ne_zero (hu_ne p hp)).smul continuousOn_const
  have ht_cont : ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦
      Complex.tanh ((dk : ℂ) * propConst (p.1 k) μk ω p.2)) S := by
    have hrew : (fun p : (Fin n → ℝ) × ℝ ↦ Complex.tanh ((dk : ℂ) * propConst (p.1 k) μk ω p.2)) =
        fun p ↦ Complex.sinh ((dk : ℂ) * propConst (p.1 k) μk ω p.2) /
          Complex.cosh ((dk : ℂ) * propConst (p.1 k) μk ω p.2) := by
      ext p; rw [Complex.tanh_eq_sinh_div_cosh]
    rw [hrew]
    exact (Complex.continuous_sinh.comp_continuousOn (continuousOn_const.mul hu_cont)).div
      (Complex.continuous_cosh.comp_continuousOn (continuousOn_const.mul hu_cont)) hcosh_ne
  have ht'_cont : ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦
      ((Complex.cosh ((dk : ℂ) * propConst (p.1 k) μk ω p.2) ^ 2)⁻¹ •
        ((dk : ℂ) • ((Complex.I * ((μk * ω : ℝ) : ℂ) / (2 * propConst (p.1 k) μk ω p.2)) •
          coordToComplexCLM n k)))) S := by
    refine (((Complex.continuous_cosh.comp_continuousOn
      (continuousOn_const.mul hu_cont)).pow 2).inv₀
        fun p hp ↦ pow_ne_zero 2 (hcosh_ne p hp)).smul ?_
    exact (continuousOn_const (c := (dk : ℂ))).smul
      (((continuousOn_const (c := Complex.I * ((μk * ω : ℝ) : ℂ))).div
        ((continuousOn_const (c := (2 : ℂ))).mul hu_cont)
        fun p hp ↦ mul_ne_zero two_ne_zero (hu_ne p hp)).smul
        (continuousOn_const (c := coordToComplexCLM n k)))
  have hstep_fd : ∀ p ∈ S, HasFDerivAt
      (fun s' ↦ surfAdmStep dk (s' k) μk ω p.2 (yNext (s', p.2)))
      ((charAdmLayer (p.1 k) μk ω p.2) •
          (((charAdmLayer (p.1 k) μk ω p.2 +
              yNext p * Complex.tanh ((dk : ℂ) * propConst (p.1 k) μk ω p.2)) ^ 2)⁻¹ •
            ((charAdmLayer (p.1 k) μk ω p.2 +
                yNext p * Complex.tanh ((dk : ℂ) * propConst (p.1 k) μk ω p.2)) •
              (yNext' p + (charAdmLayer (p.1 k) μk ω p.2 •
                ((Complex.cosh ((dk : ℂ) * propConst (p.1 k) μk ω p.2) ^ 2)⁻¹ •
                  ((dk : ℂ) • ((Complex.I * ((μk * ω : ℝ) : ℂ) /
                    (2 * propConst (p.1 k) μk ω p.2)) • coordToComplexCLM n k))) +
                Complex.tanh ((dk : ℂ) * propConst (p.1 k) μk ω p.2) •
                  (((2 * propConst (p.1 k) μk ω p.2)⁻¹) • coordToComplexCLM n k))) -
              (yNext p + charAdmLayer (p.1 k) μk ω p.2 *
                Complex.tanh ((dk : ℂ) * propConst (p.1 k) μk ω p.2)) •
              (((2 * propConst (p.1 k) μk ω p.2)⁻¹) • coordToComplexCLM n k +
                (yNext p •
                  ((Complex.cosh ((dk : ℂ) * propConst (p.1 k) μk ω p.2) ^ 2)⁻¹ •
                    ((dk : ℂ) • ((Complex.I * ((μk * ω : ℝ) : ℂ) /
                      (2 * propConst (p.1 k) μk ω p.2)) • coordToComplexCLM n k))) +
                  Complex.tanh ((dk : ℂ) * propConst (p.1 k) μk ω p.2) • yNext' p)))) +
          ((yNext p + charAdmLayer (p.1 k) μk ω p.2 *
              Complex.tanh ((dk : ℂ) * propConst (p.1 k) μk ω p.2)) /
            (charAdmLayer (p.1 k) μk ω p.2 +
              yNext p * Complex.tanh ((dk : ℂ) * propConst (p.1 k) μk ω p.2))) •
            (((2 * propConst (p.1 k) μk ω p.2)⁻¹) • coordToComplexCLM n k)) p.1 := by
    intro p hp
    have hn_fd := hasFDerivAt_charAdmLayer_coord k μk ω hμk hω (hS p hp).1 p.2
    have ht_fd := hasFDerivAt_tanh_comp
      ((hasFDerivAt_propConst_coord k hμk hω (hS p hp).1 p.2).const_smul (dk : ℂ)) (hcosh_ne p hp)
    have hq := hasFDerivAt_div_complex ((hy_diff p hp).add (hn_fd.mul ht_fd))
      (hn_fd.add ((hy_diff p hp).mul ht_fd)) (hden_ne p hp)
    refine (hn_fd.mul hq).congr_of_eventuallyEq (Eventually.of_forall fun s' ↦ ?_)
    dsimp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [surfAdmStep_def]
  refine ⟨fun p hp ↦ (hstep_fd p hp).differentiableAt, ?_⟩
  have hnum_cont : ContinuousOn (fun p ↦ yNext p + charAdmLayer (p.1 k) μk ω p.2 *
      Complex.tanh ((dk : ℂ) * propConst (p.1 k) μk ω p.2)) S :=
    hy_cont.add (hn_cont.mul ht_cont)
  have hden_cont : ContinuousOn (fun p ↦ charAdmLayer (p.1 k) μk ω p.2 + yNext p *
      Complex.tanh ((dk : ℂ) * propConst (p.1 k) μk ω p.2)) S :=
    hn_cont.add (hy_cont.mul ht_cont)
  have hnum'_cont : ContinuousOn (fun p ↦ yNext' p + (charAdmLayer (p.1 k) μk ω p.2 •
      ((Complex.cosh ((dk : ℂ) * propConst (p.1 k) μk ω p.2) ^ 2)⁻¹ •
        ((dk : ℂ) • ((Complex.I * ((μk * ω : ℝ) : ℂ) /
          (2 * propConst (p.1 k) μk ω p.2)) • coordToComplexCLM n k))) +
      Complex.tanh ((dk : ℂ) * propConst (p.1 k) μk ω p.2) •
        (((2 * propConst (p.1 k) μk ω p.2)⁻¹) • coordToComplexCLM n k))) S :=
    hy'_cont.add ((hn_cont.smul ht'_cont).add (ht_cont.smul hn'_cont))
  have hden'_cont : ContinuousOn (fun p ↦ ((2 * propConst (p.1 k) μk ω p.2)⁻¹) •
      coordToComplexCLM n k + (yNext p • ((Complex.cosh ((dk : ℂ) *
        propConst (p.1 k) μk ω p.2) ^ 2)⁻¹ • ((dk : ℂ) • ((Complex.I * ((μk * ω : ℝ) : ℂ) /
          (2 * propConst (p.1 k) μk ω p.2)) • coordToComplexCLM n k))) +
      Complex.tanh ((dk : ℂ) * propConst (p.1 k) μk ω p.2) • yNext' p)) S :=
    hn'_cont.add ((hy_cont.smul ht'_cont).add (ht_cont.smul hy'_cont))
  have hF_cont := (hn_cont.smul (((hden_cont.pow 2).inv₀
      fun p hp ↦ pow_ne_zero 2 (hden_ne p hp)).smul
    ((hden_cont.smul hnum'_cont).sub (hnum_cont.smul hden'_cont)))).add
    ((hnum_cont.div hden_cont hden_ne).smul hn'_cont)
  exact hF_cont.congr fun p hp ↦ (hstep_fd p hp).fderiv

private lemma differentiableAt_surfAdmLayer_and_continuousOn_fderiv {n : ℕ}
    (d : Fin (n - 1) → ℝ) (hd : ∀ i, 0 < d i) (μ : Fin n → ℝ) (hμ : ∀ i, 0 < μ i)
    {ω : ℝ} (hω : 0 < ω) (k : Fin n) :
    (∀ s ∈ colConePos n, ∀ lam ≥ 0,
      DifferentiableAt ℝ (fun s' ↦ surfAdmLayer n d s' μ ω lam k) s) ∧
      ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦
        fderiv ℝ (fun s' ↦ surfAdmLayer n d s' μ ω p.2 k) p.1) (colConePos n ×ˢ Ici 0) := by
  let S : Set ((Fin n → ℝ) × ℝ) := colConePos n ×ˢ Ici 0
  have hind : ∀ r : ℕ, ∀ j : Fin n, n - 1 - j.1 = r →
      (∀ s ∈ colConePos n, ∀ lam ≥ 0,
        DifferentiableAt ℝ (fun s' ↦ surfAdmLayer n d s' μ ω lam j) s) ∧
      ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦
        fderiv ℝ (fun s' ↦ surfAdmLayer n d s' μ ω p.2 j) p.1) S := by
    intro r
    induction r with
    | zero =>
      intro j hj
      have hj_last : ¬ j.1 + 1 < n := by omega
      have hfd : ∀ p ∈ S, HasFDerivAt (fun s' ↦ surfAdmLayer n d s' μ ω p.2 j)
          (((2 * propConst (p.1 j) (μ j) ω p.2)⁻¹) • coordToComplexCLM n j) p.1 := by
        intro p hp
        refine (hasFDerivAt_charAdmLayer_coord j (μ j) ω (hμ j) hω hp.1 p.2).congr_of_eventuallyEq
          (Eventually.of_forall fun s' ↦ by
            dsimp only; rw [surfAdmLayer_last d s' μ ω p.2 hj_last])
      refine ⟨fun s hs lam hlam ↦ (hfd (s, lam) ⟨hs, hlam⟩).differentiableAt, ?_⟩
      have hp_cont : Continuous (fun p : (Fin n → ℝ) × ℝ ↦ (p.1 j, p.2)) :=
        ((continuous_apply j).comp continuous_fst).prodMk continuous_snd
      have hu_cont : ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦ propConst (p.1 j) (μ j) ω p.2) S :=
        (continuousOn_propConst (μ j) ω).comp hp_cont.continuousOn
          fun p hp ↦ Or.inr (mul_ne_zero (mul_ne_zero (hp.1 j).ne' (hμ j).ne') hω.ne')
      exact (((continuousOn_const.mul hu_cont).inv₀ fun p hp ↦
        mul_ne_zero two_ne_zero (propConst_ne_zero
          (Or.inr (mul_ne_zero (mul_ne_zero (hp.1 j).ne' (hμ j).ne') hω.ne')))).smul
        continuousOn_const).congr fun p hp ↦ (hfd p hp).fderiv
    | succ r ih =>
      intro j hj
      have hj1 : j.1 + 1 < n := by omega
      obtain ⟨ih_diff, ih_cont⟩ := ih ⟨j.1 + 1, hj1⟩ (by dsimp; omega)
      have hstep := hasFDerivAt_and_continuousOn_surfAdmStep j (d ⟨j.1, by omega⟩) (μ j) ω
        (hd ⟨j.1, by omega⟩) (hμ j) hω (S := S) (fun _ hp ↦ hp)
        (fun p hp ↦ (ih_diff p.1 hp.1 p.2 hp.2).hasFDerivAt)
        ((continuousOn_surfAdmLayer d hd μ hμ hω ⟨j.1 + 1, hj1⟩).mono
          fun (p : (Fin n → ℝ) × ℝ) (hp : p ∈ S) ↦ Or.inr ⟨hp.2, fun i ↦ (hp.1 i).ne'⟩)
        ih_cont
        (fun (p : (Fin n → ℝ) × ℝ) (hp : p ∈ S) ↦
          re_I_mul_omega_mul_surfAdmLayer_pos d hd p.1 μ hμ hω
            (Or.inr ⟨hp.2, fun i ↦ (hp.1 i).ne'⟩) ⟨j.1 + 1, hj1⟩)
      have hrewp : ∀ lam : ℝ, (fun s' ↦ surfAdmLayer n d s' μ ω lam j) =
          fun s' ↦ surfAdmStep (d ⟨j.1, by omega⟩) (s' j) (μ j) ω lam
            (surfAdmLayer n d s' μ ω lam ⟨j.1 + 1, hj1⟩) :=
        fun lam ↦ funext fun s' ↦ surfAdmLayer_step d s' μ ω lam hj1
      refine ⟨fun s hs lam hlam ↦ ?_, hstep.2.congr fun p _ ↦ ?_⟩
      · rw [hrewp lam]; exact hstep.1 (s, lam) ⟨hs, hlam⟩
      · rw [hrewp p.2]
  exact hind (n - 1 - k.1) k rfl

/-- Open-orthant Fréchet differentiability of `σ ↦ surfAdmLayer n d σ μ ω lam k` for `0 ≤ λ`. -/
theorem differentiableAt_surfAdmLayer_of_pos {n : ℕ} (d : Fin (n - 1) → ℝ) (hd : ∀ i, 0 < d i)
    (μ : Fin n → ℝ) (hμ : ∀ i, 0 < μ i) {ω lam : ℝ} (hω : 0 < ω) (hlam : 0 ≤ lam)
    (k : Fin n) {s : Fin n → ℝ} (hs : s ∈ colConePos n) :
    DifferentiableAt ℝ (fun s' ↦ surfAdmLayer n d s' μ ω lam k) s :=
  (differentiableAt_surfAdmLayer_and_continuousOn_fderiv d hd μ hμ hω k).1 s hs lam hlam

private lemma reflFactorGen_differentiable_and_continuousOn_fderiv {n : ℕ} (hn : 0 < n)
    (d : Fin (n - 1) → ℝ) (hd : ∀ i, 0 < d i) {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (μ : Fin n → ℝ) (hμ : ∀ i, 0 < μ i) {ω : ℝ} (hω : 0 < ω) :
    (∀ s ∈ colConePos n, ∀ lam ≥ 0,
      DifferentiableAt ℝ (fun s' ↦ reflFactorGen n hn d μ₀ s' μ ω lam) s) ∧
      ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦
        fderiv ℝ (fun s' ↦ reflFactorGen n hn d μ₀ s' μ ω p.2) p.1) (colConePos n ×ˢ Ici 0) := by
  let S : Set ((Fin n → ℝ) × ℝ) := colConePos n ×ˢ Ici 0
  obtain ⟨hY_diff, hY_cont⟩ :=
    differentiableAt_surfAdmLayer_and_continuousOn_fderiv d hd μ hμ hω ⟨0, hn⟩
  have hD_ne : ∀ p ∈ S,
      charAdmAir μ₀ ω p.2 + surfAdmLayer n d p.1 μ ω p.2 ⟨0, hn⟩ ≠ 0 := fun p hp ↦
    denom_reflFactorGen_ne_zero hn d hd hμ₀ p.1 μ hμ hω (Or.inr ⟨hp.2, fun i ↦ (hp.1 i).ne'⟩)
  have hfd : ∀ p ∈ S, HasFDerivAt (fun s' ↦ reflFactorGen n hn d μ₀ s' μ ω p.2)
      ((-(2 * charAdmAir μ₀ ω p.2) /
          (charAdmAir μ₀ ω p.2 + surfAdmLayer n d p.1 μ ω p.2 ⟨0, hn⟩) ^ 2) •
        fderiv ℝ (fun s' ↦ surfAdmLayer n d s' μ ω p.2 ⟨0, hn⟩) p.1) p.1 := by
    intro p hp
    have hY_fd := (hY_diff p.1 hp.1 p.2 hp.2).hasFDerivAt
    have hN0_fd : HasFDerivAt (fun _ : Fin n → ℝ ↦ charAdmAir μ₀ ω p.2)
        (0 : (Fin n → ℝ) →L[ℝ] ℂ) p.1 :=
      hasFDerivAt_const (charAdmAir μ₀ ω p.2) p.1
    have hq := hasFDerivAt_div_complex (hN0_fd.sub hY_fd) (hN0_fd.add hY_fd) (hD_ne p hp)
    refine (hq.congr_of_eventuallyEq (Eventually.of_forall fun s' ↦ by
      simp only [Pi.sub_apply, Pi.add_apply]; rw [reflFactorGen_def])).congr_fderiv ?_
    ext v; simp only [smul_apply, sub_apply, Pi.sub_apply, Pi.add_apply, zero_sub,
      zero_add, neg_apply, smul_eq_mul]
    field_simp [hD_ne p hp]; ring
  refine ⟨fun s hs lam hlam ↦ (hfd (s, lam) ⟨hs, hlam⟩).differentiableAt, ?_⟩
  have hY_cont0 : ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦
      surfAdmLayer n d p.1 μ ω p.2 ⟨0, hn⟩) S :=
    (continuousOn_surfAdmLayer d hd μ hμ hω ⟨0, hn⟩).mono fun (p : (Fin n → ℝ) × ℝ) (hp : p ∈ S) ↦
      Or.inr ⟨hp.2, fun i ↦ (hp.1 i).ne'⟩
  have hN0_cont : ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦ charAdmAir μ₀ ω p.2) S := by
    have hrew : (fun p : (Fin n → ℝ) × ℝ ↦ charAdmAir μ₀ ω p.2) =
        fun p ↦ (p.2 : ℂ) / (Complex.I * ((μ₀ * ω : ℝ) : ℂ)) := by
      ext p; rw [charAdmAir_def]
    rw [hrew]
    exact (Complex.continuous_ofReal.comp continuous_snd).continuousOn.div continuousOn_const
      fun _ _ ↦ mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hμ₀ hω).ne')
  have hF_cont := ((((continuousOn_const (c := (2 : ℂ))).mul hN0_cont).neg).div
    ((hN0_cont.add hY_cont0).pow 2) fun p hp ↦ pow_ne_zero 2 (hD_ne p hp)).smul hY_cont
  exact hF_cont.congr fun p hp ↦ (hfd p hp).fderiv

/-- Open-orthant Fréchet differentiability of `σ ↦ reflFactorGen n hn d μ₀ σ μ ω lam`
for `0 ≤ λ`. -/
theorem differentiableAt_reflFactorGen_of_pos {n : ℕ} (hn : 0 < n) (d : Fin (n - 1) → ℝ)
    (hd : ∀ i, 0 < d i) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (μ : Fin n → ℝ) (hμ : ∀ i, 0 < μ i)
    {ω lam : ℝ} (hω : 0 < ω) (hlam : 0 ≤ lam) {s : Fin n → ℝ} (hs : s ∈ colConePos n) :
    DifferentiableAt ℝ (fun s' ↦ reflFactorGen n hn d μ₀ s' μ ω lam) s :=
  (reflFactorGen_differentiable_and_continuousOn_fderiv hn d hd hμ₀ μ hμ hω).1 s hs lam hlam

/-- Joint continuity on `(colConePos n) × [0, ∞)` of the Fréchet derivative of `reflFactorGen`. -/
theorem continuousOn_fderiv_reflFactorGen_of_pos {n : ℕ} (hn : 0 < n) (d : Fin (n - 1) → ℝ)
    (hd : ∀ i, 0 < d i) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (μ : Fin n → ℝ) (hμ : ∀ i, 0 < μ i)
    {ω : ℝ} (hω : 0 < ω) :
    ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦
      fderiv ℝ (fun s' ↦ reflFactorGen n hn d μ₀ s' μ ω p.2) p.1) (colConePos n ×ˢ Ici 0) :=
  (reflFactorGen_differentiable_and_continuousOn_fderiv hn d hd hμ₀ μ hμ hω).2

private lemma tanh_exp_tail_bounds {z : ℂ} {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 8)
    (hz : Real.exp (-2 * z.re) ≤ δ) :
    Complex.cosh z ≠ 0 ∧ ‖1 - Complex.tanh z‖ ≤ 4 * δ ∧ ‖Complex.tanh z‖ ≤ 2 ∧
      ‖(Complex.cosh z ^ 2)⁻¹‖ ≤ 2 := by
  let e : ℂ := Complex.exp (-2 * z)
  have he_norm : ‖e‖ ≤ δ := by
    dsimp [e]; rw [Complex.norm_exp, show (-2 * z).re = -2 * z.re by simp]; exact hz
  have h1e_lb : 1 / 2 ≤ ‖1 + e‖ := by
    have htri : (1 : ℝ) ≤ ‖1 + e‖ + ‖e‖ := by
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
        _ = ‖(1 + e) - e‖ := by ring_nf
        _ ≤ ‖1 + e‖ + ‖e‖ := norm_sub_le _ _
    linarith
  have h1e_ne : 1 + e ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at h1e_lb; linarith
  have hexp_ne : Complex.exp z ≠ 0 := Complex.exp_ne_zero z
  have hneg : Complex.exp (-z) = Complex.exp z * e := by
    dsimp [e]; rw [← Complex.exp_add]; congr 1; ring
  have hcosh_eq : Complex.cosh z = Complex.exp z * (1 + e) / 2 := by rw [Complex.cosh, hneg]; ring
  have hsinh_eq : Complex.sinh z = Complex.exp z * (1 - e) / 2 := by rw [Complex.sinh, hneg]; ring
  have hcosh_ne : Complex.cosh z ≠ 0 := by
    rw [hcosh_eq]; exact div_ne_zero (mul_ne_zero hexp_ne h1e_ne) two_ne_zero
  have htanh_diff : 1 - Complex.tanh z = 2 * e / (1 + e) := by
    rw [Complex.tanh_eq_sinh_div_cosh, hsinh_eq, hcosh_eq]
    field_simp [hexp_ne, h1e_ne]; ring
  have htanh_diff_le : ‖1 - Complex.tanh z‖ ≤ 4 * δ := by
    rw [htanh_diff, norm_div, norm_mul, Complex.norm_ofNat]
    calc 2 * ‖e‖ / ‖1 + e‖ ≤ (2 * δ) / (1 / 2) :=
          div_le_div₀ (by positivity) (by linarith) (by norm_num) h1e_lb
      _ = 4 * δ := by ring
  have htanh_le : ‖Complex.tanh z‖ ≤ 2 := by
    calc ‖Complex.tanh z‖ = ‖(1 : ℂ) - (1 - Complex.tanh z)‖ := by ring_nf
      _ ≤ ‖(1 : ℂ)‖ + ‖1 - Complex.tanh z‖ := norm_sub_le _ _
      _ ≤ 1 + 4 * δ := by simp only [norm_one]; linarith
      _ ≤ 2 := by linarith
  have hcosh_inv : (Complex.cosh z ^ 2)⁻¹ = 4 * e / (1 + e) ^ 2 := by
    have he_inv : (Complex.exp z ^ 2)⁻¹ = e := by
      dsimp [e]; rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; push_cast; ring
    calc (Complex.cosh z ^ 2)⁻¹ = (Complex.exp z ^ 2 * (1 + e) ^ 2 / 4)⁻¹ := by
          rw [hcosh_eq]; ring_nf
      _ = 4 * (Complex.exp z ^ 2)⁻¹ / (1 + e) ^ 2 := by field_simp [hexp_ne, h1e_ne]
      _ = 4 * e / (1 + e) ^ 2 := by rw [he_inv]
  have hcosh_inv_le : ‖(Complex.cosh z ^ 2)⁻¹‖ ≤ 2 := by
    rw [hcosh_inv, norm_div, norm_mul, norm_pow, Complex.norm_ofNat]
    have h1e_sq : 1 / 4 ≤ ‖1 + e‖ ^ 2 := by nlinarith [norm_nonneg (1 + e)]
    calc 4 * ‖e‖ / ‖1 + e‖ ^ 2 ≤ (4 * (1 / 8)) / (1 / 4) :=
          div_le_div₀ (by positivity) (by linarith) (by norm_num) h1e_sq
      _ = 2 := by norm_num
  exact ⟨hcosh_ne, htanh_diff_le, htanh_le, hcosh_inv_le⟩

private lemma charAdmLayer_box_bounds {n : ℕ} (i : Fin n) {μ₀ ω a_min b_max : ℝ}
    (hμ₀ : 0 < μ₀) (hω : 0 < ω) (ha : 0 < a_min) (hab : a_min ≤ b_max)
    {s : Fin n → ℝ} (hs : s ∈ Set.univ.pi fun _ : Fin n ↦ Icc a_min b_max)
    {lam : ℝ} (hlam : 1 ≤ lam) :
    ‖charAdmLayer (s i) μ₀ ω lam‖ ≤ ((1 + b_max * μ₀ * ω) / (μ₀ * ω)) * lam ∧
      ‖fderiv ℝ (fun s' ↦ charAdmLayer (s' i) μ₀ ω lam) s‖ ≤ 1 := by
  have hK_sub : ∀ x ∈ Set.univ.pi (fun _ : Fin n ↦ Icc a_min b_max), x ∈ colConePos n :=
    fun x hx k ↦ lt_of_lt_of_le ha (hx k trivial).1
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hs_le : s i ≤ b_max := (hs i trivial).2
  have hs_nn : 0 ≤ s i := (lt_of_lt_of_le ha (hs i trivial).1).le
  have hb_nn : 0 ≤ b_max := ha.le.trans hab
  have hu_sq : ‖propConst (s i) μ₀ ω lam‖ ^ 2 ≤ ((1 + b_max * μ₀ * ω) * lam) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ← norm_pow, propConst_sq]
    have hbm : 0 ≤ b_max * μ₀ * ω := by positivity
    calc ‖((lam ^ 2 : ℝ) : ℂ) + Complex.I * ((s i * μ₀ * ω : ℝ) : ℂ)‖
        ≤ ‖((lam ^ 2 : ℝ) : ℂ)‖ + ‖Complex.I * ((s i * μ₀ * ω : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = lam ^ 2 + s i * μ₀ * ω := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hlam_pos),
            norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by positivity)]
      _ ≤ lam ^ 2 + b_max * μ₀ * ω := by gcongr
      _ ≤ lam ^ 2 + b_max * μ₀ * ω * lam ^ 2 := by
          have : 1 ≤ lam ^ 2 := by nlinarith
          nlinarith [mul_nonneg hμ₀.le hω.le]
      _ = (1 + b_max * μ₀ * ω) * lam ^ 2 := by ring
      _ ≤ (1 + b_max * μ₀ * ω) ^ 2 * lam ^ 2 := by
          have hsq2 : 1 + b_max * μ₀ * ω ≤ (1 + b_max * μ₀ * ω) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right hsq2 (sq_nonneg lam)
      _ = ((1 + b_max * μ₀ * ω) * lam) ^ 2 := by ring
  have hu_le : ‖propConst (s i) μ₀ ω lam‖ ≤ (1 + b_max * μ₀ * ω) * lam :=
    le_of_sq_le_sq hu_sq (by positivity)
  have hN_norm : ‖charAdmLayer (s i) μ₀ ω lam‖ ≤ ((1 + b_max * μ₀ * ω) / (μ₀ * ω)) * lam := by
    rw [charAdmLayer_def, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (mul_pos hμ₀ hω)]
    calc ‖propConst (s i) μ₀ ω lam‖ / (μ₀ * ω)
        ≤ ((1 + b_max * μ₀ * ω) * lam) / (μ₀ * ω) :=
          div_le_div_of_nonneg_right hu_le (mul_pos hμ₀ hω).le
      _ = ((1 + b_max * μ₀ * ω) / (μ₀ * ω)) * lam := by ring
  have hN_fd := hasFDerivAt_charAdmLayer_coord i μ₀ ω hμ₀ hω (hK_sub s hs) lam
  have hN_fd_le : ‖fderiv ℝ (fun s' ↦ charAdmLayer (s' i) μ₀ ω lam) s‖ ≤ 1 := by
    rw [hN_fd.fderiv, norm_smul, norm_inv, norm_mul, Complex.norm_ofNat]
    have hu_lb : lam ≤ ‖propConst (s i) μ₀ ω lam‖ := by
      simpa [abs_of_pos hlam_pos] using abs_le_norm_propConst (s i) μ₀ ω lam
    have hinv : (2 * ‖propConst (s i) μ₀ ω lam‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact (mul_le_mul_of_nonneg_right hinv (norm_nonneg _)).trans
      (by rw [one_mul]; exact norm_coordToComplexCLM_le n i)
  exact ⟨hN_norm, hN_fd_le⟩

private lemma surfAdmLayer_tail_den_lb {n : ℕ}
    (d : Fin (n - 1) → ℝ) (hd : ∀ i, 0 < d i) {μ₀ ω : ℝ}
    (hμ₀ : 0 < μ₀) (hω : 0 < ω) (k : Fin n) (hk1 : k.1 + 1 < n) {C₁ L₀ lam : ℝ}
    (hC₁ : 0 ≤ C₁) (hlam_ge1 : 1 ≤ lam) (hL₀_le : L₀ ≤ lam) {s : Fin n → ℝ}
    (hY1_norm : ‖surfAdmLayer n d s (fun _ ↦ μ₀) ω lam ⟨k.1 + 1, hk1⟩‖ ≤ C₁ * lam)
    (hL₀_exp : Real.exp (-2 * d ⟨k.1, by omega⟩ * L₀) ≤
      min (1 / 8) (1 / (8 * (μ₀ * ω * C₁ + 1)))) :
    let dk := d ⟨k.1, by omega⟩
    let tk : ℂ := Complex.tanh ((dk : ℂ) * propConst (s k) μ₀ ω lam)
    let nk : ℂ := charAdmLayer (s k) μ₀ ω lam
    let y1 : ℂ := surfAdmLayer n d s (fun _ ↦ μ₀) ω lam ⟨k.1 + 1, hk1⟩
    Complex.cosh ((dk : ℂ) * propConst (s k) μ₀ ω lam) ≠ 0 ∧
      ‖tk‖ ≤ 2 ∧
      ‖(Complex.cosh ((dk : ℂ) * propConst (s k) μ₀ ω lam) ^ 2)⁻¹‖ ≤ 2 ∧
      (1 / (2 * μ₀ * ω)) * lam ≤ ‖nk + y1 * tk‖ ∧
      nk + y1 * tk ≠ 0 := by
  intro dk tk nk y1
  let δ : ℝ := min (1 / 8) (1 / (8 * (μ₀ * ω * C₁ + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ ≤ 1 / 8 := min_le_left _ _
  have hdk : 0 < dk := hd ⟨k.1, by omega⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam_ge1
  have hz_exp : Real.exp (-2 * ((dk : ℂ) * propConst (s k) μ₀ ω lam).re) ≤ δ := by
    rw [show ((dk : ℂ) * propConst (s k) μ₀ ω lam).re =
        dk * (propConst (s k) μ₀ ω lam).re by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]]
    have hu_re : L₀ ≤ (propConst (s k) μ₀ ω lam).re :=
      hL₀_le.trans ((le_abs_self lam).trans (abs_le_propConst_re _ _ _ _))
    calc Real.exp (-2 * (dk * (propConst (s k) μ₀ ω lam).re))
        ≤ Real.exp (-2 * dk * L₀) := Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ δ := hL₀_exp
  obtain ⟨hcosh_ne, ht_diff_le, ht_norm_le, hcosh_inv_le⟩ :=
    tanh_exp_tail_bounds hδ_pos hδ_le hz_exp
  have hden_re : lam / (2 * μ₀) ≤ (Complex.I * (ω : ℂ) * (nk + y1 * tk)).re := by
    have hN_re : lam / μ₀ ≤ (Complex.I * (ω : ℂ) * nk).re := by
      have h1 : Complex.I * (ω : ℂ) * nk = propConst (s k) μ₀ ω lam / (μ₀ : ℂ) := by
        dsimp [nk]; rw [charAdmLayer_def]
        have hμ₀_ne : (μ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ₀.ne'
        have hω_ne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
        push_cast; field_simp [Complex.I_ne_zero, hμ₀_ne, hω_ne]
      rw [h1, Complex.div_ofReal_re]
      exact div_le_div_of_nonneg_right
        ((le_abs_self lam).trans (abs_le_propConst_re _ _ _ _)) hμ₀.le
    have hy_pas : 0 < (Complex.I * (ω : ℂ) * y1).re :=
      re_I_mul_omega_mul_surfAdmLayer_pos d hd s (fun _ ↦ μ₀) (fun _ ↦ hμ₀) hω
        (Or.inl hlam_pos) ⟨k.1 + 1, hk1⟩
    have herr_le : ‖Complex.I * (ω : ℂ) * y1 * (tk - 1)‖ ≤ lam / (2 * μ₀) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hω]
      have h1 : ‖1 - tk‖ ≤ 4 * (1 / (8 * (μ₀ * ω * C₁ + 1))) :=
        ht_diff_le.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
      rw [norm_sub_rev] at h1
      have hfrac : 4 * (1 / (8 * (μ₀ * ω * C₁ + 1))) = 1 / (2 * (μ₀ * ω * C₁ + 1)) := by
        have hden_pos : 0 < μ₀ * ω * C₁ + 1 := by positivity
        field_simp [hden_pos.ne']; ring
      calc ω * ‖y1‖ * ‖tk - 1‖
          ≤ ω * (C₁ * lam) * (1 / (2 * (μ₀ * ω * C₁ + 1))) := by
            gcongr; exact h1.trans_eq hfrac
        _ = (ω * C₁ / (2 * (μ₀ * ω * C₁ + 1))) * lam := by ring
        _ ≤ (1 / (2 * μ₀)) * lam := by
            refine mul_le_mul_of_nonneg_right ?_ hlam_pos.le
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
        _ = lam / (2 * μ₀) := by ring
    have hre_id : (Complex.I * (ω : ℂ) * (nk + y1 * tk)).re =
        (Complex.I * (ω : ℂ) * nk).re + (Complex.I * (ω : ℂ) * y1).re +
          (Complex.I * (ω : ℂ) * y1 * (tk - 1)).re := by
      have : Complex.I * (ω : ℂ) * (nk + y1 * tk) =
          Complex.I * (ω : ℂ) * nk + Complex.I * (ω : ℂ) * y1 +
            Complex.I * (ω : ℂ) * y1 * (tk - 1) := by ring
      rw [this, Complex.add_re, Complex.add_re]
    have herr_re : -(lam / (2 * μ₀)) ≤ (Complex.I * (ω : ℂ) * y1 * (tk - 1)).re :=
      neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans herr_le)
    have hhalf : lam / (2 * μ₀) = lam / μ₀ - lam / (2 * μ₀) := by ring
    rw [hre_id]; linarith
  have hden_lb : (1 / (2 * μ₀ * ω)) * lam ≤ ‖nk + y1 * tk‖ := by
    have h1 : lam / (2 * μ₀) ≤ ω * ‖nk + y1 * tk‖ := by
      calc lam / (2 * μ₀) ≤ (Complex.I * (ω : ℂ) * (nk + y1 * tk)).re := hden_re
        _ ≤ ‖Complex.I * (ω : ℂ) * (nk + y1 * tk)‖ := Complex.re_le_norm _
        _ = ω * ‖nk + y1 * tk‖ := by
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos hω]
    calc (1 / (2 * μ₀ * ω)) * lam = (lam / (2 * μ₀)) / ω := by ring
      _ ≤ (ω * ‖nk + y1 * tk‖) / ω := div_le_div_of_nonneg_right h1 hω.le
      _ = ‖nk + y1 * tk‖ := by field_simp [hω.ne']
  have hc_pos : 0 < 1 / (2 * μ₀ * ω) := by positivity
  have hden_ne : nk + y1 * tk ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hden_lb; nlinarith [mul_pos hc_pos hlam_pos]
  exact ⟨hcosh_ne, ht_norm_le, hcosh_inv_le, hden_lb, hden_ne⟩

private lemma surfAdmLayer_tail_tk_fderiv {n : ℕ}
    {dk μ₀ ω lam : ℝ} (hdk : 0 < dk) (hμ₀ : 0 < μ₀) (hω : 0 < ω)
    (k : Fin n) {s : Fin n → ℝ} (hs : s ∈ colConePos n) (hlam_ge1 : 1 ≤ lam)
    (hcosh_ne : Complex.cosh ((dk : ℂ) * propConst (s k) μ₀ ω lam) ≠ 0)
    (hcosh_inv_le : ‖(Complex.cosh ((dk : ℂ) * propConst (s k) μ₀ ω lam) ^ 2)⁻¹‖ ≤ 2) :
    let tk : (Fin n → ℝ) → ℂ := fun s' ↦
      Complex.tanh ((dk : ℂ) * propConst (s' k) μ₀ ω lam)
    HasFDerivAt tk
        ((Complex.cosh ((dk : ℂ) * propConst (s k) μ₀ ω lam) ^ 2)⁻¹ •
          ((dk : ℂ) • ((Complex.I * ((μ₀ * ω : ℝ) : ℂ) / (2 * propConst (s k) μ₀ ω lam)) •
            coordToComplexCLM n k))) s ∧
      ‖fderiv ℝ tk s‖ ≤ dk * μ₀ * ω := by
  intro tk
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam_ge1
  have ht_fd : HasFDerivAt tk
      ((Complex.cosh ((dk : ℂ) * propConst (s k) μ₀ ω lam) ^ 2)⁻¹ •
        ((dk : ℂ) • ((Complex.I * ((μ₀ * ω : ℝ) : ℂ) / (2 * propConst (s k) μ₀ ω lam)) •
          coordToComplexCLM n k))) s :=
    (hasFDerivAt_tanh_comp
      ((hasFDerivAt_propConst_coord k hμ₀ hω hs lam).const_smul (dk : ℂ))
      hcosh_ne).congr_of_eventuallyEq (Eventually.of_forall fun s' ↦ by dsimp [tk])
  have ht_fd_le : ‖fderiv ℝ tk s‖ ≤ dk * μ₀ * ω := by
    rw [ht_fd.fderiv, norm_smul, norm_smul, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hdk]
    have hu_lb : lam ≤ ‖propConst (s k) μ₀ ω lam‖ := by
      simpa [abs_of_pos hlam_pos] using abs_le_norm_propConst (s k) μ₀ ω lam
    have hq_le : ‖Complex.I * ((μ₀ * ω : ℝ) : ℂ) / (2 * propConst (s k) μ₀ ω lam)‖ ≤
        μ₀ * ω / 2 := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hμ₀ hω)]
      calc μ₀ * ω / (2 * ‖propConst (s k) μ₀ ω lam‖)
          ≤ μ₀ * ω / (2 * lam) := div_le_div_of_nonneg_left (by positivity) (by positivity)
            (by linarith)
        _ ≤ μ₀ * ω / 2 := div_le_div_of_nonneg_left (by positivity) two_pos (by linarith)
    have hc := norm_coordToComplexCLM_le n k
    calc ‖(Complex.cosh _ ^ 2)⁻¹‖ *
          (dk * (‖Complex.I * ((μ₀ * ω : ℝ) : ℂ) / (2 * propConst (s k) μ₀ ω lam)‖ *
            ‖coordToComplexCLM n k‖))
        ≤ 2 * (dk * ((μ₀ * ω / 2) * 1)) := by gcongr
      _ = dk * μ₀ * ω := by ring
  exact ⟨ht_fd, ht_fd_le⟩

private lemma surfAdmLayer_tail_step {n : ℕ}
    (d : Fin (n - 1) → ℝ) (hd : ∀ i, 0 < d i) {μ₀ ω a_min b_max : ℝ}
    (hμ₀ : 0 < μ₀) (hω : 0 < ω) (ha : 0 < a_min) (hab : a_min ≤ b_max) (k : Fin n)
    (hk1 : k.1 + 1 < n)
    (ih : ∃ L₁ C₁ C₁' : ℝ, 1 ≤ L₁ ∧ 0 ≤ C₁ ∧ 0 ≤ C₁' ∧
      ∀ s ∈ Set.univ.pi (fun _ : Fin n ↦ Icc a_min b_max), ∀ lam ≥ L₁,
        ‖surfAdmLayer n d s (fun _ ↦ μ₀) ω lam ⟨k.1 + 1, hk1⟩‖ ≤ C₁ * lam ∧
        ‖fderiv ℝ (fun s' ↦ surfAdmLayer n d s' (fun _ ↦ μ₀) ω lam ⟨k.1 + 1, hk1⟩) s‖ ≤
          C₁' * lam) :
    let K : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Icc a_min b_max
    ∃ L₀ C C' : ℝ, 1 ≤ L₀ ∧ 0 ≤ C ∧ 0 ≤ C' ∧ ∀ s ∈ K, ∀ lam ≥ L₀,
      ‖surfAdmLayer n d s (fun _ ↦ μ₀) ω lam k‖ ≤ C * lam ∧
      ‖fderiv ℝ (fun s' ↦ surfAdmLayer n d s' (fun _ ↦ μ₀) ω lam k) s‖ ≤ C' * lam := by
  intro K
  have hK_sub : K ⊆ colConePos n := fun s hs i ↦ lt_of_lt_of_le ha (hs i trivial).1
  let Ku : ℝ := (1 + b_max * μ₀ * ω) / (μ₀ * ω)
  have hKu_pos : 0 < Ku := by have : 0 ≤ b_max := ha.le.trans hab; positivity
  obtain ⟨L₁, C₁, C₁', hL₁, hC₁, hC₁', ih_bound⟩ := ih
  let dk := d ⟨k.1, by omega⟩
  have hdk : 0 < dk := hd ⟨k.1, by omega⟩
  let δ : ℝ := min (1 / 8) (1 / (8 * (μ₀ * ω * C₁ + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have ht_exp : ∀ᶠ L : ℝ in atTop, Real.exp (-2 * dk * L) ≤ δ :=
    (Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg
      (by linarith : -2 * dk < 0)).mpr tendsto_id)).eventually (Iic_mem_nhds hδ_pos)
  obtain ⟨L₀, hL₀_ge, hL₀_exp⟩ := (Eventually.and (Ici_mem_atTop L₁) ht_exp).exists
  have hL₀_ge1 : 1 ≤ L₀ := hL₁.trans hL₀_ge
  let Ct : ℝ := dk * μ₀ * ω
  let c_den : ℝ := 1 / (2 * μ₀ * ω)
  let C_num : ℝ := Ku * (C₁ + 2 * Ku)
  let C_j : ℝ := C_num / c_den
  let B_num' : ℝ := Ku * (C₁' + Ku * Ct + 2) + C₁ + 2 * Ku
  let B_den' : ℝ := 1 + C₁ * Ct + 2 * C₁'
  let C_tot' : ℝ := ((Ku + 2 * C₁) * B_num' + C_num * B_den') / c_den ^ 2
  have hC_num_nn : 0 ≤ C_num := by positivity
  have hc_den_pos : 0 < c_den := by positivity
  refine ⟨L₀, C_j, C_tot', hL₀_ge1, by positivity, by positivity, fun s hs lam hlam ↦ ?_⟩
  have hlam_ge1 : 1 ≤ lam := hL₀_ge1.trans hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam_ge1
  have hN := charAdmLayer_box_bounds k hμ₀ hω ha hab hs hlam_ge1
  have hNk_ub : ‖charAdmLayer (s k) μ₀ ω lam‖ ≤ Ku * lam := hN.1
  have hY1 := ih_bound s hs lam (hL₀_ge.trans hlam)
  let y1 : (Fin n → ℝ) → ℂ := fun s' ↦ surfAdmLayer n d s' (fun _ ↦ μ₀) ω lam ⟨k.1 + 1, hk1⟩
  let nk : (Fin n → ℝ) → ℂ := fun s' ↦ charAdmLayer (s' k) μ₀ ω lam
  let tk : (Fin n → ℝ) → ℂ := fun s' ↦ Complex.tanh ((dk : ℂ) * propConst (s' k) μ₀ ω lam)
  obtain ⟨hcosh_ne, ht_norm_le, hcosh_inv_le, hden_lb, hden_ne⟩ :=
    surfAdmLayer_tail_den_lb d hd hμ₀ hω k hk1 hC₁ hlam_ge1 hlam hY1.1 hL₀_exp
  obtain ⟨ht_fd, ht_fd_le⟩ :=
    surfAdmLayer_tail_tk_fderiv hdk hμ₀ hω k (hK_sub hs) hlam_ge1 hcosh_ne hcosh_inv_le
  have hN_fd := hasFDerivAt_charAdmLayer_coord k μ₀ ω hμ₀ hω (hK_sub hs) lam
  have hY1_diff : DifferentiableAt ℝ y1 s :=
    differentiableAt_surfAdmLayer_of_pos d hd (fun _ ↦ μ₀) (fun _ ↦ hμ₀) hω hlam_pos.le
      ⟨k.1 + 1, hk1⟩ (hK_sub hs)
  let num : (Fin n → ℝ) → ℂ := fun s' ↦ nk s' * (y1 s' + nk s' * tk s')
  let den : (Fin n → ℝ) → ℂ := fun s' ↦ nk s' + y1 s' * tk s'
  have hnum_fd : HasFDerivAt num
      (nk s • (fderiv ℝ y1 s + (nk s • fderiv ℝ tk s + tk s • fderiv ℝ nk s)) +
        (y1 s + nk s * tk s) • fderiv ℝ nk s) s := by
    dsimp [nk, tk]; rw [hN_fd.fderiv, ht_fd.fderiv]
    exact (hN_fd.mul (hY1_diff.hasFDerivAt.add (hN_fd.mul ht_fd))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hden_fd : HasFDerivAt den
      (fderiv ℝ nk s + (y1 s • fderiv ℝ tk s + tk s • fderiv ℝ y1 s)) s := by
    dsimp [nk, tk]; rw [hN_fd.fderiv, ht_fd.fderiv]
    exact (hN_fd.add (hY1_diff.hasFDerivAt.mul ht_fd)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hq_fd : HasFDerivAt (fun s' ↦ num s' / den s')
      ((den s ^ 2)⁻¹ • (den s • fderiv ℝ num s - num s • fderiv ℝ den s)) s := by
    rw [hnum_fd.fderiv, hden_fd.fderiv]; exact hasFDerivAt_div_complex hnum_fd hden_fd hden_ne
  have hy_eq : ∀ s' : Fin n → ℝ, surfAdmLayer n d s' (fun _ ↦ μ₀) ω lam k = num s' / den s' :=
    fun s' ↦ by
      dsimp [num, den, nk, y1, tk]
      rw [surfAdmLayer_step d s' (fun _ ↦ μ₀) ω lam hk1, surfAdmStep_def]; dsimp only; ring
  have hnum_ub : ‖num s‖ ≤ C_num * lam ^ 2 := by
    dsimp [num]
    calc ‖nk s * (y1 s + nk s * tk s)‖
        ≤ ‖nk s‖ * (‖y1 s‖ + ‖nk s‖ * ‖tk s‖) := by grw [norm_mul, norm_add_le, norm_mul]
      _ ≤ (Ku * lam) * (C₁ * lam + (Ku * lam) * 2) := by
          dsimp [nk, y1, tk]; gcongr; exact hY1.1
      _ = C_num * lam ^ 2 := by dsimp [C_num]; ring
  have hden_ub : ‖den s‖ ≤ (Ku + 2 * C₁) * lam := by
    dsimp [den]
    calc ‖nk s + y1 s * tk s‖ ≤ ‖nk s‖ + ‖y1 s‖ * ‖tk s‖ := by grw [norm_add_le, norm_mul]
      _ ≤ Ku * lam + (C₁ * lam) * 2 := by dsimp [nk, y1, tk]; gcongr; exact hY1.1
      _ = (Ku + 2 * C₁) * lam := by ring
  have hnum'_ub : ‖fderiv ℝ num s‖ ≤ B_num' * lam ^ 2 := by
    rw [hnum_fd.fderiv]
    have h1 : ‖fderiv ℝ nk s‖ ≤ 1 * lam := by dsimp [nk]; exact hN.2.trans (by linarith)
    calc ‖nk s • (fderiv ℝ y1 s + (nk s • fderiv ℝ tk s + tk s • fderiv ℝ nk s)) +
            (y1 s + nk s * tk s) • fderiv ℝ nk s‖
        ≤ ‖nk s‖ * (‖fderiv ℝ y1 s‖ + (‖nk s‖ * ‖fderiv ℝ tk s‖ + ‖tk s‖ * ‖fderiv ℝ nk s‖)) +
            (‖y1 s‖ + ‖nk s‖ * ‖tk s‖) * ‖fderiv ℝ nk s‖ := by
          grw [norm_add_le, norm_smul, norm_smul, norm_add_le, norm_add_le, norm_smul,
            norm_smul, norm_add_le, norm_mul]
      _ ≤ (Ku * lam) * (C₁' * lam + ((Ku * lam) * Ct + 2 * (1 * lam))) +
            (C₁ * lam + (Ku * lam) * 2) * (1 * lam) := by
          dsimp [nk, y1, tk]
          gcongr
          · exact hY1.2
          · exact hY1.1
      _ = B_num' * lam ^ 2 := by dsimp [B_num']; ring
  have hden'_ub : ‖fderiv ℝ den s‖ ≤ B_den' * lam := by
    rw [hden_fd.fderiv]
    have h1 : ‖fderiv ℝ nk s‖ ≤ 1 * lam := by dsimp [nk]; exact hN.2.trans (by linarith)
    calc ‖fderiv ℝ nk s + (y1 s • fderiv ℝ tk s + tk s • fderiv ℝ y1 s)‖
        ≤ ‖fderiv ℝ nk s‖ + (‖y1 s‖ * ‖fderiv ℝ tk s‖ + ‖tk s‖ * ‖fderiv ℝ y1 s‖) := by
          grw [norm_add_le, norm_add_le, norm_smul, norm_smul]
      _ ≤ 1 * lam + ((C₁ * lam) * Ct + 2 * (C₁' * lam)) := by
          dsimp [y1, tk]
          gcongr
          · exact hY1.1
          · exact hY1.2
      _ = B_den' * lam := by dsimp [B_den']; ring
  refine ⟨?_, ?_⟩
  · rw [hy_eq s, norm_div]
    calc ‖num s‖ / ‖den s‖ ≤ (C_num * lam ^ 2) / (c_den * lam) :=
          div_le_div₀ (by positivity) hnum_ub (by positivity) hden_lb
      _ = C_j * lam := by dsimp [C_j]; field_simp [hlam_pos.ne', hc_den_pos.ne']
  · rw [show (fun s' ↦ surfAdmLayer n d s' (fun _ ↦ μ₀) ω lam k) = fun s' ↦ num s' / den s' from
        funext hy_eq, hq_fd.fderiv, norm_smul, norm_inv, norm_pow]
    calc (‖den s‖ ^ 2)⁻¹ * ‖den s • fderiv ℝ num s - num s • fderiv ℝ den s‖
        ≤ (‖den s‖ ^ 2)⁻¹ * (‖den s‖ * ‖fderiv ℝ num s‖ + ‖num s‖ * ‖fderiv ℝ den s‖) := by
          gcongr; grw [norm_sub_le, norm_smul, norm_smul]
      _ ≤ ((c_den * lam) ^ 2)⁻¹ *
            (((Ku + 2 * C₁) * lam) * (B_num' * lam ^ 2) + (C_num * lam ^ 2) * (B_den' * lam)) := by
          gcongr
      _ = C_tot' * lam := by dsimp [C_tot']; field_simp [hlam_pos.ne', hc_den_pos.ne']

private lemma surfAdmLayer_tail_bound {n : ℕ}
    (d : Fin (n - 1) → ℝ) (hd : ∀ i, 0 < d i) {μ₀ ω a_min b_max : ℝ}
    (hμ₀ : 0 < μ₀) (hω : 0 < ω) (ha : 0 < a_min) (hab : a_min ≤ b_max) (j : Fin n) :
    let K : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Icc a_min b_max
    ∃ L₀ C C' : ℝ, 1 ≤ L₀ ∧ 0 ≤ C ∧ 0 ≤ C' ∧ ∀ s ∈ K, ∀ lam ≥ L₀,
      ‖surfAdmLayer n d s (fun _ ↦ μ₀) ω lam j‖ ≤ C * lam ∧
      ‖fderiv ℝ (fun s' ↦ surfAdmLayer n d s' (fun _ ↦ μ₀) ω lam j) s‖ ≤ C' * lam := by
  intro K
  let Ku : ℝ := (1 + b_max * μ₀ * ω) / (μ₀ * ω)
  have hKu_pos : 0 < Ku := by have : 0 ≤ b_max := ha.le.trans hab; positivity
  have hind : ∀ r : ℕ, ∀ k : Fin n, n - 1 - k.1 = r →
      ∃ L₀ C C' : ℝ, 1 ≤ L₀ ∧ 0 ≤ C ∧ 0 ≤ C' ∧ ∀ s ∈ K, ∀ lam ≥ L₀,
        ‖surfAdmLayer n d s (fun _ ↦ μ₀) ω lam k‖ ≤ C * lam ∧
        ‖fderiv ℝ (fun s' ↦ surfAdmLayer n d s' (fun _ ↦ μ₀) ω lam k) s‖ ≤ C' * lam := by
    intro r
    induction r with
    | zero =>
      intro k hk
      have hk_last : ¬ k.1 + 1 < n := by omega
      refine ⟨1, Ku, 1, le_rfl, hKu_pos.le, zero_le_one, fun s hs lam hlam ↦ ?_⟩
      have hN := charAdmLayer_box_bounds k hμ₀ hω ha hab hs hlam
      have hrew : (fun s' ↦ surfAdmLayer n d s' (fun _ ↦ μ₀) ω lam k) =
          fun s' ↦ charAdmLayer (s' k) μ₀ ω lam :=
        funext fun s' ↦ surfAdmLayer_last d s' (fun _ ↦ μ₀) ω lam hk_last
      refine ⟨?_, ?_⟩
      · rw [surfAdmLayer_last d s (fun _ ↦ μ₀) ω lam hk_last]; exact hN.1
      · rw [hrew]; exact hN.2.trans (by linarith)
    | succ r ih =>
      intro k hk
      have hk1 : k.1 + 1 < n := by omega
      exact surfAdmLayer_tail_step d hd hμ₀ hω ha hab k hk1 (ih ⟨k.1 + 1, hk1⟩ (by dsimp; omega))
  exact hind (n - 1 - j.1) j rfl

private lemma fderiv_reflFactor_uniform_bound_on_box {n : ℕ} (hn : 0 < n)
    (d : Fin (n - 1) → ℝ) (hd : ∀ i, 0 < d i) {μ₀ ω a_min b_max : ℝ}
    (hμ₀ : 0 < μ₀) (hω : 0 < ω) (ha : 0 < a_min) (hab : a_min ≤ b_max) :
    let K : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Icc a_min b_max
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ K, ∀ lam ≥ 0,
      ‖fderiv ℝ (fun s' ↦ reflFactorGen n hn d μ₀ s' (fun _ ↦ μ₀) ω lam) s‖ ≤ M := by
  intro K
  have hK_sub : K ⊆ colConePos n := fun s hs i ↦ lt_of_lt_of_le ha (hs i trivial).1
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨L₀, _, C₀', hL₀_ge1, _, hC₀', hY0_bound⟩ :=
    surfAdmLayer_tail_bound d hd hμ₀ hω ha hab ⟨0, hn⟩
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le zero_lt_one hL₀_ge1
  have hcont_box : ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦
      ‖fderiv ℝ (fun s' ↦ reflFactorGen n hn d μ₀ s' (fun _ ↦ μ₀) ω p.2) p.1‖)
      (K ×ˢ Icc 0 L₀) :=
    (continuousOn_fderiv_reflFactorGen_of_pos hn d hd hμ₀ (fun _ ↦ μ₀) (fun _ ↦ hμ₀) hω).norm.mono
      fun p hp ↦ ⟨hK_sub hp.1, hp.2.1⟩
  obtain ⟨M₀, hM₀⟩ := (hK_comp.prod isCompact_Icc).exists_bound_of_continuousOn hcont_box
  refine ⟨max M₀ (2 * μ₀ * ω * C₀'), le_max_of_le_right (by positivity), fun s hs lam hlam ↦ ?_⟩
  by_cases hle : lam ≤ L₀
  · have hmem : (s, lam) ∈ K ×ˢ Icc 0 L₀ := ⟨hs, hlam, hle⟩
    have h0 := hM₀ (s, lam) hmem
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h0
    exact h0.trans (le_max_left _ _)
  · push Not at hle
    have hlam_pos : 0 < lam := hL₀_pos.trans hle
    let Y := fun s' ↦ surfAdmLayer n d s' (fun _ ↦ μ₀) ω lam ⟨0, hn⟩
    let N0 := charAdmAir μ₀ ω lam
    have hD_lb : lam / (μ₀ * ω) ≤ ‖N0 + Y s‖ := by
      have hN_re : lam / μ₀ = (Complex.I * (ω : ℂ) * N0).re := by
        dsimp [N0]; rw [charAdmAir_def]
        have : Complex.I * (ω : ℂ) * ((lam : ℂ) / (Complex.I * ((μ₀ * ω : ℝ) : ℂ))) =
            ((lam / μ₀ : ℝ) : ℂ) := by
          have hμ₀_ne : (μ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ₀.ne'
          have hω_ne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
          push_cast; field_simp [Complex.I_ne_zero, hμ₀_ne, hω_ne]
        rw [this, Complex.ofReal_re]
      have hY_re : 0 < (Complex.I * (ω : ℂ) * Y s).re :=
        re_I_mul_omega_mul_surfAdmLayer_pos d hd s (fun _ ↦ μ₀) (fun _ ↦ hμ₀) hω
          (Or.inl hlam_pos) ⟨0, hn⟩
      have h1 : lam / μ₀ ≤ ω * ‖N0 + Y s‖ := by
        calc lam / μ₀ ≤ (Complex.I * (ω : ℂ) * (N0 + Y s)).re := by
              rw [mul_add, Complex.add_re, ← hN_re]; linarith
          _ ≤ ‖Complex.I * (ω : ℂ) * (N0 + Y s)‖ := Complex.re_le_norm _
          _ = ω * ‖N0 + Y s‖ := by
              rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos hω]
      calc lam / (μ₀ * ω) = (lam / μ₀) / ω := by ring
        _ ≤ (ω * ‖N0 + Y s‖) / ω := div_le_div_of_nonneg_right h1 hω.le
        _ = ‖N0 + Y s‖ := by field_simp [hω.ne']
    have hD_ne : N0 + Y s ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hD_lb; linarith [div_pos hlam_pos (mul_pos hμ₀ hω)]
    have hY_diff : DifferentiableAt ℝ Y s :=
      differentiableAt_surfAdmLayer_of_pos d hd (fun _ ↦ μ₀) (fun _ ↦ hμ₀) hω hlam_pos.le
        ⟨0, hn⟩ (hK_sub hs)
    have hq := hasFDerivAt_div_complex ((hasFDerivAt_const N0 s).sub hY_diff.hasFDerivAt)
      ((hasFDerivAt_const N0 s).add hY_diff.hasFDerivAt) hD_ne
    have hR_fd : HasFDerivAt (fun s' ↦ reflFactorGen n hn d μ₀ s' (fun _ ↦ μ₀) ω lam)
        ((-(2 * N0) / (N0 + Y s) ^ 2) • fderiv ℝ Y s) s := by
      refine (hq.congr_of_eventuallyEq (Eventually.of_forall fun s' ↦ by
        rw [reflFactorGen_def]; rfl)).congr_fderiv ?_
      ext v
      simp only [smul_apply, sub_apply, Pi.sub_apply, Pi.add_apply, zero_sub, zero_add,
        neg_apply, smul_eq_mul]
      field_simp [hD_ne]; ring
    have hN0_norm : ‖N0‖ = lam / (μ₀ * ω) := by
      dsimp [N0]; rw [charAdmAir_def, norm_div, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hlam_pos, abs_of_pos (mul_pos hμ₀ hω)]
    have hR_ub : ‖fderiv ℝ (fun s' ↦ reflFactorGen n hn d μ₀ s' (fun _ ↦ μ₀) ω lam) s‖ ≤
        2 * μ₀ * ω * C₀' := by
      rw [hR_fd.fderiv, norm_smul, norm_div, norm_neg, norm_mul, Complex.norm_ofNat,
        norm_pow, hN0_norm]
      calc 2 * (lam / (μ₀ * ω)) / ‖N0 + Y s‖ ^ 2 * ‖fderiv ℝ Y s‖
          ≤ 2 * (lam / (μ₀ * ω)) / (lam / (μ₀ * ω)) ^ 2 * (C₀' * lam) := by
            gcongr; exact (hY0_bound s hs lam hle.le).2
        _ = 2 * μ₀ * ω * C₀' := by
            have h1 : lam ≠ 0 := hlam_pos.ne'
            have h2 : μ₀ ≠ 0 := hμ₀.ne'
            have h3 : ω ≠ 0 := hω.ne'
            field_simp [h1, h2, h3]
    exact hR_ub.trans (le_max_right _ _)

/-- Jacobian matrix `J(σ) ∈ ℂ^{m × n}` of the 1D FDEM forward operator `fdemVec cfg` at `σ`,
defined columnwise by `J(σ)_{p, j} = ∂M_p(σ)/∂σ_j`. -/
def fdemJacobian (cfg : FDEMDevice) (σ : Fin cfg.n → ℝ) : Matrix (MeasIdx cfg) (Fin cfg.n) ℂ :=
  Matrix.of fun p j ↦ fderiv ℝ (fun s' ↦ fdemVec cfg s' p) σ (Pi.single j 1)

/-- Definitional unfolding of `fdemJacobian`. -/
theorem fdemJacobian_def (cfg : FDEMDevice) (σ : Fin cfg.n → ℝ) :
    fdemJacobian cfg σ =
      Matrix.of fun p j ↦ fderiv ℝ (fun s' ↦ fdemVec cfg s' p) σ (Pi.single j 1) := rfl

/-- Entrywise evaluation of `fdemJacobian`. -/
@[simp, grind =]
theorem fdemJacobian_apply (cfg : FDEMDevice) (σ : Fin cfg.n → ℝ)
    (p : MeasIdx cfg) (j : Fin cfg.n) :
    fdemJacobian cfg σ p j = fderiv ℝ (fun s' ↦ fdemVec cfg s' p) σ (Pi.single j 1) := rfl

private lemma fdemVec_coord_hasFDerivAt_and_continuousOn (cfg : FDEMDevice) (p : MeasIdx cfg) :
    (∀ σ ∈ colConePos cfg.n, DifferentiableAt ℝ (fun s' ↦ fdemVec cfg s' p) σ) ∧
      ContinuousOn (fun σ ↦ fderiv ℝ (fun s' ↦ fdemVec cfg s' p) σ) (colConePos cfg.n) := by
  rcases p with ⟨ν, t, l, s⟩
  let wfn : ℝ → ℂ := fun lam ↦
    ((lam : ℂ) ^ (1 - ν.1)) * ((Real.exp (-2 * cfg.h l * lam) : ℝ) : ℂ) *
      (Real.besselJ (ν.1 : ℤ) (lam * cfg.ρ t) : ℂ) * (lam : ℂ)
  let g : (Fin cfg.n → ℝ) → ℝ → ℂ := fun σ lam ↦
    wfn lam * reflFactorGen cfg.n cfg.hn cfg.d cfg.μ₀ σ (fun _ ↦ cfg.μ₀) (cfg.ω s) lam
  let g' : (Fin cfg.n → ℝ) → ℝ → ((Fin cfg.n → ℝ) →L[ℝ] ℂ) := fun σ lam ↦
    wfn lam • fderiv ℝ (fun s' ↦ reflFactorGen cfg.n cfg.hn cfg.d cfg.μ₀ s'
      (fun _ ↦ cfg.μ₀) (cfg.ω s) lam) σ
  have hw_cont : ContinuousOn wfn (Ioi (0 : ℝ)) := by
    refine (ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_).mul Complex.continuous_ofReal.continuousOn
    · exact (Complex.continuous_ofReal.pow (1 - ν.1)).continuousOn
    · exact (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    · exact (Complex.continuous_ofReal.comp ((Real.continuous_besselJ_int (ν.1 : ℤ)).comp
        (continuous_id.mul continuous_const))).continuousOn
  have hw_norm : ∀ {lam : ℝ}, 0 < lam →
      ‖wfn lam‖ ≤ lam ^ (2 - ν.1) * Real.exp (-2 * cfg.h l * lam) := by
    intro lam hlam
    have hpow : lam ^ (1 - ν.1) * lam = lam ^ (2 - ν.1) := by
      have hν : ν.1 ≤ 1 := Nat.lt_succ_iff.mp ν.2
      rw [← pow_succ, show (1 - ν.1) + 1 = 2 - ν.1 by omega]
    dsimp [wfn]
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam,
      abs_of_pos (Real.exp_pos _)]
    calc lam ^ (1 - ν.1) * Real.exp (-2 * cfg.h l * lam) *
          |Real.besselJ (ν.1 : ℤ) (lam * cfg.ρ t)| * lam
        = (lam ^ (2 - ν.1) * Real.exp (-2 * cfg.h l * lam)) *
            |Real.besselJ (ν.1 : ℤ) (lam * cfg.ρ t)| := by rw [← hpow]; ring
      _ ≤ lam ^ (2 - ν.1) * Real.exp (-2 * cfg.h l * lam) :=
          mul_le_of_le_one_right (mul_nonneg (pow_nonneg hlam.le (2 - ν.1))
            (Real.exp_pos (-2 * cfg.h l * lam)).le)
            (Real.abs_besselJ_int_le_one (ν.1 : ℤ) (lam * cfg.ρ t))
  have hcomp_eq : (fun σ : Fin cfg.n → ℝ ↦ fdemVec cfg σ ⟨ν, t, l, s⟩) =
      fun σ ↦ -((cfg.ρ t : ℂ) ^ (3 - ν.1)) * ∫ lam in Ioi (0 : ℝ), g σ lam := by
    ext σ; rw [fdemVec_apply, fdemSingleGen_def, MeasureTheory.hankelTransform_def]
    congr 1; refine integral_congr_ae (ae_of_all _ fun lam ↦ ?_); dsimp [g, wfn]; ring
  have hbox : ∀ σ₀ ∈ colConePos cfg.n, ∃ a_min b_max : ℝ, 0 < a_min ∧ a_min ≤ b_max ∧
      (Set.univ.pi fun _ : Fin cfg.n ↦ Icc a_min b_max) ∈ 𝓝 σ₀ ∧
      (Set.univ.pi fun _ : Fin cfg.n ↦ Icc a_min b_max) ⊆ colConePos cfg.n := by
    intro σ₀ hσ₀
    let a0 : ℝ := Finset.univ.inf' Finset.univ_nonempty σ₀
    let b0 : ℝ := Finset.univ.sup' Finset.univ_nonempty σ₀
    have ha0 : 0 < a0 := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hσ₀ i
    have hK_nhds : (Set.univ.pi fun _ : Fin cfg.n ↦ Icc (a0 / 2) (b0 + 1)) ∈ 𝓝 σ₀ := by
      refine mem_nhds_iff.mpr ⟨_, Set.pi_mono fun _ _ ↦ Ioo_subset_Icc_self,
        isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo, fun i _ ↦ ?_⟩
      exact ⟨(half_lt_self ha0).trans_le (Finset.inf'_le σ₀ (Finset.mem_univ i)),
        lt_add_of_le_of_pos (Finset.le_sup' σ₀ (Finset.mem_univ i)) zero_lt_one⟩
    have hab : a0 / 2 ≤ b0 + 1 :=
      ((half_lt_self ha0).le.trans (Finset.inf'_le σ₀ (Finset.mem_univ ⟨0, cfg.hn⟩))).trans
        (le_add_of_le_of_nonneg (Finset.le_sup' σ₀ (Finset.mem_univ ⟨0, cfg.hn⟩)) zero_le_one)
    exact ⟨a0 / 2, b0 + 1, half_pos ha0, hab, hK_nhds,
      fun x hx i ↦ lt_of_lt_of_le (half_pos ha0) (hx i trivial).1⟩
  have hdiff_at : ∀ σ₀ ∈ colConePos cfg.n,
      HasFDerivAt (fun σ ↦ fdemVec cfg σ ⟨ν, t, l, s⟩)
        (-((cfg.ρ t : ℂ) ^ (3 - ν.1)) • ∫ lam in Ioi (0 : ℝ), g' σ₀ lam) σ₀ := by
    intro σ₀ hσ₀
    obtain ⟨a_min, b_max, ha, hab, hK_nhds, hK_sub⟩ := hbox σ₀ hσ₀
    let K : Set (Fin cfg.n → ℝ) := Set.univ.pi fun _ ↦ Icc a_min b_max
    obtain ⟨M, _, hM⟩ := fderiv_reflFactor_uniform_bound_on_box cfg.hn cfg.d cfg.hd
      cfg.hμ₀ (cfg.hω s) ha hab
    let bound : ℝ → ℝ := fun lam ↦ M * (lam ^ (2 - ν.1) * Real.exp (-2 * cfg.h l * lam))
    have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) volume :=
      ((integrableOn_pow_mul_exp_neg_Ioi (2 - ν.1) (mul_pos zero_lt_two (cfg.hh l))).congr_fun
        (fun lam _ ↦ by ring_nf) measurableSet_Ioi).const_mul M
    have hg_meas : ∀ σ, IntegrableOn (g σ) (Ioi (0 : ℝ)) volume := fun σ ↦
      (integrableOn_fdemIntegrand cfg.hn cfg.d cfg.hd cfg.hμ₀ σ (fun _ ↦ cfg.μ₀)
        (fun _ ↦ cfg.hμ₀) ν (cfg.hh l) (cfg.hω s) (cfg.ρ t)).congr_fun
        (fun lam _ ↦ by dsimp [g, wfn]; ring) measurableSet_Ioi
    have hg'_cont : ContinuousOn (g' σ₀) (Ioi (0 : ℝ)) :=
      hw_cont.smul ((continuousOn_fderiv_reflFactorGen_of_pos cfg.hn cfg.d cfg.hd cfg.hμ₀
        (fun _ ↦ cfg.μ₀) (fun _ ↦ cfg.hμ₀) (cfg.hω s)).comp
        (continuous_const.prodMk continuous_id).continuousOn fun lam hlam ↦ ⟨hσ₀, hlam.le⟩)
    have hg_diff : ∀ᵐ lam ∂volume.restrict (Ioi (0 : ℝ)), ∀ σ ∈ K,
        HasFDerivAt (fun s' ↦ g s' lam) (g' σ lam) σ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam (hlam : 0 < lam) σ hσ
      exact ((differentiableAt_reflFactorGen_of_pos cfg.hn cfg.d cfg.hd cfg.hμ₀
        (fun _ ↦ cfg.μ₀) (fun _ ↦ cfg.hμ₀) (cfg.hω s) hlam.le (hK_sub hσ)).hasFDerivAt).const_smul
        (wfn lam)
    have hg'_bound : ∀ᵐ lam ∂volume.restrict (Ioi (0 : ℝ)), ∀ σ ∈ K, ‖g' σ lam‖ ≤ bound lam := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam (hlam : 0 < lam) σ hσ
      dsimp [g', bound]; rw [norm_smul]
      calc ‖wfn lam‖ * ‖fderiv ℝ _ σ‖
          ≤ (lam ^ (2 - ν.1) * Real.exp (-2 * cfg.h l * lam)) * M :=
            mul_le_mul (hw_norm hlam) (hM σ hσ lam hlam.le) (norm_nonneg _)
              (mul_nonneg (pow_nonneg hlam.le (2 - ν.1)) (Real.exp_pos _).le)
        _ = M * (lam ^ (2 - ν.1) * Real.exp (-2 * cfg.h l * lam)) := mul_comm _ _
    rw [hcomp_eq]
    exact (hasFDerivAt_integral_of_dominated_of_fderiv_le hK_nhds
      (Eventually.of_forall fun σ ↦ (hg_meas σ).aestronglyMeasurable)
      (hg_meas σ₀) (hg'_cont.aestronglyMeasurable measurableSet_Ioi)
      hg'_bound hbound_int hg_diff).const_smul (-((cfg.ρ t : ℂ) ^ (3 - ν.1)))
  refine ⟨fun σ hσ ↦ (hdiff_at σ hσ).differentiableAt, ?_⟩
  refine (isOpen_colConePos cfg.n).continuousOn_iff.mpr fun σ₀ hσ₀ ↦ ?_
  obtain ⟨a_min, b_max, ha, hab, hK_nhds, hK_sub⟩ := hbox σ₀ hσ₀
  let K : Set (Fin cfg.n → ℝ) := Set.univ.pi fun _ ↦ Icc a_min b_max
  obtain ⟨M, _, hM⟩ := fderiv_reflFactor_uniform_bound_on_box cfg.hn cfg.d cfg.hd
    cfg.hμ₀ (cfg.hω s) ha hab
  let bound : ℝ → ℝ := fun lam ↦ M * (lam ^ (2 - ν.1) * Real.exp (-2 * cfg.h l * lam))
  have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) volume :=
    ((integrableOn_pow_mul_exp_neg_Ioi (2 - ν.1) (mul_pos zero_lt_two (cfg.hh l))).congr_fun
      (fun lam _ ↦ by ring_nf) measurableSet_Ioi).const_mul M
  have hg'_cont_K : ContinuousOn (fun σ ↦ ∫ lam in Ioi (0 : ℝ), g' σ lam) K := by
    refine MeasureTheory.continuousOn_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
    · intro σ hσ
      exact (hw_cont.smul ((continuousOn_fderiv_reflFactorGen_of_pos cfg.hn cfg.d cfg.hd cfg.hμ₀
        (fun _ ↦ cfg.μ₀) (fun _ ↦ cfg.hμ₀) (cfg.hω s)).comp
        (continuous_const.prodMk continuous_id).continuousOn
        fun lam hlam ↦ ⟨hK_sub hσ, hlam.le⟩)).aestronglyMeasurable measurableSet_Ioi
    · intro σ hσ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam (hlam : 0 < lam)
      dsimp [g', bound]; rw [norm_smul]
      calc ‖wfn lam‖ * ‖fderiv ℝ _ σ‖
          ≤ (lam ^ (2 - ν.1) * Real.exp (-2 * cfg.h l * lam)) * M :=
            mul_le_mul (hw_norm hlam) (hM σ hσ lam hlam.le) (norm_nonneg _)
              (mul_nonneg (pow_nonneg hlam.le (2 - ν.1)) (Real.exp_pos _).le)
        _ = M * (lam ^ (2 - ν.1) * Real.exp (-2 * cfg.h l * lam)) := mul_comm _ _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam (hlam : 0 < lam)
      exact (continuousOn_const (c := wfn lam)).smul
        ((continuousOn_fderiv_reflFactorGen_of_pos cfg.hn cfg.d cfg.hd cfg.hμ₀
          (fun _ ↦ cfg.μ₀) (fun _ ↦ cfg.hμ₀) (cfg.hω s)).comp
          (continuous_id.prodMk continuous_const).continuousOn fun σ hσ ↦ ⟨hK_sub hσ, hlam.le⟩)
  have hcont_K : ContinuousOn (fun σ ↦ fderiv ℝ (fun s' ↦ fdemVec cfg s' ⟨ν, t, l, s⟩) σ) K :=
    ((continuousOn_const (c := -((cfg.ρ t : ℂ) ^ (3 - ν.1)))).smul hg'_cont_K).congr
      fun σ hσ ↦ (hdiff_at σ (hK_sub hσ)).fderiv
  exact (hcont_K.continuousWithinAt (mem_of_mem_nhds hK_nhds)).continuousAt hK_nhds

/-- Open-orthant Fréchet differentiability of `fdemVec cfg` on `colConePos cfg.n`. -/
theorem differentiableAt_fdemVec_of_pos (cfg : FDEMDevice) {σ : Fin cfg.n → ℝ}
    (hσ : σ ∈ colConePos cfg.n) :
    DifferentiableAt ℝ (fdemVec cfg) σ :=
  differentiableAt_pi.mpr fun p ↦ (fdemVec_coord_hasFDerivAt_and_continuousOn cfg p).1 σ hσ

/-- Action of the Fréchet derivative of `fdemVec cfg` equals matrix-vector multiplication by
`fdemJacobian cfg σ`:
`(fderiv ℝ (fdemVec cfg) σ) δσ = (fdemJacobian cfg σ).mulVec (fun j ↦ (δσ j : ℂ))`. -/
theorem fderiv_fdemVec_eq_mulVec (cfg : FDEMDevice) {σ : Fin cfg.n → ℝ}
    (hσ : σ ∈ colConePos cfg.n) (δσ : Fin cfg.n → ℝ) :
    (fderiv ℝ (fdemVec cfg) σ) δσ = (fdemJacobian cfg σ).mulVec (fun j ↦ (δσ j : ℂ)) := by
  have hdiff : ∀ p : MeasIdx cfg, DifferentiableAt ℝ (fun s' ↦ fdemVec cfg s' p) σ :=
    fun p ↦ (fdemVec_coord_hasFDerivAt_and_continuousOn cfg p).1 σ hσ
  have hdecomp : δσ = ∑ j : Fin cfg.n, δσ j • Pi.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  ext p
  rw [fderiv_pi hdiff, ContinuousLinearMap.pi_apply]
  conv_lhs => rw [hdecomp]
  rw [map_sum]
  simp only [map_smul, Complex.real_smul, fdemJacobian_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- Continuity of the Jacobian matrix map `σ ↦ fdemJacobian cfg σ` on `colConePos cfg.n`. -/
theorem continuousOn_fdemJacobian (cfg : FDEMDevice) :
    ContinuousOn (fdemJacobian cfg) (colConePos cfg.n) := by
  refine continuousOn_pi.mpr fun p ↦ continuousOn_pi.mpr fun j ↦ ?_
  have hcomp : (fun σ : Fin cfg.n → ℝ ↦ fdemJacobian cfg σ p j) =
      fun σ ↦ (ContinuousLinearMap.apply ℝ ℂ (Pi.single j 1))
        (fderiv ℝ (fun s' ↦ fdemVec cfg s' p) σ) := rfl
  rw [hcomp]
  exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single j 1)).continuous.comp_continuousOn
    (fdemVec_coord_hasFDerivAt_and_continuousOn cfg p).2

/-- Continuity of `σ ↦ fderiv ℝ (fdemVec cfg) σ` on `colConePos cfg.n`. -/
theorem continuousOn_fderiv_fdemVec (cfg : FDEMDevice) :
    ContinuousOn (fderiv ℝ (fdemVec cfg)) (colConePos cfg.n) := by
  refine (isOpen_colConePos cfg.n).continuousOn_iff.mpr fun σ₀ hσ₀ ↦ ?_
  have hpi_cont : ContinuousAt
      (fun σ : Fin cfg.n → ℝ ↦
        ContinuousLinearMap.pi fun p : MeasIdx cfg ↦
          fderiv ℝ (fun s' ↦ fdemVec cfg s' p) σ) σ₀ := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hcoord : ∀ p : MeasIdx cfg,
        ContinuousAt (fun σ ↦ fderiv ℝ (fun s' ↦ fdemVec cfg s' p) σ) σ₀ := fun p ↦
      ((fdemVec_coord_hasFDerivAt_and_continuousOn cfg p).2.continuousWithinAt
        hσ₀).continuousAt ((isOpen_colConePos cfg.n).mem_nhds hσ₀)
    have hall : ∀ᶠ σ in 𝓝 σ₀, ∀ p : MeasIdx cfg,
        ‖fderiv ℝ (fun s' ↦ fdemVec cfg s' p) σ -
          fderiv ℝ (fun s' ↦ fdemVec cfg s' p) σ₀‖ < ε / 2 :=
      eventually_all.mpr fun p ↦ by
        simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp (hcoord p)) (ε / 2) (half_pos hε)
    rw [Metric.eventually_nhds_iff] at hall
    obtain ⟨δ, hδ_pos, hδ⟩ := hall
    refine ⟨δ, hδ_pos, fun {y} hdist ↦ ?_⟩
    have hdiff_op : ContinuousLinearMap.pi (fun p ↦ fderiv ℝ (fun s' ↦ fdemVec cfg s' p) y) -
        ContinuousLinearMap.pi (fun p ↦ fderiv ℝ (fun s' ↦ fdemVec cfg s' p) σ₀) =
        ContinuousLinearMap.pi (fun p ↦
          fderiv ℝ (fun s' ↦ fdemVec cfg s' p) y - fderiv ℝ (fun s' ↦ fdemVec cfg s' p) σ₀) := by
      ext v p; simp
    rw [dist_eq_norm, hdiff_op]
    have hop : ‖ContinuousLinearMap.pi (fun p ↦
        fderiv ℝ (fun s' ↦ fdemVec cfg s' p) y -
          fderiv ℝ (fun s' ↦ fdemVec cfg s' p) σ₀)‖ ≤ ε / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun v ↦ ?_
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (half_pos hε).le (norm_nonneg v))]
      intro p
      exact (ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right (hδ hdist p).le (norm_nonneg v))
    linarith
  refine hpi_cont.congr ?_
  filter_upwards [(isOpen_colConePos cfg.n).mem_nhds hσ₀] with σ hσ
  symm
  exact fderiv_pi fun p ↦ (fdemVec_coord_hasFDerivAt_and_continuousOn cfg p).1 σ hσ

end DifferentiabilityAndJacobian

end Papers.arxiv_2107_00384

end

end
