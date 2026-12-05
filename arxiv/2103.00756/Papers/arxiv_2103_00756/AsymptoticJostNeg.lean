module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizhum Rahman, Robert Marangell, Dietmar
   Oelz, "Classification and stability analysis of polarising and depolarising travelling wave
   solutions for a model of collective cell migration", arXiv:2103.00756v1,
   https://arxiv.org/abs/2103.00756, DOI: https://doi.org/10.1016/j.amc.2022.126954. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ParametricLinear

import Mathlib.Analysis.ODE.Gronwall

/-!
# Asymptotic Levinson–Jost ODE Eigenmodes on $(-\infty, 0]$

This module develops under standard Lean axioms the asymptotic Levinson–Jost eigenmode and
finite-horizon shooting theory on $(-\infty, 0]$ for $3 \times 3$ complex linear differential
systems $Y'(z) = (M_0 + R(z)) *ᵥ Y(z)$ with exponentially decaying spatial tails, built on
`TauCeti.linearPropagator` (`PaperLib.Analysis.ODE.ParametricLinear`).

## Main declarations

- **Cubic spectral projector and divided-difference autonomous propagator**:
  - `rieszProjTwo`, `expDivDiff`,
    `cubicExpFormula`,
    `linearPropagator_const_eq_cubicExpFormula`.
  - `cubicDeflatedBound`, `norm_deflatedPropagator_const_le`,
    `norm_one_sub_mul_linearPropagator_const_le`,
    `rieszProjTwo_mul_linearPropagator_const`.
- **Deflated propagator Grönwall bound and negative-half-line Jost mode (`jostModeNeg`)**:
  - `deflatedPropagator`, `norm_deflatedPropagator_le`,
    `jostApprox`, `jostTerminalVal`,
    `jostModeNeg`.
  - `hasDerivAt_jostModeNeg`, `tendsto_jostApprox_zero_atBot`,
    `tendsto_jostApprox_atBot`,
    `tendsto_exp_neg_smul_jostModeNeg_atBot`,
    `eq_linearPropagator_mulVec_of_Iic`,
    `eq_smul_jostModeNeg_of_tendsto`,
    `exists_eq_smul_jostModeNeg_of_bdd`,
    `exists_eq_smul_jostModeNeg_of_memLp`.

## Source correspondence

Supports Section 5.3 (``, `lines 475–610`, ``,
``, ``) and Appendix B (``,
`lines 749–863`, ``, ``) of
`main.tex` (`arXiv:2103.00756v1`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology intervalIntegral
open scoped Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2103_00756

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-! ### 1. Bounded Bilinear Matrix-Vector Calculus Helpers -/

private theorem isBoundedBilinearMap_mulVec_real :
    IsBoundedBilinearMap ℝ
      (fun p : Matrix (Fin 3) (Fin 3) ℂ × (Fin 3 → ℂ) ↦ p.1 *ᵥ p.2) where
  add_left M₁ M₂ v := Matrix.add_mulVec M₁ M₂ v
  smul_left r M v := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply,
      Complex.real_smul, Finset.mul_sum, mul_assoc]
  add_right M v₁ v₂ := Matrix.mulVec_add M v₁ v₂
  smul_right r M v := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Complex.real_smul, Finset.mul_sum,
      mul_left_comm]
  bound := ⟨1, one_pos, fun M v ↦ by simpa only [one_mul] using Matrix.linfty_opNorm_mulVec M v⟩

private theorem hasDerivAt_mulVec {M : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {v : ℝ → Fin 3 → ℂ} {M' : Matrix (Fin 3) (Fin 3) ℂ} {v' : Fin 3 → ℂ} {x : ℝ}
    (hM : HasDerivAt M M' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun u ↦ M u *ᵥ v u) (M' *ᵥ v x + M x *ᵥ v') x := by
  have hb := isBoundedBilinearMap_mulVec_real.hasFDerivAt (M x, v x)
  have hprod : HasDerivAt (fun u ↦ (M u, v u)) (M', v') x := hM.prodMk hv
  refine (hb.comp_hasDerivAt x hprod).congr_deriv ?_
  rw [IsBoundedBilinearMap.deriv_apply]
  exact add_comm _ _

private theorem hasDerivWithinAt_mulVec {M : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {v : ℝ → Fin 3 → ℂ} {M' : Matrix (Fin 3) (Fin 3) ℂ} {v' : Fin 3 → ℂ} {S : Set ℝ} {x : ℝ}
    (hM : HasDerivWithinAt M M' S x) (hv : HasDerivWithinAt v v' S x) :
    HasDerivWithinAt (fun u ↦ M u *ᵥ v u) (M' *ᵥ v x + M x *ᵥ v') S x := by
  have hb := isBoundedBilinearMap_mulVec_real.hasFDerivAt (M x, v x)
  have hprod : HasDerivWithinAt (fun u ↦ (M u, v u)) (M', v') S x := hM.prodMk hv
  refine (hb.comp_hasDerivWithinAt x hprod).congr_deriv ?_
  rw [IsBoundedBilinearMap.deriv_apply]
  exact add_comm _ _

private theorem mulVec_intervalIntegral (M : Matrix (Fin 3) (Fin 3) ℂ) {f : ℝ → Fin 3 → ℂ}
    {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    M *ᵥ (∫ u in a..b, f u) = ∫ u in a..b, M *ᵥ f u := by
  let L : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) :=
    (isBoundedBilinearMap_mulVec_real.isBoundedLinearMap_right M).toContinuousLinearMap
  have hcomm := L.intervalIntegral_comp_comm hf
  exact hcomm.symm

/-! ### 2. Cubic Spectral Projector and Divided-Difference Autonomous Propagator -/

/-- Riesz–Lagrange spectral projector $P_2 = ((\mu_2 - \mu_1)(\mu_2 - \mu_3))^{-1} (M_0 - \mu_1 I)
(M_0 - \mu_3 I)$ onto $\ker(M_0 - \mu_2 I)$. -/
noncomputable def rieszProjTwo (M₀ : Matrix (Fin 3) (Fin 3) ℂ) (μ₁ μ₂ μ₃ : ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  ((μ₂ - μ₁) * (μ₂ - μ₃))⁻¹ • ((M₀ - μ₁ • 1) * (M₀ - μ₃ • 1))

/-- Definitional unfolding of `rieszProjTwo`. -/
theorem rieszProjTwo_def (M₀ : Matrix (Fin 3) (Fin 3) ℂ) (μ₁ μ₂ μ₃ : ℂ) :
    rieszProjTwo M₀ μ₁ μ₂ μ₃ =
      ((μ₂ - μ₁) * (μ₂ - μ₃))⁻¹ • ((M₀ - μ₁ • 1) * (M₀ - μ₃ • 1)) := by rfl

private theorem matrix_sub_smul_comm (M₀ : Matrix (Fin 3) (Fin 3) ℂ) (a b : ℂ) :
    (M₀ - a • 1) * (M₀ - b • 1) = (M₀ - b • 1) * (M₀ - a • 1) := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  ring

/-- Left eigenprojector annihilation $(M_0 - \mu_2 I) P_2 = 0$. -/
theorem sub_smul_mul_rieszProjTwo {M₀ : Matrix (Fin 3) (Fin 3) ℂ} {μ₁ μ₂ μ₃ : ℂ}
    (hcubic : (M₀ - μ₂ • 1) * (M₀ - μ₁ • 1) * (M₀ - μ₃ • 1) = 0) :
    (M₀ - μ₂ • 1) * rieszProjTwo M₀ μ₁ μ₂ μ₃ = 0 := by
  rw [rieszProjTwo_def, mul_smul_comm, ← mul_assoc, hcubic, smul_zero]

/-- Right eigenprojector annihilation $P_2 (M_0 - \mu_2 I) = 0$. -/
theorem rieszProjTwo_mul_sub_smul {M₀ : Matrix (Fin 3) (Fin 3) ℂ} {μ₁ μ₂ μ₃ : ℂ}
    (hcubic : (M₀ - μ₂ • 1) * (M₀ - μ₁ • 1) * (M₀ - μ₃ • 1) = 0) :
    rieszProjTwo M₀ μ₁ μ₂ μ₃ * (M₀ - μ₂ • 1) = 0 := by
  rw [rieszProjTwo_def, smul_mul_assoc, mul_assoc, matrix_sub_smul_comm M₀ μ₃ μ₂, ← mul_assoc,
    matrix_sub_smul_comm M₀ μ₁ μ₂, hcubic, smul_zero]

/-- `rieszProjTwo` commutes with $M_0$, with $M_0 P_2 = P_2 M_0 = \mu_2 P_2$. -/
theorem mul_rieszProjTwo_eq_smul {M₀ : Matrix (Fin 3) (Fin 3) ℂ} {μ₁ μ₂ μ₃ : ℂ}
    (hcubic : (M₀ - μ₂ • 1) * (M₀ - μ₁ • 1) * (M₀ - μ₃ • 1) = 0) :
    M₀ * rieszProjTwo M₀ μ₁ μ₂ μ₃ = μ₂ • rieszProjTwo M₀ μ₁ μ₂ μ₃ ∧
    rieszProjTwo M₀ μ₁ μ₂ μ₃ * M₀ = μ₂ • rieszProjTwo M₀ μ₁ μ₂ μ₃ := by
  have hL := sub_smul_mul_rieszProjTwo hcubic
  have hR := rieszProjTwo_mul_sub_smul hcubic
  rw [sub_mul, smul_mul_assoc, one_mul, sub_eq_zero] at hL
  rw [mul_sub, mul_smul_comm, mul_one, sub_eq_zero] at hR
  exact ⟨hL, hR⟩

/-- Idempotence $P_2^2 = P_2$ when $\mu_2 \ne \mu_1$ and $\mu_2 \ne \mu_3$. -/
theorem rieszProjTwo_mul_self {M₀ : Matrix (Fin 3) (Fin 3) ℂ} {μ₁ μ₂ μ₃ : ℂ}
    (hcubic : (M₀ - μ₂ • 1) * (M₀ - μ₁ • 1) * (M₀ - μ₃ • 1) = 0)
    (h21 : μ₂ ≠ μ₁) (h23 : μ₂ ≠ μ₃) :
    rieszProjTwo M₀ μ₁ μ₂ μ₃ * rieszProjTwo M₀ μ₁ μ₂ μ₃ = rieszProjTwo M₀ μ₁ μ₂ μ₃ := by
  set c : ℂ := (μ₂ - μ₁) * (μ₂ - μ₃)
  have hc : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h21) (sub_ne_zero.mpr h23)
  have hpoly : (M₀ - μ₁ • 1) * (M₀ - μ₃ • 1) =
      (M₀ - μ₂ • 1) * (M₀ + (μ₂ - μ₁ - μ₃) • 1) + c • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    dsimp [c]
    ext i j
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have h1mP : 1 - rieszProjTwo M₀ μ₁ μ₂ μ₃ =
      -(c⁻¹ • ((M₀ - μ₂ • 1) * (M₀ + (μ₂ - μ₁ - μ₃) • 1))) := by
    rw [rieszProjTwo_def, show ((μ₂ - μ₁) * (μ₂ - μ₃)) = c from rfl, hpoly, smul_add,
      smul_smul, inv_mul_cancel₀ hc, one_smul]
    abel
  have hmul : rieszProjTwo M₀ μ₁ μ₂ μ₃ * (1 - rieszProjTwo M₀ μ₁ μ₂ μ₃) = 0 := by
    rw [h1mP, mul_neg, mul_smul_comm, ← mul_assoc, rieszProjTwo_mul_sub_smul hcubic, zero_mul,
      smul_zero, neg_zero]
  rwa [mul_sub, mul_one, sub_eq_zero, eq_comm] at hmul

/-- On $1 - P_2$, $M_0$ satisfies $(M_0 - \mu_1 I)(M_0 - \mu_3 I)(1 - P_2) = 0$. -/
theorem quad_mul_one_sub_rieszProjTwo {M₀ : Matrix (Fin 3) (Fin 3) ℂ} {μ₁ μ₂ μ₃ : ℂ}
    (hcubic : (M₀ - μ₂ • 1) * (M₀ - μ₁ • 1) * (M₀ - μ₃ • 1) = 0)
    (h21 : μ₂ ≠ μ₁) (h23 : μ₂ ≠ μ₃) :
    (M₀ - μ₁ • 1) * (M₀ - μ₃ • 1) * (1 - rieszProjTwo M₀ μ₁ μ₂ μ₃) = 0 := by
  set c : ℂ := (μ₂ - μ₁) * (μ₂ - μ₃)
  have hc : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h21) (sub_ne_zero.mpr h23)
  have hP : (M₀ - μ₁ • 1) * (M₀ - μ₃ • 1) = c • rieszProjTwo M₀ μ₁ μ₂ μ₃ := by
    rw [rieszProjTwo_def, smul_smul, mul_inv_cancel₀ hc, one_smul]
  rw [hP, smul_mul_assoc, mul_sub, mul_one, rieszProjTwo_mul_self hcubic h21 h23, sub_self,
    smul_zero]

/-- If $M_0 *ᵥ v = \mu_2 • v$, then $P_2 *ᵥ v = v$. -/
theorem rieszProjTwo_mulVec_of_eigenvector {M₀ : Matrix (Fin 3) (Fin 3) ℂ} {μ₁ μ₂ μ₃ : ℂ}
    {v : Fin 3 → ℂ} (h21 : μ₂ ≠ μ₁) (h23 : μ₂ ≠ μ₃) (hv : M₀ *ᵥ v = μ₂ • v) :
    rieszProjTwo M₀ μ₁ μ₂ μ₃ *ᵥ v = v := by
  have hc : (μ₂ - μ₁) * (μ₂ - μ₃) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h21) (sub_ne_zero.mpr h23)
  have h3 : (M₀ - μ₃ • 1) *ᵥ v = (μ₂ - μ₃) • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, sub_smul]
  have h1 : (M₀ - μ₁ • 1) *ᵥ ((μ₂ - μ₃) • v) = ((μ₂ - μ₁) * (μ₂ - μ₃)) • v := by
    rw [Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv,
      sub_smul, smul_sub, smul_smul, smul_smul]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [rieszProjTwo_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h3, h1, smul_smul,
    inv_mul_cancel₀ hc, one_smul]

/-- Entire divided difference $\int_0^1 t \exp(t ((1 - \theta) \alpha_1 + \theta \alpha_3))\,
d\theta$ of $z \mapsto e^{t z}$ at $\alpha_1, \alpha_3 \in \mathbb{C}$. -/
noncomputable def expDivDiff (t : ℝ) (α₁ α₃ : ℂ) : ℂ :=
  ∫ θ in (0 : ℝ)..1,
    (t : ℂ) * Complex.exp ((t : ℂ) * (((1 - θ : ℝ) : ℂ) * α₁ + (θ : ℝ) * α₃))

/-- Definitional unfolding of `expDivDiff`. -/
theorem expDivDiff_def (t : ℝ) (α₁ α₃ : ℂ) :
    expDivDiff t α₁ α₃ = ∫ θ in (0 : ℝ)..1,
      (t : ℂ) * Complex.exp ((t : ℂ) * (((1 - θ : ℝ) : ℂ) * α₁ + (θ : ℝ) * α₃)) := by rfl

@[simp, grind =]
theorem expDivDiff_zero (α₁ α₃ : ℂ) : expDivDiff 0 α₁ α₃ = 0 := by simp [expDivDiff_def]

private theorem expDivDiff_eq_of_eq (t : ℝ) (α : ℂ) :
    expDivDiff t α α = (t : ℂ) * Complex.exp ((t : ℂ) * α) := by
  rw [expDivDiff_def]
  have hcongr : ∀ θ ∈ uIcc (0 : ℝ) 1,
      (t : ℂ) * Complex.exp ((t : ℂ) * (((1 - θ : ℝ) : ℂ) * α + (θ : ℝ) * α)) =
      (t : ℂ) * Complex.exp ((t : ℂ) * α) := fun θ _ ↦ by
    congr 2; push_cast; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
    one_smul]

private theorem expDivDiff_eq_of_ne (t : ℝ) {α₁ α₃ : ℂ} (hne : α₁ ≠ α₃) :
    expDivDiff t α₁ α₃ =
      (Complex.exp ((t : ℂ) * α₃) - Complex.exp ((t : ℂ) * α₁)) / (α₃ - α₁) := by
  have hsub_ne : α₃ - α₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  set F : ℝ → ℂ := fun θ ↦
    Complex.exp ((t : ℂ) * (((1 - θ : ℝ) : ℂ) * α₁ + (θ : ℝ) * α₃)) / (α₃ - α₁)
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F
        ((t : ℂ) * Complex.exp ((t : ℂ) * (((1 - θ : ℝ) : ℂ) * α₁ + (θ : ℝ) * α₃))) θ := by
    intro θ _
    have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun u : ℝ ↦ ((1 - u : ℝ) : ℂ)) (-1) θ := by
      convert (hasDerivAt_const θ (1 : ℂ)).sub h1 using 1
      · ext u; simp
      · ring
    have hlin : HasDerivAt (fun u : ℝ ↦ (t : ℂ) * (((1 - u : ℝ) : ℂ) * α₁ + (u : ℝ) * α₃))
        ((t : ℂ) * (α₃ - α₁)) θ := by
      convert ((h2.mul_const α₁).add (h1.mul_const α₃)).const_mul (t : ℂ) using 1
      ring
    have hexp : HasDerivAt (fun u : ℝ ↦
        Complex.exp ((t : ℂ) * (((1 - u : ℝ) : ℂ) * α₁ + (u : ℝ) * α₃)))
        (Complex.exp ((t : ℂ) * (((1 - θ : ℝ) : ℂ) * α₁ + (θ : ℝ) * α₃)) *
          ((t : ℂ) * (α₃ - α₁))) θ :=
      hlin.cexp
    convert hexp.div_const (α₃ - α₁) using 1
    field_simp
  have hcont : Continuous fun θ : ℝ ↦
      (t : ℂ) * Complex.exp ((t : ℂ) * (((1 - θ : ℝ) : ℂ) * α₁ + (θ : ℝ) * α₃)) := by fun_prop
  rw [expDivDiff_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable 0 1)]
  simp only [F]; push_cast; ring_nf

private theorem hasDerivAt_expDivDiff (α₁ α₃ : ℂ) (t : ℝ) :
    HasDerivAt (fun u ↦ expDivDiff u α₁ α₃)
      (Complex.exp ((t : ℂ) * α₁) + α₃ * expDivDiff t α₁ α₃) t := by
  have hid : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  by_cases h : α₁ = α₃
  · subst h
    rw [show (fun u ↦ expDivDiff u α₁ α₁) = fun u : ℝ ↦ (u : ℂ) * Complex.exp ((u : ℂ) * α₁) from
      funext fun u ↦ expDivDiff_eq_of_eq u α₁, expDivDiff_eq_of_eq]
    have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp ((u : ℂ) * α₁))
        (Complex.exp ((t : ℂ) * α₁) * α₁) t := by
      simpa using (hid.mul_const α₁).cexp
    convert hid.mul hexp using 1; ring
  · have hsub : α₃ - α₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    rw [show (fun u ↦ expDivDiff u α₁ α₃) = fun u : ℝ ↦
        (Complex.exp ((u : ℂ) * α₃) - Complex.exp ((u : ℂ) * α₁)) / (α₃ - α₁) from
      funext fun u ↦ expDivDiff_eq_of_ne u h, expDivDiff_eq_of_ne t h]
    have hexp₃ : HasDerivAt (fun u : ℝ ↦ Complex.exp ((u : ℂ) * α₃))
        (Complex.exp ((t : ℂ) * α₃) * α₃) t := by
      simpa using (hid.mul_const α₃).cexp
    have hexp₁ : HasDerivAt (fun u : ℝ ↦ Complex.exp ((u : ℂ) * α₁))
        (Complex.exp ((t : ℂ) * α₁) * α₁) t := by
      simpa using (hid.mul_const α₁).cexp
    convert (hexp₃.sub hexp₁).div_const (α₃ - α₁) using 1
    field_simp; ring

private theorem exp_mul_expDivDiff (μ : ℂ) (t : ℝ) (α₁ α₃ : ℂ) :
    Complex.exp (-(t : ℂ) * μ) * expDivDiff t α₁ α₃ = expDivDiff t (α₁ - μ) (α₃ - μ) := by
  rw [expDivDiff_def, expDivDiff_def]
  have hcont : Continuous fun θ : ℝ ↦
      (t : ℂ) * Complex.exp ((t : ℂ) * (((1 - θ : ℝ) : ℂ) * α₁ + (θ : ℝ) * α₃)) := by fun_prop
  let L : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ) (Complex.exp (-(t : ℂ) * μ))
  refine (L.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 1)).symm.trans
    (intervalIntegral.integral_congr fun θ _ ↦ ?_)
  change Complex.exp (-(t : ℂ) * μ) *
      ((t : ℂ) * Complex.exp ((t : ℂ) * (((1 - θ : ℝ) : ℂ) * α₁ + (θ : ℝ) * α₃))) =
    (t : ℂ) * Complex.exp ((t : ℂ) * (((1 - θ : ℝ) : ℂ) * (α₁ - μ) + (θ : ℝ) * (α₃ - μ)))
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Forward norm bound on `expDivDiff`: for $t \ge 0$, $\|E_1(t, \alpha_1, \alpha_3)\| \le
t \exp(t \max(\mathrm{Re}\,\alpha_1, \mathrm{Re}\,\alpha_3))$. -/
theorem norm_expDivDiff_le_of_nonneg {t : ℝ} (ht : 0 ≤ t) (α₁ α₃ : ℂ) :
    ‖expDivDiff t α₁ α₃‖ ≤ t * Real.exp (t * max α₁.re α₃.re) := by
  rw [expDivDiff_def]
  have hb : ∀ θ ∈ Ioc (0 : ℝ) 1,
      ‖(t : ℂ) * Complex.exp ((t : ℂ) * (((1 - θ : ℝ) : ℂ) * α₁ + (θ : ℝ) * α₃))‖ ≤
        t * Real.exp (t * max α₁.re α₃.re) := by
    intro θ ⟨hθ0, _⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, Complex.norm_exp]
    have h1 : (1 - θ) * α₁.re + θ * α₃.re ≤
        (1 - θ) * max α₁.re α₃.re + θ * max α₁.re α₃.re :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0.le)
    have hre : ((t : ℂ) * (((1 - θ : ℝ) : ℂ) * α₁ + (θ : ℝ) * α₃)).re ≤
        t * max α₁.re α₃.re := by
      have hre_eq : ((t : ℂ) * (((1 - θ : ℝ) : ℂ) * α₁ + (θ : ℝ) * α₃)).re =
          t * ((1 - θ) * α₁.re + θ * α₃.re) := by simp
      rw [hre_eq]
      exact mul_le_mul_of_nonneg_left (by linarith) ht
    gcongr
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 1) (C := t * Real.exp (t * max α₁.re α₃.re))
    (fun θ hθ ↦ hb θ (by rwa [uIoc_of_le zero_le_one] at hθ))

/-- Closed-form matrix exponential representation on $\mathbb{C}^3$ valid for all $\mu_1, \mu_3$
(including $\mu_1 = \mu_3$) whenever $\mu_2 \notin \{\mu_1, \mu_3\}$. -/
noncomputable def cubicExpFormula (M₀ : Matrix (Fin 3) (Fin 3) ℂ) (μ₁ μ₂ μ₃ : ℂ) (t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Complex.exp ((t : ℂ) * μ₂) • rieszProjTwo M₀ μ₁ μ₂ μ₃ +
    Complex.exp ((t : ℂ) * μ₁) • (1 - rieszProjTwo M₀ μ₁ μ₂ μ₃) +
    expDivDiff t μ₁ μ₃ • ((M₀ - μ₁ • 1) * (1 - rieszProjTwo M₀ μ₁ μ₂ μ₃))

/-- Definitional unfolding of `cubicExpFormula`. -/
theorem cubicExpFormula_def (M₀ : Matrix (Fin 3) (Fin 3) ℂ) (μ₁ μ₂ μ₃ : ℂ) (t : ℝ) :
    cubicExpFormula M₀ μ₁ μ₂ μ₃ t =
      Complex.exp ((t : ℂ) * μ₂) • rieszProjTwo M₀ μ₁ μ₂ μ₃ +
        Complex.exp ((t : ℂ) * μ₁) • (1 - rieszProjTwo M₀ μ₁ μ₂ μ₃) +
        expDivDiff t μ₁ μ₃ • ((M₀ - μ₁ • 1) * (1 - rieszProjTwo M₀ μ₁ μ₂ μ₃)) := by rfl

/-- Exact autonomous propagator identity $\Phi_0(z, s) = \mathrm{cubicExpFormula}(z - s)$. -/
theorem linearPropagator_const_eq_cubicExpFormula {M₀ : Matrix (Fin 3) (Fin 3) ℂ}
    {μ₁ μ₂ μ₃ : ℂ} (hcubic : (M₀ - μ₂ • 1) * (M₀ - μ₁ • 1) * (M₀ - μ₃ • 1) = 0)
    (h21 : μ₂ ≠ μ₁) (h23 : μ₂ ≠ μ₃) (z s : ℝ) :
    TauCeti.linearPropagator (fun _ ↦ M₀) z s = cubicExpFormula M₀ μ₁ μ₂ μ₃ (z - s) := by
  set P := rieszProjTwo M₀ μ₁ μ₂ μ₃
  set Q := 1 - P
  have hMP := (mul_rieszProjTwo_eq_smul hcubic).1
  have hquad : (M₀ - μ₃ • 1) * ((M₀ - μ₁ • 1) * Q) = 0 := by
    rw [← mul_assoc, matrix_sub_smul_comm M₀ μ₃ μ₁]
    exact quad_mul_one_sub_rieszProjTwo hcubic h21 h23
  have hM_NQ : M₀ * ((M₀ - μ₁ • 1) * Q) = μ₃ • ((M₀ - μ₁ • 1) * Q) := by
    rwa [sub_mul, smul_mul_assoc, one_mul, sub_eq_zero] at hquad
  have hderiv : ∀ t : ℝ,
      HasDerivAt (cubicExpFormula M₀ μ₁ μ₂ μ₃) (M₀ * cubicExpFormula M₀ μ₁ μ₂ μ₃ t) t := by
    intro t
    have hid : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have hd₂ : HasDerivAt (fun u : ℝ ↦ Complex.exp ((u : ℂ) * μ₂) • P)
        ((Complex.exp ((t : ℂ) * μ₂) * μ₂) • P) t := by
      have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp ((u : ℂ) * μ₂))
          (Complex.exp ((t : ℂ) * μ₂) * μ₂) t := by
        simpa using (hid.mul_const μ₂).cexp
      exact hexp.smul_const P
    have hd₁ : HasDerivAt (fun u : ℝ ↦ Complex.exp ((u : ℂ) * μ₁) • Q)
        ((Complex.exp ((t : ℂ) * μ₁) * μ₁) • Q) t := by
      have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp ((u : ℂ) * μ₁))
          (Complex.exp ((t : ℂ) * μ₁) * μ₁) t := by
        simpa using (hid.mul_const μ₁).cexp
      exact hexp.smul_const Q
    have hdE := (hasDerivAt_expDivDiff μ₁ μ₃ t).smul_const ((M₀ - μ₁ • 1) * Q)
    refine ((hd₂.add hd₁).add hdE).congr_deriv ?_
    have hM_Q : M₀ * Q = μ₁ • Q + (M₀ - μ₁ • 1) * Q := by
      rw [sub_mul, smul_mul_assoc, one_mul, add_sub_cancel]
    rw [cubicExpFormula_def, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm,
      hMP, hM_NQ, hM_Q, smul_add, add_smul, smul_smul, smul_smul, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h0 : cubicExpFormula M₀ μ₁ μ₂ μ₃ 0 = 1 := by simp [cubicExpFormula_def]
  have heq := TauCeti.eq_linearPropagator_mul (p := fun _ ↦ M₀) continuous_const hderiv (z - s) 0
  have h_const : TauCeti.linearPropagator (fun _ ↦ M₀) z s =
      TauCeti.linearPropagator (fun _ ↦ M₀) (z - s) 0 := by
    simp [TauCeti.linearPropagator_const]
  rw [h_const, heq, h0, mul_one]

/-- Deflated two-parameter propagator $\tilde{\Phi}(z, s) = e^{-\mu (z - s)} \Phi(z, s)$. -/
noncomputable def deflatedPropagator (A : ℝ → Matrix (Fin 3) (Fin 3) ℂ) (μ : ℂ) (z s : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Complex.exp (-μ * ((z - s : ℝ) : ℂ)) • TauCeti.linearPropagator A z s

/-- Definitional unfolding of `deflatedPropagator`. -/
theorem deflatedPropagator_def (A : ℝ → Matrix (Fin 3) (Fin 3) ℂ) (μ : ℂ) (z s : ℝ) :
    deflatedPropagator A μ z s =
      Complex.exp (-μ * ((z - s : ℝ) : ℂ)) • TauCeti.linearPropagator A z s := by rfl

/-- Explicit spectral-gap constant bounding `deflatedPropagator (fun _ ↦ M₀) μ₂ z s` uniformly for
all $s \le z$ whenever $\max(\mathrm{Re}\,\mu_1, \mathrm{Re}\,\mu_3) < \mathrm{Re}\,\mu_2$. -/
noncomputable def cubicDeflatedBound (M₀ : Matrix (Fin 3) (Fin 3) ℂ) (μ₁ μ₂ μ₃ : ℂ) : ℝ :=
  ‖rieszProjTwo M₀ μ₁ μ₂ μ₃‖ +
    (1 + ‖M₀ - μ₁ • 1‖ / (μ₂.re - max μ₁.re μ₃.re)) * ‖1 - rieszProjTwo M₀ μ₁ μ₂ μ₃‖ + 1

/-- Definitional unfolding of `cubicDeflatedBound`. -/
theorem cubicDeflatedBound_def (M₀ : Matrix (Fin 3) (Fin 3) ℂ) (μ₁ μ₂ μ₃ : ℂ) :
    cubicDeflatedBound M₀ μ₁ μ₂ μ₃ =
      ‖rieszProjTwo M₀ μ₁ μ₂ μ₃‖ +
        (1 + ‖M₀ - μ₁ • 1‖ / (μ₂.re - max μ₁.re μ₃.re)) *
          ‖1 - rieszProjTwo M₀ μ₁ μ₂ μ₃‖ + 1 := by rfl

/-- Strict positivity of `cubicDeflatedBound` under $\max(\mathrm{Re}\,\mu_1, \mathrm{Re}\,\mu_3) <
\mathrm{Re}\,\mu_2$. -/
theorem cubicDeflatedBound_pos (M₀ : Matrix (Fin 3) (Fin 3) ℂ) {μ₁ μ₂ μ₃ : ℂ}
    (hgap : max μ₁.re μ₃.re < μ₂.re) :
    0 < cubicDeflatedBound M₀ μ₁ μ₂ μ₃ := by
  rw [cubicDeflatedBound_def]
  have hγ : 0 < μ₂.re - max μ₁.re μ₃.re := sub_pos.mpr hgap
  positivity

private theorem mul_exp_neg_le_inv {γ τ : ℝ} (hγ : 0 < γ) (_hτ : 0 ≤ τ) :
    τ * Real.exp (τ * -γ) ≤ 1 / γ := by
  have h1 : γ * τ ≤ Real.exp (γ * τ) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (γ * τ))
  rw [le_div_iff₀ hγ, show τ * -γ = -(γ * τ) by ring, Real.exp_neg]
  calc
    τ * (Real.exp (γ * τ))⁻¹ * γ = (γ * τ) / Real.exp (γ * τ) := by ring
    _ ≤ 1 := (div_le_one (Real.exp_pos _)).mpr h1

/-- Uniform forward norm bound on $e^{-\mu_2 (z - s)} \Phi_0(z, s)$ for all $s \le z$ when
$\max(\mathrm{Re}\,\mu_1, \mathrm{Re}\,\mu_3) < \mathrm{Re}\,\mu_2$. -/
theorem norm_deflatedPropagator_const_le {M₀ : Matrix (Fin 3) (Fin 3) ℂ} {μ₁ μ₂ μ₃ : ℂ}
    (hcubic : (M₀ - μ₂ • 1) * (M₀ - μ₁ • 1) * (M₀ - μ₃ • 1) = 0)
    (hgap : max μ₁.re μ₃.re < μ₂.re) {z s : ℝ} (hsz : s ≤ z) :
    ‖deflatedPropagator (fun _ ↦ M₀) μ₂ z s‖ ≤ cubicDeflatedBound M₀ μ₁ μ₂ μ₃ := by
  have h21 : μ₂ ≠ μ₁ := fun h ↦ by subst h; exact lt_irrefl _ ((le_max_left _ _).trans_lt hgap)
  have h23 : μ₂ ≠ μ₃ := fun h ↦ by subst h; exact lt_irrefl _ ((le_max_right _ _).trans_lt hgap)
  set P := rieszProjTwo M₀ μ₁ μ₂ μ₃
  set Q := 1 - P
  set τ : ℝ := z - s
  have hτ : 0 ≤ τ := sub_nonneg.mpr hsz
  set γ : ℝ := μ₂.re - max μ₁.re μ₃.re
  have hγ : 0 < γ := sub_pos.mpr hgap
  rw [deflatedPropagator_def, linearPropagator_const_eq_cubicExpFormula hcubic h21 h23 z s,
    cubicExpFormula_def, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  have he1 : Complex.exp (-μ₂ * (τ : ℂ)) * Complex.exp ((τ : ℂ) * μ₂) = 1 := by
    rw [← Complex.exp_add, show -μ₂ * (τ : ℂ) + (τ : ℂ) * μ₂ = 0 by ring, Complex.exp_zero]
  have he2 : ‖Complex.exp (-μ₂ * (τ : ℂ)) * Complex.exp ((τ : ℂ) * μ₁)‖ ≤ 1 := by
    rw [← Complex.exp_add, Complex.norm_exp, Real.exp_le_one_iff]
    rw [show (-μ₂ * (τ : ℂ) + (τ : ℂ) * μ₁).re = τ * (μ₁.re - μ₂.re) by simp; ring]
    exact mul_nonpos_of_nonneg_of_nonpos hτ (by linarith [le_max_left μ₁.re μ₃.re])
  have he3 : ‖Complex.exp (-μ₂ * (τ : ℂ)) * expDivDiff τ μ₁ μ₃‖ ≤ 1 / γ := by
    rw [show -μ₂ * (τ : ℂ) = -(τ : ℂ) * μ₂ by ring, exp_mul_expDivDiff]
    have hmax : max (μ₁ - μ₂).re (μ₃ - μ₂).re = -γ := by
      simp only [Complex.sub_re, γ]
      rcases le_total μ₁.re μ₃.re with hle | hle
      · rw [max_eq_right hle, max_eq_right (by linarith)]; ring
      · rw [max_eq_left hle, max_eq_left (by linarith)]; ring
    exact (norm_expDivDiff_le_of_nonneg hτ _ _).trans
      (by rw [hmax]; exact mul_exp_neg_le_inv hγ hτ)
  change ‖(Complex.exp (-μ₂ * (τ : ℂ)) * Complex.exp ((τ : ℂ) * μ₂)) • P +
      (Complex.exp (-μ₂ * (τ : ℂ)) * Complex.exp ((τ : ℂ) * μ₁)) • Q +
      (Complex.exp (-μ₂ * (τ : ℂ)) * expDivDiff τ μ₁ μ₃) • ((M₀ - μ₁ • 1) * Q)‖ ≤ _
  rw [he1, one_smul, cubicDeflatedBound_def]
  have ht2 : ‖(Complex.exp (-μ₂ * (τ : ℂ)) * Complex.exp ((τ : ℂ) * μ₁)) • Q‖ ≤ 1 * ‖Q‖ := by
    rw [norm_smul]; gcongr
  have ht3 : ‖(Complex.exp (-μ₂ * (τ : ℂ)) * expDivDiff τ μ₁ μ₃) • ((M₀ - μ₁ • 1) * Q)‖ ≤
      (1 / γ) * (‖M₀ - μ₁ • 1‖ * ‖Q‖) := by
    rw [norm_smul]; exact mul_le_mul he3 (norm_mul_le _ _) (norm_nonneg _) (by positivity)
  have htri₁ := norm_add_le
    (P + (Complex.exp (-μ₂ * (τ : ℂ)) * Complex.exp ((τ : ℂ) * μ₁)) • Q)
    ((Complex.exp (-μ₂ * (τ : ℂ)) * expDivDiff τ μ₁ μ₃) • ((M₀ - μ₁ • 1) * Q))
  have htri₂ := norm_add_le P ((Complex.exp (-μ₂ * (τ : ℂ)) * Complex.exp ((τ : ℂ) * μ₁)) • Q)
  have hsum_eq : 1 * ‖Q‖ + (1 / γ) * (‖M₀ - μ₁ • 1‖ * ‖Q‖) =
      (1 + ‖M₀ - μ₁ • 1‖ / γ) * ‖Q‖ := by ring
  linarith

/-- Exponential decay of $(1 - P_2) \Phi_0(z, s)$ for $s \le z$ when
$\max(\mathrm{Re}\,\mu_1, \mathrm{Re}\,\mu_3) < 0 < \mathrm{Re}\,\mu_2$. -/
theorem norm_one_sub_mul_linearPropagator_const_le {M₀ : Matrix (Fin 3) (Fin 3) ℂ}
    {μ₁ μ₂ μ₃ : ℂ} (hcubic : (M₀ - μ₂ • 1) * (M₀ - μ₁ • 1) * (M₀ - μ₃ • 1) = 0)
    (hneg : max μ₁.re μ₃.re < 0) (hpos : 0 < μ₂.re) {z s : ℝ} (hsz : s ≤ z) :
    ‖(1 - rieszProjTwo M₀ μ₁ μ₂ μ₃) * TauCeti.linearPropagator (fun _ ↦ M₀) z s‖ ≤
      (1 + 2 * ‖M₀ - μ₁ • 1‖ / (-max μ₁.re μ₃.re)) * ‖1 - rieszProjTwo M₀ μ₁ μ₂ μ₃‖ *
        Real.exp ((max μ₁.re μ₃.re / 2) * (z - s)) := by
  have h21 : μ₂ ≠ μ₁ := fun h ↦ by subst h; linarith [le_max_left μ₂.re μ₃.re]
  have h23 : μ₂ ≠ μ₃ := fun h ↦ by subst h; linarith [le_max_right μ₁.re μ₂.re]
  set P := rieszProjTwo M₀ μ₁ μ₂ μ₃
  set Q := 1 - P
  have hPP := rieszProjTwo_mul_self hcubic h21 h23
  have hQP : Q * P = 0 := by dsimp [Q]; rw [sub_mul, one_mul, hPP, sub_self]
  have hQQ : Q * Q = Q := by dsimp [Q]; rw [sub_mul, one_mul, mul_sub, mul_one, hPP]; abel
  obtain ⟨hMP, hPM⟩ := mul_rieszProjTwo_eq_smul hcubic
  have hQM : Q * (M₀ - μ₁ • 1) = (M₀ - μ₁ • 1) * Q := by
    dsimp [Q]
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    rw [hMP, hPM]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    ring
  set τ : ℝ := z - s
  have hτ : 0 ≤ τ := sub_nonneg.mpr hsz
  set γ : ℝ := -max μ₁.re μ₃.re
  have hγ : 0 < γ := neg_pos.mpr hneg
  rw [linearPropagator_const_eq_cubicExpFormula hcubic h21 h23 z s, cubicExpFormula_def,
    mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, hQP, hQQ, ← mul_assoc, hQM,
    mul_assoc, hQQ, smul_zero, zero_add]
  have he1 : ‖Complex.exp ((τ : ℂ) * μ₁)‖ ≤ Real.exp (-(γ / 2) * τ) := by
    rw [Complex.norm_exp, show ((τ : ℂ) * μ₁).re = τ * μ₁.re by simp, Real.exp_le_exp]
    have hμ₁ : μ₁.re ≤ -γ := by dsimp [γ]; linarith [le_max_left μ₁.re μ₃.re]
    nlinarith
  have he2 : ‖expDivDiff τ μ₁ μ₃‖ ≤ (2 / γ) * Real.exp (-(γ / 2) * τ) := by
    have hbound := norm_expDivDiff_le_of_nonneg hτ μ₁ μ₃
    have hsplit : τ * max μ₁.re μ₃.re = τ * -(γ / 2) + -(γ / 2) * τ := by dsimp [γ]; ring
    rw [hsplit, Real.exp_add, ← mul_assoc] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right
      (by simpa [div_div_eq_mul_div] using mul_exp_neg_le_inv (half_pos hγ) hτ) (Real.exp_pos _).le)
  have ht1 : ‖Complex.exp ((τ : ℂ) * μ₁) • Q‖ ≤ Real.exp (-(γ / 2) * τ) * ‖Q‖ := by
    rw [norm_smul]; gcongr
  have ht2 : ‖expDivDiff τ μ₁ μ₃ • ((M₀ - μ₁ • 1) * Q)‖ ≤
      (2 / γ) * Real.exp (-(γ / 2) * τ) * (‖M₀ - μ₁ • 1‖ * ‖Q‖) := by
    rw [norm_smul]; exact mul_le_mul he2 (norm_mul_le _ _) (norm_nonneg _) (by positivity)
  have hgoal_eq : (1 + 2 * ‖M₀ - μ₁ • 1‖ / γ) * ‖Q‖ * Real.exp ((max μ₁.re μ₃.re / 2) * τ) =
      Real.exp (-(γ / 2) * τ) * ‖Q‖ +
        (2 / γ) * Real.exp (-(γ / 2) * τ) * (‖M₀ - μ₁ • 1‖ * ‖Q‖) := by
    rw [show max μ₁.re μ₃.re / 2 * τ = -(γ / 2) * τ by dsimp [γ]; ring]; ring
  rw [hgoal_eq]
  exact (norm_add_le _ _).trans (add_le_add ht1 ht2)

/-- Exact left unstable-subspace identity $P_2 \Phi_0(z, u) = e^{(z - u) \mu_2} P_2$. -/
theorem rieszProjTwo_mul_linearPropagator_const {M₀ : Matrix (Fin 3) (Fin 3) ℂ} {μ₁ μ₂ μ₃ : ℂ}
    (hcubic : (M₀ - μ₂ • 1) * (M₀ - μ₁ • 1) * (M₀ - μ₃ • 1) = 0)
    (h21 : μ₂ ≠ μ₁) (h23 : μ₂ ≠ μ₃) (z u : ℝ) :
    rieszProjTwo M₀ μ₁ μ₂ μ₃ * TauCeti.linearPropagator (fun _ ↦ M₀) z u =
      Complex.exp (((z - u : ℝ) : ℂ) * μ₂) • rieszProjTwo M₀ μ₁ μ₂ μ₃ := by
  set P := rieszProjTwo M₀ μ₁ μ₂ μ₃
  have hPP := rieszProjTwo_mul_self hcubic h21 h23
  have hPQ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hPP, sub_self]
  obtain ⟨hMP, hPM⟩ := mul_rieszProjTwo_eq_smul hcubic
  have hPM₁ : P * (M₀ - μ₁ • 1) = (M₀ - μ₁ • 1) * P := by
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    rw [hMP, hPM]
  rw [linearPropagator_const_eq_cubicExpFormula hcubic h21 h23 z u, cubicExpFormula_def,
    mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, hPP, hPQ, ← mul_assoc, hPM₁,
    mul_assoc, hPQ, mul_zero, smul_zero, smul_zero, add_zero, add_zero]

/-! ### 3. Grönwall Bound and Negative-Half-Line Jost Eigenmode (`jostModeNeg`) -/

/-- Finite-horizon Jost shooting approximation $\Phi(z, s) *ᵥ (e^{\mu s} v)$. -/
noncomputable def jostApprox (A : ℝ → Matrix (Fin 3) (Fin 3) ℂ) (μ : ℂ) (v : Fin 3 → ℂ)
    (s z : ℝ) : Fin 3 → ℂ :=
  TauCeti.linearPropagator A z s *ᵥ (Complex.exp (μ * (s : ℂ)) • v)

/-- Definitional unfolding of `jostApprox`. -/
theorem jostApprox_def (A : ℝ → Matrix (Fin 3) (Fin 3) ℂ) (μ : ℂ) (v : Fin 3 → ℂ) (s z : ℝ) :
    jostApprox A μ v s z =
      TauCeti.linearPropagator A z s *ᵥ (Complex.exp (μ * (s : ℂ)) • v) := by rfl

/-- Terminal value $X^-(0) = \lim_{s \to -\infty} \mathrm{jostApprox}(s, 0)$ at $z = 0$. -/
noncomputable def jostTerminalVal (A : ℝ → Matrix (Fin 3) (Fin 3) ℂ) (μ : ℂ)
    (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  limUnder atBot (fun s : ℝ ↦ jostApprox A μ v s 0)

/-- Definitional unfolding of `jostTerminalVal`. -/
theorem jostTerminalVal_def (A : ℝ → Matrix (Fin 3) (Fin 3) ℂ) (μ : ℂ) (v : Fin 3 → ℂ) :
    jostTerminalVal A μ v = limUnder atBot (fun s : ℝ ↦ jostApprox A μ v s 0) := by rfl

/-- Exact asymptotic Levinson–Jost mode $Y_-(z) = \Phi(z, 0) *ᵥ \mathrm{jostTerminalVal}$. -/
noncomputable def jostModeNeg (A : ℝ → Matrix (Fin 3) (Fin 3) ℂ) (μ : ℂ) (v : Fin 3 → ℂ)
    (z : ℝ) : Fin 3 → ℂ :=
  TauCeti.linearPropagator A z 0 *ᵥ jostTerminalVal A μ v

/-- Definitional unfolding of `jostModeNeg`. -/
theorem jostModeNeg_def (A : ℝ → Matrix (Fin 3) (Fin 3) ℂ) (μ : ℂ) (v : Fin 3 → ℂ) (z : ℝ) :
    jostModeNeg A μ v z = TauCeti.linearPropagator A z 0 *ᵥ jostTerminalVal A μ v := by rfl

/-- At $z = 0$, `jostModeNeg A μ v 0 = jostTerminalVal A μ v` whenever $A$ is continuous. -/
theorem jostModeNeg_zero {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ} (hA : Continuous A) (μ : ℂ)
    (v : Fin 3 → ℂ) :
    jostModeNeg A μ v 0 = jostTerminalVal A μ v := by
  rw [jostModeNeg_def, TauCeti.linearPropagator_self hA 0, Matrix.one_mulVec]

/-- **(a) ODE satisfaction**: for continuous $A$, `jostModeNeg A μ v` solves
$Y'(z) = A(z) *ᵥ Y(z)$ everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_jostModeNeg {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ} (hA : Continuous A) (μ : ℂ)
    (v : Fin 3 → ℂ) (z : ℝ) :
    HasDerivAt (jostModeNeg A μ v) (A z *ᵥ jostModeNeg A μ v z) z := by
  have hd := hasDerivAt_mulVec (TauCeti.hasDerivAt_linearPropagator_left hA z 0)
    (hasDerivAt_const z (jostTerminalVal A μ v))
  refine hd.congr_deriv ?_
  rw [jostModeNeg_def, Matrix.mulVec_zero, add_zero, Matrix.mulVec_mulVec]

/-- Uniform Duhamel–Grönwall bound on the deflated propagator: if $A(z) = M_0 + R(z)$ with
$\|R(z)\| \le C_R e^{\beta z}$ for $z \le 0$ ($\beta > 0$) and $\|\tilde{\Phi}_0(z, s)\| \le M$
for $s \le z$, then $\|\tilde{\Phi}(z, s)\| \le M \exp(M C_R / \beta)$ for all $s \le z \le 0$. -/
theorem norm_deflatedPropagator_le {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {M₀ : Matrix (Fin 3) (Fin 3) ℂ} {μ : ℂ} {M C_R β : ℝ}
    (hA : Continuous A) (hM : 0 < M) (hCR : 0 ≤ C_R) (hβ : 0 < β)
    (h0 : ∀ s z, s ≤ z → ‖deflatedPropagator (fun _ ↦ M₀) μ z s‖ ≤ M)
    (hR : ∀ z ≤ 0, ‖A z - M₀‖ ≤ C_R * Real.exp (β * z))
    {s z : ℝ} (hsz : s ≤ z) (hz0 : z ≤ 0) :
    ‖deflatedPropagator A μ z s‖ ≤ M * Real.exp (M * C_R / β) := by
  set u : ℝ → ℝ := fun τ ↦ ‖deflatedPropagator A μ τ s‖
  have hduhamel : ∀ τ ∈ Icc s 0, u τ ≤ M + ∫ σ in s..τ, M * C_R * Real.exp (β * σ) * u σ := by
    rintro τ ⟨hsτ, hτ0⟩
    have hsub := TauCeti.linearPropagator_sub_linearPropagator
      (p := fun _ ↦ M₀) continuous_const hA τ s
    have hR_cont : Continuous fun σ : ℝ ↦
        TauCeti.linearPropagator (fun _ : ℝ ↦ M₀) τ σ * (A σ - M₀) *
          TauCeti.linearPropagator A σ s :=
      (((TauCeti.continuous_linearPropagator continuous_const).comp
        (continuous_const.prodMk continuous_id)).mul (hA.sub continuous_const)).mul
        ((TauCeti.continuous_linearPropagator hA).comp (continuous_id.prodMk continuous_const))
    let cexp : ℂ := Complex.exp (-μ * ((τ - s : ℝ) : ℂ))
    let L : Matrix (Fin 3) (Fin 3) ℂ →L[ℝ] Matrix (Fin 3) (Fin 3) ℂ :=
      { toFun := fun X ↦ cexp • X
        map_add' := fun X Y ↦ smul_add cexp X Y
        map_smul' := fun r X ↦ by simp [smul_comm cexp r]
        cont := continuous_const_smul cexp }
    have hdef_eq : deflatedPropagator A μ τ s = deflatedPropagator (fun _ ↦ M₀) μ τ s +
        ∫ σ in s..τ, deflatedPropagator (fun _ ↦ M₀) μ τ σ * (A σ - M₀) *
          deflatedPropagator A μ σ s := by
      have heq := congrArg L (eq_add_of_sub_eq' hsub)
      have hcomm := L.intervalIntegral_comp_comm (μ := volume) (hR_cont.intervalIntegrable s τ)
      change cexp • TauCeti.linearPropagator A τ s =
        cexp • (TauCeti.linearPropagator (fun _ ↦ M₀) τ s +
          ∫ σ in s..τ, TauCeti.linearPropagator (fun _ ↦ M₀) τ σ * (A σ - M₀) *
            TauCeti.linearPropagator A σ s) at heq
      rw [smul_add] at heq
      change cexp • TauCeti.linearPropagator A τ s =
        cexp • TauCeti.linearPropagator (fun _ ↦ M₀) τ s +
          L (∫ σ in s..τ, TauCeti.linearPropagator (fun _ ↦ M₀) τ σ * (A σ - M₀) *
            TauCeti.linearPropagator A σ s) at heq
      rw [← hcomm] at heq
      refine heq.trans (congrArg _ (intervalIntegral.integral_congr fun σ _ ↦ ?_))
      change cexp • (TauCeti.linearPropagator (fun _ ↦ M₀) τ σ * (A σ - M₀) *
          TauCeti.linearPropagator A σ s) =
        deflatedPropagator (fun _ ↦ M₀) μ τ σ * (A σ - M₀) * deflatedPropagator A μ σ s
      simp only [cexp, deflatedPropagator_def, smul_mul_assoc, mul_smul_comm, smul_smul,
        ← Complex.exp_add]
      congr 1; congr 1; push_cast; ring
    have hg_cont : Continuous fun σ : ℝ ↦ M * C_R * Real.exp (β * σ) * u σ := by
      have hexp : Continuous fun τ : ℝ ↦ Complex.exp (-μ * ((τ - s : ℝ) : ℂ)) := by fun_prop
      have hprop : Continuous fun τ : ℝ ↦ TauCeti.linearPropagator A τ s :=
        (TauCeti.continuous_linearPropagator hA).comp (continuous_id.prodMk continuous_const)
      have hu_cont : Continuous u := (hexp.smul hprop).norm
      exact ((continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul hu_cont)
    have hint_norm : ‖∫ σ in s..τ, deflatedPropagator (fun _ ↦ M₀) μ τ σ * (A σ - M₀) *
          deflatedPropagator A μ σ s‖ ≤ ∫ σ in s..τ, M * C_R * Real.exp (β * σ) * u σ := by
      refine intervalIntegral.norm_integral_le_of_norm_le hsτ ?_
        (hg_cont.intervalIntegrable s τ)
      rw [← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ ⟨_, hστ⟩
      calc
        ‖deflatedPropagator (fun _ ↦ M₀) μ τ σ * (A σ - M₀) * deflatedPropagator A μ σ s‖
          ≤ ‖deflatedPropagator (fun _ ↦ M₀) μ τ σ‖ * ‖A σ - M₀‖ * u σ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ M * (C_R * Real.exp (β * σ)) * u σ := by
            have h1 := h0 σ τ hστ
            have h2 := hR σ (hστ.trans hτ0)
            have hu0 : 0 ≤ u σ := norm_nonneg _
            nlinarith [mul_le_mul h1 h2 (norm_nonneg _) hM.le]
        _ = M * C_R * Real.exp (β * σ) * u σ := by ring
    dsimp [u]
    rw [hdef_eq]
    exact (norm_add_le _ _).trans (add_le_add (h0 s τ hsτ) hint_norm)
  set g : ℝ → ℝ := fun σ ↦ M * C_R * Real.exp (β * σ) * u σ
  have hg_cont : Continuous g := by
    have hexp : Continuous fun τ : ℝ ↦ Complex.exp (-μ * ((τ - s : ℝ) : ℂ)) := by fun_prop
    have hprop : Continuous fun τ : ℝ ↦ TauCeti.linearPropagator A τ s :=
      (TauCeti.continuous_linearPropagator hA).comp (continuous_id.prodMk continuous_const)
    exact ((continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul (hexp.smul hprop).norm)
  set I : ℝ → ℝ := fun τ ↦ M + ∫ σ in s..τ, g σ
  have hI_deriv : ∀ τ, HasDerivAt I (g τ) τ := fun τ ↦ by
    have hi := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable s τ)
      hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
    exact hi.const_add M
  set J : ℝ → ℝ := fun τ ↦ I τ * Real.exp (-(M * C_R / β) * Real.exp (β * τ))
  have hJ_deriv : ∀ τ, HasDerivAt J
      (M * C_R * Real.exp (β * τ) * (u τ - I τ) *
        Real.exp (-(M * C_R / β) * Real.exp (β * τ))) τ := fun τ ↦ by
    have hlin : HasDerivAt (fun x ↦ β * x) β τ := by
      simpa using (hasDerivAt_id' τ).const_mul β
    have hexp1 : HasDerivAt (fun x ↦ Real.exp (β * x)) (Real.exp (β * τ) * β) τ :=
      hlin.exp
    have hexp2 : HasDerivAt (fun x ↦ Real.exp (-(M * C_R / β) * Real.exp (β * x)))
        (Real.exp (-(M * C_R / β) * Real.exp (β * τ)) * (-(M * C_R * Real.exp (β * τ)))) τ := by
      convert (hexp1.const_mul (-(M * C_R / β))).exp using 1
      have hβne : β ≠ 0 := hβ.ne'
      field_simp [hβne]
    convert (hI_deriv τ).mul hexp2 using 1
    dsimp [g]; ring
  have hJ_anti : AntitoneOn J (Icc s 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s 0)
      (fun τ _ ↦ (hJ_deriv τ).continuousAt.continuousWithinAt)
      (fun τ _ ↦ (hJ_deriv τ).differentiableAt.differentiableWithinAt) ?_
    intro τ hτ
    rw [(hJ_deriv τ).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (hduhamel τ (interior_subset hτ)))) (Real.exp_pos _).le
  have hJz : J z ≤ J s := hJ_anti ⟨le_rfl, hsz.trans hz0⟩ ⟨hsz, hz0⟩ hsz
  have hIs : I s = M := by simp [I]
  dsimp [J] at hJz
  rw [hIs] at hJz
  have hIz : I z ≤ M * Real.exp (M * C_R / β * (Real.exp (β * z) - Real.exp (β * s))) := by
    have hmul := mul_le_mul_of_nonneg_right hJz (Real.exp_pos ((M * C_R / β) * Real.exp (β * z))).le
    have h1 : Real.exp (-(M * C_R / β) * Real.exp (β * z)) *
        Real.exp (M * C_R / β * Real.exp (β * z)) = 1 := by
      rw [← Real.exp_add, show -(M * C_R / β) * Real.exp (β * z) +
        M * C_R / β * Real.exp (β * z) = 0 by ring, Real.exp_zero]
    have h2 : M * Real.exp (-(M * C_R / β) * Real.exp (β * s)) *
        Real.exp (M * C_R / β * Real.exp (β * z)) =
        M * Real.exp (M * C_R / β * (Real.exp (β * z) - Real.exp (β * s))) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    linarith [show I z * (Real.exp (-(M * C_R / β) * Real.exp (β * z)) *
      Real.exp (M * C_R / β * Real.exp (β * z))) = I z by rw [h1, mul_one]]
  have hexp_le : Real.exp (β * z) - Real.exp (β * s) ≤ 1 := by
    have h1 : Real.exp (β * z) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ.le hz0)
    linarith [Real.exp_pos (β * s)]
  exact (hduhamel z ⟨hsz, hz0⟩).trans <| hIz.trans <| mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_left hexp_le (show 0 ≤ M * C_R / β by positivity)
      linarith)) hM.le

/-- Derivative of `s ↦ jostApprox A μ v s z` with respect to the initial shooting point $s$. -/
theorem hasDerivAt_jostApprox {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {M₀ : Matrix (Fin 3) (Fin 3) ℂ} {μ : ℂ} {v : Fin 3 → ℂ}
    (hA : Continuous A) (hv : M₀ *ᵥ v = μ • v) (z s : ℝ) :
    HasDerivAt (fun σ ↦ jostApprox A μ v σ z)
      (-(Complex.exp (μ * (z : ℂ)) •
        (deflatedPropagator A μ z s *ᵥ ((A s - M₀) *ᵥ v)))) s := by
  have hid : HasDerivAt (fun σ : ℝ ↦ (σ : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
  have hexp : HasDerivAt (fun σ : ℝ ↦ Complex.exp (μ * (σ : ℂ)) • v)
      ((Complex.exp (μ * (s : ℂ)) * μ) • v) s := by
    have he : HasDerivAt (fun σ : ℝ ↦ Complex.exp (μ * (σ : ℂ)))
        (Complex.exp (μ * (s : ℂ)) * μ) s := by
      simpa using (hid.const_mul μ).cexp
    exact he.smul_const v
  have hd := hasDerivAt_mulVec (TauCeti.hasDerivAt_linearPropagator_right hA z s) hexp
  refine hd.congr_deriv ?_
  have hAs : A s *ᵥ v = μ • v + (A s - M₀) *ᵥ v := by
    rw [Matrix.sub_mulVec, hv, add_sub_cancel]
  rw [Matrix.neg_mulVec, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, hAs, Matrix.mulVec_add,
    Matrix.mulVec_smul, smul_add, deflatedPropagator_def, Matrix.smul_mulVec]
  have h1 : Complex.exp (μ * (z : ℂ)) • (Complex.exp (-μ * ((z - s : ℝ) : ℂ)) •
      (TauCeti.linearPropagator A z s *ᵥ ((A s - M₀) *ᵥ v))) =
      Complex.exp (μ * (s : ℂ)) • (TauCeti.linearPropagator A z s *ᵥ ((A s - M₀) *ᵥ v)) := by
    rw [smul_smul, ← Complex.exp_add]; congr 2; push_cast; ring
  have h2 : (TauCeti.linearPropagator A z s *ᵥ ((Complex.exp (μ * (s : ℂ)) * μ) • v)) =
      (Complex.exp (μ * (s : ℂ)) • (μ • (TauCeti.linearPropagator A z s *ᵥ v))) := by
    rw [Matrix.mulVec_smul, mul_comm, ← smul_smul, smul_comm]
  rw [h1, h2]
  abel

private theorem norm_jostApprox_sub_le {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {M₀ : Matrix (Fin 3) (Fin 3) ℂ} {μ : ℂ} {v : Fin 3 → ℂ} {K C_R β : ℝ}
    (hA : Continuous A) (hv : M₀ *ᵥ v = μ • v) (hK : 0 ≤ K) (hCR : 0 ≤ C_R) (hβ : 0 < β)
    (hdef : ∀ s ≤ 0, ‖deflatedPropagator A μ 0 s‖ ≤ K)
    (hR : ∀ z ≤ 0, ‖A z - M₀‖ ≤ C_R * Real.exp (β * z))
    {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (hs₂ : s₂ ≤ 0) :
    ‖jostApprox A μ v s₂ 0 - jostApprox A μ v s₁ 0‖ ≤
      (K * C_R * ‖v‖ / β) * Real.exp (β * s₂) := by
  have hd : ∀ u ∈ uIcc s₁ s₂, HasDerivAt (fun σ ↦ jostApprox A μ v σ 0)
      (-(deflatedPropagator A μ 0 u *ᵥ ((A u - M₀) *ᵥ v))) u := fun u _ ↦ by
    simpa using hasDerivAt_jostApprox hA hv 0 u
  have hcont : Continuous fun u : ℝ ↦ -(deflatedPropagator A μ 0 u *ᵥ ((A u - M₀) *ᵥ v)) := by
    have hprop : Continuous fun u : ℝ ↦ deflatedPropagator A μ 0 u := by
      have hexp : Continuous fun u : ℝ ↦ Complex.exp (-μ * (((0 : ℝ) - u : ℝ) : ℂ)) := by fun_prop
      exact hexp.smul ((TauCeti.continuous_linearPropagator hA).comp
        (continuous_const.prodMk continuous_id))
    have hRv : Continuous fun u : ℝ ↦ (A u - M₀) *ᵥ v :=
      isBoundedBilinearMap_mulVec_real.continuous.comp
        ((hA.sub continuous_const).prodMk continuous_const)
    exact (isBoundedBilinearMap_mulVec_real.continuous.comp (hprop.prodMk hRv)).neg
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable s₁ s₂)]
  have hg_cont : Continuous fun u : ℝ ↦ (K * C_R * ‖v‖) * Real.exp (β * u) := by fun_prop
  have hint_le : ‖∫ u in s₁..s₂, -(deflatedPropagator A μ 0 u *ᵥ ((A u - M₀) *ᵥ v))‖ ≤
      ∫ u in s₁..s₂, (K * C_R * ‖v‖) * Real.exp (β * u) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hs ?_ (hg_cont.intervalIntegrable s₁ s₂)
    rw [← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u ⟨_, hu₂⟩
    have hu0 : u ≤ 0 := hu₂.trans hs₂
    rw [norm_neg]
    calc
      ‖deflatedPropagator A μ 0 u *ᵥ ((A u - M₀) *ᵥ v)‖
        ≤ ‖deflatedPropagator A μ 0 u‖ * (‖A u - M₀‖ * ‖v‖) :=
          (Matrix.linfty_opNorm_mulVec _ _).trans
            (mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec _ _) (norm_nonneg _))
      _ ≤ K * ((C_R * Real.exp (β * u)) * ‖v‖) :=
          mul_le_mul (hdef u hu0) (mul_le_mul_of_nonneg_right (hR u hu0) (norm_nonneg v))
            (by positivity) hK
      _ = (K * C_R * ‖v‖) * Real.exp (β * u) := by ring
  have hprim : ∀ u ∈ uIcc s₁ s₂,
      HasDerivAt (fun x ↦ (K * C_R * ‖v‖ / β) * Real.exp (β * x))
        ((K * C_R * ‖v‖) * Real.exp (β * u)) u := fun u _ ↦ by
    have hlin : HasDerivAt (fun x ↦ β * x) β u := by simpa using (hasDerivAt_id' u).const_mul β
    convert (hlin.exp).const_mul (K * C_R * ‖v‖ / β) using 1
    have hβne : β ≠ 0 := hβ.ne'
    field_simp [hβne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hg_cont.intervalIntegrable s₁ s₂)]
    at hint_le
  have : 0 ≤ (K * C_R * ‖v‖ / β) * Real.exp (β * s₁) := by positivity
  linarith

/-- **(b) Terminal shooting convergence & quantitative tail bound**: under
$\max(\mathrm{Re}\,\mu_1, \mathrm{Re}\,\mu_3) < \mathrm{Re}\,\mu_2$ and $\|A(z) - M_0\| \le
C_R e^{\beta z}$ on $z \le 0$, `s ↦ jostApprox A μ₂ v s 0` converges as $s \to -\infty$ to
`jostTerminalVal A μ₂ v` with explicit $O(e^{\beta s})$ error bound. -/
theorem tendsto_jostApprox_zero_atBot {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {M₀ : Matrix (Fin 3) (Fin 3) ℂ} {μ₁ μ₂ μ₃ : ℂ} {v : Fin 3 → ℂ} {C_R β : ℝ}
    (hA : Continuous A)
    (hcubic : (M₀ - μ₂ • 1) * (M₀ - μ₁ • 1) * (M₀ - μ₃ • 1) = 0)
    (hgap : max μ₁.re μ₃.re < μ₂.re) (hv : M₀ *ᵥ v = μ₂ • v)
    (hCR : 0 ≤ C_R) (hβ : 0 < β) (hR : ∀ z ≤ 0, ‖A z - M₀‖ ≤ C_R * Real.exp (β * z)) :
    Tendsto (fun s : ℝ ↦ jostApprox A μ₂ v s 0) atBot (𝓝 (jostTerminalVal A μ₂ v)) ∧
    ∀ s ≤ 0, ‖jostApprox A μ₂ v s 0 - jostTerminalVal A μ₂ v‖ ≤
      (cubicDeflatedBound M₀ μ₁ μ₂ μ₃ *
        Real.exp (cubicDeflatedBound M₀ μ₁ μ₂ μ₃ * C_R / β) * C_R * ‖v‖ / β) *
        Real.exp (β * s) := by
  set M := cubicDeflatedBound M₀ μ₁ μ₂ μ₃
  have hM : 0 < M := cubicDeflatedBound_pos M₀ hgap
  set K := M * Real.exp (M * C_R / β)
  have hK : 0 ≤ K := by positivity
  have hdef : ∀ s ≤ 0, ‖deflatedPropagator A μ₂ 0 s‖ ≤ K := fun s hs ↦
    norm_deflatedPropagator_le hA hM hCR hβ
      (fun s' z' hsz' ↦ norm_deflatedPropagator_const_le hcubic hgap hsz') hR hs le_rfl
  set C₀ : ℝ := K * C_R * ‖v‖ / β
  have hcauchy : CauchySeq (fun t : ℝ ↦ jostApprox A μ₂ v (-t) 0) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hlim0 : Tendsto (fun t : ℝ ↦ C₀ * Real.exp (-β * t)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun t : ℝ ↦ t * -β) atTop atBot :=
        tendsto_id.atTop_mul_const_of_neg (by linarith)
      simpa [mul_comm] using (Real.tendsto_exp_atBot.comp hlin).const_mul C₀
    obtain ⟨T, hT0, hTε⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      (hlim0.eventually (gt_mem_nhds (half_pos hε)))).exists
    refine ⟨T, fun m hm n hn ↦ ?_⟩
    have hm_le : ‖jostApprox A μ₂ v (-T) 0 - jostApprox A μ₂ v (-m) 0‖ ≤
        C₀ * Real.exp (-β * T) := by
      simpa [C₀, mul_neg] using norm_jostApprox_sub_le hA hv hK hCR hβ hdef hR
        (neg_le_neg hm) (neg_nonpos.mpr hT0)
    have hn_le : ‖jostApprox A μ₂ v (-T) 0 - jostApprox A μ₂ v (-n) 0‖ ≤
        C₀ * Real.exp (-β * T) := by
      simpa [C₀, mul_neg] using norm_jostApprox_sub_le hA hv hK hCR hβ hdef hR
        (neg_le_neg hn) (neg_nonpos.mpr hT0)
    calc
      dist (jostApprox A μ₂ v (-m) 0) (jostApprox A μ₂ v (-n) 0)
        ≤ dist (jostApprox A μ₂ v (-m) 0) (jostApprox A μ₂ v (-T) 0) +
            dist (jostApprox A μ₂ v (-T) 0) (jostApprox A μ₂ v (-n) 0) := dist_triangle _ _ _
      _ = ‖jostApprox A μ₂ v (-T) 0 - jostApprox A μ₂ v (-m) 0‖ +
            ‖jostApprox A μ₂ v (-T) 0 - jostApprox A μ₂ v (-n) 0‖ := by
          rw [dist_comm, dist_eq_norm, dist_eq_norm]
      _ ≤ C₀ * Real.exp (-β * T) + C₀ * Real.exp (-β * T) := add_le_add hm_le hn_le
      _ < ε / 2 + ε / 2 := add_lt_add hTε hTε
      _ = ε := add_halves ε
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have htend_L : Tendsto (fun s : ℝ ↦ jostApprox A μ₂ v s 0) atBot (𝓝 L) := by
    simpa [Function.comp_def] using hL.comp tendsto_neg_atBot_atTop
  have hterm : jostTerminalVal A μ₂ v = L := htend_L.limUnder_eq
  rw [hterm]
  refine ⟨htend_L, fun s hs ↦ ?_⟩
  refine le_of_tendsto ((tendsto_const_nhds.sub htend_L).norm) ?_
  filter_upwards [eventually_le_atBot s] with σ hσ
  exact norm_jostApprox_sub_le hA hv hK hCR hβ hdef hR hσ hs

/-- Shooting convergence at every spatial coordinate $z \in \mathbb{R}$. -/
theorem tendsto_jostApprox_atBot {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {M₀ : Matrix (Fin 3) (Fin 3) ℂ} {μ₁ μ₂ μ₃ : ℂ} {v : Fin 3 → ℂ} {C_R β : ℝ}
    (hA : Continuous A)
    (hcubic : (M₀ - μ₂ • 1) * (M₀ - μ₁ • 1) * (M₀ - μ₃ • 1) = 0)
    (hgap : max μ₁.re μ₃.re < μ₂.re) (hv : M₀ *ᵥ v = μ₂ • v)
    (hCR : 0 ≤ C_R) (hβ : 0 < β) (hR : ∀ z ≤ 0, ‖A z - M₀‖ ≤ C_R * Real.exp (β * z))
    (z : ℝ) :
    Tendsto (fun s : ℝ ↦ jostApprox A μ₂ v s z) atBot (𝓝 (jostModeNeg A μ₂ v z)) := by
  have h0 := (tendsto_jostApprox_zero_atBot hA hcubic hgap hv hCR hβ hR).1
  have hcocycle : (fun s : ℝ ↦ jostApprox A μ₂ v s z) =
      fun s : ℝ ↦ TauCeti.linearPropagator A z 0 *ᵥ jostApprox A μ₂ v s 0 := by
    ext s
    rw [jostApprox_def, jostApprox_def, Matrix.mulVec_mulVec,
      TauCeti.linearPropagator_mul_linearPropagator hA z 0 s]
  rw [hcocycle, jostModeNeg_def]
  exact ((isBoundedBilinearMap_mulVec_real.isBoundedLinearMap_right
    (TauCeti.linearPropagator A z 0)).continuous.tendsto _).comp h0

/-- **(c) Exact asymptotic eigenvector behavior at $-\infty$**:
$e^{-\mu_2 z} Y_-(z) \to v$ as $z \to -\infty$. -/
theorem tendsto_exp_neg_smul_jostModeNeg_atBot {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {M₀ : Matrix (Fin 3) (Fin 3) ℂ} {μ₁ μ₂ μ₃ : ℂ} {v : Fin 3 → ℂ} {C_R β : ℝ}
    (hA : Continuous A)
    (hcubic : (M₀ - μ₂ • 1) * (M₀ - μ₁ • 1) * (M₀ - μ₃ • 1) = 0)
    (hgap : max μ₁.re μ₃.re < μ₂.re) (hv : M₀ *ᵥ v = μ₂ • v)
    (hCR : 0 ≤ C_R) (hβ : 0 < β) (hR : ∀ z ≤ 0, ‖A z - M₀‖ ≤ C_R * Real.exp (β * z)) :
    Tendsto (fun z : ℝ ↦ Complex.exp (-μ₂ * (z : ℂ)) • jostModeNeg A μ₂ v z) atBot (𝓝 v) := by
  set M := cubicDeflatedBound M₀ μ₁ μ₂ μ₃
  have hM : 0 < M := cubicDeflatedBound_pos M₀ hgap
  set K := M * Real.exp (M * C_R / β)
  have hK : 0 ≤ K := by positivity
  have hdef : ∀ s z, s ≤ z → z ≤ 0 → ‖deflatedPropagator A μ₂ z s‖ ≤ K := fun s z hsz hz0 ↦
    norm_deflatedPropagator_le hA hM hCR hβ
      (fun s' z' hsz' ↦ norm_deflatedPropagator_const_le hcubic hgap hsz') hR hsz hz0
  have hbound : ∀ z : ℝ, z ≤ 0 → ‖Complex.exp (-μ₂ * (z : ℂ)) • jostModeNeg A μ₂ v z - v‖ ≤
      (K * C_R * ‖v‖ / β) * Real.exp (β * z) := by
    intro z hz0
    have htend_s := ((tendsto_jostApprox_atBot hA hcubic hgap hv hCR hβ hR z).const_smul
      (Complex.exp (-μ₂ * (z : ℂ)))).sub_const v
    refine le_of_tendsto htend_s.norm ?_
    filter_upwards [eventually_le_atBot z] with s hs
    have hd : ∀ u ∈ uIcc s z,
        HasDerivAt (fun σ ↦ Complex.exp (-μ₂ * (z : ℂ)) • jostApprox A μ₂ v σ z)
          (-(deflatedPropagator A μ₂ z u *ᵥ ((A u - M₀) *ᵥ v))) u := fun u _ ↦ by
      convert (hasDerivAt_jostApprox hA hv z u).const_smul (Complex.exp (-μ₂ * (z : ℂ))) using 1
      rw [smul_neg, smul_smul, ← Complex.exp_add,
        show -μ₂ * (z : ℂ) + μ₂ * (z : ℂ) = 0 by ring, Complex.exp_zero, one_smul]
    have hzz : Complex.exp (-μ₂ * (z : ℂ)) • jostApprox A μ₂ v z z = v := by
      rw [jostApprox_def, TauCeti.linearPropagator_self hA z, Matrix.one_mulVec, smul_smul,
        ← Complex.exp_add, show -μ₂ * (z : ℂ) + μ₂ * (z : ℂ) = 0 by ring, Complex.exp_zero,
        one_smul]
    have hcont : Continuous fun u : ℝ ↦ -(deflatedPropagator A μ₂ z u *ᵥ ((A u - M₀) *ᵥ v)) := by
      have hprop : Continuous fun u : ℝ ↦ deflatedPropagator A μ₂ z u := by
        have hexp : Continuous fun u : ℝ ↦ Complex.exp (-μ₂ * ((z - u : ℝ) : ℂ)) := by fun_prop
        exact hexp.smul ((TauCeti.continuous_linearPropagator hA).comp
          (continuous_const.prodMk continuous_id))
      have hRv : Continuous fun u : ℝ ↦ (A u - M₀) *ᵥ v :=
        isBoundedBilinearMap_mulVec_real.continuous.comp
          ((hA.sub continuous_const).prodMk continuous_const)
      exact (isBoundedBilinearMap_mulVec_real.continuous.comp (hprop.prodMk hRv)).neg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable s z)
    rw [hzz] at hftc
    rw [show Complex.exp (-μ₂ * (z : ℂ)) • jostApprox A μ₂ v s z - v =
      -(∫ u in s..z, -(deflatedPropagator A μ₂ z u *ᵥ ((A u - M₀) *ᵥ v))) by rw [hftc, neg_sub],
      norm_neg]
    have hg_cont : Continuous fun u : ℝ ↦ (K * C_R * ‖v‖) * Real.exp (β * u) := by fun_prop
    have hint_le : ‖∫ u in s..z, -(deflatedPropagator A μ₂ z u *ᵥ ((A u - M₀) *ᵥ v))‖ ≤
        ∫ u in s..z, (K * C_R * ‖v‖) * Real.exp (β * u) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hs ?_ (hg_cont.intervalIntegrable s z)
      rw [← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u ⟨_, huz⟩
      rw [norm_neg]
      calc
        ‖deflatedPropagator A μ₂ z u *ᵥ ((A u - M₀) *ᵥ v)‖
          ≤ ‖deflatedPropagator A μ₂ z u‖ * (‖A u - M₀‖ * ‖v‖) :=
            (Matrix.linfty_opNorm_mulVec _ _).trans
              (mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec _ _) (norm_nonneg _))
        _ ≤ K * ((C_R * Real.exp (β * u)) * ‖v‖) :=
            mul_le_mul (hdef u z huz hz0)
              (mul_le_mul_of_nonneg_right (hR u (huz.trans hz0)) (norm_nonneg v))
              (by positivity) hK
        _ = (K * C_R * ‖v‖) * Real.exp (β * u) := by ring
    have hprim : ∀ u ∈ uIcc s z,
        HasDerivAt (fun x ↦ (K * C_R * ‖v‖ / β) * Real.exp (β * x))
          ((K * C_R * ‖v‖) * Real.exp (β * u)) u := fun u _ ↦ by
      have hlin : HasDerivAt (fun x ↦ β * x) β u := by simpa using (hasDerivAt_id' u).const_mul β
      convert (hlin.exp).const_mul (K * C_R * ‖v‖ / β) using 1
      have hβne : β ≠ 0 := hβ.ne'
      field_simp [hβne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hg_cont.intervalIntegrable s z)]
      at hint_le
    have : 0 ≤ (K * C_R * ‖v‖ / β) * Real.exp (β * s) := by positivity
    linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun z : ℝ ↦ (K * C_R * ‖v‖ / β) * Real.exp (β * z)) atBot (𝓝 0) := by
    have hlin : Tendsto (fun z : ℝ ↦ z * β) atBot atBot := tendsto_id.atBot_mul_const hβ
    simpa [mul_comm] using (Real.tendsto_exp_atBot.comp hlin).const_mul (K * C_R * ‖v‖ / β)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [eventually_le_atBot (0 : ℝ)] with z hz
  exact hbound z hz

/-- Transition identity on $(-\infty, 0]$: any trajectory satisfying `HasDerivWithinAt Y
(A z *ᵥ Y z) (Set.Iic 0) z` for $z \le 0$ obeys $Y(z) = \Phi(z, s) *ᵥ Y(s)$ for all $z, s \le
0$. -/
theorem eq_linearPropagator_mulVec_of_Iic {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ} (hA : Continuous A)
    {Y : ℝ → Fin 3 → ℂ} (hY : ∀ z ≤ 0, HasDerivWithinAt Y (A z *ᵥ Y z) (Iic 0) z)
    {z s : ℝ} (hz : z ≤ 0) (hs : s ≤ 0) :
    Y z = TauCeti.linearPropagator A z s *ᵥ Y s := by
  set G : ℝ → Fin 3 → ℂ := fun u ↦ TauCeti.linearPropagator A z u *ᵥ Y u
  have hG : ∀ u ∈ Iic (0 : ℝ), HasDerivWithinAt G 0 (Iic 0) u := fun u hu ↦ by
    have hd := hasDerivWithinAt_mulVec
      (TauCeti.hasDerivAt_linearPropagator_right hA z u).hasDerivWithinAt (hY u hu)
    refine hd.congr_deriv ?_
    rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, neg_add_cancel]
  have hS : UniqueDiffOn ℝ (Iic (0 : ℝ)) := uniqueDiffOn_Iic 0
  have heq : G z = G s := (convex_Iic 0).is_const_of_fderivWithin_eq_zero
    (fun u hu ↦ (hG u hu).differentiableWithinAt)
    (fun u hu ↦ by
      rw [(hG u hu).hasFDerivWithinAt.fderivWithin (hS u hu)]
      ext c; simp)
    hz hs
  simpa only [G, TauCeti.linearPropagator_self hA z, Matrix.one_mulVec] using heq

/-- **(d) Uniqueness of the $\mu_2$-asymptotic solution**: if $Y$ solves $Y' = A(z) *ᵥ Y$ on
$(-\infty, 0]$ and $e^{-\mu_2 z} Y(z) \to c \cdot v$ as $z \to -\infty$, then $Y(z) = c \cdot
Y_-(z)$ for all $z \le 0$. -/
theorem eq_smul_jostModeNeg_of_tendsto {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {M₀ : Matrix (Fin 3) (Fin 3) ℂ} {μ₁ μ₂ μ₃ : ℂ} {v : Fin 3 → ℂ} {C_R β : ℝ}
    (hA : Continuous A)
    (hcubic : (M₀ - μ₂ • 1) * (M₀ - μ₁ • 1) * (M₀ - μ₃ • 1) = 0)
    (hgap : max μ₁.re μ₃.re < μ₂.re) (hv : M₀ *ᵥ v = μ₂ • v)
    (hCR : 0 ≤ C_R) (hβ : 0 < β) (hR : ∀ z ≤ 0, ‖A z - M₀‖ ≤ C_R * Real.exp (β * z))
    {Y : ℝ → Fin 3 → ℂ} {c : ℂ}
    (hY : ∀ z ≤ 0, HasDerivWithinAt Y (A z *ᵥ Y z) (Iic 0) z)
    (htend : Tendsto (fun z : ℝ ↦ Complex.exp (-μ₂ * (z : ℂ)) • Y z) atBot (𝓝 (c • v))) :
    ∀ z ≤ 0, Y z = c • jostModeNeg A μ₂ v z := by
  set M := cubicDeflatedBound M₀ μ₁ μ₂ μ₃
  have hM : 0 < M := cubicDeflatedBound_pos M₀ hgap
  set K := M * Real.exp (M * C_R / β)
  have hdef : ∀ s ≤ 0, ‖deflatedPropagator A μ₂ 0 s‖ ≤ K := fun s hs ↦
    norm_deflatedPropagator_le hA hM hCR hβ
      (fun s' z' hsz' ↦ norm_deflatedPropagator_const_le hcubic hgap hsz') hR hs le_rfl
  have hdiff_tend : Tendsto (fun s : ℝ ↦ Y 0 - c • jostApprox A μ₂ v s 0) atBot (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun s : ℝ ↦ K * ‖Complex.exp (-μ₂ * (s : ℂ)) • Y s - c • v‖)
        atBot (𝓝 0) := by
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp htend).const_mul K)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h1
    filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
    rw [sub_zero, eq_linearPropagator_mulVec_of_Iic hA hY le_rfl hs, jostApprox_def]
    have hid : TauCeti.linearPropagator A 0 s *ᵥ Y s -
        c • (TauCeti.linearPropagator A 0 s *ᵥ (Complex.exp (μ₂ * (s : ℂ)) • v)) =
        deflatedPropagator A μ₂ 0 s *ᵥ (Complex.exp (-μ₂ * (s : ℂ)) • Y s - c • v) := by
      rw [deflatedPropagator_def, Matrix.smul_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
        Matrix.mulVec_smul]
      have hexp1 : Complex.exp (-μ₂ * (((0 : ℝ) - s : ℝ) : ℂ)) •
          (Complex.exp (-μ₂ * (s : ℂ)) • (TauCeti.linearPropagator A 0 s *ᵥ Y s)) =
          TauCeti.linearPropagator A 0 s *ᵥ Y s := by
        rw [smul_smul, ← Complex.exp_add,
          show -μ₂ * (((0 : ℝ) - s : ℝ) : ℂ) + -μ₂ * (s : ℂ) = 0 by push_cast; ring,
          Complex.exp_zero, one_smul]
      have hexp2 : Complex.exp (-μ₂ * (((0 : ℝ) - s : ℝ) : ℂ)) = Complex.exp (μ₂ * (s : ℂ)) := by
        congr 1; push_cast; ring
      rw [smul_sub, hexp1, hexp2, Matrix.mulVec_smul, smul_comm c (Complex.exp (μ₂ * (s : ℂ)))]
    rw [hid]
    exact (Matrix.linfty_opNorm_mulVec _ _).trans
      (mul_le_mul_of_nonneg_right (hdef s hs) (norm_nonneg _))
  have hshoot := (tendsto_jostApprox_zero_atBot hA hcubic hgap hv hCR hβ hR).1.const_smul c
  have hY0 : Y 0 = c • jostTerminalVal A μ₂ v := by
    have hlim := hdiff_tend.add hshoot
    simp only [sub_add_cancel, zero_add] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  intro z hz
  rw [eq_linearPropagator_mulVec_of_Iic hA hY hz le_rfl, hY0, Matrix.mulVec_smul, jostModeNeg_def]

/-- **(e) Boundedness uniqueness on $(-\infty, 0]$**: when
$\max(\mathrm{Re}\,\mu_1, \mathrm{Re}\,\mu_3) < 0 < \mathrm{Re}\,\mu_2$, $v \ne 0$, and
$\mathrm{range}(P_2) \subseteq \mathbb{C} \cdot v$, every solution $Y$ on $(-\infty, 0]$ bounded
on $(-\infty, 0]$ is a scalar multiple of `jostModeNeg A μ₂ v`. -/
theorem exists_eq_smul_jostModeNeg_of_bdd {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {M₀ : Matrix (Fin 3) (Fin 3) ℂ} {μ₁ μ₂ μ₃ : ℂ} {v : Fin 3 → ℂ} {C_R β : ℝ}
    (hA : Continuous A)
    (hcubic : (M₀ - μ₂ • 1) * (M₀ - μ₁ • 1) * (M₀ - μ₃ • 1) = 0)
    (hneg : max μ₁.re μ₃.re < 0) (hpos : 0 < μ₂.re)
    (hv : M₀ *ᵥ v = μ₂ • v) (hv_ne : v ≠ 0)
    (hP_span : ∀ w : Fin 3 → ℂ, ∃ c : ℂ, rieszProjTwo M₀ μ₁ μ₂ μ₃ *ᵥ w = c • v)
    (hCR : 0 ≤ C_R) (hβ : 0 < β) (hR : ∀ z ≤ 0, ‖A z - M₀‖ ≤ C_R * Real.exp (β * z))
    {Y : ℝ → Fin 3 → ℂ}
    (hY : ∀ z ≤ 0, HasDerivWithinAt Y (A z *ᵥ Y z) (Iic 0) z)
    (hbdd : ∃ B_Y : ℝ, ∀ z ≤ 0, ‖Y z‖ ≤ B_Y) :
    ∃ c : ℂ, ∀ z ≤ 0, Y z = c • jostModeNeg A μ₂ v z := by
  have hgap : max μ₁.re μ₃.re < μ₂.re := hneg.trans hpos
  have h21 : μ₂ ≠ μ₁ := fun h ↦ by subst h; linarith [le_max_left μ₂.re μ₃.re]
  have h23 : μ₂ ≠ μ₃ := fun h ↦ by subst h; linarith [le_max_right μ₁.re μ₂.re]
  set P := rieszProjTwo M₀ μ₁ μ₂ μ₃
  set Q := 1 - P
  set W := jostModeNeg A μ₂ v
  have hW_asymp := tendsto_exp_neg_smul_jostModeNeg_atBot hA hcubic hgap hv hCR hβ hR
  have hW_bdd : ∃ B_W : ℝ, ∀ z ≤ 0, ‖W z‖ ≤ B_W := by
    obtain ⟨Z₁, hZ₁⟩ := eventually_atBot.mp
      ((tendsto_iff_norm_sub_tendsto_zero.mp hW_asymp).eventually (gt_mem_nhds one_pos))
    have hcontW : Continuous W :=
      continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_jostModeNeg hA μ₂ v z).continuousAt
    obtain ⟨B_comp, hB_comp⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hcontW.continuousOn (s := Icc (min Z₁ 0) 0))
    refine ⟨max B_comp (‖v‖ + 1), fun z hz0 ↦ ?_⟩
    rcases le_total z (min Z₁ 0) with hzZ | hzZ
    · have h1 := hZ₁ z (hzZ.trans (min_le_left _ _))
      have htri := norm_le_norm_sub_add (Complex.exp (-μ₂ * (z : ℂ)) • W z) v
      have hWz : W z = Complex.exp (μ₂ * (z : ℂ)) • (Complex.exp (-μ₂ * (z : ℂ)) • W z) := by
        rw [smul_smul, ← Complex.exp_add, show μ₂ * (z : ℂ) + -μ₂ * (z : ℂ) = 0 by ring,
          Complex.exp_zero, one_smul]
      have hexp_le : ‖Complex.exp (μ₂ * (z : ℂ))‖ ≤ 1 := by
        rw [Complex.norm_exp, Real.exp_le_one_iff,
          show (μ₂ * (z : ℂ)).re = μ₂.re * z by simp]
        exact mul_nonpos_of_nonneg_of_nonpos hpos.le hz0
      have hnorm_eq : ‖W z‖ =
          ‖Complex.exp (μ₂ * (z : ℂ))‖ * ‖Complex.exp (-μ₂ * (z : ℂ)) • W z‖ := by
        conv_lhs => rw [hWz, norm_smul]
      calc
        ‖W z‖ = ‖Complex.exp (μ₂ * (z : ℂ))‖ * ‖Complex.exp (-μ₂ * (z : ℂ)) • W z‖ := hnorm_eq
        _ ≤ 1 * (‖v‖ + 1) := mul_le_mul hexp_le (by linarith) (norm_nonneg _) zero_le_one
        _ ≤ max B_comp (‖v‖ + 1) := by linarith [le_max_right B_comp (‖v‖ + 1)]
    · exact (hB_comp z ⟨hzZ, hz0⟩).trans (le_max_left _ _)
  set C_neg : ℝ := (1 + 2 * ‖M₀ - μ₁ • 1‖ / (-max μ₁.re μ₃.re)) * ‖Q‖
  set γ_neg : ℝ := -max μ₁.re μ₃.re / 2
  have hγ_neg : 0 < γ_neg := by dsimp [γ_neg]; linarith
  have hC_neg : 0 ≤ C_neg := by
    dsimp [C_neg]; have : 0 < -max μ₁.re μ₃.re := by linarith
    positivity
  have hPW_tend : Tendsto (fun z : ℝ ↦ P *ᵥ (Complex.exp (-μ₂ * (z : ℂ)) • W z)) atBot (𝓝 v) := by
    have hPv : P *ᵥ v = v := rieszProjTwo_mulVec_of_eigenvector h21 h23 hv
    have hcontP : Continuous fun y : Fin 3 → ℂ ↦ P *ᵥ y :=
      (isBoundedBilinearMap_mulVec_real.isBoundedLinearMap_right P).continuous
    simpa only [Function.comp_def, hPv] using (hcontP.tendsto v).comp hW_asymp
  have hev_PW : ∀ᶠ z in atBot, P *ᵥ W z ≠ 0 := by
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp hPW_tend).eventually
      (gt_mem_nhds (half_pos hv_pos))] with z hz hPW0
    rw [Matrix.mulVec_smul, hPW0, smul_zero, zero_sub, norm_neg] at hz
    linarith
  have hev_small :
      ∀ᶠ z in atBot, (C_neg / γ_neg + ‖P‖ / μ₂.re) * C_R * Real.exp (β * z) ≤ 1 / 2 := by
    have h0 : Tendsto (fun z : ℝ ↦ (C_neg / γ_neg + ‖P‖ / μ₂.re) * C_R * Real.exp (β * z))
        atBot (𝓝 0) := by
      have hlin : Tendsto (fun z : ℝ ↦ z * β) atBot atBot := tendsto_id.atBot_mul_const hβ
      simpa [mul_comm, mul_assoc] using (Real.tendsto_exp_atBot.comp hlin).const_mul
        ((C_neg / γ_neg + ‖P‖ / μ₂.re) * C_R)
    exact (h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun z hz ↦ hz.le
  obtain ⟨Z, ⟨hZ0, hPW_ne⟩, hZ_small⟩ :=
    (((eventually_le_atBot (0 : ℝ)).and hev_PW).and hev_small).exists
  obtain ⟨α_Z, hα_Z⟩ := hP_span (W Z)
  have hα_ne : α_Z ≠ 0 := fun h0 ↦ hPW_ne (by rw [hα_Z, h0, zero_smul])
  obtain ⟨β_Z, hβ_Z⟩ := hP_span (Y Z)
  set c : ℂ := β_Z / α_Z
  refine ⟨c, ?_⟩
  set D : ℝ → Fin 3 → ℂ := fun u ↦ TauCeti.linearPropagator A u 0 *ᵥ (Y 0 - c • W 0)
  have hD_eq : ∀ u ≤ 0, D u = Y u - c • W u := fun u hu ↦ by
    dsimp [D, W]
    rw [Matrix.mulVec_sub, ← eq_linearPropagator_mulVec_of_Iic hA hY hu le_rfl,
      Matrix.mulVec_smul, jostModeNeg_zero hA, jostModeNeg_def]
  have hD_deriv : ∀ u : ℝ, HasDerivAt D (A u *ᵥ D u) u := fun u ↦ by
    have hd := hasDerivAt_mulVec (TauCeti.hasDerivAt_linearPropagator_left hA u 0)
      (hasDerivAt_const u (Y 0 - c • W 0))
    refine hd.congr_deriv ?_
    rw [Matrix.mulVec_zero, add_zero, Matrix.mulVec_mulVec]
  have hPD_Z : P *ᵥ D Z = 0 := by
    rw [hD_eq Z hZ0, Matrix.mulVec_sub, Matrix.mulVec_smul, hβ_Z, hα_Z, smul_smul,
      div_mul_cancel₀ _ hα_ne, sub_self]
  obtain ⟨B_Y, hB_Y⟩ := hbdd
  obtain ⟨B_W, hB_W⟩ := hW_bdd
  set B_D : ℝ := max (B_Y + ‖c‖ * B_W) 0
  have hD_bdd : ∀ z ≤ 0, ‖D z‖ ≤ B_D := fun z hz0 ↦ by
    rw [hD_eq z hz0]
    have h1 : ‖Y z - c • W z‖ ≤ ‖Y z‖ + ‖c‖ * ‖W z‖ :=
      (norm_sub_le _ _).trans (by rw [norm_smul])
    exact (h1.trans (add_le_add (hB_Y z hz0)
      (mul_le_mul_of_nonneg_left (hB_W z hz0) (norm_nonneg c)))).trans (le_max_left _ _)
  set S : ℝ := sSup ((fun z ↦ ‖D z‖) '' Iic Z)
  have hne_set : ((fun z ↦ ‖D z‖) '' Iic Z).Nonempty := ⟨‖D Z‖, Z, le_rfl, rfl⟩
  have hbdd_set : BddAbove ((fun z ↦ ‖D z‖) '' Iic Z) := by
    refine ⟨B_D, ?_⟩; rintro _ ⟨z, hzZ, rfl⟩; exact hD_bdd z (hzZ.trans hZ0)
  have hS_nonneg : 0 ≤ S := (norm_nonneg (D Z)).trans (le_csSup hbdd_set ⟨Z, le_rfl, rfl⟩)
  have hD_le_S : ∀ z ≤ Z, ‖D z‖ ≤ S := fun z hzZ ↦ le_csSup hbdd_set ⟨z, hzZ, rfl⟩
  have hD_cont : Continuous D := continuous_iff_continuousAt.mpr fun u ↦ (hD_deriv u).continuousAt
  have hg_cont : ∀ z : ℝ, Continuous fun u : ℝ ↦
      TauCeti.linearPropagator (fun _ ↦ M₀) z u *ᵥ ((A u - M₀) *ᵥ D u) := fun z ↦ by
    have hprop : Continuous fun u : ℝ ↦ TauCeti.linearPropagator (fun _ ↦ M₀) z u :=
      (TauCeti.continuous_linearPropagator continuous_const).comp
        (continuous_const.prodMk continuous_id)
    have hRD : Continuous fun u : ℝ ↦ (A u - M₀) *ᵥ D u :=
      isBoundedBilinearMap_mulVec_real.continuous.comp ((hA.sub continuous_const).prodMk hD_cont)
    exact isBoundedBilinearMap_mulVec_real.continuous.comp (hprop.prodMk hRD)
  have hD_duhamel : ∀ z a : ℝ,
      D z = TauCeti.linearPropagator (fun _ ↦ M₀) z a *ᵥ D a +
        ∫ u in a..z, TauCeti.linearPropagator (fun _ ↦ M₀) z u *ᵥ ((A u - M₀) *ᵥ D u) := by
    intro z a
    set H : ℝ → Fin 3 → ℂ := fun u ↦ TauCeti.linearPropagator (fun _ ↦ M₀) z u *ᵥ D u
    have hH_deriv : ∀ u ∈ uIcc a z,
        HasDerivAt H (TauCeti.linearPropagator (fun _ ↦ M₀) z u *ᵥ ((A u - M₀) *ᵥ D u)) u := by
      intro u _
      refine (hasDerivAt_mulVec
        (TauCeti.hasDerivAt_linearPropagator_right continuous_const z u) (hD_deriv u)).congr_deriv
        ?_
      rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.mulVec_sub]
      abel
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv
      ((hg_cont z).intervalIntegrable a z)
    dsimp [H] at hftc
    rw [TauCeti.linearPropagator_self continuous_const z, Matrix.one_mulVec] at hftc
    exact eq_add_of_sub_eq' hftc.symm
  have hS_half : ∀ z ≤ Z, ‖D z‖ ≤ (1 / 2) * S := by
    intro z hzZ
    have hz0 : z ≤ 0 := hzZ.trans hZ0
    have hQD : ‖Q *ᵥ D z‖ ≤ (C_neg / γ_neg) * C_R * Real.exp (β * Z) * S := by
      have hlim0 : Tendsto (fun s : ℝ ↦ C_neg * B_D * Real.exp (-γ_neg * (z - s)) +
          (C_neg / γ_neg) * C_R * Real.exp (β * Z) * S) atBot
          (𝓝 ((C_neg / γ_neg) * C_R * Real.exp (β * Z) * S)) := by
        have hlin : Tendsto (fun s : ℝ ↦ -γ_neg * (z - s)) atBot atBot := by
          have h1 : Tendsto (fun s : ℝ ↦ s * γ_neg) atBot atBot := tendsto_id.atBot_mul_const hγ_neg
          exact (tendsto_atBot_add_const_left atBot (-γ_neg * z) h1).congr fun s ↦ by ring
        simpa using ((Real.tendsto_exp_atBot.comp hlin).const_mul (C_neg * B_D)).add_const _
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim0 ?_
      filter_upwards [eventually_le_atBot z] with s hs
      have hQ_eq : Q *ᵥ D z =
          (Q * TauCeti.linearPropagator (fun _ ↦ M₀) z s) *ᵥ D s +
            ∫ u in s..z,
              (Q * TauCeti.linearPropagator (fun _ ↦ M₀) z u) *ᵥ ((A u - M₀) *ᵥ D u) := by
        rw [hD_duhamel z s, Matrix.mulVec_add, Matrix.mulVec_mulVec,
          mulVec_intervalIntegral Q ((hg_cont z).intervalIntegrable s z)]
        congr 1; refine intervalIntegral.integral_congr fun u _ ↦ ?_; rw [Matrix.mulVec_mulVec]
      rw [hQ_eq]
      have ht1 : ‖(Q * TauCeti.linearPropagator (fun _ ↦ M₀) z s) *ᵥ D s‖ ≤
          C_neg * B_D * Real.exp (-γ_neg * (z - s)) := by
        have h1 := norm_one_sub_mul_linearPropagator_const_le hcubic hneg hpos hs
        have h2 := hD_bdd s (hs.trans hz0)
        rw [show max μ₁.re μ₃.re / 2 * (z - s) = -γ_neg * (z - s) by dsimp [γ_neg]; ring] at h1
        calc
          ‖(Q * TauCeti.linearPropagator (fun _ ↦ M₀) z s) *ᵥ D s‖
            ≤ ‖Q * TauCeti.linearPropagator (fun _ ↦ M₀) z s‖ * ‖D s‖ :=
              Matrix.linfty_opNorm_mulVec _ _
          _ ≤ (C_neg * Real.exp (-γ_neg * (z - s))) * B_D :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = C_neg * B_D * Real.exp (-γ_neg * (z - s)) := by ring
      set C_int : ℝ := C_neg * C_R * Real.exp (β * Z) * S
      have hC_int : 0 ≤ C_int := by positivity
      have hb_cont : Continuous fun u : ℝ ↦ C_int * Real.exp (-γ_neg * (z - u)) := by fun_prop
      have ht2 : ‖∫ u in s..z,
          (Q * TauCeti.linearPropagator (fun _ ↦ M₀) z u) *ᵥ ((A u - M₀) *ᵥ D u)‖ ≤
          ∫ u in s..z, C_int * Real.exp (-γ_neg * (z - u)) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hs ?_ (hb_cont.intervalIntegrable s z)
        rw [← ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u ⟨_, huz⟩
        have huZ : u ≤ Z := huz.trans hzZ
        have h1 := norm_one_sub_mul_linearPropagator_const_le hcubic hneg hpos huz
        rw [show max μ₁.re μ₃.re / 2 * (z - u) = -γ_neg * (z - u) by dsimp [γ_neg]; ring] at h1
        have h2 : ‖(A u - M₀) *ᵥ D u‖ ≤ C_R * Real.exp (β * Z) * S := by
          have hexp_u : Real.exp (β * u) ≤ Real.exp (β * Z) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huZ hβ.le)
          calc
            ‖(A u - M₀) *ᵥ D u‖ ≤ ‖A u - M₀‖ * ‖D u‖ := Matrix.linfty_opNorm_mulVec _ _
            _ ≤ (C_R * Real.exp (β * u)) * S :=
                mul_le_mul (hR u (huZ.trans hZ0)) (hD_le_S u huZ) (norm_nonneg _) (by positivity)
            _ ≤ C_R * Real.exp (β * Z) * S := by gcongr
        calc
          ‖(Q * TauCeti.linearPropagator (fun _ ↦ M₀) z u) *ᵥ ((A u - M₀) *ᵥ D u)‖
            ≤ ‖Q * TauCeti.linearPropagator (fun _ ↦ M₀) z u‖ * ‖(A u - M₀) *ᵥ D u‖ :=
              Matrix.linfty_opNorm_mulVec _ _
          _ ≤ (C_neg * Real.exp (-γ_neg * (z - u))) * (C_R * Real.exp (β * Z) * S) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = C_int * Real.exp (-γ_neg * (z - u)) := by dsimp [C_int]; ring
      have hprim : ∀ u ∈ uIcc s z,
          HasDerivAt (fun x ↦ (C_int / γ_neg) * Real.exp (-γ_neg * (z - x)))
            (C_int * Real.exp (-γ_neg * (z - u))) u := fun u _ ↦ by
        have hlin : HasDerivAt (fun x ↦ -γ_neg * (z - x)) γ_neg u := by
          convert ((hasDerivAt_const u z).sub (hasDerivAt_id' u)).const_mul (-γ_neg) using 1
          ring
        convert (hlin.exp).const_mul (C_int / γ_neg) using 1
        have hγne : γ_neg ≠ 0 := hγ_neg.ne'
        field_simp [hγne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hb_cont.intervalIntegrable s z)]
        at ht2
      have hexp0 : Real.exp (-γ_neg * (z - z)) = 1 := by simp
      rw [hexp0, mul_one] at ht2
      have hpos_rem : 0 ≤ (C_int / γ_neg) * Real.exp (-γ_neg * (z - s)) := by positivity
      have hC_eq : C_int / γ_neg = (C_neg / γ_neg) * C_R * Real.exp (β * Z) * S := by
        dsimp [C_int]; ring
      exact (norm_add_le _ _).trans (by linarith)
    have hPD : ‖P *ᵥ D z‖ ≤ (‖P‖ / μ₂.re) * C_R * Real.exp (β * Z) * S := by
      have hP_eq : P *ᵥ D z =
          -(∫ u in z..Z,
            (P * TauCeti.linearPropagator (fun _ ↦ M₀) z u) *ᵥ ((A u - M₀) *ᵥ D u)) := by
        rw [hD_duhamel z Z, Matrix.mulVec_add, Matrix.mulVec_mulVec,
          rieszProjTwo_mul_linearPropagator_const hcubic h21 h23 z Z, Matrix.smul_mulVec, hPD_Z,
          smul_zero, zero_add, mulVec_intervalIntegral P ((hg_cont z).intervalIntegrable Z z),
          intervalIntegral.integral_symm]
        congr 1; refine intervalIntegral.integral_congr fun u _ ↦ ?_
        rw [Matrix.mulVec_mulVec]
      rw [hP_eq, norm_neg]
      set C_P : ℝ := ‖P‖ * C_R * Real.exp (β * Z) * S
      have hb_cont : Continuous fun u : ℝ ↦ C_P * Real.exp (μ₂.re * (z - u)) := by fun_prop
      have ht : ‖∫ u in z..Z,
          (P * TauCeti.linearPropagator (fun _ ↦ M₀) z u) *ᵥ ((A u - M₀) *ᵥ D u)‖ ≤
          ∫ u in z..Z, C_P * Real.exp (μ₂.re * (z - u)) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hzZ ?_ (hb_cont.intervalIntegrable z Z)
        rw [← ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u ⟨_, huZ⟩
        have h1 : ‖P * TauCeti.linearPropagator (fun _ ↦ M₀) z u‖ =
            Real.exp (μ₂.re * (z - u)) * ‖P‖ := by
          rw [rieszProjTwo_mul_linearPropagator_const hcubic h21 h23 z u, norm_smul,
            Complex.norm_exp, show (((z - u : ℝ) : ℂ) * μ₂).re = μ₂.re * (z - u) by simp; ring]
        have h2 : ‖(A u - M₀) *ᵥ D u‖ ≤ C_R * Real.exp (β * Z) * S := by
          have hexp_u : Real.exp (β * u) ≤ Real.exp (β * Z) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huZ hβ.le)
          calc
            ‖(A u - M₀) *ᵥ D u‖ ≤ ‖A u - M₀‖ * ‖D u‖ := Matrix.linfty_opNorm_mulVec _ _
            _ ≤ (C_R * Real.exp (β * u)) * S :=
                mul_le_mul (hR u (huZ.trans hZ0)) (hD_le_S u huZ) (norm_nonneg _) (by positivity)
            _ ≤ C_R * Real.exp (β * Z) * S := by gcongr
        calc
          ‖(P * TauCeti.linearPropagator (fun _ ↦ M₀) z u) *ᵥ ((A u - M₀) *ᵥ D u)‖
            ≤ ‖P * TauCeti.linearPropagator (fun _ ↦ M₀) z u‖ * ‖(A u - M₀) *ᵥ D u‖ :=
              Matrix.linfty_opNorm_mulVec _ _
          _ ≤ (Real.exp (μ₂.re * (z - u)) * ‖P‖) * (C_R * Real.exp (β * Z) * S) := by
              rw [h1]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = C_P * Real.exp (μ₂.re * (z - u)) := by dsimp [C_P]; ring
      have hprim : ∀ u ∈ uIcc z Z,
          HasDerivAt (fun x ↦ -(C_P / μ₂.re) * Real.exp (μ₂.re * (z - x)))
            (C_P * Real.exp (μ₂.re * (z - u))) u := fun u _ ↦ by
        have hlin : HasDerivAt (fun x ↦ μ₂.re * (z - x)) (-μ₂.re) u := by
          convert ((hasDerivAt_const u z).sub (hasDerivAt_id' u)).const_mul μ₂.re using 1
          ring
        convert (hlin.exp).const_mul (-(C_P / μ₂.re)) using 1
        have hμne : μ₂.re ≠ 0 := hpos.ne'
        field_simp [hμne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hb_cont.intervalIntegrable z Z)]
        at ht
      have hexp0 : Real.exp (μ₂.re * (z - z)) = 1 := by simp
      rw [hexp0, mul_one] at ht
      have hpos_rem : 0 ≤ (C_P / μ₂.re) * Real.exp (μ₂.re * (z - Z)) := by
        have : 0 ≤ C_P := by dsimp [C_P]; positivity
        positivity
      have hC_eq : C_P / μ₂.re = (‖P‖ / μ₂.re) * C_R * Real.exp (β * Z) * S := by
        dsimp [C_P]; ring
      linarith
    have hsplit : D z = P *ᵥ D z + Q *ᵥ D z := by
      dsimp [Q]; rw [Matrix.sub_mulVec, Matrix.one_mulVec, add_sub_cancel]
    rw [hsplit]
    calc
      ‖P *ᵥ D z + Q *ᵥ D z‖ ≤ ‖P *ᵥ D z‖ + ‖Q *ᵥ D z‖ := norm_add_le _ _
      _ ≤ (‖P‖ / μ₂.re) * C_R * Real.exp (β * Z) * S +
            (C_neg / γ_neg) * C_R * Real.exp (β * Z) * S := add_le_add hPD hQD
      _ = ((C_neg / γ_neg + ‖P‖ / μ₂.re) * C_R * Real.exp (β * Z)) * S := by ring
      _ ≤ (1 / 2) * S := mul_le_mul_of_nonneg_right hZ_small hS_nonneg
  have hS_le : S ≤ (1 / 2) * S := csSup_le hne_set (by rintro _ ⟨z, hzZ, rfl⟩; exact hS_half z hzZ)
  have hS0 : S = 0 := by linarith
  have hDZ0 : D Z = 0 := norm_le_zero_iff.mp ((hD_le_S Z le_rfl).trans_eq hS0)
  have hD0 : ∀ z : ℝ, D z = 0 := fun z ↦ by
    have htr : D z = TauCeti.linearPropagator A z Z *ᵥ D Z := by
      dsimp [D]
      rw [Matrix.mulVec_mulVec, TauCeti.linearPropagator_mul_linearPropagator hA z Z 0]
    rw [htr, hDZ0, Matrix.mulVec_zero]
  intro z hz0
  exact sub_eq_zero.mp ((hD_eq z hz0).symm.trans (hD0 z))

private theorem bdd_of_memLp_of_deriv_le {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ} (_hA : Continuous A)
    {C_A : ℝ} (hCA : 0 < C_A) (hA_le : ∀ z ≤ 0, ‖A z‖ ≤ C_A)
    {Y : ℝ → Fin 3 → ℂ} (hY : ∀ z ≤ 0, HasDerivWithinAt Y (A z *ᵥ Y z) (Iic 0) z)
    (hLp : MemLp Y 2 (volume.restrict (Iio 0))) :
    ∃ B_Y : ℝ, ∀ z ≤ 0, ‖Y z‖ ≤ B_Y := by
  have hY_cont : ContinuousOn Y (Iic 0) := fun z hz ↦ (hY z hz).continuousWithinAt
  have hsq_int : IntegrableOn (fun z : ℝ ↦ ‖Y z‖ ^ 2) (Iio 0) volume := by
    have h1 : MemLp (fun z : ℝ ↦ ‖Y z‖ ^ (2 : ℝ)) 1 (volume.restrict (Iio 0)) := by
      simpa using hLp.norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simpa [IntegrableOn] using memLp_one_iff_integrable.mp h1
  set I_tot : ℝ := ∫ z in Iio (0 : ℝ), ‖Y z‖ ^ 2
  have hI_nonneg : 0 ≤ I_tot := setIntegral_nonneg measurableSet_Iio fun _ _ ↦ sq_nonneg _
  have hgron_back : ∀ z ≤ -1, ∀ u ∈ Ioo z (z + 1), ‖Y z‖ ≤ Real.exp C_A * ‖Y u‖ := by
    intro z hz1 u ⟨hzu, huz1⟩
    set G : ℝ → Fin 3 → ℂ := fun t ↦ Y (u - t)
    have hG_cont : ContinuousOn G (Icc 0 (u - z)) := by
      refine hY_cont.comp (continuous_const.sub continuous_id).continuousOn fun t ht ↦ ?_
      change u - t ≤ 0
      linarith [ht.1, ht.2, huz1.le, hz1]
    have hG_deriv : ∀ t ∈ Ico (0 : ℝ) (u - z),
        HasDerivWithinAt G (-(A (u - t) *ᵥ G t)) (Ici t) t := by
      intro t ht
      have hu_neg : u < 0 := by linarith
      have ht0 : 0 ≤ t := ht.1
      have hut_neg : u - t < 0 := by linarith
      have hopen : Iic (0 : ℝ) ∈ 𝓝 (u - t) := Iic_mem_nhds hut_neg
      have hYt := (hY (u - t) hut_neg.le).hasDerivAt hopen
      have hsub : HasDerivAt (fun x : ℝ ↦ u - x) (-1) t := by
        convert (hasDerivAt_const t u).sub (hasDerivAt_id' t) using 1; ring
      have hc : HasDerivAt (fun x : ℝ ↦ Y (u - x)) ((-1 : ℝ) • (A (u - t) *ᵥ Y (u - t))) t :=
        HasDerivAt.scomp t hYt hsub
      convert hc.hasDerivWithinAt using 1
      simp [G]
    have hbound : ∀ t ∈ Ico (0 : ℝ) (u - z), ‖-(A (u - t) *ᵥ G t)‖ ≤ C_A * ‖G t‖ + 0 := by
      intro t ht
      have hu_neg : u < 0 := by linarith
      have ht0 : 0 ≤ t := ht.1
      have hut_le : u - t ≤ 0 := by linarith
      rw [norm_neg, add_zero]
      exact (Matrix.linfty_opNorm_mulVec _ _).trans
        (mul_le_mul_of_nonneg_right (hA_le (u - t) hut_le) (norm_nonneg _))
    have hgb := norm_le_gronwallBound_of_norm_deriv_right_le (K := C_A)
      hG_cont hG_deriv (le_refl ‖G 0‖) hbound (u - z) ⟨sub_nonneg.mpr hzu.le, le_rfl⟩
    rw [gronwallBound_ε0, sub_zero, show G (u - z) = Y z by simp [G], show G 0 = Y u by simp [G]]
      at hgb
    have hexp_le : Real.exp (C_A * (u - z)) ≤ Real.exp C_A :=
      Real.exp_le_exp.mpr (by nlinarith)
    rw [mul_comm] at hgb
    exact hgb.trans (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _))
  obtain ⟨B_comp, hB_comp⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hY_cont.mono (Icc_subset_Iic_self : Icc (-1 : ℝ) 0 ⊆ Iic 0))
  refine ⟨max B_comp (Real.exp C_A * Real.sqrt I_tot), fun z hz0 ↦ ?_⟩
  rcases le_total z (-1) with hz1 | hz1
  · have hsq_le : ∀ u ∈ Ioo z (z + 1), ‖Y z‖ ^ 2 * Real.exp (-2 * C_A) ≤ ‖Y u‖ ^ 2 := by
      intro u hu
      have h1 := hgron_back z hz1 u hu
      have hsq : ‖Y z‖ ^ 2 ≤ (Real.exp C_A * ‖Y u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hmul := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-2 * C_A)).le
      have hcancel : (Real.exp C_A * ‖Y u‖) ^ 2 * Real.exp (-2 * C_A) = ‖Y u‖ ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_comm (Real.exp (2 * C_A)), mul_assoc,
          ← Real.exp_add, show 2 * C_A + -2 * C_A = 0 by ring, Real.exp_zero, mul_one]
      linarith
    have hsub : Ioo z (z + 1) ⊆ Iio 0 := fun u hu ↦ by
      have hu2 : u < z + 1 := hu.2
      change u < 0; linarith
    have hint_sub : IntegrableOn (fun u : ℝ ↦ ‖Y u‖ ^ 2) (Ioo z (z + 1)) volume :=
      hsq_int.mono_set hsub
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ ‖Y z‖ ^ 2 * Real.exp (-2 * C_A))
        (Ioo z (z + 1)) volume := integrableOn_const (by simp)
    have hmono1 := setIntegral_mono_on hconst_int hint_sub measurableSet_Ioo hsq_le
    have hconst_val : ∫ _ in Ioo z (z + 1), ‖Y z‖ ^ 2 * Real.exp (-2 * C_A) =
        ‖Y z‖ ^ 2 * Real.exp (-2 * C_A) := by simp
    have hmono2 : ∫ u in Ioo z (z + 1), ‖Y u‖ ^ 2 ≤ I_tot :=
      setIntegral_mono_set hsq_int (Eventually.of_forall fun u ↦ sq_nonneg ‖Y u‖)
        hsub.eventuallySubset
    rw [hconst_val] at hmono1
    have h1 : ‖Y z‖ ^ 2 * Real.exp (-2 * C_A) ≤ I_tot := hmono1.trans hmono2
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (2 * C_A)).le
    have hc : Real.exp (-2 * C_A) * Real.exp (2 * C_A) = 1 := by
      rw [← Real.exp_add, show -2 * C_A + 2 * C_A = 0 by ring, Real.exp_zero]
    have h3 : ‖Y z‖ ^ 2 ≤ Real.exp (2 * C_A) * I_tot := by
      calc
        ‖Y z‖ ^ 2 = ‖Y z‖ ^ 2 * (Real.exp (-2 * C_A) * Real.exp (2 * C_A)) := by rw [hc, mul_one]
        _ ≤ Real.exp (2 * C_A) * I_tot := by linarith
    have hsq_bound : ‖Y z‖ ^ 2 ≤ (Real.exp C_A * Real.sqrt I_tot) ^ 2 := by
      rwa [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, Real.sq_sqrt hI_nonneg]
    have hnorm_le : ‖Y z‖ ≤ Real.exp C_A * Real.sqrt I_tot := by
      by_contra! hlt
      have hgt : (Real.exp C_A * Real.sqrt I_tot) ^ 2 < ‖Y z‖ ^ 2 :=
        pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
      linarith
    exact hnorm_le.trans (le_max_right _ _)
  · exact (hB_comp z ⟨hz1, hz0⟩).trans (le_max_left _ _)

/-- **$L^2(-\infty, 0)$ uniqueness**: under the same spectral-gap and 1D eigenspace hypotheses,
every solution $Y \in L^2((-\infty, 0))$ of $Y' = A(z) *ᵥ Y$ on $(-\infty, 0]$ is a scalar
multiple of `jostModeNeg A μ₂ v`. -/
theorem exists_eq_smul_jostModeNeg_of_memLp {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {M₀ : Matrix (Fin 3) (Fin 3) ℂ} {μ₁ μ₂ μ₃ : ℂ} {v : Fin 3 → ℂ} {C_R β : ℝ}
    (hA : Continuous A)
    (hcubic : (M₀ - μ₂ • 1) * (M₀ - μ₁ • 1) * (M₀ - μ₃ • 1) = 0)
    (hneg : max μ₁.re μ₃.re < 0) (hpos : 0 < μ₂.re)
    (hv : M₀ *ᵥ v = μ₂ • v) (hv_ne : v ≠ 0)
    (hP_span : ∀ w : Fin 3 → ℂ, ∃ c : ℂ, rieszProjTwo M₀ μ₁ μ₂ μ₃ *ᵥ w = c • v)
    (hCR : 0 ≤ C_R) (hβ : 0 < β) (hR : ∀ z ≤ 0, ‖A z - M₀‖ ≤ C_R * Real.exp (β * z))
    {Y : ℝ → Fin 3 → ℂ}
    (hY : ∀ z ≤ 0, HasDerivWithinAt Y (A z *ᵥ Y z) (Iic 0) z)
    (hLp : MemLp Y 2 (volume.restrict (Iio 0))) :
    ∃ c : ℂ, ∀ z ≤ 0, Y z = c • jostModeNeg A μ₂ v z := by
  set C_A : ℝ := ‖M₀‖ + C_R + 1
  have hCA_pos : 0 < C_A := by positivity
  have hA_le : ∀ z ≤ 0, ‖A z‖ ≤ C_A := fun z hz ↦ by
    have htri := norm_le_norm_sub_add (A z) M₀
    have hexp1 : Real.exp (β * z) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ.le hz)
    have hRz : ‖A z - M₀‖ ≤ C_R :=
      (hR z hz).trans ((mul_le_mul_of_nonneg_left hexp1 hCR).trans_eq (mul_one _))
    dsimp [C_A]; linarith
  exact exists_eq_smul_jostModeNeg_of_bdd hA hcubic hneg hpos hv hv_ne hP_span hCR hβ hR hY
    (bdd_of_memLp_of_deriv_le hA hCA_pos hA_le hY hLp)

end Papers.arxiv_2103_00756

end
