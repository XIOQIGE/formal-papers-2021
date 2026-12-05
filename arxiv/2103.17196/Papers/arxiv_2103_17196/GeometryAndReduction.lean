module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nail A. Gumerov, Ramani Duraiswami,
   "Analytical computation of boundary integrals for the Helmholtz equation in three
   dimensions", arXiv:2103.17196v1, https://arxiv.org/abs/2103.17196. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import Papers.arxiv_2103_17196.AppendixA2

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Helmholtz Boundary Integral Reduction over Flat Polygons

Formalizes Section 1 and Section 1.1 of Nail A. Gumerov and Ramani Duraiswami,
*Analytical computation of boundary integrals for the Helmholtz equation in three dimensions*,
`arXiv:2103.17196v1`
(`BEM_Helmholtz_integrals.tex`, lines 31–198).

## Main declarations

* `Papers.arxiv_2103_17196.helmholtzGreen`: 3D free-space Helmholtz Green's function
  $G_k(\mathbf{r}, \mathbf{r}') =
  \frac{e^{ik|\mathbf{r}-\mathbf{r}'|}}{4\pi |\mathbf{r}-\mathbf{r}'|}$
  of Eq. `(int2)`.
* `Papers.arxiv_2103_17196.radialDivergenceKernel`: planar divergence kernel
  $f_k(\rho; h) = \frac{e^{ikr} - e^{ik|h|}}{4\pi i k \rho^2}$ of Eq. `(2)`.
* `Papers.arxiv_2103_17196.planar_radial_divergence`: proof of the 2D surface divergence
  identity $\nabla_s' \cdot [\boldsymbol{\rho} f_k(\rho; h)] = G_k(\mathbf{r}, \mathbf{r}')$
  of Eq. `(2)`.
* `Papers.arxiv_2103_17196.exactPrimitiveH` & `Papers.arxiv_2103_17196.segmentIntegralI_eq_sub`:
  reduction of edge contour integrals $I_j$ to $H(l_j - x', y', z') - H(-x', y', z')$
  (Eqs. `(3)`–`(4)`).
* `Papers.arxiv_2103_17196.gradHPos`, `Papers.arxiv_2103_17196.gradHNeg`,
  `Papers.arxiv_2103_17196.kernelKPos`, `Papers.arxiv_2103_17196.kernelKNeg`,
  `Papers.arxiv_2103_17196.gradKPos`, `Papers.arxiv_2103_17196.gradKNeg`: layer potential
  primitives for $h \ge 0$ (`(4.1)`–`(4.2)`) and symmetry relations for $h < 0$ (`(4.3)`–`(4.4)`).

## Source correspondence

* `BEM_Helmholtz_integrals.tex`: Eqs. `(int1)`, `(int2)`, `(i1)`,
  `(1)`, `(2)`, `(3)`, `(4)`, `(4.1)`, `(4.2)`, `(4.3)`, and `(4.4)`.

## Formalization notes

None in Section 1–1.1.
-/

public section

namespace Papers.arxiv_2103_17196

open Real InnerProductSpace

/-- 3D Euclidean position vector in $\mathbb{R}^3$. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-! ### Free-space Helmholtz Green's function and collocation sum -/

/-- Free-space Helmholtz Green's function for wavenumber $k \in \mathbb{R}$,
$G_k(\mathbf{r}, \mathbf{r}') =
\frac{e^{ik|\mathbf{r}-\mathbf{r}'|}}{4\pi |\mathbf{r}-\mathbf{r}'|}$
(Eq. `(int2)`). -/
@[expose] noncomputable def helmholtzGreen (k : ℝ) (r r' : Vec3) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (‖r - r'‖ : ℂ)) /
    (4 * (Real.pi : ℂ) * (‖r - r'‖ : ℂ))

theorem helmholtzGreen_def (k : ℝ) (r r' : Vec3) :
    helmholtzGreen k r r' =
      Complex.exp (Complex.I * (k : ℂ) * (‖r - r'‖ : ℂ)) /
        (4 * (Real.pi : ℂ) * (‖r - r'‖ : ℂ)) :=
  rfl

/-- Symmetry $G_k(\mathbf{r}, \mathbf{r}') = G_k(\mathbf{r}', \mathbf{r})$ used in Eq. `(1)`. -/
theorem helmholtzGreen_symm (k : ℝ) (r r' : Vec3) :
    helmholtzGreen k r r' = helmholtzGreen k r' r := by
  simp only [helmholtzGreen, norm_sub_rev]

/-- At $k = 0$, $G_0(\mathbf{r}, \mathbf{r}') = \frac{1}{4\pi|\mathbf{r}-\mathbf{r}'|}$
reduces to the 3D Laplace Green's function. -/
theorem helmholtzGreen_zero_wavenumber (r r' : Vec3) :
    helmholtzGreen 0 r r' = 1 / (4 * (Real.pi : ℂ) * (‖r - r'‖ : ℂ)) := by
  simp [helmholtzGreen]

/-- Modulus $|G_k(\mathbf{r}, \mathbf{r}')| = \frac{1}{4\pi |\mathbf{r}-\mathbf{r}'|}$
for $\mathbf{r} \ne \mathbf{r}'$. -/
theorem norm_helmholtzGreen (k : ℝ) {r r' : Vec3} (hrr : r ≠ r') :
    ‖helmholtzGreen k r r'‖ = 1 / (4 * Real.pi * ‖r - r'‖) := by
  have hnorm_pos : 0 < ‖r - r'‖ := norm_sub_pos_iff.mpr hrr
  rw [helmholtzGreen_def, norm_div]
  have hexp_arg : (Complex.I * (k : ℂ) * (‖r - r'‖ : ℂ)).re = 0 := by simp
  rw [Complex.norm_exp, hexp_arg, Real.exp_zero]
  have hden : ‖(4 : ℂ) * (Real.pi : ℂ) * (‖r - r'‖ : ℂ)‖ = 4 * Real.pi * ‖r - r'‖ := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hnorm_pos.le]
  rw [hden]

/-- Center-panel collocation sum $\sum_{l'=1}^{N} L_{ll'} \sigma_{l'}$ of Eq. `(i1)`
approximating the single-layer potential $L_k[\sigma](\mathbf{r})$ of Eq. `(int1)`. -/
@[expose] def singleLayerPanelApprox {N : ℕ} (L_el : Fin N → ℂ) (σ_el : Fin N → ℂ) : ℂ :=
  ∑ l' : Fin N, L_el l' * σ_el l'

theorem singleLayerPanelApprox_def {N : ℕ} (L_el σ_el : Fin N → ℂ) :
    singleLayerPanelApprox L_el σ_el = ∑ l' : Fin N, L_el l' * σ_el l' :=
  rfl

/-! ### Planar projection and surface divergence identity (Eq. `(2)`) -/

/-- Signed normal projection $h = \mathbf{n} \cdot (\mathbf{r} - \mathbf{r}_0)$
of $\mathbf{r}$ relative to a plane through $\mathbf{r}_0$ with unit normal $\mathbf{n}$
(Eq. `(2)` takes $\mathbf{r}_0 = \mathbf{0}$, so $h = \mathbf{n} \cdot \mathbf{r}$). -/
@[expose] noncomputable def normalHeight (n r r₀ : Vec3) : ℝ :=
  inner ℝ n (r - r₀)

theorem normalHeight_def (n r r₀ : Vec3) :
    normalHeight n r r₀ = inner ℝ n (r - r₀) :=
  rfl

/-- In-plane radial displacement vector
$\boldsymbol{\rho} = (\mathbf{r}' - \mathbf{r}) +
(\mathbf{n} \cdot (\mathbf{r} - \mathbf{r}')) \mathbf{n}$ of Eq. `(2)`. -/
@[expose] noncomputable def inPlaneVec (n r r' : Vec3) : Vec3 :=
  (r' - r) + inner ℝ n (r - r') • n

theorem inPlaneVec_def (n r r' : Vec3) :
    inPlaneVec n r r' = (r' - r) + inner ℝ n (r - r') • n :=
  rfl

/-- When $\mathbf{r}'$ lies on the plane $\mathbf{n} \cdot \mathbf{r}' = 0$,
$\boldsymbol{\rho} = \mathbf{r}' - \mathbf{r} + \mathbf{n} h$ with $h = \mathbf{n} \cdot \mathbf{r}$
as written in Eq. `(2)`. -/
theorem inPlaneVec_eq_of_inner_zero {n r r' : Vec3} (hr' : inner ℝ n r' = 0) :
    inPlaneVec n r r' = (r' - r) + inner ℝ n r • n := by
  simp [inPlaneVec, inner_sub_right, hr']

/-- Orthogonality $\mathbf{n} \cdot \boldsymbol{\rho} = 0$ for any unit normal $\mathbf{n}$. -/
theorem inner_normal_inPlaneVec {n : Vec3} (hn : ‖n‖ = 1) (r r' : Vec3) :
    inner ℝ n (inPlaneVec n r r') = 0 := by
  have hnn : inner ℝ n n = 1 := by
    rw [real_inner_self_eq_norm_sq, hn, one_pow]
  rw [inPlaneVec, inner_add_right, inner_smul_right, hnn, mul_one,
    ← inner_add_right, show (r' - r) + (r - r') = 0 by abel, inner_zero_right]

/-- Pythagorean decomposition $|\mathbf{r} - \mathbf{r}'|^2 = |\boldsymbol{\rho}|^2 + h^2$
of Eq. `(2)`. -/
theorem norm_sub_sq_eq_inPlane_add_height_sq {n : Vec3} (hn : ‖n‖ = 1) (r r' : Vec3) :
    ‖r - r'‖ ^ 2 = ‖inPlaneVec n r r'‖ ^ 2 + inner ℝ n (r - r') ^ 2 := by
  have horth : inner ℝ (inPlaneVec n r r') (inner ℝ n (r - r') • n) = 0 := by
    rw [inner_smul_right, real_inner_comm n (inPlaneVec n r r'), inner_normal_inPlaneVec hn r r',
      mul_zero]
  have hdiff : r' - r = inPlaneVec n r r' - inner ℝ n (r - r') • n := by
    simp [inPlaneVec]
  calc
    ‖r - r'‖ ^ 2 = ‖r' - r‖ ^ 2 := by rw [norm_sub_rev]
    _ = ‖inPlaneVec n r r' - inner ℝ n (r - r') • n‖ ^ 2 := by rw [hdiff]
    _ = ‖inPlaneVec n r r'‖ ^ 2 - 2 * inner ℝ (inPlaneVec n r r') (inner ℝ n (r - r') • n) +
          ‖inner ℝ n (r - r') • n‖ ^ 2 := norm_sub_sq_real _ _
    _ = ‖inPlaneVec n r r'‖ ^ 2 + ‖inner ℝ n (r - r') • n‖ ^ 2 := by
      rw [horth]
      ring
    _ = ‖inPlaneVec n r r'‖ ^ 2 + inner ℝ n (r - r') ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs]

/-- Distance identity $r = |\mathbf{r} - \mathbf{r}'| = \sqrt{\rho^2 + h^2}$ of Eq. `(2)`. -/
theorem norm_sub_eq_sqrt_inPlane_height {n : Vec3} (hn : ‖n‖ = 1) (r r' : Vec3) :
    ‖r - r'‖ = Real.sqrt (‖inPlaneVec n r r'‖ ^ 2 + inner ℝ n (r - r') ^ 2) := by
  rw [← norm_sub_sq_eq_inPlane_add_height_sq hn r r', Real.sqrt_sq (norm_nonneg _)]

/-- Planar divergence kernel
$f_k(\rho; h) = \frac{e^{ik\sqrt{\rho^2 + h^2}} - e^{ik|h|}}{4\pi i k \rho^2}$ of Eq. `(2)`. -/
@[expose] noncomputable def radialDivergenceKernel (k ρ h : ℝ) : ℂ :=
  (Complex.exp (Complex.I * (k : ℂ) * (Real.sqrt (ρ ^ 2 + h ^ 2) : ℂ)) -
      Complex.exp (Complex.I * (k : ℂ) * ((|h| : ℝ) : ℂ))) /
    (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (ρ : ℂ) ^ 2)

theorem radialDivergenceKernel_def (k ρ h : ℝ) :
    radialDivergenceKernel k ρ h =
      (Complex.exp (Complex.I * (k : ℂ) * (Real.sqrt (ρ ^ 2 + h ^ 2) : ℂ)) -
          Complex.exp (Complex.I * (k : ℂ) * ((|h| : ℝ) : ℂ))) /
        (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (ρ : ℂ) ^ 2) :=
  rfl

/-- Partial derivative of $u f_k(\sqrt{u^2 + v^2}; h)$ with respect to the first in-plane
Cartesian coordinate $u$ when $k \ne 0$ and $u^2 + v^2 \ne 0$. -/
theorem hasDerivAt_radialDivergence_fst (k u v h : ℝ) {hk : k ≠ 0} (huv : u ^ 2 + v ^ 2 ≠ 0) :
    HasDerivAt
      (fun t : ℝ ↦ (t : ℂ) * radialDivergenceKernel k (Real.sqrt (t ^ 2 + v ^ 2)) h)
      (let R := Real.sqrt (u ^ 2 + v ^ 2 + h ^ 2)
       let E := Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) -
         Complex.exp (Complex.I * (k : ℂ) * ((|h| : ℝ) : ℂ))
       let C := 4 * (Real.pi : ℂ) * Complex.I * (k : ℂ)
       (E * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2) +
           (u : ℂ) ^ 2 * Complex.I * (k : ℂ) *
             Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
             (((u ^ 2 + v ^ 2) / R : ℝ) : ℂ) -
           2 * (u : ℂ) ^ 2 * E) /
         (C * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2) ^ 2)) u := by
  dsimp only
  have huv_pos : 0 < u ^ 2 + v ^ 2 := by
    rcases lt_or_eq_of_le (add_nonneg (sq_nonneg u) (sq_nonneg v)) with hlt | heq
    · exact hlt
    · exact absurd heq.symm huv
  have hR_pos : 0 < Real.sqrt (u ^ 2 + v ^ 2 + h ^ 2) :=
    Real.sqrt_pos.mpr (by linarith [sq_nonneg h])
  have hR_ne : Real.sqrt (u ^ 2 + v ^ 2 + h ^ 2) ≠ 0 := hR_pos.ne'
  have hfun :
      (fun t : ℝ ↦ (t : ℂ) * radialDivergenceKernel k (Real.sqrt (t ^ 2 + v ^ 2)) h) =
        fun t : ℝ ↦
          ((t : ℂ) *
              (Complex.exp (Complex.I * (k : ℂ) * (Real.sqrt (t ^ 2 + v ^ 2 + h ^ 2) : ℂ)) -
                Complex.exp (Complex.I * (k : ℂ) * ((|h| : ℝ) : ℂ)))) /
            (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((t : ℂ) ^ 2 + (v : ℂ) ^ 2)) := by
    ext t
    rw [radialDivergenceKernel_def]
    have hsq1 : (Real.sqrt (t ^ 2 + v ^ 2) : ℂ) ^ 2 = (t : ℂ) ^ 2 + (v : ℂ) ^ 2 := by
      exact_mod_cast Real.sq_sqrt (by positivity)
    have hsq2 : Real.sqrt (t ^ 2 + v ^ 2) ^ 2 + h ^ 2 = t ^ 2 + v ^ 2 + h ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
    rw [hsq1, hsq2]
    ring
  rw [hfun]
  have hR_deriv :
      HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + v ^ 2 + h ^ 2))
        ((2 * u) / (2 * Real.sqrt (u ^ 2 + v ^ 2 + h ^ 2))) u := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + v ^ 2 + h ^ 2) (2 * u + 0 + 0) u := by
      simpa using ((hasDerivAt_pow 2 u).add_const (v ^ 2)).add_const (h ^ 2)
    have hne : u ^ 2 + v ^ 2 + h ^ 2 ≠ 0 := by linarith [sq_nonneg h]
    simpa using h1.sqrt hne
  have hR_c :
      HasDerivAt (fun t : ℝ ↦ (Real.sqrt (t ^ 2 + v ^ 2 + h ^ 2) : ℂ))
        (((u / Real.sqrt (u ^ 2 + v ^ 2 + h ^ 2) : ℝ) : ℂ)) u := by
    have h1 := hR_deriv.ofReal_comp
    have heq : (2 * u) / (2 * Real.sqrt (u ^ 2 + v ^ 2 + h ^ 2)) =
        u / Real.sqrt (u ^ 2 + v ^ 2 + h ^ 2) := by ring
    rwa [heq] at h1
  have hexp_deriv :
      HasDerivAt
        (fun t : ℝ ↦
          Complex.exp (Complex.I * (k : ℂ) * (Real.sqrt (t ^ 2 + v ^ 2 + h ^ 2) : ℂ)) -
            Complex.exp (Complex.I * (k : ℂ) * ((|h| : ℝ) : ℂ)))
        (Complex.exp (Complex.I * (k : ℂ) * (Real.sqrt (u ^ 2 + v ^ 2 + h ^ 2) : ℂ)) *
          (Complex.I * (k : ℂ) * (((u / Real.sqrt (u ^ 2 + v ^ 2 + h ^ 2) : ℝ) : ℂ)))) u := by
    have hmul := hR_c.const_mul (Complex.I * (k : ℂ))
    exact hmul.cexp.sub_const _
  have hid_c : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 u := by
    simpa using (hasDerivAt_id u).ofReal_comp
  have hnum_deriv := hid_c.fun_mul hexp_deriv
  have hden_deriv :
      HasDerivAt
        (fun t : ℝ ↦ 4 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((t : ℂ) ^ 2 + (v : ℂ) ^ 2))
        (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (2 * (u : ℂ))) u := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2 + (v : ℂ) ^ 2) (2 * (u : ℂ)) u := by
      have hsq : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (u : ℂ) ^ 1 * 1) u :=
        hid_c.pow 2
      simpa using hsq.add_const ((v : ℂ) ^ 2)
    simpa using h1.const_mul (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ))
  have huv_c_ne : (u : ℂ) ^ 2 + (v : ℂ) ^ 2 ≠ 0 := by exact_mod_cast huv
  have hden_ne :
      4 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr hk))
      huv_c_ne
  refine (hnum_deriv.fun_div hden_deriv hden_ne).congr_deriv ?_
  have hR_c_ne : (Real.sqrt (u ^ 2 + v ^ 2 + h ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hR_ne
  push_cast
  field_simp

/-- Partial derivative of $v f_k(\sqrt{u^2 + v^2}; h)$ with respect to the second in-plane
Cartesian coordinate $v$ when $k \ne 0$ and $u^2 + v^2 \ne 0$. -/
theorem hasDerivAt_radialDivergence_snd (k u v h : ℝ) {hk : k ≠ 0} (huv : u ^ 2 + v ^ 2 ≠ 0) :
    HasDerivAt
      (fun t : ℝ ↦ (t : ℂ) * radialDivergenceKernel k (Real.sqrt (u ^ 2 + t ^ 2)) h)
      (let R := Real.sqrt (u ^ 2 + v ^ 2 + h ^ 2)
       let E := Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) -
         Complex.exp (Complex.I * (k : ℂ) * ((|h| : ℝ) : ℂ))
       let C := 4 * (Real.pi : ℂ) * Complex.I * (k : ℂ)
       (E * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2) +
           (v : ℂ) ^ 2 * Complex.I * (k : ℂ) *
             Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
             (((u ^ 2 + v ^ 2) / R : ℝ) : ℂ) -
           2 * (v : ℂ) ^ 2 * E) /
         (C * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2) ^ 2)) v := by
  have hvu : v ^ 2 + u ^ 2 ≠ 0 := by rwa [add_comm]
  have h1 := hasDerivAt_radialDivergence_fst k v u h (hk := hk) hvu
  have hfun :
      (fun t : ℝ ↦ (t : ℂ) * radialDivergenceKernel k (Real.sqrt (t ^ 2 + u ^ 2)) h) =
        fun t : ℝ ↦ (t : ℂ) * radialDivergenceKernel k (Real.sqrt (u ^ 2 + t ^ 2)) h := by
    ext t
    rw [add_comm (t ^ 2) (u ^ 2)]
  rw [hfun] at h1
  refine h1.congr_deriv ?_
  have hR_eq : Real.sqrt (v ^ 2 + u ^ 2 + h ^ 2) = Real.sqrt (u ^ 2 + v ^ 2 + h ^ 2) := by
    ring_nf
  dsimp only
  rw [hR_eq]
  ring

/-- 2D planar divergence identity of Eq. `(2)`:
$\nabla_s' \cdot [\boldsymbol{\rho} f_k(\rho; h)] = \frac{\partial}{\partial u}(u f_k) +
\frac{\partial}{\partial v}(v f_k) =
\frac{e^{ik\sqrt{u^2 + v^2 + h^2}}}{4\pi\sqrt{u^2 + v^2 + h^2}}$
for all $k \ne 0$ and $(u, v) \ne (0, 0)$. -/
theorem planar_radial_divergence (k u v h : ℝ) {hk : k ≠ 0} (huv : u ^ 2 + v ^ 2 ≠ 0) :
    let R := Real.sqrt (u ^ 2 + v ^ 2 + h ^ 2)
    HasDerivAt
        (fun t : ℝ ↦ (t : ℂ) * radialDivergenceKernel k (Real.sqrt (t ^ 2 + v ^ 2)) h)
        (deriv
          (fun t : ℝ ↦ (t : ℂ) * radialDivergenceKernel k (Real.sqrt (t ^ 2 + v ^ 2)) h) u) u ∧
      HasDerivAt
        (fun t : ℝ ↦ (t : ℂ) * radialDivergenceKernel k (Real.sqrt (u ^ 2 + t ^ 2)) h)
        (deriv
          (fun t : ℝ ↦ (t : ℂ) * radialDivergenceKernel k (Real.sqrt (u ^ 2 + t ^ 2)) h) v) v ∧
      deriv (fun t : ℝ ↦ (t : ℂ) * radialDivergenceKernel k (Real.sqrt (t ^ 2 + v ^ 2)) h) u +
        deriv (fun t : ℝ ↦ (t : ℂ) * radialDivergenceKernel k (Real.sqrt (u ^ 2 + t ^ 2)) h) v =
        Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) / (4 * (Real.pi : ℂ) * (R : ℂ)) := by
  dsimp only
  have hf := hasDerivAt_radialDivergence_fst k u v h (hk := hk) huv
  have hg := hasDerivAt_radialDivergence_snd k u v h (hk := hk) huv
  refine ⟨?_, ?_, ?_⟩
  · rwa [hf.deriv]
  · rwa [hg.deriv]
  · rw [hf.deriv, hg.deriv]
    have hR_pos : 0 < Real.sqrt (u ^ 2 + v ^ 2 + h ^ 2) := by
      rw [Real.sqrt_pos]
      rcases lt_or_eq_of_le (add_nonneg (sq_nonneg u) (sq_nonneg v)) with hlt | heq
      · linarith [sq_nonneg h]
      · exact absurd heq.symm huv
    have hR_c_ne : (Real.sqrt (u ^ 2 + v ^ 2 + h ^ 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hR_pos.ne'
    have huv_c_ne : (u : ℂ) ^ 2 + (v : ℂ) ^ 2 ≠ 0 := by exact_mod_cast huv
    have h4 : (4 : ℂ) ≠ 0 := by norm_num
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    push_cast
    field_simp
    ring

/-! ### Local right-hand oriented edge frame and reduction to primitives (Eqs. `(3)`–`(4)`) -/

/-- Unit tangent vector
$\mathbf{i}_x' = \frac{\mathbf{v}_2 - \mathbf{v}_1}{\|\mathbf{v}_2 - \mathbf{v}_1\|}$
along a polygon edge from $\mathbf{v}_1$ to $\mathbf{v}_2$ (lines 129–130). -/
@[expose] noncomputable def edgeTangent (v₁ v₂ : Vec3) : Vec3 :=
  (1 / ‖v₂ - v₁‖) • (v₂ - v₁)

theorem edgeTangent_def (v₁ v₂ : Vec3) :
    edgeTangent v₁ v₂ = (1 / ‖v₂ - v₁‖) • (v₂ - v₁) :=
  rfl

/-- Outward edge normal $\mathbf{i}_z' = \mathbf{n}_j' = \mathbf{i}_x' \times \mathbf{n}$
in the right-hand oriented Euclidean frame $(\mathbf{i}_x', \mathbf{i}_y', \mathbf{i}_z')$
with $\mathbf{i}_y' = \mathbf{n}$ (lines 130–132). -/
@[expose] noncomputable def edgeOutNormal (n v₁ v₂ : Vec3) : Vec3 :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp (edgeTangent v₁ v₂)) (WithLp.ofLp n))

theorem edgeOutNormal_def (n v₁ v₂ : Vec3) :
    edgeOutNormal n v₁ v₂ =
      WithLp.toLp 2 (crossProduct (WithLp.ofLp (edgeTangent v₁ v₂)) (WithLp.ofLp n)) :=
  rfl

/-- Local $x'$-coordinate $x' = \mathbf{i}_x' \cdot (\mathbf{r} - \mathbf{v}_1)$
of the evaluation point $\mathbf{r}$ relative to segment start $\mathbf{v}_1$ (line 127). -/
@[expose] noncomputable def localX (v₁ v₂ r : Vec3) : ℝ :=
  inner ℝ (edgeTangent v₁ v₂) (r - v₁)

theorem localX_def (v₁ v₂ r : Vec3) :
    localX v₁ v₂ r = inner ℝ (edgeTangent v₁ v₂) (r - v₁) :=
  rfl

/-- Signed normal coordinate $h = \mathbf{n} \cdot (\mathbf{r} - \mathbf{v}_1)$
along $\mathbf{i}_y' = \mathbf{n}$ (line 131). -/
@[expose] noncomputable def localH (n v₁ r : Vec3) : ℝ :=
  inner ℝ n (r - v₁)

theorem localH_def (n v₁ r : Vec3) :
    localH n v₁ r = inner ℝ n (r - v₁) :=
  rfl

/-- Non-negative normal distance $y' = |h|$ used in Eqs. `(4)` and `(4.1)`. -/
@[expose] noncomputable def localY' (n v₁ r : Vec3) : ℝ :=
  |localH n v₁ r|

theorem localY'_def (n v₁ r : Vec3) :
    localY' n v₁ r = |localH n v₁ r| :=
  rfl

/-- Local outward-normal coordinate $z' = \mathbf{i}_z' \cdot (\mathbf{r} - \mathbf{v}_1)$
of the evaluation point $\mathbf{r}$ (lines 127, 132). -/
@[expose] noncomputable def localZ' (n v₁ v₂ r : Vec3) : ℝ :=
  inner ℝ (edgeOutNormal n v₁ v₂) (r - v₁)

theorem localZ'_def (n v₁ v₂ r : Vec3) :
    localZ' n v₁ v₂ r = inner ℝ (edgeOutNormal n v₁ v₂) (r - v₁) :=
  rfl

/-- Unit norm $\|\mathbf{i}_x'\| = 1$ for a non-degenerate edge $\mathbf{v}_1 \ne \mathbf{v}_2$. -/
theorem edgeTangent_norm {v₁ v₂ : Vec3} (hv : v₁ ≠ v₂) :
    ‖edgeTangent v₁ v₂‖ = 1 := by
  have hl : 0 < ‖v₂ - v₁‖ := norm_sub_pos_iff.mpr hv.symm
  rw [edgeTangent, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hl),
    one_div_mul_cancel hl.ne']

/-- Orthogonality $\mathbf{n} \cdot \mathbf{i}_x' = 0$ for an edge lying in a plane orthogonal
to $\mathbf{n}$. -/
theorem inner_normal_edgeTangent {n v₁ v₂ : Vec3} (horth : inner ℝ n (v₂ - v₁) = 0) :
    inner ℝ n (edgeTangent v₁ v₂) = 0 := by
  rw [edgeTangent, inner_smul_right, horth, mul_zero]

/-- Orthogonality $\mathbf{i}_z' \cdot \mathbf{i}_x' = 0$ for
$\mathbf{i}_z' = \mathbf{i}_x' \times \mathbf{n}$. -/
theorem inner_edgeOutNormal_edgeTangent (n v₁ v₂ : Vec3) :
    inner ℝ (edgeOutNormal n v₁ v₂) (edgeTangent v₁ v₂) = 0 := by
  rw [edgeOutNormal, PiLp.inner_apply]
  simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, crossProduct,
    LinearMap.mk₂_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  ring

/-- Orthogonality $\mathbf{i}_z' \cdot \mathbf{n} = 0$ for
$\mathbf{i}_z' = \mathbf{i}_x' \times \mathbf{n}$. -/
theorem inner_edgeOutNormal_normal (n v₁ v₂ : Vec3) :
    inner ℝ (edgeOutNormal n v₁ v₂) n = 0 := by
  rw [edgeOutNormal, PiLp.inner_apply]
  simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, crossProduct,
    LinearMap.mk₂_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  ring

/-- Unit norm $\|\mathbf{i}_z'\| = 1$ for an orthonormal pair $(\mathbf{i}_x', \mathbf{n})$. -/
theorem edgeOutNormal_norm {n v₁ v₂ : Vec3} (hn : ‖n‖ = 1) (hv : v₁ ≠ v₂)
    (horth : inner ℝ n (v₂ - v₁) = 0) :
    ‖edgeOutNormal n v₁ v₂‖ = 1 := by
  have hx : inner ℝ (edgeTangent v₁ v₂) (edgeTangent v₁ v₂) = 1 := by
    rw [real_inner_self_eq_norm_sq, edgeTangent_norm hv, one_pow]
  have hy : inner ℝ n n = 1 := by
    rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hxy : inner ℝ (edgeTangent v₁ v₂) n = 0 := by
    rw [real_inner_comm, inner_normal_edgeTangent horth]
  have hz_sq : inner ℝ (edgeOutNormal n v₁ v₂) (edgeOutNormal n v₁ v₂) = 1 := by
    rw [edgeOutNormal, PiLp.inner_apply]
    rw [PiLp.inner_apply] at hx hy hxy
    simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, crossProduct,
      LinearMap.mk₂_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] at hx hy hxy ⊢
    have hid :
        (WithLp.ofLp (edgeTangent v₁ v₂) 0 * WithLp.ofLp (edgeTangent v₁ v₂) 0 +
            WithLp.ofLp (edgeTangent v₁ v₂) 1 * WithLp.ofLp (edgeTangent v₁ v₂) 1 +
            WithLp.ofLp (edgeTangent v₁ v₂) 2 * WithLp.ofLp (edgeTangent v₁ v₂) 2) *
          (WithLp.ofLp n 0 * WithLp.ofLp n 0 + WithLp.ofLp n 1 * WithLp.ofLp n 1 +
            WithLp.ofLp n 2 * WithLp.ofLp n 2) -
        (n.ofLp 0 * (edgeTangent v₁ v₂).ofLp 0 + n.ofLp 1 * (edgeTangent v₁ v₂).ofLp 1 +
            n.ofLp 2 * (edgeTangent v₁ v₂).ofLp 2) ^ 2 =
        ((edgeTangent v₁ v₂).ofLp 1 * n.ofLp 2 - (edgeTangent v₁ v₂).ofLp 2 * n.ofLp 1) *
            ((edgeTangent v₁ v₂).ofLp 1 * n.ofLp 2 - (edgeTangent v₁ v₂).ofLp 2 * n.ofLp 1) +
          (-((edgeTangent v₁ v₂).ofLp 0 * n.ofLp 2) + (edgeTangent v₁ v₂).ofLp 2 * n.ofLp 0) *
            (-((edgeTangent v₁ v₂).ofLp 0 * n.ofLp 2) + (edgeTangent v₁ v₂).ofLp 2 * n.ofLp 0) +
          ((edgeTangent v₁ v₂).ofLp 0 * n.ofLp 1 - (edgeTangent v₁ v₂).ofLp 1 * n.ofLp 0) *
            ((edgeTangent v₁ v₂).ofLp 0 * n.ofLp 1 - (edgeTangent v₁ v₂).ofLp 1 * n.ofLp 0) := by
      ring
    rw [hx, hy, hxy] at hid
    linarith
  have hnorm_sq : ‖edgeOutNormal n v₁ v₂‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, hz_sq]
  nlinarith [norm_nonneg (edgeOutNormal n v₁ v₂)]

/-- Constant normal projection $\mathbf{n}_j' \cdot \boldsymbol{\rho} = -z'$ along the
parametrized edge $\mathbf{r}'(s) = \mathbf{v}_1 + s \mathbf{i}_x'$ (Eqs. `(3)`–`(4)`). -/
theorem inner_edgeOutNormal_inPlaneVec (n v₁ v₂ r : Vec3) (s : ℝ) :
    inner ℝ (edgeOutNormal n v₁ v₂) (inPlaneVec n r (v₁ + s • edgeTangent v₁ v₂)) =
      -localZ' n v₁ v₂ r := by
  rw [inPlaneVec, inner_add_right, inner_smul_right, inner_edgeOutNormal_normal, mul_zero,
    add_zero]
  have hdiff : v₁ + s • edgeTangent v₁ v₂ - r = s • edgeTangent v₁ v₂ - (r - v₁) := by abel
  rw [hdiff, inner_sub_right, inner_smul_right, inner_edgeOutNormal_edgeTangent, mul_zero,
    zero_sub, localZ']

/-- Along $\mathbf{r}'(s) = \mathbf{v}_1 + s \mathbf{i}_x'$, the squared in-plane distance
satisfies $\rho^2 = (s - x')^2 + z'^2$ (Eq. `(4)`). -/
theorem norm_inPlaneVec_segment_sq {n v₁ v₂ : Vec3} (hn : ‖n‖ = 1) (hv : v₁ ≠ v₂)
    (horth : inner ℝ n (v₂ - v₁) = 0) (r : Vec3) (s : ℝ) :
    ‖inPlaneVec n r (v₁ + s • edgeTangent v₁ v₂)‖ ^ 2 =
      (s - localX v₁ v₂ r) ^ 2 + localZ' n v₁ v₂ r ^ 2 := by
  let ex := edgeTangent v₁ v₂
  let ez := edgeOutNormal n v₁ v₂
  let ρ := inPlaneVec n r (v₁ + s • ex)
  have hex_norm : ‖ex‖ = 1 := edgeTangent_norm hv
  have hez_norm : ‖ez‖ = 1 := edgeOutNormal_norm hn hv horth
  have hex_ez : inner ℝ ex ez = 0 := by
    rw [real_inner_comm ez ex]
    exact inner_edgeOutNormal_edgeTangent n v₁ v₂
  have hρ_ex : inner ℝ ex ρ = s - localX v₁ v₂ r := by
    have hdiff : v₁ + s • ex - r = s • ex - (r - v₁) := by abel
    rw [show ρ = inPlaneVec n r (v₁ + s • ex) from rfl, inPlaneVec, inner_add_right,
      inner_smul_right, real_inner_comm n ex, inner_normal_edgeTangent horth, mul_zero,
      add_zero, hdiff, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      hex_norm, one_pow, mul_one, localX]
  have hρ_ez : inner ℝ ez ρ = -localZ' n v₁ v₂ r :=
    inner_edgeOutNormal_inPlaneVec n v₁ v₂ r s
  have hρ_decomp : ρ = (s - localX v₁ v₂ r) • ex + (-localZ' n v₁ v₂ r) • ez := by
    let w := ρ - ((s - localX v₁ v₂ r) • ex + (-localZ' n v₁ v₂ r) • ez)
    have hw_ex : inner ℝ ex w = 0 := by
      rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hex_norm, one_pow, mul_one, hex_ez, mul_zero, add_zero,
        hρ_ex, sub_self]
    have hw_ez : inner ℝ ez w = 0 := by
      rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_comm ex ez, hex_ez, mul_zero, zero_add, real_inner_self_eq_norm_sq,
        hez_norm, one_pow, mul_one, hρ_ez, sub_self]
    have hw_n : inner ℝ n w = 0 := by
      rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_normal_inPlaneVec hn, inner_normal_edgeTangent horth, mul_zero, zero_add,
        real_inner_comm ez n, inner_edgeOutNormal_normal, mul_zero, sub_self]
    have hex_sq : inner ℝ ex ex = 1 := by
      rw [real_inner_self_eq_norm_sq, hex_norm, one_pow]
    have hn_sq : inner ℝ n n = 1 := by
      rw [real_inner_self_eq_norm_sq, hn, one_pow]
    have hex_n : inner ℝ ex n = 0 := by
      rw [real_inner_comm n ex]
      exact inner_normal_edgeTangent horth
    -- By Lagrange's 3D identity, ‖w‖² = (w·ex)² + (w·n)² + (w·(ex×n))² = 0
    have hspan : inner ℝ w w = 0 := by
      rw [PiLp.inner_apply] at *
      simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, ez, edgeOutNormal,
        crossProduct, LinearMap.mk₂_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one] at *
      have hlagrange :
          (WithLp.ofLp w 0 * WithLp.ofLp w 0 + WithLp.ofLp w 1 * WithLp.ofLp w 1 +
              WithLp.ofLp w 2 * WithLp.ofLp w 2) *
            ((WithLp.ofLp ex 0 * WithLp.ofLp ex 0 + WithLp.ofLp ex 1 * WithLp.ofLp ex 1 +
                WithLp.ofLp ex 2 * WithLp.ofLp ex 2) *
              (WithLp.ofLp n 0 * WithLp.ofLp n 0 + WithLp.ofLp n 1 * WithLp.ofLp n 1 +
                WithLp.ofLp n 2 * WithLp.ofLp n 2) -
              (WithLp.ofLp n 0 * WithLp.ofLp ex 0 + WithLp.ofLp n 1 * WithLp.ofLp ex 1 +
                WithLp.ofLp n 2 * WithLp.ofLp ex 2) ^ 2) =
            (WithLp.ofLp w 0 * WithLp.ofLp ex 0 + WithLp.ofLp w 1 * WithLp.ofLp ex 1 +
                WithLp.ofLp w 2 * WithLp.ofLp ex 2) ^ 2 *
              (WithLp.ofLp n 0 * WithLp.ofLp n 0 + WithLp.ofLp n 1 * WithLp.ofLp n 1 +
                WithLp.ofLp n 2 * WithLp.ofLp n 2) +
            (WithLp.ofLp w 0 * WithLp.ofLp n 0 + WithLp.ofLp w 1 * WithLp.ofLp n 1 +
                WithLp.ofLp w 2 * WithLp.ofLp n 2) ^ 2 *
              (WithLp.ofLp ex 0 * WithLp.ofLp ex 0 + WithLp.ofLp ex 1 * WithLp.ofLp ex 1 +
                WithLp.ofLp ex 2 * WithLp.ofLp ex 2) -
            2 * (WithLp.ofLp n 0 * WithLp.ofLp ex 0 + WithLp.ofLp n 1 * WithLp.ofLp ex 1 +
                WithLp.ofLp n 2 * WithLp.ofLp ex 2) *
              (WithLp.ofLp w 0 * WithLp.ofLp ex 0 + WithLp.ofLp w 1 * WithLp.ofLp ex 1 +
                WithLp.ofLp w 2 * WithLp.ofLp ex 2) *
              (WithLp.ofLp w 0 * WithLp.ofLp n 0 + WithLp.ofLp w 1 * WithLp.ofLp n 1 +
                WithLp.ofLp w 2 * WithLp.ofLp n 2) +
            (WithLp.ofLp w 0 *
                ((edgeTangent v₁ v₂).ofLp 1 * n.ofLp 2 - (edgeTangent v₁ v₂).ofLp 2 * n.ofLp 1) +
              WithLp.ofLp w 1 *
                ((edgeTangent v₁ v₂).ofLp 2 * n.ofLp 0 - (edgeTangent v₁ v₂).ofLp 0 * n.ofLp 2) +
              WithLp.ofLp w 2 *
                ((edgeTangent v₁ v₂).ofLp 0 * n.ofLp 1 -
                  (edgeTangent v₁ v₂).ofLp 1 * n.ofLp 0)) ^ 2 := by
        dsimp only [ex]
        ring
      rw [hex_sq, hn_sq, hex_n, hw_ex, hw_ez, hw_n] at hlagrange
      linarith
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hspan)
  have horth_terms :
      inner ℝ ((s - localX v₁ v₂ r) • ex) ((-localZ' n v₁ v₂ r) • ez) = 0 := by
    rw [inner_smul_left, inner_smul_right, hex_ez, mul_zero, mul_zero]
  calc
    ‖ρ‖ ^ 2 = ‖(s - localX v₁ v₂ r) • ex + (-localZ' n v₁ v₂ r) • ez‖ ^ 2 := by
      rw [hρ_decomp]
    _ = ‖(s - localX v₁ v₂ r) • ex‖ ^ 2 +
          2 * inner ℝ ((s - localX v₁ v₂ r) • ex) ((-localZ' n v₁ v₂ r) • ez) +
          ‖(-localZ' n v₁ v₂ r) • ez‖ ^ 2 := norm_add_sq_real _ _
    _ = ‖(s - localX v₁ v₂ r) • ex‖ ^ 2 + ‖(-localZ' n v₁ v₂ r) • ez‖ ^ 2 := by
      rw [horth_terms]
      ring
    _ = (s - localX v₁ v₂ r) ^ 2 + localZ' n v₁ v₂ r ^ 2 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hex_norm, hez_norm,
        mul_one, mul_one, sq_abs, sq_abs]
      ring

/-- Distance identity $\|\mathbf{r} - (\mathbf{v}_1 + s \mathbf{i}_x')\| = r(s - x', y', z')$
along a polygon edge (Eq. `(4)`). -/
theorem norm_sub_segment_eq_r3D {n v₁ v₂ : Vec3} (hn : ‖n‖ = 1) (hv : v₁ ≠ v₂)
    (horth : inner ℝ n (v₂ - v₁) = 0) (r : Vec3) (s : ℝ) :
    ‖r - (v₁ + s • edgeTangent v₁ v₂)‖ =
      r3D (s - localX v₁ v₂ r) (localY' n v₁ r) (localZ' n v₁ v₂ r) := by
  have hh : inner ℝ n (r - (v₁ + s • edgeTangent v₁ v₂)) = localH n v₁ r := by
    have hdiff : r - (v₁ + s • edgeTangent v₁ v₂) = (r - v₁) - s • edgeTangent v₁ v₂ := by abel
    rw [hdiff, inner_sub_right, inner_smul_right, inner_normal_edgeTangent horth, mul_zero,
      sub_zero, localH]
  rw [norm_sub_eq_sqrt_inPlane_height hn, norm_inPlaneVec_segment_sq hn hv horth, hh,
    r3D_def, localY', sq_abs]
  ring_nf

/-! ### Exact line-integral primitive $H(x, y', z')$ and edge reduction (Eqs. `(3)`–`(4)`) -/

/-- Exact line-integral primitive
$H(x, y', z') = \frac{-z'}{4\pi i k} \int_{0}^{x}
\frac{e^{ikr(t, y', z')} - e^{iky'}}{t^2 + z'^2} \, dt$
of Eq. `(4)` (fixed with lower endpoint $0$ so $H(l_j - x', y', z') - H(-x', y', z')$ gives the
exact definite integral over $[-x', l_j - x']$). -/
@[expose] noncomputable def exactPrimitiveH (k x y' z' : ℝ) : ℂ :=
  (-(z' : ℂ) / (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) *
    ∫ t in (0 : ℝ)..x,
      (Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) -
          Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ))) /
        ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)

theorem exactPrimitiveH_def (k x y' z' : ℝ) :
    exactPrimitiveH k x y' z' =
      (-(z' : ℂ) / (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) *
        ∫ t in (0 : ℝ)..x,
          (Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) -
              Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ))) /
            ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2) :=
  rfl

/-- Edge contour integral
$I_j = \int_{0}^{l_j} (\mathbf{n}_j' \cdot \boldsymbol{\rho}(s)) f_k(\rho(s); y') \, ds$
of Eq. `(3)` for a segment of length $l_j$ and local coordinates $(x', y', z')$ with $y' = |h|$. -/
@[expose] noncomputable def segmentIntegralI (k l x' y' z' : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..l,
    (-(z' : ℂ)) * radialDivergenceKernel k (Real.sqrt ((s - x') ^ 2 + z' ^ 2)) y'

theorem segmentIntegralI_def (k l x' y' z' : ℝ) :
    segmentIntegralI k l x' y' z' =
      ∫ s in (0 : ℝ)..l,
        (-(z' : ℂ)) * radialDivergenceKernel k (Real.sqrt ((s - x') ^ 2 + z' ^ 2)) y' :=
  rfl

/-- Fundamental reduction of the segment contour integral $I_j$ to a difference of primitives
$I_j = H(l_j - x', y', z') - H(-x', y', z')$ (Eqs. `(3)` and `(4)`), for $y' \ge 0$ and
$z' \ne 0$. -/
theorem segmentIntegralI_eq_sub (k l x' y' z' : ℝ) (hy : 0 ≤ y') {hz : z' ≠ 0} :
    segmentIntegralI k l x' y' z' =
      exactPrimitiveH k (l - x') y' z' - exactPrimitiveH k (-x') y' z' := by
  rw [segmentIntegralI, exactPrimitiveH, exactPrimitiveH]
  have habs : |y'| = y' := abs_of_nonneg hy
  have hint_eq :
      (fun s : ℝ ↦
        (-(z' : ℂ)) * radialDivergenceKernel k (Real.sqrt ((s - x') ^ 2 + z' ^ 2)) y') =
      fun s : ℝ ↦
        ((-(z' : ℂ) / (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) *
          ((Complex.exp (Complex.I * (k : ℂ) * (r3D (s - x') y' z' : ℂ)) -
              Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ))) /
            (((s - x' : ℝ) : ℂ) ^ 2 + (z' : ℂ) ^ 2))) := by
    ext s
    rw [radialDivergenceKernel_def, habs, r3D_def]
    have hsq1 : (Real.sqrt ((s - x') ^ 2 + z' ^ 2) : ℂ) ^ 2 =
        ((s - x' : ℝ) : ℂ) ^ 2 + (z' : ℂ) ^ 2 := by
      exact_mod_cast Real.sq_sqrt (by positivity)
    have hsq2 : Real.sqrt ((s - x') ^ 2 + z' ^ 2) ^ 2 + y' ^ 2 =
        (s - x') ^ 2 + y' ^ 2 + z' ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      ring
    rw [hsq1, hsq2]
    field_simp
  rw [hint_eq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦
      (Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) -
          Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ))) /
        ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)) x',
    zero_sub]
  let g : ℝ → ℂ := fun t ↦
    (Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) -
        Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ))) /
      ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)
  have hcont_num : Continuous (fun t : ℝ ↦
      Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) -
        Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ))) := by
    have hr_cont : Continuous (fun t : ℝ ↦ (r3D t y' z' : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_r3D_x y' z')
    exact ((continuous_const.mul hr_cont).cexp).sub continuous_const
  have hcont_den : Continuous (fun t : ℝ ↦ (t : ℂ) ^ 2 + (z' : ℂ) ^ 2) := by fun_prop
  have hden_ne : ∀ t : ℝ, (t : ℂ) ^ 2 + (z' : ℂ) ^ 2 ≠ 0 := by
    intro t
    have hreal : t ^ 2 + z' ^ 2 ≠ 0 := by linarith [sq_nonneg t, sq_pos_of_ne_zero hz]
    exact_mod_cast hreal
  have hcont : Continuous g := hcont_num.div hcont_den hden_ne
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (Continuous.intervalIntegrable (μ := MeasureTheory.volume) hcont (-x') 0)
    (Continuous.intervalIntegrable (μ := MeasureTheory.volume) hcont 0 (l - x'))
  have hsymm : (∫ t in (-x')..0, g t) = -∫ t in (0 : ℝ)..(-x'), g t :=
    intervalIntegral.integral_symm 0 (-x')
  have htot : (∫ t in (-x')..(l - x'), g t) =
      (∫ t in (0 : ℝ)..(l - x'), g t) - ∫ t in (0 : ℝ)..(-x'), g t := by
    rw [← hsplit, hsymm]
    ring
  change (-(z' : ℂ) / (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) *
      (∫ t in (-x')..(l - x'), g t) =
    (-(z' : ℂ) / (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) * (∫ t in (0 : ℝ)..(l - x'), g t) -
      (-(z' : ℂ) / (4 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) * (∫ t in (0 : ℝ)..(-x'), g t)
  rw [htot]
  ring

/-- Polygon single-layer integral as the sum of edge integrals $L_{k\Delta} = \sum_{j=1}^{n} I_j$
of Eq. `(3)` and Eq. `(4.1)`. -/
@[expose] noncomputable def polygonSingleLayerIntegral {n : ℕ} (k : ℝ)
    (l x' z' : Fin n → ℝ) (y' : ℝ) : ℂ :=
  ∑ j : Fin n, segmentIntegralI k (l j) (x' j) y' (z' j)

theorem polygonSingleLayerIntegral_def {n : ℕ} (k : ℝ)
    (l x' z' : Fin n → ℝ) (y' : ℝ) :
    polygonSingleLayerIntegral k l x' z' y' =
      ∑ j : Fin n, segmentIntegralI k (l j) (x' j) y' (z' j) :=
  rfl

theorem polygonSingleLayerIntegral_eq_sum_primitives {n : ℕ} (k : ℝ)
    (l x' z' : Fin n → ℝ) (y' : ℝ) (hy : 0 ≤ y') (hz : ∀ j : Fin n, z' j ≠ 0) :
    polygonSingleLayerIntegral k l x' z' y' =
      ∑ j : Fin n,
        (exactPrimitiveH k (l j - x' j) y' (z' j) - exactPrimitiveH k (-x' j) y' (z' j)) := by
  simp only [polygonSingleLayerIntegral]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  exact segmentIntegralI_eq_sub k (l j) (x' j) y' (z' j) hy (hz := hz j)

/-! ### Derivative layer primitives and negative-$h$ symmetry (Eqs. `(4.1)`–`(4.4)`) -/

/-- Complex 3D vector in $\mathbb{C}^3$ for complex-valued layer gradients $\mathbf{L}'$,
$\mathbf{M}'$, $\mathbf{H}'$, and $\mathbf{K}'$. -/
abbrev CVec3 := EuclideanSpace ℂ (Fin 3)

/-- Embedding of a real 3D vector into $\mathbb{C}^3$. -/
@[expose] noncomputable def toCVec3 (v : Vec3) : CVec3 :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ (WithLp.ofLp v i : ℂ))

theorem toCVec3_def (v : Vec3) :
    toCVec3 v = WithLp.toLp 2 (fun i : Fin 3 ↦ (WithLp.ofLp v i : ℂ)) :=
  rfl

/-- Gradient primitive $\mathbf{H}'$ for $h \ge 0$ in Eq. `(4.2)`:
$\mathbf{H}' = -\mathbf{i}_x' \frac{\partial H}{\partial x} +
\mathbf{i}_y' \frac{\partial H}{\partial y'} +
\mathbf{i}_z' \frac{\partial H}{\partial z'}$. -/
@[expose] noncomputable def gradHPos (ex ey ez : Vec3) (dHdx dHdy dHdz : ℂ) : CVec3 :=
  (-dHdx) • toCVec3 ex + dHdy • toCVec3 ey + dHdz • toCVec3 ez

theorem gradHPos_def (ex ey ez : Vec3) (dHdx dHdy dHdz : ℂ) :
    gradHPos ex ey ez dHdx dHdy dHdz =
      (-dHdx) • toCVec3 ex + dHdy • toCVec3 ey + dHdz • toCVec3 ez :=
  rfl

/-- Double-layer scalar primitive $K = -\frac{\partial H}{\partial y'}$ for $h \ge 0$
in Eq. `(4.2)`. -/
@[expose] def kernelKPos (dHdy : ℂ) : ℂ :=
  -dHdy

theorem kernelKPos_def (dHdy : ℂ) : kernelKPos dHdy = -dHdy :=
  rfl

/-- Double-layer gradient primitive $\mathbf{K}'$ for $h \ge 0$ in Eq. `(4.2)`:
$\mathbf{K}' = \mathbf{i}_x' \frac{\partial^2 H}{\partial x \partial y'} -
\mathbf{i}_y' \frac{\partial^2 H}{\partial y'^2} -
\mathbf{i}_z' \frac{\partial^2 H}{\partial z' \partial y'}$. -/
@[expose] noncomputable def gradKPos (ex ey ez : Vec3)
    (d2Hdxdy d2Hdy2 d2Hdzdy : ℂ) : CVec3 :=
  d2Hdxdy • toCVec3 ex - d2Hdy2 • toCVec3 ey - d2Hdzdy • toCVec3 ez

theorem gradKPos_def (ex ey ez : Vec3) (d2Hdxdy d2Hdy2 d2Hdzdy : ℂ) :
    gradKPos ex ey ez d2Hdxdy d2Hdy2 d2Hdzdy =
      d2Hdxdy • toCVec3 ex - d2Hdy2 • toCVec3 ey - d2Hdzdy • toCVec3 ez :=
  rfl

/-- Gradient primitive $\widehat{\mathbf{H}}'$ for $h < 0$ in Eq. `(4.4)`:
$\widehat{\mathbf{H}}' = -\mathbf{i}_x' \frac{\partial H}{\partial x} -
\mathbf{i}_y' \frac{\partial H}{\partial y'} + \mathbf{i}_z' \frac{\partial H}{\partial z'}$. -/
@[expose] noncomputable def gradHNeg (ex ey ez : Vec3) (dHdx dHdy dHdz : ℂ) : CVec3 :=
  (-dHdx) • toCVec3 ex - dHdy • toCVec3 ey + dHdz • toCVec3 ez

theorem gradHNeg_def (ex ey ez : Vec3) (dHdx dHdy dHdz : ℂ) :
    gradHNeg ex ey ez dHdx dHdy dHdz =
      (-dHdx) • toCVec3 ex - dHdy • toCVec3 ey + dHdz • toCVec3 ez :=
  rfl

/-- Double-layer scalar primitive $\widehat{K} = \frac{\partial H}{\partial y'}$ for $h < 0$
in Eq. `(4.4)`. -/
@[expose] def kernelKNeg (dHdy : ℂ) : ℂ :=
  dHdy

theorem kernelKNeg_def (dHdy : ℂ) : kernelKNeg dHdy = dHdy :=
  rfl

/-- Double-layer gradient primitive $\widehat{\mathbf{K}}'$ for $h < 0$ in Eq. `(4.4)`:
$\widehat{\mathbf{K}}' = -\mathbf{i}_x' \frac{\partial^2 H}{\partial x \partial y'} -
\mathbf{i}_y' \frac{\partial^2 H}{\partial y'^2} +
\mathbf{i}_z' \frac{\partial^2 H}{\partial z' \partial y'}$. -/
@[expose] noncomputable def gradKNeg (ex ey ez : Vec3)
    (d2Hdxdy d2Hdy2 d2Hdzdy : ℂ) : CVec3 :=
  (-d2Hdxdy) • toCVec3 ex - d2Hdy2 • toCVec3 ey + d2Hdzdy • toCVec3 ez

theorem gradKNeg_def (ex ey ez : Vec3) (d2Hdxdy d2Hdy2 d2Hdzdy : ℂ) :
    gradKNeg ex ey ez d2Hdxdy d2Hdy2 d2Hdzdy =
      (-d2Hdxdy) • toCVec3 ex - d2Hdy2 • toCVec3 ey + d2Hdzdy • toCVec3 ez :=
  rfl

/-- Segment single-layer gradient contribution $\mathbf{I}_j'$ for $h \ge 0$ in Eq. `(4.1)`. -/
@[expose] noncomputable def segmentGradI'Pos (ex ey ez : Vec3)
    (dHdx₂ dHdy₂ dHdz₂ dHdx₁ dHdy₁ dHdz₁ : ℂ) : CVec3 :=
  gradHPos ex ey ez dHdx₂ dHdy₂ dHdz₂ - gradHPos ex ey ez dHdx₁ dHdy₁ dHdz₁

theorem segmentGradI'Pos_def (ex ey ez : Vec3)
    (dHdx₂ dHdy₂ dHdz₂ dHdx₁ dHdy₁ dHdz₁ : ℂ) :
    segmentGradI'Pos ex ey ez dHdx₂ dHdy₂ dHdz₂ dHdx₁ dHdy₁ dHdz₁ =
      gradHPos ex ey ez dHdx₂ dHdy₂ dHdz₂ - gradHPos ex ey ez dHdx₁ dHdy₁ dHdz₁ :=
  rfl

/-- Segment double-layer contribution $J_j$ for $h \ge 0$ in Eq. `(4.1)`. -/
@[expose] def segmentJPos (dHdy₂ dHdy₁ : ℂ) : ℂ :=
  kernelKPos dHdy₂ - kernelKPos dHdy₁

theorem segmentJPos_def (dHdy₂ dHdy₁ : ℂ) :
    segmentJPos dHdy₂ dHdy₁ = kernelKPos dHdy₂ - kernelKPos dHdy₁ :=
  rfl

/-- Segment double-layer gradient contribution $\mathbf{J}_j'$ for $h \ge 0$ in Eq. `(4.1)`. -/
@[expose] noncomputable def segmentGradJ'Pos (ex ey ez : Vec3)
    (d2Hdxdy₂ d2Hdy2₂ d2Hdzdy₂ d2Hdxdy₁ d2Hdy2₁ d2Hdzdy₁ : ℂ) : CVec3 :=
  gradKPos ex ey ez d2Hdxdy₂ d2Hdy2₂ d2Hdzdy₂ - gradKPos ex ey ez d2Hdxdy₁ d2Hdy2₁ d2Hdzdy₁

theorem segmentGradJ'Pos_def (ex ey ez : Vec3)
    (d2Hdxdy₂ d2Hdy2₂ d2Hdzdy₂ d2Hdxdy₁ d2Hdy2₁ d2Hdzdy₁ : ℂ) :
    segmentGradJ'Pos ex ey ez d2Hdxdy₂ d2Hdy2₂ d2Hdzdy₂ d2Hdxdy₁ d2Hdy2₁ d2Hdzdy₁ =
      gradKPos ex ey ez d2Hdxdy₂ d2Hdy2₂ d2Hdzdy₂ -
        gradKPos ex ey ez d2Hdxdy₁ d2Hdy2₁ d2Hdzdy₁ :=
  rfl

/-- Segment single-layer gradient contribution $\mathbf{I}_j'$ for $h < 0$ in Eq. `(4.3)`. -/
@[expose] noncomputable def segmentGradI'Neg (ex ey ez : Vec3)
    (dHdx₂ dHdy₂ dHdz₂ dHdx₁ dHdy₁ dHdz₁ : ℂ) : CVec3 :=
  gradHNeg ex ey ez dHdx₂ dHdy₂ dHdz₂ - gradHNeg ex ey ez dHdx₁ dHdy₁ dHdz₁

theorem segmentGradI'Neg_def (ex ey ez : Vec3)
    (dHdx₂ dHdy₂ dHdz₂ dHdx₁ dHdy₁ dHdz₁ : ℂ) :
    segmentGradI'Neg ex ey ez dHdx₂ dHdy₂ dHdz₂ dHdx₁ dHdy₁ dHdz₁ =
      gradHNeg ex ey ez dHdx₂ dHdy₂ dHdz₂ - gradHNeg ex ey ez dHdx₁ dHdy₁ dHdz₁ :=
  rfl

/-- Segment double-layer contribution $J_j$ for $h < 0$ in Eq. `(4.3)`. -/
@[expose] def segmentJNeg (dHdy₂ dHdy₁ : ℂ) : ℂ :=
  kernelKNeg dHdy₂ - kernelKNeg dHdy₁

theorem segmentJNeg_def (dHdy₂ dHdy₁ : ℂ) :
    segmentJNeg dHdy₂ dHdy₁ = kernelKNeg dHdy₂ - kernelKNeg dHdy₁ :=
  rfl

/-- Segment double-layer gradient contribution $\mathbf{J}_j'$ for $h < 0$ in Eq. `(4.3)`. -/
@[expose] noncomputable def segmentGradJ'Neg (ex ey ez : Vec3)
    (d2Hdxdy₂ d2Hdy2₂ d2Hdzdy₂ d2Hdxdy₁ d2Hdy2₁ d2Hdzdy₁ : ℂ) : CVec3 :=
  gradKNeg ex ey ez d2Hdxdy₂ d2Hdy2₂ d2Hdzdy₂ - gradKNeg ex ey ez d2Hdxdy₁ d2Hdy2₁ d2Hdzdy₁

theorem segmentGradJ'Neg_def (ex ey ez : Vec3)
    (d2Hdxdy₂ d2Hdy2₂ d2Hdzdy₂ d2Hdxdy₁ d2Hdy2₁ d2Hdzdy₁ : ℂ) :
    segmentGradJ'Neg ex ey ez d2Hdxdy₂ d2Hdy2₂ d2Hdzdy₂ d2Hdxdy₁ d2Hdy2₁ d2Hdzdy₁ =
      gradKNeg ex ey ez d2Hdxdy₂ d2Hdy2₂ d2Hdzdy₂ -
        gradKNeg ex ey ez d2Hdxdy₁ d2Hdy2₁ d2Hdzdy₁ :=
  rfl

/-- Negative-$h$ symmetry for $I_j(x', -y', z')$ in Eq. `(4.3)`: replacing $h = -y' \le 0$ by
$y' = |-y'| \ge 0$ leaves $I_j$ unchanged. -/
theorem segmentIntegralI_neg_y'_eq (k l x' y' z' : ℝ) (hy : 0 ≤ y') {hz : z' ≠ 0} :
    segmentIntegralI k l x' (-y') z' =
      exactPrimitiveH k (l - x') y' z' - exactPrimitiveH k (-x') y' z' := by
  have heq : segmentIntegralI k l x' (-y') z' = segmentIntegralI k l x' y' z' := by
    simp only [segmentIntegralI, radialDivergenceKernel, neg_sq, abs_neg]
  rw [heq]
  exact segmentIntegralI_eq_sub k l x' y' z' hy (hz := hz)

/-- Relation between $\widehat{\mathbf{H}}'$ (`(4.4)`) and $\mathbf{H}'$ (`(4.2)`):
flipping the sign of $\frac{\partial H}{\partial y'}$ corresponds to
$\widehat{\mathbf{H}}' = \mathbf{H}' - 2 \frac{\partial H}{\partial y'} \mathbf{i}_y'$. -/
theorem gradHNeg_eq_gradHPos_sub (ex ey ez : Vec3) (dHdx dHdy dHdz : ℂ) :
    gradHNeg ex ey ez dHdx dHdy dHdz =
      gradHPos ex ey ez dHdx dHdy dHdz - (2 * dHdy) • toCVec3 ey := by
  simp only [gradHNeg, gradHPos]
  module

/-- Sign reversal $\widehat{K} = -K$ between Eqs. `(4.2)` and `(4.4)`. -/
theorem kernelKNeg_eq_neg_kernelKPos (dHdy : ℂ) :
    kernelKNeg dHdy = -kernelKPos dHdy := by
  simp [kernelKNeg, kernelKPos]

/-- Segment sign reversal $J_j(x', -y', z') = -J_j(x', y', z')$ between Eqs. `(4.1)` and `(4.3)`. -/
theorem segmentJNeg_eq_neg_segmentJPos (dHdy₂ dHdy₁ : ℂ) :
    segmentJNeg dHdy₂ dHdy₁ = -segmentJPos dHdy₂ dHdy₁ := by
  simp only [segmentJNeg, segmentJPos, kernelKNeg, kernelKPos]
  ring

/-- Relation between $\widehat{\mathbf{K}}'$ (`(4.4)`) and $\mathbf{K}'$ (`(4.2)`):
$\widehat{\mathbf{K}}' = -\mathbf{K}' - 2 \frac{\partial^2 H}{\partial y'^2} \mathbf{i}_y'$. -/
theorem gradKNeg_eq_neg_gradKPos_sub (ex ey ez : Vec3)
    (d2Hdxdy d2Hdy2 d2Hdzdy : ℂ) :
    gradKNeg ex ey ez d2Hdxdy d2Hdy2 d2Hdzdy =
      -gradKPos ex ey ez d2Hdxdy d2Hdy2 d2Hdzdy - (2 * d2Hdy2) • toCVec3 ey := by
  simp only [gradKNeg, gradKPos]
  module

/-- Chain-rule origin of Eqs. `(4.2)` vs. `(4.4)`: for $h > 0$,
$\frac{d}{dh} g(|h|) = g'(h)$. -/
theorem hasDerivAt_comp_abs_of_pos {g : ℝ → ℂ} {g' : ℂ} {h : ℝ} (hh : 0 < h)
    (hg : HasDerivAt g g' h) :
    HasDerivAt (fun t : ℝ ↦ g |t|) g' h := by
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hh] with t ht
  simp [abs_of_pos ht]

/-- Chain-rule origin of Eqs. `(4.2)` vs. `(4.4)` for $h < 0$:
$\frac{d}{dh} g(|h|) = -g'(|h|)$. -/
theorem hasDerivAt_comp_abs_of_neg {g : ℝ → ℂ} {g' : ℂ} {h : ℝ} (hh : h < 0)
    (hg : HasDerivAt g g' |h|) :
    HasDerivAt (fun t : ℝ ↦ g |t|) (-g') h := by
  have hg' : HasDerivAt g g' (-h) := by rwa [abs_of_neg hh] at hg
  have hcomp : HasDerivAt (fun t : ℝ ↦ g (-t)) (-g') h := by
    simpa only [Function.comp_def, neg_one_smul] using hg'.scomp h (hasDerivAt_neg h)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hh] with t ht
  simp [abs_of_neg ht]

end Papers.arxiv_2103_17196
