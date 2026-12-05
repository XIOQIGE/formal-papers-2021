module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakir Aharonov, Jussi Behrndt, Fabrizio
   Colombo, Peter Schlosser, "A unified approach to Schrödinger evolution of superoscillations
   and supershifts", arXiv:2102.11795v1, https://arxiv.org/abs/2102.11795. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_11795.FresnelIntegrals
public import Papers.arxiv_2102_11795.SchrodingerDefs
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Sqrt

/-!
# Schrödinger Evolution via Green's Functions: Contour Representation & Linearity

This module formalizes the existence, rotated contour representation, linearity, and
improper-integral representation for the Green's function wave function
$$\Psi(t, x; F) = \lim_{\varepsilon \to 0^+} \int_{\mathbb{R}} e^{-\varepsilon y^2}
  G(t, x, y) F(y)\,dy$$
under `GreensFunctionAssumptions` (`Assumption 3.1` of `arXiv:2102.11795`), together with
complex error-function and Cauchy derivative estimates used for initial-value convergence
in `GreensInitial` and $\mathrm{AC}_{1,2}$ PDE regularity in `GreensRegularity`.

## Main declarations

* `Papers.«arxiv-2102.11795».waveFunction_tendsto_rotatedIntegral` and
  `Papers.«arxiv-2102.11795».waveFunction_eq_rotatedIntegral`: Convergence and rotated contour
  integral representation along $y e^{i\alpha}$.
* `Papers.«arxiv-2102.11795».waveFunction_add`,
  `Papers.«arxiv-2102.11795».waveFunction_const_mul`,
  `Papers.«arxiv-2102.11795».waveFunction_sum`: Linearity of `waveFunction` with respect to
  exponentially bounded holomorphic initial conditions.
* `Papers.«arxiv-2102.11795».waveFunction_tendsto_improperIntegral_of_expImBound`: Remark 3.5
  (`bembem`), showing $\Psi(t, x; F) = \lim_{R_1, R_2 \to \infty} \int_{-R_1}^{R_2}
  G(t, x, y) F(y)\,dy$ under exponential bounds in $|\mathrm{Im}(z)|$.

## Source correspondence

* Remark 3.5 (`main.tex:502-517`): `waveFunction_tendsto_improperIntegral_of_expImBound`.
* Equation (3.18) (`main.tex:528`): `waveFunction_eq_rotatedIntegral`.
-/

public section

namespace Papers.arxiv_2102_11795

open Complex Filter MeasureTheory Set Topology
open scoped Interval

section RotatedAndLinearity

/-- On `hG.Ω`, the reduced Green's function `hG.Gtilde t x z` equals
`exp (-I * a t * (z - x)^2) * G t x z`. -/
lemma gtilde_eq_mul_exp {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) {t : ℝ} (ht : t ∈ timeInterval T) (x : ℝ)
    {z : ℂ} (hz : z ∈ hG.Ω) :
    hG.Gtilde t x z =
      Complex.exp (-Complex.I * (hG.a t : ℂ) * (z - (x : ℂ)) ^ 2) * G t x z := by
  rw [hG.hdecomp t ht x z hz, ← mul_assoc, ← Complex.exp_add]
  have hzero : -Complex.I * (hG.a t : ℂ) * (z - (x : ℂ)) ^ 2 +
      Complex.I * (hG.a t : ℂ) * (z - (x : ℂ)) ^ 2 = 0 := by ring
  rw [hzero, Complex.exp_zero, one_mul]

/-- For fixed `t ∈ timeInterval T` and `x : ℝ`, `z ↦ hG.Gtilde t x z` is holomorphic on
`hG.Ω`. -/
lemma gtilde_differentiableOn {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) {t : ℝ} (ht : t ∈ timeInterval T) (x : ℝ) :
    DifferentiableOn ℂ (fun z => hG.Gtilde t x z) hG.Ω := by
  have hexp : Differentiable ℂ (fun z : ℂ =>
      Complex.exp (-Complex.I * (hG.a t : ℂ) * (z - (x : ℂ)) ^ 2)) :=
    Complex.differentiable_exp.comp
      (differentiable_const _ |>.mul ((differentiable_id.sub (differentiable_const _)).pow 2))
  refine (hexp.differentiableOn.mul (hG.hholo t ht x)).congr fun z hz => ?_
  have hmul : ((fun z : ℂ =>
      Complex.exp (-Complex.I * (hG.a t : ℂ) * (z - (x : ℂ)) ^ 2)) *
        fun z => G t x z) z =
      Complex.exp (-Complex.I * (hG.a t : ℂ) * (z - (x : ℂ)) ^ 2) * G t x z := rfl
  rw [hmul, ← gtilde_eq_mul_exp hG ht x hz]

/-- **Step 1 of Theorem 3.4** (`Eq_Psi_absolute_convergent`, `main.tex:520-529`):
Under `GreensFunctionAssumptions` and exponential norm growth `‖F z‖ ≤ A * exp (B * ‖z‖)` on
`hG.Ω`, the rotated integrand `y ↦ G t x (y * exp (I * α)) * F (y * exp (I * α))` is
integrable on `ℝ`, and the Gaussian-regularized integrals converge as `ε → 0⁺` to
`exp (I * α) * ∫ y : ℝ, G t x (y * exp (I * α)) * F (y * exp (I * α))`. -/
theorem waveFunction_tendsto_rotatedIntegral {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F hG.Ω)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ z ∈ hG.Ω, ‖F z‖ ≤ A * Real.exp (B * ‖z‖))
    {t : ℝ} (ht : t ∈ timeInterval T) (x : ℝ) :
    (∀ ε : ℝ, 0 < ε → Integrable (fun y : ℝ =>
      Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2) * G t x y * F y)) ∧
    Integrable (fun y : ℝ =>
      G t x ((y : ℂ) * Complex.exp (Complex.I * hG.α)) *
        F ((y : ℂ) * Complex.exp (Complex.I * hG.α))) ∧
    Tendsto (fun ε : ℝ => ∫ y : ℝ,
        Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2) * G t x y * F y)
      (𝓝[>] 0)
      (𝓝 (Complex.exp (Complex.I * hG.α) * ∫ y : ℝ,
        G t x ((y : ℂ) * Complex.exp (Complex.I * hG.α)) *
          F ((y : ℂ) * Complex.exp (Complex.I * hG.α)))) := by
  have hprod_holo : DifferentiableOn ℂ (fun z => hG.Gtilde t x z * F z) hG.Ω :=
    (gtilde_differentiableOn hG ht x).mul hf
  have hprod_bound : ∀ z ∈ doubleSector hG.α,
      ‖hG.Gtilde t x z * F z‖ ≤ (hG.A₀ t x * A) * Real.exp ((hG.B₀ t x + B) * ‖z‖) := by
    intro z hz
    have hzΩ : z ∈ hG.Ω := hG.hS hz
    rw [norm_mul]
    calc
      ‖hG.Gtilde t x z‖ * ‖F z‖
        ≤ (hG.A₀ t x * Real.exp (hG.B₀ t x * ‖z‖)) * (A * Real.exp (B * ‖z‖)) :=
          mul_le_mul (hG.hbound₀ t ht x z hzΩ) (hbound z hzΩ) (norm_nonneg _)
            (mul_nonneg (hG.hA₀_nn t ht x) (Real.exp_nonneg _))
      _ = (hG.A₀ t x * A) * (Real.exp (hG.B₀ t x * ‖z‖) * Real.exp (B * ‖z‖)) := by ring
      _ = (hG.A₀ t x * A) * Real.exp ((hG.B₀ t x + B) * ‖z‖) := by
          rw [← Real.exp_add]; congr 2; ring
  obtain ⟨hint1, hint2, hlim⟩ := fresnelReal_quadShift_tendsto_of_expNormBound
    (hG.ha_pos t ht) hG.hΩ hG.hα₀ hG.hαπ hG.hS hprod_holo
    (mul_nonneg (hG.hA₀_nn t ht x) hA) (add_nonneg (hG.hB₀_nn t ht x) hB) hprod_bound 0
  have hreal_eq : ∀ (ε y : ℝ),
      Complex.exp (-((ε : ℝ) : ℂ) * ((y : ℂ) - (0 : ℝ)) ^ 2) *
        Complex.exp (Complex.I * (hG.a t : ℂ) * ((y : ℂ) - (x : ℂ)) ^ 2) *
          (hG.Gtilde t x y * F y) =
      Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2) * G t x y * F y := by
    intro ε y
    have hyΩ : (y : ℂ) ∈ hG.Ω := hG.hS (ofReal_mem_doubleSector hG.hα₀.le)
    rw [hG.hdecomp t ht x y hyΩ]
    simp only [Complex.ofReal_zero, sub_zero]
    ring
  have hray_eq : ∀ y : ℝ,
      Complex.exp (Complex.I * (hG.a t : ℂ) *
          ((y : ℂ) * Complex.exp (Complex.I * hG.α) - (x : ℂ)) ^ 2) *
        (hG.Gtilde t x ((y : ℂ) * Complex.exp (Complex.I * hG.α)) *
          F ((y : ℂ) * Complex.exp (Complex.I * hG.α))) =
      G t x ((y : ℂ) * Complex.exp (Complex.I * hG.α)) *
        F ((y : ℂ) * Complex.exp (Complex.I * hG.α)) := by
    intro y
    have hzΩ : (y : ℂ) * Complex.exp (Complex.I * hG.α) ∈ hG.Ω :=
      hG.hS (mul_cexp_mem_doubleSector hG.hα₀.le (by linarith [hG.hαπ, Real.pi_pos]) y)
    rw [hG.hdecomp t ht x _ hzΩ]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε
    exact (hint1 ε hε).congr (Filter.Eventually.of_forall fun y => hreal_eq ε y)
  · exact hint2.congr (Filter.Eventually.of_forall fun y => hray_eq y)
  · have hlim1 : Tendsto (fun ε : ℝ => ∫ y : ℝ,
        Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2) * G t x y * F y)
        (𝓝[>] 0)
        (𝓝 (Complex.exp (Complex.I * hG.α) * ∫ y : ℝ,
          Complex.exp (Complex.I * (hG.a t : ℂ) *
              ((y : ℂ) * Complex.exp (Complex.I * hG.α) - (x : ℂ)) ^ 2) *
            (hG.Gtilde t x ((y : ℂ) * Complex.exp (Complex.I * hG.α)) *
              F ((y : ℂ) * Complex.exp (Complex.I * hG.α))))) := by
      refine hlim.congr fun ε => ?_
      exact integral_congr_ae (Filter.Eventually.of_forall fun y => hreal_eq ε y)
    have hrhs : (Complex.exp (Complex.I * hG.α) * ∫ y : ℝ,
        Complex.exp (Complex.I * (hG.a t : ℂ) *
            ((y : ℂ) * Complex.exp (Complex.I * hG.α) - (x : ℂ)) ^ 2) *
          (hG.Gtilde t x ((y : ℂ) * Complex.exp (Complex.I * hG.α)) *
            F ((y : ℂ) * Complex.exp (Complex.I * hG.α)))) =
        Complex.exp (Complex.I * hG.α) * ∫ y : ℝ,
          G t x ((y : ℂ) * Complex.exp (Complex.I * hG.α)) *
            F ((y : ℂ) * Complex.exp (Complex.I * hG.α)) := by
      congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun y => hray_eq y)
    rwa [hrhs] at hlim1

/-- **Rotated contour representation of `waveFunction`** (`Eq_Psi_absolute_convergent`,
`main.tex:528`):
For `t ∈ timeInterval T` and `x : ℝ`,
`waveFunction G (fun y => F y) t x =
  exp (I * α) * ∫ y : ℝ, G t x (y * exp (I * α)) * F (y * exp (I * α))`. -/
theorem waveFunction_eq_rotatedIntegral {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F hG.Ω)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ z ∈ hG.Ω, ‖F z‖ ≤ A * Real.exp (B * ‖z‖))
    {t : ℝ} (ht : t ∈ timeInterval T) (x : ℝ) :
    waveFunction G (fun y : ℝ => F y) t x =
      Complex.exp (Complex.I * hG.α) * ∫ y : ℝ,
        G t x ((y : ℂ) * Complex.exp (Complex.I * hG.α)) *
          F ((y : ℂ) * Complex.exp (Complex.I * hG.α)) := by
  obtain ⟨_, _, hlim⟩ := waveFunction_tendsto_rotatedIntegral hG hf hA hB hbound ht x
  rw [waveFunction_def]
  exact hlim.limUnder_eq

/-- For the zero initial condition, `waveFunction G 0 t x = 0`. -/
@[simp]
theorem waveFunction_zero (G : ℝ → ℝ → ℂ → ℂ) (t x : ℝ) :
    waveFunction G (fun _ => 0) t x = 0 := by
  rw [waveFunction_def]
  have hlim : Tendsto (fun ε : ℝ => ∫ y : ℝ,
      Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2) * G t x y * (0 : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simp
  exact hlim.limUnder_eq

/-- Additivity of `waveFunction` in the initial condition for exponentially bounded holomorphic
functions on `hG.Ω`. -/
theorem waveFunction_add {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) {F₁ F₂ : ℂ → ℂ}
    (hf₁ : DifferentiableOn ℂ F₁ hG.Ω) (hf₂ : DifferentiableOn ℂ F₂ hG.Ω)
    {A₁ B₁ A₂ B₂ : ℝ} (hA₁ : 0 ≤ A₁) (hB₁ : 0 ≤ B₁) (hA₂ : 0 ≤ A₂) (hB₂ : 0 ≤ B₂)
    (hb₁ : ∀ z ∈ hG.Ω, ‖F₁ z‖ ≤ A₁ * Real.exp (B₁ * ‖z‖))
    (hb₂ : ∀ z ∈ hG.Ω, ‖F₂ z‖ ≤ A₂ * Real.exp (B₂ * ‖z‖))
    {t : ℝ} (ht : t ∈ timeInterval T) (x : ℝ) :
    waveFunction G (fun y : ℝ => F₁ y + F₂ y) t x =
      waveFunction G (fun y : ℝ => F₁ y) t x + waveFunction G (fun y : ℝ => F₂ y) t x := by
  have hf_sum : DifferentiableOn ℂ (fun z => F₁ z + F₂ z) hG.Ω := hf₁.add hf₂
  have hb_sum : ∀ z ∈ hG.Ω, ‖F₁ z + F₂ z‖ ≤ (A₁ + A₂) * Real.exp (max B₁ B₂ * ‖z‖) := by
    intro z hz
    calc
      ‖F₁ z + F₂ z‖ ≤ ‖F₁ z‖ + ‖F₂ z‖ := norm_add_le _ _
      _ ≤ A₁ * Real.exp (B₁ * ‖z‖) + A₂ * Real.exp (B₂ * ‖z‖) :=
          add_le_add (hb₁ z hz) (hb₂ z hz)
      _ ≤ A₁ * Real.exp (max B₁ B₂ * ‖z‖) + A₂ * Real.exp (max B₁ B₂ * ‖z‖) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = (A₁ + A₂) * Real.exp (max B₁ B₂ * ‖z‖) := by ring
  obtain ⟨_, hint₁, _⟩ := waveFunction_tendsto_rotatedIntegral hG hf₁ hA₁ hB₁ hb₁ ht x
  obtain ⟨_, hint₂, _⟩ := waveFunction_tendsto_rotatedIntegral hG hf₂ hA₂ hB₂ hb₂ ht x
  rw [waveFunction_eq_rotatedIntegral hG hf_sum (add_nonneg hA₁ hA₂)
        (le_max_of_le_left hB₁) hb_sum ht x,
      waveFunction_eq_rotatedIntegral hG hf₁ hA₁ hB₁ hb₁ ht x,
      waveFunction_eq_rotatedIntegral hG hf₂ hA₂ hB₂ hb₂ ht x]
  have hcongr : (fun y : ℝ =>
      G t x ((y : ℂ) * Complex.exp (Complex.I * hG.α)) *
        (F₁ ((y : ℂ) * Complex.exp (Complex.I * hG.α)) +
          F₂ ((y : ℂ) * Complex.exp (Complex.I * hG.α)))) =
      (fun y : ℝ =>
        G t x ((y : ℂ) * Complex.exp (Complex.I * hG.α)) *
          F₁ ((y : ℂ) * Complex.exp (Complex.I * hG.α)) +
        G t x ((y : ℂ) * Complex.exp (Complex.I * hG.α)) *
          F₂ ((y : ℂ) * Complex.exp (Complex.I * hG.α))) := by
    ext y; ring
  rw [hcongr, integral_add hint₁ hint₂, mul_add]

/-- Scalar homogeneity of `waveFunction` in the initial condition for exponentially bounded
holomorphic functions on `hG.Ω`. -/
theorem waveFunction_const_mul {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) (c : ℂ) {F : ℂ → ℂ}
    (hf : DifferentiableOn ℂ F hG.Ω) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ z ∈ hG.Ω, ‖F z‖ ≤ A * Real.exp (B * ‖z‖))
    {t : ℝ} (ht : t ∈ timeInterval T) (x : ℝ) :
    waveFunction G (fun y : ℝ => c * F y) t x = c * waveFunction G (fun y : ℝ => F y) t x := by
  have hf_mul : DifferentiableOn ℂ (fun z => c * F z) hG.Ω := hf.const_mul c
  have hb_mul : ∀ z ∈ hG.Ω, ‖c * F z‖ ≤ (‖c‖ * A) * Real.exp (B * ‖z‖) := by
    intro z hz
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbound z hz) (norm_nonneg _)
  rw [waveFunction_eq_rotatedIntegral hG hf_mul (mul_nonneg (norm_nonneg c) hA) hB hb_mul ht x,
      waveFunction_eq_rotatedIntegral hG hf hA hB hbound ht x]
  have hcongr : (fun y : ℝ =>
      G t x ((y : ℂ) * Complex.exp (Complex.I * hG.α)) *
        (c * F ((y : ℂ) * Complex.exp (Complex.I * hG.α)))) =
      (fun y : ℝ => c * (G t x ((y : ℂ) * Complex.exp (Complex.I * hG.α)) *
        F ((y : ℂ) * Complex.exp (Complex.I * hG.α)))) := by
    ext y; ring
  rw [hcongr, integral_const_mul]
  ring

private lemma differentiableOn_finset_sum {ι : Type*} {Ω : Set ℂ} (s : Finset ι)
    (c : ι → ℂ) (φ : ι → ℂ → ℂ) (hf : ∀ l ∈ s, DifferentiableOn ℂ (φ l) Ω) :
    DifferentiableOn ℂ (fun z => ∑ l ∈ s, c l * φ l z) Ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert b s' hb ih =>
    have hb' : DifferentiableOn ℂ (fun z => c b * φ b z) Ω :=
      (hf b (Finset.mem_insert_self b s')).const_mul (c b)
    have hs' : DifferentiableOn ℂ (fun z => ∑ l ∈ s', c l * φ l z) Ω :=
      ih fun l hl => hf l (Finset.mem_insert_of_mem hl)
    refine (hb'.add hs').congr fun z _ => ?_
    simp [Finset.sum_insert hb]

/-- Finite-sum linearity of `waveFunction` in the initial condition. -/
theorem waveFunction_sum {ι : Type*} {T : EReal} {V : ℝ → ℝ → ℂ}
    {G : ℝ → ℝ → ℂ → ℂ} (hG : GreensFunctionAssumptions T V G)
    (s : Finset ι) (c : ι → ℂ) (φ : ι → ℂ → ℂ) (A B : ι → ℝ)
    (hf : ∀ l ∈ s, DifferentiableOn ℂ (φ l) hG.Ω)
    (hA : ∀ l ∈ s, 0 ≤ A l) (hB : ∀ l ∈ s, 0 ≤ B l)
    (hbound : ∀ l ∈ s, ∀ z ∈ hG.Ω, ‖φ l z‖ ≤ A l * Real.exp (B l * ‖z‖))
    {t : ℝ} (ht : t ∈ timeInterval T) (x : ℝ) :
    waveFunction G (fun y : ℝ => ∑ l ∈ s, c l * φ l y) t x =
      ∑ l ∈ s, c l * waveFunction G (fun y : ℝ => φ l y) t x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have hfa : DifferentiableOn ℂ (φ a) hG.Ω := hf a (Finset.mem_insert_self a s)
    have hAa : 0 ≤ A a := hA a (Finset.mem_insert_self a s)
    have hBa : 0 ≤ B a := hB a (Finset.mem_insert_self a s)
    have hba : ∀ z ∈ hG.Ω, ‖φ a z‖ ≤ A a * Real.exp (B a * ‖z‖) :=
      hbound a (Finset.mem_insert_self a s)
    have hfs : ∀ l ∈ s, DifferentiableOn ℂ (φ l) hG.Ω :=
      fun l hl => hf l (Finset.mem_insert_of_mem hl)
    have hAs : ∀ l ∈ s, 0 ≤ A l := fun l hl => hA l (Finset.mem_insert_of_mem hl)
    have hBs : ∀ l ∈ s, 0 ≤ B l := fun l hl => hB l (Finset.mem_insert_of_mem hl)
    have hbs : ∀ l ∈ s, ∀ z ∈ hG.Ω, ‖φ l z‖ ≤ A l * Real.exp (B l * ‖z‖) :=
      fun l hl => hbound l (Finset.mem_insert_of_mem hl)
    have hsum_holo : DifferentiableOn ℂ (fun z => ∑ l ∈ s, c l * φ l z) hG.Ω :=
      differentiableOn_finset_sum s c φ hfs
    let Asum : ℝ := ∑ l ∈ s, ‖c l‖ * A l
    let Bsum : ℝ := ∑ l ∈ s, B l
    have hAsum_nn : 0 ≤ Asum := Finset.sum_nonneg fun l hl =>
      mul_nonneg (norm_nonneg _) (hAs l hl)
    have hBsum_nn : 0 ≤ Bsum := Finset.sum_nonneg fun l hl => hBs l hl
    have hsum_bound : ∀ z ∈ hG.Ω,
        ‖∑ l ∈ s, c l * φ l z‖ ≤ Asum * Real.exp (Bsum * ‖z‖) := by
      intro z hz
      calc
        ‖∑ l ∈ s, c l * φ l z‖
          ≤ ∑ l ∈ s, ‖c l * φ l z‖ := norm_sum_le _ _
        _ ≤ ∑ l ∈ s, (‖c l‖ * A l) * Real.exp (Bsum * ‖z‖) := by
            refine Finset.sum_le_sum fun l hl => ?_
            rw [norm_mul, mul_assoc]
            refine mul_le_mul_of_nonneg_left ((hbs l hl z hz).trans ?_) (norm_nonneg _)
            exact mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_right
                  (Finset.single_le_sum (fun m hm => hBs m hm) hl) (norm_nonneg z)))
              (hAs l hl)
        _ = Asum * Real.exp (Bsum * ‖z‖) := by rw [← Finset.sum_mul]
    have hcongr : (fun y : ℝ => ∑ l ∈ insert a s, c l * φ l y) =
        (fun y : ℝ => c a * φ a y + ∑ l ∈ s, c l * φ l y) := by
      ext y; rw [Finset.sum_insert ha]
    rw [hcongr, Finset.sum_insert ha,
        waveFunction_add hG (hfa.const_mul (c a)) hsum_holo
          (mul_nonneg (norm_nonneg _) hAa) hBa hAsum_nn hBsum_nn
          (fun z hz => by
            rw [norm_mul, mul_assoc]
            exact mul_le_mul_of_nonneg_left (hba z hz) (norm_nonneg _))
          hsum_bound ht x,
        waveFunction_const_mul hG (c a) hfa hAa hBa hba ht x, ih hfs hAs hBs hbs]

/-- **Remark 3.5** (`bembem`, `main.tex:502-517`):
If `hG.Gtilde t x z` and `F z` satisfy the stronger exponential bounds in `|z.im|` on `hG.Ω`,
then `waveFunction G (fun y => F y) t x` equals the improper Riemann integral limit
`lim_{R₁, R₂ → ∞} ∫_{-R₁}^{R₂} G(t, x, y) F(y) dy`. -/
theorem waveFunction_tendsto_improperIntegral_of_expImBound {T : EReal} {V : ℝ → ℝ → ℂ}
    {G : ℝ → ℝ → ℂ → ℂ} (hG : GreensFunctionAssumptions T V G) {F : ℂ → ℂ}
    (hf : DifferentiableOn ℂ F hG.Ω) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {t : ℝ} (ht : t ∈ timeInterval T) (x : ℝ)
    (hG_im : ∀ z ∈ hG.Ω, ‖hG.Gtilde t x z‖ ≤ hG.A₀ t x * Real.exp (hG.B₀ t x * |z.im|))
    (hF_im : ∀ z ∈ hG.Ω, ‖F z‖ ≤ A * Real.exp (B * |z.im|)) :
    (∀ R₁ R₂ : ℝ, IntervalIntegrable (fun y : ℝ => G t x y * F y) volume (-R₁) R₂) ∧
    Tendsto (fun p : ℝ × ℝ => ∫ y in (-p.1)..p.2, G t x y * F y)
      (atTop ×ˢ atTop) (𝓝 (waveFunction G (fun y : ℝ => F y) t x)) := by
  have hF_norm : ∀ z ∈ hG.Ω, ‖F z‖ ≤ A * Real.exp (B * ‖z‖) := by
    intro z hz
    exact (hF_im z hz).trans (by gcongr; exact Complex.abs_im_le_norm z)
  have hprod_holo : DifferentiableOn ℂ (fun z => hG.Gtilde t x z * F z) hG.Ω :=
    (gtilde_differentiableOn hG ht x).mul hf
  have hprod_im : ∀ z ∈ doubleSector hG.α,
      ‖hG.Gtilde t x z * F z‖ ≤ (hG.A₀ t x * A) * Real.exp ((hG.B₀ t x + B) * |z.im|) := by
    intro z hz
    have hzΩ : z ∈ hG.Ω := hG.hS hz
    rw [norm_mul]
    calc
      ‖hG.Gtilde t x z‖ * ‖F z‖
        ≤ (hG.A₀ t x * Real.exp (hG.B₀ t x * |z.im|)) * (A * Real.exp (B * |z.im|)) :=
          mul_le_mul (hG_im z hzΩ) (hF_im z hzΩ) (norm_nonneg _)
            (mul_nonneg (hG.hA₀_nn t ht x) (Real.exp_nonneg _))
      _ = (hG.A₀ t x * A) * (Real.exp (hG.B₀ t x * |z.im|) * Real.exp (B * |z.im|)) := by ring
      _ = (hG.A₀ t x * A) * Real.exp ((hG.B₀ t x + B) * |z.im|) := by
          rw [← Real.exp_add]; congr 2; ring
  obtain ⟨hint_seg, _, hlim⟩ := fresnelReal_quadShift_tendsto_of_expImBound
    (hG.ha_pos t ht) hG.hΩ hG.hα₀ hG.hαπ hG.hS hprod_holo
    (mul_nonneg (hG.hA₀_nn t ht x) hA) (add_nonneg (hG.hB₀_nn t ht x) hB) hprod_im
  have hreal_eq : ∀ y : ℝ,
      Complex.exp (Complex.I * (hG.a t : ℂ) * ((y : ℂ) - (x : ℂ)) ^ 2) *
        (hG.Gtilde t x y * F y) = G t x y * F y := by
    intro y
    have hyΩ : (y : ℂ) ∈ hG.Ω := hG.hS (ofReal_mem_doubleSector hG.hα₀.le)
    rw [hG.hdecomp t ht x y hyΩ]
    ring
  have hray_eq : ∀ y : ℝ,
      Complex.exp (Complex.I * (hG.a t : ℂ) *
          ((y : ℂ) * Complex.exp (Complex.I * hG.α) - (x : ℂ)) ^ 2) *
        (hG.Gtilde t x ((y : ℂ) * Complex.exp (Complex.I * hG.α)) *
          F ((y : ℂ) * Complex.exp (Complex.I * hG.α))) =
      G t x ((y : ℂ) * Complex.exp (Complex.I * hG.α)) *
        F ((y : ℂ) * Complex.exp (Complex.I * hG.α)) := by
    intro y
    have hzΩ : (y : ℂ) * Complex.exp (Complex.I * hG.α) ∈ hG.Ω :=
      hG.hS (mul_cexp_mem_doubleSector hG.hα₀.le (by linarith [hG.hαπ, Real.pi_pos]) y)
    rw [hG.hdecomp t ht x _ hzΩ]
    ring
  refine ⟨fun R₁ R₂ => (hint_seg R₁ R₂).congr fun y _ => hreal_eq y, ?_⟩
  rw [waveFunction_eq_rotatedIntegral hG hf hA hB hF_norm ht x]
  have hlim1 : Tendsto (fun p : ℝ × ℝ => ∫ y in (-p.1)..p.2, G t x y * F y)
      (atTop ×ˢ atTop)
      (𝓝 (Complex.exp (Complex.I * hG.α) * ∫ y : ℝ,
        Complex.exp (Complex.I * (hG.a t : ℂ) *
            ((y : ℂ) * Complex.exp (Complex.I * hG.α) - (x : ℂ)) ^ 2) *
          (hG.Gtilde t x ((y : ℂ) * Complex.exp (Complex.I * hG.α)) *
            F ((y : ℂ) * Complex.exp (Complex.I * hG.α))))) := by
    refine hlim.congr fun p => ?_
    exact intervalIntegral.integral_congr fun y _ => hreal_eq y
  have hrhs : (Complex.exp (Complex.I * hG.α) * ∫ y : ℝ,
      Complex.exp (Complex.I * (hG.a t : ℂ) *
          ((y : ℂ) * Complex.exp (Complex.I * hG.α) - (x : ℂ)) ^ 2) *
        (hG.Gtilde t x ((y : ℂ) * Complex.exp (Complex.I * hG.α)) *
          F ((y : ℂ) * Complex.exp (Complex.I * hG.α)))) =
      Complex.exp (Complex.I * hG.α) * ∫ y : ℝ,
        G t x ((y : ℂ) * Complex.exp (Complex.I * hG.α)) *
          F ((y : ℂ) * Complex.exp (Complex.I * hG.α)) := by
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => hray_eq y)
  rwa [hrhs] at hlim1

end RotatedAndLinearity

section InitialConvergence

private lemma erf_neg (z : ℂ) : Complex.erf (-z) = -Complex.erf z := by
  let f : ℂ → ℂ := fun w => Complex.erf (-w) + Complex.erf w
  have hf_deriv : ∀ w : ℂ, HasDerivAt f 0 w := by
    intro w
    have h1 : HasDerivAt (fun u : ℂ => Complex.erf (-u))
        (((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-(-w) ^ 2)) * (-1)) w :=
      (Complex.hasDerivAt_erf (-w)).comp w (hasDerivAt_neg w)
    have h2 : HasDerivAt Complex.erf
        ((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-w ^ 2)) w :=
      Complex.hasDerivAt_erf w
    refine (h1.add h2).congr_deriv ?_
    have hsq : -(-w) ^ 2 = -w ^ 2 := by ring
    rw [hsq]
    ring
  have hf_diff : Differentiable ℂ f := fun w => (hf_deriv w).differentiableAt
  have hf_const : f z = f 0 :=
    is_const_of_deriv_eq_zero hf_diff (fun w => (hf_deriv w).deriv) z 0
  have hf0 : f 0 = 0 := by simp [f]
  have hfz : Complex.erf (-z) + Complex.erf z = 0 := hf_const.trans hf0
  exact eq_neg_of_add_eq_zero_left hfz

private lemma erf_conj (z : ℂ) : Complex.erf (star z) = star (Complex.erf z) := by
  let g : ℂ → ℂ := fun w => star (Complex.erf (star w)) - Complex.erf w
  have hg_deriv : ∀ w : ℂ, HasDerivAt g 0 w := by
    intro w
    have h1 : HasDerivAt (fun u : ℂ => star (Complex.erf (star u)))
        ((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-w ^ 2)) w := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have h0 := (Complex.hasDerivAt_erf (star w)).tendsto_slope_zero
      have hstar_tend : Tendsto (star : ℂ → ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using (continuous_star.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun t ht => star_ne_zero.mpr ht)
      have hcomp := (continuous_star.tendsto _).comp (h0.comp hstar_tend)
      have hstar_rhs : star ((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-(star w) ^ 2)) =
          (2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-w ^ 2) := by
        rw [← starRingEnd_apply, ← starRingEnd_apply w]
        simp only [map_mul, map_div₀, map_ofNat, ← Complex.exp_conj, map_neg, map_pow,
          Complex.conj_ofReal, starRingEnd_self_apply]
      rw [hstar_rhs] at hcomp
      refine hcomp.congr fun t => ?_
      dsimp only [Function.comp_def, smul_eq_mul]
      have hstar_eq : star ((star t)⁻¹ * (Complex.erf (star w + star t) - Complex.erf (star w))) =
          t⁻¹ * (star (Complex.erf (star (w + t))) - star (Complex.erf (star w))) := by
        simp only [star_mul, star_inv₀, star_star, star_sub, star_add]
        ring
      rw [hstar_eq]
    refine (h1.sub (Complex.hasDerivAt_erf w)).congr_deriv ?_
    ring
  have hg_diff : Differentiable ℂ g := fun w => (hg_deriv w).differentiableAt
  have hg_const : g z = g 0 :=
    is_const_of_deriv_eq_zero hg_diff (fun w => (hg_deriv w).deriv) z 0
  have hg0 : g 0 = 0 := by simp [g]
  have hgz : star (Complex.erf (star z)) - Complex.erf z = 0 := hg_const.trans hg0
  exact star_injective (by rw [star_star]; exact sub_eq_zero.mp hgz)

private lemma complex_sqrt_I :
    Complex.sqrt Complex.I = Complex.exp (Complex.I * (Real.pi / 4)) := by
  let s : ℂ := Complex.sqrt Complex.I
  let w : ℂ := Complex.exp (Complex.I * (Real.pi / 4))
  have hs_sq : s ^ 2 = Complex.I := Complex.sq_sqrt Complex.I
  have hw_sq : w ^ 2 = Complex.I := by
    dsimp only [w]
    rw [← Complex.exp_nat_mul]
    have harg : (2 : ℕ) * (Complex.I * (Real.pi / 4)) = (Real.pi : ℂ) / 2 * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_div_two_mul_I]
  have hdiff : (s - w) * (s + w) = 0 := by
    linear_combination hs_sq - hw_sq
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · exact sub_eq_zero.mp h1
  · exfalso
    have hs_eq : s = -w := eq_neg_of_add_eq_zero_left h2
    have hs_re : 0 ≤ s.re := Complex.sqrt_re_nonneg Complex.I
    have hw_re : 0 < w.re := by
      have heq : Complex.I * (Real.pi / 4) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      dsimp only [w]
      rw [heq, Complex.exp_mul_I]
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
        Real.cos_pi_div_four, mul_zero, sub_zero, zero_mul, add_zero]
      positivity
    rw [hs_eq, Complex.neg_re] at hs_re
    linarith

private lemma tendsto_erf_ray_pi_div_four :
    Tendsto (fun R : ℝ => Complex.erf ((R : ℂ) * Complex.exp (Complex.I * (Real.pi / 4))))
      atTop (𝓝 1) := by
  let θ : ℝ := Real.pi / 4
  have hθ₀ : 0 < θ := by positivity
  have hθπ : θ < Real.pi / 2 := by dsimp only [θ]; linarith [Real.pi_pos]
  obtain ⟨_, _, hlim⟩ := fresnelHalfLine_tendsto_of_expImBound (f := fun _ => (1 : ℂ))
    isOpen_univ hθ₀ hθπ (subset_univ _) (differentiableOn_const (1 : ℂ))
    zero_le_one le_rfl (fun _ _ => by simp)
  have hray_val : (Complex.exp (Complex.I * θ) * ∫ y in Ioi (0 : ℝ),
      Complex.exp (Complex.I * ((y : ℂ) * Complex.exp (Complex.I * θ)) ^ 2) * (1 : ℂ)) =
      Complex.exp (Complex.I * θ) * ((Real.sqrt Real.pi / 2 : ℝ) : ℂ) := by
    congr 1
    have hcongr : (fun y : ℝ =>
        Complex.exp (Complex.I * ((y : ℂ) * Complex.exp (Complex.I * θ)) ^ 2) * (1 : ℂ)) =
        (fun y : ℝ => ((Real.exp (-y ^ 2) : ℝ) : ℂ)) := by
      ext y
      rw [mul_one, mul_pow, ← Complex.exp_nat_mul]
      have hexp2 : Complex.exp ((2 : ℕ) * (Complex.I * (θ : ℂ))) = Complex.I := by
        have harg : (2 : ℕ) * (Complex.I * (θ : ℂ)) = (Real.pi : ℂ) / 2 * Complex.I := by
          dsimp only [θ]; push_cast; ring
        rw [harg, Complex.exp_pi_div_two_mul_I]
      rw [hexp2]
      have harg2 : Complex.I * ((y : ℂ) ^ 2 * Complex.I) = ((-y ^ 2 : ℝ) : ℂ) := by
        push_cast; linear_combination (y : ℂ) ^ 2 * Complex.I_sq
      rw [harg2, Complex.ofReal_exp]
    rw [hcongr]
    have hint_re : IntegrableOn (fun y : ℝ => Real.exp (-y ^ 2)) (Ioi 0) volume := by
      simpa using (integrable_exp_neg_mul_sq zero_lt_one).integrableOn
    have hof := Complex.ofRealCLM.integral_comp_comm (μ := volume.restrict (Ioi (0 : ℝ))) hint_re
    change (∫ y in Ioi (0 : ℝ), Complex.ofRealCLM (Real.exp (-y ^ 2))) = _
    rw [hof]
    simp only [Complex.ofRealCLM_apply]
    congr 1
    simpa using integral_gaussian_Ioi 1
  rw [hray_val] at hlim
  have hlim_conj := (continuous_star.tendsto _).comp hlim
  have hftc : ∀ R : ℝ,
      Complex.erf ((R : ℂ) * Complex.exp (Complex.I * θ)) =
        ((2 / Real.sqrt Real.pi : ℝ) : ℂ) * Complex.exp (Complex.I * θ) *
          star (∫ y in (0 : ℝ)..R, Complex.exp (Complex.I * (y : ℂ) ^ 2) * (1 : ℂ)) := by
    intro R
    have hderiv : ∀ y ∈ uIcc (0 : ℝ) R,
        HasDerivAt (fun u : ℝ => Complex.erf ((u : ℂ) * Complex.exp (Complex.I * θ)))
          (((2 / Real.sqrt Real.pi : ℝ) : ℂ) * Complex.exp (Complex.I * θ) *
            Complex.exp (-((y : ℂ) * Complex.exp (Complex.I * θ)) ^ 2)) y := by
      intro y _
      have hu : HasDerivAt (fun u : ℝ => (u : ℂ) * Complex.exp (Complex.I * θ))
          (Complex.exp (Complex.I * θ)) y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const (Complex.exp (Complex.I * θ))
      refine ((Complex.hasDerivAt_erf _).comp y hu).congr_deriv ?_
      push_cast; ring
    have hint : IntervalIntegrable (fun y : ℝ =>
        ((2 / Real.sqrt Real.pi : ℝ) : ℂ) * Complex.exp (Complex.I * θ) *
          Complex.exp (-((y : ℂ) * Complex.exp (Complex.I * θ)) ^ 2)) volume 0 R :=
      (Continuous.intervalIntegrable (by fun_prop) 0 R)
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simp only [Complex.ofReal_zero, zero_mul, Complex.erf_zero, sub_zero] at hsub
    rw [← hsub, intervalIntegral.integral_const_mul]
    congr 1
    have hstar_int : star (∫ y in (0 : ℝ)..R, Complex.exp (Complex.I * (y : ℂ) ^ 2) * (1 : ℂ)) =
        ∫ y in (0 : ℝ)..R, Complex.exp (-((y : ℂ) * Complex.exp (Complex.I * θ)) ^ 2) := by
      have hpoint : ∀ y : ℝ,
          star (Complex.exp (Complex.I * (y : ℂ) ^ 2) * (1 : ℂ)) =
            Complex.exp (-((y : ℂ) * Complex.exp (Complex.I * θ)) ^ 2) := by
        intro y
        rw [mul_one, ← starRingEnd_apply, ← Complex.exp_conj]
        congr 1
        rw [mul_pow, ← Complex.exp_nat_mul]
        have hexp2 : Complex.exp ((2 : ℕ) * (Complex.I * (θ : ℂ))) = Complex.I := by
          have harg : (2 : ℕ) * (Complex.I * (θ : ℂ)) = (Real.pi : ℂ) / 2 * Complex.I := by
            dsimp only [θ]; push_cast; ring
          rw [harg, Complex.exp_pi_div_two_mul_I]
        rw [hexp2]
        simp only [map_mul, Complex.conj_I, map_pow, Complex.conj_ofReal]
        ring
      rw [intervalIntegral, intervalIntegral, star_sub, ← starRingEnd_apply,
        ← starRingEnd_apply, ← integral_conj, ← integral_conj]
      congr 1 <;> refine setIntegral_congr_fun measurableSet_Ioc fun y _ => hpoint y
    rw [hstar_int]
  have hprod :=
    hlim_conj.const_mul (((2 / Real.sqrt Real.pi : ℝ) : ℂ) * Complex.exp (Complex.I * θ))
  have hlim_eq : ((2 / Real.sqrt Real.pi : ℝ) : ℂ) * Complex.exp (Complex.I * θ) *
      star (Complex.exp (Complex.I * θ) * ((Real.sqrt Real.pi / 2 : ℝ) : ℂ)) = 1 := by
    simp only [← starRingEnd_apply, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    have hpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    calc
      ((2 / Real.sqrt Real.pi : ℝ) : ℂ) * Complex.exp (Complex.I * θ) *
          (Complex.exp (-Complex.I * θ) * ((Real.sqrt Real.pi / 2 : ℝ) : ℂ))
        = (((2 / Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.sqrt Real.pi / 2 : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ)) := by ring
      _ = 1 * Complex.exp (Complex.I * θ + -Complex.I * θ) := by
            rw [← Complex.exp_add]
            congr 1
            push_cast
            field_simp [hpi_ne]
      _ = 1 := by simp
  rw [hlim_eq] at hprod
  refine hprod.congr fun R => ?_
  dsimp only [Function.comp_def]
  rw [← hftc R]
  congr 3
  dsimp only [θ]
  push_cast
  ring

/-- Along the rays `±(1 - i) s / √2 = i √i (s ξ)`, `Complex.erf` tends to `±1` as `s → +∞`. -/
lemma tendsto_erf_I_mul_sqrt_I {ξ : ℝ} (hξ : ξ ≠ 0) :
    Tendsto (fun s : ℝ =>
        Complex.erf ((Complex.I * Complex.sqrt Complex.I) * ((s * ξ : ℝ) : ℂ)))
      atTop (𝓝 (if ξ < 0 then (1 : ℂ) else -1)) := by
  have hrot : Complex.I * Complex.sqrt Complex.I =
      -Complex.exp (-Complex.I * (Real.pi / 4)) := by
    have hexp_pi : (-1 : ℂ) = Complex.exp (Complex.I * (Real.pi : ℂ)) := by
      rw [mul_comm Complex.I, Complex.exp_pi_mul_I]
    calc
      Complex.I * Complex.sqrt Complex.I
        = Complex.exp ((Real.pi : ℂ) / 2 * Complex.I) *
            Complex.exp (Complex.I * (Real.pi / 4)) := by
          rw [complex_sqrt_I, Complex.exp_pi_div_two_mul_I]
      _ = Complex.exp ((Real.pi : ℂ) / 2 * Complex.I + Complex.I * (Real.pi / 4)) :=
          (Complex.exp_add _ _).symm
      _ = -Complex.exp (-Complex.I * (Real.pi / 4)) := by
          rw [← neg_one_mul, hexp_pi, ← Complex.exp_add]
          congr 1
          ring
  have hconj_lim : Tendsto (fun R : ℝ =>
      Complex.erf ((R : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4)))) atTop (𝓝 1) := by
    have h := (continuous_star.tendsto 1).comp tendsto_erf_ray_pi_div_four
    rw [star_one] at h
    refine h.congr fun R => ?_
    dsimp only [Function.comp_def]
    rw [← erf_conj, star_mul, ← starRingEnd_apply, ← Complex.exp_conj]
    simp only [← starRingEnd_apply, map_mul, map_div₀, map_ofNat, Complex.conj_I,
      Complex.conj_ofReal]
    congr 1
    rw [mul_comm (R : ℂ)]
  rcases lt_or_gt_of_ne hξ with hneg | hpos
  · simp only [hneg, ↓reduceIte]
    have hscale : Tendsto (fun s : ℝ => s * (-ξ)) atTop atTop :=
      Tendsto.atTop_mul_const (neg_pos.mpr hneg) tendsto_id
    refine (hconj_lim.comp hscale).congr fun s => ?_
    dsimp only [Function.comp_def]
    rw [hrot]
    congr 1
    push_cast
    ring
  · simp only [not_lt.mpr hpos.le, ↓reduceIte]
    have hscale : Tendsto (fun s : ℝ => s * ξ) atTop atTop :=
      Tendsto.atTop_mul_const hpos tendsto_id
    have hneg_lim := (continuous_neg.tendsto 1).comp (hconj_lim.comp hscale)
    refine hneg_lim.congr fun s => ?_
    dsimp only [Function.comp_def]
    rw [hrot, ← erf_neg]
    congr 1
    push_cast
    ring

/-- Uniform norm bound for `u ↦ Complex.erf ((I * √I) * u)` on `ℝ`. -/
lemma exists_bound_erf_I_mul_sqrt_I :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ,
      ‖Complex.erf ((Complex.I * Complex.sqrt Complex.I) * (u : ℂ))‖ ≤ M := by
  let g : ℝ → ℂ := fun u => Complex.erf ((Complex.I * Complex.sqrt Complex.I) * (u : ℂ))
  have herf_cont : Continuous Complex.erf :=
    Differentiable.continuous fun z => (Complex.hasDerivAt_erf z).differentiableAt
  have hg_cont : Continuous g :=
    herf_cont.comp (continuous_const.mul Complex.continuous_ofReal)
  have htop : Tendsto g atTop (𝓝 (-1)) := by
    have h := tendsto_erf_I_mul_sqrt_I (ξ := 1) one_ne_zero
    simp only [show ¬((1 : ℝ) < 0) by norm_num, ↓reduceIte] at h
    exact h.congr fun s => by dsimp only [g]; congr 2; push_cast; ring
  have hbot : Tendsto g atBot (𝓝 1) := by
    have h := tendsto_erf_I_mul_sqrt_I (ξ := -1) (by norm_num)
    simp only [show (-1 : ℝ) < 0 by norm_num, ↓reduceIte] at h
    refine (h.comp tendsto_neg_atBot_atTop).congr fun u => ?_
    dsimp only [Function.comp_def, g]
    congr 1
    push_cast
    ring
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (htop (Metric.ball_mem_nhds (-1) zero_lt_one))
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp (hbot (Metric.ball_mem_nhds 1 zero_lt_one))
  let a : ℝ := min R₁ R₂
  let b : ℝ := max R₁ R₂
  obtain ⟨M₀, hM₀⟩ := ((isCompact_Icc (a := a) (b := b)).image hg_cont).isBounded.exists_norm_le
  refine ⟨max 2 M₀, by positivity, fun u => ?_⟩
  by_cases hu1 : R₁ ≤ u
  · have hb : ‖g u - (-1)‖ < 1 := by
      simpa [dist_eq_norm] using hR₁ u hu1
    have hle : ‖g u‖ ≤ 2 := by
      calc
        ‖g u‖ = ‖(g u - (-1)) + (-1)‖ := by ring_nf
        _ ≤ ‖g u - (-1)‖ + ‖(-1 : ℂ)‖ := norm_add_le _ _
        _ ≤ 1 + 1 := by linarith [norm_neg (1 : ℂ), norm_one (α := ℂ)]
        _ = 2 := by norm_num
    exact hle.trans (le_max_left _ _)
  · by_cases hu2 : u ≤ R₂
    · have hb : ‖g u - 1‖ < 1 := by
        simpa [dist_eq_norm] using hR₂ u hu2
      have hle : ‖g u‖ ≤ 2 := by
        calc
          ‖g u‖ = ‖(g u - 1) + 1‖ := by ring_nf
          _ ≤ ‖g u - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ ≤ 1 + 1 := by linarith [norm_one (α := ℂ)]
          _ = 2 := by norm_num
      exact hle.trans (le_max_left _ _)
    · push Not at hu1 hu2
      have hu_mem : u ∈ Icc a b :=
        ⟨(min_le_right _ _).trans hu2.le, hu1.le.trans (le_max_left _ _)⟩
      exact (hM₀ (g u) ⟨u, hu_mem, rfl⟩).trans (le_max_right _ _)

/-- Cauchy derivative estimate `‖deriv f c‖ ≤ M / r` from a sphere bound `‖f z‖ ≤ M` on
`Metric.sphere c r`. -/
lemma cauchy_deriv_norm_le {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Ω) {c : ℂ} {r M : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall c r ⊆ Ω) (hM : ∀ z ∈ Metric.sphere c r, ‖f z‖ ≤ M) :
    ‖deriv f c‖ ≤ M / r := by
  have hcauchy := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
    hΩ hball hf (Metric.mem_ball_self hr)
  rw [← hcauchy]
  have hsphere : ∀ z ∈ Metric.sphere c r, ‖((z - c) ^ 2)⁻¹ • f z‖ ≤ M / r ^ 2 := by
    intro z hz
    have hdist : ‖z - c‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    rw [smul_eq_mul, norm_mul, norm_inv, norm_pow, hdist, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hM z hz) (sq_nonneg r)
  calc
    ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r), ((z - c) ^ 2)⁻¹ • f z‖
      ≤ r * (M / r ^ 2) :=
        circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le hsphere
    _ = M / r := by field_simp [hr.ne']

/-- Cauchy integral convergence `deriv (f t) c → 0` as `t → 0⁺` for holomorphic families
`f t` converging pointwise to a constant `L` with uniform sphere bounds. -/
lemma cauchy_deriv_tendsto_zero {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℝ → ℂ → ℂ}
    {c L : ℂ} {r M : ℝ} (hr : 0 < r) (hball : Metric.closedBall c r ⊆ Ω)
    (hf_holo : ∀ᶠ t in 𝓝[>] (0 : ℝ), DifferentiableOn ℂ (f t) Ω)
    (hf_lim : ∀ z ∈ Ω, Tendsto (fun t => f t z) (𝓝[>] 0) (𝓝 L))
    (hf_bound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ Metric.sphere c r, ‖f t z‖ ≤ M) :
    Tendsto (fun t => deriv (f t) c) (𝓝[>] 0) (𝓝 0) := by
  have hconst_c : ((2 * Real.pi * Complex.I : ℂ)⁻¹ •
      ∮ z in C(c, r), ((z - c) ^ 2)⁻¹ • L) = 0 := by
    have h := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
      (c := c) (w₀ := c) isOpen_univ (subset_univ _) (differentiableOn_const L)
      (Metric.mem_ball_self hr)
    simpa using h
  rw [← hconst_c]
  have hint_lim : Tendsto (fun t : ℝ =>
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap c r) θ • ((circleMap c r θ - c) ^ 2)⁻¹ • f t (circleMap c r θ))
      (𝓝[>] 0)
      (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap c r) θ • ((circleMap c r θ - c) ^ 2)⁻¹ • L)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => r * (r⁻¹ ^ 2 * |M|)) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hf_holo] with t ht
      have hcont : ContinuousOn (fun θ : ℝ =>
          deriv (circleMap c r) θ • ((circleMap c r θ - c) ^ 2)⁻¹ • f t (circleMap c r θ))
          (uIcc 0 (2 * Real.pi)) := by
        have h1 : Continuous (fun θ : ℝ => deriv (circleMap c r) θ) := by
          have heq : (fun θ : ℝ => deriv (circleMap c r) θ) =
              fun θ : ℝ => circleMap 0 r θ * Complex.I :=
            funext fun θ => deriv_circleMap c r θ
          rw [heq]; fun_prop
        have h2 : ContinuousOn (fun θ : ℝ => f t (circleMap c r θ)) (uIcc 0 (2 * Real.pi)) :=
          (ht.continuousOn.mono hball).comp (continuous_circleMap c r).continuousOn
            (fun θ _ => circleMap_mem_closedBall c hr.le θ)
        have h3 : ContinuousOn (fun θ : ℝ => ((circleMap c r θ - c) ^ 2)⁻¹)
            (uIcc 0 (2 * Real.pi)) := by
          refine ContinuousOn.inv₀ (by fun_prop) fun θ _ hzero => ?_
          have hne : circleMap c r θ - c ≠ 0 := by
            intro hsub
            have hnorm := congr_arg norm hsub
            simp [hr.ne'] at hnorm
          exact pow_ne_zero 2 hne hzero
        exact (h1.continuousOn.smul (h3.smul h2))
      exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [hf_bound] with t ht
      refine Filter.Eventually.of_forall fun θ _ => ?_
      have hmem : circleMap c r θ ∈ Metric.sphere c r := circleMap_mem_sphere c hr.le θ
      have hsub_norm : ‖circleMap c r θ - c‖ = r := by
        simpa [Metric.mem_sphere, dist_eq_norm] using hmem
      have hd_norm : ‖deriv (circleMap c r) θ‖ = r := by
        rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one]
        simpa [Metric.mem_sphere, dist_eq_norm] using circleMap_mem_sphere 0 hr.le θ
      rw [smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, hd_norm, norm_inv, norm_pow, inv_pow,
        hsub_norm]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ((ht _ hmem).trans (le_abs_self M)) (by positivity)) hr.le
    · refine Filter.Eventually.of_forall fun θ _ => ?_
      have hmem : circleMap c r θ ∈ Ω := hball (circleMap_mem_closedBall c hr.le θ)
      exact ((hf_lim _ hmem).const_smul _).const_smul _
  have hsmul_lim := hint_lim.const_smul ((2 * Real.pi * Complex.I : ℂ)⁻¹)
  refine hsmul_lim.congr' ?_
  filter_upwards [hf_holo] with t ht
  have hcauchy := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
    hΩ hball ht (Metric.mem_ball_self hr)
  simpa [circleIntegral] using hcauchy

end InitialConvergence

end Papers.arxiv_2102_11795
