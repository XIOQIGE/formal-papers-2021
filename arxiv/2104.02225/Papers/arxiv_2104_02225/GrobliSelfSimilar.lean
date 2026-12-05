module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Boris Khesin and Hanchun Wang,
"The Golden Ratio and Hydrodynamics", arXiv:2104.02225 (v1),
https://arxiv.org/abs/2104.02225. Original paper copyright (c) 2021 Boris Khesin and
Hanchun Wang, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2104_02225.PlanarVortices
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.MeanValue
/-!
# Two-Vortex Global Uniqueness and Gröbli's Three-Vortex Self-Similar Motion
This module formalizes under standard Lean axioms two results from *"Dynamics of point vortices"*
in Boris Khesin and Hanchun Wang, *The Golden Ratio and Hydrodynamics* (`arXiv:2104.02225v1`):
$N = 2$ separation conservation and global Helmholtz uniqueness on $\mathbb{R}$, contrasted with
Gröbli's $N = 3$ expanding and collapsing logarithmic spirals for $\Gamma = (3, -2, 6)$.
## Main declarations
* `Papers.arxiv_2104_02225.IsPlanarPointVortexSystemOn.norm_sub_eq_of_two`,
  `Papers.arxiv_2104_02225.IsPlanarPointVortexSystemOn.eq_helmholtzRotatingPair`,
  `Papers.arxiv_2104_02225.IsPlanarPointVortexSystemOn.eq_helmholtzDipole`: $N = 2$ separation
  conservation and global Helmholtz classification.
* `Papers.arxiv_2104_02225.grobliCirculations`,
  `Papers.arxiv_2104_02225.sum_inv_grobliCirculations`,
  `Papers.arxiv_2104_02225.grobliExpandingConfig`,
  `Papers.arxiv_2104_02225.grobliCollapsingConfig`: $(3, -2, 6)$ circulations and zero-impulse
  scalene triangles.
* `Papers.arxiv_2104_02225.grobliExpandingRate`,
  `Papers.arxiv_2104_02225.grobliCollapsingRate`,
  `Papers.arxiv_2104_02225.grobliCollapseTime`,
  `Papers.arxiv_2104_02225.grobliExpandingTrajectory`,
  `Papers.arxiv_2104_02225.grobliCollapsingTrajectory`,
  `Papers.arxiv_2104_02225.isPlanarPointVortexSystemOn_grobliExpandingTrajectory`,
  `Papers.arxiv_2104_02225.isPlanarPointVortexSystemOn_grobliCollapsingTrajectory`: self-similar
  three-vortex dynamics.
## Source correspondence
* `` (`goldenhydro2.tex`, lines 334–358) —
  `Papers.arxiv_2104_02225.IsPlanarPointVortexSystemOn.norm_sub_eq_of_two`,
  `Papers.arxiv_2104_02225.IsPlanarPointVortexSystemOn.eq_helmholtzRotatingPair`,
  `Papers.arxiv_2104_02225.IsPlanarPointVortexSystemOn.eq_helmholtzDipole`.
* `` (`goldenhydro2.tex`, lines 361–374) —
  `Papers.arxiv_2104_02225.grobliCirculations`,
  `Papers.arxiv_2104_02225.sum_inv_grobliCirculations`,
  `Papers.arxiv_2104_02225.grobliExpandingTrajectory`,
  `Papers.arxiv_2104_02225.grobliCollapsingTrajectory`,
  `Papers.arxiv_2104_02225.isPlanarPointVortexSystemOn_grobliExpandingTrajectory`,
  `Papers.arxiv_2104_02225.isPlanarPointVortexSystemOn_grobliCollapsingTrajectory`,
  `Papers.arxiv_2104_02225.tendsto_norm_grobliExpandingTrajectory_sub_atTop`,
  `Papers.arxiv_2104_02225.tendsto_norm_grobliCollapsingTrajectory_sub_nhdsWithin`.
## Formalization Notes
None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2104_02225
open Filter Set TauCeti.PDE

/-! ### Two-vortex separation conservation and global Helmholtz uniqueness -/
private lemma filter_lt_fin_two :
    Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2) = {(0, 1)} := by
  ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp
private lemma two_vortex_ne_zero {Γ₀ Γ₁ : ℝ} (hΓ₀ : Γ₀ ≠ 0) (hΓ₁ : Γ₁ ≠ 0) :
    ∀ j : Fin 2, (![Γ₀, Γ₁] : Fin 2 → ℝ) j ≠ 0 := by intro j; fin_cases j <;> assumption
private lemma eq_of_hasDerivAt_zero {f : ℝ → ℂ} (hf : ∀ s, HasDerivAt f 0 s) (t : ℝ) : f t = f 0 :=
  convex_univ.isPreconnected.eq_of_hasDerivWithinAt_zero
    (fun s _ ↦ (hf s).hasDerivWithinAt) (mem_univ t) (mem_univ 0)
/-- **Conservation of inter-vortex distance for $N = 2$** on any convex $J \subseteq \mathbb{R}$. -/
theorem IsPlanarPointVortexSystemOn.norm_sub_eq_of_two {Γ₀ Γ₁ : ℝ} {J : Set ℝ} {z : ℝ → Fin 2 → ℂ}
    (hz : IsPlanarPointVortexSystemOn 2 ![Γ₀, Γ₁] J z) (hΓ₀ : Γ₀ ≠ 0) (hΓ₁ : Γ₁ ≠ 0)
    (hJ : Convex ℝ J) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    ‖z t₁ 0 - z t₁ 1‖ = ‖z t₂ 0 - z t₂ 1‖ := by
  have hH := hz.planarPointVortexHamiltonian_eq (two_vortex_ne_zero hΓ₀ hΓ₁) hJ ht₁ ht₂
  simp only [planarPointVortexHamiltonian_apply, filter_lt_fin_two, Finset.sum_singleton,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hH
  have hc : -(1 / (4 * Real.pi)) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero (by positivity))
  have hlog : Real.log ‖z t₁ 0 - z t₁ 1‖ = Real.log ‖z t₂ 0 - z t₂ 1‖ :=
    mul_left_cancel₀ hΓ₁ (mul_left_cancel₀ hΓ₀ (mul_left_cancel₀ hc (by linear_combination hH)))
  have hp : ∀ {t}, t ∈ J → 0 < ‖z t 0 - z t 1‖ := fun ht ↦ norm_pos_iff.mpr
    (sub_ne_zero.mpr ((isPlanarPointVortexSystemOn_iff.mp hz).1 _ ht (by decide)))
  exact Real.log_injOn_pos (mem_Ioi.mpr (hp ht₁)) (mem_Ioi.mpr (hp ht₂)) hlog
/-- **Global uniqueness of Helmholtz's rotating pair** ($\Gamma_0 + \Gamma_1 \neq 0$). -/
theorem IsPlanarPointVortexSystemOn.eq_helmholtzRotatingPair {Γ₀ Γ₁ : ℝ} {z : ℝ → Fin 2 → ℂ}
    (hz : IsPlanarPointVortexSystemOn 2 ![Γ₀, Γ₁] univ z) (hΓ₀ : Γ₀ ≠ 0) (hΓ₁ : Γ₁ ≠ 0)
    (hsum : Γ₀ + Γ₁ ≠ 0) : z = helmholtzRotatingPair Γ₀ Γ₁ (z 0 0) (z 0 1) := by
  have hΓ := two_vortex_ne_zero hΓ₀ hΓ₁
  have hvel := (isPlanarPointVortexSystemOn_iff_velocity hΓ).mp hz
  set d : ℝ → ℂ := fun s ↦ z s 0 - z s 1; set ω : ℝ := (Γ₀ + Γ₁) / (4 * Real.pi * ‖d 0‖ ^ 2)
  have hd_norm : ∀ t, ‖d t‖ = ‖d 0‖ := fun t ↦
    hz.norm_sub_eq_of_two hΓ₀ hΓ₁ convex_univ (mem_univ t) (mem_univ 0)
  have hd_deriv : ∀ t, HasDerivAt d (Complex.ofReal ω * Complex.I * d t) t := fun t ↦ by
    refine ((hasDerivWithinAt_univ.mp (hvel.2 t (mem_univ t) 0)).sub
      (hasDerivWithinAt_univ.mp (hvel.2 t (mem_univ t) 1))).congr_deriv ?_
    simp only [kirchhoffVelocity_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_self, planarBiotSavartKernel_zero, smul_zero, zero_add, add_zero]
    rw [planarBiotSavartKernel_sub_comm (z t 1) (z t 0),
      show z t 0 - z t 1 = d t from rfl, planarBiotSavartKernel_def, hd_norm t]
    simp only [Complex.real_smul, ω]; push_cast; ring
  have hd_eq : ∀ t, d t = Complex.exp (Complex.ofReal (ω * t) * Complex.I) * d 0 := fun t ↦ by
    have hgt := eq_of_hasDerivAt_zero (f := fun s ↦
        Complex.exp (-(Complex.ofReal (ω * s) * Complex.I)) * d s) (fun s ↦ by
      have hexp := ((((hasDerivAt_id s).const_mul ω).ofReal_comp).mul_const Complex.I).neg.cexp
      exact (hexp.mul (hd_deriv s)).congr_deriv (by simp; ring)) t
    change Complex.exp (-(Complex.ofReal (ω * t) * Complex.I)) * d t =
      Complex.exp (-(Complex.ofReal (ω * 0) * Complex.I)) * d 0 at hgt
    rw [mul_zero, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul] at hgt
    rw [← hgt, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  set w := helmholtzRotatingPair Γ₀ Γ₁ (z 0 0) (z 0 1)
  have hw := isPlanarPointVortexSystemOn_helmholtzRotatingPair hsum
    (hvel.1 0 (mem_univ 0) (by decide : (0 : Fin 2) ≠ 1))
  have hsumC : (Γ₀ : ℂ) + (Γ₁ : ℂ) ≠ 0 := mod_cast hsum; ext t j
  have hM : linearImpulse ![Γ₀, Γ₁] (z t) = linearImpulse ![Γ₀, Γ₁] (w t) :=
    (hz.linearImpulse_eq hΓ convex_univ (mem_univ t) (mem_univ 0)).trans <| by
      simpa [w] using (hw.linearImpulse_eq hΓ convex_univ (mem_univ 0) (mem_univ t))
  simp only [linearImpulse_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.real_smul] at hM
  have hdw : z t 0 - z t 1 = w t 0 - w t 1 := by
    simpa only [w, helmholtzRotatingPair_apply_zero, helmholtzRotatingPair_apply_one, d, ω,
      add_sub_add_left_eq_sub, ← mul_sub, sub_sub_sub_cancel_right] using hd_eq t
  fin_cases j
  · change z t 0 = w t 0; exact mul_left_cancel₀ hsumC (by linear_combination hM + (Γ₁ : ℂ) * hdw)
  · change z t 1 = w t 1; exact mul_left_cancel₀ hsumC (by linear_combination hM - (Γ₀ : ℂ) * hdw)
/-- **Global uniqueness of Helmholtz's translating dipole** ($\Gamma = (\gamma, -\gamma)$). -/
theorem IsPlanarPointVortexSystemOn.eq_helmholtzDipole {γ : ℝ} {z : ℝ → Fin 2 → ℂ}
    (hz : IsPlanarPointVortexSystemOn 2 ![γ, -γ] univ z) (hγ : γ ≠ 0) :
    z = helmholtzDipole γ (z 0 0) (z 0 1) := by
  have hvel := (isPlanarPointVortexSystemOn_iff_velocity
    (two_vortex_ne_zero hγ (neg_ne_zero.mpr hγ))).mp hz
  have hv : ∀ (t : ℝ) (j : Fin 2), HasDerivAt (fun s ↦ z s j)
      ((-(γ / 2)) • planarBiotSavartKernel (z t 0 - z t 1)) t := fun t j ↦ by
    refine (hasDerivWithinAt_univ.mp (hvel.2 t (mem_univ t) j)).congr_deriv ?_; fin_cases j
    · simp only [Fin.zero_eta, kirchhoffVelocity_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_self, planarBiotSavartKernel_zero, smul_zero, zero_add, smul_smul]
      congr 1; ring
    · simp only [Fin.mk_one, kirchhoffVelocity_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_self, planarBiotSavartKernel_zero, smul_zero, add_zero]
      rw [planarBiotSavartKernel_sub_comm (z t 1) (z t 0), smul_neg, ← neg_smul, smul_smul]
      congr 1; ring
  have hdiff : ∀ t, z t 0 - z t 1 = z 0 0 - z 0 1 := fun t ↦
    eq_of_hasDerivAt_zero (fun s ↦ ((hv s 0).sub (hv s 1)).congr_deriv (sub_self _)) t
  set v : ℂ := (-(γ / 2)) • planarBiotSavartKernel (z 0 0 - z 0 1); ext t j
  have heq := eq_of_hasDerivAt_zero (f := fun r ↦ z r j - r • v) (fun s ↦ by
    have hzj : HasDerivAt (fun r ↦ z r j) v s := by simpa only [v, hdiff s] using hv s j
    have hlin : HasDerivAt (fun r : ℝ ↦ r • v) v s := by simpa using (hasDerivAt_id s).smul_const v
    exact (hzj.sub hlin).congr_deriv (sub_self v)) t
  change z t j - t • v = z 0 j - (0 : ℝ) • v at heq
  rw [zero_smul, sub_zero, sub_eq_iff_eq_add] at heq
  fin_cases j <;> simpa [helmholtzDipole_apply_zero, helmholtzDipole_apply_one, v] using heq
/-! ### Gröbli's $N = 3$ circulations, scalene configurations, and velocity eigen-identities -/

/-- Gröbli's three-vortex circulation tuple $\Gamma = (3, -2, 6)$ admitting self-similar motion. -/
def grobliCirculations : Fin 3 → ℝ := ![3, -2, 6]
/-- Definitional unfolding of `grobliCirculations`. -/
theorem grobliCirculations_def : grobliCirculations = ![3, -2, 6] := rfl
@[simp, grind =] theorem grobliCirculations_apply_zero : grobliCirculations 0 = 3 := rfl
@[simp, grind =] theorem grobliCirculations_apply_one : grobliCirculations 1 = -2 := rfl
@[simp, grind =] theorem grobliCirculations_apply_two : grobliCirculations 2 = 6 := rfl
/-- Each strength in `grobliCirculations` is nonzero. -/
theorem grobliCirculations_ne_zero (j : Fin 3) : grobliCirculations j ≠ 0 := by fin_cases j <;> simp
/-- **Vanishing harmonic circulation sum:** $\sum_{j=0}^2 \Gamma_j^{-1} = 0$. -/
theorem sum_inv_grobliCirculations : ∑ j : Fin 3, (grobliCirculations j)⁻¹ = 0 := by
  rw [Fin.sum_univ_three, grobliCirculations_apply_zero, grobliCirculations_apply_one,
    grobliCirculations_apply_two]; norm_num
/-- Initial scalene three-vortex configuration $(2 - 2\sqrt{3}\,i,\; -3\sqrt{3}\,i,\; -1)$. -/
def grobliExpandingConfig : Fin 3 → ℂ :=
  ![2 - 2 * Complex.ofReal √3 * Complex.I, -3 * Complex.ofReal √3 * Complex.I, -1]
/-- Definitional unfolding of `grobliExpandingConfig`. -/
theorem grobliExpandingConfig_def : grobliExpandingConfig =
    ![2 - 2 * Complex.ofReal √3 * Complex.I, -3 * Complex.ofReal √3 * Complex.I, -1] := rfl
@[simp, grind =] theorem grobliExpandingConfig_apply_zero :
    grobliExpandingConfig 0 = 2 - 2 * Complex.ofReal √3 * Complex.I := rfl
@[simp, grind =] theorem grobliExpandingConfig_apply_one : grobliExpandingConfig 1 =
    -3 * Complex.ofReal √3 * Complex.I := rfl
@[simp, grind =] theorem grobliExpandingConfig_apply_two : grobliExpandingConfig 2 = -1 := rfl
/-- Initial scalene three-vortex configuration $(2 + 2\sqrt{3}\,i,\; 3\sqrt{3}\,i,\; -1)$. -/
def grobliCollapsingConfig : Fin 3 → ℂ :=
  ![2 + 2 * Complex.ofReal √3 * Complex.I, 3 * Complex.ofReal √3 * Complex.I, -1]
/-- Definitional unfolding of `grobliCollapsingConfig`. -/
theorem grobliCollapsingConfig_def : grobliCollapsingConfig =
    ![2 + 2 * Complex.ofReal √3 * Complex.I, 3 * Complex.ofReal √3 * Complex.I, -1] := rfl
@[simp, grind =] theorem grobliCollapsingConfig_apply_zero :
    grobliCollapsingConfig 0 = 2 + 2 * Complex.ofReal √3 * Complex.I := rfl
@[simp, grind =] theorem grobliCollapsingConfig_apply_one : grobliCollapsingConfig 1 =
    3 * Complex.ofReal √3 * Complex.I := rfl
@[simp, grind =] theorem grobliCollapsingConfig_apply_two : grobliCollapsingConfig 2 = -1 := rfl
private lemma grobliCollapsingConfig_eq_conj (j : Fin 3) :
    grobliCollapsingConfig j = starRingEnd ℂ (grobliExpandingConfig j) := by
  fin_cases j <;> simp [map_ofNat]
private lemma sq_sqrt_three : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma complex_norm_sq_of_re_im {z : ℂ} {x y : ℝ}
    (hz : z = Complex.ofReal x + Complex.ofReal y * Complex.I) : ‖z‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [hz, Complex.sq_norm, Complex.normSq_apply]; simp [sq]
/-- **Distinct side-length squares $(7, 21, 28)$ of `grobliExpandingConfig`**. -/
theorem norm_grobliExpandingConfig_sub_sq :
    ‖grobliExpandingConfig 0 - grobliExpandingConfig 1‖ ^ 2 = 7 ∧
      ‖grobliExpandingConfig 0 - grobliExpandingConfig 2‖ ^ 2 = 21 ∧
      ‖grobliExpandingConfig 1 - grobliExpandingConfig 2‖ ^ 2 = 28 :=
  ⟨by rw [complex_norm_sq_of_re_im (x := 2) (y := √3) (by simp; ring), sq_sqrt_three]; norm_num,
    by rw [complex_norm_sq_of_re_im (x := 3) (y := -2 * √3) (by simp; ring)]
       linear_combination 4 * sq_sqrt_three,
    by rw [complex_norm_sq_of_re_im (x := 1) (y := -3 * √3) (by simp; ring)]
       linear_combination 9 * sq_sqrt_three⟩
/-- **Distinct side-length squares $(7, 21, 28)$ of `grobliCollapsingConfig`**. -/
theorem norm_grobliCollapsingConfig_sub_sq :
    ‖grobliCollapsingConfig 0 - grobliCollapsingConfig 1‖ ^ 2 = 7 ∧
      ‖grobliCollapsingConfig 0 - grobliCollapsingConfig 2‖ ^ 2 = 21 ∧
      ‖grobliCollapsingConfig 1 - grobliCollapsingConfig 2‖ ^ 2 = 28 := by
  have h : ∀ j k, ‖grobliCollapsingConfig j - grobliCollapsingConfig k‖ =
      ‖grobliExpandingConfig j - grobliExpandingConfig k‖ := fun j k ↦ by
    rw [grobliCollapsingConfig_eq_conj, grobliCollapsingConfig_eq_conj, ← map_sub]
    exact Complex.norm_conj _
  simp_rw [h]; exact norm_grobliExpandingConfig_sub_sq
/-- **Pairwise distinctness of vertices in `grobliExpandingConfig`.** -/
theorem pairwise_ne_grobliExpandingConfig :
    Pairwise fun j k ↦ grobliExpandingConfig j ≠ grobliExpandingConfig k := by
  obtain ⟨h01s, h02s, h12s⟩ := norm_grobliExpandingConfig_sub_sq
  have hne : ∀ {j k} {c : ℝ}, ‖grobliExpandingConfig j - grobliExpandingConfig k‖ ^ 2 = c →
      c ≠ 0 → grobliExpandingConfig j ≠ grobliExpandingConfig k := fun hs hc h ↦ by
    rw [h, sub_self, norm_zero, zero_pow two_ne_zero] at hs; exact hc hs.symm
  intro j k hjk; fin_cases j <;> fin_cases k <;> first
    | exact absurd rfl hjk | exact hne h01s (by norm_num) | exact (hne h01s (by norm_num)).symm
    | exact hne h02s (by norm_num) | exact (hne h02s (by norm_num)).symm
    | exact hne h12s (by norm_num) | exact (hne h12s (by norm_num)).symm
/-- **Pairwise distinctness of vertices in `grobliCollapsingConfig`.** -/
theorem pairwise_ne_grobliCollapsingConfig :
    Pairwise fun j k ↦ grobliCollapsingConfig j ≠ grobliCollapsingConfig k := fun j k hjk h ↦ by
  rw [grobliCollapsingConfig_eq_conj, grobliCollapsingConfig_eq_conj] at h
  exact pairwise_ne_grobliExpandingConfig hjk (RingHom.injective (starRingEnd ℂ) h)
/-- **Vanishing complex linear impulse of `grobliExpandingConfig`.** -/
theorem linearImpulse_grobliExpandingConfig :
    linearImpulse grobliCirculations grobliExpandingConfig = 0 := by
  rw [linearImpulse_apply, Fin.sum_univ_three]; simp only [Fin.isValue,
    grobliCirculations_apply_zero, grobliExpandingConfig_apply_zero, grobliCirculations_apply_one,
    grobliExpandingConfig_apply_one, grobliCirculations_apply_two, grobliExpandingConfig_apply_two,
    Complex.real_smul]; push_cast; ring
/-- **Vanishing angular impulse of `grobliExpandingConfig`.** -/
theorem angularImpulse_grobliExpandingConfig :
    angularImpulse grobliCirculations grobliExpandingConfig = 0 := by
  have hn0 : ‖grobliExpandingConfig 0‖ ^ 2 = 16 := by
    rw [complex_norm_sq_of_re_im (x := 2) (y := -2 * √3) (by simp; ring)]
    linear_combination 4 * sq_sqrt_three
  have hn1 : ‖grobliExpandingConfig 1‖ ^ 2 = 27 := by
    rw [complex_norm_sq_of_re_im (x := 0) (y := -3 * √3) (by simp)]
    linear_combination 9 * sq_sqrt_three
  rw [angularImpulse_apply, Fin.sum_univ_three, hn0, hn1,
    show ‖grobliExpandingConfig 2‖ ^ 2 = 1 by simp]
  simp only [Fin.isValue, grobliCirculations_apply_zero, grobliCirculations_apply_one,
    grobliCirculations_apply_two]; norm_num
/-- **Vanishing complex linear impulse of `grobliCollapsingConfig`.** -/
theorem linearImpulse_grobliCollapsingConfig :
    linearImpulse grobliCirculations grobliCollapsingConfig = 0 := by
  rw [linearImpulse_apply, Fin.sum_univ_three]; simp only [Fin.isValue,
    grobliCirculations_apply_zero, grobliCollapsingConfig_apply_zero, grobliCirculations_apply_one,
    grobliCollapsingConfig_apply_one, grobliCirculations_apply_two,
    grobliCollapsingConfig_apply_two, Complex.real_smul]; push_cast; ring
/-- **Vanishing angular impulse of `grobliCollapsingConfig`.** -/
theorem angularImpulse_grobliCollapsingConfig :
    angularImpulse grobliCirculations grobliCollapsingConfig = 0 := by
  rw [angularImpulse_apply, Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦ by
    rw [grobliCollapsingConfig_eq_conj, Complex.norm_conj],
    ← angularImpulse_apply, angularImpulse_grobliExpandingConfig]
/-- Complex homographic expansion rate $\frac{\sqrt{3} + 5 i}{56 \pi}$. -/
def grobliExpandingRate : ℂ := (Complex.ofReal √3 + 5 * Complex.I) / (56 * Real.pi)
/-- Definitional unfolding of `grobliExpandingRate`. -/
theorem grobliExpandingRate_def : grobliExpandingRate =
    (Complex.ofReal √3 + 5 * Complex.I) / (56 * Real.pi) := rfl
/-- Complex homographic collapse rate $\frac{-\sqrt{3} + 5 i}{56 \pi}$. -/
def grobliCollapsingRate : ℂ := (-Complex.ofReal √3 + 5 * Complex.I) / (56 * Real.pi)
/-- Definitional unfolding of `grobliCollapsingRate`. -/
theorem grobliCollapsingRate_def : grobliCollapsingRate =
    (-Complex.ofReal √3 + 5 * Complex.I) / (56 * Real.pi) := rfl
private lemma re_div_fifty_six_pi (a b : ℝ) :
    ((Complex.ofReal a + Complex.ofReal b * Complex.I) / (56 * Real.pi)).re =
      a / (56 * Real.pi) := by
  have h : (Complex.ofReal a + Complex.ofReal b * Complex.I) / (56 * Real.pi) =
      Complex.ofReal (a / (56 * Real.pi)) + Complex.ofReal (b / (56 * Real.pi)) * Complex.I := by
    push_cast; ring
  rw [h, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
/-- Strictly positive real part $0 < \mathrm{Re}(\lambda_+)$ of `grobliExpandingRate`. -/
theorem grobliExpandingRate_re_pos : 0 < grobliExpandingRate.re := by
  rw [grobliExpandingRate_def, show (5 : ℂ) = Complex.ofReal 5 by norm_cast, re_div_fifty_six_pi]
  positivity
/-- Strictly negative real part $\mathrm{Re}(\lambda_-) < 0$ of `grobliCollapsingRate`. -/
theorem grobliCollapsingRate_re_neg : grobliCollapsingRate.re < 0 := by
  rw [grobliCollapsingRate_def, show -Complex.ofReal √3 = Complex.ofReal (-√3) by push_cast; ring,
    show (5 : ℂ) = Complex.ofReal 5 by norm_cast, re_div_fifty_six_pi, neg_div, neg_lt_zero]
  positivity
/-- **Homographic velocity eigen-identity for `grobliExpandingConfig`.** -/
theorem half_smul_kirchhoffVelocity_grobliExpandingConfig (j : Fin 3) :
    (1 / 2 : ℝ) • kirchhoffVelocity grobliCirculations grobliExpandingConfig j =
      grobliExpandingRate * grobliExpandingConfig j := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs3 : (Complex.ofReal √3) ^ 2 = 3 := mod_cast sq_sqrt_three
  obtain ⟨h01, h02, h12⟩ := norm_grobliExpandingConfig_sub_sq
  have h01C : ((‖grobliExpandingConfig 0 - grobliExpandingConfig 1‖ : ℂ) ^ 2) = 7 := mod_cast h01
  have h02C : ((‖grobliExpandingConfig 0 - grobliExpandingConfig 2‖ : ℂ) ^ 2) = 21 := mod_cast h02
  have h12C : ((‖grobliExpandingConfig 1 - grobliExpandingConfig 2‖ : ℂ) ^ 2) = 28 := mod_cast h12
  fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, kirchhoffVelocity_apply,
      Fin.sum_univ_three, sub_self, planarBiotSavartKernel_zero, smul_zero, zero_add, add_zero] <;>
    simp only [planarBiotSavartKernel_def, grobliExpandingRate_def, Complex.real_smul,
      norm_sub_rev (grobliExpandingConfig 1) (grobliExpandingConfig 0),
      norm_sub_rev (grobliExpandingConfig 2) (grobliExpandingConfig 0),
      norm_sub_rev (grobliExpandingConfig 2) (grobliExpandingConfig 1)]
  all_goals
    (try rw [h01C]); (try rw [h02C]); (try rw [h12C])
    simp only [grobliCirculations_apply_zero, grobliCirculations_apply_one,
      grobliCirculations_apply_two, grobliExpandingConfig_apply_zero,
      grobliExpandingConfig_apply_one, grobliExpandingConfig_apply_two]
    push_cast; field_simp; ring_nf; (try rw [hs3]); (try rw [Complex.I_sq]); ring
private lemma planarBiotSavartKernel_conj (u : ℂ) :
    planarBiotSavartKernel (starRingEnd ℂ u) = -starRingEnd ℂ (planarBiotSavartKernel u) := by
  rw [planarBiotSavartKernel_def, planarBiotSavartKernel_def, Complex.norm_conj, map_div₀, map_mul,
    Complex.conj_I, show starRingEnd ℂ (2 * (Real.pi : ℂ) * (‖u‖ : ℂ) ^ 2) =
      2 * (Real.pi : ℂ) * (‖u‖ : ℂ) ^ 2 by simp [map_ofNat]]; ring
/-- **Homographic velocity eigen-identity for `grobliCollapsingConfig`.** -/
theorem half_smul_kirchhoffVelocity_grobliCollapsingConfig (j : Fin 3) :
    (1 / 2 : ℝ) • kirchhoffVelocity grobliCirculations grobliCollapsingConfig j =
      grobliCollapsingRate * grobliCollapsingConfig j := by
  have hvel : kirchhoffVelocity grobliCirculations grobliCollapsingConfig j =
      -starRingEnd ℂ (kirchhoffVelocity grobliCirculations grobliExpandingConfig j) := by
    rw [kirchhoffVelocity_apply, kirchhoffVelocity_apply, map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [grobliCollapsingConfig_eq_conj, grobliCollapsingConfig_eq_conj, ← map_sub,
        planarBiotSavartKernel_conj, Complex.real_smul, Complex.real_smul, map_mul,
        Complex.conj_ofReal, mul_neg]
  have hconj : -starRingEnd ℂ grobliExpandingRate = grobliCollapsingRate := by
    rw [grobliExpandingRate_def, grobliCollapsingRate_def, map_div₀]; simp [map_ofNat]; ring
  rw [hvel, smul_neg, Complex.real_smul, ← Complex.conj_ofReal (1 / 2 : ℝ), ← map_mul,
    ← Complex.real_smul, half_smul_kirchhoffVelocity_grobliExpandingConfig, map_mul, ← neg_mul,
    hconj, ← grobliCollapsingConfig_eq_conj]
/-! ### Gröbli's self-similar expanding and collapsing three-vortex trajectories -/
/-- Characteristic collapse/expansion timescale $T = \frac{28 \pi}{\sqrt{3}} > 0$. -/
def grobliCollapseTime : ℝ := 28 * Real.pi / √3
/-- Definitional unfolding of `grobliCollapseTime`. -/
theorem grobliCollapseTime_def : grobliCollapseTime = 28 * Real.pi / √3 := rfl
/-- Strict positivity $0 < T$ of `grobliCollapseTime`. -/
theorem grobliCollapseTime_pos : 0 < grobliCollapseTime := by
  rw [grobliCollapseTime_def]; positivity
private lemma expand_scale_pos {t : ℝ} (ht : t ∈ Ioi (-grobliCollapseTime)) :
    0 < 1 + t / grobliCollapseTime := by
  linarith [(lt_div_iff₀ grobliCollapseTime_pos).mpr
    (by linarith [mem_Ioi.mp ht] : -1 * grobliCollapseTime < t)]
private lemma collapse_scale_pos {t : ℝ} (ht : t ∈ Iio grobliCollapseTime) :
    0 < 1 - t / grobliCollapseTime := by
  linarith [(div_lt_one grobliCollapseTime_pos).mpr (mem_Iio.mp ht)]
/-- Gröbli's self-similar expanding trajectory on $(-T, \infty)$. -/
def grobliExpandingTrajectory (t : ℝ) (j : Fin 3) : ℂ :=
  Complex.ofReal (√(1 + t / grobliCollapseTime)) *
    Complex.exp (Complex.ofReal ((5 / (2 * √3)) * Real.log (1 + t / grobliCollapseTime)) *
      Complex.I) * grobliExpandingConfig j
/-- Definitional unfolding of `grobliExpandingTrajectory`. -/
theorem grobliExpandingTrajectory_def (t : ℝ) (j : Fin 3) : grobliExpandingTrajectory t j =
    Complex.ofReal (√(1 + t / grobliCollapseTime)) *
      Complex.exp (Complex.ofReal ((5 / (2 * √3)) * Real.log (1 + t / grobliCollapseTime)) *
        Complex.I) * grobliExpandingConfig j := rfl
@[simp, grind =] theorem grobliExpandingTrajectory_zero :
    grobliExpandingTrajectory 0 = grobliExpandingConfig := by
  ext j; simp [grobliExpandingTrajectory_def]
/-- Gröbli's self-similar collapsing trajectory on $(-\infty, T)$. -/
def grobliCollapsingTrajectory (t : ℝ) (j : Fin 3) : ℂ :=
  Complex.ofReal (√(1 - t / grobliCollapseTime)) *
    Complex.exp (Complex.ofReal (-(5 / (2 * √3)) * Real.log (1 - t / grobliCollapseTime)) *
      Complex.I) * grobliCollapsingConfig j
/-- Definitional unfolding of `grobliCollapsingTrajectory`. -/
theorem grobliCollapsingTrajectory_def (t : ℝ) (j : Fin 3) : grobliCollapsingTrajectory t j =
    Complex.ofReal (√(1 - t / grobliCollapseTime)) *
      Complex.exp (Complex.ofReal (-(5 / (2 * √3)) * Real.log (1 - t / grobliCollapseTime)) *
        Complex.I) * grobliCollapsingConfig j := rfl
@[simp, grind =] theorem grobliCollapsingTrajectory_zero :
    grobliCollapsingTrajectory 0 = grobliCollapsingConfig := by
  ext j; simp [grobliCollapsingTrajectory_def]
private lemma kirchhoffVelocity_const_mul {Γ : Fin 3 → ℝ} (z : Fin 3 → ℂ) {c : ℂ} (hc : c ≠ 0)
    (j : Fin 3) : kirchhoffVelocity Γ (fun k ↦ c * z k) j =
      (starRingEnd ℂ c)⁻¹ * kirchhoffVelocity Γ z j := by
  have hK : ∀ w, planarBiotSavartKernel (c * w) = (starRingEnd ℂ c)⁻¹ * planarBiotSavartKernel w :=
    fun w ↦ by
      rw [planarBiotSavartKernel_def, planarBiotSavartKernel_def, norm_mul]
      have hcsq : ((‖c‖ : ℂ) ^ 2) = c * starRingEnd ℂ c := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
      have hcc := (map_ne_zero_iff _ (RingHom.injective (starRingEnd ℂ))).mpr hc
      push_cast; rw [mul_pow, hcsq]; rcases eq_or_ne w 0 with rfl | hw; · simp
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)]
  rw [kirchhoffVelocity_apply, kirchhoffVelocity_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← mul_sub, hK, Complex.real_smul, Complex.real_smul]; ring
private lemma isPlanarPointVortexSystemOn_of_spiral {J : Set ℝ} {s : ℝ → ℝ} {s' θc : ℝ}
    {z₀ : Fin 3 → ℂ} {lam : ℂ} (hpw : Pairwise fun j k ↦ z₀ j ≠ z₀ k)
    (heig : ∀ j, (1 / 2 : ℝ) • kirchhoffVelocity grobliCirculations z₀ j = lam * z₀ j)
    (hs : ∀ t ∈ J, 0 < s t) (hds : ∀ t ∈ J, HasDerivAt s s' t)
    (hrate : Complex.ofReal (s' / 2) + Complex.ofReal (θc * s') * Complex.I = lam) :
    IsPlanarPointVortexSystemOn 3 grobliCirculations J (fun t j ↦ Complex.ofReal (√(s t)) *
      Complex.exp (Complex.ofReal (θc * Real.log (s t)) * Complex.I) * z₀ j) := by
  rw [isPlanarPointVortexSystemOn_iff_velocity grobliCirculations_ne_zero]
  let f : ℝ → ℂ := fun r ↦ Complex.ofReal (√(s r)) *
    Complex.exp (Complex.ofReal (θc * Real.log (s r)) * Complex.I)
  have hf_ne : ∀ t ∈ J, f t ≠ 0 := fun t ht ↦ mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hs t ht)).ne') (Complex.exp_ne_zero _)
  refine ⟨fun t ht j k hjk ↦ (mul_right_injective₀ (hf_ne t ht)).ne (hpw hjk), fun t ht j ↦ ?_⟩
  have hst := hs t ht; have hsq := Real.sqrt_pos.mpr hst
  have hsC := Complex.ofReal_ne_zero.mpr hst.ne'
  have hconj_ne := (map_ne_zero_iff _ (RingHom.injective (starRingEnd ℂ))).mpr (hf_ne t ht)
  have hmul_conj : f t * starRingEnd ℂ (f t) = Complex.ofReal (s t) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; dsimp [f]
    rw [norm_mul, Complex.norm_of_nonneg hsq.le, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.sq_sqrt hst.le]
  have hinv : (starRingEnd ℂ (f t))⁻¹ = f t / Complex.ofReal (s t) := by
    rw [eq_div_iff hsC, ← hmul_conj, mul_comm (f t), inv_mul_cancel_left₀ hconj_ne]
  have hd_sqrt : HasDerivAt (fun r ↦ Complex.ofReal (√(s r)))
      (Complex.ofReal (s' / (2 * √(s t)))) t := by
    simpa [div_eq_inv_mul, mul_comm] using (((hds t ht).sqrt hst.ne').ofReal_comp)
  have hd_exp : HasDerivAt (fun r ↦ Complex.exp (Complex.ofReal (θc * Real.log (s r)) * Complex.I))
      (Complex.exp (Complex.ofReal (θc * Real.log (s t)) * Complex.I) *
        (Complex.ofReal (θc * (s' / s t)) * Complex.I)) t := by
    simpa using ((((hds t ht).log hst.ne').const_mul θc).ofReal_comp.mul_const Complex.I).cexp
  have hdf : HasDerivAt f ((starRingEnd ℂ (f t))⁻¹ * lam) t := by
    refine (hd_sqrt.mul hd_exp).congr_deriv ?_; rw [hinv, ← hrate]; dsimp [f]
    have hsqC : Complex.ofReal (√(s t)) ^ 2 = Complex.ofReal (s t) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hst.le]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hsq.ne', hsC]; ring_nf; rw [hsqC]
  have hvj := heig j; rw [Complex.real_smul] at hvj
  refine ((hdf.mul_const (z₀ j)).hasDerivWithinAt).congr_deriv ?_
  rw [kirchhoffVelocity_const_mul z₀ (hf_ne t ht) j, Complex.real_smul]
  linear_combination -((starRingEnd ℂ (f t))⁻¹) * hvj
/-- **Gröbli's expanding trajectory solves the planar $3$-vortex ODE** on $(-T, \infty)$. -/
theorem isPlanarPointVortexSystemOn_grobliExpandingTrajectory :
    IsPlanarPointVortexSystemOn 3 grobliCirculations
      (Ioi (-grobliCollapseTime)) grobliExpandingTrajectory := by
  refine isPlanarPointVortexSystemOn_of_spiral (s' := 1 / grobliCollapseTime)
    pairwise_ne_grobliExpandingConfig half_smul_kirchhoffVelocity_grobliExpandingConfig
    (fun _ ht ↦ expand_scale_pos ht)
    (fun t _ ↦ by simpa using ((hasDerivAt_id t).div_const _).const_add 1) ?_
  rw [grobliCollapseTime_def, grobliExpandingRate_def]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
    Complex.ofReal_ne_zero.mpr (by positivity : √(3 : ℝ) ≠ 0)]; ring
/-- **Gröbli's collapsing trajectory solves the planar $3$-vortex ODE** on $(-\infty, T)$. -/
theorem isPlanarPointVortexSystemOn_grobliCollapsingTrajectory :
    IsPlanarPointVortexSystemOn 3 grobliCirculations
      (Iio grobliCollapseTime) grobliCollapsingTrajectory := by
  refine isPlanarPointVortexSystemOn_of_spiral (s' := -(1 / grobliCollapseTime))
    pairwise_ne_grobliCollapsingConfig half_smul_kirchhoffVelocity_grobliCollapsingConfig
    (fun _ ht ↦ collapse_scale_pos ht)
    (fun t _ ↦ by simpa using ((hasDerivAt_id t).div_const _).const_sub 1) ?_
  rw [grobliCollapseTime_def, grobliCollapsingRate_def]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
    Complex.ofReal_ne_zero.mpr (by positivity : √(3 : ℝ) ≠ 0)]; ring
/-- **Self-similar distance scaling along `grobliExpandingTrajectory`** on $(-T, \infty)$. -/
theorem norm_grobliExpandingTrajectory_sub {t : ℝ} (ht : t ∈ Ioi (-grobliCollapseTime))
    (j k : Fin 3) : ‖grobliExpandingTrajectory t j - grobliExpandingTrajectory t k‖ =
      √(1 + t / grobliCollapseTime) * ‖grobliExpandingConfig j - grobliExpandingConfig k‖ := by
  rw [grobliExpandingTrajectory_def, grobliExpandingTrajectory_def, ← mul_sub, norm_mul, norm_mul,
    Complex.norm_of_nonneg (Real.sqrt_pos.mpr (expand_scale_pos ht)).le,
    Complex.norm_exp_ofReal_mul_I, mul_one]
/-- **Self-similar distance scaling along `grobliCollapsingTrajectory`** on $(-\infty, T)$. -/
theorem norm_grobliCollapsingTrajectory_sub {t : ℝ} (ht : t ∈ Iio grobliCollapseTime)
    (j k : Fin 3) : ‖grobliCollapsingTrajectory t j - grobliCollapsingTrajectory t k‖ =
      √(1 - t / grobliCollapseTime) * ‖grobliCollapsingConfig j - grobliCollapsingConfig k‖ := by
  rw [grobliCollapsingTrajectory_def, grobliCollapsingTrajectory_def, ← mul_sub, norm_mul, norm_mul,
    Complex.norm_of_nonneg (Real.sqrt_pos.mpr (collapse_scale_pos ht)).le,
    Complex.norm_exp_ofReal_mul_I, mul_one]
private lemma mul_div_mul_of_pos {c a b : ℝ} (hc : 0 < c) (hb : b ≠ 0) :
    (c * a) / (c * b) = a / b := by rw [div_eq_div_iff (mul_ne_zero hc.ne' hb) hb]; ring
/-- **Preservation of triangle side-length ratios along `grobliExpandingTrajectory`.** -/
theorem norm_grobliExpandingTrajectory_sub_div_eq {t : ℝ} (ht : t ∈ Ioi (-grobliCollapseTime))
    (j₁ k₁ : Fin 3) {j₂ k₂ : Fin 3} (hne : j₂ ≠ k₂) :
    ‖grobliExpandingTrajectory t j₁ - grobliExpandingTrajectory t k₁‖ /
        ‖grobliExpandingTrajectory t j₂ - grobliExpandingTrajectory t k₂‖ =
      ‖grobliExpandingConfig j₁ - grobliExpandingConfig k₁‖ /
        ‖grobliExpandingConfig j₂ - grobliExpandingConfig k₂‖ := by
  rw [norm_grobliExpandingTrajectory_sub ht, norm_grobliExpandingTrajectory_sub ht]
  exact mul_div_mul_of_pos (Real.sqrt_pos.mpr (expand_scale_pos ht))
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (pairwise_ne_grobliExpandingConfig hne)))
/-- **Preservation of triangle side-length ratios along `grobliCollapsingTrajectory`.** -/
theorem norm_grobliCollapsingTrajectory_sub_div_eq {t : ℝ} (ht : t ∈ Iio grobliCollapseTime)
    (j₁ k₁ : Fin 3) {j₂ k₂ : Fin 3} (hne : j₂ ≠ k₂) :
    ‖grobliCollapsingTrajectory t j₁ - grobliCollapsingTrajectory t k₁‖ /
        ‖grobliCollapsingTrajectory t j₂ - grobliCollapsingTrajectory t k₂‖ =
      ‖grobliCollapsingConfig j₁ - grobliCollapsingConfig k₁‖ /
        ‖grobliCollapsingConfig j₂ - grobliCollapsingConfig k₂‖ := by
  rw [norm_grobliCollapsingTrajectory_sub ht, norm_grobliCollapsingTrajectory_sub ht]
  exact mul_div_mul_of_pos (Real.sqrt_pos.mpr (collapse_scale_pos ht))
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (pairwise_ne_grobliCollapsingConfig hne)))
/-- **Unbounded self-similar expansion as $t \to \infty$** for distinct vortices $j \neq k$. -/
theorem tendsto_norm_grobliExpandingTrajectory_sub_atTop {j k : Fin 3} (hjk : j ≠ k) :
    Tendsto (fun t ↦ ‖grobliExpandingTrajectory t j - grobliExpandingTrajectory t k‖)
      atTop atTop := by
  have hc := norm_pos_iff.mpr (sub_ne_zero.mpr (pairwise_ne_grobliExpandingConfig hjk))
  have hlin : Tendsto (fun t : ℝ ↦ 1 + t / grobliCollapseTime) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_id.atTop_div_const grobliCollapseTime_pos)
  refine ((Real.tendsto_sqrt_atTop.comp hlin).atTop_mul_const hc).congr' ?_
  filter_upwards [Ioi_mem_atTop (-grobliCollapseTime)] with t ht
  exact (norm_grobliExpandingTrajectory_sub ht j k).symm
/-- **Finite-time simultaneous three-vortex collapse as $t \to T^-$** on $\mathrm{Fin}\,3$. -/
theorem tendsto_norm_grobliCollapsingTrajectory_sub_nhdsWithin (j k : Fin 3) :
    Tendsto (fun t ↦ ‖grobliCollapsingTrajectory t j - grobliCollapsingTrajectory t k‖)
      (nhdsWithin grobliCollapseTime (Iio grobliCollapseTime)) (nhds 0) := by
  have hcont : Continuous fun t : ℝ ↦
      √(1 - t / grobliCollapseTime) * ‖grobliCollapsingConfig j - grobliCollapsingConfig k‖ :=
    ((continuous_const.sub (continuous_id.div_const _)).sqrt).mul continuous_const
  have hval : √(1 - grobliCollapseTime / grobliCollapseTime) *
      ‖grobliCollapsingConfig j - grobliCollapsingConfig k‖ = 0 := by
    rw [div_self grobliCollapseTime_pos.ne', sub_self, Real.sqrt_zero, zero_mul]
  refine (tendsto_nhdsWithin_of_tendsto_nhds (hval ▸ hcont.tendsto grobliCollapseTime)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (norm_grobliCollapsingTrajectory_sub ht j k).symm
end Papers.arxiv_2104_02225
end
