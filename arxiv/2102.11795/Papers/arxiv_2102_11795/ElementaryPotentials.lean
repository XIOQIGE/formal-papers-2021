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

public import Papers.arxiv_2102_11795.ElectricFieldODE
public import Papers.arxiv_2102_11795.SchrodingerDefs
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Free Particle and Uniform Electric Field Green's Functions

This module formalizes Potentials (I) and (II) of Section 5 (`EXAMP`) of Aharonov, Behrndt,
Colombo, and Schlosser (`arXiv:2102.11795`) together with shared Green's function verification
helpers:

* `freeParticleGreen` and `freeParticle_greensFunctionAssumptions`: Verification of
  `GreensFunctionAssumptions` (`ass_Greensfunction`) with $T = \infty$ for the free particle
  $V(t, x) = 0$.
* `electricFieldGreen` and `electricField_greensFunctionAssumptions`: Verification of
  `GreensFunctionAssumptions` (`ass_Greensfunction`) with $T = \infty$ for the time-dependent
  uniform electric field $V(t, x) = \lambda(t) x$.

## Source correspondence

* Equation (5.5) (`main.tex:952`): `freeParticleGreen` and `freeParticle_greensFunctionAssumptions`.
* Equation (5.6) (`main.tex:968`): `electricFieldGreen` and
  `electricField_greensFunctionAssumptions`.
-/

public section

namespace Papers.arxiv_2102_11795

open Complex Filter MeasureTheory Metric Set Topology

/-! ### Shared Complex Square-Root, Bound, and PDE Helpers -/

/-- Principal square root of $i r$ for $r \ge 0$: $\sqrt{ir} = \sqrt{r}\,\sqrt{i}$. -/
lemma sqrt_I_mul_ofReal {r : ℝ} (hr : 0 ≤ r) :
    Complex.sqrt (Complex.I * (r : ℂ)) = (Real.sqrt r : ℂ) * Complex.sqrt Complex.I := by
  have hnorm : ‖Complex.I * (r : ℂ)‖ = r := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hr]
  have him : (Complex.I * (r : ℂ)).im = r := by simp
  rw [Complex.sqrt_eq_real_add_ite, Complex.sqrt_I, hnorm, him]
  simp only [mul_re, I_re, I_im, ofReal_re, ofReal_im, zero_mul, mul_zero,
    sub_self, add_zero, hr, ↓reduceIte, sub_zero]
  have hsq : Real.sqrt (r / 2) = Real.sqrt r * Real.sqrt (2⁻¹) := by
    rw [div_eq_mul_inv, Real.sqrt_mul hr]
  rw [hsq]
  push_cast
  ring

/-- The principal square root $\sqrt{i}$ has unit modulus. -/
lemma norm_sqrt_I : ‖Complex.sqrt Complex.I‖ = 1 := by
  rw [Complex.sqrt_I, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnorm : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), ← Complex.normSq_eq_norm_sq,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp [Complex.normSq_apply]
    norm_num
  rw [hnorm, Real.sqrt_inv, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]

/-- For $r \ge 0$, $\|\sqrt{i r}\| = \sqrt{r}$. -/
lemma norm_sqrt_I_mul_ofReal {r : ℝ} (hr : 0 ≤ r) :
    ‖Complex.sqrt (Complex.I * (r : ℂ))‖ = Real.sqrt r := by
  rw [sqrt_I_mul_ofReal hr, norm_mul, norm_sqrt_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg r)]

/-- Continuity of $t \mapsto \sqrt{i \pi u(t)}$ for positive continuous $u$ on $S$. -/
lemma continuousOn_sqrt_I_pi_mul {u : ℝ → ℝ} {S : Set ℝ}
    (hu_cont : ContinuousOn u S) (hu_pos : ∀ t ∈ S, 0 < u t) :
    ContinuousOn (fun t => Complex.sqrt (Complex.I * Real.pi * (u t : ℂ))) S := by
  have heq : EqOn (fun t => (Real.sqrt (Real.pi * u t) : ℂ) * Complex.sqrt Complex.I)
      (fun t => Complex.sqrt (Complex.I * Real.pi * (u t : ℂ))) S := by
    intro t ht
    dsimp only
    rw [mul_assoc Complex.I, ← Complex.ofReal_mul,
      sqrt_I_mul_ofReal (mul_nonneg Real.pi_pos.le (hu_pos t ht).le)]
  have h1 : ContinuousOn (fun t => (Real.sqrt (Real.pi * u t) : ℂ) * Complex.sqrt Complex.I) S :=
    (Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hu_cont))).mul
      continuousOn_const
  exact h1.congr fun t ht => (heq ht).symm

/-- Nonvanishing of $2\sqrt{i\pi r}$ for $r > 0$. -/
lemma two_mul_sqrt_I_pi_ne_zero {r : ℝ} (hr : 0 < r) :
    2 * Complex.sqrt (Complex.I * Real.pi * (r : ℂ)) ≠ 0 := by
  apply mul_ne_zero two_ne_zero
  rw [mul_assoc Complex.I, ← Complex.ofReal_mul,
    sqrt_I_mul_ofReal (mul_nonneg Real.pi_pos.le hr.le)]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (mul_pos Real.pi_pos hr)))
    (by intro h; have := congrArg norm h; simp [norm_sqrt_I] at this)

/-- Quadratic polynomial dominance by $2 e^r$ for $r \ge 0$. -/
lemma poly2_le_two_exp {p₀ p₁ p₂ r : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hr : 0 ≤ r) :
    p₀ + p₁ * r + p₂ * r ^ 2 ≤ 2 * (p₀ + p₁ + p₂) * Real.exp r := by
  have hexp : 1 + r + r ^ 2 / 2 ≤ Real.exp r := by
    have hsum := Real.sum_le_exp_of_nonneg hr 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at hsum
    linarith
  have h1 : 1 ≤ 2 * Real.exp r := by linarith [sq_nonneg r]
  have h2 : r ≤ 2 * Real.exp r := by linarith [sq_nonneg r]
  have h3 : r ^ 2 ≤ 2 * Real.exp r := by linarith
  calc p₀ + p₁ * r + p₂ * r ^ 2
    _ ≤ p₀ * (2 * Real.exp r) + p₁ * (2 * Real.exp r) + p₂ * (2 * Real.exp r) := by nlinarith
    _ = 2 * (p₀ + p₁ + p₂) * Real.exp r := by ring

/-- Combining a $2 M e^{\|z\|}$ prefactor bound with an $A_0 e^{B_0 \|z\|}$ bound into
$A_0 \cdot 2 M_{\mathrm{tot}} e^{(B_0 + 1)\|z\|}$. -/
lemma norm_mul_Gtilde_le {P G : ℂ} {M M_tot A₀ B₀ r : ℝ}
    (hM : 0 ≤ M) (hM_le : M ≤ M_tot) (hA₀ : 0 ≤ A₀)
    (hP : ‖P‖ ≤ 2 * M * Real.exp r) (hG : ‖G‖ ≤ A₀ * Real.exp (B₀ * r)) :
    ‖P * G‖ ≤ (A₀ * 2 * M_tot) * Real.exp ((B₀ + 1) * r) := by
  rw [norm_mul, add_mul, one_mul, Real.exp_add]
  calc ‖P‖ * ‖G‖
    _ ≤ (2 * M * Real.exp r) * (A₀ * Real.exp (B₀ * r)) :=
        mul_le_mul hP hG (norm_nonneg G) (by positivity)
    _ = (A₀ * 2 * M) * (Real.exp (B₀ * r) * Real.exp r) := by ring
    _ ≤ (A₀ * 2 * M_tot) * (Real.exp (B₀ * r) * Real.exp r) := by gcongr

/-- Time derivative of $(2\sqrt{i\pi u(t)})^{-1}$ for a positive differentiable function $u$. -/
lemma hasDerivAt_inv_two_sqrt_I_mul {u : ℝ → ℝ} {u' t : ℝ} (hu : 0 < u t)
    (hdu : HasDerivAt u u' t) :
    HasDerivAt (fun s => 1 / (2 * Complex.sqrt (Complex.I * Real.pi * (u s : ℂ))))
      (-((u' : ℂ) / (2 * (u t : ℂ))) *
        (1 / (2 * Complex.sqrt (Complex.I * Real.pi * (u t : ℂ))))) t := by
  have hsqrt_u : HasDerivAt (fun s => Real.sqrt (u s)) (u' / (2 * Real.sqrt (u t))) t := by
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using
      (Real.hasDerivAt_sqrt hu.ne').comp t hdu
  have hsqrt_c : HasDerivAt (fun s => ((Real.sqrt (u s) : ℝ) : ℂ))
      (((u' / (2 * Real.sqrt (u t)) : ℝ) : ℂ)) t :=
    hsqrt_u.ofReal_comp
  let C : ℂ := 2 * Complex.sqrt (Complex.I * (Real.pi : ℂ))
  have hC_ne : C ≠ 0 := by
    simpa [C] using two_mul_sqrt_I_pi_ne_zero zero_lt_one
  have hden : HasDerivAt (fun s => C * (Real.sqrt (u s) : ℂ))
      (C * (((u' / (2 * Real.sqrt (u t)) : ℝ) : ℂ))) t :=
    hsqrt_c.const_mul C
  have hden_ne : C * (Real.sqrt (u t) : ℂ) ≠ 0 :=
    mul_ne_zero hC_ne (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hu))
  have hinv : HasDerivAt (fun s => (C * (Real.sqrt (u s) : ℂ))⁻¹)
      (-(C * (((u' / (2 * Real.sqrt (u t)) : ℝ) : ℂ))) /
        (C * (Real.sqrt (u t) : ℂ)) ^ 2) t :=
    hden.inv hden_ne
  have hev : (fun s => (C * (Real.sqrt (u s) : ℂ))⁻¹) =ᶠ[𝓝 t]
      (fun s => 1 / (2 * Complex.sqrt (Complex.I * Real.pi * (u s : ℂ)))) := by
    filter_upwards [hdu.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hu)] with s hs
    have hpi_s : 0 ≤ Real.pi * u s := mul_nonneg Real.pi_pos.le (le_of_lt hs)
    rw [one_div, mul_assoc Complex.I, ← Complex.ofReal_mul, sqrt_I_mul_ofReal hpi_s,
      Real.sqrt_mul Real.pi_pos.le, Complex.ofReal_mul]
    dsimp only [C]
    rw [sqrt_I_mul_ofReal Real.pi_pos.le]
    ring
  refine (hinv.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hpi_t : 0 ≤ Real.pi * u t := mul_nonneg Real.pi_pos.le hu.le
  rw [mul_assoc Complex.I, ← Complex.ofReal_mul, sqrt_I_mul_ofReal hpi_t,
    Real.sqrt_mul Real.pi_pos.le, Complex.ofReal_mul]
  have hsq : (Real.sqrt (u t) : ℂ) ^ 2 = (u t : ℂ) := by
    exact_mod_cast Real.sq_sqrt hu.le
  have hut_ne : (u t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have hrs_ne : (Real.sqrt (u t) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hu)
  dsimp only [C]
  rw [sqrt_I_mul_ofReal Real.pi_pos.le]
  push_cast
  field_simp [hC_ne, hut_ne, hrs_ne]
  rw [hsq]

/-- Helper building `IsSchrodingerPDE` from classical $C^1_t C^2_x$ derivatives on
`timeInterval T`. -/
lemma isSchrodingerPDE_of_hasDerivAt {T : EReal} {V Ψ Ψt Ψx Ψxx : ℝ → ℝ → ℂ}
    (hdt : ∀ t ∈ timeInterval T, ∀ x : ℝ, HasDerivAt (fun s => Ψ s x) (Ψt t x) t)
    (hdt_cont : ∀ x : ℝ, ContinuousOn (fun t => Ψt t x) (timeInterval T))
    (hdx : ∀ t ∈ timeInterval T, ∀ x : ℝ, HasDerivAt (fun y => Ψ t y) (Ψx t x) x)
    (hdx_cont : ∀ t ∈ timeInterval T, ContinuousOn (fun x => Ψx t x) univ)
    (hdxx : ∀ t ∈ timeInterval T, ∀ x : ℝ, HasDerivAt (fun y => Ψx t y) (Ψxx t x) x)
    (hdxx_cont : ∀ t ∈ timeInterval T, ContinuousOn (fun x => Ψxx t x) univ)
    (hpde : ∀ t ∈ timeInterval T, ∀ x : ℝ,
      Complex.I * Ψt t x = -Ψxx t x + V t x * Ψ t x) :
    IsSchrodingerPDE T V Ψ := by
  refine ⟨⟨fun x => IsAbsContOn.of_hasDerivAt_continuousOn
      (isOpen_timeInterval T).measurableSet (convex_timeInterval T)
      (fun t ht => hdt t ht x) (hdt_cont x),
    fun t ht => IsAbsContOn.of_hasDerivAt_continuousOn
      MeasurableSet.univ convex_univ (fun x _ => hdx t ht x) (hdx_cont t ht),
    fun t ht => ?_⟩, ?_⟩
  · have heq : (fun y => deriv (fun w => Ψ t w) y) = Ψx t :=
      funext fun y => (hdx t ht y).deriv
    rw [heq]
    exact IsAbsContOn.of_hasDerivAt_continuousOn
      MeasurableSet.univ convex_univ (fun x _ => hdxx t ht x) (hdxx_cont t ht)
  · rw [ae_restrict_iff' ((isOpen_timeInterval T).prod isOpen_univ).measurableSet]
    refine Filter.Eventually.of_forall fun ⟨t, x⟩ ⟨ht, _⟩ => ?_
    have heq : (fun y => deriv (fun w => Ψ t w) y) = Ψx t :=
      funext fun y => (hdx t ht y).deriv
    have h2 : deriv (deriv (fun y => Ψ t y)) x = Ψxx t x := by
      change deriv (fun y => deriv (fun w => Ψ t w) y) x = Ψxx t x
      rw [heq]
      exact (hdxx t ht x).deriv
    rw [(hdt t ht x).deriv, h2]
    exact hpde t ht x

/-! ### Shared $a(t) = 1/(4t)$ Helpers and Potential (I): Free Particle -/

private lemma free_a_isAbsContOn :
    IsAbsContOn (fun t : ℝ => ((1 / (4 * t) : ℝ) : ℂ)) (timeInterval ⊤) := by
  have ht_pos : ∀ t ∈ timeInterval ⊤, 0 < t := fun t ht => by
    rw [timeInterval_eq_Ioi] at ht; exact ht
  have hda : ∀ t ∈ timeInterval ⊤,
      HasDerivAt (fun s : ℝ => ((1 / (4 * s) : ℝ) : ℂ)) (((-1 / (4 * t ^ 2) : ℝ) : ℂ)) t := by
    intro t ht
    have htp : 0 < t := ht_pos t ht
    have hd := (hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id t).const_mul 4)
      (mul_ne_zero (by norm_num) htp.ne')
    refine hd.ofReal_comp.congr_deriv ?_
    simp only [id_eq]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr htp.ne']; ring
  refine IsAbsContOn.of_hasDerivAt_continuousOn
    (isOpen_timeInterval ⊤).measurableSet (convex_timeInterval ⊤) hda ?_
  refine Complex.continuous_ofReal.comp_continuousOn ?_
  exact continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2)) fun t ht =>
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (ht_pos t ht).ne')

private lemma free_a_tendsto : Tendsto (fun t : ℝ => 1 / (4 * t)) (𝓝[>] 0) atTop := by
  have hcont : ContinuousAt (fun t : ℝ => 4 * t) 0 :=
    (continuous_const.mul (continuous_id : Continuous fun t : ℝ => t)).continuousAt
  have htend : Tendsto (fun t : ℝ => 4 * t) (𝓝[>] 0) (𝓝 0) := by
    simpa [mul_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h4t : Tendsto (fun t : ℝ => 4 * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨htend, by filter_upwards [self_mem_nhdsWithin] with t ht; exact mul_pos four_pos ht⟩
  refine (tendsto_inv_nhdsGT_zero.comp h4t).congr fun t => ?_
  dsimp only [Function.comp_def]; rw [one_div]

private lemma free_hA₀_eq {t : ℝ} (ht : 0 < t) :
    (1 / (2 * Real.sqrt (Real.pi * t))) / Real.sqrt (1 / (4 * t)) = 1 / Real.sqrt Real.pi := by
  rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_div zero_le_one,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_one,
    show Real.sqrt 4 = 2 by norm_num [Real.sqrt_eq_iff_mul_self_eq_of_pos]]
  have h1 : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have h2 : Real.sqrt t ≠ 0 := Real.sqrt_ne_zero'.mpr ht
  field_simp [h1, h2]

private lemma free_hinit_tendsto :
    Tendsto (fun t : ℝ =>
      (1 / (2 * Complex.sqrt (Complex.I * Real.pi * (t : ℂ)))) /
        ((Real.sqrt (1 / (4 * t)) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (1 / Complex.sqrt (Complex.I * Real.pi))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htp : 0 < t := ht
  rw [mul_assoc Complex.I, ← Complex.ofReal_mul,
    sqrt_I_mul_ofReal (mul_nonneg Real.pi_pos.le htp.le),
    Real.sqrt_mul Real.pi_pos.le, Complex.ofReal_mul,
    sqrt_I_mul_ofReal Real.pi_pos.le,
    Real.sqrt_div zero_le_one, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    Real.sqrt_one, show Real.sqrt 4 = 2 by norm_num [Real.sqrt_eq_iff_mul_self_eq_of_pos]]
  have hC_ne : Complex.sqrt Complex.I ≠ 0 := by
    intro h; have := congrArg norm h; simp [norm_sqrt_I] at this
  have h1 : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have h2 : (Real.sqrt t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr htp)
  push_cast
  field_simp [hC_ne, h1, h2]

/-- **Equation (5.5)** (`main.tex:952`):
Holomorphically extended free-particle Green's function
$$G(t, x, z) = \frac{1}{2\sqrt{i\pi t}} \exp\left(-\frac{(z - x)^2}{4it}\right).$$ -/
noncomputable def freeParticleGreen (t x : ℝ) (z : ℂ) : ℂ :=
  (1 / (2 * Complex.sqrt (Complex.I * Real.pi * (t : ℂ)))) *
    Complex.exp (-((z - (x : ℂ)) ^ 2) / (4 * Complex.I * (t : ℂ)))

/-- Verification of `GreensFunctionAssumptions` (`ass_Greensfunction`) with $T = \infty$ for the
free particle $V(t, x) = 0$. -/
noncomputable def freeParticle_greensFunctionAssumptions :
    GreensFunctionAssumptions ⊤ (fun _ _ => 0) freeParticleGreen := by
  have ht_pos : ∀ t ∈ timeInterval ⊤, 0 < t := by
    intro t ht; rw [timeInterval_eq_Ioi] at ht; exact ht
  have h4I_ne : (4 : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by norm_num) Complex.I_ne_zero
  let Gtilde : ℝ → ℝ → ℂ → ℂ := fun t _ _ =>
    1 / (2 * Complex.sqrt (Complex.I * Real.pi * (t : ℂ)))
  let A₁ : ℝ → ℝ → ℝ := fun t _ => 1 / (4 * Real.sqrt Real.pi * t ^ (3 / 2 : ℝ))
  have hA₁_cont : ContinuousOn (fun p : ℝ × ℝ => A₁ p.1 p.2) (timeInterval ⊤ ×ˢ univ) := by
    dsimp only [A₁]
    refine continuousOn_const.div (continuousOn_const.mul ?_) fun p hp => by
      have := ht_pos p.1 hp.1; positivity
    exact continuous_fst.continuousOn.rpow_const fun p hp => Or.inl (ht_pos p.1 hp.1).ne'
  refine
    { hT := EReal.coe_lt_top 0
      α := Real.pi / 4
      hα₀ := by positivity
      hαπ := by linarith [Real.pi_pos]
      Ω := univ
      hΩ := isOpen_univ
      hS := subset_univ _
      hholo := fun _ _ x => by
        refine Differentiable.differentiableOn ?_
        dsimp only [freeParticleGreen]
        refine (Differentiable.cexp ?_).const_mul _
        exact (((differentiable_id.sub_const (x : ℂ)).pow 2).neg).div_const _
      hpde := fun z _ => by
        let G : ℝ → ℝ → ℂ := fun t x => freeParticleGreen t x z
        let c : ℝ → ℂ := fun t => 1 / (2 * Complex.sqrt (Complex.I * Real.pi * (t : ℂ)))
        let Θ : ℝ → ℝ → ℂ := fun t x => -((z - (x : ℂ)) ^ 2) / (4 * Complex.I * (t : ℂ))
        let Θt : ℝ → ℝ → ℂ := fun t x => ((z - (x : ℂ)) ^ 2) / (4 * Complex.I * (t : ℂ) ^ 2)
        let Θx : ℝ → ℝ → ℂ := fun t x => (2 * (z - (x : ℂ))) / (4 * Complex.I * (t : ℂ))
        let Θxx : ℝ → ℝ → ℂ := fun t _ => (-2 : ℂ) / (4 * Complex.I * (t : ℂ))
        let Gt : ℝ → ℝ → ℂ := fun t x => (-((1 : ℂ) / (2 * (t : ℂ))) + Θt t x) * G t x
        let Gx : ℝ → ℝ → ℂ := fun t x => Θx t x * G t x
        let Gxx : ℝ → ℝ → ℂ := fun t x => (Θxx t x + Θx t x ^ 2) * G t x
        have hG_dt : ∀ t ∈ timeInterval ⊤, ∀ x : ℝ, HasDerivAt (fun s => G s x) (Gt t x) t := by
          intro t ht x
          have htp : 0 < t := ht_pos t ht
          have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htp.ne'
          have hc := hasDerivAt_inv_two_sqrt_I_mul (u := id) htp (hasDerivAt_id t)
          have hden : HasDerivAt (fun s : ℝ => 4 * Complex.I * (s : ℂ)) (4 * Complex.I) t := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (4 * Complex.I)
          have hΘ : HasDerivAt (fun s => Θ s x) (Θt t x) t := by
            have hconst : HasDerivAt (fun _ : ℝ => -((z - (x : ℂ)) ^ 2)) 0 t :=
              hasDerivAt_const (𝕜 := ℝ) t _
            have h1 := hconst.div hden (mul_ne_zero h4I_ne htc)
            refine h1.congr_deriv ?_
            dsimp only [Θt]; field_simp [htc, Complex.I_ne_zero]; ring
          refine (hc.mul hΘ.cexp).congr_deriv ?_
          dsimp only [Gt, G, freeParticleGreen, Θ]
          simp only [id_eq, mul_comm (Complex.I * Real.pi)]
          push_cast; ring
        have hG_dx : ∀ t ∈ timeInterval ⊤, ∀ x : ℝ, HasDerivAt (fun y => G t y) (Gx t x) x := by
          intro t _ x
          have hxc : HasDerivAt (fun y : ℝ => z - (y : ℂ)) (-1) x :=
            ((hasDerivAt_const x z).sub Complex.ofRealCLM.hasDerivAt).congr_deriv (by simp)
          have hsq : HasDerivAt (fun y : ℝ => (z - (y : ℂ)) ^ 2) (-2 * (z - (x : ℂ))) x :=
            (hxc.pow 2).congr_deriv (by ring)
          have hΘ : HasDerivAt (fun y => Θ t y) (Θx t x) x :=
            (hsq.neg.div_const (4 * Complex.I * (t : ℂ))).congr_deriv (by dsimp only [Θx]; ring)
          refine (hΘ.cexp.const_mul (c t)).congr_deriv ?_
          dsimp only [Gx, G, freeParticleGreen, c, Θ]; ring
        have hG_dxx : ∀ t ∈ timeInterval ⊤, ∀ x : ℝ, HasDerivAt (fun y => Gx t y) (Gxx t x) x := by
          intro t ht x
          have hxc : HasDerivAt (fun y : ℝ => z - (y : ℂ)) (-1) x :=
            ((hasDerivAt_const x z).sub Complex.ofRealCLM.hasDerivAt).congr_deriv (by simp)
          have h1 : HasDerivAt (fun y => Θx t y) (Θxx t x) x :=
            ((hxc.const_mul 2).div_const (4 * Complex.I * (t : ℂ))).congr_deriv
              (by dsimp only [Θxx]; ring)
          exact (h1.mul (hG_dx t ht x)).congr_deriv (by dsimp only [Gxx, Gx]; ring)
        refine isSchrodingerPDE_of_hasDerivAt hG_dt ?_ hG_dx ?_ hG_dxx ?_ ?_
        · intro x
          have htc_cont : ContinuousOn (fun t : ℝ => (t : ℂ)) (timeInterval ⊤) :=
            Complex.continuous_ofReal.continuousOn
          have hne : ∀ t ∈ timeInterval ⊤, (t : ℂ) ≠ 0 :=
            fun t ht => Complex.ofReal_ne_zero.mpr (ht_pos t ht).ne'
          have hsqrt_cont := continuousOn_sqrt_I_pi_mul continuousOn_id ht_pos
          have hG_cont : ContinuousOn (fun t => G t x) (timeInterval ⊤) := by
            dsimp only [G, freeParticleGreen]
            refine (continuousOn_const.div (continuousOn_const.mul hsqrt_cont) fun t ht =>
              two_mul_sqrt_I_pi_ne_zero (ht_pos t ht)).mul ?_
            exact Complex.continuous_exp.comp_continuousOn
              (continuousOn_const.div (continuousOn_const.mul htc_cont) fun t ht =>
                mul_ne_zero h4I_ne (hne t ht))
          dsimp only [Gt, Θt]
          refine (ContinuousOn.add ?_ ?_).mul hG_cont
          · exact (continuousOn_const.div (continuousOn_const.mul htc_cont) fun t ht =>
              mul_ne_zero two_ne_zero (hne t ht)).neg
          · exact continuousOn_const.div (continuousOn_const.mul (htc_cont.pow 2)) fun t ht =>
              mul_ne_zero h4I_ne (pow_ne_zero 2 (hne t ht))
        · intro t _
          dsimp only [Gx, Θx, G, freeParticleGreen]
          have hsub : Continuous fun x : ℝ => z - (x : ℂ) :=
            continuous_const.sub Complex.continuous_ofReal
          exact (((continuous_const.mul hsub).div_const _).mul
            (continuous_const.mul (Complex.continuous_exp.comp
              (((hsub.pow 2).neg).div_const _)))).continuousOn
        · intro t _
          dsimp only [Gxx, Θxx, Θx, G, freeParticleGreen]
          have hsub : Continuous fun x : ℝ => z - (x : ℂ) :=
            continuous_const.sub Complex.continuous_ofReal
          exact ((continuous_const.add (((continuous_const.mul hsub).div_const _).pow 2)).mul
            (continuous_const.mul (Complex.continuous_exp.comp
              (((hsub.pow 2).neg).div_const _)))).continuousOn
        · intro t ht x
          have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ht_pos t ht).ne'
          dsimp only [Gt, Gxx, Θt, Θx, Θxx, G]
          rw [zero_mul, add_zero]
          suffices h : Complex.I * (-((1 : ℂ) / (2 * (t : ℂ))) +
              ((z - (x : ℂ)) ^ 2) / (4 * Complex.I * (t : ℂ) ^ 2)) =
              -((-2 : ℂ) / (4 * Complex.I * (t : ℂ)) +
                ((2 * (z - (x : ℂ))) / (4 * Complex.I * (t : ℂ))) ^ 2) by
            calc Complex.I * ((-((1 : ℂ) / (2 * (t : ℂ))) +
                    ((z - (x : ℂ)) ^ 2) / (4 * Complex.I * (t : ℂ) ^ 2)) *
                    freeParticleGreen t x z) =
                  (Complex.I * (-((1 : ℂ) / (2 * (t : ℂ))) +
                    ((z - (x : ℂ)) ^ 2) / (4 * Complex.I * (t : ℂ) ^ 2))) *
                    freeParticleGreen t x z := by ring
              _ = -((-2 : ℂ) / (4 * Complex.I * (t : ℂ)) +
                    ((2 * (z - (x : ℂ))) / (4 * Complex.I * (t : ℂ))) ^ 2) *
                    freeParticleGreen t x z := by rw [h]
              _ = _ := by ring
          field_simp [htc, Complex.I_ne_zero]
          ring_nf
          rw [show Complex.I ^ 2 = -1 from Complex.I_sq,
            show Complex.I ^ 3 = -Complex.I from by rw [pow_succ, Complex.I_sq]; ring]
          ring
      a := fun t => 1 / (4 * t)
      ha_ac := free_a_isAbsContOn
      ha_pos := fun t ht => by have := ht_pos t ht; positivity
      ha_lim := free_a_tendsto
      Gtilde := Gtilde
      hdecomp := fun t ht x z _ => by
        have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ht_pos t ht).ne'
        dsimp only [freeParticleGreen, Gtilde]
        rw [mul_comm]
        congr 2
        push_cast
        field_simp [htc, Complex.I_ne_zero]
        ring_nf
        simp only [Complex.I_sq]
        ring
      A₀ := fun t _ => 1 / (2 * Real.sqrt (Real.pi * t))
      B₀ := fun _ _ => 0
      hA₀_nn := fun _ _ _ => by positivity
      hB₀_nn := fun _ _ _ => le_rfl
      hbound₀ := fun t ht _ _ _ => by
        have htp : 0 < t := ht_pos t ht
        dsimp only [Gtilde]
        rw [zero_mul, Real.exp_zero, mul_one, one_div, one_div, norm_inv, norm_mul,
          Complex.norm_ofNat, mul_assoc Complex.I, ← Complex.ofReal_mul,
          norm_sqrt_I_mul_ofReal (mul_nonneg Real.pi_pos.le htp.le)]
      A₀_ext := fun _ _ => 1 / Real.sqrt Real.pi
      B₀_ext := fun _ _ => 0
      hA₀_cont := continuousOn_const
      hB₀_cont := continuousOn_const
      hA₀_eq := fun t ht _ => free_hA₀_eq (ht_pos t ht)
      hB₀_eq := fun _ _ _ => rfl
      hinit := fun _ _ _ => free_hinit_tendsto
      A₁ := A₁
      B₁ := fun _ _ => 0
      hA₁_nn := fun t ht _ => by have := ht_pos t ht; dsimp only [A₁]; positivity
      hA₁_loc :=
        hA₁_cont.locallyIntegrableOn ((isOpen_timeInterval ⊤).prod isOpen_univ).measurableSet
      hA₁_slice_t := fun x =>
        (hA₁_cont.comp (continuous_id.prodMk (continuous_const (y := x))).continuousOn
          fun _ ht => ⟨ht, mem_univ _⟩).locallyIntegrableOn (isOpen_timeInterval ⊤).measurableSet
      hA₁_slice_x := fun t ht =>
        (hA₁_cont.comp ((continuous_const (y := t)).prodMk continuous_id).continuousOn
          fun _ _ => ⟨ht, mem_univ _⟩).locallyIntegrableOn MeasurableSet.univ
      hB₁_nn := fun _ _ _ => le_rfl
      hB₁_cont := continuousOn_const
      hbound_dx := fun t ht x z _ => by
        have := ht_pos t ht
        dsimp only [Gtilde, A₁]
        rw [deriv_const, norm_zero, zero_mul, Real.exp_zero, mul_one]
        positivity
      hbound_dxx := fun t ht x z _ => by
        have := ht_pos t ht
        dsimp only [Gtilde, A₁]
        simp only [deriv_const', norm_zero, zero_mul, Real.exp_zero, mul_one]
        positivity
      hbound_dt := fun t ht x z _ => by
        have htp : 0 < t := ht_pos t ht
        have hc := hasDerivAt_inv_two_sqrt_I_mul (u := id) htp (hasDerivAt_id t)
        have hd : deriv (fun s : ℝ => 1 / (2 * Complex.sqrt (Complex.I * Real.pi * (s : ℂ)))) t =
            -((1 : ℂ) / (2 * (t : ℂ))) *
              (1 / (2 * Complex.sqrt (Complex.I * Real.pi * (t : ℂ)))) := by
          simpa using hc.deriv
        dsimp only [Gtilde, A₁]
        rw [hd, norm_mul, norm_neg, norm_div, norm_mul, Complex.norm_ofNat,
          norm_one, Complex.norm_real, Real.norm_of_nonneg htp.le,
          norm_div, norm_one, norm_mul, Complex.norm_ofNat, mul_assoc Complex.I,
          ← Complex.ofReal_mul, norm_sqrt_I_mul_ofReal (mul_nonneg Real.pi_pos.le htp.le),
          Real.sqrt_mul Real.pi_pos.le, zero_mul, Real.exp_zero, mul_one]
        have hrpow : t ^ (3 / 2 : ℝ) = t * Real.sqrt t := by
          rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
            Real.rpow_add htp, Real.rpow_one]
        rw [hrpow]
        apply le_of_eq
        have h1 : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
        have h2 : Real.sqrt t ≠ 0 := Real.sqrt_ne_zero'.mpr htp
        field_simp [htp.ne', h1, h2]
        norm_num }

/-! ### Potential (II): Time-Dependent Uniform Electric Field $V(t, x) = \lambda(t) x$ -/

/-- **Equation (5.6)** (`main.tex:968`):
Holomorphically extended Green's function for the time-dependent uniform electric field
$V(t, x) = \lambda(t) x$:
$$G(t, x, z) = \frac{1}{2\sqrt{i\pi t}}
  \exp\left(i\beta(t) + i x t \alpha'(t) + i z \alpha(t) - \frac{(z - x)^2}{4it}\right).$$ -/
noncomputable def electricFieldGreen (α_el β_el : ℝ → ℝ) (t x : ℝ) (z : ℂ) : ℂ :=
  (1 / (2 * Complex.sqrt (Complex.I * Real.pi * (t : ℂ)))) *
    Complex.exp (Complex.I * (β_el t : ℂ) +
      Complex.I * (x : ℂ) * (t : ℂ) * ((deriv α_el t : ℝ) : ℂ) +
      Complex.I * z * (α_el t : ℂ) - ((z - (x : ℂ)) ^ 2) / (4 * Complex.I * (t : ℂ)))

/-- Verification of `GreensFunctionAssumptions` (`ass_Greensfunction`) with $T = \infty$ for the
time-dependent uniform electric field $V(t, x) = \lambda(t) x$. -/
noncomputable def electricField_greensFunctionAssumptions {lam : ℝ → ℝ}
    (hlam : ContinuousOn lam (Ici 0)) :
    GreensFunctionAssumptions ⊤ (fun t x => (lam t : ℂ) * (x : ℂ))
      (electricFieldGreen (electricFieldAlpha lam) (electricFieldBeta lam)) := by
  let α_el : ℝ → ℝ := electricFieldAlpha lam
  let β_el : ℝ → ℝ := electricFieldBeta lam
  have ht_pos : ∀ t ∈ timeInterval ⊤, 0 < t := by
    intro t ht; rw [timeInterval_eq_Ioi] at ht; exact ht
  have h4I_ne : (4 : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hα_cont : Continuous α_el := continuous_electricFieldAlpha hlam
  have hdα_cont : Continuous (deriv α_el) := continuous_deriv_electricFieldAlpha hlam
  have hβ_cont : Continuous β_el := continuous_electricFieldBeta hlam
  have hα_deriv : ∀ t : ℝ, HasDerivAt α_el (deriv α_el t) t :=
    fun t => (differentiable_electricFieldAlpha hlam t).hasDerivAt
  have htdα_fn : ∀ t ∈ timeInterval ⊤,
      HasDerivAt (fun s => s * deriv α_el s) (-(lam t + deriv α_el t)) t := by
    intro t ht
    have htp : 0 < t := ht_pos t ht
    have hd := (hasDerivAt_id t).mul (hasDerivAt_deriv_electricFieldAlpha hlam htp)
    refine hd.congr_deriv ?_
    dsimp only [α_el]; simp only [id_eq, one_mul]; field_simp [htp.ne']; ring
  have hphase_dt : ∀ t ∈ timeInterval ⊤, ∀ (x : ℝ) (z : ℂ),
      HasDerivAt (fun s : ℝ => Complex.I * (β_el s : ℂ) +
        Complex.I * (x : ℂ) * (s : ℂ) * ((deriv α_el s : ℝ) : ℂ) +
        Complex.I * z * (α_el s : ℂ))
        (Complex.I * ((-((t * deriv α_el t) ^ 2) : ℝ) : ℂ) +
          Complex.I * (x : ℂ) * ((-(lam t + deriv α_el t) : ℝ) : ℂ) +
          Complex.I * z * ((deriv α_el t : ℝ) : ℂ)) t := by
    intro t ht x z
    have h1 := ((hasDerivAt_electricFieldBeta hlam t).ofReal_comp).const_mul Complex.I
    have h2 : HasDerivAt (fun s : ℝ => Complex.I * (x : ℂ) * (s : ℂ) * ((deriv α_el s : ℝ) : ℂ))
        (Complex.I * (x : ℂ) * ((-(lam t + deriv α_el t) : ℝ) : ℂ)) t := by
      have hbase : HasDerivAt (fun s : ℝ => Complex.I * (x : ℂ) * ((s * deriv α_el s : ℝ) : ℂ))
          (Complex.I * (x : ℂ) * ((-(lam t + deriv α_el t) : ℝ) : ℂ)) t :=
        ((htdα_fn t ht).ofReal_comp).const_mul (Complex.I * (x : ℂ))
      exact hbase.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by push_cast; ring)
    have h3 := ((hα_deriv t).ofReal_comp).const_mul (Complex.I * z)
    exact (h1.add h2).add h3
  let Gtilde : ℝ → ℝ → ℂ → ℂ := fun t x z =>
    (1 / (2 * Complex.sqrt (Complex.I * Real.pi * (t : ℂ)))) *
      Complex.exp (Complex.I * (β_el t : ℂ) +
        Complex.I * (x : ℂ) * (t : ℂ) * ((deriv α_el t : ℝ) : ℂ) +
        Complex.I * z * (α_el t : ℂ))
  let A₀ : ℝ → ℝ → ℝ := fun t _ => 1 / (2 * Real.sqrt (Real.pi * t))
  let B₀ : ℝ → ℝ → ℝ := fun t _ => |α_el t|
  let M_dx : ℝ → ℝ → ℝ := fun t _ => t * |deriv α_el t|
  let M_dxx : ℝ → ℝ → ℝ := fun t _ => (t * |deriv α_el t|) ^ 2
  let M_dt : ℝ → ℝ → ℝ := fun t x =>
    1 / (2 * t) + (t * |deriv α_el t|) ^ 2 + |x| * |lam t + deriv α_el t| + |deriv α_el t|
  let B₁ : ℝ → ℝ → ℝ := fun t x => B₀ t x + 1
  let A₁ : ℝ → ℝ → ℝ := fun t x => A₀ t x * 2 * (M_dx t x + M_dxx t x + M_dt t x)
  have hbound₀_fn : ∀ t ∈ timeInterval ⊤, ∀ x : ℝ, ∀ z : ℂ,
      ‖Gtilde t x z‖ ≤ A₀ t x * Real.exp (B₀ t x * ‖z‖) := by
    intro t ht x z
    have htp : 0 < t := ht_pos t ht
    dsimp only [Gtilde, A₀, B₀]
    rw [norm_mul, one_div, norm_inv, norm_mul, Complex.norm_ofNat, mul_assoc Complex.I,
      ← Complex.ofReal_mul, norm_sqrt_I_mul_ofReal (mul_nonneg Real.pi_pos.le htp.le),
      Complex.norm_exp, ← one_div]
    have hre : (Complex.I * (β_el t : ℂ) +
        Complex.I * (x : ℂ) * (t : ℂ) * ((deriv α_el t : ℝ) : ℂ) +
        Complex.I * z * (α_el t : ℂ)).re = -z.im * α_el t := by
      simp only [add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, mul_im,
        zero_mul, one_mul, mul_zero, sub_self, sub_zero, zero_add]
      ring
    rw [hre]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    calc -z.im * α_el t ≤ |-z.im * α_el t| := le_abs_self _
      _ = |α_el t| * |z.im| := by rw [abs_mul, abs_neg, mul_comm]
      _ ≤ |α_el t| * ‖z‖ := by gcongr; exact Complex.abs_im_le_norm z
  have hA₁_cont : ContinuousOn (fun p : ℝ × ℝ => A₁ p.1 p.2) (timeInterval ⊤ ×ˢ univ) := by
    have htc : ContinuousOn (fun p : ℝ × ℝ => p.1) (timeInterval ⊤ ×ˢ univ) :=
      continuous_fst.continuousOn
    have hxc : ContinuousOn (fun p : ℝ × ℝ => p.2) (timeInterval ⊤ ×ˢ univ) :=
      continuous_snd.continuousOn
    have hdαp : ContinuousOn (fun p : ℝ × ℝ => deriv α_el p.1) (timeInterval ⊤ ×ˢ univ) :=
      (hdα_cont.comp continuous_fst).continuousOn
    have hlamp : ContinuousOn (fun p : ℝ × ℝ => lam p.1) (timeInterval ⊤ ×ˢ univ) :=
      hlam.comp continuous_fst.continuousOn fun p hp => (ht_pos p.1 hp.1).le
    have hA₀c : ContinuousOn (fun p : ℝ × ℝ => A₀ p.1 p.2) (timeInterval ⊤ ×ˢ univ) := by
      dsimp only [A₀]
      refine continuousOn_const.div
        (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
          (continuousOn_const.mul htc)))
        fun p hp => mul_ne_zero two_ne_zero
          (Real.sqrt_ne_zero'.mpr (mul_pos Real.pi_pos (ht_pos p.1 hp.1)))
    have hMdxc : ContinuousOn (fun p : ℝ × ℝ => M_dx p.1 p.2) (timeInterval ⊤ ×ˢ univ) :=
      htc.mul hdαp.abs
    have hMdtc : ContinuousOn (fun p : ℝ × ℝ => M_dt p.1 p.2) (timeInterval ⊤ ×ˢ univ) := by
      dsimp only [M_dt]
      refine (((continuousOn_const.div (continuousOn_const.mul htc)
          fun p hp => mul_ne_zero two_ne_zero (ht_pos p.1 hp.1).ne').add
          (hMdxc.pow 2)).add (hxc.abs.mul (hlamp.add hdαp).abs)).add hdαp.abs
    dsimp only [A₁]
    exact (hA₀c.mul continuousOn_const).mul ((hMdxc.add (hMdxc.pow 2)).add hMdtc)
  refine
    { hT := EReal.coe_lt_top 0
      α := Real.pi / 4
      hα₀ := by positivity
      hαπ := by linarith [Real.pi_pos]
      Ω := univ
      hΩ := isOpen_univ
      hS := subset_univ _
      hholo := fun _ _ x => by
        refine Differentiable.differentiableOn ?_
        dsimp only [electricFieldGreen]
        refine (Differentiable.cexp ?_).const_mul _
        exact ((differentiable_const _).add ((differentiable_id.const_mul _).mul_const _)).sub
          ((((differentiable_id.sub_const _).pow 2)).div_const _)
      hpde := fun z _ => by
        let G : ℝ → ℝ → ℂ := fun t x => electricFieldGreen α_el β_el t x z
        let c : ℝ → ℂ := fun t => 1 / (2 * Complex.sqrt (Complex.I * Real.pi * (t : ℂ)))
        let Θ : ℝ → ℝ → ℂ := fun t x =>
          Complex.I * (β_el t : ℂ) + Complex.I * (x : ℂ) * (t : ℂ) * ((deriv α_el t : ℝ) : ℂ) +
            Complex.I * z * (α_el t : ℂ) - ((z - (x : ℂ)) ^ 2) / (4 * Complex.I * (t : ℂ))
        let Θt : ℝ → ℝ → ℂ := fun t x =>
          Complex.I * ((-((t * deriv α_el t) ^ 2) : ℝ) : ℂ) +
            Complex.I * (x : ℂ) * ((-(lam t + deriv α_el t) : ℝ) : ℂ) +
            Complex.I * z * ((deriv α_el t : ℝ) : ℂ) +
            ((z - (x : ℂ)) ^ 2) / (4 * Complex.I * (t : ℂ) ^ 2)
        let Θx : ℝ → ℝ → ℂ := fun t x =>
          Complex.I * (t : ℂ) * ((deriv α_el t : ℝ) : ℂ) +
            (2 * (z - (x : ℂ))) / (4 * Complex.I * (t : ℂ))
        let Θxx : ℝ → ℝ → ℂ := fun t _ => (-2 : ℂ) / (4 * Complex.I * (t : ℂ))
        let Gt : ℝ → ℝ → ℂ := fun t x => (-((1 : ℂ) / (2 * (t : ℂ))) + Θt t x) * G t x
        let Gx : ℝ → ℝ → ℂ := fun t x => Θx t x * G t x
        let Gxx : ℝ → ℝ → ℂ := fun t x => (Θxx t x + Θx t x ^ 2) * G t x
        have hΘ_dt : ∀ t ∈ timeInterval ⊤, ∀ x : ℝ, HasDerivAt (fun s => Θ s x) (Θt t x) t := by
          intro t ht x
          have htp : 0 < t := ht_pos t ht
          have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htp.ne'
          have hden : HasDerivAt (fun s : ℝ => 4 * Complex.I * (s : ℂ)) (4 * Complex.I) t := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (4 * Complex.I)
          have h4 : HasDerivAt (fun s : ℝ => ((z - (x : ℂ)) ^ 2) / (4 * Complex.I * (s : ℂ)))
              (-(((z - (x : ℂ)) ^ 2) / (4 * Complex.I * (t : ℂ) ^ 2))) t := by
            have hconst : HasDerivAt (fun _ : ℝ => (z - (x : ℂ)) ^ 2) 0 t :=
              hasDerivAt_const (𝕜 := ℝ) t _
            have hd := hconst.div hden (mul_ne_zero h4I_ne htc)
            refine hd.congr_deriv ?_
            field_simp [htc, Complex.I_ne_zero]; ring
          refine ((hphase_dt t ht x z).sub h4).congr_deriv ?_
          dsimp only [Θt]; ring
        have hG_dt : ∀ t ∈ timeInterval ⊤, ∀ x : ℝ, HasDerivAt (fun s => G s x) (Gt t x) t := by
          intro t ht x
          have hc := hasDerivAt_inv_two_sqrt_I_mul (u := id) (ht_pos t ht) (hasDerivAt_id t)
          refine (hc.mul (hΘ_dt t ht x).cexp).congr_deriv ?_
          dsimp only [Gt, G, electricFieldGreen, Θ]
          simp only [id_eq, mul_comm (Complex.I * Real.pi)]
          push_cast; ring
        have hG_dx : ∀ t ∈ timeInterval ⊤, ∀ x : ℝ, HasDerivAt (fun y => G t y) (Gx t x) x := by
          intro t _ x
          have hxc : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
          have hzsub : HasDerivAt (fun y : ℝ => z - (y : ℂ)) (-1) x :=
            ((hasDerivAt_const x z).sub hxc).congr_deriv (by simp)
          have hsq : HasDerivAt (fun y : ℝ => (z - (y : ℂ)) ^ 2) (-2 * (z - (x : ℂ))) x :=
            (hzsub.pow 2).congr_deriv (by ring)
          have hlin : HasDerivAt
              (fun y : ℝ => Complex.I * (β_el t : ℂ) +
                Complex.I * (y : ℂ) * (t : ℂ) * ((deriv α_el t : ℝ) : ℂ) +
                Complex.I * z * (α_el t : ℂ))
              (Complex.I * (t : ℂ) * ((deriv α_el t : ℝ) : ℂ)) x := by
            have h := (((hxc.const_mul Complex.I).mul_const (t : ℂ)).mul_const
              ((deriv α_el t : ℝ) : ℂ)).const_add (Complex.I * (β_el t : ℂ)) |>.add_const
              (Complex.I * z * (α_el t : ℂ))
            exact h.congr_deriv (by ring)
          have hΘ : HasDerivAt (fun y => Θ t y) (Θx t x) x :=
            (hlin.sub (hsq.div_const (4 * Complex.I * (t : ℂ)))).congr_deriv
              (by dsimp only [Θx]; ring)
          refine (hΘ.cexp.const_mul (c t)).congr_deriv ?_
          dsimp only [Gx, G, electricFieldGreen, c, Θ]; ring
        have hG_dxx : ∀ t ∈ timeInterval ⊤, ∀ x : ℝ, HasDerivAt (fun y => Gx t y) (Gxx t x) x := by
          intro t ht x
          have hzsub : HasDerivAt (fun y : ℝ => z - (y : ℂ)) (-1) x :=
            ((hasDerivAt_const x z).sub Complex.ofRealCLM.hasDerivAt).congr_deriv (by simp)
          have h1 : HasDerivAt (fun y => Θx t y) (Θxx t x) x :=
            (((hzsub.const_mul 2).div_const (4 * Complex.I * (t : ℂ))).const_add
              (Complex.I * (t : ℂ) * ((deriv α_el t : ℝ) : ℂ))).congr_deriv
              (by dsimp only [Θxx]; ring)
          exact (h1.mul (hG_dx t ht x)).congr_deriv (by dsimp only [Gxx, Gx]; ring)
        refine isSchrodingerPDE_of_hasDerivAt hG_dt ?_ hG_dx ?_ hG_dxx ?_ ?_
        · intro x
          have htc_cont : ContinuousOn (fun t : ℝ => (t : ℂ)) (timeInterval ⊤) :=
            Complex.continuous_ofReal.continuousOn
          have hdαc_cont : ContinuousOn (fun t : ℝ => ((deriv α_el t : ℝ) : ℂ)) (timeInterval ⊤) :=
            (Complex.continuous_ofReal.comp hdα_cont).continuousOn
          have hαc_cont : ContinuousOn (fun t : ℝ => (α_el t : ℂ)) (timeInterval ⊤) :=
            (Complex.continuous_ofReal.comp hα_cont).continuousOn
          have hβc_cont : ContinuousOn (fun t : ℝ => (β_el t : ℂ)) (timeInterval ⊤) :=
            (Complex.continuous_ofReal.comp hβ_cont).continuousOn
          have hne : ∀ t ∈ timeInterval ⊤, (t : ℂ) ≠ 0 :=
            fun t ht => Complex.ofReal_ne_zero.mpr (ht_pos t ht).ne'
          have hsqrt_cont := continuousOn_sqrt_I_pi_mul continuousOn_id ht_pos
          have hG_cont : ContinuousOn (fun t => G t x) (timeInterval ⊤) := by
            dsimp only [G, electricFieldGreen]
            refine (continuousOn_const.div (continuousOn_const.mul hsqrt_cont) fun t ht =>
              two_mul_sqrt_I_pi_ne_zero (ht_pos t ht)).mul ?_
            refine Complex.continuous_exp.comp_continuousOn ?_
            refine (((continuousOn_const.mul hβc_cont).add
              (((continuousOn_const.mul htc_cont).mul hdαc_cont))).add
              (continuousOn_const.mul hαc_cont)).sub ?_
            exact continuousOn_const.div (continuousOn_const.mul htc_cont) fun t ht =>
              mul_ne_zero h4I_ne (hne t ht)
          dsimp only [Gt, Θt]
          refine (ContinuousOn.add ?_ ?_).mul hG_cont
          · exact (continuousOn_const.div (continuousOn_const.mul htc_cont) fun t ht =>
              mul_ne_zero two_ne_zero (hne t ht)).neg
          · have hsq_cont : ContinuousOn
                (fun t => ((-((t * deriv α_el t) ^ 2) : ℝ) : ℂ)) (timeInterval ⊤) :=
              (Complex.continuous_ofReal.comp
                ((continuous_id.mul hdα_cont).pow 2 |>.neg)).continuousOn
            have hlin_cont : ContinuousOn
                (fun t => ((-(lam t + deriv α_el t) : ℝ) : ℂ)) (timeInterval ⊤) :=
              Complex.continuous_ofReal.comp_continuousOn
                ((hlam.mono fun t ht => (ht_pos t ht).le).add hdα_cont.continuousOn).neg
            exact (((continuousOn_const.mul hsq_cont).add
              (continuousOn_const.mul hlin_cont)).add
              (continuousOn_const.mul hdαc_cont)).add
              (continuousOn_const.div (continuousOn_const.mul (htc_cont.pow 2)) fun t ht =>
                mul_ne_zero h4I_ne (pow_ne_zero 2 (hne t ht)))
        · intro t _
          dsimp only [Gx, Θx, G, electricFieldGreen]
          have hsub : Continuous fun x : ℝ => z - (x : ℂ) :=
            continuous_const.sub Complex.continuous_ofReal
          have hexp : Continuous fun x : ℝ =>
              Complex.exp (Complex.I * (β_el t : ℂ) +
                Complex.I * (x : ℂ) * (t : ℂ) * ((deriv α_el t : ℝ) : ℂ) +
                Complex.I * z * (α_el t : ℂ) -
                ((z - (x : ℂ)) ^ 2) / (4 * Complex.I * (t : ℂ))) :=
            Complex.continuous_exp.comp
              (((continuous_const.add
                (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).mul
                  continuous_const)).add continuous_const).sub
                ((hsub.pow 2).div_const _))
          exact ((continuous_const.add ((continuous_const.mul hsub).div_const _)).mul
            (continuous_const.mul hexp)).continuousOn
        · intro t _
          dsimp only [Gxx, Θxx, Θx, G, electricFieldGreen]
          have hsub : Continuous fun x : ℝ => z - (x : ℂ) :=
            continuous_const.sub Complex.continuous_ofReal
          have hexp : Continuous fun x : ℝ =>
              Complex.exp (Complex.I * (β_el t : ℂ) +
                Complex.I * (x : ℂ) * (t : ℂ) * ((deriv α_el t : ℝ) : ℂ) +
                Complex.I * z * (α_el t : ℂ) -
                ((z - (x : ℂ)) ^ 2) / (4 * Complex.I * (t : ℂ))) :=
            Complex.continuous_exp.comp
              (((continuous_const.add
                (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).mul
                  continuous_const)).add continuous_const).sub
                ((hsub.pow 2).div_const _))
          exact ((continuous_const.add
            ((continuous_const.add ((continuous_const.mul hsub).div_const _)).pow 2)).mul
            (continuous_const.mul hexp)).continuousOn
        · intro t ht x
          have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ht_pos t ht).ne'
          dsimp only [Gt, Gxx, G]
          suffices h : Complex.I * (-((1 : ℂ) / (2 * (t : ℂ))) + Θt t x) =
              -(Θxx t x + Θx t x ^ 2) + (lam t : ℂ) * (x : ℂ) by
            calc Complex.I * ((-((1 : ℂ) / (2 * (t : ℂ))) + Θt t x) *
                    electricFieldGreen α_el β_el t x z) =
                  (Complex.I * (-((1 : ℂ) / (2 * (t : ℂ))) + Θt t x)) *
                    electricFieldGreen α_el β_el t x z := by ring
              _ = (-(Θxx t x + Θx t x ^ 2) + (lam t : ℂ) * (x : ℂ)) *
                    electricFieldGreen α_el β_el t x z := by rw [h]
              _ = _ := by ring
          dsimp only [Θt, Θx, Θxx]
          push_cast
          field_simp [htc, Complex.I_ne_zero]
          ring_nf
          rw [show Complex.I ^ 2 = -1 from Complex.I_sq,
            show Complex.I ^ 3 = -Complex.I from by rw [pow_succ, Complex.I_sq]; ring,
            show Complex.I ^ 4 = 1 from by
              rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num]
          ring
      a := fun t => 1 / (4 * t)
      ha_ac := free_a_isAbsContOn
      ha_pos := fun t ht => by have := ht_pos t ht; positivity
      ha_lim := free_a_tendsto
      Gtilde := Gtilde
      hdecomp := fun t ht x z _ => by
        have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ht_pos t ht).ne'
        dsimp only [electricFieldGreen, Gtilde]
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2
        push_cast
        field_simp [htc, Complex.I_ne_zero]
        ring_nf
        simp only [Complex.I_sq]
        ring
      A₀ := A₀
      B₀ := B₀
      hA₀_nn := fun _ _ _ => by positivity
      hB₀_nn := fun _ _ _ => abs_nonneg _
      hbound₀ := fun t ht x z _ => hbound₀_fn t ht x z
      A₀_ext := fun _ _ => 1 / Real.sqrt Real.pi
      B₀_ext := fun t _ => |α_el t|
      hA₀_cont := continuousOn_const
      hB₀_cont := (hα_cont.abs.comp continuous_fst).continuousOn
      hA₀_eq := fun t ht _ => free_hA₀_eq (ht_pos t ht)
      hB₀_eq := fun _ _ _ => rfl
      hinit := fun x z _ => by
        have hfree := free_hinit_tendsto
        have hexp1 : Tendsto (fun t =>
            Complex.exp (Complex.I * (β_el t : ℂ) +
              Complex.I * (x : ℂ) * (t : ℂ) * ((deriv α_el t : ℝ) : ℂ) +
              Complex.I * z * (α_el t : ℂ))) (𝓝[>] 0) (𝓝 1) := by
          have hc : Continuous (fun t =>
              Complex.exp (Complex.I * (β_el t : ℂ) +
                Complex.I * (x : ℂ) * (t : ℂ) * ((deriv α_el t : ℝ) : ℂ) +
                Complex.I * z * (α_el t : ℂ))) :=
            Complex.continuous_exp.comp
              (((continuous_const.mul (Complex.continuous_ofReal.comp hβ_cont)).add
                (((continuous_const.mul Complex.continuous_ofReal).mul
                  (Complex.continuous_ofReal.comp hdα_cont)))).add
                (continuous_const.mul (Complex.continuous_ofReal.comp hα_cont)))
          have h0 : Complex.exp (Complex.I * (β_el 0 : ℂ) +
              Complex.I * (x : ℂ) * ((0 : ℝ) : ℂ) * ((deriv α_el 0 : ℝ) : ℂ) +
              Complex.I * z * (α_el 0 : ℂ)) = 1 := by
            simp [α_el, β_el]
          rw [← h0]
          exact (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        have hprod := hfree.mul hexp1
        rw [mul_one] at hprod
        refine hprod.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t _
        dsimp only [Gtilde]
        ring
      A₁ := A₁
      B₁ := B₁
      hA₁_nn := fun t ht x => by
        have := ht_pos t ht
        dsimp only [A₁, A₀, M_dx, M_dxx, M_dt]
        positivity
      hA₁_loc :=
        hA₁_cont.locallyIntegrableOn ((isOpen_timeInterval ⊤).prod isOpen_univ).measurableSet
      hA₁_slice_t := fun x =>
        (hA₁_cont.comp (continuous_id.prodMk (continuous_const (y := x))).continuousOn
          fun _ ht => ⟨ht, mem_univ _⟩).locallyIntegrableOn (isOpen_timeInterval ⊤).measurableSet
      hA₁_slice_x := fun t ht =>
        (hA₁_cont.comp ((continuous_const (y := t)).prodMk continuous_id).continuousOn
          fun _ _ => ⟨ht, mem_univ _⟩).locallyIntegrableOn MeasurableSet.univ
      hB₁_nn := fun _ _ _ => by dsimp only [B₁, B₀]; positivity
      hB₁_cont := ((hα_cont.abs.comp continuous_fst).add continuous_const).continuousOn
      hbound_dx := fun t ht x z _ => by
        have htp : 0 < t := ht_pos t ht
        let c : ℂ := 1 / (2 * Complex.sqrt (Complex.I * Real.pi * (t : ℂ)))
        let Ψ : ℝ → ℂ := fun y =>
          Complex.I * (β_el t : ℂ) + Complex.I * (y : ℂ) * (t : ℂ) * ((deriv α_el t : ℝ) : ℂ) +
            Complex.I * z * (α_el t : ℂ)
        let Ψx : ℂ := Complex.I * (t : ℂ) * ((deriv α_el t : ℝ) : ℂ)
        have hΨ : HasDerivAt Ψ Ψx x := by
          have hxc : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
          have h := (((hxc.const_mul Complex.I).mul_const (t : ℂ)).mul_const
            ((deriv α_el t : ℝ) : ℂ)).const_add (Complex.I * (β_el t : ℂ)) |>.add_const
            (Complex.I * z * (α_el t : ℂ))
          exact h.congr_deriv (by dsimp only [Ψx]; ring)
        have hGd : HasDerivAt (fun y => Gtilde t y z) (Ψx * Gtilde t x z) x :=
          (hΨ.cexp.const_mul c).congr_deriv (by dsimp only [Gtilde, c, Ψ]; ring)
        rw [hGd.deriv]
        have hΨx_norm : ‖Ψx‖ ≤ 2 * M_dx t x * Real.exp ‖z‖ := by
          have h1 : ‖Ψx‖ = M_dx t x := by
            dsimp only [Ψx, M_dx]
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_of_nonneg htp.le, Complex.norm_real, Real.norm_eq_abs]
          have h2 : 1 ≤ 2 * Real.exp ‖z‖ := by linarith [norm_nonneg z, Real.add_one_le_exp ‖z‖]
          calc ‖Ψx‖ = M_dx t x * 1 := by rw [h1, mul_one]
            _ ≤ M_dx t x * (2 * Real.exp ‖z‖) :=
                mul_le_mul_of_nonneg_left h2 (by dsimp only [M_dx]; positivity)
            _ = 2 * M_dx t x * Real.exp ‖z‖ := by ring
        exact norm_mul_Gtilde_le (by dsimp only [M_dx]; positivity)
          (by linarith [show 0 ≤ M_dxx t x by dsimp only [M_dxx]; positivity,
            show 0 ≤ M_dt t x by dsimp only [M_dt]; positivity])
          (by dsimp only [A₀]; positivity) hΨx_norm (hbound₀_fn t ht x z)
      hbound_dxx := fun t ht x z _ => by
        have htp : 0 < t := ht_pos t ht
        let c : ℂ := 1 / (2 * Complex.sqrt (Complex.I * Real.pi * (t : ℂ)))
        let Ψ : ℝ → ℂ := fun y =>
          Complex.I * (β_el t : ℂ) + Complex.I * (y : ℂ) * (t : ℂ) * ((deriv α_el t : ℝ) : ℂ) +
            Complex.I * z * (α_el t : ℂ)
        let Ψx : ℂ := Complex.I * (t : ℂ) * ((deriv α_el t : ℝ) : ℂ)
        have hΨ_all : ∀ y : ℝ, HasDerivAt (fun w => Gtilde t w z) (Ψx * Gtilde t y z) y := by
          intro y
          have hyc : HasDerivAt (fun w : ℝ => (w : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
          have h := (((hyc.const_mul Complex.I).mul_const (t : ℂ)).mul_const
            ((deriv α_el t : ℝ) : ℂ)).const_add (Complex.I * (β_el t : ℂ)) |>.add_const
            (Complex.I * z * (α_el t : ℂ))
          exact ((h.congr_deriv (by dsimp only [Ψx])).cexp.const_mul c).congr_deriv
            (by dsimp only [Gtilde, c, Ψ]; ring)
        have heq : (fun y => deriv (fun w => Gtilde t w z) y) = fun y => Ψx * Gtilde t y z :=
          funext fun y => (hΨ_all y).deriv
        have hGdxx : HasDerivAt (fun y => deriv (fun w => Gtilde t w z) y)
            (Ψx ^ 2 * Gtilde t x z) x := by
          rw [heq]
          exact ((hΨ_all x).const_mul Ψx).congr_deriv (by ring)
        rw [hGdxx.deriv]
        have hΨx2_norm : ‖Ψx ^ 2‖ ≤ 2 * M_dxx t x * Real.exp ‖z‖ := by
          have h1 : ‖Ψx ^ 2‖ = M_dxx t x := by
            dsimp only [Ψx, M_dxx]
            rw [norm_pow, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_of_nonneg htp.le, Complex.norm_real, Real.norm_eq_abs]
          have h2 : 1 ≤ 2 * Real.exp ‖z‖ := by linarith [norm_nonneg z, Real.add_one_le_exp ‖z‖]
          calc ‖Ψx ^ 2‖ = M_dxx t x * 1 := by rw [h1, mul_one]
            _ ≤ M_dxx t x * (2 * Real.exp ‖z‖) :=
                mul_le_mul_of_nonneg_left h2 (by dsimp only [M_dxx]; positivity)
            _ = 2 * M_dxx t x * Real.exp ‖z‖ := by ring
        exact norm_mul_Gtilde_le (by dsimp only [M_dxx]; positivity)
          (by linarith [show 0 ≤ M_dx t x by dsimp only [M_dx]; positivity,
            show 0 ≤ M_dt t x by dsimp only [M_dt]; positivity])
          (by dsimp only [A₀]; positivity) hΨx2_norm (hbound₀_fn t ht x z)
      hbound_dt := fun t ht x z _ => by
        have htp : 0 < t := ht_pos t ht
        let Ψ : ℝ → ℂ := fun s =>
          Complex.I * (β_el s : ℂ) + Complex.I * (x : ℂ) * (s : ℂ) * ((deriv α_el s : ℝ) : ℂ) +
            Complex.I * z * (α_el s : ℂ)
        let Ψt : ℂ :=
          Complex.I * ((-((t * deriv α_el t) ^ 2) : ℝ) : ℂ) +
            Complex.I * (x : ℂ) * ((-(lam t + deriv α_el t) : ℝ) : ℂ) +
            Complex.I * z * ((deriv α_el t : ℝ) : ℂ)
        have hc := hasDerivAt_inv_two_sqrt_I_mul (u := id) htp (hasDerivAt_id t)
        have hG_dt : HasDerivAt (fun s => Gtilde s x z)
            ((-((1 : ℂ) / (2 * (t : ℂ))) + Ψt) * Gtilde t x z) t := by
          refine (hc.mul (hphase_dt t ht x z).cexp).congr_deriv ?_
          dsimp only [Gtilde, Ψ, Ψt]
          simp only [id_eq, mul_comm (Complex.I * Real.pi)]
          push_cast; ring
        rw [hG_dt.deriv]
        have hpref : ‖-((1 : ℂ) / (2 * (t : ℂ))) + Ψt‖ ≤ 2 * M_dt t x * Real.exp ‖z‖ := by
          have h0_norm : ‖-((1 : ℂ) / (2 * (t : ℂ)))‖ = 1 / (2 * t) := by
            rw [norm_neg, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
              Complex.norm_real, Real.norm_of_nonneg htp.le]
          have hΨt_norm : ‖Ψt‖ ≤ (t * |deriv α_el t|) ^ 2 + |x| * |lam t + deriv α_el t| +
              |deriv α_el t| * ‖z‖ := by
            dsimp only [Ψt]
            have hterm1 : ‖Complex.I * ((-((t * deriv α_el t) ^ 2) : ℝ) : ℂ)‖ =
                (t * |deriv α_el t|) ^ 2 := by
              rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
                abs_pow, abs_mul, abs_of_pos htp]
            have hterm2 : ‖Complex.I * (x : ℂ) * ((-(lam t + deriv α_el t) : ℝ) : ℂ)‖ =
                |x| * |lam t + deriv α_el t| := by
              rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
            have hterm3 : ‖Complex.I * z * ((deriv α_el t : ℝ) : ℂ)‖ =
                |deriv α_el t| * ‖z‖ := by
              rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                Real.norm_eq_abs, mul_comm]
            calc ‖Complex.I * ((-((t * deriv α_el t) ^ 2) : ℝ) : ℂ) +
                  Complex.I * (x : ℂ) * ((-(lam t + deriv α_el t) : ℝ) : ℂ) +
                  Complex.I * z * ((deriv α_el t : ℝ) : ℂ)‖
              _ ≤ ‖Complex.I * ((-((t * deriv α_el t) ^ 2) : ℝ) : ℂ)‖ +
                  ‖Complex.I * (x : ℂ) * ((-(lam t + deriv α_el t) : ℝ) : ℂ)‖ +
                  ‖Complex.I * z * ((deriv α_el t : ℝ) : ℂ)‖ := by
                    linarith [norm_add_le
                      (Complex.I * ((-((t * deriv α_el t) ^ 2) : ℝ) : ℂ) +
                        Complex.I * (x : ℂ) * ((-(lam t + deriv α_el t) : ℝ) : ℂ))
                      (Complex.I * z * ((deriv α_el t : ℝ) : ℂ)),
                      norm_add_le
                        (Complex.I * ((-((t * deriv α_el t) ^ 2) : ℝ) : ℂ))
                        (Complex.I * (x : ℂ) * ((-(lam t + deriv α_el t) : ℝ) : ℂ))]
              _ = (t * |deriv α_el t|) ^ 2 + |x| * |lam t + deriv α_el t| +
                  |deriv α_el t| * ‖z‖ := by rw [hterm1, hterm2, hterm3]
          have hpoly := poly2_le_two_exp
            (p₀ := 1 / (2 * t) + (t * |deriv α_el t|) ^ 2 + |x| * |lam t + deriv α_el t|)
            (p₁ := |deriv α_el t|) (p₂ := 0) (r := ‖z‖)
            (by positivity) (abs_nonneg _) le_rfl (norm_nonneg z)
          calc ‖-((1 : ℂ) / (2 * (t : ℂ))) + Ψt‖
            _ ≤ ‖-((1 : ℂ) / (2 * (t : ℂ)))‖ + ‖Ψt‖ := norm_add_le _ _
            _ ≤ (1 / (2 * t) + (t * |deriv α_el t|) ^ 2 + |x| * |lam t + deriv α_el t|) +
                |deriv α_el t| * ‖z‖ + 0 * ‖z‖ ^ 2 := by linarith
            _ ≤ 2 * ((1 / (2 * t) + (t * |deriv α_el t|) ^ 2 + |x| * |lam t + deriv α_el t|) +
                |deriv α_el t| + 0) * Real.exp ‖z‖ := hpoly
            _ = 2 * M_dt t x * Real.exp ‖z‖ := by dsimp only [M_dt]; ring
        exact norm_mul_Gtilde_le (by dsimp only [M_dt]; positivity)
          (by linarith [show 0 ≤ M_dx t x by dsimp only [M_dx]; positivity,
            show 0 ≤ M_dxx t x by dsimp only [M_dxx]; positivity])
          (by dsimp only [A₀]; positivity) hpref (hbound₀_fn t ht x z) }

/-- Defining equation for `freeParticleGreen`. -/
theorem freeParticleGreen_def (t x : ℝ) (z : ℂ) :
    freeParticleGreen t x z =
      (1 / (2 * Complex.sqrt (Complex.I * Real.pi * (t : ℂ)))) *
        Complex.exp (-((z - (x : ℂ)) ^ 2) / (4 * Complex.I * (t : ℂ))) := by
  rfl

/-- Opening sector angle $\alpha = \pi/4$ of `freeParticle_greensFunctionAssumptions`. -/
theorem freeParticle_greensFunctionAssumptions_alpha :
    freeParticle_greensFunctionAssumptions.α = Real.pi / 4 := by
  rfl

/-- Holomorphy domain $\Omega = \mathbb{C}$ of `freeParticle_greensFunctionAssumptions`. -/
theorem freeParticle_greensFunctionAssumptions_domain :
    freeParticle_greensFunctionAssumptions.Ω = univ := by
  rfl

/-- Opening sector angle $\alpha = \pi/4$ of `electricField_greensFunctionAssumptions`. -/
theorem electricField_greensFunctionAssumptions_alpha {lam : ℝ → ℝ}
    (hlam : ContinuousOn lam (Ici 0)) :
    (electricField_greensFunctionAssumptions hlam).α = Real.pi / 4 := by
  rfl

/-- Holomorphy domain $\Omega = \mathbb{C}$ of `electricField_greensFunctionAssumptions`. -/
theorem electricField_greensFunctionAssumptions_domain {lam : ℝ → ℝ}
    (hlam : ContinuousOn lam (Ici 0)) :
    (electricField_greensFunctionAssumptions hlam).Ω = univ := by
  rfl

end Papers.arxiv_2102_11795
