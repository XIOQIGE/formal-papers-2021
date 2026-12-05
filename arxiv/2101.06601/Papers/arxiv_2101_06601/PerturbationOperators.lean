module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Creedon, Bernard Deconinck, Olga
   Trichtchenko, "High-Frequency Instabilities of the Kawahara Equation: A Perturbative
   Approach", arXiv:2101.06601, https://arxiv.org/abs/2101.06601. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06601.BlochFredholm
public import Papers.arxiv_2101_06601.FirstOrderIsola
public import Papers.arxiv_2101_06601.HigherDifferenceIsola
public import Papers.arxiv_2101_06601.HigherOrderIsola

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Perturbation Differential Operators $\mathcal{L}_1, \mathcal{L}_2$ and Taylor Expansion

This module connects the genuine PDE Bloch-Floquet differential operator $\mathcal{L}^\mu$ (3.6)
to its first- and second-order perturbation operators $\mathcal{L}_1$ (4.7) and $\mathcal{L}_2$
(4.25), (5.2) in Creedon, Deconinck, and Trichtchenko,
*High-Frequency Instabilities of the Kawahara Equation: A Perturbative Approach*
(`arXiv:2101.06601v1`):

1. **Perturbation Operators $\mathcal{L}_1, \mathcal{L}_2$**: Explicit differential-operator
   definitions acting on $w : \mathbb{R} \to \mathbb{C}$, including the $\mu_1 = 0$ reduction
   (4.25) with the $\beta$ factor in $5i\beta\mu_2(i\mu_0+\partial_x)^4$ restored.
2. **Exact Taylor Expansion and Derivatives at $\varepsilon = 0$**: Polynomial-in-$\varepsilon$
   expansion of $\mathcal{L}^\mu$ along $(u_S^{(3)}, c^{(2)}, \mu_0 + \varepsilon\mu_1 +
   \varepsilon^2\mu_2)$ and verification of `HasDerivAt` and `iteratedDeriv 2` at $\varepsilon = 0$.
3. **Fourier-Mode Actions, Linearity, and Projection API**: Exact Fourier-mode actions and
   $L^2_{\mathrm{per}}(0, 2\pi)$ projection identities for $\mathcal{L}^{\mu_0}_0$,
   $\mathcal{L}_1$, and $\mathcal{L}_2$, used by `PerturbationHierarchy` and `DeltaN3Hierarchy`.
-/

public section

namespace Papers.arxiv_2101_06601

open Real Complex

/-! ## Fourier Smoothness, Shifted-Derivative Linearity, and Projection Helpers -/

private theorem two_pi_c_ne_zero : (2 * Real.pi : ℂ) ≠ 0 :=
  mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

private theorem hasDerivAt_fourierMode (k x : ℝ) :
    HasDerivAt (fourierMode k) (I * (k : ℂ) * fourierMode k x) x :=
  (((hasDerivAt_id x).ofReal_comp.const_mul (I * (k : ℂ))).cexp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fourierMode_def k))).congr_deriv
    (by simp [fourierMode_def, mul_comm])

/-- Every Fourier mode $x \mapsto e^{ikx}$ is $C^m$ for every $m \in \mathbb{N}$. -/
theorem contDiff_fourierMode (k : ℝ) (m : ℕ) : ContDiff ℝ m (fourierMode k) := by
  rw [show fourierMode k = fun x : ℝ => Complex.exp ((I * (k : ℂ)) * (x : ℂ)) from
    funext (fourierMode_def k)]
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

/-- Every Fourier mode $x \mapsto e^{ikx}$ is continuous. -/
theorem continuous_fourierMode (k : ℝ) : Continuous (fourierMode k) :=
  (contDiff_fourierMode k 0).continuous

/-- Every Fourier mode $x \mapsto e^{ikx}$ is differentiable on $\mathbb{R}$. -/
theorem differentiable_fourierMode (k : ℝ) : Differentiable ℝ (fourierMode k) :=
  fun x => (hasDerivAt_fourierMode k x).differentiableAt

attribute [local fun_prop] continuous_fourierMode differentiable_fourierMode contDiff_fourierMode

private theorem contDiff_iteratedDeriv_nat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (k m : ℕ) {n : ℕ} (hf : ContDiff ℝ n f) (hkm : k + m = n) :
    ContDiff ℝ m (iteratedDeriv k f) := by
  subst hkm
  rw [contDiff_nat_iff_iteratedDeriv]
  have hid : ∀ a b : ℕ, iteratedDeriv a (iteratedDeriv b f) = iteratedDeriv (a + b) f := by
    intro a b
    induction a with
    | zero => simp
    | succ a ih => rw [iteratedDeriv_succ, ih, Nat.succ_add, ← iteratedDeriv_succ]
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩ <;> rw [hid j k, Nat.add_comm j k]
  · exact hf.continuous_iteratedDeriv (k + j) (by exact_mod_cast Nat.add_le_add_left hj k)
  · exact hf.differentiable_iteratedDeriv (k + j) (by exact_mod_cast Nat.add_lt_add_left hj k)

private theorem contDiff_shiftedDeriv (k m : ℕ) (μ : ℝ) {w : ℝ → ℂ} {n : ℕ}
    (hw : ContDiff ℝ n w) (hkm : k + m = n) : ContDiff ℝ m (shiftedDeriv k μ w) := by
  induction k generalizing m n with
  | zero =>
    subst hkm
    simpa [show shiftedDeriv 0 μ w = w from funext fun _ => rfl] using hw
  | succ k ih =>
    have hsk : ContDiff ℝ (m + 1 : ℕ) (shiftedDeriv k μ w) := ih (m + 1) hw (by omega)
    have hd : ContDiff ℝ m (deriv (shiftedDeriv k μ w)) := by
      simpa [iteratedDeriv_one] using contDiff_iteratedDeriv_nat 1 m hsk (by omega)
    exact (contDiff_const.mul (hsk.of_le (by exact_mod_cast Nat.le_succ m))).add hd

/-- Action of the $k$-th shifted derivative $(i\mu + \partial_x)^k$ on a Fourier mode $e^{inx}$. -/
theorem shiftedDeriv_fourierMode (k : ℕ) (μ : ℝ) (n : ℤ) (x : ℝ) :
    shiftedDeriv k μ (fun y => fourierMode (n : ℝ) y) x =
      (I * ((μ + (n : ℝ) : ℝ) : ℂ)) ^ k * fourierMode (n : ℝ) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [shiftedDeriv_succ, ih x]
    conv_lhs => arg 2; arg 1; ext y; rw [ih y]
    rw [((hasDerivAt_fourierMode (n : ℝ) x).const_mul _).deriv]
    push_cast
    ring

/-- The $k$-th shifted derivative annihilates the zero function. -/
theorem shiftedDeriv_zero_fun (k : ℕ) (μ : ℝ) :
    shiftedDeriv k μ (fun _ : ℝ => (0 : ℂ)) = fun _ => 0 := by
  induction k with
  | zero => ext y; exact shiftedDeriv_zero μ (fun _ => 0) y
  | succ k ih =>
    ext y
    rw [shiftedDeriv_succ, ih, deriv_const]
    simp

/-- Additivity of the $k$-th shifted derivative $(i\mu + \partial_x)^k$ on $C^k$ functions. -/
theorem shiftedDeriv_add (k : ℕ) (μ : ℝ) {u v : ℝ → ℂ}
    (hu : ContDiff ℝ k u) (hv : ContDiff ℝ k v) (x : ℝ) :
    shiftedDeriv k μ (fun y => u y + v y) x = shiftedDeriv k μ u x + shiftedDeriv k μ v x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hu' : ContDiff ℝ k u := hu.of_le (by exact_mod_cast Nat.le_succ k)
    have hv' : ContDiff ℝ k v := hv.of_le (by exact_mod_cast Nat.le_succ k)
    have hdu : DifferentiableAt ℝ (shiftedDeriv k μ u) x :=
      (contDiff_shiftedDeriv k 1 μ hu (by omega)).differentiable (by decide) x
    have hdv : DifferentiableAt ℝ (shiftedDeriv k μ v) x :=
      (contDiff_shiftedDeriv k 1 μ hv (by omega)).differentiable (by decide) x
    rw [shiftedDeriv_succ, shiftedDeriv_succ, shiftedDeriv_succ, ih hu' hv' x]
    have hfun : shiftedDeriv k μ (fun y => u y + v y) =
        fun y => shiftedDeriv k μ u y + shiftedDeriv k μ v y := funext (ih hu' hv')
    rw [hfun, (hdu.hasDerivAt.fun_add hdv.hasDerivAt).deriv]
    ring

/-- Complex scalar homogeneity of $(i\mu + \partial_x)^k$ on $C^k$ functions. -/
theorem shiftedDeriv_const_mul (k : ℕ) (μ : ℝ) (c : ℂ) {u : ℝ → ℂ}
    (hu : ContDiff ℝ k u) (x : ℝ) :
    shiftedDeriv k μ (fun y => c * u y) x = c * shiftedDeriv k μ u x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hu' : ContDiff ℝ k u := hu.of_le (by exact_mod_cast Nat.le_succ k)
    have hdu : DifferentiableAt ℝ (shiftedDeriv k μ u) x :=
      (contDiff_shiftedDeriv k 1 μ hu (by omega)).differentiable (by decide) x
    rw [shiftedDeriv_succ, shiftedDeriv_succ, ih hu' x]
    have hfun : shiftedDeriv k μ (fun y => c * u y) =
        fun y => c * shiftedDeriv k μ u y := funext (ih hu')
    rw [hfun, (hdu.hasDerivAt.const_mul c).deriv]
    ring

private theorem hasDerivAt_cos_mul (k x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.cos (k * y)) (-k * Real.sin (k * x)) x := by
  convert ((hasDerivAt_id' x).const_mul k).cos using 1
  ring

private theorem cos_mul_eq_fourierModes (k x : ℝ) :
    (Real.cos (k * x) : ℂ) = (fourierMode k x + fourierMode (-k) x) / 2 := by
  rw [fourierMode_def, fourierMode_def, Complex.ofReal_cos, Complex.cos]
  have h1 : (k * x : ℂ) * I = I * (k : ℂ) * (x : ℂ) := by ring
  have h2 : -(k * x : ℂ) * I = I * ((-k : ℝ) : ℂ) * (x : ℂ) := by push_cast; ring
  rw [Complex.ofReal_mul, h1, h2]

private theorem stokesU1_contDiff : ContDiff ℝ 5 stokesU1 := by
  rw [show stokesU1 = Real.cos from funext stokesU1_def]
  exact Real.contDiff_cos.of_le le_top

private theorem stokesU2_contDiff (β σ : ℝ) : ContDiff ℝ 5 (stokesU2 β σ) := by
  rw [show stokesU2 β σ = fun x =>
      (σ / 2) * (-1 / (1 - β) + (2 / kawaharaOmega β 2) * Real.cos (2 * x)) from
    funext (stokesU2_def β σ)]
  exact contDiff_const.mul (contDiff_const.add
    (contDiff_const.mul ((Real.contDiff_cos.of_le le_top).comp (contDiff_const.mul contDiff_id))))

private theorem stokesU3_contDiff (β σ : ℝ) : ContDiff ℝ 5 (stokesU3 β σ) := by
  rw [show stokesU3 β σ = fun x =>
      (3 * σ ^ 2 / (kawaharaOmega β 2 * kawaharaOmega β 3)) * Real.cos (3 * x) from
    funext (stokesU3_def β σ)]
  exact contDiff_const.mul ((Real.contDiff_cos.of_le le_top).comp (contDiff_const.mul contDiff_id))

private theorem deriv_stokesU1 (x : ℝ) : deriv stokesU1 x = -Real.sin x := by
  rw [show stokesU1 = Real.cos from funext stokesU1_def]
  exact (Real.hasDerivAt_cos x).deriv

private theorem deriv_stokesU2 (β σ x : ℝ) :
    deriv (stokesU2 β σ) x = -4 * stokesU2Mode2 β σ * Real.sin (2 * x) := by
  rw [show stokesU2 β σ = fun y =>
      stokesU2Mode0 β σ + 2 * stokesU2Mode2 β σ * Real.cos (2 * y) from
    funext (stokesU2_eq_modes β σ)]
  have h : HasDerivAt (fun y : ℝ => stokesU2Mode0 β σ + 2 * stokesU2Mode2 β σ * Real.cos (2 * y))
      (0 + 2 * stokesU2Mode2 β σ * (-2 * Real.sin (2 * x))) x :=
    (hasDerivAt_const x (stokesU2Mode0 β σ)).fun_add
      ((hasDerivAt_cos_mul 2 x).const_mul (2 * stokesU2Mode2 β σ))
  rw [h.deriv]
  ring

/-- Complex Fourier-mode expansion of the second-order Stokes profile $u_2(x)$ (2.13a). -/
theorem stokesU2_eq_fourierModes (β σ x : ℝ) :
    (stokesU2 β σ x : ℂ) = (stokesU2Mode0 β σ : ℂ) +
      (stokesU2Mode2 β σ : ℂ) * (fourierMode 2 x + fourierMode (-2) x) := by
  rw [stokesU2_eq_modes]
  push_cast
  have hcos : (Real.cos (2 * x) : ℂ) = (fourierMode 2 x + fourierMode (-2) x) / 2 :=
    cos_mul_eq_fourierModes 2 x
  have hcos' : Complex.cos (2 * (x : ℂ)) = (fourierMode 2 x + fourierMode (-2) x) / 2 := by
    simpa [Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_ofNat] using hcos
  rw [hcos']
  ring

/-- Complex Fourier-mode expansion of the derivative of $u_2(x)$. -/
theorem deriv_stokesU2_eq_fourierModes (β σ x : ℝ) :
    ((deriv (stokesU2 β σ) x : ℝ) : ℂ) =
      2 * I * (stokesU2Mode2 β σ : ℂ) * (fourierMode 2 x - fourierMode (-2) x) := by
  rw [deriv_stokesU2, show ((-4 * stokesU2Mode2 β σ * Real.sin (2 * x) : ℝ) : ℂ) =
      -4 * (stokesU2Mode2 β σ : ℂ) * (Real.sin (2 * x) : ℂ) from by push_cast; ring,
    Complex.ofReal_sin, Complex.sin, fourierMode_def, fourierMode_def]
  have h1 : (2 * (x : ℂ)) * I = I * ((2 : ℝ) : ℂ) * (x : ℂ) := by push_cast; ring
  have h2 : -(2 * (x : ℂ)) * I = I * ((-2 : ℝ) : ℂ) * (x : ℂ) := by push_cast; ring
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, h1, h2]
  push_cast
  ring

/-- Complex Fourier-mode expansion of the third-order Stokes profile $u_3(x)$ (2.13a). -/
theorem stokesU3_eq_fourierModes (β σ x : ℝ) :
    (stokesU3 β σ x : ℂ) =
      (stokesU3Mode3 β σ : ℂ) * (fourierMode 3 x + fourierMode (-3) x) := by
  rw [stokesU3_eq_mode3]
  push_cast
  have hcos : (Real.cos (3 * x) : ℂ) = (fourierMode 3 x + fourierMode (-3) x) / 2 :=
    cos_mul_eq_fourierModes 3 x
  have hcos' : Complex.cos (3 * (x : ℂ)) = (fourierMode 3 x + fourierMode (-3) x) / 2 := by
    simpa [Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_ofNat] using hcos
  rw [hcos']
  ring

/-- Additivity of the $2\pi$-periodic Fourier coefficient functional on continuous functions. -/
theorem fourierCoeff2Pi_add {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (k : ℤ) :
    fourierCoeff2Pi (fun x => f x + g x) k = fourierCoeff2Pi f k + fourierCoeff2Pi g k := by
  rw [fourierCoeff2Pi_def, fourierCoeff2Pi_def, fourierCoeff2Pi_def]
  have he : Continuous fun x : ℝ => Complex.exp (-I * (k : ℂ) * (x : ℂ)) := by fun_prop
  have hfn : (fun x : ℝ => (f x + g x) * Complex.exp (-I * (k : ℂ) * (x : ℂ))) =
      fun x => f x * Complex.exp (-I * (k : ℂ) * (x : ℂ)) +
        g x * Complex.exp (-I * (k : ℂ) * (x : ℂ)) := funext fun _ => by ring
  rw [hfn, show ∫ x in (0 : ℝ)..(2 * Real.pi),
      (f x * Complex.exp (-I * (k : ℂ) * (x : ℂ)) +
        g x * Complex.exp (-I * (k : ℂ) * (x : ℂ))) =
      (∫ x in (0 : ℝ)..(2 * Real.pi), f x * Complex.exp (-I * (k : ℂ) * (x : ℂ))) +
      (∫ x in (0 : ℝ)..(2 * Real.pi), g x * Complex.exp (-I * (k : ℂ) * (x : ℂ))) from
    intervalIntegral.integral_add ((hf.mul he).intervalIntegrable 0 _)
      ((hg.mul he).intervalIntegrable 0 _)]
  ring

/-- Subtractivity of the $2\pi$-periodic Fourier coefficient functional on continuous functions. -/
theorem fourierCoeff2Pi_sub {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (k : ℤ) :
    fourierCoeff2Pi (fun x => f x - g x) k = fourierCoeff2Pi f k - fourierCoeff2Pi g k := by
  have hfg : (fun x => f x - g x) = fun x => f x + (-1 : ℂ) * g x := funext fun _ => by ring
  have hg' : Continuous (fun x => (-1 : ℂ) * g x) := continuous_const.mul hg
  have hmul : fourierCoeff2Pi (fun x => (-1 : ℂ) * g x) k = -fourierCoeff2Pi g k := by
    simp only [fourierCoeff2Pi_def, mul_assoc, intervalIntegral.integral_const_mul]
    ring
  rw [hfg, fourierCoeff2Pi_add hf hg' k, hmul]
  ring

/-- Complex scalar homogeneity of `fourierCoeff2Pi`. -/
theorem fourierCoeff2Pi_const_mul (c : ℂ) (f : ℝ → ℂ) (k : ℤ) :
    fourierCoeff2Pi (fun x => c * f x) k = c * fourierCoeff2Pi f k := by
  simp only [fourierCoeff2Pi_def, mul_assoc, intervalIntegral.integral_const_mul]
  ring

/-- Fourier coefficient of a scaled complex exponential $c\,e^{ijx}$. -/
theorem fourierCoeff2Pi_const_mul_fourierMode (c : ℂ) (j k : ℤ) :
    fourierCoeff2Pi (fun x => c * fourierMode (j : ℝ) x) k = if j = k then c else 0 := by
  rw [fourierCoeff2Pi_const_mul, fourierCoeff2Pi_fourierMode]
  split_ifs <;> simp

/-- Orthogonality to mode $e^{ikx}$ in $L^2_{\mathrm{per}}(0, 2\pi)$ is equivalent to vanishing
of the $k$-th Fourier coefficient. -/
theorem l2Inner2Pi_fourierMode_eq_zero_iff (k : ℤ) (f : ℝ → ℂ) :
    l2Inner2Pi (fun x => fourierMode (k : ℝ) x) f = 0 ↔ fourierCoeff2Pi f k = 0 := by
  rw [l2Inner2Pi_fourierMode_left]
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left two_pi_c_ne_zero, fun h => by rw [h, mul_zero]⟩

private theorem shiftedDeriv_zero_eq (μ : ℝ) (f : ℝ → ℂ) : shiftedDeriv 0 μ f = f :=
  funext (shiftedDeriv_zero μ f)

private theorem shiftedDeriv_one_shift (μ₀ δ : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    shiftedDeriv 1 (μ₀ + δ) f x = shiftedDeriv 1 μ₀ f x + I * (δ : ℂ) * f x := by
  simp only [shiftedDeriv_succ, shiftedDeriv_zero_eq]
  push_cast
  ring

/-- Linearity of the first-order shifted derivative $(i\mu + \partial_x)$ on differentiable
functions. -/
theorem shiftedDeriv_one_linear (μ : ℝ) (a b : ℂ) {f g : ℝ → ℂ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x : ℝ) :
    shiftedDeriv 1 μ (fun y => a * f y + b * g y) x =
      a * shiftedDeriv 1 μ f x + b * shiftedDeriv 1 μ g x := by
  simp only [shiftedDeriv_succ, shiftedDeriv_zero_eq]
  rw [((hf x).hasDerivAt.const_mul a |>.fun_add ((hg x).hasDerivAt.const_mul b)).deriv]
  ring

private theorem shiftedDeriv_two_shift (μ₀ δ : ℝ) {w : ℝ → ℂ} (hw : ContDiff ℝ 2 w) (x : ℝ) :
    shiftedDeriv 2 (μ₀ + δ) w x =
      shiftedDeriv 2 μ₀ w x + 2 * (I * (δ : ℂ)) * shiftedDeriv 1 μ₀ w x +
        (I * (δ : ℂ)) ^ 2 * w x := by
  have hfun : shiftedDeriv 1 (μ₀ + δ) w = fun y => shiftedDeriv 1 μ₀ w y + (I * (δ : ℂ)) * w y :=
    funext fun y => shiftedDeriv_one_shift μ₀ δ w y
  have hd1 : Differentiable ℝ (shiftedDeriv 1 μ₀ w) :=
    (contDiff_shiftedDeriv 1 1 μ₀ hw (by decide)).differentiable (by decide)
  have hdw : Differentiable ℝ w := hw.differentiable (by decide)
  rw [show shiftedDeriv 2 (μ₀ + δ) w x = shiftedDeriv 1 (μ₀ + δ) (shiftedDeriv 1 (μ₀ + δ) w) x
      from rfl, hfun]
  have hlin := shiftedDeriv_one_linear (μ₀ + δ) 1 (I * (δ : ℂ)) hd1 hdw x
  simp only [one_mul] at hlin
  rw [hlin, shiftedDeriv_one_shift, shiftedDeriv_one_shift]
  change (shiftedDeriv 2 μ₀ w x + I * (δ : ℂ) * shiftedDeriv 1 μ₀ w x) +
    I * (δ : ℂ) * (shiftedDeriv 1 μ₀ w x + I * (δ : ℂ) * w x) = _
  ring

private theorem shiftedDeriv_three_shift (μ₀ δ : ℝ) {w : ℝ → ℂ} (hw : ContDiff ℝ 3 w) (x : ℝ) :
    shiftedDeriv 3 (μ₀ + δ) w x =
      shiftedDeriv 3 μ₀ w x + 3 * (I * (δ : ℂ)) * shiftedDeriv 2 μ₀ w x +
        3 * (I * (δ : ℂ)) ^ 2 * shiftedDeriv 1 μ₀ w x + (I * (δ : ℂ)) ^ 3 * w x := by
  have hfun : shiftedDeriv 2 (μ₀ + δ) w = fun y =>
      (shiftedDeriv 2 μ₀ w y + 2 * (I * (δ : ℂ)) * shiftedDeriv 1 μ₀ w y) +
        (I * (δ : ℂ)) ^ 2 * w y := funext fun y =>
    shiftedDeriv_two_shift μ₀ δ (hw.of_le (by decide)) y
  have hd2 : Differentiable ℝ (shiftedDeriv 2 μ₀ w) :=
    (contDiff_shiftedDeriv 2 1 μ₀ hw (by decide)).differentiable (by decide)
  have hd1 : Differentiable ℝ (shiftedDeriv 1 μ₀ w) :=
    (contDiff_shiftedDeriv 1 2 μ₀ hw (by decide)).differentiable (by decide)
  have hdw : Differentiable ℝ w := hw.differentiable (by decide)
  rw [show shiftedDeriv 3 (μ₀ + δ) w x = shiftedDeriv 1 (μ₀ + δ) (shiftedDeriv 2 (μ₀ + δ) w) x
      from rfl, hfun]
  have hd21 : Differentiable ℝ (fun y =>
      shiftedDeriv 2 μ₀ w y + 2 * (I * (δ : ℂ)) * shiftedDeriv 1 μ₀ w y) :=
    hd2.fun_add (hd1.const_mul _)
  have ha := shiftedDeriv_one_linear (μ₀ + δ) 1 ((I * (δ : ℂ)) ^ 2) hd21 hdw x
  have hb := shiftedDeriv_one_linear (μ₀ + δ) 1 (2 * (I * (δ : ℂ))) hd2 hd1 x
  simp only [one_mul] at ha hb
  rw [ha, hb, shiftedDeriv_one_shift, shiftedDeriv_one_shift, shiftedDeriv_one_shift]
  change (shiftedDeriv 3 μ₀ w x + I * (δ : ℂ) * shiftedDeriv 2 μ₀ w x +
    2 * (I * (δ : ℂ)) * (shiftedDeriv 2 μ₀ w x + I * (δ : ℂ) * shiftedDeriv 1 μ₀ w x)) +
    (I * (δ : ℂ)) ^ 2 * (shiftedDeriv 1 μ₀ w x + I * (δ : ℂ) * w x) = _
  ring

private theorem shiftedDeriv_four_shift (μ₀ δ : ℝ) {w : ℝ → ℂ} (hw : ContDiff ℝ 4 w) (x : ℝ) :
    shiftedDeriv 4 (μ₀ + δ) w x =
      shiftedDeriv 4 μ₀ w x + 4 * (I * (δ : ℂ)) * shiftedDeriv 3 μ₀ w x +
        6 * (I * (δ : ℂ)) ^ 2 * shiftedDeriv 2 μ₀ w x +
        4 * (I * (δ : ℂ)) ^ 3 * shiftedDeriv 1 μ₀ w x + (I * (δ : ℂ)) ^ 4 * w x := by
  have hfun : shiftedDeriv 3 (μ₀ + δ) w = fun y =>
      ((shiftedDeriv 3 μ₀ w y + 3 * (I * (δ : ℂ)) * shiftedDeriv 2 μ₀ w y) +
        3 * (I * (δ : ℂ)) ^ 2 * shiftedDeriv 1 μ₀ w y) + (I * (δ : ℂ)) ^ 3 * w y :=
    funext fun y => shiftedDeriv_three_shift μ₀ δ (hw.of_le (by decide)) y
  have hd3 : Differentiable ℝ (shiftedDeriv 3 μ₀ w) :=
    (contDiff_shiftedDeriv 3 1 μ₀ hw (by decide)).differentiable (by decide)
  have hd2 : Differentiable ℝ (shiftedDeriv 2 μ₀ w) :=
    (contDiff_shiftedDeriv 2 2 μ₀ hw (by decide)).differentiable (by decide)
  have hd1 : Differentiable ℝ (shiftedDeriv 1 μ₀ w) :=
    (contDiff_shiftedDeriv 1 3 μ₀ hw (by decide)).differentiable (by decide)
  have hdw : Differentiable ℝ w := hw.differentiable (by decide)
  rw [show shiftedDeriv 4 (μ₀ + δ) w x = shiftedDeriv 1 (μ₀ + δ) (shiftedDeriv 3 (μ₀ + δ) w) x
      from rfl, hfun]
  have hd32 : Differentiable ℝ (fun y =>
      shiftedDeriv 3 μ₀ w y + 3 * (I * (δ : ℂ)) * shiftedDeriv 2 μ₀ w y) :=
    hd3.fun_add (hd2.const_mul _)
  have hd321 : Differentiable ℝ (fun y =>
      (shiftedDeriv 3 μ₀ w y + 3 * (I * (δ : ℂ)) * shiftedDeriv 2 μ₀ w y) +
        3 * (I * (δ : ℂ)) ^ 2 * shiftedDeriv 1 μ₀ w y) :=
    hd32.fun_add (hd1.const_mul _)
  have ha := shiftedDeriv_one_linear (μ₀ + δ) 1 ((I * (δ : ℂ)) ^ 3) hd321 hdw x
  have hb := shiftedDeriv_one_linear (μ₀ + δ) 1 (3 * (I * (δ : ℂ)) ^ 2) hd32 hd1 x
  have hc := shiftedDeriv_one_linear (μ₀ + δ) 1 (3 * (I * (δ : ℂ))) hd3 hd2 x
  simp only [one_mul] at ha hb hc
  rw [ha, hb, hc, shiftedDeriv_one_shift, shiftedDeriv_one_shift, shiftedDeriv_one_shift,
    shiftedDeriv_one_shift]
  change ((shiftedDeriv 4 μ₀ w x + I * (δ : ℂ) * shiftedDeriv 3 μ₀ w x +
      3 * (I * (δ : ℂ)) * (shiftedDeriv 3 μ₀ w x + I * (δ : ℂ) * shiftedDeriv 2 μ₀ w x)) +
      3 * (I * (δ : ℂ)) ^ 2 * (shiftedDeriv 2 μ₀ w x + I * (δ : ℂ) * shiftedDeriv 1 μ₀ w x)) +
      (I * (δ : ℂ)) ^ 3 * (shiftedDeriv 1 μ₀ w x + I * (δ : ℂ) * w x) = _
  ring

private theorem shiftedDeriv_five_shift (μ₀ δ : ℝ) {w : ℝ → ℂ} (hw : ContDiff ℝ 5 w) (x : ℝ) :
    shiftedDeriv 5 (μ₀ + δ) w x =
      shiftedDeriv 5 μ₀ w x + 5 * (I * (δ : ℂ)) * shiftedDeriv 4 μ₀ w x +
        10 * (I * (δ : ℂ)) ^ 2 * shiftedDeriv 3 μ₀ w x +
        10 * (I * (δ : ℂ)) ^ 3 * shiftedDeriv 2 μ₀ w x +
        5 * (I * (δ : ℂ)) ^ 4 * shiftedDeriv 1 μ₀ w x + (I * (δ : ℂ)) ^ 5 * w x := by
  have hfun : shiftedDeriv 4 (μ₀ + δ) w = fun y =>
      (((shiftedDeriv 4 μ₀ w y + 4 * (I * (δ : ℂ)) * shiftedDeriv 3 μ₀ w y) +
        6 * (I * (δ : ℂ)) ^ 2 * shiftedDeriv 2 μ₀ w y) +
        4 * (I * (δ : ℂ)) ^ 3 * shiftedDeriv 1 μ₀ w y) + (I * (δ : ℂ)) ^ 4 * w y :=
    funext fun y => shiftedDeriv_four_shift μ₀ δ (hw.of_le (by decide)) y
  have hd4 : Differentiable ℝ (shiftedDeriv 4 μ₀ w) :=
    (contDiff_shiftedDeriv 4 1 μ₀ hw (by decide)).differentiable (by decide)
  have hd3 : Differentiable ℝ (shiftedDeriv 3 μ₀ w) :=
    (contDiff_shiftedDeriv 3 2 μ₀ hw (by decide)).differentiable (by decide)
  have hd2 : Differentiable ℝ (shiftedDeriv 2 μ₀ w) :=
    (contDiff_shiftedDeriv 2 3 μ₀ hw (by decide)).differentiable (by decide)
  have hd1 : Differentiable ℝ (shiftedDeriv 1 μ₀ w) :=
    (contDiff_shiftedDeriv 1 4 μ₀ hw (by decide)).differentiable (by decide)
  have hdw : Differentiable ℝ w := hw.differentiable (by decide)
  rw [show shiftedDeriv 5 (μ₀ + δ) w x = shiftedDeriv 1 (μ₀ + δ) (shiftedDeriv 4 (μ₀ + δ) w) x
      from rfl, hfun]
  have hd43 : Differentiable ℝ (fun y =>
      shiftedDeriv 4 μ₀ w y + 4 * (I * (δ : ℂ)) * shiftedDeriv 3 μ₀ w y) :=
    hd4.fun_add (hd3.const_mul _)
  have hd432 : Differentiable ℝ (fun y =>
      (shiftedDeriv 4 μ₀ w y + 4 * (I * (δ : ℂ)) * shiftedDeriv 3 μ₀ w y) +
        6 * (I * (δ : ℂ)) ^ 2 * shiftedDeriv 2 μ₀ w y) :=
    hd43.fun_add (hd2.const_mul _)
  have hd4321 : Differentiable ℝ (fun y =>
      ((shiftedDeriv 4 μ₀ w y + 4 * (I * (δ : ℂ)) * shiftedDeriv 3 μ₀ w y) +
        6 * (I * (δ : ℂ)) ^ 2 * shiftedDeriv 2 μ₀ w y) +
        4 * (I * (δ : ℂ)) ^ 3 * shiftedDeriv 1 μ₀ w y) :=
    hd432.fun_add (hd1.const_mul _)
  have ha := shiftedDeriv_one_linear (μ₀ + δ) 1 ((I * (δ : ℂ)) ^ 4) hd4321 hdw x
  have hb := shiftedDeriv_one_linear (μ₀ + δ) 1 (4 * (I * (δ : ℂ)) ^ 3) hd432 hd1 x
  have hc := shiftedDeriv_one_linear (μ₀ + δ) 1 (6 * (I * (δ : ℂ)) ^ 2) hd43 hd2 x
  have hd := shiftedDeriv_one_linear (μ₀ + δ) 1 (4 * (I * (δ : ℂ))) hd4 hd3 x
  simp only [one_mul] at ha hb hc hd
  rw [ha, hb, hc, hd, shiftedDeriv_one_shift, shiftedDeriv_one_shift, shiftedDeriv_one_shift,
    shiftedDeriv_one_shift, shiftedDeriv_one_shift]
  change (((shiftedDeriv 5 μ₀ w x + I * (δ : ℂ) * shiftedDeriv 4 μ₀ w x +
      4 * (I * (δ : ℂ)) * (shiftedDeriv 4 μ₀ w x + I * (δ : ℂ) * shiftedDeriv 3 μ₀ w x)) +
      6 * (I * (δ : ℂ)) ^ 2 * (shiftedDeriv 3 μ₀ w x + I * (δ : ℂ) * shiftedDeriv 2 μ₀ w x)) +
      4 * (I * (δ : ℂ)) ^ 3 * (shiftedDeriv 2 μ₀ w x + I * (δ : ℂ) * shiftedDeriv 1 μ₀ w x)) +
      (I * (δ : ℂ)) ^ 4 * (shiftedDeriv 1 μ₀ w x + I * (δ : ℂ) * w x) = _
  ring

/-! ## Section 1: Perturbation Operators $\mathcal{L}_1, \mathcal{L}_2$ and Taylor Expansion -/

/-- The first-order Bloch-Floquet perturbation differential operator $\mathcal{L}_1$ (4.7):
$\mathcal{L}_1 w = i c_0 \mu_1 w + 3i\mu_1 (i\mu_0 + \partial_x)^2 w
  + 5i\beta\mu_1 (i\mu_0 + \partial_x)^4 w + 2\sigma u_1 (i\mu_0 + \partial_x) w + 2\sigma u_1' w$.
-/
noncomputable def firstOrderPerturbationOp (u₁ : ℝ → ℝ) (β σ μ₀ μ₁ : ℝ) (w : ℝ → ℂ)
    (x : ℝ) : ℂ :=
  I * (stokesC0 β : ℂ) * (μ₁ : ℂ) * w x +
    3 * I * (μ₁ : ℂ) * shiftedDeriv 2 μ₀ w x +
    5 * I * (β : ℂ) * (μ₁ : ℂ) * shiftedDeriv 4 μ₀ w x +
    ((2 * σ * u₁ x : ℝ) : ℂ) * shiftedDeriv 1 μ₀ w x +
    ((2 * σ * deriv u₁ x : ℝ) : ℂ) * w x

theorem firstOrderPerturbationOp_def (u₁ : ℝ → ℝ) (β σ μ₀ μ₁ : ℝ) (w : ℝ → ℂ) (x : ℝ) :
    firstOrderPerturbationOp u₁ β σ μ₀ μ₁ w x =
      I * (stokesC0 β : ℂ) * (μ₁ : ℂ) * w x +
        3 * I * (μ₁ : ℂ) * shiftedDeriv 2 μ₀ w x +
        5 * I * (β : ℂ) * (μ₁ : ℂ) * shiftedDeriv 4 μ₀ w x +
        ((2 * σ * u₁ x : ℝ) : ℂ) * shiftedDeriv 1 μ₀ w x +
        ((2 * σ * deriv u₁ x : ℝ) : ℂ) * w x := by rfl

/-- The second-order Bloch-Floquet perturbation differential operator $\mathcal{L}_2$ acting on
$w_0$ from (5.2) (and reducing at $\mu_1 = 0$ to (4.25) with the $\beta$ factor in
$5i\beta\mu_2(i\mu_0+\partial_x)^4$ restored):
$\mathcal{L}_2 w = i c_0 \mu_2 w + c_2 (i\mu_0 + \partial_x) w
  + 3i\mu_2 (i\mu_0 + \partial_x)^2 w - 3\mu_1^2 (i\mu_0 + \partial_x) w
  + 5i\beta\mu_2 (i\mu_0 + \partial_x)^4 w - 10\beta\mu_1^2 (i\mu_0 + \partial_x)^3 w
  + 2\sigma u_2 (i\mu_0 + \partial_x) w + 2\sigma u_2' w + 2\sigma i \mu_1 u_1 w$. -/
noncomputable def secondOrderPerturbationOp (u₁ u₂ : ℝ → ℝ) (β σ c₂ μ₀ μ₁ μ₂ : ℝ)
    (w : ℝ → ℂ) (x : ℝ) : ℂ :=
  I * (stokesC0 β : ℂ) * (μ₂ : ℂ) * w x +
    (c₂ : ℂ) * shiftedDeriv 1 μ₀ w x +
    3 * I * (μ₂ : ℂ) * shiftedDeriv 2 μ₀ w x -
    3 * (μ₁ : ℂ) ^ 2 * shiftedDeriv 1 μ₀ w x +
    5 * I * (β : ℂ) * (μ₂ : ℂ) * shiftedDeriv 4 μ₀ w x -
    10 * (β : ℂ) * (μ₁ : ℂ) ^ 2 * shiftedDeriv 3 μ₀ w x +
    ((2 * σ * u₂ x : ℝ) : ℂ) * shiftedDeriv 1 μ₀ w x +
    ((2 * σ * deriv u₂ x : ℝ) : ℂ) * w x +
    2 * (σ : ℂ) * I * (μ₁ : ℂ) * (u₁ x : ℂ) * w x

theorem secondOrderPerturbationOp_def (u₁ u₂ : ℝ → ℝ) (β σ c₂ μ₀ μ₁ μ₂ : ℝ)
    (w : ℝ → ℂ) (x : ℝ) :
    secondOrderPerturbationOp u₁ u₂ β σ c₂ μ₀ μ₁ μ₂ w x =
      I * (stokesC0 β : ℂ) * (μ₂ : ℂ) * w x +
        (c₂ : ℂ) * shiftedDeriv 1 μ₀ w x +
        3 * I * (μ₂ : ℂ) * shiftedDeriv 2 μ₀ w x -
        3 * (μ₁ : ℂ) ^ 2 * shiftedDeriv 1 μ₀ w x +
        5 * I * (β : ℂ) * (μ₂ : ℂ) * shiftedDeriv 4 μ₀ w x -
        10 * (β : ℂ) * (μ₁ : ℂ) ^ 2 * shiftedDeriv 3 μ₀ w x +
        ((2 * σ * u₂ x : ℝ) : ℂ) * shiftedDeriv 1 μ₀ w x +
        ((2 * σ * deriv u₂ x : ℝ) : ℂ) * w x +
        2 * (σ : ℂ) * I * (μ₁ : ℂ) * (u₁ x : ℂ) * w x := by rfl

/-- At $\mu_1 = 0$, `secondOrderPerturbationOp` recovers the Section 4.2 operator (4.25) with the
omitted $\beta$ factor in $5\beta\mu_2 i(i\mu_0 + \partial_x)^4$ restored (matching (5.2)). -/
theorem secondOrderPerturbationOp_at_mu1_zero (u₁ u₂ : ℝ → ℝ) (β σ c₂ μ₀ μ₂ : ℝ)
    (w : ℝ → ℂ) (x : ℝ) :
    secondOrderPerturbationOp u₁ u₂ β σ c₂ μ₀ 0 μ₂ w x =
      I * (stokesC0 β : ℂ) * (μ₂ : ℂ) * w x +
        (c₂ : ℂ) * shiftedDeriv 1 μ₀ w x +
        3 * I * (μ₂ : ℂ) * shiftedDeriv 2 μ₀ w x +
        5 * I * (β : ℂ) * (μ₂ : ℂ) * shiftedDeriv 4 μ₀ w x +
        ((2 * σ * u₂ x : ℝ) : ℂ) * shiftedDeriv 1 μ₀ w x +
        ((2 * σ * deriv u₂ x : ℝ) : ℂ) * w x := by
  rw [secondOrderPerturbationOp_def]
  simp only [Complex.ofReal_zero]
  ring

private theorem contDiff_ofReal_complex : ContDiff ℝ 2 (fun r : ℝ => (r : ℂ)) :=
  Complex.ofRealCLM.contDiff

/-- Polynomial-in-$\varepsilon$ Taylor expansion of `blochFloquetOp` along the third-order Stokes
wave `(stokesWaveTrunc3 β σ ε, stokesVelocityTrunc2 β σ ε)` and Floquet expansion
`μ₀ + ε * μ₁ + ε ^ 2 * μ₂`, isolating $\mathcal{L}^{\mu_0}_0 w$, $\mathcal{L}_1 w$, and
$\mathcal{L}_2 w$ at orders $1, \varepsilon, \varepsilon^2$ up to a smooth $O(\varepsilon^3)$
remainder. -/
theorem blochFloquetOp_stokesWaveTrunc3_taylor (β σ μ₀ μ₁ μ₂ : ℝ) {w : ℝ → ℂ}
    (hw : ContDiff ℝ 5 w) (x : ℝ) :
    ∃ R : ℝ → ℂ, ContDiff ℝ 2 R ∧ ∀ ε : ℝ,
      blochFloquetOp (stokesWaveTrunc3 β σ ε) (stokesVelocityTrunc2 β σ ε) β σ
          (μ₀ + ε * μ₁ + ε ^ 2 * μ₂) w x =
        blochFloquetUnperturbedOp β μ₀ w x +
          (ε : ℂ) * firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ w x +
          (ε : ℂ) ^ 2 *
            secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ)
              μ₀ μ₁ μ₂ w x +
          (ε : ℂ) ^ 3 * R ε := by
  let w0 := w x
  let w1 := shiftedDeriv 1 μ₀ w x
  let w2 := shiftedDeriv 2 μ₀ w x
  let w3 := shiftedDeriv 3 μ₀ w x
  let w4 := shiftedDeriv 4 μ₀ w x
  let u1 := (stokesU1 x : ℂ)
  let u2 := (stokesU2 β σ x : ℂ)
  let u3 := (stokesU3 β σ x : ℂ)
  let du1 := ((deriv stokesU1 x : ℝ) : ℂ)
  let du2 := ((deriv (stokesU2 β σ) x : ℝ) : ℂ)
  let du3 := ((deriv (stokesU3 β σ) x : ℝ) : ℂ)
  let R : ℝ → ℂ := fun ε =>
    ((stokesC2 β σ : ℂ) * (I * ((μ₁ : ℂ) + (ε : ℂ) * (μ₂ : ℂ))) * w0 +
      3 * (-2 * (μ₁ : ℂ) * (μ₂ : ℂ) - (ε : ℂ) * (μ₂ : ℂ) ^ 2) * w1 +
      (I * ((μ₁ : ℂ) + (ε : ℂ) * (μ₂ : ℂ))) ^ 3 * w0) +
      ((β : ℂ) *
        (10 * (-2 * (μ₁ : ℂ) * (μ₂ : ℂ) - (ε : ℂ) * (μ₂ : ℂ) ^ 2) * w3 +
          10 * (I * ((μ₁ : ℂ) + (ε : ℂ) * (μ₂ : ℂ))) ^ 3 * w2 +
          5 * (ε : ℂ) * (I * ((μ₁ : ℂ) + (ε : ℂ) * (μ₂ : ℂ))) ^ 4 * w1 +
          (ε : ℂ) ^ 2 * (I * ((μ₁ : ℂ) + (ε : ℂ) * (μ₂ : ℂ))) ^ 5 * w0) +
      2 * (σ : ℂ) * (u3 * w1 + u1 * I * (μ₂ : ℂ) * w0 +
        (u2 + (ε : ℂ) * u3) * (I * ((μ₁ : ℂ) + (ε : ℂ) * (μ₂ : ℂ))) * w0 + du3 * w0))
  have hR : ContDiff ℝ 2 R := by
    have hcoe : ContDiff ℝ 2 (fun r : ℝ => (r : ℂ)) := contDiff_ofReal_complex
    have hδ : ContDiff ℝ 2 (fun ε : ℝ => I * ((μ₁ : ℂ) + (ε : ℂ) * (μ₂ : ℂ))) :=
      contDiff_const.mul (contDiff_const.add (hcoe.mul contDiff_const))
    have hq2 : ContDiff ℝ 2 (fun ε : ℝ => -2 * (μ₁ : ℂ) * (μ₂ : ℂ) - (ε : ℂ) * (μ₂ : ℂ) ^ 2) :=
      contDiff_const.sub (hcoe.mul contDiff_const)
    have hterm1 : ContDiff ℝ 2 (fun ε : ℝ => (stokesC2 β σ : ℂ) *
        (I * ((μ₁ : ℂ) + (ε : ℂ) * (μ₂ : ℂ))) * w0) :=
      (contDiff_const.mul hδ).mul contDiff_const
    have hterm2 : ContDiff ℝ 2 (fun ε : ℝ => 3 *
        (-2 * (μ₁ : ℂ) * (μ₂ : ℂ) - (ε : ℂ) * (μ₂ : ℂ) ^ 2) * w1) :=
      (contDiff_const.mul hq2).mul contDiff_const
    have hterm3 : ContDiff ℝ 2 (fun ε : ℝ => (I * ((μ₁ : ℂ) + (ε : ℂ) * (μ₂ : ℂ))) ^ 3 * w0) :=
      (hδ.pow 3).mul contDiff_const
    have hterm4 : ContDiff ℝ 2 (fun ε : ℝ => (β : ℂ) *
        (10 * (-2 * (μ₁ : ℂ) * (μ₂ : ℂ) - (ε : ℂ) * (μ₂ : ℂ) ^ 2) * w3 +
          10 * (I * ((μ₁ : ℂ) + (ε : ℂ) * (μ₂ : ℂ))) ^ 3 * w2 +
          5 * (ε : ℂ) * (I * ((μ₁ : ℂ) + (ε : ℂ) * (μ₂ : ℂ))) ^ 4 * w1 +
          (ε : ℂ) ^ 2 * (I * ((μ₁ : ℂ) + (ε : ℂ) * (μ₂ : ℂ))) ^ 5 * w0)) :=
      contDiff_const.mul
        (((((contDiff_const.mul hq2).mul contDiff_const).add
          ((contDiff_const.mul (hδ.pow 3)).mul contDiff_const)).add
          (((contDiff_const.mul hcoe).mul (hδ.pow 4)).mul contDiff_const)).add
          (((hcoe.pow 2).mul (hδ.pow 5)).mul contDiff_const))
    have hterm5 : ContDiff ℝ 2 (fun ε : ℝ => 2 * (σ : ℂ) *
        (u3 * w1 + u1 * I * (μ₂ : ℂ) * w0 +
          (u2 + (ε : ℂ) * u3) * (I * ((μ₁ : ℂ) + (ε : ℂ) * (μ₂ : ℂ))) * w0 + du3 * w0)) :=
      contDiff_const.mul
        (((contDiff_const.add contDiff_const).add
          (((contDiff_const.add (hcoe.mul contDiff_const)).mul hδ).mul contDiff_const)).add
          contDiff_const)
    exact ((hterm1.add hterm2).add hterm3).add (hterm4.add hterm5)
  refine ⟨R, hR, fun ε => ?_⟩
  have hu1_d := stokesU1_contDiff.differentiable (by decide) x
  have hu2_d := (stokesU2_contDiff β σ).differentiable (by decide) x
  have hu3_d := (stokesU3_contDiff β σ).differentiable (by decide) x
  have hd_uS : deriv (stokesWaveTrunc3 β σ ε) x =
      ε * deriv stokesU1 x + ε ^ 2 * deriv (stokesU2 β σ) x +
        ε ^ 3 * deriv (stokesU3 β σ) x := by
    rw [show stokesWaveTrunc3 β σ ε = fun y =>
        ε * stokesU1 y + ε ^ 2 * stokesU2 β σ y + ε ^ 3 * stokesU3 β σ y from
      funext (stokesWaveTrunc3_def β σ ε)]
    exact (((hu1_d.hasDerivAt.const_mul ε).fun_add
      (hu2_d.hasDerivAt.const_mul (ε ^ 2))).fun_add
      (hu3_d.hasDerivAt.const_mul (ε ^ 3))).deriv
  have hs1 := shiftedDeriv_one_shift μ₀ (ε * μ₁ + ε ^ 2 * μ₂) w x
  have hs3 := shiftedDeriv_three_shift μ₀ (ε * μ₁ + ε ^ 2 * μ₂) (hw.of_le (by decide)) x
  have hs5 := shiftedDeriv_five_shift μ₀ (ε * μ₁ + ε ^ 2 * μ₂) hw x
  have hI2 : (I : ℂ) ^ 2 = -1 := I_sq
  have hmul_shift : (I * ((ε * μ₁ + ε ^ 2 * μ₂ : ℝ) : ℂ)) =
      (ε : ℂ) * (I * ((μ₁ : ℂ) + (ε : ℂ) * (μ₂ : ℂ))) := by push_cast; ring
  have hmul_sq : (I * ((ε * μ₁ + ε ^ 2 * μ₂ : ℝ) : ℂ)) ^ 2 =
      -((ε : ℂ) ^ 2 * (μ₁ : ℂ) ^ 2) +
        (ε : ℂ) ^ 3 * (-2 * (μ₁ : ℂ) * (μ₂ : ℂ) - (ε : ℂ) * (μ₂ : ℂ) ^ 2) := by
    rw [hmul_shift]
    linear_combination ((ε : ℂ) ^ 2 * ((μ₁ : ℂ) + (ε : ℂ) * (μ₂ : ℂ)) ^ 2) * hI2
  have hmul_cu : (I * ((ε * μ₁ + ε ^ 2 * μ₂ : ℝ) : ℂ)) ^ 3 =
      (ε : ℂ) ^ 3 * (I * ((μ₁ : ℂ) + (ε : ℂ) * (μ₂ : ℂ))) ^ 3 := by
    rw [hmul_shift]; ring
  have hmul_qu : (I * ((ε * μ₁ + ε ^ 2 * μ₂ : ℝ) : ℂ)) ^ 4 =
      (ε : ℂ) ^ 4 * (I * ((μ₁ : ℂ) + (ε : ℂ) * (μ₂ : ℂ))) ^ 4 := by
    rw [hmul_shift]; ring
  have hmul_fi : (I * ((ε * μ₁ + ε ^ 2 * μ₂ : ℝ) : ℂ)) ^ 5 =
      (ε : ℂ) ^ 5 * (I * ((μ₁ : ℂ) + (ε : ℂ) * (μ₂ : ℂ))) ^ 5 := by
    rw [hmul_shift]; ring
  rw [blochFloquetOp_def, blochFloquetUnperturbedOp_def, firstOrderPerturbationOp_def,
    secondOrderPerturbationOp_def, stokesVelocityTrunc2_def, stokesWaveTrunc3_def, hd_uS,
    show μ₀ + ε * μ₁ + ε ^ 2 * μ₂ = μ₀ + (ε * μ₁ + ε ^ 2 * μ₂) by ring,
    hs1, hs3, hs5, hmul_sq, hmul_cu, hmul_qu, hmul_fi]
  rw [show (1 - β + stokesC2 β σ * ε ^ 2) = stokesC0 β + stokesC2 β σ * ε ^ 2 from by
    rw [stokesC0_def]]
  push_cast
  dsimp only [R, w0, w1, w2, w3, w4, u1, u2, u3, du1, du2, du3]
  linear_combination 0 * hI2

/-- Genuine PDE first-order Taylor derivative of `blochFloquetOp` at $\varepsilon = 0$:
for $w \in C^5$, differentiating $\mathcal{L}^{\mu_0 + \varepsilon\mu_1 + \varepsilon^2\mu_2}
(u_S^{(3)}(\cdot;\varepsilon), c^{(2)}(\varepsilon), \beta, \sigma) w(x)$ at $\varepsilon = 0$
yields `firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ w x` (equation (4.7)). -/
theorem hasDerivAt_blochFloquetOp_at_zero (β σ μ₀ μ₁ μ₂ : ℝ) {w : ℝ → ℂ}
    (hw : ContDiff ℝ 5 w) (x : ℝ) :
    HasDerivAt
      (fun ε : ℝ => blochFloquetOp (stokesWaveTrunc3 β σ ε) (stokesVelocityTrunc2 β σ ε)
        β σ (μ₀ + ε * μ₁ + ε ^ 2 * μ₂) w x)
      (firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ w x) 0 := by
  obtain ⟨R, hR, hexp⟩ := blochFloquetOp_stokesWaveTrunc3_taylor β σ μ₀ μ₁ μ₂ hw x
  have hR_diff : DifferentiableAt ℝ R 0 := (hR.differentiable (by decide)) 0
  have hid : HasDerivAt (fun ε : ℝ => (ε : ℂ)) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hpow2 : HasDerivAt (fun ε : ℝ => (ε : ℂ) ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).ofReal_comp
  have hpow3 : HasDerivAt (fun ε : ℝ => (ε : ℂ) ^ 3) 0 0 := by
    simpa using (hasDerivAt_pow 3 (0 : ℝ)).ofReal_comp
  have h1 : HasDerivAt (fun ε : ℝ => (ε : ℂ) * firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ w x)
      (firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ w x) 0 := by
    simpa using hid.mul_const (firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ w x)
  have h2 : HasDerivAt (fun ε : ℝ => (ε : ℂ) ^ 2 * secondOrderPerturbationOp stokesU1
      (stokesU2 β σ) β σ (stokesC2 β σ) μ₀ μ₁ μ₂ w x) 0 0 := by
    simpa using hpow2.mul_const (secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ
      (stokesC2 β σ) μ₀ μ₁ μ₂ w x)
  have h3 : HasDerivAt (fun ε : ℝ => (ε : ℂ) ^ 3 * R ε) 0 0 := by
    simpa using hpow3.fun_mul hR_diff.hasDerivAt
  have hsum := ((hasDerivAt_const (0 : ℝ) (blochFloquetUnperturbedOp β μ₀ w x)).fun_add h1).fun_add
    (h2.fun_add h3)
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => ?_) |>.congr_deriv
    (by ring)
  rw [hexp ε]
  ring

/-- Genuine PDE second-order Taylor derivative of `blochFloquetOp` at $\varepsilon = 0$:
the second derivative in $\varepsilon$ at $\varepsilon = 0$ is
$2\,\mathcal{L}_2 w(x)$ (equations (4.25) and (5.2)). -/
theorem iteratedDeriv_two_blochFloquetOp_at_zero (β σ μ₀ μ₁ μ₂ : ℝ) {w : ℝ → ℂ}
    (hw : ContDiff ℝ 5 w) (x : ℝ) :
    iteratedDeriv 2
      (fun ε : ℝ => blochFloquetOp (stokesWaveTrunc3 β σ ε) (stokesVelocityTrunc2 β σ ε)
        β σ (μ₀ + ε * μ₁ + ε ^ 2 * μ₂) w x) 0 =
      2 * secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ) μ₀ μ₁ μ₂ w x := by
  obtain ⟨R, hR, hexp⟩ := blochFloquetOp_stokesWaveTrunc3_taylor β σ μ₀ μ₁ μ₂ hw x
  let d0 := blochFloquetUnperturbedOp β μ₀ w x
  let d1 := firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ w x
  let d2 := secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ) μ₀ μ₁ μ₂ w x
  have hfun : (fun ε : ℝ => blochFloquetOp (stokesWaveTrunc3 β σ ε) (stokesVelocityTrunc2 β σ ε)
        β σ (μ₀ + ε * μ₁ + ε ^ 2 * μ₂) w x) =
      fun ε : ℝ => d0 + (ε : ℂ) * d1 + (ε : ℂ) ^ 2 * d2 + (ε : ℂ) ^ 3 * R ε := funext hexp
  have hR_d1 : Differentiable ℝ R := hR.differentiable (by decide)
  have hd_R_d : DifferentiableAt ℝ (deriv R) 0 := by
    have hcd : ContDiff ℝ 1 (deriv R) := by
      simpa [iteratedDeriv_one] using contDiff_iteratedDeriv_nat 1 1 hR (by decide)
    exact (hcd.differentiable (by decide)) 0
  have hid : ∀ ε : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ)) 1 ε := fun ε => by
    simpa using (hasDerivAt_id ε).ofReal_comp
  have hp2 : ∀ ε : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2) (2 * (ε : ℂ)) ε := fun ε => by
    simpa using (hasDerivAt_pow 2 ε).ofReal_comp
  have hp3 : ∀ ε : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ) ^ 3) (3 * (ε : ℂ) ^ 2) ε := fun ε => by
    simpa using (hasDerivAt_pow 3 ε).ofReal_comp
  have hderiv1 : ∀ ε : ℝ,
      deriv (fun t : ℝ => d0 + (t : ℂ) * d1 + (t : ℂ) ^ 2 * d2 + (t : ℂ) ^ 3 * R t) ε =
        d1 + (ε : ℂ) * (2 * d2) + (ε : ℂ) ^ 2 * (3 * R ε + (ε : ℂ) * deriv R ε) := fun ε => by
    have ha := ((hasDerivAt_const ε d0).fun_add ((hid ε).mul_const d1)).fun_add
      (((hp2 ε).mul_const d2).fun_add ((hp3 ε).fun_mul (hR_d1 ε).hasDerivAt))
    have ha' : HasDerivAt
        (fun t : ℝ => d0 + (t : ℂ) * d1 + (t : ℂ) ^ 2 * d2 + (t : ℂ) ^ 3 * R t)
        (0 + 1 * d1 + (2 * (ε : ℂ) * d2 + (3 * (ε : ℂ) ^ 2 * R ε + (ε : ℂ) ^ 3 * deriv R ε)))
        ε := by
      simpa only [add_assoc] using ha
    rw [ha'.deriv]
    ring
  have hrem_diff : DifferentiableAt ℝ (fun ε : ℝ => 3 * R ε + (ε : ℂ) * deriv R ε) 0 :=
    ((hR_d1 0).const_mul 3).fun_add ((hid 0).differentiableAt.fun_mul hd_R_d)
  have hderiv2 : HasDerivAt
      (fun ε : ℝ => d1 + (ε : ℂ) * (2 * d2) + (ε : ℂ) ^ 2 * (3 * R ε + (ε : ℂ) * deriv R ε))
      (2 * d2) 0 := by
    have h := ((hasDerivAt_const (0 : ℝ) d1).fun_add ((hid 0).mul_const (2 * d2))).fun_add
      ((hp2 0).fun_mul hrem_diff.hasDerivAt)
    simpa [add_assoc] using h
  rw [hfun, iteratedDeriv_succ, iteratedDeriv_one, funext hderiv1, hderiv2.deriv]

/-- Product-rule bridge between the expanded operator form
$2\sigma u (i\mu_0 + \partial_x) w + 2\sigma u' w$ in `blochFloquetOp`/`firstOrderPerturbationOp`
and the compact divergence form $2\sigma (i\mu_0 + \partial_x)(u w)$ used in (5.2) and
Section 4.3. -/
theorem two_mul_sigma_shiftedDeriv_mul_eq (σ μ₀ : ℝ) {u : ℝ → ℝ} {w : ℝ → ℂ} {x : ℝ}
    (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) :
    ((2 * σ * u x : ℝ) : ℂ) * shiftedDeriv 1 μ₀ w x + ((2 * σ * deriv u x : ℝ) : ℂ) * w x =
      2 * (σ : ℂ) * shiftedDeriv 1 μ₀ (fun y => (u y : ℂ) * w y) x := by
  have hd : HasDerivAt (fun y : ℝ => (u y : ℂ) * w y)
      (((deriv u x : ℝ) : ℂ) * w x + (u x : ℂ) * deriv w x) x :=
    (hu.hasDerivAt.ofReal_comp).fun_mul hw.hasDerivAt
  simp only [shiftedDeriv_succ, shiftedDeriv_zero_eq, hd.deriv]
  push_cast
  ring

/-- The differential operator $\mathcal{L}_1$ (4.7) acting on Fourier mode $e^{iNx}$ matches
`firstOrderPerturbationOnMode`. -/
theorem firstOrderPerturbationOp_stokesU1_fourierMode (β σ μ₀ μ₁ : ℝ) (N : ℤ) (x : ℝ) :
    firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y => fourierMode (N : ℝ) y) x =
      firstOrderPerturbationOnMode β σ μ₀ μ₁ N x := by
  rw [firstOrderPerturbationOp_def, firstOrderPerturbationOnMode_def,
    firstOrderFloquetShiftSymbol_def, firstOrderPotentialActionOnMode_def,
    shiftedDeriv_fourierMode 1 μ₀ N x, shiftedDeriv_fourierMode 2 μ₀ N x,
    shiftedDeriv_fourierMode 4 μ₀ N x, deriv_stokesU1 x]
  ring

/-- Action of $\mathcal{L}_2$ (`secondOrderPerturbationOp`) with $u_1 = \cos x$, $u_2$, $c_2$
on a single Fourier mode $e^{iNx}$, producing modes $N$, $N \pm 1$, and $N \pm 2$. -/
theorem secondOrderPerturbationOp_stokesU1_stokesU2_fourierMode (β σ μ₀ μ₁ μ₂ : ℝ) (N : ℤ)
    (x : ℝ) :
    secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ) μ₀ μ₁ μ₂
        (fun y => fourierMode (N : ℝ) y) x =
      I * (-(μ₂ * kawaharaGroupVelocity β (μ₀ + (N : ℝ)) : ℂ) -
          (μ₁ : ℂ) ^ 2 * (higherOrderDispersionD β μ₀ N : ℂ) +
          ((μ₀ + (N : ℝ) : ℝ) : ℂ) *
            ((stokesC2 β σ : ℂ) + 2 * (σ : ℂ) * (stokesU2Mode0 β σ : ℂ))) *
          fourierMode (N : ℝ) x +
        I * (σ : ℂ) * (μ₁ : ℂ) * fourierMode ((N + 1 : ℤ) : ℝ) x +
        I * (σ : ℂ) * (μ₁ : ℂ) * fourierMode ((N - 1 : ℤ) : ℝ) x +
        2 * I * (σ : ℂ) * (stokesU2Mode2 β σ : ℂ) * ((μ₀ + (N : ℝ) + 2 : ℝ) : ℂ) *
          fourierMode ((N + 2 : ℤ) : ℝ) x +
        2 * I * (σ : ℂ) * (stokesU2Mode2 β σ : ℂ) * ((μ₀ + (N : ℝ) - 2 : ℝ) : ℂ) *
          fourierMode ((N - 2 : ℤ) : ℝ) x := by
  rw [secondOrderPerturbationOp_def, shiftedDeriv_fourierMode 1 μ₀ N x,
    shiftedDeriv_fourierMode 2 μ₀ N x, shiftedDeriv_fourierMode 3 μ₀ N x,
    shiftedDeriv_fourierMode 4 μ₀ N x, kawaharaGroupVelocity_def, higherOrderDispersionD_def,
    stokesC0_def]
  have hu2_c : (((2 * σ * stokesU2 β σ x : ℝ) : ℂ)) = 2 * (σ : ℂ) * (stokesU2 β σ x : ℂ) := by
    push_cast; ring
  have hdu2_c : (((2 * σ * deriv (stokesU2 β σ) x : ℝ) : ℂ)) =
      2 * (σ : ℂ) * ((deriv (stokesU2 β σ) x : ℝ) : ℂ) := by push_cast; ring
  rw [hu2_c, hdu2_c, stokesU2_eq_fourierModes, deriv_stokesU2_eq_fourierModes β σ x,
    stokesU1_eq_fourierModes]
  have hp1 : fourierMode ((N + 1 : ℤ) : ℝ) x = fourierMode (N : ℝ) x * fourierMode 1 x := by
    rw [show ((N + 1 : ℤ) : ℝ) = (N : ℝ) + 1 by push_cast; ring, fourierMode_add]
  have hm1 : fourierMode ((N - 1 : ℤ) : ℝ) x = fourierMode (N : ℝ) x * fourierMode (-1) x := by
    rw [show ((N - 1 : ℤ) : ℝ) = (N : ℝ) + (-1) by push_cast; ring, fourierMode_add]
  have hp2 : fourierMode ((N + 2 : ℤ) : ℝ) x = fourierMode (N : ℝ) x * fourierMode 2 x := by
    rw [show ((N + 2 : ℤ) : ℝ) = (N : ℝ) + 2 by push_cast; ring, fourierMode_add]
  have hm2 : fourierMode ((N - 2 : ℤ) : ℝ) x = fourierMode (N : ℝ) x * fourierMode (-2) x := by
    rw [show ((N - 2 : ℤ) : ℝ) = (N : ℝ) + (-2) by push_cast; ring, fourierMode_add]
  rw [hp1, hm1, hp2, hm2]
  have hI2 : (I : ℂ) ^ 2 = -1 := I_sq
  have hI3 : (I : ℂ) ^ 3 = -I := by calc (I : ℂ) ^ 3 = I ^ 2 * I := by ring
    _ = -I := by rw [hI2]; ring
  have hI4 : (I : ℂ) ^ 4 = 1 := by calc (I : ℂ) ^ 4 = (I ^ 2) ^ 2 := by ring
    _ = 1 := by rw [hI2]; ring
  push_cast
  rw [show (I * ((μ₀ : ℂ) + (N : ℂ))) ^ 2 = I ^ 2 * ((μ₀ : ℂ) + (N : ℂ)) ^ 2 by ring,
    show (I * ((μ₀ : ℂ) + (N : ℂ))) ^ 3 = I ^ 3 * ((μ₀ : ℂ) + (N : ℂ)) ^ 3 by ring,
    show (I * ((μ₀ : ℂ) + (N : ℂ))) ^ 4 = I ^ 4 * ((μ₀ : ℂ) + (N : ℂ)) ^ 4 by ring,
    hI2, hI3, hI4]
  ring

/-! ## Section 2: Linearity, Continuity, and Mode-Projection API for $\mathcal{L}_0, \mathcal{L}_1,
  \mathcal{L}_2$ -/

/-- Linearity of `firstOrderPerturbationOp` in the eigenfunction argument. -/
theorem firstOrderPerturbationOp_linear (u₁ : ℝ → ℝ) (β σ μ₀ μ₁ : ℝ) (c : ℂ)
    {f g : ℝ → ℂ} (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g) (x : ℝ) :
    firstOrderPerturbationOp u₁ β σ μ₀ μ₁ (fun y => f y + c * g y) x =
      firstOrderPerturbationOp u₁ β σ μ₀ μ₁ f x +
        c * firstOrderPerturbationOp u₁ β σ μ₀ μ₁ g x := by
  have hgc : ContDiff ℝ 4 (fun y => c * g y) := contDiff_const.mul hg
  rw [firstOrderPerturbationOp_def, firstOrderPerturbationOp_def, firstOrderPerturbationOp_def,
    shiftedDeriv_add 1 μ₀ (hf.of_le (by decide)) (hgc.of_le (by decide)) x,
    shiftedDeriv_add 2 μ₀ (hf.of_le (by decide)) (hgc.of_le (by decide)) x,
    shiftedDeriv_add 4 μ₀ hf hgc x,
    shiftedDeriv_const_mul 1 μ₀ c (hg.of_le (by decide)) x,
    shiftedDeriv_const_mul 2 μ₀ c (hg.of_le (by decide)) x,
    shiftedDeriv_const_mul 4 μ₀ c hg x]
  ring

/-- Additivity of `firstOrderPerturbationOp` on $C^4$ functions. -/
theorem firstOrderPerturbationOp_add (u₁ : ℝ → ℝ) (β σ μ₀ μ₁ : ℝ) {f g : ℝ → ℂ}
    (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g) (x : ℝ) :
    firstOrderPerturbationOp u₁ β σ μ₀ μ₁ (fun y => f y + g y) x =
      firstOrderPerturbationOp u₁ β σ μ₀ μ₁ f x + firstOrderPerturbationOp u₁ β σ μ₀ μ₁ g x := by
  simpa using firstOrderPerturbationOp_linear u₁ β σ μ₀ μ₁ 1 hf hg x

/-- Scalar homogeneity of `firstOrderPerturbationOp` on $C^4$ functions. -/
theorem firstOrderPerturbationOp_const_mul (u₁ : ℝ → ℝ) (β σ μ₀ μ₁ : ℝ) (c : ℂ)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 4 f) (x : ℝ) :
    firstOrderPerturbationOp u₁ β σ μ₀ μ₁ (fun y => c * f y) x =
      c * firstOrderPerturbationOp u₁ β σ μ₀ μ₁ f x := by
  rw [firstOrderPerturbationOp_def, firstOrderPerturbationOp_def,
    shiftedDeriv_const_mul 1 μ₀ c (hf.of_le (by decide)) x,
    shiftedDeriv_const_mul 2 μ₀ c (hf.of_le (by decide)) x,
    shiftedDeriv_const_mul 4 μ₀ c hf x]
  ring

/-- Linearity of `secondOrderPerturbationOp` in the eigenfunction argument. -/
theorem secondOrderPerturbationOp_linear (u₁ u₂ : ℝ → ℝ) (β σ c₂ μ₀ μ₁ μ₂ : ℝ) (c : ℂ)
    {f g : ℝ → ℂ} (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g) (x : ℝ) :
    secondOrderPerturbationOp u₁ u₂ β σ c₂ μ₀ μ₁ μ₂ (fun y => f y + c * g y) x =
      secondOrderPerturbationOp u₁ u₂ β σ c₂ μ₀ μ₁ μ₂ f x +
        c * secondOrderPerturbationOp u₁ u₂ β σ c₂ μ₀ μ₁ μ₂ g x := by
  have hgc : ContDiff ℝ 4 (fun y => c * g y) := contDiff_const.mul hg
  rw [secondOrderPerturbationOp_def, secondOrderPerturbationOp_def, secondOrderPerturbationOp_def,
    shiftedDeriv_add 1 μ₀ (hf.of_le (by decide)) (hgc.of_le (by decide)) x,
    shiftedDeriv_add 2 μ₀ (hf.of_le (by decide)) (hgc.of_le (by decide)) x,
    shiftedDeriv_add 3 μ₀ (hf.of_le (by decide)) (hgc.of_le (by decide)) x,
    shiftedDeriv_add 4 μ₀ hf hgc x,
    shiftedDeriv_const_mul 1 μ₀ c (hg.of_le (by decide)) x,
    shiftedDeriv_const_mul 2 μ₀ c (hg.of_le (by decide)) x,
    shiftedDeriv_const_mul 3 μ₀ c (hg.of_le (by decide)) x,
    shiftedDeriv_const_mul 4 μ₀ c hg x]
  ring

/-- Action of `firstOrderPerturbationOp` on a scaled Fourier mode $c\,e^{iNx}$. -/
theorem firstOrderPerturbationOp_const_mul_fourierMode (β σ μ₀ μ₁ : ℝ) (c : ℂ) (N : ℤ) (x : ℝ) :
    firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y => c * fourierMode (N : ℝ) y) x =
      c * firstOrderPerturbationOnMode β σ μ₀ μ₁ N x := by
  rw [firstOrderPerturbationOp_const_mul stokesU1 β σ μ₀ μ₁ c (contDiff_fourierMode (N : ℝ) 4) x,
    firstOrderPerturbationOp_stokesU1_fourierMode]

/-- Fourier coefficient of $\mathcal{L}_1 (e^{iNx})$ at mode $k \in \mathbb{Z}$. -/
theorem fourierCoeff2Pi_firstOrderPerturbationOp_fourierMode (β σ μ₀ μ₁ : ℝ) (N k : ℤ) :
    fourierCoeff2Pi
        (firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y => fourierMode (N : ℝ) y)) k =
      (if N = k then -I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (N : ℝ)) : ℂ) else 0) +
      (if N + 1 = k then I * (σ : ℂ) * ((μ₀ + (N : ℝ) + 1 : ℝ) : ℂ) else 0) +
      (if N - 1 = k then I * (σ : ℂ) * ((μ₀ + (N : ℝ) - 1 : ℝ) : ℂ) else 0) := by
  have heq : firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ (fun y => fourierMode (N : ℝ) y) =
      fun x =>
        ((-I * (μ₁ : ℂ) * (kawaharaGroupVelocity β (μ₀ + (N : ℝ)) : ℂ)) *
            fourierMode (N : ℝ) x +
          (I * (σ : ℂ) * ((μ₀ + (N : ℝ) + 1 : ℝ) : ℂ)) * fourierMode ((N + 1 : ℤ) : ℝ) x) +
        (I * (σ : ℂ) * ((μ₀ + (N : ℝ) - 1 : ℝ) : ℂ)) * fourierMode ((N - 1 : ℤ) : ℝ) x := by
    ext x
    rw [firstOrderPerturbationOp_stokesU1_fourierMode, firstOrderPerturbationOnMode_def,
      firstOrderFloquetShiftSymbol_eq_groupVelocity, firstOrderPotentialActionOnMode_eq]
    ring
  rw [heq, fourierCoeff2Pi_add (by fun_prop) (by fun_prop),
    fourierCoeff2Pi_add (by fun_prop) (by fun_prop),
    fourierCoeff2Pi_const_mul_fourierMode, fourierCoeff2Pi_const_mul_fourierMode,
    fourierCoeff2Pi_const_mul_fourierMode]

/-- Fourier coefficient of $\mathcal{L}_2 (e^{iNx})$ at mode $k \in \mathbb{Z}$. -/
theorem fourierCoeff2Pi_secondOrderPerturbationOp_fourierMode (β σ μ₀ μ₁ μ₂ : ℝ) (N k : ℤ) :
    fourierCoeff2Pi (secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ)
        μ₀ μ₁ μ₂ (fun y => fourierMode (N : ℝ) y)) k =
      (if N = k then I * (-(μ₂ * kawaharaGroupVelocity β (μ₀ + (N : ℝ)) : ℂ) -
          (μ₁ : ℂ) ^ 2 * (higherOrderDispersionD β μ₀ N : ℂ) +
          ((μ₀ + (N : ℝ) : ℝ) : ℂ) *
            ((stokesC2 β σ : ℂ) + 2 * (σ : ℂ) * (stokesU2Mode0 β σ : ℂ))) else 0) +
      (if N + 1 = k then I * (σ : ℂ) * (μ₁ : ℂ) else 0) +
      (if N - 1 = k then I * (σ : ℂ) * (μ₁ : ℂ) else 0) +
      (if N + 2 = k then 2 * I * (σ : ℂ) * (stokesU2Mode2 β σ : ℂ) *
        ((μ₀ + (N : ℝ) + 2 : ℝ) : ℂ) else 0) +
      (if N - 2 = k then 2 * I * (σ : ℂ) * (stokesU2Mode2 β σ : ℂ) *
        ((μ₀ + (N : ℝ) - 2 : ℝ) : ℂ) else 0) := by
  have heq : secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ)
        μ₀ μ₁ μ₂ (fun y => fourierMode (N : ℝ) y) = fun x =>
      (((I * (-(μ₂ * kawaharaGroupVelocity β (μ₀ + (N : ℝ)) : ℂ) -
          (μ₁ : ℂ) ^ 2 * (higherOrderDispersionD β μ₀ N : ℂ) +
          ((μ₀ + (N : ℝ) : ℝ) : ℂ) *
            ((stokesC2 β σ : ℂ) + 2 * (σ : ℂ) * (stokesU2Mode0 β σ : ℂ))) *
          fourierMode (N : ℝ) x +
        (I * (σ : ℂ) * (μ₁ : ℂ)) * fourierMode ((N + 1 : ℤ) : ℝ) x) +
        (I * (σ : ℂ) * (μ₁ : ℂ)) * fourierMode ((N - 1 : ℤ) : ℝ) x) +
        (2 * I * (σ : ℂ) * (stokesU2Mode2 β σ : ℂ) * ((μ₀ + (N : ℝ) + 2 : ℝ) : ℂ)) *
          fourierMode ((N + 2 : ℤ) : ℝ) x) +
        (2 * I * (σ : ℂ) * (stokesU2Mode2 β σ : ℂ) * ((μ₀ + (N : ℝ) - 2 : ℝ) : ℂ)) *
          fourierMode ((N - 2 : ℤ) : ℝ) x :=
    funext (secondOrderPerturbationOp_stokesU1_stokesU2_fourierMode β σ μ₀ μ₁ μ₂ N)
  rw [heq, fourierCoeff2Pi_add (by fun_prop) (by fun_prop),
    fourierCoeff2Pi_add (by fun_prop) (by fun_prop),
    fourierCoeff2Pi_add (by fun_prop) (by fun_prop),
    fourierCoeff2Pi_add (by fun_prop) (by fun_prop),
    fourierCoeff2Pi_const_mul_fourierMode, fourierCoeff2Pi_const_mul_fourierMode,
    fourierCoeff2Pi_const_mul_fourierMode, fourierCoeff2Pi_const_mul_fourierMode,
    fourierCoeff2Pi_const_mul_fourierMode]

/-- Linearity of `blochFloquetUnperturbedOp` on $C^5$ functions. -/
theorem blochFloquetUnperturbedOp_linear (β μ : ℝ) (c : ℂ) {f g : ℝ → ℂ}
    (hf : ContDiff ℝ 5 f) (hg : ContDiff ℝ 5 g) (x : ℝ) :
    blochFloquetUnperturbedOp β μ (fun y => f y + c * g y) x =
      blochFloquetUnperturbedOp β μ f x + c * blochFloquetUnperturbedOp β μ g x := by
  have hgc : ContDiff ℝ 5 (fun y => c * g y) := contDiff_const.mul hg
  rw [blochFloquetUnperturbedOp_def, blochFloquetUnperturbedOp_def, blochFloquetUnperturbedOp_def,
    shiftedDeriv_add 1 μ (hf.of_le (by decide)) (hgc.of_le (by decide)) x,
    shiftedDeriv_add 3 μ (hf.of_le (by decide)) (hgc.of_le (by decide)) x,
    shiftedDeriv_add 5 μ hf hgc x,
    shiftedDeriv_const_mul 1 μ c (hg.of_le (by decide)) x,
    shiftedDeriv_const_mul 3 μ c (hg.of_le (by decide)) x,
    shiftedDeriv_const_mul 5 μ c hg x]
  ring

/-- Additivity of `blochFloquetUnperturbedOp` on $C^5$ functions. -/
theorem blochFloquetUnperturbedOp_add (β μ : ℝ) {f g : ℝ → ℂ}
    (hf : ContDiff ℝ 5 f) (hg : ContDiff ℝ 5 g) (x : ℝ) :
    blochFloquetUnperturbedOp β μ (fun y => f y + g y) x =
      blochFloquetUnperturbedOp β μ f x + blochFloquetUnperturbedOp β μ g x := by
  simpa using blochFloquetUnperturbedOp_linear β μ 1 hf hg x

/-- Action of `blochFloquetUnperturbedOp` on a scaled Fourier mode $c\,e^{ikx}$. -/
theorem blochFloquetUnperturbedOp_const_mul_fourierMode (β μ : ℝ) (c : ℂ) (k : ℤ) (x : ℝ) :
    blochFloquetUnperturbedOp β μ (fun y => c * fourierMode (k : ℝ) y) x =
      c * unperturbedEigenvalue β μ k * fourierMode (k : ℝ) x := by
  have hk := contDiff_fourierMode (k : ℝ) 5
  rw [blochFloquetUnperturbedOp_def,
    shiftedDeriv_const_mul 1 μ c (hk.of_le (by decide)) x,
    shiftedDeriv_const_mul 3 μ c (hk.of_le (by decide)) x,
    shiftedDeriv_const_mul 5 μ c hk x]
  have hbase := blochFloquetUnperturbedOp_fourierMode β μ k x
  rw [blochFloquetUnperturbedOp_def] at hbase
  linear_combination c * hbase

/-- Continuity of `firstOrderPerturbationOp stokesU1` applied to a $C^4$ function. -/
theorem continuous_firstOrderPerturbationOp_stokesU1 (β σ μ₀ μ₁ : ℝ) {w : ℝ → ℂ}
    (hw : ContDiff ℝ 4 w) : Continuous (firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ w) := by
  have hu1 := stokesU1_contDiff.continuous
  have hdu1 : Continuous (deriv stokesU1) := by
    rw [show deriv stokesU1 = fun x => -Real.sin x from funext deriv_stokesU1]; fun_prop
  have hw0 := hw.continuous
  have hw1 := (contDiff_shiftedDeriv 1 3 μ₀ hw (by decide)).continuous
  have hw2 := (contDiff_shiftedDeriv 2 2 μ₀ hw (by decide)).continuous
  have hw4 := (contDiff_shiftedDeriv 4 0 μ₀ hw (by decide)).continuous
  rw [show firstOrderPerturbationOp stokesU1 β σ μ₀ μ₁ w = _ from
    funext (firstOrderPerturbationOp_def stokesU1 β σ μ₀ μ₁ w)]
  fun_prop

/-- Continuity of `secondOrderPerturbationOp stokesU1 (stokesU2 β σ)` applied to a $C^4$
function. -/
theorem continuous_secondOrderPerturbationOp_stokesU2 (β σ μ₀ μ₁ μ₂ : ℝ) {w : ℝ → ℂ}
    (hw : ContDiff ℝ 4 w) :
    Continuous (secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ)
      μ₀ μ₁ μ₂ w) := by
  have hu1 := stokesU1_contDiff.continuous
  have hu2 := (stokesU2_contDiff β σ).continuous
  have hdu2 : Continuous (deriv (stokesU2 β σ)) := by
    rw [show deriv (stokesU2 β σ) = fun x => -4 * stokesU2Mode2 β σ * Real.sin (2 * x) from
      funext (deriv_stokesU2 β σ)]
    fun_prop
  have hw0 := hw.continuous
  have hw1 := (contDiff_shiftedDeriv 1 3 μ₀ hw (by decide)).continuous
  have hw2 := (contDiff_shiftedDeriv 2 2 μ₀ hw (by decide)).continuous
  have hw3 := (contDiff_shiftedDeriv 3 1 μ₀ hw (by decide)).continuous
  have hw4 := (contDiff_shiftedDeriv 4 0 μ₀ hw (by decide)).continuous
  rw [show secondOrderPerturbationOp stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ) μ₀ μ₁ μ₂ w = _
    from funext (secondOrderPerturbationOp_def stokesU1 (stokesU2 β σ) β σ (stokesC2 β σ)
      μ₀ μ₁ μ₂ w)]
  fun_prop

end Papers.arxiv_2101_06601
