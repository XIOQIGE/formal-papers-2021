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

public import Papers.arxiv_2101_06601.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.Deriv.Mul

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Fourier Analysis, Hamiltonian Structure, and Bloch-Floquet Fredholm Necessity

Analytical, variational, and operator-theoretic foundations for Sections 1, 2, and 3.1 of
Creedon, Deconinck, and Trichtchenko, *High-Frequency Instabilities of the Kawahara Equation:
A Perturbative Approach* (`arXiv:2101.06601v1`):
1. Periodic Fourier modes, $L^2_{\mathrm{per}}(0, 2\pi)$ inner product, and
   $2\widehat{u}_1 = \varepsilon(u)$ (2.5).
2. Steady and constant Kawahara solutions, Hamiltonian first variation (1.4), scaling reduction
   (2.3)–(2.4), and $O(\varepsilon^4)$ residual of the third-order Stokes wave expansion
   (2.13a)–(2.13b).
3. Conjugation symmetry of `linearizedKawaharaOp` (Remark 3.1), Bloch-Floquet operators
   $\mathcal{L}^\mu$ (3.6) and $\mathcal{L}^\mu_0$ (3.7)–(3.8), skew-Hermitianness, and
   Fredholm solvability necessity at eigenvalue collisions.
-/

public section

namespace Papers.arxiv_2101_06601

open Real Complex MeasureTheory

/-! ## Private Calculus and Periodicity Helpers -/

private theorem two_pi_complex_ne_zero : (2 * Real.pi : ℂ) ≠ 0 :=
  mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

private theorem intervalIntegral_add_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) {f g : ℝ → E} (hf : Continuous f := by fun_prop) (hg : Continuous g := by fun_prop) :
    ∫ x in a..b, (f x + g x) = (∫ x in a..b, f x) + (∫ x in a..b, g x) := by
  simpa only [Pi.add_apply] using
    intervalIntegral.integral_add (hf.intervalIntegrable a b) (hg.intervalIntegrable a b)

private theorem intervalIntegral_add3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) {f g h : ℝ → E} (hf : Continuous f := by fun_prop) (hg : Continuous g := by fun_prop)
    (hh : Continuous h := by fun_prop) :
    ∫ x in a..b, (f x + g x + h x) =
      (∫ x in a..b, f x) + (∫ x in a..b, g x) + (∫ x in a..b, h x) := by
  rw [intervalIntegral_add_fun a b (f := fun x => f x + g x) (hf.add hg) hh,
    intervalIntegral_add_fun a b hf hg]

private theorem periodic_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {T : ℝ} (hf : Function.Periodic f T) (k : ℕ) :
    Function.Periodic (iteratedDeriv k f) T := by
  induction k with | zero => simpa using hf | succ k ih =>
    rw [iteratedDeriv_succ]
    exact fun x => (deriv_comp_add_const (iteratedDeriv k f) T x).symm.trans (by rw [funext ih])

private theorem continuous_deriv_of_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {n : ℕ} (hf : ContDiff ℝ n f) (hn : 1 ≤ n) : Continuous (deriv f) := by
  simpa [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by exact_mod_cast hn)

private theorem iteratedDeriv_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k m : ℕ) (f : ℝ → E) : iteratedDeriv k (iteratedDeriv m f) = iteratedDeriv (k + m) f := by
  induction k with | zero => simp | succ k ih =>
    rw [iteratedDeriv_succ, ih, Nat.succ_add, ← iteratedDeriv_succ]

private theorem hasDerivAt_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {n : ℕ} (k : ℕ) (hf : ContDiff ℝ n f) (hk : k < n) (x : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (hf.differentiable_iteratedDeriv k (by exact_mod_cast hk) x).hasDerivAt

private theorem contDiff_iteratedDeriv_nat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (k m : ℕ) {n : ℕ} (hf : ContDiff ℝ n f) (hkm : k + m = n) :
    ContDiff ℝ m (iteratedDeriv k f) := by
  subst hkm; rw [contDiff_nat_iff_iteratedDeriv]
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩ <;> rw [iteratedDeriv_iteratedDeriv j k f,
    Nat.add_comm j k]
  · exact hf.continuous_iteratedDeriv (k + j) (by exact_mod_cast Nat.add_le_add_left hj k)
  · exact hf.differentiable_iteratedDeriv (k + j) (by exact_mod_cast Nat.add_lt_add_left hj k)

private theorem iteratedDeriv_add_fun {f g : ℝ → ℝ} {k n : ℕ} (hf : ContDiff ℝ n f)
    (hg : ContDiff ℝ n g) (hkn : k ≤ n) (x : ℝ) :
    iteratedDeriv k (fun y => f y + g y) x = iteratedDeriv k f x + iteratedDeriv k g x :=
  iteratedDeriv_add (hf.of_le (by exact_mod_cast hkn)).contDiffAt
    (hg.of_le (by exact_mod_cast hkn)).contDiffAt

private theorem iteratedDeriv_comp_sub_const (k : ℕ) (g : ℝ → ℝ) (a x : ℝ) :
    iteratedDeriv k (fun y => g (y - a)) x = iteratedDeriv k g (x - a) := by
  induction k generalizing x with | zero => rfl | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      show iteratedDeriv k (fun y => g (y - a)) = fun y => iteratedDeriv k g (y - a) from funext ih]
    exact deriv_comp_sub_const (iteratedDeriv k g) a x

private theorem iteratedDeriv_comp_const_mul {k n : ℕ} (g : ℝ → ℝ) (hg : ContDiff ℝ n g)
    (hkn : k ≤ n) (κ x : ℝ) :
    iteratedDeriv k (fun y => g (κ * y)) x = κ ^ k * iteratedDeriv k g (κ * x) := by
  induction k generalizing x with | zero => simp | succ k ih =>
    have hfun : iteratedDeriv k (fun y => g (κ * y)) =
        fun y => κ ^ k * iteratedDeriv k g (κ * y) :=
      funext (ih (Nat.le_of_succ_le hkn))
    have hd : HasDerivAt (fun y : ℝ => iteratedDeriv k g (κ * y))
        (κ * iteratedDeriv (k + 1) g (κ * x)) x :=
      ((hasDerivAt_iteratedDeriv k hg hkn (κ * x)).comp x
        ((hasDerivAt_id x).const_mul κ)).congr_deriv (by ring)
    rw [iteratedDeriv_succ, hfun, deriv_const_mul_field, hd.deriv]; ring

private theorem iteratedDeriv_conj (k : ℕ) (W : ℝ → ℂ) (x : ℝ) :
    iteratedDeriv k (fun y => starRingEnd ℂ (W y)) x = starRingEnd ℂ (iteratedDeriv k W x) := by
  induction k generalizing x with | zero => rfl | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, show iteratedDeriv k
      (fun y => starRingEnd ℂ (W y)) = fun y => starRingEnd ℂ (iteratedDeriv k W y) from funext ih]
    by_cases h : DifferentiableAt ℝ (iteratedDeriv k W) x
    · exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x h.hasDerivAt).deriv
    · have h' : ¬DifferentiableAt ℝ (fun y => starRingEnd ℂ (iteratedDeriv k W y)) x := fun hd => h
        (by simpa [Function.comp_def] using Complex.conjCLE.hasFDerivAt.differentiableAt.comp x hd)
      rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt h', map_zero]

private theorem hasDerivAt_fourierMode (k x : ℝ) :
    HasDerivAt (fourierMode k) (I * (k : ℂ) * fourierMode k x) x :=
  (((hasDerivAt_id x).ofReal_comp.const_mul (I * (k : ℂ))).cexp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fourierMode_def k))).congr_deriv
    (by simp [fourierMode_def, mul_comm])

private theorem contDiff_fourierMode (k : ℝ) (m : ℕ) : ContDiff ℝ m (fourierMode k) := by
  rw [show fourierMode k = fun x : ℝ => Complex.exp ((I * (k : ℂ)) * (x : ℂ)) from
    funext (fourierMode_def k)]
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

private theorem fourierMode_periodic (k : ℤ) :
    Function.Periodic (fun x : ℝ => fourierMode (k : ℝ) x) (2 * Real.pi) := fun x => by
  dsimp only
  rw [fourierMode_def, fourierMode_def, show I * ((k : ℝ) : ℂ) * ((x + 2 * Real.pi : ℝ) : ℂ) =
    I * ((k : ℝ) : ℂ) * (x : ℂ) + (k : ℂ) * (2 * Real.pi * I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ## Section 1: AddCircle Fourier Modes and $L^2_{\mathrm{per}}(0, 2\pi)$ Inner Product -/

/-- The real-line Fourier mode $e^{inx}$ coincides with `fourier n` on
`AddCircle (2 * Real.pi)`. -/
theorem fourierMode_int_eq_addCircle_fourier (n : ℤ) (x : ℝ) :
    fourierMode (n : ℝ) x = fourier n (x : AddCircle (2 * Real.pi)) := by
  rw [fourierMode_def, fourier_coe_apply]
  congr 1; have hpi := two_pi_complex_ne_zero; push_cast; field_simp

/-- The $2\pi$-periodic Fourier coefficient `fourierCoeff2Pi f k` equals Mathlib's
`fourierCoeffOn` on `(0, 2 * Real.pi)`. -/
theorem fourierCoeff2Pi_eq_fourierCoeffOn (f : ℝ → ℂ) (k : ℤ) :
    fourierCoeff2Pi f k = fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) f k := by
  rw [fourierCoeff2Pi_def, fourierCoeffOn_eq_integral]
  simp only [sub_zero, smul_eq_mul, real_smul, ofReal_div, ofReal_one, ofReal_mul, ofReal_ofNat]
  congr 1; refine intervalIntegral.integral_congr fun x _ => ?_
  rw [fourier_coe_apply, mul_comm]; have hpi := two_pi_complex_ne_zero
  congr 2; push_cast; field_simp; ring

/-- Orthonormality of integer Fourier modes under `fourierCoeff2Pi`. -/
@[simp] theorem fourierCoeff2Pi_fourierMode (j k : ℤ) :
    fourierCoeff2Pi (fun x => fourierMode (j : ℝ) x) k = if j = k then 1 else 0 := by
  have hT : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have h := congrArg (fun φ : ℤ → ℂ => φ k) (fourierCoeff_fourier (T := 2 * Real.pi) j)
  rw [fourierCoeff_eq_intervalIntegral _ k 0, zero_add] at h
  have hcoe : fourierCoeff2Pi (fun x => fourierMode (j : ℝ) x) k = (1 / (2 * Real.pi)) •
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        fourier (-k) (x : AddCircle (2 * Real.pi)) • fourier j (x : AddCircle (2 * Real.pi)) := by
    rw [fourierCoeff2Pi_def]
    simp only [smul_eq_mul, real_smul, ofReal_div, ofReal_one, ofReal_mul, ofReal_ofNat]
    congr 1; refine intervalIntegral.integral_congr fun x _ => ?_
    rw [fourier_coe_apply, fourier_coe_apply, mul_comm]; have hpi := two_pi_complex_ne_zero
    congr 1 <;> [skip; rw [fourierMode_def]] <;> congr 1 <;> push_cast <;> field_simp
  rw [hcoe, h, Pi.single_apply]; simp only [eq_comm]

/-- The $L^2_{\mathrm{per}}(0, 2\pi)$ sesquilinear inner product
$\langle f, g \rangle = \int_0^{2\pi} \overline{f(x)}\, g(x)\, dx$ (conjugate-linear in the
first argument). -/
noncomputable def l2Inner2Pi (f g : ℝ → ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi), starRingEnd ℂ (f x) * g x

theorem l2Inner2Pi_def (f g : ℝ → ℂ) :
    l2Inner2Pi f g = ∫ x in (0 : ℝ)..(2 * Real.pi), starRingEnd ℂ (f x) * g x := by rfl

/-- Pairing a Fourier mode $e^{ikx}$ on the left in `l2Inner2Pi` extracts $2\pi \widehat{f}_k$. -/
theorem l2Inner2Pi_fourierMode_left (k : ℤ) (f : ℝ → ℂ) :
    l2Inner2Pi (fun x => fourierMode (k : ℝ) x) f = (2 * Real.pi : ℂ) * fourierCoeff2Pi f k := by
  rw [l2Inner2Pi_def, fourierCoeff2Pi_def, ← mul_assoc,
    mul_one_div_cancel two_pi_complex_ne_zero, one_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [fourierMode_def, ← Complex.exp_conj, mul_comm]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; congr 2

/-- Orthogonality of Fourier modes in $L^2_{\mathrm{per}}(0, 2\pi)$:
$\langle e^{ikx}, e^{ijx} \rangle = 2\pi \delta_{jk}$. -/
@[simp] theorem l2Inner2Pi_fourierMode (j k : ℤ) :
    l2Inner2Pi (fun x => fourierMode (k : ℝ) x) (fun x => fourierMode (j : ℝ) x) =
      if j = k then (2 * Real.pi : ℂ) else 0 := by
  rw [l2Inner2Pi_fourierMode_left, fourierCoeff2Pi_fourierMode]; split_ifs <;> simp

private theorem l2Inner2Pi_add_right (f g h : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) : l2Inner2Pi f (fun x => g x + h x) = l2Inner2Pi f g + l2Inner2Pi f h := by
  have hfc := Complex.conjCLE.continuous.comp hf
  simpa only [l2Inner2Pi_def, mul_add, Pi.add_apply, Pi.mul_apply, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] using intervalIntegral.integral_add
      ((hfc.mul hg).intervalIntegrable 0 _) ((hfc.mul hh).intervalIntegrable 0 _)

private theorem l2Inner2Pi_smul_right (c : ℂ) (f g : ℝ → ℂ) :
    l2Inner2Pi f (fun x => c * g x) = c * l2Inner2Pi f g := by
  simp only [l2Inner2Pi_def, mul_left_comm, intervalIntegral.integral_const_mul]

private theorem l2Inner2Pi_add_left (f g h : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) : l2Inner2Pi (fun x => f x + g x) h = l2Inner2Pi f h + l2Inner2Pi g h := by
  have hfc := Complex.conjCLE.continuous.comp hf; have hgc := Complex.conjCLE.continuous.comp hg
  simpa only [l2Inner2Pi_def, map_add, add_mul, Pi.add_apply, Pi.mul_apply, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] using intervalIntegral.integral_add
      ((hfc.mul hh).intervalIntegrable 0 _) ((hgc.mul hh).intervalIntegrable 0 _)

private theorem l2Inner2Pi_smul_left (c : ℂ) (f g : ℝ → ℂ) :
    l2Inner2Pi (fun x => c * f x) g = starRingEnd ℂ c * l2Inner2Pi f g := by
  simp only [l2Inner2Pi_def, map_mul, mul_assoc, intervalIntegral.integral_const_mul]

/-- For any continuous, even, $2\pi$-periodic real function $u$, twice its first complex Fourier
coefficient $2\widehat{u}_1$ equals the real small-amplitude parameter
$\varepsilon = \frac{1}{\pi}\int_0^{2\pi} u(x)\cos(x)\,dx$ (2.5). -/
theorem two_mul_fourierCoeff2Pi_eq_smallAmplitudeParam_of_periodic_even
    {u : ℝ → ℝ} (hu_cont : Continuous u)
    (hu_per : Function.Periodic u (2 * Real.pi)) (hu_even : Function.Even u) :
    2 * fourierCoeff2Pi (fun x => (u x : ℂ)) 1 = (smallAmplitudeParam u : ℂ) := by
  have h_exp : ∀ x : ℝ, (u x : ℂ) * Complex.exp (-I * ((1 : ℤ) : ℂ) * (x : ℂ)) =
      ((u x * Real.cos x : ℝ) : ℂ) - I * ((u x * Real.sin x : ℝ) : ℂ) := fun x => by
    rw [show -I * ((1 : ℤ) : ℂ) * (x : ℂ) = ((-x : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hsin_zero : ∫ x in (0 : ℝ)..(2 * Real.pi), u x * Real.sin x = 0 := by
    let g : ℝ → ℝ := fun x => u x * Real.sin x
    have hg_per : Function.Periodic g (2 * Real.pi) := fun x => by
      dsimp [g]; rw [hu_per x, Real.sin_periodic x]
    have hshift := hg_per.intervalIntegral_add_eq 0 (-Real.pi)
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
    have hneg : ∫ x in (-Real.pi)..Real.pi, g x = -∫ x in (-Real.pi)..Real.pi, g x := by
      calc ∫ x in (-Real.pi)..Real.pi, g x = ∫ x in (-Real.pi)..Real.pi, -g (-x) :=
            intervalIntegral.integral_congr fun x _ => by simp [g, hu_even x, Real.sin_neg]
        _ = -∫ x in (-Real.pi)..Real.pi, g x := by
            rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg]; simp
    linarith
  have hc1 : Continuous fun x : ℝ => ((u x * Real.cos x : ℝ) : ℂ) := by fun_prop
  have hc2 : Continuous fun x : ℝ => I * ((u x * Real.sin x : ℝ) : ℂ) := by fun_prop
  rw [fourierCoeff2Pi_def, smallAmplitudeParam_def]; simp_rw [h_exp]
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable 0 _) (hc2.intervalIntegrable 0 _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, hsin_zero]
  simp only [ofReal_zero, mul_zero, sub_zero, ofReal_mul, ofReal_div, ofReal_one]; ring

/-- Equivalently, the literal $e^{ix}$ integral form of (2.5),
$\frac{1}{\pi}\int_0^{2\pi} u(x) e^{ix}\,dx$, coincides with both `smallAmplitudeParam u` and
$2\widehat{u}_1$ for any continuous, even, $2\pi$-periodic real function $u$. -/
theorem integral_mul_exp_I_eq_smallAmplitudeParam_of_periodic_even
    {u : ℝ → ℝ} (hu_cont : Continuous u)
    (hu_per : Function.Periodic u (2 * Real.pi)) (hu_even : Function.Even u) :
    (1 / (Real.pi : ℂ)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (u x : ℂ) * Complex.exp (I * (x : ℂ)) =
      (smallAmplitudeParam u : ℂ) := by
  have h := congrArg (starRingEnd ℂ)
    (two_mul_fourierCoeff2Pi_eq_smallAmplitudeParam_of_periodic_even hu_cont hu_per hu_even)
  rw [fourierCoeff2Pi_def, Complex.conj_ofReal] at h
  have hci := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
    (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
    ((by fun_prop : Continuous fun x : ℝ =>
      (u x : ℂ) * Complex.exp (-I * ((1 : ℤ) : ℂ) * (x : ℂ))).intervalIntegrable 0 _)
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hci
  rw [← h, map_mul, map_mul, map_ofNat, map_div₀, map_one, map_mul, map_ofNat, Complex.conj_ofReal,
    ← hci]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hint :
      (∫ x in (0 : ℝ)..(2 * Real.pi),
        (starRingEnd ℂ) ((u x : ℂ) * Complex.exp (-I * ((1 : ℤ) : ℂ) * (x : ℂ)))) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), (u x : ℂ) * Complex.exp (I * (x : ℂ)) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Int.cast_one,
      neg_neg, mul_one]
  rw [hint]
  field_simp [hpi]

/-- The leading-order Stokes wave profile $u_1(x) = \cos(x)$ satisfies the small-amplitude
normalization $\varepsilon(u_1) = 1$ (line 155). -/
theorem smallAmplitudeParam_stokesU1 : smallAmplitudeParam stokesU1 = 1 := by
  have h2 := two_mul_fourierCoeff2Pi_eq_smallAmplitudeParam_of_periodic_even
    ((funext stokesU1_def).symm ▸ Real.continuous_cos) stokesU1_periodic stokesU1_even
  have hmode : (fun x : ℝ => (stokesU1 x : ℂ)) = fun x : ℝ =>
      (1 / 2 : ℂ) * fourierMode ((1 : ℤ) : ℝ) x +
        (1 / 2 : ℂ) * fourierMode ((-1 : ℤ) : ℝ) x := by
    ext x; rw [stokesU1_def, fourierMode_def, fourierMode_def,
      show I * (((1 : ℤ) : ℝ) : ℂ) * (x : ℂ) = (x : ℂ) * I by norm_num; ring,
      show I * (((-1 : ℤ) : ℝ) : ℂ) * (x : ℂ) = ((-x : ℝ) : ℂ) * I by norm_num; ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    simp_rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hl2 := l2Inner2Pi_fourierMode_left 1 (fun x => (stokesU1 x : ℂ))
  have hfc1 := (contDiff_fourierMode ((1 : ℤ) : ℝ) 0).continuous
  rw [hmode, l2Inner2Pi_add_right _ (fun x => (1 / 2 : ℂ) * fourierMode ((1 : ℤ) : ℝ) x)
      (fun x => (1 / 2 : ℂ) * fourierMode ((-1 : ℤ) : ℝ) x) hfc1 (continuous_const.mul hfc1)
      (continuous_const.mul (contDiff_fourierMode ((-1 : ℤ) : ℝ) 0).continuous),
    l2Inner2Pi_smul_right, l2Inner2Pi_smul_right, l2Inner2Pi_fourierMode,
    l2Inner2Pi_fourierMode] at hl2
  have hfc : fourierCoeff2Pi (fun x => (stokesU1 x : ℂ)) 1 = 1 / 2 := by
    apply mul_left_cancel₀ two_pi_complex_ne_zero; rw [hmode, ← hl2]; norm_num; ring
  rw [hfc] at h2; exact Complex.ofReal_injective (by rw [← h2]; norm_num)

/-! ## Section 2: PDE Solutions, Hamiltonian First Variation, and Scaling Reduction -/

/-- Any constant space-time field solves the Kawahara equation (1.1). -/
theorem isKawaharaSolution_const (α β σ c₀ : ℝ) : IsKawaharaSolution α β σ (fun _ _ => c₀) := by
  rw [isKawaharaSolution_iff]
  refine ⟨fun _ => contDiff_const, fun _ _ => differentiableAt_const c₀, fun t x => ?_⟩
  rw [deriv_const, kawaharaSpatialRHS_def]; simp [iteratedDeriv_const]

/-- Any $C^6$ steady traveling-wave profile $U$ satisfying
$c U + \alpha U_{xx} + \beta U_{4x} + \sigma U^2 = C$ produces a traveling-wave solution
$u(t, x) = U(x - c t)$ of the Kawahara equation (1.1) (equations (2.1)–(2.3)). -/
theorem isKawaharaSolution_travelingWave_of_steady {c α β σ C : ℝ} {U : ℝ → ℝ}
    (hU : ContDiff ℝ 6 U) (hsteady : ∀ y : ℝ, steadyKawaharaLHS c α β σ U y = C) :
    IsKawaharaSolution α β σ (fun t x => U (x - c * t)) := by
  have hU1 : Differentiable ℝ U := hU.differentiable (by decide)
  have hg : ∀ t x : ℝ, HasDerivAt (fun s : ℝ => x - c * s) (-c) t := fun t x => by
    simpa using (hasDerivAt_const t x).fun_sub ((hasDerivAt_id t).const_mul c)
  have hspatial : ∀ y : ℝ, kawaharaSpatialRHS α β σ U y = -c * deriv U y := fun y => by
    have hsum : HasDerivAt (steadyKawaharaLHS c α β σ U) (c * deriv U y +
        α * iteratedDeriv 3 U y + β * iteratedDeriv 5 U y + σ * deriv (fun z => U z ^ 2) y) y := by
      rw [show steadyKawaharaLHS c α β σ U = fun z => c * U z + α * iteratedDeriv 2 U z +
        β * iteratedDeriv 4 U z + σ * U z ^ 2 from funext (steadyKawaharaLHS_def c α β σ U)]
      exact (((hU1 y).hasDerivAt.const_mul c).fun_add
        ((hasDerivAt_iteratedDeriv 2 hU (by decide) y).const_mul α)).fun_add
        ((hasDerivAt_iteratedDeriv 4 hU (by decide) y).const_mul β) |>.fun_add
        (((hU1 y).pow 2).hasDerivAt.const_mul σ)
    have hderiv0 : deriv (steadyKawaharaLHS c α β σ U) y = 0 := by
      rw [show steadyKawaharaLHS c α β σ U = fun _ => C from funext hsteady, deriv_const]
    rw [hsum.deriv] at hderiv0; rw [kawaharaSpatialRHS_def]; linarith
  rw [isKawaharaSolution_iff]
  refine ⟨fun t => (hU.of_le (by decide)).comp (contDiff_id.sub contDiff_const),
    fun t x => ((hU1 (x - c * t)).hasDerivAt.comp t (hg t x)).differentiableAt, fun t x => ?_⟩
  have hcomp : HasDerivAt (fun s : ℝ => U (x - c * s)) (deriv U (x - c * t) * (-c)) t :=
    (hU1 (x - c * t)).hasDerivAt.comp t (hg t x)
  rw [show deriv (fun s : ℝ => U (x - c * s)) t =
    -c * deriv U (x - c * t) by rw [hcomp.deriv]; ring,
    ← hspatial (x - c * t), kawaharaSpatialRHS_def, kawaharaSpatialRHS_def,
    iteratedDeriv_comp_sub_const 3 U (c * t) x, iteratedDeriv_comp_sub_const 5 U (c * t) x,
    show (fun y => U (y - c * t) ^ 2) = fun y => (fun z => U z ^ 2) (y - c * t) from rfl,
    deriv_comp_sub_const (fun z => U z ^ 2) (c * t) x]

private theorem periodic_ibp {f g : ℝ → ℝ} {L : ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_per : Function.Periodic f L) (hg_per : Function.Periodic g L) :
    ∫ x in (0 : ℝ)..L, deriv f x * deriv g x = -∫ x in (0 : ℝ)..L, iteratedDeriv 2 f x * g x := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => by simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv 1 hf (by decide) x)
    (fun x _ => (hg.differentiable (by decide) x).hasDerivAt)
    ((hf.continuous_iteratedDeriv 2 (by decide)).intervalIntegrable 0 L)
    ((continuous_deriv_of_contDiff hg (by decide)).intervalIntegrable 0 L)
  rw [show deriv f L = deriv f 0 by simpa using periodic_iteratedDeriv hf_per 1 0,
    show g L = g 0 by simpa using hg_per 0, sub_self, zero_sub] at h; exact h

/-- First variation (Euler-Lagrange derivative) of the Kawahara Hamiltonian functional (1.4)
on $L$-periodic profiles:
$\left.\frac{d}{d\delta}\right|_{\delta=0} \mathcal{H}(u + \delta\eta) =
\int_0^L \left(\alpha u_{xx} + \beta u_{4x} + \sigma u^2\right)\eta\,dx$. -/
theorem kawaharaHamiltonian_firstVariation (α β σ L : ℝ) {u η : ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) (hη : ContDiff ℝ 2 η)
    (hu_per : Function.Periodic u L) (hη_per : Function.Periodic η L) :
    HasDerivAt (fun δ : ℝ => kawaharaHamiltonian α β σ L (fun x => u x + δ * η x))
      (∫ x in (0 : ℝ)..L,
        (α * iteratedDeriv 2 u x + β * iteratedDeriv 4 u x + σ * (u x) ^ 2) * η x) 0 := by
  have hu0 := hu.continuous; have hη0 := hη.continuous
  have hu1 := hu.differentiable (by decide); have hη1 := hη.differentiable (by decide)
  have hu1c := continuous_deriv_of_contDiff hu (by decide)
  have hη1c := continuous_deriv_of_contDiff hη (by decide)
  have hu2c := hu.continuous_iteratedDeriv 2 (by decide)
  have hu4c := hu.continuous_iteratedDeriv 4 (by decide)
  have hη2c := hη.continuous_iteratedDeriv 2 (by decide)
  let A := fun x => -(α / 2) * deriv u x ^ 2 + (β / 2) * iteratedDeriv 2 u x ^ 2 + σ / 3 * u x ^ 3
  let B := fun x => -α * deriv u x * deriv η x +
    β * iteratedDeriv 2 u x * iteratedDeriv 2 η x + σ * u x ^ 2 * η x
  let C := fun x => -(α / 2) * deriv η x ^ 2 + (β / 2) * iteratedDeriv 2 η x ^ 2 + σ * u x * η x ^ 2
  let D := fun x => σ / 3 * η x ^ 3
  have hpoly : ∀ δ : ℝ, kawaharaHamiltonian α β σ L (fun x => u x + δ * η x) =
      (∫ x in (0 : ℝ)..L, A x) + δ * (∫ x in (0 : ℝ)..L, B x) +
        δ ^ 2 * (∫ x in (0 : ℝ)..L, C x) + δ ^ 3 * (∫ x in (0 : ℝ)..L, D x) := fun δ => by
    rw [kawaharaHamiltonian_def, show (fun x => kawaharaHamiltonianDensity α β σ
        (fun y => u y + δ * η y) x) = fun x => (A x + δ * B x + δ ^ 2 * C x) + δ ^ 3 * D x from
          funext fun x => by
            have hd1 : deriv (fun y => u y + δ * η y) x = deriv u x + δ * deriv η x :=
              ((hu1 x).hasDerivAt.add ((hη1 x).hasDerivAt.const_mul δ)).deriv
            have hd2 : iteratedDeriv 2 (fun y => u y + δ * η y) x =
                iteratedDeriv 2 u x + δ * iteratedDeriv 2 η x := by
              rw [iteratedDeriv_add_fun (hu.of_le (by decide)) (contDiff_const.mul hη)
                (by decide) x, iteratedDeriv_const_mul_field]
            rw [kawaharaHamiltonianDensity_def, hd1, hd2]; simp only [A, B, C, D]; ring,
      intervalIntegral_add_fun 0 L, intervalIntegral_add3 0 L, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hibp1 := periodic_ibp (hu.of_le (by decide)) (hη.of_le (by decide)) hu_per hη_per
  have hibp2 : ∫ x in (0 : ℝ)..L, iteratedDeriv 2 u x * iteratedDeriv 2 η x =
      ∫ x in (0 : ℝ)..L, iteratedDeriv 4 u x * η x := by
    have ha := periodic_ibp ((contDiff_iteratedDeriv_nat 1 3 hu (by decide)).of_le (by decide))
      (contDiff_iteratedDeriv_nat 1 1 hη (by decide)) (periodic_iteratedDeriv hu_per 1)
      (periodic_iteratedDeriv hη_per 1)
    have hb := periodic_ibp (contDiff_iteratedDeriv_nat 2 2 hu (by decide)) (hη.of_le (by decide))
      (periodic_iteratedDeriv hu_per 2) hη_per
    rw [← iteratedDeriv_succ (n := 1), ← iteratedDeriv_succ (n := 1),
      iteratedDeriv_iteratedDeriv 2 1 u, iteratedDeriv_one] at ha
    rw [← iteratedDeriv_succ (n := 2), iteratedDeriv_iteratedDeriv 2 2 u] at hb
    norm_num only at ha hb; linarith
  have hB_eq : ∫ x in (0 : ℝ)..L, B x = ∫ x in (0 : ℝ)..L,
      (α * iteratedDeriv 2 u x + β * iteratedDeriv 4 u x + σ * (u x) ^ 2) * η x := by
    rw [show B = fun x => -α * (deriv u x * deriv η x) +
        β * (iteratedDeriv 2 u x * iteratedDeriv 2 η x) + σ * u x ^ 2 * η x from
        funext fun _ => by ring,
      intervalIntegral_add3 0 L, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hibp1, hibp2,
      show (fun x => (α * iteratedDeriv 2 u x + β * iteratedDeriv 4 u x + σ * u x ^ 2) * η x) =
        fun x => α * (iteratedDeriv 2 u x * η x) + β * (iteratedDeriv 4 u x * η x) +
          σ * u x ^ 2 * η x from funext fun _ => by ring,
      intervalIntegral_add3 0 L, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]; ring
  refine (HasDerivAt.congr_of_eventuallyEq (f' := ∫ x in (0 : ℝ)..L, B x) ?_
    (Filter.Eventually.of_forall hpoly)).congr_deriv hB_eq
  convert (((hasDerivAt_const (0 : ℝ) (∫ x in (0 : ℝ)..L, A x)).fun_add
    ((hasDerivAt_id' (0 : ℝ)).mul_const (∫ x in (0 : ℝ)..L, B x))).fun_add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (∫ x in (0 : ℝ)..L, C x))).fun_add
    ((hasDerivAt_pow 3 (0 : ℝ)).mul_const (∫ x in (0 : ℝ)..L, D x)) using 1; norm_num

/-- Scaling reduction (2.3) → (2.4): rescaling $x \mapsto 2\pi x / L$ and
$u(x) = \frac{\alpha L}{2\pi} U(2\pi x / L)$ reduces `steadyKawaharaLHS c α β σ u x`
to a nonzero multiple of `normalizedSteadyKawahara c' β' σ' U (2\pi x / L)`. -/
theorem steadyKawaharaLHS_scaling_reduction {c α β σ L : ℝ} (hα : α ≠ 0) (hL : L ≠ 0)
    {U : ℝ → ℝ} (hU : ContDiff ℝ 4 U) (x : ℝ) :
    steadyKawaharaLHS c α β σ (fun y => (α * L / (2 * Real.pi)) * U (2 * Real.pi * y / L)) x =
      (2 * Real.pi * α ^ 2 / L) * normalizedSteadyKawahara (c * L ^ 2 / (4 * Real.pi ^ 2 * α))
        (4 * Real.pi ^ 2 * β / (α * L ^ 2)) (σ * L ^ 3 / (8 * Real.pi ^ 3))
        U (2 * Real.pi * x / L) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [steadyKawaharaLHS_def, normalizedSteadyKawahara_def,
    show (fun y : ℝ => (α * L / (2 * Real.pi)) * U (2 * Real.pi * y / L)) =
      fun y : ℝ => (α * L / (2 * Real.pi)) * (fun z : ℝ => U ((2 * Real.pi / L) * z)) y from
      funext fun y => by congr 2; ring,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul U hU (by decide : 2 ≤ 4) (2 * Real.pi / L) x,
    iteratedDeriv_comp_const_mul U hU (by decide : 4 ≤ 4) (2 * Real.pi / L) x,
    show (2 * Real.pi / L) * x = 2 * Real.pi * x / L by ring]
  field_simp [hα, hL, hpi]; ring

private theorem contDiff_cos_mul (k : ℝ) : ContDiff ℝ 4 (fun y : ℝ => Real.cos (k * y)) :=
  (Real.contDiff_cos.of_le le_top).comp (contDiff_const.mul contDiff_id)

private theorem stokesLeadingOp_linear (β a b : ℝ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g) (x : ℝ) :
    stokesLeadingOp β (fun y => a * f y + b * g y) x =
      a * stokesLeadingOp β f x + b * stokesLeadingOp β g x := by
  rw [stokesLeadingOp_def, stokesLeadingOp_def, stokesLeadingOp_def,
    iteratedDeriv_add_fun (contDiff_const.mul hf) (contDiff_const.mul hg) (by decide) x,
    iteratedDeriv_add_fun (contDiff_const.mul hf) (contDiff_const.mul hg) (by decide) x,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]; ring

/-- Second-order Poincaré-Lindstedt identity (2.6a)–(2.6b) / (2.13a):
$[c_0 + \partial_x^2 + \beta \partial_x^4] u_2(x) + \sigma u_1(x)^2 = 0$. -/
theorem stokesLeadingOp_stokesU2 {β : ℝ} (σ : ℝ) (hc0 : stokesC0 β ≠ 0)
    (hΩ2 : kawaharaOmega β 2 ≠ 0) (x : ℝ) :
    stokesLeadingOp β (stokesU2 β σ) x + σ * (stokesU1 x) ^ 2 = 0 := by
  rw [show stokesU2 β σ = fun y => stokesU2Mode0 β σ * Real.cos (0 * y) +
      (2 * stokesU2Mode2 β σ) * Real.cos (2 * y) from funext fun y => by
        rw [stokesU2_eq_modes]; simp,
    stokesLeadingOp_linear β _ _ (contDiff_cos_mul 0) (contDiff_cos_mul 2) x,
    stokesLeadingOp_cos_mul, stokesLeadingOp_cos_mul, zero_mul, Real.cos_zero]
  convert stokesU2_poincare_lindstedt_eq σ hc0 hΩ2 x using 1; ring

/-- Third-order Poincaré-Lindstedt identity (2.13a)–(2.13b):
$[c_0 + \partial_x^2 + \beta \partial_x^4] u_3(x) + c_2 u_1(x) + 2\sigma u_1(x) u_2(x) = 0$. -/
theorem stokesLeadingOp_stokesU3 {β : ℝ} (σ : ℝ) (hc0 : stokesC0 β ≠ 0)
    (hΩ2 : kawaharaOmega β 2 ≠ 0) (hΩ3 : kawaharaOmega β 3 ≠ 0) (x : ℝ) :
    stokesLeadingOp β (stokesU3 β σ) x + stokesC2 β σ * stokesU1 x +
      2 * σ * stokesU1 x * stokesU2 β σ x = 0 := by
  rw [show stokesU3 β σ = fun y => (2 * stokesU3Mode3 β σ) * Real.cos (3 * y) from
      funext (stokesU3_eq_mode3 β σ),
    stokesLeadingOp_def, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_two_cos_mul 3 x, iteratedDeriv_four_cos_mul 3 x]
  convert stokesU3_poincare_lindstedt_eq σ hc0 hΩ2 hΩ3 x using 1; ring

/-- Wilton-ripple resonance characterization (lines 167–175) directly in terms of
`stokesLeadingOp`: for $C_N \neq 0$ and integer $N > 1$,
$[c_0 + \partial_x^2 + \beta \partial_x^4](\cos x + C_N \cos(Nx)) = 0$ identically if and only if
$\beta = \frac{1}{1 + N^2}$. -/
theorem wiltonRipple_stokesLeadingOp_iff (β C_N : ℝ) (hC : C_N ≠ 0) {N : ℤ} (hN : 1 < N) :
    (∀ x : ℝ, stokesLeadingOp β (fun y => Real.cos y + C_N * Real.cos ((N : ℝ) * y)) x = 0) ↔
      β = 1 / (1 + (N : ℝ) ^ 2) := by
  have hop : ∀ x : ℝ, stokesLeadingOp β (fun y => Real.cos y + C_N * Real.cos ((N : ℝ) * y)) x =
        (1 - β - 1 ^ 2 + β * 1 ^ 4) * Real.cos x +
          C_N * (1 - β - (N : ℝ) ^ 2 + β * (N : ℝ) ^ 4) * Real.cos ((N : ℝ) * x) := fun x => by
    rw [show (fun y : ℝ => Real.cos y + C_N * Real.cos ((N : ℝ) * y)) = fun y =>
        1 * Real.cos (1 * y) + C_N * Real.cos ((N : ℝ) * y) from funext fun y => by simp,
      stokesLeadingOp_linear β 1 C_N (contDiff_cos_mul 1) (contDiff_cos_mul (N : ℝ)) x,
      stokesLeadingOp_cos_mul, stokesLeadingOp_cos_mul]; simp only [one_mul]; ring
  simp_rw [hop]; exact wiltonRipple_solves_leading_iff β C_N hC hN

/-- Exact $O(\varepsilon^4)$ residual of the truncated third-order Stokes wave expansion
$(u_S^{(3)}, c^{(2)})$ (2.13a)–(2.13b) in `normalizedSteadyKawahara` (2.4). -/
theorem normalizedSteadyKawahara_trunc3_residual {β : ℝ} (σ ε : ℝ)
    (hc0 : stokesC0 β ≠ 0) (hΩ2 : kawaharaOmega β 2 ≠ 0) (hΩ3 : kawaharaOmega β 3 ≠ 0)
    (x : ℝ) :
    normalizedSteadyKawahara (stokesVelocityTrunc2 β σ ε) β σ (stokesWaveTrunc3 β σ ε) x =
      ε ^ 4 * (stokesC2 β σ * stokesU2 β σ x +
        σ * ((stokesU2 β σ x) ^ 2 + 2 * stokesU1 x * stokesU3 β σ x) +
        ε * (stokesC2 β σ * stokesU3 β σ x + 2 * σ * stokesU2 β σ x * stokesU3 β σ x) +
        ε ^ 2 * (σ * (stokesU3 β σ x) ^ 2)) := by
  have hu1_cd : ContDiff ℝ 4 stokesU1 :=
    (funext stokesU1_def).symm ▸ (Real.contDiff_cos.of_le le_top)
  have hu2_cd : ContDiff ℝ 4 (stokesU2 β σ) := (funext (stokesU2_def β σ)).symm ▸
    contDiff_const.mul (contDiff_const.add (contDiff_const.mul (contDiff_cos_mul 2)))
  have hu3_cd : ContDiff ℝ 4 (stokesU3 β σ) :=
    (funext (stokesU3_def β σ)).symm ▸ contDiff_const.mul (contDiff_cos_mul 3)
  have hderiv_trunc : ∀ {k : ℕ}, k ≤ 4 → iteratedDeriv k (stokesWaveTrunc3 β σ ε) x =
      ε * iteratedDeriv k stokesU1 x + ε ^ 2 * iteratedDeriv k (stokesU2 β σ) x +
        ε ^ 3 * iteratedDeriv k (stokesU3 β σ) x := fun hk => by
    rw [show stokesWaveTrunc3 β σ ε = _ from funext (stokesWaveTrunc3_def β σ ε),
      iteratedDeriv_add_fun ((contDiff_const.mul hu1_cd).add (contDiff_const.mul hu2_cd))
        (contDiff_const.mul hu3_cd) hk x,
      iteratedDeriv_add_fun (contDiff_const.mul hu1_cd) (contDiff_const.mul hu2_cd) hk x,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
  have ho1 := stokesLeadingOp_stokesU1 β x; have ho2 := stokesLeadingOp_stokesU2 σ hc0 hΩ2 x
  have ho3 := stokesLeadingOp_stokesU3 σ hc0 hΩ2 hΩ3 x
  rw [stokesLeadingOp_def] at ho1 ho2 ho3
  rw [normalizedSteadyKawahara_def, stokesVelocityTrunc2_def, stokesWaveTrunc3_def,
    hderiv_trunc (by decide), hderiv_trunc (by decide)]
  linear_combination ε * ho1 + ε ^ 2 * ho2 + ε ^ 3 * ho3

/-! ## Section 3.1: Linearized Operator, Bloch-Floquet Operator, and Fredholm Necessity -/

/-- Complex conjugation symmetry of the linearized Kawahara operator (Remark 3.1, line 212):
$\mathcal{L}(u_S, c, \beta, \sigma) \overline{W} =
  \overline{\mathcal{L}(u_S, c, \beta, \sigma) W}$. -/
theorem conj_linearizedKawaharaOp (u_S : ℝ → ℝ) (c β σ : ℝ) (W : ℝ → ℂ) (x : ℝ) :
    linearizedKawaharaOp u_S c β σ (fun y => starRingEnd ℂ (W y)) x =
      starRingEnd ℂ (linearizedKawaharaOp u_S c β σ W x) := by
  rw [linearizedKawaharaOp_def, linearizedKawaharaOp_def,
    show deriv (fun y => starRingEnd ℂ (W y)) x = starRingEnd ℂ (deriv W x) by
      simpa using iteratedDeriv_conj 1 W x,
    iteratedDeriv_conj 3 W x, iteratedDeriv_conj 5 W x]
  simp only [map_add, map_mul, map_ofNat, Complex.conj_ofReal]

/-- Conjugate eigenrelation corollary (Remark 3.1): if $\mathcal{L} W = \lambda W$, then
$\mathcal{L} \overline{W} = \overline{\lambda}\, \overline{W}$. -/
theorem conj_linearizedKawaharaOp_eigen (u_S : ℝ → ℝ) (c β σ : ℝ) (W : ℝ → ℂ) (lam : ℂ) (x : ℝ)
    (heig : linearizedKawaharaOp u_S c β σ W x = lam * W x) :
    linearizedKawaharaOp u_S c β σ (fun y => starRingEnd ℂ (W y)) x =
      starRingEnd ℂ lam * starRingEnd ℂ (W x) := by
  rw [conj_linearizedKawaharaOp, heig, map_mul]

/-- The shifted differential operator $(i\mu + \partial_x)^k w(x)$ acting on
$w : \mathbb{R} \to \mathbb{C}$, defined recursively by $(i\mu + \partial_x)^0 w = w$ and
$(i\mu + \partial_x)^{k+1} w =
i\mu (i\mu + \partial_x)^k w + \partial_x (i\mu + \partial_x)^k w$. -/
@[expose] noncomputable def shiftedDeriv : ℕ → ℝ → (ℝ → ℂ) → ℝ → ℂ
  | 0, _, w, x => w x
  | k + 1, μ, w, x => I * (μ : ℂ) * shiftedDeriv k μ w x + deriv (shiftedDeriv k μ w) x

@[simp] theorem shiftedDeriv_zero (μ : ℝ) (w : ℝ → ℂ) (x : ℝ) : shiftedDeriv 0 μ w x = w x := rfl

@[simp] theorem shiftedDeriv_succ (k : ℕ) (μ : ℝ) (w : ℝ → ℂ) (x : ℝ) :
    shiftedDeriv (k + 1) μ w x =
      I * (μ : ℂ) * shiftedDeriv k μ w x + deriv (shiftedDeriv k μ w) x := rfl

private theorem shiftedDeriv_add (a b : ℕ) (μ : ℝ) (w : ℝ → ℂ) :
    shiftedDeriv (a + b) μ w = shiftedDeriv a μ (shiftedDeriv b μ w) := by
  induction a with | zero => simp; rfl | succ a ih =>
    ext x; rw [Nat.succ_add, shiftedDeriv_succ, ih, shiftedDeriv_succ]

private theorem contDiff_shiftedDeriv (k m : ℕ) (μ : ℝ) {w : ℝ → ℂ} {n : ℕ}
    (hw : ContDiff ℝ n w) (hkm : k + m = n) : ContDiff ℝ m (shiftedDeriv k μ w) := by
  induction k generalizing m n with
  | zero => subst hkm; simpa [show shiftedDeriv 0 μ w = w from funext fun _ => rfl] using hw
  | succ k ih =>
    have hsk : ContDiff ℝ (m + 1 : ℕ) (shiftedDeriv k μ w) := ih (m + 1) hw (by omega)
    have hd : ContDiff ℝ m (deriv (shiftedDeriv k μ w)) := by
      simpa [iteratedDeriv_one] using contDiff_iteratedDeriv_nat 1 m hsk (by omega)
    exact (contDiff_const.mul (hsk.of_le (by exact_mod_cast Nat.le_succ m))).add hd

private theorem periodic_shiftedDeriv (k : ℕ) (μ : ℝ) {w : ℝ → ℂ} {T : ℝ}
    (hw : Function.Periodic w T) : Function.Periodic (shiftedDeriv k μ w) T := by
  induction k with | zero => exact hw | succ k ih =>
    intro x; simp only [shiftedDeriv_succ, ih x]
    rw [show deriv (shiftedDeriv k μ w) (x + T) = deriv (shiftedDeriv k μ w) x from
      (deriv_comp_add_const (shiftedDeriv k μ w) T x).symm.trans (by rw [funext ih])]

/-- Product-rule conjugation identity for shifted derivatives:
$e^{i\mu x} (i\mu + \partial_x)^k w(x) = \partial_x^k \bigl(e^{i\mu x} w(x)\bigr)$ for any
$C^k$ function $w : \mathbb{R} \to \mathbb{C}$. -/
theorem fourierMode_mul_shiftedDeriv (k : ℕ) (μ : ℝ) {w : ℝ → ℂ} (hw : ContDiff ℝ k w)
    (x : ℝ) :
    fourierMode μ x * shiftedDeriv k μ w x =
      iteratedDeriv k (fun y => fourierMode μ y * w y) x := by
  induction k generalizing x with | zero => rfl | succ k ih =>
    have hsk_diff : DifferentiableAt ℝ (shiftedDeriv k μ w) x :=
      (contDiff_shiftedDeriv k 1 μ hw (by omega)).differentiable (by decide) x
    have hmul_deriv : HasDerivAt (fun y => fourierMode μ y * shiftedDeriv k μ w y)
        (fourierMode μ x * shiftedDeriv (k + 1) μ w x) x :=
      ((hasDerivAt_fourierMode μ x).fun_mul hsk_diff.hasDerivAt).congr_deriv
        (by rw [shiftedDeriv_succ]; ring)
    rw [iteratedDeriv_succ]
    conv_rhs => arg 1; ext y; rw [← ih (hw.of_le (by exact_mod_cast Nat.le_succ k)) y]
    rw [hmul_deriv.deriv]

/-- The Bloch-Floquet operator $\mathcal{L}^\mu(u_S, c, \beta, \sigma)$ (3.6), obtained from
`linearizedKawaharaOp` by replacing $\partial_x \mapsto i\mu + \partial_x$:
$\mathcal{L}^\mu w = c(i\mu + \partial_x)w + (i\mu + \partial_x)^3 w +
\beta(i\mu + \partial_x)^5 w + 2\sigma u_S (i\mu + \partial_x)w + 2\sigma u_S' w$. -/
noncomputable def blochFloquetOp (u_S : ℝ → ℝ) (c β σ μ : ℝ) (w : ℝ → ℂ) (x : ℝ) : ℂ :=
  (c : ℂ) * shiftedDeriv 1 μ w x + shiftedDeriv 3 μ w x + (β : ℂ) * shiftedDeriv 5 μ w x +
    (2 * σ * u_S x : ℂ) * shiftedDeriv 1 μ w x + (2 * σ * deriv u_S x : ℂ) * w x

theorem blochFloquetOp_def (u_S : ℝ → ℝ) (c β σ μ : ℝ) (w : ℝ → ℂ) (x : ℝ) :
    blochFloquetOp u_S c β σ μ w x =
      (c : ℂ) * shiftedDeriv 1 μ w x + shiftedDeriv 3 μ w x + (β : ℂ) * shiftedDeriv 5 μ w x +
        (2 * σ * u_S x : ℂ) * shiftedDeriv 1 μ w x + (2 * σ * deriv u_S x : ℂ) * w x := by rfl

/-- Bloch-Floquet conjugation identity (3.3)–(3.6): for any $C^5$ function
$w : \mathbb{R} \to \mathbb{C}$,
$\mathcal{L}^\mu w(x) = e^{-i\mu x} \mathcal{L}\bigl(e^{i\mu \cdot} w\bigr)(x)$. -/
theorem blochFloquetOp_eq_conjugate_linearized (u_S : ℝ → ℝ) (c β σ μ : ℝ)
    {w : ℝ → ℂ} (hw : ContDiff ℝ 5 w) (x : ℝ) :
    blochFloquetOp u_S c β σ μ w x =
      fourierMode (-μ) x *
        linearizedKawaharaOp u_S c β σ (fun y => fourierMode μ y * w y) x := by
  have hs1 := fourierMode_mul_shiftedDeriv 1 μ (hw.of_le (by decide)) x
  have hs3 := fourierMode_mul_shiftedDeriv 3 μ (hw.of_le (by decide)) x
  have hs5 := fourierMode_mul_shiftedDeriv 5 μ hw x
  rw [iteratedDeriv_one] at hs1
  have hlin : linearizedKawaharaOp u_S c β σ (fun y => fourierMode μ y * w y) x =
      fourierMode μ x * blochFloquetOp u_S c β σ μ w x := by
    rw [linearizedKawaharaOp_def, blochFloquetOp_def, ← hs1, ← hs3, ← hs5]; ring
  rw [hlin, ← mul_assoc, show fourierMode (-μ) x * fourierMode μ x = 1 by
      rw [fourierMode_def, fourierMode_def, ← Complex.exp_add,
        show I * ((-μ : ℝ) : ℂ) * (x : ℂ) + I * (μ : ℂ) * (x : ℂ) = 0 by push_cast; ring,
        Complex.exp_zero], one_mul]

/-- The unperturbed ($\varepsilon = 0$) Bloch-Floquet operator
$\mathcal{L}^\mu_0 = c_0(i\mu + \partial_x) + (i\mu + \partial_x)^3 + \beta(i\mu + \partial_x)^5$
(3.7). -/
noncomputable def blochFloquetUnperturbedOp (β μ : ℝ) (w : ℝ → ℂ) (x : ℝ) : ℂ :=
  (stokesC0 β : ℂ) * shiftedDeriv 1 μ w x + shiftedDeriv 3 μ w x +
    (β : ℂ) * shiftedDeriv 5 μ w x

theorem blochFloquetUnperturbedOp_def (β μ : ℝ) (w : ℝ → ℂ) (x : ℝ) :
    blochFloquetUnperturbedOp β μ w x =
      (stokesC0 β : ℂ) * shiftedDeriv 1 μ w x + shiftedDeriv 3 μ w x +
        (β : ℂ) * shiftedDeriv 5 μ w x := by rfl

/-- The unperturbed Bloch-Floquet operator $\mathcal{L}^\mu_0$ coincides with $\mathcal{L}^\mu$
evaluated at $u_S = 0$, $c = c_0(\beta)$, and $\sigma = 0$. -/
theorem blochFloquetUnperturbedOp_eq_blochFloquetOp (β μ : ℝ) (w : ℝ → ℂ) (x : ℝ) :
    blochFloquetUnperturbedOp β μ w x = blochFloquetOp (fun _ => 0) (stokesC0 β) β 0 μ w x := by
  simp [blochFloquetUnperturbedOp_def, blochFloquetOp_def]

private theorem shiftedDeriv_fourierMode (k : ℕ) (μ : ℝ) (n : ℤ) (x : ℝ) :
    shiftedDeriv k μ (fun y => fourierMode (n : ℝ) y) x =
      (I * ((μ + (n : ℝ) : ℝ) : ℂ)) ^ k * fourierMode (n : ℝ) x := by
  induction k generalizing x with | zero => simp | succ k ih =>
    rw [shiftedDeriv_succ, ih x]; conv_lhs => arg 2; arg 1; ext y; rw [ih y]
    rw [((hasDerivAt_fourierMode (n : ℝ) x).const_mul _).deriv]; push_cast; ring

/-- Action of the unperturbed Bloch-Floquet operator $\mathcal{L}^\mu_0$ on the Fourier mode
$e^{inx}$: $\mathcal{L}^\mu_0 e^{inx} = \lambda^\mu_{0,n} e^{inx}$ where
$\lambda^\mu_{0,n} = -i\Omega(\mu + n)$ (3.7)–(3.8). -/
theorem blochFloquetUnperturbedOp_fourierMode (β μ : ℝ) (n : ℤ) (x : ℝ) :
    blochFloquetUnperturbedOp β μ (fun y => fourierMode (n : ℝ) y) x =
      unperturbedEigenvalue β μ n * fourierMode (n : ℝ) x := by
  rw [blochFloquetUnperturbedOp_def, shiftedDeriv_fourierMode 1 μ n x,
    shiftedDeriv_fourierMode 3 μ n x, shiftedDeriv_fourierMode 5 μ n x,
    unperturbedEigenvalue_def, kawaharaOmega_def, stokesC0_def]
  push_cast
  rw [show (I * ((μ : ℂ) + (n : ℂ))) ^ 3 = I ^ 2 * I * ((μ : ℂ) + (n : ℂ)) ^ 3 by ring,
    show (I * ((μ : ℂ) + (n : ℂ))) ^ 5 = (I ^ 2) ^ 2 * I * ((μ : ℂ) + (n : ℂ)) ^ 5 by ring,
    I_sq]; ring

private theorem l2Inner2Pi_shiftedDeriv_one_skew (μ : ℝ) {u v : ℝ → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hu_per : Function.Periodic u (2 * Real.pi)) (hv_per : Function.Periodic v (2 * Real.pi)) :
    l2Inner2Pi u (shiftedDeriv 1 μ v) = -l2Inner2Pi (shiftedDeriv 1 μ u) v := by
  have hu_diff := hu.differentiable (by decide); have hv_diff := hv.differentiable (by decide)
  have hu_conj := Complex.conjCLE.continuous.comp hu.continuous
  have hu_deriv := Complex.conjCLE.continuous.comp (continuous_deriv_of_contDiff hu (by decide))
  have hv_deriv := continuous_deriv_of_contDiff hv (by decide)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
    HasDerivAt (fun y => starRingEnd ℂ (u y) * v y)
      (starRingEnd ℂ (u x) * deriv v x + starRingEnd ℂ (deriv u x) * v x) x := fun x _ =>
    ((Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x (hu_diff x).hasDerivAt).fun_mul
      (hv_diff x).hasDerivAt).congr_deriv (by simp; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable ((hu_conj.mul hv_deriv).add (hu_deriv.mul hv.continuous))
      0 (2 * Real.pi))
  rw [show starRingEnd ℂ (u (2 * Real.pi)) = starRingEnd ℂ (u 0) from
      congrArg (starRingEnd ℂ) (by simpa using hu_per 0),
    show v (2 * Real.pi) = v 0 by simpa using hv_per 0, sub_self] at hftc
  have hid : (fun x : ℝ => starRingEnd ℂ (u x) * shiftedDeriv 1 μ v x +
      starRingEnd ℂ (shiftedDeriv 1 μ u x) * v x) = fun x : ℝ =>
        starRingEnd ℂ (u x) * deriv v x + starRingEnd ℂ (deriv u x) * v x := by
    ext x; simp only [shiftedDeriv, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  have hadd := intervalIntegral_add_fun 0 (2 * Real.pi)
    (f := fun x => starRingEnd ℂ (u x) * shiftedDeriv 1 μ v x)
    (g := fun x => starRingEnd ℂ (shiftedDeriv 1 μ u x) * v x)
    (hu_conj.mul (contDiff_shiftedDeriv 1 0 μ hv (by decide)).continuous)
    ((Complex.conjCLE.continuous.comp
      (contDiff_shiftedDeriv 1 0 μ hu (by decide)).continuous).mul hv.continuous)
  exact eq_neg_of_add_eq_zero_left (by rw [l2Inner2Pi_def, l2Inner2Pi_def, ← hadd, hid, hftc])

private theorem l2Inner2Pi_shiftedDeriv_odd_skew (m : ℕ) (μ : ℝ) {u v : ℝ → ℂ}
    (hu : ContDiff ℝ (2 * m + 1 : ℕ) u) (hv : ContDiff ℝ (2 * m + 1 : ℕ) v)
    (hu_per : Function.Periodic u (2 * Real.pi)) (hv_per : Function.Periodic v (2 * Real.pi)) :
    l2Inner2Pi u (shiftedDeriv (2 * m + 1) μ v) = -l2Inner2Pi (shiftedDeriv (2 * m + 1) μ u) v := by
  induction m generalizing u v with
  | zero => exact l2Inner2Pi_shiftedDeriv_one_skew μ hu hv hu_per hv_per
  | succ m ih =>
    have h1 := ih (hu.of_le (by exact_mod_cast (by omega : 2 * m + 1 ≤ 2 * (m + 1) + 1)))
      (contDiff_shiftedDeriv 2 (2 * m +
        1) μ hv (by omega)) hu_per (periodic_shiftedDeriv 2 μ hv_per)
    have h2 := l2Inner2Pi_shiftedDeriv_one_skew μ
      ((contDiff_shiftedDeriv (2 * m + 1) 2 μ hu (by omega)).of_le (by decide))
      ((contDiff_shiftedDeriv 1 (2 * m + 2) μ hv (by omega)).of_le
        (by exact_mod_cast (by omega : 1 ≤ 2 * m + 2)))
      (periodic_shiftedDeriv (2 * m + 1) μ hu_per) (periodic_shiftedDeriv 1 μ hv_per)
    have h3 := l2Inner2Pi_shiftedDeriv_one_skew μ
      (contDiff_shiftedDeriv (2 * m + 2) 1 μ hu (by omega))
      (hv.of_le (by exact_mod_cast (by omega : 1 ≤ 2 * (m + 1) + 1)))
      (periodic_shiftedDeriv (2 * m + 2) μ hu_per) hv_per
    rw [← shiftedDeriv_add 1 (2 * m + 1) μ u, show 1 + (2 * m + 1) = 2 * m + 2 by omega] at h2
    rw [← shiftedDeriv_add 1 (2 * m + 2) μ u,
      show 1 + (2 * m + 2) = (2 * m + 1) + 2 by omega] at h3
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, shiftedDeriv_add (2 * m + 1) 2 μ v, h1,
      show shiftedDeriv 2 μ v = shiftedDeriv 1 μ (shiftedDeriv 1 μ v) from rfl, h2, h3]; ring

/-- Skew-Hermitianness of the shifted unperturbed Bloch-Floquet operator
$\mathcal{L}^\mu_0 - \lambda_0$ on $C^5_{\mathrm{per}}(0, 2\pi)$ whenever
$\mathrm{Re}(\lambda_0) = 0$ (line 299):
$\langle f, (\mathcal{L}^\mu_0 - \lambda_0) g \rangle =
-\langle (\mathcal{L}^\mu_0 - \lambda_0) f, g \rangle$. -/
theorem blochFloquetUnperturbedOp_skewHermitian (β μ : ℝ) {f g : ℝ → ℂ}
    (hf : ContDiff ℝ 5 f) (hg : ContDiff ℝ 5 g)
    (hf_per : Function.Periodic f (2 * Real.pi)) (hg_per : Function.Periodic g (2 * Real.pi))
    {lam₀ : ℂ} (hlam : lam₀.re = 0) :
    l2Inner2Pi f (fun x => blochFloquetUnperturbedOp β μ g x - lam₀ * g x) =
      -l2Inner2Pi (fun x => blochFloquetUnperturbedOp β μ f x - lam₀ * f x) g := by
  have hs1f := (contDiff_shiftedDeriv 1 4 μ hf (by decide)).continuous
  have hs3f := (contDiff_shiftedDeriv 3 2 μ hf (by decide)).continuous
  have hs5f := (contDiff_shiftedDeriv 5 0 μ hf (by decide)).continuous
  have hs1g := (contDiff_shiftedDeriv 1 4 μ hg (by decide)).continuous
  have hs3g := (contDiff_shiftedDeriv 3 2 μ hg (by decide)).continuous
  have hs5g := (contDiff_shiftedDeriv 5 0 μ hg (by decide)).continuous
  have hLf : Continuous (blochFloquetUnperturbedOp β μ f) :=
    (funext (blochFloquetUnperturbedOp_def β μ f)).symm ▸ (by fun_prop)
  have hLg : Continuous (blochFloquetUnperturbedOp β μ g) :=
    (funext (blochFloquetUnperturbedOp_def β μ g)).symm ▸ (by fun_prop)
  have hodd : ∀ m, 2 * m + 1 ≤ 5 →
      l2Inner2Pi f (shiftedDeriv (2 * m + 1) μ g) = -l2Inner2Pi (shiftedDeriv (2 * m + 1) μ f) g :=
    fun m hm => l2Inner2Pi_shiftedDeriv_odd_skew m μ
      (hf.of_le (by exact_mod_cast hm)) (hg.of_le (by exact_mod_cast hm)) hf_per hg_per
  have hlop : l2Inner2Pi f (blochFloquetUnperturbedOp β μ g) =
      -l2Inner2Pi (blochFloquetUnperturbedOp β μ f) g := by
    rw [show blochFloquetUnperturbedOp β μ g = _ from funext (blochFloquetUnperturbedOp_def β μ g),
      l2Inner2Pi_add_right f _ _ hf.continuous (by fun_prop) (by fun_prop),
      l2Inner2Pi_add_right f _ _ hf.continuous (by fun_prop) hs3g,
      l2Inner2Pi_smul_right, l2Inner2Pi_smul_right,
      show blochFloquetUnperturbedOp β μ f = _ from funext (blochFloquetUnperturbedOp_def β μ f),
      l2Inner2Pi_add_left _ _ g (by fun_prop) (by fun_prop) hg.continuous,
      l2Inner2Pi_add_left _ _ g (by fun_prop) hs3f hg.continuous,
      l2Inner2Pi_smul_left, l2Inner2Pi_smul_left, hodd 0 (by decide), hodd 1 (by decide),
      hodd 2 (by decide)]
    simp only [Complex.conj_ofReal]; ring
  have hconj_lam : starRingEnd ℂ lam₀ = -lam₀ := by apply Complex.ext <;> simp [hlam]
  rw [show (fun x => blochFloquetUnperturbedOp β μ g x - lam₀ * g x) =
      fun x => blochFloquetUnperturbedOp β μ g x + (-lam₀) * g x from funext fun _ => by ring,
    l2Inner2Pi_add_right f _ _ hf.continuous hLg (by fun_prop), l2Inner2Pi_smul_right,
    show (fun x => blochFloquetUnperturbedOp β μ f x - lam₀ * f x) =
      fun x => blochFloquetUnperturbedOp β μ f x + (-lam₀) * f x from funext fun _ => by ring,
    l2Inner2Pi_add_left _ _ g hLf (by fun_prop) hg.continuous, l2Inner2Pi_smul_left,
    map_neg, hconj_lam, hlop]; ring

/-- Fredholm solvability necessity for $(\mathcal{L}^{\mu_0}_0 - \lambda_0) w_1 = \mathrm{rhs}$
at a spectral collision $\Omega(\mu_0 + m) = \Omega(\mu_0 + n)$ (lines 299–310): if
$w_1 \in C^5_{\mathrm{per}}(0, 2\pi)$ solves
$(\mathcal{L}^{\mu_0}_0 - \lambda^{\mu_0}_{0,n}) w_1 = \mathrm{rhs}$, then $\mathrm{rhs}$ is
$L^2_{\mathrm{per}}(0, 2\pi)$-orthogonal to both kernel modes $e^{inx}$ and $e^{imx}$. -/
theorem fredholm_necessity_blochFloquetUnperturbedOp (β μ₀ : ℝ) (m n : ℤ)
    {w₁ rhs : ℝ → ℂ} (hw₁ : ContDiff ℝ 5 w₁) (hw₁_per : Function.Periodic w₁ (2 * Real.pi))
    (hΩ : kawaharaOmega β (μ₀ + (m : ℝ)) = kawaharaOmega β (μ₀ + (n : ℝ)))
    (heq : ∀ x : ℝ,
      blochFloquetUnperturbedOp β μ₀ w₁ x - unperturbedEigenvalue β μ₀ n * w₁ x = rhs x) :
    l2Inner2Pi (fun x => fourierMode (n : ℝ) x) rhs = 0 ∧
      l2Inner2Pi (fun x => fourierMode (m : ℝ) x) rhs = 0 := by
  have horth : ∀ k : ℤ, unperturbedEigenvalue β μ₀ k = unperturbedEigenvalue β μ₀ n →
      l2Inner2Pi (fun x => fourierMode (k : ℝ) x) rhs = 0 := fun k hk => by
    rw [show rhs = _ from funext fun x => (heq x).symm, blochFloquetUnperturbedOp_skewHermitian
        β μ₀ (contDiff_fourierMode (k : ℝ) 5) hw₁ (fourierMode_periodic k) hw₁_per
        (unperturbedEigenvalue_re β μ₀ n),
      show (fun x : ℝ => blochFloquetUnperturbedOp β μ₀ (fun y => fourierMode (k : ℝ) y) x -
          unperturbedEigenvalue β μ₀ n * fourierMode (k : ℝ) x) = fun _ => 0 from
        funext fun x => by rw [blochFloquetUnperturbedOp_fourierMode, hk, sub_self],
      l2Inner2Pi_def]; simp
  refine ⟨horth n rfl, horth m ?_⟩
  rw [unperturbedEigenvalue_def, unperturbedEigenvalue_def, hΩ]

/-- Equivalent Fourier-coefficient formulation of Fredholm solvability necessity (line 311):
under the hypotheses of `fredholm_necessity_blochFloquetUnperturbedOp`, the $n$-th and $m$-th
Fourier coefficients of `rhs` vanish ($\widehat{\mathrm{rhs}}_n = \widehat{\mathrm{rhs}}_m = 0$). -/
theorem fredholm_necessity_fourierCoeff2Pi (β μ₀ : ℝ) (m n : ℤ)
    {w₁ rhs : ℝ → ℂ} (hw₁ : ContDiff ℝ 5 w₁) (hw₁_per : Function.Periodic w₁ (2 * Real.pi))
    (hΩ : kawaharaOmega β (μ₀ + (m : ℝ)) = kawaharaOmega β (μ₀ + (n : ℝ)))
    (heq : ∀ x : ℝ,
      blochFloquetUnperturbedOp β μ₀ w₁ x - unperturbedEigenvalue β μ₀ n * w₁ x = rhs x) :
    fourierCoeff2Pi rhs n = 0 ∧ fourierCoeff2Pi rhs m = 0 := by
  obtain ⟨hn, hm⟩ := fredholm_necessity_blochFloquetUnperturbedOp β μ₀ m n hw₁ hw₁_per hΩ heq
  rw [l2Inner2Pi_fourierMode_left] at hn hm
  exact ⟨(mul_eq_zero.mp hn).resolve_left two_pi_complex_ne_zero,
    (mul_eq_zero.mp hm).resolve_left two_pi_complex_ne_zero⟩

end Papers.arxiv_2101_06601
