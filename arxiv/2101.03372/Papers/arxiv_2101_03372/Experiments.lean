module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raffaele D'Ambrosio, Carmela Scalone, "On
   the numerical solution of stochastic oscillators driven by time-varying and random forces",
   arXiv:2101.03372, https://arxiv.org/abs/2101.03372. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2101_03372.FilonConvergence

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Physical Oscillator Models and Concrete Domain Witnesses

Formalization of the two periodically driven physical stochastic oscillator models from Section 5
(`Numerical Experiments`, `\label{tests}`) of R. D'Ambrosio and C. Scalone, *On the numerical
solution of stochastic oscillators driven by time-varying and random forces*
(`arXiv:2101.03372v1`):
1. The single-frequency periodically driven stochastic oscillator (`\eqref{cosine_example}`):
   $\ddot{x} = -\omega^2 x - Q \cos(\Omega t) + \varepsilon \xi(t)$ on $[0, 1]$ with $Q = 5$,
   $\Omega = 20$, $\varepsilon = 0.3$, $X_0 = 0.8$, $V_0 = 1$, and $\omega \in \{10, 50, 100\}$.
2. The bi-frequency periodically driven stochastic oscillator (`\eqref{cosinesine_example}`):
   $\ddot{x} = -\omega^2 x - Q \cos(\Omega t) - R \sin(\Theta t) + \varepsilon \xi(t)$ on $[0, 1]$
   with $\varepsilon = 0.3$, $Q = 3$, $\Omega = 30$, $R = 2$, $\Theta = 25$, $X_0 = 0.8$,
   $V_0 = 1$, and $\omega \in \{50, 150\}$.

We establish $C^3$ regularity and sharp third-derivative bounds for both forcing terms, deduce
explicit frequency-uniform mean-square convergence bounds on $[0, 1]$, and instantiate all main
convergence theorems simultaneously on canonical infinite-dimensional Brownian motion
(`stdWienerInfinitePi`, `isPreBrownianReal_gluedWienerProcess`).

## Main declarations

* `Papers.«arxiv-2101.03372».cosineForcing`, `Papers.«arxiv-2101.03372».cosineSineForcing`:
  time-dependent periodic forcing functions from Equations `\eqref{cosine_example}` and
  `\eqref{cosinesine_example}`.
* `Papers.«arxiv-2101.03372».abs_iteratedDeriv_three_cosineForcing_le`,
  `Papers.«arxiv-2101.03372».abs_iteratedDeriv_three_cosineSineForcing_le`: sharp third-derivative
  bounds $|g^{(3)}(t)| \le |Q|\,|\Omega|^3$ and
  $|g^{(3)}(t)| \le |Q|\,|\Omega|^3 + |R|\,|\Theta|^3$.
* `Papers.«arxiv-2101.03372».cosineOscillator_convergence`,
  `Papers.«arxiv-2101.03372».cosineSineOscillator_convergence`: explicit mean-square error bounds
  for the Section 5 test parameters.
* `Papers.«arxiv-2101.03372».joint_domain_witness_stdWienerInfinitePi`: simultaneous non-vacuous
  instantiation of Proposition 1, Theorem 1, and Remark 1 on `stdWienerInfinitePi`.

## Source correspondence

* `oscill_arxiv.tex` (`arXiv:2101.03372v1`):
  - Section 5 (`\label{tests}`): Equations `\eqref{cosine_example}` and `\eqref{cosinesine_example}`
    and their parameter regimes.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_03372

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal

/-! ### 1. Periodic Forcing Functions and Third-Derivative Bounds -/

/-- Single-frequency periodic forcing $g(t) = -Q \cos(\Omega t)$ from Equation
`\eqref{cosine_example}`. -/
def cosineForcing (Q Ω t : ℝ) : ℝ :=
  -Q * Real.cos (Ω * t)

/-- Bi-frequency periodic forcing $g(t) = -Q \cos(\Omega t) - R \sin(\Theta t)$ from Equation
`\eqref{cosinesine_example}`. -/
def cosineSineForcing (Q Ω R Θ t : ℝ) : ℝ :=
  -Q * Real.cos (Ω * t) - R * Real.sin (Θ * t)

theorem cosineForcing_def (Q Ω t : ℝ) :
    cosineForcing Q Ω t = -Q * Real.cos (Ω * t) := by rfl

theorem cosineSineForcing_def (Q Ω R Θ t : ℝ) :
    cosineSineForcing Q Ω R Θ t = -Q * Real.cos (Ω * t) - R * Real.sin (Θ * t) := by rfl

lemma contDiff_cosineForcing (Q Ω : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (cosineForcing Q Ω) := by
  have hfun : cosineForcing Q Ω = fun t ↦ -Q * Real.cos (Ω * t) := rfl
  rw [hfun]
  fun_prop

lemma contDiff_cosineSineForcing (Q Ω R Θ : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (cosineSineForcing Q Ω R Θ) := by
  have hfun : cosineSineForcing Q Ω R Θ = fun t ↦ -Q * Real.cos (Ω * t) - R * Real.sin (Θ * t) :=
    rfl
  rw [hfun]
  fun_prop

private lemma iteratedDeriv_three_cos_mul (Ω s : ℝ) :
    iteratedDeriv 3 (fun t : ℝ ↦ Real.cos (Ω * t)) s = Ω ^ 3 * Real.sin (Ω * s) := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (fun t : ℝ ↦ Real.cos (Ω * t)) = fun t ↦ -Ω * Real.sin (Ω * t) := by
    ext t
    have h1 : HasDerivAt (fun x : ℝ ↦ Ω * x) Ω t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul Ω
    rw [h1.cos.deriv]; ring
  have hd2 : deriv (fun t : ℝ ↦ -Ω * Real.sin (Ω * t)) = fun t ↦ -(Ω ^ 2) * Real.cos (Ω * t) := by
    ext t
    have h1 : HasDerivAt (fun x : ℝ ↦ Ω * x) Ω t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul Ω
    rw [deriv_const_mul _ h1.sin.differentiableAt, h1.sin.deriv]; ring
  rw [hd1, hd2]
  have h1 : HasDerivAt (fun x : ℝ ↦ Ω * x) Ω s := by
    simpa only [mul_one] using (hasDerivAt_id' s).const_mul Ω
  rw [deriv_const_mul _ h1.cos.differentiableAt, h1.cos.deriv]
  ring

private lemma iteratedDeriv_three_sin_mul (Θ s : ℝ) :
    iteratedDeriv 3 (fun t : ℝ ↦ Real.sin (Θ * t)) s = -(Θ ^ 3) * Real.cos (Θ * s) := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (fun t : ℝ ↦ Real.sin (Θ * t)) = fun t ↦ Θ * Real.cos (Θ * t) := by
    ext t
    have h1 : HasDerivAt (fun x : ℝ ↦ Θ * x) Θ t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul Θ
    rw [h1.sin.deriv]; ring
  have hd2 : deriv (fun t : ℝ ↦ Θ * Real.cos (Θ * t)) = fun t ↦ -(Θ ^ 2) * Real.sin (Θ * t) := by
    ext t
    have h1 : HasDerivAt (fun x : ℝ ↦ Θ * x) Θ t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul Θ
    rw [deriv_const_mul _ h1.cos.differentiableAt, h1.cos.deriv]; ring
  rw [hd1, hd2]
  have h1 : HasDerivAt (fun x : ℝ ↦ Θ * x) Θ s := by
    simpa only [mul_one] using (hasDerivAt_id' s).const_mul Θ
  rw [deriv_const_mul _ h1.sin.differentiableAt, h1.sin.deriv]
  ring

/-- Sharp third-derivative bound $|g^{(3)}(s)| \le |Q|\,|\Omega|^3$ for `cosineForcing Q Ω`. -/
theorem abs_iteratedDeriv_three_cosineForcing_le (Q Ω s : ℝ) :
    |iteratedDeriv 3 (cosineForcing Q Ω) s| ≤ |Q| * |Ω| ^ 3 := by
  have hfun : cosineForcing Q Ω = fun t ↦ (-Q) * Real.cos (Ω * t) := rfl
  have hc : ContDiff ℝ 3 (fun t : ℝ ↦ Real.cos (Ω * t)) := by fun_prop
  rw [hfun, iteratedDeriv_const_mul (-Q) hc.contDiffAt, iteratedDeriv_three_cos_mul]
  rw [abs_mul, abs_mul, abs_neg, abs_pow]
  calc |Q| * (|Ω| ^ 3 * |Real.sin (Ω * s)|)
      ≤ |Q| * (|Ω| ^ 3 * 1) := by gcongr; exact Real.abs_sin_le_one _
    _ = |Q| * |Ω| ^ 3 := by ring

/-- Sharp third-derivative bound $|g^{(3)}(s)| \le |Q|\,|\Omega|^3 + |R|\,|\Theta|^3$ for
`cosineSineForcing Q Ω R Θ`. -/
theorem abs_iteratedDeriv_three_cosineSineForcing_le (Q Ω R Θ s : ℝ) :
    |iteratedDeriv 3 (cosineSineForcing Q Ω R Θ) s| ≤ |Q| * |Ω| ^ 3 + |R| * |Θ| ^ 3 := by
  have hfun : cosineSineForcing Q Ω R Θ =
      fun t ↦ (-Q) * Real.cos (Ω * t) - R * Real.sin (Θ * t) := rfl
  have hc1 : ContDiff ℝ 3 (fun t : ℝ ↦ Real.cos (Ω * t)) := by fun_prop
  have hc2 : ContDiff ℝ 3 (fun t : ℝ ↦ Real.sin (Θ * t)) := by fun_prop
  rw [hfun, iteratedDeriv_fun_sub (by fun_prop) (by fun_prop),
    iteratedDeriv_const_mul (-Q) hc1.contDiffAt, iteratedDeriv_const_mul R hc2.contDiffAt,
    iteratedDeriv_three_cos_mul, iteratedDeriv_three_sin_mul]
  calc |(-Q) * (Ω ^ 3 * Real.sin (Ω * s)) - R * (-(Θ ^ 3) * Real.cos (Θ * s))|
      ≤ |(-Q) * (Ω ^ 3 * Real.sin (Ω * s))| + |R * (-(Θ ^ 3) * Real.cos (Θ * s))| :=
        abs_sub _ _
    _ = |Q| * |Ω| ^ 3 * |Real.sin (Ω * s)| + |R| * |Θ| ^ 3 * |Real.cos (Θ * s)| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_neg, abs_pow, abs_pow]; ring
    _ ≤ |Q| * |Ω| ^ 3 * 1 + |R| * |Θ| ^ 3 * 1 := by
        gcongr
        · exact Real.abs_sin_le_one _
        · exact Real.abs_cos_le_one _
    _ = |Q| * |Ω| ^ 3 + |R| * |Θ| ^ 3 := by ring

/-! ### 2. Convergence Bounds for Section 5 Physical Oscillators and Canonical Witness -/

/-- Mean-square position error bound for the first physical test oscillator
$\ddot{x} = -\omega^2 x - 5\cos(20 t) + 0.3\,\dot{W}_t$ on $[0, 1]$ with $r = 2$ Filon
double-panels (five quadrature nodes per step, $M = 5 \cdot 20^3 = 40000$). -/
theorem cosineOscillator_convergence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    {ω : ℝ} (hω : 0 < ω) {h : ℝ≥0} (hh : 0 < h) {n : ℕ} (hn : (n : ℝ) * (h : ℝ) ≤ 1) :
    ‖filonDiscrPosL2 hW ω (3 / 10) (4 / 5) 1 (cosineForcing 5 20) h 2 n -
        exactPositionL2 hW ω (3 / 10) (4 / 5) 1 (cosineForcing 5 20) (n * h)‖ ^ 2 ≤
      (18 / 25) * ω⁻¹ ^ 2 + 18 * ω⁻¹ ^ 2 * 40000 ^ 2 * ((h : ℝ) / 4) ^ 6 := by
  have hmain := remark1_smooth_filon_convergence hW (4 / 5) 1
    (ω := ω) (ε := 3 / 10) (M := 40000) (T := 1) (h := h) (r := 2) (n := n)
    hω hh (by norm_num) (by norm_num) hn (contDiff_cosineForcing 5 20 3) fun s _ ↦ by
      calc |iteratedDeriv 3 (cosineForcing 5 20) s|
          ≤ |(5 : ℝ)| * |(20 : ℝ)| ^ 3 := abs_iteratedDeriv_three_cosineForcing_le 5 20 s
        _ = 40000 := by norm_num
  have hnorm : (2 : ℝ) * (2 : ℕ) = 4 := by norm_num
  have h1 : 8 * ω⁻¹ ^ 2 * 1 * (3 / 10 : ℝ) ^ 2 +
      18 * ω⁻¹ ^ 2 * 1 ^ 2 * 40000 ^ 2 * ((h : ℝ) / (2 * (2 : ℕ))) ^ 6 =
      (18 / 25) * ω⁻¹ ^ 2 + 18 * ω⁻¹ ^ 2 * 40000 ^ 2 * ((h : ℝ) / 4) ^ 6 := by
    rw [hnorm]; ring
  linarith

/-- Mean-square position error bound for the second physical test oscillator
$\ddot{x} = -\omega^2 x - 3\cos(30 t) - 2\sin(25 t) + 0.3\,\dot{W}_t$ on $[0, 1]$ with $r = 2$
Filon double-panels ($M = 3 \cdot 30^3 + 2 \cdot 25^3 = 112250$). -/
theorem cosineSineOscillator_convergence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    {ω : ℝ} (hω : 0 < ω) {h : ℝ≥0} (hh : 0 < h) {n : ℕ} (hn : (n : ℝ) * (h : ℝ) ≤ 1) :
    ‖filonDiscrPosL2 hW ω (3 / 10) (4 / 5) 1 (cosineSineForcing 3 30 2 25) h 2 n -
        exactPositionL2 hW ω (3 / 10) (4 / 5) 1 (cosineSineForcing 3 30 2 25) (n * h)‖ ^ 2 ≤
      (18 / 25) * ω⁻¹ ^ 2 + 18 * ω⁻¹ ^ 2 * 112250 ^ 2 * ((h : ℝ) / 4) ^ 6 := by
  have hmain := remark1_smooth_filon_convergence hW (4 / 5) 1
    (ω := ω) (ε := 3 / 10) (M := 112250) (T := 1) (h := h) (r := 2) (n := n)
    hω hh (by norm_num) (by norm_num) hn (contDiff_cosineSineForcing 3 30 2 25 3) fun s _ ↦ by
      calc |iteratedDeriv 3 (cosineSineForcing 3 30 2 25) s|
          ≤ |(3 : ℝ)| * |(30 : ℝ)| ^ 3 + |(2 : ℝ)| * |(25 : ℝ)| ^ 3 :=
            abs_iteratedDeriv_three_cosineSineForcing_le 3 30 2 25 s
        _ = 112250 := by norm_num
  have hnorm : (2 : ℝ) * (2 : ℕ) = 4 := by norm_num
  have h1 : 8 * ω⁻¹ ^ 2 * 1 * (3 / 10 : ℝ) ^ 2 +
      18 * ω⁻¹ ^ 2 * 1 ^ 2 * 112250 ^ 2 * ((h : ℝ) / (2 * (2 : ℕ))) ^ 6 =
      (18 / 25) * ω⁻¹ ^ 2 + 18 * ω⁻¹ ^ 2 * 112250 ^ 2 * ((h : ℝ) / 4) ^ 6 := by
    rw [hnorm]; ring
  linarith

/-- **Joint domain-authentic non-vacuity witness**: on the canonical infinite-product Wiener space
`stdWienerInfinitePi` (`ℕ → C(unitInterval, ℝ)`) equipped with `gluedWienerProcess`, the
hypotheses of Proposition 1 (`proposition1_linear_convergence`), Theorem 1
(`theorem1_filon_convergence`), and both Section 5 physical oscillators (`\eqref{cosine_example}`
at $\omega = 100$ and `\eqref{cosinesine_example}` at $\omega = 150$, $h = 1/10$, $n = 10$,
$T = 1$, $\varepsilon = 0.3$) are simultaneously satisfied. -/
theorem joint_domain_witness_stdWienerInfinitePi :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      (∃ C : ℝ, 0 < C ∧
        ‖linearDiscrPosL2 isPreBrownianReal_gluedWienerProcess 100 (3 / 10) (4 / 5) 1
            (1 / 10 : ℝ≥0) 10 -
          exactPositionL2 isPreBrownianReal_gluedWienerProcess 100 (3 / 10) (4 / 5) 1
            (fun _ ↦ 0) ((10 : ℕ) * (1 / 10 : ℝ≥0))‖ ≤ C * (1 / 10)) ∧
      ‖filonDiscrPosL2 isPreBrownianReal_gluedWienerProcess 100 (3 / 10) (4 / 5) 1
          (cosineForcing 5 20) (1 / 10 : ℝ≥0) 2 10 -
        exactPositionL2 isPreBrownianReal_gluedWienerProcess 100 (3 / 10) (4 / 5) 1
          (cosineForcing 5 20) ((10 : ℕ) * (1 / 10 : ℝ≥0))‖ ^ 2 ≤
        (8 * (100 : ℝ)⁻¹ ^ 2 * 1 * (1 / 3 : ℝ)⁻¹ ^ 2) * (1 / 10 : ℝ) ^ 2 +
          ((81 / 2) * (((2 / 3) * 40000 * ((1 / 10 : ℝ) / 4) ^ 3) / (1 / 10 : ℝ) ^ 2) ^ 2 *
            1 ^ 2) * (100 : ℝ)⁻¹ ^ 2 * (1 / 10 : ℝ) ^ 4 ∧
      ‖filonDiscrPosL2 isPreBrownianReal_gluedWienerProcess 100 (3 / 10) (4 / 5) 1
          (cosineForcing 5 20) (1 / 10 : ℝ≥0) 2 10 -
        exactPositionL2 isPreBrownianReal_gluedWienerProcess 100 (3 / 10) (4 / 5) 1
          (cosineForcing 5 20) ((10 : ℕ) * (1 / 10 : ℝ≥0))‖ ^ 2 ≤
        (18 / 25) * (100 : ℝ)⁻¹ ^ 2 +
          18 * (100 : ℝ)⁻¹ ^ 2 * 40000 ^ 2 * ((1 / 10 : ℝ) / 4) ^ 6 ∧
      ‖filonDiscrPosL2 isPreBrownianReal_gluedWienerProcess 150 (3 / 10) (4 / 5) 1
          (cosineSineForcing 3 30 2 25) (1 / 10 : ℝ≥0) 2 10 -
        exactPositionL2 isPreBrownianReal_gluedWienerProcess 150 (3 / 10) (4 / 5) 1
          (cosineSineForcing 3 30 2 25) ((10 : ℕ) * (1 / 10 : ℝ≥0))‖ ^ 2 ≤
        (18 / 25) * (150 : ℝ)⁻¹ ^ 2 +
          18 * (150 : ℝ)⁻¹ ^ 2 * 112250 ^ 2 * ((1 / 10 : ℝ) / 4) ^ 6 := by
  have hnt : Nontrivial (ℕ → C(unitInterval, ℝ)) := by
    refine ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1, fun heq ↦ ?_⟩
    exact zero_ne_one (DFunLike.congr_fun (congrFun heq 0) 0)
  have hh_pos : (0 : ℝ≥0) < 1 / 10 := by norm_num
  have hn_le : ((10 : ℕ) : ℝ) * ((1 / 10 : ℝ≥0) : ℝ) ≤ 1 := by norm_num
  obtain ⟨C, hC_pos, hprop1⟩ := proposition1_linear_convergence
    isPreBrownianReal_gluedWienerProcess (ω := 100) (h₀ := 1) (c₀ := 1 / 3) (T := 1)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, hpos_h, _⟩ := hprop1 (4 / 5) 1 (ε := 3 / 10) (h := 1 / 10) (n := 10)
    (by norm_num) (by norm_num) (by norm_num) hn_le
  set δ : ℝ := (2 / 3) * 40000 * (((1 / 10 : ℝ≥0) : ℝ) / (2 * (2 : ℕ))) ^ 3
  set K : ℝ := δ / ((1 / 10 : ℝ≥0) : ℝ) ^ 2
  have hthm1 := (theorem1_filon_convergence isPreBrownianReal_gluedWienerProcess
    (ω := 100) (ε := 3 / 10) (δ := δ) (K := K) (c₀ := 1 / 3) (T := 1)
    (h := 1 / 10) (r := 2) (n := 10) (4 / 5) 1 (g := cosineForcing 5 20)
    (by norm_num) hh_pos (by norm_num) (by dsimp [δ]; positivity)
    (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only [K]; rw [div_mul_cancel₀ _ (by positivity)]) hn_le
    (contDiff_cosineForcing 5 20 3).continuous fun m _ ↦ by
      refine ⟨δ, le_rfl, fun p _ ↦ ?_⟩
      have hsub := exists_quad_approx_of_contDiffOn_three
        (x₀ := filonNode ((m : ℝ) * ((1 / 10 : ℝ≥0) : ℝ))
          (((1 / 10 : ℝ≥0) : ℝ) / (2 * (2 : ℕ))) (2 * p))
        (h := ((1 / 10 : ℝ≥0) : ℝ) / (2 * (2 : ℕ))) (M := 40000)
        (by norm_num) (by norm_num) (contDiff_cosineForcing 5 20 3).contDiffOn
        fun s hs ↦ by
          have heq : iteratedDerivWithin 3 (cosineForcing 5 20)
              (Set.Icc
                (filonNode ((m : ℝ) * ((1 / 10 : ℝ≥0) : ℝ))
                  (((1 / 10 : ℝ≥0) : ℝ) / (2 * (2 : ℕ))) (2 * p))
                (filonNode ((m : ℝ) * ((1 / 10 : ℝ≥0) : ℝ))
                  (((1 / 10 : ℝ≥0) : ℝ) / (2 * (2 : ℕ))) (2 * p) +
                  2 * (((1 / 10 : ℝ≥0) : ℝ) / (2 * (2 : ℕ))))) s =
              iteratedDeriv 3 (cosineForcing 5 20) s := by
            simp only [iteratedDerivWithin, iteratedDeriv]
            rw [iteratedFDerivWithin_eq_iteratedFDeriv
              (uniqueDiffOn_Icc (by norm_num)) (contDiff_cosineForcing 5 20 3).contDiffAt hs]
          rw [heq]
          calc |iteratedDeriv 3 (cosineForcing 5 20) s|
              ≤ |(5 : ℝ)| * |(20 : ℝ)| ^ 3 := abs_iteratedDeriv_three_cosineForcing_le 5 20 s
            _ = 40000 := by norm_num
      obtain ⟨c₀, c₁, c₂, hc⟩ := hsub
      exact ⟨c₀, c₁, c₂, fun x hx ↦ hc x hx⟩).1
  exact ⟨hnt, ⟨C, hC_pos, hpos_h⟩, hthm1.trans_eq (by dsimp only [K, δ]; norm_num),
    cosineOscillator_convergence isPreBrownianReal_gluedWienerProcess (by norm_num) hh_pos hn_le,
    cosineSineOscillator_convergence isPreBrownianReal_gluedWienerProcess
      (by norm_num) hh_pos hn_le⟩

end Papers.arxiv_2101_03372
