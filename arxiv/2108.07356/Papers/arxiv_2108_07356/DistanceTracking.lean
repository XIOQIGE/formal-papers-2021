module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cutler, Dmitriy Drusvyatskiy, Zaid
   Harchaoui, "Stochastic Optimization under Distributional Drift", arXiv:2108.07356,
   https://arxiv.org/abs/2108.07356. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07356.Defs

/-!
# Equilibrium Distance Tracking in Expectation (`arxiv-2108.07356`)

Pointwise distance recursion, constant-step tracking bounds in expectation, asymptotic tracking
error minimization, and low/high drift-to-noise regime dichotomy for Joshua Cutler,
Dmitriy Drusvyatskiy, and Zaid Harchaoui, *Stochastic Optimization under Distributional Drift*
(`arXiv:2108.07356`, JMLR 24(147):1–56, 2023).

## Main declarations

* `dist_recursion` (Lemma 25 / `lem:distrecur`): pointwise one-step squared-distance recursion to
  the moving equilibrium `eqPoint`.
* `last_iterate_progress` (Proposition 26 / `distbound`): unrolled constant-step squared-distance
  bound over `Finset.range t`.
* `integrable_sub_eqPoint_sq`, `expected_distance_shift`, `expected_distance` (Corollary 27 /
  `cor1` & Theorem 15 / `thm:exp_dist_dec`): `L¹` integrability of `‖x t - xBar t‖ ^ 2` and
  expected constant-step distance-tracking guarantees.
* `asympDistObj`, `optStepSizeDist`, `asympDistError`, `IsLowDriftToNoiseDist`,
  `asympDistError_le_asympDistObj`: asymptotic error objective, optimal step size on
  `Set.Ioc 0 (1 / (2 * L))`, and low/high drift-to-noise scaling dichotomy.

## Source correspondence

From `main.tex` (`arXiv:2108.07356`):

* Section 5.2 (`thm:exp_dist_dec` & asymptotic error): `expected_distance`, `asympDistObj`,
  `optStepSizeDist`, `asympDistError`, `IsLowDriftToNoiseDist`, `asympDistError_le_asympDistObj`.
* Section 6.1 (`lem:distrecur`, `distbound`, `cor1`): `dist_recursion`,
  `last_iterate_progress`, `integrable_sub_eqPoint_sq`, `expected_distance`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped InnerProductSpace

namespace Papers.arxiv_2108_07356

open VariationalAnalysis (InGamma0)

/-! ### Pointwise Distance Recursion (`lem:distrecur`) and Last-Iterate Progress (`distbound`) -/

section PointwiseDistance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma two_mul_inner_le_young {α : ℝ} (hα : 0 < α) (a b : H) :
    2 * ⟪a, b⟫_ℝ ≤ α * ‖a‖ ^ 2 + (1 / α) * ‖b‖ ^ 2 := by
  have hsq : 0 ≤ ‖α • a - b‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hα.le, mul_pow, real_inner_smul_left] at hsq
  have hdiv := mul_le_mul_of_nonneg_left hsq (inv_pos.2 hα).le
  have h1 : α⁻¹ * (α ^ 2 * ‖a‖ ^ 2 - 2 * (α * ⟪a, b⟫_ℝ) + ‖b‖ ^ 2) =
      α * ‖a‖ ^ 2 - 2 * ⟪a, b⟫_ℝ + (1 / α) * ‖b‖ ^ 2 := by
    field_simp [hα.ne']
  linarith [h1]

/-- **Distance recursion (`lem:distrecur`)**: for any step `t` with `η t < 1 / L`, `0 ≤ γ < μ`,
and `μBar = μ - γ`,
`‖x (t + 1) - xBar (t + 1)‖^2 ≤ (1 - μBar * η t) * ‖x t - xBar t‖^2 +`
`2 * η t * ⟪z t, x t - xBar t⟫_ℝ + (η t^2 / (1 - L * η t)) * ‖z t‖^2 +`
`(1 + 1 / (μBar * η t)) * ‖xBar t - xBar (t + 1)‖^2`. -/
theorem dist_recursion {μ L γ : ℝ} {f : ℕ → H → H → ℝ} {gradf : ℕ → H → H → H}
    {r : ℕ → H → EReal} {η : ℕ → ℝ} {g x xBar z : ℕ → H}
    (hrun : IsPSGRun r η g x) {t : ℕ}
    (hf : ∀ y, IsSmoothStronglyConvex μ L (f t y) (gradf t y))
    (hr : InGamma0 (r t)) (hγ0 : 0 ≤ γ) (hγμ : γ < μ)
    (hγ : ∀ x' y u, ‖gradf t x' u - gradf t y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : xBar t = eqPoint (f t) (r t))
    (hη : η t < 1 / L) (hz : z t = gradf t (x t) (x t) - g t) :
    let μBar := μ - γ
    ‖x (t + 1) - xBar (t + 1)‖ ^ 2 ≤
      (1 - μBar * η t) * ‖x t - xBar t‖ ^ 2 + 2 * η t * ⟪z t, x t - xBar t⟫_ℝ +
        (η t ^ 2 / (1 - L * η t)) * ‖z t‖ ^ 2 +
        (1 + 1 / (μBar * η t)) * ‖xBar t - xBar (t + 1)‖ ^ 2 := by
  intro μBar
  have hμBar_pos : 0 < μBar := sub_pos.2 hγμ
  have hη_pos : 0 < η t := hrun.pos_step t
  have hα_pos : 0 < μBar * η t := mul_pos hμBar_pos hη_pos
  have hsplit : x (t + 1) - xBar (t + 1) =
      (x (t + 1) - xBar t) + (xBar t - xBar (t + 1)) := by abel
  have htri_sq : ‖x (t + 1) - xBar (t + 1)‖ ^ 2 ≤
      (1 + μBar * η t) * ‖x (t + 1) - xBar t‖ ^ 2 +
        (1 + 1 / (μBar * η t)) * ‖xBar t - xBar (t + 1)‖ ^ 2 := by
    have hnorm : ‖x (t + 1) - xBar (t + 1)‖ ^ 2 =
        ‖x (t + 1) - xBar t‖ ^ 2 + 2 * ⟪x (t + 1) - xBar t, xBar t - xBar (t + 1)⟫_ℝ +
          ‖xBar t - xBar (t + 1)‖ ^ 2 := by
      rw [hsplit, norm_add_sq_real]
    have hy := two_mul_inner_le_young hα_pos (x (t + 1) - xBar t) (xBar t - xBar (t + 1))
    linarith
  have hxBar_eq : xBar t = compMinimizer (f t (xBar t)) (r t) := by
    rw [hxBar]
    exact eqPoint_eq_compMinimizer hf hr hγ0 hγμ hγ
  have hgrowth : (μ / 2) * ‖x (t + 1) - xBar t‖ ^ 2 ≤
      TauCeti.compositeObj (f t (xBar t)) (r t) (x (t + 1)) -
        compMinVal (f t (xBar t)) (r t) := by
    have h := half_mul_norm_sub_compMinimizer_sq_le (hf (xBar t)) hr (hrun.r_succ_ne_top hr)
    rwa [← hxBar_eq] at h
  have hgrowth_mul : μ * η t * ‖x (t + 1) - xBar t‖ ^ 2 ≤
      2 * η t * (TauCeti.compositeObj (f t (xBar t)) (r t) (x (t + 1)) -
        compMinVal (f t (xBar t)) (r t)) := by
    have hm := mul_le_mul_of_nonneg_left hgrowth (mul_pos two_pos hη_pos).le
    linarith
  have hstep := hrun.eq_one_step_improvement hf hr hγ0 hγμ hγ hη hz
  rw [← hxBar] at hstep
  have hcoef : (1 + μBar * η t) * ‖x (t + 1) - xBar t‖ ^ 2 =
      (1 - γ * η t) * ‖x (t + 1) - xBar t‖ ^ 2 + μ * η t * ‖x (t + 1) - xBar t‖ ^ 2 := by
    simp only [μBar]
    ring
  linarith

/-- **Last-iterate progress (`distbound`)**: unrolling the distance recursion along a
constant-step PSG trajectory with `η < 1 / L` gives an explicit bound at any step `t`. -/
theorem last_iterate_progress {μ L γ η : ℝ} {f : ℕ → H → H → ℝ} {gradf : ℕ → H → H → H}
    {r : ℕ → H → EReal} {g x xBar z : ℕ → H}
    (hrun : IsPSGRun r (fun _ ↦ η) g x)
    (hf : ∀ t y, IsSmoothStronglyConvex μ L (f t y) (gradf t y))
    (hr : ∀ t, InGamma0 (r t)) (hγ0 : 0 ≤ γ) (hγμ : γ < μ)
    (hγ : ∀ t x' y u, ‖gradf t x' u - gradf t y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ t, xBar t = eqPoint (f t) (r t))
    (hη : η < 1 / L) (hz : ∀ t, z t = gradf t (x t) (x t) - g t) (t : ℕ) :
    let μBar := μ - γ
    ‖x t - xBar t‖ ^ 2 ≤
      (1 - μBar * η) ^ t * ‖x 0 - xBar 0‖ ^ 2 +
        2 * η * ∑ i ∈ Finset.range t, ⟪z i, x i - xBar i⟫_ℝ * (1 - μBar * η) ^ (t - 1 - i) +
        (η ^ 2 / (1 - L * η)) * ∑ i ∈ Finset.range t, ‖z i‖ ^ 2 * (1 - μBar * η) ^ (t - 1 - i) +
        (1 + 1 / (μBar * η)) *
          ∑ i ∈ Finset.range t, ‖xBar i - xBar (i + 1)‖ ^ 2 * (1 - μBar * η) ^ (t - 1 - i) := by
  intro μBar
  by_cases hsub : Subsingleton H
  · have hx0 : ∀ k, x k - xBar k = 0 := fun k ↦ Subsingleton.elim _ _
    have hz0 : ∀ k, z k = 0 := fun k ↦ Subsingleton.elim _ _
    have hd0 : ∀ k, xBar k - xBar (k + 1) = 0 := fun k ↦ Subsingleton.elim _ _
    simp [hx0, hz0, hd0]
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.1 hsub
    have hμL : μ ≤ L := (hf 0 0).mu_le_L
    have hL_pos : 0 < L := (hf 0 0).pos_L
    have hη_pos : 0 < η := hrun.pos_step 0
    have h1_nn : 0 ≤ 1 - μBar * η := by
      have hμBar_le : μBar ≤ L := by simp only [μBar]; linarith
      have hLη : L * η < 1 := by rwa [mul_comm, ← lt_div_iff₀ hL_pos]
      nlinarith
    induction t with
    | zero => simp
    | succ t ih =>
        have hstep := dist_recursion hrun (hf t) (hr t) hγ0 hγμ (hγ t) (hxBar t) hη (hz t)
        dsimp only at hstep
        have hmul := mul_le_mul_of_nonneg_left ih h1_nn
        have hpow0 : (1 - μBar * η) * (1 - μBar * η) ^ t = (1 - μBar * η) ^ (t + 1) := by
          rw [pow_succ']
        have hsum_shift (a : ℕ → ℝ) :
            (1 - μBar * η) * ∑ i ∈ Finset.range t, a i * (1 - μBar * η) ^ (t - 1 - i) + a t =
              ∑ i ∈ Finset.range (t + 1), a i * (1 - μBar * η) ^ (t + 1 - 1 - i) := by
          rw [Finset.mul_sum, Finset.sum_range_succ]
          have hcong :
              ∑ i ∈ Finset.range t, (1 - μBar * η) * (a i * (1 - μBar * η) ^ (t - 1 - i)) =
                ∑ i ∈ Finset.range t, a i * (1 - μBar * η) ^ (t + 1 - 1 - i) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hit : i < t := Finset.mem_range.1 hi
            rw [show t + 1 - 1 - i = t - 1 - i + 1 by omega, pow_succ]
            ring
          rw [hcong, show t + 1 - 1 - t = 0 by omega, pow_zero, mul_one]
        have hs1 := hsum_shift (fun i ↦ ⟪z i, x i - xBar i⟫_ℝ)
        have hs2 := hsum_shift (fun i ↦ ‖z i‖ ^ 2)
        have hs3 := hsum_shift (fun i ↦ ‖xBar i - xBar (i + 1)‖ ^ 2)
        calc ‖x (t + 1) - xBar (t + 1)‖ ^ 2
            ≤ (1 - μBar * η) * ‖x t - xBar t‖ ^ 2 + 2 * η * ⟪z t, x t - xBar t⟫_ℝ +
                (η ^ 2 / (1 - L * η)) * ‖z t‖ ^ 2 +
                (1 + 1 / (μBar * η)) * ‖xBar t - xBar (t + 1)‖ ^ 2 := hstep
          _ ≤ (1 - μBar * η) *
                ((1 - μBar * η) ^ t * ‖x 0 - xBar 0‖ ^ 2 +
                  2 * η * ∑ i ∈ Finset.range t,
                    ⟪z i, x i - xBar i⟫_ℝ * (1 - μBar * η) ^ (t - 1 - i) +
                  (η ^ 2 / (1 - L * η)) * ∑ i ∈ Finset.range t,
                    ‖z i‖ ^ 2 * (1 - μBar * η) ^ (t - 1 - i) +
                  (1 + 1 / (μBar * η)) * ∑ i ∈ Finset.range t,
                    ‖xBar i - xBar (i + 1)‖ ^ 2 * (1 - μBar * η) ^ (t - 1 - i)) +
                2 * η * ⟪z t, x t - xBar t⟫_ℝ +
                (η ^ 2 / (1 - L * η)) * ‖z t‖ ^ 2 +
                (1 + 1 / (μBar * η)) * ‖xBar t - xBar (t + 1)‖ ^ 2 := by
              linarith [hmul]
          _ = (1 - μBar * η) * (1 - μBar * η) ^ t * ‖x 0 - xBar 0‖ ^ 2 +
                2 * η * ((1 - μBar * η) * ∑ i ∈ Finset.range t,
                  ⟪z i, x i - xBar i⟫_ℝ * (1 - μBar * η) ^ (t - 1 - i) +
                  ⟪z t, x t - xBar t⟫_ℝ) +
                (η ^ 2 / (1 - L * η)) * ((1 - μBar * η) * ∑ i ∈ Finset.range t,
                  ‖z i‖ ^ 2 * (1 - μBar * η) ^ (t - 1 - i) + ‖z t‖ ^ 2) +
                (1 + 1 / (μBar * η)) * ((1 - μBar * η) * ∑ i ∈ Finset.range t,
                  ‖xBar i - xBar (i + 1)‖ ^ 2 * (1 - μBar * η) ^ (t - 1 - i) +
                  ‖xBar t - xBar (t + 1)‖ ^ 2) := by
              ring
          _ = (1 - μBar * η) ^ (t + 1) * ‖x 0 - xBar 0‖ ^ 2 +
                2 * η * ∑ i ∈ Finset.range (t + 1),
                  ⟪z i, x i - xBar i⟫_ℝ * (1 - μBar * η) ^ (t + 1 - 1 - i) +
                (η ^ 2 / (1 - L * η)) * ∑ i ∈ Finset.range (t + 1),
                  ‖z i‖ ^ 2 * (1 - μBar * η) ^ (t + 1 - 1 - i) +
                (1 + 1 / (μBar * η)) * ∑ i ∈ Finset.range (t + 1),
                  ‖xBar i - xBar (i + 1)‖ ^ 2 * (1 - μBar * η) ^ (t + 1 - 1 - i) := by
              rw [hpow0, hs1, hs2, hs3]

end PointwiseDistance

/-! ### Integrability and Expected Constant-Step Tracking (`cor1` & `thm:exp_dist_dec`) -/

section ExpectedDistance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Under the stochastic framework and bounded second moments, `‖x t - xBar t‖ ^ 2` is
`P`-integrable at every time `t`. -/
theorem integrable_sub_eqPoint_sq {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ : ℝ} {f : Ω → ℕ → H → H → ℝ}
    {gradf : Ω → ℕ → H → H → H} {r : ℕ → H → EReal} {η : ℕ → ℝ}
    {x g xBar z : ℕ → Ω → H}
    (hf : ∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y))
    (hr : ∀ t, InGamma0 (r t)) (hγ0 : 0 ≤ γ) (hγμ : γ < μ)
    (hγ : ∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ t ω, xBar t ω = eqPoint (f ω t) (r t))
    (hrun : ∀ ω, IsPSGRun r η (fun t ↦ g t ω) (fun t ↦ x t ω))
    (hsf : IsStochasticFramework P ℱ x xBar z)
    (hz_eq : ∀ t ω, z t ω = gradf ω t (x t ω) (x t ω) - g t ω)
    (hmom : HasBoundedSecondMoments P xBar z ΔBar σ) (t : ℕ) :
    Integrable (fun ω ↦ ‖x t ω - xBar t ω‖ ^ 2) P :=
  (IsPSGRun.memLp_two_sub_eqPoint hf hr hγ0 hγμ hγ hxBar hrun hsf hz_eq hmom t).integrable_norm_pow
    (by norm_num)

/-- Shifted constant-step expected distance tracking bound over an interval `[t₀, t₀ + m)`
where `η` equals a constant `η₀ ∈ (0, 1 / (2 * L)]`. -/
theorem expected_distance_shift {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ η₀ : ℝ} {f : Ω → ℕ → H → H → ℝ}
    {gradf : Ω → ℕ → H → H → H} {r : ℕ → H → EReal} {η : ℕ → ℝ}
    {x g xBar z : ℕ → Ω → H} {t₀ m : ℕ}
    (hf : ∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y))
    (hr : ∀ t, InGamma0 (r t)) (hγ0 : 0 ≤ γ) (hγμ : γ < μ)
    (hγ : ∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ t ω, xBar t ω = eqPoint (f ω t) (r t))
    (hrun : ∀ ω, IsPSGRun r η (fun t ↦ g t ω) (fun t ↦ x t ω))
    (hsf : IsStochasticFramework P ℱ x xBar z)
    (hz_eq : ∀ t ω, z t ω = gradf ω t (x t ω) (x t ω) - g t ω)
    (hmom : HasBoundedSecondMoments P xBar z ΔBar σ)
    (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ 1 / (2 * L))
    (hη_eq : ∀ s < m, η (t₀ + s) = η₀) :
    let μBar := μ - γ
    ∫ ω, ‖x (t₀ + m) ω - xBar (t₀ + m) ω‖ ^ 2 ∂P ≤
      (1 - μBar * η₀) ^ m * ∫ ω, ‖x t₀ ω - xBar t₀ ω‖ ^ 2 ∂P +
        2 * (η₀ * σ ^ 2 / μBar + (ΔBar / (μBar * η₀)) ^ 2) := by
  intro μBar
  have hμBar_pos : 0 < μBar := sub_pos.2 hγμ
  have hC_nn : 0 ≤ 2 * (η₀ * σ ^ 2 / μBar + (ΔBar / (μBar * η₀)) ^ 2) := by positivity
  by_cases hsub : Subsingleton H
  · have hzero (k : ℕ) : (fun ω ↦ ‖x k ω - xBar k ω‖ ^ 2) = fun _ ↦ 0 := by
      ext ω
      simp [Subsingleton.elim (x k ω) (xBar k ω)]
    simp [hzero, hC_nn]
  · by_cases hΩ : IsEmpty Ω
    · simp [integral_of_isEmpty, hC_nn]
    · have : Nontrivial H := not_subsingleton_iff_nontrivial.1 hsub
      obtain ⟨ω₀⟩ := not_isEmpty_iff.1 hΩ
      have hμL : μ ≤ L := (hf ω₀ 0 0).mu_le_L
      have hL_pos : 0 < L := (hf ω₀ 0 0).pos_L
      have hη₀_lt : η₀ < 1 / L := hη₀_le.trans_lt (by
        rw [one_div_lt_one_div (mul_pos two_pos hL_pos) hL_pos]
        linarith)
      have hLη_le : L * η₀ ≤ 1 / 2 := by
        have hm := mul_le_mul_of_nonneg_left hη₀_le hL_pos.le
        have hEq : L * (1 / (2 * L)) = 1 / 2 := by field_simp [hL_pos.ne']
        linarith
      have h1L_pos : 0 < 1 - L * η₀ := by linarith
      have h1L_ge : 1 / 2 ≤ 1 - L * η₀ := by linarith
      have hμBar_le : μBar ≤ L := by simp only [μBar]; linarith
      have hμBar_η : μBar * η₀ ≤ 1 / 2 := by nlinarith
      have h1_nn : 0 ≤ 1 - μBar * η₀ := by linarith
      set C := 2 * (η₀ * σ ^ 2 / μBar + (ΔBar / (μBar * η₀)) ^ 2)
      have hstep : ∀ k < m,
          ∫ ω, ‖x (t₀ + k + 1) ω - xBar (t₀ + k + 1) ω‖ ^ 2 ∂P ≤
            (1 - μBar * η₀) * ∫ ω, ‖x (t₀ + k) ω - xBar (t₀ + k) ω‖ ^ 2 ∂P +
              (μBar * η₀) * C := by
        intro k hk
        have hηk : η (t₀ + k) = η₀ := hη_eq k hk
        have hpt : ∀ ω, ‖x (t₀ + k + 1) ω - xBar (t₀ + k + 1) ω‖ ^ 2 ≤
            (1 - μBar * η₀) * ‖x (t₀ + k) ω - xBar (t₀ + k) ω‖ ^ 2 +
              2 * η₀ * ⟪z (t₀ + k) ω, x (t₀ + k) ω - xBar (t₀ + k) ω⟫_ℝ +
              (η₀ ^ 2 / (1 - L * η₀)) * ‖z (t₀ + k) ω‖ ^ 2 +
              (1 + 1 / (μBar * η₀)) * ‖xBar (t₀ + k) ω - xBar (t₀ + k + 1) ω‖ ^ 2 := by
          intro ω
          have hrec := dist_recursion (xBar := fun s ↦ xBar s ω) (z := fun s ↦ z s ω)
            (hrun ω) (hf ω (t₀ + k)) (hr (t₀ + k)) hγ0 hγμ
            (hγ ω (t₀ + k)) (hxBar (t₀ + k) ω) (by rwa [hηk]) (hz_eq (t₀ + k) ω)
          dsimp only at hrec
          rwa [hηk] at hrec
        let f1 : Ω → ℝ := fun ω ↦ (1 - μBar * η₀) * ‖x (t₀ + k) ω - xBar (t₀ + k) ω‖ ^ 2
        let f2 : Ω → ℝ := fun ω ↦ 2 * η₀ * ⟪z (t₀ + k) ω, x (t₀ + k) ω - xBar (t₀ + k) ω⟫_ℝ
        let f3 : Ω → ℝ := fun ω ↦ (η₀ ^ 2 / (1 - L * η₀)) * ‖z (t₀ + k) ω‖ ^ 2
        let f4 : Ω → ℝ := fun ω ↦
          (1 + 1 / (μBar * η₀)) * ‖xBar (t₀ + k) ω - xBar (t₀ + k + 1) ω‖ ^ 2
        have hIntL : Integrable (fun ω ↦ ‖x (t₀ + k + 1) ω - xBar (t₀ + k + 1) ω‖ ^ 2) P :=
          integrable_sub_eqPoint_sq hf hr hγ0 hγμ hγ hxBar hrun hsf hz_eq hmom (t₀ + k + 1)
        have hInt1 : Integrable f1 P :=
          (integrable_sub_eqPoint_sq hf hr hγ0 hγμ hγ hxBar hrun hsf hz_eq hmom
            (t₀ + k)).const_mul _
        have hMemSub := IsPSGRun.memLp_two_sub_eqPoint hf hr hγ0 hγμ hγ hxBar hrun hsf hz_eq
          hmom (t₀ + k)
        have hIntIn : Integrable (fun ω ↦ ⟪z (t₀ + k) ω, x (t₀ + k) ω - xBar (t₀ + k) ω⟫_ℝ) P :=
          hsf.isMartingaleDifference.integrable_inner_right (hmom.memLp_two_noise hsf (t₀ + k))
            hMemSub
        have hInt2 : Integrable f2 P := hIntIn.const_mul _
        have hInt3 : Integrable f3 P := (hmom.integrable_noise_sq (t₀ + k)).const_mul _
        have hInt4 : Integrable f4 P := (hmom.integrable_drift_sq (t₀ + k)).const_mul _
        have hInt12 : Integrable (fun ω ↦ f1 ω + f2 ω) P := hInt1.add hInt2
        have hInt123 : Integrable (fun ω ↦ f1 ω + f2 ω + f3 ω) P := hInt12.add hInt3
        have hmono : ∫ ω, ‖x (t₀ + k + 1) ω - xBar (t₀ + k + 1) ω‖ ^ 2 ∂P ≤
            ∫ ω, (f1 ω + f2 ω + f3 ω + f4 ω) ∂P :=
          integral_mono hIntL (hInt123.add hInt4) hpt
        have hsplit_int : ∫ ω, (f1 ω + f2 ω + f3 ω + f4 ω) ∂P =
            ∫ ω, f1 ω ∂P + ∫ ω, f2 ω ∂P + ∫ ω, f3 ω ∂P + ∫ ω, f4 ω ∂P := by
          rw [integral_add hInt123 hInt4, integral_add hInt12 hInt3, integral_add hInt1 hInt2]
        have hf1_eq : ∫ ω, f1 ω ∂P =
            (1 - μBar * η₀) * ∫ ω, ‖x (t₀ + k) ω - xBar (t₀ + k) ω‖ ^ 2 ∂P :=
          integral_const_mul _ _
        have hf2_eq : ∫ ω, f2 ω ∂P = 0 := by
          rw [integral_const_mul, hsf.isMartingaleDifference.integral_inner_right_eq_zero
            (hsf.stronglyMeasurable_sub (t₀ + k)) (hmom.memLp_two_noise hsf (t₀ + k)) hMemSub,
            mul_zero]
        have hf3_eq : ∫ ω, f3 ω ∂P =
            (η₀ ^ 2 / (1 - L * η₀)) * ∫ ω, ‖z (t₀ + k) ω‖ ^ 2 ∂P :=
          integral_const_mul _ _
        have hf4_eq : ∫ ω, f4 ω ∂P =
            (1 + 1 / (μBar * η₀)) * ∫ ω, ‖xBar (t₀ + k) ω - xBar (t₀ + k + 1) ω‖ ^ 2 ∂P :=
          integral_const_mul _ _
        have hnoise : (η₀ ^ 2 / (1 - L * η₀)) * ∫ ω, ‖z (t₀ + k) ω‖ ^ 2 ∂P ≤
            2 * η₀ ^ 2 * σ ^ 2 := by
          have h1 : η₀ ^ 2 / (1 - L * η₀) ≤ 2 * η₀ ^ 2 := by
            rw [div_le_iff₀ h1L_pos]
            nlinarith [sq_nonneg η₀]
          have h2 := mul_le_mul_of_nonneg_left (hmom.integral_noise_sq_le (t₀ + k))
            (div_nonneg (sq_nonneg η₀) h1L_pos.le)
          have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg σ)
          linarith
        have hdrift : (1 + 1 / (μBar * η₀)) *
            ∫ ω, ‖xBar (t₀ + k) ω - xBar (t₀ + k + 1) ω‖ ^ 2 ∂P ≤
            (2 / (μBar * η₀)) * ΔBar ^ 2 := by
          have h1 : 1 + 1 / (μBar * η₀) ≤ 2 / (μBar * η₀) := by
            have hinv : 1 ≤ 1 / (μBar * η₀) :=
              (one_le_div (mul_pos hμBar_pos hη₀_pos)).2 (by linarith)
            have h2div : 2 / (μBar * η₀) = 1 / (μBar * η₀) + 1 / (μBar * η₀) := by ring
            linarith
          have hpos_coef : 0 ≤ 1 + 1 / (μBar * η₀) := by positivity
          have h2 := mul_le_mul_of_nonneg_left (hmom.integral_drift_sq_le (t₀ + k)) hpos_coef
          have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ΔBar)
          linarith
        have hC_eq : 2 * η₀ ^ 2 * σ ^ 2 + (2 / (μBar * η₀)) * ΔBar ^ 2 = (μBar * η₀) * C := by
          simp only [C]
          field_simp [hμBar_pos.ne', hη₀_pos.ne']
        linarith [hmono, hsplit_int, hf1_eq, hf2_eq, hf3_eq, hf4_eq, hnoise, hdrift, hC_eq]
      have hind : ∀ k ≤ m,
          ∫ ω, ‖x (t₀ + k) ω - xBar (t₀ + k) ω‖ ^ 2 ∂P ≤
            (1 - μBar * η₀) ^ k * ∫ ω, ‖x t₀ ω - xBar t₀ ω‖ ^ 2 ∂P + C := by
        intro k
        induction k with
        | zero =>
            intro _
            simp only [add_zero, pow_zero, one_mul, le_add_iff_nonneg_right]
            exact hC_nn
        | succ k ih =>
            intro hk
            have hk_lt : k < m := Nat.lt_of_succ_le hk
            have ihk := ih hk_lt.le
            have hs := hstep k hk_lt
            have hm := mul_le_mul_of_nonneg_left ihk h1_nn
            have hpow : (1 - μBar * η₀) * (1 - μBar * η₀) ^ k = (1 - μBar * η₀) ^ (k + 1) := by
              rw [pow_succ']
            have hC_comb : (1 - μBar * η₀) * C + (μBar * η₀) * C = C := by ring
            rw [Nat.add_assoc] at hs
            calc ∫ ω, ‖x (t₀ + (k + 1)) ω - xBar (t₀ + (k + 1)) ω‖ ^ 2 ∂P
                ≤ (1 - μBar * η₀) * ∫ ω, ‖x (t₀ + k) ω - xBar (t₀ + k) ω‖ ^ 2 ∂P +
                    (μBar * η₀) * C := hs
              _ ≤ (1 - μBar * η₀) * ((1 - μBar * η₀) ^ k *
                    ∫ ω, ‖x t₀ ω - xBar t₀ ω‖ ^ 2 ∂P + C) + (μBar * η₀) * C := by linarith [hm]
              _ = (1 - μBar * η₀) * (1 - μBar * η₀) ^ k *
                    ∫ ω, ‖x t₀ ω - xBar t₀ ω‖ ^ 2 ∂P + ((1 - μBar * η₀) * C + (μBar * η₀) * C) :=
                    by ring
              _ = (1 - μBar * η₀) ^ (k + 1) * ∫ ω, ‖x t₀ ω - xBar t₀ ω‖ ^ 2 ∂P + C := by
                    rw [hpow, hC_comb]
      exact hind m le_rfl

/-- **Expected distance (`cor1` & `thm:exp_dist_dec`)**: for constant learning rate
`0 < η ≤ 1 / (2 * L)`,
`𝔼[‖x t - xBar t‖^2] ≤ (1 - μBar * η)^t * 𝔼[‖x 0 - xBar 0‖^2] +`
`2 * (η * σ^2 / μBar + (ΔBar / (μBar * η))^2)`. -/
theorem expected_distance {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ η : ℝ} {f : Ω → ℕ → H → H → ℝ}
    {gradf : Ω → ℕ → H → H → H} {r : ℕ → H → EReal}
    {x g xBar z : ℕ → Ω → H}
    (hf : ∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y))
    (hr : ∀ t, InGamma0 (r t)) (hγ0 : 0 ≤ γ) (hγμ : γ < μ)
    (hγ : ∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ t ω, xBar t ω = eqPoint (f ω t) (r t))
    (hrun : ∀ ω, IsPSGRun r (fun _ ↦ η) (fun t ↦ g t ω) (fun t ↦ x t ω))
    (hsf : IsStochasticFramework P ℱ x xBar z)
    (hz_eq : ∀ t ω, z t ω = gradf ω t (x t ω) (x t ω) - g t ω)
    (hmom : HasBoundedSecondMoments P xBar z ΔBar σ)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / (2 * L)) (t : ℕ) :
    let μBar := μ - γ
    ∫ ω, ‖x t ω - xBar t ω‖ ^ 2 ∂P ≤
      (1 - μBar * η) ^ t * ∫ ω, ‖x 0 ω - xBar 0 ω‖ ^ 2 ∂P +
        2 * (η * σ ^ 2 / μBar + (ΔBar / (μBar * η)) ^ 2) := by
  simpa only [Nat.zero_add] using
    expected_distance_shift (t₀ := 0) (m := t) hf hr hγ0 hγμ hγ hxBar hrun hsf hz_eq hmom
      hη_pos hη_le (fun _ _ ↦ rfl)

end ExpectedDistance

/-! ### Asymptotic Tracking Error, Optimal Step Size, and Drift-to-Noise Dichotomy -/

section AsymptoticDichotomy

/-- Asymptotic constant-step distance tracking objective
`η * σ^2 / μBar + (ΔBar / (μBar * η))^2`. -/
def asympDistObj (μBar ΔBar σ η : ℝ) : ℝ :=
  η * σ ^ 2 / μBar + (ΔBar / (μBar * η)) ^ 2

/-- Unfolding identity for `asympDistObj`. -/
theorem asympDistObj_def (μBar ΔBar σ η : ℝ) :
    asympDistObj μBar ΔBar σ η = η * σ ^ 2 / μBar + (ΔBar / (μBar * η)) ^ 2 := rfl

/-- Nonnegativity of `asympDistObj` when `0 < μBar` and `0 ≤ η`. -/
theorem asympDistObj_nonneg {μBar ΔBar σ η : ℝ} (hμBar : 0 < μBar) (hη : 0 ≤ η) :
    0 ≤ asympDistObj μBar ΔBar σ η := by
  rw [asympDistObj_def]
  positivity

/-- Asymptotically optimal constant step size
`min (1 / (2 * L)) ((2 * ΔBar^2 / (μBar * σ^2))^(1/3))`. -/
def optStepSizeDist (μBar L ΔBar σ : ℝ) : ℝ :=
  min (1 / (2 * L)) ((2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3))

/-- Unfolding identity for `optStepSizeDist`. -/
theorem optStepSizeDist_def (μBar L ΔBar σ : ℝ) :
    optStepSizeDist μBar L ΔBar σ =
      min (1 / (2 * L)) ((2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3)) := rfl

/-- Positivity of `optStepSizeDist` when `0 < μBar, L, ΔBar, σ`. -/
theorem optStepSizeDist_pos {μBar L ΔBar σ : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hΔ : 0 < ΔBar) (hσ : 0 < σ) :
    0 < optStepSizeDist μBar L ΔBar σ := by
  rw [optStepSizeDist_def, lt_min_iff]
  exact ⟨by positivity, Real.rpow_pos_of_pos (by positivity) _⟩

/-- `optStepSizeDist μBar L ΔBar σ ≤ 1 / (2 * L)`. -/
theorem optStepSizeDist_le_inv_two_mul (μBar L ΔBar σ : ℝ) :
    optStepSizeDist μBar L ΔBar σ ≤ 1 / (2 * L) :=
  min_le_left _ _

/-- `optStepSizeDist` lies in `Set.Ioc 0 (1 / (2 * L))`. -/
theorem optStepSizeDist_mem_Ioc {μBar L ΔBar σ : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hΔ : 0 < ΔBar) (hσ : 0 < σ) :
    optStepSizeDist μBar L ΔBar σ ∈ Set.Ioc 0 (1 / (2 * L)) :=
  ⟨optStepSizeDist_pos hμBar hL hΔ hσ, optStepSizeDist_le_inv_two_mul μBar L ΔBar σ⟩

/-- Minimal asymptotic distance tracking error over `(0, 1 / (2 * L)]`. -/
def asympDistError (μBar L ΔBar σ : ℝ) : ℝ :=
  asympDistObj μBar ΔBar σ (optStepSizeDist μBar L ΔBar σ)

/-- Unfolding identity for `asympDistError`. -/
theorem asympDistError_def (μBar L ΔBar σ : ℝ) :
    asympDistError μBar L ΔBar σ =
      asympDistObj μBar ΔBar σ (optStepSizeDist μBar L ΔBar σ) := rfl

private lemma rpow_one_third_cube {a : ℝ} (ha : 0 ≤ a) :
    (a ^ ((1 : ℝ) / 3)) ^ 3 = a := by
  simpa only [Nat.cast_ofNat, one_div] using Real.rpow_inv_natCast_pow ha (by norm_num : 3 ≠ 0)

private lemma asympDistObj_min_unconstrained {μBar ΔBar σ η : ℝ}
    (hμBar : 0 < μBar) (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hη : 0 < η) :
    let ηu := (2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3)
    asympDistObj μBar ΔBar σ ηu ≤ asympDistObj μBar ΔBar σ η := by
  intro ηu
  have hηu_pos : 0 < ηu := Real.rpow_pos_of_pos (by positivity) _
  have hηu_cube : ηu ^ 3 = 2 * ΔBar ^ 2 / (μBar * σ ^ 2) := rpow_one_third_cube (by positivity)
  have hΔ_eq : ΔBar ^ 2 = μBar * σ ^ 2 * ηu ^ 3 / 2 := by
    rw [hηu_cube]
    field_simp [hμBar.ne', hσ.ne']
  have hdiff : asympDistObj μBar ΔBar σ η - asympDistObj μBar ΔBar σ ηu =
      (σ ^ 2 / (2 * μBar * η ^ 2)) * ((η - ηu) ^ 2 * (2 * η + ηu)) := by
    simp only [asympDistObj_def]
    have h1 : (ΔBar / (μBar * η)) ^ 2 = σ ^ 2 * ηu ^ 3 / (2 * μBar * η ^ 2) := by
      rw [div_pow, mul_pow, hΔ_eq]
      field_simp [hμBar.ne', hη.ne']
    have h2 : (ΔBar / (μBar * ηu)) ^ 2 = σ ^ 2 * ηu / (2 * μBar) := by
      rw [div_pow, mul_pow, hΔ_eq]
      field_simp [hμBar.ne', hηu_pos.ne']
    rw [h1, h2]
    field_simp [hμBar.ne', hη.ne']
    ring
  have hnn : 0 ≤ (σ ^ 2 / (2 * μBar * η ^ 2)) * ((η - ηu) ^ 2 * (2 * η + ηu)) := by positivity
  linarith [hdiff, hnn]

private lemma asympDistObj_antitone_le {μBar ΔBar σ η₁ η₂ : ℝ}
    (hμBar : 0 < μBar) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hη₁ : 0 < η₁) (hη₁₂ : η₁ ≤ η₂)
    (hη₂ : η₂ ≤ (2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3)) :
    asympDistObj μBar ΔBar σ η₂ ≤ asympDistObj μBar ΔBar σ η₁ := by
  set ηu := (2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3)
  have hη₂_pos : 0 < η₂ := hη₁.trans_le hη₁₂
  have hηu_cube : ηu ^ 3 = 2 * ΔBar ^ 2 / (μBar * σ ^ 2) := rpow_one_third_cube (by positivity)
  have hΔ_eq : ΔBar ^ 2 = μBar * σ ^ 2 * ηu ^ 3 / 2 := by
    rw [hηu_cube]
    field_simp [hμBar.ne', hσ.ne']
  have hdiff : asympDistObj μBar ΔBar σ η₁ - asympDistObj μBar ΔBar σ η₂ =
      (σ ^ 2 / (2 * μBar * η₁ ^ 2 * η₂ ^ 2)) *
        ((η₂ - η₁) * (ηu ^ 3 * (η₁ + η₂) - 2 * η₁ ^ 2 * η₂ ^ 2)) := by
    simp only [asympDistObj_def]
    have h1 : (ΔBar / (μBar * η₁)) ^ 2 = σ ^ 2 * ηu ^ 3 / (2 * μBar * η₁ ^ 2) := by
      rw [div_pow, mul_pow, hΔ_eq]
      field_simp [hμBar.ne', hη₁.ne']
    have h2 : (ΔBar / (μBar * η₂)) ^ 2 = σ ^ 2 * ηu ^ 3 / (2 * μBar * η₂ ^ 2) := by
      rw [div_pow, mul_pow, hΔ_eq]
      field_simp [hμBar.ne', hη₂_pos.ne']
    rw [h1, h2]
    field_simp [hμBar.ne', hη₁.ne', hη₂_pos.ne']
    ring
  have hη₁_le : η₁ ≤ ηu := hη₁₂.trans hη₂
  have hbd1 : η₁ ^ 2 * η₂ ^ 2 ≤ ηu ^ 3 * η₁ := by
    have hmul : η₁ * η₂ ^ 2 ≤ ηu * ηu ^ 2 :=
      mul_le_mul hη₁_le (pow_le_pow_left₀ hη₂_pos.le hη₂ 2) (sq_nonneg _) (hη₁.le.trans hη₁_le)
    nlinarith [mul_le_mul_of_nonneg_right hmul hη₁.le]
  have hbd2 : η₁ ^ 2 * η₂ ^ 2 ≤ ηu ^ 3 * η₂ := by
    have hmul : η₁ ^ 2 * η₂ ≤ ηu ^ 2 * ηu :=
      mul_le_mul (pow_le_pow_left₀ hη₁.le hη₁_le 2) hη₂ hη₂_pos.le (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right hmul hη₂_pos.le]
  have hfac : 0 ≤ (η₂ - η₁) * (ηu ^ 3 * (η₁ + η₂) - 2 * η₁ ^ 2 * η₂ ^ 2) :=
    mul_nonneg (sub_nonneg.2 hη₁₂) (by linarith)
  have hnn : 0 ≤ (σ ^ 2 / (2 * μBar * η₁ ^ 2 * η₂ ^ 2)) *
      ((η₂ - η₁) * (ηu ^ 3 * (η₁ + η₂) - 2 * η₁ ^ 2 * η₂ ^ 2)) :=
    mul_nonneg (by positivity) hfac
  linarith [hdiff, hnn]

/-- Optimality of `optStepSizeDist` for minimizing `asympDistObj` over `Set.Ioc 0 (1 / (2 * L))`. -/
theorem asympDistError_le_asympDistObj {μBar L ΔBar σ η : ℝ}
    (hμBar : 0 < μBar) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hη : η ∈ Set.Ioc 0 (1 / (2 * L))) :
    asympDistError μBar L ΔBar σ ≤ asympDistObj μBar ΔBar σ η := by
  rw [asympDistError_def, optStepSizeDist_def]
  set ηu := (2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3)
  by_cases h : ηu ≤ 1 / (2 * L)
  · rw [min_eq_right h]
    exact asympDistObj_min_unconstrained hμBar hΔ hσ hη.1
  · have hlt : 1 / (2 * L) ≤ ηu := (not_le.1 h).le
    rw [min_eq_left hlt]
    exact asympDistObj_antitone_le hμBar hΔ hσ hη.1 hη.2 hlt

/-- Low drift-to-noise regime condition `ΔBar / σ < √(μBar / (16 * L^3))`. -/
def IsLowDriftToNoiseDist (μBar L ΔBar σ : ℝ) : Prop :=
  ΔBar / σ < Real.sqrt (μBar / (16 * L ^ 3))

/-- Unfolding identity for `IsLowDriftToNoiseDist`. -/
theorem isLowDriftToNoiseDist_def (μBar L ΔBar σ : ℝ) :
    IsLowDriftToNoiseDist μBar L ΔBar σ = (ΔBar / σ < Real.sqrt (μBar / (16 * L ^ 3))) := rfl

/-- Logical characterization of `IsLowDriftToNoiseDist`. -/
@[simp, grind =]
theorem isLowDriftToNoiseDist_iff {μBar L ΔBar σ : ℝ} :
    IsLowDriftToNoiseDist μBar L ΔBar σ ↔ ΔBar / σ < Real.sqrt (μBar / (16 * L ^ 3)) := Iff.rfl

/-- Equivalent cube-root step-size characterization of the low drift-to-noise regime:
`ΔBar / σ < √(μBar / (16 * L^3)) ↔ (2 * ΔBar^2 / (μBar * σ^2))^(1/3) < 1 / (2 * L)`. -/
theorem isLowDriftToNoiseDist_iff_rpow_lt {μBar L ΔBar σ : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hΔ : 0 < ΔBar) (hσ : 0 < σ) :
    IsLowDriftToNoiseDist μBar L ΔBar σ ↔
      (2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3) < 1 / (2 * L) := by
  rw [isLowDriftToNoiseDist_iff]
  have h1 : ΔBar / σ < Real.sqrt (μBar / (16 * L ^ 3)) ↔
      (ΔBar / σ) ^ 2 < μBar / (16 * L ^ 3) := by
    rw [Real.lt_sqrt (by positivity)]
  have h2 : (2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3) < 1 / (2 * L) ↔
      2 * ΔBar ^ 2 / (μBar * σ ^ 2) < (1 / (2 * L)) ^ 3 := by
    rw [← pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0),
      rpow_one_third_cube (by positivity)]
  rw [h1, h2]
  have h_iff : (ΔBar / σ) ^ 2 < μBar / (16 * L ^ 3) ↔
      2 * ΔBar ^ 2 / (μBar * σ ^ 2) < (1 / (2 * L)) ^ 3 := by
    rw [div_pow, div_lt_div_iff₀ (sq_pos_of_pos hσ) (by positivity),
      div_lt_iff₀ (by positivity)]
    have hL3 : (1 / (2 * L)) ^ 3 * (μBar * σ ^ 2) = μBar * σ ^ 2 / (8 * L ^ 3) := by ring
    rw [hL3, lt_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  exact h_iff

/-- In the low drift-to-noise regime, `optStepSizeDist` equals
`(2 * ΔBar^2 / (μBar * σ^2))^(1/3)`. -/
theorem optStepSizeDist_of_isLowDriftToNoiseDist {μBar L ΔBar σ : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hlow : IsLowDriftToNoiseDist μBar L ΔBar σ) :
    optStepSizeDist μBar L ΔBar σ = (2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3) :=
  min_eq_right ((isLowDriftToNoiseDist_iff_rpow_lt hμBar hL hΔ hσ).1 hlow).le

/-- In the low drift-to-noise regime, `optStepSizeDist < 1 / (2 * L)`. -/
theorem optStepSizeDist_lt_of_isLowDriftToNoiseDist {μBar L ΔBar σ : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hlow : IsLowDriftToNoiseDist μBar L ΔBar σ) :
    optStepSizeDist μBar L ΔBar σ < 1 / (2 * L) := by
  rw [optStepSizeDist_of_isLowDriftToNoiseDist hμBar hL hΔ hσ hlow]
  exact (isLowDriftToNoiseDist_iff_rpow_lt hμBar hL hΔ hσ).1 hlow

/-- Exact algebraic evaluation of `asympDistObj` and `2 * asympDistObj` at the unconstrained
minimizer `ηStar = (2 * ΔBar^2 / (μBar * σ^2))^(1/3)`. -/
theorem asympDistObj_at_opt_eq {μBar ΔBar σ : ℝ}
    (hμBar : 0 < μBar) (hΔ : 0 < ΔBar) (hσ : 0 < σ) :
    let ηStar := (2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3)
    let EBar := (ΔBar * σ ^ 2 / μBar ^ 2) ^ ((2 : ℝ) / 3)
    asympDistObj μBar ΔBar σ ηStar = (27 / 4 : ℝ) ^ ((1 : ℝ) / 3) * EBar ∧
      2 * asympDistObj μBar ΔBar σ ηStar = (54 : ℝ) ^ ((1 : ℝ) / 3) * EBar := by
  intro ηStar EBar
  have hη_pos : 0 < ηStar := Real.rpow_pos_of_pos (by positivity) _
  have hη_cube : ηStar ^ 3 = 2 * ΔBar ^ 2 / (μBar * σ ^ 2) := rpow_one_third_cube (by positivity)
  have hE_pos : 0 < EBar := Real.rpow_pos_of_pos (by positivity) _
  have hE_cube : EBar ^ 3 = (ΔBar * σ ^ 2 / μBar ^ 2) ^ 2 := by
    simp only [EBar]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hobj_eq : asympDistObj μBar ΔBar σ ηStar = (3 / 2) * ηStar * σ ^ 2 / μBar := by
    rw [asympDistObj_def]
    have h2 : (ΔBar / (μBar * ηStar)) ^ 2 = ηStar * σ ^ 2 / (2 * μBar) := by
      have hΔ_eq : ΔBar ^ 2 = μBar * σ ^ 2 * ηStar ^ 3 / 2 := by
        rw [hη_cube]
        field_simp [hμBar.ne', hσ.ne']
      rw [div_pow, mul_pow, hΔ_eq]
      field_simp [hμBar.ne', hη_pos.ne']
    rw [h2]
    ring
  have h1 : asympDistObj μBar ΔBar σ ηStar = (27 / 4 : ℝ) ^ ((1 : ℝ) / 3) * EBar := by
    rw [hobj_eq]
    refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).1 ?_
    rw [mul_pow, rpow_one_third_cube (by norm_num), hE_cube]
    have hcub : ((3 / 2 : ℝ) * ηStar * σ ^ 2 / μBar) ^ 3 =
        (27 / 8 : ℝ) * ηStar ^ 3 * σ ^ 6 / μBar ^ 3 := by ring
    rw [hcub, hη_cube]
    field_simp [hμBar.ne', hσ.ne']
    ring
  have h2 : 2 * asympDistObj μBar ΔBar σ ηStar = (54 : ℝ) ^ ((1 : ℝ) / 3) * EBar := by
    rw [h1]
    refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).1 ?_
    rw [mul_pow, mul_pow, mul_pow, rpow_one_third_cube (by norm_num),
      rpow_one_third_cube (by norm_num)]
    ring
  exact ⟨h1, h2⟩

/-- Exact low-drift-to-noise scaling of `asympDistError`:
`asympDistError μBar L ΔBar σ = (27 / 4)^(1/3) * (ΔBar * σ^2 / μBar^2)^(2/3)`. -/
theorem asympDistError_of_isLowDriftToNoiseDist {μBar L ΔBar σ : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hlow : IsLowDriftToNoiseDist μBar L ΔBar σ) :
    asympDistError μBar L ΔBar σ =
      (27 / 4 : ℝ) ^ ((1 : ℝ) / 3) * (ΔBar * σ ^ 2 / μBar ^ 2) ^ ((2 : ℝ) / 3) := by
  rw [asympDistError_def, optStepSizeDist_of_isLowDriftToNoiseDist hμBar hL hΔ hσ hlow]
  exact (asympDistObj_at_opt_eq hμBar hΔ hσ).1

/-- Two-sided scaling bounds in the low drift-to-noise regime:
`(ΔBar * σ^2 / μBar^2)^(2/3) ≤ asympDistError μBar L ΔBar σ ≤ 2 * (ΔBar * σ^2 / μBar^2)^(2/3)`. -/
theorem asympDistError_bounds_of_isLowDriftToNoiseDist {μBar L ΔBar σ : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hlow : IsLowDriftToNoiseDist μBar L ΔBar σ) :
    let EBar := (ΔBar * σ ^ 2 / μBar ^ 2) ^ ((2 : ℝ) / 3)
    EBar ≤ asympDistError μBar L ΔBar σ ∧ asympDistError μBar L ΔBar σ ≤ 2 * EBar := by
  intro EBar
  rw [asympDistError_of_isLowDriftToNoiseDist hμBar hL hΔ hσ hlow]
  have hE_nn : 0 ≤ EBar := by positivity
  have hlo : (1 : ℝ) ≤ (27 / 4 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : 3 ≠ 0),
      rpow_one_third_cube (by norm_num)]
    norm_num
  have hhi : (27 / 4 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 3 ≠ 0),
      rpow_one_third_cube (by norm_num)]
    norm_num
  exact ⟨by simpa only [one_mul] using mul_le_mul_of_nonneg_right hlo hE_nn,
    mul_le_mul_of_nonneg_right hhi hE_nn⟩

/-- In the high drift-to-noise regime, `optStepSizeDist` saturates at `1 / (2 * L)`. -/
theorem optStepSizeDist_of_not_isLowDriftToNoiseDist {μBar L ΔBar σ : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hhigh : ¬ IsLowDriftToNoiseDist μBar L ΔBar σ) :
    optStepSizeDist μBar L ΔBar σ = 1 / (2 * L) := by
  have hle : 1 / (2 * L) ≤ (2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3) := by
    contrapose! hhigh
    exact (isLowDriftToNoiseDist_iff_rpow_lt hμBar hL hΔ hσ).2 hhigh
  exact min_eq_left hle

/-- High drift-to-noise expression and two-sided scaling of `asympDistError`:
`(1/2) * (σ^2 / (μBar * L) + (L * ΔBar / μBar)^2) ≤ asympDistError ≤`
`4 * (σ^2 / (μBar * L) + (L * ΔBar / μBar)^2)`. -/
theorem asympDistError_of_not_isLowDriftToNoiseDist {μBar L ΔBar σ : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hhigh : ¬ IsLowDriftToNoiseDist μBar L ΔBar σ) :
    asympDistError μBar L ΔBar σ = σ ^ 2 / (2 * μBar * L) + 4 * (L * ΔBar / μBar) ^ 2 ∧
      (1 / 2 : ℝ) * (σ ^ 2 / (μBar * L) + (L * ΔBar / μBar) ^ 2) ≤
        asympDistError μBar L ΔBar σ ∧
      asympDistError μBar L ΔBar σ ≤
        4 * (σ ^ 2 / (μBar * L) + (L * ΔBar / μBar) ^ 2) := by
  have heq : asympDistError μBar L ΔBar σ =
      σ ^ 2 / (2 * μBar * L) + 4 * (L * ΔBar / μBar) ^ 2 := by
    rw [asympDistError_def, optStepSizeDist_of_not_isLowDriftToNoiseDist hμBar hL hΔ hσ hhigh,
      asympDistObj_def]
    field_simp [hμBar.ne', hL.ne']
    ring
  have h1 : 0 ≤ σ ^ 2 / (μBar * L) := by positivity
  have h2 : 0 ≤ (L * ΔBar / μBar) ^ 2 := sq_nonneg _
  have heq' : σ ^ 2 / (2 * μBar * L) = (1 / 2 : ℝ) * (σ ^ 2 / (μBar * L)) := by ring
  refine ⟨heq, ?_, ?_⟩ <;> rw [heq, heq'] <;> linarith

end AsymptoticDichotomy

end Papers.arxiv_2108_07356
