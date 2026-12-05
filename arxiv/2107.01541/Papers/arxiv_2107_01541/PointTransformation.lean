module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Kunze, "A second look at the Kurth
   solution in galactic dynamics", arXiv:2107.01541, https://arxiv.org/abs/2107.01541 (Kinetic
   and Related Models, DOI: 10.3934/krm.2021028). Original paper copyright (c) 2021 Markus Kunze,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original author is implied. See
   README.md.
-/

public import Papers.arxiv_2107_01541.HamiltonianJacobian
public import Papers.arxiv_2107_01541.KurthSolution

/-!
# Algebraic Elimination, Symplectic Point Transformations, and Separation of Variables

Formalizes the Section 2 algebraic elimination, quadratic momentum representation,
zero-momentum radial PDE, symplectic generating-function point-transformation step, radial
linearization ODE, and separation-of-variables lemmas leading up to Theorem `\ref{mainthm}` in
Markus Kunze, *A second look at the Kurth solution in galactic dynamics* (`arXiv:2107.01541`).

## Main declarations

* `Papers.«arxiv-2107.01541».radial_pde_transport_eq`: transport equation `(\ref{carca})`,
  `r^3 (∂_t P + p_r ∂_r P) + R^2 (R - r) U'(R) ∂_{p_r} P = 0`.
* `Papers.«arxiv-2107.01541».p_sq_diff_eq`, `Papers.«arxiv-2107.01541».p_sub_p_zero_mul_eq`,
  `Papers.«arxiv-2107.01541».p_explicit_formula_of_ne_zero`,
  `Papers.«arxiv-2107.01541».p_explicit_formula`: integration of `∂_{p_r}(P^2)` and
  `∂_r R · ∂_{p_r} P = 1` yielding the quadratic-in-`p_r` representation `(\ref{witit})`.
* `Papers.«arxiv-2107.01541».radial_pde_at_zero_momentum`: `p_r = 0` evaluation `(\ref{haberl})`
  expressing `R^2 (R - r) U'(R) / ∂_r R` in terms of `R`, `∂_t R`, `∂_r R`, `∂^2_{tr} R`,
  `∂^2_{tt} R`.
* `Papers.«arxiv-2107.01541».exists_symplectic_point_potential_of_unit_jacobian`: unit-Jacobian
  generating function point transformation `P = (∂_r R)^{-1} (p_r - ∂_r v)` (`\ref{Pmitv}`) on
  open rectangles with `∂_r R > 0` and `∂_{p_r} R = 0`.
* `Papers.«arxiv-2107.01541».radial_ode_of_point_transformation`: cubic relation
  `(∂_r R)^3 r^3 / R^3 = 1`, hence `∂_r R = R / r`, and `∂_r v = -(∂_r R)^2 ∂_t R r^3 / R^3`
  (`\ref{drv}`).
* `Papers.«arxiv-2107.01541».scale_linear_in_radius_of_radial_ode`:
  integration of `∂_r R = R / r` from `r = δ → 0` yielding `R(t, r) = a(t) r`.
* `Papers.«arxiv-2107.01541».haberl_linear_scale_eq`,
  `Papers.«arxiv-2107.01541».separation_of_variables_potential_and_scale`: separation of variables
  `(\ref{sepi})` showing `uQ'(R') / R' = α = (2 a'^2 - a a'') / (a^5 (a - 1))`.
* `Papers.«arxiv-2107.01541».p_formula_of_linear_scale`,
  `Papers.«arxiv-2107.01541».deriv_deriv_uQ_zero_eq`: recovery of `P = φ p_r - φ' r` and
  `α = uQ''(0)`.

## Source correspondence

* `main.tex`:
  * Section 2, equations `(\ref{carca})`--`(\ref{sepi})` (lines 510--650).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2107_01541

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Interval Laplacian Real RealInnerProductSpace Topology

/-! ### 1. Algebraic Transport Elimination and Quadratic Representation in $p_r$ -/

section AlgebraicElimination

/-- **Radial PDE transport elimination**: combining the two reduced Vlasov equations and
radial force matching `deriv (uF t) r = (R^2 / r^2) * deriv uQ R` gives
`r^3 (∂_t P + p_r ∂_r P) + R^2 (R - r) uQ'(R) ∂_{p_r} P = 0` whenever `P ≠ 0`. -/
theorem radial_pde_transport_eq {R P : ℝ → ℝ → ℝ → ℝ} {uQ : ℝ → ℝ} {uF : ℝ → ℝ → ℝ}
    {t r p_r : ℝ} (hr : r ≠ 0) (hR0 : R t r p_r ≠ 0) (hP0 : P t r p_r ≠ 0)
    (htra1 : P t r p_r * (deriv (fun s ↦ P s r p_r) t +
        p_r * partialFst (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, p_r) -
        deriv (uF t) r * partialSnd (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, p_r)) +
      deriv uQ (R t r p_r) * (deriv (fun s ↦ R s r p_r) t +
        p_r * partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r)) = 0)
    (htra2 : P t r p_r * partialSnd (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, p_r) / r ^ 3 -
      (deriv (fun s ↦ R s r p_r) t +
        p_r * partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r)) / R t r p_r ^ 3 = 0)
    (humd : deriv (uF t) r = (R t r p_r ^ 2 / r ^ 2) * deriv uQ (R t r p_r)) :
    r ^ 3 * (deriv (fun s ↦ P s r p_r) t +
        p_r * partialFst (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, p_r)) +
      R t r p_r ^ 2 * (R t r p_r - r) * deriv uQ (R t r p_r) *
        partialSnd (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, p_r) = 0 := by
  let R₀ := R t r p_r
  let P₀ := P t r p_r
  let dtP := deriv (fun s ↦ P s r p_r) t
  let drP := partialFst (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, p_r)
  let dpP := partialSnd (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, p_r)
  let dtR := deriv (fun s ↦ R s r p_r) t
  let drR := partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r)
  have hconv : dtR + p_r * drR = R₀ ^ 3 * P₀ * dpP / r ^ 3 := by
    dsimp only [R₀, P₀, dtR, drR, dpP]
    have h := congrArg (· * R₀ ^ 3) htra2
    dsimp only [R₀] at h
    field_simp [hr, hR0] at h ⊢
    linarith
  have hsub : P₀ / r ^ 3 * (r ^ 3 * (dtP + p_r * drP) + R₀ ^ 2 * (R₀ - r) * deriv uQ R₀ * dpP) =
      0 := by
    calc
      P₀ / r ^ 3 * (r ^ 3 * (dtP + p_r * drP) + R₀ ^ 2 * (R₀ - r) * deriv uQ R₀ * dpP)
          = P₀ * (dtP + p_r * drP - (R₀ ^ 2 / r ^ 2) * deriv uQ R₀ * dpP) +
            deriv uQ R₀ * (R₀ ^ 3 * P₀ * dpP / r ^ 3) := by
          field_simp [hr]
          ring
      _ = P₀ * (dtP + p_r * drP - deriv (uF t) r * dpP) + deriv uQ R₀ * (dtR + p_r * drR) := by
          rw [← humd, ← hconv]
      _ = 0 := htra1
  exact (mul_eq_zero.mp hsub).resolve_left (div_ne_zero hP0 (pow_ne_zero 3 hr))

/-- **Quadratic integration of `P^2` in `p_r`**: when `R` is independent of `p_r` and `P` is
differentiable in `p_r` along `uIcc 0 p_r`, integrating
`∂_{p_r}(P^2) = 2 (r^3 / R^3) (∂_t R + p_r ∂_r R)` yields
`P(t, r, p_r)^2 - P(t, r, 0)^2 = 2 (r^3 / R^3) p_r ∂_t R + (r^3 / R^3) p_r^2 ∂_r R`. -/
theorem p_sq_diff_eq {R₀ : ℝ → ℝ → ℝ} {P : ℝ → ℝ → ℝ → ℝ} {t r : ℝ} (p_r : ℝ)
    (hP_diff : ∀ y ∈ Set.uIcc 0 p_r,
      DifferentiableAt ℝ (fun q : ℝ ↦ P t r q) y)
    (htra2 : ∀ y ∈ Set.uIcc 0 p_r,
      P t r y * partialSnd (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, y) / r ^ 3 -
        (deriv (fun s ↦ R₀ s r) t + y * deriv (R₀ t) r) / R₀ t r ^ 3 = 0)
    (hr : r ≠ 0) (hR : R₀ t r ≠ 0) :
    P t r p_r ^ 2 - P t r 0 ^ 2 =
      2 * (r ^ 3 / R₀ t r ^ 3) * p_r * deriv (fun s ↦ R₀ s r) t +
        (r ^ 3 / R₀ t r ^ 3) * p_r ^ 2 * deriv (R₀ t) r := by
  let dtR := deriv (fun s ↦ R₀ s r) t
  let drR := deriv (R₀ t) r
  let f : ℝ → ℝ := fun y ↦ P t r y ^ 2
  let g : ℝ → ℝ := fun y ↦ 2 * (r ^ 3 / R₀ t r ^ 3) * (dtR + y * drR)
  have hderiv : ∀ y ∈ Set.uIcc 0 p_r, HasDerivAt f (g y) y := by
    intro y hy
    have hdp := (hP_diff y hy).hasDerivAt
    have hsq : HasDerivAt f (2 * P t r y * deriv (fun q ↦ P t r q) y) y := by
      simpa [f] using hdp.fun_pow 2
    have h2 : g y = 2 * P t r y * partialSnd (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, y) := by
      have h := htra2 y hy
      dsimp only [g, dtR, drR]
      field_simp [hr, hR] at h ⊢
      linarith
    rwa [h2, partialSnd_def]
  have hint : IntervalIntegrable g volume 0 p_r := by
    have hcont_g : Continuous g := by dsimp [g]; fun_prop
    exact hcont_g.intervalIntegrable 0 p_r
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hint_g : (∫ y in (0 : ℝ)..p_r, g y) =
      2 * (r ^ 3 / R₀ t r ^ 3) * p_r * dtR + (r ^ 3 / R₀ t r ^ 3) * p_r ^ 2 * drR := by
    let F : ℝ → ℝ := fun y ↦ 2 * (r ^ 3 / R₀ t r ^ 3) * dtR * y +
      (r ^ 3 / R₀ t r ^ 3) * drR * y ^ 2
    have hF_deriv : ∀ y ∈ Set.uIcc 0 p_r, HasDerivAt F (g y) y := fun y _ ↦ by
      have ha : HasDerivAt (fun q : ℝ ↦ 2 * (r ^ 3 / R₀ t r ^ 3) * dtR * q)
          (2 * (r ^ 3 / R₀ t r ^ 3) * dtR) y := by
        simpa using (hasDerivAt_id y).const_mul (2 * (r ^ 3 / R₀ t r ^ 3) * dtR)
      have hb : HasDerivAt (fun q : ℝ ↦ (r ^ 3 / R₀ t r ^ 3) * drR * q ^ 2)
          ((r ^ 3 / R₀ t r ^ 3) * drR * (2 * y)) y := by
        simpa using (hasDerivAt_pow 2 y).const_mul ((r ^ 3 / R₀ t r ^ 3) * drR)
      refine (ha.add hb).congr_deriv ?_
      dsimp only [g]
      ring
    have hF_int := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint
    rw [hF_int]
    dsimp only [F]
    ring
  linarith

/-- **Linear integration of `∂_{p_r} P` in `p_r`**: when `∂_r R · ∂_{p_r} P = 1` on `uIcc 0 p_r`,
`∂_r R · (P(t, r, p_r) - P(t, r, 0)) = p_r`. -/
theorem p_sub_p_zero_mul_eq {R₀ : ℝ → ℝ → ℝ} {P : ℝ → ℝ → ℝ → ℝ} {t r p_r : ℝ}
    (hP_diff : ∀ y ∈ Set.uIcc 0 p_r, DifferentiableAt ℝ (fun q : ℝ ↦ P t r q) y)
    (hprod : ∀ y ∈ Set.uIcc 0 p_r,
      deriv (R₀ t) r * partialSnd (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, y) = 1) :
    deriv (R₀ t) r * (P t r p_r - P t r 0) = p_r := by
  have hdr_ne : deriv (R₀ t) r ≠ 0 := fun hz ↦ by
    have h0 := hprod 0 Set.left_mem_uIcc
    rw [hz, zero_mul] at h0
    exact zero_ne_one h0
  have hderiv : ∀ y ∈ Set.uIcc 0 p_r, HasDerivAt (fun q ↦ P t r q) (deriv (R₀ t) r)⁻¹ y := by
    intro y hy
    have hp := (hP_diff y hy).hasDerivAt
    have h1 := hprod y hy
    rw [partialSnd_def] at h1
    have hd_eq : deriv (fun q ↦ P t r q) y = (deriv (R₀ t) r)⁻¹ :=
      eq_inv_of_mul_eq_one_right h1
    rwa [hd_eq] at hp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hftc
  have h2 : P t r p_r - P t r 0 = p_r * (deriv (R₀ t) r)⁻¹ := hftc.symm
  rw [h2]
  field_simp [hdr_ne]

/-- **Explicit momentum representation for `p_r ≠ 0`**: from the quadratic difference for `P^2`
and `∂_r R · (P(t, r, p_r) - P(t, r, 0)) = p_r`, for `p_r ≠ 0` we have
`P(t, r, p_r) = p_r / (2 ∂_r R) + (∂_r R) (r^3 / R^3) (∂_t R + p_r ∂_r R / 2)`. -/
theorem p_explicit_formula_of_ne_zero {R₀ : ℝ → ℝ → ℝ} {P : ℝ → ℝ → ℝ → ℝ} {t r p_r : ℝ}
    (hp : p_r ≠ 0) (hdr : deriv (R₀ t) r ≠ 0)
    (hsq : P t r p_r ^ 2 - P t r 0 ^ 2 =
      2 * (r ^ 3 / R₀ t r ^ 3) * p_r * deriv (fun s ↦ R₀ s r) t +
        (r ^ 3 / R₀ t r ^ 3) * p_r ^ 2 * deriv (R₀ t) r)
    (hlin : deriv (R₀ t) r * (P t r p_r - P t r 0) = p_r) :
    P t r p_r = p_r / (2 * deriv (R₀ t) r) +
      deriv (R₀ t) r * (r ^ 3 / R₀ t r ^ 3) *
        (deriv (fun s ↦ R₀ s r) t + p_r * deriv (R₀ t) r / 2) := by
  have hsub : P t r p_r - P t r 0 = p_r / deriv (R₀ t) r := by
    field_simp [hdr]
    linarith
  have hadd : P t r p_r + P t r 0 =
      2 * deriv (R₀ t) r * (r ^ 3 / R₀ t r ^ 3) * deriv (fun s ↦ R₀ s r) t +
        deriv (R₀ t) r * (r ^ 3 / R₀ t r ^ 3) * p_r * deriv (R₀ t) r := by
    have hmul : (p_r / deriv (R₀ t) r) * (P t r p_r + P t r 0) =
        (p_r / deriv (R₀ t) r) * (2 * deriv (R₀ t) r * (r ^ 3 / R₀ t r ^ 3) *
          deriv (fun s ↦ R₀ s r) t + deriv (R₀ t) r * (r ^ 3 / R₀ t r ^ 3) * p_r *
          deriv (R₀ t) r) := by
      have h1 : (p_r / deriv (R₀ t) r) * (P t r p_r + P t r 0) = P t r p_r ^ 2 - P t r 0 ^ 2 := by
        rw [← hsub]; ring
      rw [h1, hsq]
      field_simp [hdr]
    exact mul_left_cancel₀ (div_ne_zero hp hdr) hmul
  have havg : P t r p_r = ((P t r p_r - P t r 0) + (P t r p_r + P t r 0)) / 2 := by ring
  rw [havg, hsub, hadd]
  ring

/-- **Extension of the explicit momentum formula to all `p_r` (including `p_r = 0`) by continuity
in `p_r`**. -/
theorem p_explicit_formula {R₀ : ℝ → ℝ → ℝ} {P : ℝ → ℝ → ℝ → ℝ} {t r : ℝ}
    (hP_cont : Continuous (fun q : ℝ ↦ P t r q))
    (hformula_ne : ∀ p_r : ℝ, p_r ≠ 0 →
      P t r p_r = p_r / (2 * deriv (R₀ t) r) +
        deriv (R₀ t) r * (r ^ 3 / R₀ t r ^ 3) *
          (deriv (fun s ↦ R₀ s r) t + p_r * deriv (R₀ t) r / 2)) (p_r : ℝ) :
    P t r p_r = p_r / (2 * deriv (R₀ t) r) +
      deriv (R₀ t) r * (r ^ 3 / R₀ t r ^ 3) *
        (deriv (fun s ↦ R₀ s r) t + p_r * deriv (R₀ t) r / 2) := by
  by_cases hp : p_r = 0
  · subst hp
    let rhs : ℝ → ℝ := fun q ↦ q / (2 * deriv (R₀ t) r) +
      deriv (R₀ t) r * (r ^ 3 / R₀ t r ^ 3) *
        (deriv (fun s ↦ R₀ s r) t + q * deriv (R₀ t) r / 2)
    have hrhs_cont : Continuous rhs := by dsimp [rhs]; fun_prop
    have hev : (fun q : ℝ ↦ P t r q) =ᶠ[𝓝[≠] (0 : ℝ)] rhs :=
      eventually_nhdsWithin_of_forall fun q hq ↦ hformula_ne q hq
    exact tendsto_nhds_unique_of_eventuallyEq
      (hP_cont.continuousAt.mono_left nhdsWithin_le_nhds)
      (hrhs_cont.continuousAt.mono_left nhdsWithin_le_nhds) hev
  · exact hformula_ne p_r hp

/-- **Zero-momentum radial PDE evaluation**: when `R₀` is `C²` in `(t, r)` near `(t, r)` and
`P(s, r, 0) = (∂_r R₀) (r^3 / R₀^3) (∂_t R₀)` near `t` satisfies the radial transport equation at
`p_r = 0`, we obtain
`(r^6 / R^3) (∂²_{tr} R · ∂_t R - 3 (∂_r R) (∂_t R)^2 / R + ∂_r R · ∂²_{tt} R) +`
`R^2 (R - r) uQ'(R) / ∂_r R = 0`. -/
theorem radial_pde_at_zero_momentum {R₀ : ℝ → ℝ → ℝ} {P : ℝ → ℝ → ℝ → ℝ} {uQ : ℝ → ℝ}
    {t r : ℝ} (hR : R₀ t r ≠ 0) (hdr : deriv (R₀ t) r ≠ 0)
    (hR_c2 : ContDiffAt ℝ 2 (Function.uncurry R₀) (t, r))
    (hP_formula : ∀ᶠ s in 𝓝 t,
      P s r 0 = deriv (R₀ s) r * (r ^ 3 / R₀ s r ^ 3) * deriv (fun τ ↦ R₀ τ r) s)
    (hcarca : r ^ 3 * deriv (fun s ↦ P s r 0) t +
      R₀ t r ^ 2 * (R₀ t r - r) * deriv uQ (R₀ t r) * (deriv (R₀ t) r)⁻¹ = 0) :
    (r ^ 6 / R₀ t r ^ 3) * (deriv (fun s ↦ deriv (R₀ s) r) t * deriv (fun s ↦ R₀ s r) t -
        deriv (R₀ t) r * deriv (fun s ↦ R₀ s r) t ^ 2 * (3 / R₀ t r) +
        deriv (R₀ t) r * deriv (fun s ↦ deriv (fun τ ↦ R₀ τ r) s) t) +
      R₀ t r ^ 2 * (R₀ t r - r) * deriv uQ (R₀ t r) / deriv (R₀ t) r = 0 := by
  have hR_t : HasDerivAt (fun s ↦ R₀ s r) (deriv (fun s ↦ R₀ s r) t) t := by
    have h := ((hR_c2.differentiableAt two_ne_zero).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t r))
    exact h.differentiableAt.hasDerivAt
  have hR_dt_cd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ R₀ τ p.2) p.1) (t, r) := by
    have hfd := ((hR_c2.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const :
      ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry R₀) p (1, 0)) (t, r))
    refine hfd.congr_of_eventuallyEq ?_
    filter_upwards [(hR_c2.eventually (by simp) : ∀ᶠ p in 𝓝 (t, r),
      ContDiffAt ℝ 2 (Function.uncurry R₀) p)] with p hp
    have hd := (hp.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    simpa [Function.comp_def] using hd.deriv
  have hR_dr_cd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ deriv (R₀ p.1) p.2) (t, r) := by
    have hfd := ((hR_c2.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const :
      ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry R₀) p (0, 1)) (t, r))
    refine hfd.congr_of_eventuallyEq ?_
    filter_upwards [(hR_c2.eventually (by simp) : ∀ᶠ p in 𝓝 (t, r),
      ContDiffAt ℝ 2 (Function.uncurry R₀) p)] with p hp
    have hd := (hp.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    simpa [Function.comp_def] using hd.deriv
  have hdr_t : HasDerivAt (fun s ↦ deriv (R₀ s) r) (deriv (fun s ↦ deriv (R₀ s) r) t) t := by
    have h := ((hR_dr_cd.differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t r))
    exact h.differentiableAt.hasDerivAt
  have hdt_t : HasDerivAt (fun s ↦ deriv (fun τ ↦ R₀ τ r) s)
      (deriv (fun s ↦ deriv (fun τ ↦ R₀ τ r) s) t) t := by
    have h := ((hR_dt_cd.differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t r))
    exact h.differentiableAt.hasDerivAt
  have hinv3 : HasDerivAt (fun s ↦ r ^ 3 / R₀ s r ^ 3)
      (-(3 * r ^ 3 * deriv (fun s ↦ R₀ s r) t / R₀ t r ^ 4)) t := by
    have hpow : HasDerivAt (fun s ↦ R₀ s r ^ 3) (3 * R₀ t r ^ 2 * deriv (fun s ↦ R₀ s r) t) t := by
      simpa using hR_t.fun_pow 3
    refine ((hasDerivAt_const t (r ^ 3)).div hpow (pow_ne_zero 3 hR)).congr_deriv ?_
    field_simp [hR]
    ring
  have hprod : HasDerivAt (fun s ↦ deriv (R₀ s) r * (r ^ 3 / R₀ s r ^ 3) *
      deriv (fun τ ↦ R₀ τ r) s)
      ((deriv (fun s ↦ deriv (R₀ s) r) t * (r ^ 3 / R₀ t r ^ 3) +
        deriv (R₀ t) r * (-(3 * r ^ 3 * deriv (fun s ↦ R₀ s r) t / R₀ t r ^ 4))) *
        deriv (fun s ↦ R₀ s r) t +
        deriv (R₀ t) r * (r ^ 3 / R₀ t r ^ 3) *
        deriv (fun s ↦ deriv (fun τ ↦ R₀ τ r) s) t) t :=
    ((hdr_t.mul hinv3).mul hdt_t)
  have hP0_deriv : deriv (fun s ↦ P s r 0) t =
      (deriv (fun s ↦ deriv (R₀ s) r) t * (r ^ 3 / R₀ t r ^ 3) +
        deriv (R₀ t) r * (-(3 * r ^ 3 * deriv (fun s ↦ R₀ s r) t / R₀ t r ^ 4))) *
        deriv (fun s ↦ R₀ s r) t +
        deriv (R₀ t) r * (r ^ 3 / R₀ t r ^ 3) *
        deriv (fun s ↦ deriv (fun τ ↦ R₀ τ r) s) t :=
    (hprod.congr_of_eventuallyEq hP_formula).deriv
  rw [hP0_deriv] at hcarca
  convert hcarca using 1
  field_simp [hR, hdr]
  ring

end AlgebraicElimination

/-! ### 2. Generating-Function Point Transformation and Radial ODE -/

section PointTransformationAndODE

/-- **Symplectic point-transformation representation**: if `(r, p_r) ↦ (R₀ r, P r p_r)` is a `C^1`
map on an open convex rectangle `I ×ˢ J` with `0 < ∂_r R₀` and unit Jacobian
`∂_r R₀ · ∂_{p_r} P = 1`, then on `I ×ˢ J` we have `P r p_r = (p_r - ∂_r v r) / ∂_r R₀ r` for a
`C^2` scalar potential `v : ℝ → ℝ` on `I`. -/
theorem exists_symplectic_point_potential_of_unit_jacobian
    {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    (hneJ : J.Nonempty) {R₀ : ℝ → ℝ} {P : ℝ → ℝ → ℝ}
    (hR_c2 : ContDiffOn ℝ 2 R₀ I) (hP_c1 : ContDiffOn ℝ 1 (Function.uncurry P) (I ×ˢ J))
    (hR_pos : ∀ r ∈ I, 0 < deriv R₀ r)
    (hjac : ∀ q ∈ I ×ˢ J, deriv R₀ q.1 * partialSnd (Function.uncurry P) q = 1) :
    ∃ v : ℝ → ℝ, ContDiffOn ℝ 2 v I ∧
      ∀ q ∈ I ×ˢ J, P q.1 q.2 = (q.2 - deriv v q.1) / deriv R₀ q.1 := by
  obtain ⟨y₀, hy₀⟩ := hneJ
  let A : ℝ × ℝ → ℝ := fun q ↦ q.2 - deriv R₀ q.1 * Function.uncurry P q
  have hA_c1 : ContDiffOn ℝ 1 A (I ×ˢ J) := by
    have hR_fst : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ deriv R₀ q.1) (I ×ˢ J) :=
      (hR_c2.deriv_of_isOpen hI le_rfl).comp contDiffOn_fst fun _ h ↦ h.1
    exact contDiffOn_snd.sub (hR_fst.mul hP_c1)
  have hA_snd_zero : ∀ q ∈ I ×ˢ J, partialSnd A q = 0 := by
    intro q hq
    have hq_diff : DifferentiableAt ℝ (Function.uncurry P) q :=
      (hP_c1.contDiffAt ((hI.prod hJ).mem_nhds hq)).differentiableAt one_ne_zero
    have hP_y : DifferentiableAt ℝ (fun y ↦ Function.uncurry P (q.1, y)) q.2 := by
      have hid := (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
      exact (hq_diff.hasFDerivAt.comp_hasDerivAt q.2 hid).differentiableAt
    have h_y : HasDerivAt (fun y ↦ y - deriv R₀ q.1 * Function.uncurry P (q.1, y))
        (1 - deriv R₀ q.1 * partialSnd (Function.uncurry P) q) q.2 := by
      have hid : HasDerivAt (fun y : ℝ ↦ y) 1 q.2 := hasDerivAt_id q.2
      have hmul : HasDerivAt (fun y ↦ deriv R₀ q.1 * Function.uncurry P (q.1, y))
          (deriv R₀ q.1 * partialSnd (Function.uncurry P) q) q.2 := by
        simpa [partialSnd_def] using hP_y.hasDerivAt.const_mul (deriv R₀ q.1)
      exact hid.sub hmul
    rw [partialSnd_def, h_y.deriv, hjac q hq, sub_self]
  have hA_const_y : ∀ r ∈ I, ∀ y ∈ J, A (r, y) = A (r, y₀) := by
    intro r hr y hy
    exact eq_of_partialSnd_eq_zero hI hJ hJc hA_c1 hA_snd_zero hr hy hy₀
  let w : ℝ → ℝ := fun r ↦ A (r, y₀)
  have hw_c1 : ContDiffOn ℝ 1 w I :=
    hA_c1.comp (contDiffOn_id.prodMk contDiffOn_const) fun r hr ↦ ⟨hr, hy₀⟩
  by_cases hneI : I.Nonempty
  · obtain ⟨r₀, hr₀⟩ := hneI
    let v : ℝ → ℝ := fun r ↦ ∫ s in r₀..r, w s
    have hv_c2 : ContDiffOn ℝ 2 v I := by
      have hfderiv : ∀ r ∈ I, HasFDerivAt v (w r • ContinuousLinearMap.id ℝ ℝ) r := fun r hr ↦ by
        have hd : HasDerivAt v (w r) r :=
          intervalIntegral.integral_hasDerivAt_right
            ((hw_c1.continuousOn.mono (hIc.ordConnected.uIcc_subset hr₀ hr)).intervalIntegrable)
            (hw_c1.continuousOn.stronglyMeasurableAtFilter hI r hr)
            (hw_c1.continuousOn.continuousAt (hI.mem_nhds hr))
        convert hd.hasFDerivAt using 1
        ext; simp
      rw [show (2 : WithTop ℕ∞) = (1 + 1 : ℕ∞) by norm_num,
        WithTop.coe_add, WithTop.coe_one, contDiffOn_succ_iff_fderiv_of_isOpen hI]
      exact ⟨fun r hr ↦ (hfderiv r hr).differentiableAt.differentiableWithinAt,
        fun h ↦ absurd h WithTop.coe_ne_top,
        (hw_c1.smul contDiffOn_const).congr fun r hr ↦ (hfderiv r hr).fderiv⟩
    refine ⟨v, hv_c2, fun q hq ↦ ?_⟩
    have hv_deriv : deriv v q.1 = w q.1 :=
      (intervalIntegral.integral_hasDerivAt_right
        ((hw_c1.continuousOn.mono (hIc.ordConnected.uIcc_subset hr₀ hq.1)).intervalIntegrable)
        (hw_c1.continuousOn.stronglyMeasurableAtFilter hI q.1 hq.1)
        (hw_c1.continuousOn.continuousAt (hI.mem_nhds hq.1))).deriv
    have hAw : A q = w q.1 := hA_const_y q.1 hq.1 q.2 hq.2
    have hAq : A q = q.2 - deriv R₀ q.1 * P q.1 q.2 := rfl
    rw [hv_deriv, ← hAw, hAq]
    have hpos : deriv R₀ q.1 ≠ 0 := (hR_pos q.1 hq.1).ne'
    field_simp [hpos]
    ring
  · rw [Set.not_nonempty_iff_eq_empty] at hneI
    refine ⟨0, contDiffOn_const, fun q hq ↦ by simp [hneI] at hq⟩

/-- **Point-transformation differential equation**: comparing the generating-function formula
`P = (p_r - ∂_r v) / ∂_r R` with the quadratic-free momentum representation at `p_r = 0` and
`p_r = 1` gives `∂_r v = -(∂_r R)^2 (∂_t R) r^3 / R^3` and `∂_r R = R / r` when `0 < ∂_r R`,
`0 < r`, and `0 < R`. -/
theorem radial_ode_of_point_transformation {R₀ : ℝ → ℝ → ℝ} {P : ℝ → ℝ → ℝ → ℝ}
    {v : ℝ → ℝ → ℝ} {t r : ℝ} (hr : 0 < r) (hR : 0 < R₀ t r) (hdr : 0 < deriv (R₀ t) r)
    (hP_witit : ∀ p_r : ℝ, P t r p_r = p_r / (2 * deriv (R₀ t) r) +
      deriv (R₀ t) r * (r ^ 3 / R₀ t r ^ 3) *
        (deriv (fun s ↦ R₀ s r) t + p_r * deriv (R₀ t) r / 2))
    (hP_pot : ∀ p_r : ℝ, P t r p_r = (p_r - deriv (v t) r) / deriv (R₀ t) r) :
    deriv (v t) r = -(deriv (R₀ t) r ^ 2 * deriv (fun s ↦ R₀ s r) t * (r ^ 3 / R₀ t r ^ 3)) ∧
      deriv (R₀ t) r = R₀ t r / r := by
  have h0 : (0 - deriv (v t) r) / deriv (R₀ t) r =
      0 / (2 * deriv (R₀ t) r) + deriv (R₀ t) r * (r ^ 3 / R₀ t r ^ 3) *
        (deriv (fun s ↦ R₀ s r) t + 0 * deriv (R₀ t) r / 2) :=
    (hP_pot 0).symm.trans (hP_witit 0)
  have hdrv : deriv (v t) r =
      -(deriv (R₀ t) r ^ 2 * deriv (fun s ↦ R₀ s r) t * (r ^ 3 / R₀ t r ^ 3)) := by
    field_simp [hdr.ne'] at h0 ⊢
    linarith
  have h1 : (1 - deriv (v t) r) / deriv (R₀ t) r =
      1 / (2 * deriv (R₀ t) r) + deriv (R₀ t) r * (r ^ 3 / R₀ t r ^ 3) *
        (deriv (fun s ↦ R₀ s r) t + 1 * deriv (R₀ t) r / 2) :=
    (hP_pot 1).symm.trans (hP_witit 1)
  rw [hdrv] at h1
  have hcube : (deriv (R₀ t) r * r / R₀ t r) ^ 3 = 1 := by
    field_simp [hr.ne', hR.ne', hdr.ne'] at h1 ⊢
    linarith
  have hratio_pos : 0 < deriv (R₀ t) r * r / R₀ t r := div_pos (mul_pos hdr hr) hR
  have hratio_eq : deriv (R₀ t) r * r / R₀ t r = 1 := by
    nlinarith [sq_nonneg (deriv (R₀ t) r * r / R₀ t r - 1),
      show (deriv (R₀ t) r * r / R₀ t r) ^ 3 - 1 =
        (deriv (R₀ t) r * r / R₀ t r - 1) *
          ((deriv (R₀ t) r * r / R₀ t r) ^ 2 + deriv (R₀ t) r * r / R₀ t r + 1) by ring]
  refine ⟨hdrv, ?_⟩
  field_simp [hr.ne'] at hratio_eq ⊢
  linarith

/-- **Integration of `∂_r R = R / r` from `r = δ → 0+`**: if `R₀ t` is differentiable on
`(0, r_max)`, satisfies `∂_r R₀(t, r) = R₀(t, r) / r` there, and `R₀(t, δ) / δ → σ(t)` as
`δ → 0+`, then `R₀(t, r) = σ(t) * r` for all `r ∈ (0, r_max)`. -/
theorem scale_linear_in_radius_of_radial_ode {R₀ : ℝ → ℝ → ℝ} {σ : ℝ → ℝ} {t r_max : ℝ}
    (hR_diff : ∀ r ∈ Set.Ioo 0 r_max, DifferentiableAt ℝ (R₀ t) r)
    (hR_ode : ∀ r ∈ Set.Ioo 0 r_max, deriv (R₀ t) r = R₀ t r / r)
    (hlim : Tendsto (fun δ ↦ R₀ t δ / δ) (𝓝[>] 0) (𝓝 (σ t))) :
    ∀ r ∈ Set.Ioo 0 r_max, R₀ t r = σ t * r := by
  have hq_diff : ∀ r ∈ Set.Ioo 0 r_max, DifferentiableAt ℝ (fun x ↦ R₀ t x / x) r := by
    intro r hr
    exact (hR_diff r hr).div differentiableAt_id hr.1.ne'
  have hq_deriv_zero : ∀ r ∈ Set.Ioo 0 r_max, deriv (fun x ↦ R₀ t x / x) r = 0 := by
    intro r hr
    have hd := ((hR_diff r hr).hasDerivAt.div (hasDerivAt_id r) hr.1.ne').deriv
    change deriv (fun x ↦ R₀ t x / x) r = (deriv (R₀ t) r * r - R₀ t r * 1) / r ^ 2 at hd
    rw [hd, hR_ode r hr]
    field_simp [hr.1.ne']
    ring
  intro r hr
  have hconst : ∀ δ ∈ Set.Ioo 0 r, R₀ t δ / δ = R₀ t r / r := by
    intro δ hδ
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx ↦ (hq_diff x hx).differentiableWithinAt)
      hq_deriv_zero ⟨hδ.1, hδ.2.trans hr.2⟩ hr
  have hev : (fun δ ↦ R₀ t δ / δ) =ᶠ[𝓝[>] 0] fun _ ↦ R₀ t r / r := by
    filter_upwards [Ioo_mem_nhdsGT hr.1] with δ hδ
    exact hconst δ hδ
  have hlim2 : Tendsto (fun δ ↦ R₀ t δ / δ) (𝓝[>] 0) (𝓝 (R₀ t r / r)) :=
    tendsto_const_nhds.congr' hev.symm
  have heq : R₀ t r / r = σ t := tendsto_nhds_unique hlim2 hlim
  field_simp [hr.1.ne'] at heq ⊢
  linarith

end PointTransformationAndODE

/-! ### 3. Separation of Variables and Origin Identification -/

section SeparationHelpers

/-- **Linear-scale algebraic simplification of the zero-momentum radial PDE**: when
`R₀(t, r) = a(t) * r` with `a(t) ≠ 0` and `a(t) ≠ 1`, substituting `R₀` into the zero-momentum
radial PDE yields `deriv uQ (a t * r) = ((2 * a'(t)^2 - a(t) a''(t)) / (a(t)^5 (a(t) - 1))) *`
`(a(t) * r)`. -/
theorem haberl_linear_scale_eq {a uQ : ℝ → ℝ} {t r : ℝ} (hr : r ≠ 0)
    (ha0 : a t ≠ 0) (ha1 : a t ≠ 1) (ha_cd : ContDiffAt ℝ 2 a t)
    (hhaberl :
      let R₀ : ℝ → ℝ → ℝ := fun s x ↦ a s * x
      (r ^ 6 / R₀ t r ^ 3) * (deriv (fun s ↦ deriv (R₀ s) r) t * deriv (fun s ↦ R₀ s r) t -
          deriv (R₀ t) r * deriv (fun s ↦ R₀ s r) t ^ 2 * (3 / R₀ t r) +
          deriv (R₀ t) r * deriv (fun s ↦ deriv (fun τ ↦ R₀ τ r) s) t) +
        R₀ t r ^ 2 * (R₀ t r - r) * deriv uQ (R₀ t r) / deriv (R₀ t) r = 0) :
    deriv uQ (a t * r) =
      ((2 * deriv a t ^ 2 - a t * deriv (deriv a) t) / (a t ^ 5 * (a t - 1))) * (a t * r) := by
  let R₀ : ℝ → ℝ → ℝ := fun s x ↦ a s * x
  have hdr : ∀ s : ℝ, deriv (R₀ s) r = a s := fun s ↦ by
    have hd : HasDerivAt (R₀ s) (a s) r := by
      simpa using (hasDerivAt_id r).const_mul (a s)
    exact hd.deriv
  have ha_ev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ a s := by
    have hcd1 : ContDiffAt ℝ 1 a t := ha_cd.of_le (by norm_num)
    exact (hcd1.eventually (by simp) : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 1 a s).mono
      fun s hs ↦ hs.differentiableAt one_ne_zero
  have hdt_ev : ∀ᶠ s in 𝓝 t, deriv (fun τ ↦ R₀ τ r) s = deriv a s * r := by
    filter_upwards [ha_ev] with s hs
    exact (hs.hasDerivAt.mul_const r).deriv
  have hdt_t : deriv (fun τ ↦ R₀ τ r) t = deriv a t * r := hdt_ev.self_of_nhds
  have ha_d2 : DifferentiableAt ℝ (deriv a) t := by
    have h1 : ContDiffAt ℝ 1 (fun s ↦ fderiv ℝ a s (1 : ℝ)) t :=
      (ha_cd.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const
    have heq : (fun s ↦ fderiv ℝ a s (1 : ℝ)) = deriv a := funext fun s ↦ by simp
    rw [heq] at h1
    exact h1.differentiableAt one_ne_zero
  have hddt_t : deriv (fun s ↦ deriv (fun τ ↦ R₀ τ r) s) t = deriv (deriv a) t * r := by
    have h1 : HasDerivAt (fun s ↦ deriv a s * r) (deriv (deriv a) t * r) t :=
      ha_d2.hasDerivAt.mul_const r
    exact (h1.congr_of_eventuallyEq hdt_ev).deriv
  have hdtr_t : deriv (fun s ↦ deriv (R₀ s) r) t = deriv a t := by
    rw [show (fun s ↦ deriv (R₀ s) r) = a from funext hdr]
  dsimp only at hhaberl
  change (r ^ 6 / R₀ t r ^ 3) * (deriv (fun s ↦ deriv (R₀ s) r) t * deriv (fun s ↦ R₀ s r) t -
      deriv (R₀ t) r * deriv (fun s ↦ R₀ s r) t ^ 2 * (3 / R₀ t r) +
      deriv (R₀ t) r * deriv (fun s ↦ deriv (fun τ ↦ R₀ τ r) s) t) +
    R₀ t r ^ 2 * (R₀ t r - r) * deriv uQ (R₀ t r) / deriv (R₀ t) r = 0 at hhaberl
  rw [hdr t, hdtr_t, hdt_t, hddt_t] at hhaberl
  dsimp only [R₀] at hhaberl
  have hdenom : a t ^ 5 * (a t - 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 5 ha0) (sub_ne_zero.mpr ha1)
  field_simp [hr, ha0, hdenom] at hhaberl ⊢
  rw [mul_zero] at hhaberl
  have hhab2 := (mul_eq_zero.mp hhaberl).resolve_left (pow_ne_zero 3 hr)
  linarith

/-- **Separation of variables for potential and scale**: if `uQ' (a t * r) = c(t) * (a t * r)` on
a nonempty time set `T_set` (where `a t ≠ 1`) and positive radial set `R_img`, then for the
anchor constant `α ∈ ℝ` we have `uQ' R' = α * R'` on `R_img` and `c(t) = α` for all `t ∈ T_set`. -/
theorem separation_of_variables_potential_and_scale
    {a uQ : ℝ → ℝ} {T_set R_img : Set ℝ} {α : ℝ}
    (ha_pos : ∀ t : ℝ, 0 < a t) (ha_ne1 : ∀ t ∈ T_set, a t ≠ 1)
    (hT_ne : T_set.Nonempty)
    (hR_img_pos : ∀ R' ∈ R_img, 0 < R')
    (hmap : ∀ t ∈ T_set, ∀ R' ∈ R_img, ∃ r : ℝ, 0 < r ∧ a t * r = R')
    (hhaberl : ∀ t ∈ T_set, ∀ r : ℝ, 0 < r → a t * r ∈ R_img →
      deriv uQ (a t * r) =
        ((2 * deriv a t ^ 2 - a t * deriv (deriv a) t) / (a t ^ 5 * (a t - 1))) * (a t * r))
    (hα_anchor : ∃ R' ∈ R_img, deriv uQ R' / R' = α) :
    (∀ R' ∈ R_img, deriv uQ R' = α * R') ∧
      (∀ t ∈ T_set, 2 * deriv a t ^ 2 - a t * deriv (deriv a) t = α * a t ^ 5 * (a t - 1)) := by
  let c : ℝ → ℝ := fun t ↦
    (2 * deriv a t ^ 2 - a t * deriv (deriv a) t) / (a t ^ 5 * (a t - 1))
  obtain ⟨t₀, ht₀⟩ := hT_ne
  obtain ⟨R₀', hR₀'_img, hα_eq⟩ := hα_anchor
  have hc_const_R : ∀ R' ∈ R_img, ∀ t ∈ T_set, deriv uQ R' / R' = c t := by
    intro R' hR' t ht
    obtain ⟨r, hr0, har⟩ := hmap t ht R' hR'
    have hEq := hhaberl t ht r hr0 (har ▸ hR')
    rw [har] at hEq
    have hR'_pos : R' ≠ 0 := (hR_img_pos R' hR').ne'
    dsimp only [c]
    field_simp [hR'_pos] at hEq ⊢
    exact hEq
  have hc_t₀ : c t₀ = α := (hc_const_R R₀' hR₀'_img t₀ ht₀).symm.trans hα_eq
  have hUQ_all : ∀ R' ∈ R_img, deriv uQ R' = α * R' := by
    intro R' hR'
    have h1 := hc_const_R R' hR' t₀ ht₀
    rw [hc_t₀] at h1
    have hR'_pos : R' ≠ 0 := (hR_img_pos R' hR').ne'
    field_simp [hR'_pos] at h1 ⊢
    exact h1
  refine ⟨hUQ_all, fun t ht ↦ ?_⟩
  have h1 := hc_const_R R₀' hR₀'_img t ht
  rw [hα_eq] at h1
  have hdenom : a t ^ 5 * (a t - 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 5 (ha_pos t).ne') (sub_ne_zero.mpr (ha_ne1 t ht))
  dsimp only [c] at h1
  have h2 := congrArg (· * (a t ^ 5 * (a t - 1))) h1
  rw [div_mul_cancel₀ _ hdenom] at h2
  linarith

/-- **Explicit recovery of `P(t, r, p_r)` from `R(t, r) = r / φ(t)`**: when
`R₀(t, r) = (φ t)⁻¹ * r` with `φ t ≠ 0`, `P` satisfies `P = (p_r - ∂_r v) / ∂_r R` with
`∂_r v = -(∂_r R)^2 (∂_t R) r^3 / R^3`, then `P(t, r, p_r) = φ(t) * p_r - deriv φ t * r`. -/
theorem p_formula_of_linear_scale {φ : ℝ → ℝ} {P : ℝ → ℝ → ℝ → ℝ} {v : ℝ → ℝ → ℝ} {t r p_r : ℝ}
    (hφ : φ t ≠ 0) (hφ_diff : DifferentiableAt ℝ φ t)
    (hdrv : deriv (v t) r =
      -(deriv (fun x ↦ (φ t)⁻¹ * x) r ^ 2 * deriv (fun s ↦ (φ s)⁻¹ * r) t *
        (r ^ 3 / ((φ t)⁻¹ * r) ^ 3)))
    (hP_pot : P t r p_r = (p_r - deriv (v t) r) / deriv (fun x ↦ (φ t)⁻¹ * x) r) :
    P t r p_r = φ t * p_r - deriv φ t * r := by
  have hdr : deriv (fun x ↦ (φ t)⁻¹ * x) r = (φ t)⁻¹ := by
    have hd : HasDerivAt (fun x ↦ (φ t)⁻¹ * x) (φ t)⁻¹ r := by
      simpa using (hasDerivAt_id r).const_mul (φ t)⁻¹
    exact hd.deriv
  have hdt : deriv (fun s ↦ (φ s)⁻¹ * r) t = -(deriv φ t / φ t ^ 2) * r := by
    have hd_inv : HasDerivAt (fun s ↦ (φ s)⁻¹) (-(deriv φ t / φ t ^ 2)) t := by
      refine (hφ_diff.hasDerivAt.inv hφ).congr_deriv ?_
      ring
    have hmul := hd_inv.mul_const r
    refine hmul.deriv.trans ?_
    ring
  rw [hdr, hdt] at hdrv
  rw [hP_pot, hdr, hdrv]
  by_cases hr : r = 0
  · subst hr
    simp [mul_comm]
  · field_simp [hr, hφ]

/-- **Origin second-derivative identification `α = uQ''(0)`**: when `uQ' r = α * r` on `(0, R_top)`
and `deriv uQ` is differentiable at `0`, taking `r → 0+` gives `deriv (deriv uQ) 0 = α`. -/
theorem deriv_deriv_uQ_zero_eq {uQ : ℝ → ℝ} {R_top α : ℝ} (hR : 0 < R_top)
    (huQ_diff : DifferentiableAt ℝ (deriv uQ) 0)
    (huQ_lin : ∀ r ∈ Set.Ioo 0 R_top, deriv uQ r = α * r) :
    deriv (deriv uQ) 0 = α := by
  have hev : deriv uQ =ᶠ[𝓝[>] 0] fun r ↦ α * r := by
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    exact huQ_lin r hr
  have h0_eq : deriv uQ 0 = 0 := by
    have h1 : Tendsto (deriv uQ) (𝓝[>] 0) (𝓝 (deriv uQ 0)) :=
      huQ_diff.continuousAt.continuousWithinAt
    have hc : Continuous fun r : ℝ ↦ α * r := continuous_const.mul continuous_id
    have h2 : Tendsto (fun r : ℝ ↦ α * r) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
      simpa using (hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    exact tendsto_nhds_unique h1 (h2.congr' hev.symm)
  have hslope1 : Tendsto (fun r : ℝ ↦ (deriv uQ r - deriv uQ 0) / r) (𝓝[>] 0)
      (𝓝 (deriv (deriv uQ) 0)) := by
    have hs := (hasDerivAt_iff_tendsto_slope.mp huQ_diff.hasDerivAt).mono_left
      (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ (hx : 0 < _) ↦ hx.ne'))
    refine hs.congr fun r ↦ ?_
    simp [slope_def_field]
  have hslope2 : Tendsto (fun r : ℝ ↦ (deriv uQ r - deriv uQ 0) / r) (𝓝[>] 0) (𝓝 α) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    rw [huQ_lin r hr, h0_eq, sub_zero, mul_div_cancel_right₀ _ hr.1.ne']
  exact tendsto_nhds_unique hslope1 hslope2

end SeparationHelpers

end Papers.arxiv_2107_01541

end
