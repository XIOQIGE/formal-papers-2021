module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdulla Azamov, Gafurjan Ibragimov,
   Khudoyor Mamayusupov, Marks Ruziboev, "On the stability and null-controllability of an
   infinite system of linear differential equations", arXiv:2111.13045,
   https://arxiv.org/abs/2111.13045. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_13045.Gramian
public import Papers.arxiv_2111_13045.Stability

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Local and Global Null-Controllability and Transfer Time Estimates in `ℓ²`

Explicit Gramian steering controls, local null-controllability for all $\lambda \in \mathbb{R}$,
exponential Gramian inverse decay and global null-controllability for $\lambda \le -1$, repaired
quartic transfer time bounds for $\lambda < -1$ with a positive lower time threshold $\tau_0 > 0$,
an explicit small-state counterexample to the bare unthresholded bound, and an intended-domain
witness (`arXiv:2111.13045v1`, Sections 1 and 3).

## Main declarations

* `Papers.arxiv_2111_13045.gramianControl`, `Papers.arxiv_2111_13045.gramianControl_def`,
  `Papers.arxiv_2111_13045.gramianControl_apply`,
  `Papers.arxiv_2111_13045.continuous_gramianControl`,
  `Papers.arxiv_2111_13045.memLp_gramianControl`,
  `Papers.arxiv_2111_13045.integral_expOp_neg_gramianControl`,
  `Papers.arxiv_2111_13045.mildSolution_gramianControl`,
  `Papers.arxiv_2111_13045.integral_norm_sq_gramianControl`,
  `Papers.arxiv_2111_13045.integral_norm_sq_gramianControl_le`:
  explicit Gramian steering control, regularity, exact steering to zero, and $L^2$ energy identity.
* `Papers.arxiv_2111_13045.isLocallyNullControllable_all`:
  local null-controllability for every $\lambda \in \mathbb{R}$ and $\rho > 0$.
* `Papers.arxiv_2111_13045.norm_ringInverse_gramianOp_apply_le_of_lt_neg_one`:
  exponential decay of $\|W(\tau)^{-1} \mathbf{y}_0\|_2$ as $\tau \to \infty$ when $\lambda < -1$.
* `Papers.arxiv_2111_13045.isGloballyNullControllable_of_le_neg_one`:
  global null-controllability for all $\lambda \le -1$ and $\rho > 0$.
* `Papers.arxiv_2111_13045.exists_transfer_time_quartic_of_lt_neg_one`:
  repaired quartic transfer time estimate for $\lambda < -1$ requiring
  $\tau \ge \max\{\tau_0, \|\mathbf{y}_0\|_2^4 / (\kappa \rho^4)\}$ for a uniform $\tau_0 > 0$ and
  $\kappa > 0$.
* `Papers.arxiv_2111_13045.not_forall_transfer_time_quartic_without_lower_bound`:
  counterexample showing that the bare threshold $\tau = \|\mathbf{y}_0\|_2^4 / (\kappa \rho^4)$
  fails for sufficiently small nonzero initial states $\mathbf{y}_0$.
* `Papers.arxiv_2111_13045.exists_intended_domain_witness`:
  joint non-vacuity witness under standard Lean axioms exhibiting global asymptotic stability,
  global null-controllability, and admissible steering to zero for a nonzero initial state.

## Source correspondence

* `main.tex` (`arXiv:2111.13045v1`), Sections 1 and 3
  (``):
  - ``, ``, `` — `gramianControl`,
    `integral_expOp_neg_gramianControl`, `mildSolution_gramianControl`,
    `integral_norm_sq_gramianControl`, `integral_norm_sq_gramianControl_le`.
  - `` (i) — `isLocallyNullControllable_all`.
  - `` — `norm_ringInverse_gramianOp_apply_le_of_lt_neg_one`.
  - `` (ii), ``, `` —
    `isGloballyNullControllable_of_le_neg_one`.
  - `` (iii) (repaired) — `exists_transfer_time_quartic_of_lt_neg_one`.

## Formalization Notes

* `` (iii) in `arXiv:2111.13045v1` asserts that for $\lambda < -1$ any initial state
  $\mathbf{y}_0 \in \ell^2$ can be steered to $0$ in time
  $\tau \ge \|\mathbf{y}_0\|_2^4 / (\kappa \rho^4)$ with a constant $\kappa > 0$ independent of
  $\mathbf{y}_0$. However, the uniform inverse bound $\|W(\tau)^{-1}\| \le \kappa^{-1}$ derived
  in Section 3 holds only on $[\tau_0, \infty)$ for a positive threshold $\tau_0 > 0$. Without a
  lower time threshold, $\tau = \|\mathbf{y}_0\|_2^4 / (\kappa \rho^4)$ can be arbitrarily small
  for small nonzero $\mathbf{y}_0$, and Duhamel's formula together with Cauchy--Schwarz implies
  $\|\mathbf{y}_0\|_2 \le e^{\tau(1+|\lambda|)}\sqrt{\tau}\,\rho = O(\|\mathbf{y}_0\|_2^2)$,
  which fails for small nonzero $\mathbf{y}_0$
  (`not_forall_transfer_time_quartic_without_lower_bound`).
  Requiring $\tau \ge \max\{\tau_0, \|\mathbf{y}_0\|_2^4 / (\kappa \rho^4)\}$ yields the repaired
  bound (`exists_transfer_time_quartic_of_lt_neg_one`).
-/

public section

noncomputable section

open Filter MeasureTheory Set PaperLib
open scoped NNReal Topology

namespace Papers.arxiv_2111_13045

/-! ### Section 1: Explicit Gramian Steering Control -/

/-- Explicit Gramian steering control `f₀(t) = -(e^{-tA})† W(τ)⁻¹ y₀` on `ℓ²(ℕ, ℝ)`. -/
@[expose] def gramianControl (lam tau : ℝ) (y₀ : SeqL2) (t : ℝ) : SeqL2 :=
  -(ContinuousLinearMap.adjoint (expOp (systemOp lam) (-t)))
    (Ring.inverse (gramianOp lam tau) y₀)

/-- Function-level unfolding of `gramianControl`. -/
theorem gramianControl_def (lam tau : ℝ) (y₀ : SeqL2) :
    gramianControl lam tau y₀ = fun t ↦
      -(ContinuousLinearMap.adjoint (expOp (systemOp lam) (-t)))
        (Ring.inverse (gramianOp lam tau) y₀) := rfl

/-- Pointwise evaluation of `gramianControl`. -/
@[simp, grind =]
theorem gramianControl_apply (lam tau : ℝ) (y₀ : SeqL2) (t : ℝ) :
    gramianControl lam tau y₀ t =
      -(ContinuousLinearMap.adjoint (expOp (systemOp lam) (-t)))
        (Ring.inverse (gramianOp lam tau) y₀) := rfl

/-- The Gramian steering control `t ↦ gramianControl lam tau y₀ t` is continuous on `ℝ`. -/
theorem continuous_gramianControl (lam tau : ℝ) (y₀ : SeqL2) :
    Continuous (gramianControl lam tau y₀) := by
  have hexp : Continuous fun t : ℝ ↦ expOp (systemOp lam) (-t) :=
    (differentiable_exp_smul_const ℝ (systemOp lam)).continuous.comp continuous_neg
  have hadj : Continuous fun t : ℝ ↦
      ContinuousLinearMap.adjoint (expOp (systemOp lam) (-t)) :=
    ContinuousLinearMap.adjoint.continuous.comp hexp
  exact (hadj.clm_apply continuous_const).neg

/-- The Gramian steering control belongs to `L²([0, τ], ℓ²)` for every `τ : ℝ`. -/
theorem memLp_gramianControl (lam tau : ℝ) (y₀ : SeqL2) :
    MemLp (gramianControl lam tau y₀) 2 (volume.restrict (Icc 0 tau)) := by
  have hcont := continuous_gramianControl lam tau y₀
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 tau) hcont.continuousOn
  have : IsFiniteMeasure (volume.restrict (Icc 0 tau)) := ⟨by simp⟩
  exact MemLp.of_bound hcont.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ hC t ht)

/-- Fundamental steering integral identity for `gramianControl`:
`∫ t in 0..τ, e^{-tA} f₀(t) = -y₀` whenever `τ > 0`. -/
theorem integral_expOp_neg_gramianControl {lam tau : ℝ} (htau : 0 < tau) (y₀ : SeqL2) :
    ∫ t in (0 : ℝ)..tau, expOp (systemOp lam) (-t) (gramianControl lam tau y₀ t) = -y₀ := by
  have hfun : (fun t : ℝ ↦ expOp (systemOp lam) (-t) (gramianControl lam tau y₀ t)) =
      fun t : ℝ ↦ -(expOp (systemOp lam) (-t)
        (ContinuousLinearMap.adjoint (expOp (systemOp lam) (-t))
          (Ring.inverse (gramianOp lam tau) y₀))) := by
    ext t
    rw [gramianControl_apply, map_neg]
  rw [hfun, intervalIntegral.integral_neg,
    ← gramianOp_apply lam tau (Ring.inverse (gramianOp lam tau) y₀),
    ContinuousLinearMap.apply_ringInverse_apply (gramianOp_properties_of_pos lam htau).2.2.1]

/-- For every `τ > 0` and `y₀ ∈ ℓ²`, `gramianControl lam tau y₀` steers `y₀` to `0` at time `τ`. -/
theorem mildSolution_gramianControl {lam tau : ℝ} (htau : 0 < tau) (y₀ : SeqL2) :
    mildSolution lam y₀ (gramianControl lam tau y₀) tau = 0 := by
  rw [mildSolution_def, integral_expOp_neg_gramianControl htau y₀, map_neg, add_neg_cancel]

/-- Exact `L²` control energy identity for `gramianControl`:
`∫ t in 0..τ, ‖f₀(t)‖² = ⟪y₀, W(τ)⁻¹ y₀⟫` whenever `τ > 0`. -/
theorem integral_norm_sq_gramianControl {lam tau : ℝ} (htau : 0 < tau) (y₀ : SeqL2) :
    ∫ t in (0 : ℝ)..tau, ‖gramianControl lam tau y₀ t‖ ^ 2 =
      inner ℝ y₀ (Ring.inverse (gramianOp lam tau) y₀) := by
  have hfun : (fun t : ℝ ↦ ‖gramianControl lam tau y₀ t‖ ^ 2) =
      fun t : ℝ ↦ ‖ContinuousLinearMap.adjoint (expOp (systemOp lam) (-t))
        (Ring.inverse (gramianOp lam tau) y₀)‖ ^ 2 := by
    ext t
    rw [gramianControl_apply, norm_neg]
  rw [hfun, integral_norm_sq_adjoint_expOp_systemOp,
    ContinuousLinearMap.apply_ringInverse_apply (gramianOp_properties_of_pos lam htau).2.2.1]

/-- Energy upper bound `∫ t in 0..τ, ‖f₀(t)‖² ≤ ‖y₀‖ * ‖W(τ)⁻¹ y₀‖` for `τ > 0`. -/
theorem integral_norm_sq_gramianControl_le {lam tau : ℝ} (htau : 0 < tau) (y₀ : SeqL2) :
    ∫ t in (0 : ℝ)..tau, ‖gramianControl lam tau y₀ t‖ ^ 2 ≤
      ‖y₀‖ * ‖Ring.inverse (gramianOp lam tau) y₀‖ := by
  rw [integral_norm_sq_gramianControl htau y₀]
  exact real_inner_le_norm _ _

/-! ### Section 2: Local Null-Controllability for Every `λ ∈ ℝ` -/

/-- For every `λ ∈ ℝ` and energy budget `ρ > 0`, the control system is locally null-controllable
in `ℓ²(ℕ, ℝ)`. -/
theorem isLocallyNullControllable_all (lam : ℝ) {rho : ℝ} (hrho : 0 < rho) :
    IsLocallyNullControllable lam rho := by
  obtain ⟨_, _, _, kappa, hkappa, _, hinv⟩ := gramianOp_properties_of_pos lam zero_lt_one
  refine ⟨rho * Real.sqrt kappa, mul_pos hrho (Real.sqrt_pos.mpr hkappa), fun y₀ hy₀ ↦ ?_⟩
  refine ⟨1, gramianControl lam 1 y₀, zero_lt_one,
    ⟨memLp_gramianControl lam 1 y₀, ?_⟩, mildSolution_gramianControl zero_lt_one y₀⟩
  have hnorm_sq : ‖y₀‖ ^ 2 ≤ rho ^ 2 * kappa := by
    calc ‖y₀‖ ^ 2 ≤ (rho * Real.sqrt kappa) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy₀ 2
      _ = rho ^ 2 * (Real.sqrt kappa) ^ 2 := mul_pow _ _ _
      _ = rho ^ 2 * kappa := by rw [Real.sq_sqrt hkappa.le]
  calc ∫ t in (0 : ℝ)..1, ‖gramianControl lam 1 y₀ t‖ ^ 2
      ≤ ‖y₀‖ * ‖Ring.inverse (gramianOp lam 1) y₀‖ :=
        integral_norm_sq_gramianControl_le zero_lt_one y₀
    _ ≤ ‖y₀‖ * (‖Ring.inverse (gramianOp lam 1)‖ * ‖y₀‖) := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖y₀‖ * (kappa⁻¹ * ‖y₀‖) := by gcongr
    _ = kappa⁻¹ * ‖y₀‖ ^ 2 := by ring
    _ ≤ kappa⁻¹ * (rho ^ 2 * kappa) := mul_le_mul_of_nonneg_left hnorm_sq (inv_nonneg.mpr hkappa.le)
    _ = rho ^ 2 := by field_simp [hkappa.ne']

/-! ### Section 3: Exponential Gramian Inverse Decay for `λ < -1` -/

private lemma integral_exp_mul {c : ℝ} (hc : c ≠ 0) (tau : ℝ) :
    ∫ t in (0 : ℝ)..tau, Real.exp (c * t) = (Real.exp (c * tau) - 1) / c := by
  have hderiv : ∀ t ∈ uIcc 0 tau,
      HasDerivAt (fun s : ℝ ↦ Real.exp (c * s) / c) (Real.exp (c * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by simpa using (hasDerivAt_id' t).const_mul c
    simpa [div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ hc] using h1.exp.div_const c
  have hcont : Continuous fun t : ℝ ↦ Real.exp (c * t) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  simpa [mul_zero, Real.exp_zero, sub_div] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 tau)

/-- For `λ < -1`, uniform inverse bound `‖W(τ)⁻¹‖ ≤ κ⁻¹` on `[τ₀, ∞)` (`τ₀ > 0`) yields the
exponential decay estimate
`‖W(τ)⁻¹ y₀‖ ≤ sqrt ((-2 * (1 + λ)) / (κ * (e^{-2(1+λ)τ} - 1))) * ‖y₀‖`. -/
theorem norm_ringInverse_gramianOp_apply_le_of_lt_neg_one
    {lam tau0 tau kappa : ℝ} (hlam : lam < -1) (htau0 : 0 < tau0) (htau : tau0 ≤ tau)
    (hkappa : 0 < kappa) (hinv : ‖Ring.inverse (gramianOp lam tau)‖ ≤ kappa⁻¹) (y₀ : SeqL2) :
    ‖Ring.inverse (gramianOp lam tau) y₀‖ ≤
      Real.sqrt ((-2 * (1 + lam)) / (kappa * (Real.exp (-2 * (1 + lam) * tau) - 1))) *
        ‖y₀‖ := by
  have htau_pos : 0 < tau := htau0.trans_le htau
  let c : ℝ := -2 * (1 + lam)
  have hc : 0 < c := by dsimp [c]; linarith
  let E : ℝ := Real.exp (c * tau) - 1
  have hE : 0 < E := by dsimp [E]; linarith [Real.one_lt_exp_iff.mpr (mul_pos hc htau_pos)]
  let y : SeqL2 := Ring.inverse (gramianOp lam tau) y₀
  have hWy : gramianOp lam tau y = y₀ :=
    ContinuousLinearMap.apply_ringInverse_apply (gramianOp_properties_of_pos lam htau_pos).2.2.1 y₀
  have hcoer : (E / c) * ‖y‖ ^ 2 ≤ inner ℝ y₀ y := by
    have hlow := integral_exp_neg_mul_le_inner_gramianOp lam htau_pos.le y
    rw [show (fun t : ℝ ↦ Real.exp (-2 * (1 + lam) * t)) = fun t : ℝ ↦ Real.exp (c * t) from rfl,
      integral_exp_mul hc.ne' tau, hWy] at hlow
    exact hlow
  have hy_norm : ‖y‖ ≤ kappa⁻¹ * ‖y₀‖ :=
    ((Ring.inverse (gramianOp lam tau)).le_opNorm y₀).trans
      (mul_le_mul_of_nonneg_right hinv (norm_nonneg y₀))
  have hupper : inner ℝ y₀ y ≤ kappa⁻¹ * ‖y₀‖ ^ 2 := by
    calc inner ℝ y₀ y ≤ ‖y₀‖ * ‖y‖ := real_inner_le_norm _ _
      _ ≤ ‖y₀‖ * (kappa⁻¹ * ‖y₀‖) := mul_le_mul_of_nonneg_left hy_norm (norm_nonneg y₀)
      _ = kappa⁻¹ * ‖y₀‖ ^ 2 := by ring
  have hsq : ‖y‖ ^ 2 ≤ (c / (kappa * E)) * ‖y₀‖ ^ 2 := by
    have hcomb : (E / c) * ‖y‖ ^ 2 ≤ kappa⁻¹ * ‖y₀‖ ^ 2 := hcoer.trans hupper
    have hmul := mul_le_mul_of_nonneg_left hcomb (div_pos hc hE).le
    calc ‖y‖ ^ 2 = (c / E) * ((E / c) * ‖y‖ ^ 2) := by field_simp [hc.ne', hE.ne']
      _ ≤ (c / E) * (kappa⁻¹ * ‖y₀‖ ^ 2) := hmul
      _ = (c / (kappa * E)) * ‖y₀‖ ^ 2 := by field_simp [hkappa.ne', hE.ne']
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg y), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (norm_nonneg y₀)] at hsqrt
  exact hsqrt

/-! ### Section 4: Global Null-Controllability (`λ ≤ -1`) and Repaired Quartic Estimate -/

private lemma gramianControl_admissible_of_lt_neg_one
    {lam tau0 tau kappa rho : ℝ} (hlam : lam < -1) (htau0 : 0 < tau0) (htau : tau0 ≤ tau)
    (hkappa : 0 < kappa) (hinv : ‖Ring.inverse (gramianOp lam tau)‖ ≤ kappa⁻¹)
    (hrho : 0 < rho) (y₀ : SeqL2) (htau_q : ‖y₀‖ ^ 4 / (kappa * rho ^ 4) ≤ tau) :
    IsAdmissibleControl tau rho (gramianControl lam tau y₀) ∧
      mildSolution lam y₀ (gramianControl lam tau y₀) tau = 0 := by
  have htau_pos : 0 < tau := htau0.trans_le htau
  refine ⟨⟨memLp_gramianControl lam tau y₀, ?_⟩, mildSolution_gramianControl htau_pos y₀⟩
  let c : ℝ := -2 * (1 + lam)
  have hc : 0 < c := by dsimp [c]; linarith
  let E : ℝ := Real.exp (c * tau) - 1
  have hE : 0 < E := by dsimp [E]; linarith [Real.one_lt_exp_iff.mpr (mul_pos hc htau_pos)]
  have hexp_ge : c * (‖y₀‖ ^ 4 / (kappa * rho ^ 4)) ≤ E := by
    have h1 := Real.add_one_le_exp (c * (‖y₀‖ ^ 4 / (kappa * rho ^ 4)))
    have h2 : Real.exp (c * (‖y₀‖ ^ 4 / (kappa * rho ^ 4))) ≤ Real.exp (c * tau) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htau_q hc.le)
    dsimp [E]; linarith
  have hpow4 : (c / (kappa * E)) * ‖y₀‖ ^ 4 ≤ rho ^ 4 := by
    have hmul := mul_le_mul_of_nonneg_right hexp_ge (div_pos (pow_pos hrho 4) hE).le
    calc (c / (kappa * E)) * ‖y₀‖ ^ 4
        = (c * (‖y₀‖ ^ 4 / (kappa * rho ^ 4))) * (rho ^ 4 / E) := by
          field_simp [hkappa.ne', hrho.ne', hE.ne']
      _ ≤ E * (rho ^ 4 / E) := hmul
      _ = rho ^ 4 := by field_simp [hE.ne']
  have hsqrt : Real.sqrt (c / (kappa * E)) * ‖y₀‖ ^ 2 ≤ rho ^ 2 := by
    have h1 := Real.sqrt_le_sqrt hpow4
    rw [show ‖y₀‖ ^ 4 = (‖y₀‖ ^ 2) ^ 2 by ring, show rho ^ 4 = (rho ^ 2) ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)] at h1
    exact h1
  have hdecay := norm_ringInverse_gramianOp_apply_le_of_lt_neg_one hlam htau0 htau hkappa hinv y₀
  calc ∫ t in (0 : ℝ)..tau, ‖gramianControl lam tau y₀ t‖ ^ 2
      ≤ ‖y₀‖ * ‖Ring.inverse (gramianOp lam tau) y₀‖ :=
        integral_norm_sq_gramianControl_le htau_pos y₀
    _ ≤ ‖y₀‖ * (Real.sqrt (c / (kappa * E)) * ‖y₀‖) :=
        mul_le_mul_of_nonneg_left hdecay (norm_nonneg _)
    _ = Real.sqrt (c / (kappa * E)) * ‖y₀‖ ^ 2 := by ring
    _ ≤ rho ^ 2 := hsqrt

/-- For every `λ ≤ -1` and energy budget `ρ > 0`, the control system is globally null-controllable
in `ℓ²(ℕ, ℝ)`. -/
theorem isGloballyNullControllable_of_le_neg_one
    {lam rho : ℝ} (hlam : lam ≤ -1) (hrho : 0 < rho) :
    IsGloballyNullControllable lam rho := by
  rcases lt_or_eq_of_le hlam with hlt | rfl
  · obtain ⟨kappa, hkappa, hunif⟩ := exists_kappa_gramianOp_uniform lam zero_lt_one
    intro y₀
    let tau : ℝ := max 1 (‖y₀‖ ^ 4 / (kappa * rho ^ 4))
    have htau1 : 1 ≤ tau := le_max_left _ _
    have htau_q : ‖y₀‖ ^ 4 / (kappa * rho ^ 4) ≤ tau := le_max_right _ _
    obtain ⟨_, _, _, hinv⟩ := hunif htau1
    obtain ⟨hadm, hmild⟩ := gramianControl_admissible_of_lt_neg_one hlt zero_lt_one htau1
      hkappa hinv hrho y₀ htau_q
    exact ⟨tau, gramianControl lam tau y₀, zero_lt_one.trans_le htau1, hadm, hmild⟩
  · obtain ⟨_, _, _, kappa, hkappa, _, hinv⟩ := gramianOp_properties_of_pos (-1) zero_lt_one
    intro y₀
    let eps : ℝ := rho * Real.sqrt kappa
    have heps : 0 < eps := mul_pos hrho (Real.sqrt_pos.mpr hkappa)
    obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp (tendsto_expOp_systemOp_neg_one y₀) eps heps
    let tau0 : ℝ := max T₁ 1
    have htau0 : 0 < tau0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let y₁ : SeqL2 := expOp (systemOp (-1)) tau0 y₀
    have hy₁_le : ‖y₁‖ ≤ eps := by
      have h := hT₁ tau0 (le_max_left _ _)
      rw [dist_zero_right] at h
      exact h.le
    let g : ℝ → SeqL2 := gramianControl (-1) 1 y₁
    let f : ℝ → SeqL2 := fun t ↦ if t ≤ tau0 then 0 else g (t - tau0)
    refine ⟨tau0 + 1, f, by linarith, ⟨?_, ?_⟩, ?_⟩
    · have : IsFiniteMeasure (volume.restrict (Ioc 0 tau0)) := ⟨by simp⟩
      have hf0 : MemLp (fun _ : ℝ ↦ (0 : SeqL2)) 2 (volume.restrict (Ioc 0 tau0)) :=
        memLp_const 0
      have hfg : MemLp g 2 (volume.restrict (Ioc 0 (tau0 + 1 - tau0))) := by
        rw [show tau0 + 1 - tau0 = 1 by ring, MeasureTheory.restrict_Ioc_eq_restrict_Icc]
        exact memLp_gramianControl (-1) 1 y₁
      have hcat := SemilinearControl.memLp_concat htau0.le (by linarith : tau0 ≤ tau0 + 1) hf0 hfg
      rwa [MeasureTheory.restrict_Ioc_eq_restrict_Icc] at hcat
    · have hcont_g : Continuous fun t : ℝ ↦ ‖g (t - tau0)‖ ^ 2 :=
        ((continuous_gramianControl (-1) 1 y₁).comp
          (continuous_id.sub continuous_const)).norm.pow 2
      have hagree1 : EqOn (fun t : ℝ ↦ ‖f t‖ ^ 2) (fun _ ↦ (0 : ℝ)) (Ioc 0 tau0) :=
        fun t ht ↦ by simp only [f, ite_eq_left ht.2, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
      have hint1 : IntervalIntegrable (fun t : ℝ ↦ ‖f t‖ ^ 2) volume 0 tau0 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htau0.le]
        exact integrableOn_zero.congr_fun (fun t ht ↦ (hagree1 ht).symm) measurableSet_Ioc
      have hagree2 : EqOn (fun t : ℝ ↦ ‖f t‖ ^ 2) (fun t : ℝ ↦ ‖g (t - tau0)‖ ^ 2)
          (Ioc tau0 (tau0 + 1)) :=
        fun t ht ↦ by simp only [f, ite_eq_right (not_le.mpr ht.1)]
      have hint2 : IntervalIntegrable (fun t : ℝ ↦ ‖f t‖ ^ 2) volume tau0 (tau0 + 1) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
          (hcont_g.intervalIntegrable tau0 (tau0 + 1))).congr_fun
            (fun t ht ↦ (hagree2 ht).symm) measurableSet_Ioc
      have hI1 : ∫ t in (0 : ℝ)..tau0, ‖f t‖ ^ 2 = 0 := by
        rw [intervalIntegral.integral_of_le htau0.le,
          setIntegral_congr_fun measurableSet_Ioc hagree1]
        simp
      have hI2 : ∫ t in tau0..(tau0 + 1), ‖f t‖ ^ 2 = ∫ s in (0 : ℝ)..1, ‖g s‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le (by linarith),
          setIntegral_congr_fun measurableSet_Ioc hagree2,
          ← intervalIntegral.integral_of_le (by linarith : tau0 ≤ tau0 + 1)]
        simpa using intervalIntegral.integral_comp_sub_right (fun s ↦ ‖g s‖ ^ 2) tau0
          (a := tau0) (b := tau0 + 1)
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hI1, hI2, zero_add]
      have hnorm_sq : ‖y₁‖ ^ 2 ≤ rho ^ 2 * kappa := by
        calc ‖y₁‖ ^ 2 ≤ eps ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy₁_le 2
          _ = rho ^ 2 * (Real.sqrt kappa) ^ 2 := mul_pow _ _ _
          _ = rho ^ 2 * kappa := by rw [Real.sq_sqrt hkappa.le]
      calc ∫ s in (0 : ℝ)..1, ‖g s‖ ^ 2
          ≤ ‖y₁‖ * ‖Ring.inverse (gramianOp (-1) 1) y₁‖ :=
            integral_norm_sq_gramianControl_le zero_lt_one y₁
        _ ≤ ‖y₁‖ * (‖Ring.inverse (gramianOp (-1) 1)‖ * ‖y₁‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖y₁‖ * (kappa⁻¹ * ‖y₁‖) := by gcongr
        _ = kappa⁻¹ * ‖y₁‖ ^ 2 := by ring
        _ ≤ kappa⁻¹ * (rho ^ 2 * kappa) :=
            mul_le_mul_of_nonneg_left hnorm_sq (inv_nonneg.mpr hkappa.le)
        _ = rho ^ 2 := by field_simp [hkappa.ne']
    · have hexp_cont : Continuous fun s : ℝ ↦ expOp (systemOp (-1)) (-s) :=
        (differentiable_exp_smul_const ℝ (systemOp (-1))).continuous.comp continuous_neg
      have hcont_m2 : Continuous fun s : ℝ ↦ expOp (systemOp (-1)) (-s) (g (s - tau0)) :=
        hexp_cont.clm_apply ((continuous_gramianControl (-1) 1 y₁).comp
          (continuous_id.sub continuous_const))
      have hagree1 : EqOn (fun s : ℝ ↦ expOp (systemOp (-1)) (-s) (f s)) (fun _ ↦ (0 : SeqL2))
          (Ioc 0 tau0) :=
        fun s hs ↦ by simp only [f, ite_eq_left hs.2, map_zero]
      have hint1 : IntervalIntegrable (fun s : ℝ ↦ expOp (systemOp (-1)) (-s) (f s))
          volume 0 tau0 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htau0.le]
        exact integrableOn_zero.congr_fun (fun s hs ↦ (hagree1 hs).symm) measurableSet_Ioc
      have hagree2 : EqOn (fun s : ℝ ↦ expOp (systemOp (-1)) (-s) (f s))
          (fun s : ℝ ↦ expOp (systemOp (-1)) (-s) (g (s - tau0))) (Ioc tau0 (tau0 + 1)) :=
        fun s hs ↦ by simp only [f, ite_eq_right (not_le.mpr hs.1)]
      have hint2 : IntervalIntegrable (fun s : ℝ ↦ expOp (systemOp (-1)) (-s) (f s))
          volume tau0 (tau0 + 1) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
          (hcont_m2.intervalIntegrable tau0 (tau0 + 1))).congr_fun
            (fun s hs ↦ (hagree2 hs).symm) measurableSet_Ioc
      have hI1 : ∫ s in (0 : ℝ)..tau0, expOp (systemOp (-1)) (-s) (f s) = 0 := by
        rw [intervalIntegral.integral_of_le htau0.le,
          setIntegral_congr_fun measurableSet_Ioc hagree1]
        simp
      have hcont_sub : Continuous fun r : ℝ ↦ expOp (systemOp (-1)) (-r) (g r) :=
        hexp_cont.clm_apply (continuous_gramianControl (-1) 1 y₁)
      have hI2 : ∫ s in tau0..(tau0 + 1), expOp (systemOp (-1)) (-s) (f s) = -y₀ := by
        rw [intervalIntegral.integral_of_le (by linarith),
          setIntegral_congr_fun measurableSet_Ioc hagree2,
          ← intervalIntegral.integral_of_le (by linarith : tau0 ≤ tau0 + 1)]
        have hshift :
            (∫ s in tau0..(tau0 + 1), expOp (systemOp (-1)) (-s) (g (s - tau0))) =
              ∫ r in (0 : ℝ)..1, expOp (systemOp (-1)) (-(r + tau0)) (g r) := by
          have h := intervalIntegral.integral_comp_add_right
            (fun s : ℝ ↦ expOp (systemOp (-1)) (-s) (g (s - tau0))) tau0 (a := 0) (b := 1)
          simpa only [zero_add, add_sub_cancel_right, add_comm 1 tau0] using h.symm
        have hcomp :
            (fun r : ℝ ↦ expOp (systemOp (-1)) (-(r + tau0)) (g r)) =
              fun r : ℝ ↦ expOp (systemOp (-1)) (-tau0) (expOp (systemOp (-1)) (-r) (g r)) := by
          ext r
          rw [show -(r + tau0) = -tau0 + -r by ring, expOp_add_apply]
        rw [hshift, hcomp, (expOp (systemOp (-1)) (-tau0)).intervalIntegral_comp_comm
          (hcont_sub.intervalIntegrable 0 1), integral_expOp_neg_gramianControl zero_lt_one y₁,
          map_neg, show y₁ = expOp (systemOp (-1)) tau0 y₀ from rfl, expOp_neg_apply_apply]
      rw [mildSolution_def, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
        hI1, hI2, zero_add, map_neg, add_neg_cancel]

/-- Repaired quartic transfer time estimate for `λ < -1`: there exist a lower time threshold
`τ₀ > 0` and uniform constant `κ > 0` such that for any `ρ > 0`, any `y₀ ∈ ℓ²`, and any time
`τ ≥ max τ₀ (‖y₀‖⁴ / (κ ρ⁴))`, the explicit Gramian control is `ρ`-admissible and steers `y₀`
to `0` at time `τ`. -/
theorem exists_transfer_time_quartic_of_lt_neg_one {lam : ℝ} (hlam : lam < -1) :
    ∃ tau0 > 0, ∃ kappa > 0, ∀ {rho : ℝ}, 0 < rho → ∀ y₀ : SeqL2, ∀ {tau : ℝ},
      max tau0 (‖y₀‖ ^ 4 / (kappa * rho ^ 4)) ≤ tau →
        IsAdmissibleControl tau rho (gramianControl lam tau y₀) ∧
          mildSolution lam y₀ (gramianControl lam tau y₀) tau = 0 := by
  obtain ⟨kappa, hkappa, hunif⟩ := exists_kappa_gramianOp_uniform lam zero_lt_one
  refine ⟨1, zero_lt_one, kappa, hkappa, fun {rho} hrho y₀ {tau} htau ↦ ?_⟩
  have htau1 : 1 ≤ tau := (le_max_left _ _).trans htau
  have htau_q : ‖y₀‖ ^ 4 / (kappa * rho ^ 4) ≤ tau := (le_max_right _ _).trans htau
  obtain ⟨_, _, _, hinv⟩ := hunif htau1
  exact gramianControl_admissible_of_lt_neg_one hlam zero_lt_one htau1 hkappa hinv hrho y₀ htau_q

/-! ### Section 5: Small-State Counterexample Without Lower Time Threshold -/

private lemma integral_norm_le_sqrt_mul_rho {tau rho : ℝ} (htau : 0 ≤ tau) (hrho : 0 ≤ rho)
    {f : ℝ → SeqL2} (hf : IsAdmissibleControl tau rho f) :
    ∫ s in (0 : ℝ)..tau, ‖f s‖ ≤ Real.sqrt tau * rho := by
  rcases eq_or_lt_of_le htau with rfl | htau_pos
  · simp [Real.sqrt_zero]
  have hmem_ioc : MemLp f 2 (volume.restrict (Ioc 0 tau)) := by
    rw [MeasureTheory.restrict_Ioc_eq_restrict_Icc]
    exact hf.1
  have : IsFiniteMeasure (volume.restrict (Ioc 0 tau)) := ⟨by simp⟩
  have hint1 : Integrable (fun s ↦ ‖f s‖) (volume.restrict (Ioc 0 tau)) :=
    (hmem_ioc.integrable one_le_two).norm
  have hint2 : Integrable (fun s ↦ ‖f s‖ ^ 2) (volume.restrict (Ioc 0 tau)) :=
    hmem_ioc.norm.integrable_sq
  let I₁ : ℝ := ∫ s in Ioc 0 tau, ‖f s‖
  let I₂ : ℝ := ∫ s in Ioc 0 tau, ‖f s‖ ^ 2
  have hI₂_le : I₂ ≤ rho ^ 2 := by
    simpa only [I₂, ← intervalIntegral.integral_of_le htau] using hf.2
  have hquad : ∀ c : ℝ, 0 ≤ I₂ - 2 * c * I₁ + c ^ 2 * tau := fun c ↦ by
    have hfun : (fun s : ℝ ↦ (‖f s‖ - c) ^ 2) = fun s ↦ ‖f s‖ ^ 2 - 2 * c * ‖f s‖ + c ^ 2 := by
      ext s; ring
    have hint_sub : Integrable (fun s ↦ ‖f s‖ ^ 2 - 2 * c * ‖f s‖) (volume.restrict (Ioc 0 tau)) :=
      hint2.sub (hint1.const_mul (2 * c))
    have hint_c : Integrable (fun _ : ℝ ↦ c ^ 2) (volume.restrict (Ioc 0 tau)) := integrable_const _
    have hnn : 0 ≤ ∫ s in Ioc 0 tau, (‖f s‖ - c) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
    rw [hfun, integral_add hint_sub hint_c, integral_sub hint2 (hint1.const_mul (2 * c)),
      integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal htau] at hnn
    linarith
  have hcs : I₁ ^ 2 ≤ tau * I₂ := by
    have h0 := hquad (I₁ / tau)
    have hcalc : (I₂ - 2 * (I₁ / tau) * I₁ + (I₁ / tau) ^ 2 * tau) * tau = tau * I₂ - I₁ ^ 2 := by
      field_simp [htau_pos.ne']; ring
    have hmul : 0 ≤ (I₂ - 2 * (I₁ / tau) * I₁ + (I₁ / tau) ^ 2 * tau) * tau :=
      mul_nonneg h0 htau
    linarith
  have hsq : I₁ ^ 2 ≤ (Real.sqrt tau * rho) ^ 2 := by
    calc I₁ ^ 2 ≤ tau * I₂ := hcs
      _ ≤ tau * rho ^ 2 := mul_le_mul_of_nonneg_left hI₂_le htau
      _ = (Real.sqrt tau * rho) ^ 2 := by rw [mul_pow, Real.sq_sqrt htau]
  rw [intervalIntegral.integral_of_le htau]
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) hrho)).2

/-- For every `λ : ℝ`, `ρ > 0`, and `κ > 0`, there exists a nonzero initial state `y₀ ∈ ℓ²` for
which the unthresholded transfer time `τ = ‖y₀‖⁴ / (κ ρ⁴)` is strictly positive yet no
`ρ`-admissible control steers `y₀` to `0` at time `τ`. -/
theorem not_forall_transfer_time_quartic_without_lower_bound
    (lam : ℝ) {rho : ℝ} (hrho : 0 < rho) {kappa : ℝ} (hkappa : 0 < kappa) :
    ∃ y₀ : SeqL2, y₀ ≠ 0 ∧ 0 < ‖y₀‖ ^ 4 / (kappa * rho ^ 4) ∧
      ∀ f : ℝ → SeqL2, IsAdmissibleControl (‖y₀‖ ^ 4 / (kappa * rho ^ 4)) rho f →
        mildSolution lam y₀ f (‖y₀‖ ^ 4 / (kappa * rho ^ 4)) ≠ 0 := by
  let M : ℝ := Real.exp (1 + |lam|) / (Real.sqrt kappa * rho)
  have hM : 0 < M := by positivity
  let r : ℝ := min (1 / (2 * M)) (min (1 / 2) (kappa * rho ^ 4))
  have hr : 0 < r := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  let y₀ : SeqL2 := r • lp.single 2 0 (1 : ℝ)
  have hy₀_norm : ‖y₀‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, lp.norm_single (by positivity), norm_one, mul_one]
  have hy₀_ne : y₀ ≠ 0 := by
    rw [← norm_pos_iff, hy₀_norm]
    exact hr
  let tau : ℝ := ‖y₀‖ ^ 4 / (kappa * rho ^ 4)
  have htau_pos : 0 < tau := by dsimp [tau]; rw [hy₀_norm]; positivity
  have hr_half : r ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_kr : r ≤ kappa * rho ^ 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hr_pow4 : r ^ 4 ≤ r := by
    have hr1 : r ≤ 1 := hr_half.trans (by norm_num)
    calc r ^ 4 = r * r ^ 3 := by ring
      _ ≤ r * 1 ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hr1 3) hr.le
      _ = r := by ring
  have htau_le_one : tau ≤ 1 := by
    dsimp [tau]
    rw [hy₀_norm, div_le_one (by positivity)]
    exact hr_pow4.trans hr_kr
  refine ⟨y₀, hy₀_ne, htau_pos, fun f hf hmild ↦ ?_⟩
  have hy₀_eq : y₀ = -∫ s in (0 : ℝ)..tau, expOp (systemOp lam) (-s) (f s) := by
    have h0 := congrArg (expOp (systemOp lam) (-tau)) hmild
    rw [mildSolution_def, map_add, expOp_neg_apply_apply, expOp_neg_apply_apply, map_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hmem_ioc : MemLp f 2 (volume.restrict (Ioc 0 tau)) := by
    rw [MeasureTheory.restrict_Ioc_eq_restrict_Icc]
    exact hf.1
  have : IsFiniteMeasure (volume.restrict (Ioc 0 tau)) := ⟨by simp⟩
  have hint_norm : IntervalIntegrable (fun s : ℝ ↦ ‖f s‖) volume 0 tau :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le htau_pos.le).mpr
      (hmem_ioc.integrable one_le_two).norm
  have hduhamel_bound :
      ‖y₀‖ ≤ Real.exp (tau * (1 + |lam|)) * (Real.sqrt tau * rho) := by
    rw [hy₀_eq, norm_neg]
    calc ‖∫ s in (0 : ℝ)..tau, expOp (systemOp lam) (-s) (f s)‖
        ≤ ∫ s in (0 : ℝ)..tau, Real.exp (tau * (1 + |lam|)) * ‖f s‖ := by
          refine intervalIntegral.norm_integral_le_of_norm_le htau_pos.le
            (Filter.Eventually.of_forall fun s hs ↦ ?_) (hint_norm.const_mul _)
          have hnorm_op : ‖expOp (systemOp lam) (-s)‖ ≤ Real.exp (tau * (1 + |lam|)) := by
            refine (norm_expOp_le (systemOp lam) (-s)).trans (Real.exp_le_exp.mpr ?_)
            rw [abs_neg, abs_of_pos hs.1]
            exact mul_le_mul hs.2 (norm_systemOp_le lam) (norm_nonneg _) htau_pos.le
          exact ((expOp (systemOp lam) (-s)).le_opNorm (f s)).trans
            (mul_le_mul_of_nonneg_right hnorm_op (norm_nonneg _))
      _ = Real.exp (tau * (1 + |lam|)) * ∫ s in (0 : ℝ)..tau, ‖f s‖ :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ Real.exp (tau * (1 + |lam|)) * (Real.sqrt tau * rho) :=
          mul_le_mul_of_nonneg_left (integral_norm_le_sqrt_mul_rho htau_pos.le hrho.le hf)
            (Real.exp_nonneg _)
  have hsqrt_tau : Real.sqrt tau = r ^ 2 / (Real.sqrt kappa * rho ^ 2) := by
    dsimp [tau]
    rw [hy₀_norm, ← Real.sqrt_sq (by positivity : 0 ≤ r ^ 2 / (Real.sqrt kappa * rho ^ 2))]
    congr 1
    rw [div_pow, mul_pow, Real.sq_sqrt hkappa.le]
    ring
  have hexp_le : Real.exp (tau * (1 + |lam|)) ≤ Real.exp (1 + |lam|) :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_left (by positivity) htau_le_one)
  have hbound_M : Real.exp (tau * (1 + |lam|)) * (Real.sqrt tau * rho) ≤ M * r ^ 2 := by
    calc Real.exp (tau * (1 + |lam|)) * (Real.sqrt tau * rho)
        ≤ Real.exp (1 + |lam|) * (Real.sqrt tau * rho) :=
          mul_le_mul_of_nonneg_right hexp_le (mul_nonneg (Real.sqrt_nonneg _) hrho.le)
      _ = Real.exp (1 + |lam|) * (r ^ 2 / (Real.sqrt kappa * rho ^ 2) * rho) := by
          rw [hsqrt_tau]
      _ = M * r ^ 2 := by
          dsimp [M]; field_simp [hrho.ne', (Real.sqrt_pos.mpr hkappa).ne']
  have hr_M : r ≤ 1 / (2 * M) := min_le_left _ _
  have hMr_lt : M * r ^ 2 < r := by
    have hMr : M * r ≤ 1 / 2 := by
      calc M * r ≤ M * (1 / (2 * M)) := mul_le_mul_of_nonneg_left hr_M hM.le
        _ = 1 / 2 := by field_simp [hM.ne']
    nlinarith
  linarith [hduhamel_bound, hbound_M]

/-! ### Section 6: Intended-Domain Non-Vacuity Witness -/

/-- Non-vacuity witness on the intended domain `ℓ²(ℕ, ℝ)` with `λ = -2 < -1`, `ρ = 1 > 0`, and
nonzero initial state `y₀ = lp.single 2 0 1`, exhibiting global asymptotic stability, global
null-controllability, and explicit admissible steering to zero. -/
theorem exists_intended_domain_witness :
    ∃ (lam rho : ℝ) (y₀ : SeqL2) (T : ℝ) (f : ℝ → SeqL2),
      lam < -1 ∧ 0 < rho ∧ y₀ ≠ 0 ∧ 0 < T ∧
      IsGloballyAsymptoticallyStable lam ∧
      IsGloballyNullControllable lam rho ∧
      IsAdmissibleControl T rho f ∧
      mildSolution lam y₀ f T = 0 := by
  have hlam : (-2 : ℝ) < -1 := by norm_num
  let y₀ : SeqL2 := lp.single 2 0 (1 : ℝ)
  have hy₀_ne : y₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : SeqL2 ↦ x 0) h
    simp [y₀] at h0
  obtain ⟨tau0, htau0, kappa, hkappa, hctrl⟩ := exists_transfer_time_quartic_of_lt_neg_one hlam
  let T : ℝ := max tau0 (‖y₀‖ ^ 4 / (kappa * (1 : ℝ) ^ 4))
  obtain ⟨hadm, hmild⟩ := hctrl zero_lt_one y₀ le_rfl
  exact ⟨-2, 1, y₀, T, gramianControl (-2) T y₀, hlam, zero_lt_one, hy₀_ne,
    htau0.trans_le (le_max_left _ _), (isGloballyAsymptoticallyStable_iff (-2)).mpr hlam.le,
    isGloballyNullControllable_of_le_neg_one hlam.le zero_lt_one, hadm, hmild⟩

end Papers.arxiv_2111_13045

end
