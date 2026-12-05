module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maikel W. M. C. Bertens, Ellen M. T. Vugts,
   Martijn J. H. Anthonissen, Jan H. M. ten Thije Boonkkamp, Wilbert L. IJzerman, "Numerical
   Methods for the Hyperbolic Monge-Ampère Equation Based on the Method of Characteristics",
   arXiv:2104.11659 (v1), https://arxiv.org/abs/2104.11659, DOI:
   https://doi.org/10.1007/s42985-022-00181-4. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11659.NumericalSchemes

/-!
# Coupled ODE–Spline Convergence Rates Table

Formalizes the coupled characteristic-ODE + clamped B-spline collocation transition operator and
global convergence rate analysis across all five integrator–spline pairings of Section 5.1
(`ms.tex:2071–2166`); the exact first-order reduction witness for Modified Euler with order-$2$
linear B-splines lives in `Papers.arxiv_2104_11659.OrderReduction`.

## Main declarations

- `Papers.arxiv_2104_11659.coupledOdeSplineStep`,
  `Papers.arxiv_2104_11659.norm_coupledOdeSplineStep_local_error_le`,
  `Papers.arxiv_2104_11659.coupledOdeSplineStep_global_error_le`: coupled grid-line ODE +
  clamped B-spline collocation transition operator, single-step local error decomposition, and
  global convergence of order $\min(q_{\mathrm{ODE}}, p)$.
- `Papers.arxiv_2104_11659.coupledForwardEuler_global_error_le`,
  `Papers.arxiv_2104_11659.coupledModifiedEuler_global_error_le`,
  `Papers.arxiv_2104_11659.coupled_convergence_rates_table`,
  `Papers.arxiv_2104_11659.coupled_convergence_rates_table_nonvacuous`: global convergence bounds
  wiring `coupledOdeSplineStep` directly to `forwardEulerStep`, `modifiedEulerStep`, `rk4Step`, and
  `clampedAvgKnots` B-spline collocation across `(EE+2, ME+2, ME+3, ME+5, RK4+5)` with global
  rates $(1, 1, 2, 2, 4)$, plus a joint non-vacuity witness.

## Source correspondence

`ms.tex` (`arXiv:2104.11659v1`):
- Section 5.1.1 (`ms.tex:2071–2118`): Forward Euler + order-$2$ spline.
- Section 5.1.2 (`ms.tex:2119–2154`): Modified Euler + order-$2, 3, 5$ splines.
- Section 5.1.3 (`ms.tex:2155–2166`): Classic RK4 + order-$5$ spline.
-/

public section

open scoped ContDiff Matrix

namespace Papers.arxiv_2104_11659

/-- One step of a coupled characteristic-ODE + clamped B-spline collocation scheme on a grid
`yGrid : Fin (s + 1) → ℝ`: advances grid values by `odeStep hx` to arrived sites `t` and
re-interpolates onto `yGrid` via `collocationSplineVec u t`. -/
noncomputable def coupledOdeSplineStep {p s : ℕ}
    (u : Fin (s + p + 2) → ℝ) (t yGrid : Fin (s + 1) → ℝ)
    (odeStep : ℝ → (Fin (s + 1) → ℝ) → (Fin (s + 1) → ℝ))
    (hx : ℝ) (U : Fin (s + 1) → ℝ) : Fin (s + 1) → ℝ :=
  fun j ↦ collocationSplineVec u t (odeStep hx U) (yGrid j)

lemma coupledOdeSplineStep_apply {p s : ℕ}
    (u : Fin (s + p + 2) → ℝ) (t yGrid : Fin (s + 1) → ℝ)
    (odeStep : ℝ → (Fin (s + 1) → ℝ) → (Fin (s + 1) → ℝ))
    (hx : ℝ) (U : Fin (s + 1) → ℝ) (j : Fin (s + 1)) :
    coupledOdeSplineStep u t yGrid odeStep hx U j =
      collocationSplineVec u t (odeStep hx U) (yGrid j) := by rfl

/-- **Single-step coupled ODE + clamped B-spline collocation local error bound**: combining an
$\varepsilon_{\mathrm{ode}}$ ODE defect at arrived sites `t` with the $\mathcal{O}(h_y^{p+1})$
clamped Schoenberg–Whitney B-spline collocation error bound gives
$\|\mathbf{A}^{-1}\|_\infty \varepsilon_{\mathrm{ode}} + C(p, \|\mathbf{A}^{-1}\|_\infty)
G_{\max} h_y^{p + 1}$. -/
theorem norm_coupledOdeSplineStep_local_error_le {p s : ℕ}
    {u : Fin (s + p + 2) → ℝ} {a b : ℝ} {t yGrid : Fin (s + 1) → ℝ}
    {odeStep : ℝ → (Fin (s + 1) → ℝ) → (Fin (s + 1) → ℝ)}
    {hx hy G_max ε_ode : ℝ} {U : Fin (s + 1) → ℝ} {g : ℝ → ℝ}
    (hp : 1 ≤ p) (hu : BSpline.IsClampedFinKnot u a b) (hmult : BSpline.HasInteriorMultLe u a b p)
    (ht_mono : StrictMono t) (ht0 : t 0 = a) (hts : t (Fin.last s) = b)
    (hsw : ∀ i : Fin (s + 1), 1 ≤ i.1 → i.1 < s →
      u ⟨i.1, by omega⟩ < t i ∧ t i < u ⟨i.1 + p + 1, by omega⟩)
    (hhy0 : 0 ≤ hy) (hG0 : 0 ≤ G_max)
    (hstep : ∀ q : Fin (s + p + 1), u ⟨q.1 + 1, by omega⟩ - u ⟨q.1, by omega⟩ ≤ hy)
    (hyGrid : ∀ j : Fin (s + 1), yGrid j ∈ Set.Icc a b) (hg : ContDiff ℝ (p + 1 : ℕ) g)
    (hG : ∀ y ∈ Set.Icc a b, |iteratedDeriv (p + 1) g y| ≤ G_max)
    (hode : ‖odeStep hx U - fun i ↦ g (t i)‖ ≤ ε_ode) :
    ‖coupledOdeSplineStep u t yGrid odeStep hx U - fun j ↦ g (yGrid j)‖ ≤
      matrixInfNorm (BSpline.finCollocationMatrix u t)⁻¹ * ε_ode +
        collocationErrorConst p (matrixInfNorm (BSpline.finCollocationMatrix u t)⁻¹) *
          G_max * hy ^ (p + 1) := by
  let A := BSpline.finCollocationMatrix u t
  have hε0 : 0 ≤ ε_ode := le_trans (norm_nonneg _) hode
  have hM0 : 0 ≤ matrixInfNorm A⁻¹ := matrixInfNorm_nonneg A⁻¹
  have hC0 : 0 ≤ collocationErrorConst p (matrixInfNorm A⁻¹) := (collocationErrorConst_pos p hM0).le
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have h1 : |collocationSplineVec u t (odeStep hx U) (yGrid j) -
      collocationSpline u t g (yGrid j)| ≤ matrixInfNorm A⁻¹ * ε_ode := by
    rw [← collocationSplineVec_comp, collocationSplineVec_apply, collocationSplineVec_apply,
      ← Finset.sum_sub_distrib]
    calc
      |∑ k : Fin (s + 1), ((A⁻¹ *ᵥ odeStep hx U) k * BSpline.finClampedBasis u k (yGrid j) -
          (A⁻¹ *ᵥ fun i ↦ g (t i)) k * BSpline.finClampedBasis u k (yGrid j))|
        ≤ ∑ k : Fin (s + 1), |((A⁻¹ *ᵥ odeStep hx U) k - (A⁻¹ *ᵥ fun i ↦ g (t i)) k) *
            BSpline.finClampedBasis u k (yGrid j)| := by
          simp_rw [← sub_mul]; exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin (s + 1), |(A⁻¹ *ᵥ (odeStep hx U - fun i ↦ g (t i))) k| *
            BSpline.finClampedBasis u k (yGrid j) := Finset.sum_congr rfl fun k _ ↦ by
          have hsub := (congr_fun (Matrix.mulVec_sub A⁻¹ (odeStep hx U) (fun i ↦ g (t i))) k).symm
          rw [← Pi.sub_apply, hsub, abs_mul,
            abs_of_nonneg (BSpline.finClampedBasis_nonneg hu k (yGrid j))]
      _ ≤ ∑ k : Fin (s + 1), (matrixInfNorm A⁻¹ * ε_ode) *
            BSpline.finClampedBasis u k (yGrid j) := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (abs_mulVec_le_matrixInfNorm A⁻¹ hε0
            (fun i ↦ by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ i).trans hode) k)
            (BSpline.finClampedBasis_nonneg hu k (yGrid j))
      _ = matrixInfNorm A⁻¹ * ε_ode := by
          rw [← Finset.mul_sum, BSpline.sum_finClampedBasis_eq_one hu (hyGrid j), mul_one]
  have h2 : |collocationSpline u t g (yGrid j) - g (yGrid j)| ≤
      collocationErrorConst p (matrixInfNorm A⁻¹) * G_max * hy ^ (p + 1) := by
    rw [abs_sub_comm]
    exact abs_sub_collocationSpline_le hp hu hmult ht_mono ht0 hts hsw hhy0 hG0 hstep hg hG
      (hyGrid j)
  calc
    |coupledOdeSplineStep u t yGrid odeStep hx U j - g (yGrid j)|
      = |(collocationSplineVec u t (odeStep hx U) (yGrid j) - collocationSpline u t g (yGrid j)) +
          (collocationSpline u t g (yGrid j) - g (yGrid j))| := by
        rw [coupledOdeSplineStep_apply]; ring_nf
    _ ≤ |collocationSplineVec u t (odeStep hx U) (yGrid j) - collocationSpline u t g (yGrid j)| +
          |collocationSpline u t g (yGrid j) - g (yGrid j)| := abs_add_le _ _
    _ ≤ _ := add_le_add h1 h2

/-- **Global convergence theorem for `coupledOdeSplineStep`**: combining
`norm_coupledOdeSplineStep_local_error_le` with `coupled_ode_spline_global_error_le` yields global
order `min qODE p` ($k_{\mathrm{spl}} = p + 1$) for any ODE step with local error
$C_{\mathrm{ODE}} h_x^{q_{\mathrm{ODE}} + 1}$ coupled to degree-$p$ clamped B-spline collocation.
-/
theorem coupledOdeSplineStep_global_error_le {p s qODE n : ℕ}
    {u : Fin (s + p + 2) → ℝ} {a b : ℝ} {t yGrid : Fin (s + 1) → ℝ}
    {odeStep : ℝ → (Fin (s + 1) → ℝ) → (Fin (s + 1) → ℝ)}
    {w : ℝ → ℝ → ℝ} {hx hy cmin Λ CODE G_max : ℝ} (Y₀ : Fin (s + 1) → ℝ)
    (hp : 1 ≤ p) (hu : BSpline.IsClampedFinKnot u a b) (hmult : BSpline.HasInteriorMultLe u a b p)
    (ht_mono : StrictMono t) (ht0 : t 0 = a) (hts : t (Fin.last s) = b)
    (hsw : ∀ i : Fin (s + 1), 1 ≤ i.1 → i.1 < s →
      u ⟨i.1, by omega⟩ < t i ∧ t i < u ⟨i.1 + p + 1, by omega⟩)
    (hcmin : 0 < cmin) (hhx_lo : cmin * hy ≤ hx) (hhx_hi : hx ≤ hy) (hhy_pos : 0 < hy)
    (hhy_le : hy ≤ 1) (hΛ : 0 ≤ Λ) (hCODE : 0 ≤ CODE) (hG0 : 0 ≤ G_max)
    (hstep : ∀ q : Fin (s + p + 1), u ⟨q.1 + 1, by omega⟩ - u ⟨q.1, by omega⟩ ≤ hy)
    (hyGrid : ∀ j : Fin (s + 1), yGrid j ∈ Set.Icc a b)
    (hw_smooth : ∀ m < n, ContDiff ℝ (p + 1 : ℕ) (w (((m : ℝ) + 1) * hx)))
    (hw_deriv : ∀ m < n, ∀ y ∈ Set.Icc a b,
      |iteratedDeriv (p + 1) (w (((m : ℝ) + 1) * hx)) y| ≤ G_max)
    (hstab : ∀ U V : Fin (s + 1) → ℝ,
      ‖coupledOdeSplineStep u t yGrid odeStep hx U -
        coupledOdeSplineStep u t yGrid odeStep hx V‖ ≤ (1 + hx * Λ) * ‖U - V‖)
    (hode_loc : ∀ m < n,
      ‖odeStep hx (fun j ↦ w (m * hx) (yGrid j)) - fun i ↦ w (((m : ℝ) + 1) * hx) (t i)‖ ≤
        CODE * hx ^ (qODE + 1)) :
    let A := BSpline.finCollocationMatrix u t
    let Y : ℝ → Fin (s + 1) → ℝ := fun x j ↦ w x (yGrid j)
    ‖(coupledOdeSplineStep u t yGrid odeStep hx)^[n] Y₀ - Y (n * hx)‖ ≤
      Real.exp (Λ * (n * hx)) * ‖Y₀ - Y 0‖ +
        (matrixInfNorm A⁻¹ * CODE + collocationErrorConst p (matrixInfNorm A⁻¹) * G_max / cmin) *
          gronwallEnvelope Λ (n * hx) * hy ^ min qODE p := by
  intro A Y
  have hM0 : 0 ≤ matrixInfNorm A⁻¹ := matrixInfNorm_nonneg A⁻¹
  have hC0 : 0 ≤ collocationErrorConst p (matrixInfNorm A⁻¹) := (collocationErrorConst_pos p hM0).le
  simpa only [Nat.add_sub_cancel] using coupled_ode_spline_global_error_le
    (Φ := coupledOdeSplineStep u t yGrid odeStep) (Y := Y) (CODE := matrixInfNorm A⁻¹ * CODE)
    (Cspl := collocationErrorConst p (matrixInfNorm A⁻¹) * G_max) (qODE := qODE) (kspl := p + 1)
    (n := n) Y₀ (by omega) hcmin hhx_lo hhx_hi hhy_pos hhy_le hΛ (mul_nonneg hM0 hCODE)
    (mul_nonneg hC0 hG0) hstab fun m hm ↦ (norm_coupledOdeSplineStep_local_error_le hp hu hmult
      ht_mono ht0 hts hsw hhy_pos.le hG0 hstep hyGrid (hw_smooth m hm) (hw_deriv m hm)
      (hode_loc m hm)).trans_eq (by ring)

/-- Global convergence wiring `forwardEulerStep`, `norm_forwardEuler_local_error_le`, and
`clampedAvgKnots p t` into `coupledOdeSplineStep` (global order `min 1 p`). -/
theorem coupledForwardEuler_global_error_le {p s n : ℕ}
    {t yGrid : Fin (s + 1) → ℝ} {F : (Fin (s + 1) → ℝ) → (Fin (s + 1) → ℝ)}
    {w : ℝ → ℝ → ℝ} {γ : ℕ → ℝ → Fin (s + 1) → ℝ}
    {hx hy cmin Λ M₂ G_max : ℝ} (Y₀ : Fin (s + 1) → ℝ)
    (hp : 1 ≤ p) (hps : p ≤ s) (ht_mono : StrictMono t) (hcmin : 0 < cmin) (hhx_lo : cmin * hy ≤ hx)
    (hhx_hi : hx ≤ hy) (hhy_pos : 0 < hy) (hhy_le : hy ≤ 1) (hΛ : 0 ≤ Λ) (hM₂_nn : 0 ≤ M₂)
    (hG0 : 0 ≤ G_max)
    (hstep : ∀ q : Fin (s + p + 1),
      clampedAvgKnots p t ⟨q.1 + 1, by omega⟩ - clampedAvgKnots p t ⟨q.1, by omega⟩ ≤ hy)
    (hyGrid : ∀ j : Fin (s + 1), yGrid j ∈ Set.Icc (t 0) (t (Fin.last s)))
    (hw_smooth : ∀ m < n, ContDiff ℝ (p + 1 : ℕ) (w (((m : ℝ) + 1) * hx)))
    (hw_deriv : ∀ m < n, ∀ y ∈ Set.Icc (t 0) (t (Fin.last s)),
      |iteratedDeriv (p + 1) (w (((m : ℝ) + 1) * hx)) y| ≤ G_max)
    (hstab : ∀ U V : Fin (s + 1) → ℝ,
      ‖coupledOdeSplineStep (clampedAvgKnots p t) t yGrid (forwardEulerStep F) hx U -
        coupledOdeSplineStep (clampedAvgKnots p t) t yGrid (forwardEulerStep F) hx V‖ ≤
        (1 + hx * Λ) * ‖U - V‖)
    (hγ0 : ∀ m < n, γ m 0 = fun j ↦ w (m * hx) (yGrid j))
    (hγ1 : ∀ m < n, γ m hx = fun i ↦ w (((m : ℝ) + 1) * hx) (t i))
    (hγ_cd : ∀ m < n, ContDiffOn ℝ 2 (γ m) (Set.Icc 0 hx))
    (hγ_ode : ∀ m < n, HasDerivWithinAt (γ m) (F (γ m 0)) (Set.Icc 0 hx) 0)
    (hM₂ : ∀ m < n, ∀ τ ∈ Set.Icc 0 hx, ‖iteratedDerivWithin 2 (γ m) (Set.Icc 0 hx) τ‖ ≤ M₂) :
    let u := clampedAvgKnots p t
    let A := BSpline.finCollocationMatrix u t
    let Y : ℝ → Fin (s + 1) → ℝ := fun x j ↦ w x (yGrid j)
    ‖(coupledOdeSplineStep u t yGrid (forwardEulerStep F) hx)^[n] Y₀ - Y (n * hx)‖ ≤
      Real.exp (Λ * (n * hx)) * ‖Y₀ - Y 0‖ +
        (matrixInfNorm A⁻¹ * (M₂ / 2) + collocationErrorConst p (matrixInfNorm A⁻¹) * G_max / cmin)
          * gronwallEnvelope Λ (n * hx) * hy ^ min 1 p :=
  coupledOdeSplineStep_global_error_le (qODE := 1) (CODE := M₂ / 2) Y₀ hp
    (isClampedFinKnot_clampedAvgKnots hp hps ht_mono) (hasInteriorMultLe_clampedAvgKnots hp ht_mono)
    ht_mono rfl rfl (clampedAvgKnots_schoenbergWhitney hp ht_mono) hcmin hhx_lo hhx_hi hhy_pos
    hhy_le hΛ (by positivity) hG0 hstep hyGrid hw_smooth hw_deriv hstab fun m hm ↦ by
      rw [← hγ0 m hm, ← hγ1 m hm]
      exact norm_forwardEuler_local_error_le (lt_of_lt_of_le (mul_pos hcmin hhy_pos) hhx_lo)
        (hγ_cd m hm) (hγ_ode m hm) (hM₂ m hm)

/-- Global convergence wiring `modifiedEulerStep`, `norm_modifiedEuler_local_error_le`, and
`clampedAvgKnots p t` into `coupledOdeSplineStep` (global order `min 2 p`). -/
theorem coupledModifiedEuler_global_error_le {p s n : ℕ}
    {t yGrid : Fin (s + 1) → ℝ} {F : (Fin (s + 1) → ℝ) → (Fin (s + 1) → ℝ)}
    {w : ℝ → ℝ → ℝ} {γ : ℕ → ℝ → Fin (s + 1) → ℝ}
    {L hx hy cmin Λ M₂ M₃ G_max : ℝ} (Y₀ : Fin (s + 1) → ℝ)
    (hp : 1 ≤ p) (hps : p ≤ s) (ht_mono : StrictMono t) (hcmin : 0 < cmin) (hhx_lo : cmin * hy ≤ hx)
    (hhx_hi : hx ≤ hy) (hhy_pos : 0 < hy) (hhy_le : hy ≤ 1) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L)
    (hM₂_nn : 0 ≤ M₂) (hM₃_nn : 0 ≤ M₃) (hG0 : 0 ≤ G_max)
    (hF : ∀ U V : Fin (s + 1) → ℝ, ‖F U - F V‖ ≤ L * ‖U - V‖)
    (hstep : ∀ q : Fin (s + p + 1),
      clampedAvgKnots p t ⟨q.1 + 1, by omega⟩ - clampedAvgKnots p t ⟨q.1, by omega⟩ ≤ hy)
    (hyGrid : ∀ j : Fin (s + 1), yGrid j ∈ Set.Icc (t 0) (t (Fin.last s)))
    (hw_smooth : ∀ m < n, ContDiff ℝ (p + 1 : ℕ) (w (((m : ℝ) + 1) * hx)))
    (hw_deriv : ∀ m < n, ∀ y ∈ Set.Icc (t 0) (t (Fin.last s)),
      |iteratedDeriv (p + 1) (w (((m : ℝ) + 1) * hx)) y| ≤ G_max)
    (hstab : ∀ U V : Fin (s + 1) → ℝ,
      ‖coupledOdeSplineStep (clampedAvgKnots p t) t yGrid (modifiedEulerStep F) hx U -
        coupledOdeSplineStep (clampedAvgKnots p t) t yGrid (modifiedEulerStep F) hx V‖ ≤
        (1 + hx * Λ) * ‖U - V‖)
    (hγ0 : ∀ m < n, γ m 0 = fun j ↦ w (m * hx) (yGrid j))
    (hγ1 : ∀ m < n, γ m hx = fun i ↦ w (((m : ℝ) + 1) * hx) (t i))
    (hγ_cd : ∀ m < n, ContDiffOn ℝ 3 (γ m) (Set.Icc 0 hx))
    (hγ_ode : ∀ m < n, ∀ τ ∈ Set.Icc 0 hx, HasDerivWithinAt (γ m) (F (γ m τ)) (Set.Icc 0 hx) τ)
    (hM₂ : ∀ m < n, ∀ τ ∈ Set.Icc 0 hx, ‖iteratedDerivWithin 2 (γ m) (Set.Icc 0 hx) τ‖ ≤ M₂)
    (hM₃ : ∀ m < n, ∀ τ ∈ Set.Icc 0 hx, ‖iteratedDerivWithin 3 (γ m) (Set.Icc 0 hx) τ‖ ≤ M₃) :
    let u := clampedAvgKnots p t
    let A := BSpline.finCollocationMatrix u t
    let Y : ℝ → Fin (s + 1) → ℝ := fun x j ↦ w x (yGrid j)
    ‖(coupledOdeSplineStep u t yGrid (modifiedEulerStep F) hx)^[n] Y₀ - Y (n * hx)‖ ≤
      Real.exp (Λ * (n * hx)) * ‖Y₀ - Y 0‖ +
        (matrixInfNorm A⁻¹ * (L * M₂ / 8 + M₃ / 24) +
          collocationErrorConst p (matrixInfNorm A⁻¹) * G_max / cmin) *
          gronwallEnvelope Λ (n * hx) * hy ^ min 2 p :=
  coupledOdeSplineStep_global_error_le (qODE := 2) (CODE := L * M₂ / 8 + M₃ / 24) Y₀ hp
    (isClampedFinKnot_clampedAvgKnots hp hps ht_mono) (hasInteriorMultLe_clampedAvgKnots hp ht_mono)
    ht_mono rfl rfl (clampedAvgKnots_schoenbergWhitney hp ht_mono) hcmin hhx_lo hhx_hi hhy_pos
    hhy_le hΛ (by positivity) hG0 hstep hyGrid hw_smooth hw_deriv hstab fun m hm ↦ by
      rw [← hγ0 m hm, ← hγ1 m hm]
      exact norm_modifiedEuler_local_error_le (lt_of_lt_of_le (mul_pos hcmin hhy_pos) hhx_lo) hL hF
        (hγ_cd m hm) (hγ_ode m hm) (hM₂ m hm) (hM₃ m hm)

/-- **Five-regime coupled convergence table** (`ms.tex:2071–2166`, Sections 5.1.1–5.1.3): global
error bounds for the actual `coupledOdeSplineStep` operator wired to `forwardEulerStep`,
`modifiedEulerStep`, `rk4Step`, and `clampedAvgKnots` B-spline collocation across all five pairings
on a common smooth characteristic grid problem: EE + order 2 ($h_y^1$), ME + order 2 ($h_y^1$),
ME + order 3 ($h_y^2$), ME + order 5 ($h_y^2$), and RK4 + order 5 ($h_y^4$). -/
theorem coupled_convergence_rates_table {s n : ℕ}
    {t yGrid : Fin (s + 1) → ℝ} {F : (Fin (s + 1) → ℝ) → (Fin (s + 1) → ℝ)}
    {w : ℝ → ℝ → ℝ} {γ : ℕ → ℝ → Fin (s + 1) → ℝ}
    {L hx hy cmin Λ M₂ M₃ C_rk4 G₂ G₃ G₅ : ℝ} (Y₀ : Fin (s + 1) → ℝ)
    (hs : 4 ≤ s) (ht : StrictMono t) (hcmin : 0 < cmin) (hlo : cmin * hy ≤ hx) (hhi : hx ≤ hy)
    (hhy : 0 < hy) (hhy1 : hy ≤ 1) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) (hM₂_nn : 0 ≤ M₂)
    (hM₃_nn : 0 ≤ M₃) (hCrk4 : 0 ≤ C_rk4) (hG₂ : 0 ≤ G₂) (hG₃ : 0 ≤ G₃) (hG₅ : 0 ≤ G₅)
    (hF : ∀ U V : Fin (s + 1) → ℝ, ‖F U - F V‖ ≤ L * ‖U - V‖)
    (hstep1 : ∀ q : Fin (s + 2),
      clampedAvgKnots 1 t ⟨q.1 + 1, by omega⟩ - clampedAvgKnots 1 t ⟨q.1, by omega⟩ ≤ hy)
    (hstep2 : ∀ q : Fin (s + 3),
      clampedAvgKnots 2 t ⟨q.1 + 1, by omega⟩ - clampedAvgKnots 2 t ⟨q.1, by omega⟩ ≤ hy)
    (hstep4 : ∀ q : Fin (s + 5),
      clampedAvgKnots 4 t ⟨q.1 + 1, by omega⟩ - clampedAvgKnots 4 t ⟨q.1, by omega⟩ ≤ hy)
    (hyGrid : ∀ j : Fin (s + 1), yGrid j ∈ Set.Icc (t 0) (t (Fin.last s)))
    (hw_cd : ∀ m < n, ContDiff ℝ (5 : ℕ) (w (((m : ℝ) + 1) * hx)))
    (hw_d2 : ∀ m < n, ∀ y ∈ Set.Icc (t 0) (t (Fin.last s)),
      |iteratedDeriv 2 (w (((m : ℝ) + 1) * hx)) y| ≤ G₂)
    (hw_d3 : ∀ m < n, ∀ y ∈ Set.Icc (t 0) (t (Fin.last s)),
      |iteratedDeriv 3 (w (((m : ℝ) + 1) * hx)) y| ≤ G₃)
    (hw_d5 : ∀ m < n, ∀ y ∈ Set.Icc (t 0) (t (Fin.last s)),
      |iteratedDeriv 5 (w (((m : ℝ) + 1) * hx)) y| ≤ G₅)
    (hstab_ee1 : ∀ U V : Fin (s + 1) → ℝ,
      ‖coupledOdeSplineStep (clampedAvgKnots 1 t) t yGrid (forwardEulerStep F) hx U -
        coupledOdeSplineStep (clampedAvgKnots 1 t) t yGrid (forwardEulerStep F) hx V‖ ≤
        (1 + hx * Λ) * ‖U - V‖)
    (hstab_me1 : ∀ U V : Fin (s + 1) → ℝ,
      ‖coupledOdeSplineStep (clampedAvgKnots 1 t) t yGrid (modifiedEulerStep F) hx U -
        coupledOdeSplineStep (clampedAvgKnots 1 t) t yGrid (modifiedEulerStep F) hx V‖ ≤
        (1 + hx * Λ) * ‖U - V‖)
    (hstab_me2 : ∀ U V : Fin (s + 1) → ℝ,
      ‖coupledOdeSplineStep (clampedAvgKnots 2 t) t yGrid (modifiedEulerStep F) hx U -
        coupledOdeSplineStep (clampedAvgKnots 2 t) t yGrid (modifiedEulerStep F) hx V‖ ≤
        (1 + hx * Λ) * ‖U - V‖)
    (hstab_me4 : ∀ U V : Fin (s + 1) → ℝ,
      ‖coupledOdeSplineStep (clampedAvgKnots 4 t) t yGrid (modifiedEulerStep F) hx U -
        coupledOdeSplineStep (clampedAvgKnots 4 t) t yGrid (modifiedEulerStep F) hx V‖ ≤
        (1 + hx * Λ) * ‖U - V‖)
    (hstab_rk4 : ∀ U V : Fin (s + 1) → ℝ,
      ‖coupledOdeSplineStep (clampedAvgKnots 4 t) t yGrid
          (fun h U ↦ rk4Step (fun _ ↦ F) h 0 U) hx U -
        coupledOdeSplineStep (clampedAvgKnots 4 t) t yGrid
          (fun h U ↦ rk4Step (fun _ ↦ F) h 0 U) hx V‖ ≤ (1 + hx * Λ) * ‖U - V‖)
    (hγ0 : ∀ m < n, γ m 0 = fun j ↦ w (m * hx) (yGrid j))
    (hγ1 : ∀ m < n, γ m hx = fun i ↦ w (((m : ℝ) + 1) * hx) (t i))
    (hγ_cd : ∀ m < n, ContDiffOn ℝ 3 (γ m) (Set.Icc 0 hx))
    (hγ_ode : ∀ m < n, ∀ τ ∈ Set.Icc 0 hx, HasDerivWithinAt (γ m) (F (γ m τ)) (Set.Icc 0 hx) τ)
    (hM₂ : ∀ m < n, ∀ τ ∈ Set.Icc 0 hx, ‖iteratedDerivWithin 2 (γ m) (Set.Icc 0 hx) τ‖ ≤ M₂)
    (hM₃ : ∀ m < n, ∀ τ ∈ Set.Icc 0 hx, ‖iteratedDerivWithin 3 (γ m) (Set.Icc 0 hx) τ‖ ≤ M₃)
    (hrk4_loc : ∀ m < n,
      ‖rk4Step (fun _ ↦ F) hx 0 (fun j ↦ w (m * hx) (yGrid j)) -
        fun i ↦ w (((m : ℝ) + 1) * hx) (t i)‖ ≤ C_rk4 * hx ^ 5) :
    let u1 := clampedAvgKnots 1 t; let u2 := clampedAvgKnots 2 t; let u4 := clampedAvgKnots 4 t
    let A1 := BSpline.finCollocationMatrix u1 t; let A2 := BSpline.finCollocationMatrix u2 t
    let A4 := BSpline.finCollocationMatrix u4 t
    let Y : ℝ → Fin (s + 1) → ℝ := fun x j ↦ w x (yGrid j)
    let cME := L * M₂ / 8 + M₃ / 24
    ‖(coupledOdeSplineStep u1 t yGrid (forwardEulerStep F) hx)^[n] Y₀ - Y (n * hx)‖ ≤
      Real.exp (Λ * (n * hx)) * ‖Y₀ - Y 0‖ +
        (matrixInfNorm A1⁻¹ * (M₂ / 2) + collocationErrorConst 1 (matrixInfNorm A1⁻¹) * G₂ / cmin) *
          gronwallEnvelope Λ (n * hx) * hy ^ 1 ∧
    ‖(coupledOdeSplineStep u1 t yGrid (modifiedEulerStep F) hx)^[n] Y₀ - Y (n * hx)‖ ≤
      Real.exp (Λ * (n * hx)) * ‖Y₀ - Y 0‖ +
        (matrixInfNorm A1⁻¹ * cME + collocationErrorConst 1 (matrixInfNorm A1⁻¹) * G₂ / cmin) *
          gronwallEnvelope Λ (n * hx) * hy ^ 1 ∧
    ‖(coupledOdeSplineStep u2 t yGrid (modifiedEulerStep F) hx)^[n] Y₀ - Y (n * hx)‖ ≤
      Real.exp (Λ * (n * hx)) * ‖Y₀ - Y 0‖ +
        (matrixInfNorm A2⁻¹ * cME + collocationErrorConst 2 (matrixInfNorm A2⁻¹) * G₃ / cmin) *
          gronwallEnvelope Λ (n * hx) * hy ^ 2 ∧
    ‖(coupledOdeSplineStep u4 t yGrid (modifiedEulerStep F) hx)^[n] Y₀ - Y (n * hx)‖ ≤
      Real.exp (Λ * (n * hx)) * ‖Y₀ - Y 0‖ +
        (matrixInfNorm A4⁻¹ * cME + collocationErrorConst 4 (matrixInfNorm A4⁻¹) * G₅ / cmin) *
          gronwallEnvelope Λ (n * hx) * hy ^ 2 ∧
    ‖(coupledOdeSplineStep u4 t yGrid (fun h U ↦ rk4Step (fun _ ↦ F) h 0 U) hx)^[n] Y₀ -
        Y (n * hx)‖ ≤
      Real.exp (Λ * (n * hx)) * ‖Y₀ - Y 0‖ +
        (matrixInfNorm A4⁻¹ * C_rk4 + collocationErrorConst 4 (matrixInfNorm A4⁻¹) * G₅ / cmin) *
          gronwallEnvelope Λ (n * hx) * hy ^ 4 := by
  intro u1 u2 u4 A1 A2 A4 Y cME
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact coupledForwardEuler_global_error_le (p := 1) Y₀ le_rfl (by omega) ht hcmin hlo hhi hhy
      hhy1 hΛ hM₂_nn hG₂ hstep1 hyGrid
      (fun m hm ↦ (hw_cd m hm).of_le (Nat.cast_le.mpr (by decide))) hw_d2 hstab_ee1 hγ0 hγ1
      (fun m hm ↦ (hγ_cd m hm).of_le (by norm_num))
      (fun m hm ↦ hγ_ode m hm 0 ⟨le_rfl, (lt_of_lt_of_le (mul_pos hcmin hhy) hlo).le⟩) hM₂
  · exact coupledModifiedEuler_global_error_le (p := 1) Y₀ le_rfl (by omega) ht hcmin hlo hhi hhy
      hhy1 hΛ hL hM₂_nn hM₃_nn hG₂ hF hstep1 hyGrid
      (fun m hm ↦ (hw_cd m hm).of_le (Nat.cast_le.mpr (by decide))) hw_d2 hstab_me1 hγ0 hγ1 hγ_cd
      hγ_ode hM₂ hM₃
  · exact coupledModifiedEuler_global_error_le (p := 2) Y₀ (by decide) (by omega) ht hcmin hlo hhi
      hhy hhy1 hΛ hL hM₂_nn hM₃_nn hG₃ hF hstep2 hyGrid
      (fun m hm ↦ (hw_cd m hm).of_le (Nat.cast_le.mpr (by decide))) hw_d3 hstab_me2 hγ0 hγ1 hγ_cd
      hγ_ode hM₂ hM₃
  · exact coupledModifiedEuler_global_error_le (p := 4) Y₀ (by decide) hs ht hcmin hlo hhi hhy
      hhy1 hΛ hL hM₂_nn hM₃_nn hG₅ hF hstep4 hyGrid hw_cd hw_d5 hstab_me4 hγ0 hγ1 hγ_cd hγ_ode
      hM₂ hM₃
  · exact coupledOdeSplineStep_global_error_le (p := 4) (qODE := 4) (CODE := C_rk4) Y₀ (by decide)
      (isClampedFinKnot_clampedAvgKnots (by decide) hs ht)
      (hasInteriorMultLe_clampedAvgKnots (by decide) ht) ht rfl rfl
      (clampedAvgKnots_schoenbergWhitney (by decide) ht) hcmin hlo hhi hhy hhy1 hΛ hCrk4 hG₅ hstep4
      hyGrid hw_cd hw_d5 hstab_rk4 hrk4_loc

private lemma collocationSplineVec_at_node {p s : ℕ} (hp : 1 ≤ p) (hps : p ≤ s)
    {t : Fin (s + 1) → ℝ} (ht : StrictMono t) (V : Fin (s + 1) → ℝ) (j : Fin (s + 1)) :
    collocationSplineVec (clampedAvgKnots p t) t V (t j) = V j := by
  let g : ℝ → ℝ := fun y ↦ if h : ∃ i : Fin (s + 1), t i = y then V h.choose else 0
  have hg : ∀ i : Fin (s + 1), g (t i) = V i := fun i ↦ by
    have hex : ∃ k : Fin (s + 1), t k = t i := ⟨i, rfl⟩
    dsimp only [g]
    split_ifs
    exact congrArg V (ht.injective hex.choose_spec)
  have hV : V = fun i ↦ g (t i) := funext fun i ↦ (hg i).symm
  obtain ⟨_, _, _, hinterp⟩ := existsUnique_collocationSpline hp
    (isClampedFinKnot_clampedAvgKnots hp hps ht) (hasInteriorMultLe_clampedAvgKnots hp ht)
    ht rfl rfl (clampedAvgKnots_schoenbergWhitney hp ht) g
  conv_lhs => rw [hV]
  rw [collocationSplineVec_comp, hinterp j, hg j]

/-- **Non-vacuity witness for `coupled_convergence_rates_table`**: directly instantiates
`coupled_convergence_rates_table` on the smooth non-constant profile $w(x, y) = x + y^2$ over the
$5$-node uniform grid $t_j = j / 8 \in [0, 1/2]$ ($s = 4$, $n = 2$, $h_x = h_y = 1/2$, $G_2 = 2$)
with constant forcing $F \equiv 1$, proving all hypotheses are jointly satisfiable. -/
theorem coupled_convergence_rates_table_nonvacuous :
    let t : Fin 5 → ℝ := fun j ↦ (j.1 : ℝ) / 8
    let F : (Fin 5 → ℝ) → (Fin 5 → ℝ) := fun _ _ ↦ 1
    let Y₀ : Fin 5 → ℝ := fun j ↦ (t j) ^ 2
    let Y₂ : Fin 5 → ℝ := fun j ↦ (2 : ℝ) * (1 / 2) + (t j) ^ 2
    let u1 := clampedAvgKnots 1 t; let u2 := clampedAvgKnots 2 t; let u4 := clampedAvgKnots 4 t
    let A1 := BSpline.finCollocationMatrix u1 t
    ‖(coupledOdeSplineStep u1 t t (forwardEulerStep F) (1 / 2))^[2] Y₀ - Y₂‖ ≤
      collocationErrorConst 1 (matrixInfNorm A1⁻¹) * 2 * (1 / 2 : ℝ) ^ 1 ∧
    ‖(coupledOdeSplineStep u1 t t (modifiedEulerStep F) (1 / 2))^[2] Y₀ - Y₂‖ ≤
      collocationErrorConst 1 (matrixInfNorm A1⁻¹) * 2 * (1 / 2 : ℝ) ^ 1 ∧
    ‖(coupledOdeSplineStep u2 t t (modifiedEulerStep F) (1 / 2))^[2] Y₀ - Y₂‖ ≤ 0 ∧
    ‖(coupledOdeSplineStep u4 t t (modifiedEulerStep F) (1 / 2))^[2] Y₀ - Y₂‖ ≤ 0 ∧
    ‖(coupledOdeSplineStep u4 t t (fun h U ↦ rk4Step (fun _ ↦ F) h 0 U) (1 / 2))^[2] Y₀ - Y₂‖ ≤
      0 := by
  intro t F Y₀ Y₂ u1 u2 u4 A1
  let w : ℝ → ℝ → ℝ := fun x y ↦ x + y ^ 2
  let γ : ℕ → ℝ → Fin 5 → ℝ := fun m τ j ↦ ((m : ℝ) * (1 / 2) + τ) + (t j) ^ 2
  have ht : StrictMono t := fun i j hij ↦ by
    dsimp only [t]
    have hij' : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp hij)
    linarith
  have ht0 : t 0 = 0 := by simp [t]
  have ht4 : t (Fin.last 4) = 1 / 2 := by norm_num [t, Fin.last]
  have hstep_gen : ∀ (p : ℕ) (hp : 1 ≤ p) (hps : p ≤ 4) (q : Fin (4 + p + 1)),
      clampedAvgKnots p t ⟨q.1 + 1, by omega⟩ - clampedAvgKnots p t ⟨q.1, by omega⟩ ≤ 1 / 2 := by
    intro p hp hps q
    have hcl := isClampedFinKnot_clampedAvgKnots hp hps ht
    have hlo : t 0 ≤ clampedAvgKnots p t ⟨q.1, by omega⟩ := by
      rw [← hcl.2.1 ⟨0, by omega⟩ (Nat.zero_le p)]
      exact hcl.1 (Fin.le_def.mpr (Nat.zero_le _))
    have hhi : clampedAvgKnots p t ⟨q.1 + 1, by omega⟩ ≤ t (Fin.last 4) := by
      rw [← hcl.2.2.2.2 (Fin.last (4 + p + 1)) (by simp only [Fin.val_last]; omega)]
      exact hcl.1 (Fin.le_def.mpr (by simp only [Fin.val_last]; omega))
    rw [ht0] at hlo; rw [ht4] at hhi
    linarith
  have hstab_shift : ∀ (p : ℕ) (hp : 1 ≤ p) (hps : p ≤ 4)
      (odeStep : ℝ → (Fin 5 → ℝ) → (Fin 5 → ℝ))
      (hode : ∀ U : Fin 5 → ℝ, odeStep (1 / 2) U = U + (1 / 2 : ℝ) • (fun _ : Fin 5 ↦ (1 : ℝ)))
      (U V : Fin 5 → ℝ),
      ‖coupledOdeSplineStep (clampedAvgKnots p t) t t odeStep (1 / 2) U -
        coupledOdeSplineStep (clampedAvgKnots p t) t t odeStep (1 / 2) V‖ ≤
        (1 + (1 / 2 : ℝ) * 0) * ‖U - V‖ := by
    intro p hp hps odeStep hode U V
    have hstep_eq : ∀ W : Fin 5 → ℝ,
        coupledOdeSplineStep (clampedAvgKnots p t) t t odeStep (1 / 2) W =
          W + (1 / 2 : ℝ) • (fun _ : Fin 5 ↦ (1 : ℝ)) := fun W ↦ funext fun j ↦ by
      rw [coupledOdeSplineStep_apply, collocationSplineVec_at_node hp hps ht, hode]
    rw [hstep_eq U, hstep_eq V, add_sub_add_right_eq_sub, mul_zero, add_zero, one_mul]
  have hfe : ∀ U : Fin 5 → ℝ, forwardEulerStep F (1 / 2) U =
      U + (1 / 2 : ℝ) • (fun _ : Fin 5 ↦ (1 : ℝ)) := fun U ↦ by
    rw [forwardEulerStep_apply]
  have hme : ∀ U : Fin 5 → ℝ, modifiedEulerStep F (1 / 2) U =
      U + (1 / 2 : ℝ) • (fun _ : Fin 5 ↦ (1 : ℝ)) := fun U ↦ by
    rw [modifiedEulerStep_apply]
  have hrk : ∀ U : Fin 5 → ℝ, rk4Step (fun _ ↦ F) (1 / 2) 0 U =
      U + (1 / 2 : ℝ) • (fun _ : Fin 5 ↦ (1 : ℝ)) := fun U ↦ by
    simpa [F] using rk4Step_const (fun _ : Fin 5 ↦ (1 : ℝ)) (1 / 2) 0 U
  have hderiv_w1 : ∀ c : ℝ, deriv (w c) = fun y ↦ 2 * y := fun c ↦ funext fun y ↦
    (((hasDerivAt_pow 2 y).const_add c).congr_deriv (by ring)).deriv
  have hderiv_w2 : ∀ c : ℝ, iteratedDeriv 2 (w c) = fun _ ↦ 2 := fun c ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_w1]
    exact funext fun y ↦ (((hasDerivAt_id y).const_mul (2 : ℝ)).congr_deriv (by ring)).deriv
  have hderiv_w3 : ∀ c : ℝ, iteratedDeriv 3 (w c) = fun _ ↦ 0 := fun c ↦ by
    rw [iteratedDeriv_succ, hderiv_w2]; exact funext fun y ↦ deriv_const y (2 : ℝ)
  have hderiv_w5 : ∀ c : ℝ, iteratedDeriv 5 (w c) = fun _ ↦ 0 := fun c ↦ by
    have h4 : iteratedDeriv 4 (w c) = fun _ ↦ 0 := by
      rw [iteratedDeriv_succ, hderiv_w3]; exact funext fun y ↦ deriv_const y (0 : ℝ)
    rw [iteratedDeriv_succ, h4]; exact funext fun y ↦ deriv_const y (0 : ℝ)
  have hγ_deriv : ∀ m : ℕ, ∀ τ : ℝ, HasDerivAt (γ m) (fun _ : Fin 5 ↦ (1 : ℝ)) τ := fun m τ ↦ by
    rw [hasDerivAt_iff_hasFDerivAt]
    have hpi : HasFDerivAt (γ m) (ContinuousLinearMap.pi fun _ : Fin 5 ↦
        ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) τ :=
      hasFDerivAt_pi.mpr fun j ↦
        (((hasDerivAt_id τ).const_add ((m : ℝ) * (1 / 2))).add_const ((t j) ^ 2)).hasFDerivAt
    convert hpi using 1
    ext r
    simp
  have hγ_d2 : ∀ m : ℕ, ∀ τ ∈ Set.Icc (0 : ℝ) (1 / 2),
      iteratedDerivWithin 2 (γ m) (Set.Icc 0 (1 / 2)) τ = 0 := fun m τ hτ ↦ by
    have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) := uniqueDiffOn_Icc (by norm_num)
    have h1 : Set.EqOn (derivWithin (γ m) (Set.Icc 0 (1 / 2)))
        (fun _ : ℝ ↦ (fun _ : Fin 5 ↦ (1 : ℝ))) (Set.Icc 0 (1 / 2)) := fun x hx ↦
      (hγ_deriv m x).hasDerivWithinAt.derivWithin (hu x hx)
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr h1 (h1 hτ)]
    exact (hasDerivWithinAt_const τ _ _).derivWithin (hu τ hτ)
  have hγ_d3 : ∀ m : ℕ, ∀ τ ∈ Set.Icc (0 : ℝ) (1 / 2),
      iteratedDerivWithin 3 (γ m) (Set.Icc 0 (1 / 2)) τ = 0 := fun m τ hτ ↦ by
    have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) := uniqueDiffOn_Icc (by norm_num)
    rw [iteratedDerivWithin_succ, derivWithin_congr (hγ_d2 m) (hγ_d2 m τ hτ)]
    exact (hasDerivWithinAt_const τ _ _).derivWithin (hu τ hτ)
  have htbl := coupled_convergence_rates_table (s := 4) (n := 2) (t := t) (yGrid := t) (F := F)
    (w := w) (γ := γ) (L := 0) (hx := 1 / 2) (hy := 1 / 2) (cmin := 1) (Λ := 0) (M₂ := 0)
    (M₃ := 0) (C_rk4 := 0) (G₂ := 2) (G₃ := 0) (G₅ := 0) Y₀ le_rfl ht (by norm_num)
    (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl
    (by norm_num) le_rfl le_rfl (fun U V ↦ by simp [F])
    (hstep_gen 1 le_rfl (by omega)) (hstep_gen 2 (by omega) (by omega))
    (hstep_gen 4 (by omega) le_rfl)
    (fun j ↦ ⟨ht.monotone (Fin.zero_le j), ht.monotone (Fin.le_last j)⟩)
    (fun m _ ↦ contDiff_const.add (contDiff_id.pow 2))
    (fun m _ y _ ↦ by rw [hderiv_w2]; norm_num)
    (fun m _ y _ ↦ by rw [hderiv_w3]; norm_num)
    (fun m _ y _ ↦ by rw [hderiv_w5]; norm_num)
    (hstab_shift 1 le_rfl (by omega) (forwardEulerStep F) hfe)
    (hstab_shift 1 le_rfl (by omega) (modifiedEulerStep F) hme)
    (hstab_shift 2 (by omega) (by omega) (modifiedEulerStep F) hme)
    (hstab_shift 4 (by omega) le_rfl (modifiedEulerStep F) hme)
    (hstab_shift 4 (by omega) le_rfl (fun h U ↦ rk4Step (fun _ ↦ F) h 0 U) hrk)
    (fun m _ ↦ funext fun j ↦ by simp [γ, w])
    (fun m _ ↦ funext fun i ↦ by dsimp only [γ, w]; ring)
    (fun m _ ↦ (contDiff_pi.mpr fun j ↦
      (contDiff_const.add contDiff_id).add contDiff_const).contDiffOn)
    (fun m _ τ _ ↦ (hγ_deriv m τ).hasDerivWithinAt)
    (fun m _ τ hτ ↦ by rw [hγ_d2 m τ hτ, norm_zero])
    (fun m _ τ hτ ↦ by rw [hγ_d3 m τ hτ, norm_zero])
    (fun m _ ↦ by
      rw [hrk]
      have heq : (fun j ↦ w (m * (1 / 2)) (t j)) + (1 / 2 : ℝ) • (fun _ : Fin 5 ↦ (1 : ℝ)) =
          fun i ↦ w (((m : ℝ) + 1) * (1 / 2)) (t i) := funext fun i ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w]; ring
      rw [heq, sub_self, norm_zero]; norm_num)
  have hY0 : Y₀ - (fun j ↦ w 0 (t j)) = 0 := funext fun j ↦ by simp [Y₀, w]
  have hY2 : (fun j ↦ w 1 (t j)) = Y₂ := funext fun j ↦ by simp only [w, Y₂]; norm_num
  simpa only [hY0, norm_zero, mul_zero, zero_mul, zero_div, add_zero, zero_add, div_one,
    gronwallEnvelope_zero_left, Nat.cast_ofNat, Real.exp_zero, one_mul,
    show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, mul_one, hY2] using htbl

end Papers.arxiv_2104_11659

end
