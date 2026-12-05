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
# Linear-Spline Order Reduction for Modified Euler on Hyperbolic Monge–Ampère

Formalizes the exact first-order reduction witness for Modified Euler paired with order-$2$
(degree-$1$) clamped B-spline collocation (`ms.tex:2123`, Section 5.1.2) on the smooth hyperbolic
Monge–Ampère saddle solution $u_{\mathrm{ex}}(x, y) = y^2 - x^2$, $f_{\mathrm{ex}} \equiv 2$.

## Main declarations

- `Papers.arxiv_2104_11659.collocationSplineVec_deg1_two_nodes`: explicit linear interpolation
  formula for degree-$1$ (order-$2$) clamped B-spline collocation on two strictly ordered nodes
  with `clampedAvgKnots 1`.
- `Papers.arxiv_2104_11659.hmaSaddleOrder2Step`: one coupled HMA Modified Euler + order-$2$
  clamped B-spline collocation step on $u_{\mathrm{ex}}(x, y) = y^2 - x^2$, $f_{\mathrm{ex}}
  \equiv 2$.
- `Papers.arxiv_2104_11659.modifiedEuler_order2_spline_order_reduction`: proves that on
  $u_{\mathrm{ex}}(x, y) = y^2 - x^2$, $f_{\mathrm{ex}} \equiv 2$ ($a \equiv 1$, $b \equiv -1$,
  $h_x = \gamma h_y$), `hmaModifiedEulerStepAlpha` (equivalently `modifiedEulerStep`) integrates
  the $\alpha$-ODE with zero local truncation error, while degree-$1$ clamped B-spline
  re-interpolation introduces an exact single-step defect $\gamma (1 - \gamma) h_y^2$ accumulating
  over $n$ steps ($n \gamma h_y = 1$) to $(1 - \gamma) h_y$.

## Source correspondence

`ms.tex` (`arXiv:2104.11659v1`):
- Section 5.1.2 (`ms.tex:2119–2133`): `collocationSplineVec_deg1_two_nodes`,
  `hmaSaddleOrder2Step`, `modifiedEuler_order2_spline_order_reduction`.
-/

public section

namespace Papers.arxiv_2104_11659

/-- Explicit linear interpolation formula for degree-$1$ (order-$2$) clamped B-spline collocation
on two strictly ordered nodes `![a, b]` with `clampedAvgKnots 1`. -/
lemma collocationSplineVec_deg1_two_nodes {a b y : ℝ} (hab : a < b)
    (hy : y ∈ Set.Icc a b) (vals : Fin 2 → ℝ) :
    collocationSplineVec (clampedAvgKnots 1 ![a, b]) ![a, b] vals y =
      vals 0 * ((b - y) / (b - a)) + vals 1 * ((y - a) / (b - a)) := by
  let t : Fin 2 → ℝ := ![a, b]
  let u : Fin (1 + 1 + 2) → ℝ := clampedAvgKnots 1 t
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have ht : StrictMono t := fun i j hij ↦ by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact False.elim (lt_irrefl _ hij)
    | ⟨0, _⟩, ⟨1, _⟩ => exact hab
    | ⟨1, _⟩, ⟨0, _⟩ => exact False.elim (by exact Nat.not_lt_zero _ hij)
    | ⟨1, _⟩, ⟨1, _⟩ => exact False.elim (lt_irrefl _ hij)
  have hu : BSpline.IsClampedFinKnot (p := 1) (m := 1) u a b :=
    isClampedFinKnot_clampedAvgKnots (p := 1) (s := 1) le_rfl le_rfl ht
  let g : ℝ → ℝ := fun z ↦ vals 0 * ((b - z) / (b - a)) + vals 1 * ((z - a) / (b - a))
  have hga : g a = vals 0 := by
    change vals 0 * ((b - a) / (b - a)) + vals 1 * ((a - a) / (b - a)) = vals 0
    rw [div_self hba_ne, sub_self, zero_div, mul_one, mul_zero, add_zero]
  have hgb : g b = vals 1 := by
    change vals 0 * ((b - b) / (b - a)) + vals 1 * ((b - a) / (b - a)) = vals 1
    rw [sub_self, zero_div, mul_zero, zero_add, div_self hba_ne, mul_one]
  have hvals : vals = fun j ↦ g (t j) := funext fun j ↦ by
    match j with
    | ⟨0, _⟩ => exact hga.symm
    | ⟨1, _⟩ => exact hgb.symm
  obtain ⟨_, _, hmem, hinterp⟩ := existsUnique_collocationSpline (p := 1) (s := 1) le_rfl hu
    (hasInteriorMultLe_clampedAvgKnots (p := 1) le_rfl ht) ht rfl rfl
    (clampedAvgKnots_schoenbergWhitney (p := 1) le_rfl ht) g
  rw [BSpline.mem_finClampedSplineSpace_iff] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hc0 : c 0 = vals 0 := by
    have h0 := congr_fun hc a
    have hi0 : collocationSpline u t g a = g a := hinterp 0
    rw [hi0, hga, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, BSpline.finClampedBasis_left hu 0, BSpline.finClampedBasis_left hu 1] at h0
    have h00 : (if (0 : Fin 2) = 0 then (1 : ℝ) else 0) = 1 := by simp
    have h10 : (if (1 : Fin 2) = 0 then (1 : ℝ) else 0) = 0 := by simp
    rw [h00, h10, mul_one, mul_zero, add_zero] at h0
    exact h0.symm
  have hc1 : c 1 = vals 1 := by
    have h1 := congr_fun hc b
    have hi1 : collocationSpline u t g b = g b := hinterp 1
    rw [hi1, hgb, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, BSpline.finClampedBasis_right hu 0, BSpline.finClampedBasis_right hu 1] at h1
    have h01 : (if (0 : Fin 2) = Fin.last 1 then (1 : ℝ) else 0) = 0 := by simp [Fin.last]
    have h11 : (if (1 : Fin 2) = Fin.last 1 then (1 : ℝ) else 0) = 1 := by simp [Fin.last]
    rw [h01, h11, mul_zero, mul_one, zero_add] at h1
    exact h1.symm
  have hb0 : BSpline.finClampedBasis u 0 y = (b - y) / (b - a) := by
    rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
    · rw [BSpline.finClampedBasis_right hu 0]
      have h01 : (if (0 : Fin 2) = Fin.last 1 then (1 : ℝ) else 0) = 0 := by simp [Fin.last]
      rw [h01, sub_self, zero_div]
    · rw [BSpline.finClampedBasis_eq_basis_of_lt hu 0 hy_lt]
      have hu0 : u 0 = a := hu.left_eq (by decide)
      have hu1 : u 1 = a := hu.left_eq (by decide)
      have hu2 : u 2 = b := hu.right_eq (by decide)
      rw [BSpline.basis_succ_apply, BSpline.basis_zero_apply, BSpline.basis_zero_apply]
      change (if u 1 = u 0 then 0 else
          (y - u 0) / (u 1 - u 0) * if u 0 ≤ y ∧ y < u 1 then 1 else 0) +
        (if u 2 = u 1 then 0 else
          (u 2 - y) / (u 2 - u 1) * if u 1 ≤ y ∧ y < u 2 then 1 else 0) = (b - y) / (b - a)
      rw [hu0, hu1, hu2]
      simp only [↓reduceIte, hab.ne', hy.1, hy_lt, and_self, zero_add, mul_one]
  have hb1 : BSpline.finClampedBasis u 1 y = (y - a) / (b - a) := by
    have hpart := BSpline.sum_finClampedBasis_eq_one hu hy
    rw [Fin.sum_univ_two, hb0] at hpart
    have h1 : BSpline.finClampedBasis u 1 y = 1 - (b - y) / (b - a) := eq_sub_of_add_eq' hpart
    rw [h1, one_sub_div hba_ne]
    congr 1
    ring
  change collocationSplineVec u t vals y = _
  conv_lhs => rw [hvals]
  rw [collocationSplineVec_comp, congr_fun hc y, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, hc0, hc1, hb0, hb1]

private lemma isHyperbolicMASol_saddle :
    IsHyperbolicMASol (fun _ ↦ 2) Set.univ (fun z ↦ z.2 ^ 2 - z.1 ^ 2) := by
  let u : ℝ × ℝ → ℝ := fun z ↦ z.2 ^ 2 - z.1 ^ 2
  have hpX : partialX u = fun z ↦ -2 * z.1 := funext fun ⟨x, y⟩ ↦ by
    rw [partialX_apply]
    exact (((hasDerivAt_pow 2 x).const_sub (y ^ 2)).congr_deriv (by ring)).deriv
  have hpY : partialY u = fun z ↦ 2 * z.2 := funext fun ⟨x, y⟩ ↦ by
    rw [partialY_apply]
    exact (((hasDerivAt_pow 2 y).sub_const (x ^ 2)).congr_deriv (by ring)).deriv
  have hpXX : ∀ z, partialXX u z = -2 := fun ⟨x, y⟩ ↦ by
    rw [partialXX_apply, hpX, partialX_apply]
    exact (((hasDerivAt_id x).const_mul (-2)).congr_deriv (by ring)).deriv
  have hpXY : ∀ z, partialXY u z = 0 := fun ⟨x, y⟩ ↦ by
    rw [partialXY_apply, hpX, partialY_apply]; exact (hasDerivAt_const y (-2 * x)).deriv
  have hpYY : ∀ z, partialYY u z = 2 := fun ⟨x, y⟩ ↦ by
    rw [partialYY_apply, hpY, partialY_apply]
    exact (((hasDerivAt_id y).const_mul 2).congr_deriv (by ring)).deriv
  rw [isHyperbolicMASol_iff]
  intro z _
  rw [mongeAmpereDet_apply, hpXX, hpXY, hpYY]
  ring

private lemma hmaModifiedEulerStepAlpha_saddle (hx x y uVal : ℝ) :
    hmaModifiedEulerStepAlpha (fun _ ↦ 2) hx ![x, y, uVal, -2 * x, 2 * y, -1] 1 1 1 = y + hx ∧
      hmaModifiedEulerStepAlpha (fun _ ↦ 2) hx ![x, y, uVal, -2 * x, 2 * y, -1] 1 1 2 =
        uVal + hx * (2 * y - 2 * x) := by
  let v : CharState := ![x, y, uVal, -2 * x, 2 * y, -1]
  have hv'_eq : hmaModifiedEulerStepAlpha (fun _ ↦ 2) hx v 1 1 =
      modifiedEulerStep (fun w ↦ hmaRhsAlpha (fun _ ↦ 2) w 1) hx v :=
    hmaModifiedEulerAlpha_eq_modifiedEulerStep (fun _ ↦ 2) (fun _ ↦ 1) hx v
  change hmaModifiedEulerStepAlpha (fun _ ↦ 2) hx v 1 1 1 = _ ∧
    hmaModifiedEulerStepAlpha (fun _ ↦ 2) hx v 1 1 2 = _
  rw [hv'_eq, modifiedEulerStep_apply]
  have h1 : (v + hx • hmaRhsAlpha (fun _ ↦ 2) (v + (hx / 2) • hmaRhsAlpha (fun _ ↦ 2) v 1) 1) 1 =
      y + hx := by
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hmaRhsAlpha_apply]
    change y + hx * 1 = y + hx
    rw [mul_one]
  have h2 : (v + hx • hmaRhsAlpha (fun _ ↦ 2) (v + (hx / 2) • hmaRhsAlpha (fun _ ↦ 2) v 1) 1) 2 =
      uVal + hx * (2 * y - 2 * x) := by
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hmaRhsAlpha_apply]
    change uVal + hx *
      ((v + (hx / 2) • hmaRhsAlpha (fun _ ↦ 2) v 1) 3 +
        1 * (v + (hx / 2) • hmaRhsAlpha (fun _ ↦ 2) v 1) 4) = uVal + hx * (2 * y - 2 * x)
    rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      hmaRhsAlpha_apply]
    change uVal + hx * ((-2 * x + hx / 2 * (-1 * 2)) + 1 * (2 * y + hx / 2 * 2)) =
      uVal + hx * (2 * y - 2 * x)
    ring
  exact ⟨h1, h2⟩

/-- One coupled HMA Modified Euler + order-$2$ (degree-$1$) clamped B-spline collocation step on
the exact saddle solution $u_{\mathrm{ex}}(x, y) = y^2 - x^2$, $f_{\mathrm{ex}} \equiv 2$
($a \equiv 1$, $b \equiv -1$) with adaptive step size
$h_x = \mathrm{adaptiveStepX}(\gamma, h_y, 1, -1)$: advances the two adjacent $\alpha$-states at
$y_0 - h_y$ and $y_0$ via `hmaModifiedEulerStepAlpha` and re-interpolates onto $y_0$ via
`collocationSplineVec (clampedAvgKnots 1 ·)`. -/
noncomputable def hmaSaddleOrder2Step (γ hy y₀ : ℝ) (state : ℝ × ℝ) : ℝ × ℝ :=
  let hx := adaptiveStepX (N := 1) γ hy (fun _ ↦ 1) (fun _ ↦ -1)
  let x := state.1
  let uVal := state.2
  let e := uVal - (y₀ ^ 2 - x ^ 2)
  let v0 : CharState := ![x, y₀ - hy, (y₀ - hy) ^ 2 - x ^ 2 + e, -2 * x, 2 * (y₀ - hy), -1]
  let v1 : CharState := ![x, y₀, uVal, -2 * x, 2 * y₀, -1]
  let v0' := hmaModifiedEulerStepAlpha (fun _ ↦ 2) hx v0 1 1
  let v1' := hmaModifiedEulerStepAlpha (fun _ ↦ 2) hx v1 1 1
  let tArr : Fin 2 → ℝ := ![v0' 1, v1' 1]
  let uArr : Fin 2 → ℝ := ![v0' 2, v1' 2]
  (x + hx, collocationSplineVec (clampedAvgKnots 1 tArr) tArr uArr y₀)

private lemma adaptiveStepX_saddle (γ hy : ℝ) :
    adaptiveStepX (N := 1) γ hy (fun _ ↦ 1) (fun _ ↦ -1) = γ * hy := by
  rw [adaptiveStepX_eq_of_ne_zero γ hy (fun _ ↦ one_ne_zero) (fun _ ↦ neg_ne_zero.mpr one_ne_zero)]
  have h1 : (min (1 : ℝ) (min |1 / (1 : ℝ)| |1 / (-1 : ℝ)|)) = 1 := by
    rw [div_one, abs_one, div_neg, div_one, abs_neg, abs_one, min_self, min_self]
  have hinf : (Finset.univ.inf' Finset.univ_nonempty
      fun _ : Fin 2 ↦ min (1 : ℝ) (min |1 / (1 : ℝ)| |1 / (-1 : ℝ)|)) = 1 := by
    simp only [h1]
    exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2)))
      ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun _ _ ↦ le_rfl)
  rw [hinf, mul_one]

private lemma hmaSaddleOrder2Step_eq {γ hy y₀ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hhy : 0 < hy) (x uVal : ℝ) :
    hmaSaddleOrder2Step γ hy y₀ (x, uVal) =
      (x + γ * hy, uVal - 2 * x * (γ * hy) - (γ * hy) ^ 2 + γ * (1 - γ) * hy ^ 2) := by
  unfold hmaSaddleOrder2Step
  dsimp only
  rw [adaptiveStepX_saddle]
  set hx := γ * hy
  set e := uVal - (y₀ ^ 2 - x ^ 2)
  have h0 := hmaModifiedEulerStepAlpha_saddle hx x (y₀ - hy) ((y₀ - hy) ^ 2 - x ^ 2 + e)
  have h1 := hmaModifiedEulerStepAlpha_saddle hx x y₀ uVal
  have hhx_pos : 0 < hx := mul_pos hγ0 hhy
  have hhx_le : hx ≤ hy := mul_le_of_le_one_left hhy.le hγ1.le
  have hlt : y₀ - hy + hx < y₀ + hx := by linarith
  have hmem : y₀ ∈ Set.Icc (y₀ - hy + hx) (y₀ + hx) := ⟨by linarith, by linarith⟩
  have hlin := collocationSplineVec_deg1_two_nodes (a := y₀ - hy + hx) (b := y₀ + hx) (y := y₀)
    hlt hmem
    ![(y₀ - hy) ^ 2 - x ^ 2 + e + hx * (2 * (y₀ - hy) - 2 * x), uVal + hx * (2 * y₀ - 2 * x)]
  apply Prod.ext
  · rfl
  · dsimp only
    rw [h0.1, h1.1, h0.2, h1.2, hlin]
    change ((y₀ - hy) ^ 2 - x ^ 2 + e + hx * (2 * (y₀ - hy) - 2 * x)) *
        ((y₀ + hx - y₀) / (y₀ + hx - (y₀ - hy + hx))) +
      (uVal + hx * (2 * y₀ - 2 * x)) *
        ((y₀ - (y₀ - hy + hx)) / (y₀ + hx - (y₀ - hy + hx))) = _
    have hden : (y₀ + hx) - (y₀ - hy + hx) = hy := by ring
    have hnum1 : (y₀ + hx) - y₀ = γ * hy := by dsimp only [hx]; ring
    have hnum2 : y₀ - (y₀ - hy + hx) = (1 - γ) * hy := by dsimp only [hx]; ring
    rw [hden, hnum1, hnum2, mul_div_cancel_right₀ γ hhy.ne',
      mul_div_cancel_right₀ (1 - γ) hhy.ne']
    dsimp only [hx, e]
    ring

/-- **Genuine HMA Modified Euler + order-2 clamped B-spline order-reduction theorem**
(`ms.tex:2123`): on the exact hyperbolic Monge–Ampère saddle solution $u_{\mathrm{ex}}(x, y) =
y^2 - x^2$, $f_{\mathrm{ex}} \equiv 2$ ($a \equiv 1$, $b \equiv -1$, $h_x = \gamma h_y$),
`hmaModifiedEulerStepAlpha` (equivalently `modifiedEulerStep`) integrates the $\alpha$-ODE with
**zero** local truncation error, yet degree-$1$ (order-$2$) clamped B-spline collocation in
`hmaSaddleOrder2Step` introduces an exact single-step defect $\gamma (1 - \gamma) h_y^2$
accumulating over $n$ steps ($n \gamma h_y = 1$) to $(1 - \gamma) h_y$. -/
theorem modifiedEuler_order2_spline_order_reduction {γ hy y₀ : ℝ} {n : ℕ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hhy : 0 < hy) (hn : (n : ℝ) * (γ * hy) = 1) :
    let hx := adaptiveStepX (N := 1) γ hy (fun _ ↦ 1) (fun _ ↦ -1)
    let step := hmaSaddleOrder2Step γ hy y₀
    IsHyperbolicMASol (fun _ ↦ 2) Set.univ (fun z ↦ z.2 ^ 2 - z.1 ^ 2) ∧
      hx = γ * hy ∧
      (hmaModifiedEulerStepAlpha (fun _ ↦ 2) hx ![0, y₀, y₀ ^ 2, 0, 2 * y₀, -1] 1 1) 2 =
        (y₀ + hx) ^ 2 - hx ^ 2 ∧
      (modifiedEulerStep (fun w ↦ hmaRhsAlpha (fun _ ↦ 2) w 1) hx
        ![0, y₀, y₀ ^ 2, 0, 2 * y₀, -1]) 2 = (y₀ + hx) ^ 2 - hx ^ 2 ∧
      (step (0, y₀ ^ 2)).2 - (y₀ ^ 2 - hx ^ 2) = γ * (1 - γ) * hy ^ 2 ∧
      (step^[n] (0, y₀ ^ 2)).1 = 1 ∧
      (step^[n] (0, y₀ ^ 2)).2 - (y₀ ^ 2 - 1 ^ 2) = (1 - γ) * hy := by
  intro hx step
  have hhx : hx = γ * hy := adaptiveStepX_saddle γ hy
  have hode_exact : (hmaModifiedEulerStepAlpha (fun _ ↦ 2) hx
      ![0, y₀, y₀ ^ 2, 0, 2 * y₀, -1] 1 1) 2 = (y₀ + hx) ^ 2 - hx ^ 2 := by
    have h := (hmaModifiedEulerStepAlpha_saddle hx 0 y₀ (y₀ ^ 2)).2
    have h0 : (-2 : ℝ) * 0 = 0 := by ring
    rw [h0] at h
    rw [h]
    ring
  have hode_me : (modifiedEulerStep (fun w ↦ hmaRhsAlpha (fun _ ↦ 2) w 1) hx
      ![0, y₀, y₀ ^ 2, 0, 2 * y₀, -1]) 2 = (y₀ + hx) ^ 2 - hx ^ 2 := by
    rw [← hmaModifiedEulerAlpha_eq_modifiedEulerStep (fun _ ↦ 2) (fun _ ↦ 1) hx]
    exact hode_exact
  have hiter : ∀ k : ℕ, step^[k] (0, y₀ ^ 2) =
      ((k : ℝ) * (γ * hy), y₀ ^ 2 - ((k : ℝ) * (γ * hy)) ^ 2 +
        (k : ℝ) * (γ * (1 - γ) * hy ^ 2)) := fun k ↦ by
    induction k with
    | zero =>
      refine Prod.ext ?_ ?_
      · change (0 : ℝ) = ((0 : ℕ) : ℝ) * (γ * hy); simp only [Nat.cast_zero, zero_mul]
      · change y₀ ^ 2 = y₀ ^ 2 - (((0 : ℕ) : ℝ) * (γ * hy)) ^ 2 +
          ((0 : ℕ) : ℝ) * (γ * (1 - γ) * hy ^ 2)
        rw [Nat.cast_zero]; ring
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      dsimp only [step]
      rw [hmaSaddleOrder2Step_eq hγ0 hγ1 hhy]
      exact Prod.ext (by push_cast; ring) (by push_cast; ring)
  refine ⟨isHyperbolicMASol_saddle, hhx, hode_exact, hode_me, ?_, ?_, ?_⟩
  · dsimp only [step]
    rw [hmaSaddleOrder2Step_eq hγ0 hγ1 hhy, hhx]
    dsimp only
    ring
  · rw [hiter n]
    exact hn
  · rw [hiter n]
    dsimp only
    rw [hn]
    calc
      y₀ ^ 2 - 1 ^ 2 + (n : ℝ) * (γ * (1 - γ) * hy ^ 2) - (y₀ ^ 2 - 1 ^ 2)
          = ((n : ℝ) * (γ * hy)) * (1 - γ) * hy := by ring
      _ = (1 - γ) * hy := by rw [hn]; ring

end Papers.arxiv_2104_11659

end
