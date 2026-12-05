module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Yu. Mehdiyeva, Y. T. Mehraliyev, E. I.
   Azizbayov, "Nonlinear inverse problem for identifying a coefficient of the lowest term in
   hyperbolic equation with nonlocal conditions", arXiv:2110.15578,
   https://arxiv.org/abs/2110.15578. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15578.Defs

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Zero-Mode Green's Function Theory and Equivalence Theorem for `arXiv:2110.15578`

This module establishes parametric Leibniz differentiation under spatial integrals on
$D_T = [0, 1] \times [0, T]$, the forward solvability, integral representation, kernel $L^\infty$
and $L^1$ estimates, and homogeneous uniqueness theory for the zero-mode nonlocal boundary value
problem on $[0, T]$, and the equivalence between the original nonlocal inverse boundary value
problem `(1)–(5)` and the auxiliary inverse boundary value problem `(1)–(3), (6), (7)` for
Mehdiyeva, Mehraliyev, and Azizbayov (`arXiv:2110.15578v1`), verified under standard Lean axioms.

## Source correspondence

- Spatial Leibniz differentiation for `IsClassicalSpaceTimeC2`: supports Theorem 1 (`lines
  146–164`) and modal ODE reduction `(13)–(16)` (`lines 283–303`).
- Zero-mode Green's function `greenZero` (`lines 355–360`), representation `(17)` (`lines
  305–307`), kernel bounds (`lines 161, 487–491`), and homogeneous nonlocal ODE uniqueness:
  `greenZero_bvp_forward`, `eq_greenZero_bvp_sol_of_nonlocal_ode`, `integral_abs_greenZero_le`,
  `eq_zero_of_nonlocal_ode`.
- Theorem 1 (``, `lines 146–164`): `auxiliarySolution_of_classicalSolution`,
  `classicalSolution_of_auxiliarySolution`, and `theorem1_equivalence`.
-/

public section

namespace Papers.arxiv_2110_15578

open MeasureTheory Set Filter Topology

/-! ### 1. Calculus and Interval-Integral Infrastructure on Compact Intervals -/

private lemma contDiffOn_two_and_derivs_of_hasDerivWithinAt {a b : ℝ} (hab : a < b)
    {y y₁ y₂ : ℝ → ℝ}
    (hy₁ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt y (y₁ t) (Set.Icc a b) t)
    (hy₂ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt y₁ (y₂ t) (Set.Icc a b) t)
    (hy₂_cont : ContinuousOn y₂ (Set.Icc a b)) :
    ContDiffOn ℝ 2 y (Set.Icc a b) ∧
      (∀ t ∈ Set.Icc a b, derivWithin y (Set.Icc a b) t = y₁ t) ∧
      (∀ t ∈ Set.Icc a b, iteratedDerivWithin 2 y (Set.Icc a b) t = y₂ t) := by
  have hs : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have hy_diff : DifferentiableOn ℝ y (Set.Icc a b) :=
    fun t ht ↦ (hy₁ t ht).differentiableWithinAt
  have hy₁_diff : DifferentiableOn ℝ y₁ (Set.Icc a b) :=
    fun t ht ↦ (hy₂ t ht).differentiableWithinAt
  have hd1 : ∀ t ∈ Set.Icc a b, derivWithin y (Set.Icc a b) t = y₁ t :=
    fun t ht ↦ (hy₁ t ht).derivWithin (hs t ht)
  have hd2 : ∀ t ∈ Set.Icc a b, iteratedDerivWithin 2 y (Set.Icc a b) t = y₂ t := by
    intro t ht
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
      derivWithin_congr hd1 (hd1 t ht)]
    exact (hy₂ t ht).derivWithin (hs t ht)
  refine ⟨(contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hs).mpr ⟨fun m hm ↦ ?_,
    fun m hm ↦ ?_⟩, hd1, hd2⟩
  · match m with
    | 0 => simpa only [iteratedDerivWithin_zero] using hy_diff.continuousOn
    | 1 =>
      exact hy₁_diff.continuousOn.congr fun t ht ↦ by
        rw [iteratedDerivWithin_one]; exact hd1 t ht
    | 2 => exact hy₂_cont.congr fun t ht ↦ hd2 t ht
  · match m with
    | 0 => simpa only [iteratedDerivWithin_zero] using hy_diff
    | 1 =>
      exact hy₁_diff.congr fun t ht ↦ by
        rw [iteratedDerivWithin_one]; exact hd1 t ht

private lemma integral_iteratedDerivWithin_two_unit {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Icc 0 1)) :
    ∫ x in (0 : ℝ)..1, iteratedDerivWithin 2 g (Set.Icc 0 1) x =
      derivWithin g (Set.Icc 0 1) 1 - derivWithin g (Set.Icc 0 1) 0 := by
  have hs : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hg1_cont : ContinuousOn (derivWithin g (Set.Icc 0 1)) (Set.Icc 0 1) := by
    simpa only [iteratedDerivWithin_one] using
      hg.continuousOn_iteratedDerivWithin (by norm_num : ((1 : ℕ) : WithTop ℕ∞) ≤ 2) hs
  have hg2_cont : ContinuousOn (iteratedDerivWithin 2 g (Set.Icc 0 1)) (Set.Icc 0 1) :=
    hg.continuousOn_iteratedDerivWithin le_rfl hs
  have hg1_diff : DifferentiableOn ℝ (derivWithin g (Set.Icc 0 1)) (Set.Icc 0 1) := by
    simpa only [iteratedDerivWithin_one] using
      hg.differentiableOn_iteratedDerivWithin (by norm_num : ((1 : ℕ) : WithTop ℕ∞) < 2) hs
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hg1_cont (fun x hx ↦ ?_)
    (hg2_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  exact (hg1_diff x ⟨hx.1.le, hx.2.le⟩).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)

private lemma hasDerivWithinAt_integral_Icc {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun t ↦ ∫ τ in (0 : ℝ)..t, g τ) (g t₀) (Set.Icc 0 T) t₀ := by
  simpa using intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
    (F := fun τ _ ↦ g τ) (Ft := fun _ _ ↦ 0)
    (hg.comp continuousOn_fst fun _ hp ↦ hp.1) continuousOn_const
    (fun τ _ t _ ↦ hasDerivWithinAt_const t (Set.Icc 0 T) (g τ))
    ⟨le_rfl, hT⟩ ht₀ self_mem_nhdsWithin (hasDerivWithinAt_id t₀ (Set.Icc 0 T))

private lemma eq_const_of_hasDerivWithinAt_zero_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hd : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f 0 (Set.Icc a b) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc a b) (ht₂ : t₂ ∈ Set.Icc a b) : f t₁ = f t₂ := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := (0 : ℝ)) hd
    (fun _ _ ↦ by rw [norm_zero]) (convex_Icc a b) ht₂ ht₁
  rw [zero_mul, Real.norm_eq_abs, abs_nonpos_iff, sub_eq_zero] at hmvt
  exact hmvt

private lemma intervalIntegrable_unit_of_rect {T : ℝ} (U : ℝ → ℝ → ℝ)
    (hU : ContinuousOn (fun p : ℝ × ℝ ↦ U p.1 p.2) (rectDomain T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntervalIntegrable (fun x ↦ U x t) volume 0 1 := by
  rw [rectDomain_def] at hU
  exact intervalIntegral.intervalIntegrable_slice_left (F := U) hU
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ht

/-! ### 2. Parametric Leibniz Differentiation Under $\int_0^1 \cdot\,dx$ -/

private lemma continuousOn_uncurry_mul_right {T : ℝ} (U : ℝ → ℝ → ℝ) {w : ℝ → ℝ}
    (hU : ContinuousOn (fun p : ℝ × ℝ ↦ U p.1 p.2) (rectDomain T))
    (hw : ContinuousOn w (Set.Icc 0 1)) :
    ContinuousOn (Function.uncurry fun x t ↦ U x t * w x) (Set.Icc 0 1 ×ˢ Set.Icc 0 T) := by
  rw [rectDomain_def] at hU
  exact hU.mul (hw.comp continuousOn_fst fun _ hp ↦ hp.1)

/-- Continuity on $[0, T]$ of a spatially weighted integral $\int_0^1 U(x, t) w(x)\,dx$ when $U$
is continuous on $D_T$ and $w$ is continuous on $[0, 1]$. -/
theorem continuousOn_integral_mul_right {T : ℝ} {U : ℝ → ℝ → ℝ} {w : ℝ → ℝ}
    (hU : ContinuousOn (Function.uncurry U) (rectDomain T)) (hw : ContinuousOn w (Set.Icc 0 1)) :
    ContinuousOn (fun t ↦ ∫ x in (0 : ℝ)..1, U x t * w x) (Set.Icc 0 T) :=
  intervalIntegral.continuousOn_integral_upper_of_continuousOn
    (continuousOn_uncurry_mul_right U hU hw) ⟨le_rfl, zero_le_one⟩ continuousOn_const
    fun _ _ ↦ ⟨zero_le_one, le_rfl⟩

/-- First-order `HasDerivWithinAt` Leibniz rule on $[0, T]$ for $\int_0^1 u(x, t) w(x)\,dx$ under
classical space-time $C^2$ regularity. -/
theorem hasDerivWithinAt_integral_mul_right {T : ℝ} {u : ℝ → ℝ → ℝ} {w : ℝ → ℝ}
    (hu : IsClassicalSpaceTimeC2 T u) (hw : ContinuousOn w (Set.Icc 0 1))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun s ↦ ∫ x in (0 : ℝ)..1, u x s * w x)
      (∫ x in (0 : ℝ)..1, derivWithin (fun s ↦ u x s) (Set.Icc 0 T) t * w x)
      (Set.Icc 0 T) t := by
  rcases isClassicalSpaceTimeC2_iff.mp hu with ⟨hu_cont, _, hu_tC2, _, _, hut_cont, _⟩
  have hd : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun τ ↦ u x τ * w x)
        (derivWithin (fun τ ↦ u x τ) (Set.Icc 0 T) s * w x) (Set.Icc 0 T) s := by
    intro x hx s hs
    have hdiff : DifferentiableOn ℝ (fun τ ↦ u x τ) (Set.Icc 0 T) :=
      ((hu_tC2 x hx).of_le (by norm_num)).differentiableOn one_ne_zero
    exact (hdiff s hs).hasDerivWithinAt.mul_const (w x)
  simpa using intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
    (continuousOn_uncurry_mul_right u hu_cont hw)
    (continuousOn_uncurry_mul_right (fun x s ↦ derivWithin (fun τ ↦ u x τ) (Set.Icc 0 T) s)
      hut_cont hw)
    hd ⟨le_rfl, zero_le_one⟩ ht (Filter.Eventually.of_forall fun _ ↦ ⟨zero_le_one, le_rfl⟩)
    (hasDerivWithinAt_const t (Set.Icc 0 T) (1 : ℝ))

private lemma hasDerivWithinAt_integral_derivWithin_mul_right {T : ℝ} (hT : 0 < T)
    {u : ℝ → ℝ → ℝ} {w : ℝ → ℝ} (hu : IsClassicalSpaceTimeC2 T u)
    (hw : ContinuousOn w (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt
      (fun s ↦ ∫ x in (0 : ℝ)..1, derivWithin (fun τ ↦ u x τ) (Set.Icc 0 T) s * w x)
      (∫ x in (0 : ℝ)..1, iteratedDerivWithin 2 (fun τ ↦ u x τ) (Set.Icc 0 T) t * w x)
      (Set.Icc 0 T) t := by
  have hsT : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) T) := uniqueDiffOn_Icc hT
  rcases isClassicalSpaceTimeC2_iff.mp hu with ⟨_, _, hu_tC2, _, _, hut_cont, hutt_cont⟩
  have hd : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun τ ↦ derivWithin (fun r ↦ u x r) (Set.Icc 0 T) τ * w x)
        (iteratedDerivWithin 2 (fun r ↦ u x r) (Set.Icc 0 T) s * w x) (Set.Icc 0 T) s := by
    intro x hx s hs
    have hdiff1 : DifferentiableOn ℝ (derivWithin (fun r ↦ u x r) (Set.Icc 0 T)) (Set.Icc 0 T) :=
      by simpa only [iteratedDerivWithin_one] using
        (hu_tC2 x hx).differentiableOn_iteratedDerivWithin
          (by norm_num : ((1 : ℕ) : WithTop ℕ∞) < 2) hsT
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact (hdiff1 s hs).hasDerivWithinAt.mul_const (w x)
  simpa using intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
    (continuousOn_uncurry_mul_right (fun x s ↦ derivWithin (fun τ ↦ u x τ) (Set.Icc 0 T) s)
      hut_cont hw)
    (continuousOn_uncurry_mul_right
      (fun x s ↦ iteratedDerivWithin 2 (fun τ ↦ u x τ) (Set.Icc 0 T) s) hutt_cont hw)
    hd ⟨le_rfl, zero_le_one⟩ ht (Filter.Eventually.of_forall fun _ ↦ ⟨zero_le_one, le_rfl⟩)
    (hasDerivWithinAt_const t (Set.Icc 0 T) (1 : ℝ))

private lemma leibniz_c2_bundle {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ → ℝ} {w : ℝ → ℝ}
    (hu : IsClassicalSpaceTimeC2 T u) (hw : ContinuousOn w (Set.Icc 0 1)) :
    ContDiffOn ℝ 2 (fun t ↦ ∫ x in (0 : ℝ)..1, u x t * w x) (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T,
        derivWithin (fun s ↦ ∫ x in (0 : ℝ)..1, u x s * w x) (Set.Icc 0 T) t =
          ∫ x in (0 : ℝ)..1, derivWithin (fun s ↦ u x s) (Set.Icc 0 T) t * w x) ∧
      (∀ t ∈ Set.Icc 0 T,
        iteratedDerivWithin 2 (fun s ↦ ∫ x in (0 : ℝ)..1, u x s * w x) (Set.Icc 0 T) t =
          ∫ x in (0 : ℝ)..1, iteratedDerivWithin 2 (fun s ↦ u x s) (Set.Icc 0 T) t * w x) :=
  contDiffOn_two_and_derivs_of_hasDerivWithinAt hT
    (fun _ hs ↦ hasDerivWithinAt_integral_mul_right hu hw hs)
    (fun _ hs ↦ hasDerivWithinAt_integral_derivWithin_mul_right hT hu hw hs)
    (continuousOn_integral_mul_right
      (U := fun x s ↦ iteratedDerivWithin 2 (fun τ ↦ u x τ) (Set.Icc 0 T) s)
      (isClassicalSpaceTimeC2_iff.mp hu).2.2.2.2.2.2 hw)

/-- $C^2[0, T]$ regularity of $t \mapsto \int_0^1 u(x, t) w(x)\,dx$ under classical space-time
$C^2$ regularity of $u$ on $D_T$ ($0 < T$) and continuity of $w$ on $[0, 1]$. -/
theorem contDiffOn_two_integral_mul_right {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ → ℝ} {w : ℝ → ℝ}
    (hu : IsClassicalSpaceTimeC2 T u) (hw : ContinuousOn w (Set.Icc 0 1)) :
    ContDiffOn ℝ 2 (fun t ↦ ∫ x in (0 : ℝ)..1, u x t * w x) (Set.Icc 0 T) :=
  (leibniz_c2_bundle hT hu hw).1

/-- First derivative within $[0, T]$ of $t \mapsto \int_0^1 u(x, t) w(x)\,dx$. -/
theorem derivWithin_integral_mul_right {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ → ℝ} {w : ℝ → ℝ}
    (hu : IsClassicalSpaceTimeC2 T u) (hw : ContinuousOn w (Set.Icc 0 1))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    derivWithin (fun s ↦ ∫ x in (0 : ℝ)..1, u x s * w x) (Set.Icc 0 T) t =
      ∫ x in (0 : ℝ)..1, derivWithin (fun s ↦ u x s) (Set.Icc 0 T) t * w x :=
  (leibniz_c2_bundle hT hu hw).2.1 t ht

/-- Second derivative within $[0, T]$ of $t \mapsto \int_0^1 u(x, t) w(x)\,dx$. -/
theorem iteratedDerivWithin_two_integral_mul_right {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ → ℝ}
    {w : ℝ → ℝ} (hu : IsClassicalSpaceTimeC2 T u) (hw : ContinuousOn w (Set.Icc 0 1))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    iteratedDerivWithin 2 (fun s ↦ ∫ x in (0 : ℝ)..1, u x s * w x) (Set.Icc 0 T) t =
      ∫ x in (0 : ℝ)..1, iteratedDerivWithin 2 (fun s ↦ u x s) (Set.Icc 0 T) t * w x :=
  (leibniz_c2_bundle hT hu hw).2.2 t ht

/-- $C^2[0, T]$ regularity of the unweighted spatial mean $t \mapsto \int_0^1 u(x, t)\,dx$. -/
theorem contDiffOn_two_integral_unit {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalSpaceTimeC2 T u) :
    ContDiffOn ℝ 2 (fun t ↦ ∫ x in (0 : ℝ)..1, u x t) (Set.Icc 0 T) := by
  simpa only [mul_one] using
    contDiffOn_two_integral_mul_right (w := fun _ ↦ (1 : ℝ)) hT hu continuousOn_const

/-- First derivative within $[0, T]$ of $t \mapsto \int_0^1 u(x, t)\,dx$. -/
theorem derivWithin_integral_unit {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalSpaceTimeC2 T u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    derivWithin (fun s ↦ ∫ x in (0 : ℝ)..1, u x s) (Set.Icc 0 T) t =
      ∫ x in (0 : ℝ)..1, derivWithin (fun s ↦ u x s) (Set.Icc 0 T) t := by
  simpa only [mul_one] using
    derivWithin_integral_mul_right (w := fun _ ↦ (1 : ℝ)) hT hu continuousOn_const ht

/-- Second derivative within $[0, T]$ of $t \mapsto \int_0^1 u(x, t)\,dx$. -/
theorem iteratedDerivWithin_two_integral_unit {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalSpaceTimeC2 T u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    iteratedDerivWithin 2 (fun s ↦ ∫ x in (0 : ℝ)..1, u x s) (Set.Icc 0 T) t =
      ∫ x in (0 : ℝ)..1, iteratedDerivWithin 2 (fun s ↦ u x s) (Set.Icc 0 T) t := by
  simpa only [mul_one] using
    iteratedDerivWithin_two_integral_mul_right (w := fun _ ↦ (1 : ℝ)) hT hu continuousOn_const ht

/-! ### 3. Zero-Mode Green's Function Continuity and Kernel Bounds -/

private lemma greenZero_eq_base_add_max {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (T t τ : ℝ) :
    greenZero δ₁ δ₂ T t τ = -(δ₂ / (1 + δ₂)) * t +
      (δ₁ * (1 + δ₂) * τ - δ₁ * T) / ((1 + δ₁) * (1 + δ₂)) + max 0 (t - τ) := by
  have h1 : (1 + δ₁ : ℝ) ≠ 0 := by positivity
  have h2 : (1 + δ₂ : ℝ) ≠ 0 := by positivity
  rw [greenZero_def]
  split_ifs with hle
  · rw [max_eq_left (by linarith)]; field_simp [h1, h2]; ring
  · rw [max_eq_right (by linarith)]; field_simp [h1, h2]; ring

/-- Joint continuity of the zero-mode Green's function $(t, \tau) \mapsto G_0(t, \tau)$ on
$\mathbb{R}^2$ for $\delta_1, \delta_2 \ge 0$. -/
theorem continuous_greenZero {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (T : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ greenZero δ₁ δ₂ T p.1 p.2) := by
  have hcongr : (fun p : ℝ × ℝ ↦ greenZero δ₁ δ₂ T p.1 p.2) = fun p : ℝ × ℝ ↦
      -(δ₂ / (1 + δ₂)) * p.1 +
        (δ₁ * (1 + δ₂) * p.2 - δ₁ * T) / ((1 + δ₁) * (1 + δ₂)) + max 0 (p.1 - p.2) := by
    ext p; exact greenZero_eq_base_add_max hδ₁ hδ₂ T p.1 p.2
  rw [hcongr]; fun_prop

/-- Interval integrability on $[0, T]$ of $\tau \mapsto G_0(t, \tau) g(\tau)$ for continuous $g$
on $[0, T]$. -/
theorem intervalIntegrable_greenZero_mul {δ₁ δ₂ T : ℝ} (hT : 0 ≤ T) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 T)) (t : ℝ) :
    IntervalIntegrable (fun τ ↦ greenZero δ₁ δ₂ T t τ * g τ) volume 0 T := by
  have hcont : Continuous (fun τ ↦ greenZero δ₁ δ₂ T t τ) :=
    (continuous_greenZero hδ₁ hδ₂ T).comp (continuous_const.prodMk continuous_id)
  exact ((hcont.continuousOn.mul hg).mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable

private lemma greenZero_of_ge_eq {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (T : ℝ)
    {t τ : ℝ} (h : τ ≤ t) :
    greenZero δ₁ δ₂ T t τ =
      -(δ₁ * (T - t) + δ₂ * τ - (t - τ)) / ((1 + δ₁) * (1 + δ₂)) := by
  have h1 : (1 + δ₁ : ℝ) ≠ 0 := by positivity
  have h2 : (1 + δ₂ : ℝ) ≠ 0 := by positivity
  rw [greenZero_eq_base_add_max hδ₁ hδ₂ T t τ, max_eq_right (by linarith)]
  field_simp [h1, h2]; ring

/-- Sharp uniform pointwise bound $|G_0(t, \tau)| \le T$ on $[0, T]^2$ for $\delta_1, \delta_2 \ge
0$. -/
theorem abs_greenZero_le {δ₁ δ₂ T : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    {t τ : ℝ} (ht : t ∈ Set.Icc 0 T) (hτ : τ ∈ Set.Icc 0 T) :
    |greenZero δ₁ δ₂ T t τ| ≤ T := by
  have hD : 0 < (1 + δ₁) * (1 + δ₂) := by positivity
  rcases le_or_gt t τ with hle | hlt
  · rw [greenZero_of_le δ₁ δ₂ T hle, abs_div, abs_neg, abs_of_pos hD, div_le_iff₀ hD]
    have hA0 : 0 ≤ δ₂ * t + δ₁ * (T - τ) := by nlinarith [ht.1, hτ.2]
    have hAT : δ₂ * t + δ₁ * (T - τ) ≤ (δ₁ + δ₂) * T := by nlinarith [ht.2, hτ.1]
    have hB0 : 0 ≤ δ₁ * δ₂ * (τ - t) := mul_nonneg (mul_nonneg hδ₁ hδ₂) (by linarith)
    have hBT : δ₁ * δ₂ * (τ - t) ≤ δ₁ * δ₂ * T :=
      mul_le_mul_of_nonneg_left (by linarith [ht.1, hτ.2]) (mul_nonneg hδ₁ hδ₂)
    rw [show δ₂ * t + δ₁ * (T - τ) + δ₁ * δ₂ * (t - τ) =
      (δ₂ * t + δ₁ * (T - τ)) - δ₁ * δ₂ * (τ - t) by ring]
    exact abs_sub_le_iff.mpr ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  · rw [greenZero_of_ge_eq hδ₁ hδ₂ T hlt.le, abs_div, abs_neg, abs_of_pos hD, div_le_iff₀ hD]
    have hA0 : 0 ≤ δ₁ * (T - t) + δ₂ * τ := by nlinarith [ht.2, hτ.1]
    have hAT : δ₁ * (T - t) + δ₂ * τ ≤ (δ₁ + δ₂) * T := by nlinarith [ht.1, hτ.2]
    have hB0 : 0 ≤ t - τ := by linarith
    have hBT : t - τ ≤ T := by linarith [ht.2, hτ.1]
    exact abs_sub_le_iff.mpr ⟨by nlinarith [mul_nonneg hδ₁ hδ₂, ht.1, ht.2],
      by nlinarith [mul_nonneg hδ₁ hδ₂, ht.1, ht.2]⟩

/-- Unconditional pointwise bound on $|G_0(t, \tau)|$ including the $\delta_1 \delta_2$ term on
$[0, T]^2$. -/
theorem abs_greenZero_le_corrected {δ₁ δ₂ T : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    {t τ : ℝ} (ht : t ∈ Set.Icc 0 T) (hτ : τ ∈ Set.Icc 0 T) :
    |greenZero δ₁ δ₂ T t τ| ≤
      (1 + 3 * δ₁ + 3 * δ₂ + δ₁ * δ₂) * T / ((1 + δ₁) * (1 + δ₂)) := by
  have hD : 0 < (1 + δ₁) * (1 + δ₂) := by positivity
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  refine (abs_greenZero_le hδ₁ hδ₂ ht hτ).trans ((le_div_iff₀ hD).mpr ?_)
  nlinarith [mul_nonneg hδ₁ hT0, mul_nonneg hδ₂ hT0]

/-- Conditional pointwise bound $|G_0(t, \tau)| \le \frac{(1 + 3\delta_1 + 3\delta_2) T}{(1 +
\delta_1)(1 + \delta_2)}$ when $\delta_1 \delta_2 \le 1 + 3\delta_1 + 3\delta_2$. -/
theorem abs_greenZero_le_paper {δ₁ δ₂ T : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hδ : δ₁ * δ₂ ≤ 1 + 3 * δ₁ + 3 * δ₂)
    {t τ : ℝ} (ht : t ∈ Set.Icc 0 T) (hτ : τ ∈ Set.Icc 0 T) :
    |greenZero δ₁ δ₂ T t τ| ≤ (1 + 3 * δ₁ + 3 * δ₂) * T / ((1 + δ₁) * (1 + δ₂)) := by
  have hD : 0 < (1 + δ₁) * (1 + δ₂) := by positivity
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  rcases le_or_gt t τ with hle | hlt
  · rw [greenZero_of_le δ₁ δ₂ T hle, abs_div, abs_neg, abs_of_pos hD]
    refine div_le_div_of_nonneg_right ?_ hD.le
    have hA0 : 0 ≤ δ₂ * t + δ₁ * (T - τ) := by nlinarith [ht.1, hτ.2]
    have hAT : δ₂ * t + δ₁ * (T - τ) ≤ (δ₁ + δ₂) * T := by nlinarith [ht.2, hτ.1]
    have hB0 : 0 ≤ δ₁ * δ₂ * (τ - t) := mul_nonneg (mul_nonneg hδ₁ hδ₂) (by linarith)
    have hBT : δ₁ * δ₂ * (τ - t) ≤ δ₁ * δ₂ * T :=
      mul_le_mul_of_nonneg_left (by linarith [ht.1, hτ.2]) (mul_nonneg hδ₁ hδ₂)
    rw [show δ₂ * t + δ₁ * (T - τ) + δ₁ * δ₂ * (t - τ) =
      (δ₂ * t + δ₁ * (T - τ)) - δ₁ * δ₂ * (τ - t) by ring]
    exact abs_sub_le_iff.mpr
      ⟨by nlinarith [mul_nonneg hδ₁ hT0, mul_nonneg hδ₂ hT0],
        by nlinarith [mul_le_mul_of_nonneg_right hδ hT0]⟩
  · rw [greenZero_of_ge_eq hδ₁ hδ₂ T hlt.le, abs_div, abs_neg, abs_of_pos hD]
    refine div_le_div_of_nonneg_right ?_ hD.le
    have hA0 : 0 ≤ δ₁ * (T - t) + δ₂ * τ := by nlinarith [ht.2, hτ.1]
    have hAT : δ₁ * (T - t) + δ₂ * τ ≤ (δ₁ + δ₂) * T := by nlinarith [ht.1, hτ.2]
    have hB0 : 0 ≤ t - τ := by linarith
    have hBT : t - τ ≤ T := by linarith [ht.2, hτ.1]
    exact abs_sub_le_iff.mpr
      ⟨by nlinarith [mul_nonneg hδ₁ hT0, mul_nonneg hδ₂ hT0],
        by nlinarith [mul_nonneg hδ₁ hT0, mul_nonneg hδ₂ hT0]⟩

/-- Sharp kernel $L^1$ bound $\int_0^T |G_0(t, \tau)|\,d\tau \le T^2 / 2$ for $t \in [0, T]$ and
$\delta_1, \delta_2 \ge 0$. -/
theorem integral_abs_greenZero_le_half_sq {δ₁ δ₂ T : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∫ τ in (0 : ℝ)..T, |greenZero δ₁ δ₂ T t τ| ≤ T ^ 2 / 2 := by
  have hD : 0 < (1 + δ₁) * (1 + δ₂) := by positivity
  have hcont : Continuous (fun τ ↦ |greenZero δ₁ δ₂ T t τ|) :=
    ((continuous_greenZero hδ₁ hδ₂ T).comp (continuous_const.prodMk continuous_id)).abs
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 t)
    (hcont.intervalIntegrable (μ := volume) t T)).symm
  rw [hsplit]
  have hleft : ∫ τ in (0 : ℝ)..t, |greenZero δ₁ δ₂ T t τ| ≤
      (δ₁ * (T - t) * t + (1 + δ₂) * t ^ 2 / 2) / ((1 + δ₁) * (1 + δ₂)) := by
    let p₁ : ℝ → ℝ := fun τ ↦
      (δ₁ * (T - t) + δ₂ * τ + (t - τ)) / ((1 + δ₁) * (1 + δ₂))
    let P₁ : ℝ → ℝ := fun τ ↦
      (δ₁ * (T - t) * τ + δ₂ * τ ^ 2 / 2 + t * τ - τ ^ 2 / 2) / ((1 + δ₁) * (1 + δ₂))
    have hp₁_int : IntervalIntegrable p₁ volume 0 t :=
      (by fun_prop : Continuous p₁).intervalIntegrable 0 t
    have hmono : ∫ τ in (0 : ℝ)..t, |greenZero δ₁ δ₂ T t τ| ≤ ∫ τ in (0 : ℝ)..t, p₁ τ := by
      refine intervalIntegral.integral_mono_on ht.1
        (hcont.intervalIntegrable (μ := volume) 0 t) hp₁_int fun τ hτ ↦ ?_
      rw [greenZero_of_ge_eq hδ₁ hδ₂ T hτ.2, abs_div, abs_neg, abs_of_pos hD]
      refine div_le_div_of_nonneg_right ?_ hD.le
      exact abs_sub_le_iff.mpr ⟨by nlinarith [ht.2, hτ.1, hτ.2],
        by nlinarith [ht.2, hτ.1, hτ.2]⟩
    have heval : ∫ τ in (0 : ℝ)..t, p₁ τ = P₁ t - P₁ 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ ?_) hp₁_int
      have hd : HasDerivAt
          (fun s ↦ δ₁ * (T - t) * s + δ₂ * s ^ 2 / 2 + t * s - s ^ 2 / 2)
          (δ₁ * (T - t) + δ₂ * τ + (t - τ)) τ := by
        have hid : HasDerivAt (fun s : ℝ ↦ s) 1 τ := hasDerivAt_id τ
        have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * τ) τ :=
          ((hid.mul hid).congr_of_eventuallyEq
            (Eventually.of_forall fun s ↦ sq s)).congr_deriv (by ring)
        have hraw := ((hid.const_mul (δ₁ * (T - t))).add
          ((hsq.const_mul δ₂).div_const 2) |>.add (hid.const_mul t)).sub (hsq.div_const 2)
        exact (hraw.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
      exact hd.div_const ((1 + δ₁) * (1 + δ₂))
    refine hmono.trans_eq (heval.trans ?_)
    dsimp [P₁]; ring
  have hright : ∫ τ in t..T, |greenZero δ₁ δ₂ T t τ| ≤
      (δ₂ * t * (T - t) + (δ₁ + δ₁ * δ₂) * (T - t) ^ 2 / 2) / ((1 + δ₁) * (1 + δ₂)) := by
    let p₂ : ℝ → ℝ := fun τ ↦
      (δ₂ * t + δ₁ * (T - τ) + δ₁ * δ₂ * (τ - t)) / ((1 + δ₁) * (1 + δ₂))
    let P₂ : ℝ → ℝ := fun τ ↦
      (δ₂ * t * (τ - t) - δ₁ * (T - τ) ^ 2 / 2 + δ₁ * δ₂ * (τ - t) ^ 2 / 2) /
        ((1 + δ₁) * (1 + δ₂))
    have hp₂_int : IntervalIntegrable p₂ volume t T :=
      (by fun_prop : Continuous p₂).intervalIntegrable t T
    have hmono : ∫ τ in t..T, |greenZero δ₁ δ₂ T t τ| ≤ ∫ τ in t..T, p₂ τ := by
      refine intervalIntegral.integral_mono_on ht.2
        (hcont.intervalIntegrable (μ := volume) t T) hp₂_int fun τ hτ ↦ ?_
      rw [greenZero_of_le δ₁ δ₂ T hτ.1, abs_div, abs_neg, abs_of_pos hD]
      refine div_le_div_of_nonneg_right ?_ hD.le
      rw [show δ₂ * t + δ₁ * (T - τ) + δ₁ * δ₂ * (t - τ) =
        (δ₂ * t + δ₁ * (T - τ)) - δ₁ * δ₂ * (τ - t) by ring]
      exact abs_sub_le_iff.mpr
        ⟨by nlinarith [ht.1, hτ.1, hτ.2, mul_nonneg hδ₁ hδ₂],
          by nlinarith [ht.1, hτ.1, hτ.2, mul_nonneg hδ₁ hδ₂]⟩
    have heval : ∫ τ in t..T, p₂ τ = P₂ T - P₂ t := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ ?_) hp₂_int
      have hd : HasDerivAt
          (fun s ↦ δ₂ * t * (s - t) - δ₁ * (T - s) ^ 2 / 2 + δ₁ * δ₂ * (s - t) ^ 2 / 2)
          (δ₂ * t + δ₁ * (T - τ) + δ₁ * δ₂ * (τ - t)) τ := by
        have hid : HasDerivAt (fun s : ℝ ↦ s) 1 τ := hasDerivAt_id τ
        have hsubT : HasDerivAt (fun s : ℝ ↦ (T - s) ^ 2) (-2 * (T - τ)) τ := by
          have hu : HasDerivAt (fun s ↦ T - s) (-1) τ :=
            (((hasDerivAt_const τ T).sub hid).congr_of_eventuallyEq
              (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
          exact ((hu.mul hu).congr_of_eventuallyEq
            (Eventually.of_forall fun s ↦ sq (T - s))).congr_deriv (by ring)
        have hsubt : HasDerivAt (fun s : ℝ ↦ (s - t) ^ 2) (2 * (τ - t)) τ := by
          have hu : HasDerivAt (fun s ↦ s - t) 1 τ :=
            ((hid.sub (hasDerivAt_const τ t)).congr_of_eventuallyEq
              (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
          exact ((hu.mul hu).congr_of_eventuallyEq
            (Eventually.of_forall fun s ↦ sq (s - t))).congr_deriv (by ring)
        have hraw := ((hid.sub_const t).const_mul (δ₂ * t) |>.sub
          ((hsubT.const_mul δ₁).div_const 2)).add ((hsubt.const_mul (δ₁ * δ₂)).div_const 2)
        exact (hraw.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
      exact hd.div_const ((1 + δ₁) * (1 + δ₂))
    refine hmono.trans_eq (heval.trans ?_)
    dsimp [P₂]; ring
  refine (add_le_add hleft hright).trans ?_
  rw [← add_div, div_le_iff₀ hD]
  have hs : 0 ≤ t := ht.1
  have hr : 0 ≤ T - t := by linarith [ht.2]
  have hmul1 : 0 ≤ δ₁ * t ^ 2 := mul_nonneg hδ₁ (sq_nonneg t)
  have hmul2 : 0 ≤ δ₂ * (T - t) ^ 2 := mul_nonneg hδ₂ (sq_nonneg (T - t))
  have hmul12 : 0 ≤ δ₁ * δ₂ * (t ^ 2 + 2 * t * (T - t)) :=
    mul_nonneg (mul_nonneg hδ₁ hδ₂) (by nlinarith)
  nlinarith [sq_nonneg t, sq_nonneg (T - t)]

/-- Kernel $L^1$ bound $\int_0^T |G_0(t, \tau)|\,d\tau \le \frac{(1 + 2\delta_1 + 3\delta_2 +
\delta_1\delta_2) T^2}{2 (1 + \delta_1)(1 + \delta_2)}$ for $t \in [0, T]$ and $\delta_1, \delta_2
\ge 0$. -/
theorem integral_abs_greenZero_le {δ₁ δ₂ T : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∫ τ in (0 : ℝ)..T, |greenZero δ₁ δ₂ T t τ| ≤
      (1 + 2 * δ₁ + 3 * δ₂ + δ₁ * δ₂) * T ^ 2 / (2 * (1 + δ₁) * (1 + δ₂)) := by
  have hD : 0 < 2 * (1 + δ₁) * (1 + δ₂) := by positivity
  refine (integral_abs_greenZero_le_half_sq hδ₁ hδ₂ ht).trans ((le_div_iff₀ hD).mpr ?_)
  nlinarith [mul_nonneg hδ₁ (sq_nonneg T), mul_nonneg hδ₂ (sq_nonneg T)]

/-- Supremum-norm convolution bound for $\int_0^T G_0(t, \tau) g(\tau)\,d\tau$ on $[0, T]$. -/
theorem abs_integral_greenZero_mul_le_supNormIcc {δ₁ δ₂ T : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T t τ * g τ| ≤
      (1 + 2 * δ₁ + 3 * δ₂ + δ₁ * δ₂) * T ^ 2 / (2 * (1 + δ₁) * (1 + δ₂)) * supNormIcc T g := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hcontG : Continuous (fun τ ↦ |greenZero δ₁ δ₂ T t τ|) :=
    ((continuous_greenZero hδ₁ hδ₂ T).comp (continuous_const.prodMk continuous_id)).abs
  have hint_abs : IntervalIntegrable (fun τ ↦ |greenZero δ₁ δ₂ T t τ * g τ|) volume 0 T :=
    (intervalIntegrable_greenZero_mul hT hδ₁ hδ₂ hg t).norm
  calc
    |∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T t τ * g τ|
      ≤ ∫ τ in (0 : ℝ)..T, |greenZero δ₁ δ₂ T t τ * g τ| :=
        intervalIntegral.abs_integral_le_integral_abs hT
    _ ≤ ∫ τ in (0 : ℝ)..T, |greenZero δ₁ δ₂ T t τ| * supNormIcc T g := by
        refine intervalIntegral.integral_mono_on hT hint_abs
          ((hcontG.mul continuous_const).intervalIntegrable (μ := volume) 0 T) fun τ hτ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_le_supNormIcc hg hτ) (abs_nonneg _)
    _ = (∫ τ in (0 : ℝ)..T, |greenZero δ₁ δ₂ T t τ|) * supNormIcc T g :=
        intervalIntegral.integral_mul_const _ _
    _ ≤ (1 + 2 * δ₁ + 3 * δ₂ + δ₁ * δ₂) * T ^ 2 / (2 * (1 + δ₁) * (1 + δ₂)) * supNormIcc T g :=
        mul_le_mul_of_nonneg_right (integral_abs_greenZero_le hδ₁ hδ₂ ht) (supNormIcc_nonneg T g)

/-! ### 4. Zero-Mode Nonlocal BVP Solver, Representation, and Homogeneous Uniqueness -/

private lemma integral_greenZero_mul_eq_decomp {δ₁ δ₂ T : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T t τ * g τ =
      (-(δ₂ / (1 + δ₂)) * ∫ τ in (0 : ℝ)..T, g τ) * t +
        (∫ τ in (0 : ℝ)..T, (δ₁ * (1 + δ₂) * τ - δ₁ * T) / ((1 + δ₁) * (1 + δ₂)) * g τ) +
        (t * (∫ τ in (0 : ℝ)..t, g τ) - ∫ τ in (0 : ℝ)..t, τ * g τ) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hsub0t : Set.uIcc 0 t ⊆ Set.Icc 0 T := by
    rw [Set.uIcc_of_le ht.1]; exact fun _ hτ ↦ ⟨hτ.1, hτ.2.trans ht.2⟩
  have hsubtT : Set.uIcc t T ⊆ Set.Icc 0 T := by
    rw [Set.uIcc_of_le ht.2]; exact fun _ hτ ↦ ⟨ht.1.trans hτ.1, hτ.2⟩
  have hg_int : IntervalIntegrable g volume 0 T :=
    (hg.mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable
  have h1_int : IntervalIntegrable (fun τ ↦ -(δ₂ / (1 + δ₂)) * t * g τ) volume 0 T :=
    hg_int.const_mul _
  have h2_int : IntervalIntegrable
      (fun τ ↦ (δ₁ * (1 + δ₂) * τ - δ₁ * T) / ((1 + δ₁) * (1 + δ₂)) * g τ) volume 0 T := by
    have hlin : Continuous (fun τ : ℝ ↦ (δ₁ * (1 + δ₂) * τ - δ₁ * T) / ((1 + δ₁) * (1 + δ₂))) :=
      by fun_prop
    exact ((hlin.continuousOn.mul hg).mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable
  have h3_cont : ContinuousOn (fun τ ↦ max 0 (t - τ) * g τ) (Set.Icc 0 T) :=
    ((continuous_const.max (continuous_const.sub continuous_id)).continuousOn).mul hg
  have h3_int : IntervalIntegrable (fun τ ↦ max 0 (t - τ) * g τ) volume 0 T :=
    (h3_cont.mono (by rw [Set.uIcc_of_le hT])).intervalIntegrable
  have heq : (fun τ ↦ greenZero δ₁ δ₂ T t τ * g τ) = fun τ ↦
      (-(δ₂ / (1 + δ₂)) * t * g τ +
        (δ₁ * (1 + δ₂) * τ - δ₁ * T) / ((1 + δ₁) * (1 + δ₂)) * g τ) +
        max 0 (t - τ) * g τ := by
    ext τ; rw [greenZero_eq_base_add_max hδ₁ hδ₂ T t τ]; ring
  rw [heq, intervalIntegral.integral_add (h1_int.add h2_int) h3_int,
    intervalIntegral.integral_add h1_int h2_int, intervalIntegral.integral_const_mul]
  have h1_eq : -(δ₂ / (1 + δ₂)) * t * (∫ τ in (0 : ℝ)..T, g τ) =
      (-(δ₂ / (1 + δ₂)) * ∫ τ in (0 : ℝ)..T, g τ) * t := by ring
  rw [h1_eq]
  congr 1
  have h3a_int : IntervalIntegrable (fun τ ↦ max 0 (t - τ) * g τ) volume 0 t :=
    (h3_cont.mono hsub0t).intervalIntegrable
  have h3b_int : IntervalIntegrable (fun τ ↦ max 0 (t - τ) * g τ) volume t T :=
    (h3_cont.mono hsubtT).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals h3a_int h3b_int]
  have h3b_zero : ∫ τ in t..T, max 0 (t - τ) * g τ = 0 := by
    have hcongr : Set.EqOn (fun τ ↦ max 0 (t - τ) * g τ) (fun _ ↦ 0) (Set.uIcc t T) := by
      rw [Set.uIcc_of_le ht.2]; intro τ hτ; dsimp only
      rw [max_eq_left (sub_nonpos.mpr hτ.1), zero_mul]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have h3a_eq : ∫ τ in (0 : ℝ)..t, max 0 (t - τ) * g τ =
      t * (∫ τ in (0 : ℝ)..t, g τ) - ∫ τ in (0 : ℝ)..t, τ * g τ := by
    have hcongr : Set.EqOn (fun τ ↦ max 0 (t - τ) * g τ)
        (fun τ ↦ t * g τ - τ * g τ) (Set.uIcc 0 t) := by
      rw [Set.uIcc_of_le ht.1]; intro τ hτ; dsimp only
      rw [max_eq_right (sub_nonneg.mpr hτ.2)]; ring
    have hg0t : IntervalIntegrable g volume 0 t := (hg.mono hsub0t).intervalIntegrable
    have hτg0t : IntervalIntegrable (fun τ ↦ τ * g τ) volume 0 t :=
      ((continuousOn_id.mul hg).mono hsub0t).intervalIntegrable
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub (hg0t.const_mul t) hτg0t,
      intervalIntegral.integral_const_mul]
  rw [h3a_eq, h3b_zero, add_zero]

private lemma hasDerivWithinAt_integral_greenZero_mul {δ₁ δ₂ T : ℝ} (hT : 0 ≤ T)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun s ↦ ∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T s τ * g τ)
      (-(δ₂ / (1 + δ₂)) * (∫ τ in (0 : ℝ)..T, g τ) + ∫ τ in (0 : ℝ)..t, g τ)
      (Set.Icc 0 T) t := by
  let cA : ℝ := -(δ₂ / (1 + δ₂)) * ∫ τ in (0 : ℝ)..T, g τ
  let cB : ℝ := ∫ τ in (0 : ℝ)..T, (δ₁ * (1 + δ₂) * τ - δ₁ * T) / ((1 + δ₁) * (1 + δ₂)) * g τ
  let wTilde : ℝ → ℝ := fun s ↦
    cA * s + cB + (s * (∫ τ in (0 : ℝ)..s, g τ) - ∫ τ in (0 : ℝ)..s, τ * g τ)
  have hid : HasDerivWithinAt (fun s : ℝ ↦ s) 1 (Set.Icc 0 T) t := hasDerivWithinAt_id t _
  have hd_lin : HasDerivWithinAt (fun s ↦ cA * s + cB) cA (Set.Icc 0 T) t := by
    simpa using (hid.const_mul cA).add_const cB
  have hd_g1 : HasDerivWithinAt (fun s ↦ ∫ τ in (0 : ℝ)..s, g τ) (g t) (Set.Icc 0 T) t :=
    hasDerivWithinAt_integral_Icc hT hg ht
  have hd_g2 : HasDerivWithinAt (fun s ↦ ∫ τ in (0 : ℝ)..s, τ * g τ) (t * g t) (Set.Icc 0 T) t :=
    hasDerivWithinAt_integral_Icc hT (continuousOn_id.mul hg) ht
  have hd_tilde : HasDerivWithinAt wTilde (cA + ∫ τ in (0 : ℝ)..t, g τ) (Set.Icc 0 T) t :=
    ((hd_lin.add ((hid.mul hd_g1).sub hd_g2)).congr (fun _ _ ↦ rfl) rfl).congr_deriv (by ring)
  exact hd_tilde.congr (fun s hs ↦ integral_greenZero_mul_eq_decomp hδ₁ hδ₂ hg hs)
    (integral_greenZero_mul_eq_decomp hδ₁ hδ₂ hg ht)

/-- $C^2[0, T]$ regularity of the homogeneous Green's potential
$w(t) = \int_0^T G_0(t, \tau) g(\tau)\,d\tau$. -/
theorem contDiffOn_two_integral_greenZero_mul {δ₁ δ₂ T : ℝ} (hT : 0 < T)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 T)) :
    ContDiffOn ℝ 2 (fun t ↦ ∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T t τ * g τ) (Set.Icc 0 T) :=
  (contDiffOn_two_and_derivs_of_hasDerivWithinAt hT
    (fun _ ht ↦ hasDerivWithinAt_integral_greenZero_mul hT.le hδ₁ hδ₂ hg ht)
    (fun _ ht ↦ (hasDerivWithinAt_integral_Icc hT.le hg ht).const_add
      (-(δ₂ / (1 + δ₂)) * ∫ τ in (0 : ℝ)..T, g τ))
    hg).1

/-- First derivative within $[0, T]$ of $w(t) = \int_0^T G_0(t, \tau) g(\tau)\,d\tau$. -/
theorem derivWithin_integral_greenZero_mul {δ₁ δ₂ T : ℝ} (hT : 0 < T)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    derivWithin (fun s ↦ ∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T s τ * g τ) (Set.Icc 0 T) t =
      -(δ₂ / (1 + δ₂)) * (∫ τ in (0 : ℝ)..T, g τ) + ∫ τ in (0 : ℝ)..t, g τ :=
  (hasDerivWithinAt_integral_greenZero_mul hT.le hδ₁ hδ₂ hg ht).derivWithin
    (uniqueDiffOn_Icc hT t ht)

/-- Second derivative within $[0, T]$ of $w(t) = \int_0^T G_0(t, \tau) g(\tau)\,d\tau$ equals
$g(t)$. -/
theorem iteratedDerivWithin_two_integral_greenZero_mul {δ₁ δ₂ T : ℝ} (hT : 0 < T)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    iteratedDerivWithin 2 (fun s ↦ ∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T s τ * g τ)
      (Set.Icc 0 T) t = g t :=
  (contDiffOn_two_and_derivs_of_hasDerivWithinAt hT
    (fun _ hs ↦ hasDerivWithinAt_integral_greenZero_mul hT.le hδ₁ hδ₂ hg hs)
    (fun _ hs ↦ (hasDerivWithinAt_integral_Icc hT.le hg hs).const_add
      (-(δ₂ / (1 + δ₂)) * ∫ τ in (0 : ℝ)..T, g τ))
    hg).2.2 t ht

/-- Homogeneous nonlocal value boundary condition $w(0) + \delta_1 w(T) = 0$ for the zero-mode
Green's potential. -/
theorem integral_greenZero_mul_bc_val {δ₁ δ₂ T : ℝ} (hT : 0 ≤ T)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 T)) :
    (∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T 0 τ * g τ) +
      δ₁ * (∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T T τ * g τ) = 0 := by
  have hint0 := intervalIntegrable_greenZero_mul hT hδ₁ hδ₂ hg 0
  have hintT := intervalIntegrable_greenZero_mul hT hδ₁ hδ₂ hg T
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hint0
    (hintT.const_mul δ₁)]
  have h1 : (1 + δ₁ : ℝ) ≠ 0 := by positivity
  have h2 : (1 + δ₂ : ℝ) ≠ 0 := by positivity
  have hcongr : Set.EqOn
      (fun τ ↦ greenZero δ₁ δ₂ T 0 τ * g τ + δ₁ * (greenZero δ₁ δ₂ T T τ * g τ))
      (fun _ ↦ 0) (Set.uIcc 0 T) := by
    rw [Set.uIcc_of_le hT]; intro τ hτ; dsimp only
    rw [greenZero_of_le δ₁ δ₂ T hτ.1, greenZero_of_ge_eq hδ₁ hδ₂ T hτ.2]
    field_simp [h1, h2]; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

/-- Homogeneous nonlocal derivative boundary condition $w'(0) + \delta_2 w'(T) = 0$ for the
zero-mode Green's potential. -/
theorem integral_greenZero_mul_bc_deriv {δ₁ δ₂ T : ℝ} (hT : 0 < T)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 T)) :
    derivWithin (fun s ↦ ∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T s τ * g τ) (Set.Icc 0 T) 0 +
      δ₂ * derivWithin (fun s ↦ ∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T s τ * g τ)
        (Set.Icc 0 T) T = 0 := by
  have h2 : (1 + δ₂ : ℝ) ≠ 0 := by positivity
  rw [derivWithin_integral_greenZero_mul hT hδ₁ hδ₂ hg ⟨le_rfl, hT.le⟩,
    derivWithin_integral_greenZero_mul hT hδ₁ hδ₂ hg ⟨hT.le, le_rfl⟩,
    intervalIntegral.integral_same]
  field_simp [h2]; ring

/-- $C^2[0, T]$ regularity of the inhomogeneous zero-mode nonlocal BVP Green's formula. -/
theorem contDiffOn_two_greenZero_bvp_sol {δ₁ δ₂ T : ℝ} (hT : 0 < T)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (c₁ c₂ : ℝ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    ContDiffOn ℝ 2 (fun t ↦ c₁ / (1 + δ₁) +
      (t - δ₁ * (T - t)) / ((1 + δ₁) * (1 + δ₂)) * c₂ +
      ∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T t τ * g τ) (Set.Icc 0 T) := by
  have haff : ContDiff ℝ 2 (fun t ↦ c₁ / (1 + δ₁) +
      (t - δ₁ * (T - t)) / ((1 + δ₁) * (1 + δ₂)) * c₂) := by fun_prop
  exact haff.contDiffOn.add (contDiffOn_two_integral_greenZero_mul hT hδ₁ hδ₂ hg)

/-- First derivative within $[0, T]$ of the inhomogeneous zero-mode nonlocal BVP Green's
formula. -/
theorem derivWithin_greenZero_bvp_sol {δ₁ δ₂ T : ℝ} (hT : 0 < T)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (c₁ c₂ : ℝ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    derivWithin (fun s ↦ c₁ / (1 + δ₁) +
      (s - δ₁ * (T - s)) / ((1 + δ₁) * (1 + δ₂)) * c₂ +
      ∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T s τ * g τ) (Set.Icc 0 T) t =
      c₂ / (1 + δ₂) - (δ₂ / (1 + δ₂)) * (∫ τ in (0 : ℝ)..T, g τ) + ∫ τ in (0 : ℝ)..t, g τ := by
  have h1 : (1 + δ₁ : ℝ) ≠ 0 := by positivity
  have h2 : (1 + δ₂ : ℝ) ≠ 0 := by positivity
  have haff : HasDerivWithinAt (fun s ↦ c₁ / (1 + δ₁) +
      (s - δ₁ * (T - s)) / ((1 + δ₁) * (1 + δ₂)) * c₂) (c₂ / (1 + δ₂)) (Set.Icc 0 T) t := by
    have hd : HasDerivAt (fun s ↦ c₁ / (1 + δ₁) +
        (s - δ₁ * (T - s)) / ((1 + δ₁) * (1 + δ₂)) * c₂)
        ((1 - δ₁ * (-1)) / ((1 + δ₁) * (1 + δ₂)) * c₂) t := by
      simpa using (((hasDerivAt_id t).sub (((hasDerivAt_const t T).sub (hasDerivAt_id t)
        ).const_mul δ₁)).div_const ((1 + δ₁) * (1 + δ₂)) |>.mul_const c₂).const_add
        (c₁ / (1 + δ₁))
    refine hd.hasDerivWithinAt.congr_deriv ?_
    field_simp [h1, h2]; ring
  have htot : HasDerivWithinAt (fun s ↦ c₁ / (1 + δ₁) +
      (s - δ₁ * (T - s)) / ((1 + δ₁) * (1 + δ₂)) * c₂ +
      ∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T s τ * g τ) _ (Set.Icc 0 T) t :=
    (haff.add (hasDerivWithinAt_integral_greenZero_mul hT.le hδ₁ hδ₂ hg ht)).congr
      (fun _ _ ↦ rfl) rfl
  rw [htot.derivWithin (uniqueDiffOn_Icc hT t ht)]; ring

/-- Second derivative within $[0, T]$ of the inhomogeneous zero-mode nonlocal BVP Green's
formula. -/
theorem iteratedDerivWithin_two_greenZero_bvp_sol {δ₁ δ₂ T : ℝ} (hT : 0 < T)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (c₁ c₂ : ℝ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    iteratedDerivWithin 2 (fun s ↦ c₁ / (1 + δ₁) +
      (s - δ₁ * (T - s)) / ((1 + δ₁) * (1 + δ₂)) * c₂ +
      ∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T s τ * g τ) (Set.Icc 0 T) t = g t := by
  have hsT : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) T) := uniqueDiffOn_Icc hT
  let aff : ℝ → ℝ := fun s ↦ c₁ / (1 + δ₁) + (s - δ₁ * (T - s)) / ((1 + δ₁) * (1 + δ₂)) * c₂
  let w : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T s τ * g τ
  have haffC2 : ContDiff ℝ 2 aff := by dsimp [aff]; fun_prop
  have hwC2 : ContDiffOn ℝ 2 w (Set.Icc 0 T) :=
    contDiffOn_two_integral_greenZero_mul hT hδ₁ hδ₂ hg
  change iteratedDerivWithin 2 (fun s ↦ aff s + w s) (Set.Icc 0 T) t = g t
  rw [iteratedDerivWithin_fun_add ht hsT (haffC2.contDiffOn t ht) (hwC2 t ht),
    iteratedDerivWithin_eq_iteratedDeriv hsT haffC2.contDiffAt ht,
    iteratedDerivWithin_two_integral_greenZero_mul hT hδ₁ hδ₂ hg ht]
  have haff0 : iteratedDeriv 2 aff t = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv aff = fun _ ↦ (1 + δ₁) / ((1 + δ₁) * (1 + δ₂)) * c₂ := by
      ext s
      have hd : HasDerivAt aff ((1 - δ₁ * (-1)) / ((1 + δ₁) * (1 + δ₂)) * c₂) s := by
        dsimp [aff]
        simpa using (((hasDerivAt_id s).sub (((hasDerivAt_const s T).sub (hasDerivAt_id s)
          ).const_mul δ₁)).div_const ((1 + δ₁) * (1 + δ₂)) |>.mul_const c₂).const_add
          (c₁ / (1 + δ₁))
      rw [hd.deriv]; ring
    rw [hd1, deriv_const]
  rw [haff0, zero_add]

/-- Nonlocal value boundary condition $y(0) + \delta_1 y(T) = c_1$ for the zero-mode Green's
formula. -/
theorem greenZero_bvp_sol_bc_val {δ₁ δ₂ T : ℝ} (hT : 0 ≤ T)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (c₁ c₂ : ℝ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    let y := fun s ↦ c₁ / (1 + δ₁) + (s - δ₁ * (T - s)) / ((1 + δ₁) * (1 + δ₂)) * c₂ +
      ∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T s τ * g τ
    y 0 + δ₁ * y T = c₁ := by
  have h1 : (1 + δ₁ : ℝ) ≠ 0 := by positivity
  have h2 : (1 + δ₂ : ℝ) ≠ 0 := by positivity
  have hw := integral_greenZero_mul_bc_val hT hδ₁ hδ₂ hg
  dsimp only
  have hsplit :
      (c₁ / (1 + δ₁) + (0 - δ₁ * (T - 0)) / ((1 + δ₁) * (1 + δ₂)) * c₂ +
          ∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T 0 τ * g τ) +
        δ₁ * (c₁ / (1 + δ₁) + (T - δ₁ * (T - T)) / ((1 + δ₁) * (1 + δ₂)) * c₂ +
          ∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T T τ * g τ) =
      (c₁ / (1 + δ₁) + (0 - δ₁ * (T - 0)) / ((1 + δ₁) * (1 + δ₂)) * c₂ +
        δ₁ * (c₁ / (1 + δ₁) + (T - δ₁ * (T - T)) / ((1 + δ₁) * (1 + δ₂)) * c₂)) +
      ((∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T 0 τ * g τ) +
        δ₁ * (∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T T τ * g τ)) := by ring
  rw [hsplit, hw, add_zero]
  field_simp [h1, h2]; ring

/-- Nonlocal derivative boundary condition $y'(0) + \delta_2 y'(T) = c_2$ for the zero-mode
Green's formula. -/
theorem greenZero_bvp_sol_bc_deriv {δ₁ δ₂ T : ℝ} (hT : 0 < T)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (c₁ c₂ : ℝ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    let y := fun s ↦ c₁ / (1 + δ₁) + (s - δ₁ * (T - s)) / ((1 + δ₁) * (1 + δ₂)) * c₂ +
      ∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T s τ * g τ
    derivWithin y (Set.Icc 0 T) 0 + δ₂ * derivWithin y (Set.Icc 0 T) T = c₂ := by
  have h2 : (1 + δ₂ : ℝ) ≠ 0 := by positivity
  dsimp only
  rw [derivWithin_greenZero_bvp_sol hT hδ₁ hδ₂ c₁ c₂ hg ⟨le_rfl, hT.le⟩,
    derivWithin_greenZero_bvp_sol hT hδ₁ hδ₂ c₁ c₂ hg ⟨hT.le, le_rfl⟩,
    intervalIntegral.integral_same]
  field_simp [h2]; ring

/-- Forward solvability theorem for the zero-mode nonlocal ODE boundary value problem on
$[0, T]$. -/
theorem greenZero_bvp_forward {δ₁ δ₂ T : ℝ} (hT : 0 < T) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (c₁ c₂ : ℝ) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 T)) :
    let y := fun t ↦ c₁ / (1 + δ₁) + (t - δ₁ * (T - t)) / ((1 + δ₁) * (1 + δ₂)) * c₂ +
      ∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T t τ * g τ
    ContDiffOn ℝ 2 y (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, iteratedDerivWithin 2 y (Set.Icc 0 T) t = g t) ∧
      y 0 + δ₁ * y T = c₁ ∧
      derivWithin y (Set.Icc 0 T) 0 + δ₂ * derivWithin y (Set.Icc 0 T) T = c₂ :=
  ⟨contDiffOn_two_greenZero_bvp_sol hT hδ₁ hδ₂ c₁ c₂ hg,
    fun _ ht ↦ iteratedDerivWithin_two_greenZero_bvp_sol hT hδ₁ hδ₂ c₁ c₂ hg ht,
    greenZero_bvp_sol_bc_val hT.le hδ₁ hδ₂ c₁ c₂ hg,
    greenZero_bvp_sol_bc_deriv hT hδ₁ hδ₂ c₁ c₂ hg⟩

/-- Converse Green's representation: any $C^2[0, T]$ solution of $y''(t) = g(t)$ with
$y(0) + \delta_1 y(T) = c_1$ and $y'(0) + \delta_2 y'(T) = c_2$ is given by the zero-mode Green's
formula on $[0, T]$. -/
theorem eq_greenZero_bvp_sol_of_nonlocal_ode {δ₁ δ₂ T c₁ c₂ : ℝ} (hT : 0 < T)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) {y g : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y (Set.Icc 0 T)) (hg : ContinuousOn g (Set.Icc 0 T))
    (hode : ∀ t ∈ Set.Icc 0 T, iteratedDerivWithin 2 y (Set.Icc 0 T) t = g t)
    (hbc1 : y 0 + δ₁ * y T = c₁)
    (hbc2 : derivWithin y (Set.Icc 0 T) 0 + δ₂ * derivWithin y (Set.Icc 0 T) T = c₂)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    y t = c₁ / (1 + δ₁) + (t - δ₁ * (T - t)) / ((1 + δ₁) * (1 + δ₂)) * c₂ +
      ∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T t τ * g τ := by
  have hsT : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) T) := uniqueDiffOn_Icc hT
  let S : ℝ → ℝ := fun s ↦ c₁ / (1 + δ₁) + (s - δ₁ * (T - s)) / ((1 + δ₁) * (1 + δ₂)) * c₂ +
    ∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T s τ * g τ
  obtain ⟨hSC2, hSode, hSbc1, hSbc2⟩ := greenZero_bvp_forward hT hδ₁ hδ₂ c₁ c₂ hg
  let d : ℝ → ℝ := y - S
  have hdC2 : ContDiffOn ℝ 2 d (Set.Icc 0 T) := hy.sub hSC2
  have hd2_zero : ∀ s ∈ Set.Icc (0 : ℝ) T, iteratedDerivWithin 2 d (Set.Icc 0 T) s = 0 := by
    intro s hs
    rw [iteratedDerivWithin_sub hs hsT (hy s hs) (hSC2 s hs), hode s hs, hSode s hs, sub_self]
  have hd1_diff : DifferentiableOn ℝ (derivWithin d (Set.Icc 0 T)) (Set.Icc 0 T) := by
    simpa only [iteratedDerivWithin_one] using
      hdC2.differentiableOn_iteratedDerivWithin (by norm_num : ((1 : ℕ) : WithTop ℕ∞) < 2) hsT
  have hd1_const : ∀ s ∈ Set.Icc (0 : ℝ) T,
      derivWithin d (Set.Icc 0 T) s = derivWithin d (Set.Icc 0 T) 0 := by
    refine fun s hs ↦ eq_const_of_hasDerivWithinAt_zero_Icc (fun r hr ↦ ?_) hs ⟨le_rfl, hT.le⟩
    have hdr := (hd1_diff r hr).hasDerivWithinAt
    have heq : derivWithin (derivWithin d (Set.Icc 0 T)) (Set.Icc 0 T) r = 0 := by
      rw [← iteratedDerivWithin_one (s := Set.Icc 0 T) (f := d), ← iteratedDerivWithin_succ]
      exact hd2_zero r hr
    rwa [heq] at hdr
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hT_mem : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  have hy_diff : DifferentiableOn ℝ y (Set.Icc 0 T) :=
    (hy.of_le (by norm_num)).differentiableOn one_ne_zero
  have hS_diff : DifferentiableOn ℝ S (Set.Icc 0 T) :=
    (hSC2.of_le (by norm_num)).differentiableOn one_ne_zero
  have hd_bc2 : derivWithin d (Set.Icc 0 T) 0 + δ₂ * derivWithin d (Set.Icc 0 T) T = 0 := by
    have hd0 : derivWithin d (Set.Icc 0 T) 0 =
        derivWithin y (Set.Icc 0 T) 0 - derivWithin S (Set.Icc 0 T) 0 :=
      ((hy_diff 0 h0_mem).hasDerivWithinAt.sub (hS_diff 0 h0_mem).hasDerivWithinAt).derivWithin
        (hsT 0 h0_mem)
    have hdT : derivWithin d (Set.Icc 0 T) T =
        derivWithin y (Set.Icc 0 T) T - derivWithin S (Set.Icc 0 T) T :=
      ((hy_diff T hT_mem).hasDerivWithinAt.sub (hS_diff T hT_mem).hasDerivWithinAt).derivWithin
        (hsT T hT_mem)
    rw [hd0, hdT]; linarith [hbc2, hSbc2]
  rw [hd1_const T hT_mem] at hd_bc2
  have hd1_zero : derivWithin d (Set.Icc 0 T) 0 = 0 := by nlinarith
  have hd_diff : DifferentiableOn ℝ d (Set.Icc 0 T) :=
    (hdC2.of_le (by norm_num)).differentiableOn one_ne_zero
  have hd_const : ∀ s ∈ Set.Icc (0 : ℝ) T, d s = d 0 := by
    refine fun s hs ↦ eq_const_of_hasDerivWithinAt_zero_Icc (fun r hr ↦ ?_) hs h0_mem
    have hdr := (hd_diff r hr).hasDerivWithinAt
    rwa [hd1_const r hr, hd1_zero] at hdr
  have hd_bc1 : d 0 + δ₁ * d T = 0 := by
    change (y 0 - S 0) + δ₁ * (y T - S T) = 0; linarith [hbc1, hSbc1]
  rw [hd_const T hT_mem] at hd_bc1
  have hd0_zero : d 0 = 0 := by nlinarith
  exact sub_eq_zero.mp ((hd_const t ht).trans hd0_zero)

/-- Homogeneous nonlocal ODE uniqueness: if $y \in C^2[0, T]$ solves $y''(t) = a(t) y(t)$ with
$y(0) + \delta_1 y(T) = 0$, $y'(0) + \delta_2 y'(T) = 0$, and contraction factor strictly below
$1$, then $y$ vanishes identically on $[0, T]$. -/
theorem eq_zero_of_nonlocal_ode {δ₁ δ₂ T : ℝ} (hT : 0 < T) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    {a y : ℝ → ℝ} (ha : ContinuousOn a (Set.Icc 0 T)) (hy : ContDiffOn ℝ 2 y (Set.Icc 0 T))
    (hode : ∀ t ∈ Set.Icc 0 T, iteratedDerivWithin 2 y (Set.Icc 0 T) t = a t * y t)
    (hbc1 : y 0 + δ₁ * y T = 0)
    (hbc2 : derivWithin y (Set.Icc 0 T) 0 + δ₂ * derivWithin y (Set.Icc 0 T) T = 0)
    (hsmall : (1 + 2 * δ₁ + 3 * δ₂ + δ₁ * δ₂) * T ^ 2 / (2 * (1 + δ₁) * (1 + δ₂)) *
      supNormIcc T a < 1) :
    ∀ t ∈ Set.Icc 0 T, y t = 0 := by
  let κ : ℝ := (1 + 2 * δ₁ + 3 * δ₂ + δ₁ * δ₂) * T ^ 2 / (2 * (1 + δ₁) * (1 + δ₂)) *
    supNormIcc T a
  have hκ_nn : 0 ≤ κ := mul_nonneg (by positivity) (supNormIcc_nonneg T a)
  have hy_cont : ContinuousOn y (Set.Icc 0 T) := hy.continuousOn
  have hay_cont : ContinuousOn (fun τ ↦ a τ * y τ) (Set.Icc 0 T) := ha.mul hy_cont
  have hay_norm : supNormIcc T (fun τ ↦ a τ * y τ) ≤ supNormIcc T a * supNormIcc T y := by
    refine (supNormIcc_le_iff hay_cont (mul_nonneg (supNormIcc_nonneg T a)
      (supNormIcc_nonneg T y))).mpr fun τ hτ ↦ ?_
    rw [abs_mul]
    exact mul_le_mul (abs_le_supNormIcc ha hτ) (abs_le_supNormIcc hy_cont hτ)
      (abs_nonneg _) (supNormIcc_nonneg T a)
  have hpt : ∀ t ∈ Set.Icc 0 T, |y t| ≤ κ * supNormIcc T y := by
    intro t ht
    have hrep := eq_greenZero_bvp_sol_of_nonlocal_ode hT hδ₁ hδ₂ hy hay_cont hode hbc1 hbc2 ht
    simp only [zero_div, mul_zero, zero_add] at hrep
    rw [hrep]
    calc
      |∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T t τ * (a τ * y τ)|
        ≤ (1 + 2 * δ₁ + 3 * δ₂ + δ₁ * δ₂) * T ^ 2 / (2 * (1 + δ₁) * (1 + δ₂)) *
            supNormIcc T (fun τ ↦ a τ * y τ) :=
          abs_integral_greenZero_mul_le_supNormIcc hδ₁ hδ₂ hay_cont ht
      _ ≤ (1 + 2 * δ₁ + 3 * δ₂ + δ₁ * δ₂) * T ^ 2 / (2 * (1 + δ₁) * (1 + δ₂)) *
            (supNormIcc T a * supNormIcc T y) :=
          mul_le_mul_of_nonneg_left hay_norm (by positivity)
      _ = κ * supNormIcc T y := by dsimp [κ]; ring
  have hsup_le : supNormIcc T y ≤ κ * supNormIcc T y :=
    (supNormIcc_le_iff hy_cont (mul_nonneg hκ_nn (supNormIcc_nonneg T y))).mpr hpt
  have hsup_zero : supNormIcc T y ≤ 0 := by
    have hnn := supNormIcc_nonneg T y
    nlinarith [hsmall]
  intro t ht
  exact abs_nonpos_iff.mp ((abs_le_supNormIcc hy_cont ht).trans hsup_zero)

/-! ### 5. Equivalence Between Classical and Auxiliary Inverse Boundary Value Problems -/

/-- Every classical solution `(u, a)` of the original nonlocal inverse boundary value problem is a
classical solution of the auxiliary inverse boundary value problem. -/
theorem auxiliarySolution_of_classicalSolution {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ}
    {f u : ℝ → ℝ → ℝ} {a : ℝ → ℝ} (hT : 0 < T)
    (hf : ContinuousOn (Function.uncurry f) (rectDomain T))
    (hcompat : CompatibilityConditions T δ₁ δ₂ φ ψ h f)
    (hsol : IsClassicalSolution T δ₁ δ₂ β φ ψ h f u a) :
    IsAuxiliarySolution T δ₁ δ₂ β φ ψ h f u a := by
  rcases isClassicalSolution_iff.mp hsol with ⟨huC2, ha, hpde, hinit, hb0, hmean, hover⟩
  rcases isClassicalSpaceTimeC2_iff.mp huC2 with ⟨hu_cont, hu_xC2, _, _, huxx_cont, _, hutt_cont⟩
  rcases compatibilityConditions_iff.mp hcompat with ⟨hf_mean, _, _, _, _⟩
  refine isAuxiliarySolution_iff.mpr ⟨huC2, ha, hpde, hinit, hb0, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hutt_int := intervalIntegrable_unit_of_rect
      (fun x s ↦ iteratedDerivWithin 2 (fun τ ↦ u x τ) (Set.Icc 0 T) s) hutt_cont ht
    have huxx_int := intervalIntegrable_unit_of_rect
      (fun x s ↦ iteratedDerivWithin 2 (fun y ↦ u y s) (Set.Icc 0 1) x) huxx_cont ht
    have hu_int := intervalIntegrable_unit_of_rect u hu_cont ht
    have hf_int := intervalIntegrable_unit_of_rect f hf ht
    have hcongr_pde : Set.EqOn
        (fun x ↦ iteratedDerivWithin 2 (fun s ↦ u x s) (Set.Icc 0 T) t -
          iteratedDerivWithin 2 (fun y ↦ u y t) (Set.Icc 0 1) x)
        (fun x ↦ a t * u x t + f x t) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]; exact fun x hx ↦ hpde x hx t ht
    have hint_eq := intervalIntegral.integral_congr (μ := volume) hcongr_pde
    rw [intervalIntegral.integral_sub hutt_int huxx_int,
      intervalIntegral.integral_add (hu_int.const_mul (a t)) hf_int,
      intervalIntegral.integral_const_mul, hmean t ht, hf_mean t ht, mul_zero, zero_add]
      at hint_eq
    have hutt_mean : ∫ x in (0 : ℝ)..1,
        iteratedDerivWithin 2 (fun s ↦ u x s) (Set.Icc 0 T) t = 0 := by
      rw [← iteratedDerivWithin_two_integral_unit hT huC2 ht,
        iteratedDerivWithin_congr (f := fun s ↦ ∫ x in (0 : ℝ)..1, u x s) (g := fun _ ↦ 0)
          (fun s hs ↦ hmean s hs) ht]
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hT) contDiffAt_const ht,
        iteratedDeriv_succ, iteratedDeriv_one, deriv_const', deriv_const]
    rw [hutt_mean, integral_iteratedDerivWithin_two_unit (hu_xC2 t ht)] at hint_eq
    linarith
  · have hhalf : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
    have hh_eq : iteratedDerivWithin 2 h (Set.Icc 0 T) t =
        iteratedDerivWithin 2 (fun s ↦ u (1 / 2) s) (Set.Icc 0 T) t :=
      iteratedDerivWithin_congr (fun s hs ↦ (hover s hs).symm) ht
    rw [hh_eq, ← hover t ht]
    exact hpde (1 / 2) hhalf t ht

/-- Under the smallness bound on $\|a\|_{C[0, T]}$, every solution `(u, a)` of the auxiliary
inverse boundary value problem is a classical solution of the original nonlocal inverse boundary
value problem. -/
theorem classicalSolution_of_auxiliarySolution {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ}
    {f u : ℝ → ℝ → ℝ} {a : ℝ → ℝ} (hT : 0 < T) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hh : CondC5 T h) (hf : ContinuousOn (Function.uncurry f) (rectDomain T))
    (hcompat : CompatibilityConditions T δ₁ δ₂ φ ψ h f)
    (hsmall : (1 + 2 * δ₁ + 3 * δ₂ + δ₁ * δ₂) * T ^ 2 / (2 * (1 + δ₁) * (1 + δ₂)) *
      supNormIcc T a < 1)
    (haux : IsAuxiliarySolution T δ₁ δ₂ β φ ψ h f u a) :
    IsClassicalSolution T δ₁ δ₂ β φ ψ h f u a := by
  have hsT : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) T) := uniqueDiffOn_Icc hT
  rcases isAuxiliarySolution_iff.mp haux with ⟨huC2, ha, hpde, hinit, hb0, hux01, haux_over⟩
  rcases isClassicalSpaceTimeC2_iff.mp huC2 with
    ⟨hu_cont, hu_xC2, hu_tC2, _, huxx_cont, hut_cont, _⟩
  rcases compatibilityConditions_iff.mp hcompat with
    ⟨hf_mean, hφ_mean, hψ_mean, hh_bc1, hh_bc2⟩
  rcases condC5_iff.mp hh with ⟨hhC2, _⟩
  refine isClassicalSolution_iff.mpr ⟨huC2, ha, hpde, hinit, hb0, ?_, ?_⟩
  · let y : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..1, u x t
    have hyC2 : ContDiffOn ℝ 2 y (Set.Icc 0 T) := contDiffOn_two_integral_unit hT huC2
    have hy_ode : ∀ t ∈ Set.Icc 0 T, iteratedDerivWithin 2 y (Set.Icc 0 T) t = a t * y t := by
      intro t ht
      rw [iteratedDerivWithin_two_integral_unit hT huC2 ht]
      have huxx_int := intervalIntegrable_unit_of_rect
        (fun x s ↦ iteratedDerivWithin 2 (fun r ↦ u r s) (Set.Icc 0 1) x) huxx_cont ht
      have hu_int := intervalIntegrable_unit_of_rect u hu_cont ht
      have hf_int := intervalIntegrable_unit_of_rect f hf ht
      have hcongr : Set.EqOn
          (fun x ↦ iteratedDerivWithin 2 (fun s ↦ u x s) (Set.Icc 0 T) t)
          (fun x ↦ iteratedDerivWithin 2 (fun r ↦ u r t) (Set.Icc 0 1) x +
            (a t * u x t + f x t)) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]; intro x hx; dsimp only; linarith [hpde x hx t ht]
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_add huxx_int ((hu_int.const_mul (a t)).add hf_int),
        intervalIntegral.integral_add (hu_int.const_mul (a t)) hf_int,
        intervalIntegral.integral_const_mul,
        integral_iteratedDerivWithin_two_unit (hu_xC2 t ht),
        hux01 t ht, hf_mean t ht]
      dsimp [y]; ring
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
    have hT_mem : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
    have hy_bc1 : y 0 + δ₁ * y T = 0 := by
      have hu0_int := intervalIntegrable_unit_of_rect u hu_cont h0_mem
      have huT_int := intervalIntegrable_unit_of_rect u hu_cont hT_mem
      dsimp [y]
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add hu0_int (huT_int.const_mul δ₁)]
      have hcongr : Set.EqOn (fun x ↦ u x 0 + δ₁ * u x T) φ (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]; exact fun x hx ↦ (hinit x hx).1
      rw [intervalIntegral.integral_congr hcongr, hφ_mean]
    have hy_bc2 : derivWithin y (Set.Icc 0 T) 0 + δ₂ * derivWithin y (Set.Icc 0 T) T = 0 := by
      rw [derivWithin_integral_unit hT huC2 h0_mem, derivWithin_integral_unit hT huC2 hT_mem]
      have hut0_int := intervalIntegrable_unit_of_rect
        (fun x s ↦ derivWithin (fun τ ↦ u x τ) (Set.Icc 0 T) s) hut_cont h0_mem
      have hutT_int := intervalIntegrable_unit_of_rect
        (fun x s ↦ derivWithin (fun τ ↦ u x τ) (Set.Icc 0 T) s) hut_cont hT_mem
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add hut0_int (hutT_int.const_mul δ₂)]
      have hcongr : Set.EqOn
          (fun x ↦ derivWithin (fun s ↦ u x s) (Set.Icc 0 T) 0 +
            δ₂ * derivWithin (fun s ↦ u x s) (Set.Icc 0 T) T) ψ (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]; exact fun x hx ↦ (hinit x hx).2
      rw [intervalIntegral.integral_congr hcongr, hψ_mean]
    exact eq_zero_of_nonlocal_ode hT hδ₁ hδ₂ ha hyC2 hy_ode hy_bc1 hy_bc2 hsmall
  · have hhalf : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
    let uHalf : ℝ → ℝ := fun t ↦ u (1 / 2) t
    let z : ℝ → ℝ := uHalf - h
    have huHalfC2 : ContDiffOn ℝ 2 uHalf (Set.Icc 0 T) := hu_tC2 (1 / 2) hhalf
    have hzC2 : ContDiffOn ℝ 2 z (Set.Icc 0 T) := huHalfC2.sub hhC2
    have hz_ode : ∀ t ∈ Set.Icc 0 T, iteratedDerivWithin 2 z (Set.Icc 0 T) t = a t * z t := by
      intro t ht
      rw [iteratedDerivWithin_sub ht hsT (huHalfC2 t ht) (hhC2 t ht)]
      have hpde_half := hpde (1 / 2) hhalf t ht
      have haux_half := haux_over t ht
      change iteratedDerivWithin 2 uHalf (Set.Icc 0 T) t -
        iteratedDerivWithin 2 h (Set.Icc 0 T) t = a t * (uHalf t - h t)
      dsimp only [uHalf]
      linarith
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
    have hT_mem : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
    have hz_bc1 : z 0 + δ₁ * z T = 0 := by
      change (u (1 / 2) 0 - h 0) + δ₁ * (u (1 / 2) T - h T) = 0
      linarith [(hinit (1 / 2) hhalf).1, hh_bc1]
    have hz_bc2 : derivWithin z (Set.Icc 0 T) 0 + δ₂ * derivWithin z (Set.Icc 0 T) T = 0 := by
      have huHalf_diff : DifferentiableOn ℝ uHalf (Set.Icc 0 T) :=
        (huHalfC2.of_le (by norm_num)).differentiableOn one_ne_zero
      have hh_diff : DifferentiableOn ℝ h (Set.Icc 0 T) :=
        (hhC2.of_le (by norm_num)).differentiableOn one_ne_zero
      have hz0 : derivWithin z (Set.Icc 0 T) 0 =
          derivWithin uHalf (Set.Icc 0 T) 0 - derivWithin h (Set.Icc 0 T) 0 :=
        ((huHalf_diff 0 h0_mem).hasDerivWithinAt.sub
          (hh_diff 0 h0_mem).hasDerivWithinAt).derivWithin (hsT 0 h0_mem)
      have hzT : derivWithin z (Set.Icc 0 T) T =
          derivWithin uHalf (Set.Icc 0 T) T - derivWithin h (Set.Icc 0 T) T :=
        ((huHalf_diff T hT_mem).hasDerivWithinAt.sub
          (hh_diff T hT_mem).hasDerivWithinAt).derivWithin (hsT T hT_mem)
      rw [hz0, hzT]
      dsimp only [uHalf]
      linarith [(hinit (1 / 2) hhalf).2, hh_bc2]
    have hz_zero := eq_zero_of_nonlocal_ode hT hδ₁ hδ₂ ha hzC2 hz_ode hz_bc1 hz_bc2 hsmall
    intro t ht
    exact sub_eq_zero.mp (hz_zero t ht)

/-- Combined equivalence theorem between classical solutions of the original nonlocal inverse
boundary value problem and solutions of the auxiliary inverse boundary value problem
(generalizing the explicit continuity assumptions on $\varphi, \psi$, which follow from
`IsClassicalSpaceTimeC2` and the nonlocal initial conditions). -/
theorem theorem1_equivalence {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ}
    {f u : ℝ → ℝ → ℝ} {a : ℝ → ℝ} (hT : 0 < T) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hh : CondC5 T h) (hf : ContinuousOn (Function.uncurry f) (rectDomain T))
    (hcompat : CompatibilityConditions T δ₁ δ₂ φ ψ h f) :
    (IsClassicalSolution T δ₁ δ₂ β φ ψ h f u a → IsAuxiliarySolution T δ₁ δ₂ β φ ψ h f u a) ∧
      ((1 + 2 * δ₁ + 3 * δ₂ + δ₁ * δ₂) * T ^ 2 / (2 * (1 + δ₁) * (1 + δ₂)) *
        supNormIcc T a < 1 →
        IsAuxiliarySolution T δ₁ δ₂ β φ ψ h f u a →
        IsClassicalSolution T δ₁ δ₂ β φ ψ h f u a) :=
  ⟨auxiliarySolution_of_classicalSolution hT hf hcompat,
    fun hsmall ↦ classicalSolution_of_auxiliarySolution hT hδ₁ hδ₂ hh hf hcompat hsmall⟩

end Papers.arxiv_2110_15578
