module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Kryński, "The Schwarzian
   derivative and Euler--Lagrange equations", arXiv:2112.08712 (v1),
   https://arxiv.org/abs/2112.08712, DOI: https://doi.org/10.1016/j.geomphys.2022.104665.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_08712.EulerLagrange

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# General Solutions and Sturm–Liouville Reduction of the Fourth-Order Schwarzian Equation

This module formalizes Proposition 2.3 and its second-order linear ODE reduction in §2.2 of
Wojciech Kryński, *The Schwarzian derivative and Euler–Lagrange equations* (`arXiv:2112.08712v1`)
under standard Lean axioms.

## Main declarations

- `schwarzian_div_of_secondOrder_linear`, `exists_secondOrder_linear_pair_of_const_schwarzian`:
  Sturm–Liouville / Hill bridge between $\psi'' = -k \psi$ and $S(\psi_1 / \psi_2) = 2 k$.
- `moebiusExpCurve`, `moebiusLinCurve`, `moebiusTanCurve`, `moebiusTrigCurve`,
  `moebiusTrigCurve_eq_moebiusTanCurve`: Möbius solution families and trigonometric-tangent bridge.
- `schwarzian_moebiusExpCurve`, `satisfiesEulerLagrange4At_moebiusExpCurve`,
  `schwarzian_moebiusLinCurve`, `satisfiesEulerLagrange4At_moebiusLinCurve`,
  `schwarzian_moebiusTanCurve`, `satisfiesEulerLagrange4At_moebiusTanCurve`,
  `schwarzian_moebiusTrigCurve`, `satisfiesEulerLagrange4At_moebiusTrigCurve`: forward smoothness,
  nonvanishing derivative, Schwarzian evaluation, and Euler–Lagrange criticality (with $\sqrt{c}$,
  $2\sqrt{c}$, $\sqrt{2 c}$, and $\sqrt{c / 2}$ specializations).
- `general_solution_eulerLagrange4_classification`, `general_solution_eulerLagrange4_trichotomy`:
  complete classification and trichotomy of $C^4$ regular solutions on open convex intervals.
- `printedLine148_det_counterexample_const`, `printedLine148_det_counterexample_id_omitted`,
  `printedLine143_145_schwarzian_scale_counterexample`: smooth witnesses for printed conventions.

## Source correspondence

- §2.2, Proof of Proposition 2.3 (`lines 150–160`): `schwarzian_div_of_secondOrder_linear`,
  `exists_secondOrder_linear_pair_of_const_schwarzian`.
- §2.2, Proposition 2.3 (`\eqref{eq_solution}`, `lines 138–149`):
  `moebiusExpCurve`, `moebiusLinCurve`, `moebiusTanCurve`, `moebiusTrigCurve`,
  `moebiusTrigCurve_eq_moebiusTanCurve`, forward verification theorems,
  `general_solution_eulerLagrange4_classification`, `general_solution_eulerLagrange4_trichotomy`.

## Formalization Notes

In `main.tex` (`arXiv:2112.08712v1`, §2.2, Proposition 2.3):
- Line 148 writes $A B - C D \ne 0$ in place of $A D - B C \ne 0$: $(2, 2, 1, 1)$ gives a constant
  curve with $u' = 0$ (`printedLine148_det_counterexample_const`), whereas $u(t) = t$ is omitted
  (`printedLine148_det_counterexample_id_omitted`).
- Lines 143, 145, and 157 omit $1/2$ in $\psi'' = -(S(u) / 2) \psi$: for $c > 0$, exponent
  $2\sqrt{c}\,t$ gives $S(u) = -2 c$ (attaining $-c$ at $\sqrt{2 c}\,t$) and frequency $\sqrt{c}$
  gives $S(u) = 2 c$ (attaining $c$ at $\sqrt{c / 2}$), witnessed at $c = 1$ by
  `printedLine143_145_schwarzian_scale_counterexample`; `moebiusTrigCurve` also extends across
  zeros of $\cos(\omega t)$ where $C \sin(\omega t) + D \cos(\omega t) \ne 0$.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2112_08712

section SturmLiouvilleBridge

private lemma contDiffAt_iteratedDeriv {f : ℝ → ℝ} {t : ℝ} {n k m : ℕ}
    (hf : ContDiffAt ℝ (n : WithTop ℕ∞) f t) (hkm : k + m ≤ n) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (iteratedDeriv k f) t := by
  induction k generalizing f n with
  | zero => simpa using hf.of_le (Nat.cast_le.mpr (by omega))
  | succ k ih =>
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); rw [iteratedDeriv_succ']
    exact ih (n := n') (hf.derivWithin (m := (n' : WithTop ℕ∞)) (by exact_mod_cast le_rfl))
      (by omega)

private lemma hasDerivAt_iteratedDeriv {f : ℝ → ℝ} {t : ℝ} {n k : ℕ}
    (hf : ContDiffAt ℝ (n : WithTop ℕ∞) f t) (hk : k + 1 ≤ n) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
  rw [iteratedDeriv_succ]
  exact ((contDiffAt_iteratedDeriv hf hk).differentiableAt (by norm_num)).hasDerivAt

private lemma hasDerivAt_deriv {f : ℝ → ℝ} {t : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ (n : WithTop ℕ∞) f t) (hn : 2 ≤ n) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
  simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv hf (k := 1) hn

/-- **Forward Sturm–Liouville / Hill bridge for the Schwarzian derivative**: if $\psi_1, \psi_2$
are $C^3$ at $t$, satisfy $\psi_1'' = -k \psi_1$ and $\psi_2'' = -k \psi_2$ near $t$, and satisfy
$\psi_2(t) \ne 0$ with Wronskian $\psi_1'(t) \psi_2(t) - \psi_1(t) \psi_2'(t) \ne 0$, then
$u = \psi_1 / \psi_2$ has $u'(t) \ne 0$ and $S(u)(t) = 2 k$. -/
theorem schwarzian_div_of_secondOrder_linear {ψ₁ ψ₂ : ℝ → ℝ} {k t : ℝ}
    (hψ₁ : ContDiffAt ℝ 3 ψ₁ t) (hψ₂ : ContDiffAt ℝ 3 ψ₂ t)
    (hode : ∀ᶠ τ in 𝓝 t,
      iteratedDeriv 2 ψ₁ τ = -k * ψ₁ τ ∧ iteratedDeriv 2 ψ₂ τ = -k * ψ₂ τ)
    (hψ₂_ne : ψ₂ t ≠ 0) (hW : deriv ψ₁ t * ψ₂ t - ψ₁ t * deriv ψ₂ t ≠ 0) :
    deriv (fun τ ↦ ψ₁ τ / ψ₂ τ) t ≠ 0 ∧
      Dynamics.schwarzian (fun τ ↦ ψ₁ τ / ψ₂ τ) t = 2 * k := by
  let W : ℝ → ℝ := fun τ ↦ deriv ψ₁ τ * ψ₂ τ - ψ₁ τ * deriv ψ₂ τ
  have hWt : W t ≠ 0 := hW
  have hev : ∀ᶠ τ in 𝓝 t, ContDiffAt ℝ 3 ψ₁ τ ∧ ContDiffAt ℝ 3 ψ₂ τ ∧ ψ₂ τ ≠ 0 ∧
      (iteratedDeriv 2 ψ₁ τ = -k * ψ₁ τ ∧ iteratedDeriv 2 ψ₂ τ = -k * ψ₂ τ) :=
    (hψ₁.eventually (by norm_num)).and <| (hψ₂.eventually (by norm_num)).and <|
      (hψ₂.continuousAt.eventually_ne hψ₂_ne).and hode
  have hW_deriv : ∀ τ, ContDiffAt ℝ 3 ψ₁ τ → ContDiffAt ℝ 3 ψ₂ τ →
      iteratedDeriv 2 ψ₁ τ = -k * ψ₁ τ → iteratedDeriv 2 ψ₂ τ = -k * ψ₂ τ →
      HasDerivAt W 0 τ := fun τ h₁ h₂ ho₁ ho₂ ↦ by
    have hd10 := (h₁.differentiableAt (by norm_num)).hasDerivAt
    have hd20 := (h₂.differentiableAt (by norm_num)).hasDerivAt
    have hd11 := (hasDerivAt_deriv h₁ (n := 3) (by norm_num)).congr_deriv ho₁
    have hd21 := (hasDerivAt_deriv h₂ (n := 3) (by norm_num)).congr_deriv ho₂
    exact ((hd11.fun_mul hd20).fun_sub (hd10.fun_mul hd21)).congr_deriv (by ring)
  have hd1_ev : deriv (fun τ ↦ ψ₁ τ / ψ₂ τ) =ᶠ[𝓝 t] fun τ ↦ W τ / ψ₂ τ ^ 2 :=
    hev.mono fun τ ⟨h₁, h₂, hne, _⟩ ↦
      (((h₁.differentiableAt (by norm_num)).hasDerivAt).fun_div
        ((h₂.differentiableAt (by norm_num)).hasDerivAt) hne).deriv
  have hd1_t : deriv (fun τ ↦ ψ₁ τ / ψ₂ τ) t = W t / ψ₂ t ^ 2 := hd1_ev.eq_of_nhds
  have hd2_ev : deriv (deriv (fun τ ↦ ψ₁ τ / ψ₂ τ)) =ᶠ[𝓝 t]
      fun τ ↦ -2 * W τ * deriv ψ₂ τ / ψ₂ τ ^ 3 :=
    hd1_ev.deriv.trans <| hev.mono fun τ ⟨h₁, h₂, hne, ho₁, ho₂⟩ ↦ by
      have hd20 := (h₂.differentiableAt (by norm_num)).hasDerivAt
      rw [((hW_deriv τ h₁ h₂ ho₁ ho₂).fun_div (hd20.fun_pow 2) (pow_ne_zero 2 hne)).deriv]
      push_cast; field_simp [hne]; ring
  have hd2_t : iteratedDeriv 2 (fun τ ↦ ψ₁ τ / ψ₂ τ) t = -2 * W t * deriv ψ₂ t / ψ₂ t ^ 3 := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]; exact hd2_ev.eq_of_nhds
  obtain ⟨ho₁_t, ho₂_t⟩ := hode.self_of_nhds
  have hd3_t : iteratedDeriv 3 (fun τ ↦ ψ₁ τ / ψ₂ τ) t =
      (2 * k * W t * ψ₂ t ^ 2 + 6 * W t * deriv ψ₂ t ^ 2) / ψ₂ t ^ 4 := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]; rw [hd2_ev.deriv_eq]
    have hd20 := (hψ₂.differentiableAt (by norm_num)).hasDerivAt
    have hd21 := (hasDerivAt_deriv hψ₂ (n := 3) (by norm_num)).congr_deriv ho₂_t
    rw [((((hW_deriv t hψ₁ hψ₂ ho₁_t ho₂_t).const_mul (-2)).fun_mul hd21).fun_div
      (hd20.fun_pow 3) (pow_ne_zero 3 hψ₂_ne)).deriv]
    push_cast; field_simp [hψ₂_ne]; ring
  refine ⟨hd1_t ▸ div_ne_zero hWt (pow_ne_zero 2 hψ₂_ne), ?_⟩
  rw [Dynamics.schwarzian_def, hd1_t, hd2_t, hd3_t]; field_simp [hWt, hψ₂_ne]; ring

private lemma exists_sign_deriv_pos_on_convex {I : Set ℝ} (hI_ne : I.Nonempty)
    (hI_conv : Convex ℝ I) {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 3 u t)
    (hp : ∀ t ∈ I, deriv u t ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ t ∈ I, 0 < σ * deriv u t := by
  obtain ⟨t₀, ht₀⟩ := hI_ne
  have hcont : ContinuousOn (deriv u) I := fun t ht ↦
    ((hu t ht).derivWithin (m := 2) (by norm_num)).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne (hp t₀ ht₀) with hneg | hpos
  · refine ⟨-1, Or.inr rfl, fun t ht ↦ ?_⟩
    rcases lt_or_gt_of_ne (hp t ht) with hlt | hgt
    · linarith
    · obtain ⟨z, hz, hzd⟩ := hI_conv.isPreconnected.intermediate_value₂ ht₀ ht hcont
        continuousOn_const hneg.le hgt.le
      exact (hp z hz hzd).elim
  · refine ⟨1, Or.inl rfl, fun t ht ↦ ?_⟩
    rcases lt_or_gt_of_ne (hp t ht) with hlt | hgt
    · obtain ⟨z, hz, hzd⟩ := hI_conv.isPreconnected.intermediate_value₂ ht ht₀ hcont
        continuousOn_const hlt.le hpos.le
      exact (hp z hz hzd).elim
    · linarith

/-- **Converse Sturm–Liouville / Hill representation of constant-Schwarzian curves**: on any
nonempty open convex set $I \subseteq \mathbb{R}$, if $u : \mathbb{R} \to \mathbb{R}$ is $C^3$ on
$I$ with $u'(t) \ne 0$ and $S(u)(t) = \kappa$ for all $t \in I$, then there exist $C^2$ functions
$\psi_1, \psi_2 : \mathbb{R} \to \mathbb{R}$ and $\sigma \in \{1, -1\}$ such that on $I$ one has
$\psi_2 > 0$, $u = \psi_1 / \psi_2$, $\psi_1' \psi_2 - \psi_1 \psi_2' = \sigma$, and
$\psi_i'' = -(\kappa / 2) \psi_i$ for $i = 1, 2$. -/
theorem exists_secondOrder_linear_pair_of_const_schwarzian {I : Set ℝ} (hI_ne : I.Nonempty)
    (hI_conv : Convex ℝ I) (hI_open : IsOpen I) {u : ℝ → ℝ} {κ : ℝ}
    (hu : ∀ t ∈ I, ContDiffAt ℝ 3 u t) (hp : ∀ t ∈ I, deriv u t ≠ 0)
    (hS : ∀ t ∈ I, Dynamics.schwarzian u t = κ) :
    ∃ (ψ₁ ψ₂ : ℝ → ℝ) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      ∀ t ∈ I, ContDiffAt ℝ 2 ψ₁ t ∧ ContDiffAt ℝ 2 ψ₂ t ∧ 0 < ψ₂ t ∧
        u t = ψ₁ t / ψ₂ t ∧ deriv ψ₁ t * ψ₂ t - ψ₁ t * deriv ψ₂ t = σ ∧
        iteratedDeriv 2 ψ₁ t = -(κ / 2) * ψ₁ t ∧ iteratedDeriv 2 ψ₂ t = -(κ / 2) * ψ₂ t := by
  obtain ⟨σ, hσ, hpos⟩ := exists_sign_deriv_pos_on_convex hI_ne hI_conv hu hp
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let ψ₂ : ℝ → ℝ := fun t ↦ (Real.sqrt (σ * deriv u t))⁻¹
  let ψ₁ : ℝ → ℝ := fun t ↦ u t * ψ₂ t
  have hψ₂_pos : ∀ τ ∈ I, 0 < ψ₂ τ := fun τ hτ ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hpos τ hτ))
  have hψ₂_cd : ∀ τ ∈ I, ContDiffAt ℝ 2 ψ₂ τ := fun τ hτ ↦
    ((contDiffAt_const.mul ((hu τ hτ).derivWithin (m := 2) (by norm_num))).sqrt
      (hpos τ hτ).ne').inv (Real.sqrt_pos.mpr (hpos τ hτ)).ne'
  have hd_ψ₂ : ∀ τ ∈ I,
      HasDerivAt ψ₂ (-iteratedDeriv 2 u τ / (2 * deriv u τ) * ψ₂ τ) τ := fun τ hτ ↦ by
    have hs_pos : 0 < Real.sqrt (σ * deriv u τ) := Real.sqrt_pos.mpr (hpos τ hτ)
    have hs_sq : Real.sqrt (σ * deriv u τ) ^ 2 = σ * deriv u τ := Real.sq_sqrt (hpos τ hτ).le
    refine ((((hasDerivAt_deriv (hu τ hτ) (n := 3) (by norm_num)).const_mul σ).sqrt
      (hpos τ hτ).ne').fun_inv hs_pos.ne').congr_deriv ?_
    rw [hs_sq]; dsimp only [ψ₂]; field_simp [hs_pos.ne', hp τ hτ, hσ_ne]
  have hd_ψ₁ : ∀ τ ∈ I,
      HasDerivAt ψ₁ (deriv u τ * ψ₂ τ + u τ * deriv ψ₂ τ) τ := fun τ hτ ↦ by
    rw [(hd_ψ₂ τ hτ).deriv]
    exact ((hu τ hτ).differentiableAt (by norm_num)).hasDerivAt.fun_mul (hd_ψ₂ τ hτ)
  refine ⟨ψ₁, ψ₂, σ, hσ, fun t ht ↦ ?_⟩
  have hψ₁_cd : ContDiffAt ℝ 2 ψ₁ t := ((hu t ht).of_le (by norm_num)).mul (hψ₂_cd t ht)
  have hu_div : u t = ψ₁ t / ψ₂ t := (mul_div_cancel_right₀ (u t) (hψ₂_pos t ht).ne').symm
  have hW : deriv ψ₁ t * ψ₂ t - ψ₁ t * deriv ψ₂ t = σ := by
    rw [(hd_ψ₁ t ht).deriv]; dsimp only [ψ₁]
    have hsq : ψ₂ t ^ 2 = (σ * deriv u t)⁻¹ := by
      dsimp only [ψ₂]; rw [inv_pow, Real.sq_sqrt (hpos t ht).le]
    calc (deriv u t * ψ₂ t + u t * deriv ψ₂ t) * ψ₂ t - u t * ψ₂ t * deriv ψ₂ t
        = deriv u t * ψ₂ t ^ 2 := by ring
      _ = deriv u t * (σ * deriv u t)⁻¹ := by rw [hsq]
      _ = σ := by field_simp [hσ_ne, hp t ht]; linarith [hσ_sq]
  have hd2_ψ₂ : iteratedDeriv 2 ψ₂ t = -(κ / 2) * ψ₂ t := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    have hev : deriv ψ₂ =ᶠ[𝓝 t] fun τ ↦ -iteratedDeriv 2 u τ / (2 * deriv u τ) * ψ₂ τ :=
      Filter.Eventually.mono (hI_open.mem_nhds ht) fun τ hτ ↦ (hd_ψ₂ τ hτ).deriv
    rw [hev.deriv_eq]
    have hnum := (hasDerivAt_iteratedDeriv (hu t ht) (n := 3) (k := 2) (by norm_num)).fun_neg
    have hden := (hasDerivAt_deriv (hu t ht) (n := 3) (by norm_num)).const_mul 2
    rw [((hnum.fun_div hden (mul_ne_zero two_ne_zero (hp t ht))).fun_mul (hd_ψ₂ t ht)).deriv,
      ← hS t ht, Dynamics.schwarzian_def]
    field_simp [hp t ht]; ring
  have hd2_ψ₁ : iteratedDeriv 2 ψ₁ t = -(κ / 2) * ψ₁ t := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    have hev : deriv ψ₁ =ᶠ[𝓝 t] fun τ ↦ deriv u τ * ψ₂ τ + u τ * deriv ψ₂ τ :=
      Filter.Eventually.mono (hI_open.mem_nhds ht) fun τ hτ ↦ (hd_ψ₁ τ hτ).deriv
    rw [hev.deriv_eq]
    have hdu1 := hasDerivAt_deriv (hu t ht) (n := 3) (by norm_num)
    have hdu0 := ((hu t ht).differentiableAt (by norm_num)).hasDerivAt
    have hdψ₂_1 : HasDerivAt (deriv ψ₂) (iteratedDeriv 2 ψ₂ t) t := by
      simpa only [iteratedDeriv_one] using
        hasDerivAt_iteratedDeriv (hψ₂_cd t ht) (n := 2) (k := 1) (by norm_num)
    rw [((hdu1.fun_mul (hd_ψ₂ t ht)).fun_add (hdu0.fun_mul hdψ₂_1)).deriv,
      (hd_ψ₂ t ht).deriv, hd2_ψ₂]
    dsimp only [ψ₁]; field_simp [hp t ht]; ring
  exact ⟨hψ₁_cd, hψ₂_cd t ht, hψ₂_pos t ht, hu_div, hW, hd2_ψ₁, hd2_ψ₂⟩

end SturmLiouvilleBridge

section ExplicitSolutionFamilies

/-- Exponential Möbius curve $t \mapsto (A e^{k t} + B) / (C e^{k t} + D)$. -/
noncomputable def moebiusExpCurve (A B C D k t : ℝ) : ℝ :=
  (A * Real.exp (k * t) + B) / (C * Real.exp (k * t) + D)

theorem moebiusExpCurve_def (A B C D k : ℝ) : moebiusExpCurve A B C D k =
    fun t ↦ (A * Real.exp (k * t) + B) / (C * Real.exp (k * t) + D) := by rfl

@[simp, grind =] theorem moebiusExpCurve_apply (A B C D k t : ℝ) :
    moebiusExpCurve A B C D k t = (A * Real.exp (k * t) + B) / (C * Real.exp (k * t) + D) := by rfl

/-- Fractional-linear Möbius curve $t \mapsto (A t + B) / (C t + D)$. -/
noncomputable def moebiusLinCurve (A B C D t : ℝ) : ℝ := (A * t + B) / (C * t + D)

theorem moebiusLinCurve_def (A B C D : ℝ) :
    moebiusLinCurve A B C D = fun t ↦ (A * t + B) / (C * t + D) := by rfl

@[simp, grind =] theorem moebiusLinCurve_apply (A B C D t : ℝ) :
    moebiusLinCurve A B C D t = (A * t + B) / (C * t + D) := by rfl

/-- Tangent Möbius curve $t \mapsto (A \tan(\omega t) + B) / (C \tan(\omega t) + D)$. -/
noncomputable def moebiusTanCurve (A B C D ω t : ℝ) : ℝ :=
  (A * Real.tan (ω * t) + B) / (C * Real.tan (ω * t) + D)

theorem moebiusTanCurve_def (A B C D ω : ℝ) : moebiusTanCurve A B C D ω =
    fun t ↦ (A * Real.tan (ω * t) + B) / (C * Real.tan (ω * t) + D) := by rfl

@[simp, grind =] theorem moebiusTanCurve_apply (A B C D ω t : ℝ) :
    moebiusTanCurve A B C D ω t = (A * Real.tan (ω * t) + B) / (C * Real.tan (ω * t) + D) := by rfl

/-- Homogeneous trigonometric Möbius curve
$t \mapsto (A \sin(\omega t) + B \cos(\omega t)) / (C \sin(\omega t) + D \cos(\omega t))$. -/
noncomputable def moebiusTrigCurve (A B C D ω t : ℝ) : ℝ :=
  (A * Real.sin (ω * t) + B * Real.cos (ω * t)) / (C * Real.sin (ω * t) + D * Real.cos (ω * t))

theorem moebiusTrigCurve_def (A B C D ω : ℝ) :
    moebiusTrigCurve A B C D ω = fun t ↦ (A * Real.sin (ω * t) + B * Real.cos (ω * t)) /
      (C * Real.sin (ω * t) + D * Real.cos (ω * t)) := by rfl

@[simp, grind =] theorem moebiusTrigCurve_apply (A B C D ω t : ℝ) :
    moebiusTrigCurve A B C D ω t = (A * Real.sin (ω * t) + B * Real.cos (ω * t)) /
      (C * Real.sin (ω * t) + D * Real.cos (ω * t)) := by rfl

/-- Away from zeros of $\cos(\omega t)$, `moebiusTrigCurve` coincides with `moebiusTanCurve`. -/
theorem moebiusTrigCurve_eq_moebiusTanCurve (A B C D ω : ℝ) {t : ℝ} (hcos : Real.cos (ω * t) ≠ 0) :
    moebiusTrigCurve A B C D ω t = moebiusTanCurve A B C D ω t := by
  rw [moebiusTrigCurve_apply, moebiusTanCurve_apply, Real.tan_eq_sin_div_cos]; field_simp [hcos]

private lemma satisfiesEulerLagrange4At_of_schwarzian_eventuallyEq_const {u : ℝ → ℝ} {t κ : ℝ}
    (hu : ContDiffAt ℝ 4 u t) (hp : deriv u t ≠ 0)
    (hS : Dynamics.schwarzian u =ᶠ[𝓝 t] fun _ ↦ κ) : SatisfiesEulerLagrange4At u t := by
  rw [← deriv_schwarzian_eq_zero_iff hu hp, hS.deriv_eq, deriv_const]

/-- `moebiusExpCurve A B C D k` is $C^\infty$ at every point where $C e^{k t} + D \ne 0$. -/
theorem contDiffAt_moebiusExpCurve {A B C D k t : ℝ} (hden : C * Real.exp (k * t) + D ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (moebiusExpCurve A B C D k) t := by
  rw [moebiusExpCurve_def]; fun_prop (disch := exact hden)

/-- First derivative of `moebiusExpCurve A B C D k` away from its pole. -/
theorem deriv_moebiusExpCurve {A B C D k t : ℝ} (hden : C * Real.exp (k * t) + D ≠ 0) :
    deriv (moebiusExpCurve A B C D k) t =
      k * (A * D - B * C) * Real.exp (k * t) / (C * Real.exp (k * t) + D) ^ 2 := by
  rw [moebiusExpCurve_def]
  have hexp : HasDerivAt (fun τ ↦ Real.exp (k * τ)) (k * Real.exp (k * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul k).exp
  rw [(((hexp.const_mul A).add_const B).fun_div ((hexp.const_mul C).add_const D) hden).deriv]; ring

/-- Nonvanishing derivative of `moebiusExpCurve A B C D k` when $k \ne 0$ and $A D - B C \ne 0$. -/
theorem deriv_moebiusExpCurve_ne_zero {A B C D k t : ℝ} (hk : k ≠ 0)
    (hdet : A * D - B * C ≠ 0) (hden : C * Real.exp (k * t) + D ≠ 0) :
    deriv (moebiusExpCurve A B C D k) t ≠ 0 := by
  rw [deriv_moebiusExpCurve hden]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hk hdet) (Real.exp_ne_zero _)) (pow_ne_zero 2 hden)

/-- The Schwarzian derivative of `moebiusExpCurve A B C D k` equals $-k^2 / 2$ when
$A D - B C \ne 0$ and $C e^{k t} + D \ne 0$. -/
theorem schwarzian_moebiusExpCurve {A B C D k t : ℝ}
    (hdet : A * D - B * C ≠ 0) (hden : C * Real.exp (k * t) + D ≠ 0) :
    Dynamics.schwarzian (moebiusExpCurve A B C D k) t = -(k ^ 2 / 2) := by
  rw [moebiusExpCurve_def,
    Dynamics.schwarzian_moebius_comp (g := fun τ ↦ Real.exp (k * τ)) hdet (by fun_prop) hden]
  change Dynamics.schwarzian (Real.exp ∘ fun τ : ℝ ↦ k * τ) t = -(k ^ 2 / 2)
  have hlin_sch : Dynamics.schwarzian (fun τ : ℝ ↦ k * τ) t = 0 := by
    rw [show (fun τ : ℝ ↦ k * τ) = fun τ : ℝ ↦ (k * τ + 0) / (0 * τ + 1) by ext; simp]
    exact Dynamics.schwarzian_moebius (by norm_num)
  rw [Dynamics.schwarzian_comp (by fun_prop) Real.contDiff_exp.contDiffAt
    (by rw [Real.deriv_exp]; exact Real.exp_ne_zero _), schwarzian_exp,
    show deriv (fun τ : ℝ ↦ k * τ) t = k by simp, hlin_sch]; ring

/-- `moebiusExpCurve A B C D k` solves the fourth-order Euler–Lagrange equation when $k \ne 0$,
$A D - B C \ne 0$, and $C e^{k t} + D \ne 0$. -/
theorem satisfiesEulerLagrange4At_moebiusExpCurve {A B C D k t : ℝ} (hk : k ≠ 0)
    (hdet : A * D - B * C ≠ 0) (hden : C * Real.exp (k * t) + D ≠ 0) :
    SatisfiesEulerLagrange4At (moebiusExpCurve A B C D k) t :=
  satisfiesEulerLagrange4At_of_schwarzian_eventuallyEq_const
    ((contDiffAt_moebiusExpCurve hden).of_le (by simp))
    (deriv_moebiusExpCurve_ne_zero hk hdet hden)
    (((Continuous.continuousAt (f := fun τ ↦ C * Real.exp (k * τ) + D) (by fun_prop)).eventually_ne
      hden).mono fun _ hτ ↦ schwarzian_moebiusExpCurve hdet hτ)

/-- Nonvanishing derivative of `moebiusExpCurve A B C D (2 * Real.sqrt c)` for $c > 0$. -/
theorem deriv_moebiusExpCurve_two_mul_sqrt_ne_zero {A B C D c t : ℝ} (hc : 0 < c)
    (hdet : A * D - B * C ≠ 0) (hden : C * Real.exp (2 * Real.sqrt c * t) + D ≠ 0) :
    deriv (moebiusExpCurve A B C D (2 * Real.sqrt c)) t ≠ 0 :=
  deriv_moebiusExpCurve_ne_zero (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hc).ne') hdet hden

/-- For $c > 0$, `moebiusExpCurve A B C D (2 * Real.sqrt c)` has Schwarzian $-2 c$. -/
theorem schwarzian_moebiusExpCurve_two_mul_sqrt {A B C D c t : ℝ} (hc : 0 < c)
    (hdet : A * D - B * C ≠ 0) (hden : C * Real.exp (2 * Real.sqrt c * t) + D ≠ 0) :
    Dynamics.schwarzian (moebiusExpCurve A B C D (2 * Real.sqrt c)) t = -2 * c := by
  rw [schwarzian_moebiusExpCurve hdet hden, mul_pow, Real.sq_sqrt hc.le]; ring

/-- For $c > 0$, `moebiusExpCurve A B C D (2 * Real.sqrt c)` solves the Euler–Lagrange equation. -/
theorem satisfiesEulerLagrange4At_moebiusExpCurve_two_mul_sqrt {A B C D c t : ℝ} (hc : 0 < c)
    (hdet : A * D - B * C ≠ 0) (hden : C * Real.exp (2 * Real.sqrt c * t) + D ≠ 0) :
    SatisfiesEulerLagrange4At (moebiusExpCurve A B C D (2 * Real.sqrt c)) t :=
  satisfiesEulerLagrange4At_moebiusExpCurve
    (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hc).ne') hdet hden

/-- Nonvanishing derivative of `moebiusExpCurve A B C D (Real.sqrt (2 * c))` for $c > 0$. -/
theorem deriv_moebiusExpCurve_sqrt_two_mul_ne_zero {A B C D c t : ℝ} (hc : 0 < c)
    (hdet : A * D - B * C ≠ 0) (hden : C * Real.exp (Real.sqrt (2 * c) * t) + D ≠ 0) :
    deriv (moebiusExpCurve A B C D (Real.sqrt (2 * c))) t ≠ 0 :=
  deriv_moebiusExpCurve_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' hdet hden

/-- For $c > 0$, `moebiusExpCurve A B C D (Real.sqrt (2 * c))` has Schwarzian $-c$. -/
theorem schwarzian_moebiusExpCurve_sqrt_two_mul {A B C D c t : ℝ} (hc : 0 < c)
    (hdet : A * D - B * C ≠ 0) (hden : C * Real.exp (Real.sqrt (2 * c) * t) + D ≠ 0) :
    Dynamics.schwarzian (moebiusExpCurve A B C D (Real.sqrt (2 * c))) t = -c := by
  rw [schwarzian_moebiusExpCurve hdet hden, Real.sq_sqrt (by positivity)]; ring

/-- For $c > 0$, `moebiusExpCurve A B C D (Real.sqrt (2 * c))` solves the Euler–Lagrange equation.
-/
theorem satisfiesEulerLagrange4At_moebiusExpCurve_sqrt_two_mul {A B C D c t : ℝ} (hc : 0 < c)
    (hdet : A * D - B * C ≠ 0) (hden : C * Real.exp (Real.sqrt (2 * c) * t) + D ≠ 0) :
    SatisfiesEulerLagrange4At (moebiusExpCurve A B C D (Real.sqrt (2 * c))) t :=
  satisfiesEulerLagrange4At_moebiusExpCurve (Real.sqrt_pos.mpr (by positivity)).ne' hdet hden

/-- `moebiusLinCurve A B C D` is $C^\infty$ at every regular point $C t + D \ne 0$. -/
theorem contDiffAt_moebiusLinCurve {A B C D t : ℝ} (hden : C * t + D ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (moebiusLinCurve A B C D) t := by
  rw [moebiusLinCurve_def]; exact Dynamics.contDiffAt_moebius hden

/-- First derivative of `moebiusLinCurve A B C D` away from its pole. -/
theorem deriv_moebiusLinCurve {A B C D t : ℝ} (hden : C * t + D ≠ 0) :
    deriv (moebiusLinCurve A B C D) t = (A * D - B * C) / (C * t + D) ^ 2 := by
  rw [moebiusLinCurve_def]; exact Dynamics.deriv_moebius hden

/-- Nonvanishing derivative of `moebiusLinCurve A B C D` when $A D - B C \ne 0$. -/
theorem deriv_moebiusLinCurve_ne_zero {A B C D t : ℝ} (hdet : A * D - B * C ≠ 0)
    (hden : C * t + D ≠ 0) : deriv (moebiusLinCurve A B C D) t ≠ 0 := by
  rw [moebiusLinCurve_def]; exact Dynamics.deriv_moebius_ne_zero hdet hden

/-- The Schwarzian derivative of `moebiusLinCurve A B C D` vanishes whenever $C t + D \ne 0$. -/
theorem schwarzian_moebiusLinCurve {A B C D t : ℝ} (hden : C * t + D ≠ 0) :
    Dynamics.schwarzian (moebiusLinCurve A B C D) t = 0 := by
  rw [moebiusLinCurve_def]; exact Dynamics.schwarzian_moebius hden

/-- `moebiusLinCurve A B C D` solves the Euler–Lagrange equation when $A D - B C \ne 0$ and
$C t + D \ne 0$. -/
theorem satisfiesEulerLagrange4At_moebiusLinCurve {A B C D t : ℝ} (hdet : A * D - B * C ≠ 0)
    (hden : C * t + D ≠ 0) : SatisfiesEulerLagrange4At (moebiusLinCurve A B C D) t :=
  satisfiesEulerLagrange4At_of_schwarzian_eventuallyEq_zero
    ((contDiffAt_moebiusLinCurve hden).of_le (by simp))
    (deriv_moebiusLinCurve_ne_zero hdet hden)
    ((((continuousAt_id.const_mul C).add continuousAt_const).eventually_ne hden).mono
      fun _ hτ ↦ schwarzian_moebiusLinCurve hτ)

private lemma hasDerivAt_linComb_sin_cos (P Q ω t : ℝ) :
    HasDerivAt (fun τ ↦ P * Real.sin (ω * τ) + Q * Real.cos (ω * τ))
      (ω * (P * Real.cos (ω * t) - Q * Real.sin (ω * t))) t := by
  have hsin : HasDerivAt (fun τ ↦ Real.sin (ω * τ)) (Real.cos (ω * t) * ω) t :=
    (Real.hasDerivAt_sin (ω * t)).comp t (by simpa using (hasDerivAt_id' t).const_mul ω)
  have hcos : HasDerivAt (fun τ ↦ Real.cos (ω * τ)) (-Real.sin (ω * t) * ω) t :=
    (Real.hasDerivAt_cos (ω * t)).comp t (by simpa using (hasDerivAt_id' t).const_mul ω)
  exact ((hsin.const_mul P).fun_add (hcos.const_mul Q)).congr_deriv (by ring)

private lemma iteratedDeriv_two_linComb_sin_cos (P Q ω t : ℝ) :
    iteratedDeriv 2 (fun τ ↦ P * Real.sin (ω * τ) + Q * Real.cos (ω * τ)) t =
      -(ω ^ 2) * (P * Real.sin (ω * t) + Q * Real.cos (ω * t)) := by
  have hd1 : deriv (fun τ ↦ P * Real.sin (ω * τ) + Q * Real.cos (ω * τ)) =
      fun τ ↦ -(ω * Q) * Real.sin (ω * τ) + (ω * P) * Real.cos (ω * τ) := by
    ext τ; rw [(hasDerivAt_linComb_sin_cos P Q ω τ).deriv]; ring
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd1,
    (hasDerivAt_linComb_sin_cos (-(ω * Q)) (ω * P) ω t).deriv]; ring

/-- `moebiusTrigCurve A B C D ω` is $C^\infty$ when $C \sin(\omega t) + D \cos(\omega t) \ne 0$. -/
theorem contDiffAt_moebiusTrigCurve {A B C D ω t : ℝ}
    (hden : C * Real.sin (ω * t) + D * Real.cos (ω * t) ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (moebiusTrigCurve A B C D ω) t := by
  rw [moebiusTrigCurve_def]; fun_prop (disch := exact hden)

/-- First derivative of `moebiusTrigCurve A B C D ω` away from its poles. -/
theorem deriv_moebiusTrigCurve {A B C D ω t : ℝ}
    (hden : C * Real.sin (ω * t) + D * Real.cos (ω * t) ≠ 0) :
    deriv (moebiusTrigCurve A B C D ω) t =
      ω * (A * D - B * C) / (C * Real.sin (ω * t) + D * Real.cos (ω * t)) ^ 2 := by
  rw [moebiusTrigCurve_def,
    ((hasDerivAt_linComb_sin_cos A B ω t).fun_div (hasDerivAt_linComb_sin_cos C D ω t) hden).deriv]
  congr 1; linear_combination ω * (A * D - B * C) * Real.sin_sq_add_cos_sq (ω * t)

/-- Nonvanishing derivative of `moebiusTrigCurve A B C D ω` when $\omega \ne 0$. -/
theorem deriv_moebiusTrigCurve_ne_zero {A B C D ω t : ℝ} (hω : ω ≠ 0)
    (hdet : A * D - B * C ≠ 0) (hden : C * Real.sin (ω * t) + D * Real.cos (ω * t) ≠ 0) :
    deriv (moebiusTrigCurve A B C D ω) t ≠ 0 := by
  rw [deriv_moebiusTrigCurve hden]; exact div_ne_zero (mul_ne_zero hω hdet) (pow_ne_zero 2 hden)

/-- The Schwarzian derivative of `moebiusTrigCurve A B C D ω` equals $2 \omega^2$ when
$\omega \ne 0$, $A D - B C \ne 0$, and $C \sin(\omega t) + D \cos(\omega t) \ne 0$. -/
theorem schwarzian_moebiusTrigCurve {A B C D ω t : ℝ} (hω : ω ≠ 0)
    (hdet : A * D - B * C ≠ 0) (hden : C * Real.sin (ω * t) + D * Real.cos (ω * t) ≠ 0) :
    Dynamics.schwarzian (moebiusTrigCurve A B C D ω) t = 2 * ω ^ 2 := by
  rw [moebiusTrigCurve_def]
  refine (schwarzian_div_of_secondOrder_linear (by fun_prop) (by fun_prop)
    (Filter.Eventually.of_forall fun τ ↦ ⟨iteratedDeriv_two_linComb_sin_cos A B ω τ,
      iteratedDeriv_two_linComb_sin_cos C D ω τ⟩) hden ?_).2
  rw [(hasDerivAt_linComb_sin_cos A B ω t).deriv, (hasDerivAt_linComb_sin_cos C D ω t).deriv]
  have hW : ω * (A * Real.cos (ω * t) - B * Real.sin (ω * t)) *
        (C * Real.sin (ω * t) + D * Real.cos (ω * t)) -
      (A * Real.sin (ω * t) + B * Real.cos (ω * t)) *
        (ω * (C * Real.cos (ω * t) - D * Real.sin (ω * t))) = ω * (A * D - B * C) := by
    linear_combination ω * (A * D - B * C) * Real.sin_sq_add_cos_sq (ω * t)
  rw [hW]; exact mul_ne_zero hω hdet

/-- `moebiusTrigCurve A B C D ω` solves the Euler–Lagrange equation when $\omega \ne 0$,
$A D - B C \ne 0$, and $C \sin(\omega t) + D \cos(\omega t) \ne 0$. -/
theorem satisfiesEulerLagrange4At_moebiusTrigCurve {A B C D ω t : ℝ} (hω : ω ≠ 0)
    (hdet : A * D - B * C ≠ 0) (hden : C * Real.sin (ω * t) + D * Real.cos (ω * t) ≠ 0) :
    SatisfiesEulerLagrange4At (moebiusTrigCurve A B C D ω) t :=
  satisfiesEulerLagrange4At_of_schwarzian_eventuallyEq_const
    ((contDiffAt_moebiusTrigCurve hden).of_le (by simp))
    (deriv_moebiusTrigCurve_ne_zero hω hdet hden)
    (((Continuous.continuousAt (f := fun τ ↦ C * Real.sin (ω * τ) + D * Real.cos (ω * τ))
      (by fun_prop)).eventually_ne hden).mono fun _ hτ ↦ schwarzian_moebiusTrigCurve hω hdet hτ)

/-- Nonvanishing derivative of `moebiusTrigCurve A B C D (Real.sqrt (c / 2))` for $c > 0$. -/
theorem deriv_moebiusTrigCurve_sqrt_div_two_ne_zero {A B C D c t : ℝ} (hc : 0 < c)
    (hdet : A * D - B * C ≠ 0)
    (hden : C * Real.sin (Real.sqrt (c / 2) * t) + D * Real.cos (Real.sqrt (c / 2) * t) ≠ 0) :
    deriv (moebiusTrigCurve A B C D (Real.sqrt (c / 2))) t ≠ 0 :=
  deriv_moebiusTrigCurve_ne_zero (Real.sqrt_pos.mpr (half_pos hc)).ne' hdet hden

/-- For $c > 0$, `moebiusTrigCurve A B C D (Real.sqrt (c / 2))` has Schwarzian $c$. -/
theorem schwarzian_moebiusTrigCurve_sqrt_div_two {A B C D c t : ℝ} (hc : 0 < c)
    (hdet : A * D - B * C ≠ 0)
    (hden : C * Real.sin (Real.sqrt (c / 2) * t) + D * Real.cos (Real.sqrt (c / 2) * t) ≠ 0) :
    Dynamics.schwarzian (moebiusTrigCurve A B C D (Real.sqrt (c / 2))) t = c := by
  rw [schwarzian_moebiusTrigCurve (Real.sqrt_pos.mpr (half_pos hc)).ne' hdet hden,
    Real.sq_sqrt (half_pos hc).le]; ring

/-- For $c > 0$, `moebiusTrigCurve A B C D (Real.sqrt (c / 2))` solves the Euler–Lagrange equation.
-/
theorem satisfiesEulerLagrange4At_moebiusTrigCurve_sqrt_div_two {A B C D c t : ℝ} (hc : 0 < c)
    (hdet : A * D - B * C ≠ 0)
    (hden : C * Real.sin (Real.sqrt (c / 2) * t) + D * Real.cos (Real.sqrt (c / 2) * t) ≠ 0) :
    SatisfiesEulerLagrange4At (moebiusTrigCurve A B C D (Real.sqrt (c / 2))) t :=
  satisfiesEulerLagrange4At_moebiusTrigCurve (Real.sqrt_pos.mpr (half_pos hc)).ne' hdet hden

private lemma trig_denom_eq_tan_denom_mul_cos (C D ω t : ℝ) (hcos : Real.cos (ω * t) ≠ 0) :
    C * Real.sin (ω * t) + D * Real.cos (ω * t) =
      (C * Real.tan (ω * t) + D) * Real.cos (ω * t) := by
  rw [Real.tan_eq_sin_div_cos]; field_simp [hcos]

private lemma moebiusTrigCurve_eventuallyEq_moebiusTanCurve (A B C D ω : ℝ) {t : ℝ}
    (hcos : Real.cos (ω * t) ≠ 0) :
    moebiusTrigCurve A B C D ω =ᶠ[𝓝 t] moebiusTanCurve A B C D ω :=
  ((Continuous.continuousAt (f := fun τ ↦ Real.cos (ω * τ)) (by fun_prop)).eventually_ne hcos).mono
    fun _ hτ ↦ moebiusTrigCurve_eq_moebiusTanCurve A B C D ω hτ

/-- `moebiusTanCurve A B C D ω` is $C^\infty$ when $\cos(\omega t) \ne 0$ and
$C \tan(\omega t) + D \ne 0$. -/
theorem contDiffAt_moebiusTanCurve {A B C D ω t : ℝ} (hcos : Real.cos (ω * t) ≠ 0)
    (hden : C * Real.tan (ω * t) + D ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (moebiusTanCurve A B C D ω) t :=
  (contDiffAt_moebiusTrigCurve (trig_denom_eq_tan_denom_mul_cos C D ω t hcos ▸
    mul_ne_zero hden hcos)).congr_of_eventuallyEq
      (moebiusTrigCurve_eventuallyEq_moebiusTanCurve A B C D ω hcos).symm

/-- First derivative of `moebiusTanCurve A B C D ω` when $\cos(\omega t) \ne 0$ and
$C \tan(\omega t) + D \ne 0$. -/
theorem deriv_moebiusTanCurve {A B C D ω t : ℝ} (hcos : Real.cos (ω * t) ≠ 0)
    (hden : C * Real.tan (ω * t) + D ≠ 0) :
    deriv (moebiusTanCurve A B C D ω) t =
      ω * (A * D - B * C) / ((C * Real.tan (ω * t) + D) ^ 2 * Real.cos (ω * t) ^ 2) := by
  have htrig := trig_denom_eq_tan_denom_mul_cos C D ω t hcos ▸ mul_ne_zero hden hcos
  rw [← (moebiusTrigCurve_eventuallyEq_moebiusTanCurve A B C D ω hcos).deriv_eq,
    deriv_moebiusTrigCurve htrig, trig_denom_eq_tan_denom_mul_cos C D ω t hcos, mul_pow]

/-- Nonvanishing derivative of `moebiusTanCurve A B C D ω` when $\omega \ne 0$. -/
theorem deriv_moebiusTanCurve_ne_zero {A B C D ω t : ℝ} (hω : ω ≠ 0)
    (hdet : A * D - B * C ≠ 0) (hcos : Real.cos (ω * t) ≠ 0)
    (hden : C * Real.tan (ω * t) + D ≠ 0) : deriv (moebiusTanCurve A B C D ω) t ≠ 0 := by
  rw [deriv_moebiusTanCurve hcos hden]
  exact div_ne_zero (mul_ne_zero hω hdet) (mul_ne_zero (pow_ne_zero 2 hden) (pow_ne_zero 2 hcos))

/-- The Schwarzian derivative of `moebiusTanCurve A B C D ω` equals $2 \omega^2$ when
$\omega \ne 0$, $A D - B C \ne 0$, $\cos(\omega t) \ne 0$, and $C \tan(\omega t) + D \ne 0$. -/
theorem schwarzian_moebiusTanCurve {A B C D ω t : ℝ} (hω : ω ≠ 0)
    (hdet : A * D - B * C ≠ 0) (hcos : Real.cos (ω * t) ≠ 0)
    (hden : C * Real.tan (ω * t) + D ≠ 0) :
    Dynamics.schwarzian (moebiusTanCurve A B C D ω) t = 2 * ω ^ 2 := by
  rw [Dynamics.schwarzian_congr_nhds
    (moebiusTrigCurve_eventuallyEq_moebiusTanCurve A B C D ω hcos).symm]
  exact schwarzian_moebiusTrigCurve hω hdet
    (trig_denom_eq_tan_denom_mul_cos C D ω t hcos ▸ mul_ne_zero hden hcos)

/-- `moebiusTanCurve A B C D ω` solves the Euler–Lagrange equation when $\omega \ne 0$,
$A D - B C \ne 0$, $\cos(\omega t) \ne 0$, and $C \tan(\omega t) + D \ne 0$. -/
theorem satisfiesEulerLagrange4At_moebiusTanCurve {A B C D ω t : ℝ} (hω : ω ≠ 0)
    (hdet : A * D - B * C ≠ 0) (hcos : Real.cos (ω * t) ≠ 0)
    (hden : C * Real.tan (ω * t) + D ≠ 0) :
    SatisfiesEulerLagrange4At (moebiusTanCurve A B C D ω) t := by
  have hev := moebiusTrigCurve_eventuallyEq_moebiusTanCurve A B C D ω hcos
  have hel := satisfiesEulerLagrange4At_moebiusTrigCurve hω hdet
    (trig_denom_eq_tan_denom_mul_cos C D ω t hcos ▸ mul_ne_zero hden hcos)
  rw [satisfiesEulerLagrange4At_iff] at hel ⊢
  rwa [← hev.deriv_eq, ← hev.iteratedDeriv_eq 2, ← hev.iteratedDeriv_eq 3,
    ← hev.iteratedDeriv_eq 4]

/-- Nonvanishing derivative of `moebiusTanCurve A B C D (Real.sqrt c)` for $c > 0$. -/
theorem deriv_moebiusTanCurve_sqrt_ne_zero {A B C D c t : ℝ} (hc : 0 < c)
    (hdet : A * D - B * C ≠ 0) (hcos : Real.cos (Real.sqrt c * t) ≠ 0)
    (hden : C * Real.tan (Real.sqrt c * t) + D ≠ 0) :
    deriv (moebiusTanCurve A B C D (Real.sqrt c)) t ≠ 0 :=
  deriv_moebiusTanCurve_ne_zero (Real.sqrt_pos.mpr hc).ne' hdet hcos hden

/-- For $c > 0$, `moebiusTanCurve A B C D (Real.sqrt c)` has Schwarzian $2 c$. -/
theorem schwarzian_moebiusTanCurve_sqrt {A B C D c t : ℝ} (hc : 0 < c)
    (hdet : A * D - B * C ≠ 0) (hcos : Real.cos (Real.sqrt c * t) ≠ 0)
    (hden : C * Real.tan (Real.sqrt c * t) + D ≠ 0) :
    Dynamics.schwarzian (moebiusTanCurve A B C D (Real.sqrt c)) t = 2 * c := by
  rw [schwarzian_moebiusTanCurve (Real.sqrt_pos.mpr hc).ne' hdet hcos hden, Real.sq_sqrt hc.le]

/-- For $c > 0$, `moebiusTanCurve A B C D (Real.sqrt c)` solves the Euler–Lagrange equation. -/
theorem satisfiesEulerLagrange4At_moebiusTanCurve_sqrt {A B C D c t : ℝ} (hc : 0 < c)
    (hdet : A * D - B * C ≠ 0) (hcos : Real.cos (Real.sqrt c * t) ≠ 0)
    (hden : C * Real.tan (Real.sqrt c * t) + D ≠ 0) :
    SatisfiesEulerLagrange4At (moebiusTanCurve A B C D (Real.sqrt c)) t :=
  satisfiesEulerLagrange4At_moebiusTanCurve (Real.sqrt_pos.mpr hc).ne' hdet hcos hden

/-- Nonvanishing derivative of `moebiusTanCurve A B C D (Real.sqrt (c / 2))` for $c > 0$. -/
theorem deriv_moebiusTanCurve_sqrt_div_two_ne_zero {A B C D c t : ℝ} (hc : 0 < c)
    (hdet : A * D - B * C ≠ 0) (hcos : Real.cos (Real.sqrt (c / 2) * t) ≠ 0)
    (hden : C * Real.tan (Real.sqrt (c / 2) * t) + D ≠ 0) :
    deriv (moebiusTanCurve A B C D (Real.sqrt (c / 2))) t ≠ 0 :=
  deriv_moebiusTanCurve_ne_zero (Real.sqrt_pos.mpr (half_pos hc)).ne' hdet hcos hden

/-- For $c > 0$, `moebiusTanCurve A B C D (Real.sqrt (c / 2))` has Schwarzian $c$. -/
theorem schwarzian_moebiusTanCurve_sqrt_div_two {A B C D c t : ℝ} (hc : 0 < c)
    (hdet : A * D - B * C ≠ 0) (hcos : Real.cos (Real.sqrt (c / 2) * t) ≠ 0)
    (hden : C * Real.tan (Real.sqrt (c / 2) * t) + D ≠ 0) :
    Dynamics.schwarzian (moebiusTanCurve A B C D (Real.sqrt (c / 2))) t = c := by
  rw [schwarzian_moebiusTanCurve (Real.sqrt_pos.mpr (half_pos hc)).ne' hdet hcos hden,
    Real.sq_sqrt (half_pos hc).le]; ring

/-- For $c > 0$, `moebiusTanCurve A B C D (Real.sqrt (c / 2))` solves the Euler–Lagrange equation.
-/
theorem satisfiesEulerLagrange4At_moebiusTanCurve_sqrt_div_two {A B C D c t : ℝ} (hc : 0 < c)
    (hdet : A * D - B * C ≠ 0) (hcos : Real.cos (Real.sqrt (c / 2) * t) ≠ 0)
    (hden : C * Real.tan (Real.sqrt (c / 2) * t) + D ≠ 0) :
    SatisfiesEulerLagrange4At (moebiusTanCurve A B C D (Real.sqrt (c / 2))) t :=
  satisfiesEulerLagrange4At_moebiusTanCurve (Real.sqrt_pos.mpr (half_pos hc)).ne' hdet hcos hden

end ExplicitSolutionFamilies

section GeneralSolutionClassification

private lemma eq_const_on_open_convex {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_open : IsOpen I)
    {f : ℝ → ℝ} (hf : ∀ z ∈ I, HasDerivAt f 0 z) {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    f t = f t₀ :=
  hI_open.is_const_of_deriv_eq_zero hI_conv.isPreconnected
    (fun z hz ↦ (hf z hz).differentiableAt.differentiableWithinAt) (fun z hz ↦ (hf z hz).deriv)
    ht ht₀

private lemma eq_affine_of_iteratedDeriv_two_eq_zero {I : Set ℝ} (hI_ne : I.Nonempty)
    (hI_conv : Convex ℝ I) (hI_open : IsOpen I) {y : ℝ → ℝ}
    (hy : ∀ t ∈ I, ContDiffAt ℝ 2 y t) (hode : ∀ t ∈ I, iteratedDeriv 2 y t = 0) :
    ∃ a b : ℝ, ∀ t ∈ I, y t = a * t + b ∧ deriv y t = a := by
  obtain ⟨t₀, ht₀⟩ := hI_ne
  have hd_const : ∀ t ∈ I, deriv y t = deriv y t₀ := fun t ht ↦
    eq_const_on_open_convex hI_conv hI_open
      (fun z hz ↦ (hasDerivAt_deriv (hy z hz) (n := 2) (by norm_num)).congr_deriv (hode z hz))
      ht ht₀
  set a : ℝ := deriv y t₀
  have hsub : ∀ z ∈ I, HasDerivAt (fun τ ↦ y τ - a * τ) 0 z := fun z hz ↦
    (((hy z hz).differentiableAt (by norm_num)).hasDerivAt.fun_sub
      ((hasDerivAt_id' z).const_mul a)).congr_deriv (by rw [hd_const z hz]; ring)
  exact ⟨a, y t₀ - a * t₀, fun t ht ↦
    ⟨by linarith [eq_const_on_open_convex hI_conv hI_open hsub ht ht₀], hd_const t ht⟩⟩

private lemma eq_exp_comb_of_iteratedDeriv_two_eq_sq_mul {I : Set ℝ} (hI_ne : I.Nonempty)
    (hI_conv : Convex ℝ I) (hI_open : IsOpen I) {ω : ℝ} (hω : 0 < ω) {y : ℝ → ℝ}
    (hy : ∀ t ∈ I, ContDiffAt ℝ 2 y t) (hode : ∀ t ∈ I, iteratedDeriv 2 y t = ω ^ 2 * y t) :
    ∃ α β : ℝ, ∀ t ∈ I, y t = α * Real.exp (ω * t) + β * Real.exp (-(ω * t)) ∧
      deriv y t = ω * (α * Real.exp (ω * t) - β * Real.exp (-(ω * t))) := by
  obtain ⟨t₀, ht₀⟩ := hI_ne
  have hF_d : ∀ μ : ℝ, μ ^ 2 = ω ^ 2 → ∀ z ∈ I,
      HasDerivAt (fun t ↦ Real.exp (-(μ * t)) * (deriv y t + μ * y t)) 0 z := fun μ hμ z hz ↦ by
    have hexp : HasDerivAt (fun τ ↦ Real.exp (-(μ * τ))) (-μ * Real.exp (-(μ * z))) z := by
      simpa [mul_comm] using ((hasDerivAt_id' z).const_mul μ).neg.exp
    have hy0 := ((hy z hz).differentiableAt (by norm_num)).hasDerivAt
    have hy1 : HasDerivAt (deriv y) (μ ^ 2 * y z) z :=
      (hasDerivAt_deriv (hy z hz) (n := 2) (by norm_num)).congr_deriv (by rw [hode z hz, hμ])
    exact (hexp.fun_mul (hy1.fun_add (hy0.const_mul μ))).congr_deriv (by ring)
  let F₁ : ℝ → ℝ := fun t ↦ Real.exp (-(ω * t)) * (deriv y t + ω * y t)
  let F₂ : ℝ → ℝ := fun t ↦ Real.exp (ω * t) * (deriv y t - ω * y t)
  refine ⟨F₁ t₀ / (2 * ω), -(F₂ t₀ / (2 * ω)), fun t ht ↦ ?_⟩
  have hF₁ : F₁ t = F₁ t₀ := eq_const_on_open_convex hI_conv hI_open (hF_d ω rfl) ht ht₀
  have hF₂ : F₂ t = F₂ t₀ := by
    simpa [F₂, sub_eq_add_neg, neg_mul] using
      eq_const_on_open_convex hI_conv hI_open (hF_d (-ω) (by ring)) ht ht₀
  have he1 : Real.exp (ω * t) * Real.exp (-(ω * t)) = 1 := by rw [← Real.exp_add]; simp
  have h1 : deriv y t + ω * y t = F₁ t₀ * Real.exp (ω * t) := by
    dsimp only [F₁] at hF₁
    linear_combination Real.exp (ω * t) * hF₁ - (deriv y t + ω * y t) * he1
  have h2 : deriv y t - ω * y t = F₂ t₀ * Real.exp (-(ω * t)) := by
    dsimp only [F₂] at hF₂
    linear_combination Real.exp (-(ω * t)) * hF₂ - (deriv y t - ω * y t) * he1
  exact ⟨by field_simp [hω.ne']; linarith, by field_simp [hω.ne']; linarith⟩

private lemma eq_trig_comb_of_iteratedDeriv_two_eq_neg_sq_mul {I : Set ℝ} (hI_ne : I.Nonempty)
    (hI_conv : Convex ℝ I) (hI_open : IsOpen I) {ω : ℝ} (hω : 0 < ω) {y : ℝ → ℝ}
    (hy : ∀ t ∈ I, ContDiffAt ℝ 2 y t) (hode : ∀ t ∈ I, iteratedDeriv 2 y t = -(ω ^ 2) * y t) :
    ∃ α β : ℝ, ∀ t ∈ I, y t = α * Real.sin (ω * t) + β * Real.cos (ω * t) ∧
      deriv y t = ω * (α * Real.cos (ω * t) - β * Real.sin (ω * t)) := by
  obtain ⟨t₀, ht₀⟩ := hI_ne
  let G₁ : ℝ → ℝ := fun t ↦ y t * Real.sin (ω * t) + deriv y t / ω * Real.cos (ω * t)
  let G₂ : ℝ → ℝ := fun t ↦ y t * Real.cos (ω * t) - deriv y t / ω * Real.sin (ω * t)
  have hsin : ∀ z : ℝ, HasDerivAt (fun τ ↦ Real.sin (ω * τ)) (Real.cos (ω * z) * ω) z :=
    fun z ↦ (Real.hasDerivAt_sin (ω * z)).comp z (by simpa using (hasDerivAt_id' z).const_mul ω)
  have hcos : ∀ z : ℝ, HasDerivAt (fun τ ↦ Real.cos (ω * τ)) (-Real.sin (ω * z) * ω) z :=
    fun z ↦ (Real.hasDerivAt_cos (ω * z)).comp z (by simpa using (hasDerivAt_id' z).const_mul ω)
  have hG₁_d : ∀ z ∈ I, HasDerivAt G₁ 0 z := fun z hz ↦
    ((((hy z hz).differentiableAt (by norm_num)).hasDerivAt.fun_mul (hsin z)).fun_add
      ((((hasDerivAt_deriv (hy z hz) (n := 2) (by norm_num)).congr_deriv (hode z hz)).div_const
        ω).fun_mul (hcos z))).congr_deriv (by field_simp [hω.ne']; ring)
  have hG₂_d : ∀ z ∈ I, HasDerivAt G₂ 0 z := fun z hz ↦
    ((((hy z hz).differentiableAt (by norm_num)).hasDerivAt.fun_mul (hcos z)).fun_sub
      ((((hasDerivAt_deriv (hy z hz) (n := 2) (by norm_num)).congr_deriv (hode z hz)).div_const
        ω).fun_mul (hsin z))).congr_deriv (by field_simp [hω.ne']; ring)
  refine ⟨G₁ t₀, G₂ t₀, fun t ht ↦ ?_⟩
  rw [← eq_const_on_open_convex hI_conv hI_open hG₁_d ht ht₀,
    ← eq_const_on_open_convex hI_conv hI_open hG₂_d ht ht₀]
  dsimp only [G₁, G₂]
  exact ⟨by linear_combination -y t * Real.sin_sq_add_cos_sq (ω * t),
    by field_simp [hω.ne']; linear_combination -deriv y t * Real.sin_sq_add_cos_sq (ω * t)⟩

private lemma two_mul_sqrt_div_two (c : ℝ) : 2 * Real.sqrt (c / 2) = Real.sqrt (2 * c) := by
  calc 2 * Real.sqrt (c / 2)
      = Real.sqrt (2 ^ 2) * Real.sqrt (c / 2) := by rw [Real.sqrt_sq (by norm_num)]
    _ = Real.sqrt (2 ^ 2 * (c / 2)) := (Real.sqrt_mul (by norm_num) _).symm
    _ = Real.sqrt (2 * c) := by ring_nf

private lemma linComb_exp_two_mul (P Q ω t : ℝ) :
    P * Real.exp (2 * ω * t) + Q =
      (P * Real.exp (ω * t) + Q * Real.exp (-(ω * t))) * Real.exp (ω * t) := by
  have h1 : Real.exp (2 * ω * t) = Real.exp (ω * t) * Real.exp (ω * t) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(ω * t)) * Real.exp (ω * t) = 1 := by rw [← Real.exp_add]; simp
  linear_combination P * h1 - Q * h2

/-- **Negative-Schwarzian classification of fourth-order Euler–Lagrange solutions**: if $u$ is a
$C^4$ regular solution on a nonempty open convex set $I \subseteq \mathbb{R}$ with $S(u)(t_0) < 0$
for some $t_0 \in I$, then there exist $c > 0$ and $A, B, C, D \in \mathbb{R}$ with
$A D - B C \ne 0$ such that on $I$ one has $S(u) = -c$, $C e^{\sqrt{2 c}\,t} + D \ne 0$, and
$u = \mathrm{moebiusExpCurve}(A, B, C, D, \sqrt{2 c})$. -/
theorem general_solution_eulerLagrange4_of_schwarzian_neg {I : Set ℝ} (hI_ne : I.Nonempty)
    (hI_conv : Convex ℝ I) (hI_open : IsOpen I) {u : ℝ → ℝ}
    (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t) (hp : ∀ t ∈ I, deriv u t ≠ 0)
    (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t)
    (hneg : ∃ t ∈ I, Dynamics.schwarzian u t < 0) :
    ∃ c > 0, ∃ A B C D : ℝ, A * D - B * C ≠ 0 ∧
      ∀ t ∈ I, Dynamics.schwarzian u t = -c ∧
        C * Real.exp (Real.sqrt (2 * c) * t) + D ≠ 0 ∧
        u t = moebiusExpCurve A B C D (Real.sqrt (2 * c)) t := by
  obtain ⟨t₀, ht₀, hS₀⟩ := hneg
  set c : ℝ := -Dynamics.schwarzian u t₀
  have hc : 0 < c := neg_pos.mpr hS₀
  have hS_const : ∀ t ∈ I, Dynamics.schwarzian u t = -c := fun t ht ↦ by
    rw [schwarzian_is_first_integral hI_conv hI_open hu hp hel t ht t₀ ht₀]; ring
  obtain ⟨ψ₁, ψ₂, σ, hσ, hpair⟩ := exists_secondOrder_linear_pair_of_const_schwarzian
    hI_ne hI_conv hI_open (fun t ht ↦ (hu t ht).of_le (by norm_num)) hp hS_const
  set ω : ℝ := Real.sqrt (c / 2)
  have hω : 0 < ω := Real.sqrt_pos.mpr (half_pos hc)
  have hω_sq : -((-c) / 2) = ω ^ 2 := by dsimp only [ω]; rw [Real.sq_sqrt (half_pos hc).le]; ring
  obtain ⟨A, B, hψ₁_eq⟩ := eq_exp_comb_of_iteratedDeriv_two_eq_sq_mul hI_ne hI_conv hI_open hω
    (fun t ht ↦ (hpair t ht).1) (fun t ht ↦ hω_sq ▸ (hpair t ht).2.2.2.2.2.1)
  obtain ⟨C, D, hψ₂_eq⟩ := eq_exp_comb_of_iteratedDeriv_two_eq_sq_mul hI_ne hI_conv hI_open hω
    (fun t ht ↦ (hpair t ht).2.1) (fun t ht ↦ hω_sq ▸ (hpair t ht).2.2.2.2.2.2)
  have hdet : A * D - B * C ≠ 0 := by
    have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have hW := (hpair t₀ ht₀).2.2.2.2.1
    rw [(hψ₁_eq t₀ ht₀).1, (hψ₁_eq t₀ ht₀).2, (hψ₂_eq t₀ ht₀).1, (hψ₂_eq t₀ ht₀).2] at hW
    have hexp_inv : Real.exp (ω * t₀) * Real.exp (-(ω * t₀)) = 1 := by rw [← Real.exp_add]; simp
    have hW_simp : σ = 2 * ω * (A * D - B * C) := by
      linear_combination -hW + 2 * ω * (A * D - B * C) * hexp_inv
    exact fun hzero ↦ hσ_ne (by rw [hzero, mul_zero] at hW_simp; exact hW_simp)
  refine ⟨c, hc, A, B, C, D, hdet, fun t ht ↦ ?_⟩
  have hnum : A * Real.exp (Real.sqrt (2 * c) * t) + B = ψ₁ t * Real.exp (ω * t) := by
    rw [← two_mul_sqrt_div_two c, (hψ₁_eq t ht).1]; exact linComb_exp_two_mul A B ω t
  have hden : C * Real.exp (Real.sqrt (2 * c) * t) + D = ψ₂ t * Real.exp (ω * t) := by
    rw [← two_mul_sqrt_div_two c, (hψ₂_eq t ht).1]; exact linComb_exp_two_mul C D ω t
  refine ⟨hS_const t ht, hden ▸ mul_ne_zero (hpair t ht).2.2.1.ne' (Real.exp_ne_zero _), ?_⟩
  rw [moebiusExpCurve_apply, hnum, hden, mul_div_mul_right _ _ (Real.exp_ne_zero _),
    ← (hpair t ht).2.2.2.1]

/-- **Negative-Schwarzian classification in $2 \sqrt{c'}$ exponent normalization**: under the
hypotheses of `general_solution_eulerLagrange4_of_schwarzian_neg`, there exist $c' > 0$ and
$A, B, C, D \in \mathbb{R}$ with $A D - B C \ne 0$ such that on $I$ one has $S(u) = -2 c'$,
$C e^{2\sqrt{c'}\,t} + D \ne 0$, and $u = \mathrm{moebiusExpCurve}(A, B, C, D, 2 \sqrt{c'})$. -/
theorem general_solution_eulerLagrange4_of_schwarzian_neg_two_mul {I : Set ℝ} (hI_ne : I.Nonempty)
    (hI_conv : Convex ℝ I) (hI_open : IsOpen I) {u : ℝ → ℝ}
    (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t) (hp : ∀ t ∈ I, deriv u t ≠ 0)
    (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t)
    (hneg : ∃ t ∈ I, Dynamics.schwarzian u t < 0) :
    ∃ c' > 0, ∃ A B C D : ℝ, A * D - B * C ≠ 0 ∧
      ∀ t ∈ I, Dynamics.schwarzian u t = -2 * c' ∧
        C * Real.exp (2 * Real.sqrt c' * t) + D ≠ 0 ∧
        u t = moebiusExpCurve A B C D (2 * Real.sqrt c') t := by
  obtain ⟨c, hc, A, B, C, D, hdet, hI⟩ :=
    general_solution_eulerLagrange4_of_schwarzian_neg hI_ne hI_conv hI_open hu hp hel hneg
  refine ⟨c / 2, half_pos hc, A, B, C, D, hdet, fun t ht ↦ ?_⟩
  obtain ⟨hS, hden, hu_eq⟩ := hI t ht
  rw [two_mul_sqrt_div_two c]; exact ⟨by linarith, hden, hu_eq⟩

/-- **Zero-Schwarzian classification of fourth-order Euler–Lagrange solutions**: if $u$ is a $C^4$
regular solution on a nonempty open convex set $I \subseteq \mathbb{R}$ with $S(u)(t_0) = 0$ for
some $t_0 \in I$, then there exist $A, B, C, D \in \mathbb{R}$ with $A D - B C \ne 0$ such that on
$I$ one has $S(u) = 0$, $C t + D \ne 0$, and $u = \mathrm{moebiusLinCurve}(A, B, C, D)$. -/
theorem general_solution_eulerLagrange4_of_schwarzian_eq_zero {I : Set ℝ} (hI_ne : I.Nonempty)
    (hI_conv : Convex ℝ I) (hI_open : IsOpen I) {u : ℝ → ℝ}
    (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t) (hp : ∀ t ∈ I, deriv u t ≠ 0)
    (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t)
    (hzero : ∃ t ∈ I, Dynamics.schwarzian u t = 0) :
    ∃ A B C D : ℝ, A * D - B * C ≠ 0 ∧
      ∀ t ∈ I, Dynamics.schwarzian u t = 0 ∧
        C * t + D ≠ 0 ∧ u t = moebiusLinCurve A B C D t := by
  obtain ⟨t₀, ht₀, hS₀⟩ := hzero
  have hS_const : ∀ t ∈ I, Dynamics.schwarzian u t = 0 := fun t ht ↦ by
    rw [schwarzian_is_first_integral hI_conv hI_open hu hp hel t ht t₀ ht₀, hS₀]
  obtain ⟨ψ₁, ψ₂, σ, hσ, hpair⟩ := exists_secondOrder_linear_pair_of_const_schwarzian
    hI_ne hI_conv hI_open (fun t ht ↦ (hu t ht).of_le (by norm_num)) hp hS_const
  obtain ⟨A, B, hψ₁_eq⟩ := eq_affine_of_iteratedDeriv_two_eq_zero hI_ne hI_conv hI_open
    (fun t ht ↦ (hpair t ht).1) (fun t ht ↦ by simpa using (hpair t ht).2.2.2.2.2.1)
  obtain ⟨C, D, hψ₂_eq⟩ := eq_affine_of_iteratedDeriv_two_eq_zero hI_ne hI_conv hI_open
    (fun t ht ↦ (hpair t ht).2.1) (fun t ht ↦ by simpa using (hpair t ht).2.2.2.2.2.2)
  have hdet : A * D - B * C ≠ 0 := by
    have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have hW := (hpair t₀ ht₀).2.2.2.2.1
    rw [(hψ₁_eq t₀ ht₀).1, (hψ₁_eq t₀ ht₀).2, (hψ₂_eq t₀ ht₀).1, (hψ₂_eq t₀ ht₀).2] at hW
    exact (show A * D - B * C = σ by linarith) ▸ hσ_ne
  refine ⟨A, B, C, D, hdet, fun t ht ↦ ⟨hS_const t ht,
    (hψ₂_eq t ht).1 ▸ (hpair t ht).2.2.1.ne', ?_⟩⟩
  rw [moebiusLinCurve_apply, ← (hψ₁_eq t ht).1, ← (hψ₂_eq t ht).1, ← (hpair t ht).2.2.2.1]

/-- **Positive-Schwarzian classification of fourth-order Euler–Lagrange solutions**: if $u$ is a
$C^4$ regular solution on a nonempty open convex set $I \subseteq \mathbb{R}$ with $S(u)(t_0) > 0$
for some $t_0 \in I$, then there exist $c > 0$ and $A, B, C, D \in \mathbb{R}$ with
$A D - B C \ne 0$ such that on $I$ one has $S(u) = c$,
$C \sin(\sqrt{c / 2}\,t) + D \cos(\sqrt{c / 2}\,t) \ne 0$, and
$u = \mathrm{moebiusTrigCurve}(A, B, C, D, \sqrt{c / 2})$, agreeing with
`moebiusTanCurve A B C D (Real.sqrt (c / 2))` wherever $\cos(\sqrt{c / 2}\,t) \ne 0$. -/
theorem general_solution_eulerLagrange4_of_schwarzian_pos {I : Set ℝ} (hI_ne : I.Nonempty)
    (hI_conv : Convex ℝ I) (hI_open : IsOpen I) {u : ℝ → ℝ}
    (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t) (hp : ∀ t ∈ I, deriv u t ≠ 0)
    (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t)
    (hpos : ∃ t ∈ I, 0 < Dynamics.schwarzian u t) :
    ∃ c > 0, ∃ A B C D : ℝ, A * D - B * C ≠ 0 ∧
      ∀ t ∈ I, Dynamics.schwarzian u t = c ∧
        C * Real.sin (Real.sqrt (c / 2) * t) + D * Real.cos (Real.sqrt (c / 2) * t) ≠ 0 ∧
        u t = moebiusTrigCurve A B C D (Real.sqrt (c / 2)) t ∧
        (Real.cos (Real.sqrt (c / 2) * t) ≠ 0 →
          C * Real.tan (Real.sqrt (c / 2) * t) + D ≠ 0 ∧
            u t = moebiusTanCurve A B C D (Real.sqrt (c / 2)) t) := by
  obtain ⟨t₀, ht₀, hS₀⟩ := hpos
  set c : ℝ := Dynamics.schwarzian u t₀
  have hc : 0 < c := hS₀
  have hS_const : ∀ t ∈ I, Dynamics.schwarzian u t = c := fun t ht ↦
    schwarzian_is_first_integral hI_conv hI_open hu hp hel t ht t₀ ht₀
  obtain ⟨ψ₁, ψ₂, σ, hσ, hpair⟩ := exists_secondOrder_linear_pair_of_const_schwarzian
    hI_ne hI_conv hI_open (fun t ht ↦ (hu t ht).of_le (by norm_num)) hp hS_const
  set ω : ℝ := Real.sqrt (c / 2)
  have hω : 0 < ω := Real.sqrt_pos.mpr (half_pos hc)
  have hω_sq : -(c / 2) = -(ω ^ 2) := by dsimp only [ω]; rw [Real.sq_sqrt (half_pos hc).le]
  obtain ⟨A, B, hψ₁_eq⟩ := eq_trig_comb_of_iteratedDeriv_two_eq_neg_sq_mul hI_ne hI_conv hI_open
    hω (fun t ht ↦ (hpair t ht).1) (fun t ht ↦ hω_sq ▸ (hpair t ht).2.2.2.2.2.1)
  obtain ⟨C, D, hψ₂_eq⟩ := eq_trig_comb_of_iteratedDeriv_two_eq_neg_sq_mul hI_ne hI_conv hI_open
    hω (fun t ht ↦ (hpair t ht).2.1) (fun t ht ↦ hω_sq ▸ (hpair t ht).2.2.2.2.2.2)
  have hdet : A * D - B * C ≠ 0 := by
    have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have hW := (hpair t₀ ht₀).2.2.2.2.1
    rw [(hψ₁_eq t₀ ht₀).1, (hψ₁_eq t₀ ht₀).2, (hψ₂_eq t₀ ht₀).1, (hψ₂_eq t₀ ht₀).2] at hW
    have hW_simp : σ = ω * (A * D - B * C) := by
      linear_combination -hW + ω * (A * D - B * C) * Real.sin_sq_add_cos_sq (ω * t₀)
    exact fun hzero ↦ hσ_ne (by rw [hzero, mul_zero] at hW_simp; exact hW_simp)
  refine ⟨c, hc, A, B, C, D, hdet, fun t ht ↦ ?_⟩
  have hden_trig : C * Real.sin (ω * t) + D * Real.cos (ω * t) ≠ 0 :=
    (hψ₂_eq t ht).1 ▸ (hpair t ht).2.2.1.ne'
  have hu_trig : u t = moebiusTrigCurve A B C D ω t := by
    rw [moebiusTrigCurve_apply, ← (hψ₁_eq t ht).1, ← (hψ₂_eq t ht).1, ← (hpair t ht).2.2.2.1]
  exact ⟨hS_const t ht, hden_trig, hu_trig, fun hcos ↦
    ⟨left_ne_zero_of_mul (trig_denom_eq_tan_denom_mul_cos C D ω t hcos ▸ hden_trig),
      hu_trig.trans (moebiusTrigCurve_eq_moebiusTanCurve A B C D ω hcos)⟩⟩

/-- **Positive-Schwarzian classification in $\sqrt{c'}$ frequency normalization**: under the
hypotheses of `general_solution_eulerLagrange4_of_schwarzian_pos`, there exist $c' > 0$ and
$A, B, C, D \in \mathbb{R}$ with $A D - B C \ne 0$ such that on $I$ one has $S(u) = 2 c'$,
$C \sin(\sqrt{c'}\,t) + D \cos(\sqrt{c'}\,t) \ne 0$, and
$u = \mathrm{moebiusTrigCurve}(A, B, C, D, \sqrt{c'})$, agreeing with
`moebiusTanCurve A B C D (Real.sqrt c')` wherever $\cos(\sqrt{c'}\,t) \ne 0$. -/
theorem general_solution_eulerLagrange4_of_schwarzian_pos_two_mul {I : Set ℝ} (hI_ne : I.Nonempty)
    (hI_conv : Convex ℝ I) (hI_open : IsOpen I) {u : ℝ → ℝ}
    (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t) (hp : ∀ t ∈ I, deriv u t ≠ 0)
    (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t)
    (hpos : ∃ t ∈ I, 0 < Dynamics.schwarzian u t) :
    ∃ c' > 0, ∃ A B C D : ℝ, A * D - B * C ≠ 0 ∧
      ∀ t ∈ I, Dynamics.schwarzian u t = 2 * c' ∧
        C * Real.sin (Real.sqrt c' * t) + D * Real.cos (Real.sqrt c' * t) ≠ 0 ∧
        u t = moebiusTrigCurve A B C D (Real.sqrt c') t ∧
        (Real.cos (Real.sqrt c' * t) ≠ 0 →
          C * Real.tan (Real.sqrt c' * t) + D ≠ 0 ∧
            u t = moebiusTanCurve A B C D (Real.sqrt c') t) := by
  obtain ⟨c, hc, A, B, C, D, hdet, hI⟩ :=
    general_solution_eulerLagrange4_of_schwarzian_pos hI_ne hI_conv hI_open hu hp hel hpos
  refine ⟨c / 2, half_pos hc, A, B, C, D, hdet, fun t ht ↦ ?_⟩
  obtain ⟨hS, hden, hu_trig, htan⟩ := hI t ht
  exact ⟨by linarith, hden, hu_trig, htan⟩

/-- **Sign-conditioned classification of all $C^4$ regular solutions of the fourth-order
Euler–Lagrange equation**: on any nonempty open convex interval $I \subseteq \mathbb{R}$, every
$C^4$ noncritical solution $u$ is an exponential, fractional-linear, or trigonometric/tangent
Möbius curve according as $S(u)$ is negative, zero, or positive at any point of $I$. -/
theorem general_solution_eulerLagrange4_classification {I : Set ℝ} (hI_ne : I.Nonempty)
    (hI_conv : Convex ℝ I) (hI_open : IsOpen I) {u : ℝ → ℝ}
    (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t) (hp : ∀ t ∈ I, deriv u t ≠ 0)
    (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t) :
    ((∃ t ∈ I, Dynamics.schwarzian u t < 0) →
        ∃ c > 0, ∃ A B C D : ℝ, A * D - B * C ≠ 0 ∧
          ∀ t ∈ I, Dynamics.schwarzian u t = -c ∧
            C * Real.exp (Real.sqrt (2 * c) * t) + D ≠ 0 ∧
            u t = moebiusExpCurve A B C D (Real.sqrt (2 * c)) t) ∧
      ((∃ t ∈ I, Dynamics.schwarzian u t = 0) →
        ∃ A B C D : ℝ, A * D - B * C ≠ 0 ∧
          ∀ t ∈ I, Dynamics.schwarzian u t = 0 ∧
            C * t + D ≠ 0 ∧ u t = moebiusLinCurve A B C D t) ∧
      ((∃ t ∈ I, 0 < Dynamics.schwarzian u t) →
        ∃ c > 0, ∃ A B C D : ℝ, A * D - B * C ≠ 0 ∧
          ∀ t ∈ I, Dynamics.schwarzian u t = c ∧
            C * Real.sin (Real.sqrt (c / 2) * t) + D * Real.cos (Real.sqrt (c / 2) * t) ≠ 0 ∧
            u t = moebiusTrigCurve A B C D (Real.sqrt (c / 2)) t ∧
            (Real.cos (Real.sqrt (c / 2) * t) ≠ 0 →
              C * Real.tan (Real.sqrt (c / 2) * t) + D ≠ 0 ∧
                u t = moebiusTanCurve A B C D (Real.sqrt (c / 2)) t)) :=
  ⟨general_solution_eulerLagrange4_of_schwarzian_neg hI_ne hI_conv hI_open hu hp hel,
    general_solution_eulerLagrange4_of_schwarzian_eq_zero hI_ne hI_conv hI_open hu hp hel,
    general_solution_eulerLagrange4_of_schwarzian_pos hI_ne hI_conv hI_open hu hp hel⟩

/-- **Unconditional classification trichotomy for $C^4$ regular solutions of the fourth-order
Euler–Lagrange equation**: on any nonempty open convex set $I \subseteq \mathbb{R}$, every $C^4$
noncritical solution $u$ falls into one of the three Möbius solution families with nondegenerate
determinant $A D - B C \ne 0$. -/
theorem general_solution_eulerLagrange4_trichotomy {I : Set ℝ} (hI_ne : I.Nonempty)
    (hI_conv : Convex ℝ I) (hI_open : IsOpen I) {u : ℝ → ℝ}
    (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t) (hp : ∀ t ∈ I, deriv u t ≠ 0)
    (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t) :
    (∃ c > 0, ∃ A B C D : ℝ, A * D - B * C ≠ 0 ∧
        ∀ t ∈ I, Dynamics.schwarzian u t = -c ∧
          C * Real.exp (Real.sqrt (2 * c) * t) + D ≠ 0 ∧
          u t = moebiusExpCurve A B C D (Real.sqrt (2 * c)) t) ∨
      (∃ A B C D : ℝ, A * D - B * C ≠ 0 ∧
        ∀ t ∈ I, Dynamics.schwarzian u t = 0 ∧
          C * t + D ≠ 0 ∧ u t = moebiusLinCurve A B C D t) ∨
      (∃ c > 0, ∃ A B C D : ℝ, A * D - B * C ≠ 0 ∧
        ∀ t ∈ I, Dynamics.schwarzian u t = c ∧
          C * Real.sin (Real.sqrt (c / 2) * t) + D * Real.cos (Real.sqrt (c / 2) * t) ≠ 0 ∧
          u t = moebiusTrigCurve A B C D (Real.sqrt (c / 2)) t ∧
          (Real.cos (Real.sqrt (c / 2) * t) ≠ 0 →
            C * Real.tan (Real.sqrt (c / 2) * t) + D ≠ 0 ∧
              u t = moebiusTanCurve A B C D (Real.sqrt (c / 2)) t)) := by
  obtain ⟨h1, h2, h3⟩ :=
    general_solution_eulerLagrange4_classification hI_ne hI_conv hI_open hu hp hel
  obtain ⟨t₀, ht₀⟩ := hI_ne
  rcases lt_trichotomy (Dynamics.schwarzian u t₀) 0 with hlt | heq | hgt
  · exact Or.inl (h1 ⟨t₀, ht₀, hlt⟩)
  · exact Or.inr (Or.inl (h2 ⟨t₀, ht₀, heq⟩))
  · exact Or.inr (Or.inr (h3 ⟨t₀, ht₀, hgt⟩))

end GeneralSolutionClassification

section PrintedPropositionCounterexamples

/-- Smooth constant-curve witness for the printed condition $A B - C D \ne 0$ on line 148 of
`arXiv:2112.08712v1`: $(A, B, C, D) = (2, 2, 1, 1)$ satisfies $2 \cdot 2 - 1 \cdot 1 \ne 0$ and
$t + 1 \ne 0$ on $[0, 1]$, yet `moebiusLinCurve 2 2 1 1` has zero derivative on $[0, 1]$. -/
theorem printedLine148_det_counterexample_const :
    (2 : ℝ) * 2 - 1 * 1 ≠ 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 : ℝ) * t + 1 ≠ 0) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv (moebiusLinCurve 2 2 1 1) t = 0 := by
  refine ⟨by norm_num, fun t ht ↦ by linarith [ht.1], fun t ht ↦ ?_⟩
  rw [deriv_moebiusLinCurve (by linarith [ht.1])]; norm_num

/-- Omitted-solution witness for the printed condition $A B - C D \ne 0$ on line 148 of
`arXiv:2112.08712v1`: `id` is $C^\infty$ on $[0, 1]$ with $u'(t) = 1 \ne 0$, $S(u)(t) = 0$, and
`SatisfiesEulerLagrange4At id t`, yet admits no representation as `moebiusLinCurve A B C D` on
$[0, 1]$ satisfying $A B - C D \ne 0$. -/
theorem printedLine148_det_counterexample_id_omitted :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (⊤ : ℕ∞) (id : ℝ → ℝ) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, deriv (id : ℝ → ℝ) t = 1 ∧ deriv (id : ℝ → ℝ) t ≠ 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Dynamics.schwarzian (id : ℝ → ℝ) t = 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, SatisfiesEulerLagrange4At (id : ℝ → ℝ) t) ∧
      ¬ ∃ A B C D : ℝ, A * B - C * D ≠ 0 ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, C * t + D ≠ 0 ∧ (id : ℝ → ℝ) t = moebiusLinCurve A B C D t := by
  refine ⟨fun _ _ ↦ contDiffAt_id,
    fun _ _ ↦ ⟨deriv_id _, by rw [deriv_id]; exact one_ne_zero⟩,
    fun t _ ↦ Dynamics.schwarzian_id t,
    fun t _ ↦ satisfiesEulerLagrange4At_of_schwarzian_eventuallyEq_zero contDiffAt_id
      (by rw [deriv_id]; exact one_ne_zero)
      (Filter.Eventually.of_forall fun τ ↦ Dynamics.schwarzian_id τ), ?_⟩
  rintro ⟨A, B, C, D, hAB, hIcc⟩
  obtain ⟨hD, h0⟩ := hIcc 0 ⟨by norm_num, by norm_num⟩
  obtain ⟨hCD1, h1⟩ := hIcc 1 ⟨by norm_num, by norm_num⟩
  obtain ⟨hCD2, hhalf⟩ := hIcc (1 / 2) ⟨by norm_num, by norm_num⟩
  simp only [id_eq, moebiusLinCurve_apply] at hD h0 hCD1 h1 hCD2 hhalf
  have hB : B = 0 := by linarith [(eq_div_iff hD).mp h0]
  have hC : C = 0 := by linarith [(eq_div_iff hCD1).mp h1, (eq_div_iff hCD2).mp hhalf, hB]
  exact hAB (by rw [hB, hC]; ring)

/-- Frequency-scaling witness for lines 143 and 145 of `arXiv:2112.08712v1` at $c = 1$:
`moebiusExpCurve 1 0 0 1 (2 * Real.sqrt 1)` on $[0, 1]$ and
`moebiusTanCurve 1 0 0 1 (Real.sqrt 1)` on $[-1 / 2, 1 / 2]$ are $C^\infty$ curves with strictly
positive derivative solving the fourth-order Euler–Lagrange equation, yet their Schwarzian
derivatives at $0$ equal $-2 \ne -1$ and $2 \ne 1$, respectively. -/
theorem printedLine143_145_schwarzian_scale_counterexample :
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
        ContDiffAt ℝ (⊤ : ℕ∞) (moebiusExpCurve 1 0 0 1 (2 * Real.sqrt 1)) t ∧
        0 < deriv (moebiusExpCurve 1 0 0 1 (2 * Real.sqrt 1)) t ∧
        SatisfiesEulerLagrange4At (moebiusExpCurve 1 0 0 1 (2 * Real.sqrt 1)) t) ∧
      Dynamics.schwarzian (moebiusExpCurve 1 0 0 1 (2 * Real.sqrt 1)) 0 = -2 ∧
      Dynamics.schwarzian (moebiusExpCurve 1 0 0 1 (2 * Real.sqrt 1)) 0 ≠ -1 ∧
      (∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
        ContDiffAt ℝ (⊤ : ℕ∞) (moebiusTanCurve 1 0 0 1 (Real.sqrt 1)) t ∧
        0 < deriv (moebiusTanCurve 1 0 0 1 (Real.sqrt 1)) t ∧
        SatisfiesEulerLagrange4At (moebiusTanCurve 1 0 0 1 (Real.sqrt 1)) t) ∧
      Dynamics.schwarzian (moebiusTanCurve 1 0 0 1 (Real.sqrt 1)) 0 = 2 ∧
      Dynamics.schwarzian (moebiusTanCurve 1 0 0 1 (Real.sqrt 1)) 0 ≠ 1 := by
  have hS_exp : Dynamics.schwarzian (moebiusExpCurve 1 0 0 1 (2 * Real.sqrt 1)) 0 = -2 := by
    simpa using schwarzian_moebiusExpCurve_two_mul_sqrt (A := 1) (B := 0) (C := 0) (D := 1)
      (c := 1) (t := 0) one_pos (by norm_num) (by norm_num)
  have hcos_pos : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), 0 < Real.cos (Real.sqrt 1 * t) := by
    intro t ht; rw [Real.sqrt_one, one_mul]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.two_le_pi],
      by linarith [ht.2, Real.two_le_pi]⟩
  have hS_tan : Dynamics.schwarzian (moebiusTanCurve 1 0 0 1 (Real.sqrt 1)) 0 = 2 := by
    simpa using schwarzian_moebiusTanCurve_sqrt (A := 1) (B := 0) (C := 0) (D := 1)
      (c := 1) (t := 0) one_pos (by norm_num) (hcos_pos 0 ⟨by norm_num, by norm_num⟩).ne'
      (by norm_num)
  refine ⟨fun t _ ↦ ⟨contDiffAt_moebiusExpCurve (by norm_num), ?_,
      satisfiesEulerLagrange4At_moebiusExpCurve_two_mul_sqrt one_pos (by norm_num) (by norm_num)⟩,
    hS_exp, by rw [hS_exp]; norm_num,
    fun t ht ↦ ⟨contDiffAt_moebiusTanCurve (hcos_pos t ht).ne' (by norm_num), ?_,
      satisfiesEulerLagrange4At_moebiusTanCurve_sqrt one_pos (by norm_num)
        (hcos_pos t ht).ne' (by norm_num)⟩,
    hS_tan, by rw [hS_tan]; norm_num⟩
  · rw [deriv_moebiusExpCurve (by norm_num), Real.sqrt_one]; positivity
  · rw [deriv_moebiusTanCurve (hcos_pos t ht).ne' (by norm_num)]
    have hc := hcos_pos t ht
    simp only [Real.sqrt_one, one_mul, zero_mul, zero_add, one_pow] at hc ⊢; positivity

end PrintedPropositionCounterexamples

end Papers.arxiv_2112_08712
