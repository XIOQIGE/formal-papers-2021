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

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2112_08712.GeneralSolution

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Linearized Fourth-Order Equation and Tangent Solution Space

This module formalizes the point-transformation reduction, smooth bootstrap, linearized
fourth-order ordinary differential equation, explicit linearizations at $u(t) = e^t$,
$u(t) = \tan t$, and $u(t) = t$, and the four-dimensional tangent solution space
`LinearizedSolSpace` for §2.3 of Wojciech Kryński, *The Schwarzian derivative and Euler–Lagrange
equations* (`arXiv:2112.08712v1`) under standard Lean axioms.

## Main declarations

- `invMoebiusMap`, `invMoebiusMap_moebiusExpCurve`, `invMoebiusMap_moebiusLinCurve`,
  `invMoebiusMap_moebiusTanCurve`, `contDiffAt_top_of_satisfiesEulerLagrange4`: inverse Möbius
  point-transformation reduction and $C^\infty$ regularity of $C^4$ solutions of `\eqref{eq_EL4}`.
- `linearizedEL4RHS`, `SatisfiesLinearizedEL4At`, `satisfiesLinearizedEL4At_mul_deriv_iff`,
  `satisfiesLinearizedEL4At_iff_div_deriv`: linearized fourth-order ODE along $u$ and its
  reduction via $v = u' \eta$ to the constant-coefficient equation $\eta'''' + 2 S(u) \eta'' = 0$.
- `satisfiesLinearizedEL4At_exp_iff`, `expLinSol`, `satisfiesLinearizedEL4At_expLinSol`,
  `satisfiesLinearizedEL4At_tan_iff`, `tanLinSol`, `satisfiesLinearizedEL4At_tanLinSol`,
  `satisfiesLinearizedEL4At_id_iff`, `idLinSol`, `satisfiesLinearizedEL4At_idLinSol`: explicit
  linearized equations and four-parameter solution families at $\exp$, $\tan$, and $\mathrm{id}$.
- `extendZero`, `LinearizedSolSpace`, `jet3EvalMap`, `jet3LinearEquiv`,
  `finrank_linearizedSolSpace`: genuine four-dimensional tangent vector space $T_u \mathcal{M}$ of
  linearized solutions on any nonempty open convex interval $I \subseteq \mathbb{R}$ and its Cauchy
  3-jet isomorphism onto $\mathbb{R}^4$.

## Source correspondence

- §2.3, Proof of Theorem 2.4 (`lines 212–216`): `invMoebiusMap`,
  `invMoebiusMap_moebiusExpCurve`, `invMoebiusMap_moebiusLinCurve`,
  `invMoebiusMap_moebiusTanCurve`, `contDiffAt_top_of_satisfiesEulerLagrange4`.
- §2.3, Proof of Theorem 2.4 (`lines 218–226`): `linearizedEL4RHS`, `SatisfiesLinearizedEL4At`,
  `satisfiesLinearizedEL4At_mul_deriv_iff`, `satisfiesLinearizedEL4At_iff_div_deriv`,
  `satisfiesLinearizedEL4At_exp_iff`, `expLinSol`, `satisfiesLinearizedEL4At_expLinSol`,
  `satisfiesLinearizedEL4At_tan_iff`, `tanLinSol`, `satisfiesLinearizedEL4At_tanLinSol`,
  `satisfiesLinearizedEL4At_id_iff`, `idLinSol`, `satisfiesLinearizedEL4At_idLinSol`,
  `LinearizedSolSpace`, `jet3EvalMap`, `jet3LinearEquiv`, `finrank_linearizedSolSpace`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2112_08712

section PointTransformationAndRegularity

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

/-- Inverse Möbius map $y \mapsto (D y - B) / (-C y + A)$ reversing
$x \mapsto (A x + B) / (C x + D)$ when $A D - B C \ne 0$. -/
noncomputable def invMoebiusMap (A B C D y : ℝ) : ℝ :=
  (D * y - B) / (-C * y + A)

theorem invMoebiusMap_def (A B C D : ℝ) :
    invMoebiusMap A B C D = fun y ↦ (D * y - B) / (-C * y + A) := by rfl

@[simp, grind =]
theorem invMoebiusMap_apply (A B C D y : ℝ) :
    invMoebiusMap A B C D y = (D * y - B) / (-C * y + A) := by rfl

private lemma invMoebiusMap_div {A B C D x : ℝ} (hdet : A * D - B * C ≠ 0)
    (hden : C * x + D ≠ 0) :
    -C * ((A * x + B) / (C * x + D)) + A ≠ 0 ∧
      invMoebiusMap A B C D ((A * x + B) / (C * x + D)) = x := by
  have hden' : -C * ((A * x + B) / (C * x + D)) + A = (A * D - B * C) / (C * x + D) := by
    field_simp [hden]; ring
  have hne : -C * ((A * x + B) / (C * x + D)) + A ≠ 0 := hden' ▸ div_ne_zero hdet hden
  refine ⟨hne, ?_⟩
  rw [invMoebiusMap_apply, hden', div_eq_iff (div_ne_zero hdet hden), ← mul_left_inj' hden]
  linear_combination D * div_mul_cancel₀ (A * x + B) hden -
    x * div_mul_cancel₀ (A * D - B * C) hden

/-- Applying `invMoebiusMap A B C D` to `moebiusExpCurve A B C D k t` recovers $e^{k t}$. -/
theorem invMoebiusMap_moebiusExpCurve {A B C D k t : ℝ} (hdet : A * D - B * C ≠ 0)
    (hden : C * Real.exp (k * t) + D ≠ 0) :
    -C * moebiusExpCurve A B C D k t + A ≠ 0 ∧
      invMoebiusMap A B C D (moebiusExpCurve A B C D k t) = Real.exp (k * t) := by
  rw [moebiusExpCurve_apply]; exact invMoebiusMap_div hdet hden

/-- Applying `invMoebiusMap A B C D` to `moebiusLinCurve A B C D t` recovers $t$. -/
theorem invMoebiusMap_moebiusLinCurve {A B C D t : ℝ} (hdet : A * D - B * C ≠ 0)
    (hden : C * t + D ≠ 0) :
    -C * moebiusLinCurve A B C D t + A ≠ 0 ∧
      invMoebiusMap A B C D (moebiusLinCurve A B C D t) = t := by
  rw [moebiusLinCurve_apply]; exact invMoebiusMap_div hdet hden

/-- Applying `invMoebiusMap A B C D` to `moebiusTanCurve A B C D ω t` recovers $\tan(\omega t)$. -/
theorem invMoebiusMap_moebiusTanCurve {A B C D ω t : ℝ} (hdet : A * D - B * C ≠ 0)
    (hden : C * Real.tan (ω * t) + D ≠ 0) :
    -C * moebiusTanCurve A B C D ω t + A ≠ 0 ∧
      invMoebiusMap A B C D (moebiusTanCurve A B C D ω t) = Real.tan (ω * t) := by
  rw [moebiusTanCurve_apply]; exact invMoebiusMap_div hdet hden

/-- **Smoothness bootstrap for fourth-order Euler–Lagrange solutions**: every $C^4$ regular
solution $u$ on a nonempty open convex set $I \subseteq \mathbb{R}$ is $C^\infty$ at every point of
$I$. -/
theorem contDiffAt_top_of_satisfiesEulerLagrange4 {I : Set ℝ} (hI_ne : I.Nonempty)
    (hI_conv : Convex ℝ I) (hI_open : IsOpen I) {u : ℝ → ℝ}
    (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t) (hp : ∀ t ∈ I, deriv u t ≠ 0)
    (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t) :
    ∀ t ∈ I, ContDiffAt ℝ (⊤ : ℕ∞) u t := by
  rcases general_solution_eulerLagrange4_trichotomy hI_ne hI_conv hI_open hu hp hel with
    ⟨c, _, A, B, C, D, _, hsol⟩ | ⟨A, B, C, D, _, hsol⟩ | ⟨c, _, A, B, C, D, _, hsol⟩
  · intro t ht
    have hden := (hsol t ht).2.1
    have hsm : ContDiffAt ℝ (⊤ : ℕ∞) (moebiusExpCurve A B C D (Real.sqrt (2 * c))) t := by
      rw [moebiusExpCurve_def]
      fun_prop (disch := exact hden)
    exact hsm.congr_of_eventuallyEq
      (Filter.Eventually.mono (hI_open.mem_nhds ht) fun τ hτ ↦ (hsol τ hτ).2.2)
  · intro t ht
    have hden := (hsol t ht).2.1
    have hsm : ContDiffAt ℝ (⊤ : ℕ∞) (moebiusLinCurve A B C D) t := by
      rw [moebiusLinCurve_def]
      exact Dynamics.contDiffAt_moebius hden
    exact hsm.congr_of_eventuallyEq
      (Filter.Eventually.mono (hI_open.mem_nhds ht) fun τ hτ ↦ (hsol τ hτ).2.2)
  · intro t ht
    have hden := (hsol t ht).2.1
    have hsm : ContDiffAt ℝ (⊤ : ℕ∞) (moebiusTrigCurve A B C D (Real.sqrt (c / 2))) t := by
      rw [show moebiusTrigCurve A B C D (Real.sqrt (c / 2)) = fun τ ↦
        (A * Real.sin (Real.sqrt (c / 2) * τ) + B * Real.cos (Real.sqrt (c / 2) * τ)) /
          (C * Real.sin (Real.sqrt (c / 2) * τ) + D * Real.cos (Real.sqrt (c / 2) * τ)) by
        ext τ; simp]
      fun_prop (disch := exact hden)
    exact hsm.congr_of_eventuallyEq
      (Filter.Eventually.mono (hI_open.mem_nhds ht) fun τ hτ ↦ (hsol τ hτ).2.2.1)

end PointTransformationAndRegularity

section LinearizedODEAndModelBases

/-- Right-hand side $F_p(j^3 u) v' + F_q(j^3 u) v'' + F_r(j^3 u) v'''$ of the linearized
fourth-order Euler–Lagrange equation along $u$. -/
noncomputable def linearizedEL4RHS (u v : ℝ → ℝ) (t : ℝ) : ℝ :=
  jetPartialP eulerLagrangeJetRHS (jet3Prolong u t) * deriv v t +
    jetPartialQ eulerLagrangeJetRHS (jet3Prolong u t) * iteratedDeriv 2 v t +
    jetPartialR eulerLagrangeJetRHS (jet3Prolong u t) * iteratedDeriv 3 v t

theorem linearizedEL4RHS_def (u v : ℝ → ℝ) (t : ℝ) :
    linearizedEL4RHS u v t =
      jetPartialP eulerLagrangeJetRHS (jet3Prolong u t) * deriv v t +
        jetPartialQ eulerLagrangeJetRHS (jet3Prolong u t) * iteratedDeriv 2 v t +
        jetPartialR eulerLagrangeJetRHS (jet3Prolong u t) * iteratedDeriv 3 v t := by rfl

/-- Predicate asserting that $v$ satisfies the linearized fourth-order Euler–Lagrange equation
$v'''' = F_p(j^3 u) v' + F_q(j^3 u) v'' + F_r(j^3 u) v'''$ along $u$ at $t$. -/
def SatisfiesLinearizedEL4At (u v : ℝ → ℝ) (t : ℝ) : Prop :=
  iteratedDeriv 4 v t = linearizedEL4RHS u v t

theorem satisfiesLinearizedEL4At_def (u v : ℝ → ℝ) (t : ℝ) :
    SatisfiesLinearizedEL4At u v t = (iteratedDeriv 4 v t = linearizedEL4RHS u v t) := by rfl

@[simp, grind =]
theorem satisfiesLinearizedEL4At_iff {u v : ℝ → ℝ} {t : ℝ} :
    SatisfiesLinearizedEL4At u v t ↔ iteratedDeriv 4 v t = linearizedEL4RHS u v t := by
  exact Iff.rfl

private lemma iteratedDeriv_mul_deriv_le_four {u η : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 5 u t) (hη : ContDiffAt ℝ 4 η t) :
    deriv (fun τ ↦ deriv u τ * η τ) t =
        iteratedDeriv 2 u t * η t + deriv u t * deriv η t ∧
      iteratedDeriv 2 (fun τ ↦ deriv u τ * η τ) t =
        iteratedDeriv 3 u t * η t + 2 * iteratedDeriv 2 u t * deriv η t +
          deriv u t * iteratedDeriv 2 η t ∧
      iteratedDeriv 3 (fun τ ↦ deriv u τ * η τ) t =
        iteratedDeriv 4 u t * η t + 3 * iteratedDeriv 3 u t * deriv η t +
          3 * iteratedDeriv 2 u t * iteratedDeriv 2 η t + deriv u t * iteratedDeriv 3 η t ∧
      iteratedDeriv 4 (fun τ ↦ deriv u τ * η τ) t =
        iteratedDeriv 5 u t * η t + 4 * iteratedDeriv 4 u t * deriv η t +
          6 * iteratedDeriv 3 u t * iteratedDeriv 2 η t +
          4 * iteratedDeriv 2 u t * iteratedDeriv 3 η t + deriv u t * iteratedDeriv 4 η t := by
  have hev : ∀ᶠ τ in 𝓝 t, ContDiffAt ℝ 5 u τ ∧ ContDiffAt ℝ 4 η τ :=
    (hu.eventually (by norm_num)).and (hη.eventually (by norm_num))
  have hd1_ev : deriv (fun τ ↦ deriv u τ * η τ) =ᶠ[𝓝 t]
      fun τ ↦ iteratedDeriv 2 u τ * η τ + deriv u τ * deriv η τ :=
    hev.mono fun τ ⟨huτ, hητ⟩ ↦
      ((hasDerivAt_deriv huτ (n := 5) (by norm_num)).fun_mul
        ((hητ.differentiableAt (by norm_num)).hasDerivAt)).deriv
  have hd2_ev : deriv (deriv (fun τ ↦ deriv u τ * η τ)) =ᶠ[𝓝 t]
      fun τ ↦ iteratedDeriv 3 u τ * η τ + 2 * iteratedDeriv 2 u τ * deriv η τ +
        deriv u τ * iteratedDeriv 2 η τ :=
    hd1_ev.deriv.trans <| hev.mono fun τ ⟨huτ, hητ⟩ ↦ by
      have h1 := (hasDerivAt_iteratedDeriv huτ (n := 5) (k := 2) (by norm_num)).fun_mul
        ((hητ.differentiableAt (by norm_num)).hasDerivAt)
      have h2 := (hasDerivAt_deriv huτ (n := 5) (by norm_num)).fun_mul
        (hasDerivAt_deriv hητ (n := 4) (by norm_num))
      rw [(h1.fun_add h2).deriv]; ring
  have hd3_ev : deriv (deriv (deriv (fun τ ↦ deriv u τ * η τ))) =ᶠ[𝓝 t]
      fun τ ↦ iteratedDeriv 4 u τ * η τ + 3 * iteratedDeriv 3 u τ * deriv η τ +
        3 * iteratedDeriv 2 u τ * iteratedDeriv 2 η τ + deriv u τ * iteratedDeriv 3 η τ :=
    hd2_ev.deriv.trans <| hev.mono fun τ ⟨huτ, hητ⟩ ↦ by
      have h1 := (hasDerivAt_iteratedDeriv huτ (n := 5) (k := 3) (by norm_num)).fun_mul
        ((hητ.differentiableAt (by norm_num)).hasDerivAt)
      have h2 := ((hasDerivAt_iteratedDeriv huτ (n := 5) (k := 2) (by norm_num)).const_mul
        2).fun_mul (hasDerivAt_deriv hητ (n := 4) (by norm_num))
      have h3 := (hasDerivAt_deriv huτ (n := 5) (by norm_num)).fun_mul
        (hasDerivAt_iteratedDeriv hητ (n := 4) (k := 2) (by norm_num))
      rw [((h1.fun_add h2).fun_add h3).deriv]; ring
  have hd4_t : deriv (deriv (deriv (deriv (fun τ ↦ deriv u τ * η τ)))) t =
      iteratedDeriv 5 u t * η t + 4 * iteratedDeriv 4 u t * deriv η t +
        6 * iteratedDeriv 3 u t * iteratedDeriv 2 η t +
        4 * iteratedDeriv 2 u t * iteratedDeriv 3 η t + deriv u t * iteratedDeriv 4 η t := by
    rw [hd3_ev.deriv_eq]
    have h1 := (hasDerivAt_iteratedDeriv hu (n := 5) (k := 4) (by norm_num)).fun_mul
      ((hη.differentiableAt (by norm_num)).hasDerivAt)
    have h2 := ((hasDerivAt_iteratedDeriv hu (n := 5) (k := 3) (by norm_num)).const_mul 3).fun_mul
      (hasDerivAt_deriv hη (n := 4) (by norm_num))
    have h3 := ((hasDerivAt_iteratedDeriv hu (n := 5) (k := 2) (by norm_num)).const_mul 3).fun_mul
      (hasDerivAt_iteratedDeriv hη (n := 4) (k := 2) (by norm_num))
    have h4 := (hasDerivAt_deriv hu (n := 5) (by norm_num)).fun_mul
      (hasDerivAt_iteratedDeriv hη (n := 4) (k := 3) (by norm_num))
    rw [(((h1.fun_add h2).fun_add h3).fun_add h4).deriv]; ring
  refine ⟨hd1_ev.eq_of_nhds, ?_, ?_, ?_⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hd2_ev.eq_of_nhds
  · rw [show iteratedDeriv 3 (fun τ ↦ deriv u τ * η τ) t =
      deriv (deriv (deriv (fun τ ↦ deriv u τ * η τ))) t by
      simp [iteratedDeriv_succ, iteratedDeriv_zero]]
    exact hd3_ev.eq_of_nhds
  · rw [show iteratedDeriv 4 (fun τ ↦ deriv u τ * η τ) t =
      deriv (deriv (deriv (deriv (fun τ ↦ deriv u τ * η τ)))) t by
      simp [iteratedDeriv_succ, iteratedDeriv_zero]]
    exact hd4_t

/-- **Linearization gauge reduction**: along any $C^4$ regular solution $u$ of `\eqref{eq_EL4}` on
a nonempty open convex set $I \subseteq \mathbb{R}$, $v = u' \eta$ satisfies the linearized
fourth-order equation at $t \in I$ if and only if $\eta''''(t) + 2 S(u)(t) \eta''(t) = 0$. -/
theorem satisfiesLinearizedEL4At_mul_deriv_iff {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_open : IsOpen I) {u η : ℝ → ℝ} {t : ℝ} (ht : t ∈ I)
    (hu : ∀ τ ∈ I, ContDiffAt ℝ 4 u τ) (hp : ∀ τ ∈ I, deriv u τ ≠ 0)
    (hel : ∀ τ ∈ I, SatisfiesEulerLagrange4At u τ) (hη : ContDiffAt ℝ 4 η t) :
    SatisfiesLinearizedEL4At u (fun τ ↦ deriv u τ * η τ) t ↔
      iteratedDeriv 4 η t + 2 * Dynamics.schwarzian u t * iteratedDeriv 2 η t = 0 := by
  have hu_top := contDiffAt_top_of_satisfiesEulerLagrange4 ⟨t, ht⟩ hI_conv hI_open hu hp hel
  have hu5 : ContDiffAt ℝ 5 u t := (hu_top t ht).of_le (by simp)
  obtain ⟨hd1, hd2, hd3, hd4⟩ := iteratedDeriv_mul_deriv_le_four hu5 hη
  have hpt : deriv u t ≠ 0 := hp t ht
  have hev4 : iteratedDeriv 4 u =ᶠ[𝓝 t] fun τ ↦
      -3 * iteratedDeriv 2 u τ ^ 3 / deriv u τ ^ 2 +
        4 * iteratedDeriv 2 u τ * iteratedDeriv 3 u τ / deriv u τ := by
    filter_upwards [hI_open.mem_nhds ht] with τ hτ
    rw [(satisfiesEulerLagrange4At_iff_eulerLagrangeJetRHS (hp τ hτ)).mp (hel τ hτ),
      eulerLagrangeJetRHS_def, jet3Prolong_p, jet3Prolong_q, jet3Prolong_r]
  have hd_u4 : iteratedDeriv 4 u t =
      -3 * iteratedDeriv 2 u t ^ 3 / deriv u t ^ 2 +
        4 * iteratedDeriv 2 u t * iteratedDeriv 3 u t / deriv u t := hev4.eq_of_nhds
  have hd_u5 : iteratedDeriv 5 u t =
      ((-9 * iteratedDeriv 2 u t ^ 2 * iteratedDeriv 3 u t) * deriv u t ^ 2 -
          (-3 * iteratedDeriv 2 u t ^ 3) * (2 * deriv u t * iteratedDeriv 2 u t)) /
          deriv u t ^ 4 +
        ((4 * iteratedDeriv 3 u t ^ 2 + 4 * iteratedDeriv 2 u t * iteratedDeriv 4 u t) *
            deriv u t -
          (4 * iteratedDeriv 2 u t * iteratedDeriv 3 u t) * iteratedDeriv 2 u t) /
          deriv u t ^ 2 := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, iteratedDeriv_succ, hev4.deriv_eq]
    have hp1 := hasDerivAt_deriv hu5 (n := 5) (by norm_num)
    have hq1 : HasDerivAt (iteratedDeriv 2 u) (iteratedDeriv 3 u t) t :=
      hasDerivAt_iteratedDeriv hu5 (n := 5) (k := 2) (by norm_num)
    have hr1 : HasDerivAt (iteratedDeriv 3 u) (iteratedDeriv 4 u t) t :=
      hasDerivAt_iteratedDeriv hu5 (n := 5) (k := 3) (by norm_num)
    have hterm1 := (((hq1.fun_pow 3).const_mul (-3)).fun_div (hp1.fun_pow 2)
      (pow_ne_zero 2 hpt))
    have hterm2 := (((hq1.const_mul 4).fun_mul hr1).fun_div hp1 hpt)
    exact ((hterm1.fun_add hterm2).congr_deriv
      (by push_cast; norm_num; field_simp [hpt]; ring)).deriv
  have hp_jet : (jet3Prolong u t).2.2.1 ≠ 0 := by rw [jet3Prolong_p]; exact hpt
  have hFp := jetPartialP_eulerLagrangeJetRHS hp_jet
  have hFq := jetPartialQ_eulerLagrangeJetRHS hp_jet
  have hFr := jetPartialR_eulerLagrangeJetRHS hp_jet
  simp only [jet3Prolong_p, jet3Prolong_q, jet3Prolong_r] at hFp hFq hFr
  rw [satisfiesLinearizedEL4At_iff, linearizedEL4RHS_def, hd1, hd2, hd3, hd4, hFp, hFq, hFr,
    hd_u5, hd_u4]
  have hdiff :
      (iteratedDeriv 5 u t * η t + 4 * iteratedDeriv 4 u t * deriv η t +
          6 * iteratedDeriv 3 u t * iteratedDeriv 2 η t +
          4 * iteratedDeriv 2 u t * iteratedDeriv 3 η t + deriv u t * iteratedDeriv 4 η t) -
        linearizedEL4RHS u (fun τ ↦ deriv u τ * η τ) t =
      deriv u t * (iteratedDeriv 4 η t + 2 * Dynamics.schwarzian u t * iteratedDeriv 2 η t) := by
    rw [linearizedEL4RHS_def, hd1, hd2, hd3, hFp, hFq, hFr, Dynamics.schwarzian_def, hd_u5, hd_u4]
    field_simp [hpt]; ring
  constructor <;> intro h
  · have hmul : deriv u t *
        (iteratedDeriv 4 η t + 2 * Dynamics.schwarzian u t * iteratedDeriv 2 η t) = 0 := by
      rw [← hdiff, linearizedEL4RHS_def, hd1, hd2, hd3, hFp, hFq, hFr, hd_u5, hd_u4]
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left hpt
  · have hmul : deriv u t *
        (iteratedDeriv 4 η t + 2 * Dynamics.schwarzian u t * iteratedDeriv 2 η t) = 0 := by
      rw [h, mul_zero]
    rw [← hdiff, linearizedEL4RHS_def, hd1, hd2, hd3, hFp, hFq, hFr, hd_u5, hd_u4] at hmul
    linarith

/-- Quotient form of `satisfiesLinearizedEL4At_mul_deriv_iff`: for $C^4$ variation $v$, $v$ solves
the linearized fourth-order equation along $u$ at $t \in I$ iff $\eta = v / u'$ satisfies
$\eta''''(t) + 2 S(u)(t) \eta''(t) = 0$. -/
theorem satisfiesLinearizedEL4At_iff_div_deriv {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_open : IsOpen I) {u v : ℝ → ℝ} {t : ℝ} (ht : t ∈ I)
    (hu : ∀ τ ∈ I, ContDiffAt ℝ 4 u τ) (hp : ∀ τ ∈ I, deriv u τ ≠ 0)
    (hel : ∀ τ ∈ I, SatisfiesEulerLagrange4At u τ) (hv : ContDiffAt ℝ 4 v t) :
    SatisfiesLinearizedEL4At u v t ↔
      iteratedDeriv 4 (fun τ ↦ v τ / deriv u τ) t +
        2 * Dynamics.schwarzian u t * iteratedDeriv 2 (fun τ ↦ v τ / deriv u τ) t = 0 := by
  have hu_top := contDiffAt_top_of_satisfiesEulerLagrange4 ⟨t, ht⟩ hI_conv hI_open hu hp hel
  have hdu_cd : ContDiffAt ℝ 4 (deriv u) t :=
    ((hu_top t ht).of_le (by simp : (5 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).derivWithin
      (m := 4) (by norm_num)
  have hη_cd : ContDiffAt ℝ 4 (fun τ ↦ v τ / deriv u τ) t := hv.div hdu_cd (hp t ht)
  have hev : (fun τ ↦ deriv u τ * (v τ / deriv u τ)) =ᶠ[𝓝 t] v := by
    filter_upwards [hI_open.mem_nhds ht] with τ hτ
    exact mul_div_cancel₀ (v τ) (hp τ hτ)
  have hcongr : SatisfiesLinearizedEL4At u (fun τ ↦ deriv u τ * (v τ / deriv u τ)) t ↔
      SatisfiesLinearizedEL4At u v t := by
    simp only [satisfiesLinearizedEL4At_iff, linearizedEL4RHS_def, hev.deriv_eq,
      hev.iteratedDeriv_eq 2, hev.iteratedDeriv_eq 3, hev.iteratedDeriv_eq 4]
  exact hcongr.symm.trans (satisfiesLinearizedEL4At_mul_deriv_iff hI_conv hI_open ht hu hp hel
    hη_cd)

/-- Explicit linearization at $u(t) = e^t$: $v'''' = 4 v''' - 5 v'' + 2 v'$. -/
theorem satisfiesLinearizedEL4At_exp_iff (v : ℝ → ℝ) (t : ℝ) :
    SatisfiesLinearizedEL4At Real.exp v t ↔
      iteratedDeriv 4 v t =
        4 * iteratedDeriv 3 v t - 5 * iteratedDeriv 2 v t + 2 * deriv v t := by
  have hp : (jet3Prolong Real.exp t).2.2.1 ≠ 0 := by
    rw [jet3Prolong_p, Real.deriv_exp]; exact Real.exp_ne_zero t
  have hit (k : ℕ) : iteratedDeriv k Real.exp t = Real.exp t := by
    rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
  rw [satisfiesLinearizedEL4At_iff, linearizedEL4RHS_def,
    jetPartialP_eulerLagrangeJetRHS hp, jetPartialQ_eulerLagrangeJetRHS hp,
    jetPartialR_eulerLagrangeJetRHS hp, jet3Prolong_p, jet3Prolong_q, jet3Prolong_r,
    Real.deriv_exp, hit 2, hit 3]
  field_simp [Real.exp_ne_zero t]
  constructor <;> intro h <;> linarith

/-- General solution $v(t) = \alpha e^t + \beta t e^t + \gamma e^{2t} + \delta$ of the linearized
equation at $u = \exp$. -/
noncomputable def expLinSol (α β γ δ t : ℝ) : ℝ :=
  α * Real.exp t + β * t * Real.exp t + γ * Real.exp (2 * t) + δ

theorem expLinSol_def (α β γ δ : ℝ) :
    expLinSol α β γ δ =
      fun t ↦ α * Real.exp t + β * t * Real.exp t + γ * Real.exp (2 * t) + δ := by rfl

@[simp, grind =]
theorem expLinSol_apply (α β γ δ t : ℝ) :
    expLinSol α β γ δ t =
      α * Real.exp t + β * t * Real.exp t + γ * Real.exp (2 * t) + δ := by rfl

/-- Every `expLinSol α β γ δ` satisfies the linearized equation along `Real.exp` everywhere. -/
theorem satisfiesLinearizedEL4At_expLinSol (α β γ δ t : ℝ) :
    SatisfiesLinearizedEL4At Real.exp (expLinSol α β γ δ) t := by
  let η : ℝ → ℝ := fun τ ↦ α + β * τ + γ * Real.exp τ + δ * Real.exp (-τ)
  have hmul : expLinSol α β γ δ = fun τ ↦ deriv Real.exp τ * η τ := by
    ext τ; rw [expLinSol_apply, Real.deriv_exp]; dsimp only [η]
    have h2 : Real.exp (2 * τ) = Real.exp τ * Real.exp τ := by rw [← Real.exp_add]; ring_nf
    have hneg : Real.exp τ * Real.exp (-τ) = 1 := by rw [← Real.exp_add]; simp
    linear_combination γ * h2 - δ * hneg
  rw [hmul, satisfiesLinearizedEL4At_mul_deriv_iff convex_univ isOpen_univ (Set.mem_univ t)
    (fun _ _ ↦ Real.contDiff_exp.contDiffAt)
    (fun τ _ ↦ by rw [Real.deriv_exp]; exact Real.exp_ne_zero τ)
    (fun τ _ ↦ satisfiesEulerLagrange4At_exp τ) (by dsimp only [η]; fun_prop), schwarzian_exp t]
  have hexp_neg : ∀ z : ℝ, HasDerivAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-z)) z := fun z ↦
    (((hasDerivAt_id' z).fun_neg).exp).congr_deriv (by ring)
  have hd1 : deriv η = fun τ ↦ β + γ * Real.exp τ - δ * Real.exp (-τ) := by
    ext τ
    exact (((((hasDerivAt_const τ α).fun_add ((hasDerivAt_id' τ).const_mul β)).fun_add
      ((Real.hasDerivAt_exp τ).const_mul γ)).fun_add
      ((hexp_neg τ).const_mul δ)).congr_deriv (by ring)).deriv
  have hd2 : iteratedDeriv 2 η = fun τ ↦ γ * Real.exp τ + δ * Real.exp (-τ) := by
    ext τ; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact (((((hasDerivAt_const τ β).fun_add ((Real.hasDerivAt_exp τ).const_mul γ)).fun_sub
      ((hexp_neg τ).const_mul δ))).congr_deriv (by ring)).deriv
  have hd3 : iteratedDeriv 3 η = fun τ ↦ γ * Real.exp τ - δ * Real.exp (-τ) := by
    ext τ; rw [iteratedDeriv_succ, hd2]
    exact ((((Real.hasDerivAt_exp τ).const_mul γ).fun_add
      ((hexp_neg τ).const_mul δ)).congr_deriv (by ring)).deriv
  have hd4 : iteratedDeriv 4 η t = γ * Real.exp t + δ * Real.exp (-t) := by
    rw [iteratedDeriv_succ, hd3]
    exact ((((Real.hasDerivAt_exp t).const_mul γ).fun_sub
      ((hexp_neg t).const_mul δ)).congr_deriv (by ring)).deriv
  rw [hd4, hd2]; ring

/-- Explicit linearization at $u(t) = \tan t$ ($\cos t \ne 0$):
$v'''' = 8 \tan t \, v''' + (8 - 12 \tan^2 t) v'' - 16 \tan t \, v'$. -/
theorem satisfiesLinearizedEL4At_tan_iff (v : ℝ → ℝ) {t : ℝ} (hcos : Real.cos t ≠ 0) :
    SatisfiesLinearizedEL4At Real.tan v t ↔
      iteratedDeriv 4 v t =
        8 * Real.tan t * iteratedDeriv 3 v t +
          (8 - 12 * Real.tan t ^ 2) * iteratedDeriv 2 v t -
          16 * Real.tan t * deriv v t := by
  have hopen : ∀ᶠ τ in 𝓝 t, Real.cos τ ≠ 0 :=
    Real.continuous_cos.continuousAt.eventually_ne hcos
  have htan : ∀ τ, Real.cos τ ≠ 0 → HasDerivAt Real.tan (1 + Real.tan τ ^ 2) τ := fun τ hτ ↦ by
    convert Real.hasDerivAt_tan hτ using 1
    rw [Real.tan_eq_sin_div_cos]; have h1 := Real.sin_sq_add_cos_sq τ; field_simp [hτ]; linarith
  have hd1_ev : deriv Real.tan =ᶠ[𝓝 t] fun τ ↦ 1 + Real.tan τ ^ 2 :=
    hopen.mono fun τ hτ ↦ (htan τ hτ).deriv
  have hd2_ev : deriv (deriv Real.tan) =ᶠ[𝓝 t]
      fun τ ↦ 2 * Real.tan τ * (1 + Real.tan τ ^ 2) :=
    hd1_ev.deriv.trans (hopen.mono fun τ hτ ↦ by
      convert ((hasDerivAt_const τ (1 : ℝ)).fun_add ((htan τ hτ).fun_pow 2)).deriv using 1; ring)
  have hd3_t : iteratedDeriv 3 Real.tan t =
      (2 + 6 * Real.tan t ^ 2) * (1 + Real.tan t ^ 2) := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]; rw [hd2_ev.deriv_eq]
    have ht0 := htan t hcos
    convert (((ht0.const_mul 2).fun_mul
      ((hasDerivAt_const t (1 : ℝ)).fun_add (ht0.fun_pow 2)))).deriv using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hd1_t : deriv Real.tan t = 1 + Real.tan t ^ 2 := hd1_ev.eq_of_nhds
  have hd2_t : iteratedDeriv 2 Real.tan t = 2 * Real.tan t * (1 + Real.tan t ^ 2) := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]; exact hd2_ev.eq_of_nhds
  have hp_ne : 1 + Real.tan t ^ 2 ≠ 0 := by positivity
  have hp : (jet3Prolong Real.tan t).2.2.1 ≠ 0 := by rw [jet3Prolong_p, hd1_t]; exact hp_ne
  rw [satisfiesLinearizedEL4At_iff, linearizedEL4RHS_def,
    jetPartialP_eulerLagrangeJetRHS hp, jetPartialQ_eulerLagrangeJetRHS hp,
    jetPartialR_eulerLagrangeJetRHS hp, jet3Prolong_p, jet3Prolong_q, jet3Prolong_r,
    hd1_t, hd2_t, hd3_t]
  field_simp [hp_ne]; ring_nf

/-- General solution $v(t) = \alpha \tan t + \beta (t / \cos^2 t) + \gamma \tan^2 t + \delta$ of
the linearized equation at $u = \tan$. -/
noncomputable def tanLinSol (α β γ δ t : ℝ) : ℝ :=
  α * Real.tan t + β * (t / Real.cos t ^ 2) + γ * Real.tan t ^ 2 + δ

theorem tanLinSol_def (α β γ δ : ℝ) :
    tanLinSol α β γ δ =
      fun t ↦ α * Real.tan t + β * (t / Real.cos t ^ 2) + γ * Real.tan t ^ 2 + δ := by rfl

@[simp, grind =]
theorem tanLinSol_apply (α β γ δ t : ℝ) :
    tanLinSol α β γ δ t =
      α * Real.tan t + β * (t / Real.cos t ^ 2) + γ * Real.tan t ^ 2 + δ := by rfl

/-- Every `tanLinSol α β γ δ` satisfies the linearized equation along `Real.tan` wherever
$\cos t \ne 0$. -/
theorem satisfiesLinearizedEL4At_tanLinSol (α β γ δ : ℝ) {t : ℝ} (hcos : Real.cos t ≠ 0) :
    SatisfiesLinearizedEL4At Real.tan (tanLinSol α β γ δ) t := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp
    (isOpen_compl_singleton.preimage Real.continuous_cos) t hcos
  let I : Set ℝ := Metric.ball t r
  have hI_open : IsOpen I := Metric.isOpen_ball
  have hI_conv : Convex ℝ I := convex_ball t r
  have ht_mem : t ∈ I := Metric.mem_ball_self hr_pos
  have hcos_I : ∀ τ ∈ I, Real.cos τ ≠ 0 := fun τ hτ ↦ hr_sub hτ
  have htan_eq : ∀ τ, Real.tan τ = moebiusTanCurve 1 0 0 1 1 τ := fun τ ↦ by
    simp [moebiusTanCurve_apply]
  have hu_cd : ∀ τ ∈ I, ContDiffAt ℝ 4 Real.tan τ := fun τ hτ ↦
    Real.contDiffAt_tan.mpr (hcos_I τ hτ)
  have hp_I : ∀ τ ∈ I, deriv Real.tan τ ≠ 0 := fun τ hτ ↦ by
    rw [funext htan_eq]
    exact deriv_moebiusTanCurve_ne_zero one_ne_zero (by norm_num)
      (by simpa using hcos_I τ hτ) (by norm_num)
  have hel_I : ∀ τ ∈ I, SatisfiesEulerLagrange4At Real.tan τ := fun τ hτ ↦ by
    rw [funext htan_eq]
    exact satisfiesEulerLagrange4At_moebiusTanCurve one_ne_zero (by norm_num)
      (by simpa using hcos_I τ hτ) (by norm_num)
  have hS_t : Dynamics.schwarzian Real.tan t = 2 := by
    rw [funext htan_eq]
    simpa using schwarzian_moebiusTanCurve (A := 1) (B := 0) (C := 0) (D := 1) (ω := 1) (t := t)
      one_ne_zero (by norm_num) (by simpa using hcos) (by norm_num)
  let η : ℝ → ℝ := fun τ ↦
    (α / 2) * Real.sin (2 * τ) + β * τ +
      ((δ - γ) / 2) * Real.cos (2 * τ) + (γ + δ) / 2
  have hev : (fun τ ↦ deriv Real.tan τ * η τ) =ᶠ[𝓝 t] tanLinSol α β γ δ := by
    filter_upwards [hI_open.mem_nhds ht_mem] with τ hτ
    have hcτ : Real.cos τ ≠ 0 := hcos_I τ hτ
    rw [Real.deriv_tan, tanLinSol_apply, Real.tan_eq_sin_div_cos]
    dsimp only [η]
    have hs2 : Real.sin (2 * τ) = 2 * Real.sin τ * Real.cos τ := Real.sin_two_mul τ
    have hc2 : Real.cos (2 * τ) = Real.cos τ ^ 2 - Real.sin τ ^ 2 := Real.cos_two_mul' τ
    have hsq : Real.sin τ ^ 2 + Real.cos τ ^ 2 = 1 := Real.sin_sq_add_cos_sq τ
    rw [hs2, hc2]
    field_simp [hcτ]
    linear_combination -(γ + δ) * hsq
  have hcongr : SatisfiesLinearizedEL4At Real.tan (fun τ ↦ deriv Real.tan τ * η τ) t ↔
      SatisfiesLinearizedEL4At Real.tan (tanLinSol α β γ δ) t := by
    simp only [satisfiesLinearizedEL4At_iff, linearizedEL4RHS_def, hev.deriv_eq,
      hev.iteratedDeriv_eq 2, hev.iteratedDeriv_eq 3, hev.iteratedDeriv_eq 4]
  rw [← hcongr, satisfiesLinearizedEL4At_mul_deriv_iff hI_conv hI_open ht_mem hu_cd hp_I hel_I
    (by dsimp only [η]; fun_prop), hS_t]
  have hsin : ∀ z : ℝ, HasDerivAt (fun τ ↦ Real.sin (2 * τ)) (2 * Real.cos (2 * z)) z := fun z ↦
    (((hasDerivAt_id' z).const_mul (2 : ℝ)).sin).congr_deriv (by ring)
  have hcos2 : ∀ z : ℝ, HasDerivAt (fun τ ↦ Real.cos (2 * τ)) (-2 * Real.sin (2 * z)) z :=
    fun z ↦ (((hasDerivAt_id' z).const_mul (2 : ℝ)).cos).congr_deriv (by ring)
  have hd1 : deriv η = fun τ ↦
      α * Real.cos (2 * τ) + β - (δ - γ) * Real.sin (2 * τ) := by
    ext τ
    exact ((((((hsin τ).const_mul (α / 2)).fun_add ((hasDerivAt_id' τ).const_mul β)).fun_add
      ((hcos2 τ).const_mul ((δ - γ) / 2))).fun_add
      (hasDerivAt_const τ ((γ + δ) / 2))).congr_deriv (by ring)).deriv
  have hd2 : iteratedDeriv 2 η = fun τ ↦
      -2 * α * Real.sin (2 * τ) - 2 * (δ - γ) * Real.cos (2 * τ) := by
    ext τ; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact (((((hcos2 τ).const_mul α).fun_add (hasDerivAt_const τ β)).fun_sub
      ((hsin τ).const_mul (δ - γ))).congr_deriv (by ring)).deriv
  have hd3 : iteratedDeriv 3 η = fun τ ↦
      -4 * α * Real.cos (2 * τ) + 4 * (δ - γ) * Real.sin (2 * τ) := by
    ext τ; rw [iteratedDeriv_succ, hd2]
    exact ((((hsin τ).const_mul (-2 * α)).fun_sub
      ((hcos2 τ).const_mul (2 * (δ - γ)))).congr_deriv (by ring)).deriv
  have hd4 : iteratedDeriv 4 η t =
      8 * α * Real.sin (2 * t) + 8 * (δ - γ) * Real.cos (2 * t) := by
    rw [iteratedDeriv_succ, hd3]
    exact ((((hcos2 t).const_mul (-4 * α)).fun_add
      ((hsin t).const_mul (4 * (δ - γ)))).congr_deriv (by ring)).deriv
  rw [hd4, hd2]; ring

/-- Explicit linearization at $u(t) = t$: $v'''' = 0$. -/
theorem satisfiesLinearizedEL4At_id_iff (v : ℝ → ℝ) (t : ℝ) :
    SatisfiesLinearizedEL4At id v t ↔ iteratedDeriv 4 v t = 0 := by
  have hp : (jet3Prolong id t).2.2.1 ≠ 0 := by rw [jet3Prolong_p, deriv_id]; exact one_ne_zero
  have hd2 : iteratedDeriv 2 (id : ℝ → ℝ) t = 0 := by
    simp [iteratedDeriv_succ, iteratedDeriv_zero]
  have hd3 : iteratedDeriv 3 (id : ℝ → ℝ) t = 0 := by
    simp [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [satisfiesLinearizedEL4At_iff, linearizedEL4RHS_def,
    jetPartialP_eulerLagrangeJetRHS hp, jetPartialQ_eulerLagrangeJetRHS hp,
    jetPartialR_eulerLagrangeJetRHS hp, jet3Prolong_p, jet3Prolong_q, jet3Prolong_r,
    deriv_id, hd2, hd3]
  simp

/-- General cubic polynomial solution $v(t) = \alpha t^3 + \beta t^2 + \gamma t + \delta$ of the
linearized equation at $u = \mathrm{id}$. -/
def idLinSol (α β γ δ t : ℝ) : ℝ :=
  α * t ^ 3 + β * t ^ 2 + γ * t + δ

theorem idLinSol_def (α β γ δ : ℝ) :
    idLinSol α β γ δ = fun t ↦ α * t ^ 3 + β * t ^ 2 + γ * t + δ := by rfl

@[simp, grind =]
theorem idLinSol_apply (α β γ δ t : ℝ) :
    idLinSol α β γ δ t = α * t ^ 3 + β * t ^ 2 + γ * t + δ := by rfl

/-- Every `idLinSol α β γ δ` satisfies the linearized equation along `id` everywhere. -/
theorem satisfiesLinearizedEL4At_idLinSol (α β γ δ t : ℝ) :
    SatisfiesLinearizedEL4At id (idLinSol α β γ δ) t := by
  rw [satisfiesLinearizedEL4At_id_iff]
  have hd1 : deriv (idLinSol α β γ δ) = fun τ ↦ 3 * α * τ ^ 2 + 2 * β * τ + γ := by
    ext τ; rw [idLinSol_def]
    exact ((((((hasDerivAt_pow 3 τ).const_mul α).fun_add
      ((hasDerivAt_pow 2 τ).const_mul β)).fun_add
      ((hasDerivAt_id' τ).const_mul γ)).fun_add
      (hasDerivAt_const τ δ)).congr_deriv (by ring)).deriv
  have hd2 : iteratedDeriv 2 (idLinSol α β γ δ) = fun τ ↦ 6 * α * τ + 2 * β := by
    ext τ; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact ((((((hasDerivAt_pow 2 τ).const_mul (3 * α)).fun_add
      ((hasDerivAt_id' τ).const_mul (2 * β))).fun_add
      (hasDerivAt_const τ γ))).congr_deriv (by ring)).deriv
  have hd3 : iteratedDeriv 3 (idLinSol α β γ δ) = fun _ ↦ 6 * α := by
    ext τ; rw [iteratedDeriv_succ, hd2]
    exact ((((hasDerivAt_id' τ).const_mul (6 * α)).fun_add
      (hasDerivAt_const τ (2 * β))).congr_deriv (by ring)).deriv
  rw [iteratedDeriv_succ, hd3, deriv_const]

end LinearizedODEAndModelBases

section TangentSolutionSpace

private noncomputable def extendZeroFun (I : Set ℝ) (v : I → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if ht : t ∈ I then v ⟨t, ht⟩ else 0

/-- Zero-extension linear map sending $v : I \to \mathbb{R}$ to $\mathbb{R} \to \mathbb{R}$ by
extending by $0$ outside $I$. -/
noncomputable def extendZero (I : Set ℝ) : (I → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun := extendZeroFun I
  map_add' v₁ v₂ := by
    classical
    ext t; simp only [Pi.add_apply]; unfold extendZeroFun; split_ifs with ht <;> simp
  map_smul' c v := by
    classical
    ext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    unfold extendZeroFun; split_ifs with ht <;> simp

@[simp, grind =]
theorem extendZero_apply_mem {I : Set ℝ} (v : I → ℝ) (t : I) :
    extendZero I v t.1 = v t := by
  classical
  change extendZeroFun I v t.1 = v t
  unfold extendZeroFun
  split_ifs with ht
  · rfl
  · exact (ht t.2).elim

/-- On an open set $I \subseteq \mathbb{R}$, extending `fun x : I ↦ g x.1` by zero agrees with $g$
on a neighborhood of every $t \in I$. -/
theorem extendZero_domRestrict_eventuallyEq {I : Set ℝ} (hI_open : IsOpen I) (g : ℝ → ℝ)
    {t : ℝ} (ht : t ∈ I) :
    extendZero I (fun x : I ↦ g x.1) =ᶠ[𝓝 t] g := by
  filter_upwards [hI_open.mem_nhds ht] with τ hτ
  exact extendZero_apply_mem (fun x : I ↦ g x.1) ⟨τ, hτ⟩

/-- The real vector space $T_u \mathcal{M}$ of $C^4$ solutions on $I$ of the linearized
fourth-order Euler–Lagrange equation along $u$. -/
noncomputable def LinearizedSolSpace (I : Set ℝ) (u : ℝ → ℝ) : Submodule ℝ (I → ℝ) where
  carrier := { v : I → ℝ | ∀ t ∈ I,
    ContDiffAt ℝ 4 (extendZero I v) t ∧ SatisfiesLinearizedEL4At u (extendZero I v) t }
  zero_mem' := by
    intro t _
    have hz : extendZero I 0 = 0 := map_zero (extendZero I)
    rw [hz]
    refine ⟨contDiffAt_const, ?_⟩
    rw [satisfiesLinearizedEL4At_iff, linearizedEL4RHS_def]
    simp [show (0 : ℝ → ℝ) = fun _ ↦ (0 : ℝ) from rfl]
  add_mem' {v₁ v₂} hv₁ hv₂ := by
    intro t ht
    rw [map_add]
    obtain ⟨hcd₁, hode₁⟩ := hv₁ t ht
    obtain ⟨hcd₂, hode₂⟩ := hv₂ t ht
    refine ⟨hcd₁.add hcd₂, ?_⟩
    have hev : ∀ᶠ τ in 𝓝 t,
        ContDiffAt ℝ 4 (extendZero I v₁) τ ∧ ContDiffAt ℝ 4 (extendZero I v₂) τ :=
      (hcd₁.eventually (by norm_num)).and (hcd₂.eventually (by norm_num))
    have hd1_ev : deriv (extendZero I v₁ + extendZero I v₂) =ᶠ[𝓝 t]
        fun τ ↦ deriv (extendZero I v₁) τ + deriv (extendZero I v₂) τ :=
      hev.mono fun τ ⟨h₁, h₂⟩ ↦
        (((h₁.differentiableAt (by norm_num)).hasDerivAt).fun_add
          ((h₂.differentiableAt (by norm_num)).hasDerivAt)).deriv
    have hd2_ev : deriv (deriv (extendZero I v₁ + extendZero I v₂)) =ᶠ[𝓝 t]
        fun τ ↦ iteratedDeriv 2 (extendZero I v₁) τ + iteratedDeriv 2 (extendZero I v₂) τ :=
      hd1_ev.deriv.trans <| hev.mono fun τ ⟨h₁, h₂⟩ ↦
        ((hasDerivAt_deriv h₁ (n := 4) (by norm_num)).fun_add
          (hasDerivAt_deriv h₂ (n := 4) (by norm_num))).deriv
    have hd3_ev : deriv (deriv (deriv (extendZero I v₁ + extendZero I v₂))) =ᶠ[𝓝 t]
        fun τ ↦ iteratedDeriv 3 (extendZero I v₁) τ + iteratedDeriv 3 (extendZero I v₂) τ :=
      hd2_ev.deriv.trans <| hev.mono fun τ ⟨h₁, h₂⟩ ↦
        ((hasDerivAt_iteratedDeriv h₁ (n := 4) (k := 2) (by norm_num)).fun_add
          (hasDerivAt_iteratedDeriv h₂ (n := 4) (k := 2) (by norm_num))).deriv
    have hd4 : iteratedDeriv 4 (extendZero I v₁ + extendZero I v₂) t =
        iteratedDeriv 4 (extendZero I v₁) t + iteratedDeriv 4 (extendZero I v₂) t := by
      rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ,
        show iteratedDeriv 3 (extendZero I v₁ + extendZero I v₂) =
          deriv (deriv (deriv (extendZero I v₁ + extendZero I v₂))) by
          ext τ; simp [iteratedDeriv_succ, iteratedDeriv_zero],
        hd3_ev.deriv_eq]
      exact ((hasDerivAt_iteratedDeriv hcd₁ (n := 4) (k := 3) (by norm_num)).fun_add
        (hasDerivAt_iteratedDeriv hcd₂ (n := 4) (k := 3) (by norm_num))).deriv
    have hd1 : deriv (extendZero I v₁ + extendZero I v₂) t =
        deriv (extendZero I v₁) t + deriv (extendZero I v₂) t := hd1_ev.eq_of_nhds
    have hd2 : iteratedDeriv 2 (extendZero I v₁ + extendZero I v₂) t =
        iteratedDeriv 2 (extendZero I v₁) t + iteratedDeriv 2 (extendZero I v₂) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hd2_ev.eq_of_nhds
    have hd3 : iteratedDeriv 3 (extendZero I v₁ + extendZero I v₂) t =
        iteratedDeriv 3 (extendZero I v₁) t + iteratedDeriv 3 (extendZero I v₂) t := by
      rw [show iteratedDeriv 3 (extendZero I v₁ + extendZero I v₂) t =
        deriv (deriv (deriv (extendZero I v₁ + extendZero I v₂))) t by
        simp [iteratedDeriv_succ, iteratedDeriv_zero]]
      exact hd3_ev.eq_of_nhds
    rw [satisfiesLinearizedEL4At_iff] at hode₁ hode₂ ⊢
    rw [linearizedEL4RHS_def] at hode₁ hode₂ ⊢
    rw [hd4, hd1, hd2, hd3]; linarith
  smul_mem' c {v} hv := by
    intro t ht
    rw [map_smul]
    obtain ⟨hcd, hode⟩ := hv t ht
    refine ⟨contDiffAt_const.smul hcd, ?_⟩
    have hfn : c • extendZero I v = fun τ ↦ c * extendZero I v τ := rfl
    rw [satisfiesLinearizedEL4At_iff, linearizedEL4RHS_def] at hode ⊢
    rw [hfn, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field, deriv_const_mul_field]; linear_combination c * hode

@[simp, grind =]
theorem mem_linearizedSolSpace_iff {I : Set ℝ} {u : ℝ → ℝ} {v : I → ℝ} :
    v ∈ LinearizedSolSpace I u ↔ ∀ t ∈ I,
      ContDiffAt ℝ 4 (extendZero I v) t ∧ SatisfiesLinearizedEL4At u (extendZero I v) t := by
  exact Iff.rfl

/-- Cauchy 3-jet evaluation linear map $v \mapsto (v(t_0), v'(t_0), v''(t_0), v'''(t_0))$ on
`LinearizedSolSpace I u` at a basepoint $t_0 \in I$. -/
noncomputable def jet3EvalMap (I : Set ℝ) (u : ℝ → ℝ) (t₀ : I) :
    LinearizedSolSpace I u →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v := ![v.1 t₀, deriv (extendZero I v.1) t₀.1,
    iteratedDeriv 2 (extendZero I v.1) t₀.1, iteratedDeriv 3 (extendZero I v.1) t₀.1]
  map_add' v₁ v₂ := by
    obtain ⟨hcd₁, _⟩ := v₁.2 t₀.1 t₀.2
    obtain ⟨hcd₂, _⟩ := v₂.2 t₀.1 t₀.2
    have hev : ∀ᶠ τ in 𝓝 t₀.1,
        ContDiffAt ℝ 4 (extendZero I v₁.1) τ ∧ ContDiffAt ℝ 4 (extendZero I v₂.1) τ :=
      (hcd₁.eventually (by norm_num)).and (hcd₂.eventually (by norm_num))
    have hd1_ev : deriv (extendZero I v₁.1 + extendZero I v₂.1) =ᶠ[𝓝 t₀.1]
        fun τ ↦ deriv (extendZero I v₁.1) τ + deriv (extendZero I v₂.1) τ :=
      hev.mono fun τ ⟨h₁, h₂⟩ ↦
        (((h₁.differentiableAt (by norm_num)).hasDerivAt).fun_add
          ((h₂.differentiableAt (by norm_num)).hasDerivAt)).deriv
    have hd2_ev : deriv (deriv (extendZero I v₁.1 + extendZero I v₂.1)) =ᶠ[𝓝 t₀.1]
        fun τ ↦ iteratedDeriv 2 (extendZero I v₁.1) τ + iteratedDeriv 2 (extendZero I v₂.1) τ :=
      hd1_ev.deriv.trans <| hev.mono fun τ ⟨h₁, h₂⟩ ↦
        ((hasDerivAt_deriv h₁ (n := 4) (by norm_num)).fun_add
          (hasDerivAt_deriv h₂ (n := 4) (by norm_num))).deriv
    have hd2 : iteratedDeriv 2 (extendZero I v₁.1 + extendZero I v₂.1) t₀.1 =
        iteratedDeriv 2 (extendZero I v₁.1) t₀.1 + iteratedDeriv 2 (extendZero I v₂.1) t₀.1 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hd2_ev.eq_of_nhds
    have hd3 : iteratedDeriv 3 (extendZero I v₁.1 + extendZero I v₂.1) t₀.1 =
        iteratedDeriv 3 (extendZero I v₁.1) t₀.1 + iteratedDeriv 3 (extendZero I v₂.1) t₀.1 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
        show iteratedDeriv 2 (extendZero I v₁.1 + extendZero I v₂.1) =
          deriv (deriv (extendZero I v₁.1 + extendZero I v₂.1)) by
          ext τ; simp [iteratedDeriv_succ, iteratedDeriv_zero],
        hd2_ev.deriv_eq]
      exact ((hasDerivAt_iteratedDeriv hcd₁ (n := 4) (k := 2) (by norm_num)).fun_add
        (hasDerivAt_iteratedDeriv hcd₂ (n := 4) (k := 2) (by norm_num))).deriv
    ext i; fin_cases i
    · rfl
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Submodule.coe_add, map_add,
        Pi.add_apply]
      exact hd1_ev.eq_of_nhds
    · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Submodule.coe_add, map_add,
        Pi.add_apply]
      exact hd2
    · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_three, Submodule.coe_add,
        map_add, Pi.add_apply]
      exact hd3
  map_smul' c v := by
    have hfn : extendZero I (c • v.1) = fun τ ↦ c * extendZero I v.1 τ := by
      rw [map_smul]; rfl
    ext i; fin_cases i <;>
      simp [hfn, deriv_const_mul_field, iteratedDeriv_const_mul_field]

@[simp, grind =]
theorem jet3EvalMap_apply (I : Set ℝ) (u : ℝ → ℝ) (t₀ : I) (v : LinearizedSolSpace I u) :
    jet3EvalMap I u t₀ v = ![v.1 t₀, deriv (extendZero I v.1) t₀.1,
      iteratedDeriv 2 (extendZero I v.1) t₀.1, iteratedDeriv 3 (extendZero I v.1) t₀.1] := by
  rfl

private lemma eq_zero_of_const_coeff_four_zero_jet {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_open : IsOpen I) {η : ℝ → ℝ} {κ t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hη : ∀ t ∈ I, ContDiffAt ℝ 4 η t)
    (hode : ∀ t ∈ I, iteratedDeriv 4 η t + 2 * κ * iteratedDeriv 2 η t = 0)
    (hj0 : η t₀ = 0) (hj1 : deriv η t₀ = 0)
    (hj2 : iteratedDeriv 2 η t₀ = 0) (hj3 : iteratedDeriv 3 η t₀ = 0) :
    ∀ t ∈ I, η t = 0 := by
  let y : ℝ → ℝ := iteratedDeriv 2 η
  have hy_cd : ∀ z ∈ I, ContDiffAt ℝ 2 y z := fun z hz ↦
    contDiffAt_iteratedDeriv (m := 2) (hη z hz) (by norm_num)
  have hy_d1 : ∀ z ∈ I, HasDerivAt y (iteratedDeriv 3 η z) z := fun z hz ↦
    hasDerivAt_iteratedDeriv (hη z hz) (n := 4) (k := 2) (by norm_num)
  have hy_d2 : ∀ z ∈ I, HasDerivAt (deriv y) (-2 * κ * y z) z := fun z hz ↦ by
    have h := hasDerivAt_deriv (hy_cd z hz) (n := 2) (by norm_num)
    have h4 : iteratedDeriv 2 y z = -2 * κ * y z := by
      have heq : iteratedDeriv 2 y z = iteratedDeriv 4 η z := by
        dsimp only [y]; simp [iteratedDeriv_succ, iteratedDeriv_zero]
      linarith [heq, hode z hz]
    exact h.congr_deriv h4
  have hy0 : y t₀ = 0 := hj2
  have hyd0 : deriv y t₀ = 0 := by rw [(hy_d1 t₀ ht₀).deriv]; exact hj3
  have hy_zero : ∀ z ∈ I, y z = 0 := by
    rcases le_or_gt (0 : ℝ) κ with hκ_nonneg | hκ_neg
    · let E : ℝ → ℝ := fun z ↦ deriv y z ^ 2 + 2 * κ * y z ^ 2
      have hE_d : ∀ z ∈ I, HasDerivAt E 0 z := fun z hz ↦
        ((((hy_d2 z hz).fun_pow 2).fun_add
          (((hy_d1 z hz).fun_pow 2).const_mul (2 * κ)))).congr_deriv
            (by rw [(hy_d1 z hz).deriv]; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
      have hE_const : ∀ z ∈ I, E z = 0 := fun z hz ↦ by
        have hc := hI_open.is_const_of_deriv_eq_zero hI_conv.isPreconnected
          (fun w hw ↦ (hE_d w hw).differentiableAt.differentiableWithinAt)
          (fun w hw ↦ (hE_d w hw).deriv) hz ht₀
        rw [hc]; dsimp only [E]; rw [hyd0, hy0]; ring
      have hyd_zero : ∀ z ∈ I, deriv y z = 0 := fun z hz ↦ by
        have hE := hE_const z hz
        dsimp only [E] at hE
        have hnonneg : 0 ≤ 2 * κ * y z ^ 2 := by positivity
        nlinarith [sq_nonneg (deriv y z)]
      intro z hz
      have hc := hI_open.is_const_of_deriv_eq_zero hI_conv.isPreconnected
        (fun w hw ↦ ((hy_cd w hw).differentiableAt (by norm_num)).differentiableWithinAt)
        hyd_zero hz ht₀
      rwa [hy0] at hc
    · set lam : ℝ := Real.sqrt (-2 * κ)
      have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by linarith)
      have hlam_sq : lam ^ 2 = -2 * κ := Real.sq_sqrt (by linarith)
      have hF_d : ∀ μ : ℝ, μ ^ 2 = -2 * κ → ∀ z ∈ I,
          HasDerivAt (fun w ↦ Real.exp (-(μ * w)) * (deriv y w + μ * y w)) 0 z :=
        fun μ hμ z hz ↦ by
          have hexp : HasDerivAt (fun w ↦ Real.exp (-(μ * w))) (-μ * Real.exp (-(μ * z))) z :=
            ((((hasDerivAt_id' z).const_mul μ).fun_neg).exp).congr_deriv (by ring)
          have hd0 := ((hy_cd z hz).differentiableAt (by norm_num)).hasDerivAt
          exact (hexp.fun_mul ((hy_d2 z hz).fun_add (hd0.const_mul μ))).congr_deriv
            (by rw [← hμ]; ring)
      intro z hz
      have h1 := hI_open.is_const_of_deriv_eq_zero hI_conv.isPreconnected
        (fun w hw ↦ (hF_d lam hlam_sq w hw).differentiableAt.differentiableWithinAt)
        (fun w hw ↦ (hF_d lam hlam_sq w hw).deriv) hz ht₀
      have h2 := hI_open.is_const_of_deriv_eq_zero hI_conv.isPreconnected
        (fun w hw ↦
          (hF_d (-lam) (by rw [neg_sq, hlam_sq]) w hw).differentiableAt.differentiableWithinAt)
        (fun w hw ↦ (hF_d (-lam) (by rw [neg_sq, hlam_sq]) w hw).deriv) hz ht₀
      simp only [hyd0, hy0, mul_zero, add_zero] at h1 h2
      have hz1 : deriv y z + lam * y z = 0 :=
        (mul_eq_zero.mp h1).resolve_left (Real.exp_ne_zero _)
      have hz2 : deriv y z + (-lam) * y z = 0 :=
        (mul_eq_zero.mp h2).resolve_left (Real.exp_ne_zero _)
      have hsub : 2 * lam * y z = 0 := by linarith
      exact (mul_eq_zero.mp hsub).resolve_left (by positivity)
  have hd1_zero : ∀ z ∈ I, deriv η z = 0 := fun z hz ↦ by
    have hc := hI_open.is_const_of_deriv_eq_zero hI_conv.isPreconnected
      (fun w hw ↦ (hasDerivAt_deriv (hη w hw) (n := 4)
        (by norm_num)).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ by
        change deriv (deriv η) w = 0
        have h := hy_zero w hw
        dsimp only [y] at h
        rwa [iteratedDeriv_succ, iteratedDeriv_one] at h) hz ht₀
    rwa [hj1] at hc
  intro z hz
  have hc := hI_open.is_const_of_deriv_eq_zero hI_conv.isPreconnected
    (fun w hw ↦ ((hη w hw).differentiableAt (by norm_num)).differentiableWithinAt)
    hd1_zero hz ht₀
  rwa [hj0] at hc

private lemma exists_smooth_const_coeff_four_with_jet (κ t₀ : ℝ) (j : Fin 4 → ℝ) :
    ∃ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧
      (∀ t : ℝ, iteratedDeriv 4 η t + 2 * κ * iteratedDeriv 2 η t = 0) ∧
      η t₀ = j 0 ∧ deriv η t₀ = j 1 ∧
      iteratedDeriv 2 η t₀ = j 2 ∧ iteratedDeriv 3 η t₀ = j 3 := by
  rcases lt_trichotomy κ 0 with hneg | rfl | hpos
  · set lam : ℝ := Real.sqrt (-2 * κ)
    have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by linarith)
    have hlam_ne : lam ≠ 0 := hlam_pos.ne'
    have hlam_sq : lam ^ 2 = -2 * κ := Real.sq_sqrt (by linarith)
    let cPos : ℝ := (j 2 / lam ^ 2 + j 3 / lam ^ 3) / 2
    let cNeg : ℝ := (j 2 / lam ^ 2 - j 3 / lam ^ 3) / 2
    let a₀ : ℝ := j 0 - j 2 / lam ^ 2
    let a₁ : ℝ := j 1 - j 3 / lam ^ 2
    let η : ℝ → ℝ := fun t ↦
      a₀ + a₁ * (t - t₀) + cPos * Real.exp (lam * (t - t₀)) + cNeg * Real.exp (-(lam * (t - t₀)))
    have hexp_p : ∀ z : ℝ,
        HasDerivAt (fun τ ↦ Real.exp (lam * (τ - t₀))) (lam * Real.exp (lam * (z - t₀))) z :=
      fun z ↦ ((((hasDerivAt_id' z).sub_const t₀).const_mul lam).exp).congr_deriv (by ring)
    have hexp_m : ∀ z : ℝ, HasDerivAt (fun τ ↦ Real.exp (-(lam * (τ - t₀))))
        (-lam * Real.exp (-(lam * (z - t₀)))) z :=
      fun z ↦
        (((((hasDerivAt_id' z).sub_const t₀).const_mul lam).fun_neg).exp).congr_deriv (by ring)
    have hd1 : deriv η = fun t ↦
        a₁ + cPos * lam * Real.exp (lam * (t - t₀)) -
          cNeg * lam * Real.exp (-(lam * (t - t₀))) := by
      ext t
      exact ((((((hasDerivAt_const t a₀).fun_add
        (((hasDerivAt_id' t).sub_const t₀).const_mul a₁)).fun_add
        ((hexp_p t).const_mul cPos)).fun_add
        ((hexp_m t).const_mul cNeg))).congr_deriv (by ring)).deriv
    have hd2 : iteratedDeriv 2 η = fun t ↦
        cPos * lam ^ 2 * Real.exp (lam * (t - t₀)) +
          cNeg * lam ^ 2 * Real.exp (-(lam * (t - t₀))) := by
      ext t; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
      exact (((((hasDerivAt_const t a₁).fun_add ((hexp_p t).const_mul (cPos * lam))).fun_sub
        ((hexp_m t).const_mul (cNeg * lam)))).congr_deriv (by ring)).deriv
    have hd3 : iteratedDeriv 3 η = fun t ↦
        cPos * lam ^ 3 * Real.exp (lam * (t - t₀)) -
          cNeg * lam ^ 3 * Real.exp (-(lam * (t - t₀))) := by
      ext t; rw [iteratedDeriv_succ, hd2]
      exact ((((hexp_p t).const_mul (cPos * lam ^ 2)).fun_add
        ((hexp_m t).const_mul (cNeg * lam ^ 2))).congr_deriv (by ring)).deriv
    have hd4 : iteratedDeriv 4 η = fun t ↦
        cPos * lam ^ 4 * Real.exp (lam * (t - t₀)) +
          cNeg * lam ^ 4 * Real.exp (-(lam * (t - t₀))) := by
      ext t; rw [iteratedDeriv_succ, hd3]
      exact ((((hexp_p t).const_mul (cPos * lam ^ 3)).fun_sub
        ((hexp_m t).const_mul (cNeg * lam ^ 3))).congr_deriv (by ring)).deriv
    refine ⟨η, by dsimp only [η]; fun_prop, fun t ↦ ?_, ?_, ?_, ?_, ?_⟩
    · rw [hd4, hd2]
      linear_combination (cPos * lam ^ 2 * Real.exp (lam * (t - t₀)) +
        cNeg * lam ^ 2 * Real.exp (-(lam * (t - t₀)))) * hlam_sq
    · dsimp only [η, a₀, cPos, cNeg]; simp; field_simp [hlam_ne]; ring
    · rw [hd1]; dsimp only [a₁, cPos, cNeg]; simp; field_simp [hlam_ne]; ring
    · rw [hd2]; dsimp only [cPos, cNeg]; simp; field_simp [hlam_ne]; ring
    · rw [hd3]; dsimp only [cPos, cNeg]; simp; field_simp [hlam_ne]; ring
  · let η : ℝ → ℝ := fun t ↦
      j 0 + j 1 * (t - t₀) + (j 2 / 2) * (t - t₀) ^ 2 + (j 3 / 6) * (t - t₀) ^ 3
    have hd1 : deriv η = fun t ↦
        j 1 + j 2 * (t - t₀) + (j 3 / 2) * (t - t₀) ^ 2 := by
      ext t
      exact ((((((hasDerivAt_const t (j 0)).fun_add
        (((hasDerivAt_id' t).sub_const t₀).const_mul (j 1))).fun_add
        ((((hasDerivAt_id' t).sub_const t₀).fun_pow 2).const_mul (j 2 / 2))).fun_add
        ((((hasDerivAt_id' t).sub_const t₀).fun_pow 3).const_mul (j 3 / 6)))).congr_deriv
        (by ring)).deriv
    have hd2 : iteratedDeriv 2 η = fun t ↦ j 2 + j 3 * (t - t₀) := by
      ext t; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
      exact (((((hasDerivAt_const t (j 1)).fun_add
        (((hasDerivAt_id' t).sub_const t₀).const_mul (j 2))).fun_add
        ((((hasDerivAt_id' t).sub_const t₀).fun_pow 2).const_mul (j 3 / 2)))).congr_deriv
        (by ring)).deriv
    have hd3 : iteratedDeriv 3 η = fun _ ↦ j 3 := by
      ext t; rw [iteratedDeriv_succ, hd2]
      exact ((((hasDerivAt_const t (j 2)).fun_add
        (((hasDerivAt_id' t).sub_const t₀).const_mul (j 3)))).congr_deriv (by ring)).deriv
    have hd4 : iteratedDeriv 4 η = fun _ ↦ 0 := by
      ext t; rw [iteratedDeriv_succ, hd3, deriv_const]
    refine ⟨η, by dsimp only [η]; fun_prop, fun t ↦ by rw [hd4]; ring,
      by dsimp only [η]; ring, by rw [hd1]; ring, by rw [hd2]; ring, by rw [hd3]⟩
  · set μ : ℝ := Real.sqrt (2 * κ)
    have hμ_pos : 0 < μ := Real.sqrt_pos.mpr (by linarith)
    have hμ_ne : μ ≠ 0 := hμ_pos.ne'
    have hμ_sq : μ ^ 2 = 2 * κ := Real.sq_sqrt (by linarith)
    let η : ℝ → ℝ := fun t ↦
      (j 0 + j 2 / μ ^ 2) + (j 1 + j 3 / μ ^ 2) * (t - t₀) -
        (j 2 / μ ^ 2) * Real.cos (μ * (t - t₀)) - (j 3 / μ ^ 3) * Real.sin (μ * (t - t₀))
    have hsin : ∀ z : ℝ,
        HasDerivAt (fun τ ↦ Real.sin (μ * (τ - t₀))) (μ * Real.cos (μ * (z - t₀))) z := fun z ↦
      ((((hasDerivAt_id' z).sub_const t₀).const_mul μ).sin).congr_deriv (by ring)
    have hcos : ∀ z : ℝ,
        HasDerivAt (fun τ ↦ Real.cos (μ * (τ - t₀))) (-μ * Real.sin (μ * (z - t₀))) z := fun z ↦
      ((((hasDerivAt_id' z).sub_const t₀).const_mul μ).cos).congr_deriv (by ring)
    have hd1 : deriv η = fun t ↦
        (j 1 + j 3 / μ ^ 2) + (j 2 / μ) * Real.sin (μ * (t - t₀)) -
          (j 3 / μ ^ 2) * Real.cos (μ * (t - t₀)) := by
      ext t
      exact ((((((hasDerivAt_const t (j 0 + j 2 / μ ^ 2)).fun_add
        (((hasDerivAt_id' t).sub_const t₀).const_mul (j 1 + j 3 / μ ^ 2))).fun_sub
        ((hcos t).const_mul (j 2 / μ ^ 2))).fun_sub
        ((hsin t).const_mul (j 3 / μ ^ 3)))).congr_deriv (by field_simp [hμ_ne]; ring)).deriv
    have hd2 : iteratedDeriv 2 η = fun t ↦
        j 2 * Real.cos (μ * (t - t₀)) + (j 3 / μ) * Real.sin (μ * (t - t₀)) := by
      ext t; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
      exact (((((hasDerivAt_const t (j 1 + j 3 / μ ^ 2)).fun_add
        ((hsin t).const_mul (j 2 / μ))).fun_sub
        ((hcos t).const_mul (j 3 / μ ^ 2)))).congr_deriv (by field_simp [hμ_ne]; ring)).deriv
    have hd3 : iteratedDeriv 3 η = fun t ↦
        -(j 2 * μ) * Real.sin (μ * (t - t₀)) + j 3 * Real.cos (μ * (t - t₀)) := by
      ext t; rw [iteratedDeriv_succ, hd2]
      exact ((((hcos t).const_mul (j 2)).fun_add
        ((hsin t).const_mul (j 3 / μ))).congr_deriv (by field_simp [hμ_ne])).deriv
    have hd4 : iteratedDeriv 4 η = fun t ↦
        -(j 2 * μ ^ 2) * Real.cos (μ * (t - t₀)) - (j 3 * μ) * Real.sin (μ * (t - t₀)) := by
      ext t; rw [iteratedDeriv_succ, hd3]
      exact ((((hsin t).const_mul (-(j 2 * μ))).fun_add
        ((hcos t).const_mul (j 3))).congr_deriv (by ring)).deriv
    refine ⟨η, by dsimp only [η]; fun_prop, fun t ↦ ?_, ?_, ?_, ?_, ?_⟩
    · rw [hd4, hd2]
      field_simp [hμ_ne]
      linear_combination -(j 2 * μ * Real.cos (μ * (t - t₀)) +
        j 3 * Real.sin (μ * (t - t₀))) * hμ_sq
    · dsimp only [η]; simp
    · rw [hd1]; simp
    · rw [hd2]; simp
    · rw [hd3]; simp

/-- Bijectivity of Cauchy 3-jet evaluation `jet3EvalMap` on `LinearizedSolSpace I u` at any
basepoint $t_0 \in I$. -/
theorem jet3EvalMap_bijective {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_open : IsOpen I)
    {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t) (hp : ∀ t ∈ I, deriv u t ≠ 0)
    (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t) (t₀ : I) :
    Function.Bijective (jet3EvalMap I u t₀) := by
  have hu_top := contDiffAt_top_of_satisfiesEulerLagrange4 ⟨t₀.1, t₀.2⟩ hI_conv hI_open hu hp hel
  have hS_const : ∀ t ∈ I, Dynamics.schwarzian u t = Dynamics.schwarzian u t₀.1 := fun t ht ↦
    schwarzian_is_first_integral hI_conv hI_open hu hp hel t ht t₀.1 t₀.2
  constructor
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv_ker
    rw [LinearMap.mem_ker, jet3EvalMap_apply] at hv_ker
    have hv0 : extendZero I v.1 t₀.1 = 0 := by
      rw [extendZero_apply_mem]; simpa using congrFun hv_ker 0
    have hv1 : deriv (extendZero I v.1) t₀.1 = 0 := by simpa using congrFun hv_ker 1
    have hv2 : iteratedDeriv 2 (extendZero I v.1) t₀.1 = 0 := by simpa using congrFun hv_ker 2
    have hv3 : iteratedDeriv 3 (extendZero I v.1) t₀.1 = 0 := by simpa using congrFun hv_ker 3
    let η : ℝ → ℝ := fun τ ↦ extendZero I v.1 τ / deriv u τ
    have hη_cd : ∀ t ∈ I, ContDiffAt ℝ 4 η t := fun t ht ↦
      (v.2 t ht).1.div
        (((hu_top t ht).of_le (by simp : (5 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).derivWithin
          (m := 4) (by norm_num)) (hp t ht)
    have hη_ode : ∀ t ∈ I,
        iteratedDeriv 4 η t + 2 * Dynamics.schwarzian u t₀.1 * iteratedDeriv 2 η t = 0 :=
      fun t ht ↦ by
        rw [← hS_const t ht]
        exact (satisfiesLinearizedEL4At_iff_div_deriv hI_conv hI_open ht hu hp hel
          (v.2 t ht).1).mp (v.2 t ht).2
    have hmul_ev : (fun τ ↦ deriv u τ * η τ) =ᶠ[𝓝 t₀.1] extendZero I v.1 := by
      filter_upwards [hI_open.mem_nhds t₀.2] with τ hτ
      exact mul_div_cancel₀ (extendZero I v.1 τ) (hp τ hτ)
    obtain ⟨hm1, hm2, hm3, -⟩ := iteratedDeriv_mul_deriv_le_four
      ((hu_top t₀.1 t₀.2).of_le (by simp)) (hη_cd t₀.1 t₀.2)
    rw [hmul_ev.deriv_eq] at hm1
    rw [hmul_ev.iteratedDeriv_eq 2] at hm2
    rw [hmul_ev.iteratedDeriv_eq 3] at hm3
    have hpt₀ : deriv u t₀.1 ≠ 0 := hp t₀.1 t₀.2
    have hη0 : η t₀.1 = 0 := by dsimp only [η]; rw [hv0, zero_div]
    have hη1 : deriv η t₀.1 = 0 := by
      rw [hv1, hη0, mul_zero, zero_add] at hm1
      exact (mul_eq_zero.mp hm1.symm).resolve_left hpt₀
    have hη2 : iteratedDeriv 2 η t₀.1 = 0 := by
      rw [hv2, hη0, hη1] at hm2; simp only [mul_zero, add_zero, zero_add] at hm2
      exact (mul_eq_zero.mp hm2.symm).resolve_left hpt₀
    have hη3 : iteratedDeriv 3 η t₀.1 = 0 := by
      rw [hv3, hη0, hη1, hη2] at hm3; simp only [mul_zero, add_zero, zero_add] at hm3
      exact (mul_eq_zero.mp hm3.symm).resolve_left hpt₀
    have hη_zero := eq_zero_of_const_coeff_four_zero_jet hI_conv hI_open t₀.2 hη_cd hη_ode
      hη0 hη1 hη2 hη3
    ext t
    have hη_t : extendZero I v.1 t.1 / deriv u t.1 = 0 := hη_zero t.1 t.2
    have hmul0 := mul_div_cancel₀ (extendZero I v.1 t.1) (hp t.1 t.2)
    have hz : deriv u t.1 * (extendZero I v.1 t.1 / deriv u t.1) = 0 := by rw [hη_t, mul_zero]
    rw [hmul0, extendZero_apply_mem] at hz
    exact hz
  · intro w
    set p : ℝ := deriv u t₀.1
    set q : ℝ := iteratedDeriv 2 u t₀.1
    set r : ℝ := iteratedDeriv 3 u t₀.1
    set s₄ : ℝ := iteratedDeriv 4 u t₀.1
    have hp_ne : p ≠ 0 := hp t₀.1 t₀.2
    let j₀ : ℝ := w 0 / p
    let j₁ : ℝ := (w 1 - q * j₀) / p
    let j₂ : ℝ := (w 2 - r * j₀ - 2 * q * j₁) / p
    let j₃ : ℝ := (w 3 - s₄ * j₀ - 3 * r * j₁ - 3 * q * j₂) / p
    obtain ⟨η, hη_sm, hη_ode, hj0, hj1, hj2, hj3⟩ :=
      exists_smooth_const_coeff_four_with_jet (Dynamics.schwarzian u t₀.1) t₀.1 ![j₀, j₁, j₂, j₃]
    let g : ℝ → ℝ := fun τ ↦ deriv u τ * η τ
    have hg_cd : ∀ t ∈ I, ContDiffAt ℝ 4 g t := fun t ht ↦
      (((hu_top t ht).of_le (by simp : (5 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).derivWithin
        (m := 4) (by norm_num)).mul (hη_sm.contDiffAt.of_le (by simp))
    have hg_ode : ∀ t ∈ I, SatisfiesLinearizedEL4At u g t := fun t ht ↦ by
      rw [satisfiesLinearizedEL4At_mul_deriv_iff hI_conv hI_open ht hu hp hel
        (hη_sm.contDiffAt.of_le (by simp)), hS_const t ht]
      exact hη_ode t
    let v : LinearizedSolSpace I u := ⟨fun x : I ↦ g x.1, fun t ht ↦ by
      have hev := extendZero_domRestrict_eventuallyEq hI_open g ht
      refine ⟨(hg_cd t ht).congr_of_eventuallyEq hev, ?_⟩
      simp only [satisfiesLinearizedEL4At_iff, linearizedEL4RHS_def, hev.deriv_eq,
        hev.iteratedDeriv_eq 2, hev.iteratedDeriv_eq 3, hev.iteratedDeriv_eq 4]
      exact (hg_ode t ht)⟩
    refine ⟨v, ?_⟩
    have hev₀ := extendZero_domRestrict_eventuallyEq hI_open g t₀.2
    obtain ⟨hm1, hm2, hm3, -⟩ := iteratedDeriv_mul_deriv_le_four
      ((hu_top t₀.1 t₀.2).of_le (by simp)) (hη_sm.contDiffAt.of_le (by simp))
    have hj0' : η t₀.1 = j₀ := hj0
    have hj1' : deriv η t₀.1 = j₁ := hj1
    have hj2' : iteratedDeriv 2 η t₀.1 = j₂ := hj2
    have hj3' : iteratedDeriv 3 η t₀.1 = j₃ := hj3
    have hm1' : deriv g t₀.1 = q * j₀ + p * j₁ := by
      simpa only [hj0', hj1'] using hm1
    have hm2' : iteratedDeriv 2 g t₀.1 = r * j₀ + 2 * q * j₁ + p * j₂ := by
      simpa only [hj0', hj1', hj2'] using hm2
    have hm3' : iteratedDeriv 3 g t₀.1 = s₄ * j₀ + 3 * r * j₁ + 3 * q * j₂ + p * j₃ := by
      simpa only [hj0', hj1', hj2', hj3'] using hm3
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, jet3EvalMap_apply, Matrix.cons_val_zero]
      change p * η t₀.1 = w 0
      rw [hj0']; dsimp only [j₀]; exact mul_div_cancel₀ (w 0) hp_ne
    · simp only [Fin.mk_one, Fin.isValue, jet3EvalMap_apply, Matrix.cons_val_one]
      change deriv (extendZero I (fun x : I ↦ g x.1)) t₀.1 = w 1
      rw [hev₀.deriv_eq, hm1']; dsimp only [j₀, j₁]; field_simp [hp_ne]; ring
    · simp only [Fin.reduceFinMk, Fin.isValue, jet3EvalMap_apply, Matrix.cons_val_two]
      change iteratedDeriv 2 (extendZero I (fun x : I ↦ g x.1)) t₀.1 = w 2
      rw [hev₀.iteratedDeriv_eq 2, hm2']; dsimp only [j₀, j₁, j₂]; field_simp [hp_ne]; ring
    · simp only [Fin.reduceFinMk, Fin.isValue, jet3EvalMap_apply, Matrix.cons_val_three]
      change iteratedDeriv 3 (extendZero I (fun x : I ↦ g x.1)) t₀.1 = w 3
      rw [hev₀.iteratedDeriv_eq 3, hm3']; dsimp only [j₀, j₁, j₂, j₃]; field_simp [hp_ne]; ring

/-- Cauchy 3-jet linear equivalence `LinearizedSolSpace I u ≃ₗ[ℝ] (Fin 4 → ℝ)` at $t_0 \in I$. -/
noncomputable def jet3LinearEquiv {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_open : IsOpen I)
    {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t) (hp : ∀ t ∈ I, deriv u t ≠ 0)
    (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t) (t₀ : I) :
    LinearizedSolSpace I u ≃ₗ[ℝ] (Fin 4 → ℝ) :=
  LinearEquiv.ofBijective (jet3EvalMap I u t₀)
    (jet3EvalMap_bijective hI_conv hI_open hu hp hel t₀)

@[simp, grind =]
theorem jet3LinearEquiv_apply {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_open : IsOpen I)
    {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t) (hp : ∀ t ∈ I, deriv u t ≠ 0)
    (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t) (t₀ : I) (v : LinearizedSolSpace I u) :
    jet3LinearEquiv hI_conv hI_open hu hp hel t₀ v = jet3EvalMap I u t₀ v := by rfl

/-- On any nonempty open convex set $I \subseteq \mathbb{R}$, the tangent solution space
`LinearizedSolSpace I u` of any $C^4$ regular solution $u$ of `\eqref{eq_EL4}` is
finite-dimensional of dimension $4$. -/
theorem finrank_linearizedSolSpace {I : Set ℝ} (hI_ne : I.Nonempty) (hI_conv : Convex ℝ I)
    (hI_open : IsOpen I) {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t)
    (hp : ∀ t ∈ I, deriv u t ≠ 0) (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t) :
    FiniteDimensional ℝ (LinearizedSolSpace I u) ∧
      Module.finrank ℝ (LinearizedSolSpace I u) = 4 := by
  obtain ⟨t₀, ht₀⟩ := hI_ne
  let e := jet3LinearEquiv hI_conv hI_open hu hp hel ⟨t₀, ht₀⟩
  refine ⟨Module.Finite.equiv e.symm, ?_⟩
  rw [e.finrank_eq, Module.finrank_fin_fun]

end TangentSolutionSpace

end Papers.arxiv_2112_08712
