module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Munshi, Rongwei Yang, "Maxwell's
   Equations in Complex Variables", arXiv:2101.09534, https://arxiv.org/abs/2101.09534. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09534.Minkowski

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Section 4.2 (Part 2): Holomorphic, Non-Wavelike, and Wavelike Minkowski Solutions

This module formalizes the solution theorems in Section 4.2 and Theorem 1.2 of Sachin Munshi and
Rongwei Yang, *Maxwell's Equations in Complex Variables* (`arXiv:2101.09534`):

1. **Holomorphic & conjugate-holomorphic solutions (line 809, eq. (4.27) (`\label{hdual}`),
   Proposition 4.11 (`hs`), lines 817–831)**:
   - `mink_holomorphic_no_nontrivial_selfDual`: nonexistence of nontrivial Minkowski self-dual or
     anti-self-dual solutions when $f_1, f_2$ are holomorphic and $f_{\bar{1}}, f_{\bar{2}}$ are
     conjugate holomorphic.
   - `mink_holomorphic_vacuum_iff`: vacuum Minkowski Maxwell criterion
     $\partial_1\partial_2 f_1 - \partial_1^2 f_2 = 0$ and
     $\bar{\partial}_1\bar{\partial}_2 f_{\bar{1}} - \bar{\partial}_1^2 f_{\bar{2}} = 0$.
   - `prop_4_11`: for $f_1, f_2$ holomorphic and $f_{\bar{j}} = \overline{f_j}$, $\omega$ solves
     the vacuum Minkowski Maxwell equations iff $\partial_2 f_1 - \partial_1 f_2$ is independent of
     $z_1$, and $\mathbf{E} = \mathbf{B}$.
2. **Non-wavelike real-analytic solutions (Example 4.12 (`f1f2`), Corollary 4.13 (`nonwavelike`),
   Theorem 1.2, lines 833–842 & 104–106)**:
   - `example_4_12`: entire functions $g, h$ give $f_1 = z_1^2 h(z_2) + g(z_2)$ and
     $f_2 = \frac{z_1^3}{3}\partial_2 h(z_2)$ solving the vacuum Minkowski Maxwell equations with
     wavelike curvature $F_\omega$ and non-wavelike potential $\omega$ whenever $h \neq 0$.
   - `cor_4_13`: existence of real-analytic non-wavelike solutions to Maxwell's equations in
     vacuum under the Minkowski metric.
3. **Main Minkowski Theorem (Theorem 4.15 (`thm:main2`), lines 847–849)**:
   - `thm_4_15`: for wavelike $C^2$ potentials $f_j, f_{\bar{j}}$, $\omega$ solves the source-free
     Minkowski Maxwell equations iff
     $\partial_1 f_1 - \bar{\partial}_2 f_2 + \bar{\partial}_1 f_{\bar{1}} -
     \partial_2 f_{\bar{2}}$ is constant on $\mathbb{C}^2$.
-/

namespace Papers.arxiv_2101_09534

open scoped Manifold

@[expose] public section

/-! ### 1. Holomorphic Solutions and Non-Wavelike Examples (Prop. 4.11, Ex. 4.12, Cor. 4.13) -/

section MinkowskiHolomorphicAndNonWavelike

/-- **Section 4.2 (line 809)**: If $f_1, f_2$ are holomorphic and $f_{\bar{1}}, f_{\bar{2}}$ are
conjugate holomorphic, there is no nontrivial Minkowski self-dual or anti-self-dual solution:
$\star_{\mathrm{Mink}} F_\omega = \pm i F_\omega \implies F_\omega = 0$. -/
theorem mink_holomorphic_no_nontrivial_selfDual {f₁ f₂ fb₁ fb₂ : C2 → ℂ}
    (hf₁ : IsHolomorphicC2 f₁) (hf₂ : IsHolomorphicC2 f₂)
    (hfb₁ : IsAntiHolomorphicC2 fb₁) (hfb₂ : IsAntiHolomorphicC2 fb₂) (z : C2)
    (hsd : IsMinkSelfDual2 (curvatureForm f₁ f₂ fb₁ fb₂ z) ∨
      IsMinkAntiSelfDual2 (curvatureForm f₁ f₂ fb₁ fb₂ z)) :
    curvatureForm f₁ f₂ fb₁ fb₂ z = 0 := by
  have hb1 : delBar1 f₁ z = 0 := congr_fun hf₁.2.1 z
  have hb2 : delBar2 f₁ z = 0 := congr_fun hf₁.2.2 z
  have hb3 : delBar1 f₂ z = 0 := congr_fun hf₂.2.1 z
  have hb4 : delBar2 f₂ z = 0 := congr_fun hf₂.2.2 z
  have ha1 : del1 fb₁ z = 0 := congr_fun hfb₁.2.1 z
  have ha2 : del2 fb₁ z = 0 := congr_fun hfb₁.2.2 z
  have ha3 : del1 fb₂ z = 0 := congr_fun hfb₂.2.1 z
  have ha4 : del2 fb₂ z = 0 := congr_fun hfb₂.2.2 z
  rcases hsd with h1 | h2
  · obtain ⟨c1, c2, c3⟩ := (isMinkSelfDual2_curvatureForm_iff f₁ f₂ fb₁ fb₂ z).mp h1
    rw [ha2, hb3, sub_self] at c1
    rw [ha3, hb2, sub_self] at c2
    rw [ha4, hb4, sub_self] at c3
    have h12 : del1 f₂ z - del2 f₁ z = 0 := by
      have : Complex.I * (del1 f₂ z - del2 f₁ z) = 0 := c1.symm
      exact (mul_eq_zero.mp this).resolve_left Complex.I_ne_zero
    have hb12 : delBar1 fb₂ z - delBar2 fb₁ z = 0 := by simpa using c2
    simp only [curvatureForm_def, F12_def, Fb1b2_def, F1b1_def, F2b2_def, F1b2_def, F2b1_def,
      hb1, hb2, hb3, hb4, ha1, ha2, ha3, ha4, h12, hb12, sub_self, zero_smul, add_zero]
  · obtain ⟨c1, c2, c3⟩ := (isMinkAntiSelfDual2_curvatureForm_iff f₁ f₂ fb₁ fb₂ z).mp h2
    rw [ha2, hb3, sub_self] at c1
    rw [ha3, hb2, sub_self] at c2
    rw [ha4, hb4, sub_self] at c3
    have h12 : del1 f₂ z - del2 f₁ z = 0 := by
      have : -Complex.I * (del1 f₂ z - del2 f₁ z) = 0 := c1.symm
      exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
    have hb12 : delBar1 fb₂ z - delBar2 fb₁ z = 0 := by simpa using c2
    simp only [curvatureForm_def, F12_def, Fb1b2_def, F1b1_def, F2b2_def, F1b2_def, F2b1_def,
      hb1, hb2, hb3, hb4, ha1, ha2, ha3, ha4, h12, hb12, sub_self, zero_smul, add_zero]

/-- **Equation (4.27)** (`\label{hdual}`, lines 810–815): For $f_1, f_2$ holomorphic and
$f_{\bar{1}}, f_{\bar{2}}$
conjugate holomorphic, $\omega$ solves the source-free Minkowski Maxwell equations if and only if
$\partial_1\partial_2 f_1 - \partial_1^2 f_2 = 0$ and
$\bar{\partial}_1\bar{\partial}_2 f_{\bar{1}} - \bar{\partial}_1^2 f_{\bar{2}} = 0$. -/
theorem mink_holomorphic_vacuum_iff {f₁ f₂ fb₁ fb₂ : C2 → ℂ}
    (hf₁ : IsHolomorphicC2 f₁) (hf₂ : IsHolomorphicC2 f₂)
    (hfb₁ : IsAntiHolomorphicC2 fb₁) (hfb₂ : IsAntiHolomorphicC2 fb₂) :
    IsMinkVacuumMaxwell (curvatureForm f₁ f₂ fb₁ fb₂) ↔
      ∀ z : C2,
        del1 (del2 f₁) z - del1 (del1 f₂) z = 0 ∧
        delBar1 (delBar2 fb₁) z - delBar1 (delBar1 fb₂) z = 0 := by
  have c1 : ContDiff ℝ 2 f₁ := (contDiff_of_isHolomorphicC2 hf₁).of_le le_top
  have c2 : ContDiff ℝ 2 f₂ := (contDiff_of_isHolomorphicC2 hf₂).of_le le_top
  have cb1 : ContDiff ℝ 2 fb₁ := (contDiff_of_isAntiHolomorphicC2 hfb₁).of_le le_top
  have cb2 : ContDiff ℝ 2 fb₂ := (contDiff_of_isAntiHolomorphicC2 hfb₂).of_le le_top
  rw [isMinkVacuumMaxwell_curvatureForm_iff c1 c2 cb1 cb2]
  have hz : (0 : C2 → ℂ) = fun _ ↦ 0 := rfl
  refine forall_congr' fun z ↦ ?_
  have hb1_12 : del2 (delBar1 fb₁) z = 0 := by
    rw [del2_delBar1_comm (cb1.contDiffAt (x := z)), hfb₁.2.2, hz, delBar1_const]
  have hb1_22 : del2 (delBar2 fb₁) z = 0 := by
    rw [del2_delBar2_comm (cb1.contDiffAt (x := z)), hfb₁.2.2, hz, delBar2_const]
  have hb2_12 : del2 (delBar1 fb₂) z = 0 := by
    rw [del2_delBar1_comm (cb2.contDiffAt (x := z)), hfb₂.2.2, hz, delBar1_const]
  have hb2_22 : del2 (delBar2 fb₂) z = 0 := by
    rw [del2_delBar2_comm (cb2.contDiffAt (x := z)), hfb₂.2.2, hz, delBar2_const]
  have hb1_11 : del1 (delBar1 fb₁) z = 0 := by
    rw [del1_delBar1_comm (cb1.contDiffAt (x := z)), hfb₁.2.1, hz, delBar1_const]
  simp only [hf₁.2.1, hf₁.2.2, hf₂.2.1, hf₂.2.2, hfb₁.2.1, hfb₂.2.1, hfb₂.2.2,
    hb1_12, hb1_22, hb2_12, hb2_22, hb1_11, hz, del1_const, del2_const, delBar1_const,
    delBar2_const, add_zero, sub_zero]
  constructor
  · rintro ⟨h1, _, h2, _⟩
    exact ⟨h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by norm_num, by simpa using h2, by norm_num⟩

/-- **Proposition 4.11 (`hs`, lines 817–831)**: Let $f_1, f_2$ be holomorphic functions on
$\mathbb{C}^2$ and $f_{\bar{j}} = \overline{f_j}$ ($j = 1, 2$).
1. $\omega$ is a solution to the Maxwell equations in vacuum with respect to the Minkowski metric
   if and only if $\partial_2 f_1 - \partial_1 f_2$ is independent of $z_1$ (equivalently,
   $\partial_1(\partial_2 f_1 - \partial_1 f_2) = 0$ everywhere, or $(\partial_2 f_1 -
   \partial_1 f_2)(z) = (\partial_2 f_1 - \partial_1 f_2)(w)$ whenever $z_2(z) = z_2(w)$).
2. In this case, $F_\omega = (\partial_1 f_2 - \partial_2 f_1)\,dz_1\wedge dz_2 +
   \overline{(\partial_1 f_2 - \partial_2 f_1)}\,d\bar{z}_1\wedge d\bar{z}_2$, and
   $\mathbf{E} = \mathbf{B}$ with $E_1 = B_1 = 0$,
   $E_2 = B_2 = 2\mathrm{Re}(\partial_2 f_1 - \partial_1 f_2)$, and
   $E_3 = B_3 = -2\mathrm{Im}(\partial_2 f_1 - \partial_1 f_2)$. -/
theorem prop_4_11 {f₁ f₂ fb₁ fb₂ : C2 → ℂ}
    (hf₁ : IsHolomorphicC2 f₁) (hf₂ : IsHolomorphicC2 f₂)
    (hreal : IsRealPotential f₁ f₂ fb₁ fb₂) :
    (IsMinkVacuumMaxwell (curvatureForm f₁ f₂ fb₁ fb₂) ↔
      ∀ z : C2, del1 (fun y ↦ del2 f₁ y - del1 f₂ y) z = 0) ∧
    (IsMinkVacuumMaxwell (curvatureForm f₁ f₂ fb₁ fb₂) ↔
      ∀ z w : C2, z2 z = z2 w → del2 f₁ z - del1 f₂ z = del2 f₁ w - del1 f₂ w) ∧
    (∀ z : C2, curvatureForm f₁ f₂ fb₁ fb₂ z =
      (del1 f₂ z - del2 f₁ z) • dz1_dz2 +
      star (del1 f₂ z - del2 f₁ z) • dzBar1_dzBar2) ∧
    (∀ z : C2,
      electricField f₁ f₂ fb₁ fb₂ z = magneticField f₁ f₂ fb₁ fb₂ z ∧
      electricField f₁ f₂ fb₁ fb₂ z 0 = 0 ∧
      electricField f₁ f₂ fb₁ fb₂ z 1 = 2 * ((del2 f₁ z - del1 f₂ z).re : ℂ) ∧
      electricField f₁ f₂ fb₁ fb₂ z 2 = -2 * ((del2 f₁ z - del1 f₂ z).im : ℂ)) := by
  have hfb₁_eq : fb₁ = fun y ↦ star (f₁ y) := funext hreal.1
  have hfb₂_eq : fb₂ = fun y ↦ star (f₂ y) := funext hreal.2
  have hfb₁ : IsAntiHolomorphicC2 fb₁ := hfb₁_eq ▸ isAntiHolomorphicC2_conj_iff.mpr hf₁
  have hfb₂ : IsAntiHolomorphicC2 fb₂ := hfb₂_eq ▸ isAntiHolomorphicC2_conj_iff.mpr hf₂
  have c1 : ContDiff ℝ 2 f₁ := (contDiff_of_isHolomorphicC2 hf₁).of_le le_top
  have c2 : ContDiff ℝ 2 f₂ := (contDiff_of_isHolomorphicC2 hf₂).of_le le_top
  have hd_diff : Differentiable ℝ (fun y ↦ del2 f₁ y - del1 f₂ y) := fun z ↦
    (differentiableAt_del2 (c1.contDiffAt (x := z))).sub
      (differentiableAt_del1 (c2.contDiffAt (x := z)))
  have hd_del1 : ∀ z : C2, del1 (fun y ↦ del2 f₁ y - del1 f₂ y) z =
      del1 (del2 f₁) z - del1 (del1 f₂) z := fun z ↦
    del1_sub (differentiableAt_del2 (c1.contDiffAt (x := z)))
      (differentiableAt_del1 (c2.contDiffAt (x := z)))
  have hd_delBar1 : ∀ z : C2, delBar1 (fun y ↦ del2 f₁ y - del1 f₂ y) z = 0 := by
    intro z
    rw [delBar1_sub (differentiableAt_del2 (c1.contDiffAt (x := z)))
      (differentiableAt_del1 (c2.contDiffAt (x := z))),
      ← del2_delBar1_comm (c1.contDiffAt (x := z)),
      ← del1_delBar1_comm (c2.contDiffAt (x := z))]
    have hb1 : delBar1 f₁ = fun _ ↦ (0 : ℂ) := funext fun y ↦ congr_fun hf₁.2.1 y
    have hb2 : delBar1 f₂ = fun _ ↦ (0 : ℂ) := funext fun y ↦ congr_fun hf₂.2.1 y
    rw [hb1, hb2, del2_const, del1_const, sub_self]
  have hiff1 : IsMinkVacuumMaxwell (curvatureForm f₁ f₂ fb₁ fb₂) ↔
      ∀ z : C2, del1 (fun y ↦ del2 f₁ y - del1 f₂ y) z = 0 := by
    rw [mink_holomorphic_vacuum_iff hf₁ hf₂ hfb₁ hfb₂]
    constructor
    · intro h z
      rw [hd_del1]
      exact (h z).1
    · intro h z
      have h1 : del1 (del2 f₁) z - del1 (del1 f₂) z = 0 := by rw [← hd_del1]; exact h z
      refine ⟨h1, ?_⟩
      rw [hfb₁_eq, hfb₂_eq]
      have hd2f1 : DifferentiableAt ℝ (del2 f₁) z :=
        differentiableAt_del2 (c1.contDiffAt (x := z))
      have hd1f2 : DifferentiableAt ℝ (del1 f₂) z :=
        differentiableAt_del1 (c2.contDiffAt (x := z))
      have h_b12 : delBar1 (delBar2 fun y ↦ star (f₁ y)) z = star (del1 (del2 f₁) z) := by
        have hfun : (delBar2 fun y ↦ star (f₁ y)) = fun y ↦ star (del2 f₁ y) :=
          funext fun y ↦ delBar2_conj (hf₁.1 y)
        rw [hfun, delBar1_conj hd2f1]
      have h_b11 : delBar1 (delBar1 fun y ↦ star (f₂ y)) z = star (del1 (del1 f₂) z) := by
        have hfun : (delBar1 fun y ↦ star (f₂ y)) = fun y ↦ star (del1 f₂ y) :=
          funext fun y ↦ delBar1_conj (hf₂.1 y)
        rw [hfun, delBar1_conj hd1f2]
      rw [h_b12, h_b11, ← star_sub, h1, star_zero]
  have hiff2 : IsMinkVacuumMaxwell (curvatureForm f₁ f₂ fb₁ fb₂) ↔
      ∀ z w : C2, z2 z = z2 w → del2 f₁ z - del1 f₂ z = del2 f₁ w - del1 f₂ w := by
    rw [hiff1]
    constructor
    · intro h z w hz2
      let γ : ℝ → C2 := fun t ↦ z + t • (w - z)
      have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (w - z) t := fun t ↦ by
        simpa [γ] using ((hasDerivAt_id t).smul_const (w - z)).const_add z
      have hcomp_diff : Differentiable ℝ (fun t ↦ del2 f₁ (γ t) - del1 f₂ (γ t)) :=
        hd_diff.comp fun t ↦ (hγ_deriv t).differentiableAt
      have hderiv0 : ∀ t : ℝ, deriv (fun s ↦ del2 f₁ (γ s) - del1 f₂ (γ s)) t = 0 := by
        intro t
        have hchain : HasDerivAt (fun s ↦ del2 f₁ (γ s) - del1 f₂ (γ s))
            ((fderiv ℝ (fun y ↦ del2 f₁ y - del1 f₂ y) (γ t)) (w - z)) t :=
          (hd_diff (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
        rw [hchain.deriv,
          fderiv_apply_eq_wirtinger (fun y ↦ del2 f₁ y - del1 f₂ y) (γ t) (w - z),
          h (γ t), hd_delBar1 (γ t)]
        have hz2_sub : z2 (w - z) = 0 := by
          simp only [z2_def, PiLp.sub_apply]
          exact sub_eq_zero.mpr hz2.symm
        rw [hz2_sub]
        simp
      have hconst := is_const_of_deriv_eq_zero hcomp_diff hderiv0 (0 : ℝ) (1 : ℝ)
      have hγ0 : γ 0 = z := by simp [γ]
      have hγ1 : γ 1 = w := by simp [γ]
      simpa [hγ0, hγ1] using hconst
    · intro h z
      have hline : ∀ t : ℝ, del2 f₁ (z + t • ez1) - del1 f₂ (z + t • ez1) =
          del2 f₁ z - del1 f₂ z := fun t ↦
        h (z + t • ez1) z (by simp [z2_def, ez1_def, c2Pt_def])
      have hline_i : ∀ t : ℝ,
          del2 f₁ (z + t • (Complex.I • ez1)) - del1 f₂ (z + t • (Complex.I • ez1)) =
            del2 f₁ z - del1 f₂ z := fun t ↦
        h (z + t • (Complex.I • ez1)) z (by simp [z2_def, ez1_def, c2Pt_def])
      have hd0 : dx0Op (fun y ↦ del2 f₁ y - del1 f₂ y) z = 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ z + t • ez1) ez1 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ez1).const_add z
        have hz0 : z + (0 : ℝ) • ez1 = z := by simp
        have hfd : HasFDerivAt (fun y ↦ del2 f₁ y - del1 f₂ y)
            (fderiv ℝ (fun y ↦ del2 f₁ y - del1 f₂ y) z) (z + (0 : ℝ) • ez1) := by
          rw [hz0]; exact (hd_diff z).hasFDerivAt
        have h2 : HasDerivAt (fun t : ℝ ↦ del2 f₁ (z + t • ez1) - del1 f₂ (z + t • ez1))
            ((fderiv ℝ (fun y ↦ del2 f₁ y - del1 f₂ y) z) ez1) 0 :=
          hfd.comp_hasDerivAt 0 h1
        have h3 : (fun t : ℝ ↦ del2 f₁ (z + t • ez1) - del1 f₂ (z + t • ez1)) =
            fun _ ↦ del2 f₁ z - del1 f₂ z := funext hline
        rw [h3] at h2
        simpa [dx0Op_apply] using
          ((hasDerivAt_const (0 : ℝ) (del2 f₁ z - del1 f₂ z)).unique h2).symm
      have hd1 : dx1Op (fun y ↦ del2 f₁ y - del1 f₂ y) z = 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ z + t • (Complex.I • ez1)) (Complex.I • ez1) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Complex.I • ez1)).const_add z
        have hz0 : z + (0 : ℝ) • (Complex.I • ez1) = z := by simp
        have hfd : HasFDerivAt (fun y ↦ del2 f₁ y - del1 f₂ y)
            (fderiv ℝ (fun y ↦ del2 f₁ y - del1 f₂ y) z) (z + (0 : ℝ) • (Complex.I • ez1)) := by
          rw [hz0]; exact (hd_diff z).hasFDerivAt
        have h2 : HasDerivAt (fun t : ℝ ↦ del2 f₁ (z + t • (Complex.I • ez1)) -
            del1 f₂ (z + t • (Complex.I • ez1)))
            ((fderiv ℝ (fun y ↦ del2 f₁ y - del1 f₂ y) z) (Complex.I • ez1)) 0 :=
          hfd.comp_hasDerivAt 0 h1
        have h3 : (fun t : ℝ ↦ del2 f₁ (z + t • (Complex.I • ez1)) -
            del1 f₂ (z + t • (Complex.I • ez1))) = fun _ ↦ del2 f₁ z - del1 f₂ z := funext hline_i
        rw [h3] at h2
        simpa [dx1Op_apply] using
          ((hasDerivAt_const (0 : ℝ) (del2 f₁ z - del1 f₂ z)).unique h2).symm
      rw [del1_eq, hd0, hd1]; ring
  refine ⟨hiff1, hiff2, fun z ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨h12_symm, _, _, _⟩ := realPotential_curvature_symm hf₁.1 hf₂.1 hreal z
    have hb1 : delBar1 f₁ z = 0 := congr_fun hf₁.2.1 z
    have hb2 : delBar2 f₁ z = 0 := congr_fun hf₁.2.2 z
    have hb3 : delBar1 f₂ z = 0 := congr_fun hf₂.2.1 z
    have hb4 : delBar2 f₂ z = 0 := congr_fun hf₂.2.2 z
    have ha1 : del1 fb₁ z = 0 := congr_fun hfb₁.2.1 z
    have ha2 : del2 fb₁ z = 0 := congr_fun hfb₁.2.2 z
    have ha3 : del1 fb₂ z = 0 := congr_fun hfb₂.2.1 z
    have ha4 : del2 fb₂ z = 0 := congr_fun hfb₂.2.2 z
    rw [curvatureForm_def]; dsimp only; rw [h12_symm]
    simp only [F12_def, F1b1_def, F2b2_def, F1b2_def, F2b1_def,
      hb1, hb2, hb3, hb4, ha1, ha2, ha3, ha4, sub_self, zero_smul, add_zero]
  · obtain ⟨h12_symm, _, _, _⟩ := realPotential_curvature_symm hf₁.1 hf₂.1 hreal z
    have hb1 : delBar1 f₁ z = 0 := congr_fun hf₁.2.1 z
    have hb2 : delBar2 f₁ z = 0 := congr_fun hf₁.2.2 z
    have hb3 : delBar1 f₂ z = 0 := congr_fun hf₂.2.1 z
    have hb4 : delBar2 f₂ z = 0 := congr_fun hf₂.2.2 z
    have ha1 : del1 fb₁ z = 0 := congr_fun hfb₁.2.1 z
    have ha2 : del2 fb₁ z = 0 := congr_fun hfb₁.2.2 z
    have ha3 : del1 fb₂ z = 0 := congr_fun hfb₂.2.1 z
    have ha4 : del2 fb₂ z = 0 := congr_fun hfb₂.2.2 z
    have hF1b1 : F1b1 f₁ fb₁ z = 0 := by simp [F1b1_def, ha1, hb1]
    have hF2b2 : F2b2 f₂ fb₂ z = 0 := by simp [F2b2_def, ha4, hb4]
    have hF1b2 : F1b2 f₁ fb₂ z = 0 := by simp [F1b2_def, ha3, hb2]
    have hF2b1 : F2b1 f₂ fb₁ z = 0 := by simp [F2b1_def, ha2, hb3]
    have hre_im : ∀ w : ℂ, w + star w = 2 * (w.re : ℂ) ∧
        -Complex.I * (w - star w) = 2 * (w.im : ℂ) := by
      intro w
      refine ⟨?_, ?_⟩
      · apply Complex.ext <;> simp [two_mul]
      · apply Complex.ext <;> simp [two_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i
      · simp [electricField_def, magneticField_def, hF1b1, hF2b2]
      · simp [electricField_def, magneticField_def, hF1b2, hF2b1]; ring
      · simp [electricField_def, magneticField_def, hF1b2, hF2b1]
    · simp [electricField_def, hF1b1]
    · simp only [electricField_def, vec3CField_apply_one,
        h12_symm, hF1b2, hF2b1, add_zero, sub_zero]
      have hre : -(F12 f₁ f₂ z + star (F12 f₁ f₂ z)) =
          2 * ((del2 f₁ z - del1 f₂ z).re : ℂ) := by
        rw [(hre_im (F12 f₁ f₂ z)).1]
        have hneg : del2 f₁ z - del1 f₂ z = -F12 f₁ f₂ z := by simp [F12_def]
        rw [hneg, Complex.neg_re, Complex.ofReal_neg]
        ring
      exact hre
    · simp only [electricField_def, vec3CField_apply_two, h12_symm, hF1b2, hF2b1, sub_zero]
      have him : -Complex.I * (F12 f₁ f₂ z - star (F12 f₁ f₂ z)) =
          -2 * ((del2 f₁ z - del1 f₂ z).im : ℂ) := by
        rw [(hre_im (F12 f₁ f₂ z)).2]
        have hneg : del2 f₁ z - del1 f₂ z = -F12 f₁ f₂ z := by simp [F12_def]
        rw [hneg, Complex.neg_im, Complex.ofReal_neg]
        ring
      exact him

private noncomputable def z1ℂCLM : C2 →L[ℂ] ℂ := EuclideanSpace.proj (0 : Fin 2)
private noncomputable def z2ℂCLM : C2 →L[ℂ] ℂ := EuclideanSpace.proj (1 : Fin 2)

private lemma z1ℂCLM_apply (z : C2) : z1ℂCLM z = z1 z := rfl
private lemma z2ℂCLM_apply (z : C2) : z2ℂCLM z = z2 z := rfl

private lemma del1_z1 (z : C2) : del1 z1 z = 1 := by
  have h : del1 z1 z = fderiv ℂ z1ℂCLM z ez1 := by
    change (TauCeti.wirtingerDeriv (⇑z1ℂCLM) z) ez1 = fderiv ℂ z1ℂCLM z ez1
    rw [(z1ℂCLM.differentiable z).wirtingerDeriv_eq_fderiv]
  rw [h, z1ℂCLM.fderiv]; simp [z1ℂCLM_apply, z1_def, ez1_def, c2Pt_def]

private lemma del2_z1 (z : C2) : del2 z1 z = 0 := by
  have h : del2 z1 z = fderiv ℂ z1ℂCLM z ez2 := by
    change (TauCeti.wirtingerDeriv (⇑z1ℂCLM) z) ez2 = fderiv ℂ z1ℂCLM z ez2
    rw [(z1ℂCLM.differentiable z).wirtingerDeriv_eq_fderiv]
  rw [h, z1ℂCLM.fderiv]; simp [z1ℂCLM_apply, z1_def, ez2_def, c2Pt_def]

private lemma delBar1_z1 (z : C2) : delBar1 z1 z = 0 := by
  have h := (z1ℂCLM.differentiable z).conjWirtingerDeriv_eq_zero
  exact congr_arg (fun L ↦ L ez1) h

private lemma delBar2_z1 (z : C2) : delBar2 z1 z = 0 := by
  have h := (z1ℂCLM.differentiable z).conjWirtingerDeriv_eq_zero
  exact congr_arg (fun L ↦ L ez2) h

private lemma del1_comp_z2 {g : ℂ → ℂ} (hg : Differentiable ℂ g) (z : C2) :
    del1 (fun y ↦ g (z2 y)) z = 0 := by
  have hc : DifferentiableAt ℂ (g ∘ z2ℂCLM) z := (hg (z2 z)).comp z (z2ℂCLM.differentiable z)
  have h : del1 (fun y ↦ g (z2 y)) z = fderiv ℂ (g ∘ z2ℂCLM) z ez1 := by
    change (TauCeti.wirtingerDeriv (g ∘ ⇑z2ℂCLM) z) ez1 = fderiv ℂ (g ∘ z2ℂCLM) z ez1
    rw [hc.wirtingerDeriv_eq_fderiv]
  have hf : HasFDerivAt (g ∘ z2ℂCLM)
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv g (z2 z))).comp z2ℂCLM) z :=
    (hg (z2 z)).hasDerivAt.hasFDerivAt.comp z z2ℂCLM.hasFDerivAt
  rw [h, hf.fderiv]
  simp [z2ℂCLM_apply, z2_def, ez1_def, c2Pt_def]

private lemma del2_comp_z2 {g : ℂ → ℂ} (hg : Differentiable ℂ g) (z : C2) :
    del2 (fun y ↦ g (z2 y)) z = deriv g (z2 z) := by
  have hc : DifferentiableAt ℂ (g ∘ z2ℂCLM) z := (hg (z2 z)).comp z (z2ℂCLM.differentiable z)
  have h : del2 (fun y ↦ g (z2 y)) z = fderiv ℂ (g ∘ z2ℂCLM) z ez2 := by
    change (TauCeti.wirtingerDeriv (g ∘ ⇑z2ℂCLM) z) ez2 = fderiv ℂ (g ∘ z2ℂCLM) z ez2
    rw [hc.wirtingerDeriv_eq_fderiv]
  have hf : HasFDerivAt (g ∘ z2ℂCLM)
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv g (z2 z))).comp z2ℂCLM) z :=
    (hg (z2 z)).hasDerivAt.hasFDerivAt.comp z z2ℂCLM.hasFDerivAt
  rw [h, hf.fderiv]
  simp [z2ℂCLM_apply, z2_def, ez2_def, c2Pt_def]

private lemma del1_mul {f g : C2 → ℂ} {z : C2}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    del1 (fun y ↦ f y * g y) z = del1 f z * g z + f z * del1 g z := by
  have h : del1 (fun y ↦ f y * g y) z = f z * del1 g z + del1 f z * g z :=
    TauCeti.wirtingerDeriv_smul_apply hf hg ez1
  linear_combination h

private lemma del2_mul {f g : C2 → ℂ} {z : C2}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    del2 (fun y ↦ f y * g y) z = del2 f z * g z + f z * del2 g z := by
  have h : del2 (fun y ↦ f y * g y) z = f z * del2 g z + del2 f z * g z :=
    TauCeti.wirtingerDeriv_smul_apply hf hg ez2
  linear_combination h

/-- **Example 4.12 (`f1f2`, lines 833–838)**: Let $g, h : \mathbb{C} \to \mathbb{C}$ be entire
functions and set $f_1(z) = z_1^2 h(z_2) + g(z_2)$,
$f_2(z) = \frac{z_1^3}{3} h'(z_2)$, $f_{\bar{1}}(z) = \overline{f_1(z)}$, and
$f_{\bar{2}}(z) = \overline{f_2(z)}$. Then:
1. $f_1, f_2$ are holomorphic and $f_{\bar{j}} = \overline{f_j}$;
2. $\partial_2 f_1(z) - \partial_1 f_2(z) = g'(z_2)$ is independent of $z_1$, so $\omega$ solves
   the source-free Minkowski Maxwell equations;
3. $\Box f_1(z) = 4 h(z_2)$ and $\Box f_2(z) = 4 z_1 h'(z_2)$ (printed with coefficient $2$ in line
   837), so $\omega$ is not wavelike whenever $h \neq 0$, whereas the curvature $F_\omega$ is
   wavelike. -/
theorem example_4_12 {g h : ℂ → ℂ} (hg : Differentiable ℂ g) (hh : Differentiable ℂ h) :
    let f₁ : C2 → ℂ := fun z ↦ z1 z ^ 2 * h (z2 z) + g (z2 z)
    let f₂ : C2 → ℂ := fun z ↦ z1 z ^ 3 / 3 * deriv h (z2 z)
    let fb₁ : C2 → ℂ := fun z ↦ star (f₁ z)
    let fb₂ : C2 → ℂ := fun z ↦ star (f₂ z)
    IsHolomorphicC2 f₁ ∧ IsHolomorphicC2 f₂ ∧ IsRealPotential f₁ f₂ fb₁ fb₂ ∧
    (∀ z : C2, del2 f₁ z - del1 f₂ z = deriv g (z2 z)) ∧
    IsMinkVacuumMaxwell (curvatureForm f₁ f₂ fb₁ fb₂) ∧
    (∀ z : C2, dAlembert f₁ z = 4 * h (z2 z)) ∧
    (∀ z : C2, dAlembert f₂ z = 4 * z1 z * deriv h (z2 z)) ∧
    ((∃ w : ℂ, h w ≠ 0) → ¬ IsWavelikePotential f₁ f₂ fb₁ fb₂) ∧
    IsWavelikeCurvature f₁ f₂ fb₁ fb₂ := by
  intro f₁ f₂ fb₁ fb₂
  have hh' : Differentiable ℂ (deriv h) := hh.deriv
  have hg' : Differentiable ℂ (deriv g) := hg.deriv
  have hz1C : Differentiable ℂ z1 := z1ℂCLM.differentiable
  have hz2C : Differentiable ℂ z2 := z2ℂCLM.differentiable
  have hf1C : Differentiable ℂ f₁ :=
    ((hz1C.pow 2).mul (hh.comp hz2C)).add (hg.comp hz2C)
  have hf2C : Differentiable ℂ f₂ := by
    have hf2_eq : f₂ = fun z ↦ ((1 / 3 : ℂ) * z1 z ^ 3) * deriv h (z2 z) :=
      funext fun z ↦ by dsimp only [f₂]; ring
    rw [hf2_eq]
    exact ((hz1C.pow 3).const_mul (1 / 3 : ℂ)).mul (hh'.comp hz2C)
  have hhol1 : IsHolomorphicC2 f₁ := isHolomorphicC2_of_differentiable hf1C
  have hhol2 : IsHolomorphicC2 f₂ := isHolomorphicC2_of_differentiable hf2C
  have hreal : IsRealPotential f₁ f₂ fb₁ fb₂ := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  have c1 : ContDiff ℝ 3 f₁ := (contDiff_of_isHolomorphicC2 hhol1).of_le le_top
  have c2 : ContDiff ℝ 3 f₂ := (contDiff_of_isHolomorphicC2 hhol2).of_le le_top
  have hfb1_hol : IsAntiHolomorphicC2 fb₁ := isAntiHolomorphicC2_conj_iff.mpr hhol1
  have hfb2_hol : IsAntiHolomorphicC2 fb₂ := isAntiHolomorphicC2_conj_iff.mpr hhol2
  have cb1 : ContDiff ℝ 3 fb₁ := (contDiff_of_isAntiHolomorphicC2 hfb1_hol).of_le le_top
  have cb2 : ContDiff ℝ 3 fb₂ := (contDiff_of_isAntiHolomorphicC2 hfb2_hol).of_le le_top
  have hd_sqR : ∀ z : C2, DifferentiableAt ℝ (fun y ↦ z1 y ^ 2) z := fun z ↦
    ((hz1C z).pow 2).restrictScalars ℝ
  have hd_cuR : ∀ z : C2, DifferentiableAt ℝ (fun y ↦ z1 y ^ 3) z := fun z ↦
    ((hz1C z).pow 3).restrictScalars ℝ
  have hd_hhR : ∀ z : C2, DifferentiableAt ℝ (fun y ↦ h (z2 y)) z := fun z ↦
    ((hh (z2 z)).comp z (hz2C z)).restrictScalars ℝ
  have hd_ggR : ∀ z : C2, DifferentiableAt ℝ (fun y ↦ g (z2 y)) z := fun z ↦
    ((hg (z2 z)).comp z (hz2C z)).restrictScalars ℝ
  have hd_hh'R : ∀ z : C2, DifferentiableAt ℝ (fun y ↦ deriv h (z2 y)) z := fun z ↦
    ((hh' (z2 z)).comp z (hz2C z)).restrictScalars ℝ
  have hd_prodR : ∀ z : C2, DifferentiableAt ℝ (fun y ↦ z1 y ^ 2 * h (z2 y)) z := fun z ↦
    (hd_sqR z).mul (hd_hhR z)
  have hd_cu3R : ∀ z : C2, DifferentiableAt ℝ (fun y ↦ (1 / 3 : ℂ) * z1 y ^ 3) z := fun z ↦
    (hd_cuR z).const_smul (1 / 3 : ℂ)
  have hd_zhR : ∀ z : C2, DifferentiableAt ℝ (fun y ↦ z1 y * h (z2 y)) z := fun z ↦
    (hz1C.restrictScalars ℝ z).mul (hd_hhR z)
  have dz1_sq : ∀ z : C2, del1 (fun y ↦ z1 y ^ 2) z = 2 * z1 z := fun z ↦ by
    have hsq : (fun y ↦ z1 y ^ 2) = fun y ↦ z1 y * z1 y := funext fun y ↦ sq (z1 y)
    rw [hsq, del1_mul (hz1C.restrictScalars ℝ z) (hz1C.restrictScalars ℝ z), del1_z1]; ring
  have dz1_cu : ∀ z : C2, del1 (fun y ↦ z1 y ^ 3) z = 3 * z1 z ^ 2 := fun z ↦ by
    have hcu : (fun y ↦ z1 y ^ 3) = fun y ↦ z1 y * (z1 y ^ 2) := funext fun y ↦ by ring
    rw [hcu, del1_mul (hz1C.restrictScalars ℝ z) (hd_sqR z), del1_z1, dz1_sq]; ring
  have hd1_f1 : ∀ z : C2, del1 f₁ z = 2 * z1 z * h (z2 z) := fun z ↦ by
    dsimp only [f₁]
    rw [del1_add (hd_prodR z) (hd_ggR z),
      del1_mul (hd_sqR z) (hd_hhR z),
      dz1_sq, del1_comp_z2 hh, del1_comp_z2 hg]
    ring
  have hd2_f1 : ∀ z : C2, del2 f₁ z = z1 z ^ 2 * deriv h (z2 z) + deriv g (z2 z) := fun z ↦ by
    dsimp only [f₁]
    rw [del2_add (hd_prodR z) (hd_ggR z),
      del2_mul (hd_sqR z) (hd_hhR z),
      del2_comp_z2 hh, del2_comp_z2 hg]
    have dz2_sq : del2 (fun y ↦ z1 y ^ 2) z = 0 := by
      have hsq : (fun y ↦ z1 y ^ 2) = fun y ↦ z1 y * z1 y := funext fun y ↦ sq (z1 y)
      rw [hsq, del2_mul (hz1C.restrictScalars ℝ z) (hz1C.restrictScalars ℝ z), del2_z1]; ring
    rw [dz2_sq]; ring
  have hd1_f2 : ∀ z : C2, del1 f₂ z = z1 z ^ 2 * deriv h (z2 z) := fun z ↦ by
    have hf2' : f₂ = fun y ↦ ((1 / 3 : ℂ) * z1 y ^ 3) * deriv h (z2 y) :=
      funext fun y ↦ by dsimp only [f₂]; ring
    rw [hf2', del1_mul (hd_cu3R z) (hd_hh'R z),
      del1_const_smul (1 / 3 : ℂ) (hd_cuR z),
      dz1_cu, del1_comp_z2 hh']
    ring
  have hdiff_eq : ∀ z : C2, del2 f₁ z - del1 f₂ z = deriv g (z2 z) := fun z ↦ by
    rw [hd2_f1, hd1_f2]; ring
  have hmax : IsMinkVacuumMaxwell (curvatureForm f₁ f₂ fb₁ fb₂) := by
    rw [(prop_4_11 hhol1 hhol2 hreal).2.1]
    intro z w hz2
    rw [hdiff_eq z, hdiff_eq w, hz2]
  have hbox_f1 : ∀ z : C2, dAlembert f₁ z = 4 * h (z2 z) := by
    intro z
    have hb1 : delBar1 f₁ = fun _ ↦ (0 : ℂ) := funext fun y ↦ congr_fun hhol1.2.1 y
    have hb2 : delBar2 f₁ = fun _ ↦ (0 : ℂ) := funext fun y ↦ congr_fun hhol1.2.2 y
    have hd1_fun : del1 f₁ = fun y ↦ (2 : ℂ) * (z1 y * h (z2 y)) :=
      funext fun y ↦ by rw [hd1_f1 y]; ring
    rw [dAlembert_apply, hb1, hb2, hd1_fun,
      del1_const_smul (2 : ℂ) (hd_zhR z),
      del1_mul (hz1C.restrictScalars ℝ z) (hd_hhR z),
      del1_z1, del1_comp_z2 hh, delBar1_const, del2_const]
    ring
  have hbox_f2 : ∀ z : C2, dAlembert f₂ z = 4 * z1 z * deriv h (z2 z) := by
    intro z
    have hb1 : delBar1 f₂ = fun _ ↦ (0 : ℂ) := funext fun y ↦ congr_fun hhol2.2.1 y
    have hb2 : delBar2 f₂ = fun _ ↦ (0 : ℂ) := funext fun y ↦ congr_fun hhol2.2.2 y
    have hd1_fun : del1 f₂ = fun y ↦ z1 y ^ 2 * deriv h (z2 y) := funext hd1_f2
    rw [dAlembert_apply, hb1, hb2, hd1_fun,
      del1_mul (hd_sqR z) (hd_hh'R z),
      dz1_sq, del1_comp_z2 hh', delBar1_const, del2_const]
    ring
  have hcurv_wave : IsWavelikeCurvature f₁ f₂ fb₁ fb₂ := by
    have hb1 : delBar1 f₁ = fun _ ↦ (0 : ℂ) := funext fun y ↦ congr_fun hhol1.2.1 y
    have hb2 : delBar2 f₁ = fun _ ↦ (0 : ℂ) := funext fun y ↦ congr_fun hhol1.2.2 y
    have hb3 : delBar1 f₂ = fun _ ↦ (0 : ℂ) := funext fun y ↦ congr_fun hhol2.2.1 y
    have hb4 : delBar2 f₂ = fun _ ↦ (0 : ℂ) := funext fun y ↦ congr_fun hhol2.2.2 y
    have ha1 : del1 fb₁ = fun _ ↦ (0 : ℂ) := funext fun y ↦ congr_fun hfb1_hol.2.1 y
    have ha2 : del2 fb₁ = fun _ ↦ (0 : ℂ) := funext fun y ↦ congr_fun hfb1_hol.2.2 y
    have ha3 : del1 fb₂ = fun _ ↦ (0 : ℂ) := funext fun y ↦ congr_fun hfb2_hol.2.1 y
    have ha4 : del2 fb₂ = fun _ ↦ (0 : ℂ) := funext fun y ↦ congr_fun hfb2_hol.2.2 y
    have hF12_eq : F12 f₁ f₂ = fun y ↦ -deriv g (z2 y) := funext fun y ↦ by
      have := hdiff_eq y; rw [F12_def]; linear_combination -this
    have hFb12_eq : Fb1b2 fb₁ fb₂ = fun y ↦ star (-deriv g (z2 y)) := funext fun y ↦ by
      obtain ⟨h12s, _, _, _⟩ := realPotential_curvature_symm hhol1.1 hhol2.1 hreal y
      rw [h12s, hF12_eq]
    have hbox_dg : ∀ y : C2, dAlembert (fun w ↦ deriv g (z2 w)) y = 0 := fun y ↦ by
      have hdgC : Differentiable ℂ (fun w ↦ deriv g (z2 w)) := hg'.comp hz2C
      have hdg_hol := isHolomorphicC2_of_differentiable hdgC
      have hb1' : delBar1 (fun w ↦ deriv g (z2 w)) = fun _ ↦ (0 : ℂ) :=
        funext fun w ↦ congr_fun hdg_hol.2.1 w
      have hb2' : delBar2 (fun w ↦ deriv g (z2 w)) = fun _ ↦ (0 : ℂ) :=
        funext fun w ↦ congr_fun hdg_hol.2.2 w
      have hd1' : del1 (fun w ↦ deriv g (z2 w)) = fun _ ↦ (0 : ℂ) :=
        funext (del1_comp_z2 hg')
      rw [dAlembert_apply, hb1', hb2', hd1', del1_const, delBar1_const, del2_const]; ring
    have hF12_wave : IsMHarmonic (F12 f₁ f₂) := fun y ↦ by
      have hneg : F12 f₁ f₂ = fun w ↦ (-1 : ℂ) * deriv g (z2 w) :=
        funext fun w ↦ by rw [hF12_eq]; ring
      have cdg : ContDiff ℝ 2 (fun w ↦ deriv g (z2 w)) :=
        (contDiff_of_isHolomorphicC2
          (isHolomorphicC2_of_differentiable (hg'.comp hz2C))).of_le le_top
      rw [hneg, dAlembert_const_smul (-1) cdg y, hbox_dg y, mul_zero]
    have hFb12_wave : IsMHarmonic (Fb1b2 fb₁ fb₂) := fun y ↦ by
      have hconj_eq : Fb1b2 fb₁ fb₂ = fun w ↦ star (F12 f₁ f₂ w) := funext fun w ↦ by
        rw [hFb12_eq, hF12_eq]
      have cF12 : ContDiff ℝ 2 (F12 f₁ f₂) := (contDiff_del1 c2).sub (contDiff_del2 c1)
      have cF12' := cF12.contDiffAt (x := y)
      rw [dAlembert_apply]
      have hd1 : del1 (fun w ↦ star (F12 f₁ f₂ w)) = fun w ↦ star (delBar1 (F12 f₁ f₂) w) :=
        funext fun w ↦ del1_conj (cF12.differentiable two_ne_zero w)
      have hdb1 : delBar1 (fun w ↦ star (F12 f₁ f₂ w)) = fun w ↦ star (del1 (F12 f₁ f₂) w) :=
        funext fun w ↦ delBar1_conj (cF12.differentiable two_ne_zero w)
      have hdb2 : delBar2 (fun w ↦ star (F12 f₁ f₂ w)) = fun w ↦ star (del2 (F12 f₁ f₂) w) :=
        funext fun w ↦ delBar2_conj (cF12.differentiable two_ne_zero w)
      rw [hconj_eq, hd1, hdb1, hdb2,
        del1_conj (differentiableAt_delBar1 cF12'),
        delBar1_conj (differentiableAt_del1 cF12'),
        del2_conj (differentiableAt_del2 cF12'),
        ← del2_delBar2_comm cF12']
      have hbox0 := hF12_wave y
      rw [dAlembert_apply] at hbox0
      have hstar0 := congr_arg star hbox0
      simp only [star_mul, star_sub, star_add, star_ofNat, star_zero] at hstar0
      linear_combination hstar0
    have h0_wave : IsMHarmonic (fun _ : C2 ↦ (0 : ℂ)) := fun y ↦ by
      have h0_1 : (del1 fun _ : C2 ↦ (0 : ℂ)) = fun _ ↦ (0 : ℂ) :=
        funext fun w ↦ del1_const 0 w
      have h0_b1 : (delBar1 fun _ : C2 ↦ (0 : ℂ)) = fun _ ↦ (0 : ℂ) :=
        funext fun w ↦ delBar1_const 0 w
      have h0_b2 : (delBar2 fun _ : C2 ↦ (0 : ℂ)) = fun _ ↦ (0 : ℂ) :=
        funext fun w ↦ delBar2_const 0 w
      change dAlembert (fun _ : C2 ↦ (0 : ℂ)) y = 0
      rw [dAlembert_apply, h0_1, h0_b1, h0_b2, del1_const, delBar1_const, del2_const]; ring
    refine ⟨hF12_wave, hFb12_wave, ?_, ?_, ?_, ?_⟩
    · have h0 : F1b1 f₁ fb₁ = fun _ ↦ (0 : ℂ) := funext fun y ↦ by simp [F1b1_def, ha1, hb1]
      rwa [h0]
    · have h0 : F2b2 f₂ fb₂ = fun _ ↦ (0 : ℂ) := funext fun y ↦ by simp [F2b2_def, ha4, hb4]
      rwa [h0]
    · have h0 : F1b2 f₁ fb₂ = fun _ ↦ (0 : ℂ) := funext fun y ↦ by simp [F1b2_def, ha3, hb2]
      rwa [h0]
    · have h0 : F2b1 f₂ fb₁ = fun _ ↦ (0 : ℂ) := funext fun y ↦ by simp [F2b1_def, ha2, hb3]
      rwa [h0]
  refine ⟨hhol1, hhol2, hreal, hdiff_eq, hmax, hbox_f1, hbox_f2, ?_, hcurv_wave⟩
  rintro ⟨w, hw⟩ hwave
  have h0 := hwave.1 (c2Pt 0 w)
  rw [hbox_f1, z2_c2Pt] at h0
  exact hw ((mul_eq_zero.mp h0).resolve_left (by norm_num))

/-- **Corollary 4.13 (`nonwavelike`, lines 840–842) / Theorem 1.2 (lines 104–106)**: There exist
real-analytic non-wavelike potentials $\omega$ solving the source-free Maxwell equations with
respect to the Minkowski metric (with wavelike curvature $F_\omega$). -/
theorem cor_4_13 :
    ∃ f₁ f₂ fb₁ fb₂ : C2 → ℂ,
      AnalyticOnNhd ℝ f₁ Set.univ ∧ AnalyticOnNhd ℝ f₂ Set.univ ∧
      AnalyticOnNhd ℝ fb₁ Set.univ ∧ AnalyticOnNhd ℝ fb₂ Set.univ ∧
      IsRealPotential f₁ f₂ fb₁ fb₂ ∧
      IsMinkVacuumMaxwell (curvatureForm f₁ f₂ fb₁ fb₂) ∧
      IsWavelikeCurvature f₁ f₂ fb₁ fb₂ ∧
      ¬ IsWavelikePotential f₁ f₂ fb₁ fb₂ := by
  let g : ℂ → ℂ := fun _ ↦ 0
  let h : ℂ → ℂ := fun _ ↦ 1
  have hg : Differentiable ℂ g := differentiable_const 0
  have hh : Differentiable ℂ h := differentiable_const 1
  obtain ⟨_, _, hreal, _, hmax, _, _, hnw, hcw⟩ := example_4_12 hg hh
  let z1ℝ : C2 →L[ℝ] ℂ := z1ℂCLM.restrictScalars ℝ
  have han1 : AnalyticOnNhd ℝ (fun z : C2 ↦ z1 z ^ 2 * h (z2 z) + g (z2 z)) Set.univ := fun z _ ↦
    (((z1ℝ.analyticAt z).pow 2).mul analyticAt_const).add analyticAt_const
  have h0_eq : (fun z : C2 ↦ z1 z ^ 3 / 3 * deriv h (z2 z)) = fun _ ↦ 0 := by
    ext z; simp [h]
  have han2 : AnalyticOnNhd ℝ (fun z : C2 ↦ z1 z ^ 3 / 3 * deriv h (z2 z)) Set.univ := by
    rw [h0_eq]; exact analyticOnNhd_const
  refine ⟨_, _, _, _, han1, han2, ?_, ?_, hreal, hmax, hcw, hnw ⟨0, one_ne_zero⟩⟩
  · intro z _
    exact (Complex.conjCLE.analyticAt _).comp (han1 z trivial)
  · intro z _
    exact (Complex.conjCLE.analyticAt _).comp (han2 z trivial)

end MinkowskiHolomorphicAndNonWavelike

/-! ### 2. Main Minkowski Theorem (Theorem 4.15 (`thm:main2`)) -/

section MinkowskiMainTheorem

private noncomputable def minkGaugeSum (f₁ f₂ fb₁ fb₂ : C2 → ℂ) (z : C2) : ℂ :=
  del1 f₁ z - delBar2 f₂ z + delBar1 fb₁ z - del2 fb₂ z

/-- **Theorem 4.15 (`thm:main2`, lines 847–849)**: Assume $\omega$ is a $C^2$ wavelike potential
($\Box f_j = \Box f_{\bar{j}} = 0$). Then $\omega$ is a solution to the Maxwell equations in vacuum
under the Minkowski metric if and only if
$\partial_1 f_1 - \bar{\partial}_2 f_2 + \bar{\partial}_1 f_{\bar{1}} - \partial_2 f_{\bar{2}}$
is constant on $\mathbb{C}^2$. -/
theorem thm_4_15 {f₁ f₂ fb₁ fb₂ : C2 → ℂ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hfb₁ : ContDiff ℝ 2 fb₁) (hfb₂ : ContDiff ℝ 2 fb₂)
    (hw : IsWavelikePotential f₁ f₂ fb₁ fb₂) :
    IsMinkVacuumMaxwell (curvatureForm f₁ f₂ fb₁ fb₂) ↔
      ∃ c : ℂ, ∀ z : C2,
        del1 f₁ z - delBar2 f₂ z + delBar1 fb₁ z - del2 fb₂ z = c := by
  have hS_diff : Differentiable ℝ (minkGaugeSum f₁ f₂ fb₁ fb₂) := fun z ↦
    (((differentiableAt_del1 (hf₁.contDiffAt (x := z))).sub
      (differentiableAt_delBar2 (hf₂.contDiffAt (x := z)))).add
      (differentiableAt_delBar1 (hfb₁.contDiffAt (x := z)))).sub
      (differentiableAt_del2 (hfb₂.contDiffAt (x := z)))
  have hS_derivs : ∀ z : C2,
      del1 (minkGaugeSum f₁ f₂ fb₁ fb₂) z = del1 (del1 f₁) z - del1 (delBar2 f₂) z +
        del1 (delBar1 fb₁) z - del1 (del2 fb₂) z ∧
      delBar1 (minkGaugeSum f₁ f₂ fb₁ fb₂) z = delBar1 (del1 f₁) z - delBar1 (delBar2 f₂) z +
        delBar1 (delBar1 fb₁) z - delBar1 (del2 fb₂) z ∧
      del2 (minkGaugeSum f₁ f₂ fb₁ fb₂) z = del2 (del1 f₁) z - del2 (delBar2 f₂) z +
        del2 (delBar1 fb₁) z - del2 (del2 fb₂) z ∧
      delBar2 (minkGaugeSum f₁ f₂ fb₁ fb₂) z = delBar2 (del1 f₁) z - delBar2 (delBar2 f₂) z +
        delBar2 (delBar1 fb₁) z - delBar2 (del2 fb₂) z := by
    intro z
    have c1 := hf₁.contDiffAt (x := z)
    have c2 := hf₂.contDiffAt (x := z)
    have cb1 := hfb₁.contDiffAt (x := z)
    have cb2 := hfb₂.contDiffAt (x := z)
    have d1 := differentiableAt_del1 c1
    have d2 := differentiableAt_delBar2 c2
    have d3 := differentiableAt_delBar1 cb1
    have d4 := differentiableAt_del2 cb2
    have hfun : minkGaugeSum f₁ f₂ fb₁ fb₂ = fun y ↦
        del1 f₁ y - delBar2 f₂ y + delBar1 fb₁ y - del2 fb₂ y := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hfun,
        del1_sub (f := fun y ↦ del1 f₁ y - delBar2 f₂ y + delBar1 fb₁ y) ((d1.sub d2).add d3) d4,
        del1_add (f := fun y ↦ del1 f₁ y - delBar2 f₂ y) (d1.sub d2) d3, del1_sub d1 d2]
    · rw [hfun,
        delBar1_sub (f := fun y ↦ del1 f₁ y - delBar2 f₂ y + delBar1 fb₁ y)
          ((d1.sub d2).add d3) d4,
        delBar1_add (f := fun y ↦ del1 f₁ y - delBar2 f₂ y) (d1.sub d2) d3, delBar1_sub d1 d2]
    · rw [hfun,
        del2_sub (f := fun y ↦ del1 f₁ y - delBar2 f₂ y + delBar1 fb₁ y) ((d1.sub d2).add d3) d4,
        del2_add (f := fun y ↦ del1 f₁ y - delBar2 f₂ y) (d1.sub d2) d3, del2_sub d1 d2]
    · rw [hfun,
        delBar2_sub (f := fun y ↦ del1 f₁ y - delBar2 f₂ y + delBar1 fb₁ y)
          ((d1.sub d2).add d3) d4,
        delBar2_add (f := fun y ↦ del1 f₁ y - delBar2 f₂ y) (d1.sub d2) d3, delBar2_sub d1 d2]
  have hJ_eq : ∀ z : C2,
      hodgeMink3 (extDeriv (fun y ↦ hodgeMink2 (curvatureForm f₁ f₂ fb₁ fb₂ y)) z) =
        (2 * del1 (minkGaugeSum f₁ f₂ fb₁ fb₂) z) • dz1Form +
        (2 * del2 (minkGaugeSum f₁ f₂ fb₁ fb₂) z) • dz2Form +
        (2 * delBar1 (minkGaugeSum f₁ f₂ fb₁ fb₂) z) • dzBar1Form +
        (2 * delBar2 (minkGaugeSum f₁ f₂ fb₁ fb₂) z) • dzBar2Form := by
    intro z
    have c1 := hf₁.contDiffAt (x := z)
    have c2 := hf₂.contDiffAt (x := z)
    have cb1 := hfb₁.contDiffAt (x := z)
    have cb2 := hfb₂.contDiffAt (x := z)
    have w1 : del1 (del1 f₁) z + delBar1 (delBar1 f₁) z = 2 * del2 (delBar2 f₁) z := by
      have := hw.1 z; rw [dAlembert_apply] at this; linear_combination (1 / 2 : ℂ) * this
    have w2 : del1 (del1 f₂) z + delBar1 (delBar1 f₂) z = 2 * del2 (delBar2 f₂) z := by
      have := hw.2.1 z; rw [dAlembert_apply] at this; linear_combination (1 / 2 : ℂ) * this
    have wb1 : del1 (del1 fb₁) z + delBar1 (delBar1 fb₁) z = 2 * del2 (delBar2 fb₁) z := by
      have := hw.2.2.1 z; rw [dAlembert_apply] at this; linear_combination (1 / 2 : ℂ) * this
    have wb2 : del1 (del1 fb₂) z + delBar1 (delBar1 fb₂) z = 2 * del2 (delBar2 fb₂) z := by
      have := hw.2.2.2 z; rw [dAlembert_apply] at this; linear_combination (1 / 2 : ℂ) * this
    obtain ⟨ds1, dsb1, ds2, dsb2⟩ := hS_derivs z
    have hcoeff1 : -(delBar1 (delBar1 f₁) z - 2 * del2 (delBar2 f₁) z) - del1 (delBar2 f₂) z +
        del1 (delBar1 fb₁) z - del1 (del2 fb₂) z =
        del1 (del1 f₁) z - del1 (delBar2 f₂) z + del1 (delBar1 fb₁) z - del1 (del2 fb₂) z := by
      linear_combination -w1
    have hcoeff2 : del1 (del2 f₁) z -
        (del1 (del1 f₂) z + delBar1 (delBar1 f₂) z - del2 (delBar2 f₂) z) +
        del2 (delBar1 fb₁) z - del2 (del2 fb₂) z =
        del2 (del1 f₁) z - del2 (delBar2 f₂) z + del2 (delBar1 fb₁) z - del2 (del2 fb₂) z := by
      rw [del1_del2_comm c1, del2_delBar1_comm cb1]
      linear_combination -w2
    have hcoeffb1 : del1 (delBar1 f₁) z - delBar1 (delBar2 f₂) z -
        (del1 (del1 fb₁) z - 2 * del2 (delBar2 fb₁) z) - del2 (delBar1 fb₂) z =
        delBar1 (del1 f₁) z - delBar1 (delBar2 f₂) z +
        delBar1 (delBar1 fb₁) z - delBar1 (del2 fb₂) z := by
      rw [del1_delBar1_comm c1, del2_delBar1_comm cb2]
      linear_combination -wb1
    have hcoeffb2 : del1 (delBar2 f₁) z - delBar2 (delBar2 f₂) z + delBar1 (delBar2 fb₁) z -
        (del1 (del1 fb₂) z + delBar1 (delBar1 fb₂) z - del2 (delBar2 fb₂) z) =
        delBar2 (del1 f₁) z - delBar2 (delBar2 f₂) z +
        delBar2 (delBar1 fb₁) z - delBar2 (del2 fb₂) z := by
      have hcomm : del2 (delBar2 fb₂) z = delBar2 (del2 fb₂) z := del2_delBar2_comm cb2
      rw [del1_delBar2_comm c1, delBar1_delBar2_comm cb1]
      linear_combination -wb2 - hcomm
    rw [extDeriv_hodgeMink2_curvatureForm hf₁ hf₂ hfb₁ hfb₂ z, hodgeMink3_basis,
      ds1, dsb1, ds2, dsb2, hcoeff1, hcoeff2, hcoeffb1, hcoeffb2]
  have hcurv : curvatureForm f₁ f₂ fb₁ fb₂ =
      extDeriv (complexPotentialForm f₁ f₂ fb₁ fb₂) :=
    funext fun z ↦ (extDeriv_complexPotentialForm (hf₁.differentiable two_ne_zero z)
      (hf₂.differentiable two_ne_zero z) (hfb₁.differentiable two_ne_zero z)
      (hfb₂.differentiable two_ne_zero z)).symm
  have hcurv_closed : ∀ z : C2, extDeriv (curvatureForm f₁ f₂ fb₁ fb₂) z = 0 := fun z ↦ by
    rw [hcurv]
    exact extDeriv_extDeriv_apply
      ((contDiff_complexPotentialForm hf₁ hf₂ hfb₁ hfb₂).contDiffAt (x := z)) (by simp)
  rw [isMinkVacuumMaxwell_iff, isMinkMaxwell_iff]
  have h0 : (0 : FormC2 1) = (0 : ℂ) • dz1Form + (0 : ℂ) • dz2Form +
      (0 : ℂ) • dzBar1Form + (0 : ℂ) • dzBar2Form := by module
  constructor
  · rintro ⟨_, hJ⟩
    refine ⟨minkGaugeSum f₁ f₂ fb₁ fb₂ 0, fun z ↦ ?_⟩
    refine isConst_of_wirtinger_eq_zero hS_diff (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_)
      (fun y ↦ ?_) z
    · have hy : (2 * del1 (minkGaugeSum f₁ f₂ fb₁ fb₂) y) • dz1Form +
          (2 * del2 (minkGaugeSum f₁ f₂ fb₁ fb₂) y) • dz2Form +
          (2 * delBar1 (minkGaugeSum f₁ f₂ fb₁ fb₂) y) • dzBar1Form +
          (2 * delBar2 (minkGaugeSum f₁ f₂ fb₁ fb₂) y) • dzBar2Form = 0 :=
        (hJ_eq y).symm.trans (hJ y)
      obtain ⟨c1, _, _, _⟩ := basis_1form_inj (hy.trans h0)
      linear_combination (1 / 2 : ℂ) * c1
    · have hy : (2 * del1 (minkGaugeSum f₁ f₂ fb₁ fb₂) y) • dz1Form +
          (2 * del2 (minkGaugeSum f₁ f₂ fb₁ fb₂) y) • dz2Form +
          (2 * delBar1 (minkGaugeSum f₁ f₂ fb₁ fb₂) y) • dzBar1Form +
          (2 * delBar2 (minkGaugeSum f₁ f₂ fb₁ fb₂) y) • dzBar2Form = 0 :=
        (hJ_eq y).symm.trans (hJ y)
      obtain ⟨_, _, cb1, _⟩ := basis_1form_inj (hy.trans h0)
      linear_combination (1 / 2 : ℂ) * cb1
    · have hy : (2 * del1 (minkGaugeSum f₁ f₂ fb₁ fb₂) y) • dz1Form +
          (2 * del2 (minkGaugeSum f₁ f₂ fb₁ fb₂) y) • dz2Form +
          (2 * delBar1 (minkGaugeSum f₁ f₂ fb₁ fb₂) y) • dzBar1Form +
          (2 * delBar2 (minkGaugeSum f₁ f₂ fb₁ fb₂) y) • dzBar2Form = 0 :=
        (hJ_eq y).symm.trans (hJ y)
      obtain ⟨_, c2, _, _⟩ := basis_1form_inj (hy.trans h0)
      linear_combination (1 / 2 : ℂ) * c2
    · have hy : (2 * del1 (minkGaugeSum f₁ f₂ fb₁ fb₂) y) • dz1Form +
          (2 * del2 (minkGaugeSum f₁ f₂ fb₁ fb₂) y) • dz2Form +
          (2 * delBar1 (minkGaugeSum f₁ f₂ fb₁ fb₂) y) • dzBar1Form +
          (2 * delBar2 (minkGaugeSum f₁ f₂ fb₁ fb₂) y) • dzBar2Form = 0 :=
        (hJ_eq y).symm.trans (hJ y)
      obtain ⟨_, _, _, cb2⟩ := basis_1form_inj (hy.trans h0)
      linear_combination (1 / 2 : ℂ) * cb2
  · rintro ⟨c, hc⟩
    have hS_const : minkGaugeSum f₁ f₂ fb₁ fb₂ = fun _ ↦ c := funext hc
    refine ⟨hcurv_closed, fun z ↦ ?_⟩
    rw [hJ_eq z, hS_const, del1_const, delBar1_const, del2_const, delBar2_const]
    simp

end MinkowskiMainTheorem

end

end Papers.arxiv_2101_09534
