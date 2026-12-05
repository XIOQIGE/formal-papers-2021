module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Quang A, Pham Huy Dien, Dang Quang
   Long, "Numerical solution of a nonlinear functional integro-differential equation",
   arXiv:2111.12826, https://arxiv.org/abs/2111.12826. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Title: Numerical solution of a nonlinear functional integro-differential equation
- Authors: Dang Quang A, Pham Huy Dien, Dang Quang Long
- Source: arXiv:2111.12826 (arXiv:2111.12826v1), https://arxiv.org/abs/2111.12826
- Copyright: Copyright © 2021 Dang Quang A, Pham Huy Dien, Dang Quang Long
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- Disclaimer: Provided without warranties of any kind (see CC BY 4.0, Section 5).
- Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
- Non-endorsement: Nothing herein implies endorsement by the original authors or licensor.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.OrderClosed

/-!
# Fourth-Order Navier Green's Function and Linear Boundary Value Problems

Complete Green's function infrastructure for the fourth-order Navier boundary value problem
$u^{(4)}(x) = \psi(x)$ on $[0, 1]$ with hinged-hinged (Navier) boundary conditions
$u(0) = u(1) = u''(0) = u''(1) = 0$ and its non-homogeneous boundary counterpart, formalized in
standard Lean axioms for `arXiv:2111.12826v1`.

## Main declarations

* `Papers.arxiv_2111_12826.navierGreen`: Green's function $G(x, s)$ on
  $\mathbb{R} \times \mathbb{R}$, with symmetry (`navierGreen_comm`), joint continuity
  (`continuous_navierGreen`), nonnegativity on $[0, 1]^2$ (`navierGreen_nonneg`), strict interior
  positivity (`navierGreen_pos`), and sharp pointwise bound $|G(x, s)| \le 1 / 48$
  (`abs_navierGreen_le`, `navierGreen_half_half`).
* `Papers.arxiv_2111_12826.navierGreenMaxNorm`: maximum $L^1$-kernel norm
  $M_0 = \sup_{x \in [0, 1]} \int_0^1 |G(x, s)|\,ds$, proved equal to $5 / 384$
  (`navierGreenMaxNorm_eq`) via the exact identity
  $\int_0^1 G(x, s)\,ds = (x^4 - 2 x^3 + x) / 24$ (`integral_navierGreen`,
  `integral_abs_navierGreen`).
* `Papers.arxiv_2111_12826.navierGreenDerivS`, `Papers.arxiv_2111_12826.navierGreenDeriv2S`:
  first and second partial derivatives $\partial_s G(x, s)$ and $\partial_s^2 G(x, s)$, proving
  $C^2$ regularity of $s \mapsto G(x, s)$ (`contDiff_two_navierGreen_right`), concavity
  (`navierGreenDeriv2S_nonpos`), and uniform derivative bounds (`abs_navierGreenDeriv2S_le`,
  `abs_navierGreenDerivS_le`).
* `Papers.arxiv_2111_12826.navierGreenOp`, `Papers.arxiv_2111_12826.IsLinearNavierSolution`:
  Green integral operator $(G\psi)(x) = \int_0^1 G(x, s)\psi(s)\,ds$ and classical $C^4([0, 1])$
  solution predicate, with existence (`isLinearNavierSolution_navierGreenOp`), uniqueness
  (`IsLinearNavierSolution.eqOn_navierGreenOp`), $C^6([0, 1])$ regularity for $\psi \in C^2([0, 1])$
  (`contDiffOn_six_navierGreenOp`), norm bound (`abs_navierGreenOp_le`), nonnegativity
  (`navierGreenOp_nonneg`), and strict interior positivity (`navierGreenOp_pos_of_ne_zero`).
* `Papers.arxiv_2111_12826.navierBoundaryPoly`,
  `Papers.arxiv_2111_12826.IsInhomLinearNavierSolution`: cubic boundary-lifting polynomial $p(x)$
  and existence/uniqueness for the non-homogeneous Navier boundary value problem
  (`isInhomLinearNavierSolution_navierGreenOp_add_poly`,
  `IsInhomLinearNavierSolution.eqOn_navierGreenOp_add_poly`).
* `Papers.arxiv_2111_12826.literalNavierGreen`: the literal displayed formula from `\eqref{eq7}`
  of the preprint, together with Lean-verified counterexamples (`literalNavierGreen_three_quarters`,
  `literalNavierGreen_three_quarters_neg`, `not_isLinearNavierSolution_literalNavierGreen_one`).

## Source correspondence

* `ADL2Archive.tex`, Section 2:
  * `\eqref{eq5}`, `\eqref{eq6}`: `IsLinearNavierSolution`, `navierGreenOp`,
    `isLinearNavierSolution_navierGreenOp`, `IsLinearNavierSolution.eqOn_navierGreenOp`.
  * `\eqref{eq7}` and line 189 ($G(x, s) \ge 0$): `navierGreen`, `navierGreen_nonneg`,
    `navierGreen_pos`.
  * `\eqref{eq10}`, `\eqref{eq11}` ($M_0 = 5 / 384$): `navierGreenMaxNorm`,
    `navierGreenMaxNorm_eq`, `integral_abs_navierGreen_le_maxNorm`, `abs_navierGreenOp_le`.
* `ADL2Archive.tex`, Section 3:
  * Remark 1 (lines 354–382, non-homogeneous Navier BVP): `navierBoundaryPoly`,
    `IsInhomLinearNavierSolution`, `isInhomLinearNavierSolution_navierGreenOp_add_poly`,
    `IsInhomLinearNavierSolution.eqOn_navierGreenOp_add_poly`.
  * Proposition 1 (`\label{prop1}`, $u_m \in C^6([0, 1])$ when $\psi_m \in C^2([0, 1])$):
    `contDiffOn_six_navierGreenOp`, `contDiffOn_six_navierGreenOp_add_poly`.
  * Proposition 2 (`\label{prop2}`, $C^2$ regularity of $s \mapsto G(x, s)$ for compound
    trapezoidal quadrature): `contDiff_two_navierGreen_right`, `contDiffOn_two_navierGreen_right`,
    `abs_navierGreenDeriv2S_le`.

## Formalization Notes

* In `\eqref{eq7}` (`ADL2Archive.tex`, lines 183–187), the preprint displays the middle linear
  coefficient inside the cubic factor as $-1$ ($x^2 - x + s^2$ and $s^2 - s + x^2$) rather than
  $-2$ ($x^2 - 2 x + s^2$ and $s^2 - 2 s + x^2$). That literal kernel (`literalNavierGreen`) takes
  the negative value $-3 / 256$ at $(3 / 4, 3 / 4)$ (`literalNavierGreen_three_quarters`),
  integrates against $1$ to $(5 x^4 - 6 x^3 + x) / 72$ rather than $(x^4 - 2 x^3 + x) / 24$ (hence
  does not yield $M_0 = 5 / 384$), and fails to solve $u^{(4)} = 1$ with homogeneous Navier
  boundary conditions (`not_isLinearNavierSolution_literalNavierGreen_one`). `navierGreen` uses
  the standard Euler–Bernoulli hinged-hinged Green's function with coefficient $-2$, which restores
  all properties used throughout the paper, including $G \ge 0$ and $M_0 = 5 / 384$.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_12826

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-! ### Private calculus and integration helpers -/

private lemma hasDerivAt_poly_congr {f : ℝ → ℝ} {f' : ℝ} (a₀ a₁ a₂ a₃ a₄ s : ℝ)
    (hf : ∀ t, f t = a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4)
    (hf' : f' = a₁ + 2 * a₂ * s + 3 * a₃ * s ^ 2 + 4 * a₄ * s ^ 3) :
    HasDerivAt f f' s := by
  have hp1 : HasDerivAt (fun t : ℝ ↦ a₁ * t) a₁ s := by
    simpa using (hasDerivAt_id s).const_mul a₁
  have hp2 : HasDerivAt (fun t : ℝ ↦ a₂ * t ^ 2) (2 * a₂ * s) s := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using (hasDerivAt_pow 2 s).const_mul a₂
  have hp3 : HasDerivAt (fun t : ℝ ↦ a₃ * t ^ 3) (3 * a₃ * s ^ 2) s := by
    simpa [Nat.add_one_sub_one, mul_assoc, mul_comm, mul_left_comm] using
      (hasDerivAt_pow 3 s).const_mul a₃
  have hp4 : HasDerivAt (fun t : ℝ ↦ a₄ * t ^ 4) (4 * a₄ * s ^ 3) s := by
    simpa [Nat.add_one_sub_one, mul_assoc, mul_comm, mul_left_comm] using
      (hasDerivAt_pow 4 s).const_mul a₄
  have hsum := ((((hasDerivAt_const s a₀).add hp1).add hp2).add hp3).add hp4
  exact (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
    dsimp only [Pi.add_apply]; exact hf t)).congr_deriv (by rw [hf']; ring)

private lemma integral_cubic_poly (a b c₀ c₁ c₂ c₃ : ℝ) :
    (∫ s in a..b, (c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3)) =
      (c₀ * b + (c₁ / 2) * b ^ 2 + (c₂ / 3) * b ^ 3 + (c₃ / 4) * b ^ 4) -
        (c₀ * a + (c₁ / 2) * a ^ 2 + (c₂ / 3) * a ^ 3 + (c₃ / 4) * a ^ 4) := by
  have hderiv : ∀ s ∈ uIcc a b,
      HasDerivAt (fun t ↦ c₀ * t + (c₁ / 2) * t ^ 2 + (c₂ / 3) * t ^ 3 + (c₃ / 4) * t ^ 4)
        (c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3) s := fun s _ ↦
    hasDerivAt_poly_congr 0 c₀ (c₁ / 2) (c₂ / 3) (c₃ / 4) s (fun _ ↦ by ring) (by ring)
  have hint : IntervalIntegrable (fun s ↦ c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3) volume a b :=
    (by fun_prop : Continuous fun s ↦ c₀ + c₁ * s + c₂ * s ^ 2 + c₃ * s ^ 3).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]

private lemma hasDerivAt_if_le {f g f' g' : ℝ → ℝ} (x s : ℝ)
    (hfg : f x = g x) (hf'g' : f' x = g' x)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t) :
    HasDerivAt (fun t ↦ if t ≤ x then f t else g t) (if s ≤ x then f' s else g' s) s := by
  rcases lt_trichotomy s x with hsx | rfl | hxs
  · rw [ite_eq_left hsx.le]
    refine (hf s).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hsx] with t ht
    exact ite_eq_left (le_of_lt ht)
  · rw [ite_eq_left le_rfl]
    have hleft : HasDerivWithinAt (fun t ↦ if t ≤ s then f t else g t) (f' s) (Iic s) s :=
      (hf s).hasDerivWithinAt.congr (fun t ht ↦ ite_eq_left ht) (ite_eq_left le_rfl)
    have hright : HasDerivWithinAt (fun t ↦ if t ≤ s then f t else g t) (f' s) (Ici s) s := by
      rw [hf'g']
      refine (hg s).hasDerivWithinAt.congr (fun t ht ↦ ?_) (by rw [ite_eq_left le_rfl, hfg])
      rcases eq_or_lt_of_le ht with rfl | hst
      · rw [ite_eq_left le_rfl, hfg]
      · exact ite_eq_right hst.not_ge
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
  · rw [ite_eq_right hxs.not_ge]
    refine (hg s).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hxs] with t ht
    exact ite_eq_right (not_le_of_gt ht)

private lemma intervalIntegrable_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable f volume a b :=
  (hf.mono (uIcc_subset_Icc ha hb)).intervalIntegrable

private lemma intervalIntegral_hasDerivWithinAt_right_Icc {g : ℝ → ℝ} {x : ℝ}
    (hg : ContinuousOn g (Icc 0 1)) (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun y ↦ ∫ ξ in (0 : ℝ)..y, g ξ) (g x) (Icc 0 1) x := by
  have hint : IntervalIntegrable g volume 0 x :=
    intervalIntegrable_Icc hg ⟨le_rfl, zero_le_one⟩ hx
  rcases hx.1.eq_or_lt with hxL | hLx
  · subst hxL
    have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
      inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds zero_lt_one)
    exact (intervalIntegral.integral_hasDerivWithinAt_right hint
      ⟨Ioo 0 1, hmem, (hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
      ((hg 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset hmem Ioo_subset_Icc_self))).mono Icc_subset_Ici_self
  · rcases hx.2.eq_or_lt with hxR | hxR
    · subst hxR
      have hmem : Ioc (0 : ℝ) 1 ∈ 𝓝[≤] (1 : ℝ) := by
        rw [← Ioi_inter_Iic, Set.inter_comm]
        exact inter_mem_nhdsWithin (Iic 1) (Ioi_mem_nhds zero_lt_one)
      exact (intervalIntegral.integral_hasDerivWithinAt_right hint
        ⟨Ioc 0 1, hmem, (hg.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc⟩
        ((hg 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset hmem Ioc_subset_Icc_self))).mono Icc_subset_Iic_self
    · exact (intervalIntegral.integral_hasDerivAt_right hint
        ⟨Ioo 0 1, Ioo_mem_nhds hLx hxR,
          (hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
        (hg.continuousAt (Icc_mem_nhds hLx hxR))).hasDerivWithinAt

private lemma contDiffOn_of_hasDerivWithinAt_Icc {n : ℕ} {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x)
    (hf' : ContDiffOn ℝ n f' (Icc 0 1)) :
    ContDiffOn ℝ (n + 1 : ℕ) f (Icc 0 1) := by
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 from rfl,
    contDiffOn_succ_iff_derivWithin hud]
  refine ⟨fun x hx ↦ (hderiv x hx).differentiableWithinAt, by simp, ?_⟩
  exact hf'.congr fun x hx ↦ (hderiv x hx).derivWithin (hud x hx)

private lemma intervalIntegral_pos_of_continuousOn_pos {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (hpos : ∀ ξ ∈ Icc a b, 0 < g ξ) :
    0 < ∫ ξ in a..b, g ξ := by
  obtain ⟨ξ₀, hξ₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hg
  have hle : ∫ _ in a..b, g ξ₀ ≤ ∫ ξ in a..b, g ξ :=
    intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      (hg.mono (uIcc_of_le hab.le).subset).intervalIntegrable fun ξ hξ ↦ hmin hξ
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith [mul_pos (sub_pos.mpr hab) (hpos ξ₀ hξ₀)]

private lemma eq_zero_of_contDiffOn_two_zero_Icc {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Icc 0 1)) (hw0 : w 0 = 0) (hw1 : w 1 = 0)
    (hw2 : ∀ x ∈ Icc (0 : ℝ) 1, iteratedDerivWithin 2 w (Icc 0 1) x = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, w x = 0 := by
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hw1_cd : ContDiffOn ℝ 1 w (Icc 0 1) := hw.of_le (by norm_num)
  have hw'_cd : ContDiffOn ℝ 1 (derivWithin w (Icc 0 1)) (Icc 0 1) :=
    hw.derivWithin hud (by norm_num)
  have hw'_diff : DifferentiableOn ℝ (derivWithin w (Icc 0 1)) (Icc 0 1) :=
    hw'_cd.differentiableOn one_ne_zero
  have hw'_fderiv : ∀ x ∈ Icc (0 : ℝ) 1,
      fderivWithin ℝ (derivWithin w (Icc 0 1)) (Icc 0 1) x = 0 := fun x hx ↦ by
    have hd : derivWithin (derivWithin w (Icc 0 1)) (Icc 0 1) x = 0 := by
      have hsucc := congrFun (iteratedDerivWithin_succ (n := 1) (f := w) (s := Icc 0 1)) x
      rw [iteratedDerivWithin_one] at hsucc
      exact hsucc.symm.trans (hw2 x hx)
    ext
    simp [fderivWithin_derivWithin, hd]
  have hw'_const : ∀ x ∈ Icc (0 : ℝ) 1,
      derivWithin w (Icc 0 1) x = derivWithin w (Icc 0 1) 0 := fun x hx ↦
    (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero hw'_diff hw'_fderiv hx
      ⟨le_rfl, zero_le_one⟩
  have hint := intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc hw1_cd zero_le_one
  have hcongr : (∫ x in (0 : ℝ)..1, derivWithin w (Icc 0 1) x) = derivWithin w (Icc 0 1) 0 := by
    rw [intervalIntegral.integral_congr fun x hx ↦ hw'_const x (by simpa [zero_le_one] using hx),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hc0 : derivWithin w (Icc 0 1) 0 = 0 := by linarith
  have hw_fderiv : ∀ x ∈ Icc (0 : ℝ) 1, fderivWithin ℝ w (Icc 0 1) x = 0 := fun x hx ↦ by
    have hd : derivWithin w (Icc 0 1) x = 0 := (hw'_const x hx).trans hc0
    ext
    simp [fderivWithin_derivWithin, hd]
  intro x hx
  have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (hw1_cd.differentiableOn one_ne_zero) hw_fderiv hx ⟨le_rfl, zero_le_one⟩
  exact hconst.trans hw0

/-! ### Part 1: Repaired fourth-order Navier Green's function -/

/-- Fourth-order Navier (hinged-hinged) Green's function on `[0, 1]` for `u⁽⁴⁾ = ψ` with
homogeneous boundary conditions `u(0) = u(1) = u''(0) = u''(1) = 0`. -/
def navierGreen (x s : ℝ) : ℝ :=
  if s ≤ x then (1 / 6 : ℝ) * s * (x - 1) * (x ^ 2 - 2 * x + s ^ 2)
  else (1 / 6 : ℝ) * x * (s - 1) * (s ^ 2 - 2 * s + x ^ 2)

theorem navierGreen_def (x s : ℝ) :
    navierGreen x s =
      if s ≤ x then (1 / 6 : ℝ) * s * (x - 1) * (x ^ 2 - 2 * x + s ^ 2)
      else (1 / 6 : ℝ) * x * (s - 1) * (s ^ 2 - 2 * s + x ^ 2) := by rfl

/-- Formula for `navierGreen x s` in the lower triangle `s ≤ x`. -/
theorem navierGreen_of_le {x s : ℝ} (h : s ≤ x) :
    navierGreen x s = (1 / 6 : ℝ) * s * (x - 1) * (x ^ 2 - 2 * x + s ^ 2) := by
  rw [navierGreen_def, ite_eq_left h]

/-- Formula for `navierGreen x s` in the upper triangle `x ≤ s`. -/
theorem navierGreen_of_ge {x s : ℝ} (h : x ≤ s) :
    navierGreen x s = (1 / 6 : ℝ) * x * (s - 1) * (s ^ 2 - 2 * s + x ^ 2) := by
  rw [navierGreen_def]
  rcases eq_or_lt_of_le h with rfl | hlt
  · rw [ite_eq_left le_rfl]
  · exact ite_eq_right hlt.not_ge

/-- Symmetry of the Navier Green's function: `G(x, s) = G(s, x)`. -/
theorem navierGreen_comm (x s : ℝ) : navierGreen x s = navierGreen s x := by
  rcases le_total s x with h | h
  · rw [navierGreen_of_le h, navierGreen_of_ge h]
  · rw [navierGreen_of_ge h, navierGreen_of_le h]

/-- Diagonal evaluation `G(x, x) = (1 / 3) * x ^ 2 * (1 - x) ^ 2`. -/
theorem navierGreen_diag (x : ℝ) : navierGreen x x = (1 / 3 : ℝ) * x ^ 2 * (1 - x) ^ 2 := by
  rw [navierGreen_of_le le_rfl]; ring

/-- Exact midpoint evaluation `G(1 / 2, 1 / 2) = 1 / 48`. -/
theorem navierGreen_half_half : navierGreen (1 / 2) (1 / 2) = 1 / 48 := by
  rw [navierGreen_diag]; norm_num

@[simp, grind =] theorem navierGreen_zero_left {s : ℝ} (hs : 0 ≤ s) : navierGreen 0 s = 0 := by
  rw [navierGreen_of_ge hs]; ring

@[simp, grind =] theorem navierGreen_one_left {s : ℝ} (hs : s ≤ 1) : navierGreen 1 s = 0 := by
  rw [navierGreen_of_le hs]; ring

@[simp, grind =] theorem navierGreen_zero_right {x : ℝ} (hx : 0 ≤ x) : navierGreen x 0 = 0 := by
  rw [navierGreen_of_le hx]; ring

@[simp, grind =] theorem navierGreen_one_right {x : ℝ} (hx : x ≤ 1) : navierGreen x 1 = 0 := by
  rw [navierGreen_of_ge hx]; ring

/-- Joint continuity of `(x, s) ↦ navierGreen x s` on `ℝ × ℝ`. -/
theorem continuous_navierGreen : Continuous (fun p : ℝ × ℝ ↦ navierGreen p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ navierGreen p.1 p.2) = fun p : ℝ × ℝ ↦
      if p.2 ≤ p.1 then (1 / 6 : ℝ) * p.2 * (p.1 - 1) * (p.1 ^ 2 - 2 * p.1 + p.2 ^ 2)
      else (1 / 6 : ℝ) * p.1 * (p.2 - 1) * (p.2 ^ 2 - 2 * p.2 + p.1 ^ 2) from
    funext fun p ↦ navierGreen_def p.1 p.2]
  refine Continuous.if_le ?_ ?_ continuous_snd continuous_fst fun p hp ↦ ?_
  · fun_prop
  · fun_prop
  · rw [hp]

/-- Continuity of `s ↦ navierGreen x s` on `ℝ` for fixed `x`. -/
theorem continuous_navierGreen_right (x : ℝ) : Continuous (navierGreen x) :=
  continuous_navierGreen.comp (continuous_const.prodMk continuous_id)

/-- Continuity of `x ↦ navierGreen x s` on `ℝ` for fixed `s`. -/
theorem continuous_navierGreen_left (s : ℝ) : Continuous (fun x ↦ navierGreen x s) :=
  continuous_navierGreen.comp (continuous_id.prodMk continuous_const)

private lemma navierGreen_nonneg_of_le {x s : ℝ} (hx : x ∈ Icc 0 1) (hs : s ∈ Icc 0 1)
    (hsx : s ≤ x) : 0 ≤ navierGreen x s := by
  rw [navierGreen_of_le hsx]
  have hfactor : (1 / 6 : ℝ) * s * (x - 1) * (x ^ 2 - 2 * x + s ^ 2) =
      (1 / 6 : ℝ) * s * (1 - x) * ((x - s) + s * (1 - s) + x * (1 - x)) := by ring
  rw [hfactor]
  have hs0 : 0 ≤ s := hs.1
  have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have hx0 : 0 ≤ x := hx.1
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hxs : 0 ≤ x - s := sub_nonneg.mpr hsx
  positivity

/-- Nonnegativity of `navierGreen` across `[0, 1] × [0, 1]`. -/
theorem navierGreen_nonneg {x s : ℝ} (hx : x ∈ Icc 0 1) (hs : s ∈ Icc 0 1) :
    0 ≤ navierGreen x s := by
  rcases le_total s x with hsx | hxs
  · exact navierGreen_nonneg_of_le hx hs hsx
  · rw [navierGreen_comm]
    exact navierGreen_nonneg_of_le hs hx hxs

private lemma navierGreen_pos_of_le {x s : ℝ} (hx : x ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1)
    (hsx : s ≤ x) : 0 < navierGreen x s := by
  rw [navierGreen_of_le hsx]
  have hfactor : (1 / 6 : ℝ) * s * (x - 1) * (x ^ 2 - 2 * x + s ^ 2) =
      (1 / 6 : ℝ) * s * (1 - x) * ((x - s) + s * (1 - s) + x * (1 - x)) := by ring
  rw [hfactor]
  have hs0 : 0 < s := hs.1
  have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hxs : 0 ≤ x - s := sub_nonneg.mpr hsx
  positivity

/-- Strict positivity of `navierGreen` on the open square `(0, 1) × (0, 1)`. -/
theorem navierGreen_pos {x s : ℝ} (hx : x ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1) :
    0 < navierGreen x s := by
  rcases le_total s x with hsx | hxs
  · exact navierGreen_pos_of_le hx hs hsx
  · rw [navierGreen_comm]
    exact navierGreen_pos_of_le hs hx hxs

private lemma navierGreen_le_of_le {x s : ℝ} (hx : x ∈ Icc 0 1) (hs : s ∈ Icc 0 1)
    (hsx : s ≤ x) : navierGreen x s ≤ 1 / 48 := by
  rw [navierGreen_of_le hsx]
  have hdiff : (1 / 48 : ℝ) - (1 / 6 : ℝ) * s * (x - 1) * (x ^ 2 - 2 * x + s ^ 2) =
      (1 / 12 : ℝ) * (s - (1 - x)) ^ 2 * ((x - s) + s * (1 - s) + x * (1 - x)) +
        (1 / 12 : ℝ) * (s ^ 2 + (1 - x) ^ 2 - 1 / 2) ^ 2 := by ring
  have hs0 : 0 ≤ s := hs.1
  have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have hx0 : 0 ≤ x := hx.1
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hxs : 0 ≤ x - s := sub_nonneg.mpr hsx
  have hnn : 0 ≤ (1 / 12 : ℝ) * (s - (1 - x)) ^ 2 * ((x - s) + s * (1 - s) + x * (1 - x)) +
      (1 / 12 : ℝ) * (s ^ 2 + (1 - x) ^ 2 - 1 / 2) ^ 2 := by positivity
  linarith

/-- Sharp pointwise upper bound `G(x, s) ≤ 1 / 48` on `[0, 1] × [0, 1]`, attained at
`(1 / 2, 1 / 2)`. -/
theorem navierGreen_le {x s : ℝ} (hx : x ∈ Icc 0 1) (hs : s ∈ Icc 0 1) :
    navierGreen x s ≤ 1 / 48 := by
  rcases le_total s x with hsx | hxs
  · exact navierGreen_le_of_le hx hs hsx
  · rw [navierGreen_comm]
    exact navierGreen_le_of_le hs hx hxs

/-- Uniform pointwise absolute bound `|G(x, s)| ≤ 1 / 48` on `[0, 1] × [0, 1]`. -/
theorem abs_navierGreen_le {x s : ℝ} (hx : x ∈ Icc 0 1) (hs : s ∈ Icc 0 1) :
    |navierGreen x s| ≤ 1 / 48 := by
  rw [abs_of_nonneg (navierGreen_nonneg hx hs)]
  exact navierGreen_le hx hs

/-! ### Part 2: Exact Green integral and maximum norm `M₀ = 5 / 384` -/

/-- Exact integral of `navierGreen x` over `[0, 1]` for `x ∈ [0, 1]`:
`∫ s in 0..1, G(x, s) = (x ^ 4 - 2 * x ^ 3 + x) / 24`. -/
theorem integral_navierGreen {x : ℝ} (hx : x ∈ Icc 0 1) :
    (∫ s in (0 : ℝ)..1, navierGreen x s) = (x ^ 4 - 2 * x ^ 3 + x) / 24 := by
  have hcont : ContinuousOn (navierGreen x) (Icc 0 1) :=
    (continuous_navierGreen_right x).continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_Icc hcont ⟨le_rfl, zero_le_one⟩ hx)
    (intervalIntegrable_Icc hcont hx ⟨zero_le_one, le_rfl⟩)]
  have hleft : (∫ s in (0 : ℝ)..x, navierGreen x s) =
      ∫ s in (0 : ℝ)..x,
        (0 + ((1 / 6 : ℝ) * (x - 1) * (x ^ 2 - 2 * x)) * s + 0 * s ^ 2 +
          ((1 / 6 : ℝ) * (x - 1)) * s ^ 3) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hx.1] at hs
      rw [navierGreen_of_le hs.2]; ring
  have hright : (∫ s in x..1, navierGreen x s) =
      ∫ s in x..1,
        (-(1 / 6 : ℝ) * x ^ 3 + ((1 / 6 : ℝ) * x * (2 + x ^ 2)) * s +
          (-(1 / 2 : ℝ) * x) * s ^ 2 + ((1 / 6 : ℝ) * x) * s ^ 3) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hx.2] at hs
      rw [navierGreen_of_ge hs.1]; ring
  rw [hleft, hright, integral_cubic_poly, integral_cubic_poly]
  ring

/-- Exact integral of `|navierGreen x s|` over `[0, 1]` for `x ∈ [0, 1]`. -/
theorem integral_abs_navierGreen {x : ℝ} (hx : x ∈ Icc 0 1) :
    (∫ s in (0 : ℝ)..1, |navierGreen x s|) = (x ^ 4 - 2 * x ^ 3 + x) / 24 := by
  have hcongr : (∫ s in (0 : ℝ)..1, |navierGreen x s|) = ∫ s in (0 : ℝ)..1, navierGreen x s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs
      exact abs_of_nonneg (navierGreen_nonneg hx hs)
  rw [hcongr, integral_navierGreen hx]

/-- Maximum `L¹`-kernel norm `M₀ = sup_{x ∈ [0, 1]} ∫ s in 0..1, |G(x, s)|`. -/
def navierGreenMaxNorm : ℝ :=
  sSup ((fun x ↦ ∫ s in (0 : ℝ)..1, |navierGreen x s|) '' Icc 0 1)

theorem navierGreenMaxNorm_def :
    navierGreenMaxNorm = sSup ((fun x ↦ ∫ s in (0 : ℝ)..1, |navierGreen x s|) '' Icc 0 1) := by
  rfl

private lemma poly_navierGreen_le {x : ℝ} (hx : x ∈ Icc 0 1) :
    (x ^ 4 - 2 * x ^ 3 + x) / 24 ≤ 5 / 384 := by
  have hdiff : (5 / 384 : ℝ) - (x ^ 4 - 2 * x ^ 3 + x) / 24 =
      (2 * x - 1) ^ 2 * (5 + 4 * x * (1 - x)) / 384 := by ring
  have hx0 : 0 ≤ x := hx.1
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hnn : 0 ≤ (2 * x - 1) ^ 2 * (5 + 4 * x * (1 - x)) / 384 := by positivity
  linarith

/-- Exact evaluation `M₀ = 5 / 384` of `navierGreenMaxNorm`, attained at `x = 1 / 2`. -/
@[simp, grind =] theorem navierGreenMaxNorm_eq : navierGreenMaxNorm = 5 / 384 := by
  rw [navierGreenMaxNorm_def]
  refine IsGreatest.csSup_eq ⟨⟨1 / 2, by norm_num, ?_⟩, ?_⟩
  · dsimp only
    rw [integral_abs_navierGreen (by norm_num)]; norm_num
  · rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [integral_abs_navierGreen hx]
    exact poly_navierGreen_le hx

/-- Strict positivity `0 < navierGreenMaxNorm`. -/
theorem navierGreenMaxNorm_pos : 0 < navierGreenMaxNorm := by
  rw [navierGreenMaxNorm_eq]; norm_num

/-- Pointwise `L¹`-kernel bound `∫ s in 0..1, |G(x, s)| ≤ navierGreenMaxNorm` for `x ∈ [0, 1]`. -/
theorem integral_abs_navierGreen_le_maxNorm {x : ℝ} (hx : x ∈ Icc 0 1) :
    (∫ s in (0 : ℝ)..1, |navierGreen x s|) ≤ navierGreenMaxNorm := by
  rw [integral_abs_navierGreen hx, navierGreenMaxNorm_eq]
  exact poly_navierGreen_le hx

/-! ### Part 3: `C²` regularity and concavity of `s ↦ G(x, s)` -/

/-- First partial derivative `∂G/∂s(x, s)` of `navierGreen` with respect to `s`. -/
def navierGreenDerivS (x s : ℝ) : ℝ :=
  if s ≤ x then (1 / 6 : ℝ) * (x - 1) * (x ^ 2 - 2 * x + 3 * s ^ 2)
  else (1 / 6 : ℝ) * x * (3 * s ^ 2 - 6 * s + 2 + x ^ 2)

theorem navierGreenDerivS_def (x s : ℝ) :
    navierGreenDerivS x s =
      if s ≤ x then (1 / 6 : ℝ) * (x - 1) * (x ^ 2 - 2 * x + 3 * s ^ 2)
      else (1 / 6 : ℝ) * x * (3 * s ^ 2 - 6 * s + 2 + x ^ 2) := by rfl

/-- Formula for `navierGreenDerivS x s` when `s ≤ x`. -/
theorem navierGreenDerivS_of_le {x s : ℝ} (h : s ≤ x) :
    navierGreenDerivS x s = (1 / 6 : ℝ) * (x - 1) * (x ^ 2 - 2 * x + 3 * s ^ 2) := by
  rw [navierGreenDerivS_def, ite_eq_left h]

/-- Formula for `navierGreenDerivS x s` when `x ≤ s`. -/
theorem navierGreenDerivS_of_ge {x s : ℝ} (h : x ≤ s) :
    navierGreenDerivS x s = (1 / 6 : ℝ) * x * (3 * s ^ 2 - 6 * s + 2 + x ^ 2) := by
  rw [navierGreenDerivS_def]
  rcases eq_or_lt_of_le h with rfl | hlt
  · rw [ite_eq_left le_rfl]; ring
  · exact ite_eq_right hlt.not_ge

/-- Second partial derivative `∂²G/∂s²(x, s)` of `navierGreen` with respect to `s` (the negative of
the second-order Dirichlet Green's function). -/
def navierGreenDeriv2S (x s : ℝ) : ℝ :=
  if s ≤ x then s * (x - 1) else x * (s - 1)

theorem navierGreenDeriv2S_def (x s : ℝ) :
    navierGreenDeriv2S x s = if s ≤ x then s * (x - 1) else x * (s - 1) := by rfl

/-- Formula for `navierGreenDeriv2S x s` when `s ≤ x`. -/
theorem navierGreenDeriv2S_of_le {x s : ℝ} (h : s ≤ x) :
    navierGreenDeriv2S x s = s * (x - 1) := by
  rw [navierGreenDeriv2S_def, ite_eq_left h]

/-- Formula for `navierGreenDeriv2S x s` when `x ≤ s`. -/
theorem navierGreenDeriv2S_of_ge {x s : ℝ} (h : x ≤ s) :
    navierGreenDeriv2S x s = x * (s - 1) := by
  rw [navierGreenDeriv2S_def]
  rcases eq_or_lt_of_le h with rfl | hlt
  · rw [ite_eq_left le_rfl]
  · exact ite_eq_right hlt.not_ge

/-- Symmetry `∂²G/∂s²(x, s) = ∂²G/∂s²(s, x)`. -/
theorem navierGreenDeriv2S_comm (x s : ℝ) :
    navierGreenDeriv2S x s = navierGreenDeriv2S s x := by
  rcases le_total s x with h | h
  · rw [navierGreenDeriv2S_of_le h, navierGreenDeriv2S_of_ge h]
  · rw [navierGreenDeriv2S_of_ge h, navierGreenDeriv2S_of_le h]

/-- Everywhere differentiability of `s ↦ navierGreen x s` with derivative `navierGreenDerivS x s`.
-/
theorem hasDerivAt_navierGreen_right (x s : ℝ) :
    HasDerivAt (navierGreen x) (navierGreenDerivS x s) s := by
  rw [show navierGreen x = fun t ↦
      if t ≤ x then (1 / 6 : ℝ) * t * (x - 1) * (x ^ 2 - 2 * x + t ^ 2)
      else (1 / 6 : ℝ) * x * (t - 1) * (t ^ 2 - 2 * t + x ^ 2) from
    funext (navierGreen_def x), navierGreenDerivS_def]
  refine hasDerivAt_if_le
    (f := fun t ↦ (1 / 6 : ℝ) * t * (x - 1) * (x ^ 2 - 2 * x + t ^ 2))
    (g := fun t ↦ (1 / 6 : ℝ) * x * (t - 1) * (t ^ 2 - 2 * t + x ^ 2))
    (f' := fun t ↦ (1 / 6 : ℝ) * (x - 1) * (x ^ 2 - 2 * x + 3 * t ^ 2))
    (g' := fun t ↦ (1 / 6 : ℝ) * x * (3 * t ^ 2 - 6 * t + 2 + x ^ 2))
    x s (by ring) (by ring) (fun t ↦ ?_) (fun t ↦ ?_)
  · exact hasDerivAt_poly_congr 0 ((1 / 6 : ℝ) * (x - 1) * (x ^ 2 - 2 * x)) 0
      ((1 / 6 : ℝ) * (x - 1)) 0 t (fun _ ↦ by ring) (by ring)
  · exact hasDerivAt_poly_congr (-(1 / 6 : ℝ) * x ^ 3)
      ((1 / 6 : ℝ) * x * (2 + x ^ 2)) (-(1 / 2 : ℝ) * x) ((1 / 6 : ℝ) * x) 0 t
      (fun _ ↦ by ring) (by ring)

/-- Derivative evaluation `deriv (navierGreen x) s = navierGreenDerivS x s`. -/
@[simp, grind =] theorem deriv_navierGreen_right (x s : ℝ) :
    deriv (navierGreen x) s = navierGreenDerivS x s :=
  (hasDerivAt_navierGreen_right x s).deriv

/-- Everywhere differentiability of `s ↦ navierGreenDerivS x s` with derivative
`navierGreenDeriv2S x s`. -/
theorem hasDerivAt_navierGreenDerivS_right (x s : ℝ) :
    HasDerivAt (navierGreenDerivS x) (navierGreenDeriv2S x s) s := by
  rw [show navierGreenDerivS x = fun t ↦
      if t ≤ x then (1 / 6 : ℝ) * (x - 1) * (x ^ 2 - 2 * x + 3 * t ^ 2)
      else (1 / 6 : ℝ) * x * (3 * t ^ 2 - 6 * t + 2 + x ^ 2) from
    funext (navierGreenDerivS_def x), navierGreenDeriv2S_def]
  refine hasDerivAt_if_le
    (f := fun t ↦ (1 / 6 : ℝ) * (x - 1) * (x ^ 2 - 2 * x + 3 * t ^ 2))
    (g := fun t ↦ (1 / 6 : ℝ) * x * (3 * t ^ 2 - 6 * t + 2 + x ^ 2))
    (f' := fun t ↦ t * (x - 1))
    (g' := fun t ↦ x * (t - 1))
    x s (by ring) (by ring) (fun t ↦ ?_) (fun t ↦ ?_)
  · exact hasDerivAt_poly_congr ((1 / 6 : ℝ) * (x - 1) * (x ^ 2 - 2 * x)) 0
      ((1 / 2 : ℝ) * (x - 1)) 0 0 t (fun _ ↦ by ring) (by ring)
  · exact hasDerivAt_poly_congr ((1 / 6 : ℝ) * x * (2 + x ^ 2)) (-x)
      ((1 / 2 : ℝ) * x) 0 0 t (fun _ ↦ by ring) (by ring)

/-- Derivative evaluation `deriv (navierGreenDerivS x) s = navierGreenDeriv2S x s`. -/
@[simp, grind =] theorem deriv_navierGreenDerivS_right (x s : ℝ) :
    deriv (navierGreenDerivS x) s = navierGreenDeriv2S x s :=
  (hasDerivAt_navierGreenDerivS_right x s).deriv

/-- Continuity of `s ↦ navierGreenDerivS x s` on `ℝ`. -/
theorem continuous_navierGreenDerivS_right (x : ℝ) : Continuous (navierGreenDerivS x) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_navierGreenDerivS_right x s).continuousAt

/-- Continuity of `s ↦ navierGreenDeriv2S x s` on `ℝ`. -/
theorem continuous_navierGreenDeriv2S_right (x : ℝ) : Continuous (navierGreenDeriv2S x) := by
  rw [show navierGreenDeriv2S x = fun s ↦ if s ≤ x then s * (x - 1) else x * (s - 1) from
    funext (navierGreenDeriv2S_def x)]
  refine Continuous.if_le ?_ ?_ continuous_id continuous_const fun s hs ↦ ?_
  · fun_prop
  · fun_prop
  · rw [hs]

/-- Global `C²` regularity of `s ↦ navierGreen x s` across `ℝ` (including across `s = x`). -/
theorem contDiff_two_navierGreen_right (x : ℝ) : ContDiff ℝ 2 (navierGreen x) := by
  have hc1 : ContDiff ℝ 1 (navierGreenDerivS x) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun s ↦ (hasDerivAt_navierGreenDerivS_right x s).differentiableAt, ?_⟩
    rw [show deriv (navierGreenDerivS x) = navierGreenDeriv2S x from
      funext (deriv_navierGreenDerivS_right x)]
    exact continuous_navierGreenDeriv2S_right x
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_navierGreen_right x s).differentiableAt, by simp, ?_⟩
  rw [show deriv (navierGreen x) = navierGreenDerivS x from funext (deriv_navierGreen_right x)]
  exact hc1

/-- `C²` regularity of `s ↦ navierGreen x s` on any subset `t ⊆ ℝ` (in particular `[0, 1]`). -/
theorem contDiffOn_two_navierGreen_right (x : ℝ) (t : Set ℝ) :
    ContDiffOn ℝ 2 (navierGreen x) t :=
  (contDiff_two_navierGreen_right x).contDiffOn

/-- Nonpositivity `∂²G/∂s²(x, s) ≤ 0` on `[0, 1] × [0, 1]` (concavity of `s ↦ G(x, s)`). -/
theorem navierGreenDeriv2S_nonpos {x s : ℝ} (hx : x ∈ Icc 0 1) (hs : s ∈ Icc 0 1) :
    navierGreenDeriv2S x s ≤ 0 := by
  rw [navierGreenDeriv2S_def]
  split_ifs with h
  · nlinarith [hs.1, hx.2]
  · nlinarith [hx.1, hs.2]

/-- Sharp uniform bound `|∂²G/∂s²(x, s)| ≤ 1 / 4` on `[0, 1] × [0, 1]`. -/
theorem abs_navierGreenDeriv2S_le {x s : ℝ} (hx : x ∈ Icc 0 1) (hs : s ∈ Icc 0 1) :
    |navierGreenDeriv2S x s| ≤ 1 / 4 := by
  rw [abs_of_nonpos (navierGreenDeriv2S_nonpos hx hs), navierGreenDeriv2S_def]
  split_ifs with h
  · nlinarith [hs.1, hx.2, sq_nonneg (x - 1 / 2)]
  · nlinarith [hx.1, hs.2, sq_nonneg (s - 1 / 2)]

/-- Uniform first-derivative bound `|∂G/∂s(x, s)| ≤ 1 / 3` on `[0, 1] × [0, 1]`. -/
theorem abs_navierGreenDerivS_le {x s : ℝ} (hx : x ∈ Icc 0 1) (hs : s ∈ Icc 0 1) :
    |navierGreenDerivS x s| ≤ 1 / 3 := by
  rw [navierGreenDerivS_def, abs_le]
  split_ifs with h
  · have hsq_s : s ^ 2 ≤ x ^ 2 := by nlinarith [hs.1, h]
    have hlow : -2 ≤ x ^ 2 - 2 * x + 3 * s ^ 2 := by nlinarith [sq_nonneg (x - 1), sq_nonneg s]
    have hhigh : x ^ 2 - 2 * x + 3 * s ^ 2 ≤ 2 := by
      have hx_quad : 4 * x ^ 2 - 2 * x ≤ 2 := by nlinarith [hx.1, hx.2]
      linarith
    constructor <;> nlinarith [hx.1, hx.2]
  · push Not at h
    have hsq_x : x ^ 2 ≤ s ^ 2 := by nlinarith [hx.1, h]
    have hlow : -2 ≤ 3 * s ^ 2 - 6 * s + 2 + x ^ 2 := by
      nlinarith [sq_nonneg (s - 1), sq_nonneg x]
    have hhigh : 3 * s ^ 2 - 6 * s + 2 + x ^ 2 ≤ 2 := by
      have hs_quad : 4 * s ^ 2 - 6 * s ≤ 0 := by nlinarith [hx.1, h, hs.2]
      linarith
    constructor <;> nlinarith [hx.1, hx.2]

/-! ### Part 4: Linear homogeneous Navier BVP and `C⁴` / `C⁶` regularity -/

/-- Green integral operator `(Gψ)(x) = ∫ s in 0..1, navierGreen x s * ψ s`. -/
def navierGreenOp (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, navierGreen x s * ψ s

theorem navierGreenOp_def (ψ : ℝ → ℝ) (x : ℝ) :
    navierGreenOp ψ x = ∫ s in (0 : ℝ)..1, navierGreen x s * ψ s := by rfl

@[simp, grind =] theorem navierGreenOp_zero (x : ℝ) : navierGreenOp 0 x = 0 := by
  simp [navierGreenOp_def]

@[simp, grind =] theorem navierGreenOp_zero_left (ψ : ℝ → ℝ) : navierGreenOp ψ 0 = 0 := by
  rw [navierGreenOp_def]
  have hcongr : (∫ s in (0 : ℝ)..1, navierGreen 0 s * ψ s) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs
      simp [navierGreen_zero_left hs.1]
  rw [hcongr]
  simp

@[simp, grind =] theorem navierGreenOp_one_left (ψ : ℝ → ℝ) : navierGreenOp ψ 1 = 0 := by
  rw [navierGreenOp_def]
  have hcongr : (∫ s in (0 : ℝ)..1, navierGreen 1 s * ψ s) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs
      simp [navierGreen_one_left hs.2]
  rw [hcongr]
  simp

@[simp, grind =] theorem navierGreenOp_smul (c : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    navierGreenOp (c • ψ) x = c * navierGreenOp ψ x := by
  simp only [navierGreenOp_def, Pi.smul_apply, smul_eq_mul]
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun s _ ↦ by ring

@[simp, grind =] theorem navierGreenOp_neg (ψ : ℝ → ℝ) (x : ℝ) :
    navierGreenOp (-ψ) x = -navierGreenOp ψ x := by
  simpa using navierGreenOp_smul (-1 : ℝ) ψ x

/-- Congruence of `navierGreenOp` under equality on `[0, 1]`. -/
theorem navierGreenOp_congr_eqOn {ψ₁ ψ₂ : ℝ → ℝ} (h : EqOn ψ₁ ψ₂ (Icc 0 1)) (x : ℝ) :
    navierGreenOp ψ₁ x = navierGreenOp ψ₂ x := by
  rw [navierGreenOp_def, navierGreenOp_def]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le zero_le_one] at hs
  rw [h hs]

private lemma intervalIntegrable_navierGreen_mul {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 1))
    (x : ℝ) : IntervalIntegrable (fun s ↦ navierGreen x s * ψ s) volume 0 1 := by
  have hg : ContinuousOn (navierGreen x) (Icc 0 1) := (continuous_navierGreen_right x).continuousOn
  exact intervalIntegrable_Icc (hg.mul hψ) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩

/-- Linearity of `navierGreenOp` under addition of functions continuous on `[0, 1]`. -/
@[simp] theorem navierGreenOp_add {ψ₁ ψ₂ : ℝ → ℝ} (h₁ : ContinuousOn ψ₁ (Icc 0 1))
    (h₂ : ContinuousOn ψ₂ (Icc 0 1)) (x : ℝ) :
    navierGreenOp (ψ₁ + ψ₂) x = navierGreenOp ψ₁ x + navierGreenOp ψ₂ x := by
  simp only [navierGreenOp_def, Pi.add_apply, mul_add]
  exact intervalIntegral.integral_add (intervalIntegrable_navierGreen_mul h₁ x)
    (intervalIntegrable_navierGreen_mul h₂ x)

/-- Linearity of `navierGreenOp` under subtraction of functions continuous on `[0, 1]`. -/
@[simp] theorem navierGreenOp_sub {ψ₁ ψ₂ : ℝ → ℝ} (h₁ : ContinuousOn ψ₁ (Icc 0 1))
    (h₂ : ContinuousOn ψ₂ (Icc 0 1)) (x : ℝ) :
    navierGreenOp (ψ₁ - ψ₂) x = navierGreenOp ψ₁ x - navierGreenOp ψ₂ x := by
  simp only [navierGreenOp_def, Pi.sub_apply, mul_sub]
  exact intervalIntegral.integral_sub (intervalIntegrable_navierGreen_mul h₁ x)
    (intervalIntegrable_navierGreen_mul h₂ x)

/-- Classical solution predicate for the homogeneous fourth-order Navier boundary value problem
`u⁽⁴⁾(x) = ψ(x)` on `[0, 1]` with `u(0) = u(1) = u''(0) = u''(1) = 0`. -/
def IsLinearNavierSolution (ψ u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 4 u (Icc 0 1) ∧
    u 0 = 0 ∧ u 1 = 0 ∧
    iteratedDerivWithin 2 u (Icc 0 1) 0 = 0 ∧
    iteratedDerivWithin 2 u (Icc 0 1) 1 = 0 ∧
    ∀ x ∈ Icc 0 1, iteratedDerivWithin 4 u (Icc 0 1) x = ψ x

@[simp, grind =] theorem isLinearNavierSolution_iff {ψ u : ℝ → ℝ} :
    IsLinearNavierSolution ψ u ↔
      ContDiffOn ℝ 4 u (Icc 0 1) ∧
        u 0 = 0 ∧ u 1 = 0 ∧
        iteratedDerivWithin 2 u (Icc 0 1) 0 = 0 ∧
        iteratedDerivWithin 2 u (Icc 0 1) 1 = 0 ∧
        ∀ x ∈ Icc 0 1, iteratedDerivWithin 4 u (Icc 0 1) x = ψ x := by rfl

/-- Transfer of `IsLinearNavierSolution` across functions agreeing on `[0, 1]`. -/
theorem IsLinearNavierSolution.congr_eqOn {ψ₁ ψ₂ u₁ u₂ : ℝ → ℝ}
    (hψ : EqOn ψ₁ ψ₂ (Icc 0 1)) (hu : EqOn u₁ u₂ (Icc 0 1))
    (h : IsLinearNavierSolution ψ₁ u₁) : IsLinearNavierSolution ψ₂ u₂ := by
  rcases h with ⟨hcd, hu0, hu1, hd20, hd21, hd4⟩
  have hc2 := iteratedDerivWithin_congr (n := 2) hu.symm
  have hc4 := iteratedDerivWithin_congr (n := 4) hu.symm
  refine ⟨hcd.congr hu.symm, ?_, ?_, ?_, ?_, fun x hx ↦ ?_⟩
  · rw [← hu ⟨le_rfl, zero_le_one⟩, hu0]
  · rw [← hu ⟨zero_le_one, le_rfl⟩, hu1]
  · rw [hc2 ⟨le_rfl, zero_le_one⟩, hd20]
  · rw [hc2 ⟨zero_le_one, le_rfl⟩, hd21]
  · rw [hc4 hx, hd4 x hx, hψ hx]

/-! #### Cauchy-kernel decomposition and iterated derivatives of `navierGreenOp` -/

private def navierPrim (k : ℕ) (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, s ^ k * ψ s

private def navierAux0 (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 6 : ℝ) * (navierPrim 3 ψ 1 - 3 * navierPrim 2 ψ 1 + 2 * navierPrim 1 ψ 1) * x +
    (1 / 6 : ℝ) * (navierPrim 1 ψ 1 - navierPrim 0 ψ 1) * x ^ 3 +
    (1 / 6 : ℝ) * (x ^ 3 * navierPrim 0 ψ x - 3 * x ^ 2 * navierPrim 1 ψ x +
      3 * x * navierPrim 2 ψ x - navierPrim 3 ψ x)

private def navierAux1 (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 6 : ℝ) * (navierPrim 3 ψ 1 - 3 * navierPrim 2 ψ 1 + 2 * navierPrim 1 ψ 1) +
    (1 / 2 : ℝ) * (navierPrim 1 ψ 1 - navierPrim 0 ψ 1) * x ^ 2 +
    (1 / 2 : ℝ) * (x ^ 2 * navierPrim 0 ψ x - 2 * x * navierPrim 1 ψ x + navierPrim 2 ψ x)

private def navierAux2 (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (navierPrim 1 ψ 1 - navierPrim 0 ψ 1) * x + x * navierPrim 0 ψ x - navierPrim 1 ψ x

private def navierAux3 (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (navierPrim 1 ψ 1 - navierPrim 0 ψ 1) + navierPrim 0 ψ x

private lemma hasDerivWithinAt_navierPrim_Icc (k : ℕ) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc 0 1)) {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasDerivWithinAt (navierPrim k ψ) (x ^ k * ψ x) (Icc 0 1) x :=
  intervalIntegral_hasDerivWithinAt_right_Icc ((continuousOn_pow k).mul hψ) hx

private lemma navierGreenOp_eq_navierAux0 {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    navierGreenOp ψ x = navierAux0 ψ x := by
  rw [navierGreenOp_def]
  have hg_cont : ContinuousOn (navierGreen x) (Icc 0 1) :=
    (continuous_navierGreen_right x).continuousOn
  have hcont : ContinuousOn (fun s ↦ navierGreen x s * ψ s) (Icc 0 1) := hg_cont.mul hψ
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_Icc hcont ⟨le_rfl, zero_le_one⟩ hx)
    (intervalIntegrable_Icc hcont hx ⟨zero_le_one, le_rfl⟩)]
  have hsplit_kernel : ∀ s ∈ uIcc (0 : ℝ) x,
      navierGreen x s * ψ s =
        (1 / 6 : ℝ) * x * (s - 1) * (s ^ 2 - 2 * s + x ^ 2) * ψ s +
          (1 / 6 : ℝ) * (x - s) ^ 3 * ψ s := fun s hs ↦ by
    rw [uIcc_of_le hx.1] at hs
    rw [navierGreen_of_le hs.2]
    ring
  have hupper_kernel : ∀ s ∈ uIcc x 1,
      navierGreen x s * ψ s =
        (1 / 6 : ℝ) * x * (s - 1) * (s ^ 2 - 2 * s + x ^ 2) * ψ s := fun s hs ↦ by
    rw [uIcc_of_le hx.2] at hs
    rw [navierGreen_of_ge hs.1]
  let gUpper : ℝ → ℝ := fun s ↦ (1 / 6 : ℝ) * x * (s - 1) * (s ^ 2 - 2 * s + x ^ 2) * ψ s
  let gCauchy : ℝ → ℝ := fun s ↦ (1 / 6 : ℝ) * (x - s) ^ 3 * ψ s
  have hgUpper_cont : ContinuousOn gUpper (Icc 0 1) :=
    (by fun_prop : Continuous fun s ↦
      (1 / 6 : ℝ) * x * (s - 1) * (s ^ 2 - 2 * s + x ^ 2)).continuousOn.mul hψ
  have hgCauchy_cont : ContinuousOn gCauchy (Icc 0 1) :=
    (by fun_prop : Continuous fun s ↦ (1 / 6 : ℝ) * (x - s) ^ 3).continuousOn.mul hψ
  rw [intervalIntegral.integral_congr hsplit_kernel,
    intervalIntegral.integral_congr hupper_kernel,
    intervalIntegral.integral_add
      (intervalIntegrable_Icc hgUpper_cont ⟨le_rfl, zero_le_one⟩ hx)
      (intervalIntegrable_Icc hgCauchy_cont ⟨le_rfl, zero_le_one⟩ hx),
    add_right_comm,
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_Icc hgUpper_cont ⟨le_rfl, zero_le_one⟩ hx)
      (intervalIntegrable_Icc hgUpper_cont hx ⟨zero_le_one, le_rfl⟩)]
  have hintP : ∀ k : ℕ, ∀ b ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun s ↦ s ^ k * ψ s) volume 0 b := fun k b hb ↦
    intervalIntegrable_Icc ((continuousOn_pow k).mul hψ) ⟨le_rfl, zero_le_one⟩ hb
  have h1 : (∫ s in (0 : ℝ)..1, gUpper s) =
      (1 / 6 : ℝ) * (navierPrim 3 ψ 1 - 3 * navierPrim 2 ψ 1 + 2 * navierPrim 1 ψ 1) * x +
        (1 / 6 : ℝ) * (navierPrim 1 ψ 1 - navierPrim 0 ψ 1) * x ^ 3 := by
    have hexpand : ∀ s, gUpper s =
        ((1 / 6 : ℝ) * x) * (s ^ 3 * ψ s) + (-(1 / 2 : ℝ) * x) * (s ^ 2 * ψ s) +
          ((1 / 3 : ℝ) * x + (1 / 6 : ℝ) * x ^ 3) * (s ^ 1 * ψ s) +
          (-(1 / 6 : ℝ) * x ^ 3) * (s ^ 0 * ψ s) := fun s ↦ by dsimp [gUpper]; ring
    simp_rw [hexpand]
    have hi3 := (hintP 3 1 ⟨zero_le_one, le_rfl⟩).const_mul ((1 / 6 : ℝ) * x)
    have hi2 := (hintP 2 1 ⟨zero_le_one, le_rfl⟩).const_mul (-(1 / 2 : ℝ) * x)
    have hi1 := (hintP 1 1 ⟨zero_le_one, le_rfl⟩).const_mul
      ((1 / 3 : ℝ) * x + (1 / 6 : ℝ) * x ^ 3)
    have hi0 := (hintP 0 1 ⟨zero_le_one, le_rfl⟩).const_mul (-(1 / 6 : ℝ) * x ^ 3)
    rw [intervalIntegral.integral_add ((hi3.add hi2).add hi1) hi0,
      intervalIntegral.integral_add (hi3.add hi2) hi1,
      intervalIntegral.integral_add hi3 hi2]
    simp only [intervalIntegral.integral_const_mul, navierPrim]
    ring
  have h2 : (∫ s in (0 : ℝ)..x, gCauchy s) =
      (1 / 6 : ℝ) * (x ^ 3 * navierPrim 0 ψ x - 3 * x ^ 2 * navierPrim 1 ψ x +
        3 * x * navierPrim 2 ψ x - navierPrim 3 ψ x) := by
    have hexpand : ∀ s, gCauchy s =
        ((1 / 6 : ℝ) * x ^ 3) * (s ^ 0 * ψ s) + (-(1 / 2 : ℝ) * x ^ 2) * (s ^ 1 * ψ s) +
          ((1 / 2 : ℝ) * x) * (s ^ 2 * ψ s) + (-(1 / 6 : ℝ)) * (s ^ 3 * ψ s) := fun s ↦ by
      dsimp [gCauchy]; ring
    simp_rw [hexpand]
    have hi0 := (hintP 0 x hx).const_mul ((1 / 6 : ℝ) * x ^ 3)
    have hi1 := (hintP 1 x hx).const_mul (-(1 / 2 : ℝ) * x ^ 2)
    have hi2 := (hintP 2 x hx).const_mul ((1 / 2 : ℝ) * x)
    have hi3 := (hintP 3 x hx).const_mul (-(1 / 6 : ℝ))
    rw [intervalIntegral.integral_add ((hi0.add hi1).add hi2) hi3,
      intervalIntegral.integral_add (hi0.add hi1) hi2,
      intervalIntegral.integral_add hi0 hi1]
    simp only [intervalIntegral.integral_const_mul, navierPrim]
    ring
  rw [h1, h2, navierAux0]

private lemma hasDerivWithinAt_navierAux0_Icc {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasDerivWithinAt (navierAux0 ψ) (navierAux1 ψ x) (Icc 0 1) x := by
  let A₁ := navierPrim 3 ψ 1 - 3 * navierPrim 2 ψ 1 + 2 * navierPrim 1 ψ 1
  let A₃ := navierPrim 1 ψ 1 - navierPrim 0 ψ 1
  have hlin : HasDerivWithinAt
      (fun t ↦ (1 / 6 : ℝ) * A₁ * t + (1 / 6 : ℝ) * A₃ * t ^ 3)
      ((1 / 6 : ℝ) * A₁ + (1 / 2 : ℝ) * A₃ * x ^ 2) (Icc 0 1) x :=
    (hasDerivAt_poly_congr 0 ((1 / 6 : ℝ) * A₁) 0 ((1 / 6 : ℝ) * A₃) 0 x
      (fun _ ↦ by ring) (by ring)).hasDerivWithinAt
  have hp0 := hasDerivWithinAt_navierPrim_Icc 0 hψ hx
  have hp1 := hasDerivWithinAt_navierPrim_Icc 1 hψ hx
  have hp2 := hasDerivWithinAt_navierPrim_Icc 2 hψ hx
  have hp3 := hasDerivWithinAt_navierPrim_Icc 3 hψ hx
  have hx1 : HasDerivWithinAt (fun t : ℝ ↦ t) 1 (Icc 0 1) x := hasDerivWithinAt_id x (Icc 0 1)
  have hx2 : HasDerivWithinAt (fun t : ℝ ↦ t ^ 2) (2 * x) (Icc 0 1) x := by
    simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt
  have hx3 : HasDerivWithinAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) (Icc 0 1) x := by
    simpa using (hasDerivAt_pow 3 x).hasDerivWithinAt
  have hcomb := ((((hx3.mul hp0).sub ((hx2.mul hp1).const_mul 3)).add
    ((hx1.mul hp2).const_mul 3)).sub hp3).const_mul (1 / 6 : ℝ)
  exact ((hlin.add hcomb).congr (fun t _ ↦ by dsimp [navierAux0, A₁, A₃]; ring)
    (by dsimp [navierAux0, A₁, A₃]; ring)).congr_deriv (by dsimp [navierAux1, A₁, A₃]; ring)

private lemma hasDerivWithinAt_navierAux1_Icc {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasDerivWithinAt (navierAux1 ψ) (navierAux2 ψ x) (Icc 0 1) x := by
  let A₁ := navierPrim 3 ψ 1 - 3 * navierPrim 2 ψ 1 + 2 * navierPrim 1 ψ 1
  let A₃ := navierPrim 1 ψ 1 - navierPrim 0 ψ 1
  have hlin : HasDerivWithinAt
      (fun t ↦ (1 / 6 : ℝ) * A₁ + (1 / 2 : ℝ) * A₃ * t ^ 2) (A₃ * x) (Icc 0 1) x :=
    (hasDerivAt_poly_congr ((1 / 6 : ℝ) * A₁) 0 ((1 / 2 : ℝ) * A₃) 0 0 x
      (fun _ ↦ by ring) (by ring)).hasDerivWithinAt
  have hp0 := hasDerivWithinAt_navierPrim_Icc 0 hψ hx
  have hp1 := hasDerivWithinAt_navierPrim_Icc 1 hψ hx
  have hp2 := hasDerivWithinAt_navierPrim_Icc 2 hψ hx
  have hx1 : HasDerivWithinAt (fun t : ℝ ↦ t) 1 (Icc 0 1) x := hasDerivWithinAt_id x (Icc 0 1)
  have hx2 : HasDerivWithinAt (fun t : ℝ ↦ t ^ 2) (2 * x) (Icc 0 1) x := by
    simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt
  have hcomb := (((hx2.mul hp0).sub ((hx1.mul hp1).const_mul 2)).add hp2).const_mul (1 / 2 : ℝ)
  exact ((hlin.add hcomb).congr (fun t _ ↦ by dsimp [navierAux1, A₁, A₃]; ring)
    (by dsimp [navierAux1, A₁, A₃]; ring)).congr_deriv (by dsimp [navierAux2, A₃]; ring)

private lemma hasDerivWithinAt_navierAux2_Icc {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasDerivWithinAt (navierAux2 ψ) (navierAux3 ψ x) (Icc 0 1) x := by
  let A₃ := navierPrim 1 ψ 1 - navierPrim 0 ψ 1
  have hx1 : HasDerivWithinAt (fun t : ℝ ↦ t) 1 (Icc 0 1) x := hasDerivWithinAt_id x (Icc 0 1)
  have hlin : HasDerivWithinAt (fun t ↦ A₃ * t) A₃ (Icc 0 1) x := by
    simpa using hx1.const_mul A₃
  have hp0 := hasDerivWithinAt_navierPrim_Icc 0 hψ hx
  have hp1 := hasDerivWithinAt_navierPrim_Icc 1 hψ hx
  exact (((hlin.add (hx1.mul hp0)).sub hp1).congr
    (fun _ _ ↦ by dsimp [navierAux2, A₃]) (by dsimp [navierAux2, A₃])).congr_deriv
    (by dsimp [navierAux3, A₃]; ring)

private lemma hasDerivWithinAt_navierAux3_Icc {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasDerivWithinAt (navierAux3 ψ) (ψ x) (Icc 0 1) x := by
  have hp0 : HasDerivWithinAt (navierPrim 0 ψ) (ψ x) (Icc 0 1) x := by
    simpa using hasDerivWithinAt_navierPrim_Icc 0 hψ hx
  exact (hp0.const_add (navierPrim 1 ψ 1 - navierPrim 0 ψ 1)).congr (fun _ _ ↦ rfl) rfl

private lemma hasDerivWithinAt_navierGreenOp_Icc {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasDerivWithinAt (navierGreenOp ψ) (navierAux1 ψ x) (Icc 0 1) x :=
  (hasDerivWithinAt_navierAux0_Icc hψ hx).congr
    (fun _ hy ↦ navierGreenOp_eq_navierAux0 hψ hy) (navierGreenOp_eq_navierAux0 hψ hx)

/-- Elliptic regularity shift: if `ψ` is `Cⁿ` on `[0, 1]`, then `navierGreenOp ψ` is `Cⁿ⁺⁴` on
`[0, 1]`. -/
theorem contDiffOn_add_four_navierGreenOp {n : ℕ} {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ n ψ (Icc 0 1)) :
    ContDiffOn ℝ (n + 4 : ℕ) (navierGreenOp ψ) (Icc 0 1) := by
  have hcont : ContinuousOn ψ (Icc 0 1) := hψ.continuousOn
  have hc3 : ContDiffOn ℝ (n + 1 : ℕ) (navierAux3 ψ) (Icc 0 1) :=
    contDiffOn_of_hasDerivWithinAt_Icc (fun _ hx ↦ hasDerivWithinAt_navierAux3_Icc hcont hx) hψ
  have hc2 : ContDiffOn ℝ (n + 2 : ℕ) (navierAux2 ψ) (Icc 0 1) :=
    contDiffOn_of_hasDerivWithinAt_Icc (fun _ hx ↦ hasDerivWithinAt_navierAux2_Icc hcont hx) hc3
  have hc1 : ContDiffOn ℝ (n + 3 : ℕ) (navierAux1 ψ) (Icc 0 1) :=
    contDiffOn_of_hasDerivWithinAt_Icc (fun _ hx ↦ hasDerivWithinAt_navierAux1_Icc hcont hx) hc2
  exact contDiffOn_of_hasDerivWithinAt_Icc
    (fun _ hx ↦ hasDerivWithinAt_navierGreenOp_Icc hcont hx) hc1

/-- `C⁴` regularity of `navierGreenOp ψ` on `[0, 1]` for `ψ` continuous on `[0, 1]`. -/
theorem contDiffOn_four_navierGreenOp {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 1)) :
    ContDiffOn ℝ 4 (navierGreenOp ψ) (Icc 0 1) :=
  contDiffOn_add_four_navierGreenOp (n := 0) (contDiffOn_zero.mpr hψ)

/-- `C⁶` regularity of `navierGreenOp ψ` on `[0, 1]` when `ψ` is `C²` on `[0, 1]`. -/
theorem contDiffOn_six_navierGreenOp {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 2 ψ (Icc 0 1)) :
    ContDiffOn ℝ 6 (navierGreenOp ψ) (Icc 0 1) :=
  contDiffOn_add_four_navierGreenOp (n := 2) hψ

/-- Continuity of `navierGreenOp ψ` on `[0, 1]` when `ψ` is continuous on `[0, 1]`. -/
theorem continuousOn_navierGreenOp {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 1)) :
    ContinuousOn (navierGreenOp ψ) (Icc 0 1) :=
  (contDiffOn_four_navierGreenOp hψ).continuousOn

/-- Existence: for any `ψ` continuous on `[0, 1]`, `navierGreenOp ψ` is a classical `C⁴([0, 1])`
solution of the homogeneous fourth-order Navier boundary value problem `u⁽⁴⁾ = ψ`. -/
theorem isLinearNavierSolution_navierGreenOp {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 1)) :
    IsLinearNavierSolution ψ (navierGreenOp ψ) := by
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hd1 : EqOn (iteratedDerivWithin 1 (navierGreenOp ψ) (Icc 0 1)) (navierAux1 ψ) (Icc 0 1) :=
    fun x hx ↦ by
      rw [iteratedDerivWithin_one]
      exact (hasDerivWithinAt_navierGreenOp_Icc hψ hx).derivWithin (hud x hx)
  have hd2 : EqOn (iteratedDerivWithin 2 (navierGreenOp ψ) (Icc 0 1)) (navierAux2 ψ) (Icc 0 1) :=
    fun x hx ↦ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ,
        derivWithin_congr hd1 (hd1 hx)]
      exact (hasDerivWithinAt_navierAux1_Icc hψ hx).derivWithin (hud x hx)
  have hd3 : EqOn (iteratedDerivWithin 3 (navierGreenOp ψ) (Icc 0 1)) (navierAux3 ψ) (Icc 0 1) :=
    fun x hx ↦ by
      rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDerivWithin_succ,
        derivWithin_congr hd2 (hd2 hx)]
      exact (hasDerivWithinAt_navierAux2_Icc hψ hx).derivWithin (hud x hx)
  have hd4 : EqOn (iteratedDerivWithin 4 (navierGreenOp ψ) (Icc 0 1)) ψ (Icc 0 1) :=
    fun x hx ↦ by
      rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDerivWithin_succ,
        derivWithin_congr hd3 (hd3 hx)]
      exact (hasDerivWithinAt_navierAux3_Icc hψ hx).derivWithin (hud x hx)
  refine ⟨contDiffOn_four_navierGreenOp hψ, navierGreenOp_zero_left ψ, navierGreenOp_one_left ψ,
    ?_, ?_, fun x hx ↦ hd4 hx⟩
  · rw [hd2 ⟨le_rfl, zero_le_one⟩]
    simp [navierAux2, navierPrim]
  · rw [hd2 ⟨zero_le_one, le_rfl⟩]
    dsimp [navierAux2]
    ring

/-- Uniqueness and Green representation: any classical solution `u` of `IsLinearNavierSolution ψ u`
for continuous `ψ` agrees on `[0, 1]` with `navierGreenOp ψ`. -/
theorem IsLinearNavierSolution.eqOn_navierGreenOp {ψ u : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc 0 1)) (hu : IsLinearNavierSolution ψ u) :
    EqOn u (navierGreenOp ψ) (Icc 0 1) := by
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hv := isLinearNavierSolution_navierGreenOp hψ
  rw [isLinearNavierSolution_iff] at hu hv
  rcases hu with ⟨hu_cd, hu0, hu1, hu20, hu21, hu4⟩
  rcases hv with ⟨hv_cd, hv0, hv1, hv20, hv21, hv4⟩
  have hu_cd2 : ContDiffOn ℝ 2 u (Icc 0 1) := hu_cd.of_le (by norm_num)
  have hv_cd2 : ContDiffOn ℝ 2 (navierGreenOp ψ) (Icc 0 1) := hv_cd.of_le (by norm_num)
  let d : ℝ → ℝ := u - navierGreenOp ψ
  have hd_cd : ContDiffOn ℝ 4 d (Icc 0 1) := hu_cd.sub hv_cd
  have hd_cd2 : ContDiffOn ℝ 2 d (Icc 0 1) := hd_cd.of_le (by norm_num)
  have hd2_eq : ∀ x ∈ Icc (0 : ℝ) 1,
      iteratedDerivWithin 2 d (Icc 0 1) x =
        iteratedDerivWithin 2 u (Icc 0 1) x -
          iteratedDerivWithin 2 (navierGreenOp ψ) (Icc 0 1) x := fun x hx ↦
    iteratedDerivWithin_sub hx hud (hu_cd2 x hx) (hv_cd2 x hx)
  have hd4_zero : ∀ x ∈ Icc (0 : ℝ) 1, iteratedDerivWithin 4 d (Icc 0 1) x = 0 := fun x hx ↦ by
    rw [iteratedDerivWithin_sub hx hud (hu_cd x hx) (hv_cd x hx), hu4 x hx, hv4 x hx, sub_self]
  let w : ℝ → ℝ := iteratedDerivWithin 2 d (Icc 0 1)
  have hw_eq : w = derivWithin (derivWithin d (Icc 0 1)) (Icc 0 1) := by
    rw [← iteratedDerivWithin_one (f := d) (s := Icc 0 1), ← iteratedDerivWithin_succ]
  have hw_cd : ContDiffOn ℝ 2 w (Icc 0 1) := by
    rw [hw_eq]
    exact (hd_cd.derivWithin hud (m := 3) (by norm_num)).derivWithin hud (by norm_num)
  have hw0 : w 0 = 0 := by
    dsimp [w]; rw [hd2_eq 0 ⟨le_rfl, zero_le_one⟩, hu20, hv20, sub_self]
  have hw1 : w 1 = 0 := by
    dsimp [w]; rw [hd2_eq 1 ⟨zero_le_one, le_rfl⟩, hu21, hv21, sub_self]
  have hw2_zero : ∀ x ∈ Icc (0 : ℝ) 1, iteratedDerivWithin 2 w (Icc 0 1) x = 0 := fun x hx ↦ by
    have h4 : iteratedDerivWithin 2 w (Icc 0 1) x = iteratedDerivWithin 4 d (Icc 0 1) x := by
      change iteratedDerivWithin (1 + 1) w (Icc 0 1) x =
        iteratedDerivWithin (2 + 1 + 1) d (Icc 0 1) x
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
        iteratedDerivWithin_succ, iteratedDerivWithin_succ]
    rw [h4, hd4_zero x hx]
  have hw_zero : ∀ x ∈ Icc (0 : ℝ) 1, iteratedDerivWithin 2 d (Icc 0 1) x = 0 :=
    eq_zero_of_contDiffOn_two_zero_Icc hw_cd hw0 hw1 hw2_zero
  have hd0 : d 0 = 0 := by simp [d, hu0, hv0]
  have hd1 : d 1 = 0 := by simp [d, hu1, hv1]
  have hd_zero := eq_zero_of_contDiffOn_two_zero_Icc hd_cd2 hd0 hd1 hw_zero
  intro x hx
  exact sub_eq_zero.mp (hd_zero x hx)

/-- Uniqueness of classical solutions to `IsLinearNavierSolution ψ` on `[0, 1]`. -/
theorem IsLinearNavierSolution.unique_eqOn {ψ u₁ u₂ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc 0 1))
    (hu₁ : IsLinearNavierSolution ψ u₁) (hu₂ : IsLinearNavierSolution ψ u₂) :
    EqOn u₁ u₂ (Icc 0 1) :=
  (hu₁.eqOn_navierGreenOp hψ).trans (hu₂.eqOn_navierGreenOp hψ).symm

/-- Supremum-norm operator bound: if `|ψ(s)| ≤ B` on `[0, 1]`, then
`|navierGreenOp ψ x| ≤ navierGreenMaxNorm * B` for all `x ∈ [0, 1]`. -/
theorem abs_navierGreenOp_le {ψ : ℝ → ℝ} {B : ℝ} (hψ : ContinuousOn ψ (Icc 0 1))
    (hB : ∀ s ∈ Icc 0 1, |ψ s| ≤ B) {x : ℝ} (hx : x ∈ Icc 0 1) :
    |navierGreenOp ψ x| ≤ navierGreenMaxNorm * B := by
  have hB_nn : 0 ≤ B := (abs_nonneg (ψ 0)).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  have hg_cont : ContinuousOn (navierGreen x) (Icc 0 1) :=
    (continuous_navierGreen_right x).continuousOn
  rw [navierGreenOp_def]
  have habs_int : |∫ s in (0 : ℝ)..1, navierGreen x s * ψ s| ≤
      ∫ s in (0 : ℝ)..1, |navierGreen x s * ψ s| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (f := fun s ↦ navierGreen x s * ψ s)
        zero_le_one
  have hmono : (∫ s in (0 : ℝ)..1, |navierGreen x s * ψ s|) ≤
      ∫ s in (0 : ℝ)..1, |navierGreen x s| * B := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun s hs ↦ ?_
    · exact intervalIntegrable_Icc (hg_cont.mul hψ).abs ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    · exact (intervalIntegrable_Icc hg_cont.abs ⟨le_rfl, zero_le_one⟩
        ⟨zero_le_one, le_rfl⟩).mul_const B
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hB s hs) (abs_nonneg _)
  rw [intervalIntegral.integral_mul_const] at hmono
  calc |∫ s in (0 : ℝ)..1, navierGreen x s * ψ s|
      ≤ (∫ s in (0 : ℝ)..1, |navierGreen x s|) * B := habs_int.trans hmono
    _ ≤ navierGreenMaxNorm * B :=
      mul_le_mul_of_nonneg_right (integral_abs_navierGreen_le_maxNorm hx) hB_nn

/-- Nonnegativity preservation: for continuous `ψ ≥ 0` on `[0, 1]`, `navierGreenOp ψ x ≥ 0` for
all `x ∈ [0, 1]`. -/
theorem navierGreenOp_nonneg {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 1))
    (hψ_nn : ∀ s ∈ Icc 0 1, 0 ≤ ψ s) {x : ℝ} (hx : x ∈ Icc 0 1) :
    0 ≤ navierGreenOp ψ x := by
  rw [navierGreenOp_def]
  have hle := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
    (intervalIntegrable_navierGreen_mul hψ x) fun s hs ↦
      mul_nonneg (navierGreen_nonneg hx hs) (hψ_nn s hs)
  simpa using hle

/-- Strict interior positivity: if `ψ` is continuous and nonnegative on `[0, 1]` and not
identically zero on `[0, 1]`, then `0 < navierGreenOp ψ x` for every `x ∈ (0, 1)`. -/
theorem navierGreenOp_pos_of_ne_zero {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 1))
    (hψ_nn : ∀ s ∈ Icc 0 1, 0 ≤ ψ s) (hne : ∃ s ∈ Icc 0 1, ψ s ≠ 0)
    {x : ℝ} (hx : x ∈ Ioo 0 1) :
    0 < navierGreenOp ψ x := by
  obtain ⟨s₀, hs₀, hs₀_ne⟩ := hne
  have hs₀_pos : 0 < ψ s₀ := lt_of_le_of_ne (hψ_nn s₀ hs₀) hs₀_ne.symm
  have hnhds : {y : ℝ | ψ s₀ / 2 < ψ y} ∈ 𝓝[Icc 0 1] s₀ :=
    (hψ s₀ hs₀).eventually (Ioi_mem_nhds (half_lt_self hs₀_pos))
  rw [Metric.mem_nhdsWithin_iff] at hnhds
  obtain ⟨δ, hδ, hball⟩ := hnhds
  let r : ℝ := min (δ / 4) (1 / 8)
  have hr_pos : 0 < r := by positivity
  have hr_le_δ : r ≤ δ / 4 := min_le_left _ _
  have hr_le_eighth : r ≤ 1 / 8 := min_le_right _ _
  obtain ⟨a, b, hab, ha0, hb1, hsub_ball⟩ :
      ∃ a b : ℝ, a < b ∧ 0 < a ∧ b < 1 ∧ ∀ s ∈ Icc a b, s ∈ Metric.ball s₀ δ ∩ Icc 0 1 := by
    by_cases hs₀_half : s₀ ≤ 1 / 2
    · refine ⟨s₀ + r, s₀ + 2 * r, by linarith, by linarith [hs₀.1], by linarith, fun s hs ↦ ?_⟩
      refine ⟨Metric.mem_ball.mpr ?_, ⟨by linarith [hs₀.1, hs.1], by linarith [hs.2]⟩⟩
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
      linarith [hs.2]
    · refine ⟨s₀ - 2 * r, s₀ - r, by linarith, by linarith, by linarith [hs₀.2], fun s hs ↦ ?_⟩
      refine ⟨Metric.mem_ball.mpr ?_, ⟨by linarith [hs.1], by linarith [hs₀.2, hs.2]⟩⟩
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]
      linarith [hs.1]
  have hx_Icc : x ∈ Icc 0 1 := Ioo_subset_Icc_self hx
  let g : ℝ → ℝ := fun s ↦ navierGreen x s * ψ s
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    ((continuous_navierGreen_right x).continuousOn : ContinuousOn (navierGreen x) (Icc 0 1)).mul hψ
  have ha_Icc : a ∈ Icc (0 : ℝ) 1 := ⟨ha0.le, (hab.trans hb1).le⟩
  have hb_Icc : b ∈ Icc (0 : ℝ) 1 := ⟨(ha0.trans hab).le, hb1.le⟩
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_Icc hg_cont ⟨le_rfl, zero_le_one⟩ ha_Icc)
    (intervalIntegrable_Icc hg_cont ha_Icc ⟨zero_le_one, le_rfl⟩)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_Icc hg_cont ha_Icc hb_Icc)
    (intervalIntegrable_Icc hg_cont hb_Icc ⟨zero_le_one, le_rfl⟩)
  have hnn1 : 0 ≤ ∫ s in (0 : ℝ)..a, g s :=
    intervalIntegral.integral_nonneg ha0.le fun s hs ↦
      mul_nonneg (navierGreen_nonneg hx_Icc ⟨hs.1, hs.2.trans ha_Icc.2⟩)
        (hψ_nn s ⟨hs.1, hs.2.trans ha_Icc.2⟩)
  have hnn3 : 0 ≤ ∫ s in b..1, g s :=
    intervalIntegral.integral_nonneg hb1.le fun s hs ↦
      mul_nonneg (navierGreen_nonneg hx_Icc ⟨hb_Icc.1.trans hs.1, hs.2⟩)
        (hψ_nn s ⟨hb_Icc.1.trans hs.1, hs.2⟩)
  have hpos2 : 0 < ∫ s in a..b, g s := by
    refine intervalIntegral_pos_of_continuousOn_pos hab
      (hg_cont.mono (Icc_subset_Icc ha_Icc.1 hb_Icc.2)) fun s hs ↦ ?_
    have hs_Ioo : s ∈ Ioo 0 1 := ⟨lt_of_lt_of_le ha0 hs.1, lt_of_le_of_lt hs.2 hb1⟩
    have hψ_gt : ψ s₀ / 2 < ψ s := hball (hsub_ball s hs)
    exact mul_pos (navierGreen_pos hx hs_Ioo) (lt_trans (half_pos hs₀_pos) hψ_gt)
  rw [navierGreenOp_def]
  linarith

/-! ### Part 5: Non-homogeneous linear Navier BVP -/

/-- Cubic boundary-lifting polynomial `p(x)` satisfying `p⁽⁴⁾(x) = 0` and the non-homogeneous
Navier boundary conditions `p(0) = c₁`, `p(1) = c₂`, `p''(0) = c₃`, `p''(1) = c₄`. -/
def navierBoundaryPoly (c₁ c₂ c₃ c₄ x : ℝ) : ℝ :=
  c₁ + (-c₁ + c₂ - (1 / 3 : ℝ) * c₃ - (1 / 6 : ℝ) * c₄) * x +
    ((1 / 2 : ℝ) * c₃) * x ^ 2 + ((1 / 6 : ℝ) * c₄ - (1 / 6 : ℝ) * c₃) * x ^ 3

theorem navierBoundaryPoly_def (c₁ c₂ c₃ c₄ x : ℝ) :
    navierBoundaryPoly c₁ c₂ c₃ c₄ x =
      c₁ + (-c₁ + c₂ - (1 / 3 : ℝ) * c₃ - (1 / 6 : ℝ) * c₄) * x +
        ((1 / 2 : ℝ) * c₃) * x ^ 2 + ((1 / 6 : ℝ) * c₄ - (1 / 6 : ℝ) * c₃) * x ^ 3 := by rfl

@[simp, grind =] theorem navierBoundaryPoly_zero (c₁ c₂ c₃ c₄ : ℝ) :
    navierBoundaryPoly c₁ c₂ c₃ c₄ 0 = c₁ := by
  rw [navierBoundaryPoly_def]; ring

@[simp, grind =] theorem navierBoundaryPoly_one (c₁ c₂ c₃ c₄ : ℝ) :
    navierBoundaryPoly c₁ c₂ c₃ c₄ 1 = c₂ := by
  rw [navierBoundaryPoly_def]; ring

@[simp, grind =] theorem navierBoundaryPoly_zero_params (x : ℝ) :
    navierBoundaryPoly 0 0 0 0 x = 0 := by
  rw [navierBoundaryPoly_def]; ring

/-- Smoothness (`C^∞`) of `navierBoundaryPoly c₁ c₂ c₃ c₄` across `ℝ`. -/
theorem contDiff_navierBoundaryPoly (c₁ c₂ c₃ c₄ : ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (navierBoundaryPoly c₁ c₂ c₃ c₄) := by
  rw [show navierBoundaryPoly c₁ c₂ c₃ c₄ = fun x ↦
      c₁ + (-c₁ + c₂ - (1 / 3 : ℝ) * c₃ - (1 / 6 : ℝ) * c₄) * x +
        ((1 / 2 : ℝ) * c₃) * x ^ 2 + ((1 / 6 : ℝ) * c₄ - (1 / 6 : ℝ) * c₃) * x ^ 3 from
    funext (navierBoundaryPoly_def c₁ c₂ c₃ c₄)]
  fun_prop

private lemma iteratedDeriv_two_navierBoundaryPoly (c₁ c₂ c₃ c₄ x : ℝ) :
    iteratedDeriv 2 (navierBoundaryPoly c₁ c₂ c₃ c₄) x = c₃ + (c₄ - c₃) * x := by
  let a₁ := -c₁ + c₂ - (1 / 3 : ℝ) * c₃ - (1 / 6 : ℝ) * c₄
  have hd1 : deriv (navierBoundaryPoly c₁ c₂ c₃ c₄) =
      fun t ↦ a₁ + c₃ * t + ((1 / 2 : ℝ) * (c₄ - c₃)) * t ^ 2 := by
    ext t
    exact (hasDerivAt_poly_congr c₁ a₁ ((1 / 2 : ℝ) * c₃) ((1 / 6 : ℝ) * c₄ - (1 / 6 : ℝ) * c₃)
      0 t (fun u ↦ by rw [navierBoundaryPoly_def]; dsimp [a₁]; ring) (by ring)).deriv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1]
  exact (hasDerivAt_poly_congr a₁ c₃ ((1 / 2 : ℝ) * (c₄ - c₃)) 0 0 x
    (fun _ ↦ by ring) (by ring)).deriv

private lemma iteratedDeriv_four_navierBoundaryPoly (c₁ c₂ c₃ c₄ x : ℝ) :
    iteratedDeriv 4 (navierBoundaryPoly c₁ c₂ c₃ c₄) x = 0 := by
  have hd2 : iteratedDeriv 2 (navierBoundaryPoly c₁ c₂ c₃ c₄) = fun t ↦ c₃ + (c₄ - c₃) * t :=
    funext (iteratedDeriv_two_navierBoundaryPoly c₁ c₂ c₃ c₄)
  have hd3 : iteratedDeriv 3 (navierBoundaryPoly c₁ c₂ c₃ c₄) = fun _ ↦ c₄ - c₃ := by
    ext t
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hd2]
    exact (hasDerivAt_poly_congr c₃ (c₄ - c₃) 0 0 0 t (fun _ ↦ by ring) (by ring)).deriv
  rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, hd3, deriv_const]

/-- Left second-derivative boundary condition for `navierBoundaryPoly` on `[0, 1]`. -/
@[simp, grind =] theorem iteratedDerivWithin_two_navierBoundaryPoly_zero (c₁ c₂ c₃ c₄ : ℝ) :
    iteratedDerivWithin 2 (navierBoundaryPoly c₁ c₂ c₃ c₄) (Icc 0 1) 0 = c₃ := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    (contDiff_navierBoundaryPoly c₁ c₂ c₃ c₄ (n := 2)).contDiffAt ⟨le_rfl, zero_le_one⟩,
    iteratedDeriv_two_navierBoundaryPoly]
  ring

/-- Right second-derivative boundary condition for `navierBoundaryPoly` on `[0, 1]`. -/
@[simp, grind =] theorem iteratedDerivWithin_two_navierBoundaryPoly_one (c₁ c₂ c₃ c₄ : ℝ) :
    iteratedDerivWithin 2 (navierBoundaryPoly c₁ c₂ c₃ c₄) (Icc 0 1) 1 = c₄ := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    (contDiff_navierBoundaryPoly c₁ c₂ c₃ c₄ (n := 2)).contDiffAt ⟨zero_le_one, le_rfl⟩,
    iteratedDeriv_two_navierBoundaryPoly]
  ring

/-- Vanishing fourth derivative of `navierBoundaryPoly` on `[0, 1]`. -/
@[simp, grind =] theorem iteratedDerivWithin_four_navierBoundaryPoly (c₁ c₂ c₃ c₄ : ℝ)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    iteratedDerivWithin 4 (navierBoundaryPoly c₁ c₂ c₃ c₄) (Icc 0 1) x = 0 := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    (contDiff_navierBoundaryPoly c₁ c₂ c₃ c₄ (n := 4)).contDiffAt hx,
    iteratedDeriv_four_navierBoundaryPoly]

/-- Classical solution predicate for the non-homogeneous fourth-order Navier boundary value problem
`u⁽⁴⁾(x) = ψ(x)` on `[0, 1]` with `u(0) = c₁`, `u(1) = c₂`, `u''(0) = c₃`, `u''(1) = c₄`. -/
def IsInhomLinearNavierSolution (c₁ c₂ c₃ c₄ : ℝ) (ψ u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 4 u (Icc 0 1) ∧
    u 0 = c₁ ∧ u 1 = c₂ ∧
    iteratedDerivWithin 2 u (Icc 0 1) 0 = c₃ ∧
    iteratedDerivWithin 2 u (Icc 0 1) 1 = c₄ ∧
    ∀ x ∈ Icc 0 1, iteratedDerivWithin 4 u (Icc 0 1) x = ψ x

@[simp, grind =] theorem isInhomLinearNavierSolution_iff {c₁ c₂ c₃ c₄ : ℝ} {ψ u : ℝ → ℝ} :
    IsInhomLinearNavierSolution c₁ c₂ c₃ c₄ ψ u ↔
      ContDiffOn ℝ 4 u (Icc 0 1) ∧
        u 0 = c₁ ∧ u 1 = c₂ ∧
        iteratedDerivWithin 2 u (Icc 0 1) 0 = c₃ ∧
        iteratedDerivWithin 2 u (Icc 0 1) 1 = c₄ ∧
        ∀ x ∈ Icc 0 1, iteratedDerivWithin 4 u (Icc 0 1) x = ψ x := by rfl

/-- With homogeneous boundary data `(0, 0, 0, 0)`, `IsInhomLinearNavierSolution` coincides with
`IsLinearNavierSolution`. -/
theorem isInhomLinearNavierSolution_zero_iff {ψ u : ℝ → ℝ} :
    IsInhomLinearNavierSolution 0 0 0 0 ψ u ↔ IsLinearNavierSolution ψ u := by rfl

/-- Transfer of `IsInhomLinearNavierSolution` across functions agreeing on `[0, 1]`. -/
theorem IsInhomLinearNavierSolution.congr_eqOn {c₁ c₂ c₃ c₄ : ℝ} {ψ₁ ψ₂ u₁ u₂ : ℝ → ℝ}
    (hψ : EqOn ψ₁ ψ₂ (Icc 0 1)) (hu : EqOn u₁ u₂ (Icc 0 1))
    (h : IsInhomLinearNavierSolution c₁ c₂ c₃ c₄ ψ₁ u₁) :
    IsInhomLinearNavierSolution c₁ c₂ c₃ c₄ ψ₂ u₂ := by
  rw [isInhomLinearNavierSolution_iff] at h ⊢
  rcases h with ⟨hcd, hu0, hu1, hd20, hd21, hd4⟩
  have hc2 := iteratedDerivWithin_congr (n := 2) hu.symm
  have hc4 := iteratedDerivWithin_congr (n := 4) hu.symm
  refine ⟨hcd.congr hu.symm, ?_, ?_, ?_, ?_, fun x hx ↦ ?_⟩
  · rw [← hu ⟨le_rfl, zero_le_one⟩, hu0]
  · rw [← hu ⟨zero_le_one, le_rfl⟩, hu1]
  · rw [hc2 ⟨le_rfl, zero_le_one⟩, hd20]
  · rw [hc2 ⟨zero_le_one, le_rfl⟩, hd21]
  · rw [hc4 hx, hd4 x hx, hψ hx]

/-- Existence for the non-homogeneous Navier boundary value problem: for continuous `ψ` on `[0, 1]`,
`x ↦ navierGreenOp ψ x + navierBoundaryPoly c₁ c₂ c₃ c₄ x` solves
`IsInhomLinearNavierSolution c₁ c₂ c₃ c₄ ψ`. -/
theorem isInhomLinearNavierSolution_navierGreenOp_add_poly (c₁ c₂ c₃ c₄ : ℝ) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc 0 1)) :
    IsInhomLinearNavierSolution c₁ c₂ c₃ c₄ ψ
      (fun x ↦ navierGreenOp ψ x + navierBoundaryPoly c₁ c₂ c₃ c₄ x) := by
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hg := isLinearNavierSolution_navierGreenOp hψ
  rw [isLinearNavierSolution_iff] at hg
  rcases hg with ⟨hg_cd, hg0, hg1, hg20, hg21, hg4⟩
  have hp_cd : ContDiffOn ℝ 4 (navierBoundaryPoly c₁ c₂ c₃ c₄) (Icc 0 1) :=
    (contDiff_navierBoundaryPoly c₁ c₂ c₃ c₄).contDiffOn
  have hg_cd2 : ContDiffOn ℝ 2 (navierGreenOp ψ) (Icc 0 1) := hg_cd.of_le (by norm_num)
  have hp_cd2 : ContDiffOn ℝ 2 (navierBoundaryPoly c₁ c₂ c₃ c₄) (Icc 0 1) :=
    hp_cd.of_le (by norm_num)
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  rw [isInhomLinearNavierSolution_iff]
  refine ⟨hg_cd.add hp_cd, by simp [hg0], by simp [hg1], ?_, ?_, fun x hx ↦ ?_⟩
  · rw [iteratedDerivWithin_fun_add h0 hud (hg_cd2 0 h0) (hp_cd2 0 h0)]
    simp [hg20]
  · rw [iteratedDerivWithin_fun_add h1 hud (hg_cd2 1 h1) (hp_cd2 1 h1)]
    simp [hg21]
  · rw [iteratedDerivWithin_fun_add hx hud (hg_cd x hx) (hp_cd x hx), hg4 x hx,
      iteratedDerivWithin_four_navierBoundaryPoly c₁ c₂ c₃ c₄ hx, add_zero]

/-- Uniqueness and representation for the non-homogeneous Navier boundary value problem on
`[0, 1]`. -/
theorem IsInhomLinearNavierSolution.eqOn_navierGreenOp_add_poly {c₁ c₂ c₃ c₄ : ℝ} {ψ u : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc 0 1)) (hu : IsInhomLinearNavierSolution c₁ c₂ c₃ c₄ ψ u) :
    EqOn u (fun x ↦ navierGreenOp ψ x + navierBoundaryPoly c₁ c₂ c₃ c₄ x) (Icc 0 1) := by
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  rw [isInhomLinearNavierSolution_iff] at hu
  rcases hu with ⟨hu_cd, hu0, hu1, hu20, hu21, hu4⟩
  let p := navierBoundaryPoly c₁ c₂ c₃ c₄
  have hp_cd : ContDiffOn ℝ 4 p (Icc 0 1) := (contDiff_navierBoundaryPoly c₁ c₂ c₃ c₄).contDiffOn
  have hu_cd2 : ContDiffOn ℝ 2 u (Icc 0 1) := hu_cd.of_le (by norm_num)
  have hp_cd2 : ContDiffOn ℝ 2 p (Icc 0 1) := hp_cd.of_le (by norm_num)
  have hv_sol : IsLinearNavierSolution ψ (u - p) := by
    rw [isLinearNavierSolution_iff]
    refine ⟨hu_cd.sub hp_cd, by simp [p, hu0], by simp [p, hu1], ?_, ?_, fun x hx ↦ ?_⟩
    · rw [iteratedDerivWithin_sub h0 hud (hu_cd2 0 h0) (hp_cd2 0 h0)]
      simp [p, hu20]
    · rw [iteratedDerivWithin_sub h1 hud (hu_cd2 1 h1) (hp_cd2 1 h1)]
      simp [p, hu21]
    · rw [iteratedDerivWithin_sub hx hud (hu_cd x hx) (hp_cd x hx), hu4 x hx,
        iteratedDerivWithin_four_navierBoundaryPoly c₁ c₂ c₃ c₄ hx, sub_zero]
  have heq := hv_sol.eqOn_navierGreenOp hψ
  intro x hx
  have hsub : u x - p x = navierGreenOp ψ x := heq hx
  linarith

/-- `C⁶` regularity of `x ↦ navierGreenOp ψ x + navierBoundaryPoly c₁ c₂ c₃ c₄ x` on `[0, 1]`
when `ψ` is `C²` on `[0, 1]`. -/
theorem contDiffOn_six_navierGreenOp_add_poly (c₁ c₂ c₃ c₄ : ℝ) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ (Icc 0 1)) :
    ContDiffOn ℝ 6 (fun x ↦ navierGreenOp ψ x + navierBoundaryPoly c₁ c₂ c₃ c₄ x) (Icc 0 1) :=
  (contDiffOn_six_navierGreenOp hψ).add (contDiff_navierBoundaryPoly c₁ c₂ c₃ c₄).contDiffOn

/-! ### Part 6: Source erratum counterexample (`literalNavierGreen`) -/

/-- Literal Green kernel printed in the source preprint with middle linear coefficient `-1`
(`x ^ 2 - x + s ^ 2` and `s ^ 2 - s + x ^ 2`) instead of `-2`. -/
def literalNavierGreen (x s : ℝ) : ℝ :=
  if s ≤ x then (1 / 6 : ℝ) * s * (x - 1) * (x ^ 2 - x + s ^ 2)
  else (1 / 6 : ℝ) * x * (s - 1) * (s ^ 2 - s + x ^ 2)

theorem literalNavierGreen_def (x s : ℝ) :
    literalNavierGreen x s =
      if s ≤ x then (1 / 6 : ℝ) * s * (x - 1) * (x ^ 2 - x + s ^ 2)
      else (1 / 6 : ℝ) * x * (s - 1) * (s ^ 2 - s + x ^ 2) := by rfl

/-- Counterexample to nonnegativity of `literalNavierGreen` on `[0, 1] × [0, 1]`:
`literalNavierGreen (3 / 4) (3 / 4) = -(3 / 256)`. -/
theorem literalNavierGreen_three_quarters :
    literalNavierGreen (3 / 4) (3 / 4) = -(3 / 256) := by
  rw [literalNavierGreen_def, ite_eq_left le_rfl]
  norm_num

/-- Strict negativity `literalNavierGreen (3 / 4) (3 / 4) < 0` inside `[0, 1] × [0, 1]`. -/
theorem literalNavierGreen_three_quarters_neg :
    literalNavierGreen (3 / 4) (3 / 4) < 0 := by
  rw [literalNavierGreen_three_quarters]
  norm_num

/-- Exact integral of `literalNavierGreen x` over `[0, 1]` for `x ∈ [0, 1]`:
`(5 * x ^ 4 - 6 * x ^ 3 + x) / 72` (rather than `(x ^ 4 - 2 * x ^ 3 + x) / 24`). -/
theorem integral_literalNavierGreen {x : ℝ} (hx : x ∈ Icc 0 1) :
    (∫ s in (0 : ℝ)..1, literalNavierGreen x s) = (5 * x ^ 4 - 6 * x ^ 3 + x) / 72 := by
  have hcont : Continuous (literalNavierGreen x) := by
    rw [show literalNavierGreen x = fun s ↦
        if s ≤ x then (1 / 6 : ℝ) * s * (x - 1) * (x ^ 2 - x + s ^ 2)
        else (1 / 6 : ℝ) * x * (s - 1) * (s ^ 2 - s + x ^ 2) from
      funext (literalNavierGreen_def x)]
    refine Continuous.if_le ?_ ?_ continuous_id continuous_const fun s hs ↦ ?_
    · fun_prop
    · fun_prop
    · rw [hs]
  have hcontOn : ContinuousOn (literalNavierGreen x) (Icc 0 1) := hcont.continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_Icc hcontOn ⟨le_rfl, zero_le_one⟩ hx)
    (intervalIntegrable_Icc hcontOn hx ⟨zero_le_one, le_rfl⟩)]
  have hleft : (∫ s in (0 : ℝ)..x, literalNavierGreen x s) =
      ∫ s in (0 : ℝ)..x,
        (0 + ((1 / 6 : ℝ) * (x - 1) * (x ^ 2 - x)) * s + 0 * s ^ 2 +
          ((1 / 6 : ℝ) * (x - 1)) * s ^ 3) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hx.1] at hs
      rw [literalNavierGreen_def, ite_eq_left hs.2]; ring
  have hright : (∫ s in x..1, literalNavierGreen x s) =
      ∫ s in x..1,
        (-(1 / 6 : ℝ) * x ^ 3 + ((1 / 6 : ℝ) * x * (1 + x ^ 2)) * s +
          (-(1 / 3 : ℝ) * x) * s ^ 2 + ((1 / 6 : ℝ) * x) * s ^ 3) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hx.2] at hs
      rcases eq_or_lt_of_le hs.1 with rfl | hlt
      · rw [literalNavierGreen_def, ite_eq_left le_rfl]; ring
      · rw [literalNavierGreen_def, ite_eq_right hlt.not_ge]; ring
  rw [hleft, hright, integral_cubic_poly, integral_cubic_poly]
  ring

/-- Counterexample showing that `literalNavierGreen` does not solve the homogeneous Navier
boundary value problem for constant unit load `ψ = 1`. -/
theorem not_isLinearNavierSolution_literalNavierGreen_one :
    ¬ IsLinearNavierSolution (fun _ ↦ 1) (fun x ↦ ∫ s in (0 : ℝ)..1, literalNavierGreen x s) := by
  intro hsol
  have heq : (∫ s in (0 : ℝ)..1, literalNavierGreen (1 / 2) s) =
      navierGreenOp (fun _ ↦ 1) (1 / 2) :=
    hsol.eqOn_navierGreenOp continuousOn_const (by norm_num)
  rw [integral_literalNavierGreen (by norm_num), navierGreenOp_def] at heq
  have hg : (∫ s in (0 : ℝ)..1, navierGreen (1 / 2) s * 1) = 5 / 384 := by
    simp only [mul_one]
    rw [integral_navierGreen (by norm_num)]
    norm_num
  rw [hg] at heq
  norm_num at heq

end Papers.arxiv_2111_12826

end
