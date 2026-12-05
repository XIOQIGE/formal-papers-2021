module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Penalva, Mathieu Desroches, Antonio
   E. Teruel, Catalina Vich, "Slow passage through a Hopf-like bifurcation in piecewise linear
   systems: application to elliptic bursting", arXiv:2111.12416,
   https://arxiv.org/abs/2111.12416, DOI: https://doi.org/10.1063/5.0101778. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PiecewiseLinear.Basic
public import PaperLib.Dynamics.PiecewiseLinear.OrbitalStability

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Two-Region Piecewise-Linear Slow-Fast System, Invariant Sets, and Zone Solutions

This module formalizes Section 2 (`\label{sec.2regimes}`, Lemma 1 `\label{lema:inv.sets.2r}`)
and Appendix A (`\eqref{eq:xL}`–`\eqref{eq:xR}`) of Penalva, Desroches, Teruel, and Vich
(`arXiv:2111.12416v1`) under standard Lean axioms (the horizontal-slice distance Lemma 2,
maximal-delay Theorem 1, and Appendix B way-in/way-out analysis appear in
`Papers.arxiv_2111_12416.TwoRegionsDelay`):

1. **Two-region 3D PWL system (`\eqref{sys:2pieces}`–`\eqref{eq:x-nullcina1}`)**: the continuous
   two-zone nullcline `twoRegionMap` ($f(x) = -mx$ for $x \le 0$, $f(x) = kx$ for $x \ge 0$,
   $0 < k, m < 2$), 3D vector field `twoRegionVec`, global Lipschitz bound, global flow
   `twoRegionFlow`, critical manifold $\mathcal{S}_0$ (`\eqref{eq:crtmfold2pieces}`),
   fast-subsystem ($\varepsilon = 0$) equilibrium stability switch ($z < 0$ stable focus vs
   $z > 0$ unstable focus), focus eigenvalues $-\frac{m}{2} \pm i\xi_m$, $\frac{k}{2} \pm i\xi_k$,
   and the supercritical ($k < m$) / subcritical ($m < k$) Hopf-like limit-cycle families with
   linear amplitude scaling and orbital stability/instability.
2. **Invariant slow manifolds and Hopf-like cone (`\label{lema:inv.sets.2r}`, Lemma 1)**:
   canonical attracting slow manifold $\mathcal{S}_\varepsilon^a = \{(x, -mx - \varepsilon,
   x + m\varepsilon) \mid x \le 0\}$ and repelling slow manifold $\mathcal{S}_\varepsilon^r =
   \{(x, kx - \varepsilon, x - k\varepsilon) \mid x \ge 0\}$ (`\eqref{eq:S.eps}`), zone-wise flow
   invariance via `Dynamics.flowOfLipschitz_eq_affineDriftCurve`, switching-plane separation
   $(m + k)\varepsilon > 0$ between $\mathbf{p}^a$ and $\mathbf{p}^r$, construction of the
   fast-subsystem Hopf-like cones `twoRegionHopfConePos` ($z > 0$, $k < m$) and
   `twoRegionHopfConeNeg` ($z < 0$, $m < k$) without unconstrained external witnesses together with
   their flow invariance, constant-period linear foliation, vertex at $0$, and 3D orbital
   stability (`k < m`) vs instability (`m < k`), plus the $\{z = 0\}$ center-focus stability
   vs repulsion dichotomy.
3. **Appendix A explicit zone solutions (`\eqref{eq:xL}`–`\eqref{eq:xR}`)**: `twoRegionSolL` and
   `twoRegionSolR`, exact `HasDerivAt` ODE verification, and zone-wise agreement with
   `twoRegionFlow`.

## Main declarations

* `Papers.arxiv_2111_12416.twoRegionMap`, `Papers.arxiv_2111_12416.twoRegionVec`,
  `Papers.arxiv_2111_12416.lipschitzWith_twoRegionVec`,
  `Papers.arxiv_2111_12416.twoRegionFlow`, `Papers.arxiv_2111_12416.twoRegionCritManifold`,
  `Papers.arxiv_2111_12416.twoRegionFast_eq_stability_switch`,
  `Papers.arxiv_2111_12416.twoRegionFast_supercritical_hopf_like`,
  `Papers.arxiv_2111_12416.twoRegionFast_subcritical_hopf_like`,
  `Papers.arxiv_2111_12416.twoRegionFocusEigL_charPoly`,
  `Papers.arxiv_2111_12416.twoRegionFocusEigR_charPoly`.
* `Papers.arxiv_2111_12416.twoRegionSlowAttracting`,
  `Papers.arxiv_2111_12416.twoRegionSlowRepelling`,
  `Papers.arxiv_2111_12416.twoRegionFlow_eq_affineDriftCurve_left`,
  `Papers.arxiv_2111_12416.twoRegionFlow_eq_affineDriftCurve_right`,
  `Papers.arxiv_2111_12416.twoRegionPointA`, `Papers.arxiv_2111_12416.twoRegionPointR`,
  `Papers.arxiv_2111_12416.twoRegionHopfConePos`,
  `Papers.arxiv_2111_12416.twoRegionHopfConeNeg`,
  `Papers.arxiv_2111_12416.twoRegionHopfConePos_invariant_and_foliated`,
  `Papers.arxiv_2111_12416.twoRegionHopfConeNeg_invariant_and_foliated`,
  `Papers.arxiv_2111_12416.twoRegionFastZeroSlice_no_periodic`.
* `Papers.arxiv_2111_12416.twoRegionSolL`, `Papers.arxiv_2111_12416.twoRegionSolR`,
  `Papers.arxiv_2111_12416.hasDerivAt_twoRegionSolL`,
  `Papers.arxiv_2111_12416.hasDerivAt_twoRegionSolR`,
  `Papers.arxiv_2111_12416.twoRegionFlow_eq_twoRegionSolL_of_mem`,
  `Papers.arxiv_2111_12416.twoRegionFlow_eq_twoRegionSolR_of_mem`.

## Source correspondence

Corresponds to Section 2 (`\label{sec.2regimes}`, lines 98–242) and Appendix A
(`\eqref{eq:xL}`–`\eqref{eq:xR}`, lines 925–962) of `PDTV.tex`:

* `\eqref{sys:2pieces}`–`\eqref{eq:x-nullcina1}`: `twoRegionMap`, `twoRegionVec`,
  `lipschitzWith_twoRegionVec`, `twoRegionFlow`.
* `\eqref{eq:crtmfold2pieces}`, `\eqref{eq:odeInit}`: `twoRegionCritManifold`,
  `twoRegionCritAttracting`, `twoRegionCritRepelling`, `twoRegionFastEq`,
  `twoRegionFast_eq_stability_switch`, `twoRegionFast_supercritical_hopf_like`,
  `twoRegionFast_subcritical_hopf_like`, `twoRegionFocusEigL_charPoly`,
  `twoRegionFocusEigR_charPoly`.
* `\label{lema:inv.sets.2r}`, `\eqref{eq:S.eps}`: `twoRegionSlowAttracting`,
  `twoRegionSlowRepelling`, `twoRegionFlow_eq_affineDriftCurve_left`,
  `twoRegionFlow_eq_affineDriftCurve_right`, `twoRegionPointA`, `twoRegionPointR`,
  `twoRegionHopfConePos`, `twoRegionHopfConeNeg`,
  `twoRegionHopfConePos_invariant_and_foliated`,
  `twoRegionHopfConeNeg_invariant_and_foliated`, `twoRegionFastZeroSlice_no_periodic`.
* `\eqref{eq:xL}`–`\eqref{eq:xR}`: `twoRegionSolL`, `twoRegionSolR`, `hasDerivAt_twoRegionSolL`,
  `hasDerivAt_twoRegionSolR`, `twoRegionFlow_eq_twoRegionSolL_of_mem`,
  `twoRegionFlow_eq_twoRegionSolR_of_mem`.

## Formalization Notes

None in this module; see `Papers.arxiv_2111_12416.TwoRegionsDelay` for the Section 2 / Lemma 2 /
Theorem 1 trigonometric modulation erratum (`PDTV.tex`, lines 244, 274, and 328).
-/

public section

open Filter Function Set
open scoped NNReal Topology

namespace Papers.arxiv_2111_12416

/-! ### Private Euclidean, calculus, and trigonometric helpers -/

private theorem euclideanThree_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i; exacts [h0, h1, h2]

private theorem norm_sq_euclideanThree (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

private theorem toLp_three_eq_smul_add (a b c : ℝ) :
    (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)) =
      a • PiLp.single 2 (0 : Fin 3) (1 : ℝ) +
        b • PiLp.single 2 (1 : Fin 3) (1 : ℝ) +
        c • PiLp.single 2 (2 : Fin 3) (1 : ℝ) := by
  apply euclideanThree_ext <;> simp

private theorem hasDerivAt_toLp_three {f g h : ℝ → ℝ} {f' g' h' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 ![f s, g s, h s] : EuclideanSpace ℝ (Fin 3)))
      (WithLp.toLp 2 ![f', g', h']) t := by
  simp_rw [toLp_three_eq_smul_add]
  exact ((hf.smul_const _).add (hg.smul_const _)).add (hh.smul_const _)

private theorem four_sub_sq_pos {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) : 0 < 4 - s ^ 2 := by
  nlinarith

private theorem abs_lt_two_of_pos_lt_two {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) : |s| < 2 :=
  abs_lt.2 ⟨by linarith, hs2⟩

private theorem focusFreq_sq {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    Dynamics.focusFreq s ^ 2 = (4 - s ^ 2) / 4 := by
  rw [Dynamics.focusFreq_def, div_pow, Real.sq_sqrt (four_sub_sq_pos hs0 hs2).le]; ring

private theorem hasDerivAt_exp_osc (α ξ A B t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (α * s) * (A * Real.cos (ξ * s) + B * Real.sin (ξ * s)))
      (Real.exp (α * t) *
        ((α * A + ξ * B) * Real.cos (ξ * t) + (α * B - ξ * A) * Real.sin (ξ * t))) t := by
  have hlinα : HasDerivAt (fun s ↦ α * s) α t := by simpa using (hasDerivAt_id t).const_mul α
  have hlinξ : HasDerivAt (fun s ↦ ξ * s) ξ t := by simpa using (hasDerivAt_id t).const_mul ξ
  refine (hlinα.exp.mul ((hlinξ.cos.const_mul A).add (hlinξ.sin.const_mul B))).congr_deriv ?_
  dsimp; ring

/-! ### 1. Two-region 3D PWL system, global flow, critical manifold, and focus eigenvalues -/

/-- Continuous two-zone piecewise-linear scalar nullcline `\eqref{eq:x-nullcina1}`:
`f(x) = -m * x` for `x ≤ 0` and `f(x) = k * x` for `x ≥ 0`. -/
@[expose] noncomputable def twoRegionMap (m k x : ℝ) : ℝ :=
  Dynamics.twoZoneLinear (-m) k 0 0 x

/-- Definitional expansion of `twoRegionMap`. -/
theorem twoRegionMap_def (m k x : ℝ) :
    twoRegionMap m k x = Dynamics.twoZoneLinear (-m) k 0 0 x := rfl

/-- Evaluation of `twoRegionMap` on `x ≤ 0`. -/
@[simp, grind =]
theorem twoRegionMap_of_nonpos {m k x : ℝ} (hx : x ≤ 0) :
    twoRegionMap m k x = -m * x := by
  simp [twoRegionMap, hx]

/-- Evaluation of `twoRegionMap` on `0 ≤ x`. -/
@[simp, grind =]
theorem twoRegionMap_of_nonneg {m k x : ℝ} (hx : 0 ≤ x) :
    twoRegionMap m k x = k * x := by
  simp [twoRegionMap, hx]

/-- `twoRegionMap` vanishes at `0`. -/
@[grind =]
theorem twoRegionMap_zero (m k : ℝ) : twoRegionMap m k 0 = 0 := by
  simp [twoRegionMap]

/-- Equivalence between `twoRegionMap m k` and `Dynamics.planarTwoZoneSlope (-m) k`. -/
theorem twoRegionMap_eq_planarTwoZoneSlope (m k x : ℝ) :
    twoRegionMap m k x = Dynamics.planarTwoZoneSlope (-m) k x := by
  rcases le_total x 0 with hx | hx <;> simp [hx]

/-- Global continuity of `twoRegionMap m k`. -/
@[fun_prop]
theorem continuous_twoRegionMap (m k : ℝ) : Continuous (twoRegionMap m k) :=
  Dynamics.continuous_twoZoneLinear (-m) k 0 0

/-- Global Lipschitz bound `max |m| |k|` for `twoRegionMap m k`. -/
theorem lipschitzWith_twoRegionMap (m k : ℝ) :
    LipschitzWith (Real.toNNReal (max |m| |k|)) (twoRegionMap m k) := by
  rw [show twoRegionMap m k = Dynamics.twoZoneLinear (-m) k 0 0 from rfl]
  simpa [abs_neg] using Dynamics.lipschitzWith_twoZoneLinear (-m) k 0 0

/-- Three-dimensional slow-fast PWL vector field `\eqref{sys:2pieces}` on
`EuclideanSpace ℝ (Fin 3)`: `(x, y, z) ↦ (f(x) - y, x - z, ε)`. -/
@[expose] noncomputable def twoRegionVec (m k ε : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![twoRegionMap m k (u 0) - u 1, u 0 - u 2, ε]

/-- Definitional expansion of `twoRegionVec`. -/
theorem twoRegionVec_def (m k ε : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    twoRegionVec m k ε u = WithLp.toLp 2 ![twoRegionMap m k (u 0) - u 1, u 0 - u 2, ε] := rfl

/-- First coordinate of `twoRegionVec`. -/
@[simp, grind =]
theorem twoRegionVec_apply_zero (m k ε : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    (twoRegionVec m k ε u) 0 = twoRegionMap m k (u 0) - u 1 := rfl

/-- Second coordinate of `twoRegionVec`. -/
@[simp, grind =]
theorem twoRegionVec_apply_one (m k ε : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    (twoRegionVec m k ε u) 1 = u 0 - u 2 := rfl

/-- Third coordinate of `twoRegionVec`. -/
@[simp, grind =]
theorem twoRegionVec_apply_two (m k ε : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    (twoRegionVec m k ε u) 2 = ε := rfl

/-- Global Lipschitz bound `max |m| |k| + 3` for `twoRegionVec m k ε`. -/
theorem lipschitzWith_twoRegionVec (m k ε : ℝ) :
    LipschitzWith (Real.toNNReal (max |m| |k| + 3)) (twoRegionVec m k ε) := by
  set M := max |m| |k|
  have hM : 0 ≤ M := le_max_of_le_left (abs_nonneg m)
  have hM3 : 0 ≤ M + 3 := by linarith
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Real.coe_toNNReal _ hM3, dist_eq_norm, dist_eq_norm]
  have hdx : |u 0 - v 0| ≤ ‖u - v‖ := PiLp.norm_apply_le (u - v) 0
  have hdy : |u 1 - v 1| ≤ ‖u - v‖ := PiLp.norm_apply_le (u - v) 1
  have hdz : |u 2 - v 2| ≤ ‖u - v‖ := PiLp.norm_apply_le (u - v) 2
  have hf : |twoRegionMap m k (u 0) - twoRegionMap m k (v 0)| ≤ M * ‖u - v‖ := by
    have h1 := (lipschitzWith_twoRegionMap m k).dist_le_mul (u 0) (v 0)
    rw [Real.coe_toNNReal _ hM, Real.dist_eq, Real.dist_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hdx hM)
  set dF := twoRegionVec m k ε u - twoRegionVec m k ε v
  have hc0 : |dF 0| ≤ (M + 1) * ‖u - v‖ := by
    have heq : dF 0 = (twoRegionMap m k (u 0) - twoRegionMap m k (v 0)) - (u 1 - v 1) := by
      simp [dF, sub_sub_sub_comm]
    rw [heq]; linarith [abs_sub (twoRegionMap m k (u 0) - twoRegionMap m k (v 0)) (u 1 - v 1)]
  have hc1 : |dF 1| ≤ 2 * ‖u - v‖ := by
    have heq : dF 1 = (u 0 - v 0) - (u 2 - v 2) := by simp [dF, sub_sub_sub_comm]
    rw [heq]; linarith [abs_sub (u 0 - v 0) (u 2 - v 2)]
  have hsq : ‖dF‖ ^ 2 ≤ ((M + 3) * ‖u - v‖) ^ 2 := by
    rw [norm_sq_euclideanThree, show dF 2 = 0 by simp [dF]]
    have h0_sq : dF 0 ^ 2 ≤ ((M + 1) * ‖u - v‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc0 2
    have h1_sq : dF 1 ^ 2 ≤ (2 * ‖u - v‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc1 2
    nlinarith [norm_nonneg (u - v), sq_nonneg ‖u - v‖]
  simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg hM3 (norm_nonneg _))] using
    sq_le_sq.1 hsq

/-- Global Cauchy--Lipschitz flow on `EuclideanSpace ℝ (Fin 3)` generated by
`twoRegionVec m k ε`. -/
@[expose] noncomputable def twoRegionFlow (m k ε : ℝ) : Flow ℝ (EuclideanSpace ℝ (Fin 3)) :=
  TauCeti.flowOfLipschitz (twoRegionVec m k ε) (lipschitzWith_twoRegionVec m k ε)

/-- Definitional expansion of `twoRegionFlow`. -/
theorem twoRegionFlow_def (m k ε : ℝ) :
    twoRegionFlow m k ε =
      TauCeti.flowOfLipschitz (twoRegionVec m k ε) (lipschitzWith_twoRegionVec m k ε) := rfl

/-- Differentiability of `twoRegionFlow m k ε` with respect to time `t`. -/
theorem hasDerivAt_twoRegionFlow (m k ε : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun s ↦ twoRegionFlow m k ε s u)
      (twoRegionVec m k ε (twoRegionFlow m k ε t u)) t :=
  TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_twoRegionVec m k ε) u t

/-- Global uniqueness characterization of `twoRegionFlow m k ε`. -/
theorem eq_twoRegionFlow {m k ε : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ t, HasDerivAt γ (twoRegionVec m k ε (γ t)) t) (t : ℝ) :
    γ t = twoRegionFlow m k ε t (γ 0) :=
  TauCeti.eq_flowOfLipschitz (lipschitzWith_twoRegionVec m k ε) hγ t

/-- Exact slow-drift evolution `z(t) = z₀ + ε * t` of the third coordinate under `twoRegionFlow`. -/
@[simp, grind =]
theorem twoRegionFlow_apply_two (m k ε t : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    (twoRegionFlow m k ε t u) 2 = u 2 + ε * t := by
  let g : ℝ → ℝ := fun s ↦ (twoRegionFlow m k ε s u) 2 - (u 2 + ε * s)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hfl : HasDerivAt (fun τ ↦ (twoRegionFlow m k ε τ u) 2) ε s :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_twoRegionFlow m k ε u s)).congr_deriv (by simp [twoRegionVec_apply_two])
    have hlin : HasDerivAt (fun τ ↦ u 2 + ε * τ) ε s :=
      (((hasDerivAt_id' s).const_mul ε).const_add (u 2)).congr_deriv (by ring)
    exact (hfl.sub hlin).congr_deriv (sub_self ε)
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hg_deriv s).differentiableAt) (fun s ↦ (hg_deriv s).deriv) t 0
  simp [g] at hconst; linarith

/-- At `ε = 0`, `twoRegionFlow m k 0` decouples into `Dynamics.planarTwoZoneFlow (-m) k z₀`
on horizontal slices `{z = z₀}`. -/
theorem twoRegionFlow_zero_eq_planarTwoZoneFlow (m k x₀ y₀ z₀ t : ℝ) :
    twoRegionFlow m k 0 t (WithLp.toLp 2 ![x₀, y₀, z₀]) =
      WithLp.toLp 2
        ![(Dynamics.planarTwoZoneFlow (-m) k z₀ t (WithLp.toLp 2 ![x₀, y₀])).ofLp 0,
          (Dynamics.planarTwoZoneFlow (-m) k z₀ t (WithLp.toLp 2 ![x₀, y₀])).ofLp 1,
          z₀] := by
  let w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀, y₀]
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦
    WithLp.toLp 2
      ![(Dynamics.planarTwoZoneFlow (-m) k z₀ s w₀).ofLp 0,
        (Dynamics.planarTwoZoneFlow (-m) k z₀ s w₀).ofLp 1, z₀]
  have hγ : ∀ s : ℝ, HasDerivAt γ (twoRegionVec m k 0 (γ s)) s := fun s ↦ by
    have hd2 := Dynamics.hasDerivAt_planarTwoZoneFlow (-m) k z₀ w₀ s
    have hd0 : HasDerivAt (fun τ ↦ (Dynamics.planarTwoZoneFlow (-m) k z₀ τ w₀).ofLp 0)
        (twoRegionMap m k ((γ s).ofLp 0) - (γ s).ofLp 1) s :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt s
        hd2).congr_deriv (by dsimp [γ]; simp [twoRegionMap_eq_planarTwoZoneSlope])
    have hd1 : HasDerivAt (fun τ ↦ (Dynamics.planarTwoZoneFlow (-m) k z₀ τ w₀).ofLp 1)
        ((γ s).ofLp 0 - (γ s).ofLp 2) s :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt s
        hd2).congr_deriv (by dsimp [γ]; simp)
    exact hasDerivAt_toLp_three hd0 hd1 (hasDerivAt_const s z₀)
  have h0 : γ 0 = WithLp.toLp 2 ![x₀, y₀, z₀] := by apply euclideanThree_ext <;> simp [γ, w₀]
  simpa [h0, γ, w₀] using (eq_twoRegionFlow hγ t).symm

/-- Polygonal critical manifold `\eqref{eq:crtmfold2pieces}`:
`S₀ = {(x, f(x), x) | x ∈ ℝ}`. -/
def twoRegionCritManifold (m k : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  { u | u 1 = twoRegionMap m k (u 0) ∧ u 2 = u 0 }

/-- Normally hyperbolic attracting branch `S₀^a = {(x, -m x, x) | x < 0}` of `S₀`. -/
def twoRegionCritAttracting (m : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  { u | u 0 < 0 ∧ u 1 = -m * u 0 ∧ u 2 = u 0 }

/-- Normally hyperbolic repelling branch `S₀^r = {(x, k x, x) | x > 0}` of `S₀`. -/
def twoRegionCritRepelling (k : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  { u | 0 < u 0 ∧ u 1 = k * u 0 ∧ u 2 = u 0 }

/-- Decomposition `S₀ = S₀^a ∪ {0} ∪ S₀^r` of the critical manifold `\eqref{eq:crtmfold2pieces}`. -/
theorem twoRegionCritManifold_eq_union (m k : ℝ) :
    twoRegionCritManifold m k =
      twoRegionCritAttracting m ∪ {0} ∪ twoRegionCritRepelling k := by
  ext u
  simp only [twoRegionCritManifold, twoRegionCritAttracting, twoRegionCritRepelling,
    mem_ofPred_eq, mem_union, mem_singleton_iff]
  refine ⟨fun ⟨hy, hz⟩ ↦ ?_, ?_⟩
  · rcases lt_trichotomy (u 0) 0 with hx | hx | hx
    · exact Or.inl (Or.inl ⟨hx, by rwa [twoRegionMap_of_nonpos hx.le] at hy, hz⟩)
    · exact Or.inl (Or.inr (by apply euclideanThree_ext hx <;> simp [hx, hy, hz]))
    · exact Or.inr ⟨hx, by rwa [twoRegionMap_of_nonneg hx.le] at hy, hz⟩
  · rintro ((⟨hx, hy, hz⟩ | rfl) | ⟨hx, hy, hz⟩)
    · exact ⟨by rw [twoRegionMap_of_nonpos hx.le]; exact hy, hz⟩
    · simp
    · exact ⟨by rw [twoRegionMap_of_nonneg hx.le]; exact hy, hz⟩

/-- Fast-subsystem (`ε = 0`) unique equilibrium `(z, f(z))` of `\eqref{eq:odeInit}`. -/
noncomputable def twoRegionFastEq (m k z : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Dynamics.planarTwoZoneEq (-m) k z

/-- At `ε = 0`, the equilibria of `twoRegionVec m k 0` are precisely `twoRegionCritManifold m k`. -/
theorem twoRegionVec_zero_eq_zero_iff (m k : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    twoRegionVec m k 0 u = 0 ↔ u ∈ twoRegionCritManifold m k := by
  simp only [twoRegionCritManifold, mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun ⟨hy, hz⟩ ↦ by apply euclideanThree_ext <;> simp [hy, hz]⟩
  have h0 : (twoRegionVec m k 0 u) 0 = 0 := by simp [h]
  have h1 : (twoRegionVec m k 0 u) 1 = 0 := by simp [h]
  simp only [twoRegionVec_apply_zero, twoRegionVec_apply_one, sub_eq_zero] at h0 h1
  exact ⟨h0.symm, h1.symm⟩

/-- Every point of `twoRegionCritManifold m k` is a fixed point of `twoRegionFlow m k 0`. -/
theorem twoRegionFlow_zero_of_mem_critManifold {m k : ℝ}
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ twoRegionCritManifold m k) (t : ℝ) :
    twoRegionFlow m k 0 t u = u := by
  have hconst : ∀ s : ℝ, HasDerivAt (fun _ : ℝ ↦ u) (twoRegionVec m k 0 u) s := fun s ↦ by
    rw [(twoRegionVec_zero_eq_zero_iff m k u).2 hu]; exact hasDerivAt_const s u
  exact (eq_twoRegionFlow hconst t).symm

/-- Non-zero focus eigenvalues `-m / 2 ± i ξ_m` of the left Jacobian `A_-` (`0 < m < 2`). -/
noncomputable def twoRegionFocusEigL (m σ : ℝ) : ℂ := ⟨-m / 2, σ * Dynamics.focusFreq m⟩

/-- Non-zero focus eigenvalues `k / 2 ± i ξ_k` of the right Jacobian `A_+` (`0 < k < 2`). -/
noncomputable def twoRegionFocusEigR (k σ : ℝ) : ℂ := ⟨k / 2, σ * Dynamics.focusFreq k⟩

/-- For `0 < m < 2` and `σ ∈ {-1, 1}`, `-m / 2 ± i ξ_m` solves `λ^2 + m λ + 1 = 0` with
strictly negative real part `-m / 2 < 0` (attracting focus). -/
theorem twoRegionFocusEigL_charPoly {m σ : ℝ} (hm0 : 0 < m) (hm2 : m < 2) (hσ : σ ^ 2 = 1) :
    twoRegionFocusEigL m σ ^ 2 + (m : ℂ) * twoRegionFocusEigL m σ + 1 = 0 ∧
      (twoRegionFocusEigL m σ).re < 0 := by
  have hξ2 := focusFreq_sq hm0 hm2
  refine ⟨?_, by simp only [twoRegionFocusEigL]; linarith⟩
  apply Complex.ext
  · simp only [twoRegionFocusEigL, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, sq, zero_mul, sub_zero, Complex.one_re, Complex.zero_re]
    ring_nf; rw [hσ, hξ2]; ring
  · simp only [twoRegionFocusEigL, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, sq, zero_mul, add_zero, Complex.one_im, Complex.zero_im]
    ring

/-- For `0 < k < 2` and `σ ∈ {-1, 1}`, `k / 2 ± i ξ_k` solves `λ^2 - k λ + 1 = 0` with
strictly positive real part `0 < k / 2` (repelling focus). -/
theorem twoRegionFocusEigR_charPoly {k σ : ℝ} (hk0 : 0 < k) (hk2 : k < 2) (hσ : σ ^ 2 = 1) :
    twoRegionFocusEigR k σ ^ 2 - (k : ℂ) * twoRegionFocusEigR k σ + 1 = 0 ∧
      0 < (twoRegionFocusEigR k σ).re := by
  have hξ2 := focusFreq_sq hk0 hk2
  refine ⟨?_, by simp only [twoRegionFocusEigR]; linarith⟩
  apply Complex.ext
  · simp only [twoRegionFocusEigR, Complex.sub_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, sq, zero_mul, sub_zero, Complex.one_re, Complex.zero_re]
    ring_nf; rw [hσ, hξ2]; ring
  · simp only [twoRegionFocusEigR, Complex.sub_im, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, sq, zero_mul, add_zero, Complex.one_im, Complex.zero_im]
    ring

/-- Uniqueness of the fast-subsystem (`ε = 0`) equilibrium `twoRegionFastEq m k z = (z, f(z))`
of `\eqref{eq:odeInit}`. -/
theorem twoRegionFast_eq_unique (m k z : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    Dynamics.planarTwoZoneField (-m) k z w = 0 ↔ w = twoRegionFastEq m k z :=
  Dynamics.planarTwoZoneField_eq_zero_iff

/-- **Fast-subsystem equilibrium stability switch (`PDTV.tex:132–139`)**: for `0 < m, k < 2`,
the unique fast-subsystem equilibrium `(z, f(z))` of `\eqref{eq:odeInit}` is Lyapunov stable and
locally exponentially attracting for `z < 0` and Lyapunov unstable for `0 < z`. -/
theorem twoRegionFast_eq_stability_switch {m k : ℝ}
    (hm0 : 0 < m) (hm2 : m < 2) (hk0 : 0 < k) (hk2 : k < 2) :
    (∀ z < 0,
      (∀ ε > 0, ∃ δ > 0, ∀ w ∈ Metric.ball (twoRegionFastEq m k z) δ,
        ∀ t ≥ 0, Dynamics.planarTwoZoneFlow (-m) k z t w ∈
          Metric.ball (twoRegionFastEq m k z) ε) ∧
      (∃ δ > 0, ∀ w ∈ Metric.ball (twoRegionFastEq m k z) δ,
        Tendsto (fun t ↦ Dynamics.planarTwoZoneFlow (-m) k z t w) atTop
          (𝓝 (twoRegionFastEq m k z)))) ∧
    (∀ z > 0,
      (∀ w ∈ Metric.ball (twoRegionFastEq m k z) (z / 2), w ≠ twoRegionFastEq m k z →
        ∃ t > 0, Dynamics.planarTwoZoneFlow (-m) k z t w ∉
          Metric.ball (twoRegionFastEq m k z) (z / 2)) ∧
      (∃ ε₀ > 0, ∀ δ > 0, ∃ w ∈ Metric.ball (twoRegionFastEq m k z) δ,
        ∃ t > 0, ε₀ ≤ dist (Dynamics.planarTwoZoneFlow (-m) k z t w)
          (twoRegionFastEq m k z))) := by
  refine ⟨fun z hz ↦ Dynamics.stable_planarTwoZoneEq_of_neg (by linarith) (by linarith) k hz,
    fun z hz ↦ Dynamics.unstable_planarTwoZoneEq_of_pos hk0 hk2 (-m) hz⟩

private theorem closedOrbit_planarTwoZone_smul {tL tR z₀ c z₂ : ℝ} (hc : 0 < c)
    (hcz : c * z₀ = z₂)
    (c₁ : Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow tL tR z₀))
    (c₂ : Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow tL tR z₂))
    (hsup_eq : ∀ p₂ : Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow tL tR z₂),
      p₂.support = c₂.support ∧ p₂.minimalPeriod = c₂.minimalPeriod) :
    c₂.support = (fun w : EuclideanSpace ℝ (Fin 2) ↦ c • w) '' c₁.support ∧
      c₂.minimalPeriod = c₁.minimalPeriod := by
  subst hcz
  obtain ⟨p₁, rfl⟩ := Flow.ClosedOrbit.mk_surjective c₁
  let p_z : Flow.PeriodicTrajectory (Dynamics.planarTwoZoneFlow tL tR (c * z₀)) :=
    { point := c • p₁.point
      period := p₁.period
      period_pos := p₁.period_pos
      apply_period := by rw [Dynamics.planarTwoZoneFlow_smul hc, p₁.apply_period]
      exists_apply_ne := let ⟨t, ht⟩ := p₁.exists_apply_ne; ⟨t, fun heq ↦ ht <|
        smul_right_injective _ hc.ne' ((Dynamics.planarTwoZoneFlow_smul hc tL tR z₀ t _).symm.trans
          heq)⟩ }
  obtain ⟨hsup, hper⟩ := hsup_eq (Flow.ClosedOrbit.mk p_z)
  refine ⟨?_, ?_⟩
  · rw [← hsup, Flow.ClosedOrbit.support_mk, Flow.ClosedOrbit.support_mk]
    ext v; simp only [Flow.mem_orbit_iff, mem_image, p_z]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨Dynamics.planarTwoZoneFlow tL tR z₀ t p₁.point, ⟨t, rfl⟩,
        (Dynamics.planarTwoZoneFlow_smul hc tL tR z₀ t p₁.point).symm⟩
    · rintro ⟨w, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, Dynamics.planarTwoZoneFlow_smul hc tL tR z₀ t p₁.point⟩
  · rw [← hper, Flow.ClosedOrbit.minimalPeriod_mk, Flow.ClosedOrbit.minimalPeriod_mk]
    refine le_antisymm ?_ ?_
    · refine Flow.minimalPeriod_le _ ?_ p₁.minimalPeriod_pos
      simp [p_z, Dynamics.planarTwoZoneFlow_smul hc]
    · refine Flow.minimalPeriod_le _ ?_ p_z.minimalPeriod_pos
      have hper_z := (Dynamics.planarTwoZoneFlow tL tR (c * z₀)).apply_minimalPeriod p_z.point
      dsimp [p_z] at hper_z ⊢
      rw [Dynamics.planarTwoZoneFlow_smul hc] at hper_z
      exact smul_right_injective _ hc.ne' hper_z

/-- **Fast-subsystem supercritical Hopf-like bifurcation (`PDTV.tex:139`)**: when `0 < k < m < 2`,
`\eqref{eq:odeInit}` has no closed orbits for `z ≤ 0` and admits for every `z > 0` a unique,
linearly scaling, orbitally asymptotically stable limit cycle of constant period. -/
theorem twoRegionFast_supercritical_hopf_like {m k : ℝ}
    (hk0 : 0 < k) (hkm : k < m) (hm2 : m < 2) :
    (∀ z ≤ 0, IsEmpty (Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow (-m) k z))) ∧
    (∃ c₁ : Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow (-m) k 1), c₁.IsPrimitive ∧
      ∀ z > 0, ∃ c : Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow (-m) k z), c.IsPrimitive ∧
        (∀ c' : Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow (-m) k z),
          c'.IsPrimitive → c' = c) ∧
        (∀ c' : Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow (-m) k z),
          c'.support = c.support ∧ c'.minimalPeriod = c.minimalPeriod) ∧
        c.support = (fun w : EuclideanSpace ℝ (Fin 2) ↦ z • w) '' c₁.support ∧
        c.minimalPeriod = c₁.minimalPeriod ∧
        (∀ ε > 0, ∃ δ > 0, ∀ w : EuclideanSpace ℝ (Fin 2), Metric.infDist w c.support < δ →
          ∀ t ≥ 0, Metric.infDist (Dynamics.planarTwoZoneFlow (-m) k z t w) c.support < ε) ∧
        (∃ δ > 0, ∀ w : EuclideanSpace ℝ (Fin 2), Metric.infDist w c.support < δ →
          Tendsto (fun t ↦ Metric.infDist (Dynamics.planarTwoZoneFlow (-m) k z t w) c.support)
            atTop (𝓝 0))) := by
  have hm0 : 0 < m := hk0.trans hkm
  have hk2 : k < 2 := hkm.trans hm2
  refine ⟨fun z hz ↦ Dynamics.isEmpty_closedOrbit_planarTwoZoneFlow_of_nonpos_of_add_neg
    (tL := -m) (tR := k) (by linarith) (by linarith) hk0 hk2 (by linarith) hz, ?_⟩
  obtain ⟨c₁, hc₁_prim, -, _⟩ :=
    Dynamics.existsUnique_primitive_closedOrbit_planarTwoZoneFlow_of_pos_of_add_neg
      (tL := -m) (tR := k) (z₀ := 1) (by linarith) (by linarith) hk0 hk2 (by linarith) one_pos
  refine ⟨c₁, hc₁_prim, fun z hz ↦ ?_⟩
  obtain ⟨c, hc_prim, hc_uniq, hc_all⟩ :=
    Dynamics.existsUnique_primitive_closedOrbit_planarTwoZoneFlow_of_pos_of_add_neg
      (tL := -m) (tR := k) (z₀ := z) (by linarith) (by linarith) hk0 hk2 (by linarith) hz
  have hsm := closedOrbit_planarTwoZone_smul (tL := -m) (tR := k) (z₀ := 1) (c := z) hz
    (mul_one z) c₁ c hc_all
  obtain ⟨hstab, hattr⟩ :=
    Dynamics.orbitalAsympStable_closedOrbit_planarTwoZoneFlow_of_pos_of_add_neg
      (tL := -m) (tR := k) (z₀ := z) (by linarith) (by linarith) hk0 hk2 (by linarith) hz c
  exact ⟨c, hc_prim, hc_uniq, hc_all, hsm.1, hsm.2, hstab, hattr⟩

/-- **Fast-subsystem subcritical Hopf-like bifurcation (`PDTV.tex:139`)**: when `0 < m < k < 2`,
`\eqref{eq:odeInit}` has no closed orbits for `0 ≤ z` and admits for every `z < 0` a unique,
linearly scaling, orbitally unstable limit cycle of constant period. -/
theorem twoRegionFast_subcritical_hopf_like {m k : ℝ}
    (hm0 : 0 < m) (hmk : m < k) (hk2 : k < 2) :
    (∀ z ≥ 0, IsEmpty (Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow (-m) k z))) ∧
    (∃ c₁ : Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow (-m) k (-1)), c₁.IsPrimitive ∧
      ∀ z < 0, ∃ c : Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow (-m) k z), c.IsPrimitive ∧
        (∀ c' : Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow (-m) k z),
          c'.IsPrimitive → c' = c) ∧
        (∀ c' : Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow (-m) k z),
          c'.support = c.support ∧ c'.minimalPeriod = c.minimalPeriod) ∧
        c.support = (fun w : EuclideanSpace ℝ (Fin 2) ↦ (-z) • w) '' c₁.support ∧
        c.minimalPeriod = c₁.minimalPeriod ∧
        (∀ δ > 0, ∀ M > 0, ∃ w : EuclideanSpace ℝ (Fin 2), Metric.infDist w c.support < δ ∧
          ∃ t > 0, M ≤ Metric.infDist (Dynamics.planarTwoZoneFlow (-m) k z t w) c.support) ∧
        (∃ ε₀ > 0, ∀ δ > 0, ∃ w : EuclideanSpace ℝ (Fin 2), Metric.infDist w c.support < δ ∧
          ∃ t > 0, ε₀ ≤ Metric.infDist (Dynamics.planarTwoZoneFlow (-m) k z t w) c.support)) := by
  have hm2 : m < 2 := hmk.trans hk2
  have hk0 : 0 < k := hm0.trans hmk
  refine ⟨fun z hz ↦ Dynamics.isEmpty_closedOrbit_planarTwoZoneFlow_of_nonneg_of_add_pos
    (tL := -m) (tR := k) (by linarith) (by linarith) hk0 hk2 (by linarith) hz, ?_⟩
  obtain ⟨c₁, hc₁_prim, -, _⟩ :=
    Dynamics.existsUnique_primitive_closedOrbit_planarTwoZoneFlow_of_neg_of_add_pos
      (tL := -m) (tR := k) (z₀ := -1) (by linarith) (by linarith) hk0 hk2 (by linarith)
      (by norm_num)
  refine ⟨c₁, hc₁_prim, fun z hz ↦ ?_⟩
  have hz_pos : 0 < -z := neg_pos.2 hz
  obtain ⟨c, hc_prim, hc_uniq, hc_all⟩ :=
    Dynamics.existsUnique_primitive_closedOrbit_planarTwoZoneFlow_of_neg_of_add_pos
      (tL := -m) (tR := k) (z₀ := z) (by linarith) (by linarith) hk0 hk2 (by linarith) hz
  have hsm := closedOrbit_planarTwoZone_smul (tL := -m) (tR := k) (z₀ := -1) (c := -z) hz_pos
    (by ring) c₁ c hc_all
  obtain ⟨hunstab, hwitness⟩ :=
    Dynamics.orbitalUnstable_closedOrbit_planarTwoZoneFlow_of_neg_of_add_pos
      (tL := -m) (tR := k) (z₀ := z) (by linarith) (by linarith) hk0 hk2 (by linarith) hz c
  exact ⟨c, hc_prim, hc_uniq, hc_all, hsm.1, hsm.2, hunstab, hwitness⟩

/-! ### 2. Lemma 1 (`\label{lema:inv.sets.2r}`, `\eqref{eq:S.eps}`): Slow manifolds & Hopf cone -/

/-- Canonical attracting slow manifold `\eqref{eq:S.eps}`:
`S_ε^a = {(x, -m x - ε, x + m ε) | x ≤ 0}`. -/
def twoRegionSlowAttracting (m ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  { u | u 0 ≤ 0 ∧ u 1 = -m * u 0 - ε ∧ u 2 = u 0 + m * ε }

/-- Canonical repelling slow manifold `\eqref{eq:S.eps}`:
`S_ε^r = {(x, k x - ε, x - k ε) | x ≥ 0}`. -/
def twoRegionSlowRepelling (k ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  { u | 0 ≤ u 0 ∧ u 1 = k * u 0 - ε ∧ u 2 = u 0 - k * ε }

/-- Switching-plane intersection point `p^a = (0, -ε, m ε)` of `S_ε^a` with `{x = 0}`. -/
@[expose] noncomputable def twoRegionPointA (m ε : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, -ε, m * ε]

/-- Switching-plane intersection point `p^r = (0, -ε, -k ε)` of `S_ε^r` with `{x = 0}`. -/
@[expose] noncomputable def twoRegionPointR (k ε : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, -ε, -k * ε]

/-- `twoRegionSlowAttracting m ε` intersects `{x = 0}` uniquely at `twoRegionPointA m ε`. -/
theorem twoRegionSlowAttracting_inter_switchingPlane (m ε : ℝ) :
    twoRegionSlowAttracting m ε ∩ { u | u 0 = 0 } = {twoRegionPointA m ε} := by
  ext u
  simp only [twoRegionSlowAttracting, twoRegionPointA, mem_inter_iff, mem_ofPred_eq,
    mem_singleton_iff]
  refine ⟨fun ⟨⟨_, hy, hz⟩, hx0⟩ ↦ by apply euclideanThree_ext hx0 <;> simp [hx0, hy, hz],
    fun h ↦ by subst h; simp⟩

/-- `twoRegionSlowRepelling k ε` intersects `{x = 0}` uniquely at `twoRegionPointR k ε`. -/
theorem twoRegionSlowRepelling_inter_switchingPlane (k ε : ℝ) :
    twoRegionSlowRepelling k ε ∩ { u | u 0 = 0 } = {twoRegionPointR k ε} := by
  ext u
  simp only [twoRegionSlowRepelling, twoRegionPointR, mem_inter_iff, mem_ofPred_eq,
    mem_singleton_iff]
  refine ⟨fun ⟨⟨_, hy, hz⟩, hx0⟩ ↦ by apply euclideanThree_ext hx0 <;> simp [hx0, hy, hz],
    fun h ↦ by subst h; simp⟩

/-- Separation `(m + k) * ε > 0` between `p^a` and `p^r` on `{x = 0}` for `ε > 0`, `m + k > 0`. -/
theorem twoRegionPointA_sub_twoRegionPointR {m k ε : ℝ} (hε : 0 < ε) (hmk : 0 < m + k) :
    (twoRegionPointA m ε) 2 - (twoRegionPointR k ε) 2 = (m + k) * ε ∧
      dist (twoRegionPointA m ε) (twoRegionPointR k ε) = (m + k) * ε ∧
      twoRegionPointA m ε ≠ twoRegionPointR k ε := by
  have hsep : 0 < (m + k) * ε := mul_pos hmk hε
  have hz : (twoRegionPointA m ε) 2 - (twoRegionPointR k ε) 2 = (m + k) * ε := by
    change m * ε - -k * ε = (m + k) * ε; ring
  have hdist : dist (twoRegionPointA m ε) (twoRegionPointR k ε) = (m + k) * ε := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    change Real.sqrt (‖(0 : ℝ) - 0‖ ^ 2 + ‖-ε - -ε‖ ^ 2 + ‖m * ε - -k * ε‖ ^ 2) = (m + k) * ε
    rw [show (0 : ℝ) - 0 = 0 by ring, show -ε - -ε = 0 by ring,
      show m * ε - -k * ε = (m + k) * ε by ring, norm_zero, zero_pow two_ne_zero, zero_add,
      zero_add, Real.norm_eq_abs, sq_abs, Real.sqrt_sq hsep.le]
  refine ⟨hz, hdist, fun heq ↦ by rw [heq, dist_self] at hdist; linarith⟩

private noncomputable def twoRegionZoneLin (s : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun u := WithLp.toLp 2 ![s * u 0 - u 1, u 0 - u 2, 0]
      map_add' u v := by apply euclideanThree_ext <;> (dsimp; ring)
      map_smul' c u := by apply euclideanThree_ext <;> (dsimp; ring) }

private theorem twoRegionFlow_eq_affineDriftCurve_of_zone {m k ε s r t : ℝ}
    {Z : Set (EuclideanSpace ℝ (Fin 3))}
    (hvZ : EqOn (twoRegionVec m k ε)
      (fun u ↦ twoRegionZoneLin s u + WithLp.toLp 2 ![0, 0, ε]) Z)
    (hZ : ∀ τ ∈ Set.uIcc 0 t,
      r + ε * τ ∈ { x : ℝ | WithLp.toLp 2 ![x, s * x - ε, x - s * ε] ∈ Z }) :
    twoRegionFlow m k ε t (WithLp.toLp 2 ![r, s * r - ε, r - s * ε]) =
      WithLp.toLp 2 ![r + ε * t, s * (r + ε * t) - ε, r + ε * t - s * ε] := by
  let u₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -ε, -s * ε]
  let d : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, s, 1]
  have hd : twoRegionZoneLin s d = 0 := by apply euclideanThree_ext <;> simp [twoRegionZoneLin, d]
  have hu₀ : twoRegionZoneLin s u₀ + WithLp.toLp 2 ![0, 0, ε] = ε • d := by
    apply euclideanThree_ext
    · simp [twoRegionZoneLin, u₀, d]
    · simp [twoRegionZoneLin, u₀, d]; ring
    · simp [twoRegionZoneLin, u₀, d]
  have hcurve_eq : ∀ τ : ℝ, Dynamics.affineDriftCurve u₀ d ε r τ =
      WithLp.toLp 2 ![r + ε * τ, s * (r + ε * τ) - ε, r + ε * τ - s * ε] := fun τ ↦ by
    rw [Dynamics.affineDriftCurve_def]; apply euclideanThree_ext <;> (dsimp [u₀, d]; ring)
  have hinit : u₀ + r • d = WithLp.toLp 2 ![r, s * r - ε, r - s * ε] := by
    apply euclideanThree_ext <;> (dsimp [u₀, d]; ring)
  rw [← hinit, ← hcurve_eq t]
  exact Dynamics.flowOfLipschitz_eq_affineDriftCurve (lipschitzWith_twoRegionVec m k ε) hvZ hd hu₀
    fun τ hτ ↦ by rw [hcurve_eq τ]; exact hZ τ hτ

/-- Zone-wise affine drift invariance along `twoRegionSlowAttracting m ε` inside `{x ≤ 0}`
via `Dynamics.flowOfLipschitz_eq_affineDriftCurve`. -/
theorem twoRegionFlow_eq_affineDriftCurve_left {m k ε r t : ℝ}
    (hZ : ∀ s ∈ Set.uIcc 0 t, r + ε * s ≤ 0) :
    twoRegionFlow m k ε t (WithLp.toLp 2 ![r, -m * r - ε, r + m * ε]) =
      WithLp.toLp 2 ![r + ε * t, -m * (r + ε * t) - ε, r + ε * t + m * ε] ∧
      twoRegionFlow m k ε t (WithLp.toLp 2 ![r, -m * r - ε, r + m * ε]) ∈
        twoRegionSlowAttracting m ε := by
  have hvZ : EqOn (twoRegionVec m k ε)
      (fun u ↦ twoRegionZoneLin (-m) u + WithLp.toLp 2 ![0, 0, ε]) { u | u 0 ≤ 0 } :=
    fun u hu ↦ by apply euclideanThree_ext <;>
      simp [twoRegionVec, twoRegionZoneLin, twoRegionMap_of_nonpos hu]
  have hflow : twoRegionFlow m k ε t (WithLp.toLp 2 ![r, -m * r - ε, r + m * ε]) =
      WithLp.toLp 2 ![r + ε * t, -m * (r + ε * t) - ε, r + ε * t + m * ε] := by
    simpa [neg_mul] using
      twoRegionFlow_eq_affineDriftCurve_of_zone (s := -m) hvZ (fun τ hτ ↦ by simpa using hZ τ hτ)
  refine ⟨hflow, ?_⟩; rw [hflow]; refine ⟨hZ t Set.right_mem_uIcc, ?_, ?_⟩ <;> simp

/-- Zone-wise affine drift invariance along `twoRegionSlowRepelling k ε` inside `{0 ≤ x}`
via `Dynamics.flowOfLipschitz_eq_affineDriftCurve`. -/
theorem twoRegionFlow_eq_affineDriftCurve_right {m k ε r t : ℝ}
    (hZ : ∀ s ∈ Set.uIcc 0 t, 0 ≤ r + ε * s) :
    twoRegionFlow m k ε t (WithLp.toLp 2 ![r, k * r - ε, r - k * ε]) =
      WithLp.toLp 2 ![r + ε * t, k * (r + ε * t) - ε, r + ε * t - k * ε] ∧
      twoRegionFlow m k ε t (WithLp.toLp 2 ![r, k * r - ε, r - k * ε]) ∈
        twoRegionSlowRepelling k ε := by
  have hvZ : EqOn (twoRegionVec m k ε)
      (fun u ↦ twoRegionZoneLin k u + WithLp.toLp 2 ![0, 0, ε]) { u | 0 ≤ u 0 } :=
    fun u hu ↦ by apply euclideanThree_ext <;>
      simp [twoRegionVec, twoRegionZoneLin, twoRegionMap_of_nonneg hu]
  have hflow :=
    twoRegionFlow_eq_affineDriftCurve_of_zone (s := k) hvZ (fun τ hτ ↦ by simpa using hZ τ hτ)
  refine ⟨hflow, ?_⟩; rw [hflow]; refine ⟨hZ t Set.right_mem_uIcc, ?_, ?_⟩ <;> simp

/-- Forward invariance of `twoRegionSlowRepelling k ε` for all `t ≥ 0` when `ε ≥ 0`. -/
theorem twoRegionFlow_mem_twoRegionSlowRepelling_of_nonneg {m k ε t : ℝ}
    (hε : 0 ≤ ε) (ht : 0 ≤ t) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ twoRegionSlowRepelling k ε) :
    twoRegionFlow m k ε t u ∈ twoRegionSlowRepelling k ε := by
  rcases hu with ⟨hx, hy, hz⟩
  have hu_eq : u = WithLp.toLp 2 ![u 0, k * u 0 - ε, u 0 - k * ε] := by
    apply euclideanThree_ext <;> simp [hy, hz]
  rw [hu_eq]
  refine (twoRegionFlow_eq_affineDriftCurve_right (fun s hs ↦ ?_)).2
  rw [Set.uIcc_of_le ht] at hs; nlinarith [hs.1]

/-- Supercritical fast-subsystem (`ε = 0`) Hopf-like cone `C ⊂ {z > 0}` of
`\label{lema:inv.sets.2r}` formed by all periodic orbits on `{z > 0}` slices (`0 < k < m < 2`). -/
def twoRegionHopfConePos (m k : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  { u | 0 < u 2 ∧
    ∃ p : Flow.PeriodicTrajectory (Dynamics.planarTwoZoneFlow (-m) k (u 2)),
      WithLp.toLp 2 ![u 0, u 1] = p.point }

/-- Subcritical fast-subsystem (`ε = 0`) Hopf-like cone `C ⊂ {z < 0}` of
`\label{lema:inv.sets.2r}` formed by all periodic orbits on `{z < 0}` slices (`0 < m < k < 2`). -/
def twoRegionHopfConeNeg (m k : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  { u | u 2 < 0 ∧
    ∃ p : Flow.PeriodicTrajectory (Dynamics.planarTwoZoneFlow (-m) k (u 2)),
      WithLp.toLp 2 ![u 0, u 1] = p.point }

private theorem norm_twoSlice_le_three (u v : EuclideanSpace ℝ (Fin 3)) :
    dist (WithLp.toLp 2 ![u 0, u 1] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![v 0, v 1]) ≤
      dist u v := by
  rw [dist_eq_norm, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (norm_nonneg (u - v))]
  refine Real.sqrt_le_sqrt ?_
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, norm_sq_euclideanThree]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  linarith [sq_nonneg (u 2 - v 2)]

private theorem dist_liftThree_eq (w₁ w₂ : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    dist (WithLp.toLp 2 ![w₁.ofLp 0, w₁.ofLp 1, z] : EuclideanSpace ℝ (Fin 3))
      (WithLp.toLp 2 ![w₂.ofLp 0, w₂.ofLp 1, z]) = dist w₁ w₂ := by
  rw [dist_eq_norm, dist_eq_norm,
    ← Real.sqrt_sq (norm_nonneg (_ - (WithLp.toLp 2 ![w₂.ofLp 0, w₂.ofLp 1, z]))),
    ← Real.sqrt_sq (norm_nonneg (w₁ - w₂))]
  congr 1
  rw [norm_sq_euclideanThree, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private theorem flow_zsmul_fix {E : Type*} [TopologicalSpace E] (φ : Flow ℝ E)
    {T : ℝ} {x : E} (hfix : φ T x = x) (n : ℤ) : φ (n • T) x = x := by
  induction n using Int.induction_on with
  | zero => simp [Flow.map_zero_apply]
  | succ _ ih => rw [add_zsmul, one_zsmul, add_comm, Flow.map_add, ih, hfix]
  | pred i ih =>
    apply (φ.toHomeomorph T).injective
    simp only [Flow.toHomeomorph_apply, ← Flow.map_add, hfix]
    rw [show T + (-(i : ℤ) - 1) • T = (-(i : ℤ)) • T by rw [sub_zsmul, one_zsmul]; abel, ih]

private theorem norm_bound_closedOrbit_planarTwoZone {tL tR z₀ : ℝ}
    (c : Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow tL tR z₀)) :
    ∃ R > 0, ∀ w ∈ c.support, ‖w‖ ≤ R := by
  induction c using Flow.ClosedOrbit.ind with | h p => ?_
  rw [Flow.ClosedOrbit.support_mk]
  let φ := Dynamics.planarTwoZoneFlow tL tR z₀
  have hcomp : IsCompact ((fun t ↦ φ t p.point) '' Set.Icc 0 p.period) :=
    isCompact_Icc.image (φ.continuous continuous_id continuous_const)
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_ball 0
  refine ⟨max R 0 + 1, by positivity, fun w hw ↦ ?_⟩
  obtain ⟨s, rfl⟩ := (Flow.mem_orbit_iff φ).1 hw
  set s₀ := Int.fract (s / p.period) * p.period
  have hs₀_mem : s₀ ∈ Set.Icc 0 p.period :=
    ⟨mul_nonneg (Int.fract_nonneg _) p.period_pos.le,
      mul_le_of_le_one_left p.period_pos.le (Int.fract_lt_one _).le⟩
  have hs_eq : φ s p.point = φ s₀ p.point := by
    have hdecomp : s = s₀ + (⌊s / p.period⌋ : ℤ) • p.period := by
      simp only [s₀, Int.fract, zsmul_eq_mul, sub_mul, div_mul_cancel₀ _ p.period_pos.ne',
        sub_add_cancel]
    rw [hdecomp, Flow.map_add, flow_zsmul_fix φ p.apply_period]
  rw [hs_eq]
  have hmem := hR ⟨s₀, hs₀_mem, rfl⟩
  rw [Metric.mem_ball, dist_zero_right] at hmem
  exact hmem.le.trans ((le_max_left R 0).trans (by linarith))

private noncomputable def rescalePeriodic {tL tR z₁ z₂ c : ℝ} (hc : 0 < c) (hcz : c * z₁ = z₂)
    (p : Flow.PeriodicTrajectory (Dynamics.planarTwoZoneFlow tL tR z₁)) :
    Flow.PeriodicTrajectory (Dynamics.planarTwoZoneFlow tL tR z₂) where
  point := c • p.point
  period := p.period
  period_pos := p.period_pos
  apply_period := by
    have hsm := Dynamics.planarTwoZoneFlow_smul hc tL tR z₁ p.period p.point
    rw [hcz] at hsm; rw [hsm, p.apply_period]
  exists_apply_ne := by
    obtain ⟨t, ht⟩ := p.exists_apply_ne
    refine ⟨t, fun heq ↦ ht ?_⟩
    have hsm := Dynamics.planarTwoZoneFlow_smul hc tL tR z₁ t p.point
    rw [hcz] at hsm; rw [hsm] at heq
    exact smul_right_injective _ hc.ne' heq

private theorem mem_twoRegionHopfConePos_iff {m k : ℝ}
    (hk0 : 0 < k) (hkm : k < m) (hm2 : m < 2)
    (c₁ : Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow (-m) k 1))
    (u : EuclideanSpace ℝ (Fin 3)) :
    u ∈ twoRegionHopfConePos m k ↔
      0 < u 2 ∧ WithLp.toLp 2 ![u 0, u 1] ∈
        (fun w : EuclideanSpace ℝ (Fin 2) ↦ u 2 • w) '' c₁.support := by
  have hm0 : 0 < m := hk0.trans hkm
  have hk2 : k < 2 := hkm.trans hm2
  constructor
  · rintro ⟨hu2, p, hp⟩
    refine ⟨hu2, (u 2)⁻¹ • p.point, ?_, ?_⟩
    · let q := rescalePeriodic (inv_pos.2 hu2) (inv_mul_cancel₀ hu2.ne') p
      have hsup := Dynamics.closedOrbit_support_eq_of_pos_of_add_neg
        (tL := -m) (tR := k) (z₀ := 1) (by linarith) (by linarith) hk0 hk2 (by linarith)
        one_pos (Flow.ClosedOrbit.mk q) c₁
      rw [← hsup, Flow.ClosedOrbit.support_mk]
      exact Flow.mem_orbit_self _ q.point
    · dsimp only; rw [← hp, smul_inv_smul₀ hu2.ne']
  · rintro ⟨hu2, w₁, hw₁, hw₁_eq⟩
    obtain ⟨p₁, rfl⟩ := Flow.ClosedOrbit.mk_surjective c₁
    rw [Flow.ClosedOrbit.support_mk] at hw₁
    obtain ⟨τ, rfl⟩ := (Flow.mem_orbit_iff _).1 hw₁
    let q := rescalePeriodic hu2 (mul_one (u 2)) (τ +ᵥ p₁)
    refine ⟨hu2, q, ?_⟩
    dsimp only at hw₁_eq
    dsimp only [q, rescalePeriodic, Flow.PeriodicTrajectory.point_vadd]
    exact hw₁_eq.symm

private theorem mem_twoRegionHopfConeNeg_iff {m k : ℝ}
    (hm0 : 0 < m) (hmk : m < k) (hk2 : k < 2)
    (c₁ : Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow (-m) k (-1)))
    (u : EuclideanSpace ℝ (Fin 3)) :
    u ∈ twoRegionHopfConeNeg m k ↔
      u 2 < 0 ∧ WithLp.toLp 2 ![u 0, u 1] ∈
        (fun w : EuclideanSpace ℝ (Fin 2) ↦ (-u 2) • w) '' c₁.support := by
  have hm2 : m < 2 := hmk.trans hk2
  have hk0 : 0 < k := hm0.trans hmk
  constructor
  · rintro ⟨hu2, p, hp⟩
    have hneg_pos : 0 < -u 2 := neg_pos.2 hu2
    refine ⟨hu2, (-u 2)⁻¹ • p.point, ?_, ?_⟩
    · let q : Flow.PeriodicTrajectory (Dynamics.planarTwoZoneFlow (-m) k (-1)) :=
        rescalePeriodic (inv_pos.2 hneg_pos) (by field_simp [hu2.ne]) p
      have hsup := Dynamics.closedOrbit_support_eq_of_neg_of_add_pos
        (tL := -m) (tR := k) (z₀ := -1) (by linarith) (by linarith) hk0 hk2 (by linarith)
        (by norm_num) (Flow.ClosedOrbit.mk q) c₁
      rw [← hsup, Flow.ClosedOrbit.support_mk]
      exact Flow.mem_orbit_self _ q.point
    · dsimp only; rw [← hp, smul_inv_smul₀ hneg_pos.ne']
  · rintro ⟨hu2, w₁, hw₁, hw₁_eq⟩
    have hneg_pos : 0 < -u 2 := neg_pos.2 hu2
    obtain ⟨p₁, rfl⟩ := Flow.ClosedOrbit.mk_surjective c₁
    rw [Flow.ClosedOrbit.support_mk] at hw₁
    obtain ⟨τ, rfl⟩ := (Flow.mem_orbit_iff _).1 hw₁
    let q := rescalePeriodic hneg_pos (by ring) (τ +ᵥ p₁)
    refine ⟨hu2, q, ?_⟩
    dsimp only at hw₁_eq
    dsimp only [q, rescalePeriodic, Flow.PeriodicTrajectory.point_vadd]
    exact hw₁_eq.symm

private theorem hopfCone_common {m k σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (c₁ : Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow (-m) k σ))
    (cone : Set (EuclideanSpace ℝ (Fin 3)))
    (hcone_def : ∀ u, u ∈ cone ↔ 0 < σ * u 2 ∧
      ∃ p : Flow.PeriodicTrajectory (Dynamics.planarTwoZoneFlow (-m) k (u 2)),
        WithLp.toLp 2 ![u 0, u 1] = p.point)
    (hmem_iff : ∀ u, u ∈ cone ↔ 0 < σ * u 2 ∧
      WithLp.toLp 2 ![u 0, u 1] ∈
        (fun w : EuclideanSpace ℝ (Fin 2) ↦ (σ * u 2) • w) '' c₁.support) :
    (∀ z : ℝ, 0 < σ * z → ∃ u ∈ cone, u 2 = z) ∧
    (∀ t : ℝ, MapsTo (twoRegionFlow m k 0 t) cone cone) ∧
    (∃ T > 0, T = c₁.minimalPeriod ∧ ∀ u ∈ cone,
      twoRegionFlow m k 0 T u = u ∧
      ∃ w₁ ∈ c₁.support, WithLp.toLp 2 ![u 0, u 1] = (σ * u 2) • w₁ ∧
        ‖WithLp.toLp 2 ![u 0, u 1]‖ = (σ * u 2) * ‖w₁‖) ∧
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ closure cone := by
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨p₁, hp₁_eq⟩ := Flow.ClosedOrbit.mk_surjective c₁
  refine ⟨fun z hz ↦ ?_, fun t u hu ↦ ?_, ?_, ?_⟩
  · let w := (σ * z) • p₁.point
    refine ⟨WithLp.toLp 2 ![w.ofLp 0, w.ofLp 1, z], (hmem_iff _).2 ⟨hz, p₁.point, ?_, ?_⟩, rfl⟩
    · rw [← hp₁_eq, Flow.ClosedOrbit.support_mk]; exact Flow.mem_orbit_self _ _
    · apply PiLp.ext; intro i; fin_cases i <;> simp [w]
  · obtain ⟨hu2, p, hp⟩ := (hcone_def u).1 hu
    have hu_eq : u = WithLp.toLp 2 ![u 0, u 1, u 2] := by apply euclideanThree_ext <;> simp
    have hfl : twoRegionFlow m k 0 t u = WithLp.toLp 2
        ![(Dynamics.planarTwoZoneFlow (-m) k (u 2) t (WithLp.toLp 2 ![u 0, u 1])).ofLp 0,
          (Dynamics.planarTwoZoneFlow (-m) k (u 2) t (WithLp.toLp 2 ![u 0, u 1])).ofLp 1,
          u 2] := by
      conv_lhs => rw [hu_eq, twoRegionFlow_zero_eq_planarTwoZoneFlow]
    have hfl2 : (twoRegionFlow m k 0 t u) 2 = u 2 := by
      rw [twoRegionFlow_apply_two, zero_mul, add_zero]
    refine (hcone_def _).2 ⟨by simpa [hfl2] using hu2, ?_⟩
    rw [hfl2]
    refine ⟨t +ᵥ p, ?_⟩
    rw [Flow.PeriodicTrajectory.point_vadd, ← hp]
    apply PiLp.ext; intro i; fin_cases i <;> simp [hfl]
  · refine ⟨c₁.minimalPeriod, c₁.minimalPeriod_pos, rfl, fun u hu ↦ ?_⟩
    obtain ⟨hu2, w₁, hw₁, hw₁_eq⟩ := (hmem_iff u).1 hu
    dsimp only at hw₁_eq
    have hu_eq : u = WithLp.toLp 2 ![u 0, u 1, u 2] := by apply euclideanThree_ext <;> simp
    have hfl : twoRegionFlow m k 0 c₁.minimalPeriod u = WithLp.toLp 2
        ![(Dynamics.planarTwoZoneFlow (-m) k (u 2) c₁.minimalPeriod
            (WithLp.toLp 2 ![u 0, u 1])).ofLp 0,
          (Dynamics.planarTwoZoneFlow (-m) k (u 2) c₁.minimalPeriod
            (WithLp.toLp 2 ![u 0, u 1])).ofLp 1, u 2] := by
      conv_lhs => rw [hu_eq, twoRegionFlow_zero_eq_planarTwoZoneFlow]
    have hw₁_per : Dynamics.planarTwoZoneFlow (-m) k σ c₁.minimalPeriod w₁ = w₁ := by
      have hm_eq : (Dynamics.planarTwoZoneFlow (-m) k σ).minimalPeriod w₁ = c₁.minimalPeriod := by
        rw [← hp₁_eq, Flow.ClosedOrbit.minimalPeriod_mk]
        rw [← hp₁_eq, Flow.ClosedOrbit.support_mk] at hw₁
        exact Flow.minimalPeriod_eq_of_mem_orbit _ hw₁
      rw [← hm_eq]; exact Flow.apply_minimalPeriod _ w₁
    have hret : Dynamics.planarTwoZoneFlow (-m) k (u 2) c₁.minimalPeriod
        (WithLp.toLp 2 ![u 0, u 1]) = WithLp.toLp 2 ![u 0, u 1] := by
      have hsm := Dynamics.planarTwoZoneFlow_smul hu2 (-m) k σ c₁.minimalPeriod w₁
      have hσz : (σ * u 2) * σ = u 2 := by rw [mul_right_comm, ← sq, hσ_sq, one_mul]
      rw [hσz, hw₁_eq, hw₁_per] at hsm; exact hsm.trans hw₁_eq
    refine ⟨?_, w₁, hw₁, hw₁_eq.symm, ?_⟩
    · rw [hfl, hret]; apply euclideanThree_ext <;> simp
    · rw [← hw₁_eq, norm_smul, Real.norm_of_nonneg hu2.le]
  · rw [Metric.mem_closure_iff]; intro δ hδ
    set R := ‖p₁.point‖ + 1; have hR : 0 < R := by positivity
    set r := δ / (2 * R); have hr : 0 < r := div_pos hδ (by positivity)
    set w := r • p₁.point
    have hσr : σ * (σ * r) = r := by rw [← mul_assoc, ← sq, hσ_sq, one_mul]
    have hz_pos : 0 < σ * (WithLp.toLp 2 ![w.ofLp 0, w.ofLp 1, σ * r] :
        EuclideanSpace ℝ (Fin 3)) 2 := by
      simp [hσr, hr]
    refine ⟨WithLp.toLp 2 ![w.ofLp 0, w.ofLp 1, σ * r],
      (hmem_iff _).2 ⟨hz_pos, p₁.point, ?_, ?_⟩, ?_⟩
    · rw [← hp₁_eq, Flow.ClosedOrbit.support_mk]; exact Flow.mem_orbit_self _ _
    · apply PiLp.ext; intro i; fin_cases i <;> simp [w, hσr]
    · rw [dist_zero_left, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      change Real.sqrt (‖w.ofLp 0‖ ^ 2 + ‖w.ofLp 1‖ ^ 2 + ‖σ * r‖ ^ 2) < δ
      have hw_sq : ‖w.ofLp 0‖ ^ 2 + ‖w.ofLp 1‖ ^ 2 = (r * ‖p₁.point‖) ^ 2 := by
        have hn : ‖w‖ ^ 2 = ‖w.ofLp 0‖ ^ 2 + ‖w.ofLp 1‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        rw [← hn, norm_smul, Real.norm_of_nonneg hr.le]
      have hz_sq : ‖σ * r‖ ^ 2 = r ^ 2 := by
        rw [Real.norm_eq_abs, abs_mul, hσ_abs, one_mul, sq_abs]
      rw [hw_sq, hz_sq, Real.sqrt_lt' hδ]
      have hrR : r * R = δ / 2 := by dsimp [r]; field_simp [hR.ne']
      nlinarith [norm_nonneg p₁.point,
        mul_le_mul_of_nonneg_left (show ‖p₁.point‖ ≤ R by linarith) hr.le]

/-- Lemma 1 (`\label{lema:inv.sets.2r}`, supercritical `0 < k < m < 2`): `twoRegionHopfConePos`
is nonempty on every `z > 0` slice, flow-invariant under `twoRegionFlow m k 0`, foliated by
periodic orbits of constant period `T₁ = c₁.minimalPeriod` with horizontal amplitude scaling
linearly with `z > 0`, has vertex at `0`, and is 3D Lyapunov stable and locally asymptotically
attracting at every cone point. -/
theorem twoRegionHopfConePos_invariant_and_foliated {m k : ℝ}
    (hk0 : 0 < k) (hkm : k < m) (hm2 : m < 2) :
    (∀ z > 0, ∃ u ∈ twoRegionHopfConePos m k, u 2 = z) ∧
    (∀ t : ℝ, MapsTo (twoRegionFlow m k 0 t)
      (twoRegionHopfConePos m k) (twoRegionHopfConePos m k)) ∧
    (∃ T > 0, ∃ c₁ : Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow (-m) k 1), c₁.IsPrimitive ∧
      T = c₁.minimalPeriod ∧
      ∀ u ∈ twoRegionHopfConePos m k,
        twoRegionFlow m k 0 T u = u ∧
        ∃ w₁ ∈ c₁.support, WithLp.toLp 2 ![u 0, u 1] = u 2 • w₁ ∧
          ‖WithLp.toLp 2 ![u 0, u 1]‖ = u 2 * ‖w₁‖) ∧
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ closure (twoRegionHopfConePos m k) ∧
    (∀ q ∈ twoRegionHopfConePos m k,
      (∀ ε > 0, ∃ δ > 0, ∀ u ∈ Metric.ball q δ, ∀ t ≥ 0,
        Metric.infDist (twoRegionFlow m k 0 t u) (twoRegionHopfConePos m k) < ε) ∧
      (∃ δ > 0, ∀ u ∈ Metric.ball q δ,
        Tendsto (fun t ↦ Metric.infDist (twoRegionFlow m k 0 t u) (twoRegionHopfConePos m k))
          atTop (𝓝 0))) := by
  have hm0 : 0 < m := hk0.trans hkm
  have hk2 : k < 2 := hkm.trans hm2
  obtain ⟨c₁, hc₁_prim, -, _⟩ :=
    Dynamics.existsUnique_primitive_closedOrbit_planarTwoZoneFlow_of_pos_of_add_neg
      (tL := -m) (tR := k) (z₀ := 1) (by linarith) (by linarith) hk0 hk2 (by linarith) one_pos
  have hmem_iff := mem_twoRegionHopfConePos_iff hk0 hkm hm2 c₁
  obtain ⟨hslice, hinv, hfol0, hvert⟩ := hopfCone_common (Or.inl rfl) c₁
    (twoRegionHopfConePos m k) (fun u ↦ by simp [twoRegionHopfConePos])
    (fun u ↦ by simpa only [one_mul] using hmem_iff u)
  obtain ⟨p₁, hp₁_eq⟩ := Flow.ClosedOrbit.mk_surjective c₁
  have hc₁_ne : c₁.support.Nonempty := by
    rw [← hp₁_eq, Flow.ClosedOrbit.support_mk]; exact ⟨p₁.point, Flow.mem_orbit_self _ _⟩
  obtain ⟨R₁, hR₁_pos, hR₁_bound⟩ := norm_bound_closedOrbit_planarTwoZone c₁
  have hstab_attr : ∀ q ∈ twoRegionHopfConePos m k,
      (∀ ε > 0, ∃ δ > 0, ∀ u ∈ Metric.ball q δ, ∀ t ≥ 0,
        Metric.infDist (twoRegionFlow m k 0 t u) (twoRegionHopfConePos m k) < ε) ∧
      (∃ δ > 0, ∀ u ∈ Metric.ball q δ,
        Tendsto (fun t ↦ Metric.infDist (twoRegionFlow m k 0 t u) (twoRegionHopfConePos m k))
          atTop (𝓝 0)) := by
    intro q hq
    obtain ⟨hq2, w_q, hw_q, hq_eq⟩ := (hmem_iff q).1 hq
    obtain ⟨hstab₁, hattr₁⟩ :=
      Dynamics.orbitalAsympStable_closedOrbit_planarTwoZoneFlow_of_pos_of_add_neg
        (tL := -m) (tR := k) (z₀ := 1) (by linarith) (by linarith) hk0 hk2 (by linarith) one_pos c₁
    have hinf_le_slice : ∀ (t : ℝ) (u : EuclideanSpace ℝ (Fin 3)), 0 < u 2 →
        Metric.infDist (twoRegionFlow m k 0 t u) (twoRegionHopfConePos m k) ≤
          u 2 * Metric.infDist (Dynamics.planarTwoZoneFlow (-m) k 1 t
            ((u 2)⁻¹ • WithLp.toLp 2 ![u 0, u 1])) c₁.support := fun t u hu2 ↦ by
      have hu_eq : u = WithLp.toLp 2 ![u 0, u 1, u 2] := by apply euclideanThree_ext <;> simp
      have hfl : twoRegionFlow m k 0 t u = WithLp.toLp 2
          ![(Dynamics.planarTwoZoneFlow (-m) k (u 2) t (WithLp.toLp 2 ![u 0, u 1])).ofLp 0,
            (Dynamics.planarTwoZoneFlow (-m) k (u 2) t (WithLp.toLp 2 ![u 0, u 1])).ofLp 1,
            u 2] := by
        conv_lhs => rw [hu_eq, twoRegionFlow_zero_eq_planarTwoZoneFlow]
      have hsm := Dynamics.planarTwoZoneFlow_smul hu2 (-m) k 1 t
        ((u 2)⁻¹ • WithLp.toLp 2 ![u 0, u 1])
      rw [mul_one, smul_inv_smul₀ hu2.ne'] at hsm
      rw [hfl, hsm]
      refine le_of_forall_pos_lt_add fun η hη ↦ ?_
      obtain ⟨w₁, hw₁_mem, hdist⟩ := (Metric.infDist_lt_iff hc₁_ne).1
        (lt_add_of_pos_right _ (div_pos hη hu2))
      let v : EuclideanSpace ℝ (Fin 3) :=
        WithLp.toLp 2 ![(u 2 • w₁).ofLp 0, (u 2 • w₁).ofLp 1, u 2]
      have hv_mem : v ∈ twoRegionHopfConePos m k := (hmem_iff v).2 ⟨hu2, w₁, hw₁_mem, by
        apply PiLp.ext; intro i; fin_cases i <;> simp [v]⟩
      refine (Metric.infDist_le_dist_of_mem hv_mem).trans_lt ?_
      rw [dist_liftThree_eq, dist_smul₀, Real.norm_of_nonneg hu2.le]
      calc u 2 * dist (Dynamics.planarTwoZoneFlow (-m) k 1 t
              ((u 2)⁻¹ • WithLp.toLp 2 ![u 0, u 1])) w₁
          < u 2 * (Metric.infDist (Dynamics.planarTwoZoneFlow (-m) k 1 t
              ((u 2)⁻¹ • WithLp.toLp 2 ![u 0, u 1])) c₁.support + η / u 2) :=
            mul_lt_mul_of_pos_left hdist hu2
        _ = u 2 * Metric.infDist (Dynamics.planarTwoZoneFlow (-m) k 1 t
              ((u 2)⁻¹ • WithLp.toLp 2 ![u 0, u 1])) c₁.support + η := by
            field_simp [hu2.ne']
    have hinit_dist : ∀ u : EuclideanSpace ℝ (Fin 3), dist u q < q 2 / 2 →
        q 2 / 2 < u 2 ∧ u 2 < 3 * q 2 / 2 ∧
        Metric.infDist ((u 2)⁻¹ • WithLp.toLp 2 ![u 0, u 1]) c₁.support ≤
          (2 / q 2) * (1 + R₁) * dist u q := fun u huq ↦ by
      have hz_diff : |u 2 - q 2| ≤ dist u q := by
        simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (u - q) 2
      have hlo : q 2 / 2 < u 2 := by linarith [(abs_le.1 hz_diff).1]
      have hu2_pos : 0 < u 2 := (half_pos hq2).trans hlo
      have hhi : u 2 < 3 * q 2 / 2 := by linarith [(abs_le.1 hz_diff).2]
      have hle1 : Metric.infDist ((u 2)⁻¹ • WithLp.toLp 2 ![u 0, u 1]) c₁.support ≤
          dist ((u 2)⁻¹ • WithLp.toLp 2 ![u 0, u 1]) w_q := Metric.infDist_le_dist_of_mem hw_q
      have hdist_rw : dist ((u 2)⁻¹ • WithLp.toLp 2 ![u 0, u 1]) w_q =
          (u 2)⁻¹ * dist (WithLp.toLp 2 ![u 0, u 1]) (u 2 • w_q) := by
        have heq : (WithLp.toLp 2 ![u 0, u 1] : EuclideanSpace ℝ (Fin 2)) =
            u 2 • ((u 2)⁻¹ • WithLp.toLp 2 ![u 0, u 1]) := by rw [smul_inv_smul₀ hu2_pos.ne']
        nth_rw 2 [heq]
        rw [dist_smul₀, Real.norm_of_nonneg hu2_pos.le, ← mul_assoc,
          inv_mul_cancel₀ hu2_pos.ne', one_mul]
      have htri : dist (WithLp.toLp 2 ![u 0, u 1]) (u 2 • w_q) ≤ (1 + R₁) * dist u q := by
        calc dist (WithLp.toLp 2 ![u 0, u 1]) (u 2 • w_q)
            ≤ dist (WithLp.toLp 2 ![u 0, u 1]) (q 2 • w_q) +
                dist (q 2 • w_q) (u 2 • w_q) := dist_triangle _ _ _
          _ ≤ dist u q + |q 2 - u 2| * ‖w_q‖ := by
              have hq_pt : q 2 • w_q = WithLp.toLp 2 ![q 0, q 1] := hq_eq
              have h1 := norm_twoSlice_le_three u q
              rw [← hq_pt] at h1
              have h2 : dist (q 2 • w_q) (u 2 • w_q) = |q 2 - u 2| * ‖w_q‖ := by
                rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
              rw [← h2]
              exact add_le_add h1 le_rfl
          _ ≤ dist u q + dist u q * R₁ := by
              rw [abs_sub_comm]
              exact add_le_add le_rfl (mul_le_mul hz_diff (hR₁_bound w_q hw_q)
                (norm_nonneg _) dist_nonneg)
          _ = (1 + R₁) * dist u q := by ring
      have hinv : (u 2)⁻¹ ≤ 2 / q 2 := by
        rw [inv_eq_one_div]
        exact (one_div_le_one_div_of_le (half_pos hq2) hlo.le).trans_eq (by ring)
      refine ⟨hlo, hhi, hle1.trans ?_⟩
      rw [hdist_rw]
      calc (u 2)⁻¹ * dist (WithLp.toLp 2 ![u 0, u 1]) (u 2 • w_q)
          ≤ (2 / q 2) * ((1 + R₁) * dist u q) :=
            mul_le_mul hinv htri dist_nonneg (by positivity)
        _ = (2 / q 2) * (1 + R₁) * dist u q := by ring
    refine ⟨fun ε hε ↦ ?_, ?_⟩
    · obtain ⟨δ₁, hδ₁, hstab⟩ := hstab₁ (ε / (3 * q 2 / 2)) (div_pos hε (by positivity))
      set δ := min (q 2 / 2) (δ₁ * q 2 / (2 * (1 + R₁)))
      refine ⟨δ, lt_min (half_pos hq2) (div_pos (mul_pos hδ₁ hq2) (by positivity)),
        fun u hu t ht ↦ ?_⟩
      rw [Metric.mem_ball] at hu
      obtain ⟨hu_lo, hu_hi, hu_inf⟩ := hinit_dist u (hu.trans_le (min_le_left _ _))
      have hlt_δ₁ : Metric.infDist ((u 2)⁻¹ • WithLp.toLp 2 ![u 0, u 1]) c₁.support < δ₁ := by
        have hlt_rhs : dist u q < δ₁ * q 2 / (2 * (1 + R₁)) := hu.trans_le (min_le_right _ _)
        calc Metric.infDist ((u 2)⁻¹ • WithLp.toLp 2 ![u 0, u 1]) c₁.support
            ≤ (2 / q 2) * (1 + R₁) * dist u q := hu_inf
          _ < (2 / q 2) * (1 + R₁) * (δ₁ * q 2 / (2 * (1 + R₁))) :=
              mul_lt_mul_of_pos_left hlt_rhs (by positivity)
          _ = δ₁ := by field_simp [hq2.ne', show (1 + R₁) ≠ 0 by positivity]
      have hst := hstab _ hlt_δ₁ t ht
      refine (hinf_le_slice t u ((half_pos hq2).trans hu_lo)).trans_lt ?_
      calc u 2 * Metric.infDist (Dynamics.planarTwoZoneFlow (-m) k 1 t
              ((u 2)⁻¹ • WithLp.toLp 2 ![u 0, u 1])) c₁.support
          < (3 * q 2 / 2) * (ε / (3 * q 2 / 2)) :=
            mul_lt_mul' hu_hi.le hst Metric.infDist_nonneg (by positivity)
        _ = ε := by field_simp [hq2.ne']
    · obtain ⟨δ₁, hδ₁, hattr⟩ := hattr₁
      set δ := min (q 2 / 2) (δ₁ * q 2 / (2 * (1 + R₁)))
      refine ⟨δ, lt_min (half_pos hq2) (div_pos (mul_pos hδ₁ hq2) (by positivity)), fun u hu ↦ ?_⟩
      rw [Metric.mem_ball] at hu
      obtain ⟨hu_lo, _, hu_inf⟩ := hinit_dist u (hu.trans_le (min_le_left _ _))
      have hlt_δ₁ : Metric.infDist ((u 2)⁻¹ • WithLp.toLp 2 ![u 0, u 1]) c₁.support < δ₁ := by
        have hlt_rhs : dist u q < δ₁ * q 2 / (2 * (1 + R₁)) := hu.trans_le (min_le_right _ _)
        calc Metric.infDist ((u 2)⁻¹ • WithLp.toLp 2 ![u 0, u 1]) c₁.support
            ≤ (2 / q 2) * (1 + R₁) * dist u q := hu_inf
          _ < (2 / q 2) * (1 + R₁) * (δ₁ * q 2 / (2 * (1 + R₁))) :=
              mul_lt_mul_of_pos_left hlt_rhs (by positivity)
          _ = δ₁ := by field_simp [hq2.ne', show (1 + R₁) ≠ 0 by positivity]
      have hlim := (hattr _ hlt_δ₁).const_mul (u 2)
      rw [mul_zero] at hlim
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ ↦ Metric.infDist_nonneg) fun t ↦ hinf_le_slice t u ((half_pos hq2).trans hu_lo)
  refine ⟨fun z hz ↦ hslice z (by linarith), hinv, ?_, hvert, hstab_attr⟩
  obtain ⟨T, hT, hT_eq, hfol_all⟩ := hfol0
  refine ⟨T, hT, c₁, hc₁_prim, hT_eq, fun u hu ↦ ?_⟩
  simpa only [one_mul] using hfol_all u hu

/-- Lemma 1 (`\label{lema:inv.sets.2r}`, subcritical `0 < m < k < 2`): `twoRegionHopfConeNeg`
is nonempty on every `z < 0` slice, flow-invariant under `twoRegionFlow m k 0`, foliated by
periodic orbits of constant period `T₁ = c₁.minimalPeriod` with horizontal amplitude scaling
linearly with `-z > 0`, has vertex at `0`, and is 3D orbitally unstable with unbounded escape
both uniformly and near every cone point. -/
theorem twoRegionHopfConeNeg_invariant_and_foliated {m k : ℝ}
    (hm0 : 0 < m) (hmk : m < k) (hk2 : k < 2) :
    (∀ z < 0, ∃ u ∈ twoRegionHopfConeNeg m k, u 2 = z) ∧
    (∀ t : ℝ, MapsTo (twoRegionFlow m k 0 t)
      (twoRegionHopfConeNeg m k) (twoRegionHopfConeNeg m k)) ∧
    (∃ T > 0, ∃ c₁ : Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow (-m) k (-1)), c₁.IsPrimitive ∧
      T = c₁.minimalPeriod ∧
      ∀ u ∈ twoRegionHopfConeNeg m k,
        twoRegionFlow m k 0 T u = u ∧
        ∃ w₁ ∈ c₁.support, WithLp.toLp 2 ![u 0, u 1] = (-u 2) • w₁ ∧
          ‖WithLp.toLp 2 ![u 0, u 1]‖ = (-u 2) * ‖w₁‖) ∧
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ closure (twoRegionHopfConeNeg m k) ∧
    (∀ δ > 0, ∀ M > 0, ∃ u : EuclideanSpace ℝ (Fin 3),
      Metric.infDist u (twoRegionHopfConeNeg m k) < δ ∧
      ∃ t > 0, M ≤ Metric.infDist (twoRegionFlow m k 0 t u) (twoRegionHopfConeNeg m k)) ∧
    (∀ q ∈ twoRegionHopfConeNeg m k, ∀ M > 0, ∀ δ > 0,
      ∃ u ∈ Metric.ball q δ, ∃ t > 0,
        M ≤ Metric.infDist (twoRegionFlow m k 0 t u) (twoRegionHopfConeNeg m k)) := by
  have hm2 : m < 2 := hmk.trans hk2
  have hk0 : 0 < k := hm0.trans hmk
  obtain ⟨c₁, hc₁_prim, -, _⟩ :=
    Dynamics.existsUnique_primitive_closedOrbit_planarTwoZoneFlow_of_neg_of_add_pos
      (tL := -m) (tR := k) (z₀ := -1) (by linarith) (by linarith) hk0 hk2 (by linarith)
      (by norm_num)
  have hmem_iff := mem_twoRegionHopfConeNeg_iff hm0 hmk hk2 c₁
  obtain ⟨hslice, hinv, hfol0, hvert⟩ := hopfCone_common (Or.inr rfl) c₁
    (twoRegionHopfConeNeg m k) (fun u ↦ by simp [twoRegionHopfConeNeg])
    (fun u ↦ by simpa only [neg_one_mul, neg_pos] using hmem_iff u)
  obtain ⟨R₁, hR₁_pos, hR₁_bound⟩ := norm_bound_closedOrbit_planarTwoZone c₁
  have hcone_ne : (twoRegionHopfConeNeg m k).Nonempty := by
    obtain ⟨u, hu, _⟩ := hslice (-1) (by norm_num); exact ⟨u, hu⟩
  have hlocal_unstab : ∀ q ∈ twoRegionHopfConeNeg m k, ∀ M > 0, ∀ δ > 0,
      ∃ u ∈ Metric.ball q δ, ∃ t > 0,
        M ≤ Metric.infDist (twoRegionFlow m k 0 t u) (twoRegionHopfConeNeg m k) := by
    intro q hq M hM δ hδ
    have hq_mem : q ∈ twoRegionHopfConeNeg m k := hq
    obtain ⟨hq2, p_z, hp_z⟩ := hq
    let φ := Dynamics.planarTwoZoneFlow (-m) k (q 2)
    let q_xy : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![q 0, q 1]
    let c_z := Flow.ClosedOrbit.mk p_z
    obtain ⟨hunstab, _⟩ :=
      Dynamics.orbitalUnstable_closedOrbit_planarTwoZoneFlow_of_neg_of_add_pos
        (tL := -m) (tR := k) (z₀ := q 2) (by linarith) (by linarith) hk0 hk2 (by linarith) hq2 c_z
    set L := max |-m| |k| + 2
    have hL_nn : 0 ≤ L := by dsimp [L]; positivity
    set δ₂ := δ / Real.exp (L * p_z.period)
    have hδ₂ : 0 < δ₂ := div_pos hδ (Real.exp_pos _)
    set M₂ := M + (|q 2| + M) * R₁ + |q 2| * R₁
    have hM₂ : 0 < M₂ := by positivity
    obtain ⟨w', hw'_dist, t, ht_pos, hw'_esc⟩ := hunstab δ₂ hδ₂ M₂ hM₂
    have hcz_ne : c_z.support.Nonempty := ⟨p_z.point, by
      rw [Flow.ClosedOrbit.support_mk]; exact Flow.mem_orbit_self _ _⟩
    obtain ⟨γ, hγ_mem, hγ_dist⟩ := (Metric.infDist_lt_iff hcz_ne).1 hw'_dist
    rw [Flow.ClosedOrbit.support_mk, ← hp_z] at hγ_mem
    obtain ⟨τ_raw, hτ_eq⟩ := (Flow.mem_orbit_iff φ).1 hγ_mem
    set s : ℝ := Int.fract (τ_raw / p_z.period) * p_z.period
    have hs_nn : 0 ≤ s := mul_nonneg (Int.fract_nonneg _) p_z.period_pos.le
    have hs_le : s ≤ p_z.period :=
      mul_le_of_le_one_left p_z.period_pos.le (Int.fract_lt_one _).le
    have hγ_s : φ s q_xy = γ := by
      have hdecomp : τ_raw = s + (⌊τ_raw / p_z.period⌋ : ℤ) • p_z.period := by
        simp only [s, Int.fract, zsmul_eq_mul, sub_mul, div_mul_cancel₀ _ p_z.period_pos.ne',
          sub_add_cancel]
      rw [← hτ_eq, hdecomp, Flow.map_add]
      dsimp only [q_xy]
      rw [hp_z, flow_zsmul_fix φ p_z.apply_period]
    let w₀ := φ (-s) w'
    let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![w₀.ofLp 0, w₀.ofLp 1, q 2]
    have hu_ball : u ∈ Metric.ball q δ := by
      rw [Metric.mem_ball]
      have hq_lift : q = WithLp.toLp 2 ![q_xy.ofLp 0, q_xy.ofLp 1, q 2] := by
        apply euclideanThree_ext <;> simp [q_xy]
      rw [hq_lift, dist_liftThree_eq]
      have hq_back : φ (-s) γ = q_xy := by
        rw [← hγ_s, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
      have hd := Dynamics.dist_planarTwoZoneFlow_le (-m) k (q 2) (-s) w' γ
      rw [hq_back, abs_neg s, abs_of_nonneg hs_nn] at hd
      have hexp : Real.exp (L * s) ≤ Real.exp (L * p_z.period) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs_le hL_nn)
      calc dist w₀ q_xy ≤ Real.exp (L * p_z.period) * dist w' γ :=
            hd.trans (mul_le_mul_of_nonneg_right hexp dist_nonneg)
        _ < Real.exp (L * p_z.period) * δ₂ := mul_lt_mul_of_pos_left hγ_dist (Real.exp_pos _)
        _ = δ := by dsimp [δ₂]; field_simp [(Real.exp_pos _).ne']
    have hflow_st : twoRegionFlow m k 0 (s + t) u =
        WithLp.toLp 2 ![(φ t w').ofLp 0, (φ t w').ofLp 1, q 2] := by
      have hw₀_eq : (WithLp.toLp 2 ![w₀.ofLp 0, w₀.ofLp 1] : EuclideanSpace ℝ (Fin 2)) = w₀ := by
        apply PiLp.ext; intro i; fin_cases i <;> simp
      have hfl : twoRegionFlow m k 0 (s + t) u =
          WithLp.toLp 2 ![(φ (s + t) w₀).ofLp 0, (φ (s + t) w₀).ofLp 1, q 2] := by
        have hbase := twoRegionFlow_zero_eq_planarTwoZoneFlow m k
          (w₀.ofLp 0) (w₀.ofLp 1) (q 2) (s + t)
        simpa only [u, φ, hw₀_eq] using hbase
      have hs0 : φ s (φ (-s) w') = w' := by
        rw [← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]
      have hst_eq : φ (s + t) w₀ = φ t w' := by
        dsimp only [w₀]; rw [add_comm s t, Flow.map_add, hs0]
      rw [hfl, hst_eq]
    have hq_norm : ‖q_xy‖ ≤ |q 2| * R₁ := by
      obtain ⟨-, w₁, hw₁, hq_w₁⟩ := (hmem_iff q).1 hq_mem
      dsimp only at hq_w₁
      have hq_eq' : q_xy = (-q 2) • w₁ := hq_w₁.symm
      rw [hq_eq', norm_smul, Real.norm_of_nonneg (neg_pos.2 hq2).le, abs_of_neg hq2]
      exact mul_le_mul_of_nonneg_left (hR₁_bound w₁ hw₁) (neg_pos.2 hq2).le
    have hnorm_esc : M + (|q 2| + M) * R₁ ≤ ‖φ t w'‖ := by
      have hle := Metric.infDist_le_dist_of_mem (s := c_z.support) (x := φ t w') (by
        rw [Flow.ClosedOrbit.support_mk, ← hp_z]; exact Flow.mem_orbit_self _ _)
      have htri : dist (φ t w') q_xy ≤ ‖φ t w'‖ + ‖q_xy‖ := by
        rw [dist_eq_norm]; exact norm_sub_le _ _
      linarith
    refine ⟨u, hu_ball, s + t, add_pos_of_nonneg_of_pos hs_nn ht_pos, ?_⟩
    rw [hflow_st]
    refine (Metric.le_infDist hcone_ne).2 fun p hp ↦ ?_
    obtain ⟨hp2, w₁, hw₁, hp_w₁⟩ := (hmem_iff p).1 hp
    by_cases hz_gap : M ≤ |q 2 - p 2|
    · have hz_le : |q 2 - p 2| ≤
          dist (WithLp.toLp 2 ![(φ t w').ofLp 0, (φ t w').ofLp 1, q 2]) p := by
        rw [dist_eq_norm]
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (WithLp.toLp 2 ![(φ t w').ofLp 0, (φ t w').ofLp 1, q 2] - p) 2
      exact hz_gap.trans hz_le
    · rw [not_le] at hz_gap
      have hp_abs : -p 2 ≤ |q 2| + M := by
        have htri := abs_sub_abs_le_abs_sub (p 2) (q 2)
        rw [abs_sub_comm] at htri
        have h1 : |p 2| ≤ |q 2| + M := by linarith
        rwa [abs_of_neg hp2] at h1
      have hp_xy_norm : ‖(WithLp.toLp 2 ![p 0, p 1] : EuclideanSpace ℝ (Fin 2))‖ ≤
          (|q 2| + M) * R₁ := by
        dsimp only at hp_w₁
        rw [← hp_w₁, norm_smul, Real.norm_of_nonneg (neg_pos.2 hp2).le]
        exact mul_le_mul hp_abs (hR₁_bound w₁ hw₁) (norm_nonneg _) (by positivity)
      have hxy_le : ‖φ t w' - WithLp.toLp 2 ![p 0, p 1]‖ ≤
          dist (WithLp.toLp 2 ![(φ t w').ofLp 0, (φ t w').ofLp 1, q 2]) p := by
        have h1 := norm_twoSlice_le_three
          (WithLp.toLp 2 ![(φ t w').ofLp 0, (φ t w').ofLp 1, q 2]) p
        rw [dist_eq_norm] at h1
        have h2 : (WithLp.toLp 2 ![
            (WithLp.toLp 2 ![(φ t w').ofLp 0, (φ t w').ofLp 1, q 2]).ofLp 0,
            (WithLp.toLp 2 ![(φ t w').ofLp 0, (φ t w').ofLp 1, q 2]).ofLp 1] :
            EuclideanSpace ℝ (Fin 2)) = φ t w' := by
          apply PiLp.ext; intro i; fin_cases i <;> simp
        rwa [h2] at h1
      have hrev : ‖φ t w'‖ - ‖(WithLp.toLp 2 ![p 0, p 1] : EuclideanSpace ℝ (Fin 2))‖ ≤
          ‖φ t w' - WithLp.toLp 2 ![p 0, p 1]‖ := norm_sub_norm_le _ _
      linarith
  refine ⟨fun z hz ↦ hslice z (by linarith), hinv, ?_, hvert, fun δ hδ M hM ↦ ?_, hlocal_unstab⟩
  · obtain ⟨T, hT, hT_eq, hfol_all⟩ := hfol0
    refine ⟨T, hT, c₁, hc₁_prim, hT_eq, fun u hu ↦ ?_⟩
    simpa only [neg_one_mul] using hfol_all u hu
  · obtain ⟨q, hq⟩ := hcone_ne
    obtain ⟨u, hu_ball, t, ht_pos, hinf_esc⟩ := hlocal_unstab q hq M hM δ hδ
    exact ⟨u, (Metric.infDist_le_dist_of_mem hq).trans_lt (Metric.mem_ball.1 hu_ball), t, ht_pos,
      hinf_esc⟩

/-- Center-focus stability/instability on `{z = 0}` at `ε = 0`:
when `0 < k < m < 2`, `z = 0` has no periodic orbits, the origin is globally Lyapunov stable
and attracting; when `0 < m < k < 2`, `z = 0` has no periodic orbits and every nonzero state
diverges to `∞` (origin is repelling). -/
theorem twoRegionFastZeroSlice_no_periodic {m k : ℝ}
    (hm0 : 0 < m) (hm2 : m < 2) (hk0 : 0 < k) (hk2 : k < 2) (hmk : m ≠ k) :
    IsEmpty (Flow.ClosedOrbit (Dynamics.planarTwoZoneFlow (-m) k 0)) ∧
    (k < m →
      (∀ y : ℝ, 0 < y →
        Tendsto (fun n : ℕ ↦
          Dynamics.planarTwoZoneFlow (-m) k 0
            (n • (Real.pi / Dynamics.focusFreq (-m) + Real.pi / Dynamics.focusFreq k))
            (WithLp.toLp 2 ![0, y]))
          atTop (𝓝 0)) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ < δ →
        ∀ t ≥ 0, ‖Dynamics.planarTwoZoneFlow (-m) k 0 t w‖ < ε) ∧
      (∀ w : EuclideanSpace ℝ (Fin 2),
        Tendsto (fun t ↦ Dynamics.planarTwoZoneFlow (-m) k 0 t w) atTop (𝓝 0))) ∧
    (m < k →
      (∀ {w : EuclideanSpace ℝ (Fin 2)}, w ≠ 0 →
        Tendsto (fun t ↦ ‖Dynamics.planarTwoZoneFlow (-m) k 0 t w‖) atTop atTop) ∧
      (∀ δ > 0, ∀ M > 0, ∃ w : EuclideanSpace ℝ (Fin 2), ‖w‖ < δ ∧
        ∃ t > 0, M ≤ ‖Dynamics.planarTwoZoneFlow (-m) k 0 t w‖)) := by
  have hm_abs : |-m| < 2 := by rw [abs_neg]; exact abs_lt_two_of_pos_lt_two hm0 hm2
  have hk_abs : |k| < 2 := abs_lt_two_of_pos_lt_two hk0 hk2
  refine ⟨?_, fun hkm ↦ ⟨fun y hy ↦ ?_, ?_⟩, fun hmk' ↦ ?_⟩
  · rcases lt_or_gt_of_ne hmk with hlt | hgt
    · exact Dynamics.isEmpty_closedOrbit_planarTwoZoneFlow_zero_of_add_pos
        hm_abs hk_abs (by linarith)
    · exact Dynamics.isEmpty_closedOrbit_planarTwoZoneFlow_zero_of_add_neg
        hm_abs hk_abs (by linarith)
  · exact Dynamics.tendsto_planarTwoZoneFlow_zero_nsmul_of_add_neg hm_abs hk_abs (by linarith) hy
  · exact Dynamics.tendsto_planarTwoZoneFlow_zero_of_add_neg hm_abs hk_abs (by linarith)
  · exact Dynamics.tendsto_norm_planarTwoZoneFlow_zero_of_add_pos hm_abs hk_abs (by linarith)

/-! ### 3. Appendix A explicit zone solutions (`\eqref{eq:xL}` and `\eqref{eq:xR}`) -/

/-- Explicit local trajectory `\eqref{eq:xL}` in `{x ≤ 0}` through `p = (x₀, y₀, z₀)`. -/
@[expose] noncomputable def twoRegionSolL (m ε t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let zt := p 2 + ε * t; let aL := p 0 - p 2 + m * ε; let cL := m * (p 2 - m * ε) + (p 1 + ε)
  let bL := (-m * (p 2 - m * ε + p 0) - 2 * (p 1 + ε)) / Real.sqrt (4 - m ^ 2)
  let dL := (m ^ 2 * (p 2 - m * ε) + m * (p 1 + ε) + 2 * (p 0 - p 2 + m * ε)) /
    Real.sqrt (4 - m ^ 2)
  WithLp.toLp 2
    ![zt - m * ε + Real.exp (-m / 2 * t) *
        (aL * Real.cos (Dynamics.focusFreq m * t) + bL * Real.sin (Dynamics.focusFreq m * t)),
      -m * (zt - m * ε) - ε + Real.exp (-m / 2 * t) *
        (cL * Real.cos (Dynamics.focusFreq m * t) + dL * Real.sin (Dynamics.focusFreq m * t)),
      zt]

/-- Explicit local trajectory `\eqref{eq:xR}` in `{x ≥ 0}` through `p = (x₀, y₀, z₀)`. -/
@[expose] noncomputable def twoRegionSolR (k ε t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let zt := p 2 + ε * t; let aR := p 0 - p 2 - k * ε; let cR := -k * (p 2 + k * ε) + (p 1 + ε)
  let bR := (k * (p 2 + k * ε + p 0) - 2 * (p 1 + ε)) / Real.sqrt (4 - k ^ 2)
  let dR := (k ^ 2 * (p 2 + k * ε) - k * (p 1 + ε) + 2 * (p 0 - p 2 - k * ε)) /
    Real.sqrt (4 - k ^ 2)
  WithLp.toLp 2
    ![zt + k * ε + Real.exp (k / 2 * t) *
        (aR * Real.cos (Dynamics.focusFreq k * t) + bR * Real.sin (Dynamics.focusFreq k * t)),
      k * (zt + k * ε) - ε + Real.exp (k / 2 * t) *
        (cR * Real.cos (Dynamics.focusFreq k * t) + dR * Real.sin (Dynamics.focusFreq k * t)),
      zt]

@[simp] private theorem twoRegionSolL_apply_zero (m ε t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (twoRegionSolL m ε t p) 0 =
      p 2 + ε * t - m * ε + Real.exp (-m / 2 * t) *
        ((p 0 - p 2 + m * ε) * Real.cos (Dynamics.focusFreq m * t) +
          ((-m * (p 2 - m * ε + p 0) - 2 * (p 1 + ε)) / Real.sqrt (4 - m ^ 2)) *
            Real.sin (Dynamics.focusFreq m * t)) := rfl

@[simp] private theorem twoRegionSolL_apply_one (m ε t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (twoRegionSolL m ε t p) 1 =
      -m * (p 2 + ε * t - m * ε) - ε + Real.exp (-m / 2 * t) *
        ((m * (p 2 - m * ε) + (p 1 + ε)) * Real.cos (Dynamics.focusFreq m * t) +
          ((m ^ 2 * (p 2 - m * ε) + m * (p 1 + ε) + 2 * (p 0 - p 2 + m * ε)) /
            Real.sqrt (4 - m ^ 2)) * Real.sin (Dynamics.focusFreq m * t)) := rfl

@[simp] private theorem twoRegionSolL_apply_two (m ε t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (twoRegionSolL m ε t p) 2 = p 2 + ε * t := rfl

@[simp] private theorem twoRegionSolR_apply_zero (k ε t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (twoRegionSolR k ε t p) 0 =
      p 2 + ε * t + k * ε + Real.exp (k / 2 * t) *
        ((p 0 - p 2 - k * ε) * Real.cos (Dynamics.focusFreq k * t) +
          ((k * (p 2 + k * ε + p 0) - 2 * (p 1 + ε)) / Real.sqrt (4 - k ^ 2)) *
            Real.sin (Dynamics.focusFreq k * t)) := rfl

@[simp] private theorem twoRegionSolR_apply_one (k ε t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (twoRegionSolR k ε t p) 1 =
      k * (p 2 + ε * t + k * ε) - ε + Real.exp (k / 2 * t) *
        ((-k * (p 2 + k * ε) + (p 1 + ε)) * Real.cos (Dynamics.focusFreq k * t) +
          ((k ^ 2 * (p 2 + k * ε) - k * (p 1 + ε) + 2 * (p 0 - p 2 - k * ε)) /
            Real.sqrt (4 - k ^ 2)) * Real.sin (Dynamics.focusFreq k * t)) := rfl

@[simp] private theorem twoRegionSolR_apply_two (k ε t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (twoRegionSolR k ε t p) 2 = p 2 + ε * t := rfl

private theorem twoRegionSolL_eq_twoRegionSolR_neg (m ε t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    twoRegionSolL m ε t p = twoRegionSolR (-m) ε t p := by
  have h4 : 4 - (-m) ^ 2 = 4 - m ^ 2 := by ring
  apply euclideanThree_ext
  · simp only [twoRegionSolL_apply_zero, twoRegionSolR_apply_zero, Dynamics.focusFreq_neg, h4]
    congr 1; · ring
    (congr 1; ring)
  · simp only [twoRegionSolL_apply_one, twoRegionSolR_apply_one, Dynamics.focusFreq_neg, h4]
    congr 1; · ring
    (congr 1; ring)
  · simp

/-- Initial condition `twoRegionSolL m ε 0 p = p`. -/
@[simp, grind =]
theorem twoRegionSolL_zero (m ε : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    twoRegionSolL m ε 0 p = p := by
  apply euclideanThree_ext
  · simp
  · simp; ring
  · simp

/-- Initial condition `twoRegionSolR k ε 0 p = p`. -/
@[simp, grind =]
theorem twoRegionSolR_zero (k ε : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    twoRegionSolR k ε 0 p = p := by
  apply euclideanThree_ext
  · simp
  · simp; ring
  · simp

private theorem hasDerivAt_twoRegionSolR_of_abs_lt_two {k : ℝ} (hk : |k| < 2)
    (ε : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun s ↦ twoRegionSolR k ε s p)
      (WithLp.toLp 2
        ![k * (twoRegionSolR k ε t p) 0 - (twoRegionSolR k ε t p) 1,
          (twoRegionSolR k ε t p) 0 - (twoRegionSolR k ε t p) 2, ε]) t := by
  have hΔ : 0 < 4 - k ^ 2 := by
    have hsq : k ^ 2 < 2 ^ 2 := sq_lt_sq.2 (by simpa using hk); linarith
  set D := Real.sqrt (4 - k ^ 2)
  have hsq : D ^ 2 = 4 - k ^ 2 := Real.sq_sqrt hΔ.le
  have hsqrt_ne : D ≠ 0 := (Real.sqrt_pos.2 hΔ).ne'
  set ξ := Dynamics.focusFreq k
  have hξ_def : ξ = D / 2 := Dynamics.focusFreq_def k
  set aR := p 0 - p 2 - k * ε; set cR := -k * (p 2 + k * ε) + (p 1 + ε)
  set bR := (k * (p 2 + k * ε + p 0) - 2 * (p 1 + ε)) / D
  set dR := (k ^ 2 * (p 2 + k * ε) - k * (p 1 + ε) + 2 * (p 0 - p 2 - k * ε)) / D
  set c := Real.cos (ξ * t); set sn := Real.sin (ξ * t); set e := Real.exp (k / 2 * t)
  have hz : HasDerivAt (fun s ↦ p 2 + ε * s) ε t := by
    simpa using ((hasDerivAt_id t).const_mul ε).const_add (p 2)
  have hx : HasDerivAt (fun s ↦ (twoRegionSolR k ε s p) 0)
      (k * (twoRegionSolR k ε t p) 0 - (twoRegionSolR k ε t p) 1) t := by
    refine ((hz.add_const (k * ε)).add (hasDerivAt_exp_osc (k / 2) ξ aR bR t)).congr_deriv ?_
    rw [twoRegionSolR_apply_zero, twoRegionSolR_apply_one]
    change ε + e * ((k / 2 * aR + ξ * bR) * c + (k / 2 * bR - ξ * aR) * sn) =
      k * (p 2 + ε * t + k * ε + e * (aR * c + bR * sn)) -
        (k * (p 2 + ε * t + k * ε) - ε + e * (cR * c + dR * sn))
    rw [hξ_def]; simp only [aR, bR, cR, dR]; field_simp [hsqrt_ne]
    linear_combination -e * (p 0 - p 2 - k * ε) * sn * hsq
  have hy : HasDerivAt (fun s ↦ (twoRegionSolR k ε s p) 1)
      ((twoRegionSolR k ε t p) 0 - (twoRegionSolR k ε t p) 2) t := by
    refine ((((hz.add_const (k * ε)).const_mul k).sub_const ε).add
      (hasDerivAt_exp_osc (k / 2) ξ cR dR t)).congr_deriv ?_
    rw [twoRegionSolR_apply_zero, twoRegionSolR_apply_two]
    change k * ε + e * ((k / 2 * cR + ξ * dR) * c + (k / 2 * dR - ξ * cR) * sn) =
      (p 2 + ε * t + k * ε + e * (aR * c + bR * sn)) - (p 2 + ε * t)
    rw [hξ_def]; simp only [aR, bR, cR, dR]; field_simp [hsqrt_ne]
    linear_combination -e * (-k * (p 2 + k * ε) + (p 1 + ε)) * sn * hsq
  have hcurve : (fun s ↦ twoRegionSolR k ε s p) =
      (fun s ↦ WithLp.toLp 2
        ![(twoRegionSolR k ε s p) 0, (twoRegionSolR k ε s p) 1, p 2 + ε * s]) := by
    funext s; apply euclideanThree_ext <;> simp
  rw [hcurve]; exact hasDerivAt_toLp_three hx hy hz

/-- Exact ODE verification for `twoRegionSolL` (`\eqref{eq:xL}`): for `0 < m < 2`, `twoRegionSolL`
solves `(x, y, z) ↦ (-m x - y, x - z, ε)` at every `t ∈ ℝ`. -/
theorem hasDerivAt_twoRegionSolL {m : ℝ} (hm0 : 0 < m) (hm2 : m < 2)
    (ε : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun s ↦ twoRegionSolL m ε s p)
      (WithLp.toLp 2
        ![-m * (twoRegionSolL m ε t p) 0 - (twoRegionSolL m ε t p) 1,
          (twoRegionSolL m ε t p) 0 - (twoRegionSolL m ε t p) 2, ε]) t := by
  have hm_abs : |-m| < 2 := by rw [abs_neg]; exact abs_lt_two_of_pos_lt_two hm0 hm2
  rw [show (fun s ↦ twoRegionSolL m ε s p) = (fun s ↦ twoRegionSolR (-m) ε s p) from
    funext fun s ↦ twoRegionSolL_eq_twoRegionSolR_neg m ε s p, twoRegionSolL_eq_twoRegionSolR_neg]
  exact hasDerivAt_twoRegionSolR_of_abs_lt_two hm_abs ε p t

/-- Exact ODE verification for `twoRegionSolR` (`\eqref{eq:xR}`): for `0 < k < 2`, `twoRegionSolR`
solves `(x, y, z) ↦ (k x - y, x - z, ε)` at every `t ∈ ℝ`. -/
theorem hasDerivAt_twoRegionSolR {k : ℝ} (hk0 : 0 < k) (hk2 : k < 2)
    (ε : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun s ↦ twoRegionSolR k ε s p)
      (WithLp.toLp 2
        ![k * (twoRegionSolR k ε t p) 0 - (twoRegionSolR k ε t p) 1,
          (twoRegionSolR k ε t p) 0 - (twoRegionSolR k ε t p) 2, ε]) t :=
  hasDerivAt_twoRegionSolR_of_abs_lt_two (abs_lt_two_of_pos_lt_two hk0 hk2) ε p t

/-- Zone-wise agreement between `twoRegionFlow m k ε` and `twoRegionSolL m ε` whenever
`twoRegionSolL m ε s p` stays in `{x ≤ 0}` across `Set.uIcc 0 t`. -/
theorem twoRegionFlow_eq_twoRegionSolL_of_mem {m k ε t : ℝ} (hm0 : 0 < m) (hm2 : m < 2)
    {p : EuclideanSpace ℝ (Fin 3)}
    (hmem : ∀ s ∈ Set.uIcc 0 t, (twoRegionSolL m ε s p) 0 ≤ 0) :
    twoRegionFlow m k ε t p = twoRegionSolL m ε t p := by
  have hwv : EqOn (fun u : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![-m * u 0 - u 1, u 0 - u 2, ε])
      (twoRegionVec m k ε) { u | u 0 ≤ 0 } := fun u hu ↦ by
    apply euclideanThree_ext <;> simp [twoRegionVec, twoRegionMap_of_nonpos hu]
  simpa [twoRegionFlow_def] using (Dynamics.eq_flowOfLipschitz_apply_of_hasDerivAt_of_mem_zone
    (lipschitzWith_twoRegionVec m k ε) hwv (fun s _ ↦ hasDerivAt_twoRegionSolL hm0 hm2 ε p s)
    hmem).symm

/-- Zone-wise agreement between `twoRegionFlow m k ε` and `twoRegionSolR k ε` whenever
`twoRegionSolR k ε s p` stays in `{0 ≤ x}` across `Set.uIcc 0 t`. -/
theorem twoRegionFlow_eq_twoRegionSolR_of_mem {m k ε t : ℝ} (hk0 : 0 < k) (hk2 : k < 2)
    {p : EuclideanSpace ℝ (Fin 3)}
    (hmem : ∀ s ∈ Set.uIcc 0 t, 0 ≤ (twoRegionSolR k ε s p) 0) :
    twoRegionFlow m k ε t p = twoRegionSolR k ε t p := by
  have hwv : EqOn (fun u : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![k * u 0 - u 1, u 0 - u 2, ε])
      (twoRegionVec m k ε) { u | 0 ≤ u 0 } := fun u hu ↦ by
    apply euclideanThree_ext <;> simp [twoRegionVec, twoRegionMap_of_nonneg hu]
  simpa [twoRegionFlow_def] using (Dynamics.eq_flowOfLipschitz_apply_of_hasDerivAt_of_mem_zone
    (lipschitzWith_twoRegionVec m k ε) hwv (fun s _ ↦ hasDerivAt_twoRegionSolR hk0 hk2 ε p s)
    hmem).symm

end Papers.arxiv_2111_12416
