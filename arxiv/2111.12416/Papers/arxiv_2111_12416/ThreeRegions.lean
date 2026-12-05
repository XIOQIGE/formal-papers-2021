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
public import PaperLib.Dynamics.PiecewiseLinear.Lienard

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Three-Region Piecewise-Linear Slow-Fast System and Slow-Manifold Connection

Formalization of Section 3 (`\label{sec.3regimes}`, Lemma 3, Remark 1) and Appendix A
(`\eqref{eq:xC}`) of Penalva, Desroches, Teruel, and Vich (`arXiv:2111.12416v1`) under standard
Lean axioms (see `Papers.arxiv_2111_12416.ThreeRegionsDelay` for Theorem 2 and Lemma 4,
and `Papers.arxiv_2111_12416.ThreeRegionsHopf` for Lemma 5):

* `\eqref{eq:f.3pw}`–`\eqref{eq:l.n}` & lines 369–373: `threeRegionMap`, `threeRegionSlope`,
  `threeRegionIntercept`, `threeRegionVec`, `threeRegionFlow`, `threeRegionSlowAttracting`,
  `threeRegionSlowRepelling`, `threeRegionSlowCentral`, `threeRegionPointA`, `threeRegionPointR`.
* Appendix A `\eqref{eq:xC}` (lines 963–980): `threeRegionSolC`, `hasDerivAt_threeRegionSolC`,
  `threeRegionFlow_eq_threeRegionSolC_of_mem`.
* Lemma 3 (`\label{lema:m.k}`, `\eqref{eq:connect_cond1}`–`\eqref{eq:t}`): `connParamA`,
  `connSlopeK`, `connSlopeM`, `connFlightTime`, `lemma_mk_connection`.
* Remark 1 (lines 432–447): `remark_centered_params`, `connSlopeMapDet`,
  `connSlopeMap_hasStrictFDerivAt_and_det`.

## Formalization Notes

In Remark 1 (`PDTV.tex`, lines 437–439), the printed Jacobian expression omits the positive
scaling prefactor `(\mu - \rho) / (\varepsilon \mu^2 \sqrt{A})` relative to the exact determinant
`connSlopeMapDet` (`connSlopeMap_hasStrictFDerivAt_and_det`). See
`README.md#formalization-notes`.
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
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs, add_assoc]

private theorem hasDerivAt_toLp_three {f g h : ℝ → ℝ} {f' g' h' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 ![f s, g s, h s] : EuclideanSpace ℝ (Fin 3)))
      (WithLp.toLp 2 ![f', g', h']) t := by
  have heq : ∀ a b c : ℝ, (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)) =
      a • PiLp.single 2 0 1 + b • PiLp.single 2 1 1 + c • PiLp.single 2 2 1 :=
    fun _ _ _ ↦ by apply euclideanThree_ext <;> simp
  simp_rw [heq]; exact ((hf.smul_const _).add (hg.smul_const _)).add (hh.smul_const _)

private theorem hasDerivAt_exp_osc (α ξ A B t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (α * s) * (A * Real.cos (ξ * s) + B * Real.sin (ξ * s)))
      (Real.exp (α * t) *
        ((α * A + ξ * B) * Real.cos (ξ * t) + (α * B - ξ * A) * Real.sin (ξ * t))) t :=
  (((hasDerivAt_id t).const_mul α).exp.mul ((((hasDerivAt_id t).const_mul ξ).cos.const_mul A).add
    (((hasDerivAt_id t).const_mul ξ).sin.const_mul B))).congr_deriv (by dsimp; ring)

/-! ### 1. Three-region 3D PWL system (`\eqref{eq:f.3pw}`–`\eqref{eq:l.n}`) & slow manifolds -/

/-- Continuous three-zone piecewise-linear scalar nullcline `\eqref{eq:f.3pw}`. -/
@[expose] noncomputable def threeRegionMap (m k ρ μ x : ℝ) : ℝ :=
  Dynamics.threeZoneLinear (-m) k (-m * ρ) (k * μ) ρ μ x

/-- Central affine slope `l = (m * ρ + k * μ) / (μ - ρ)` in `\eqref{eq:l.n}`. -/
@[expose] noncomputable def threeRegionSlope (m k ρ μ : ℝ) : ℝ := (m * ρ + k * μ) / (μ - ρ)

/-- Central affine intercept `n = -ρ * μ * (k + m) / (μ - ρ)` in `\eqref{eq:l.n}`. -/
@[expose] noncomputable def threeRegionIntercept (m k ρ μ : ℝ) : ℝ := -ρ * μ * (k + m) / (μ - ρ)

/-- Left switching continuity `l * ρ + n = -m * ρ` for `ρ < μ`. -/
theorem threeRegionSlope_mul_left_add_intercept {m k ρ μ : ℝ} (hρμ : ρ < μ) :
    threeRegionSlope m k ρ μ * ρ + threeRegionIntercept m k ρ μ = -m * ρ := by
  rw [threeRegionSlope, threeRegionIntercept]; field_simp [(sub_pos.2 hρμ).ne']; ring

/-- Right switching continuity `l * μ + n = k * μ` for `ρ < μ`. -/
theorem threeRegionSlope_mul_right_add_intercept {m k ρ μ : ℝ} (hρμ : ρ < μ) :
    threeRegionSlope m k ρ μ * μ + threeRegionIntercept m k ρ μ = k * μ := by
  rw [threeRegionSlope, threeRegionIntercept]; field_simp [(sub_pos.2 hρμ).ne']; ring

@[simp, grind =] theorem threeRegionMap_of_lt_left {m k ρ μ x : ℝ} (hx : x < ρ) :
    threeRegionMap m k ρ μ x = -m * x := by
  dsimp [threeRegionMap]; rw [Dynamics.threeZoneLinear_of_lt_left hx]; ring

/-- Closed left-zone evaluation `threeRegionMap m k ρ μ x = -m * x` for `x ≤ ρ < μ`. -/
theorem threeRegionMap_of_le_left {m k ρ μ x : ℝ} (hρμ : ρ < μ) (hx : x ≤ ρ) :
    threeRegionMap m k ρ μ x = -m * x := by
  dsimp [threeRegionMap]; rw [Dynamics.threeZoneLinear_of_le_left hρμ hx]; ring

/-- Closed central-zone evaluation `threeRegionMap m k ρ μ x = l * x + n` on `[ρ, μ]`. -/
theorem threeRegionMap_of_mem_Icc {m k ρ μ x : ℝ} (hρμ : ρ < μ) (hx : x ∈ Icc ρ μ) :
    threeRegionMap m k ρ μ x = threeRegionSlope m k ρ μ * x + threeRegionIntercept m k ρ μ := by
  dsimp [threeRegionMap]; rw [Dynamics.threeZoneLinear_of_mem_Icc hρμ hx,
    Dynamics.threeZoneSlope_origin, Dynamics.threeZoneIntercept_origin]; rfl

@[simp, grind =] theorem threeRegionMap_of_ge_right {m k ρ μ x : ℝ} (hρμ : ρ < μ) (hx : μ ≤ x) :
    threeRegionMap m k ρ μ x = k * x := by
  dsimp [threeRegionMap]; rw [Dynamics.threeZoneLinear_of_ge_right hρμ hx]; ring

/-- Global continuity of `threeRegionMap m k ρ μ` when `ρ < μ`. -/
theorem continuous_threeRegionMap {m k ρ μ : ℝ} (hρμ : ρ < μ) :
    Continuous (threeRegionMap m k ρ μ) := Dynamics.continuous_threeZoneLinear hρμ

/-- Global Lipschitz bound `max |m| |k|` for `threeRegionMap m k ρ μ` when `ρ < 0 < μ`. -/
theorem lipschitzWith_threeRegionMap {m k ρ μ : ℝ} (hρ : ρ < 0) (hμ : 0 < μ) :
    LipschitzWith (Real.toNNReal (max |m| |k|)) (threeRegionMap m k ρ μ) := by
  rw [← abs_neg m]; exact Dynamics.lipschitzWith_threeZoneLinear_origin hρ hμ

/-- Convex weighted-mean slope ordering `-2 < -m < l < k < 2` (`PDTV.tex`, line 365). -/
theorem threeRegionSlope_convex_bounds {m k ρ μ : ℝ}
    (hm0 : 0 < m) (hm2 : m < 2) (hk0 : 0 < k) (hk2 : k < 2) (hρ : ρ < 0) (hμ : 0 < μ) :
    -2 < -m ∧ -m < threeRegionSlope m k ρ μ ∧ threeRegionSlope m k ρ μ < k ∧ k < 2 :=
  ⟨by linarith, Dynamics.neg_lt_threeZoneSlope_origin (by linarith) hρ hμ,
    Dynamics.threeZoneSlope_origin_lt (by linarith) hρ hμ, hk2⟩

/-- Focus-range bound `|threeRegionSlope m k ρ μ| < 2` for `ρ < 0 < μ` and `0 < m, k < 2`. -/
theorem abs_threeRegionSlope_lt_two {m k ρ μ : ℝ}
    (hm0 : 0 < m) (hm2 : m < 2) (hk0 : 0 < k) (hk2 : k < 2) (hρ : ρ < 0) (hμ : 0 < μ) :
    |threeRegionSlope m k ρ μ| < 2 := abs_lt.2 <|
  have := threeRegionSlope_convex_bounds hm0 hm2 hk0 hk2 hρ hμ; ⟨by linarith, by linarith⟩

/-- 3D slow-fast PWL vector field `\eqref{sys:2pieces}` on `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def threeRegionVec (m k ρ μ ε : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![threeRegionMap m k ρ μ (u 0) - u 1, u 0 - u 2, ε]

@[simp, grind =] theorem threeRegionVec_apply_zero (m k ρ μ ε : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    (threeRegionVec m k ρ μ ε u) 0 = threeRegionMap m k ρ μ (u 0) - u 1 := rfl
@[simp, grind =] theorem threeRegionVec_apply_one (m k ρ μ ε : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    (threeRegionVec m k ρ μ ε u) 1 = u 0 - u 2 := rfl
@[simp, grind =] theorem threeRegionVec_apply_two (m k ρ μ ε : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    (threeRegionVec m k ρ μ ε u) 2 = ε := rfl

private theorem lipschitzWith_threeRegion_aux {m k ρ μ : ℝ} (hρ : ρ < 0) (hμ : 0 < μ)
    {n : ℕ} (h0 : 0 < n) (u v : EuclideanSpace ℝ (Fin n)) :
    |threeRegionMap m k ρ μ (u.ofLp ⟨0, h0⟩) - threeRegionMap m k ρ μ (v.ofLp ⟨0, h0⟩)| ≤
      max |m| |k| * ‖u - v‖ := by
  set M := max |m| |k|; have hM : 0 ≤ M := le_max_of_le_left (abs_nonneg m)
  have h1 := (lipschitzWith_threeRegionMap (m := m) (k := k) hρ hμ).dist_le_mul
    (u.ofLp ⟨0, h0⟩) (v.ofLp ⟨0, h0⟩)
  rw [Real.coe_toNNReal _ hM, Real.dist_eq, Real.dist_eq] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (u - v) ⟨0, h0⟩) hM)

/-- Global Lipschitz bound `max |m| |k| + 3` for `threeRegionVec m k ρ μ ε` when `ρ < 0 < μ`. -/
theorem lipschitzWith_threeRegionVec (m k ρ μ ε : ℝ) (hρ : ρ < 0) (hμ : 0 < μ) :
    LipschitzWith (Real.toNNReal (max |m| |k| + 3)) (threeRegionVec m k ρ μ ε) := by
  set M := max |m| |k|; have hM : 0 ≤ M := le_max_of_le_left (abs_nonneg m)
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  set dF := threeRegionVec m k ρ μ ε u - threeRegionVec m k ρ μ ε v
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_euclideanThree,
    show dF 2 = 0 by simp [dF], ← sq_abs (dF 0), ← sq_abs (dF 1)]
  have hc0 : |dF 0| ≤ (M + 1) * ‖u - v‖ := by
    simpa [dF, sub_sub_sub_comm] using ((abs_sub _ _).trans (add_le_add
      (lipschitzWith_threeRegion_aux hρ hμ (by omega) u v)
      (PiLp.norm_apply_le (u - v) 1))).trans_eq (by ring)
  have hc1 : |dF 1| ≤ 2 * ‖u - v‖ := by
    simpa [dF, sub_sub_sub_comm] using ((abs_sub _ _).trans
      (add_le_add (PiLp.norm_apply_le (u - v) 0) (PiLp.norm_apply_le (u - v) 2))).trans_eq (by ring)
  linarith [pow_le_pow_left₀ (abs_nonneg _) hc0 2, pow_le_pow_left₀ (abs_nonneg _) hc1 2,
    mul_nonneg hM (sq_nonneg ‖u - v‖), sq_nonneg ‖u - v‖]

/-- Global Cauchy--Lipschitz flow on `EuclideanSpace ℝ (Fin 3)` generated by `threeRegionVec`. -/
@[expose] noncomputable def threeRegionFlow (m k ρ μ ε : ℝ) (hρ : ρ < 0) (hμ : 0 < μ) :
    Flow ℝ (EuclideanSpace ℝ (Fin 3)) :=
  TauCeti.flowOfLipschitz (threeRegionVec m k ρ μ ε) (lipschitzWith_threeRegionVec m k ρ μ ε hρ hμ)

/-- Differential equation satisfied everywhere by `threeRegionFlow`. -/
theorem hasDerivAt_threeRegionFlow (m k ρ μ ε : ℝ) (hρ : ρ < 0) (hμ : 0 < μ)
    (u : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun s ↦ threeRegionFlow m k ρ μ ε hρ hμ s u)
      (threeRegionVec m k ρ μ ε (threeRegionFlow m k ρ μ ε hρ hμ t u)) t :=
  TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_threeRegionVec m k ρ μ ε hρ hμ) u t

/-- Global uniqueness of integral curves of `threeRegionVec` against `threeRegionFlow`. -/
theorem eq_threeRegionFlow {m k ρ μ ε : ℝ} (hρ : ρ < 0) (hμ : 0 < μ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ t, HasDerivAt γ (threeRegionVec m k ρ μ ε (γ t)) t) (t : ℝ) :
    γ t = threeRegionFlow m k ρ μ ε hρ hμ t (γ 0) :=
  TauCeti.eq_flowOfLipschitz (lipschitzWith_threeRegionVec m k ρ μ ε hρ hμ) hγ t

@[simp, grind =] theorem threeRegionFlow_apply_two (m k ρ μ ε t : ℝ) (hρ : ρ < 0) (hμ : 0 < μ)
    (u : EuclideanSpace ℝ (Fin 3)) : (threeRegionFlow m k ρ μ ε hρ hμ t u) 2 = u 2 + ε * t := by
  have hg : ∀ s, HasDerivAt (fun r ↦ (threeRegionFlow m k ρ μ ε hρ hμ r u) 2 - (u 2 + ε * r))
      0 s := fun s ↦ ((((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt.comp_hasDerivAt
        s (hasDerivAt_threeRegionFlow m k ρ μ ε hρ hμ u s)).congr_deriv (by simp)).sub
        (((hasDerivAt_id' s).const_mul ε).const_add (u 2) |>.congr_deriv (by ring))).congr_deriv
        (sub_self ε)
  simpa [sub_eq_zero] using is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt)
    (fun s ↦ (hg s).deriv) t 0

/-- Canonical attracting slow manifold `S_ε^a = {(x, -m x - ε, x + m ε) | x ≤ ρ}`. -/
def threeRegionSlowAttracting (m ρ ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  { u | u 0 ≤ ρ ∧ u 1 = -m * u 0 - ε ∧ u 2 = u 0 + m * ε }

/-- Canonical repelling slow manifold `S_ε^r = {(x, k x - ε, x - k ε) | μ ≤ x}`. -/
def threeRegionSlowRepelling (k μ ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  { u | μ ≤ u 0 ∧ u 1 = k * u 0 - ε ∧ u 2 = u 0 - k * ε }

/-- Canonical central slow manifold `S_ε^c = {(x, l x + n - ε, x - ε l) | ρ ≤ x ≤ μ}`. -/
def threeRegionSlowCentral (l n ρ μ ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  { u | u 0 ∈ Icc ρ μ ∧ u 1 = l * u 0 + n - ε ∧ u 2 = u 0 - ε * l }

/-- Switching point `\tilde{p}^a = (ρ, -m ρ - ε, ρ + m ε)` on `{x = ρ}` (`PDTV.tex`, line 370). -/
@[expose] noncomputable def threeRegionPointA (m ρ ε : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![ρ, -m * ρ - ε, ρ + m * ε]

/-- Switching point `\tilde{p}^r = (μ, k μ - ε, μ - k ε)` on `{x = μ}` (`PDTV.tex`, line 371). -/
@[expose] noncomputable def threeRegionPointR (k μ ε : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![μ, k * μ - ε, μ - k * ε]

/-- `threeRegionPointA m ρ ε` lies on `threeRegionSlowAttracting m ρ ε`. -/
theorem threeRegionPointA_mem_slowAttracting (m ρ ε : ℝ) :
    threeRegionPointA m ρ ε ∈ threeRegionSlowAttracting m ρ ε := by
  simp [threeRegionSlowAttracting, threeRegionPointA]

/-- `threeRegionPointR k μ ε` lies on `threeRegionSlowRepelling k μ ε`. -/
theorem threeRegionPointR_mem_slowRepelling (k μ ε : ℝ) :
    threeRegionPointR k μ ε ∈ threeRegionSlowRepelling k μ ε := by
  simp [threeRegionSlowRepelling, threeRegionPointR]

private theorem threeRegionFlow_eq_affineDriftCurve_of_zone {m k ρ μ ε s b₀ r t : ℝ}
    (hρ : ρ < 0) (hμ : 0 < μ) {S : Set ℝ}
    (hmap : ∀ x ∈ S, threeRegionMap m k ρ μ x = s * x + b₀) (hZ : ∀ τ ∈ uIcc 0 t, r + ε * τ ∈ S) :
    threeRegionFlow m k ρ μ ε hρ hμ t (WithLp.toLp 2 ![r, s * r + b₀ - ε, r - s * ε]) =
      WithLp.toLp 2 ![r + ε * t, s * (r + ε * t) + b₀ - ε, r + ε * t - s * ε] ∧
      r + ε * t ∈ S := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := LinearMap.toContinuousLinearMap
    { toFun u := WithLp.toLp 2 ![s * u 0 - u 1, u 0 - u 2, 0]
      map_add' _ _ := by apply euclideanThree_ext <;> (dsimp; ring)
      map_smul' _ _ := by apply euclideanThree_ext <;> (dsimp; ring) }
  let u₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, b₀ - ε, -s * ε]
  let d : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, s, 1]
  have hvZ : EqOn (threeRegionVec m k ρ μ ε)
      (fun u ↦ L u + WithLp.toLp 2 ![b₀, 0, ε]) { u | u 0 ∈ S } := fun u hu ↦
    euclideanThree_ext (by simp [threeRegionVec, L, hmap _ hu]; ring)
      (by simp [threeRegionVec, L]) (by simp [threeRegionVec, L])
  have hcurve : ∀ τ : ℝ, Dynamics.affineDriftCurve u₀ d ε r τ =
      WithLp.toLp 2 ![r + ε * τ, s * (r + ε * τ) + b₀ - ε, r + ε * τ - s * ε] := fun τ ↦ by
    rw [Dynamics.affineDriftCurve_def]; apply euclideanThree_ext <;> (dsimp [u₀, d]; ring)
  rw [show WithLp.toLp 2 ![r, s * r + b₀ - ε, r - s * ε] = u₀ + r • d by
    apply euclideanThree_ext <;> (dsimp [u₀, d]; ring), ← hcurve t]
  exact ⟨Dynamics.flowOfLipschitz_eq_affineDriftCurve (lipschitzWith_threeRegionVec m k ρ μ ε hρ hμ)
    hvZ (by apply euclideanThree_ext <;> simp [L, d])
    (by apply euclideanThree_ext <;> simp [L, u₀, d]; ring)
    fun τ hτ ↦ hcurve τ ▸ hZ τ hτ, hZ t right_mem_uIcc⟩

/-- Zone-wise affine drift invariance along `threeRegionSlowAttracting m ρ ε` inside `{x ≤ ρ}`. -/
theorem threeRegionFlow_eq_affineDriftCurve_left {m k ρ μ ε r t : ℝ}
    (hρ : ρ < 0) (hμ : 0 < μ) (hZ : ∀ s ∈ uIcc 0 t, r + ε * s ≤ ρ) :
    threeRegionFlow m k ρ μ ε hρ hμ t (WithLp.toLp 2 ![r, -m * r - ε, r + m * ε]) =
      WithLp.toLp 2 ![r + ε * t, -m * (r + ε * t) - ε, r + ε * t + m * ε] ∧
      threeRegionFlow m k ρ μ ε hρ hμ t (WithLp.toLp 2 ![r, -m * r - ε, r + m * ε]) ∈
        threeRegionSlowAttracting m ρ ε := by
  have h := threeRegionFlow_eq_affineDriftCurve_of_zone (m := m) (k := k) (s := -m) (b₀ := 0)
    (r := r) (t := t) hρ hμ (S := Iic ρ)
    (fun _ hx ↦ by rw [threeRegionMap_of_le_left (hρ.trans hμ) hx, add_zero]) hZ
  simp only [add_zero, neg_mul m ε, sub_neg_eq_add] at h
  exact ⟨h.1, h.1 ▸ ⟨h.2, by simp, by simp⟩⟩

/-- Zone-wise affine drift invariance along `threeRegionSlowRepelling k μ ε` inside `{μ ≤ x}`. -/
theorem threeRegionFlow_eq_affineDriftCurve_right {m k ρ μ ε r t : ℝ}
    (hρ : ρ < 0) (hμ : 0 < μ) (hZ : ∀ s ∈ uIcc 0 t, μ ≤ r + ε * s) :
    threeRegionFlow m k ρ μ ε hρ hμ t (WithLp.toLp 2 ![r, k * r - ε, r - k * ε]) =
      WithLp.toLp 2 ![r + ε * t, k * (r + ε * t) - ε, r + ε * t - k * ε] ∧
      threeRegionFlow m k ρ μ ε hρ hμ t (WithLp.toLp 2 ![r, k * r - ε, r - k * ε]) ∈
        threeRegionSlowRepelling k μ ε := by
  have h := threeRegionFlow_eq_affineDriftCurve_of_zone (m := m) (k := k) (s := k) (b₀ := 0)
    (r := r) (t := t) hρ hμ (S := Ici μ)
    (fun _ hx ↦ by rw [threeRegionMap_of_ge_right (hρ.trans hμ) hx, add_zero]) hZ
  simp only [add_zero] at h; exact ⟨h.1, h.1 ▸ ⟨h.2, by simp, by simp⟩⟩

/-- Zone-wise affine drift invariance along `threeRegionSlowCentral l n ρ μ ε` in `[ρ, μ]`. -/
theorem threeRegionFlow_eq_affineDriftCurve_central {m k ρ μ ε r t : ℝ}
    (hρ : ρ < 0) (hμ : 0 < μ) (hZ : ∀ s ∈ uIcc 0 t, r + ε * s ∈ Icc ρ μ) :
    let l := threeRegionSlope m k ρ μ; let n := threeRegionIntercept m k ρ μ
    threeRegionFlow m k ρ μ ε hρ hμ t (WithLp.toLp 2 ![r, l * r + n - ε, r - ε * l]) =
      WithLp.toLp 2 ![r + ε * t, l * (r + ε * t) + n - ε, r + ε * t - ε * l] ∧
      threeRegionFlow m k ρ μ ε hρ hμ t (WithLp.toLp 2 ![r, l * r + n - ε, r - ε * l]) ∈
        threeRegionSlowCentral l n ρ μ ε := by
  intro l n
  have h := threeRegionFlow_eq_affineDriftCurve_of_zone (m := m) (k := k) (s := l) (b₀ := n)
    (r := r) (t := t) hρ hμ (S := Icc ρ μ)
    (fun _ hx ↦ threeRegionMap_of_mem_Icc (hρ.trans hμ) hx) hZ
  simp only [mul_comm l ε] at h; exact ⟨h.1, h.1 ▸ ⟨h.2, by simp, by simp⟩⟩

/-- Forward invariance of `threeRegionSlowRepelling k μ ε` for all `t ≥ 0` when `ε ≥ 0`. -/
theorem threeRegionFlow_mem_threeRegionSlowRepelling_of_nonneg {m k ρ μ ε t : ℝ}
    (hρ : ρ < 0) (hμ : 0 < μ) (hε : 0 ≤ ε) (ht : 0 ≤ t)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ threeRegionSlowRepelling k μ ε) :
    threeRegionFlow m k ρ μ ε hρ hμ t u ∈ threeRegionSlowRepelling k μ ε := by
  rcases hu with ⟨_, hy, hz⟩
  rw [show u = WithLp.toLp 2 ![u 0, k * u 0 - ε, u 0 - k * ε] from euclideanThree_ext rfl hy hz]
  exact (threeRegionFlow_eq_affineDriftCurve_right hρ hμ fun s hs ↦ by
    rw [uIcc_of_le ht] at hs; nlinarith [hs.1]).2

/-! ### 2. Appendix A explicit central-zone solution (`\eqref{eq:xC}`) -/

/-- Explicit local trajectory `\eqref{eq:xC}` in `{ρ ≤ x ≤ μ}` through `p = (x₀, y₀, z₀)`. -/
@[expose] noncomputable def threeRegionSolC (l n ε t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let zt := p 2 + ε * t; let ξ := Dynamics.focusFreq l; let aC := p 0 - (p 2 + l * ε)
  let bC := (l / 2 * (p 0 + p 2 + l * ε) + n - (p 1 + ε)) / ξ
  let cC := p 1 - (l * (p 2 + l * ε) + n - ε)
  let dC := (l ^ 2 * (p 2 + l * ε) + 2 * (p 0 - (p 2 + l * ε)) + l * (n - (p 1 + ε))) / (2 * ξ)
  WithLp.toLp 2
    ![zt + l * ε + Real.exp (l / 2 * t) * (aC * Real.cos (ξ * t) + bC * Real.sin (ξ * t)),
      l * (zt + l * ε) + n - ε +
        Real.exp (l / 2 * t) * (cC * Real.cos (ξ * t) + dC * Real.sin (ξ * t)), zt]

@[simp] private theorem threeRegionSolC_apply_zero (l n ε t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (threeRegionSolC l n ε t p) 0 = p 2 + ε * t + l * ε + Real.exp (l / 2 * t) *
      ((p 0 - (p 2 + l * ε)) * Real.cos (Dynamics.focusFreq l * t) +
        ((l / 2 * (p 0 + p 2 + l * ε) + n - (p 1 + ε)) / Dynamics.focusFreq l) *
          Real.sin (Dynamics.focusFreq l * t)) := rfl
@[simp] private theorem threeRegionSolC_apply_one (l n ε t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (threeRegionSolC l n ε t p) 1 = l * (p 2 + ε * t + l * ε) + n - ε + Real.exp (l / 2 * t) *
      ((p 1 - (l * (p 2 + l * ε) + n - ε)) * Real.cos (Dynamics.focusFreq l * t) +
        ((l ^ 2 * (p 2 + l * ε) + 2 * (p 0 - (p 2 + l * ε)) + l * (n - (p 1 + ε))) /
          (2 * Dynamics.focusFreq l)) * Real.sin (Dynamics.focusFreq l * t)) := rfl
@[simp] private theorem threeRegionSolC_apply_two (l n ε t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (threeRegionSolC l n ε t p) 2 = p 2 + ε * t := rfl
@[simp, grind =] theorem threeRegionSolC_zero (l n ε : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    threeRegionSolC l n ε 0 p = p := by apply euclideanThree_ext <;> simp

private theorem focus_discriminant_eq {l : ℝ} (hl : |l| < 2) :
    let D := Real.sqrt (4 - l ^ 2)
    D ^ 2 = 4 - l ^ 2 ∧ D ≠ 0 ∧ Dynamics.focusFreq l = D / 2 := by
  have hΔ : 0 < 4 - l ^ 2 := by have := sq_lt_sq.2 (by simpa using hl : |l| < |2|); linarith
  exact ⟨Real.sq_sqrt hΔ.le, (Real.sqrt_pos.2 hΔ).ne', Dynamics.focusFreq_def l⟩

/-- Exact ODE verification for `threeRegionSolC` (`\eqref{eq:xC}`) when `|l| < 2`. -/
theorem hasDerivAt_threeRegionSolC {l : ℝ} (hl : |l| < 2) (n ε : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun s ↦ threeRegionSolC l n ε s p) (WithLp.toLp 2
      ![l * (threeRegionSolC l n ε t p) 0 + n - (threeRegionSolC l n ε t p) 1,
        (threeRegionSolC l n ε t p) 0 - (threeRegionSolC l n ε t p) 2, ε]) t := by
  have hΔ := focus_discriminant_eq hl
  set ξ := Dynamics.focusFreq l; set aC := p 0 - (p 2 + l * ε)
  set bC := (l / 2 * (p 0 + p 2 + l * ε) + n - (p 1 + ε)) / ξ
  set cC := p 1 - (l * (p 2 + l * ε) + n - ε)
  set dC := (l ^ 2 * (p 2 + l * ε) + 2 * (p 0 - (p 2 + l * ε)) + l * (n - (p 1 + ε))) / (2 * ξ)
  have hz : HasDerivAt (fun s ↦ p 2 + ε * s) ε t :=
    (((hasDerivAt_id' t).const_mul ε).const_add (p 2)).congr_deriv (mul_one ε)
  have hx : HasDerivAt (fun s ↦ (threeRegionSolC l n ε s p) 0)
      (l * (threeRegionSolC l n ε t p) 0 + n - (threeRegionSolC l n ε t p) 1) t := by
    refine ((hz.add_const (l * ε)).add (hasDerivAt_exp_osc (l / 2) ξ aC bC t)).congr_deriv ?_
    simp only [threeRegionSolC_apply_zero, threeRegionSolC_apply_one, aC, bC]
    dsimp only [ξ]; rw [Dynamics.focusFreq_def]; field_simp [hΔ.2.1]
    linear_combination -Real.exp (l * t / 2) * (p 0 - (p 2 + l * ε)) *
      Real.sin (t * Real.sqrt (4 - l ^ 2) / 2) * hΔ.1
  have hy : HasDerivAt (fun s ↦ (threeRegionSolC l n ε s p) 1)
      ((threeRegionSolC l n ε t p) 0 - (threeRegionSolC l n ε t p) 2) t := by
    refine (((((hz.add_const (l * ε)).const_mul l).add_const n).sub_const ε).add
      (hasDerivAt_exp_osc (l / 2) ξ cC dC t)).congr_deriv ?_
    simp only [threeRegionSolC_apply_zero, threeRegionSolC_apply_two, cC, dC]
    dsimp only [ξ]; rw [Dynamics.focusFreq_def]; field_simp [hΔ.2.1]
    linear_combination -Real.exp (l * t / 2) * (p 1 - (l * (p 2 + l * ε) + n - ε)) *
      Real.sin (t * Real.sqrt (4 - l ^ 2) / 2) * hΔ.1
  rw [show (fun s ↦ threeRegionSolC l n ε s p) = fun s ↦ WithLp.toLp 2
      ![(threeRegionSolC l n ε s p) 0, (threeRegionSolC l n ε s p) 1, p 2 + ε * s] from
    funext fun _ ↦ euclideanThree_ext rfl rfl rfl]
  exact hasDerivAt_toLp_three hx hy hz

/-- Zone-wise agreement between `threeRegionFlow m k ρ μ ε` and `threeRegionSolC l n ε`
on `{ρ ≤ x ≤ μ}` across `Set.uIcc 0 t`. -/
theorem threeRegionFlow_eq_threeRegionSolC_of_mem {m k ρ μ ε t : ℝ}
    (hρ : ρ < 0) (hμ : 0 < μ) (hl : |threeRegionSlope m k ρ μ| < 2)
    {p : EuclideanSpace ℝ (Fin 3)}
    (hmem : ∀ s ∈ uIcc 0 t,
      (threeRegionSolC (threeRegionSlope m k ρ μ) (threeRegionIntercept m k ρ μ) ε s p) 0 ∈
        Icc ρ μ) :
    threeRegionFlow m k ρ μ ε hρ hμ t p =
      threeRegionSolC (threeRegionSlope m k ρ μ) (threeRegionIntercept m k ρ μ) ε t p := by
  set l := threeRegionSlope m k ρ μ; set n := threeRegionIntercept m k ρ μ
  have hwZ : EqOn
      (fun u : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![l * u 0 + n - u 1, u 0 - u 2, ε])
      (threeRegionVec m k ρ μ ε) { u | u 0 ∈ Icc ρ μ } := fun u hu ↦ euclideanThree_ext
    (by simp [threeRegionVec, threeRegionMap_of_mem_Icc (hρ.trans hμ) hu, l, n]) rfl rfl
  simpa [threeRegionFlow] using (Dynamics.eq_flowOfLipschitz_apply_of_hasDerivAt_of_mem_zone
    (lipschitzWith_threeRegionVec m k ρ μ ε hρ hμ) hwZ
    (fun s _ ↦ hasDerivAt_threeRegionSolC hl n ε p s) hmem).symm

/-! ### 3. Lemma 3: Slow-manifold connection through the central strip -/

/-- Auxiliary parameter `A(ρ, μ) = (ln |ρ / μ|)^2 + π^2` (`PDTV.tex`, line 441). -/
@[expose] noncomputable def connParamA (ρ μ : ℝ) : ℝ := (Real.log |ρ / μ|) ^ 2 + Real.pi ^ 2

/-- Connection right-region slope `k(ρ, μ, ε)` in `\eqref{eq:k}`. -/
@[expose] noncomputable def connSlopeK (ρ μ ε : ℝ) : ℝ :=
  (-1 / (μ - ρ)) * (2 * Real.log |ρ / μ| * (ρ - μ) / Real.sqrt (connParamA ρ μ) +
    (ρ / ε) * (μ - ρ - ε * Real.sqrt (connParamA ρ μ)))

/-- Connection left-region slope `m(ρ, μ, ε)` in `\eqref{eq:m}`. -/
@[expose] noncomputable def connSlopeM (ρ μ ε : ℝ) : ℝ :=
  (μ - ρ) / ε - connSlopeK ρ μ ε - Real.sqrt (connParamA ρ μ)

/-- Central-strip flight time `\hat{t} = (μ - ρ) / ε - (k + m)` in `\eqref{eq:t}`. -/
@[expose] noncomputable def connFlightTime (ρ μ ε : ℝ) : ℝ :=
  (μ - ρ) / ε - (connSlopeK ρ μ ε + connSlopeM ρ μ ε)

private theorem connParamA_pos (ρ μ : ℝ) : 0 < connParamA ρ μ := by dsimp [connParamA]; positivity

/-- Part (i) of Lemma 3 (`\eqref{eq:t}`): `\hat{t} = √(connParamA ρ μ) > 0`. -/
theorem connFlightTime_eq_sqrt (ρ μ ε : ℝ) :
    connFlightTime ρ μ ε = Real.sqrt (connParamA ρ μ) ∧ 0 < connFlightTime ρ μ ε :=
  have h1 : connFlightTime ρ μ ε = Real.sqrt (connParamA ρ μ) := by
    dsimp [connFlightTime, connSlopeM]; ring
  ⟨h1, h1 ▸ Real.sqrt_pos.2 (connParamA_pos ρ μ)⟩

/-- Simplified algebraic form of `connSlopeK ρ μ ε` for `ρ < 0 < μ` and `ε ≠ 0`. -/
theorem connSlopeK_eq {ρ μ ε : ℝ} (hρ : ρ < 0) (hμ : 0 < μ) (hε : ε ≠ 0) :
    connSlopeK ρ μ ε = 2 * Real.log |ρ / μ| / Real.sqrt (connParamA ρ μ) -
      ρ * (μ - ρ - ε * Real.sqrt (connParamA ρ μ)) / (ε * (μ - ρ)) := by
  have hS : Real.sqrt (connParamA ρ μ) ≠ 0 := (Real.sqrt_pos.2 (connParamA_pos ρ μ)).ne'
  dsimp [connSlopeK]; field_simp [sub_ne_zero.2 (hρ.trans hμ).ne', hε, hS]; ring

/-- Part (ii) of Lemma 3 (`\eqref{eq:l.t}`): central slope `l = (2 / \hat{t}) * ln |ρ / μ|`,
`|l| < 2`, and `Dynamics.focusFreq l * \hat{t} = π`. -/
theorem threeRegionSlope_conn_eq {ρ μ ε : ℝ} (hρ : ρ < 0) (hμ : 0 < μ) (hε : ε ≠ 0) :
    let l := threeRegionSlope (connSlopeM ρ μ ε) (connSlopeK ρ μ ε) ρ μ
    let tHat := connFlightTime ρ μ ε
    l = (2 / tHat) * Real.log |ρ / μ| ∧ |l| < 2 ∧ Dynamics.focusFreq l * tHat = Real.pi := by
  intro l tHat; have hμρ : μ - ρ ≠ 0 := (sub_pos.2 (hρ.trans hμ)).ne'
  set S := Real.sqrt (connParamA ρ μ); have hS_pos : 0 < S := Real.sqrt_pos.2 (connParamA_pos ρ μ)
  have htHat : tHat = S := (connFlightTime_eq_sqrt ρ μ ε).1
  have hl : l = (2 / tHat) * Real.log |ρ / μ| := by
    dsimp [l, threeRegionSlope, connSlopeM]; rw [htHat, connSlopeK_eq hρ hμ hε]
    rw [show Real.sqrt (connParamA ρ μ) = S from rfl]; field_simp [hμρ, hε, hS_pos.ne']; ring
  have hS_sq : S ^ 2 = Real.log |ρ / μ| ^ 2 + Real.pi ^ 2 := Real.sq_sqrt (connParamA_pos ρ μ).le
  have hl_abs : |l| < 2 := by
    have hlog_lt : |(Real.log |ρ / μ|)| < S := lt_of_pow_lt_pow_left₀ 2 hS_pos.le <| by
      rw [sq_abs, hS_sq]; linarith [sq_pos_of_pos Real.pi_pos]
    rw [hl, htHat, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hS_pos,
      div_mul_eq_mul_div, div_lt_iff₀ hS_pos]; linarith
  exact ⟨hl, hl_abs, by
    rw [Dynamics.focusFreq_def, show 4 - l ^ 2 = (2 * Real.pi / S) ^ 2 by
      rw [hl, htHat]; field_simp [hS_pos.ne']; linear_combination 4 * hS_sq,
      Real.sqrt_sq (by positivity), htHat]; field_simp [hS_pos.ne']⟩

/-- Part (iii) of Lemma 3 (`\eqref{eq:connect_cond1}`): the central-zone solution through
`threeRegionPointA m ρ ε` reaches `threeRegionPointR k μ ε` at time `connFlightTime ρ μ ε`. -/
theorem threeRegionSolC_connect {ρ μ ε : ℝ} (hρ : ρ < 0) (hμ : 0 < μ) (hε : ε ≠ 0) :
    let k := connSlopeK ρ μ ε; let m := connSlopeM ρ μ ε; let tHat := connFlightTime ρ μ ε
    let l := threeRegionSlope m k ρ μ; let n := threeRegionIntercept m k ρ μ
    threeRegionSolC l n ε tHat (threeRegionPointA m ρ ε) = threeRegionPointR k μ ε := by
  intro k m tHat l n
  obtain ⟨_, htHat_pos⟩ := connFlightTime_eq_sqrt ρ μ ε
  obtain ⟨hl_eq, _, hfreq⟩ := threeRegionSlope_conn_eq hρ hμ hε
  change 0 < tHat at htHat_pos; change l = (2 / tHat) * Real.log |ρ / μ| at hl_eq
  change Dynamics.focusFreq l * tHat = Real.pi at hfreq
  have hexp : Real.exp (l / 2 * tHat) = -ρ / μ := by
    rw [show l / 2 * tHat = Real.log |ρ / μ| by rw [hl_eq]; field_simp [htHat_pos.ne'],
      Real.exp_log (abs_pos.2 (div_ne_zero hρ.ne hμ.ne')), abs_div, abs_of_neg hρ, abs_of_pos hμ]
  have hz_end : ρ + m * ε + ε * tHat = μ - k * ε := by
    dsimp [tHat, connFlightTime]; field_simp [hε]; ring
  have hlnL := threeRegionSlope_mul_left_add_intercept (m := m) (k := k) (hρ.trans hμ)
  have hlnR := threeRegionSlope_mul_right_add_intercept (m := m) (k := k) (hρ.trans hμ)
  have hbal : (k - l) * μ + ρ * (m + l) = 0 := by
    dsimp [l, threeRegionSlope]; field_simp [(sub_pos.2 (hρ.trans hμ)).ne']; ring
  apply euclideanThree_ext
  · simp [threeRegionSolC_apply_zero, threeRegionPointA, threeRegionPointR, hfreq, hexp, hz_end]
    field_simp [hμ.ne']; linear_combination -ε * hbal
  · simp [threeRegionSolC_apply_one, threeRegionPointA, threeRegionPointR, hfreq, hexp, hz_end]
    field_simp [hμ.ne']; linear_combination μ * hlnR - ρ * hlnL - l * ε * hbal
  · simp [threeRegionSolC_apply_two, threeRegionPointA, threeRegionPointR, hz_end]

/-- Explicit derivative formula for `x_C(t; 0, \tilde{p}^a)` in Lemma 3 (`PDTV.tex`, line 427). -/
theorem hasDerivAt_threeRegionSolC_pointA_zero {m k ρ μ ε : ℝ}
    (hρ : ρ < 0) (hμ : 0 < μ) (hl : |threeRegionSlope m k ρ μ| < 2) (t : ℝ) :
    let l := threeRegionSlope m k ρ μ; let n := threeRegionIntercept m k ρ μ
    HasDerivAt (fun s ↦ (threeRegionSolC l n ε s (threeRegionPointA m ρ ε)) 0)
      (ε * (1 + ((m + l) / Dynamics.focusFreq l) *
        Real.sin (Dynamics.focusFreq l * t) * Real.exp (l / 2 * t))) t := by
  intro l n; obtain ⟨hsq, hsqrt_ne, hξ_def⟩ := focus_discriminant_eq hl
  set D := Real.sqrt (4 - l ^ 2); set ξ := Dynamics.focusFreq l; set p := threeRegionPointA m ρ ε
  set aC := p 0 - (p 2 + l * ε); set bC := (l / 2 * (p 0 + p 2 + l * ε) + n - (p 1 + ε)) / ξ
  have hbC : bC = l / (2 * ξ) * (m + l) * ε := by
    dsimp [bC, p, threeRegionPointA]
    rw [show l / 2 * (ρ + (ρ + m * ε) + l * ε) + n - (-m * ρ - ε + ε) = l / 2 * (m + l) * ε by
      linear_combination threeRegionSlope_mul_left_add_intercept (m := m) (k := k) (hρ.trans hμ)]
    ring
  refine (((((hasDerivAt_id t).const_mul ε).const_add (p 2)).add_const (l * ε)).add
    (hasDerivAt_exp_osc (l / 2) ξ aC bC t)).congr_deriv ?_
  rw [show aC = -(m + l) * ε by dsimp [aC, p, threeRegionPointA]; ring, hbC, hξ_def]
  field_simp [hsqrt_ne]; rw [show Real.sin (t * D / 2) = Real.sin (D / 2 * t) by ring_nf,
    show Real.exp (l * t / 2) = Real.exp (l / 2 * t) by ring_nf]
  linear_combination ε * (m + l) * Real.sin (D / 2 * t) * Real.exp (l / 2 * t) * hsq

/-- **Lemma 3 (`\label{lema:m.k}`, `\eqref{eq:connect_cond1}`–`\eqref{eq:t}`).** -/
theorem lemma_mk_connection {ρ μ ε : ℝ} (hρ : ρ < 0) (hμ : 0 < μ) (hε : 0 < ε) :
    let k := connSlopeK ρ μ ε; let m := connSlopeM ρ μ ε; let tHat := connFlightTime ρ μ ε
    let l := threeRegionSlope m k ρ μ; let n := threeRegionIntercept m k ρ μ
    (tHat = Real.sqrt (connParamA ρ μ) ∧ 0 < tHat) ∧
    (l = (2 / tHat) * Real.log |ρ / μ| ∧ |l| < 2 ∧ Dynamics.focusFreq l * tHat = Real.pi) ∧
    threeRegionSolC l n ε tHat (threeRegionPointA m ρ ε) = threeRegionPointR k μ ε ∧
    (∀ t : ℝ, HasDerivAt (fun s ↦ (threeRegionSolC l n ε s (threeRegionPointA m ρ ε)) 0)
      (ε * (1 + ((m + l) / Dynamics.focusFreq l) *
        Real.sin (Dynamics.focusFreq l * t) * Real.exp (l / 2 * t))) t) ∧
    (0 < m + l →
      StrictMonoOn (fun s ↦ (threeRegionSolC l n ε s (threeRegionPointA m ρ ε)) 0) (Icc 0 tHat) ∧
      (∀ t ∈ Icc 0 tHat, (threeRegionSolC l n ε t (threeRegionPointA m ρ ε)) 0 ∈ Icc ρ μ) ∧
      threeRegionFlow m k ρ μ ε hρ hμ tHat (threeRegionPointA m ρ ε) =
        threeRegionPointR k μ ε) := by
  intro k m tHat l n
  have ht := connFlightTime_eq_sqrt ρ μ ε; have hl := threeRegionSlope_conn_eq hρ hμ hε.ne'
  have hconn := threeRegionSolC_connect hρ hμ hε.ne'
  have hderiv := hasDerivAt_threeRegionSolC_pointA_zero (m := m) (k := k) (ε := ε) hρ hμ hl.2.1
  refine ⟨ht, hl, hconn, hderiv, fun hml ↦ ?_⟩
  let xC : ℝ → ℝ := fun s ↦ (threeRegionSolC l n ε s (threeRegionPointA m ρ ε)) 0
  have hξ : 0 < Dynamics.focusFreq l := Dynamics.focusFreq_pos hl.2.1
  have hmono : StrictMonoOn xC (Icc 0 tHat) := strictMonoOn_of_deriv_pos (convex_Icc 0 tHat)
    (continuous_iff_continuousAt.2 fun t ↦ (hderiv t).continuousAt).continuousOn fun t hti ↦ by
      rw [interior_Icc] at hti; rw [(hderiv t).deriv]
      have := Real.sin_pos_of_pos_of_lt_pi (mul_pos hξ hti.1)
        ((mul_lt_mul_of_pos_left hti.2 hξ).trans_eq hl.2.2)
      positivity
  have hmem : ∀ t ∈ Icc 0 tHat, xC t ∈ Icc ρ μ := fun t htm ↦
    ⟨(show xC 0 = ρ by change (threeRegionSolC l n ε 0 _) 0 = ρ; rw [threeRegionSolC_zero]; rfl) ▸
      hmono.monotoneOn ⟨le_rfl, ht.2.le⟩ htm htm.1,
     (show xC tHat = μ by change (threeRegionSolC l n ε tHat _) 0 = μ; rw [hconn]; rfl) ▸
      hmono.monotoneOn htm ⟨ht.2.le, le_rfl⟩ htm.2⟩
  exact ⟨hmono, hmem, by rw [threeRegionFlow_eq_threeRegionSolC_of_mem hρ hμ hl.2.1
    (fun s hs ↦ hmem s (uIcc_of_le ht.2.le ▸ hs)), hconn]⟩

/-! ### 4. Remark 1 (lines 432–447): Centered case and local invertibility of `(m, k)` -/

/-- **Remark 1 (centered specialization, `PDTV.tex`, line 446).** -/
theorem remark_centered_params {ρ μ ε : ℝ} (hρ : ρ < 0) (hμ : 0 < μ) (hε : 0 < ε)
    (hcent : μ = -ρ) :
    threeRegionSlope (connSlopeM ρ μ ε) (connSlopeK ρ μ ε) ρ μ = 0 ∧
    (connSlopeM ρ μ ε = μ / ε - Real.pi / 2 ∧ connSlopeK ρ μ ε = μ / ε - Real.pi / 2) ∧
    ((0 < connSlopeM ρ μ ε ∧ connSlopeM ρ μ ε < 2) ↔
      (Real.pi / 2 * ε < μ ∧ μ < (Real.pi + 4) / 2 * ε)) ∧
    ((μ - ρ) * Real.sqrt (connParamA ρ μ) > ε * connParamA ρ μ ↔ 2 * μ / Real.pi > ε) := by
  have habs : |ρ / μ| = 1 := by rw [hcent, div_neg, div_self hρ.ne, abs_neg, abs_one]
  have hA : connParamA ρ μ = Real.pi ^ 2 := by dsimp [connParamA]; rw [habs, Real.log_one]; ring
  have hS : Real.sqrt (connParamA ρ μ) = Real.pi := by rw [hA, Real.sqrt_sq Real.pi_pos.le]
  have hk : connSlopeK ρ μ ε = μ / ε - Real.pi / 2 := by
    rw [connSlopeK_eq hρ hμ hε.ne', habs, Real.log_one, hS, hcent]
    field_simp [hρ.ne, hε.ne']; ring
  have hm : connSlopeM ρ μ ε = μ / ε - Real.pi / 2 := by
    dsimp [connSlopeM]; rw [hk, hS, hcent]; field_simp [hε.ne']; ring
  refine ⟨by dsimp [threeRegionSlope]; rw [hm, hk, hcent]; simp, ⟨hm, hk⟩, ?_, ?_⟩
  · rw [hm, sub_pos, sub_lt_iff_lt_add, lt_div_iff₀ hε, div_lt_iff₀ hε]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
  · rw [hS, hA, hcent, show -ρ - ρ = 2 * (-ρ) by ring]
    change ε * Real.pi ^ 2 < 2 * (-ρ) * Real.pi ↔ ε < 2 * (-ρ) / Real.pi
    rw [lt_div_iff₀ Real.pi_pos]; constructor <;> intro _ <;> nlinarith [Real.pi_pos]

/-- Exact Jacobian determinant of `(ρ, μ) ↦ (connSlopeM ρ μ ε, connSlopeK ρ μ ε)` for
`ρ < 0 < μ` and `ε ≠ 0` (`PDTV.tex`, lines 437–439). -/
noncomputable def connSlopeMapDet (ρ μ ε : ℝ) : ℝ :=
  2 * Real.pi ^ 2 * (μ - ρ) / (ε * (-ρ) * μ * connParamA ρ μ * Real.sqrt (connParamA ρ μ)) +
    ((μ - ρ) * Real.sqrt (connParamA ρ μ) - ε * connParamA ρ μ) /
      (ε ^ 2 * (μ - ρ) * Real.sqrt (connParamA ρ μ))

private noncomputable def clmEquivOfDet (f : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    (had : (f (1, 0)).1 * (f (0, 1)).2 - (f (0, 1)).1 * (f (1, 0)).2 ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let a := (f (1, 0)).1; let b := (f (0, 1)).1; let c := (f (1, 0)).2; let d := (f (0, 1)).2
  let det := a * d - b * c; have hdet : det ≠ 0 := had
  let mkL := fun x y : ℝ ↦ x • ContinuousLinearMap.fst ℝ ℝ ℝ + y • ContinuousLinearMap.snd ℝ ℝ ℝ
  let inv := (mkL (d / det) (-b / det)).prod (mkL (-c / det) (a / det))
  have hf : ∀ v1 v2 : ℝ, f (v1, v2) = (a * v1 + b * v2, c * v1 + d * v2) := fun v1 v2 ↦ by
    have hv : (v1, v2) = v1 • ((1 : ℝ), (0 : ℝ)) + v2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hv, map_add, map_smul, map_smul]; ext <;> (simp [a, b, c, d]; ring)
  ContinuousLinearEquiv.equivOfInverse f inv
    (fun ⟨_, _⟩ ↦ by ext <;> (simp [inv, mkL, hf]; field_simp [hdet]; dsimp [det]; ring))
    (fun ⟨_, _⟩ ↦ by ext <;> (simp [inv, mkL, hf]; field_simp [hdet]; dsimp [det]; ring))

private theorem hasStrictFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasStrictFDerivAt f f' x) (hg : HasStrictFDerivAt g g' x) (hx : g x ≠ 0) :
    HasStrictFDerivAt (fun y ↦ f y / g y) ((1 / g x) • f' - (f x / g x ^ 2) • g') x := by
  refine (hf.mul ((hasStrictFDerivAt_inv (𝕜 := ℝ) hx).comp x hg)).congr_fderiv ?_
  ext v; simp [ContinuousLinearMap.toSpanSingleton_apply]; field_simp [hx]; ring

private theorem hasStrictFDerivAt_pair_eq {f : ℝ × ℝ → ℝ} {df : (ℝ × ℝ) →L[ℝ] ℝ} {p : ℝ × ℝ}
    {a b : ℝ} (hf : HasStrictFDerivAt f df p) (h : ∀ v1 v2 : ℝ, df (v1, v2) = a * v1 + b * v2) :
    HasStrictFDerivAt f (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
  hf.congr_fderiv (ContinuousLinearMap.ext fun ⟨v1, v2⟩ ↦ by simp [h v1 v2])

private theorem connParamSqrt_hasStrictFDerivAt {ρ μ : ℝ} (hρ : ρ < 0) (hμ : 0 < μ) :
    let u₀ := Real.log (-ρ / μ); let S₀ := Real.sqrt (u₀ ^ 2 + Real.pi ^ 2)
    HasStrictFDerivAt (fun q : ℝ × ℝ ↦ Real.log (-q.1 / q.2))
      ((1 / ρ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 / μ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ρ, μ) ∧
    HasStrictFDerivAt (fun q : ℝ × ℝ ↦ Real.sqrt ((Real.log (-q.1 / q.2)) ^ 2 + Real.pi ^ 2))
      ((u₀ / (S₀ * ρ)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-u₀ / (S₀ * μ)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (ρ, μ) := by
  intro u₀ S₀; have hA₀ : 0 < u₀ ^ 2 + Real.pi ^ 2 := by positivity
  have hS₀ : 0 < S₀ := Real.sqrt_pos.2 hA₀
  have hu := hasStrictFDerivAt_pair_eq ((hasStrictFDerivAt_div_real
    (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (ρ, μ))).neg
    (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (ρ, μ))) hμ.ne').log
    (div_pos (neg_pos.2 hρ) hμ).ne') (a := 1 / ρ) (b := -1 / μ)
    fun _ _ ↦ by simp; field_simp [hρ.ne, hμ.ne']; ring
  have hA := hasStrictFDerivAt_pair_eq ((hu.pow 2).add_const (Real.pi ^ 2))
    (a := 2 * u₀ / ρ) (b := -2 * u₀ / μ) fun _ _ ↦ by simp [u₀]; ring
  refine ⟨hu, hasStrictFDerivAt_pair_eq (HasStrictFDerivAt.sqrt hA hA₀.ne') fun _ _ ↦ by
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]; dsimp [u₀, S₀]; field_simp [hS₀.ne', hρ.ne, hμ.ne']⟩

/-- **Remark 1 (Jacobian determinant and Inverse Function Theorem, `PDTV.tex`, lines 434–446).** -/
theorem connSlopeMap_hasStrictFDerivAt_and_det {ρ μ ε : ℝ}
    (hρ : ρ < 0) (hμ : 0 < μ) (hε : 0 < ε) :
    ∃ fderivΦ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
      HasStrictFDerivAt (fun p : ℝ × ℝ ↦ (connSlopeM p.1 p.2 ε, connSlopeK p.1 p.2 ε))
        fderivΦ (ρ, μ) ∧
      (fderivΦ (1, 0)).1 * (fderivΦ (0, 1)).2 - (fderivΦ (0, 1)).1 * (fderivΦ (1, 0)).2 =
        connSlopeMapDet ρ μ ε ∧
      (ε * connParamA ρ μ < (μ - ρ) * Real.sqrt (connParamA ρ μ) →
        0 < connSlopeMapDet ρ μ ε ∧
        ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), (ρ, μ) ∈ e.source ∧
          ∀ q ∈ e.source, e q = (connSlopeM q.1 q.2 ε, connSlopeK q.1 q.2 ε)) := by
  let L : ℝ × ℝ → ℝ := fun q ↦ Real.log (-q.1 / q.2)
  let S : ℝ × ℝ → ℝ := fun q ↦ Real.sqrt (L q ^ 2 + Real.pi ^ 2)
  let u₀ := L (ρ, μ); let A₀ := u₀ ^ 2 + Real.pi ^ 2; let S₀ := Real.sqrt A₀
  have hA₀ : 0 < A₀ := (by positivity); have hS₀ : 0 < S₀ := Real.sqrt_pos.2 hA₀
  have hS₀_sq : S₀ ^ 2 = u₀ ^ 2 + Real.pi ^ 2 := Real.sq_sqrt hA₀.le
  have hsub₀ : μ - ρ ≠ 0 := (sub_pos.2 (hρ.trans hμ)).ne'
  let fst := ContinuousLinearMap.fst ℝ ℝ ℝ; let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfst := hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (ρ, μ))
  have hsnd := hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (ρ, μ))
  obtain ⟨hu_s, hS_s⟩ := connParamSqrt_hasStrictFDerivAt hρ hμ
  let aF := -ε⁻¹ - u₀ / (S₀ * ρ); let bF := ε⁻¹ + u₀ / (S₀ * μ)
  let aG := 2 * Real.pi ^ 2 / (ρ * S₀ ^ 3) - ε⁻¹ + (S₀ + u₀ / S₀) / (μ - ρ) + ρ * S₀ / (μ - ρ) ^ 2
  let bG := -2 * Real.pi ^ 2 / (μ * S₀ ^ 3) - ρ * u₀ / (μ * S₀ * (μ - ρ)) - ρ * S₀ / (μ - ρ) ^ 2
  have hF_s := hasStrictFDerivAt_pair_eq (((hsnd.sub hfst).const_mul ε⁻¹).sub hS_s)
    (a := aF) (b := bF) fun _ _ ↦ by
      simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]; dsimp [aF, bF, u₀, S₀, L]; ring
  have hG_s := hasStrictFDerivAt_pair_eq (((hasStrictFDerivAt_div_real (hu_s.const_mul 2) hS_s
      hS₀.ne').sub (hfst.const_mul ε⁻¹)).add (hasStrictFDerivAt_div_real (hfst.mul hS_s)
      (hsnd.sub hfst) hsub₀)) (a := aG) (b := bG) fun _ _ ↦ by
      simp only [add_apply, sub_apply, smul_apply, Pi.mul_apply, Pi.sub_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      rw [show Real.log (-ρ / μ) = u₀ from rfl, show Real.sqrt (u₀ ^ 2 + Real.pi ^ 2) = S₀ from rfl]
      dsimp only [aG, bG]; field_simp [hρ.ne, hμ.ne', hS₀.ne', hsub₀, hε.ne']
      rw [show S₀ ^ 4 = (S₀ ^ 2) ^ 2 by ring, hS₀_sq]; ring
  have hev : (fun q ↦ (ε⁻¹ * (q.2 - q.1) - S q - (2 * L q / S q - ε⁻¹ * q.1 +
        q.1 * S q / (q.2 - q.1)), 2 * L q / S q - ε⁻¹ * q.1 + q.1 * S q / (q.2 - q.1)))
      =ᶠ[𝓝 (ρ, μ)] (fun p : ℝ × ℝ ↦ (connSlopeM p.1 p.2 ε, connSlopeK p.1 p.2 ε)) := by
    filter_upwards [(isOpen_Iio.prod isOpen_Ioi).mem_nhds ⟨hρ, hμ⟩] with q ⟨hq1, hq2⟩
    have habs : |q.1 / q.2| = -q.1 / q.2 := by rw [abs_div, abs_of_neg hq1, abs_of_pos hq2]
    have hK : connSlopeK q.1 q.2 ε = 2 * L q / S q - ε⁻¹ * q.1 + q.1 * S q / (q.2 - q.1) := by
      rw [connSlopeK_eq hq1 hq2 hε.ne']; dsimp [connParamA, L, S]; rw [habs]
      field_simp [sub_ne_zero.2 (hq1.trans hq2).ne', hε.ne',
        (Real.sqrt_pos.2 (by positivity : 0 < L q ^ 2 + Real.pi ^ 2)).ne']; ring
    exact Prod.ext (by dsimp [connSlopeM, connParamA, L, S]; rw [habs, hK]; ring) hK.symm
  let dΦ := ((aF - aG) • fst + (bF - bG) • snd).prod (aG • fst + bG • snd)
  have hstrict : HasStrictFDerivAt (fun p : ℝ × ℝ ↦ (connSlopeM p.1 p.2 ε, connSlopeK p.1 p.2 ε))
      dΦ (ρ, μ) := (((hF_s.sub hG_s).prodMk hG_s).congr_of_eventuallyEq hev).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by ext <;> simp [dΦ, fst, snd]; ring)
  have hA_eq : A₀ = connParamA ρ μ := by
    dsimp [A₀, u₀, L, connParamA]; rw [abs_div, abs_of_neg hρ, abs_of_pos hμ]
  have hdet : (dΦ (1, 0)).1 * (dΦ (0, 1)).2 - (dΦ (0, 1)).1 * (dΦ (1, 0)).2 =
      connSlopeMapDet ρ μ ε := by
    rw [connSlopeMapDet, ← hA_eq, show Real.sqrt A₀ = S₀ from rfl,
      show A₀ = S₀ ^ 2 from hS₀_sq.symm]
    simp only [dΦ, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, fst, snd]
    dsimp only [aF, bF, aG, bG]; field_simp [hε.ne', hρ.ne, hμ.ne', hsub₀, hS₀.ne']; ring
  refine ⟨dΦ, hstrict, hdet, fun hcond ↦ ?_⟩
  have hD_pos : 0 < connSlopeMapDet ρ μ ε := by
    have := connParamA_pos ρ μ; have := Real.sqrt_pos.2 this
    have := sub_pos.2 (hρ.trans hμ); have := neg_pos.2 hρ
    exact add_pos (by positivity) (div_pos (sub_pos.2 hcond) (by positivity))
  have he := hstrict.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl :
    dΦ = (clmEquivOfDet dΦ (hdet.symm ▸ hD_pos.ne') : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))
  exact ⟨hD_pos, he.toOpenPartialHomeomorph _, he.mem_toOpenPartialHomeomorph_source, fun _ _ ↦ rfl⟩

/-! ### 5. Definitional expansions for downstream modules -/

/-- Definitional expansion of `threeRegionMap`. -/
theorem threeRegionMap_def (m k ρ μ x : ℝ) :
    threeRegionMap m k ρ μ x = Dynamics.threeZoneLinear (-m) k (-m * ρ) (k * μ) ρ μ x := rfl

/-- Definitional expansion of `threeRegionSlope`. -/
theorem threeRegionSlope_def (m k ρ μ : ℝ) :
    threeRegionSlope m k ρ μ = (m * ρ + k * μ) / (μ - ρ) := rfl

/-- Definitional expansion of `threeRegionIntercept`. -/
theorem threeRegionIntercept_def (m k ρ μ : ℝ) :
    threeRegionIntercept m k ρ μ = -ρ * μ * (k + m) / (μ - ρ) := rfl

/-- Definitional expansion of `threeRegionVec`. -/
theorem threeRegionVec_def (m k ρ μ ε : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    threeRegionVec m k ρ μ ε u =
      WithLp.toLp 2 ![threeRegionMap m k ρ μ (u 0) - u 1, u 0 - u 2, ε] := rfl

/-- Definitional expansion of `threeRegionFlow`. -/
theorem threeRegionFlow_def (m k ρ μ ε : ℝ) (hρ : ρ < 0) (hμ : 0 < μ) :
    threeRegionFlow m k ρ μ ε hρ hμ =
      TauCeti.flowOfLipschitz (threeRegionVec m k ρ μ ε)
        (lipschitzWith_threeRegionVec m k ρ μ ε hρ hμ) := rfl

/-- Definitional expansion of `threeRegionSlowAttracting`. -/
theorem threeRegionSlowAttracting_def (m ρ ε : ℝ) :
    threeRegionSlowAttracting m ρ ε =
      { u : EuclideanSpace ℝ (Fin 3) |
        u 0 ≤ ρ ∧ u 1 = -m * u 0 - ε ∧ u 2 = u 0 + m * ε } := by
  rw [threeRegionSlowAttracting]

/-- Definitional expansion of `threeRegionSlowRepelling`. -/
theorem threeRegionSlowRepelling_def (k μ ε : ℝ) :
    threeRegionSlowRepelling k μ ε =
      { u : EuclideanSpace ℝ (Fin 3) |
        μ ≤ u 0 ∧ u 1 = k * u 0 - ε ∧ u 2 = u 0 - k * ε } := by
  rw [threeRegionSlowRepelling]

/-- Definitional expansion of `threeRegionSlowCentral`. -/
theorem threeRegionSlowCentral_def (l n ρ μ ε : ℝ) :
    threeRegionSlowCentral l n ρ μ ε =
      { u : EuclideanSpace ℝ (Fin 3) |
        u 0 ∈ Icc ρ μ ∧ u 1 = l * u 0 + n - ε ∧ u 2 = u 0 - ε * l } := by
  rw [threeRegionSlowCentral]

/-- Definitional expansion of `threeRegionPointA`. -/
theorem threeRegionPointA_def (m ρ ε : ℝ) :
    threeRegionPointA m ρ ε = WithLp.toLp 2 ![ρ, -m * ρ - ε, ρ + m * ε] := rfl

/-- Definitional expansion of `threeRegionPointR`. -/
theorem threeRegionPointR_def (k μ ε : ℝ) :
    threeRegionPointR k μ ε = WithLp.toLp 2 ![μ, k * μ - ε, μ - k * ε] := rfl

/-- Definitional expansion of `threeRegionSolC`. -/
theorem threeRegionSolC_def (l n ε t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    threeRegionSolC l n ε t p =
      let zt := p 2 + ε * t
      let ξ := Dynamics.focusFreq l
      let aC := p 0 - (p 2 + l * ε)
      let bC := (l / 2 * (p 0 + p 2 + l * ε) + n - (p 1 + ε)) / ξ
      let cC := p 1 - (l * (p 2 + l * ε) + n - ε)
      let dC := (l ^ 2 * (p 2 + l * ε) + 2 * (p 0 - (p 2 + l * ε)) + l * (n - (p 1 + ε))) /
        (2 * ξ)
      WithLp.toLp 2
        ![zt + l * ε + Real.exp (l / 2 * t) * (aC * Real.cos (ξ * t) + bC * Real.sin (ξ * t)),
          l * (zt + l * ε) + n - ε +
            Real.exp (l / 2 * t) * (cC * Real.cos (ξ * t) + dC * Real.sin (ξ * t)), zt] := rfl

/-- Definitional expansion of `connParamA`. -/
theorem connParamA_def (ρ μ : ℝ) :
    connParamA ρ μ = (Real.log |ρ / μ|) ^ 2 + Real.pi ^ 2 := rfl

/-- Definitional expansion of `connSlopeK`. -/
theorem connSlopeK_def (ρ μ ε : ℝ) :
    connSlopeK ρ μ ε =
      (-1 / (μ - ρ)) * (2 * Real.log |ρ / μ| * (ρ - μ) / Real.sqrt (connParamA ρ μ) +
        (ρ / ε) * (μ - ρ - ε * Real.sqrt (connParamA ρ μ))) := rfl

/-- Definitional expansion of `connSlopeM`. -/
theorem connSlopeM_def (ρ μ ε : ℝ) :
    connSlopeM ρ μ ε = (μ - ρ) / ε - connSlopeK ρ μ ε - Real.sqrt (connParamA ρ μ) := rfl

/-- Definitional expansion of `connFlightTime`. -/
theorem connFlightTime_def (ρ μ ε : ℝ) :
    connFlightTime ρ μ ε = (μ - ρ) / ε - (connSlopeK ρ μ ε + connSlopeM ρ μ ε) := rfl

end Papers.arxiv_2111_12416
