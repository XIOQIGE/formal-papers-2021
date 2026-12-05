/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Taghavi, "A Dynamical approach to
   Quasi-Analytic type Problems", arXiv:2103.16343v2, https://arxiv.org/abs/2103.16343v2. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16343.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import TauCeti.Analysis.ODE.LyapunovPerron.Basic

/-!
# ODE Uniqueness, Local Existence, and Exponential Contraction Near a Hyperbolic Sink

Formalization of the ODE foundations (Eq. (2)) and Theorem 3 of Ali Taghavi,
*"A Dynamical Approach to Quasi-Analytic type Problems"* (`arXiv:2103.16343v2`):

1. **Radial truncation (`radialTrunc`, `lipschitzWith_radialTrunc`)**:
   1-Lipschitz metric projection onto `closedBall (0 : EuclideanSpace ℝ (Fin n)) r`.
2. **Uniqueness and local Picard–Lindelöf existence (`eqOn_of_isIntegralCurveOn_Icc`,
   `exists_isIntegralCurveOn_Icc_of_lipschitzOn`)**:
   integral curves of a locally Lipschitz autonomous vector field `X` with the same initial value
   agree on `[a, b]` whenever both remain in the Lipschitz domain, and local solutions exist on
   `[t₀, t₀ + τ]` for `L * τ ≤ a - r`.
3. **Hyperbolic sink contraction (`hyperbolicSink_exists_exp_opNorm_bound`,
   `hyperbolicSink_exists_exp_decay`)**:
   if `a ∈ U` (`U` open in `EuclideanSpace ℝ (Fin n)`) is a hyperbolic sink of a `C^1` vector
   field `X` (`IsHyperbolicSink X a`), then there exist an open neighborhood `V ⊆ U` of `a` and
   constants `θ > 0`, `lam > 0` such that every `x ∈ V` admits a unique forward integral curve `φ`
   on `[0, ∞)` starting at `x`, remaining in `U`, and satisfying
   `‖φ t - a‖ ≤ θ * Real.exp (-lam * t) * ‖x - a‖` for all `t ≥ 0`.

## Main declarations

* `Papers.arxiv_2103_16343.eqOn_of_isIntegralCurveOn_Icc`: uniqueness of autonomous ODE
  solutions on `[a, b]`.
* `Papers.arxiv_2103_16343.exists_isIntegralCurveOn_Icc_of_lipschitzOn`: local existence of
  autonomous ODE solutions on `[t₀, t₀ + τ]`.
* `Papers.arxiv_2103_16343.hyperbolicSink_exists_exp_opNorm_bound`: exponential operator-norm
  decay `‖NormedSpace.exp (t • fderiv ℝ X a)‖ ≤ K * Real.exp (-α * t)` for `t ≥ 0`.
* `Papers.arxiv_2103_16343.hyperbolicSink_exists_exp_decay`: Theorem 3, local
  exponential contraction toward a hyperbolic sink.

## Source correspondence

* `main.tex` (`arXiv:2103.16343v2`):
  * Autonomous ODE preliminaries (Eq. (2), line 68):
    `eqOn_of_isIntegralCurveOn_Icc`, `exists_isIntegralCurveOn_Icc_of_lipschitzOn`.
  * Theorem 3 (lines 69–73): `hyperbolicSink_exists_exp_decay`.
-/

noncomputable section

public section

open Filter Metric Set Topology
open scoped ContDiff NNReal RealInnerProductSpace

namespace Papers.arxiv_2103_16343

/-! ### 1. Radial Truncation on Euclidean Space -/

section RadialTrunc

variable {n : ℕ}

/-- Radial truncation (metric projection) onto `closedBall (0 : EuclideanSpace ℝ (Fin n)) r`. -/
private def radialTrunc (r : ℝ) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if ‖y‖ ≤ r then y else (r / ‖y‖) • y

private lemma radialTrunc_of_norm_le {r : ℝ} {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ ≤ r) :
    radialTrunc r y = y := by
  simp [radialTrunc, hy]

private lemma norm_radialTrunc_le {r : ℝ} (hr : 0 ≤ r) (y : EuclideanSpace ℝ (Fin n)) :
    ‖radialTrunc r y‖ ≤ r := by
  unfold radialTrunc
  split_ifs with hy
  · exact hy
  · have hy_pos : 0 < ‖y‖ := hr.trans_lt (not_le.mp hy)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr hy_pos.le),
      div_mul_cancel₀ _ hy_pos.ne']

private lemma inner_sub_radialTrunc_nonpos {r : ℝ} (hr : 0 ≤ r)
    (x z : EuclideanSpace ℝ (Fin n)) (hz : ‖z‖ ≤ r) :
    inner (𝕜 := ℝ) (x - radialTrunc r x) (z - radialTrunc r x) ≤ 0 := by
  unfold radialTrunc
  split_ifs with hx
  · simp
  · have hx_pos : 0 < ‖x‖ := hr.trans_lt (not_le.mp hx)
    have hcoeff : 0 ≤ 1 - r / ‖x‖ := sub_nonneg.mpr ((div_le_one hx_pos).mpr (not_le.mp hx).le)
    have hx_sub : x - (r / ‖x‖) • x = (1 - r / ‖x‖) • x := by
      rw [sub_smul, one_smul]
    rw [hx_sub, real_inner_smul_left]
    refine mul_nonpos_of_nonneg_of_nonpos hcoeff ?_
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hcs : inner (𝕜 := ℝ) x z ≤ ‖x‖ * ‖z‖ := real_inner_le_norm x z
    have hxz : ‖x‖ * ‖z‖ ≤ ‖x‖ * r := mul_le_mul_of_nonneg_left hz hx_pos.le
    have hxx : r / ‖x‖ * ‖x‖ ^ 2 = ‖x‖ * r := by
      rw [sq, ← mul_assoc, div_mul_cancel₀ _ hx_pos.ne', mul_comm]
    linarith

private lemma lipschitzWith_radialTrunc {r : ℝ} (hr : 0 ≤ r) :
    LipschitzWith 1 (radialTrunc (n := n) r) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  let u : EuclideanSpace ℝ (Fin n) := radialTrunc r x
  let v : EuclideanSpace ℝ (Fin n) := radialTrunc r y
  have hu_le : ‖u‖ ≤ r := norm_radialTrunc_le hr x
  have hv_le : ‖v‖ ≤ r := norm_radialTrunc_le hr y
  have h1 : inner (𝕜 := ℝ) (x - u) (v - u) ≤ 0 := inner_sub_radialTrunc_nonpos hr x v hv_le
  have h2 : inner (𝕜 := ℝ) (y - v) (u - v) ≤ 0 := inner_sub_radialTrunc_nonpos hr y u hu_le
  have hid : u - v = (x - y) - (x - u) + (y - v) := by abel
  have hneg_inner : inner (𝕜 := ℝ) (x - u) (u - v) = -inner (𝕜 := ℝ) (x - u) (v - u) := by
    rw [← neg_sub v u, inner_neg_right]
  have hsq : ‖u - v‖ ^ 2 ≤ ‖x - y‖ * ‖u - v‖ := by
    calc ‖u - v‖ ^ 2 = inner (𝕜 := ℝ) (u - v) (u - v) := (real_inner_self_eq_norm_sq _).symm
      _ = inner (𝕜 := ℝ) ((x - y) - (x - u) + (y - v)) (u - v) := by rw [← hid]
      _ = inner (𝕜 := ℝ) (x - y) (u - v) + inner (𝕜 := ℝ) (x - u) (v - u) +
            inner (𝕜 := ℝ) (y - v) (u - v) := by
          rw [inner_add_left, inner_sub_left, hneg_inner]
          ring
      _ ≤ inner (𝕜 := ℝ) (x - y) (u - v) := by linarith
      _ ≤ ‖x - y‖ * ‖u - v‖ := real_inner_le_norm _ _
  rcases eq_or_lt_of_le (norm_nonneg (u - v)) with h0 | hpos
  · rw [← h0]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hpos

end RadialTrunc

/-! ### 2. Uniqueness and Local Existence for Autonomous Vector Fields -/

section LocalODE

/-- **Uniqueness of autonomous ODE trajectories**: if `X : E → E` is `K`-Lipschitz on `S` and
`γ₁, γ₂ : ℝ → E` are continuous on `[a, b]`, have right derivatives `X (γᵢ t)` on `[a, b)`,
remain in `S` on `[a, b)`, and satisfy `γ₁ a = γ₂ a`, then `γ₁ t = γ₂ t` for all `t ∈ [a, b]`. -/
theorem eqOn_of_isIntegralCurveOn_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : E → E} {S : Set E} {K : ℝ≥0}
    (hX : LipschitzOnWith K X S) {a b : ℝ} {γ₁ γ₂ : ℝ → E}
    (hγ₁_cont : ContinuousOn γ₁ (Icc a b))
    (hγ₁_deriv : ∀ t ∈ Ico a b, HasDerivWithinAt γ₁ (X (γ₁ t)) (Ici t) t)
    (hγ₁_mem : ∀ t ∈ Ico a b, γ₁ t ∈ S)
    (hγ₂_cont : ContinuousOn γ₂ (Icc a b))
    (hγ₂_deriv : ∀ t ∈ Ico a b, HasDerivWithinAt γ₂ (X (γ₂ t)) (Ici t) t)
    (hγ₂_mem : ∀ t ∈ Ico a b, γ₂ t ∈ S)
    (ha : γ₁ a = γ₂ a) :
    EqOn γ₁ γ₂ (Icc a b) := by
  intro t ht
  have hdist := dist_le_of_approx_trajectories_ODE_of_mem
    (v := fun _ y ↦ X y) (s := fun _ ↦ S) (K := K) (εf := 0) (εg := 0) (δ := 0)
    (fun _ _ ↦ hX) hγ₁_cont hγ₁_deriv (fun s _ ↦ by simp) hγ₁_mem
    hγ₂_cont hγ₂_deriv (fun s _ ↦ by simp) hγ₂_mem (by simp [ha]) t ht
  rw [add_zero, gronwallBound_ε0_δ0] at hdist
  exact dist_le_zero.mp hdist

/-- **Local Picard–Lindelöf existence on Euclidean space**: if `X` is `K`-Lipschitz and bounded
by `L` on `closedBall x₀ a`, and `0 ≤ τ` satisfies `L * τ ≤ a - r`, then for any
`x ∈ closedBall x₀ r` there exists a trajectory `γ` on `[t₀, t₀ + τ]` starting at `x` and
remaining in `closedBall x₀ a`. -/
theorem exists_isIntegralCurveOn_Icc_of_lipschitzOn {n : ℕ}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ x : EuclideanSpace ℝ (Fin n)} {a r L K : ℝ≥0} {t₀ τ : ℝ} (hτ : 0 ≤ τ)
    (hlip : LipschitzOnWith K X (closedBall x₀ a))
    (hnorm : ∀ y ∈ closedBall x₀ a, ‖X y‖ ≤ L)
    (hmul : (L : ℝ) * τ ≤ (a : ℝ) - (r : ℝ))
    (hx : x ∈ closedBall x₀ r) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), γ t₀ = x ∧
      IsIntegralCurveOn γ (fun _ ↦ X) (Icc t₀ (t₀ + τ)) ∧
      ∀ t ∈ Icc t₀ (t₀ + τ), γ t ∈ closedBall x₀ a := by
  let Xtilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ X (x₀ + radialTrunc a (y - x₀))
  have hproj_mem (y : EuclideanSpace ℝ (Fin n)) :
      x₀ + radialTrunc a (y - x₀) ∈ closedBall x₀ a := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact norm_radialTrunc_le a.coe_nonneg (y - x₀)
  have hXtilde_eq {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ closedBall x₀ a) :
      Xtilde y = X y := by
    have hnorm_sub : ‖y - x₀‖ ≤ a := by simpa [mem_closedBall, dist_eq_norm] using hy
    simp [Xtilde, radialTrunc_of_norm_le hnorm_sub]
  have hXtilde_lip : LipschitzWith K Xtilde := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro y₁ y₂
    have h1 := hlip.dist_le_mul _ (hproj_mem y₁) _ (hproj_mem y₂)
    have h2 : dist (x₀ + radialTrunc a (y₁ - x₀)) (x₀ + radialTrunc a (y₂ - x₀)) =
        dist (radialTrunc a (y₁ - x₀)) (radialTrunc a (y₂ - x₀)) :=
      dist_add_left x₀ _ _
    have h3 := (lipschitzWith_radialTrunc a.coe_nonneg).dist_le_mul (y₁ - x₀) (y₂ - x₀)
    have h4 : dist (y₁ - x₀) (y₂ - x₀) = dist y₁ y₂ := dist_sub_right y₁ y₂ x₀
    simp only [NNReal.coe_one, one_mul] at h3
    calc dist (Xtilde y₁) (Xtilde y₂)
        ≤ K * dist (x₀ + radialTrunc a (y₁ - x₀)) (x₀ + radialTrunc a (y₂ - x₀)) := h1
      _ = K * dist (radialTrunc a (y₁ - x₀)) (radialTrunc a (y₂ - x₀)) := by rw [h2]
      _ ≤ K * dist (y₁ - x₀) (y₂ - x₀) := mul_le_mul_of_nonneg_left h3 K.coe_nonneg
      _ = K * dist y₁ y₂ := by rw [h4]
  have ht₀_mem : t₀ ∈ Icc t₀ (t₀ + τ) := left_mem_Icc.mpr (le_add_of_nonneg_right hτ)
  have hPL : IsPicardLindelof (fun _ y ↦ Xtilde y) ⟨t₀, ht₀_mem⟩ x₀ a r L K :=
    { lipschitzOnWith := fun _ _ ↦ hXtilde_lip.lipschitzOnWith
      continuousOn := fun _ _ ↦ continuousOn_const
      norm_le := fun _ _ y _ ↦ hnorm _ (hproj_mem y)
      mul_max_le := by
        have hmax : max (t₀ + τ - t₀) (t₀ - t₀) = τ := by simp [max_eq_left hτ]
        rw [hmax]
        exact hmul }
  obtain ⟨γ, hγ₀, hγ_deriv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt hx
  have hmem_ball : ∀ t ∈ Icc t₀ (t₀ + τ), γ t ∈ closedBall x₀ a := by
    intro t ht
    have hγ_cont : ContinuousOn γ (Icc t₀ (t₀ + τ)) :=
      fun s hs ↦ (hγ_deriv s hs).continuousWithinAt
    have hcont_sub : ContinuousOn (fun s ↦ γ s - x) (Icc t₀ (t₀ + τ)) :=
      hγ_cont.sub continuousOn_const
    have hderiv_right : ∀ s ∈ Ico t₀ (t₀ + τ),
        HasDerivWithinAt (fun u ↦ γ u - x) (Xtilde (γ s)) (Ici s) s := by
      intro s hs
      have hd1 : HasDerivWithinAt γ (Xtilde (γ s)) (Icc s (t₀ + τ)) s :=
        (hγ_deriv s (Ico_subset_Icc_self hs)).mono (Icc_subset_Icc_left hs.1)
      simpa using (hd1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hs.2)).sub_const x
    have hγ₀' : γ t₀ = x := hγ₀
    have hbound := norm_le_gronwallBound_of_norm_deriv_right_le (δ := (0 : ℝ)) (K := (0 : ℝ))
      (ε := (L : ℝ)) hcont_sub hderiv_right (by simp [hγ₀'])
      (fun s _ ↦ by
        dsimp only [Xtilde]
        simpa using hnorm _ (hproj_mem (γ s))) t ht
    simp only [gronwallBound_K0, zero_add] at hbound
    rw [mem_closedBall, dist_eq_norm]
    have hx_sub : ‖x - x₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx
    calc ‖γ t - x₀‖ = ‖(γ t - x) + (x - x₀)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖γ t - x‖ + ‖x - x₀‖ := norm_add_le _ _
      _ ≤ (L : ℝ) * (t - t₀) + (r : ℝ) := add_le_add hbound hx_sub
      _ ≤ (L : ℝ) * τ + (r : ℝ) := by gcongr; exact sub_le_iff_le_add'.mpr ht.2
      _ ≤ (a : ℝ) := by linarith
  refine ⟨γ, hγ₀, fun t ht ↦ ?_, hmem_ball⟩
  dsimp only
  rw [← hXtilde_eq (hmem_ball t ht)]
  exact hγ_deriv t ht

end LocalODE

/-! ### 3. Exponential Contraction Near a Hyperbolic Sink (Theorem 3) -/

section HyperbolicSink

variable {n : ℕ}

/-- **Linear hyperbolic sink decay**: if `a` is a hyperbolic sink of `X` on
`EuclideanSpace ℝ (Fin n)`, then `‖NormedSpace.exp (t • fderiv ℝ X a)‖ ≤ K * Real.exp (-α * t)`
for all `t ≥ 0` and some constants `K > 0`, `α > 0`. -/
theorem hyperbolicSink_exists_exp_opNorm_bound
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {a : EuclideanSpace ℝ (Fin n)} (hsink : IsHyperbolicSink X a) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • fderiv ℝ X a)‖ ≤ K * Real.exp (-α * t) := by
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fderiv ℝ X a
  have haeval_toLin : ∀ p : Polynomial ℝ,
      (Polynomial.aeval A p : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)).toLinearMap =
        Polynomial.aeval (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | monomial k c =>
      ext v
      simp [Polynomial.aeval_monomial, ContinuousLinearMap.toLinearMap_pow]
  have haeval : Polynomial.aeval A (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)).charpoly = 0 := by
    refine ContinuousLinearMap.coe_injective ?_
    rw [haeval_toLin, ContinuousLinearMap.toLinearMap_zero]
    exact LinearMap.aeval_self_charpoly _
  refine A.exists_norm_exp_smul_le_of_aeval_eq_zero haeval fun z hz ↦ ?_
  have hroot_map : ((A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)).charpoly.map (algebraMap ℝ ℂ)).IsRoot z := by
    rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
    exact hz
  rw [← LinearMap.charpoly_baseChange] at hroot_map
  have heig : Module.End.HasEigenvalue ((A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)).baseChange ℂ) z :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly _ z).mpr hroot_map
  exact hsink.2.2 z heig

/-- **Theorem 3 (`arXiv:2103.16343v2`)**: let `a ∈ U` (`U` open in
`EuclideanSpace ℝ (Fin n)`) be a hyperbolic sink of a `C^1` vector field `X`. Then there exist an
open neighborhood `V ⊆ U` of `a` and constants `θ > 0`, `lam > 0` such that every `x ∈ V` admits
a unique forward integral curve `φ` on `[0, ∞)` starting at `x`, remaining in `U`, and
satisfying `‖φ t - a‖ ≤ θ * Real.exp (-lam * t) * ‖x - a‖` for all `t ≥ 0`. -/
theorem hyperbolicSink_exists_exp_decay
    {U : Set (EuclideanSpace ℝ (Fin n))} {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {a : EuclideanSpace ℝ (Fin n)} (hU : IsOpen U) (ha : a ∈ U)
    (hX : ContDiffOn ℝ 1 X U) (hsink : IsHyperbolicSink X a) :
    ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧
      ∃ θ lam : ℝ, 0 < θ ∧ 0 < lam ∧
        ∀ x ∈ V, ∃ φ : ℝ → EuclideanSpace ℝ (Fin n),
          φ 0 = x ∧
          IsIntegralCurveOn φ (fun _ ↦ X) (Ici 0) ∧
          (∀ t ∈ Ici (0 : ℝ), φ t ∈ U) ∧
          (∀ t ∈ Ici (0 : ℝ), ‖φ t - a‖ ≤ θ * Real.exp (-lam * t) * ‖x - a‖) ∧
          (∀ ψ : ℝ → EuclideanSpace ℝ (Fin n),
            ψ 0 = x → IsIntegralCurveOn ψ (fun _ ↦ X) (Ici 0) → EqOn ψ φ (Ici 0)) := by
  obtain ⟨K₀, α₀, hK₀, hα₀, hexp⟩ := hyperbolicSink_exists_exp_opNorm_bound hsink
  let K : ℝ≥0 := ⟨K₀, hK₀.le⟩
  let α : ℝ≥0 := ⟨α₀, hα₀.le⟩
  have hα : (0 : ℝ) < (α : ℝ) := hα₀
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fderiv ℝ X a
  have hε_pos : 0 < α₀ / (8 * K₀) := by positivity
  let ε : ℝ≥0 := ⟨α₀ / (8 * K₀), hε_pos.le⟩
  have hsmall : 2 * K * ε < α := by
    rw [← NNReal.coe_lt_coe]
    change 2 * K₀ * (α₀ / (8 * K₀)) < α₀
    have hK₀_ne : K₀ ≠ 0 := hK₀.ne'
    have h4 : 2 * K₀ * (α₀ / (8 * K₀)) = α₀ / 4 := by field_simp [hK₀_ne]; ring
    linarith
  let β : ℝ := α₀ / 4
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  have hβα : 2 * (K : ℝ) * (ε : ℝ) < (α : ℝ) - β := by
    change 2 * K₀ * (α₀ / (8 * K₀)) < α₀ - α₀ / 4
    have hK₀_ne : K₀ ≠ 0 := hK₀.ne'
    have h4 : 2 * K₀ * (α₀ / (8 * K₀)) = α₀ / 4 := by field_simp [hK₀_ne]; ring
    linarith
  -- Remainder `R y = X (a + y) - A y` is `C^1` near `0` with `R 0 = 0` and `fderiv ℝ R 0 = 0`.
  let R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ X (a + y) - A y
  have hshift_cd : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ a + y) :=
    contDiff_const.add contDiff_id
  have hX_shift_cd : ContDiffAt ℝ 1 (fun y ↦ X (a + y)) 0 := by
    have h0 : ContDiffAt ℝ 1 X (a + 0) := by simpa using hX.contDiffAt (hU.mem_nhds ha)
    exact h0.comp 0 hshift_cd.contDiffAt
  have hR_cd : ContDiffAt ℝ 1 R 0 := hX_shift_cd.sub A.contDiff.contDiffAt
  have hR0 : R 0 = 0 := by
    have hXa : X a = 0 := hsink.2.1
    simp [R, hXa]
  have hfd_shift : fderiv ℝ (fun y ↦ X (a + y)) 0 = A := by
    have h0 : DifferentiableAt ℝ X (a + 0) := by
      simpa using (hX.differentiableOn one_ne_zero a ha).differentiableAt (hU.mem_nhds ha)
    have hcomp := h0.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin n))
      ((hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin n))).const_add a)
    have hf := hcomp.fderiv
    rw [add_zero, ContinuousLinearMap.comp_id] at hf
    exact hf
  have hfd0 : fderiv ℝ R 0 = 0 := by
    have h1 := (hX_shift_cd.differentiableAt one_ne_zero).hasFDerivAt.sub A.hasFDerivAt
    have hf := h1.fderiv
    rw [hfd_shift, sub_self] at hf
    exact hf
  have hfd_cont : ContinuousAt (fderiv ℝ R) 0 := hR_cd.continuousAt_fderiv one_ne_zero
  have hfd_norm : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), ‖fderiv ℝ R y‖ ≤ ε :=
    hfd_cont.norm.tendsto.eventually
      (ge_mem_nhds (by simpa [hfd0] using (show (0 : ℝ) < (ε : ℝ) from hε_pos)))
  obtain ⟨W, hW_nhds, hW_cd⟩ := hR_cd.contDiffOn (m := (1 : ℕ)) le_rfl (by simp)
  have hU_shift : (fun y : EuclideanSpace ℝ (Fin n) ↦ a + y) ⁻¹' U ∈ 𝓝 0 :=
    hshift_cd.continuous.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds ha)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (Filter.inter_mem hW_nhds (Filter.inter_mem hU_shift hfd_norm))
  let r₀ : ℝ := r₁ / 2
  have hr₀ : 0 < r₀ := half_pos hr₁
  have hclosed_sub : closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀ ⊆ ball 0 r₁ :=
    closedBall_subset_ball (half_lt_self hr₁)
  have hR_lipOn : LipschitzOnWith ε R (closedBall 0 r₀) := by
    refine Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun y hy ↦
        ((hW_cd.differentiableOn one_ne_zero y (hball₁ (hclosed_sub hy)).1).differentiableAt
          (Filter.mem_of_superset (isOpen_ball.mem_nhds (hclosed_sub hy))
            fun _ hz ↦ (hball₁ hz).1)).hasFDerivAt.hasFDerivWithinAt)
      (fun y hy ↦ ?_) (convex_closedBall 0 r₀)
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hball₁ (hclosed_sub hy)).2.2
  -- Hence `X y = A (y - a) + R (y - a)` is `(‖A‖₊ + ε)`-Lipschitz on `closedBall a r₀`.
  have hX_lipOn : LipschitzOnWith (‖A‖₊ + ε) X (closedBall a r₀) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro y₁ hy₁ y₂ hy₂
    have hz₁ : y₁ - a ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀ := by
      simpa [mem_closedBall, dist_eq_norm] using hy₁
    have hz₂ : y₂ - a ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀ := by
      simpa [mem_closedBall, dist_eq_norm] using hy₂
    have hR_dist : dist (R (y₁ - a)) (R (y₂ - a)) ≤ (ε : ℝ) * dist y₁ y₂ := by
      simpa [dist_sub_right] using hR_lipOn.dist_le_mul _ hz₁ _ hz₂
    have hX_diff : X y₁ - X y₂ = A (y₁ - y₂) + (R (y₁ - a) - R (y₂ - a)) := by
      have h1 : R (y₁ - a) = X y₁ - A (y₁ - a) := by simp [R]
      have h2 : R (y₂ - a) = X y₂ - A (y₂ - a) := by simp [R]
      have hA : A (y₁ - y₂) = A (y₁ - a) - A (y₂ - a) := by
        rw [← sub_sub_sub_cancel_right y₁ y₂ a, map_sub]
      rw [h1, h2, hA]
      abel
    rw [dist_eq_norm, hX_diff]
    calc ‖A (y₁ - y₂) + (R (y₁ - a) - R (y₂ - a))‖
        ≤ ‖A (y₁ - y₂)‖ + ‖R (y₁ - a) - R (y₂ - a)‖ := norm_add_le _ _
      _ ≤ ‖A‖ * ‖y₁ - y₂‖ + (ε : ℝ) * dist y₁ y₂ :=
          add_le_add (A.le_opNorm _) (by simpa [dist_eq_norm] using hR_dist)
      _ = ((‖A‖₊ + ε : ℝ≥0) : ℝ) * dist y₁ y₂ := by
          simp [dist_eq_norm, add_mul]
  -- Globally `ε`-Lipschitz extension `N y = R (radialTrunc r₀ y)`.
  let N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ R (radialTrunc r₀ y)
  have hproj0_mem (y : EuclideanSpace ℝ (Fin n)) :
      radialTrunc r₀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀ := by
    rw [mem_closedBall, dist_zero_right]
    exact norm_radialTrunc_le hr₀.le y
  have hN : LipschitzWith ε N := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro y₁ y₂
    have h1 := hR_lipOn.dist_le_mul _ (hproj0_mem y₁) _ (hproj0_mem y₂)
    have h2 := (lipschitzWith_radialTrunc hr₀.le).dist_le_mul y₁ y₂
    simp only [NNReal.coe_one, one_mul] at h2
    calc dist (N y₁) (N y₂)
        ≤ (ε : ℝ) * dist (radialTrunc r₀ y₁) (radialTrunc r₀ y₂) := h1
      _ ≤ (ε : ℝ) * dist y₁ y₂ := mul_le_mul_of_nonneg_left h2 ε.coe_nonneg
  have hN_eq {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ closedBall 0 r₀) : N y = R y := by
    have hnorm_y : ‖y‖ ≤ r₀ := by simpa [mem_closedBall, dist_zero_right] using hy
    simp [N, radialTrunc_of_norm_le hnorm_y]
  have hN0 : N 0 = 0 := by
    have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ closedBall 0 r₀ := by simp [hr₀.le]
    rw [hN_eq h0_mem, hR0]
  -- Exponential decay constants `θ ≥ 1` and `lam = β > 0`.
  let denom : ℝ := 1 - 2 * (K : ℝ) * (ε : ℝ) / ((α : ℝ) - β)
  have hαβ_pos : 0 < (α : ℝ) - β := by
    have : 0 ≤ 2 * (K : ℝ) * (ε : ℝ) := by positivity
    linarith
  have hdenom_pos : 0 < denom := by
    dsimp only [denom]
    rw [sub_pos, div_lt_one hαβ_pos]
    exact hβα
  let θ : ℝ := max 1 (K₀ / denom)
  have hone_le_θ : 1 ≤ θ := le_max_left 1 (K₀ / denom)
  have hθ_pos : 0 < θ := zero_lt_one.trans_le hone_le_θ
  have hKdiv_le_θ : K₀ / denom ≤ θ := le_max_right 1 (K₀ / denom)
  let δ : ℝ := r₀ / (2 * θ)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_r₀ : δ < r₀ := by
    dsimp only [δ]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  let V : Set (EuclideanSpace ℝ (Fin n)) := ball a δ
  refine ⟨V, isOpen_ball, mem_ball_self hδ_pos, fun x hx ↦ ?_, θ, β, hθ_pos, hβ_pos, ?_⟩
  · have hxa : x - a ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀ := by
      rw [mem_closedBall, dist_zero_right]
      have h1 : ‖x - a‖ < δ := by simpa [V, mem_ball, dist_eq_norm] using hx
      exact (h1.trans hδ_lt_r₀).le
    simpa using (hball₁ (hclosed_sub hxa)).2.1
  · -- Existence, exponential decay, and full forward uniqueness on `Ici 0` for `x ∈ V`.
    let P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
    have hP : IsIdempotentElem P := rfl
    have hAP : Commute A P := Commute.one_right A
    have hs : ∀ t : ℝ, 0 ≤ t → ∀ v : EuclideanSpace ℝ (Fin n),
        ‖NormedSpace.exp (t • A) (P v)‖ ≤ (K : ℝ) * Real.exp (-(α : ℝ) * t) * ‖v‖ := by
      intro t ht v
      calc ‖NormedSpace.exp (t • A) (P v)‖
          = ‖NormedSpace.exp (t • A) v‖ := rfl
        _ ≤ ‖NormedSpace.exp (t • A)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ K₀ * Real.exp (-α₀ * t) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (hexp t ht) (norm_nonneg v)
    have hu : ∀ t : ℝ, t ≤ 0 → ∀ v : EuclideanSpace ℝ (Fin n),
        ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ (K : ℝ) * Real.exp ((α : ℝ) * t) * ‖v‖ := by
      intro t _ v
      have hv0 : v - P v = 0 := sub_self v
      rw [hv0, map_zero, norm_zero]
      positivity
    intro x hx
    let y₀ : EuclideanSpace ℝ (Fin n) := x - a
    have hy₀_norm : ‖y₀‖ < δ := by simpa [y₀, V, mem_ball, dist_eq_norm] using hx
    let sol := A.lyapunovPerronSolution P N hs hu hα hN hsmall y₀
    let η : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ sol t.toNNReal
    let φ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ a + η t
    have hη_bound : ∀ t : ℝ, 0 ≤ t → ‖η t‖ ≤ θ * Real.exp (-β * t) * ‖y₀‖ := by
      intro t ht
      have hb := A.norm_lyapunovPerronSolution_le hs hu hα hN hsmall hN0 hβ_pos.le hβα y₀ t.toNNReal
      rw [Real.coe_toNNReal t ht] at hb
      have hb' : ‖η t‖ ≤ (K₀ / denom) * Real.exp (-β * t) * ‖y₀‖ := hb
      exact hb'.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKdiv_le_θ (Real.exp_pos _).le) (norm_nonneg _))
    have hη_half : ∀ t ∈ Ici (0 : ℝ), ‖η t‖ ≤ r₀ / 2 := by
      intro t ht
      calc ‖η t‖ ≤ θ * Real.exp (-β * t) * ‖y₀‖ := hη_bound t ht
        _ ≤ θ * 1 * δ := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hθ_pos.le) hy₀_norm.le
              (norm_nonneg _) (by positivity)
            exact Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) ≤ t from ht])
        _ = r₀ / 2 := by
            dsimp only [δ]
            have hθ_ne : θ ≠ 0 := hθ_pos.ne'
            field_simp [hθ_ne]
    have hη_in_closedBall :
        ∀ t ∈ Ici (0 : ℝ), η t ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀ := by
      intro t ht
      rw [mem_closedBall, dist_zero_right]
      exact (hη_half t ht).trans (half_le_self hr₀.le)
    have hη_ic : IsIntegralCurveOn η (fun _ y ↦ A y + N y) (Ici 0) :=
      A.isIntegralCurveOn_lyapunovPerronSolution hs hu hα hN hsmall y₀
    have hφ0 : φ 0 = x := by
      have h0 : sol 0 = y₀ := by
        simpa [P] using A.apply_lyapunovPerronSolution_zero hs hu hα hN hsmall hP hAP y₀
      simp [φ, η, h0, y₀]
    have hφ_ic : IsIntegralCurveOn φ (fun _ ↦ X) (Ici 0) := by
      intro t ht
      have h1 : HasDerivWithinAt η (A (η t) + N (η t)) (Ici 0) t := hη_ic t ht
      have h2 : A (η t) + N (η t) = X (φ t) := by
        rw [hN_eq (hη_in_closedBall t ht)]
        simp [R, φ]
      rw [h2] at h1
      simpa [φ] using h1.const_add a
    refine ⟨φ, hφ0, hφ_ic, ?_, ?_, ?_⟩
    · intro t ht
      simpa [φ] using (hball₁ (hclosed_sub (hη_in_closedBall t ht))).2.1
    · intro t ht
      simpa [φ, y₀] using hη_bound t ht
    · -- Full forward uniqueness on `Ici 0` via `t₀ = sInf {t ∈ [0, T] | ψ t ≠ φ t}`.
      intro ψ hψ0 hψ_ic T hT
      by_contra hne
      have hT_pos : 0 < T := by
        refine lt_of_le_of_ne hT fun h0 ↦ hne ?_
        rw [← h0, hψ0, hφ0]
      let E : Set ℝ := {t ∈ Icc (0 : ℝ) T | ψ t ≠ φ t}
      have hE_ne : E.Nonempty := ⟨T, ⟨right_mem_Icc.mpr hT_pos.le, hne⟩⟩
      have hE_bdd : BddBelow E := ⟨0, fun t ht ↦ ht.1.1⟩
      let t₀ : ℝ := sInf E
      have ht₀_nonneg : 0 ≤ t₀ := le_csInf hE_ne fun t ht ↦ ht.1.1
      have ht₀_le_T : t₀ ≤ T := csInf_le hE_bdd ⟨right_mem_Icc.mpr hT_pos.le, hne⟩
      have heq_Ico : ∀ s ∈ Ico (0 : ℝ) t₀, ψ s = φ s := by
        intro s hs
        by_contra hs_ne
        have hs_mem : s ∈ E := ⟨⟨hs.1, hs.2.le.trans ht₀_le_T⟩, hs_ne⟩
        exact not_le_of_gt hs.2 (csInf_le hE_bdd hs_mem)
      have hψ_cont : ContinuousOn ψ (Ici 0) := hψ_ic.continuousOn
      have hφ_cont : ContinuousOn φ (Ici 0) := hφ_ic.continuousOn
      have ht₀_eq : ψ t₀ = φ t₀ := by
        rcases eq_or_lt_of_le ht₀_nonneg with ht₀_zero | ht₀_pos
        · rw [← ht₀_zero, hψ0, hφ0]
        · have hnhds_le : 𝓝[<] t₀ ≤ 𝓝[Ico (0 : ℝ) t₀] t₀ :=
            nhdsWithin_le_of_mem (Ico_mem_nhdsLT ht₀_pos)
          have hnebot : (𝓝[Ico (0 : ℝ) t₀] t₀).NeBot := Filter.neBot_of_le hnhds_le
          have hψ_lim : Tendsto ψ (𝓝[Ico (0 : ℝ) t₀] t₀) (𝓝 (ψ t₀)) :=
            (hψ_cont t₀ ht₀_nonneg).mono_left (nhdsWithin_mono t₀ Ico_subset_Ici_self)
          have hφ_lim : Tendsto φ (𝓝[Ico (0 : ℝ) t₀] t₀) (𝓝 (φ t₀)) :=
            (hφ_cont t₀ ht₀_nonneg).mono_left (nhdsWithin_mono t₀ Ico_subset_Ici_self)
          have hev : ψ =ᶠ[𝓝[Ico (0 : ℝ) t₀] t₀] φ :=
            Filter.eventuallyEq_of_mem self_mem_nhdsWithin heq_Ico
          exact tendsto_nhds_unique (hψ_lim.congr' hev) hφ_lim
      have ht₀_lt_T : t₀ < T := by
        refine lt_of_le_of_ne ht₀_le_T fun hT_eq ↦ hne ?_
        rw [← hT_eq, ht₀_eq]
      have hψt₀_ball : ψ t₀ ∈ ball a r₀ := by
        rw [ht₀_eq, mem_ball, dist_eq_norm]
        simpa [φ] using (hη_half t₀ ht₀_nonneg).trans_lt (half_lt_self hr₀)
      have hψ_pre : ψ ⁻¹' ball a r₀ ∈ 𝓝[Ici 0] t₀ :=
        (hψ_cont t₀ ht₀_nonneg).preimage_mem_nhdsWithin (isOpen_ball.mem_nhds hψt₀_ball)
      obtain ⟨r₂, hr₂, hr₂_ball⟩ := Metric.nhdsWithin_basis_ball.mem_iff.mp hψ_pre
      let δ₁ : ℝ := min ((T - t₀) / 2) (r₂ / 2)
      have hδ₁_pos : 0 < δ₁ := lt_min (half_pos (sub_pos.mpr ht₀_lt_T)) (half_pos hr₂)
      have ht₀_δ₁_le_T : t₀ + δ₁ ≤ T := by
        have h1 : δ₁ ≤ (T - t₀) / 2 := min_le_left _ _
        linarith
      have hψ_closed : ∀ t ∈ Icc t₀ (t₀ + δ₁), ψ t ∈ closedBall a r₀ := by
        intro t ht
        have ht_Ici : t ∈ Ici (0 : ℝ) := ht₀_nonneg.trans ht.1
        have ht_dist : t ∈ ball t₀ r₂ := by
          rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          have h1 : δ₁ ≤ r₂ / 2 := min_le_right _ _
          linarith [ht.2]
        exact ball_subset_closedBall (hr₂_ball ⟨ht_dist, ht_Ici⟩)
      have hφ_closed : ∀ t ∈ Icc t₀ (t₀ + δ₁), φ t ∈ closedBall a r₀ := by
        intro t ht
        simpa [φ, mem_closedBall, dist_eq_norm] using hη_in_closedBall t (ht₀_nonneg.trans ht.1)
      have heq_Icc : EqOn ψ φ (Icc t₀ (t₀ + δ₁)) :=
        eqOn_of_isIntegralCurveOn_Icc hX_lipOn
          (hψ_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₀_nonneg)))
          (fun t ht ↦ (hψ_ic t (ht₀_nonneg.trans ht.1)).mono
            (Ici_subset_Ici.mpr (ht₀_nonneg.trans ht.1)))
          (fun t ht ↦ hψ_closed t (Ico_subset_Icc_self ht))
          (hφ_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₀_nonneg)))
          (fun t ht ↦ (hφ_ic t (ht₀_nonneg.trans ht.1)).mono
            (Ici_subset_Ici.mpr (ht₀_nonneg.trans ht.1)))
          (fun t ht ↦ hφ_closed t (Ico_subset_Icc_self ht))
          ht₀_eq
      have hlb : t₀ + δ₁ ≤ t₀ := by
        refine le_csInf hE_ne fun s hs ↦ ?_
        by_contra hs_lt
        push Not at hs_lt
        have hs_mem : s ∈ Icc t₀ (t₀ + δ₁) := ⟨csInf_le hE_bdd hs, hs_lt.le⟩
        exact hs.2 (heq_Icc hs_mem)
      linarith

end HyperbolicSink

end Papers.arxiv_2103_16343

end
