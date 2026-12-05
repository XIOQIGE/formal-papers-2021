module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Fefferman, "Invariant Curves for
   Degenerate Hyperbolic Maps of the Plane", arXiv:2108.04887, https://arxiv.org/abs/2108.04887.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04887.Uniqueness

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# Existence, Smoothness, and Uniqueness of the Unstable Invariant Curve (Theorem 1.1)

Formalizes Section 2.7 (`Endgame`, lines 1326–1338) and Theorem 1.1 (``,
Section 1, lines 147–157) of Charles Fefferman, *Invariant Curves for Degenerate Hyperbolic Maps
of the Plane* (`arXiv:2108.04887`), together with an intended-domain instantiation on the
quadratic model map `modelMap μ lam`.

## Main declarations

- `Papers.arxiv_2108_04887.theorem_1_1`: Theorem 1.1 (``), proving existence of a
  `C^∞` invariant curve `Γ = {(x, F x) : x ∈ [0, δ]} ⊂ U` (`δ > 0`) satisfying:
  - `(I)` Invariance: both local preimage invariance `W ∩ Φ ⁻¹' Γ ⊆ Γ` on an open neighborhood
    `W ⊆ U` of `(0, 0)` and backward graph invariance `∀ x̄ ∈ [0, δ], ∃ x̂ ∈ [0, x̄],
    (x̂, F x̂) ∈ U ∧ (x̄, F x̄) = Φ (x̂, F x̂)`.
  - `(II)` Tangency: `|F x| ≤ C * x ^ 3` on `[0, δ]` (and `F =O[𝓝[≥] 0] (fun x ↦ x ^ 3)`).
  - `(III)` Uniqueness: any curve `F̃` on `[0, δ̃]` continuous at `0` with
    `x ^ (-2/3) * F̃ x → 0` as `x → 0⁺` that satisfies either backward `Φ`-invariance on `[0, δ̃]`
    or local preimage invariance `(W̃ ∩ U) ∩ Φ ⁻¹' graphOn F̃ δ̃ ⊆ graphOn F̃ δ̃` on an open
    neighborhood `W̃` of `(0, 0)` coincides with `F` on `[0, δ#]` for some `δ# > 0`.
- `Papers.arxiv_2108_04887.exists_invariant_curve_modelMap`: non-vacuity instantiation of
  Theorem 1.1 on `modelMap μ lam` for any `μ : ℝ` and `lam > 0`.

## Source correspondence

Corresponds to `main1.tex`:
- Section 1, Theorem 1.1 (``): `theorem_1_1`.
- Section 2.7 (`Endgame`): finite-regularity graph-image pullback and smoothness bootstrap inside
  `theorem_1_1`.

## Formalization Notes

As documented in `README.md#formalization-notes` and `Uniqueness.lean`
(`assertion9_zero_counterexample`), the literal `[0, δ#]` uniqueness conclusion in Theorem 1.1
(III) (``, line 153) and Assertion 9 (``, lines 1246–1258) requires
continuity of `F̃` at `0` (`ContinuousWithinAt F̃ (Icc 0 δ̃) 0`) so that `F̃ 0 = 0 = F 0`.
-/

public section

open Filter Set Topology Asymptotics
open scoped ContDiff

namespace Papers.arxiv_2108_04887

/-! ### Finite-Regularity Graph-Image Pullback and Local Injectivity -/

/-- Finite-regularity (`C^N`, `1 ≤ N`) graph-image representation: if `X, Y : ℝ → ℝ` are `C^N` on
`[0, xmax]` (`0 < xmax`) with `X 0 = 0` and `derivWithin X (Icc 0 xmax) x ≥ 1` on `[0, xmax]`,
then `X` is a `C^N` diffeomorphism from `[0, xmax]` onto `[0, X xmax]` and `{(X x, Y x)}` is the
graph of a `C^N` function `F` on `[0, X xmax]` satisfying `F (X x) = Y x`. -/
private lemma exists_contDiffOn_graph_image {N : ℕ} (hN : 1 ≤ N) {X Y : ℝ → ℝ} {xmax : ℝ}
    (hxmax : 0 < xmax)
    (hX_cd : ContDiffOn ℝ (N : ℕ∞) X (Icc 0 xmax))
    (hY_cd : ContDiffOn ℝ (N : ℕ∞) Y (Icc 0 xmax))
    (hX0 : X 0 = 0)
    (hdX : ∀ x ∈ Icc 0 xmax, 1 ≤ derivWithin X (Icc 0 xmax) x) :
    0 < X xmax ∧
    ∃ F : ℝ → ℝ,
      ContDiffOn ℝ (N : ℕ∞) F (Icc 0 (X xmax)) ∧
      ∀ x ∈ Icc 0 xmax, F (X x) = Y x := by
  have huniq : UniqueDiffOn ℝ (Icc 0 xmax) := uniqueDiffOn_Icc hxmax
  have hX1 : ContDiffOn ℝ 1 X (Icc 0 xmax) := hX_cd.of_le (by exact_mod_cast hN)
  have hX_mono : ∀ x₁ ∈ Icc 0 xmax, ∀ x₂ ∈ Icc 0 xmax, x₁ ≤ x₂ →
      x₂ - x₁ ≤ X x₂ - X x₁ := by
    intro x₁ hx₁ x₂ hx₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · have hsub : Icc x₁ x₂ ⊆ Icc 0 xmax := Icc_subset_Icc hx₁.1 hx₂.2
      have hsub_oo : Ioo x₁ x₂ ⊆ Icc 0 xmax := Ioo_subset_Icc_self.trans hsub
      have hcont : ContinuousOn X (Icc x₁ x₂) := hX1.continuousOn.mono hsub
      have hdiff : ∀ t ∈ Ioo x₁ x₂, HasDerivAt X (derivWithin X (Icc 0 xmax) t) t := fun t ht ↦ by
        have ht_in : t ∈ Ioo 0 xmax := ⟨hx₁.1.trans_lt ht.1, ht.2.trans_le hx₂.2⟩
        have hd := ((hX1.differentiableOn (by simp)) t (hsub_oo ht)).hasDerivWithinAt
        exact hd.hasDerivAt (Icc_mem_nhds ht_in.1 ht_in.2)
      obtain ⟨c, hc, hmv⟩ :=
        exists_hasDerivAt_eq_slope X (derivWithin X (Icc 0 xmax)) hlt hcont hdiff
      have hge1 : 1 ≤ derivWithin X (Icc 0 xmax) c := hdX c (hsub_oo hc)
      have hpos : 0 < x₂ - x₁ := sub_pos.mpr hlt
      have hmul : 1 * (x₂ - x₁) ≤ (X x₂ - X x₁) / (x₂ - x₁) * (x₂ - x₁) :=
        mul_le_mul_of_nonneg_right (hmv ▸ hge1) hpos.le
      rwa [one_mul, div_mul_cancel₀ _ hpos.ne'] at hmul
  have hX_strictMono : StrictMonoOn X (Icc 0 xmax) := by
    intro x₁ hx₁ x₂ hx₂ hlt
    have := hX_mono x₁ hx₁ x₂ hx₂ hlt.le
    linarith
  have hXmax_pos : 0 < X xmax := by
    have := hX_mono 0 ⟨le_rfl, hxmax.le⟩ xmax ⟨hxmax.le, le_rfl⟩ hxmax.le
    linarith
  have hX_img : X '' Icc 0 xmax = Icc 0 (X xmax) := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have h1 := hX_mono 0 ⟨le_rfl, hxmax.le⟩ x hx hx.1
      have h2 := hX_mono x hx xmax ⟨hxmax.le, le_rfl⟩ hx.2
      exact ⟨by linarith [hx.1, hX0], by linarith [hx.2]⟩
    · intro u hu
      have h1 : Icc (X 0) (X xmax) ⊆ X '' Icc 0 xmax :=
        intermediate_value_Icc hxmax.le hX1.continuousOn
      rw [hX0] at h1
      exact h1 hu
  have hsurj : ∀ u ∈ Icc 0 (X xmax), ∃ x ∈ Icc 0 xmax, X x = u := fun u hu ↦ by
    rw [← hX_img] at hu
    exact hu
  let G : ℝ → ℝ := fun u ↦
    if hu : u ∈ Icc 0 (X xmax) then Classical.choose (hsurj u hu) else 0
  have hG_maps : MapsTo G (Icc 0 (X xmax)) (Icc 0 xmax) := fun u hu ↦ by
    dsimp only [G]
    split_ifs
    exact (Classical.choose_spec (hsurj u hu)).1
  have hXG : ∀ u ∈ Icc 0 (X xmax), X (G u) = u := fun u hu ↦ by
    dsimp only [G]
    split_ifs
    exact (Classical.choose_spec (hsurj u hu)).2
  have hGX : ∀ x ∈ Icc 0 xmax, G (X x) = x := fun x hx ↦ by
    have hux : X x ∈ Icc 0 (X xmax) := hX_img ▸ mem_image_of_mem X hx
    exact hX_strictMono.injOn (hG_maps hux) hx (hXG (X x) hux)
  have hG_lip : ∀ u₁ ∈ Icc 0 (X xmax), ∀ u₂ ∈ Icc 0 (X xmax), |G u₂ - G u₁| ≤ |u₂ - u₁| := by
    intro u₁ hu₁ u₂ hu₂
    rcases le_total (G u₁) (G u₂) with hle | hle
    · have h1 := hX_mono (G u₁) (hG_maps hu₁) (G u₂) (hG_maps hu₂) hle
      rw [hXG u₁ hu₁, hXG u₂ hu₂] at h1
      rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (by linarith)]
      exact h1
    · have h1 := hX_mono (G u₂) (hG_maps hu₂) (G u₁) (hG_maps hu₁) hle
      rw [hXG u₁ hu₁, hXG u₂ hu₂] at h1
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm,
        abs_of_nonneg (by linarith)]
      exact h1
  have hG_cont : ContinuousOn G (Icc 0 (X xmax)) := fun u hu ↦ by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun v hv hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    exact (hG_lip u hu v hv).trans_lt hdist
  have hG_hasDeriv_ioo : ∀ u ∈ Ioo 0 (X xmax),
      HasDerivAt G (derivWithin X (Icc 0 xmax) (G u))⁻¹ u := by
    intro u hu
    have hu_cc : u ∈ Icc 0 (X xmax) := Ioo_subset_Icc_self hu
    have hGu_cc : G u ∈ Icc 0 xmax := hG_maps hu_cc
    have hGu_pos : 0 < G u := by
      by_contra hle
      have h0 : G u = 0 := le_antisymm (not_lt.mp hle) hGu_cc.1
      have : u = 0 := by rw [← hXG u hu_cc, h0, hX0]
      linarith [hu.1]
    have hGu_lt : G u < xmax := by
      by_contra hge
      have h1 : G u = xmax := le_antisymm hGu_cc.2 (not_lt.mp hge)
      have : u = X xmax := by rw [← hXG u hu_cc, h1]
      linarith [hu.2]
    have hX_hd : HasDerivAt X (derivWithin X (Icc 0 xmax) (G u)) (G u) :=
      ((hX1.differentiableOn (by simp)) (G u) hGu_cc).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hGu_pos hGu_lt)
    have hd_ne : derivWithin X (Icc 0 xmax) (G u) ≠ 0 := by linarith [hdX (G u) hGu_cc]
    have hG_ca : ContinuousAt G u := hG_cont.continuousAt (Icc_mem_nhds hu.1 hu.2)
    have hinv : ∀ᶠ v in 𝓝 u, X (G v) = v := by
      filter_upwards [Icc_mem_nhds hu.1 hu.2] with v hv
      exact hXG v hv
    exact HasDerivAt.of_local_left_inverse hG_ca hX_hd hd_ne hinv
  have hG_cd_le : ∀ n ≤ N, ContDiffOn ℝ n G (Icc 0 (X xmax)) := by
    intro n
    induction n with
    | zero => intro _; exact contDiffOn_zero.mpr hG_cont
    | succ k ih =>
      intro hkN
      let dX : ℝ → ℝ := derivWithin X (Icc 0 xmax)
      have hdX_cd : ContDiffOn ℝ (k : ℕ∞) dX (Icc 0 xmax) := by
        have hXk1 : ContDiffOn ℝ (((k + 1 : ℕ) : ℕ∞)) X (Icc 0 xmax) :=
          hX_cd.of_le (by exact_mod_cast hkN)
        exact hXk1.derivWithin huniq le_rfl
      have ih_k : ContDiffOn ℝ (k : ℕ∞) G (Icc 0 (X xmax)) := ih (by omega)
      have hdX_comp : ContDiffOn ℝ (k : ℕ∞) (fun u ↦ (dX (G u))⁻¹) (Icc 0 (X xmax)) := by
        have h1 : ContDiffOn ℝ (k : ℕ∞) (dX ∘ G) (Icc 0 (X xmax)) :=
          hdX_cd.comp ih_k hG_maps
        exact h1.inv fun u hu ↦ by
          change derivWithin X (Icc 0 xmax) (G u) ≠ 0
          linarith [hdX (G u) (hG_maps hu)]
      have huniqX : UniqueDiffOn ℝ (Icc 0 (X xmax)) := uniqueDiffOn_Icc hXmax_pos
      let J : ℕ → ℝ → ℝ := fun j ↦ match j with
        | 0 => G
        | j + 1 => iteratedDerivWithin j (fun u ↦ (dX (G u))⁻¹) (Icc 0 (X xmax))
      refine TauCeti.contDiffOn_Icc_of_continuous_jet (J := J) (eqOn_refl G _) ?_ ?_
      · intro j hj
        cases j with
        | zero => exact hG_cont
        | succ j' =>
          exact hdX_comp.continuousOn_iteratedDerivWithin (by exact_mod_cast (by omega : j' ≤ k))
            huniqX
      · intro j hj u hu
        cases j with
        | zero =>
          simpa only [J, iteratedDerivWithin_zero] using hG_hasDeriv_ioo u hu
        | succ j' =>
          have hj'k : (j' : ℕ∞ω) < (k : ℕ∞) := by exact_mod_cast (by omega : j' < k)
          exact hdX_comp.hasDerivAt_iteratedDerivWithin hj'k (Icc_mem_nhds hu.1 hu.2)
  have hG_cd : ContDiffOn ℝ (N : ℕ∞) G (Icc 0 (X xmax)) := hG_cd_le N le_rfl
  let F : ℝ → ℝ := Y ∘ G
  exact ⟨hXmax_pos, F, hY_cd.comp hG_cd hG_maps, fun x hx ↦ by
    simp only [F, Function.comp_apply, hGX x hx]⟩

/-- Rescaled version of `exists_contDiffOn_graph_image` requiring only
`1 / 2 ≤ derivWithin X (Icc 0 xmax) x`. -/
private lemma exists_contDiffOn_graph_image_half {N : ℕ} (hN : 1 ≤ N) {X Y : ℝ → ℝ} {xmax : ℝ}
    (hxmax : 0 < xmax)
    (hX_cd : ContDiffOn ℝ (N : ℕ∞) X (Icc 0 xmax))
    (hY_cd : ContDiffOn ℝ (N : ℕ∞) Y (Icc 0 xmax))
    (hX0 : X 0 = 0)
    (hdX : ∀ x ∈ Icc 0 xmax, 1 / 2 ≤ derivWithin X (Icc 0 xmax) x) :
    0 < X xmax ∧
    ∃ F : ℝ → ℝ,
      ContDiffOn ℝ (N : ℕ∞) F (Icc 0 (X xmax)) ∧
      ∀ x ∈ Icc 0 xmax, F (X x) = Y x := by
  let Xs : ℝ → ℝ := fun s ↦ X (2 * s)
  let Ys : ℝ → ℝ := fun s ↦ Y (2 * s)
  have hhalf : 0 < xmax / 2 := by positivity
  have hmaps : MapsTo (fun s : ℝ ↦ 2 * s) (Icc 0 (xmax / 2)) (Icc 0 xmax) := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h2_cd : ContDiffOn ℝ (N : ℕ∞) (fun s : ℝ ↦ 2 * s) (Icc 0 (xmax / 2)) :=
    (contDiff_const.mul contDiff_id).contDiffOn
  have hXs_cd : ContDiffOn ℝ (N : ℕ∞) Xs (Icc 0 (xmax / 2)) := hX_cd.comp h2_cd hmaps
  have hYs_cd : ContDiffOn ℝ (N : ℕ∞) Ys (Icc 0 (xmax / 2)) := hY_cd.comp h2_cd hmaps
  have hdXs : ∀ s ∈ Icc 0 (xmax / 2), 1 ≤ derivWithin Xs (Icc 0 (xmax / 2)) s := by
    intro s hs
    have huniq1 : UniqueDiffOn ℝ (Icc 0 xmax) := uniqueDiffOn_Icc hxmax
    have huniq2 : UniqueDiffOn ℝ (Icc 0 (xmax / 2)) := uniqueDiffOn_Icc hhalf
    have hX1 : ContDiffOn ℝ 1 X (Icc 0 xmax) := hX_cd.of_le (by exact_mod_cast hN)
    have hX_hd : HasDerivWithinAt X (derivWithin X (Icc 0 xmax) (2 * s)) (Icc 0 xmax) (2 * s) :=
      ((hX1.differentiableOn (by simp)) (2 * s) (hmaps hs)).hasDerivWithinAt
    have h2_hd : HasDerivWithinAt (fun u : ℝ ↦ 2 * u) 2 (Icc 0 (xmax / 2)) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).hasDerivWithinAt
    have hcomp : HasDerivWithinAt Xs (derivWithin X (Icc 0 xmax) (2 * s) * 2)
        (Icc 0 (xmax / 2)) s := hX_hd.comp s h2_hd hmaps
    rw [hcomp.derivWithin (huniq2 s hs)]
    linarith [hdX (2 * s) (hmaps hs)]
  obtain ⟨hXmax_pos, F, hF_cd, hF_eq⟩ := exists_contDiffOn_graph_image hN hhalf hXs_cd hYs_cd
    (by simp [Xs, hX0]) hdXs
  have hX_eq : Xs (xmax / 2) = X xmax := by
    dsimp only [Xs]; congr 1; ring
  rw [hX_eq] at hXmax_pos hF_cd
  refine ⟨hXmax_pos, F, hF_cd, fun x hx ↦ ?_⟩
  have hhalf_mem : x / 2 ∈ Icc 0 (xmax / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h1 := hF_eq (x / 2) hhalf_mem
  dsimp only [Xs, Ys] at h1
  have h2x : 2 * (x / 2) = x := by ring
  rwa [h2x] at h1

/-- Local injectivity near `(0, 0)` for a degenerate hyperbolic map `Φ` of the form (2):
since `DΦ(0, 0) = diag(1, -1)` is an isometry on `ℝ × ℝ`, there is an open ball `W ⊆ U` around
`(0, 0)` on which `Φ` is injective. -/
private lemma exists_openBall_injOn_of_isDegenerateHyperbolic {Φ : ℝ × ℝ → ℝ × ℝ}
    {U : Set (ℝ × ℝ)} {μ lam : ℝ} (hΦ : IsDegenerateHyperbolic Φ U μ lam) :
    ∃ r_inj > 0, Metric.ball ((0 : ℝ), (0 : ℝ)) r_inj ⊆ U ∧
      InjOn Φ (Metric.ball ((0 : ℝ), (0 : ℝ)) r_inj) := by
  obtain ⟨hU, h0, hsmooth, _, hO1, hO2⟩ := (isDegenerateHyperbolic_def Φ U μ lam).mp hΦ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU (0, 0) h0
  let L₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL₀_norm : ∀ v : ℝ × ℝ, ‖L₀ v‖ = ‖v‖ := fun v ↦ by
    simp [L₀, Prod.norm_def]
  have hΦ0_eq : Φ (0, 0) = (0, 0) := by
    obtain ⟨C, hC⟩ := hO1.bound
    have h01 : (Φ (0, 0)).1 = 0 := by simpa using hC.self_of_nhds
    obtain ⟨C', hC'⟩ := hO2.bound
    have h02 : (Φ (0, 0)).2 = 0 := by simpa using hC'.self_of_nhds
    exact Prod.ext h01 h02
  have hΦ_fd0 : HasFDerivAt Φ L₀ (0, 0) := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ (Φ p).1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := by
      rw [hasFDerivAt_iff_isLittleO]
      have h0_1 : (Φ (0, 0)).1 = 0 := congrArg Prod.fst hΦ0_eq
      have hlin : (fun p : ℝ × ℝ ↦ (Φ p).1 - (Φ (0, 0)).1 -
          ContinuousLinearMap.fst ℝ ℝ ℝ (p - ((0 : ℝ), (0 : ℝ)))) =
          (fun p ↦ (Φ p).1 - (p.1 + p.1 ^ 2 + μ * p.1 * p.2)) +
          (fun p ↦ p.1 ^ 2 + μ * p.1 * p.2) := by
        ext p; simp [h0_1]; ring
      rw [hlin]
      refine IsLittleO.add ?_ ?_
      · refine hO1.trans_isLittleO ?_
        rw [isLittleO_iff]
        intro c hc
        filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), (0 : ℝ))
          (lt_min one_pos (Real.sqrt_pos.mpr hc))] with p hp
        rw [Metric.mem_ball, show dist p ((0 : ℝ), (0 : ℝ)) = ‖p‖ from dist_zero_right _] at hp
        have hp_sub : p - ((0 : ℝ), (0 : ℝ)) = p := by ext <;> simp
        have hsq : ‖p‖ ^ 2 ≤ c := by
          calc ‖p‖ ^ 2 ≤ (Real.sqrt c) ^ 2 := by gcongr; exact (hp.trans_le (min_le_right _ _)).le
            _ = c := Real.sq_sqrt hc.le
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3), hp_sub]
        calc ‖p‖ ^ 3 = ‖p‖ ^ 2 * ‖p‖ := by ring
          _ ≤ c * ‖p‖ := mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
      · rw [isLittleO_iff]
        intro c hc
        filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), (0 : ℝ))
          (lt_min one_pos (div_pos hc (by positivity : (0 : ℝ) < |μ| + 2)))] with p hp
        rw [Metric.mem_ball, show dist p ((0 : ℝ), (0 : ℝ)) = ‖p‖ from dist_zero_right _] at hp
        have hp_sub : p - ((0 : ℝ), (0 : ℝ)) = p := by ext <;> simp
        have hp_lt : ‖p‖ < c / (|μ| + 2) := hp.trans_le (min_le_right _ _)
        have hx : |p.1| ≤ ‖p‖ := Real.norm_eq_abs p.1 ▸ norm_fst_le p
        have hy : |p.2| ≤ ‖p‖ := Real.norm_eq_abs p.2 ▸ norm_snd_le p
        rw [Real.norm_eq_abs, hp_sub]
        have h1 : |p.1 ^ 2 + μ * p.1 * p.2| ≤ (|μ| + 2) * ‖p‖ ^ 2 := by
          calc |p.1 ^ 2 + μ * p.1 * p.2| ≤ |p.1 ^ 2| + |μ * p.1 * p.2| := abs_add_le _ _
            _ = |p.1| ^ 2 + |μ| * |p.1| * |p.2| := by simp only [abs_pow, abs_mul]
            _ ≤ ‖p‖ ^ 2 + |μ| * ‖p‖ * ‖p‖ := by gcongr
            _ ≤ (|μ| + 2) * ‖p‖ ^ 2 := by nlinarith [sq_nonneg ‖p‖]
        have h2 : (|μ| + 2) * ‖p‖ ≤ c := by
          calc (|μ| + 2) * ‖p‖ ≤ (|μ| + 2) * (c / (|μ| + 2)) :=
                mul_le_mul_of_nonneg_left hp_lt.le (by positivity)
            _ = c := mul_div_cancel₀ c (by positivity)
        calc |p.1 ^ 2 + μ * p.1 * p.2| ≤ ((|μ| + 2) * ‖p‖) * ‖p‖ := by
              linarith [(show (|μ| + 2) * ‖p‖ ^ 2 = ((|μ| + 2) * ‖p‖) * ‖p‖ by ring)]
          _ ≤ c * ‖p‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ (Φ p).2) (-ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
      rw [hasFDerivAt_iff_isLittleO]
      have h0_2 : (Φ (0, 0)).2 = 0 := congrArg Prod.snd hΦ0_eq
      have hlin : (fun p : ℝ × ℝ ↦
          (Φ p).2 - (Φ (0, 0)).2 - (-ContinuousLinearMap.snd ℝ ℝ ℝ) (p - ((0 : ℝ), (0 : ℝ)))) =
          (fun p ↦ (Φ p).2 - (-p.2 + lam * p.1 * p.2)) +
          (fun p ↦ lam * p.1 * p.2) := by
        ext p; simp [h0_2]; ring
      rw [hlin]
      refine IsLittleO.add ?_ ?_
      · refine hO2.trans_isLittleO ?_
        rw [isLittleO_iff]
        intro c hc
        filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), (0 : ℝ))
          (lt_min one_pos (Real.sqrt_pos.mpr hc))] with p hp
        rw [Metric.mem_ball, show dist p ((0 : ℝ), (0 : ℝ)) = ‖p‖ from dist_zero_right _] at hp
        have hp_sub : p - ((0 : ℝ), (0 : ℝ)) = p := by ext <;> simp
        have hsq : ‖p‖ ^ 2 ≤ c := by
          calc ‖p‖ ^ 2 ≤ (Real.sqrt c) ^ 2 := by gcongr; exact (hp.trans_le (min_le_right _ _)).le
            _ = c := Real.sq_sqrt hc.le
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3), hp_sub]
        calc ‖p‖ ^ 3 = ‖p‖ ^ 2 * ‖p‖ := by ring
          _ ≤ c * ‖p‖ := mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
      · rw [isLittleO_iff]
        intro c hc
        filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), (0 : ℝ))
          (lt_min one_pos (div_pos hc (by positivity : (0 : ℝ) < |lam| + 1)))] with p hp
        rw [Metric.mem_ball, show dist p ((0 : ℝ), (0 : ℝ)) = ‖p‖ from dist_zero_right _] at hp
        have hp_sub : p - ((0 : ℝ), (0 : ℝ)) = p := by ext <;> simp
        have hp_lt : ‖p‖ < c / (|lam| + 1) := hp.trans_le (min_le_right _ _)
        have hx : |p.1| ≤ ‖p‖ := Real.norm_eq_abs p.1 ▸ norm_fst_le p
        have hy : |p.2| ≤ ‖p‖ := Real.norm_eq_abs p.2 ▸ norm_snd_le p
        rw [Real.norm_eq_abs, hp_sub]
        have h1 : |lam * p.1 * p.2| ≤ (|lam| + 1) * ‖p‖ ^ 2 := by
          calc |lam * p.1 * p.2| = |lam| * |p.1| * |p.2| := by simp only [abs_mul]
            _ ≤ |lam| * ‖p‖ * ‖p‖ := by gcongr
            _ ≤ (|lam| + 1) * ‖p‖ ^ 2 := by nlinarith [sq_nonneg ‖p‖]
        have h2 : (|lam| + 1) * ‖p‖ ≤ c := by
          calc (|lam| + 1) * ‖p‖ ≤ (|lam| + 1) * (c / (|lam| + 1)) :=
                mul_le_mul_of_nonneg_left hp_lt.le (by positivity)
            _ = c := mul_div_cancel₀ c (by positivity)
        calc |lam * p.1 * p.2| ≤ ((|lam| + 1) * ‖p‖) * ‖p‖ := by
              linarith [(show (|lam| + 1) * ‖p‖ ^ 2 = ((|lam| + 1) * ‖p‖) * ‖p‖ by ring)]
          _ ≤ c * ‖p‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    exact h1.prodMk h2
  have hfd_cont : ContinuousAt (fderiv ℝ Φ) (0, 0) :=
    ((hsmooth.fderiv_of_isOpen (m := 0) hU (by decide)).continuousOn.continuousAt (hU.mem_nhds h0))
  rw [Metric.continuousAt_iff] at hfd_cont
  obtain ⟨r₁, hr₁, hfd_ball⟩ := hfd_cont (1 / 2) (by norm_num)
  let r_inj : ℝ := min r r₁
  have hr_inj : 0 < r_inj := lt_min hr hr₁
  refine ⟨r_inj, hr_inj, (Metric.ball_subset_ball (min_le_left _ _)).trans hball,
    fun p hp q hq hEq ↦ ?_⟩
  have hconv : Convex ℝ (Metric.ball ((0 : ℝ), (0 : ℝ)) r_inj) := convex_ball _ _
  let g : ℝ × ℝ → ℝ × ℝ := fun z ↦ Φ z - L₀ z
  have hg_fd : ∀ z ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r_inj,
      HasFDerivWithinAt g (fderiv ℝ Φ z - L₀)
        (Metric.ball ((0 : ℝ), (0 : ℝ)) r_inj) z := fun z hz ↦ by
    have hzU : z ∈ U := hball (Metric.ball_subset_ball (min_le_left _ _) hz)
    have h1 := ((hsmooth.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)).hasFDerivAt
    exact (h1.sub L₀.hasFDerivAt).hasFDerivWithinAt
  have hg_bnd : ∀ z ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r_inj,
      ‖fderiv ℝ Φ z - L₀‖ ≤ 1 / 2 := fun z hz ↦ by
    have hz_r₁ : z ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r₁ :=
      Metric.ball_subset_ball (min_le_right _ _) hz
    have h1 := hfd_ball hz_r₁
    rw [dist_eq_norm, hΦ_fd0.fderiv] at h1
    exact h1.le
  have hmvt := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hg_fd hg_bnd hq hp
  have hL_sub : L₀ (p - q) = g q - g p := by
    dsimp only [g]
    rw [map_sub, hEq]
    abel
  have hnorm_le : ‖p - q‖ ≤ (1 / 2) * ‖p - q‖ := by
    calc ‖p - q‖ = ‖L₀ (p - q)‖ := (hL₀_norm (p - q)).symm
      _ = ‖g q - g p‖ := by rw [hL_sub]
      _ = ‖g p - g q‖ := norm_sub_rev _ _
      _ ≤ (1 / 2) * ‖p - q‖ := hmvt
  have hnorm0 : ‖p - q‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-! ### Main Theorem (Theorem 1.1) and Concrete Model Instantiation -/

private lemma tendsto_rpow_neg_two_thirds_mul_of_cubic {δ₀ C₀ : ℝ} {f : ℝ → ℝ}
    (hδ₀ : 0 < δ₀) (hC₀ : 0 ≤ C₀)
    (hf : ∀ x ∈ Icc 0 δ₀, |f x| ≤ C₀ * x ^ 3) :
    Tendsto (fun x : ℝ ↦ x ^ (-(2 / 3 : ℝ)) * f x) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let B : ℝ := C₀ + 1
  have hB : 0 < B := by positivity
  refine ⟨min (min δ₀ 1) (ε / B), by positivity, fun x hx hdist ↦ ?_⟩
  rw [mem_Ioi] at hx
  rw [Real.dist_eq, sub_zero, abs_of_pos hx] at hdist
  have hx_δ₀ : x ≤ δ₀ := hdist.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hx_1 : x ≤ 1 := hdist.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hx_ε : x < ε / B := hdist.trans_le (min_le_right _ _)
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx _)]
  have hfx : |f x| ≤ B * x ^ 3 :=
    (hf x ⟨hx.le, hx_δ₀⟩).trans (mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith)
      (by positivity))
  have hrpow_le : x ^ (-(2 / 3 : ℝ)) * x ^ 3 ≤ x := by
    have h3 : x ^ 3 = x ^ (3 : ℝ) := (Real.rpow_natCast x 3).symm
    rw [h3, ← Real.rpow_add hx]
    have hle : x ^ (-(2 / 3 : ℝ) + 3) ≤ x ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hx hx_1 (by norm_num)
    simpa using hle
  calc x ^ (-(2 / 3 : ℝ)) * |f x|
      ≤ x ^ (-(2 / 3 : ℝ)) * (B * x ^ 3) :=
        mul_le_mul_of_nonneg_left hfx (Real.rpow_nonneg hx.le _)
    _ = B * (x ^ (-(2 / 3 : ℝ)) * x ^ 3) := by ring
    _ ≤ B * x := mul_le_mul_of_nonneg_left hrpow_le hB.le
    _ < B * (ε / B) := mul_lt_mul_of_pos_left hx_ε hB
    _ = ε := mul_div_cancel₀ ε hB.ne'

/-- **Theorem 1.1** (``, Section 1): Let `Φ : ℝ × ℝ → ℝ × ℝ` be a `C^∞` map on an
open neighborhood `U` of `(0, 0)` in the degenerate hyperbolic form (2)
`X = x + x ^ 2 + μ * x * y + O(‖(x, y)‖ ^ 3)`, `Y = -y + lam * x * y + O(‖(x, y)‖ ^ 3)` with
`lam > 0` (`IsDegenerateHyperbolic Φ U μ lam`). Then there exist `δ > 0`, `C > 0`, an open
neighborhood `W ⊆ U` of `(0, 0)`, and a `C^∞` function `F : ℝ → ℝ` on `[0, δ]` such that
`Γ = graphOn F δ = {(x, F x) : x ∈ [0, δ]} ⊆ W ⊆ U` and:
- **(I) Invariance**: `W ∩ Φ ⁻¹' graphOn F δ ⊆ graphOn F δ`, and for every `x̄ ∈ [0, δ]`, there
  exists `x̂ ∈ [0, x̄]` such that `(x̂, F x̂) ∈ U` and `(x̄, F x̄) = Φ (x̂, F x̂)`.
- **(II) Tangency**: `|F x| ≤ C * x ^ 3` for all `x ∈ [0, δ]` (in particular
  `F =O[𝓝[≥] 0] (fun x ↦ x ^ 3)`).
- **(III) Uniqueness**: if `δ̃ > 0` and `F̃ : ℝ → ℝ` is continuous at `0` on `[0, δ̃]` and satisfies
  `x ^ (-2/3) * F̃ x → 0` as `x → 0⁺`, and satisfies either backward `Φ`-invariance on `[0, δ̃]` or
  local preimage invariance `(W̃ ∩ U) ∩ Φ ⁻¹' graphOn F̃ δ̃ ⊆ graphOn F̃ δ̃` on an open neighborhood
  `W̃` of `(0, 0)`, then there exists `δ# > 0` with `δ# ≤ min δ δ̃` such that `F̃ x = F x` for all
  `x ∈ [0, δ#]`. -/
theorem theorem_1_1 {Φ : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {μ lam : ℝ}
    (hΦ : IsDegenerateHyperbolic Φ U μ lam) :
    ∃ (δ C : ℝ) (W : Set (ℝ × ℝ)) (F : ℝ → ℝ),
      0 < δ ∧ 0 < C ∧ IsOpen W ∧ ((0 : ℝ), (0 : ℝ)) ∈ W ∧ W ⊆ U ∧
      graphOn F δ ⊆ W ∧
      ContDiffOn ℝ ∞ F (Icc 0 δ) ∧
      (W ∩ Φ ⁻¹' graphOn F δ ⊆ graphOn F δ) ∧
      (∀ xBar ∈ Icc 0 δ, ∃ xHat ∈ Icc 0 xBar,
        (xHat, F xHat) ∈ U ∧ (xBar, F xBar) = Φ (xHat, F xHat)) ∧
      (∀ x ∈ Icc 0 δ, |F x| ≤ C * x ^ 3) ∧
      (F =O[𝓝[≥] 0] (fun x : ℝ ↦ x ^ 3)) ∧
      (∀ {δTilde : ℝ} {FTilde : ℝ → ℝ},
        0 < δTilde →
        ContinuousWithinAt FTilde (Icc 0 δTilde) 0 →
        Tendsto (fun x : ℝ ↦ Real.rpow x (-(2 / 3 : ℝ)) * FTilde x) (𝓝[>] 0) (𝓝 0) →
        (∀ xBar ∈ Icc 0 δTilde, ∃ xHat ∈ Icc 0 xBar,
          (xHat, FTilde xHat) ∈ U ∧ (xBar, FTilde xBar) = Φ (xHat, FTilde xHat)) →
        ∃ δSharp > 0, δSharp ≤ min δ δTilde ∧ ∀ x ∈ Icc 0 δSharp, FTilde x = F x) ∧
      (∀ {δTilde : ℝ} {FTilde : ℝ → ℝ} {WTilde : Set (ℝ × ℝ)},
        0 < δTilde → IsOpen WTilde → ((0 : ℝ), (0 : ℝ)) ∈ WTilde →
        ((WTilde ∩ U) ∩ Φ ⁻¹' graphOn FTilde δTilde ⊆ graphOn FTilde δTilde) →
        ContinuousWithinAt FTilde (Icc 0 δTilde) 0 →
        Tendsto (fun x : ℝ ↦ Real.rpow x (-(2 / 3 : ℝ)) * FTilde x) (𝓝[>] 0) (𝓝 0) →
        ∃ δSharp > 0, δSharp ≤ min δ δTilde ∧ ∀ x ∈ Icc 0 δSharp, FTilde x = F x) := by
  obtain ⟨hU, h0, hsmooth, hlam, hO1, hO2⟩ := (isDegenerateHyperbolic_def Φ U μ lam).mp hΦ
  obtain ⟨δ₁₀₀, C₁₀₀, F₁₀₀, _, _, hδ₁₀₀, hC₁₀₀, _, hF100_cd, _, _, hF100_tang, _, hF100_inv⟩ :=
    assertion8 (by omega : 100 ≤ 100) hΦ
  obtain ⟨hF100_0, C_F, hCF1, hdF100⟩ :=
    derivWithin_quadratic_bound (by omega : 100 ≤ 100) hδ₁₀₀ hF100_cd hF100_tang
  obtain ⟨δ₁, C₁, hδ₁, hδ₁_le, hC₁1, hShift⟩ :=
    shifted_map_estimates (by omega : 100 ≤ 100) hΦ hδ₁₀₀ hF100_cd hF100_tang hF100_inv
  obtain ⟨r_inj, hr_inj, hW_U, hW_inj⟩ :=
    exists_openBall_injOn_of_isDegenerateHyperbolic hΦ
  let C_A : ℝ := max (C₁₀₀ + 1) C_F
  have hCA1 : 1 ≤ C_A := le_trans hCF1 (le_max_right _ _)
  let δ : ℝ := min (min δ₁₀₀ δ₁) (min (r_inj / (4 * C_A)) (1 / (8 * C₁)))
  have hδ_pos : 0 < δ := by positivity
  have hδ_100 : δ ≤ δ₁₀₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_r : δ ≤ r_inj / (4 * C_A) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_C₁ : δ ≤ 1 / (8 * C₁) := (min_le_right _ _).trans (min_le_right _ _)
  have hδ_le1 : δ ≤ 1 := hδ_1.trans (hδ₁_le.trans (min_le_right _ _))
  have hsub_100 : Icc 0 δ ⊆ Icc 0 δ₁₀₀ := Icc_subset_Icc_right hδ_100
  have hF_tang : ∀ x ∈ Icc 0 δ, |F₁₀₀ x| ≤ C_A * x ^ 3 := fun x hx ↦
    (hF100_tang x (hsub_100 hx)).trans
      (mul_le_mul_of_nonneg_right ((by linarith : C₁₀₀ ≤ C₁₀₀ + 1).trans (le_max_left _ _))
        (pow_nonneg hx.1 3))
  have hgr_W : graphOn F₁₀₀ δ ⊆ Metric.ball ((0 : ℝ), (0 : ℝ)) r_inj := by
    rintro ⟨x, y⟩ hxy
    obtain ⟨hx, hy⟩ := mem_graphOn_iff.mp hxy
    dsimp only at hx hy
    subst hy
    rw [Metric.mem_ball, show dist (x, F₁₀₀ x) ((0 : ℝ), (0 : ℝ)) = ‖(x, F₁₀₀ x)‖ from
      dist_zero_right _, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hx.1]
    have hx_r : x < r_inj := by
      have : δ ≤ r_inj / 4 := hδ_r.trans (div_le_div_of_nonneg_left hr_inj.le (by norm_num)
        (by nlinarith))
      linarith [hx.2]
    have hy_r : |F₁₀₀ x| < r_inj := by
      have hx2 : x ^ 2 ≤ x := by nlinarith [hx.1, hx.2.trans hδ_le1]
      have hx3 : x ^ 3 ≤ x := by
        calc x ^ 3 = x ^ 2 * x := by ring
          _ ≤ x * 1 := mul_le_mul hx2 (hx.2.trans hδ_le1) hx.1 hx.1
          _ = x := mul_one x
      calc |F₁₀₀ x| ≤ C_A * x ^ 3 := hF_tang x hx
        _ ≤ C_A * x := mul_le_mul_of_nonneg_left hx3 (by positivity)
        _ ≤ C_A * δ := mul_le_mul_of_nonneg_left hx.2 (by positivity)
        _ ≤ C_A * (r_inj / (4 * C_A)) := by gcongr
        _ = r_inj / 4 := by field_simp [show C_A ≠ 0 by positivity]
        _ < r_inj := by linarith
    exact ⟨hx_r, hy_r⟩
  have hX_step : ∀ {x : ℝ}, 0 < x → x ≤ δ →
      x + (1 / 2) * x ^ 2 ≤ (Φ (x, F₁₀₀ x)).1 ∧
      (1 / 2) * x ≤ (Φ (x, F₁₀₀ x)).1 ∧
      (Φ (x, F₁₀₀ x)).1 ≤ 2 * x := by
    intro x hx_pos hx_le
    obtain ⟨_, hlo, hhi, _, hrem, _, _, _⟩ :=
      hShift (y_s := 0) hx_pos (hx_le.trans hδ_1)
        (by rw [abs_zero]; exact Real.rpow_nonneg hx_pos.le _)
    simp only [add_zero, mul_zero, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at hlo hhi hrem
    have herr_lo := (abs_sub_le_iff.mp hrem).2
    have hCx : C₁ * x ≤ 1 / 2 := by
      calc C₁ * x ≤ C₁ * (1 / (8 * C₁)) := mul_le_mul_of_nonneg_left (hx_le.trans hδ_C₁)
            (by positivity)
        _ = 1 / 8 := by field_simp [show C₁ ≠ 0 by positivity]
        _ ≤ 1 / 2 := by norm_num
    have hCx3 : C₁ * x ^ 3 ≤ (1 / 2) * x ^ 2 := by
      calc C₁ * x ^ 3 = (C₁ * x) * x ^ 2 := by ring
        _ ≤ (1 / 2) * x ^ 2 := mul_le_mul_of_nonneg_right hCx (sq_nonneg x)
    exact ⟨by linarith, hlo, hhi⟩
  have hF_inv : ∀ xBar ∈ Icc 0 δ, ∃ xHat ∈ Icc 0 xBar,
      (xHat, F₁₀₀ xHat) ∈ U ∧ (xBar, F₁₀₀ xBar) = Φ (xHat, F₁₀₀ xHat) := fun xBar hxBar ↦
    hF100_inv xBar (hsub_100 hxBar)
  have hW_pre : Metric.ball ((0 : ℝ), (0 : ℝ)) r_inj ∩ Φ ⁻¹' graphOn F₁₀₀ δ ⊆
      graphOn F₁₀₀ δ := by
    rintro q ⟨hqW, hΦq⟩
    obtain ⟨hxBar, hyBar⟩ := mem_graphOn_iff.mp hΦq
    obtain ⟨xHat, hxHat_in, _, hxBar_eq⟩ := hF_inv (Φ q).1 hxBar
    have hp_gr : (xHat, F₁₀₀ xHat) ∈ graphOn F₁₀₀ δ :=
      mem_graphOn_iff.mpr ⟨⟨hxHat_in.1, hxHat_in.2.trans hxBar.2⟩, rfl⟩
    have hp_W : (xHat, F₁₀₀ xHat) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r_inj := hgr_W hp_gr
    have hΦ_eq : Φ q = Φ (xHat, F₁₀₀ xHat) := by
      rw [← hxBar_eq]
      exact Prod.ext rfl hyBar
    have hq_eq : q = (xHat, F₁₀₀ xHat) := hW_inj hqW hp_W hΦ_eq
    rwa [hq_eq]
  let X : ℝ → ℝ := fun s ↦ (Φ (s, F₁₀₀ s)).1
  let Y : ℝ → ℝ := fun s ↦ (Φ (s, F₁₀₀ s)).2
  have huniq_δ : UniqueDiffOn ℝ (Icc 0 δ) := uniqueDiffOn_Icc hδ_pos
  have hF1 : ContDiffOn ℝ 1 F₁₀₀ (Icc 0 δ) :=
    (hF100_cd.of_le (by exact_mod_cast (by omega : 1 ≤ 100))).mono hsub_100
  have hX1 : ContDiffOn ℝ 1 X (Icc 0 δ) := by
    refine (contDiff_fst.comp_contDiffOn (hsmooth.of_le (by decide))).comp
      (contDiff_id.contDiffOn.prodMk hF1) fun s hs ↦ ?_
    exact hW_U (hgr_W (mem_graphOn_iff.mpr ⟨hs, rfl⟩))
  have hΦ0_eq : Φ (0, 0) = (0, 0) := by
    obtain ⟨C, hC⟩ := hO1.bound
    have h01 : (Φ (0, 0)).1 = 0 := by simpa using hC.self_of_nhds
    obtain ⟨C', hC'⟩ := hO2.bound
    have h02 : (Φ (0, 0)).2 = 0 := by simpa using hC'.self_of_nhds
    exact Prod.ext h01 h02
  have hΦ1_fd0 : HasFDerivAt (fun p : ℝ × ℝ ↦ (Φ p).1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := by
    rw [hasFDerivAt_iff_isLittleO]
    have h0_1 : (Φ (0, 0)).1 = 0 := congrArg Prod.fst hΦ0_eq
    have hlin : (fun p : ℝ × ℝ ↦ (Φ p).1 - (Φ (0, 0)).1 -
        ContinuousLinearMap.fst ℝ ℝ ℝ (p - ((0 : ℝ), (0 : ℝ)))) =
        (fun p ↦ (Φ p).1 - (p.1 + p.1 ^ 2 + μ * p.1 * p.2)) +
        (fun p ↦ p.1 ^ 2 + μ * p.1 * p.2) := by
      ext p; simp [h0_1]; ring
    rw [hlin]
    refine IsLittleO.add ?_ ?_
    · refine hO1.trans_isLittleO ?_
      rw [isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), (0 : ℝ))
        (lt_min one_pos (Real.sqrt_pos.mpr hc))] with p hp
      rw [Metric.mem_ball, show dist p ((0 : ℝ), (0 : ℝ)) = ‖p‖ from dist_zero_right _] at hp
      have hp_sub : p - ((0 : ℝ), (0 : ℝ)) = p := by ext <;> simp
      have hsq : ‖p‖ ^ 2 ≤ c := by
        calc ‖p‖ ^ 2 ≤ (Real.sqrt c) ^ 2 := by gcongr; exact (hp.trans_le (min_le_right _ _)).le
          _ = c := Real.sq_sqrt hc.le
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3), hp_sub]
      calc ‖p‖ ^ 3 = ‖p‖ ^ 2 * ‖p‖ := by ring
        _ ≤ c * ‖p‖ := mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
    · rw [isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), (0 : ℝ))
        (lt_min one_pos (div_pos hc (by positivity : (0 : ℝ) < |μ| + 2)))] with p hp
      rw [Metric.mem_ball, show dist p ((0 : ℝ), (0 : ℝ)) = ‖p‖ from dist_zero_right _] at hp
      have hp_sub : p - ((0 : ℝ), (0 : ℝ)) = p := by ext <;> simp
      have hp_lt : ‖p‖ < c / (|μ| + 2) := hp.trans_le (min_le_right _ _)
      have hx : |p.1| ≤ ‖p‖ := Real.norm_eq_abs p.1 ▸ norm_fst_le p
      have hy : |p.2| ≤ ‖p‖ := Real.norm_eq_abs p.2 ▸ norm_snd_le p
      rw [Real.norm_eq_abs, hp_sub]
      have h1 : |p.1 ^ 2 + μ * p.1 * p.2| ≤ (|μ| + 2) * ‖p‖ ^ 2 := by
        calc |p.1 ^ 2 + μ * p.1 * p.2| ≤ |p.1 ^ 2| + |μ * p.1 * p.2| := abs_add_le _ _
          _ = |p.1| ^ 2 + |μ| * |p.1| * |p.2| := by simp only [abs_pow, abs_mul]
          _ ≤ ‖p‖ ^ 2 + |μ| * ‖p‖ * ‖p‖ := by gcongr
          _ ≤ (|μ| + 2) * ‖p‖ ^ 2 := by nlinarith [sq_nonneg ‖p‖]
      have h2 : (|μ| + 2) * ‖p‖ ≤ c := by
        calc (|μ| + 2) * ‖p‖ ≤ (|μ| + 2) * (c / (|μ| + 2)) :=
              mul_le_mul_of_nonneg_left hp_lt.le (by positivity)
          _ = c := mul_div_cancel₀ c (by positivity)
      calc |p.1 ^ 2 + μ * p.1 * p.2| ≤ ((|μ| + 2) * ‖p‖) * ‖p‖ := by
            linarith [(show (|μ| + 2) * ‖p‖ ^ 2 = ((|μ| + 2) * ‖p‖) * ‖p‖ by ring)]
        _ ≤ c * ‖p‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have hdF_0 : derivWithin F₁₀₀ (Icc 0 δ₁₀₀) 0 = 0 := by
    have h0 := hdF100 0 ⟨le_rfl, hδ₁₀₀.le⟩
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h0
    exact abs_nonpos_iff.mp h0
  have hX_d0 : derivWithin X (Icc 0 δ) 0 = 1 := by
    have hF_hd : HasDerivWithinAt F₁₀₀ 0 (Icc 0 δ) 0 := by
      convert (((hF100_cd.differentiableOn (by simp)) 0 ⟨le_rfl, hδ₁₀₀.le⟩).hasDerivWithinAt).mono
        hsub_100 using 1
      exact hdF_0.symm
    have hpair_hd : HasDerivWithinAt (fun s : ℝ ↦ (s, F₁₀₀ s)) ((1 : ℝ), (0 : ℝ)) (Icc 0 δ) 0 :=
      (hasDerivWithinAt_id 0 (Icc 0 δ)).prodMk hF_hd
    have hΦ1_at : HasFDerivAt (fun p : ℝ × ℝ ↦ (Φ p).1)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, F₁₀₀ 0) := by
      simpa [hF100_0] using hΦ1_fd0
    have hX_hd : HasDerivWithinAt X 1 (Icc 0 δ) 0 := by
      convert hΦ1_at.comp_hasDerivWithinAt 0 hpair_hd
      all_goals rfl
    exact hX_hd.derivWithin (huniq_δ 0 ⟨le_rfl, hδ_pos.le⟩)
  have hdX_cont0 : ContinuousWithinAt (derivWithin X (Icc 0 δ)) (Icc 0 δ) 0 :=
    (hX1.derivWithin (m := 0) huniq_δ le_rfl).continuousOn 0 ⟨le_rfl, hδ_pos.le⟩
  rw [ContinuousWithinAt, hX_d0, Metric.tendsto_nhdsWithin_nhds] at hdX_cont0
  obtain ⟨η, hη, hball_dX⟩ := hdX_cont0 (1 / 2) (by norm_num)
  let δ' : ℝ := min δ (η / 2)
  have hδ'_pos : 0 < δ' := by positivity
  have hδ'_δ : δ' ≤ δ := min_le_left _ _
  have hδ'_η : δ' ≤ η / 2 := min_le_right _ _
  have hsub' : Icc 0 δ' ⊆ Icc 0 δ := Icc_subset_Icc_right hδ'_δ
  have huniq' : UniqueDiffOn ℝ (Icc 0 δ') := uniqueDiffOn_Icc hδ'_pos
  have hX1' : ContDiffOn ℝ 1 X (Icc 0 δ') := hX1.mono hsub'
  have hdX_ge' : ∀ t ∈ Icc 0 δ', 1 / 2 ≤ derivWithin X (Icc 0 δ') t := by
    intro t ht
    have ht_δ : t ∈ Icc 0 δ := hsub' ht
    have ht_dist : dist t 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith [ht.2]
    have h1 := hball_dX ht_δ ht_dist
    rw [Real.dist_eq] at h1
    have h2 := (abs_sub_le_iff.mp h1.le).2
    have hd_eq : derivWithin X (Icc 0 δ') t = derivWithin X (Icc 0 δ) t := by
      have hhd : HasDerivWithinAt X (derivWithin X (Icc 0 δ) t) (Icc 0 δ') t :=
        (((hX1.differentiableOn (by simp)) t ht_δ).hasDerivWithinAt).mono hsub'
      exact hhd.derivWithin (huniq' t ht)
    linarith
  have hX_strict' : StrictMonoOn X (Icc 0 δ') := by
    intro x₁ hx₁ x₂ hx₂ hlt
    have hsub12 : Icc x₁ x₂ ⊆ Icc 0 δ' := Icc_subset_Icc hx₁.1 hx₂.2
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope X (derivWithin X (Icc 0 δ')) hlt
      (hX1'.continuousOn.mono hsub12)
      (fun s hs ↦
        (((hX1'.differentiableOn (by simp)) s
          (hsub12 (Ioo_subset_Icc_self hs))).hasDerivWithinAt).hasDerivAt
          (Icc_mem_nhds (hx₁.1.trans_lt hs.1) (hs.2.trans_le hx₂.2)))
    have hc_in : c ∈ Icc 0 δ' := hsub12 (Ioo_subset_Icc_self hc)
    have hd_pos : 0 < derivWithin X (Icc 0 δ') c := by linarith [hdX_ge' c hc_in]
    have hsub_pos : 0 < x₂ - x₁ := sub_pos.mpr hlt
    have hmul : 0 < ((X x₂ - X x₁) / (x₂ - x₁)) * (x₂ - x₁) :=
      mul_pos (hmv ▸ hd_pos) hsub_pos
    rw [div_mul_cancel₀ _ hsub_pos.ne'] at hmul
    linarith
  -- Section 2.7 (`Endgame`): graph-image representation on `[0, xmax]` (`xmax = δ' / 2`)
  let xmax : ℝ := δ' / 2
  have hxmax_pos : 0 < xmax := by positivity
  have hsub_xm : Icc 0 xmax ⊆ Icc 0 δ' := Icc_subset_Icc_right (by dsimp only [xmax]; linarith)
  have hsub_xm_100 : Icc 0 xmax ⊆ Icc 0 δ₁₀₀ := hsub_xm.trans (hsub'.trans hsub_100)
  have hX0 : X 0 = 0 := by
    dsimp only [X]
    rw [hF100_0, hΦ0_eq]
  have hdX_xm : ∀ t ∈ Icc 0 xmax, 1 / 2 ≤ derivWithin X (Icc 0 xmax) t := by
    intro t ht
    have hhd : HasDerivWithinAt X (derivWithin X (Icc 0 δ') t) (Icc 0 xmax) t :=
      (((hX1'.differentiableOn (by simp)) t (hsub_xm ht)).hasDerivWithinAt).mono hsub_xm
    rw [hhd.derivWithin (uniqueDiffOn_Icc hxmax_pos t ht)]
    exact hdX_ge' t (hsub_xm ht)
  have hF_cd_sub : ∀ (N : ℕ) (a : ℝ), a ≤ xmax → ContDiffOn ℝ (N : ℕ∞) F₁₀₀ (Icc 0 a) →
      ContDiffOn ℝ (N : ℕ∞) X (Icc 0 a) ∧ ContDiffOn ℝ (N : ℕ∞) Y (Icc 0 a) := by
    intro N a ha_xm hFn
    have hpair : ContDiffOn ℝ (N : ℕ∞) (fun t ↦ (t, F₁₀₀ t)) (Icc 0 a) :=
      contDiff_id.contDiffOn.prodMk hFn
    have hmaps : MapsTo (fun t ↦ (t, F₁₀₀ t)) (Icc 0 a) U := fun t ht ↦
      hW_U (hgr_W (mem_graphOn_iff.mpr ⟨hsub' (hsub_xm (Icc_subset_Icc_right ha_xm ht)), rfl⟩))
    have hN_top : (((N : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by simp
    exact ⟨(contDiff_fst.comp_contDiffOn (hsmooth.of_le hN_top)).comp hpair hmaps,
      (contDiff_snd.comp_contDiffOn (hsmooth.of_le hN_top)).comp hpair hmaps⟩
  obtain ⟨hX100_xm, hY100_xm⟩ := hF_cd_sub 100 xmax le_rfl
    ((hF100_cd.of_le (by exact_mod_cast (by omega : 100 ≤ 100))).mono hsub_xm_100)
  obtain ⟨hδ_out_pos, F, hF_cd100, hF_graph⟩ :=
    exists_contDiffOn_graph_image_half (by omega : 1 ≤ 100) hxmax_pos hX100_xm hY100_xm
      hX0 hdX_xm
  let δ_out : ℝ := X xmax
  have hδ_out_bounds : xmax ≤ δ_out ∧ δ_out ≤ δ' := by
    have hstep := hX_step hxmax_pos (by dsimp only [xmax]; linarith)
    dsimp only [δ_out, xmax] at hstep ⊢
    exact ⟨by nlinarith [sq_nonneg (δ' / 2)], by linarith⟩
  have hsub_out_δ' : Icc 0 δ_out ⊆ Icc 0 δ' := Icc_subset_Icc_right hδ_out_bounds.2
  have hsub_out_δ : Icc 0 δ_out ⊆ Icc 0 δ := hsub_out_δ'.trans hsub'
  have hsub_xm_out : Icc 0 xmax ⊆ Icc 0 δ_out := Icc_subset_Icc_right hδ_out_bounds.1
  have hF_eq_F100 : EqOn F F₁₀₀ (Icc 0 δ_out) := by
    intro xBar hxBar
    obtain ⟨xHat, hxHat_in, _, hxBar_eq⟩ := hF_inv xBar (hsub_out_δ hxBar)
    have hxHat_δ' : xHat ∈ Icc 0 δ' := ⟨hxHat_in.1, hxHat_in.2.trans (hsub_out_δ' hxBar).2⟩
    have hxHat_le_xm : xHat ≤ xmax := by
      by_contra hgt
      push Not at hgt
      have hlt_X : X xmax < X xHat :=
        hX_strict' ⟨hxmax_pos.le, by dsimp only [xmax]; linarith⟩ hxHat_δ' hgt
      have hX_eq : X xHat = xBar := (congrArg Prod.fst hxBar_eq).symm
      dsimp only [δ_out] at hxBar
      linarith [hxBar.2]
    have hxHat_xm : xHat ∈ Icc 0 xmax := ⟨hxHat_in.1, hxHat_le_xm⟩
    have h1 : F (X xHat) = Y xHat := hF_graph xHat hxHat_xm
    have hX_eq : X xHat = xBar := (congrArg Prod.fst hxBar_eq).symm
    have hY_eq : Y xHat = F₁₀₀ xBar := (congrArg Prod.snd hxBar_eq).symm
    rw [hX_eq, hY_eq] at h1
    exact h1
  have hF_tang_out : ∀ x ∈ Icc 0 δ_out, |F x| ≤ C_A * x ^ 3 := fun x hx ↦ by
    rw [hF_eq_F100 hx]
    exact hF_tang x (hsub_out_δ hx)
  have hF_inv_out : ∀ xBar ∈ Icc 0 δ_out, ∃ xHat ∈ Icc 0 xBar,
      (xHat, F xHat) ∈ U ∧ (xBar, F xBar) = Φ (xHat, F xHat) := by
    intro xBar hxBar
    obtain ⟨xHat, hxHat_in, hxHatU, hxBar_eq⟩ := hF_inv xBar (hsub_out_δ hxBar)
    have hxHat_out : xHat ∈ Icc 0 δ_out := ⟨hxHat_in.1, hxHat_in.2.trans hxBar.2⟩
    refine ⟨xHat, hxHat_in, ?_, ?_⟩
    · rwa [hF_eq_F100 hxHat_out]
    · rwa [hF_eq_F100 hxBar, hF_eq_F100 hxHat_out]
  -- Section 2.7 (`Endgame`): combine `assertion8` + `assertion9` with forward graph-image push
  have hF_cd_all : ∀ n : ℕ, ContDiffOn ℝ (n : ℕ∞) F (Icc 0 δ_out) := by
    intro n
    let N : ℕ := max n 100
    obtain ⟨δ_N, C_N, F_N, _, _, hδ_N, hC_N, _, hFN_cd, _, _, hFN_tang, _, hFN_inv⟩ :=
      assertion8 (by omega : 100 ≤ N) hΦ
    obtain ⟨δ_N', hδ_N', hδ_N'_le, hFN_eq⟩ :=
      assertion9 (by omega : 100 ≤ N) hΦ hδ_N hFN_cd hFN_tang hFN_inv hδ_out_pos
        ((hF_cd100.of_le (m := ((1 : ℕ) : ℕ∞))
          (by exact_mod_cast (by omega : 1 ≤ 100))).continuousOn 0 ⟨le_rfl, hδ_out_pos.le⟩)
        (tendsto_rpow_neg_two_thirds_mul_of_cubic hδ_out_pos (by positivity) hF_tang_out)
        hF_inv_out
    let r₀ : ℝ := min xmax δ_N'
    have hr₀_pos : 0 < r₀ := by positivity
    have hr₀_xm : r₀ ≤ xmax := min_le_left _ _
    have hr₀_δN' : r₀ ≤ δ_N' := min_le_right _ _
    have hF_cd_r₀ : ContDiffOn ℝ (N : ℕ∞) F (Icc 0 r₀) := by
      have hsub_r₀ : Icc 0 r₀ ⊆ Icc 0 δ_N' := Icc_subset_Icc_right hr₀_δN'
      have hsub_N : Icc 0 r₀ ⊆ Icc 0 δ_N := hsub_r₀.trans (Icc_subset_Icc_right
        (hδ_N'_le.trans (min_le_left _ _)))
      exact (hFN_cd.mono hsub_N).congr fun x hx ↦ hFN_eq x (hsub_r₀ hx)
    let step : ℝ → ℝ := fun r ↦ X (min xmax r)
    let rseq : ℕ → ℝ := fun k ↦ step^[k] r₀
    have hrseq_prop : ∀ k : ℕ, r₀ ≤ rseq k ∧
        ContDiffOn ℝ (N : ℕ∞) F (Icc 0 (min δ_out (rseq k))) := by
      intro k
      induction k with
      | zero =>
        have hmin0 : min δ_out r₀ = r₀ := min_eq_right (hr₀_xm.trans hδ_out_bounds.1)
        rw [show rseq 0 = r₀ from rfl, hmin0]
        exact ⟨le_rfl, hF_cd_r₀⟩
      | succ k ih =>
        obtain ⟨hk_ge, hk_cd⟩ := ih
        let a : ℝ := min xmax (rseq k)
        have ha_pos : 0 < a := lt_min hxmax_pos (hr₀_pos.trans_le hk_ge)
        have ha_xm : a ≤ xmax := min_le_left _ _
        have ha_le_δ : a ≤ δ := ha_xm.trans (by dsimp only [xmax]; linarith)
        have ha_le_min : a ≤ min δ_out (rseq k) :=
          le_min (ha_xm.trans hδ_out_bounds.1) (min_le_right _ _)
        have hF_a : ContDiffOn ℝ (N : ℕ∞) F (Icc 0 a) := hk_cd.mono (Icc_subset_Icc_right ha_le_min)
        have hF100_a : ContDiffOn ℝ (N : ℕ∞) F₁₀₀ (Icc 0 a) :=
          hF_a.congr fun x hx ↦
            (hF_eq_F100 (Icc_subset_Icc_right (ha_xm.trans hδ_out_bounds.1) hx)).symm
        obtain ⟨hXa_cd, hYa_cd⟩ := hF_cd_sub N a ha_xm hF100_a
        have hdXa : ∀ t ∈ Icc 0 a, 1 / 2 ≤ derivWithin X (Icc 0 a) t := fun t ht ↦ by
          have hsub_a_xm : Icc 0 a ⊆ Icc 0 xmax := Icc_subset_Icc_right ha_xm
          have hhd : HasDerivWithinAt X (derivWithin X (Icc 0 xmax) t) (Icc 0 a) t :=
            (((hX1'.mono hsub_xm |>.differentiableOn (by simp)) t
              (hsub_a_xm ht)).hasDerivWithinAt).mono hsub_a_xm
          rw [hhd.derivWithin (uniqueDiffOn_Icc ha_pos t ht)]
          exact hdX_xm t (hsub_a_xm ht)
        obtain ⟨_, F_ext, hF_ext_cd, hF_ext_graph⟩ :=
          exists_contDiffOn_graph_image_half (by omega : 1 ≤ N) ha_pos hXa_cd hYa_cd hX0 hdXa
        have hr_succ : rseq (k + 1) = X a := by
          rw [show rseq (k + 1) = step (rseq k) from Function.iterate_succ_apply' step k r₀]
        have hr_ge : r₀ ≤ rseq (k + 1) := by
          rw [hr_succ]
          have hstep_a := (hX_step ha_pos ha_le_δ).1
          have ha_r₀ : r₀ ≤ a := le_min hr₀_xm hk_ge
          dsimp only [X] at hstep_a ⊢
          nlinarith [sq_nonneg a]
        have hX_img_a : Icc 0 (min δ_out (X a)) ⊆ X '' Icc 0 a := by
          have h1 : Icc (X 0) (X a) ⊆ X '' Icc 0 a :=
            intermediate_value_Icc ha_pos.le
              (hXa_cd.of_le (m := ((1 : ℕ) : ℕ∞))
                (by exact_mod_cast (by omega : 1 ≤ N))).continuousOn
          rw [hX0] at h1
          exact (Icc_subset_Icc_right (min_le_right _ _)).trans h1
        have hF_ext_eq : EqOn F_ext F (Icc 0 (min δ_out (X a))) := by
          intro u hu
          obtain ⟨t, ht, rfl⟩ := hX_img_a hu
          rw [hF_ext_graph t ht, hF_graph t (Icc_subset_Icc_right ha_xm ht)]
        refine ⟨hr_ge, ?_⟩
        rw [hr_succ]
        exact (hF_ext_cd.mono (Icc_subset_Icc_right (min_le_right _ _))).congr hF_ext_eq.symm
    have hrseq_growth : ∀ k : ℕ, rseq k < xmax →
        r₀ + (k : ℝ) * ((1 / 2) * r₀ ^ 2) ≤ rseq k := by
      intro k
      induction k with
      | zero => intro _; simp [rseq]
      | succ k ih =>
        intro hk1_lt
        have hk_lt : rseq k < xmax := by
          by_contra hge
          push Not at hge
          have hr_succ : rseq (k + 1) = X xmax := by
            rw [show rseq (k + 1) = step (rseq k) from Function.iterate_succ_apply' step k r₀]
            dsimp only [step]
            rw [min_eq_left hge]
          dsimp only [δ_out] at hδ_out_bounds
          linarith [hδ_out_bounds.1]
        have hr_succ : rseq (k + 1) = X (rseq k) := by
          rw [show rseq (k + 1) = step (rseq k) from Function.iterate_succ_apply' step k r₀]
          dsimp only [step]
          rw [min_eq_right hk_lt.le]
        have hstep_k := (hX_step (hr₀_pos.trans_le (hrseq_prop k).1)
          (hk_lt.le.trans (by dsimp only [xmax]; linarith))).1
        have hrk_ge := (hrseq_prop k).1
        have ih_k := ih hk_lt
        rw [hr_succ]
        dsimp only [X]
        push_cast
        nlinarith [sq_nonneg (rseq k), sq_nonneg r₀]
    let K : ℕ := Nat.ceil (xmax / ((1 / 2) * r₀ ^ 2)) + 1
    have hK_ge : xmax ≤ rseq K := by
      by_contra hlt
      push Not at hlt
      have h1 := hrseq_growth K hlt
      have h2 : xmax ≤ (K : ℝ) * ((1 / 2) * r₀ ^ 2) := by
        have hceil : xmax / ((1 / 2) * r₀ ^ 2) ≤ (K : ℝ) := by
          have := Nat.le_ceil (xmax / ((1 / 2) * r₀ ^ 2))
          dsimp only [K]; push_cast; linarith
        have hmul := mul_le_mul_of_nonneg_right hceil (by positivity : 0 ≤ (1 / 2) * r₀ ^ 2)
        rwa [div_mul_cancel₀ _ (by positivity)] at hmul
      linarith
    have hK1_eq : rseq (K + 1) = δ_out := by
      rw [show rseq (K + 1) = step (rseq K) from Function.iterate_succ_apply' step K r₀]
      dsimp only [step, δ_out]
      rw [min_eq_left hK_ge]
    have hF_cd_N : ContDiffOn ℝ (N : ℕ∞) F (Icc 0 δ_out) := by
      have h1 := (hrseq_prop (K + 1)).2
      rw [hK1_eq, min_self] at h1
      exact h1
    exact hF_cd_N.of_le (by exact_mod_cast (le_max_left n 100))
  have hF_cd_inf : ContDiffOn ℝ ∞ F (Icc 0 δ_out) :=
    contDiffOn_infty.mpr fun n ↦ hF_cd_all n
  have hgr_F_eq : graphOn F δ_out ⊆ graphOn F₁₀₀ δ := by
    rintro ⟨x, y⟩ hxy
    obtain ⟨hx, hy⟩ := mem_graphOn_iff.mp hxy
    dsimp only at hx hy
    subst hy
    refine mem_graphOn_iff.mpr ⟨hsub_out_δ hx, ?_⟩
    rw [hF_eq_F100 hx]
  have hgr_F_W : graphOn F δ_out ⊆ Metric.ball ((0 : ℝ), (0 : ℝ)) r_inj :=
    hgr_F_eq.trans hgr_W
  have hW_pre_F : Metric.ball ((0 : ℝ), (0 : ℝ)) r_inj ∩ Φ ⁻¹' graphOn F δ_out ⊆
      graphOn F δ_out := by
    rintro q ⟨hqW, hΦq⟩
    obtain ⟨hxBar, hyBar⟩ := mem_graphOn_iff.mp hΦq
    obtain ⟨xHat, hxHat_in, _, hxBar_eq⟩ := hF_inv_out (Φ q).1 hxBar
    have hp_gr : (xHat, F xHat) ∈ graphOn F δ_out :=
      mem_graphOn_iff.mpr ⟨⟨hxHat_in.1, hxHat_in.2.trans hxBar.2⟩, rfl⟩
    have hp_W : (xHat, F xHat) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r_inj := hgr_F_W hp_gr
    have hΦ_eq : Φ q = Φ (xHat, F xHat) := by
      rw [← hxBar_eq]
      exact Prod.ext rfl hyBar
    have hq_eq : q = (xHat, F xHat) := hW_inj hqW hp_W hΦ_eq
    rwa [hq_eq]
  have hF_bigO : F =O[𝓝[≥] 0] (fun x : ℝ ↦ x ^ 3) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C_A, ?_⟩
    filter_upwards [Icc_mem_nhdsGE hδ_out_pos] with x hx
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hx.1 3)]
    exact hF_tang_out x hx
  refine ⟨δ_out, C_A, Metric.ball ((0 : ℝ), (0 : ℝ)) r_inj, F,
    hδ_out_pos, by positivity, Metric.isOpen_ball, Metric.mem_ball_self hr_inj,
    hW_U, hgr_F_W, hF_cd_inf, hW_pre_F, hF_inv_out, hF_tang_out, hF_bigO, ?_, ?_⟩
  · intro δTilde FTilde hδTilde hFT_cont0 hFT_lim hFT_inv
    exact assertion9 (by omega : 100 ≤ 100) hΦ hδ_out_pos
      (hF_cd_inf.of_le (by norm_num : ((100 : ℕ) : ℕ∞) ≤ ∞)) hF_tang_out hF_inv_out
      hδTilde hFT_cont0 hFT_lim hFT_inv
  · intro δTilde FTilde WTilde hδTilde hWT h0WT hWT_pre hFT_cont0 hFT_lim
    exact assertion9_localPreimage (by omega : 100 ≤ 100) hΦ hδ_out_pos
      (hF_cd_inf.of_le (by norm_num : ((100 : ℕ) : ℕ∞) ≤ ∞)) hF_tang_out hF_inv_out
      hδTilde hWT h0WT hWT_pre hFT_cont0 hFT_lim

/-- Concrete instantiation of **Theorem 1.1** (`theorem_1_1`) on the planar quadratic model map
`modelMap μ lam (x, y) = (x + x ^ 2 + μ * x * y, -y + lam * x * y)` for any `μ : ℝ` and
`lam > 0`. -/
theorem exists_invariant_curve_modelMap {μ lam : ℝ} (hlam : 0 < lam) :
    ∃ (δ C : ℝ) (W : Set (ℝ × ℝ)) (F : ℝ → ℝ),
      0 < δ ∧ 0 < C ∧ IsOpen W ∧ ((0 : ℝ), (0 : ℝ)) ∈ W ∧
      graphOn F δ ⊆ W ∧
      ContDiffOn ℝ ∞ F (Icc 0 δ) ∧
      (W ∩ (modelMap μ lam) ⁻¹' graphOn F δ ⊆ graphOn F δ) ∧
      (∀ xBar ∈ Icc 0 δ, ∃ xHat ∈ Icc 0 xBar,
        (xBar, F xBar) = modelMap μ lam (xHat, F xHat)) ∧
      (∀ x ∈ Icc 0 δ, |F x| ≤ C * x ^ 3) ∧
      (F =O[𝓝[≥] 0] (fun x : ℝ ↦ x ^ 3)) := by
  obtain ⟨δ, C, W, F, hδ, hC, hW, h0W, _, hgr, hcd, hpre, hinv, htang, hbigO, _, _⟩ :=
    theorem_1_1 (isDegenerateHyperbolic_modelMap μ hlam)
  exact ⟨δ, C, W, F, hδ, hC, hW, h0W, hgr, hcd, hpre,
    fun xBar hxBar ↦ by
      obtain ⟨xHat, hxHat_in, _, hEq⟩ := hinv xBar hxBar
      exact ⟨xHat, hxHat_in, hEq⟩,
    htang, hbigO⟩

end Papers.arxiv_2108_04887

end
