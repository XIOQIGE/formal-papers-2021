module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Lampros Flokas, Emmanouil-Vasileios Vlatakis-Gkaragkounis,
and Georgios Piliouras, "Solving Min-Max Optimization with Hidden Structure via
Gradient Descent Ascent", arXiv:2101.05248 (arXiv:2101.05248v1),
https://arxiv.org/abs/2101.05248. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Topology.Maps.Proper.Basic
public import Papers.arxiv_2101_05248.Stability.Lyapunov

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.Gradient

/-!
# Section 3.1 (Part 2): Regular Values, Output Squared Distance, and Hidden Stability

Formalizes regular values (`IsRegularValue`, Footnote 1 of
`contents/theorems/th_output_stable.tex`), the operator-output squared Euclidean distance
(`outputSqDist`), the main Hidden Stability Theorem (`th_hidden_meta_stability`,
`\label{th:hidden_meta_stability}`) without any global gradient-flow completeness assumption on
`G.f` or `G.g` (via smooth compactly-supported localization around compact proper preimages), and
a concrete non-vacuity instantiation on a non-degenerate saddle game.

## Main declarations

* `IsRegularValue`, `isRegularValue_def`, `isRegularValue_iff`.
* `outputSqDist`, `outputSqDist_def`, `outputSqDist_apply`, `outputSqDist_eq_sum`.
* `th_hidden_meta_stability` (`\label{th:hidden_meta_stability}`).
* `nonvacuity_th_hidden_meta_stability`.

## Source correspondence

Anchored to `arXiv:2101.05248v1` (`contents/convex.tex`, `contents/theorems/th_output_stable.tex`,
`appendix/convex.tex:96-162`).

## Formalization notes

None.
-/

public section

open Filter Function Metric Set Topology
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2101_05248

/-! ### 1. Regular Values and Operator-Output Squared Distance -/

section Definitions

/-- A scalar `a : ℝ` is a **regular value** of `f : E → ℝ` if `a ∈ Set.range f` and every
`x : E` with `f x = a` satisfies `gradient f x ≠ 0`
(Footnote 1 of `contents/theorems/th_output_stable.tex`). -/
def IsRegularValue {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (a : ℝ) : Prop :=
  a ∈ Set.range f ∧ ∀ x : E, f x = a → gradient f x ≠ 0

/-- Defining equality for `IsRegularValue`. -/
theorem isRegularValue_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (a : ℝ) :
    IsRegularValue f a = (a ∈ Set.range f ∧ ∀ x : E, f x = a → gradient f x ≠ 0) := by
  unfold IsRegularValue
  rfl

/-- Characterization of `IsRegularValue`. -/
@[simp, grind =]
theorem isRegularValue_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {a : ℝ} :
    IsRegularValue f a ↔ a ∈ Set.range f ∧ ∀ x : E, f x = a → gradient f x ≠ 0 := by
  rw [isRegularValue_def]

/-- Squared Euclidean distance `r(θ, φ) = ‖F(θ) - p‖ ^ 2 + ‖G(φ) - q‖ ^ 2` in operator-output space
(`contents/theorems/th_output_stable.tex`). -/
noncomputable def outputSqDist {N M : ℕ} {n₁ : Fin N → ℕ} {m₁ : Fin M → ℕ}
    (G : HiddenGame N M n₁ m₁)
    (p : EuclideanSpace ℝ (Fin N)) (q : EuclideanSpace ℝ (Fin M))
    (θ : MinParam n₁) (φ : MaxParam m₁) : ℝ :=
  ‖G.evalMin θ - p‖ ^ 2 + ‖G.evalMax φ - q‖ ^ 2

/-- Defining equality for `outputSqDist`. -/
theorem outputSqDist_def {N M : ℕ} {n₁ : Fin N → ℕ} {m₁ : Fin M → ℕ}
    (G : HiddenGame N M n₁ m₁)
    (p : EuclideanSpace ℝ (Fin N)) (q : EuclideanSpace ℝ (Fin M))
    (θ : MinParam n₁) (φ : MaxParam m₁) :
    outputSqDist G p q θ φ = ‖G.evalMin θ - p‖ ^ 2 + ‖G.evalMax φ - q‖ ^ 2 := by
  unfold outputSqDist
  rfl

/-- Evaluation of `outputSqDist`. -/
@[simp, grind =]
theorem outputSqDist_apply {N M : ℕ} {n₁ : Fin N → ℕ} {m₁ : Fin M → ℕ}
    (G : HiddenGame N M n₁ m₁)
    (p : EuclideanSpace ℝ (Fin N)) (q : EuclideanSpace ℝ (Fin M))
    (θ : MinParam n₁) (φ : MaxParam m₁) :
    outputSqDist G p q θ φ = ‖G.evalMin θ - p‖ ^ 2 + ‖G.evalMax φ - q‖ ^ 2 := by
  unfold outputSqDist
  rfl

/-- Coordinatewise sum expansion of `outputSqDist`. -/
theorem outputSqDist_eq_sum {N M : ℕ} {n₁ : Fin N → ℕ} {m₁ : Fin M → ℕ}
    (G : HiddenGame N M n₁ m₁)
    (p : EuclideanSpace ℝ (Fin N)) (q : EuclideanSpace ℝ (Fin M))
    (θ : MinParam n₁) (φ : MaxParam m₁) :
    outputSqDist G p q θ φ =
      (∑ i : Fin N, (G.f i (θ i) - p i) ^ 2) +
        (∑ j : Fin M, (G.g j (φ j) - q j) ^ 2) := by
  rw [outputSqDist_def, ← real_inner_self_eq_norm_sq (G.evalMin θ - p),
    ← real_inner_self_eq_norm_sq (G.evalMax φ - q), PiLp.inner_apply, PiLp.inner_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.sub_apply, G.evalMin_apply, RCLike.inner_apply, conj_trivial]
    ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [PiLp.sub_apply, G.evalMax_apply, RCLike.inner_apply, conj_trivial]
    ring

end Definitions

/-! ### 2. Smooth Bump Localization for Proper Regular Operators -/

section BumpOperatorHelper

private structure BumpedRegularOp {d : ℕ} (k : EuclideanSpace ℝ (Fin d) → ℝ) (p₀ ξ : ℝ) where
  R : ℝ
  hR_pos : 0 < R
  κ₀ : ℝ
  hκ₀_pos : 0 < κ₀
  K₀ : ℝ
  hκK₀ : κ₀ ≤ K₀
  kTilde : EuclideanSpace ℝ (Fin d) → ℝ
  hkTilde : ContDiff ℝ 2 kTilde
  hflow : HasCompleteGradFlow kTilde
  agree_ball : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + 1),
    kTilde x = k x ∧ gradient kTilde x = gradient k x
  mem_ball_of_mem_Icc : ∀ x₀, k x₀ ∈ Set.Icc (p₀ - ξ) (p₀ + ξ) →
    x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ∧
    gradient kTilde x₀ ≠ 0 ∧
    Set.Icc (p₀ - ξ) (p₀ + ξ) ⊆ gradFlowRange kTilde hflow x₀ ∧
    ∀ z ∈ Set.Icc (p₀ - ξ) (p₀ + ξ),
      reparamMap kTilde hflow x₀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R
  sandwich_Icc : ∀ {κ K : ℝ}, 0 < κ → κ ≤ κ₀ → K₀ ≤ K →
    ∀ x₀, k x₀ ∈ Set.Icc (p₀ - ξ) (p₀ + ξ) →
    ∀ z ∈ Set.Icc (p₀ - ξ) (p₀ + ξ),
      (z - p₀) ^ 2 / (2 * K) ≤ hccLyapunovCoord kTilde hflow x₀ p₀ z ∧
        hccLyapunovCoord kTilde hflow x₀ p₀ z ≤ (z - p₀) ^ 2 / (2 * κ)
  mem_Icc_of_lt : ∀ {K : ℝ}, K₀ ≤ K →
    ∀ x₀, k x₀ ∈ Set.Icc (p₀ - ξ) (p₀ + ξ) →
    ∀ z ∈ gradFlowRange kTilde hflow x₀,
      hccLyapunovCoord kTilde hflow x₀ p₀ z < ξ ^ 2 / (2 * K) →
      z ∈ Set.Icc (p₀ - ξ) (p₀ + ξ)

private lemma exists_bumpedRegularOp {d : ℕ} {k : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : ContDiff ℝ 2 k) (hprop : IsProperMap k) {p₀ ξ : ℝ} (hξ : 0 < ξ)
    (hreg : Set.Icc (p₀ - ξ) (p₀ + ξ) ⊆ {a | IsRegularValue k a}) :
    Nonempty (BumpedRegularOp k p₀ ξ) := by
  let A : Set (EuclideanSpace ℝ (Fin d)) := k ⁻¹' Set.Icc (p₀ - ξ) (p₀ + ξ)
  have hA_comp : IsCompact A := hprop.isCompact_preimage isCompact_Icc
  have hp₀_Icc : p₀ ∈ Set.Icc (p₀ - ξ) (p₀ + ξ) := ⟨by linarith, by linarith⟩
  have hA_ne : A.Nonempty := by
    obtain ⟨⟨x_p, hx_p⟩, -⟩ := isRegularValue_iff.mp (hreg hp₀_Icc)
    refine ⟨x_p, ?_⟩
    change k x_p ∈ Set.Icc (p₀ - ξ) (p₀ + ξ)
    rw [hx_p]
    exact hp₀_Icc
  have hgn_cont : Continuous (fun x ↦ ‖gradient k x‖ ^ 2) :=
    ((hk.continuous_gradient (by decide)).norm).pow 2
  obtain ⟨x_min, hx_min_A, hx_min⟩ := hA_comp.exists_isMinOn hA_ne hgn_cont.continuousOn
  obtain ⟨x_max, hx_max_A, hx_max⟩ := hA_comp.exists_isMaxOn hA_ne hgn_cont.continuousOn
  let κ₀ : ℝ := ‖gradient k x_min‖ ^ 2
  let K₀ : ℝ := ‖gradient k x_max‖ ^ 2
  have hκ₀_pos : 0 < κ₀ := by
    have hne := (isRegularValue_iff.mp (hreg hx_min_A)).2 x_min rfl
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hκK₀ : κ₀ ≤ K₀ := hx_min hx_max_A
  obtain ⟨R₀, hR₀⟩ := hA_comp.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hA_ball : A ⊆ Metric.ball 0 R := hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    ⟨R + 1, R + 2, by positivity, by linarith⟩
  let kTilde : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ χ x * k x
  have hkTilde : ContDiff ℝ 2 kTilde := (χ.contDiff (n := (2 : ℕ∞))).mul hk
  have hagree : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + 1),
      kTilde x = k x ∧ gradient kTilde x = gradient k x := fun x hx ↦ by
    have hev : kTilde =ᶠ[𝓝 x] k :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hx) fun y hy ↦ by
        change χ y * k y = k y
        rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]
    refine ⟨hev.eq_of_nhds, ?_⟩
    have hg1 : HasGradientAt k (gradient k x) x :=
      (hk.differentiable (by decide) x).hasGradientAt
    have hg2 : HasGradientAt kTilde (gradient k x) x := by
      rw [hasGradientAt_iff_hasFDerivAt] at hg1 ⊢
      exact hg1.congr_of_eventuallyEq hev
    exact hg2.gradient
  have hflow : HasCompleteGradFlow kTilde := by
    obtain ⟨C, hC⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 3)).exists_bound_of_continuousOn
        (hkTilde.continuous_gradient (by decide)).continuousOn
    refine hasCompleteGradFlow_of_boundedGrad hkTilde ⟨max C 0, fun x ↦ ?_⟩
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 3)
    · exact (hC x hx).trans (le_max_left C 0)
    · have hgt : R + 2 < dist x 0 := by
        have hnot : R + 3 < dist x 0 := not_le.mp (by simpa [Metric.mem_closedBall] using hx)
        linarith
      have hU : IsOpen {y : EuclideanSpace ℝ (Fin d) | R + 2 < dist y 0} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      have hev0 : kTilde =ᶠ[𝓝 x] 0 :=
        Filter.mem_of_superset (hU.mem_nhds hgt) fun y hy ↦ by
          change χ y * k y = 0
          rw [χ.zero_of_le_dist (le_of_lt hy), zero_mul]
      have hg0 : HasGradientAt kTilde 0 x := by
        rw [hasGradientAt_iff_hasFDerivAt, map_zero]
        exact (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev0
      rw [hg0.gradient, norm_zero]
      exact le_max_right C 0
  have hmoat : ∀ x₀ ∈ A, ∀ J : Set ℝ, J.OrdConnected → (0 : ℝ) ∈ J →
      (∀ s ∈ J, kTilde (gradFlow kTilde hflow x₀ s) ∈ Set.Icc (p₀ - ξ) (p₀ + ξ)) →
      ∀ s ∈ J, gradFlow kTilde hflow x₀ s ∈ A := by
    intro x₀ hx₀ J hJ h0J hJ_val s₁ hs₁
    by_contra hnotA
    let γ := gradFlow kTilde hflow x₀
    have hnorm_ge : R + 1 ≤ ‖γ s₁‖ := by
      by_contra hlt
      have hball : γ s₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + 1) :=
        mem_ball_zero_iff.mpr (not_le.mp hlt)
      have hmemA : γ s₁ ∈ A := by
        change k (γ s₁) ∈ Set.Icc (p₀ - ξ) (p₀ + ξ)
        rw [← (hagree (γ s₁) hball).1]
        exact hJ_val s₁ hs₁
      exact hnotA hmemA
    have hnorm0 : ‖γ 0‖ < R := by
      dsimp only [γ]
      rw [gradFlow_zero]
      exact mem_ball_zero_iff.mp (hA_ball hx₀)
    have huIcc_sub : Set.uIcc 0 s₁ ⊆ J := by
      rcases le_total 0 s₁ with h0s | hs0
      · rw [Set.uIcc_of_le h0s]; exact hJ.out h0J hs₁
      · rw [Set.uIcc_of_ge hs0]; exact hJ.out hs₁ h0J
    have hmid : R + 1 / 2 ∈ Set.uIcc ‖γ 0‖ ‖γ s₁‖ :=
      Set.Icc_subset_uIcc ⟨by linarith, by linarith⟩
    obtain ⟨sStar, hsStar_u, hsStar_norm⟩ :=
      intermediate_value_uIcc (continuous_gradFlow kTilde hflow x₀).norm.continuousOn hmid
    have hsStar_J : sStar ∈ J := huIcc_sub hsStar_u
    have hsStar_ball : γ sStar ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + 1) :=
      mem_ball_zero_iff.mpr (by linarith)
    have hsStar_A : γ sStar ∈ A := by
      change k (γ sStar) ∈ Set.Icc (p₀ - ξ) (p₀ + ξ)
      rw [← (hagree (γ sStar) hsStar_ball).1]
      exact hJ_val sStar hsStar_J
    have hlt_R : ‖γ sStar‖ < R := mem_ball_zero_iff.mp (hA_ball hsStar_A)
    linarith
  have hreach : ∀ x₀ ∈ A,
      x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ∧
      gradient kTilde x₀ ≠ 0 ∧
      Set.Icc (p₀ - ξ) (p₀ + ξ) ⊆ gradFlowRange kTilde hflow x₀ ∧
      ∀ z ∈ Set.Icc (p₀ - ξ) (p₀ + ξ),
        reparamMap kTilde hflow x₀ z ∈ A := by
    intro x₀ hx₀
    have hx₀_R : x₀ ∈ Metric.ball 0 R := hA_ball hx₀
    have hx₀_R1 : x₀ ∈ Metric.ball 0 (R + 1) :=
      Metric.ball_subset_ball (by linarith) hx₀_R
    have hne₀ : gradient kTilde x₀ ≠ 0 := by
      rw [(hagree x₀ hx₀_R1).2]
      exact (isRegularValue_iff.mp (hreg hx₀)).2 x₀ rfl
    let γ := gradFlow kTilde hflow x₀
    let α : ℝ → ℝ := fun s ↦ kTilde (γ s)
    have hα_mono : StrictMono α := strictMono_eval_gradFlow hkTilde hflow hne₀
    have hα0 : α 0 ∈ Set.Icc (p₀ - ξ) (p₀ + ξ) := by
      dsimp only [α, γ]
      rw [gradFlow_zero, (hagree x₀ hx₀_R1).1]
      exact hx₀
    let T₁ : ℝ := 2 * ξ / κ₀ + 1
    have hT₁_pos : 0 < T₁ := by positivity
    have hhi : p₀ + ξ < α T₁ := by
      by_contra hle
      push Not at hle
      have hIcc_in : ∀ s ∈ Set.Icc 0 T₁, α s ∈ Set.Icc (p₀ - ξ) (p₀ + ξ) := fun s hs ↦
        ⟨hα0.1.trans (hα_mono.monotone hs.1), (hα_mono.monotone hs.2).trans hle⟩
      have hγ_in_A : ∀ s ∈ Set.Icc 0 T₁, γ s ∈ A :=
        hmoat x₀ hx₀ (Set.Icc 0 T₁) ordConnected_Icc ⟨le_rfl, hT₁_pos.le⟩ hIcc_in
      let ψ : ℝ → ℝ := fun s ↦ α s - κ₀ * s
      have hψ_d : ∀ s : ℝ, HasDerivAt ψ (‖gradient kTilde (γ s)‖ ^ 2 - κ₀) s := fun s ↦ by
        have h1 := hasDerivAt_eval_gradFlow hkTilde hflow x₀ s
        have h2 : HasDerivAt (fun r : ℝ ↦ κ₀ * r) κ₀ s := by
          simpa only [mul_one] using (hasDerivAt_id' s).const_mul κ₀
        exact h1.sub h2
      have hψ_mono : MonotoneOn ψ (Set.Icc 0 T₁) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T₁)
          (fun s _ ↦ (hψ_d s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hψ_d s).hasDerivWithinAt) fun s hs ↦ ?_
        have hs' : s ∈ Set.Icc 0 T₁ := interior_subset hs
        have hγR1 : γ s ∈ Metric.ball 0 (R + 1) :=
          Metric.ball_subset_ball (by linarith) (hA_ball (hγ_in_A s hs'))
        rw [(hagree (γ s) hγR1).2]
        exact sub_nonneg.mpr (hx_min (hγ_in_A s hs'))
      have hle_ψ : ψ 0 ≤ ψ T₁ := hψ_mono ⟨le_rfl, hT₁_pos.le⟩ ⟨hT₁_pos.le, le_rfl⟩ hT₁_pos.le
      have hprod : κ₀ * T₁ = 2 * ξ + κ₀ := by
        dsimp only [T₁]; field_simp [hκ₀_pos.ne']
      dsimp only [ψ] at hle_ψ
      linarith [hα0.1]
    have hlo : α (-T₁) < p₀ - ξ := by
      by_contra hge
      push Not at hge
      have hIcc_in : ∀ s ∈ Set.Icc (-T₁) 0, α s ∈ Set.Icc (p₀ - ξ) (p₀ + ξ) := fun s hs ↦
        ⟨hge.trans (hα_mono.monotone hs.1), (hα_mono.monotone hs.2).trans hα0.2⟩
      have hγ_in_A : ∀ s ∈ Set.Icc (-T₁) 0, γ s ∈ A :=
        hmoat x₀ hx₀ (Set.Icc (-T₁) 0) ordConnected_Icc ⟨by linarith, le_rfl⟩ hIcc_in
      let ψ : ℝ → ℝ := fun s ↦ α s - κ₀ * s
      have hψ_d : ∀ s : ℝ, HasDerivAt ψ (‖gradient kTilde (γ s)‖ ^ 2 - κ₀) s := fun s ↦ by
        have h1 := hasDerivAt_eval_gradFlow hkTilde hflow x₀ s
        have h2 : HasDerivAt (fun r : ℝ ↦ κ₀ * r) κ₀ s := by
          simpa only [mul_one] using (hasDerivAt_id' s).const_mul κ₀
        exact h1.sub h2
      have hψ_mono : MonotoneOn ψ (Set.Icc (-T₁) 0) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (-T₁) 0)
          (fun s _ ↦ (hψ_d s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hψ_d s).hasDerivWithinAt) fun s hs ↦ ?_
        have hs' : s ∈ Set.Icc (-T₁) 0 := interior_subset hs
        have hγR1 : γ s ∈ Metric.ball 0 (R + 1) :=
          Metric.ball_subset_ball (by linarith) (hA_ball (hγ_in_A s hs'))
        rw [(hagree (γ s) hγR1).2]
        exact sub_nonneg.mpr (hx_min (hγ_in_A s hs'))
      have hle_ψ : ψ (-T₁) ≤ ψ 0 :=
        hψ_mono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      have hprod : κ₀ * (-T₁) = -(2 * ξ + κ₀) := by
        dsimp only [T₁]; field_simp [hκ₀_pos.ne']
      dsimp only [ψ] at hle_ψ
      linarith [hα0.2]
    have hrange_sub : Set.Icc (p₀ - ξ) (p₀ + ξ) ⊆ gradFlowRange kTilde hflow x₀ := by
      have h1 : α (-T₁) ∈ gradFlowRange kTilde hflow x₀ := ⟨-T₁, rfl⟩
      have h2 : α T₁ ∈ gradFlowRange kTilde hflow x₀ := ⟨T₁, rfl⟩
      exact (Set.Icc_subset_Icc hlo.le hhi.le).trans
        ((ordConnected_gradFlowRange hkTilde hflow x₀).out h1 h2)
    refine ⟨hx₀_R, hne₀, hrange_sub, fun z hz ↦ ?_⟩
    let t := gradFlowTime kTilde hflow x₀ z
    have hαt : α t = z := eval_gradFlowTime kTilde hflow x₀ (hrange_sub hz)
    have huIcc_in : ∀ s ∈ Set.uIcc 0 t, α s ∈ Set.Icc (p₀ - ξ) (p₀ + ξ) := fun s hs ↦ by
      rcases le_total 0 t with h0t | ht0
      · rw [Set.uIcc_of_le h0t] at hs
        exact ⟨hα0.1.trans (hα_mono.monotone hs.1),
          (hα_mono.monotone hs.2).trans (hαt.symm ▸ hz.2)⟩
      · rw [Set.uIcc_of_ge ht0] at hs
        exact ⟨(hαt.symm ▸ hz.1).trans (hα_mono.monotone hs.1),
          (hα_mono.monotone hs.2).trans hα0.2⟩
    exact hmoat x₀ hx₀ (Set.uIcc 0 t) ordConnected_uIcc left_mem_uIcc huIcc_in t right_mem_uIcc
  have hsand : ∀ {κ K : ℝ}, 0 < κ → κ ≤ κ₀ → K₀ ≤ K →
      ∀ x₀ ∈ A, ∀ z ∈ Set.Icc (p₀ - ξ) (p₀ + ξ),
        (z - p₀) ^ 2 / (2 * K) ≤ hccLyapunovCoord kTilde hflow x₀ p₀ z ∧
          hccLyapunovCoord kTilde hflow x₀ p₀ z ≤ (z - p₀) ^ 2 / (2 * κ) := by
    intro κ K hκ hκ_le hK_ge x₀ hx₀ z hz
    obtain ⟨-, hne₀, hrange_sub, hrep_A⟩ := hreach x₀ hx₀
    have hK_pos : 0 < K := (hκ₀_pos.trans_le hκK₀).trans_le hK_ge
    have hp₀_mem : p₀ ∈ gradFlowRange kTilde hflow x₀ := hrange_sub hp₀_Icc
    have hD_bounds : ∀ u ∈ Set.Icc (p₀ - ξ) (p₀ + ξ),
        κ ≤ ‖gradient kTilde (reparamMap kTilde hflow x₀ u)‖ ^ 2 ∧
          ‖gradient kTilde (reparamMap kTilde hflow x₀ u)‖ ^ 2 ≤ K := fun u hu ↦ by
      have hA_u := hrep_A u hu
      have hR1_u : reparamMap kTilde hflow x₀ u ∈ Metric.ball 0 (R + 1) :=
        Metric.ball_subset_ball (by linarith) (hA_ball hA_u)
      rw [(hagree _ hR1_u).2]
      exact ⟨hκ_le.trans (hx_min hA_u), (hx_max hA_u).trans hK_ge⟩
    have hquad_d : ∀ (c : ℝ), 0 < c → ∀ u : ℝ,
        HasDerivAt (fun w ↦ (w - p₀) ^ 2 / (2 * c)) ((u - p₀) / c) u := fun c hc u ↦ by
      have h1 := (((hasDerivAt_id' u).sub_const p₀).pow 2).div_const (2 * c)
      refine h1.congr_deriv ?_
      field_simp [hc.ne']
      ring
    rcases le_or_gt p₀ z with hpz | hzp
    · have hsub_Icc : Set.Icc p₀ z ⊆ Set.Icc (p₀ - ξ) (p₀ + ξ) :=
        fun u hu ↦ ⟨hp₀_Icc.1.trans hu.1, hu.2.trans hz.2⟩
      constructor
      · let φ₁ : ℝ → ℝ := fun u ↦ hccLyapunovCoord kTilde hflow x₀ p₀ u - (u - p₀) ^ 2 / (2 * K)
        have hd₁ : ∀ u ∈ Set.Icc p₀ z, HasDerivAt φ₁
            ((u - p₀) / ‖gradient kTilde (reparamMap kTilde hflow x₀ u)‖ ^ 2 -
              (u - p₀) / K) u := fun u hu ↦
          (hasDerivAt_hccLyapunovCoord hkTilde hflow hne₀ hp₀_mem
            (hrange_sub (hsub_Icc hu))).sub (hquad_d K hK_pos u)
        have hm₁ : MonotoneOn φ₁ (Set.Icc p₀ z) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc p₀ z)
            (fun u hu ↦ (hd₁ u hu).continuousAt.continuousWithinAt)
            (fun u hu ↦ (hd₁ u (interior_subset hu)).hasDerivWithinAt) fun u hu ↦ by
              have hu' : u ∈ Set.Icc p₀ z := interior_subset hu
              obtain ⟨h1, h2⟩ := hD_bounds u (hsub_Icc hu')
              exact sub_nonneg.mpr
                (div_le_div_of_nonneg_left (sub_nonneg.mpr hu'.1) (hκ.trans_le h1) h2)
        have hle := hm₁ ⟨le_rfl, hpz⟩ ⟨hpz, le_rfl⟩ hpz
        dsimp only [φ₁] at hle
        rw [hccLyapunovCoord_self, sub_self] at hle
        norm_num at hle
        linarith
      · let φ₂ : ℝ → ℝ := fun u ↦ (u - p₀) ^ 2 / (2 * κ) - hccLyapunovCoord kTilde hflow x₀ p₀ u
        have hd₂ : ∀ u ∈ Set.Icc p₀ z, HasDerivAt φ₂
            ((u - p₀) / κ -
              (u - p₀) / ‖gradient kTilde (reparamMap kTilde hflow x₀ u)‖ ^ 2) u := fun u hu ↦
          (hquad_d κ hκ u).sub (hasDerivAt_hccLyapunovCoord hkTilde hflow hne₀ hp₀_mem
            (hrange_sub (hsub_Icc hu)))
        have hm₂ : MonotoneOn φ₂ (Set.Icc p₀ z) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc p₀ z)
            (fun u hu ↦ (hd₂ u hu).continuousAt.continuousWithinAt)
            (fun u hu ↦ (hd₂ u (interior_subset hu)).hasDerivWithinAt) fun u hu ↦ by
              have hu' : u ∈ Set.Icc p₀ z := interior_subset hu
              obtain ⟨h1, -⟩ := hD_bounds u (hsub_Icc hu')
              exact sub_nonneg.mpr
                (div_le_div_of_nonneg_left (sub_nonneg.mpr hu'.1) hκ h1)
        have hle := hm₂ ⟨le_rfl, hpz⟩ ⟨hpz, le_rfl⟩ hpz
        dsimp only [φ₂] at hle
        rw [hccLyapunovCoord_self, sub_self] at hle
        norm_num at hle
        linarith
    · have hsub_Icc : Set.Icc z p₀ ⊆ Set.Icc (p₀ - ξ) (p₀ + ξ) :=
        fun u hu ↦ ⟨hz.1.trans hu.1, hu.2.trans hp₀_Icc.2⟩
      constructor
      · let φ₁ : ℝ → ℝ := fun u ↦ hccLyapunovCoord kTilde hflow x₀ p₀ u - (u - p₀) ^ 2 / (2 * K)
        have hd₁ : ∀ u ∈ Set.Icc z p₀, HasDerivAt φ₁
            ((u - p₀) / ‖gradient kTilde (reparamMap kTilde hflow x₀ u)‖ ^ 2 -
              (u - p₀) / K) u := fun u hu ↦
          (hasDerivAt_hccLyapunovCoord hkTilde hflow hne₀ hp₀_mem
            (hrange_sub (hsub_Icc hu))).sub (hquad_d K hK_pos u)
        have ha₁ : AntitoneOn φ₁ (Set.Icc z p₀) :=
          antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc z p₀)
            (fun u hu ↦ (hd₁ u hu).continuousAt.continuousWithinAt)
            (fun u hu ↦ (hd₁ u (interior_subset hu)).hasDerivWithinAt) fun u hu ↦ by
              have hu' : u ∈ Set.Icc z p₀ := interior_subset hu
              obtain ⟨h1, h2⟩ := hD_bounds u (hsub_Icc hu')
              have hpos_le : (p₀ - u) / K ≤
                  (p₀ - u) / ‖gradient kTilde (reparamMap kTilde hflow x₀ u)‖ ^ 2 :=
                div_le_div_of_nonneg_left (sub_nonneg.mpr hu'.2) (hκ.trans_le h1) h2
              have heq1 : (u - p₀) / K = -((p₀ - u) / K) := by ring
              have heq2 : (u - p₀) / ‖gradient kTilde (reparamMap kTilde hflow x₀ u)‖ ^ 2 =
                  -((p₀ - u) / ‖gradient kTilde (reparamMap kTilde hflow x₀ u)‖ ^ 2) := by ring
              linarith
        have hle := ha₁ ⟨le_rfl, hzp.le⟩ ⟨hzp.le, le_rfl⟩ hzp.le
        dsimp only [φ₁] at hle
        rw [hccLyapunovCoord_self, sub_self] at hle
        norm_num at hle
        linarith
      · let φ₂ : ℝ → ℝ := fun u ↦ (u - p₀) ^ 2 / (2 * κ) - hccLyapunovCoord kTilde hflow x₀ p₀ u
        have hd₂ : ∀ u ∈ Set.Icc z p₀, HasDerivAt φ₂
            ((u - p₀) / κ -
              (u - p₀) / ‖gradient kTilde (reparamMap kTilde hflow x₀ u)‖ ^ 2) u := fun u hu ↦
          (hquad_d κ hκ u).sub (hasDerivAt_hccLyapunovCoord hkTilde hflow hne₀ hp₀_mem
            (hrange_sub (hsub_Icc hu)))
        have ha₂ : AntitoneOn φ₂ (Set.Icc z p₀) :=
          antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc z p₀)
            (fun u hu ↦ (hd₂ u hu).continuousAt.continuousWithinAt)
            (fun u hu ↦ (hd₂ u (interior_subset hu)).hasDerivWithinAt) fun u hu ↦ by
              have hu' : u ∈ Set.Icc z p₀ := interior_subset hu
              obtain ⟨h1, -⟩ := hD_bounds u (hsub_Icc hu')
              have hpos_le : (p₀ - u) / ‖gradient kTilde (reparamMap kTilde hflow x₀ u)‖ ^ 2 ≤
                  (p₀ - u) / κ :=
                div_le_div_of_nonneg_left (sub_nonneg.mpr hu'.2) hκ h1
              have heq1 : (u - p₀) / κ = -((p₀ - u) / κ) := by ring
              have heq2 : (u - p₀) / ‖gradient kTilde (reparamMap kTilde hflow x₀ u)‖ ^ 2 =
                  -((p₀ - u) / ‖gradient kTilde (reparamMap kTilde hflow x₀ u)‖ ^ 2) := by ring
              linarith
        have hle := ha₂ ⟨le_rfl, hzp.le⟩ ⟨hzp.le, le_rfl⟩ hzp.le
        dsimp only [φ₂] at hle
        rw [hccLyapunovCoord_self, sub_self] at hle
        norm_num at hle
        linarith
  refine ⟨{
    R := R
    hR_pos := hR_pos
    κ₀ := κ₀
    hκ₀_pos := hκ₀_pos
    K₀ := K₀
    hκK₀ := hκK₀
    kTilde := kTilde
    hkTilde := hkTilde
    hflow := hflow
    agree_ball := hagree
    mem_ball_of_mem_Icc := fun x₀ hx₀ ↦
      let ⟨h1, h2, h3, h4⟩ := hreach x₀ hx₀
      ⟨h1, h2, h3, fun z hz ↦ hA_ball (h4 z hz)⟩
    sandwich_Icc := hsand
    mem_Icc_of_lt := fun {K} hK_ge x₀ hx₀ z hz hlt ↦ by
      obtain ⟨-, hne₀, hrange_sub, -⟩ := hreach x₀ hx₀
      have hp₀_mem : p₀ ∈ gradFlowRange kTilde hflow x₀ := hrange_sub hp₀_Icc
      by_contra hnot
      rcases lt_or_ge z (p₀ - ξ) with hlt_lo | hge_lo
      · have hp_lo_Icc : p₀ - ξ ∈ Set.Icc (p₀ - ξ) (p₀ + ξ) := ⟨le_rfl, by linarith⟩
        have hgt := strictAntiOn_hccLyapunovCoord_Iic hkTilde hflow hne₀ hp₀_mem
          ⟨hz, Set.mem_Iic.mpr (by linarith)⟩
          ⟨hrange_sub hp_lo_Icc, Set.mem_Iic.mpr (by linarith)⟩ hlt_lo
        have hlb := (hsand hκ₀_pos le_rfl hK_ge x₀ hx₀ (p₀ - ξ) hp_lo_Icc).1
        have hsq : ((p₀ - ξ) - p₀) ^ 2 / (2 * K) = ξ ^ 2 / (2 * K) := by ring
        linarith
      · have hgt_hi : p₀ + ξ < z := lt_of_not_ge fun hle_hi ↦ hnot ⟨hge_lo, hle_hi⟩
        have hp_hi_Icc : p₀ + ξ ∈ Set.Icc (p₀ - ξ) (p₀ + ξ) := ⟨by linarith, le_rfl⟩
        have hgt := strictMonoOn_hccLyapunovCoord_Ici hkTilde hflow hne₀ hp₀_mem
          ⟨hrange_sub hp_hi_Icc, Set.mem_Ici.mpr (by linarith)⟩
          ⟨hz, Set.mem_Ici.mpr (by linarith)⟩ hgt_hi
        have hlb := (hsand hκ₀_pos le_rfl hK_ge x₀ hx₀ (p₀ + ξ) hp_hi_Icc).1
        have hsq : ((p₀ + ξ) - p₀) ^ 2 / (2 * K) = ξ ^ 2 / (2 * K) := by ring
        linarith
  }⟩

end BumpOperatorHelper

/-! ### 3. Main Hidden Stability Theorem (`\label{th:hidden_meta_stability}`) -/

section MainHiddenStability

/-- **Hidden Stability Theorem (`\label{th:hidden_meta_stability}`)**
(`contents/theorems/th_output_stable.tex`, `appendix/convex.tex:96-162`): if
`(p, q) ∈ vonNeumannSolutions G.L`, there exists `ξ > 0` such that `[p i - ξ, p i + ξ]` and
`[q j - ξ, q j + ξ]` consist of regular values of `G.f i` and `G.g j`, and each `G.f i`, `G.g j`
is a proper map, then for every `ε > 0` there exists `δ > 0` such that every initialization
`(θ₀, φ₀)` with `outputSqDist G p q θ₀ φ₀ < δ` admits a global forward `[0, ∞)` GDA trajectory,
and every global forward `[0, ∞)` GDA trajectory from `(θ₀, φ₀)` satisfies
`outputSqDist G p q (γ t).1 (γ t).2 < ε` for all `t ≥ 0`. -/
theorem th_hidden_meta_stability {N M : ℕ} {n₁ : Fin N → ℕ} {m₁ : Fin M → ℕ}
    (G : HiddenGame N M n₁ m₁)
    {p : EuclideanSpace ℝ (Fin N)} {q : EuclideanSpace ℝ (Fin M)}
    (hpq : (p, q) ∈ vonNeumannSolutions G.L)
    {ξ : ℝ} (hξ : 0 < ξ)
    (hreg_f : ∀ i, Set.Icc (p i - ξ) (p i + ξ) ⊆ {a | IsRegularValue (G.f i) a})
    (hreg_g : ∀ j, Set.Icc (q j - ξ) (q j + ξ) ⊆ {a | IsRegularValue (G.g j) a})
    (hprop_f : ∀ i, IsProperMap (G.f i))
    (hprop_g : ∀ j, IsProperMap (G.g j)) :
    ∀ ε > 0, ∃ δ > 0, ∀ θ₀ : MinParam n₁, ∀ φ₀ : MaxParam m₁,
      outputSqDist G p q θ₀ φ₀ < δ →
      (∃ γ : ℝ → MinParam n₁ × MaxParam m₁,
        ODE.IsGlobalForwardODESol G.gdaVec Set.univ (θ₀, φ₀) γ) ∧
      ∀ γ : ℝ → MinParam n₁ × MaxParam m₁,
        ODE.IsGlobalForwardODESol G.gdaVec Set.univ (θ₀, φ₀) γ →
        ∀ t ≥ 0, outputSqDist G p q (γ t).1 (γ t).2 < ε := by
  classical
  by_cases hNM : N = 0 ∧ M = 0
  · obtain ⟨rfl, rfl⟩ := hNM
    intro ε hε
    refine ⟨1, zero_lt_one, fun θ₀ φ₀ _ ↦ ?_⟩
    have hsub : Subsingleton (MinParam n₁ × MaxParam m₁) := by
      refine ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ Prod.ext ?_ ?_⟩
      · ext i; exact Fin.elim0 i
      · ext j; exact Fin.elim0 j
    have hfix : G.gdaVec (θ₀, φ₀) = 0 := hsub.elim _ _
    have hconst : ODE.IsGlobalForwardODESol G.gdaVec Set.univ (θ₀, φ₀) (fun _ ↦ (θ₀, φ₀)) :=
      ODE.isGlobalForwardODESol_const_of_isFixedPoint (mem_univ _) (isFixedPoint_iff.mpr hfix)
    refine ⟨⟨fun _ ↦ (θ₀, φ₀), hconst⟩, fun γ _ t _ ↦ ?_⟩
    rw [outputSqDist_eq_sum]
    simpa using hε
  · have huniv_ne : (Finset.univ : Finset (Fin N ⊕ Fin M)).Nonempty := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · have hM : 0 < M := Nat.pos_of_ne_zero fun hM0 ↦ hNM ⟨rfl, hM0⟩
        exact ⟨Sum.inr ⟨0, hM⟩, Finset.mem_univ _⟩
      · exact ⟨Sum.inl ⟨0, hN⟩, Finset.mem_univ _⟩
    let bf : ∀ i : Fin N, BumpedRegularOp (G.f i) (p i) ξ := fun i ↦
      (exists_bumpedRegularOp (G.fContDiff i) (hprop_f i) hξ (hreg_f i)).some
    let bg : ∀ j : Fin M, BumpedRegularOp (G.g j) (q j) ξ := fun j ↦
      (exists_bumpedRegularOp (G.gContDiff j) (hprop_g j) hξ (hreg_g j)).some
    let κ_fn : Fin N ⊕ Fin M → ℝ := Sum.elim (fun i ↦ (bf i).κ₀) (fun j ↦ (bg j).κ₀)
    let K_fn : Fin N ⊕ Fin M → ℝ := Sum.elim (fun i ↦ (bf i).K₀) (fun j ↦ (bg j).K₀)
    let κ : ℝ := (Finset.univ : Finset (Fin N ⊕ Fin M)).inf' huniv_ne κ_fn
    let K : ℝ := (Finset.univ : Finset (Fin N ⊕ Fin M)).sup' huniv_ne K_fn
    have hκ_pos : 0 < κ := (Finset.lt_inf'_iff huniv_ne).mpr fun s _ ↦ by
      cases s with
      | inl i => exact (bf i).hκ₀_pos
      | inr j => exact (bg j).hκ₀_pos
    have hκ_le_f : ∀ i : Fin N, κ ≤ (bf i).κ₀ :=
      fun i ↦ Finset.inf'_le κ_fn (Finset.mem_univ (Sum.inl i))
    have hκ_le_g : ∀ j : Fin M, κ ≤ (bg j).κ₀ :=
      fun j ↦ Finset.inf'_le κ_fn (Finset.mem_univ (Sum.inr j))
    have hK_ge_f : ∀ i : Fin N, (bf i).K₀ ≤ K :=
      fun i ↦ Finset.le_sup' K_fn (Finset.mem_univ (Sum.inl i))
    have hK_ge_g : ∀ j : Fin M, (bg j).K₀ ≤ K :=
      fun j ↦ Finset.le_sup' K_fn (Finset.mem_univ (Sum.inr j))
    have hκ_le_K : κ ≤ K := by
      obtain ⟨s₀, hs₀⟩ := huniv_ne
      have h1 : κ ≤ κ_fn s₀ := Finset.inf'_le κ_fn hs₀
      have h2 : κ_fn s₀ ≤ K_fn s₀ := by
        cases s₀ with
        | inl i => exact (bf i).hκK₀
        | inr j => exact (bg j).hκK₀
      exact (h1.trans h2).trans (Finset.le_sup' K_fn hs₀)
    have hK_pos : 0 < K := hκ_pos.trans_le hκ_le_K
    let GTilde : HiddenGame N M n₁ m₁ := {
      f := fun i ↦ (bf i).kTilde
      g := fun j ↦ (bg j).kTilde
      L := G.L
      fContDiff := fun i ↦ (bf i).hkTilde
      gContDiff := fun j ↦ (bg j).hkTilde
      LContDiff := G.LContDiff
      LConvexConcave := G.LConvexConcave
    }
    let hfT : ∀ i : Fin N, HasCompleteGradFlow (GTilde.f i) := fun i ↦ (bf i).hflow
    let hgT : ∀ j : Fin M, HasCompleteGradFlow (GTilde.g j) := fun j ↦ (bg j).hflow
    intro ε hε
    let δ : ℝ := min (ξ ^ 2) ε * (κ / K)
    have hδ_pos : 0 < δ := mul_pos (lt_min (sq_pos_of_pos hξ) hε) (div_pos hκ_pos hK_pos)
    refine ⟨δ, hδ_pos, fun θ₀ φ₀ hr0 ↦ ?_⟩
    have hratio_le_one : κ / K ≤ 1 := (div_le_one hK_pos).mpr hκ_le_K
    have hδ_le_ξ : δ ≤ ξ ^ 2 :=
      (mul_le_of_le_one_right (le_min (sq_nonneg ξ) hε.le) hratio_le_one).trans (min_le_left _ _)
    have hr0_sum := outputSqDist_eq_sum G p q θ₀ φ₀
    have hθ₀_Icc : ∀ i : Fin N, G.f i (θ₀ i) ∈ Set.Icc (p i - ξ) (p i + ξ) := fun i ↦ by
      have hsq : (G.f i (θ₀ i) - p i) ^ 2 < ξ ^ 2 := by
        have hle1 := Finset.single_le_sum (fun k _ ↦ sq_nonneg (G.f k (θ₀ k) - p k))
          (Finset.mem_univ i)
        have hsum_g_nn : 0 ≤ ∑ j : Fin M, (G.g j (φ₀ j) - q j) ^ 2 :=
          Finset.sum_nonneg fun j _ ↦ sq_nonneg _
        linarith
      have habs : |G.f i (θ₀ i) - p i| < ξ := by
        simpa only [abs_of_pos hξ] using sq_lt_sq.mp hsq
      rw [abs_lt] at habs
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    have hφ₀_Icc : ∀ j : Fin M, G.g j (φ₀ j) ∈ Set.Icc (q j - ξ) (q j + ξ) := fun j ↦ by
      have hsq : (G.g j (φ₀ j) - q j) ^ 2 < ξ ^ 2 := by
        have hle2 := Finset.single_le_sum (fun k _ ↦ sq_nonneg (G.g k (φ₀ k) - q k))
          (Finset.mem_univ j)
        have hsum_f_nn : 0 ≤ ∑ i : Fin N, (G.f i (θ₀ i) - p i) ^ 2 :=
          Finset.sum_nonneg fun i _ ↦ sq_nonneg _
        linarith
      have habs : |G.g j (φ₀ j) - q j| < ξ := by
        simpa only [abs_of_pos hξ] using sq_lt_sq.mp hsq
      rw [abs_lt] at habs
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    have hsafeT : IsSafeInit GTilde hfT hgT θ₀ φ₀ p q := by
      refine isSafeInit_iff.mpr ⟨fun i ↦ ((bf i).mem_ball_of_mem_Icc (θ₀ i) (hθ₀_Icc i)).2.1,
        fun j ↦ ((bg j).mem_ball_of_mem_Icc (φ₀ j) (hφ₀_Icc j)).2.1,
        fun i ↦ ((bf i).mem_ball_of_mem_Icc (θ₀ i) (hθ₀_Icc i)).2.2.1 ⟨by linarith, by linarith⟩,
        fun j ↦ ((bg j).mem_ball_of_mem_Icc (φ₀ j) (hφ₀_Icc j)).2.2.1 ⟨by linarith, by linarith⟩⟩
    obtain ⟨η, hη_sol, -⟩ := existsUnique_globalForwardODESol_gdaVec GTilde hsafeT hpq
    have hη_pair : ODE.IsGlobalForwardODESol GTilde.gdaVec Set.univ (θ₀, φ₀)
        (fun t ↦ ((η t).1, (η t).2)) := hη_sol
    obtain ⟨hmem_dom, hrec_f, hrec_g, htrans_sol⟩ :=
      theorem_reparametrization GTilde hfT hgT hη_pair
    obtain ⟨-, -, hanti⟩ := lemma_lyapunov_function GTilde hsafeT hpq htrans_sol
    have hH0_lt : hccLyapunov GTilde hfT hgT θ₀ φ₀ p q (GTilde.evalMin θ₀, GTilde.evalMax φ₀) <
        min (ξ ^ 2) ε / (2 * K) := by
      rw [hccLyapunov_def]
      have hf0_le : (∑ i : Fin N, hccLyapunovCoord (GTilde.f i) (hfT i) (θ₀ i) (p i)
            (GTilde.evalMin θ₀ i)) ≤
          (∑ i : Fin N, (G.f i (θ₀ i) - p i) ^ 2) / (2 * κ) := by
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hball : θ₀ i ∈ Metric.ball 0 ((bf i).R + 1) :=
          Metric.ball_subset_ball (by linarith) ((bf i).mem_ball_of_mem_Icc (θ₀ i) (hθ₀_Icc i)).1
        have heq_val : GTilde.evalMin θ₀ i = G.f i (θ₀ i) :=
          ((bf i).agree_ball (θ₀ i) hball).1
        rw [heq_val]
        exact ((bf i).sandwich_Icc hκ_pos (hκ_le_f i) (hK_ge_f i) (θ₀ i) (hθ₀_Icc i)
          (G.f i (θ₀ i)) (hθ₀_Icc i)).2
      have hg0_le : (∑ j : Fin M, hccLyapunovCoord (GTilde.g j) (hgT j) (φ₀ j) (q j)
            (GTilde.evalMax φ₀ j)) ≤
          (∑ j : Fin M, (G.g j (φ₀ j) - q j) ^ 2) / (2 * κ) := by
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hball : φ₀ j ∈ Metric.ball 0 ((bg j).R + 1) :=
          Metric.ball_subset_ball (by linarith) ((bg j).mem_ball_of_mem_Icc (φ₀ j) (hφ₀_Icc j)).1
        have heq_val : GTilde.evalMax φ₀ j = G.g j (φ₀ j) :=
          ((bg j).agree_ball (φ₀ j) hball).1
        rw [heq_val]
        exact ((bg j).sandwich_Icc hκ_pos (hκ_le_g j) (hK_ge_g j) (φ₀ j) (hφ₀_Icc j)
          (G.g j (φ₀ j)) (hφ₀_Icc j)).2
      have h2κ : 0 < 2 * κ := by positivity
      calc (∑ i : Fin N, hccLyapunovCoord (GTilde.f i) (hfT i) (θ₀ i) (p i)
              (GTilde.evalMin θ₀ i)) +
            (∑ j : Fin M, hccLyapunovCoord (GTilde.g j) (hgT j) (φ₀ j) (q j)
              (GTilde.evalMax φ₀ j))
          ≤ (∑ i : Fin N, (G.f i (θ₀ i) - p i) ^ 2) / (2 * κ) +
              (∑ j : Fin M, (G.g j (φ₀ j) - q j) ^ 2) / (2 * κ) := add_le_add hf0_le hg0_le
        _ = outputSqDist G p q θ₀ φ₀ / (2 * κ) := by rw [← add_div, ← hr0_sum]
        _ < δ / (2 * κ) := div_lt_div_of_pos_right hr0 h2κ
        _ = min (ξ ^ 2) ε / (2 * K) := by
            dsimp only [δ]
            field_simp [hκ_pos.ne', hK_pos.ne']
    have hstay : ∀ t : ℝ, 0 ≤ t →
        (∀ i : Fin N, GTilde.f i ((η t).1 i) ∈ Set.Icc (p i - ξ) (p i + ξ) ∧
          (η t).1 i ∈ Metric.ball 0 ((bf i).R)) ∧
        (∀ j : Fin M, GTilde.g j ((η t).2 j) ∈ Set.Icc (q j - ξ) (q j + ξ) ∧
          (η t).2 j ∈ Metric.ball 0 ((bg j).R)) := by
      intro t ht
      obtain ⟨hne_f, hne_g, hp_r, hq_r⟩ := isSafeInit_iff.mp hsafeT
      obtain ⟨hx_dom, hy_dom⟩ := (GTilde.mem_transformedDomain_iff hfT hgT).mp (hmem_dom t ht)
      have hHt_lt : hccLyapunov GTilde hfT hgT θ₀ φ₀ p q
          (GTilde.evalMin (η t).1, GTilde.evalMax (η t).2) < min (ξ ^ 2) ε / (2 * K) := by
        have hle := hanti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
        have h0_eq : (GTilde.evalMin (η 0).1, GTilde.evalMax (η 0).2) =
            (GTilde.evalMin θ₀, GTilde.evalMax φ₀) := by
          rw [congrArg Prod.fst hη_sol.apply_zero, congrArg Prod.snd hη_sol.apply_zero]
        exact (hle.trans_eq (congrArg _ h0_eq)).trans_lt hH0_lt
      rw [hccLyapunov_def] at hHt_lt
      have hsum_f_nn : 0 ≤ ∑ i : Fin N, hccLyapunovCoord (GTilde.f i) (hfT i) (θ₀ i) (p i)
          (GTilde.evalMin (η t).1 i) :=
        Finset.sum_nonneg fun i _ ↦
          hccLyapunovCoord_nonneg (GTilde.fContDiff i) (hfT i) (hne_f i) (hp_r i) (hx_dom i)
      have hsum_g_nn : 0 ≤ ∑ j : Fin M, hccLyapunovCoord (GTilde.g j) (hgT j) (φ₀ j) (q j)
          (GTilde.evalMax (η t).2 j) :=
        Finset.sum_nonneg fun j _ ↦
          hccLyapunovCoord_nonneg (GTilde.gContDiff j) (hgT j) (hne_g j) (hq_r j) (hy_dom j)
      have hmin_le : min (ξ ^ 2) ε / (2 * K) ≤ ξ ^ 2 / (2 * K) :=
        div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · have hcoord_lt : hccLyapunovCoord (GTilde.f i) (hfT i) (θ₀ i) (p i)
            (GTilde.f i ((η t).1 i)) < ξ ^ 2 / (2 * K) := by
          have h1 := Finset.single_le_sum
            (fun k _ ↦ hccLyapunovCoord_nonneg (GTilde.fContDiff k) (hfT k) (hne_f k)
              (hp_r k) (hx_dom k)) (Finset.mem_univ i)
          dsimp only at h1 hHt_lt
          rw [GTilde.evalMin_apply] at h1
          linarith
        have hIcc := (bf i).mem_Icc_of_lt (hK_ge_f i) (θ₀ i) (hθ₀_Icc i)
          (GTilde.f i ((η t).1 i)) (hx_dom i) hcoord_lt
        refine ⟨hIcc, ?_⟩
        rw [← hrec_f t ht i]
        exact ((bf i).mem_ball_of_mem_Icc (θ₀ i) (hθ₀_Icc i)).2.2.2 _ hIcc
      · have hcoord_lt : hccLyapunovCoord (GTilde.g j) (hgT j) (φ₀ j) (q j)
            (GTilde.g j ((η t).2 j)) < ξ ^ 2 / (2 * K) := by
          have h1 := Finset.single_le_sum
            (fun k _ ↦ hccLyapunovCoord_nonneg (GTilde.gContDiff k) (hgT k) (hne_g k)
              (hq_r k) (hy_dom k)) (Finset.mem_univ j)
          dsimp only at h1 hHt_lt
          rw [GTilde.evalMax_apply] at h1
          linarith
        have hIcc := (bg j).mem_Icc_of_lt (hK_ge_g j) (φ₀ j) (hφ₀_Icc j)
          (GTilde.g j ((η t).2 j)) (hy_dom j) hcoord_lt
        refine ⟨hIcc, ?_⟩
        rw [← hrec_g t ht j]
        exact ((bg j).mem_ball_of_mem_Icc (φ₀ j) (hφ₀_Icc j)).2.2.2 _ hIcc
    have heval_eq : ∀ t : ℝ, 0 ≤ t →
        GTilde.evalMin (η t).1 = G.evalMin (η t).1 ∧
          GTilde.evalMax (η t).2 = G.evalMax (η t).2 := fun t ht ↦ by
      obtain ⟨hf_t, hg_t⟩ := hstay t ht
      refine ⟨?_, ?_⟩
      · ext i
        have hb : (η t).1 i ∈ Metric.ball 0 ((bf i).R + 1) :=
          Metric.ball_subset_ball (by linarith) (hf_t i).2
        exact ((bf i).agree_ball ((η t).1 i) hb).1
      · ext j
        have hb : (η t).2 j ∈ Metric.ball 0 ((bg j).R + 1) :=
          Metric.ball_subset_ball (by linarith) (hg_t j).2
        exact ((bg j).agree_ball ((η t).2 j) hb).1
    have hη_G : ODE.IsGlobalForwardODESol G.gdaVec Set.univ (θ₀, φ₀) η := by
      refine ODE.isGlobalForwardODESol_iff.mpr ⟨hη_sol.apply_zero, fun _ _ ↦ mem_univ _,
        fun t ht ↦ ?_⟩
      obtain ⟨hf_t, hg_t⟩ := hstay t ht
      obtain ⟨hev_min, hev_max⟩ := heval_eq t ht
      have hvec_eq : GTilde.gdaVec (η t) = G.gdaVec (η t) := by
        rw [GTilde.gdaVec_apply, G.gdaVec_apply]
        ext i
        · dsimp only
          simp only [GTilde.gdaMinVec_apply, G.gdaMinVec_apply, hev_min, hev_max]
          have hb : (η t).1 i ∈ Metric.ball 0 ((bf i).R + 1) :=
            Metric.ball_subset_ball (by linarith) (hf_t i).2
          rw [((bf i).agree_ball ((η t).1 i) hb).2]
        · dsimp only
          simp only [GTilde.gdaMaxVec_apply, G.gdaMaxVec_apply, hev_min, hev_max]
          have hb : (η t).2 i ∈ Metric.ball 0 ((bg i).R + 1) :=
            Metric.ball_subset_ball (by linarith) (hg_t i).2
          rw [((bg i).agree_ball ((η t).2 i) hb).2]
      simpa only [hvec_eq] using hη_sol.hasDerivWithinAt ht
    have hbound_η : ∀ t : ℝ, 0 ≤ t → outputSqDist G p q (η t).1 (η t).2 < ε := fun t ht ↦ by
      obtain ⟨hf_t, hg_t⟩ := hstay t ht
      obtain ⟨hev_min, hev_max⟩ := heval_eq t ht
      have hHt_lt : hccLyapunov GTilde hfT hgT θ₀ φ₀ p q
          (GTilde.evalMin (η t).1, GTilde.evalMax (η t).2) < ε / (2 * K) := by
        have hle := hanti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
        have h0_eq : (GTilde.evalMin (η 0).1, GTilde.evalMax (η 0).2) =
            (GTilde.evalMin θ₀, GTilde.evalMax φ₀) := by
          rw [congrArg Prod.fst hη_sol.apply_zero, congrArg Prod.snd hη_sol.apply_zero]
        have hmin_ε : min (ξ ^ 2) ε / (2 * K) ≤ ε / (2 * K) :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
        exact ((hle.trans_eq (congrArg _ h0_eq)).trans_lt hH0_lt).trans_le hmin_ε
      rw [hccLyapunov_def] at hHt_lt
      have hlb_f : (∑ i : Fin N, (G.f i ((η t).1 i) - p i) ^ 2) / (2 * K) ≤
          ∑ i : Fin N, hccLyapunovCoord (GTilde.f i) (hfT i) (θ₀ i) (p i)
            (GTilde.evalMin (η t).1 i) := by
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hb : (η t).1 i ∈ Metric.ball 0 ((bf i).R + 1) :=
          Metric.ball_subset_ball (by linarith) (hf_t i).2
        have heq_f : G.f i ((η t).1 i) = GTilde.f i ((η t).1 i) :=
          ((bf i).agree_ball ((η t).1 i) hb).1.symm
        rw [heq_f]
        exact ((bf i).sandwich_Icc hκ_pos (hκ_le_f i) (hK_ge_f i) (θ₀ i) (hθ₀_Icc i)
          (GTilde.f i ((η t).1 i)) (hf_t i).1).1
      have hlb_g : (∑ j : Fin M, (G.g j ((η t).2 j) - q j) ^ 2) / (2 * K) ≤
          ∑ j : Fin M, hccLyapunovCoord (GTilde.g j) (hgT j) (φ₀ j) (q j)
            (GTilde.evalMax (η t).2 j) := by
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hb : (η t).2 j ∈ Metric.ball 0 ((bg j).R + 1) :=
          Metric.ball_subset_ball (by linarith) (hg_t j).2
        have heq_g : G.g j ((η t).2 j) = GTilde.g j ((η t).2 j) :=
          ((bg j).agree_ball ((η t).2 j) hb).1.symm
        rw [heq_g]
        exact ((bg j).sandwich_Icc hκ_pos (hκ_le_g j) (hK_ge_g j) (φ₀ j) (hφ₀_Icc j)
          (GTilde.g j ((η t).2 j)) (hg_t j).1).1
      have hdiv_lt : outputSqDist G p q (η t).1 (η t).2 / (2 * K) < ε / (2 * K) := by
        rw [outputSqDist_eq_sum, add_div]
        exact (add_le_add hlb_f hlb_g).trans_lt hHt_lt
      have h2K : 0 < 2 * K := by positivity
      exact (div_lt_div_iff_of_pos_right h2K).mp hdiv_lt
    refine ⟨⟨η, hη_G⟩, fun γ hγ t ht ↦ ?_⟩
    have heq := ODE.eqOn_Ici_of_locallyLipschitzOn (G.locallyLipschitzOn_gdaVec Set.univ)
      hγ hη_G ht
    rw [heq]
    exact hbound_η t ht

end MainHiddenStability

/-! ### 4. Concrete Non-Vacuity Instantiation -/

section NonVacuity

/-- Concrete 1D quadratic saddle payoff `L(x, y) = (x 0) ^ 2 - (y 0) ^ 2` for non-vacuity
verification of `th_hidden_meta_stability`. -/
def quadSaddleL (x y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (x 0) ^ 2 - (y 0) ^ 2

/-- Defining equality for `quadSaddleL`. -/
theorem quadSaddleL_def (x y : EuclideanSpace ℝ (Fin 1)) :
    quadSaddleL x y = (x 0) ^ 2 - (y 0) ^ 2 := by
  unfold quadSaddleL
  rfl

/-- Evaluation formula for `quadSaddleL`. -/
@[simp, grind =]
theorem quadSaddleL_apply (x y : EuclideanSpace ℝ (Fin 1)) :
    quadSaddleL x y = (x 0) ^ 2 - (y 0) ^ 2 := by
  unfold quadSaddleL
  rfl

/-- `quadSaddleL` is `C^2` on `EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)`. -/
theorem contDiff_quadSaddleL : ContDiff ℝ 2 (Function.uncurry quadSaddleL) := by
  have hx : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.1 0) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).contDiff.comp contDiff_fst
  have hy : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.2 0) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).contDiff.comp contDiff_snd
  exact (hx.pow 2).sub (hy.pow 2)

/-- `quadSaddleL` is convex-concave on `EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)`. -/
theorem isConvexConcave_quadSaddleL : IsConvexConcave quadSaddleL := by
  refine isConvexConcave_iff.mpr ⟨fun y ↦ ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩,
    fun x ↦ ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩⟩
  · simp only [quadSaddleL_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hnn : 0 ≤ a * b * (x₁ 0 - x₂ 0) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hlin : (a * x₁ 0 + b * x₂ 0) ^ 2 - (y 0) ^ 2 -
        (a * ((x₁ 0) ^ 2 - (y 0) ^ 2) + b * ((x₂ 0) ^ 2 - (y 0) ^ 2)) =
        -(a * b * (x₁ 0 - x₂ 0) ^ 2) +
          (a + b - 1) * (a * (x₁ 0) ^ 2 + b * (x₂ 0) ^ 2 + (y 0) ^ 2) := by ring
    rw [hab, sub_self, zero_mul, add_zero] at hlin
    linarith
  · simp only [quadSaddleL_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hnn : 0 ≤ a * b * (y₁ 0 - y₂ 0) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hlin : a * ((x 0) ^ 2 - (y₁ 0) ^ 2) + b * ((x 0) ^ 2 - (y₂ 0) ^ 2) -
        ((x 0) ^ 2 - (a * y₁ 0 + b * y₂ 0) ^ 2) =
        -(a * b * (y₁ 0 - y₂ 0) ^ 2) +
          (a + b - 1) * (a * (y₁ 0) ^ 2 + b * (y₂ 0) ^ 2 + (x 0) ^ 2) := by ring
    rw [hab, sub_self, zero_mul, add_zero] at hlin
    linarith

private lemma isProperMap_coordZero : IsProperMap coordZero := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ := {
    toFun := coordZero
    invFun := fun r ↦ EuclideanSpace.single 0 r
    left_inv := fun x ↦ by ext k; fin_cases k; simp [coordZero_apply]
    right_inv := fun r ↦ by simp [coordZero_apply]
    continuous_toFun := (contDiff_coordZero (n := 1)).continuous
    continuous_invFun := by
      have heq : (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) =
          fun r ↦ r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
        ext r k; fin_cases k; simp
      rw [heq]
      exact continuous_id.smul continuous_const
  }
  exact e.isProperMap

/-- Concrete non-vacuity check instantiating `th_hidden_meta_stability` on
`evalHiddenGame` with `L(x, y) = (x 0) ^ 2 - (y 0) ^ 2` at `(0, 0)`. -/
theorem nonvacuity_th_hidden_meta_stability :
    let G := evalHiddenGame quadSaddleL contDiff_quadSaddleL isConvexConcave_quadSaddleL
    ∀ ε > 0, ∃ δ > 0,
      ∀ θ₀ : MinParam (fun _ : Fin 1 ↦ 1), ∀ φ₀ : MaxParam (fun _ : Fin 1 ↦ 1),
        outputSqDist G 0 0 θ₀ φ₀ < δ →
        (∃ γ : ℝ → MinParam (fun _ : Fin 1 ↦ 1) × MaxParam (fun _ : Fin 1 ↦ 1),
          ODE.IsGlobalForwardODESol G.gdaVec Set.univ (θ₀, φ₀) γ) ∧
        ∀ γ : ℝ → MinParam (fun _ : Fin 1 ↦ 1) × MaxParam (fun _ : Fin 1 ↦ 1),
          ODE.IsGlobalForwardODESol G.gdaVec Set.univ (θ₀, φ₀) γ →
          ∀ t ≥ 0, outputSqDist G 0 0 (γ t).1 (γ t).2 < ε := by
  intro G
  have hpq : ((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1))) ∈
      vonNeumannSolutions G.L := by
    rw [mem_vonNeumannSolutions_iff]
    intro x y
    dsimp only [G, evalHiddenGame_L, quadSaddleL]
    simp only [PiLp.zero_apply, sq_nonneg, zero_pow two_ne_zero, zero_sub, sub_zero, neg_nonpos,
      and_self]
  have hreg : ∀ a : ℝ, IsRegularValue coordZero a := fun a ↦
    isRegularValue_iff.mpr ⟨⟨EuclideanSpace.single 0 a, by simp⟩, fun x _ h0 ↦ by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
      simp [gradient_coordZero] at h1⟩
  exact th_hidden_meta_stability G hpq zero_lt_one
    (fun _ _ _ ↦ hreg _) (fun _ _ _ ↦ hreg _)
    (fun _ ↦ isProperMap_coordZero) (fun _ ↦ isProperMap_coordZero)

end NonVacuity

end Papers.arxiv_2101_05248
