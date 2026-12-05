module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meyer Scetbon, Gabriel Peyré, Marco Cuturi,
   "Linear-Time Gromov Wasserstein Distances using Low Rank Couplings and Costs",
   arXiv:2106.01128, https://arxiv.org/abs/2106.01128. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01128.RelativeSmoothness
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mirror Descent Convergence, Well-Posedness, and Witnesses (Propositions 2, 3, and 5)

This module formalizes the mirror-descent convergence theory of Scetbon–Peyré–Cuturi
(`arXiv:2106.01128`):

## Main definitions

* `klProj`: unique generalized KL projection onto `𝒞(a, b, r, α)`.
* `mdStep`: single mirror-descent update `𝒢_{ε,α}(ξ, γ)` on `𝒞(a, b, r, α)` (Section 4,
  eq. `eq-barycenter-GW-inner`, and Appendix B, eq. `eq-barycenter-GW-inner-ent`).
* `mdIterate`: sequence of mirror-descent iterates `(Q_k, R_k, g_k)` starting from `ξ₀`.

## Main results

* `prop_md_general`: **Proposition 3 (`prop-MD-general`, Appendix A.2, L1012–1022)**,
  non-asymptotic `O(1/N)` stationary convergence of mirror descent under `L`-relative smoothness.
* `isMinOn_prox_iff_isMinOn_klDiv_mdKernel`: equivalence of the proximal mirror-descent step with
  KL projection onto the kernel triple `K_k = (K_k⁽¹⁾, K_k⁽²⁾, K_k⁽³⁾)`.
* `exists_unique_isMinOn_klDiv_feasibleCAlpha` and `klDiv_minimizer_mem_feasibleCAlphaPos`:
  existence, uniqueness, and strict interior positivity of every KL mirror-descent update on
  `𝒞(a, b, r, α)`.
* `one_third_l1Norm_projGrad_sq_le_mdCriterion` and `norm_projGrad_sq_le_mdCriterion`: sharp
  dominance of `Δ_{ε,α}` over the generalized projected gradient in joint `ℓ₁` and Euclidean norms
  (Section 4, L670–675).
* `prop_cvg_md_dykstra_ent`: **Proposition 5 (`prop:cvg-MD-Dykstra-ent`, Appendix B, L1171–1178)**,
  with the repaired entropic initial gap `D₀ = 𝒬_{A,B}(P₀) - ε H(ξ₀) - GW-LR⁽ʳ⁾_{ε,α}`.
* `prop_cvg_md_dykstra`: **Proposition 2 (`prop:cvg-MD-Dykstra`, Section 4, L678–684)**,
  obtained as the `ε = 0` specialization.
* `counterexample_strong_convexity_half_l1`, `counterexample_prop4_literal_H`, and
  `counterexample_prop5_literal_D0`: compiling witnesses documenting the three source notes in
  `README.md`.
* `joint_nonvacuity_witness`: concrete non-degenerate metric-space instance jointly satisfying
  all hypotheses of Propositions 1, 2, 4, and 5.
-/

public section

open scoped Matrix BigOperators RealInnerProductSpace Topology
open Cslib.MachineLearning.OnlineLearning.OCO

namespace Papers.arxiv_2106_01128

universe u

/-! ### General mirror descent under relative smoothness (Proposition 3, Appendix A.2) -/

section GeneralMirrorDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First-order optimality condition for a proximal Bregman minimizer on a convex set `X`:
if `x' ∈ X` minimizes `z ↦ ⟪g, z⟫ + γ⁻¹ * D_H(z, x)` on convex `X` with `γ > 0` and
`HasGradientAt H (gradH x') x'`, then `0 ≤ ⟪γ • g + (gradH x' - gradH x), u - x'⟫` for all
`u ∈ X`. -/
theorem firstOrderOpt_of_isMinOn_bregman [CompleteSpace E] {X : Set E} (hX : Convex ℝ X)
    {H : E → ℝ} {gradH : E → E} {g x x' : E} {γ : ℝ}
    (hγ : 0 < γ) (hx' : x' ∈ X) (hgrad : HasGradientAt H (gradH x') x')
    (hmin : IsMinOn (fun z ↦ ⟪g, z⟫ + γ⁻¹ * bregmanDiv H gradH z x) X x') :
    ∀ u ∈ X, 0 ≤ ⟪γ • g + (gradH x' - gradH x), u - x'⟫ := by
  intro u hu
  let φ : ℝ → ℝ := fun t ↦
    ⟪g, x' + t • (u - x')⟫ + γ⁻¹ * bregmanDiv H gradH (x' + t • (u - x')) x
  have hpath : HasDerivAt (fun t : ℝ ↦ x' + t • (u - x')) (u - x') 0 := by
    have h1 := (hasDerivAt_id' (0 : ℝ)).smul_const (u - x')
    simpa only [one_smul] using h1.const_add x'
  have hH_d : HasDerivAt (fun t : ℝ ↦ H (x' + t • (u - x'))) ⟪gradH x', u - x'⟫ 0 := by
    have hgrad' : HasFDerivAt H (InnerProductSpace.toDual ℝ E (gradH x'))
        ((fun t : ℝ ↦ x' + t • (u - x')) (0 : ℝ)) := by
      simpa only [zero_smul, add_zero] using hasGradientAt_iff_hasFDerivAt.mp hgrad
    have hfd := hgrad'.comp_hasDerivAt (0 : ℝ) hpath
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hfd
  have hφ_d : HasDerivAt φ (⟪g, u - x'⟫ + γ⁻¹ * (⟪gradH x', u - x'⟫ - ⟪gradH x, u - x'⟫)) 0 := by
    have hφ_eq : φ = fun t ↦
        (⟪g, x'⟫ + t * ⟪g, u - x'⟫) +
          γ⁻¹ * (H (x' + t • (u - x')) - H x - ⟪gradH x, x' - x⟫ - t * ⟪gradH x, u - x'⟫) := by
      funext t
      dsimp only [φ, bregmanDiv]
      rw [inner_add_right, real_inner_smul_right,
        show x' + t • (u - x') - x = (x' - x) + t • (u - x') by abel,
        inner_add_right, real_inner_smul_right]
      ring
    rw [hφ_eq]
    have hlin1 : HasDerivAt (fun t : ℝ ↦ ⟪g, x'⟫ + t * ⟪g, u - x'⟫) ⟪g, u - x'⟫ 0 := by
      simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const ⟪g, u - x'⟫).const_add ⟪g, x'⟫
    have hlin2 : HasDerivAt (fun t : ℝ ↦ t * ⟪gradH x, u - x'⟫) ⟪gradH x, u - x'⟫ 0 := by
      simpa only [one_mul] using (hasDerivAt_id' (0 : ℝ)).mul_const ⟪gradH x, u - x'⟫
    have hinner := (((hH_d.sub_const (H x)).sub_const ⟪gradH x, x' - x⟫).sub hlin2).const_mul γ⁻¹
    exact hlin1.add hinner
  have hslope_nonneg : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 ≤ c⁻¹ • (φ (0 + c) - φ 0) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [zero_add]
    have hmem : x' + t • (u - x') ∈ X := by
      have heq : x' + t • (u - x') = (1 - t) • x' + t • u := by
        rw [smul_sub, sub_smul, one_smul]; abel
      rw [heq]
      exact hX hx' hu (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    have hge : φ 0 ≤ φ t := by
      have h0 : ⟪g, x'⟫ + γ⁻¹ * bregmanDiv H gradH x' x ≤
          ⟪g, x' + t • (u - x')⟫ + γ⁻¹ * bregmanDiv H gradH (x' + t • (u - x')) x := hmin hmem
      simpa only [φ, zero_smul, add_zero] using h0
    rw [smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr hge)
  have hd_nonneg : 0 ≤ ⟪g, u - x'⟫ + γ⁻¹ * (⟪gradH x', u - x'⟫ - ⟪gradH x, u - x'⟫) :=
    ge_of_tendsto hφ_d.tendsto_slope_zero_right hslope_nonneg
  have hmul := mul_nonneg hγ.le hd_nonneg
  rw [inner_add_left, real_inner_smul_left, inner_sub_left]
  have heq : γ * (⟪g, u - x'⟫ + γ⁻¹ * (⟪gradH x', u - x'⟫ - ⟪gradH x, u - x'⟫)) =
      γ * ⟪g, u - x'⟫ + (⟪gradH x', u - x'⟫ - ⟪gradH x, u - x'⟫) := by
    field_simp [hγ.ne']
  linarith

/-- Single-step mirror-descent decrease under `L`-relative smoothness with constant stepsize
`γ = 1 / (2 L)` (Appendix A.2, proof of Proposition `prop-MD-general`). -/
theorem md_step_descent_of_firstOrderOpt {X : Set E} {H : E → ℝ} {gradH : E → E}
    {f : E → ℝ} {gradf : E → E} {L : ℝ}
    (hL : 0 < L) (hsmooth : IsRelativelySmooth X H gradH f gradf L)
    {x x' : E} (hx : x ∈ X) (hx' : x' ∈ X)
    (hD_nonneg : 0 ≤ bregmanDiv H gradH x x')
    (hopt : 0 ≤ ⟪(2 * L)⁻¹ • gradf x + (gradH x' - gradH x), x - x'⟫) :
    f x' ≤ f x - (1 / (4 * L)) * mdCriterion H gradH (2 * L)⁻¹ x x' := by
  have h3 := bregmanDiv_three_point H gradH x x' x
  rw [bregmanDiv_self, sub_zero] at h3
  have hinner_gradH : ⟪gradH x' - gradH x, x - x'⟫ =
      -(bregmanDiv H gradH x x' + bregmanDiv H gradH x' x) := by
    rw [show gradH x' - gradH x = -(gradH x - gradH x') by abel, inner_neg_left, h3]
  have hopt' : 0 ≤ (2 * L)⁻¹ * ⟪gradf x, x - x'⟫ -
      (bregmanDiv H gradH x x' + bregmanDiv H gradH x' x) := by
    rw [inner_add_left, real_inner_smul_left, hinner_gradH] at hopt
    linarith
  have hgradf_le : ⟪gradf x, x' - x⟫ ≤
      -(2 * L) * (bregmanDiv H gradH x x' + bregmanDiv H gradH x' x) := by
    have hmul : 0 ≤ (2 * L) * ((2 * L)⁻¹ * ⟪gradf x, x - x'⟫ -
        (bregmanDiv H gradH x x' + bregmanDiv H gradH x' x)) :=
      mul_nonneg (by positivity) hopt'
    have h2L : (2 * L) * ((2 * L)⁻¹ * ⟪gradf x, x - x'⟫) = ⟪gradf x, x - x'⟫ := by
      field_simp [hL.ne']
    have hflip : ⟪gradf x, x' - x⟫ = -⟪gradf x, x - x'⟫ := by
      rw [show x' - x = -(x - x') by abel, inner_neg_right]
    linarith
  have hrel := isRelativelySmooth_iff.mp hsmooth x hx x' hx'
  have hcrit : (1 / (4 * L)) * mdCriterion H gradH (2 * L)⁻¹ x x' =
      L * (bregmanDiv H gradH x x' + bregmanDiv H gradH x' x) := by
    rw [mdCriterion_eq, inv_inv]
    field_simp [hL.ne']
    ring
  rw [hcrit]
  nlinarith [hrel, hgradf_le, hD_nonneg]

/-- Telescoping convergence over `0 ≤ k ≤ N - 1` from first-order mirror-descent optimality. -/
theorem prop_md_general_range_of_firstOrderOpt {X : Set E} {H : E → ℝ} {gradH : E → E}
    {f : E → ℝ} {gradf : E → E} {L fStar : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hL : 0 < L) (hsmooth : IsRelativelySmooth X H gradH f gradf L)
    {x : ℕ → E} (hx : ∀ k ≤ N, x k ∈ X)
    (hD_nonneg : ∀ k < N, 0 ≤ bregmanDiv H gradH (x k) (x (k + 1)))
    (hopt : ∀ k < N, 0 ≤ ⟪(2 * L)⁻¹ • gradf (x k) + (gradH (x (k + 1)) - gradH (x k)),
      x k - x (k + 1)⟫)
    (hfStar : ∀ z ∈ X, fStar ≤ f z) :
    Finset.inf' (Finset.range N) (Finset.nonempty_range_iff.mpr (by omega))
      (fun k ↦ mdCriterion H gradH (2 * L)⁻¹ (x k) (x (k + 1))) ≤
        4 * L * (f (x 0) - fStar) / (N : ℝ) := by
  have hsum_le :
      ∑ k ∈ Finset.range N,
        (1 / (4 * L)) * mdCriterion H gradH (2 * L)⁻¹ (x k) (x (k + 1)) ≤
          f (x 0) - f (x N) := by
    have hterm : ∀ k ∈ Finset.range N,
        (1 / (4 * L)) * mdCriterion H gradH (2 * L)⁻¹ (x k) (x (k + 1)) ≤
          f (x k) - f (x (k + 1)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hd := md_step_descent_of_firstOrderOpt hL hsmooth
        (hx k hk.le) (hx (k + 1) hk) (hD_nonneg k hk) (hopt k hk)
      linarith
    calc
      ∑ k ∈ Finset.range N,
          (1 / (4 * L)) * mdCriterion H gradH (2 * L)⁻¹ (x k) (x (k + 1))
          ≤ ∑ k ∈ Finset.range N, (f (x k) - f (x (k + 1))) := Finset.sum_le_sum hterm
      _ = f (x 0) - f (x N) := by
        have ht := Finset.sum_range_sub' (fun k ↦ f (x k)) N
        linarith
  have hsum_crit :
      ∑ k ∈ Finset.range N, mdCriterion H gradH (2 * L)⁻¹ (x k) (x (k + 1)) ≤
        4 * L * (f (x 0) - fStar) := by
    rw [← Finset.mul_sum] at hsum_le
    have hgap : f (x 0) - f (x N) ≤ f (x 0) - fStar :=
      sub_le_sub_left (hfStar (x N) (hx N le_rfl)) _
    have h1 : (1 / (4 * L)) *
        ∑ k ∈ Finset.range N, mdCriterion H gradH (2 * L)⁻¹ (x k) (x (k + 1)) ≤
        f (x 0) - fStar := hsum_le.trans hgap
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * L by positivity)
    have hcancel : (4 * L) * ((1 / (4 * L)) *
        ∑ k ∈ Finset.range N, mdCriterion H gradH (2 * L)⁻¹ (x k) (x (k + 1))) =
        ∑ k ∈ Finset.range N, mdCriterion H gradH (2 * L)⁻¹ (x k) (x (k + 1)) := by
      field_simp [hL.ne']
    linarith
  set m := Finset.inf' (Finset.range N) (Finset.nonempty_range_iff.mpr (by omega))
    (fun k ↦ mdCriterion H gradH (2 * L)⁻¹ (x k) (x (k + 1)))
  have hmin_le : (N : ℝ) * m ≤
      ∑ k ∈ Finset.range N, mdCriterion H gradH (2 * L)⁻¹ (x k) (x (k + 1)) := by
    calc
      (N : ℝ) * m = ∑ _k ∈ Finset.range N, m := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range N, mdCriterion H gradH (2 * L)⁻¹ (x k) (x (k + 1)) :=
        Finset.sum_le_sum fun k hk ↦ Finset.inf'_le _ hk
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ hNpos]
  nlinarith [hmin_le, hsum_crit]

/-- Telescoping convergence over `1 ≤ k ≤ N` from first-order mirror-descent optimality
(used for Propositions 2 and 5, exploiting monotonic descent `f(x₁) ≤ f(x₀)`). -/
theorem prop_md_general_Icc_of_firstOrderOpt {X : Set E} {H : E → ℝ} {gradH : E → E}
    {f : E → ℝ} {gradf : E → E} {L fStar : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hL : 0 < L) (hsmooth : IsRelativelySmooth X H gradH f gradf L)
    (hD_nonneg : ∀ u ∈ X, ∀ v ∈ X, 0 ≤ bregmanDiv H gradH u v)
    {x : ℕ → E} (hx : ∀ k ≤ N + 1, x k ∈ X)
    (hopt : ∀ k ≤ N, 0 ≤ ⟪(2 * L)⁻¹ • gradf (x k) + (gradH (x (k + 1)) - gradH (x k)),
      x k - x (k + 1)⟫)
    (hfStar : ∀ z ∈ X, fStar ≤ f z) :
    Finset.inf' (Finset.Icc 1 N) (Finset.nonempty_Icc.mpr hN)
      (fun k ↦ mdCriterion H gradH (2 * L)⁻¹ (x k) (x (k + 1))) ≤
        4 * L * (f (x 0) - fStar) / (N : ℝ) := by
  let y : ℕ → E := fun k ↦ x (k + 1)
  have hy : ∀ k ≤ N, y k ∈ X := fun k hk ↦ hx (k + 1) (by omega)
  have hDy : ∀ k < N, 0 ≤ bregmanDiv H gradH (y k) (y (k + 1)) :=
    fun k hk ↦ hD_nonneg (y k) (hy k hk.le) (y (k + 1)) (hy (k + 1) hk)
  have hopty : ∀ k < N, 0 ≤ ⟪(2 * L)⁻¹ • gradf (y k) + (gradH (y (k + 1)) - gradH (y k)),
      y k - y (k + 1)⟫ := fun k hk ↦ hopt (k + 1) (by omega)
  have hrange := prop_md_general_range_of_firstOrderOpt hN hL hsmooth hy hDy hopty hfStar
  have hstep0 : f (x 1) ≤ f (x 0) := by
    have hd := md_step_descent_of_firstOrderOpt hL hsmooth
      (hx 0 (by omega)) (hx 1 (by omega))
      (hD_nonneg (x 0) (hx 0 (by omega)) (x 1) (hx 1 (by omega))) (hopt 0 (by omega))
    have hcrit0 : 0 ≤ mdCriterion H gradH (2 * L)⁻¹ (x 0) (x 1) := by
      rw [mdCriterion_eq]
      exact mul_nonneg (sq_nonneg _)
        (add_nonneg (hD_nonneg (x 0) (hx 0 (by omega)) (x 1) (hx 1 (by omega)))
          (hD_nonneg (x 1) (hx 1 (by omega)) (x 0) (hx 0 (by omega))))
    have hpos : 0 ≤ (1 / (4 * L)) * mdCriterion H gradH (2 * L)⁻¹ (x 0) (x 1) :=
      mul_nonneg (by positivity) hcrit0
    linarith
  have hinf_eq :
      Finset.inf' (Finset.Icc 1 N) (Finset.nonempty_Icc.mpr hN)
        (fun k ↦ mdCriterion H gradH (2 * L)⁻¹ (x k) (x (k + 1))) =
      Finset.inf' (Finset.range N) (Finset.nonempty_range_iff.mpr (by omega))
        (fun k ↦ mdCriterion H gradH (2 * L)⁻¹ (y k) (y (k + 1))) := by
    apply le_antisymm
    · refine Finset.le_inf' _ _ fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      exact Finset.inf'_le (fun j ↦ mdCriterion H gradH (2 * L)⁻¹ (x j) (x (j + 1)))
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    · refine Finset.le_inf' _ _ fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hmem : j - 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      have hle := Finset.inf'_le (fun k ↦ mdCriterion H gradH (2 * L)⁻¹ (y k) (y (k + 1))) hmem
      have hj_eq : j - 1 + 1 = j := by omega
      simpa only [y, hj_eq] using hle
  rw [hinf_eq]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hrhs : 4 * L * (f (y 0) - fStar) / (N : ℝ) ≤ 4 * L * (f (x 0) - fStar) / (N : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hNpos.le
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hstep0 fStar) (by positivity)
  exact hrange.trans hrhs

/-- **Proposition 3 (`prop-MD-general`, Appendix A.2, L1012–1022)**:
for any `N ≥ 1`, convex `X`, `L > 0`, `f` that is `L`-smooth relatively to a convex mirror map `H`
(`0 ≤ D_H` on `X`), and mirror-descent iterates
`x_{k+1} ∈ argmin_{z ∈ X} { ⟪∇ f(x_k), z⟫ + γ⁻¹ D_H(z, x_k) }` with constant stepsize
`γ = 1 / (2 L)`, one has `min_{0 ≤ k ≤ N - 1} Δ_k ≤ 4 L (f(x₀) - fStar) / N`. -/
theorem prop_md_general [CompleteSpace E] {X : Set E} (hX : Convex ℝ X)
    {H : E → ℝ} {gradH : E → E} {f : E → ℝ} {gradf : E → E} {L fStar : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hL : 0 < L)
    (hsmooth : IsRelativelySmooth X H gradH f gradf L)
    (hD_nonneg : ∀ u ∈ X, ∀ v ∈ X, 0 ≤ bregmanDiv H gradH u v)
    {x : ℕ → E} (hx : ∀ k ≤ N, x k ∈ X)
    (hgradH : ∀ k < N, HasGradientAt H (gradH (x (k + 1))) (x (k + 1)))
    (hstep : ∀ k < N, IsMinOn
      (fun z ↦ ⟪gradf (x k), z⟫ + ((2 * L)⁻¹)⁻¹ * bregmanDiv H gradH z (x k)) X (x (k + 1)))
    (hfStar : ∀ z ∈ X, fStar ≤ f z) :
    Finset.inf' (Finset.range N) (Finset.nonempty_range_iff.mpr (by omega))
      (fun k ↦ mdCriterion H gradH (2 * L)⁻¹ (x k) (x (k + 1))) ≤
        4 * L * (f (x 0) - fStar) / (N : ℝ) := by
  have hγ : 0 < (2 * L)⁻¹ := by positivity
  refine prop_md_general_range_of_firstOrderOpt hN hL hsmooth hx
    (fun k hk ↦ hD_nonneg (x k) (hx k hk.le) (x (k + 1)) (hx (k + 1) hk)) ?_ hfStar
  intro k hk
  exact firstOrderOpt_of_isMinOn_bregman hX hγ (hx (k + 1) hk) (hgradH k hk) (hstep k hk)
    (x k) (hx k hk.le)

end GeneralMirrorDescent

/-! ### KL mirror-descent subproblem: kernel equivalence, existence, uniqueness, positivity -/

section KLMirrorStep

variable {n m r : Type u} [Fintype n] [Fintype m] [Fintype r]

/-- Exact log-gradient identity for the mirror-descent kernel triple `K_k`:
`∇ H_neg(K_k) = ∇ H_neg(ξ) - γ ∇ F_ε(ξ)` (Section 4 & Appendix B). -/
theorem gradNegEntropy_mdKernel [DecidableEq r] (A : Matrix n n ℝ) (B : Matrix m m ℝ)
    (ε γ : ℝ) (ξ : LowRankFactor n m r) :
    gradNegEntropy (mdKernel A B ε γ ξ) = gradNegEntropy ξ - γ • gradGwObjF A B ε ξ := by
  ext i k
  · simp only [gradNegEntropy_Q, mdKernel_Q, Real.log_exp, LowRankFactor.sub_Q,
      LowRankFactor.smul_Q, Matrix.sub_apply, Matrix.smul_apply, gradGwObjF_Q, Matrix.add_apply,
      Matrix.map_apply, smul_eq_mul]
    ring
  · simp only [gradNegEntropy_R, mdKernel_R, Real.log_exp, LowRankFactor.sub_R,
      LowRankFactor.smul_R, Matrix.sub_apply, Matrix.smul_apply, gradGwObjF_R, Matrix.add_apply,
      Matrix.map_apply, smul_eq_mul]
    ring
  · simp only [gradNegEntropy_g, mdKernel_g, Real.log_exp, LowRankFactor.sub_g,
      LowRankFactor.smul_g, Pi.sub_apply, Pi.smul_apply, gradGwObjF_g, smul_eq_mul]
    ring

/-- Every entry of the mirror-descent kernel `mdKernel A B ε γ ξ` is strictly positive. -/
theorem mdKernel_pos [DecidableEq r] (A : Matrix n n ℝ) (B : Matrix m m ℝ)
    (ε γ : ℝ) (ξ : LowRankFactor n m r) :
    (∀ i k, 0 < (mdKernel A B ε γ ξ).Q i k) ∧
      (∀ j k, 0 < (mdKernel A B ε γ ξ).R j k) ∧
      (∀ k, 0 < (mdKernel A B ε γ ξ).g k) := by
  refine ⟨fun i k ↦ ?_, fun j k ↦ ?_, fun k ↦ ?_⟩
  · rw [mdKernel_Q]; exact Real.exp_pos _
  · rw [mdKernel_R]; exact Real.exp_pos _
  · rw [mdKernel_g]; exact Real.exp_pos _

/-- Algebraic identity relating the proximal MD objective to KL divergence against `mdKernel`:
`⟪∇ F_ε(ξ), ζ⟫ + γ⁻¹ KL(ζ, ξ)` and `γ⁻¹ KL(ζ, K_k)` differ by a constant independent of `ζ`
(Section 4, eq. `eq-barycenter-GW-inner`, and Appendix B, eq. `eq-barycenter-GW-inner-ent`). -/
theorem proxObj_sub_eq_inv_mul_klDiv_mdKernel_sub [DecidableEq r]
    (A : Matrix n n ℝ) (B : Matrix m m ℝ) (ε : ℝ) {γ : ℝ} (hγ : γ ≠ 0)
    (ξ ζ₁ ζ₂ : LowRankFactor n m r) :
    (⟪gradGwObjF A B ε ξ, ζ₁⟫ + γ⁻¹ * klDiv ζ₁ ξ) -
      (⟪gradGwObjF A B ε ξ, ζ₂⟫ + γ⁻¹ * klDiv ζ₂ ξ) =
    γ⁻¹ * (klDiv ζ₁ (mdKernel A B ε γ ξ) - klDiv ζ₂ (mdKernel A B ε γ ξ)) := by
  set K := mdKernel A B ε γ ξ
  have hK : gradNegEntropy K = gradNegEntropy ξ - γ • gradGwObjF A B ε ξ :=
    gradNegEntropy_mdKernel A B ε γ ξ
  have hdiff : ∀ z : LowRankFactor n m r,
      klDiv z K = negEntropy z - negEntropy K - ⟪gradNegEntropy ξ, z - K⟫ +
        γ * ⟪gradGwObjF A B ε ξ, z - K⟫ := by
    intro z
    rw [klDiv_eq_bregmanDiv, bregmanDiv, hK, inner_sub_left, real_inner_smul_left]
    ring
  rw [hdiff ζ₁, hdiff ζ₂, klDiv_eq_bregmanDiv, klDiv_eq_bregmanDiv, bregmanDiv, bregmanDiv]
  have hlin1 : ⟪gradNegEntropy ξ, ζ₁ - K⟫ - ⟪gradNegEntropy ξ, ζ₂ - K⟫ =
      ⟪gradNegEntropy ξ, ζ₁ - ξ⟫ - ⟪gradNegEntropy ξ, ζ₂ - ξ⟫ := by
    rw [← inner_sub_right, ← inner_sub_right,
      show (ζ₁ - K) - (ζ₂ - K) = ζ₁ - ζ₂ by abel,
      show (ζ₁ - ξ) - (ζ₂ - ξ) = ζ₁ - ζ₂ by abel]
  have hlin2 : ⟪gradGwObjF A B ε ξ, ζ₁ - K⟫ - ⟪gradGwObjF A B ε ξ, ζ₂ - K⟫ =
      ⟪gradGwObjF A B ε ξ, ζ₁⟫ - ⟪gradGwObjF A B ε ξ, ζ₂⟫ := by
    rw [← inner_sub_right, show (ζ₁ - K) - (ζ₂ - K) = ζ₁ - ζ₂ by abel, inner_sub_right]
  have hRHS :
      (negEntropy ζ₁ - negEntropy K - ⟪gradNegEntropy ξ, ζ₁ - K⟫ +
          γ * ⟪gradGwObjF A B ε ξ, ζ₁ - K⟫) -
        (negEntropy ζ₂ - negEntropy K - ⟪gradNegEntropy ξ, ζ₂ - K⟫ +
          γ * ⟪gradGwObjF A B ε ξ, ζ₂ - K⟫) =
      (negEntropy ζ₁ - negEntropy ζ₂) -
        (⟪gradNegEntropy ξ, ζ₁ - ξ⟫ - ⟪gradNegEntropy ξ, ζ₂ - ξ⟫) +
        γ * (⟪gradGwObjF A B ε ξ, ζ₁⟫ - ⟪gradGwObjF A B ε ξ, ζ₂⟫) := by
    have hγmul :
        γ * ⟪gradGwObjF A B ε ξ, ζ₁ - K⟫ - γ * ⟪gradGwObjF A B ε ξ, ζ₂ - K⟫ =
          γ * (⟪gradGwObjF A B ε ξ, ζ₁⟫ - ⟪gradGwObjF A B ε ξ, ζ₂⟫) := by
      rw [← mul_sub, hlin2]
    linarith [hlin1, hγmul]
  rw [hRHS]
  field_simp [hγ]
  ring

/-- Equivalence between proximal mirror-descent minimization and KL projection onto `mdKernel`
for any `γ > 0` (Section 4, eq. `eq-barycenter-GW-inner`, and Appendix B,
eq. `eq-barycenter-GW-inner-ent`). -/
theorem isMinOn_prox_iff_isMinOn_klDiv_mdKernel [DecidableEq r]
    (A : Matrix n n ℝ) (B : Matrix m m ℝ) (ε : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (S : Set (LowRankFactor n m r)) (ξ ξ' : LowRankFactor n m r) :
    IsMinOn (fun ζ ↦ ⟪gradGwObjF A B ε ξ, ζ⟫ + γ⁻¹ * klDiv ζ ξ) S ξ' ↔
      IsMinOn (fun ζ ↦ klDiv ζ (mdKernel A B ε γ ξ)) S ξ' := by
  constructor <;> intro h ζ hζ
  · change klDiv ξ' (mdKernel A B ε γ ξ) ≤ klDiv ζ (mdKernel A B ε γ ξ)
    have hle : ⟪gradGwObjF A B ε ξ, ξ'⟫ + γ⁻¹ * klDiv ξ' ξ ≤
        ⟪gradGwObjF A B ε ξ, ζ⟫ + γ⁻¹ * klDiv ζ ξ := h hζ
    have hsub : 0 ≤ (⟪gradGwObjF A B ε ξ, ζ⟫ + γ⁻¹ * klDiv ζ ξ) -
        (⟪gradGwObjF A B ε ξ, ξ'⟫ + γ⁻¹ * klDiv ξ' ξ) := sub_nonneg.mpr hle
    rw [proxObj_sub_eq_inv_mul_klDiv_mdKernel_sub A B ε hγ.ne' ξ ζ ξ'] at hsub
    have hmul := mul_nonneg hγ.le hsub
    have hcancel : γ * (γ⁻¹ * (klDiv ζ (mdKernel A B ε γ ξ) - klDiv ξ' (mdKernel A B ε γ ξ))) =
        klDiv ζ (mdKernel A B ε γ ξ) - klDiv ξ' (mdKernel A B ε γ ξ) := by
      field_simp [hγ.ne']
    linarith
  · change ⟪gradGwObjF A B ε ξ, ξ'⟫ + γ⁻¹ * klDiv ξ' ξ ≤
        ⟪gradGwObjF A B ε ξ, ζ⟫ + γ⁻¹ * klDiv ζ ξ
    have hle : klDiv ξ' (mdKernel A B ε γ ξ) ≤ klDiv ζ (mdKernel A B ε γ ξ) := h hζ
    have hsub : 0 ≤ γ⁻¹ * (klDiv ζ (mdKernel A B ε γ ξ) - klDiv ξ' (mdKernel A B ε γ ξ)) :=
      mul_nonneg (inv_nonneg.mpr hγ.le) (sub_nonneg.mpr hle)
    rw [← proxObj_sub_eq_inv_mul_klDiv_mdKernel_sub A B ε hγ.ne' ξ ζ ξ'] at hsub
    linarith

/-- Any `ξ ∈ 𝒞₊(a, b, r, α)` with `r` nonempty automatically forces `a ∈ PosSimplex n` and
`b ∈ PosSimplex m`. -/
theorem posSimplex_of_mem_feasibleCAlphaPos [Nonempty r] {a : n → ℝ} {b : m → ℝ} {α : ℝ}
    (ha : a ∈ Simplex n) (hb : b ∈ Simplex m)
    {ξ : LowRankFactor n m r} (hξ : ξ ∈ feasibleCAlphaPos a b α) :
    a ∈ PosSimplex n ∧ b ∈ PosSimplex m := by
  have hξp := mem_feasibleCAlphaPos_iff.mp hξ
  have hξC := mem_feasibleC_iff.mp (feasibleCAlpha_subset_feasibleC a b α hξp.1)
  rw [mem_simplex_iff] at ha hb
  rw [mem_posSimplex_iff, mem_posSimplex_iff]
  refine ⟨⟨fun i ↦ ?_, ha.2⟩, ⟨fun j ↦ ?_, hb.2⟩⟩
  · rw [← hξC.2.2.2.1 i]
    exact Finset.sum_pos (fun k _ ↦ hξp.2.1 i k) Finset.univ_nonempty
  · rw [← hξC.2.2.2.2.1 j]
    exact Finset.sum_pos (fun k _ ↦ hξp.2.2 j k) Finset.univ_nonempty

/-- For `a ∈ PosSimplex n`, `b ∈ PosSimplex m`, `α ≤ 1 / |r|`, the uniform factor lies in
`𝒞₊(a, b, r, α)`. -/
theorem uniformFactor_mem_feasibleCAlphaPos [Nonempty r] {a : n → ℝ} {b : m → ℝ} {α : ℝ}
    (ha : a ∈ PosSimplex n) (hb : b ∈ PosSimplex m) (hα_le : α ≤ 1 / (Fintype.card r : ℝ)) :
    uniformFactor (r := r) a b ∈ feasibleCAlphaPos a b α := by
  rw [mem_feasibleCAlphaPos_iff]
  refine ⟨uniformFactor_mem_feasibleCAlpha (posSimplex_subset_simplex ha)
    (posSimplex_subset_simplex hb) hα_le, fun i k ↦ ?_, fun j k ↦ ?_⟩
  · rw [uniformFactor_Q]
    exact div_pos ((mem_posSimplex_iff.mp ha).1 i) (Nat.cast_pos.mpr Fintype.card_pos)
  · rw [uniformFactor_R]
    exact div_pos ((mem_posSimplex_iff.mp hb).1 j) (Nat.cast_pos.mpr Fintype.card_pos)

/-- Convexity inequality for the scalar KL summand `w ↦ w * (log w - log z - 1) + z` on `[0, ∞)`. -/
private theorem scalarKL_convex_le {x y z t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) * x + t * y) * (Real.log ((1 - t) * x + t * y) - Real.log z - 1) + z -
      (x * (Real.log x - Real.log z - 1) + z) ≤
    t * ((y * (Real.log y - Real.log z - 1) + z) - (x * (Real.log x - Real.log z - 1) + z)) := by
  have hmul := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy)
    (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul] at hmul
  nlinarith

/-- Exact formula for the scalar KL difference at a boundary point `x = 0` along
`(1 - t) * 0 + t * y`. -/
private theorem scalarKL_zero_step {y z t : ℝ} (hy : 0 < y) (ht : 0 < t) :
    ((1 - t) * 0 + t * y) * (Real.log ((1 - t) * 0 + t * y) - Real.log z - 1) + z -
      (0 * (Real.log 0 - Real.log z - 1) + z) =
    t * (y * Real.log t + y * (Real.log y - Real.log z - 1)) := by
  simp only [mul_zero, zero_add, zero_mul, add_sub_cancel_right]
  rw [Real.log_mul ht.ne' hy.ne']
  ring

/-- **Strict interior positivity of KL minimizers**: for `a ∈ PosSimplex n`, `b ∈ PosSimplex m`,
`α ≤ 1 / |r|`, and any strictly positive kernel `K`, every minimizer `ξ'` of `KL(·, K)` on
`𝒞(a, b, r, α)` has strictly positive `Q'` and `R'` (`ξ' ∈ 𝒞₊(a, b, r, α)`). -/
theorem klDiv_minimizer_mem_feasibleCAlphaPos [Nonempty r] {a : n → ℝ} {b : m → ℝ} {α : ℝ}
    (ha : a ∈ PosSimplex n) (hb : b ∈ PosSimplex m) (hα_le : α ≤ 1 / (Fintype.card r : ℝ))
    {K ξ' : LowRankFactor n m r}
    (hξ' : ξ' ∈ feasibleCAlpha a b α)
    (hmin : IsMinOn (fun ζ ↦ klDiv ζ K) (feasibleCAlpha a b α) ξ') :
    ξ' ∈ feasibleCAlphaPos a b α := by
  classical
  have hξ'C := mem_feasibleC_iff.mp (feasibleCAlpha_subset_feasibleC a b α hξ')
  let u : LowRankFactor n m r := uniformFactor a b
  have hu_pos : u ∈ feasibleCAlphaPos a b α := uniformFactor_mem_feasibleCAlphaPos ha hb hα_le
  have hu_mem : u ∈ feasibleCAlpha a b α := feasibleCAlphaPos_subset_feasibleCAlpha a b α hu_pos
  have hu_p := mem_feasibleCAlphaPos_iff.mp hu_pos
  have hu_g := (mem_feasibleC_iff.mp (feasibleCAlpha_subset_feasibleC a b α hu_mem)).2.2.1
  let sKL : ℝ → ℝ → ℝ := fun w z ↦ w * (Real.log w - Real.log z - 1) + z
  let idxX : (n × r) ⊕ (m × r) ⊕ r → ℝ := fun idx ↦ match idx with
    | Sum.inl (i, k) => ξ'.Q i k
    | Sum.inr (Sum.inl (j, k)) => ξ'.R j k
    | Sum.inr (Sum.inr k) => ξ'.g k
  let idxU : (n × r) ⊕ (m × r) ⊕ r → ℝ := fun idx ↦ match idx with
    | Sum.inl (i, k) => u.Q i k
    | Sum.inr (Sum.inl (j, k)) => u.R j k
    | Sum.inr (Sum.inr k) => u.g k
  let idxK : (n × r) ⊕ (m × r) ⊕ r → ℝ := fun idx ↦ match idx with
    | Sum.inl (i, k) => K.Q i k
    | Sum.inr (Sum.inl (j, k)) => K.R j k
    | Sum.inr (Sum.inr k) => K.g k
  have hX0 : ∀ idx, 0 ≤ idxX idx := by
    rintro (⟨i, k⟩ | ⟨j, k⟩ | k)
    · exact hξ'C.1 i k
    · exact hξ'C.2.1 j k
    · exact (hξ'C.2.2.1 k).le
  have hUpos : ∀ idx, 0 < idxU idx := by
    rintro (⟨i, k⟩ | ⟨j, k⟩ | k)
    · exact hu_p.2.1 i k
    · exact hu_p.2.2 j k
    · exact hu_g k
  have hno_zero : ∀ idx₀, idxX idx₀ ≠ 0 := by
    intro idx₀ hzero
    set C : ℝ :=
      idxU idx₀ * (Real.log (idxU idx₀) - Real.log (idxK idx₀) - 1) +
        ∑ idx ∈ Finset.univ.erase idx₀, (sKL (idxU idx) (idxK idx) - sKL (idxX idx) (idxK idx))
    let t : ℝ := min (1 / 2) (Real.exp (-(|C| + 1) / idxU idx₀))
    have ht0 : 0 < t := lt_min (by norm_num) (Real.exp_pos _)
    have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let ζ : LowRankFactor n m r := (1 - t) • ξ' + t • u
    have hζ_mem : ζ ∈ feasibleCAlpha a b α :=
      feasibleCAlpha_convex a b α hξ' hu_mem (sub_nonneg.mpr ht1) ht0.le (by ring)
    have hdiff_nonneg : 0 ≤ klDiv ζ K - klDiv ξ' K := sub_nonneg.mpr (hmin hζ_mem)
    have hdiff_sum :
        klDiv ζ K - klDiv ξ' K =
          ∑ idx, (sKL ((1 - t) * idxX idx + t * idxU idx) (idxK idx) -
            sKL (idxX idx) (idxK idx)) := by
      rw [klDiv_eq_sum, klDiv_eq_sum]
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_sub_distrib,
        LowRankFactor.add_Q, LowRankFactor.add_R, LowRankFactor.add_g,
        LowRankFactor.smul_Q, LowRankFactor.smul_R, LowRankFactor.smul_g,
        Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        ζ, sKL, idxX, idxU, idxK]
      ring
    rw [hdiff_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ idx₀)] at hdiff_nonneg
    have hhead :
        sKL ((1 - t) * idxX idx₀ + t * idxU idx₀) (idxK idx₀) - sKL (idxX idx₀) (idxK idx₀) =
          t * (idxU idx₀ * Real.log t +
            idxU idx₀ * (Real.log (idxU idx₀) - Real.log (idxK idx₀) - 1)) := by
      rw [hzero]
      exact scalarKL_zero_step (hUpos idx₀) ht0
    have htail :
        ∑ idx ∈ Finset.univ.erase idx₀,
          (sKL ((1 - t) * idxX idx + t * idxU idx) (idxK idx) - sKL (idxX idx) (idxK idx)) ≤
        t * ∑ idx ∈ Finset.univ.erase idx₀,
          (sKL (idxU idx) (idxK idx) - sKL (idxX idx) (idxK idx)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun idx _ ↦
        scalarKL_convex_le (hX0 idx) (hUpos idx).le ht0.le ht1
    have hbound : 0 ≤ t * (idxU idx₀ * Real.log t + C) := by
      have : t * (idxU idx₀ * Real.log t + C) =
          t * (idxU idx₀ * Real.log t +
            idxU idx₀ * (Real.log (idxU idx₀) - Real.log (idxK idx₀) - 1)) +
          t * ∑ idx ∈ Finset.univ.erase idx₀,
            (sKL (idxU idx) (idxK idx) - sKL (idxX idx) (idxK idx)) := by
        dsimp only [C]; ring
      linarith
    have hinner : 0 ≤ idxU idx₀ * Real.log t + C := by
      nlinarith [ht0, hbound]
    have hlog_le : Real.log t ≤ -(|C| + 1) / idxU idx₀ := by
      calc
        Real.log t ≤ Real.log (Real.exp (-(|C| + 1) / idxU idx₀)) :=
          Real.log_le_log ht0 (min_le_right _ _)
        _ = -(|C| + 1) / idxU idx₀ := Real.log_exp _
    have hmul_le : idxU idx₀ * Real.log t ≤ -(|C| + 1) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_le (hUpos idx₀).le
      rwa [mul_div_cancel₀ _ (hUpos idx₀).ne'] at h1
    have hC_le : C ≤ |C| := le_abs_self C
    linarith
  rw [mem_feasibleCAlphaPos_iff]
  refine ⟨hξ', fun i k ↦ ?_, fun j k ↦ ?_⟩
  · exact lt_of_le_of_ne (hξ'C.1 i k) (Ne.symm (hno_zero (Sum.inl (i, k))))
  · exact lt_of_le_of_ne (hξ'C.2.1 j k) (Ne.symm (hno_zero (Sum.inr (Sum.inl (j, k)))))

/-- Continuity of `ζ ↦ KL(ζ, K)` on `LowRankFactor n m r`. -/
theorem continuous_klDiv_left (K : LowRankFactor n m r) :
    Continuous (fun ζ : LowRankFactor n m r ↦ klDiv ζ K) := by
  have hfun : (fun ζ : LowRankFactor n m r ↦ klDiv ζ K) =
      fun ζ ↦ negEntropy ζ - negEntropy K - ⟪gradNegEntropy K, ζ - K⟫ := by
    funext ζ; rw [klDiv_eq_bregmanDiv, bregmanDiv]
  rw [hfun]
  have h1 : Continuous (fun ζ : LowRankFactor n m r ↦ negEntropy ζ - negEntropy K) :=
    continuous_negEntropy.sub continuous_const
  have h2 : Continuous (fun ζ : LowRankFactor n m r ↦ ⟪gradNegEntropy K, ζ - K⟫) :=
    continuous_const.inner (continuous_id.sub continuous_const)
  exact h1.sub h2

/-- **Existence and uniqueness of the KL projection onto `𝒞(a, b, r, α)`**:
for `a ∈ PosSimplex n`, `b ∈ PosSimplex m`, `0 < α ≤ 1 / |r|`, and any `K`, `KL(·, K)` admits
a unique minimizer on `𝒞(a, b, r, α)`, and it lies strictly in `𝒞₊(a, b, r, α)`. -/
theorem exists_unique_isMinOn_klDiv_feasibleCAlpha [Nonempty r] {a : n → ℝ} {b : m → ℝ} {α : ℝ}
    (ha : a ∈ PosSimplex n) (hb : b ∈ PosSimplex m)
    (hα0 : 0 < α) (hα_le : α ≤ 1 / (Fintype.card r : ℝ))
    (K : LowRankFactor n m r) :
    ∃! ξ' : LowRankFactor n m r,
      ξ' ∈ feasibleCAlpha a b α ∧ IsMinOn (fun ζ ↦ klDiv ζ K) (feasibleCAlpha a b α) ξ' := by
  have haS := posSimplex_subset_simplex ha
  have hbS := posSimplex_subset_simplex hb
  obtain ⟨ξ₀, hξ₀, hmin₀⟩ :=
    (feasibleCAlpha_isCompact haS hbS hα0).exists_isMinOn
      (feasibleCAlpha_nonempty haS hbS hα_le)
      (continuous_klDiv_left K).continuousOn
  refine ⟨ξ₀, ⟨hξ₀, hmin₀⟩, fun ξ₁ ⟨hξ₁, hmin₁⟩ ↦ ?_⟩
  have hpos₀ : ξ₀ ∈ feasibleCAlphaPos a b α :=
    klDiv_minimizer_mem_feasibleCAlphaPos ha hb hα_le hξ₀ hmin₀
  have hpos₁ : ξ₁ ∈ feasibleCAlphaPos a b α :=
    klDiv_minimizer_mem_feasibleCAlphaPos ha hb hα_le hξ₁ hmin₁
  have hgrad₀ : HasGradientAt negEntropy (gradNegEntropy ξ₀) ξ₀ := by
    have hp := mem_feasibleCAlphaPos_iff.mp hpos₀
    have hg := (mem_feasibleC_iff.mp (feasibleCAlpha_subset_feasibleC a b α hp.1)).2.2.1
    exact hasGradientAt_negEntropy hp.2.1 hp.2.2 hg
  have hgrad₁ : HasGradientAt negEntropy (gradNegEntropy ξ₁) ξ₁ := by
    have hp := mem_feasibleCAlphaPos_iff.mp hpos₁
    have hg := (mem_feasibleC_iff.mp (feasibleCAlpha_subset_feasibleC a b α hp.1)).2.2.1
    exact hasGradientAt_negEntropy hp.2.1 hp.2.2 hg
  have hopt₀ : 0 ≤ ⟪gradNegEntropy ξ₀ - gradNegEntropy K, ξ₁ - ξ₀⟫ := by
    have hmin₀' : IsMinOn
        (fun z ↦ ⟪(0 : LowRankFactor n m r), z⟫ +
          (1 : ℝ)⁻¹ * bregmanDiv negEntropy gradNegEntropy z K)
        (feasibleCAlpha a b α) ξ₀ := by
      intro z hz
      change ⟪(0 : LowRankFactor n m r), ξ₀⟫ +
          (1 : ℝ)⁻¹ * bregmanDiv negEntropy gradNegEntropy ξ₀ K ≤
        ⟪(0 : LowRankFactor n m r), z⟫ + (1 : ℝ)⁻¹ * bregmanDiv negEntropy gradNegEntropy z K
      have hle : klDiv ξ₀ K ≤ klDiv z K := hmin₀ hz
      simpa only [inner_zero_left, zero_add, inv_one, one_mul, ← klDiv_eq_bregmanDiv] using hle
    have h := firstOrderOpt_of_isMinOn_bregman (feasibleCAlpha_convex a b α)
      zero_lt_one hξ₀ hgrad₀ hmin₀' ξ₁ hξ₁
    simpa only [smul_zero, zero_add] using h
  have hopt₁ : 0 ≤ ⟪gradNegEntropy ξ₁ - gradNegEntropy K, ξ₀ - ξ₁⟫ := by
    have hmin₁' : IsMinOn
        (fun z ↦ ⟪(0 : LowRankFactor n m r), z⟫ +
          (1 : ℝ)⁻¹ * bregmanDiv negEntropy gradNegEntropy z K)
        (feasibleCAlpha a b α) ξ₁ := by
      intro z hz
      change ⟪(0 : LowRankFactor n m r), ξ₁⟫ +
          (1 : ℝ)⁻¹ * bregmanDiv negEntropy gradNegEntropy ξ₁ K ≤
        ⟪(0 : LowRankFactor n m r), z⟫ + (1 : ℝ)⁻¹ * bregmanDiv negEntropy gradNegEntropy z K
      have hle : klDiv ξ₁ K ≤ klDiv z K := hmin₁ hz
      simpa only [inner_zero_left, zero_add, inv_one, one_mul, ← klDiv_eq_bregmanDiv] using hle
    have h := firstOrderOpt_of_isMinOn_bregman (feasibleCAlpha_convex a b α)
      zero_lt_one hξ₁ hgrad₁ hmin₁' ξ₀ hξ₀
    simpa only [smul_zero, zero_add] using h
  have hsum_nonneg : 0 ≤ -(klDiv ξ₁ ξ₀ + klDiv ξ₀ ξ₁) := by
    rw [symKL_eq_inner_gradNegEntropy]
    have heq :
        ⟪gradNegEntropy ξ₀ - gradNegEntropy K, ξ₁ - ξ₀⟫ +
          ⟪gradNegEntropy ξ₁ - gradNegEntropy K, ξ₀ - ξ₁⟫ =
        -⟪gradNegEntropy ξ₁ - gradNegEntropy ξ₀, ξ₁ - ξ₀⟫ := by
      rw [show ξ₀ - ξ₁ = -(ξ₁ - ξ₀) by abel, inner_neg_right, ← sub_eq_add_neg,
        ← inner_sub_left,
        show (gradNegEntropy ξ₀ - gradNegEntropy K) - (gradNegEntropy ξ₁ - gradNegEntropy K) =
          -(gradNegEntropy ξ₁ - gradNegEntropy ξ₀) by abel, inner_neg_left]
    linarith
  have hnorm : ‖ξ₁ - ξ₀‖ ^ 2 ≤ klDiv ξ₁ ξ₀ + klDiv ξ₀ ξ₁ := norm_sq_le_symKL haS hbS hpos₁ hpos₀
  have hzero : ‖ξ₁ - ξ₀‖ = 0 := by
    have hsq : ‖ξ₁ - ξ₀‖ ^ 2 ≤ 0 := by linarith
    nlinarith [norm_nonneg (ξ₁ - ξ₀)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Unique KL projection `argmin_{ζ ∈ 𝒞(a, b, r, α)} KL(ζ, K)` onto `𝒞(a, b, r, α)` (returning `K`
outside the valid domain). -/
noncomputable def klProj (a : n → ℝ) (b : m → ℝ) (α : ℝ)
    (K : LowRankFactor n m r) : LowRankFactor n m r := by
  classical
  exact if h : ∃ ξ' ∈ feasibleCAlpha a b α,
      IsMinOn (fun ζ ↦ klDiv ζ K) (feasibleCAlpha a b α) ξ' then
    Classical.choose h
  else K

/-- Single mirror-descent update `𝒢_{ε,α}(ξ, γ) = argmin_{ζ ∈ 𝒞(a, b, r, α)} KL(ζ, K)`
(Section 4, eq. `eq-barycenter-GW-inner`, and Appendix B, eq. `eq-barycenter-GW-inner-ent`). -/
noncomputable def mdStep [DecidableEq r] (A : Matrix n n ℝ) (B : Matrix m m ℝ)
    (a : n → ℝ) (b : m → ℝ) (ε α γ : ℝ) (ξ : LowRankFactor n m r) : LowRankFactor n m r :=
  klProj a b α (mdKernel A B ε γ ξ)

theorem klProj_spec [Nonempty r] {a : n → ℝ} {b : m → ℝ} {α : ℝ}
    (ha : a ∈ PosSimplex n) (hb : b ∈ PosSimplex m)
    (hα0 : 0 < α) (hα_le : α ≤ 1 / (Fintype.card r : ℝ))
    (K : LowRankFactor n m r) :
    klProj a b α K ∈ feasibleCAlpha a b α ∧
      IsMinOn (fun ζ ↦ klDiv ζ K) (feasibleCAlpha a b α) (klProj a b α K) := by
  classical
  obtain ⟨ξ', hξ', _⟩ := exists_unique_isMinOn_klDiv_feasibleCAlpha ha hb hα0 hα_le K
  have hex : ∃ ξ' ∈ feasibleCAlpha a b α,
      IsMinOn (fun ζ ↦ klDiv ζ K) (feasibleCAlpha a b α) ξ' := ⟨ξ', hξ'⟩
  have hdef : klProj a b α K = Classical.choose hex := by
    unfold klProj
    split_ifs
    rfl
  rw [hdef]
  exact Classical.choose_spec hex

theorem klProj_eq_of_isMinOn [Nonempty r] {a : n → ℝ} {b : m → ℝ} {α : ℝ}
    (ha : a ∈ PosSimplex n) (hb : b ∈ PosSimplex m)
    (hα0 : 0 < α) (hα_le : α ≤ 1 / (Fintype.card r : ℝ))
    {K ξ' : LowRankFactor n m r}
    (hξ' : ξ' ∈ feasibleCAlpha a b α)
    (hmin : IsMinOn (fun ζ ↦ klDiv ζ K) (feasibleCAlpha a b α) ξ') :
    klProj a b α K = ξ' := by
  obtain ⟨_, _, huniq⟩ := exists_unique_isMinOn_klDiv_feasibleCAlpha ha hb hα0 hα_le K
  have hspec := klProj_spec ha hb hα0 hα_le K
  exact (huniq _ hspec).trans (huniq _ ⟨hξ', hmin⟩).symm

theorem mdStep_mem_feasibleCAlphaPos [Nonempty r] [DecidableEq r]
    {a : n → ℝ} {b : m → ℝ} {α : ℝ}
    (ha : a ∈ PosSimplex n) (hb : b ∈ PosSimplex m)
    (hα0 : 0 < α) (hα_le : α ≤ 1 / (Fintype.card r : ℝ))
    (A : Matrix n n ℝ) (B : Matrix m m ℝ) (ε γ : ℝ) (ξ : LowRankFactor n m r) :
    mdStep A B a b ε α γ ξ ∈ feasibleCAlphaPos a b α := by
  have hspec := klProj_spec ha hb hα0 hα_le (mdKernel A B ε γ ξ)
  exact klDiv_minimizer_mem_feasibleCAlphaPos ha hb hα_le hspec.1 hspec.2

theorem mdStep_isMinOn_klDiv [Nonempty r] [DecidableEq r]
    {a : n → ℝ} {b : m → ℝ} {α : ℝ}
    (ha : a ∈ PosSimplex n) (hb : b ∈ PosSimplex m)
    (hα0 : 0 < α) (hα_le : α ≤ 1 / (Fintype.card r : ℝ))
    (A : Matrix n n ℝ) (B : Matrix m m ℝ) (ε γ : ℝ) (ξ : LowRankFactor n m r) :
    IsMinOn (fun ζ ↦ klDiv ζ (mdKernel A B ε γ ξ)) (feasibleCAlpha a b α)
      (mdStep A B a b ε α γ ξ) :=
  (klProj_spec ha hb hα0 hα_le (mdKernel A B ε γ ξ)).2

theorem mdStep_isMinOn_prox [Nonempty r] [DecidableEq r]
    {a : n → ℝ} {b : m → ℝ} {α γ : ℝ}
    (ha : a ∈ PosSimplex n) (hb : b ∈ PosSimplex m)
    (hα0 : 0 < α) (hα_le : α ≤ 1 / (Fintype.card r : ℝ)) (hγ : 0 < γ)
    (A : Matrix n n ℝ) (B : Matrix m m ℝ) (ε : ℝ) (ξ : LowRankFactor n m r) :
    IsMinOn (fun ζ ↦ ⟪gradGwObjF A B ε ξ, ζ⟫ + γ⁻¹ * klDiv ζ ξ) (feasibleCAlpha a b α)
      (mdStep A B a b ε α γ ξ) :=
  (isMinOn_prox_iff_isMinOn_klDiv_mdKernel A B ε hγ _ ξ _).mpr
    (mdStep_isMinOn_klDiv ha hb hα0 hα_le A B ε γ ξ)

theorem mdStep_firstOrderOpt [Nonempty r] [DecidableEq r]
    {a : n → ℝ} {b : m → ℝ} {α γ : ℝ}
    (ha : a ∈ PosSimplex n) (hb : b ∈ PosSimplex m)
    (hα0 : 0 < α) (hα_le : α ≤ 1 / (Fintype.card r : ℝ)) (hγ : 0 < γ)
    (A : Matrix n n ℝ) (B : Matrix m m ℝ) (ε : ℝ) (ξ : LowRankFactor n m r) :
    ∀ u ∈ feasibleCAlpha a b α,
      0 ≤ ⟪γ • gradGwObjF A B ε ξ +
        (gradNegEntropy (mdStep A B a b ε α γ ξ) - gradNegEntropy ξ),
        u - mdStep A B a b ε α γ ξ⟫ := by
  have hpos := mdStep_mem_feasibleCAlphaPos ha hb hα0 hα_le A B ε γ ξ
  have hp := mem_feasibleCAlphaPos_iff.mp hpos
  have hg := (mem_feasibleC_iff.mp (feasibleCAlpha_subset_feasibleC a b α hp.1)).2.2.1
  have hgrad := hasGradientAt_negEntropy hp.2.1 hp.2.2 hg
  have hmin := mdStep_isMinOn_prox ha hb hα0 hα_le hγ A B ε ξ
  exact firstOrderOpt_of_isMinOn_bregman (feasibleCAlpha_convex a b α) hγ hp.1 hgrad
    (by simpa only [← klDiv_eq_bregmanDiv] using hmin)

/-- The sequence of mirror-descent iterates `(Q_k, R_k, g_k)` starting at `ξ₀` (Section 4,
eq. `eq-barycenter-GW-inner`, and Appendix B, eq. `eq-barycenter-GW-inner-ent`). -/
noncomputable def mdIterate [DecidableEq r] (A : Matrix n n ℝ) (B : Matrix m m ℝ)
    (a : n → ℝ) (b : m → ℝ) (ε α γ : ℝ) (ξ₀ : LowRankFactor n m r) :
    ℕ → LowRankFactor n m r
  | 0 => ξ₀
  | k + 1 => mdStep A B a b ε α γ (mdIterate A B a b ε α γ ξ₀ k)

@[simp]
theorem mdIterate_zero [DecidableEq r] (A : Matrix n n ℝ) (B : Matrix m m ℝ)
    (a : n → ℝ) (b : m → ℝ) (ε α γ : ℝ) (ξ₀ : LowRankFactor n m r) :
    mdIterate A B a b ε α γ ξ₀ 0 = ξ₀ := by
  rfl

@[simp]
theorem mdIterate_succ [DecidableEq r] (A : Matrix n n ℝ) (B : Matrix m m ℝ)
    (a : n → ℝ) (b : m → ℝ) (ε α γ : ℝ) (ξ₀ : LowRankFactor n m r) (k : ℕ) :
    mdIterate A B a b ε α γ ξ₀ (k + 1) =
      mdStep A B a b ε α γ (mdIterate A B a b ε α γ ξ₀ k) := by
  rfl

theorem mdIterate_mem_feasibleCAlphaPos [Nonempty r] [DecidableEq r]
    {a : n → ℝ} {b : m → ℝ} {α : ℝ}
    (ha : a ∈ PosSimplex n) (hb : b ∈ PosSimplex m)
    (hα0 : 0 < α) (hα_le : α ≤ 1 / (Fintype.card r : ℝ))
    (A : Matrix n n ℝ) (B : Matrix m m ℝ) (ε γ : ℝ)
    {ξ₀ : LowRankFactor n m r} (hξ₀ : ξ₀ ∈ feasibleCAlphaPos a b α) (k : ℕ) :
    mdIterate A B a b ε α γ ξ₀ k ∈ feasibleCAlphaPos a b α := by
  cases k with
  | zero => exact hξ₀
  | succ k => exact mdStep_mem_feasibleCAlphaPos ha hb hα0 hα_le A B ε γ _

end KLMirrorStep

/-! ### Stationarity criterion dominance and Propositions 2 & 5 -/

section ConvergenceTheorems

variable {n m r : Type u} [Fintype n] [Fintype m] [Fintype r]

/-- Exact inner-product identity for the KL stationarity criterion (Section 4, L671):
`Δ(ξ, γ) = γ⁻² ⟪∇ H_neg(ξ') - ∇ H_neg(ξ), ξ' - ξ⟫`. -/
theorem mdCriterion_negEntropy_eq_inner (γ : ℝ) (ξ ξ' : LowRankFactor n m r) :
    mdCriterion negEntropy gradNegEntropy γ ξ ξ' =
      γ⁻¹ ^ 2 * ⟪gradNegEntropy ξ' - gradNegEntropy ξ, ξ' - ξ⟫ := by
  rw [mdCriterion_eq, ← klDiv_eq_bregmanDiv, ← klDiv_eq_bregmanDiv, add_comm,
    symKL_eq_inner_gradNegEntropy]

/-- **Sharp joint-`ℓ₁` dominance of the stationarity criterion** (Section 4, L671–675, with the
sharp `1/3` strong-convexity modulus for three probability distributions):
`(1 / 3) ‖P_𝒞(ξ, γ)‖₁² ≤ Δ(ξ, γ)`. -/
theorem one_third_l1Norm_projGrad_sq_le_mdCriterion {a : n → ℝ} {b : m → ℝ} {α : ℝ}
    (ha : a ∈ Simplex n) (hb : b ∈ Simplex m) (γ : ℝ)
    {ξ ξ' : LowRankFactor n m r}
    (hξ : ξ ∈ feasibleCAlphaPos a b α) (hξ' : ξ' ∈ feasibleCAlphaPos a b α) :
    (1 / 3 : ℝ) * (projGrad γ ξ ξ').l1Norm ^ 2 ≤
      mdCriterion negEntropy gradNegEntropy γ ξ ξ' := by
  have hl1_smul : (projGrad γ ξ ξ').l1Norm = |γ⁻¹| * (ξ - ξ').l1Norm := by
    rw [projGrad_eq, LowRankFactor.l1Norm_eq, LowRankFactor.l1Norm_eq]
    simp only [LowRankFactor.smul_Q, LowRankFactor.smul_R, LowRankFactor.smul_g,
      Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
    ring
  rw [hl1_smul, mul_pow, sq_abs, mdCriterion_eq, ← klDiv_eq_bregmanDiv, ← klDiv_eq_bregmanDiv]
  have h3 := l1Norm_sq_le_three_mul_symKL ha hb hξ hξ'
  have hsq : 0 ≤ γ⁻¹ ^ 2 := sq_nonneg _
  nlinarith

/-- Euclidean dominance of the stationarity criterion: `‖P_𝒞(ξ, γ)‖₂² ≤ Δ(ξ, γ)`. -/
theorem norm_projGrad_sq_le_mdCriterion {a : n → ℝ} {b : m → ℝ} {α : ℝ}
    (ha : a ∈ Simplex n) (hb : b ∈ Simplex m) (γ : ℝ)
    {ξ ξ' : LowRankFactor n m r}
    (hξ : ξ ∈ feasibleCAlphaPos a b α) (hξ' : ξ' ∈ feasibleCAlphaPos a b α) :
    ‖projGrad γ ξ ξ'‖ ^ 2 ≤ mdCriterion negEntropy gradNegEntropy γ ξ ξ' := by
  rw [projGrad_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mdCriterion_eq,
    ← klDiv_eq_bregmanDiv, ← klDiv_eq_bregmanDiv]
  exact mul_le_mul_of_nonneg_left (norm_sq_le_symKL ha hb hξ hξ') (sq_nonneg _)

/-- **Proposition 5 (`prop:cvg-MD-Dykstra-ent`, Appendix B, L1171–1178, with repaired entropic
initial gap `D₀` and entropic operator `𝒢_{ε,α}`)**:
for `ε ≥ 0`, `0 < α ≤ 1 / |r|`, `N ≥ 1`, symmetric `A, B`, `L_{ε,α} > 0`, constant stepsize
`γ = 1 / (2 L_{ε,α})`, and `ξ₀ ∈ 𝒞₊(a, b, r, α)`,
`min_{1 ≤ k ≤ N} Δ_{ε,α}(ξ_k, γ) ≤ 4 L_{ε,α} D₀ / N`,
where `D₀ = 𝒬_{A,B}(P₀) - ε H(ξ₀) - GW-LR⁽ʳ⁾_{ε,α}((a, A), (b, B))`. -/
theorem prop_cvg_md_dykstra_ent [Nonempty r] [DecidableEq n] [DecidableEq m] [DecidableEq r]
    {a : n → ℝ} {b : m → ℝ} {ε α : ℝ} {N : ℕ}
    (ha : a ∈ Simplex n) (hb : b ∈ Simplex m)
    (hε : 0 ≤ ε) (hα0 : 0 < α) (hα_le : α ≤ 1 / (Fintype.card r : ℝ)) (hN : 1 ≤ N)
    {A : Matrix n n ℝ} {B : Matrix m m ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hL : 0 < lEpsAlpha A B ε α)
    {ξ₀ : LowRankFactor n m r} (hξ₀ : ξ₀ ∈ feasibleCAlphaPos a b α) :
    let L := lEpsAlpha A B ε α
    let γ := (2 * L)⁻¹
    let seq := mdIterate A B a b ε α γ ξ₀
    let D₀ := gwFullObj A B ε ξ₀ - gwLowRankEnt a A b B r ε α
    Finset.inf' (Finset.Icc 1 N) (Finset.nonempty_Icc.mpr hN)
      (fun k ↦ mdCriterion negEntropy gradNegEntropy γ (seq k) (seq (k + 1))) ≤
        4 * L * D₀ / (N : ℝ) := by
  dsimp only
  obtain ⟨haPos, hbPos⟩ := posSimplex_of_mem_feasibleCAlphaPos ha hb hξ₀
  have hγ : 0 < (2 * lEpsAlpha A B ε α)⁻¹ := by positivity
  have hsmooth := gwFullObj_isRelativelySmooth (r := r) ha hb hε hα0 hα_le hA hB
  have hD_nonneg : ∀ u ∈ feasibleCAlphaPos (r := r) a b α,
      ∀ v ∈ feasibleCAlphaPos (r := r) a b α, 0 ≤ bregmanDiv negEntropy gradNegEntropy u v := by
    intro u hu v hv
    rw [← klDiv_eq_bregmanDiv]
    have hup := mem_feasibleCAlphaPos_iff.mp hu
    have hvp := mem_feasibleCAlphaPos_iff.mp hv
    have huC := mem_feasibleC_iff.mp (feasibleCAlpha_subset_feasibleC a b α hup.1)
    have hvC := mem_feasibleC_iff.mp (feasibleCAlpha_subset_feasibleC a b α hvp.1)
    exact klDiv_nonneg huC.1 huC.2.1 (fun k ↦ (huC.2.2.1 k).le) hvp.2.1 hvp.2.2 hvC.2.2.1
  have hseq : ∀ k ≤ N + 1,
      mdIterate A B a b ε α (2 * lEpsAlpha A B ε α)⁻¹ ξ₀ k ∈ feasibleCAlphaPos a b α :=
    fun k _ ↦ mdIterate_mem_feasibleCAlphaPos haPos hbPos hα0 hα_le A B ε _ hξ₀ k
  have hopt : ∀ k ≤ N,
      0 ≤ ⟪(2 * lEpsAlpha A B ε α)⁻¹ •
          gradGwObjF A B ε (mdIterate A B a b ε α (2 * lEpsAlpha A B ε α)⁻¹ ξ₀ k) +
        (gradNegEntropy (mdIterate A B a b ε α (2 * lEpsAlpha A B ε α)⁻¹ ξ₀ (k + 1)) -
          gradNegEntropy (mdIterate A B a b ε α (2 * lEpsAlpha A B ε α)⁻¹ ξ₀ k)),
        mdIterate A B a b ε α (2 * lEpsAlpha A B ε α)⁻¹ ξ₀ k -
          mdIterate A B a b ε α (2 * lEpsAlpha A B ε α)⁻¹ ξ₀ (k + 1)⟫ := by
    intro k hk
    rw [mdIterate_succ]
    exact mdStep_firstOrderOpt haPos hbPos hα0 hα_le hγ A B ε _ _
      (feasibleCAlphaPos_subset_feasibleCAlpha a b α (hseq k (by omega)))
  have hfStar : ∀ z ∈ feasibleCAlphaPos (r := r) a b α,
      gwLowRankEnt a A b B r ε α ≤ gwFullObj A B ε z := by
    intro z hz
    obtain ⟨ξStar, _, hminStar, heqStar⟩ := exists_isMinOn_gwLowRankEnt ha hb hα0 hα_le A B ε
    rw [← heqStar]
    exact hminStar (feasibleCAlphaPos_subset_feasibleCAlpha a b α hz)
  exact prop_md_general_Icc_of_firstOrderOpt hN hL hsmooth hD_nonneg hseq hopt hfStar

/-- **Proposition 2 (`prop:cvg-MD-Dykstra`, Section 4, L678–684)**:
for `0 < α ≤ 1 / |r|`, `N ≥ 1`, symmetric `A, B`, `L_α = 27 ‖A‖₂ ‖B‖₂ / α⁴ > 0`, constant
stepsize `γ = 1 / (2 L_α)`, and `ξ₀ ∈ 𝒞₊(a, b, r, α)`,
`min_{1 ≤ k ≤ N} Δ_α(ξ_k, γ) ≤ 4 L_α D₀ / N`,
where `D₀ = 𝒬_{A,B}(P₀) - GW-LR⁽ʳ⁾_α((a, A), (b, B))`. -/
theorem prop_cvg_md_dykstra [Nonempty r] [DecidableEq n] [DecidableEq m] [DecidableEq r]
    {a : n → ℝ} {b : m → ℝ} {α : ℝ} {N : ℕ}
    (ha : a ∈ Simplex n) (hb : b ∈ Simplex m)
    (hα0 : 0 < α) (hα_le : α ≤ 1 / (Fintype.card r : ℝ)) (hN : 1 ≤ N)
    {A : Matrix n n ℝ} {B : Matrix m m ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hL : 0 < lAlpha A B α)
    {ξ₀ : LowRankFactor n m r} (hξ₀ : ξ₀ ∈ feasibleCAlphaPos a b α) :
    let L := lAlpha A B α
    let γ := (2 * L)⁻¹
    let seq := mdIterate A B a b 0 α γ ξ₀
    let D₀ := gwEnergy A B ξ₀.coupling - gwLowRankAlpha a A b B r α
    Finset.inf' (Finset.Icc 1 N) (Finset.nonempty_Icc.mpr hN)
      (fun k ↦ mdCriterion negEntropy gradNegEntropy γ (seq k) (seq (k + 1))) ≤
        4 * L * D₀ / (N : ℝ) := by
  have hLeq : lEpsAlpha A B 0 α = lAlpha A B α := by
    rw [lEpsAlpha_eq, lAlpha_eq, add_zero]
  have h := prop_cvg_md_dykstra_ent ha hb le_rfl hα0 hα_le hN hA hB (hLeq.symm ▸ hL) hξ₀
  simpa only [hLeq, gwFullObj_zero, gwLowRankEnt_zero] using h

end ConvergenceTheorems

/-! ### Compiling counterexamples for `## Formalization Notes` and joint non-vacuity witness -/

section CounterexamplesAndWitnesses

/-- **Counterexample to the literal `1/2` factor in Section 4 (L671–675)**:
on `𝒞₊(a, b, r, α)` with `n = m = 1`, `r = 2`, `α = 1/4 ≤ 1/2`, `γ = 1`, `g = (3/5, 2/5)`,
`g' = (2/5, 3/5)`, one has `Δ(ξ, 1) = (6/5) log(3/2) ≤ 3/5 < 18/25 = (1/2) ‖P_𝒞(ξ, 1)‖₁²`.
The sharp constant is `1/3` (`one_third_l1Norm_projGrad_sq_le_mdCriterion`). -/
theorem counterexample_strong_convexity_half_l1 :
    ∃ (a : Fin 1 → ℝ) (b : Fin 1 → ℝ) (α γ : ℝ)
      (ξ ξ' : LowRankFactor (Fin 1) (Fin 1) (Fin 2)),
      a ∈ Simplex (Fin 1) ∧ b ∈ Simplex (Fin 1) ∧
      0 < α ∧ α ≤ 1 / (Fintype.card (Fin 2) : ℝ) ∧ 0 < γ ∧
      ξ ∈ feasibleCAlphaPos a b α ∧ ξ' ∈ feasibleCAlphaPos a b α ∧
      mdCriterion negEntropy gradNegEntropy γ ξ ξ' <
        (1 / 2 : ℝ) * (projGrad γ ξ ξ').l1Norm ^ 2 := by
  let a : Fin 1 → ℝ := fun _ ↦ 1
  let g₁ : Fin 2 → ℝ := ![3 / 5, 2 / 5]
  let g₂ : Fin 2 → ℝ := ![2 / 5, 3 / 5]
  let ξ : LowRankFactor (Fin 1) (Fin 1) (Fin 2) :=
    ⟨Matrix.of fun _ k ↦ g₁ k, Matrix.of fun _ k ↦ g₁ k, g₁⟩
  let ξ' : LowRankFactor (Fin 1) (Fin 1) (Fin 2) :=
    ⟨Matrix.of fun _ k ↦ g₂ k, Matrix.of fun _ k ↦ g₂ k, g₂⟩
  refine ⟨a, a, 1 / 4, 1, ξ, ξ', ?_, ?_, by norm_num, by norm_num, zero_lt_one, ?_, ?_, ?_⟩
  · rw [mem_simplex_iff]; exact ⟨fun _ ↦ by norm_num [a], by simp [a]⟩
  · rw [mem_simplex_iff]; exact ⟨fun _ ↦ by norm_num [a], by simp [a]⟩
  · rw [mem_feasibleCAlphaPos_iff, mem_feasibleCAlpha_iff, mem_feasibleC_iff]
    refine ⟨⟨⟨fun _ k ↦ ?_, fun _ k ↦ ?_, fun k ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_,
        fun k ↦ by simp [ξ], fun k ↦ by simp [ξ]⟩, fun k ↦ ?_⟩, fun _ k ↦ ?_, fun _ k ↦ ?_⟩
    all_goals try (fin_cases k <;> norm_num [ξ, g₁])
    all_goals simp [ξ, g₁, a, Fin.sum_univ_two]; norm_num
  · rw [mem_feasibleCAlphaPos_iff, mem_feasibleCAlpha_iff, mem_feasibleC_iff]
    refine ⟨⟨⟨fun _ k ↦ ?_, fun _ k ↦ ?_, fun k ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_,
        fun k ↦ by simp [ξ'], fun k ↦ by simp [ξ']⟩, fun k ↦ ?_⟩, fun _ k ↦ ?_, fun _ k ↦ ?_⟩
    all_goals try (fin_cases k <;> norm_num [ξ', g₂])
    all_goals simp [ξ', g₂, a, Fin.sum_univ_two]; norm_num
  · have hl1 : (projGrad 1 ξ ξ').l1Norm = 6 / 5 := by
      rw [projGrad_eq, inv_one, one_smul, LowRankFactor.l1Norm_eq]
      simp [ξ, ξ', g₁, g₂, Fin.sum_univ_two]
      norm_num
    have hΔ : mdCriterion negEntropy gradNegEntropy 1 ξ ξ' = 6 / 5 * Real.log (3 / 2) := by
      rw [mdCriterion_negEntropy_eq_inner, inv_one, one_pow, one_mul, LowRankFactor.inner_eq]
      simp only [LowRankFactor.sub_Q, LowRankFactor.sub_R, LowRankFactor.sub_g,
        gradNegEntropy_Q, gradNegEntropy_R, gradNegEntropy_g,
        Matrix.sub_apply, Pi.sub_apply, Fin.sum_univ_one, Fin.sum_univ_two,
        Matrix.of_apply, ξ, ξ', g₁, g₂, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hlog : Real.log (3 / 5) - Real.log (2 / 5) = Real.log (3 / 2) := by
        rw [← Real.log_div (by norm_num) (by norm_num)]
        norm_num
      linarith
    have hlog_ub : Real.log (3 / 2) ≤ 1 / 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
      linarith
    rw [hl1, hΔ]
    nlinarith

/-- **Counterexample to the literal scalar-`H` RHS of Proposition 4 (Appendix A.2, L1034)**:
for genuine symmetric nonzero distance matrices `A, B` on 2 points, `ε = 0`, `α = 1/4 ≤ 1/2`,
two column-swapped factors `ξ₁, ξ₂ ∈ 𝒞₊(a, b, r, α)` satisfy `H_neg(ξ₁) = H_neg(ξ₂)` while
`∇ F_0(ξ₁) ≠ ∇ F_0(ξ₂)`, so `L_{0,α} |H_neg(ξ₁) - H_neg(ξ₂)| = 0 < ‖∇ F_0(ξ₁) - ∇ F_0(ξ₂)‖`. -/
theorem counterexample_prop4_literal_H :
    ∃ (a : Fin 2 → ℝ) (b : Fin 2 → ℝ) (ε α : ℝ)
      (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ)
      (ξ₁ ξ₂ : LowRankFactor (Fin 2) (Fin 2) (Fin 2)),
      a ∈ Simplex (Fin 2) ∧ b ∈ Simplex (Fin 2) ∧
      0 ≤ ε ∧ 0 < α ∧ α ≤ 1 / (Fintype.card (Fin 2) : ℝ) ∧
      A.IsSymm ∧ B.IsSymm ∧
      ξ₁ ∈ feasibleCAlphaPos a b α ∧ ξ₂ ∈ feasibleCAlphaPos a b α ∧
      negEntropy ξ₁ = negEntropy ξ₂ ∧
      lEpsAlpha A B ε α * |negEntropy ξ₁ - negEntropy ξ₂| <
        ‖gradGwObjF A B ε ξ₁ - gradGwObjF A B ε ξ₂‖ := by
  let a : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  let Q₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 3, 1 / 6; 1 / 6, 1 / 3]
  let Q₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 6, 1 / 3; 1 / 3, 1 / 6]
  let ξ₁ : LowRankFactor (Fin 2) (Fin 2) (Fin 2) := ⟨Q₁, Q₁, a⟩
  let ξ₂ : LowRankFactor (Fin 2) (Fin 2) (Fin 2) := ⟨Q₂, Q₂, a⟩
  refine ⟨a, a, 0, 1 / 4, A, A, ξ₁, ξ₂, ?_, ?_, le_rfl, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_simplex_iff]
    refine ⟨fun i ↦ ?_, by simp [a, Fin.sum_univ_two]; norm_num⟩
    fin_cases i <;> norm_num [a]
  · rw [mem_simplex_iff]
    refine ⟨fun i ↦ ?_, by simp [a, Fin.sum_univ_two]; norm_num⟩
    fin_cases i <;> norm_num [a]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  · rw [mem_feasibleCAlphaPos_iff, mem_feasibleCAlpha_iff, mem_feasibleC_iff]
    refine ⟨⟨⟨fun i k ↦ ?_, fun j k ↦ ?_, fun k ↦ ?_, fun i ↦ ?_, fun j ↦ ?_,
        fun k ↦ ?_, fun k ↦ ?_⟩, fun k ↦ ?_⟩, fun i k ↦ ?_, fun j k ↦ ?_⟩
    all_goals try (fin_cases i <;> fin_cases k <;> norm_num [ξ₁, Q₁])
    all_goals try (fin_cases j <;> fin_cases k <;> norm_num [ξ₁, Q₁])
    all_goals try (fin_cases k <;> simp [ξ₁, Q₁, a, Fin.sum_univ_two] <;> norm_num)
    all_goals try (fin_cases i <;> simp [ξ₁, Q₁, a, Fin.sum_univ_two] <;> norm_num)
    fin_cases j <;> simp [ξ₁, Q₁, a, Fin.sum_univ_two] <;> norm_num
  · rw [mem_feasibleCAlphaPos_iff, mem_feasibleCAlpha_iff, mem_feasibleC_iff]
    refine ⟨⟨⟨fun i k ↦ ?_, fun j k ↦ ?_, fun k ↦ ?_, fun i ↦ ?_, fun j ↦ ?_,
        fun k ↦ ?_, fun k ↦ ?_⟩, fun k ↦ ?_⟩, fun i k ↦ ?_, fun j k ↦ ?_⟩
    all_goals try (fin_cases i <;> fin_cases k <;> norm_num [ξ₂, Q₂])
    all_goals try (fin_cases j <;> fin_cases k <;> norm_num [ξ₂, Q₂])
    all_goals try (fin_cases k <;> simp [ξ₂, Q₂, a, Fin.sum_univ_two] <;> norm_num)
    all_goals try (fin_cases i <;> simp [ξ₂, Q₂, a, Fin.sum_univ_two] <;> norm_num)
    fin_cases j <;> simp [ξ₂, Q₂, a, Fin.sum_univ_two] <;> norm_num
  · simp only [negEntropy_eq_sum, Fin.sum_univ_two, ξ₁, ξ₂, Q₁, Q₂, a,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · have hH : negEntropy ξ₁ = negEntropy ξ₂ := by
      simp only [negEntropy_eq_sum, Fin.sum_univ_two, ξ₁, ξ₂, Q₁, Q₂, a,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hH, sub_self, abs_zero, mul_zero]
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    have h00 : (gradGwObjF A A 0 ξ₁).Q 0 0 = (gradGwObjF A A 0 ξ₂).Q 0 0 := by
      rw [heq]
    simp only [gradGwObjF_Q, zero_smul, add_zero, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, LowRankFactor.coupling_apply, Fin.sum_univ_two,
      ξ₁, ξ₂, Q₁, Q₂, A, a, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one] at h00
    norm_num at h00

/-- **Counterexample to the literal `D₀` definition in Proposition 5 (Appendix B, L1177)**:
for `n = m = 1`, `r = 2`, `A = 0`, `B = 0`, `ε = 1`, `α = 1/4`, `N = 1`, and non-uniform
`ξ₀` with `g₀ = (3/5, 2/5)`, the literal unregularized gap
`D₀_lit = 𝒬_{A,B}(P₀) - GW-LR⁽ʳ⁾((a, A), (b, B)) = 0`, whereas `Δ_{1, 1/4}(ξ₁, γ) > 0`. -/
theorem counterexample_prop5_literal_D0 :
    ∃ (a : Fin 1 → ℝ) (b : Fin 1 → ℝ) (ε α : ℝ)
      (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (ξ₀ : LowRankFactor (Fin 1) (Fin 1) (Fin 2)),
      a ∈ Simplex (Fin 1) ∧ b ∈ Simplex (Fin 1) ∧
      0 ≤ ε ∧ 0 < α ∧ α ≤ 1 / (Fintype.card (Fin 2) : ℝ) ∧
      A.IsSymm ∧ B.IsSymm ∧ 0 < lEpsAlpha A B ε α ∧
      ξ₀ ∈ feasibleCAlphaPos a b α ∧
      let L := lEpsAlpha A B ε α
      let γ := (2 * L)⁻¹
      let seq := mdIterate A B a b ε α γ ξ₀
      let D₀_lit := gwEnergy A B ξ₀.coupling - gwLowRank a A b B (Fin 2)
      4 * L * D₀_lit / (1 : ℝ) <
        Finset.inf' (Finset.Icc 1 1) (Finset.nonempty_Icc.mpr le_rfl)
          (fun k ↦ mdCriterion negEntropy gradNegEntropy γ (seq k) (seq (k + 1))) := by
  let a : Fin 1 → ℝ := fun _ ↦ 1
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let g₀ : Fin 2 → ℝ := ![3 / 5, 2 / 5]
  let ξ₀ : LowRankFactor (Fin 1) (Fin 1) (Fin 2) :=
    ⟨Matrix.of fun _ k ↦ g₀ k, Matrix.of fun _ k ↦ g₀ k, g₀⟩
  have haS : a ∈ Simplex (Fin 1) := by
    rw [mem_simplex_iff]; exact ⟨fun _ ↦ by norm_num [a], by simp [a]⟩
  have haP : a ∈ PosSimplex (Fin 1) := by
    rw [mem_posSimplex_iff]; exact ⟨fun _ ↦ by norm_num [a], by simp [a]⟩
  have hα0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hα_le : (1 / 4 : ℝ) ≤ 1 / (Fintype.card (Fin 2) : ℝ) := by norm_num
  have hξ₀ : ξ₀ ∈ feasibleCAlphaPos a a (1 / 4) := by
    rw [mem_feasibleCAlphaPos_iff, mem_feasibleCAlpha_iff, mem_feasibleC_iff]
    refine ⟨⟨⟨fun _ k ↦ ?_, fun _ k ↦ ?_, fun k ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_,
        fun k ↦ by simp [ξ₀], fun k ↦ by simp [ξ₀]⟩, fun k ↦ ?_⟩, fun _ k ↦ ?_, fun _ k ↦ ?_⟩
    all_goals try (fin_cases k <;> norm_num [ξ₀, g₀])
    all_goals simp [ξ₀, g₀, a, Fin.sum_univ_two]; norm_num
  have hA0 : spectralNorm A = 0 := by
    have hle := spectralNorm_le_frobNorm A
    have hf : frobNorm A = 0 := by rw [frobNorm_eq_sqrt]; simp [A]
    linarith [spectralNorm_nonneg A]
  have hLval : lEpsAlpha A A 1 (1 / 4) = 27 := by
    rw [lEpsAlpha_eq, hA0]; norm_num
  have hLpos : 0 < lEpsAlpha A A 1 (1 / 4) := by rw [hLval]; norm_num
  have hAsymm : A.IsSymm := by ext i j; simp [A]
  refine ⟨a, a, 1, 1 / 4, A, A, ξ₀, haS, haS, zero_le_one, hα0, hα_le,
    hAsymm, hAsymm, hLpos, hξ₀, ?_⟩
  dsimp only
  have hgw0 : ∀ P : Matrix (Fin 1) (Fin 1) ℝ, gwEnergy A A P = 0 := by
    intro P; rw [gwEnergy_eq_sum]; simp [A]
  have hlr0 : gwLowRank a A a A (Fin 2) = 0 := by
    rw [gwLowRank_eq_sInf]
    have himg : (fun ξ : LowRankFactor (Fin 1) (Fin 1) (Fin 2) ↦ gwEnergy A A ξ.coupling) ''
        feasibleC a a = {0} := by
      ext y
      simp only [Set.mem_image, Set.mem_singleton_iff, hgw0]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl
        exact ⟨ξ₀, feasibleCAlpha_subset_feasibleC a a (1 / 4)
          (feasibleCAlphaPos_subset_feasibleCAlpha a a (1 / 4) hξ₀), rfl⟩
    rw [himg, csInf_singleton]
  rw [hgw0, hlr0, sub_self, mul_zero, zero_div]
  have hIcc : Finset.Icc 1 1 = {1} := by decide
  simp only [hIcc, Finset.inf'_singleton]
  set γ : ℝ := (2 * lEpsAlpha A A 1 (1 / 4))⁻¹
  have hγval : γ = 1 / 54 := by dsimp only [γ]; rw [hLval]; norm_num
  have hγpos : 0 < γ := by rw [hγval]; norm_num
  set ξ₁ := mdIterate A A a a 1 (1 / 4) γ ξ₀ 1
  set ξ₂ := mdIterate A A a a 1 (1 / 4) γ ξ₀ 2
  have hξ₁ : ξ₁ ∈ feasibleCAlphaPos a a (1 / 4) :=
    mdIterate_mem_feasibleCAlphaPos haP haP hα0 hα_le A A 1 γ hξ₀ 1
  have hξ₂ : ξ₂ ∈ feasibleCAlphaPos a a (1 / 4) :=
    mdIterate_mem_feasibleCAlphaPos haP haP hα0 hα_le A A 1 γ hξ₀ 2
  have hgrad0 : ∀ ξ : LowRankFactor (Fin 1) (Fin 1) (Fin 2),
      gradGwObjF A A 1 ξ = gradNegEntropy ξ := by
    intro ξ
    ext i k <;> simp [gradGwObjF_Q, gradGwObjF_R, gradGwObjF_g, A]
  let u : LowRankFactor (Fin 1) (Fin 1) (Fin 2) := uniformFactor a a
  have hu_pos : u ∈ feasibleCAlphaPos a a (1 / 4) :=
    uniformFactor_mem_feasibleCAlphaPos haP haP hα_le
  have hu_mem : u ∈ feasibleCAlpha a a (1 / 4) :=
    feasibleCAlphaPos_subset_feasibleCAlpha a a (1 / 4) hu_pos
  have hu_orth : ∀ ζ ∈ feasibleCAlpha (r := Fin 2) a a (1 / 4),
      ⟪gradNegEntropy u, ζ - u⟫ = 0 := by
    intro ζ hζ
    have hζC := feasibleCAlpha_subset_feasibleC a a (1 / 4) hζ
    have huC := feasibleCAlpha_subset_feasibleC a a (1 / 4) hu_mem
    rw [LowRankFactor.inner_eq]
    simp only [gradNegEntropy_Q, gradNegEntropy_R, gradNegEntropy_g,
      LowRankFactor.sub_Q, LowRankFactor.sub_R, LowRankFactor.sub_g,
      Matrix.sub_apply, Pi.sub_apply, u, uniformFactor_Q, uniformFactor_R, uniformFactor_g,
      a, Fintype.card_fin, Nat.cast_ofNat]
    have hsumQ : ∑ i : Fin 1, ∑ k : Fin 2, (ζ.Q i k - 1 / 2) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, feasibleC_sum_Q haS hζC]
      norm_num
    have hsumR : ∑ j : Fin 1, ∑ k : Fin 2, (ζ.R j k - 1 / 2) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, feasibleC_sum_R haS hζC]
      norm_num
    have hsumg : ∑ k : Fin 2, (ζ.g k - 1 / 2) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, (mem_posSimplex_iff.mp (feasibleC_g_mem_posSimplex haS hζC)).2]
      norm_num
    simp only [← Finset.mul_sum, hsumQ, hsumR, hsumg, mul_zero, add_zero]
  have hne12 : ξ₁ ≠ ξ₂ := by
    intro heq12
    have hopt1 := mdStep_firstOrderOpt haP haP hα0 hα_le hγpos A A 1 ξ₁ u hu_mem
    have hstep1 : mdStep A A a a 1 (1 / 4) γ ξ₁ = ξ₁ := by
      simpa only [ξ₁, ξ₂, mdIterate_succ] using heq12.symm
    rw [hstep1, sub_self, add_zero, hgrad0, real_inner_smul_left] at hopt1
    have hinner1 : 0 ≤ ⟪gradNegEntropy ξ₁, u - ξ₁⟫ := by nlinarith [hγpos, hopt1]
    have horth1 : ⟪gradNegEntropy u, u - ξ₁⟫ = 0 := by
      have h := hu_orth ξ₁ (feasibleCAlphaPos_subset_feasibleCAlpha a a (1 / 4) hξ₁)
      rw [show u - ξ₁ = -(ξ₁ - u) by abel, inner_neg_right, h, neg_zero]
    have hsym1 : klDiv ξ₁ u + klDiv u ξ₁ ≤ 0 := by
      rw [symKL_eq_inner_gradNegEntropy]
      have : ⟪gradNegEntropy ξ₁ - gradNegEntropy u, ξ₁ - u⟫ =
          -⟪gradNegEntropy ξ₁, u - ξ₁⟫ + ⟪gradNegEntropy u, u - ξ₁⟫ := by
        rw [show u - ξ₁ = -(ξ₁ - u) by abel, inner_neg_right, inner_neg_right, inner_sub_left]
        ring
      linarith
    have hξ₁_eq_u : ξ₁ = u := by
      have hnorm := norm_sq_le_symKL haS haS hξ₁ hu_pos
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (ξ₁ - u)]))
    let ξ₀' : LowRankFactor (Fin 1) (Fin 1) (Fin 2) := (2 : ℝ) • u - ξ₀
    have hξ₀'_mem : ξ₀' ∈ feasibleCAlpha a a (1 / 4) := by
      rw [mem_feasibleCAlpha_iff, mem_feasibleC_iff]
      refine ⟨⟨fun _ k ↦ ?_, fun _ k ↦ ?_, fun k ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_,
          fun k ↦ by simp [ξ₀', u, ξ₀, a], fun k ↦ by simp [ξ₀', u, ξ₀, a]⟩, fun k ↦ ?_⟩
      all_goals try (fin_cases k <;> simp [ξ₀', u, ξ₀, g₀, uniformFactor_Q, uniformFactor_R,
        uniformFactor_g, a] <;> norm_num)
      all_goals simp [ξ₀', u, ξ₀, g₀, uniformFactor_Q, uniformFactor_R,
        a, Fin.sum_univ_two]; norm_num
    have hstep0 : mdStep A A a a 1 (1 / 4) γ ξ₀ = u := by
      simpa only [ξ₁, mdIterate_succ, mdIterate_zero] using hξ₁_eq_u
    have hopt0a := mdStep_firstOrderOpt haP haP hα0 hα_le hγpos A A 1 ξ₀ ξ₀
      (feasibleCAlphaPos_subset_feasibleCAlpha a a (1 / 4) hξ₀)
    have hopt0b := mdStep_firstOrderOpt haP haP hα0 hα_le hγpos A A 1 ξ₀ ξ₀' hξ₀'_mem
    rw [hstep0, hgrad0] at hopt0a hopt0b
    have hdiff_opp : ξ₀' - u = -(ξ₀ - u) := by
      dsimp only [ξ₀']; rw [two_smul]; abel
    rw [hdiff_opp, inner_neg_right] at hopt0b
    have hzero_inner :
        ⟪γ • gradNegEntropy ξ₀ + (gradNegEntropy u - gradNegEntropy ξ₀), ξ₀ - u⟫ = 0 := by
      linarith
    have horth0 := hu_orth ξ₀ (feasibleCAlphaPos_subset_feasibleCAlpha a a (1 / 4) hξ₀)
    have hcoeff :
        ⟪γ • gradNegEntropy ξ₀ + (gradNegEntropy u - gradNegEntropy ξ₀), ξ₀ - u⟫ =
          (γ - 1) * (klDiv ξ₀ u + klDiv u ξ₀) := by
      rw [symKL_eq_inner_gradNegEntropy, inner_add_left, real_inner_smul_left, inner_sub_left,
        inner_sub_left, horth0]
      ring
    rw [hcoeff] at hzero_inner
    have hkl0 : klDiv ξ₀ u + klDiv u ξ₀ = 0 := by
      rcases mul_eq_zero.mp hzero_inner with hγ1 | hkl
      · rw [hγval] at hγ1; norm_num at hγ1
      · exact hkl
    have hξ₀_eq_u : ξ₀ = u := by
      have hnorm := norm_sq_le_symKL haS haS hξ₀ hu_pos
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (ξ₀ - u)]))
    have hg0 : ξ₀.g 0 = u.g 0 := by rw [hξ₀_eq_u]
    simp only [ξ₀, g₀, u, uniformFactor_g, Fintype.card_fin, Nat.cast_ofNat,
      Matrix.cons_val_zero] at hg0
    norm_num at hg0
  rw [mdCriterion_eq, ← klDiv_eq_bregmanDiv, ← klDiv_eq_bregmanDiv]
  have hnorm_pos : 0 < ‖ξ₁ - ξ₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne12))
  have hsym_pos : 0 < klDiv ξ₁ ξ₂ + klDiv ξ₂ ξ₁ :=
    lt_of_lt_of_le hnorm_pos (norm_sq_le_symKL haS haS hξ₁ hξ₂)
  exact mul_pos (sq_pos_of_pos (inv_pos.mpr hγpos)) hsym_pos

/-- **Intended-domain joint non-vacuity witness**:
concrete non-degenerate 2-point metric spaces (`A = [[0, 1], [1, 0]]`, `B = [[0, 2], [2, 0]]`,
non-uniform `a, b ∈ PosSimplex`, `α = 1/4 ≤ 1/2`, `ε = 1/10 ≥ 0`, non-uniform
`ξ₀ ∈ 𝒞₊(a, b, r, α)`, `N = 2`) jointly satisfying every hypothesis of Propositions 1, 2, 4, and 5
with strictly positive `L_α` and `L_{ε,α}`. -/
theorem joint_nonvacuity_witness :
    ∃ (a : Fin 2 → ℝ) (b : Fin 2 → ℝ) (ε α : ℝ) (N : ℕ)
      (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ)
      (ξ₀ : LowRankFactor (Fin 2) (Fin 2) (Fin 2)),
      a ∈ PosSimplex (Fin 2) ∧ b ∈ PosSimplex (Fin 2) ∧
      0 ≤ ε ∧ 0 < α ∧ α ≤ 1 / (Fintype.card (Fin 2) : ℝ) ∧ 1 ≤ N ∧
      A.IsSymm ∧ B.IsSymm ∧
      0 < lAlpha A B α ∧ 0 < lEpsAlpha A B ε α ∧
      ξ₀ ∈ feasibleCAlphaPos a b α ∧ ξ₀ ≠ uniformFactor a b := by
  let a : Fin 2 → ℝ := ![2 / 5, 3 / 5]
  let b : Fin 2 → ℝ := ![3 / 5, 2 / 5]
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 2; 2, 0]
  let Q₀ : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 5, 1 / 5; 2 / 5, 1 / 5]
  let R₀ : Matrix (Fin 2) (Fin 2) ℝ := !![2 / 5, 1 / 5; 1 / 5, 1 / 5]
  let g₀ : Fin 2 → ℝ := ![3 / 5, 2 / 5]
  let ξ₀ : LowRankFactor (Fin 2) (Fin 2) (Fin 2) := ⟨Q₀, R₀, g₀⟩
  have hApos : 0 < spectralNorm A := by
    let v : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    have hv : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [v]
      nlinarith [norm_nonneg v]
    have hAv : ‖(Matrix.toEuclideanLin A) v‖ = 1 := by
      have hsq : ‖(Matrix.toEuclideanLin A) v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, A, v]
      nlinarith [norm_nonneg ((Matrix.toEuclideanLin A) v)]
    have hle : ‖(Matrix.toEuclideanLin A) v‖ ≤ spectralNorm A * ‖v‖ := by
      rw [spectralNorm_eq]
      exact ContinuousLinearMap.le_opNorm
        (Matrix.toEuclideanLin A).toContinuousLinearMap v
    rw [hv, hAv, mul_one] at hle
    linarith
  have hBpos : 0 < spectralNorm B := by
    let v : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    have hv : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [v]
      nlinarith [norm_nonneg v]
    have hBv : ‖(Matrix.toEuclideanLin B) v‖ = 2 := by
      have hsq : ‖(Matrix.toEuclideanLin B) v‖ ^ 2 = 4 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, B, v]
        norm_num
      nlinarith [norm_nonneg ((Matrix.toEuclideanLin B) v)]
    have hle : ‖(Matrix.toEuclideanLin B) v‖ ≤ spectralNorm B * ‖v‖ := by
      rw [spectralNorm_eq]
      exact ContinuousLinearMap.le_opNorm
        (Matrix.toEuclideanLin B).toContinuousLinearMap v
    rw [hv, hBv, mul_one] at hle
    linarith
  have hLα : 0 < lAlpha A B (1 / 4) := by
    rw [lAlpha_eq]; positivity
  have hLεα : 0 < lEpsAlpha A B (1 / 10) (1 / 4) := by
    rw [lEpsAlpha_eq]; positivity
  refine ⟨a, b, 1 / 10, 1 / 4, 2, A, B, ξ₀, ?_, ?_, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_, hLα, hLεα, ?_, ?_⟩
  · rw [mem_posSimplex_iff]
    refine ⟨fun i ↦ ?_, by simp [a, Fin.sum_univ_two]; norm_num⟩
    fin_cases i <;> norm_num [a]
  · rw [mem_posSimplex_iff]
    refine ⟨fun j ↦ ?_, by simp [b, Fin.sum_univ_two]; norm_num⟩
    fin_cases j <;> norm_num [b]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  · rw [mem_feasibleCAlphaPos_iff, mem_feasibleCAlpha_iff, mem_feasibleC_iff]
    refine ⟨⟨⟨fun i k ↦ ?_, fun j k ↦ ?_, fun k ↦ ?_, fun i ↦ ?_, fun j ↦ ?_,
        fun k ↦ ?_, fun k ↦ ?_⟩, fun k ↦ ?_⟩, fun i k ↦ ?_, fun j k ↦ ?_⟩
    all_goals try (fin_cases i <;> fin_cases k <;> norm_num [ξ₀, Q₀])
    all_goals try (fin_cases j <;> fin_cases k <;> norm_num [ξ₀, R₀])
    all_goals try (fin_cases k <;> simp [ξ₀, Q₀, R₀, g₀, Fin.sum_univ_two] <;> norm_num)
    all_goals try (fin_cases i <;> simp [ξ₀, Q₀, a, Fin.sum_univ_two] <;> norm_num)
    fin_cases j <;> simp [ξ₀, R₀, b, Fin.sum_univ_two] <;> norm_num
  · intro heq
    have hg0 : ξ₀.g (0 : Fin 2) = (uniformFactor (r := Fin 2) a b).g 0 := by rw [heq]
    simp only [ξ₀, g₀, uniformFactor_g, Fintype.card_fin, Nat.cast_ofNat,
      Matrix.cons_val_zero] at hg0
    norm_num at hg0

end CounterexamplesAndWitnesses

end Papers.arxiv_2106_01128

end
