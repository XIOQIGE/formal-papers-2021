module

public import Papers.arxiv_2108_12142.Approximation
public import Papers.arxiv_2108_12142.Convergence

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gehui Xu, Guanpu Chen, Hongsheng Qi,
   Yiguang Hong, "Efficient algorithm for approximating Nash equilibrium of distributed
   aggregative games", arXiv:2108.12142, https://arxiv.org/abs/2108.12142. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Section 4 (Part 3): Ellipsoid Curvature and Perturbation Bounds

Formalizes ellipsoid outer-ball support and the perturbation
vector-field bounds (`\label{e12}`, Appendix B `\label{a13}`) of
`arXiv:2108.12142` (`eps_NE.tex`), inside `namespace Papers.arxiv_2108_12142` under standard
Lean axioms:

1. **Ellipsoid outer-ball curvature**:
   `hasOuterBallSupport_aggEllipsoid`.
2. **Perturbation vector-field bounds and flat-boundary counterexample**:
   `norm_aggPerturbationTerm_le_of_proj_diff`, `norm_aggPerturbationTerm_le_aggErrorBoundDelta`,
   `norm_aggPerturbationTerm_le_aggErrorBoundDelta_hausdorffDist`,
   `norm_aggPerturbationTerm_le_on_closedBall`, and
   `counterexample_lemma_t3_without_outerBallSupport`.

## Main declarations

- `hasOuterBallSupport_aggEllipsoid`, `mul_hausdorffDist_le_two_of_hasOuterBallSupport`.
- `norm_aggPerturbationTerm_le_of_proj_diff`,
  `norm_aggPerturbationTerm_le_aggErrorBoundDelta`,
  `norm_aggPerturbationTerm_le_aggErrorBoundDelta_hausdorffDist`,
  `norm_aggPerturbationTerm_le_on_closedBall`,
  `counterexample_lemma_t3_without_outerBallSupport`.

## Source correspondence

Anchored to `eps_NE.tex` (`arXiv:2108.12142`, Section 4 and
Appendix B):
- `\label{s22}`, `\label{a13}`: `hasOuterBallSupport_aggEllipsoid`.
- `\label{e12}`, `\label{a13}`:
  `norm_aggPerturbationTerm_le_of_proj_diff`,
  `norm_aggPerturbationTerm_le_aggErrorBoundDelta`,
  `norm_aggPerturbationTerm_le_aggErrorBoundDelta_hausdorffDist`,
  `norm_aggPerturbationTerm_le_on_closedBall`,
  `counterexample_lemma_t3_without_outerBallSupport`.

## Formalization Notes

- Statement discrepancy in `\label{t3}` / `\label{e24}` and Appendix B `\label{a13}`
  (`arXiv:2108.12142`, Section 4): a uniform-in-state arccos bound `‖e(z)‖ ≤ δ(H)` depending only
  on constructive curvatures `ν_i > 0` of `Ω_i` requires uniform outer-ball support
  `Convex.HasOuterBallSupport (ν i) (Ω i)`. On flat-faceted domains such as `[0, 1]²` (`N = 2,
  n = 2, M = 2`), `counterexample_lemma_t3_without_outerBallSupport` constructs a fixed game
  satisfying Standing Assumption 1 and inscribed polytopes at Hausdorff distance at most `η` whose
  perturbation norm `‖e(z)‖` on `aggInvariantSet Ω` stays bounded below by `1 / 2` as `η → 0⁺`.
  Under `Convex.HasOuterBallSupport`, `\label{e24}` holds globally for `z.fst ∈ piLpStrategySet Ω`
  (`norm_aggPerturbationTerm_le_aggErrorBoundDelta`), while on any bounded neighborhood around
  `z*(Ω)` the `O(√H)` bound `norm_aggPerturbationTerm_le_on_closedBall` holds unconditionally.
-/

public section

namespace Papers.arxiv_2108_12142

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

/-! ### 1. Outer-Ball Curvature of Axis-Aligned Ellipsoids -/

section EllipsoidCurvature

/-- Every axis-aligned ellipsoid `aggEllipsoid c v` in `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`) with
strictly positive semiaxes `0 < v j` satisfies `Convex.HasOuterBallSupport (v_min / v_max ^ 2)`,
where `v_min = min_j v_j` and `v_max = max_j v_j`. -/
theorem hasOuterBallSupport_aggEllipsoid {n : ℕ} (hn : 1 ≤ n)
    (c v : EuclideanSpace ℝ (Fin n)) (hv : ∀ j, 0 < v j) :
    let v_min := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun j ↦ v j)
    let v_max := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun j ↦ v j)
    Convex.HasOuterBallSupport (v_min / v_max ^ 2) (aggEllipsoid c v) := by
  intro v_min v_max
  have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  have hv_min_pos : 0 < v_min := (Finset.lt_inf'_iff hne_fin).mpr fun j _ ↦ hv j
  have hv_min_le : ∀ j, v_min ≤ v j := fun j ↦ Finset.inf'_le (fun k ↦ v k) (Finset.mem_univ j)
  have hv_le_max : ∀ j, v j ≤ v_max := fun j ↦ Finset.le_sup' (fun k ↦ v k) (Finset.mem_univ j)
  have hv_max_pos : 0 < v_max := (hv ⟨0, hn⟩).trans_le (hv_le_max ⟨0, hn⟩)
  have hν_pos : 0 < v_min / v_max ^ 2 := div_pos hv_min_pos (sq_pos_of_pos hv_max_pos)
  rw [Convex.hasOuterBallSupport_iff]
  refine ⟨hν_pos, fun x hx u hu hsupp y hy ↦ ?_⟩
  rw [mem_aggEllipsoid_iff] at hx hy
  have hu_sum : ∑ j : Fin n, (u j) ^ 2 = 1 := by
    have h1 : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
    rwa [EuclideanSpace.norm_sq_eq, Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.norm_eq_abs, sq_abs]] at h1
  set S_sq : ℝ := ∑ j : Fin n, (v j * u j) ^ 2
  have hS_sq_ge : v_min ^ 2 ≤ S_sq := by
    calc v_min ^ 2 = v_min ^ 2 * ∑ j : Fin n, (u j) ^ 2 := by rw [hu_sum, mul_one]
      _ = ∑ j : Fin n, v_min ^ 2 * (u j) ^ 2 := Finset.mul_sum ..
      _ ≤ ∑ j : Fin n, (v j * u j) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hv_min_pos.le (hv_min_le j) 2) (sq_nonneg _)
  set S : ℝ := Real.sqrt S_sq
  have hS_ge : v_min ≤ S := Real.le_sqrt_of_sq_le hS_sq_ge
  have hS_pos : 0 < S := hv_min_pos.trans_le hS_ge
  have hS_sq : S ^ 2 = S_sq := Real.sq_sqrt (le_trans (by positivity) hS_sq_ge)
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ c j + (v j) ^ 2 * u j / S
  have hw_mem : w ∈ aggEllipsoid c v := by
    rw [mem_aggEllipsoid_iff]
    have hsum : (∑ j : Fin n, (w j - c j) ^ 2 / (v j) ^ 2) = S_sq / S ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hvj : v j ≠ 0 := (hv j).ne'
      simp only [w, add_sub_cancel_left]
      field_simp [hvj, hS_pos.ne']
    rw [hsum, ← hS_sq, div_self (pow_ne_zero 2 hS_pos.ne')]
  have hS_le_inner : S ≤ ∑ j : Fin n, u j * (x j - c j) := by
    have h0 : ⟪u, (w - c) - (x - c)⟫ ≤ 0 := by rw [sub_sub_sub_cancel_right]; exact hsupp w hw_mem
    rw [inner_sub_right] at h0
    have hwc : ⟪u, w - c⟫ = S := by
      rw [PiLp.inner_apply]
      have hterm : (∑ j : Fin n, ⟪u j, (w - c) j⟫) = S_sq / S := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [w, PiLp.sub_apply, add_sub_cancel_left, RCLike.inner_apply, conj_trivial]; ring
      rw [hterm, ← hS_sq, sq, mul_div_cancel_right₀ S hS_pos.ne']
    have hxc : ⟪u, x - c⟫ = ∑ j : Fin n, u j * (x j - c j) := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    linarith
  set Q : ℝ := ∑ j : Fin n, ((x j - c j) / v j - v j * u j / S) ^ 2
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hQ_expand : Q = (∑ j : Fin n, (x j - c j) ^ 2 / (v j) ^ 2) -
      (2 / S) * (∑ j : Fin n, u j * (x j - c j)) + 1 := by
    have hterm : ∀ j : Fin n, ((x j - c j) / v j - v j * u j / S) ^ 2 =
        (x j - c j) ^ 2 / (v j) ^ 2 - (2 / S) * (u j * (x j - c j)) +
          (v j * u j) ^ 2 / S ^ 2 := fun j ↦ by
      have hvj : v j ≠ 0 := (hv j).ne'
      field_simp [hvj, hS_pos.ne']; ring
    dsimp only [Q]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_div]
    have h1 : S_sq / S ^ 2 = 1 := by rw [← hS_sq, div_self (pow_ne_zero 2 hS_pos.ne')]
    rw [h1]
  have h2_le : 2 ≤ (2 / S) * ∑ j : Fin n, u j * (x j - c j) := by
    have hmul := mul_le_mul_of_nonneg_left hS_le_inner (by positivity : 0 ≤ 2 / S)
    rwa [div_mul_cancel₀ 2 hS_pos.ne'] at hmul
  have hQ_eq : Q = 0 := le_antisymm (by linarith [hQ_expand, hx, h2_le]) hQ_nn
  have hx_on_bdry : ∑ j : Fin n, (x j - c j) ^ 2 / (v j) ^ 2 = 1 :=
    le_antisymm hx (by linarith [hQ_expand, hQ_nn, h2_le])
  have hu_coord : ∀ j : Fin n, u j = S * (x j - c j) / (v j) ^ 2 := fun j ↦ by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hQ_eq j
      (Finset.mem_univ j)
    have hlin : (x j - c j) / v j - v j * u j / S = 0 := sq_eq_zero_iff.mp h0
    have hvj : v j ≠ 0 := (hv j).ne'
    field_simp [hvj, hS_pos.ne'] at hlin ⊢; linarith
  have hinner_xy : (v_min / (2 * v_max ^ 2)) * ‖x - y‖ ^ 2 ≤ ⟪u, x - y⟫ := by
    have heq_in : ⟪u, x - y⟫ = (S / 2) * ((∑ j : Fin n, (x j - y j) ^ 2 / (v j) ^ 2) +
        (∑ j : Fin n, (x j - c j) ^ 2 / (v j) ^ 2) -
        (∑ j : Fin n, (y j - c j) ^ 2 / (v j) ^ 2)) := by
      rw [PiLp.inner_apply]
      have hterm : ∀ j : Fin n, ⟪u j, (x - y) j⟫ =
          (S / 2) * ((x j - y j) ^ 2 / (v j) ^ 2 + (x j - c j) ^ 2 / (v j) ^ 2 -
            (y j - c j) ^ 2 / (v j) ^ 2) := fun j ↦ by
        simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, hu_coord j]
        have hvj : (v j) ^ 2 ≠ 0 := pow_ne_zero 2 (hv j).ne'
        field_simp [hvj]; ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hsum_xy : ‖x - y‖ ^ 2 / v_max ^ 2 ≤ ∑ j : Fin n, (x j - y j) ^ 2 / (v j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_div]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos (hv j))
        (pow_le_pow_left₀ (hv j).le (hv_le_max j) 2)
    have hge1 : (S / 2) * (∑ j : Fin n, (x j - y j) ^ 2 / (v j) ^ 2) ≤ ⟪u, x - y⟫ := by
      rw [heq_in]; nlinarith [hS_pos, hx_on_bdry, hy]
    calc (v_min / (2 * v_max ^ 2)) * ‖x - y‖ ^ 2
        = (v_min / 2) * (‖x - y‖ ^ 2 / v_max ^ 2) := by ring
      _ ≤ (S / 2) * (∑ j : Fin n, (x j - y j) ^ 2 / (v j) ^ 2) :=
          mul_le_mul (by linarith) hsum_xy (by positivity) (by positivity)
      _ ≤ ⟪u, x - y⟫ := hge1
  set R : ℝ := (v_min / v_max ^ 2)⁻¹
  have hR_pos : 0 < R := inv_pos.mpr hν_pos
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine le_of_sq_le_sq ?_ hR_pos.le
  have hsplit : y - (x - R • u) = (y - x) + R • u := by abel
  have hexp : ‖(y - x) + R • u‖ ^ 2 = ‖x - y‖ ^ 2 - 2 * R * ⟪u, x - y⟫ + R ^ 2 := by
    rw [norm_add_sq_real, norm_sub_rev y x, real_inner_smul_right,
      show y - x = -(x - y) by abel, inner_neg_left, real_inner_comm (x - y) u,
      norm_smul, Real.norm_of_nonneg hR_pos.le, hu, mul_one]
    ring
  have h2R : ‖x - y‖ ^ 2 ≤ 2 * R * ⟪u, x - y⟫ := by
    have hmul := mul_le_mul_of_nonneg_left hinner_xy (by positivity : 0 ≤ 2 * R)
    have hcancel : 2 * R * ((v_min / (2 * v_max ^ 2)) * ‖x - y‖ ^ 2) = ‖x - y‖ ^ 2 := by
      dsimp only [R]; field_simp [hv_min_pos.ne', hv_max_pos.ne']
    linarith
  rw [hsplit, hexp]; linarith

end EllipsoidCurvature

/-! ### 2. Perturbation Vector-Field Bounds and Flat-Boundary Counterexample -/

section PerturbationVectorField

private lemma norm_withLp_le_add {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] (z : WithLp 2 (E₁ × E₂)) : ‖z‖ ≤ ‖z.fst‖ + ‖z.snd‖ := by
  have := WithLp.prod_norm_sq_eq_of_L2 z
  nlinarith [norm_nonneg z, norm_nonneg z.fst, norm_nonneg z.snd]

private lemma norm_fst_le_withLp {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] (z : WithLp 2 (E₁ × E₂)) : ‖z.fst‖ ≤ ‖z‖ := by
  have := WithLp.prod_norm_sq_eq_of_L2 z
  nlinarith [sq_nonneg ‖z.snd‖, norm_nonneg z.fst, norm_nonneg z]

private lemma norm_snd_le_withLp {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] (z : WithLp 2 (E₁ × E₂)) : ‖z.snd‖ ≤ ‖z‖ := by
  have := WithLp.prod_norm_sq_eq_of_L2 z
  nlinarith [sq_nonneg ‖z.fst‖, norm_nonneg z.snd, norm_nonneg z]

private lemma aggConsensusFDerivDiff_sub {N n M : ℕ}
    (q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M))
    (x v₁ v₂ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) :
    aggConsensusFDerivDiff q x v₁ - aggConsensusFDerivDiff q x v₂ =
      aggConsensusFDerivDiff q x (v₁ - v₂) := by
  ext i k
  simp only [PiLp.sub_apply, aggConsensusFDerivDiff_apply, map_sub, Finset.sum_sub_distrib,
    smul_sub]
  abel

section PerturbationBounds

variable {N n M : ℕ} {Ω D : Fin N → Set (EuclideanSpace ℝ (Fin n))}
  {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ}
  {q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M)}
  {A : Matrix (Fin N) (Fin N) ℝ} {ς : Fin N → ℝ} {κ c₁ c₂ c₃ : ℝ}

/-- Pointwise norm bound on `aggPerturbationTerm` in terms of the projection discrepancy
`‖Π_D(w) - Π_Ω(w)‖` at the step query vector `w = x - β₁ U(x, 1_N ⊗ Q(x) + σ)`. -/
theorem norm_aggPerturbationTerm_le_of_proj_diff
    (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃)
    (hD_sub : ∀ i, D i ⊆ Ω i) (hD_ne : ∀ i, (D i).Nonempty)
    (hD_comp : ∀ i, IsCompact (D i)) (hD_conv : ∀ i, Convex ℝ (D i))
    (β₁ β₂ : ℝ)
    {z : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))}
    (hz : z.fst ∈ GameTheory.piLpStrategySet Ω) :
    let pD := GameTheory.hilbertProjection (GameTheory.piLpStrategySet D)
      (GameTheory.nonempty_piLpStrategySet hD_ne)
      (GameTheory.isComplete_piLpStrategySet_of_isComplete fun i ↦ (hD_comp i).isComplete)
      (GameTheory.convex_piLpStrategySet hD_conv)
    let pΩ := GameTheory.hilbertProjection (GameTheory.piLpStrategySet Ω)
      (GameTheory.nonempty_piLpStrategySet h.hΩ_ne)
      (GameTheory.isComplete_piLpStrategySet_of_isComplete fun i ↦ (h.hΩ_comp i).isComplete)
      (GameTheory.convex_piLpStrategySet h.hΩ_conv)
    let w := z.fst - β₁ • aggExtendedMap f q z.fst (aggConsensusVec (aggTerm q z.fst) + z.snd)
    ‖aggPerturbationTerm D Ω hD_ne (fun i ↦ (hD_comp i).isComplete) hD_conv
        h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv f q A β₁ β₂ z‖ ≤
      (1 + c₃) * ‖pD w - pΩ w‖ := by
  intro pD pΩ w
  set e := aggPerturbationTerm D Ω hD_ne (fun i ↦ (hD_comp i).isComplete) hD_conv
    h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv f q A β₁ β₂ z
  set dp := pD w - pΩ w
  have he_fst : e.fst = dp := by
    dsimp only [e, dp, pD, pΩ, w]
    rw [aggPerturbationTerm_def, WithLp.sub_fst, aggSystemRHS_fst, aggSystemRHS_fst,
      aggStepX_def, aggStepX_def]; abel
  have he_snd : e.snd = aggConsensusFDerivDiff q z.fst dp := by
    dsimp only [e]
    rw [aggPerturbationTerm_def, WithLp.sub_snd, aggSystemRHS_snd, aggSystemRHS_snd]
    have hcancel : ((-β₂) • aggOutLaplacianAction A z.snd +
          aggConsensusFDerivDiff q z.fst
            (aggStepX D hD_ne (fun i ↦ (hD_comp i).isComplete) hD_conv f q β₁ z.fst
              (aggConsensusVec (aggTerm q z.fst) + z.snd))) -
        ((-β₂) • aggOutLaplacianAction A z.snd +
          aggConsensusFDerivDiff q z.fst
            (aggStepX Ω h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv f q β₁ z.fst
              (aggConsensusVec (aggTerm q z.fst) + z.snd))) =
        aggConsensusFDerivDiff q z.fst
          (aggStepX D hD_ne (fun i ↦ (hD_comp i).isComplete) hD_conv f q β₁ z.fst
            (aggConsensusVec (aggTerm q z.fst) + z.snd) -
           aggStepX Ω h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv f q β₁ z.fst
            (aggConsensusVec (aggTerm q z.fst) + z.snd)) := by
      rw [← aggConsensusFDerivDiff_sub]; abel
    rw [hcancel]; congr 1
    rw [aggStepX_def, aggStepX_def]; dsimp only [dp, pD, pΩ, w]; abel
  have hpD_mem : pD w ∈ GameTheory.piLpStrategySet D :=
    GameTheory.hilbertProjection_mem _ _ _ _ w
  have hpΩ_mem : pΩ w ∈ GameTheory.piLpStrategySet Ω :=
    GameTheory.hilbertProjection_mem _ _ _ _ w
  have hsnd_le : ‖e.snd‖ ≤ c₃ * ‖dp‖ := by
    rw [he_snd, aggConsensusFDerivDiff_def]
    refine (norm_sub_aggConsensusVec_mean_le _).trans <|
      le_of_sq_le_sq ?_ (mul_nonneg h.hc₃_pos.le (norm_nonneg dp))
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdir := norm_fderiv_sub_sub_le_of_lipschitzOn_convex (h.hΩ_conv i) (h.hq_c1 i)
      (hz i) (hD_sub i (hpD_mem i)) (hpΩ_mem i) (h.hq_lip i)
    simpa only [PiLp.toLp_apply, dp, PiLp.sub_apply, mul_pow] using
      pow_le_pow_left₀ (norm_nonneg _) hdir 2
  calc ‖e‖ ≤ ‖e.fst‖ + ‖e.snd‖ := norm_withLp_le_add e
    _ ≤ ‖dp‖ + c₃ * ‖dp‖ := by rw [he_fst]; exact add_le_add le_rfl hsnd_le
    _ = (1 + c₃) * ‖dp‖ := by ring

/-- Global arccos perturbation bound `‖aggPerturbationTerm ... z‖ ≤ aggErrorBoundDelta c₃ ν h_dist`
under uniform outer-ball support `Convex.HasOuterBallSupport (ν i) (Ω i)` and Hausdorff bounds
`Metric.hausdorffDist (D i) (Ω i) ≤ h_dist i` with `0 ≤ h_dist i` and `ν i * h_dist i ≤ 2`. -/
theorem norm_aggPerturbationTerm_le_aggErrorBoundDelta
    (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃)
    {ν h_dist : Fin N → ℝ} (hobs : ∀ i, Convex.HasOuterBallSupport (ν i) (Ω i))
    (hD_sub : ∀ i, D i ⊆ Ω i) (hD_ne : ∀ i, (D i).Nonempty)
    (hD_comp : ∀ i, IsCompact (D i)) (hD_conv : ∀ i, Convex ℝ (D i))
    (hH : ∀ i, Metric.hausdorffDist (D i) (Ω i) ≤ h_dist i)
    (hh_nn : ∀ i, 0 ≤ h_dist i) (hνh : ∀ i, ν i * h_dist i ≤ 2)
    (β₁ β₂ : ℝ)
    {z : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))}
    (hz : z.fst ∈ GameTheory.piLpStrategySet Ω) :
    ‖aggPerturbationTerm D Ω hD_ne (fun i ↦ (hD_comp i).isComplete) hD_conv
        h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv f q A β₁ β₂ z‖ ≤
      aggErrorBoundDelta c₃ ν h_dist := by
  have hbase := norm_aggPerturbationTerm_le_of_proj_diff h hD_sub hD_ne hD_comp hD_conv β₁ β₂ hz
  dsimp only at hbase
  set w := z.fst - β₁ • aggExtendedMap f q z.fst (aggConsensusVec (aggTerm q z.fst) + z.snd)
  set pD := GameTheory.hilbertProjection (GameTheory.piLpStrategySet D)
    (GameTheory.nonempty_piLpStrategySet hD_ne)
    (GameTheory.isComplete_piLpStrategySet_of_isComplete fun i ↦ (hD_comp i).isComplete)
    (GameTheory.convex_piLpStrategySet hD_conv)
  set pΩ := GameTheory.hilbertProjection (GameTheory.piLpStrategySet Ω)
    (GameTheory.nonempty_piLpStrategySet h.hΩ_ne)
    (GameTheory.isComplete_piLpStrategySet_of_isComplete fun i ↦ (h.hΩ_comp i).isComplete)
    (GameTheory.convex_piLpStrategySet h.hΩ_conv)
  have hproj_le : ‖pD w - pΩ w‖ ≤ Real.sqrt
      (∑ i : Fin N, ((2 / ν i) * Real.arccos (1 - ν i * h_dist i) + h_dist i) ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [PiLp.sub_apply,
      GameTheory.hilbertProjection_piLpStrategySet_apply_of_isComplete hD_ne
        (fun j ↦ (hD_comp j).isComplete) hD_conv w i,
      GameTheory.hilbertProjection_piLpStrategySet_apply_of_isComplete h.hΩ_ne
        (fun j ↦ (h.hΩ_comp j).isComplete) h.hΩ_conv w i,
      norm_sub_rev]
    have hfin : Metric.hausdorffEDist (D i) (Ω i) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hD_ne i) (h.hΩ_ne i)
        (hD_comp i).isBounded (h.hΩ_comp i).isBounded
    exact pow_le_pow_left₀ (norm_nonneg _)
      (Convex.norm_hilbertProjection_sub_le_arccos_of_hasOuterBallSupport (hobs i)
        (h.hΩ_ne i) (h.hΩ_comp i).isComplete (h.hΩ_conv i) (hD_ne i) (hD_comp i).isComplete
        (hD_conv i) (hD_sub i) hfin (hH i) (hh_nn i) (hνh i) (w i)) 2
  rw [aggErrorBoundDelta_def]
  exact hbase.trans (mul_le_mul_of_nonneg_left hproj_le (add_nonneg zero_le_one h.hc₃_pos.le))

/-- Under `Convex.HasOuterBallSupport ν Ω` in dimension `1 ≤ n`, every nonempty compact subset
`D ⊆ Ω` satisfies `ν * Metric.hausdorffDist D Ω ≤ 2`. -/
theorem mul_hausdorffDist_le_two_of_hasOuterBallSupport {n : ℕ} (hn : 1 ≤ n)
    {Ω D : Set (EuclideanSpace ℝ (Fin n))} {ν : ℝ}
    (hobs : Convex.HasOuterBallSupport ν Ω) (hΩ_ne : Ω.Nonempty) (hΩ_comp : IsCompact Ω)
    (hD_sub : D ⊆ Ω) (hD_ne : D.Nonempty) :
    ν * Metric.hausdorffDist D Ω ≤ 2 := by
  rcases Convex.hasOuterBallSupport_iff.mp hobs with ⟨hν_pos, hsupp_ball⟩
  let u₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have hu₀_norm : ‖u₀‖ = 1 := by simp [u₀]
  obtain ⟨x₀, hx₀, hmax⟩ := hΩ_comp.exists_isMaxOn hΩ_ne
    ((continuous_const.inner continuous_id : Continuous fun w ↦ ⟪u₀, w⟫).continuousOn)
  have hball : Ω ⊆ Metric.closedBall (x₀ - ν⁻¹ • u₀) ν⁻¹ :=
    hsupp_ball x₀ hx₀ u₀ hu₀_norm fun w hw ↦ by
      rw [inner_sub_right]; linarith [isMaxOn_iff.mp hmax w hw]
  obtain ⟨d₀, hd₀⟩ := hD_ne
  have hd_le : Metric.hausdorffDist D Ω ≤ 2 / ν := by
    refine Metric.hausdorffDist_le_of_mem_dist (by positivity)
      (fun x hx ↦ ⟨x, hD_sub hx, by rw [dist_self]; positivity⟩) fun y hy ↦ ⟨d₀, hd₀, ?_⟩
    have hy_c : dist y (x₀ - ν⁻¹ • u₀) ≤ ν⁻¹ := Metric.mem_closedBall.mp (hball hy)
    have hd_c : dist (x₀ - ν⁻¹ • u₀) d₀ ≤ ν⁻¹ := by
      rw [dist_comm]; exact Metric.mem_closedBall.mp (hball (hD_sub hd₀))
    calc dist y d₀ ≤ dist y (x₀ - ν⁻¹ • u₀) + dist (x₀ - ν⁻¹ • u₀) d₀ := dist_triangle ..
      _ ≤ ν⁻¹ + ν⁻¹ := add_le_add hy_c hd_c
      _ = 2 / ν := by ring
  exact (le_div_iff₀' hν_pos).mp hd_le

/-- Specialization of `norm_aggPerturbationTerm_le_aggErrorBoundDelta` to exact Hausdorff distances
`h_dist i = Metric.hausdorffDist (D i) (Ω i)` in dimension `1 ≤ n`. -/
theorem norm_aggPerturbationTerm_le_aggErrorBoundDelta_hausdorffDist (hn : 1 ≤ n)
    (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃)
    {ν : Fin N → ℝ} (hobs : ∀ i, Convex.HasOuterBallSupport (ν i) (Ω i))
    (hD_sub : ∀ i, D i ⊆ Ω i) (hD_ne : ∀ i, (D i).Nonempty)
    (hD_comp : ∀ i, IsCompact (D i)) (hD_conv : ∀ i, Convex ℝ (D i))
    (β₁ β₂ : ℝ)
    {z : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))}
    (hz : z.fst ∈ GameTheory.piLpStrategySet Ω) :
    ‖aggPerturbationTerm D Ω hD_ne (fun i ↦ (hD_comp i).isComplete) hD_conv
        h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv f q A β₁ β₂ z‖ ≤
      aggErrorBoundDelta c₃ ν (fun i ↦ Metric.hausdorffDist (D i) (Ω i)) :=
  norm_aggPerturbationTerm_le_aggErrorBoundDelta h hobs hD_sub hD_ne hD_comp hD_conv
    (fun _ ↦ le_rfl) (fun _ ↦ Metric.hausdorffDist_nonneg)
    (fun i ↦ mul_hausdorffDist_le_two_of_hasOuterBallSupport hn (hobs i) (h.hΩ_ne i)
      (h.hΩ_comp i) (hD_sub i) (hD_ne i)) β₁ β₂ hz

/-- Unconditional local `O(√H)` bound on `aggPerturbationTerm` over any closed ball around
`z*(Ω) = (x*(Ω), 0)` with `z.fst ∈ GameTheory.piLpStrategySet Ω`, without
`Convex.HasOuterBallSupport`. -/
theorem norm_aggPerturbationTerm_le_on_closedBall
    (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃)
    (hD_sub : ∀ i, D i ⊆ Ω i) (hD_ne : ∀ i, (D i).Nonempty)
    (hD_comp : ∀ i, IsCompact (D i)) (hD_conv : ∀ i, Convex ℝ (D i))
    {h_dist : Fin N → ℝ} (hH : ∀ i, Metric.hausdorffDist (D i) (Ω i) ≤ h_dist i)
    (β₁ β₂ : ℝ) {r : ℝ}
    {z : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M)))}
    (hz : z.fst ∈ GameTheory.piLpStrategySet Ω)
    (hz_ball : ‖z - WithLp.toLp 2
      (aggUniqueNE Ω h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv, 0)‖ ≤ r) :
    let xΩ := aggUniqueNE Ω h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv
    let H_norm := Real.sqrt (∑ i : Fin N, h_dist i ^ 2)
    let M_r := |β₁| * (‖aggPseudoGrad f q xΩ‖ + (c₁ + c₂ * c₃ + c₂) * r)
    ‖aggPerturbationTerm D Ω hD_ne (fun i ↦ (hD_comp i).isComplete) hD_conv
        h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv f q A β₁ β₂ z‖ ≤
      (1 + c₃) * (H_norm + Real.sqrt (M_r * H_norm)) := by
  intro xΩ H_norm M_r
  set zStar : WithLp 2 (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin M))) := WithLp.toLp 2 (xΩ, 0)
  have hzx_r : ‖z.fst - xΩ‖ ≤ r := by
    have h1 : ‖z.fst - xΩ‖ ≤ ‖z - zStar‖ := by
      simpa [zStar, WithLp.sub_fst] using norm_fst_le_withLp (z - zStar)
    exact h1.trans hz_ball
  have hzσ_r : ‖z.snd‖ ≤ r := by
    have h1 : ‖z.snd‖ ≤ ‖z - zStar‖ := by
      simpa [zStar, WithLp.sub_snd] using norm_snd_le_withLp (z - zStar)
    exact h1.trans hz_ball
  have hxΩ_mem : xΩ ∈ GameTheory.piLpStrategySet Ω :=
    (aggUniqueNE_isVI h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv).mem
  have hbase := norm_aggPerturbationTerm_le_of_proj_diff h hD_sub hD_ne hD_comp hD_conv β₁ β₂ hz
  dsimp only at hbase
  set w := z.fst - β₁ • aggExtendedMap f q z.fst (aggConsensusVec (aggTerm q z.fst) + z.snd)
  set pΩ := GameTheory.hilbertProjection (GameTheory.piLpStrategySet Ω)
    (GameTheory.nonempty_piLpStrategySet h.hΩ_ne)
    (GameTheory.isComplete_piLpStrategySet_of_isComplete fun i ↦ (h.hΩ_comp i).isComplete)
    (GameTheory.convex_piLpStrategySet h.hΩ_conv)
  have hfin : Metric.hausdorffEDist (GameTheory.piLpStrategySet D)
      (GameTheory.piLpStrategySet Ω) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (GameTheory.nonempty_piLpStrategySet hD_ne) (GameTheory.nonempty_piLpStrategySet h.hΩ_ne)
      (GameTheory.isCompact_piLpStrategySet hD_comp).isBounded
      (GameTheory.isCompact_piLpStrategySet h.hΩ_comp).isBounded
  have hproj := GameTheory.norm_hilbertProjection_sub_le_hausdorffDist_add_sqrt_of_subset
    (fun (x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))) hx ↦
      GameTheory.mem_piLpStrategySet_iff.mpr fun i ↦
        hD_sub i (GameTheory.mem_piLpStrategySet_iff.mp hx i)) hfin
    (GameTheory.nonempty_piLpStrategySet hD_ne)
    (GameTheory.isComplete_piLpStrategySet_of_isComplete fun i ↦ (hD_comp i).isComplete)
    (GameTheory.convex_piLpStrategySet hD_conv)
    (GameTheory.nonempty_piLpStrategySet h.hΩ_ne)
    (GameTheory.isComplete_piLpStrategySet_of_isComplete fun i ↦ (h.hΩ_comp i).isComplete)
    (GameTheory.convex_piLpStrategySet h.hΩ_conv) w
  have hH_prod : Metric.hausdorffDist (GameTheory.piLpStrategySet D)
      (GameTheory.piLpStrategySet Ω) ≤ H_norm :=
    hausdorffDist_piLpStrategySet_le hD_ne h.hΩ_ne (fun i ↦ (hD_comp i).isBounded)
      (fun i ↦ (h.hΩ_comp i).isBounded) hH
  have hw_pΩ : ‖w - pΩ w‖ ≤ M_r := by
    have hpyth := GameTheory.norm_sub_hilbertProjection_sq_add_le
      (GameTheory.nonempty_piLpStrategySet h.hΩ_ne)
      (GameTheory.isComplete_piLpStrategySet_of_isComplete fun i ↦ (h.hΩ_comp i).isComplete)
      (GameTheory.convex_piLpStrategySet h.hΩ_conv) w hz
    have hle_wz : ‖w - pΩ w‖ ≤ ‖w - z.fst‖ :=
      le_of_sq_le_sq (by nlinarith [sq_nonneg ‖z.fst - pΩ w‖]) (norm_nonneg _)
    have hw_sub : ‖w - z.fst‖ =
        |β₁| * ‖aggExtendedMap f q z.fst (aggConsensusVec (aggTerm q z.fst) + z.snd)‖ := by
      dsimp only [w]; rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]
    have hU_chain : aggPseudoGrad f q z.fst =
        aggExtendedMap f q z.fst (aggConsensusVec (aggTerm q z.fst)) :=
      (aggExtendedMap_aggConsensusVec (fun i ↦ (h.hf_c1 i).differentiable one_ne_zero _)
        (fun i ↦ (h.hq_c1 i).differentiable one_ne_zero _)).symm
    have hU_σ : ‖aggExtendedMap f q z.fst (aggConsensusVec (aggTerm q z.fst) + z.snd) -
        aggPseudoGrad f q z.fst‖ ≤ c₂ * ‖z.snd‖ := by
      have h0 := h.hU_lip_ζ z.fst hz
        (aggConsensusVec (aggTerm q z.fst) + z.snd) (aggConsensusVec (aggTerm q z.fst))
      rw [add_sub_cancel_left] at h0
      rwa [← hU_chain] at h0
    have hF_lip := norm_aggPseudoGrad_sub_le h hz hxΩ_mem
    have hU_tot : ‖aggExtendedMap f q z.fst (aggConsensusVec (aggTerm q z.fst) + z.snd)‖ ≤
        ‖aggPseudoGrad f q xΩ‖ + (c₁ + c₂ * c₃ + c₂) * r := by
      have htri1 := norm_add_le
        (aggExtendedMap f q z.fst (aggConsensusVec (aggTerm q z.fst) + z.snd) -
          aggPseudoGrad f q z.fst) (aggPseudoGrad f q z.fst)
      have htri2 := norm_add_le (aggPseudoGrad f q z.fst - aggPseudoGrad f q xΩ)
        (aggPseudoGrad f q xΩ)
      rw [sub_add_cancel] at htri1 htri2
      have h1 : (c₁ + c₂ * c₃) * ‖z.fst - xΩ‖ ≤ (c₁ + c₂ * c₃) * r :=
        mul_le_mul_of_nonneg_left hzx_r (add_nonneg h.hc₁_pos.le
          (mul_nonneg h.hc₂_pos.le h.hc₃_pos.le))
      have h2 : c₂ * ‖z.snd‖ ≤ c₂ * r := mul_le_mul_of_nonneg_left hzσ_r h.hc₂_pos.le
      linarith
    exact hle_wz.trans (hw_sub ▸ mul_le_mul_of_nonneg_left hU_tot (abs_nonneg β₁))
  have hMr_nn : 0 ≤ M_r := (norm_nonneg _).trans hw_pΩ
  have hsqrt_le : Real.sqrt (‖w - pΩ w‖ *
        Metric.hausdorffDist (GameTheory.piLpStrategySet D) (GameTheory.piLpStrategySet Ω)) ≤
      Real.sqrt (M_r * H_norm) :=
    Real.sqrt_le_sqrt (mul_le_mul hw_pΩ hH_prod Metric.hausdorffDist_nonneg hMr_nn)
  exact hbase.trans (mul_le_mul_of_nonneg_left (hproj.trans (add_le_add hH_prod hsqrt_le))
    (add_nonneg zero_le_one h.hc₃_pos.le))

end PerturbationBounds

section CounterexampleLemmaT3

private lemma isInscribedPolytope_slantedUnitSquareFinTwo {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    Convex.IsInscribedPolytope Convex.unitSquareFinTwo (Convex.slantedUnitSquareFinTwo η) := by
  classical
  let E := EuclideanSpace ℝ (Fin 2)
  let v₀₀ : E := WithLp.toLp 2 ![0, 0]
  let v₁₀ : E := WithLp.toLp 2 ![1, 0]
  let v₀₁ : E := WithLp.toLp 2 ![0, 1]
  let v₁₁ : E := WithLp.toLp 2 ![1, 1 - η]
  let S : Finset E := {v₀₀, v₁₀, v₀₁, v₁₁}
  have hv_mem : v₀₀ ∈ Convex.unitSquareFinTwo ∧ v₁₀ ∈ Convex.unitSquareFinTwo ∧
      v₀₁ ∈ Convex.unitSquareFinTwo ∧ v₁₁ ∈ Convex.unitSquareFinTwo := by
    refine ⟨Convex.mem_unitSquareFinTwo_iff.mpr (by simp [v₀₀]),
      Convex.mem_unitSquareFinTwo_iff.mpr (by simp [v₁₀]),
      Convex.mem_unitSquareFinTwo_iff.mpr (by simp [v₀₁]),
      Convex.mem_unitSquareFinTwo_iff.mpr ⟨by simp [v₁₁], by simp [v₁₁],
        by simp [v₁₁]; linarith, by simp [v₁₁]; linarith⟩⟩
  have hfront : ∀ p : E, p ∈ Convex.unitSquareFinTwo → (p 0 = 0 ∨ p 0 = 1) →
      p ∈ frontier Convex.unitSquareFinTwo := fun p hp hbd ↦ by
    refine ⟨subset_closure hp, fun hint ↦ ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    rcases hbd with hp0 | hp1
    · let q : E := WithLp.toLp 2 ![-(r / 2), p 1]
      have hq_dist : dist q p < r := by
        rw [dist_eq_norm]
        have hsq : ‖q - p‖ ^ 2 = (r / 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [E, q, hp0, Real.norm_eq_abs, abs_of_pos hr]
        nlinarith [norm_nonneg (q - p)]
      have hq0 : q.ofLp 0 = -(r / 2) := by simp [q]
      linarith [(Convex.mem_unitSquareFinTwo_iff.mp (hball hq_dist)).1]
    · let q : E := WithLp.toLp 2 ![1 + r / 2, p 1]
      have hq_dist : dist q p < r := by
        rw [dist_eq_norm]
        have hsq : ‖q - p‖ ^ 2 = (r / 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [E, q, hp1, Real.norm_eq_abs, abs_of_pos hr]
        nlinarith [norm_nonneg (q - p)]
      have hq0 : q.ofLp 0 = 1 + r / 2 := by simp [q]
      linarith [(Convex.mem_unitSquareFinTwo_iff.mp (hball hq_dist)).2.1]
  refine Convex.isInscribedPolytope_iff.mpr ⟨S, ⟨v₀₀, by simp [S]⟩, fun z hz ↦ ?_, ?_⟩
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, S] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hfront v₀₀ hv_mem.1 (Or.inl rfl)
    · exact hfront v₁₀ hv_mem.2.1 (Or.inr rfl)
    · exact hfront v₀₁ hv_mem.2.2.1 (Or.inl rfl)
    · exact hfront v₁₁ hv_mem.2.2.2 (Or.inr rfl)
  · have hconv_slant : Convex ℝ (Convex.slantedUnitSquareFinTwo η) := by
      intro x hx y hy a b ha hb hab
      rw [Convex.mem_slantedUnitSquareFinTwo_iff] at hx hy ⊢
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    refine Subset.antisymm (fun x hx ↦ ?_) (convexHull_min (fun z hz ↦ ?_) hconv_slant)
    · rcases Convex.mem_slantedUnitSquareFinTwo_iff.mp hx with ⟨hx0, hx0_1, hx1, hx1_bd⟩
      have htop_nn : 0 ≤ 1 - η * x.ofLp 0 := hx1.trans hx1_bd
      rcases eq_or_lt_of_le htop_nn with htop0 | htop_pos
      · have hx1_0 : x.ofLp 1 = 0 := le_antisymm (hx1_bd.trans_eq htop0.symm) hx1
        have hx0_eq : x.ofLp 0 = 1 := le_antisymm hx0_1 (by nlinarith [htop0, hη1])
        have hxeq : x = v₁₀ := by
          ext k; fin_cases k
          · simpa [v₁₀] using hx0_eq
          · simpa [v₁₀] using hx1_0
        exact hxeq ▸ subset_convexHull ℝ (↑S : Set E) (by simp [S])
      · let t : ℝ := x.ofLp 1 / (1 - η * x.ofLp 0)
        have ht0 : 0 ≤ t := div_nonneg hx1 htop_pos.le
        have ht1 : t ≤ 1 := (div_le_one htop_pos).mpr hx1_bd
        let w : Fin 4 → ℝ := ![(1 - x.ofLp 0) * (1 - t), x.ofLp 0 * (1 - t),
          (1 - x.ofLp 0) * t, x.ofLp 0 * t]
        let pts : Fin 4 → E := ![v₀₀, v₁₀, v₀₁, v₁₁]
        have hw0 : ∀ k ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w k := fun k _ ↦ by
          fin_cases k <;> exact mul_nonneg (by linarith) (by linarith)
        have hw1 : ∑ k : Fin 4, w k = 1 := by
          rw [Fin.sum_univ_four]; dsimp [w]; ring
        have hmem := (convex_convexHull ℝ (↑S : Set E)).sum_mem
          (t := Finset.univ) (w := w) (z := pts) hw0 hw1 fun k _ ↦
          subset_convexHull ℝ _ (by fin_cases k <;> simp [pts, S])
        have heq : ∑ k : Fin 4, w k • pts k = x := by
          ext j; fin_cases j
          · rw [Fin.sum_univ_four]
            simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_zero, mul_one,
              zero_add, add_zero, E, w, pts, v₀₀, v₁₀, v₀₁, v₁₁]
            ring
          · rw [Fin.sum_univ_four]
            simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, E, w, pts, v₀₀, v₁₀, v₀₁, v₁₁]
            dsimp [t]
            field_simp [htop_pos.ne', show 1 - x.ofLp 0 * η ≠ 0 by linarith]
            ring
        rwa [heq] at hmem
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, S] at hz
      rw [Convex.mem_slantedUnitSquareFinTwo_iff]
      rcases hz with rfl | rfl | rfl | rfl <;> simp [v₀₀, v₁₀, v₀₁, v₁₁] <;> linarith

private lemma unitSquareFinTwo_game_assumption :
    let E := EuclideanSpace ℝ (Fin 2)
    let Ω : Fin 2 → Set E := fun _ ↦ Convex.unitSquareFinTwo
    let f : Fin 2 → E → E → ℝ := fun _ x ζ ↦ 2 * ‖x‖ ^ 2 - ⟪x, ζ⟫
    let q : Fin 2 → E → E := fun _ ↦ id
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    IsAggGameAssumption Ω f q A (fun _ ↦ 12) (5 / 2) (7 / 2) 1 1 ∧
      ∀ x ζ, aggExtendedMap f q x ζ = (7 / 2 : ℝ) • x - ζ := by
  intro E Ω f q A
  have hΩ_ne : ∀ _ : Fin 2, Convex.unitSquareFinTwo.Nonempty := fun _ ↦ ⟨0, by simp⟩
  have hΩ_conv : ∀ _ : Fin 2, Convex ℝ Convex.unitSquareFinTwo := fun _ x hx y hy a b ha hb _ ↦ by
    rw [Convex.mem_unitSquareFinTwo_iff] at hx hy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hΩ_norm : ∀ y ∈ Convex.unitSquareFinTwo, ‖y‖ ≤ 2 := fun y hy ↦ by
    rcases Convex.mem_unitSquareFinTwo_iff.mp hy with ⟨h0, h1, h2, h3⟩
    have hsq : ‖y‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]; nlinarith
    nlinarith [norm_nonneg y]
  have hΩ_comp : ∀ _ : Fin 2, IsCompact Convex.unitSquareFinTwo := fun _ ↦ by
    have h0 : Continuous fun x : E ↦ x.ofLp 0 := PiLp.continuous_apply 2 _ 0
    have h1 : Continuous fun x : E ↦ x.ofLp 1 := PiLp.continuous_apply 2 _ 1
    have hclosed : IsClosed Convex.unitSquareFinTwo := by
      have heq : Convex.unitSquareFinTwo =
          {x : E | 0 ≤ x.ofLp 0} ∩ {x | x.ofLp 0 ≤ 1} ∩
            {x | 0 ≤ x.ofLp 1} ∩ {x | x.ofLp 1 ≤ 1} := by
        ext x
        simp only [Convex.mem_unitSquareFinTwo_iff, Set.mem_inter_iff, and_assoc]
        rfl
      rw [heq]
      exact (((isClosed_le continuous_const h0).inter (isClosed_le h0 continuous_const)).inter
        (isClosed_le continuous_const h1)).inter (isClosed_le h1 continuous_const)
    exact (isCompact_closedBall (0 : E) 2).of_isClosed_subset hclosed fun y hy ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hΩ_norm y hy
  have hf_c1 : ∀ i : Fin 2, ContDiff ℝ 1 (Function.uncurry (f i)) := fun _ ↦
    (contDiff_const.mul ((ContinuousLinearMap.fst ℝ E E).contDiff.norm_sq ℝ)).sub
      ((ContinuousLinearMap.fst ℝ E E).contDiff.inner ℝ (ContinuousLinearMap.snd ℝ E E).contDiff)
  have hU_eq : ∀ x ζ, aggExtendedMap f q x ζ = (7 / 2 : ℝ) • x - ζ := fun x ζ ↦ by
    refine PiLp.ext fun i ↦ ?_
    have hgx : gradient (fun y : E ↦ f i y (ζ i)) (x i) = (4 : ℝ) • x i - ζ i := by
      have h1 : HasFDerivAt (fun y : E ↦ 2 * ‖y‖ ^ 2) (innerSL ℝ ((4 : ℝ) • x i)) (x i) :=
        (((hasFDerivAt_id (x i)).norm_sq).const_mul (2 : ℝ)).congr_fderiv
          (by ext v; simp; ring)
      have h2 : HasFDerivAt (fun y : E ↦ ⟪y, ζ i⟫) (innerSL ℝ (ζ i)) (x i) :=
        (innerSL ℝ (ζ i)).hasFDerivAt.congr_of_eventuallyEq
          (Eventually.of_forall fun y ↦ (real_inner_comm y (ζ i)).symm)
      exact (hasGradientAt_iff_hasFDerivAt.mpr
        ((h1.sub h2).congr_fderiv (by ext v; simp))).gradient
    have hgζ : gradient (fun w : E ↦ f i (x i) w) (ζ i) = -x i := by
      have h0 : HasFDerivAt (fun w : E ↦ 2 * ‖x i‖ ^ 2 - ⟪x i, w⟫) (innerSL ℝ (-x i)) (ζ i) :=
        ((hasFDerivAt_const (2 * ‖x i‖ ^ 2) (ζ i)).sub (innerSL ℝ (x i)).hasFDerivAt).congr_fderiv
          (by ext v; simp)
      exact (hasGradientAt_iff_hasFDerivAt.mpr h0).gradient
    have hqi : fderiv ℝ (q i) (x i) = ContinuousLinearMap.id ℝ E := fderiv_fun_id
    rw [aggExtendedMap_apply, aggExtendedMapCoord_def, hgx, hgζ, hqi,
      ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, PiLp.sub_apply,
      PiLp.smul_apply]
    module
  have hF_eq : ∀ x, aggPseudoGrad f q x = (7 / 2 : ℝ) • x - aggConsensusVec (aggTerm q x) :=
    fun x ↦ by
      rw [← aggExtendedMap_aggConsensusVec (fun i ↦ (hf_c1 i).differentiable one_ne_zero _)
        (fun _ ↦ contDiff_id.differentiable one_ne_zero _), hU_eq]
  have hq_lip : ∀ (i : Fin 2) (u : E), u ∈ Ω i → ∀ v ∈ Ω i, ‖q i u - q i v‖ ≤ 1 * ‖u - v‖ :=
    fun _ u _ v _ ↦ by simp [q]
  refine ⟨{
    hΩ_ne := hΩ_ne, hΩ_comp := hΩ_comp, hΩ_conv := hΩ_conv
    hf_c1 := hf_c1, hq_c1 := fun _ ↦ contDiff_id
    hκ_pos := by norm_num, hc₁_pos := by norm_num, hc₂_pos := one_pos, hc₃_pos := one_pos
    hq_lip := hq_lip
    hF_strong := fun x hx y hy ↦ by
      rw [hF_eq, hF_eq, show ((7 / 2 : ℝ) • x - aggConsensusVec (aggTerm q x)) -
          ((7 / 2 : ℝ) • y - aggConsensusVec (aggTerm q y)) =
          (7 / 2 : ℝ) • (x - y) -
            (aggConsensusVec (aggTerm q x) - aggConsensusVec (aggTerm q y)) by module,
        inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hQ := norm_aggConsensusVec_aggTerm_sub_le zero_le_one hq_lip hx hy
      have hcs : ⟪aggConsensusVec (aggTerm q x) - aggConsensusVec (aggTerm q y), x - y⟫ ≤
          ‖x - y‖ ^ 2 :=
        (real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg (x - y), hQ])
      linarith
    hU_lip_x := fun ζ x₁ _ x₂ _ ↦ by
      rw [hU_eq, hU_eq, sub_sub_sub_cancel_right, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (by norm_num)]
    hU_lip_ζ := fun x _ ζ₁ ζ₂ ↦ by
      rw [hU_eq, hU_eq, show ((7 / 2 : ℝ) • x - ζ₁) - ((7 / 2 : ℝ) • x - ζ₂) = -(ζ₁ - ζ₂) by abel,
        norm_neg, one_mul]
    hJ_lip := fun i ↦ ⟨by norm_num, fun x hx y hy ↦ by
      have hxi : ‖x i‖ ≤ 2 := hΩ_norm _ (hx i)
      have hyi : ‖y i‖ ≤ 2 := hΩ_norm _ (hy i)
      have hQx : ‖aggTerm q x‖ ≤ 2 := by
        rw [aggTerm_def, Fin.sum_univ_two, norm_smul, Real.norm_of_nonneg (by norm_num)]
        have htri := norm_add_le (x 0) (x 1)
        have hsum : ‖q 0 (x 0) + q 1 (x 1)‖ ≤ 4 := by
          dsimp only [q]
          exact htri.trans
            ((add_le_add (hΩ_norm _ (hx 0)) (hΩ_norm _ (hx 1))).trans_eq (by norm_num))
        linarith
      have hQdiff : ‖aggTerm q x - aggTerm q y‖ ≤ ‖x - y‖ := by
        have h1 := norm_aggConsensusVec_aggTerm_sub_le zero_le_one hq_lip hx hy
        calc ‖aggTerm q x - aggTerm q y‖
            = ‖(aggConsensusVec (N := 2) (aggTerm q x) -
                aggConsensusVec (N := 2) (aggTerm q y)) 0‖ := by
                simp [PiLp.sub_apply, aggConsensusVec_apply]
          _ ≤ ‖aggConsensusVec (N := 2) (aggTerm q x) -
                aggConsensusVec (N := 2) (aggTerm q y)‖ := PiLp.norm_apply_le _ 0
          _ ≤ ‖x - y‖ := by simpa using h1
      have hxi_sub : ‖x i - y i‖ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) i
      simp only [aggPayoff_def, f]
      have hsplit : (2 * ‖x i‖ ^ 2 - ⟪x i, aggTerm q x⟫) - (2 * ‖y i‖ ^ 2 - ⟪y i, aggTerm q y⟫) =
          2 * (‖x i‖ + ‖y i‖) * (‖x i‖ - ‖y i‖) - ⟪x i - y i, aggTerm q x⟫ -
            ⟪y i, aggTerm q x - aggTerm q y⟫ := by
        rw [inner_sub_left, inner_sub_right]; ring
      rw [hsplit]
      have hsq_bd : |2 * (‖x i‖ + ‖y i‖) * (‖x i‖ - ‖y i‖)| ≤ 8 * ‖x - y‖ := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos,
          abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        calc 2 * (‖x i‖ + ‖y i‖) * |‖x i‖ - ‖y i‖|
            ≤ 2 * 4 * ‖x i - y i‖ :=
              mul_le_mul (by linarith) (abs_norm_sub_norm_le _ _) (abs_nonneg _) (by positivity)
          _ ≤ 8 * ‖x - y‖ := by linarith
      have hin1 : |⟪x i - y i, aggTerm q x⟫| ≤ 2 * ‖x - y‖ :=
        (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg (x i - y i)])
      have hin2 : |⟪y i, aggTerm q x - aggTerm q y⟫| ≤ 2 * ‖x - y‖ :=
        (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg (aggTerm q x - aggTerm q y)])
      have htri_abs : |2 * (‖x i‖ + ‖y i‖) * (‖x i‖ - ‖y i‖) - ⟪x i - y i, aggTerm q x⟫ -
            ⟪y i, aggTerm q x - aggTerm q y⟫| ≤
          |2 * (‖x i‖ + ‖y i‖) * (‖x i‖ - ‖y i‖)| + |⟪x i - y i, aggTerm q x⟫| +
            |⟪y i, aggTerm q x - aggTerm q y⟫| :=
        (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      linarith⟩
    hA_nn := by
      rw [Matrix.isNonnegWeightMatrix_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [A]
    hA_bal := by
      rw [Matrix.isWeightBalanced_iff]; intro i; fin_cases i <;>
        simp [Matrix.outWeight_def, Matrix.inWeight_def, A]
    hA_conn := by
      rw [Matrix.isStronglyConnected_iff]; intro i j; fin_cases i <;> fin_cases j
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single (by simp [Matrix.supportDigraph_adj, A])
      · exact Relation.ReflTransGen.single (by simp [Matrix.supportDigraph_adj, A])
      · exact Relation.ReflTransGen.refl }, hU_eq⟩

/-- Planar unit-square counterexample showing that without `Convex.HasOuterBallSupport`, no
constructive curvature vector `ν > 0` can make `aggErrorBoundDelta c₃ ν` bound
`‖aggPerturbationTerm ... z‖` uniformly on `aggInvariantSet Ω`: on `Ω_i = [0, 1]²` (`N = 2, n = 2,
M = 2`), a fixed game satisfying `IsAggGameAssumption` and inscribed polytopes
`D_i = Convex.slantedUnitSquareFinTwo η` at Hausdorff distance at most `η` exhibit
`z ∈ aggInvariantSet Ω` with `1 / 2 ≤ ‖aggPerturbationTerm ... z‖` for every `η ∈ (0, 1]` and
`β₁ ≠ 0`. -/
theorem counterexample_lemma_t3_without_outerBallSupport :
    let Ω : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ Convex.unitSquareFinTwo
    ∃ (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (q : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (A : Matrix (Fin 2) (Fin 2) ℝ) (ς : Fin 2 → ℝ) (κ c₁ c₂ c₃ : ℝ)
      (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃),
      (∀ η ∈ Ioc (0 : ℝ) 1,
        let D : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
          fun _ ↦ Convex.slantedUnitSquareFinTwo η
        ∃ (hD_inscr : ∀ i, Convex.IsInscribedPolytope (Ω i) (D i)),
          (∀ i, D i ⊆ Ω i) ∧ (∀ i, Metric.hausdorffDist (D i) (Ω i) ≤ η) ∧
          ∀ {β₁ : ℝ}, β₁ ≠ 0 → ∀ β₂ : ℝ,
            ∃ z ∈ aggInvariantSet (M := 2) Ω, (1 / 2 : ℝ) ≤
              ‖aggPerturbationTerm D Ω (fun i ↦ (hD_inscr i).nonempty)
                  (fun i ↦ (hD_inscr i).isCompact.isComplete) (fun i ↦ (hD_inscr i).convex)
                  h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv f q A β₁ β₂ z‖) ∧
      (∀ ν : Fin 2 → ℝ, (∀ i, 0 < ν i) → ∀ {β₁ : ℝ}, β₁ ≠ 0 → ∀ β₂ : ℝ,
        ∃ η ∈ Ioc (0 : ℝ) 1, (∀ i, ν i * η ≤ 2) ∧
          let D : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
            fun _ ↦ Convex.slantedUnitSquareFinTwo η
          ∃ (hD_inscr : ∀ i, Convex.IsInscribedPolytope (Ω i) (D i))
            (z : WithLp 2 (PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ×
              PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)))),
            z ∈ aggInvariantSet Ω ∧ aggErrorBoundDelta c₃ ν (fun _ ↦ η) <
              ‖aggPerturbationTerm D Ω (fun i ↦ (hD_inscr i).nonempty)
                  (fun i ↦ (hD_inscr i).isCompact.isComplete) (fun i ↦ (hD_inscr i).convex)
                  h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv f q A β₁ β₂ z‖) := by
  intro Ω
  let E := EuclideanSpace ℝ (Fin 2)
  let f : Fin 2 → E → E → ℝ := fun _ x ζ ↦ 2 * ‖x‖ ^ 2 - ⟪x, ζ⟫
  let q : Fin 2 → E → E := fun _ ↦ id
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  obtain ⟨h, hU_eq⟩ := unitSquareFinTwo_game_assumption
  have hmain : ∀ η ∈ Ioc (0 : ℝ) 1,
      let D : Fin 2 → Set E := fun _ ↦ Convex.slantedUnitSquareFinTwo η
      ∃ (hD_inscr : ∀ i, Convex.IsInscribedPolytope (Ω i) (D i)),
        (∀ i, D i ⊆ Ω i) ∧ (∀ i, Metric.hausdorffDist (D i) (Ω i) ≤ η) ∧
        ∀ {β₁ : ℝ}, β₁ ≠ 0 → ∀ β₂ : ℝ, ∃ z ∈ aggInvariantSet (M := 2) Ω, (1 / 2 : ℝ) ≤
          ‖aggPerturbationTerm D Ω (fun i ↦ (hD_inscr i).nonempty)
              (fun i ↦ (hD_inscr i).isCompact.isComplete) (fun i ↦ (hD_inscr i).convex)
              h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv f q A β₁ β₂ z‖ := by
    rintro η ⟨hη0, hη1⟩ D
    have hD_inscr : ∀ i : Fin 2, Convex.IsInscribedPolytope (Ω i) (D i) :=
      fun _ ↦ isInscribedPolytope_slantedUnitSquareFinTwo hη0 hη1
    obtain ⟨_, _, _, _, _, _, hsub0, hH0, w_η, hw_η⟩ :=
      Convex.exists_unbounded_projection_perturbation_unitSquareFinTwo hη0 hη1
    refine ⟨hD_inscr, fun _ ↦ hsub0, fun _ ↦ hH0, fun {β₁} hβ₁ β₂ ↦ ?_⟩
    let σ : PiLp 2 (fun _ : Fin 2 ↦ E) := WithLp.toLp 2 ![β₁⁻¹ • w_η, -(β₁⁻¹ • w_η)]
    let z : WithLp 2 (PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ×
        PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))) := WithLp.toLp 2 (0, σ)
    have hz_mem : z ∈ aggInvariantSet (M := 2) Ω := by
      rw [mem_aggInvariantSet_iff]
      refine ⟨fun _ ↦ by simp [z, Ω], ?_⟩
      rw [Fin.sum_univ_two]; simp [z, σ]
    refine ⟨z, hz_mem, ?_⟩
    have hQ0 : aggConsensusVec (N := 2) (aggTerm q z.fst) = 0 := by
      ext i k; simp [z, q, aggTerm_def, aggConsensusVec_apply]
    set w := z.fst - β₁ • aggExtendedMap f q z.fst (aggConsensusVec (aggTerm q z.fst) + z.snd)
    have hw0 : w 0 = w_η := by
      dsimp only [w]; rw [hQ0, zero_add, hU_eq]
      simp [z, σ, smul_smul, mul_inv_cancel₀ hβ₁]
    set e := aggPerturbationTerm D Ω (fun i ↦ (hD_inscr i).nonempty)
      (fun i ↦ (hD_inscr i).isCompact.isComplete) (fun i ↦ (hD_inscr i).convex)
      h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv f q A β₁ β₂ z
    let pD := GameTheory.hilbertProjection (GameTheory.piLpStrategySet D)
      (GameTheory.nonempty_piLpStrategySet (fun i ↦ (hD_inscr i).nonempty))
      (GameTheory.isComplete_piLpStrategySet_of_isComplete
        fun i ↦ (hD_inscr i).isCompact.isComplete)
      (GameTheory.convex_piLpStrategySet fun i ↦ (hD_inscr i).convex)
    let pΩ := GameTheory.hilbertProjection (GameTheory.piLpStrategySet Ω)
      (GameTheory.nonempty_piLpStrategySet h.hΩ_ne)
      (GameTheory.isComplete_piLpStrategySet_of_isComplete fun i ↦ (h.hΩ_comp i).isComplete)
      (GameTheory.convex_piLpStrategySet h.hΩ_conv)
    have he0 : e.fst 0 =
        GameTheory.hilbertProjection (D 0) (hD_inscr 0).nonempty
          (hD_inscr 0).isCompact.isComplete (hD_inscr 0).convex w_η -
        GameTheory.hilbertProjection (Ω 0) (h.hΩ_ne 0) (h.hΩ_comp 0).isComplete
          (h.hΩ_conv 0) w_η := by
      dsimp only [e]
      rw [aggPerturbationTerm_def, WithLp.sub_fst, aggSystemRHS_fst, aggSystemRHS_fst,
        aggStepX_def, aggStepX_def]
      have hsub_eq : (pD w - z.fst) - (pΩ w - z.fst) = pD w - pΩ w := by abel
      change ((pD w - z.fst) - (pΩ w - z.fst)) 0 = _
      dsimp only [pD, pΩ]
      rw [hsub_eq, PiLp.sub_apply,
        GameTheory.hilbertProjection_piLpStrategySet_apply_of_isComplete
          (fun i ↦ (hD_inscr i).nonempty) (fun i ↦ (hD_inscr i).isCompact.isComplete)
          (fun i ↦ (hD_inscr i).convex) w 0,
        GameTheory.hilbertProjection_piLpStrategySet_apply_of_isComplete
          h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv w 0, hw0]
    have h12 : (1 / 2 : ℝ) ≤ ‖e.fst 0‖ := by rw [he0, norm_sub_rev]; exact hw_η
    exact h12.trans ((PiLp.norm_apply_le e.fst 0).trans (norm_fst_le_withLp e))
  refine ⟨f, q, A, fun _ ↦ 12, 5 / 2, 7 / 2, 1, 1, h, hmain, fun ν hν {β₁} hβ₁ β₂ ↦ ?_⟩
  have hcont : Continuous (fun η : ℝ ↦ aggErrorBoundDelta 1 ν (fun _ ↦ η)) := by
    have heq : (fun η : ℝ ↦ aggErrorBoundDelta 1 ν (fun _ ↦ η)) = fun η ↦ (1 + 1 : ℝ) *
        Real.sqrt (∑ i : Fin 2, ((2 / ν i) * Real.arccos (1 - ν i * η) + η) ^ 2) :=
      funext fun η ↦ aggErrorBoundDelta_def 1 ν (fun _ ↦ η)
    rw [heq]; fun_prop
  have h0 : aggErrorBoundDelta 1 ν (fun _ ↦ 0) = 0 := by rw [aggErrorBoundDelta_def]; simp
  have htend : Tendsto (fun η : ℝ ↦ aggErrorBoundDelta 1 ν (fun _ ↦ η)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [h0] using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  let η_max : ℝ := min 1 (min (2 / ν 0) (2 / ν 1))
  have hη_max_pos : 0 < η_max :=
    lt_min one_pos (lt_min (div_pos two_pos (hν 0)) (div_pos two_pos (hν 1)))
  obtain ⟨η, hη_lt, hη_ioo⟩ :=
    ((htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (Ioo_mem_nhdsGT hη_max_pos)).exists
  have hη_le1 : η ≤ 1 := hη_ioo.2.le.trans (min_le_left _ _)
  have hνη : ∀ i : Fin 2, ν i * η ≤ 2 := fun i ↦ by
    have hle_min : η ≤ min (2 / ν 0) (2 / ν 1) := hη_ioo.2.le.trans (min_le_right _ _)
    fin_cases i
    · exact (le_div_iff₀' (hν 0)).mp (hle_min.trans (min_le_left _ _))
    · exact (le_div_iff₀' (hν 1)).mp (hle_min.trans (min_le_right _ _))
  obtain ⟨hD_inscr, _, _, hex_z⟩ := hmain η ⟨hη_ioo.1, hη_le1⟩
  obtain ⟨z, hz_mem, hz_ge⟩ := hex_z hβ₁ β₂
  exact ⟨η, ⟨hη_ioo.1, hη_le1⟩, hνη, hD_inscr, z, hz_mem, lt_of_lt_of_le hη_lt hz_ge⟩

end CounterexampleLemmaT3

end PerturbationVectorField

end Papers.arxiv_2108_12142
