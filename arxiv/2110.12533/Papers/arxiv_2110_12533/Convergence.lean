module

/- Source paper attribution (adapted work):
   Adapted from: Nagisa Sugishita, Andreas Grothey, Ken McKinnon,
   "Incremental cutting-plane method and its application",
   arXiv:2110.12533 (v1), https://arxiv.org/abs/2110.12533.
   Copyright (c) 2021 Nagisa Sugishita, Andreas Grothey, Ken McKinnon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2110_12533.ProjectionLemma

/-!
# Convergence of the Incremental Regularized Cutting-Plane Method

Formalization of objective-value `liminf` bounds under constant step sizes, asymptotic `liminf`
optimality under diminishing non-summable step sizes, and iterate convergence to an optimal point
under square-summable diminishing step sizes.

## Main declarations

- **Constant step size**:
  `Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane.liminf_eq_bot_of_const_step`,
  `Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane.liminf_le_of_const_step`,
  `Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane.const_step_convergence`,
  `Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane.const_step_convergence_euclidean`.
- **Diminishing step size (`liminf` optimality)**:
  `Optimization.IncrementalCuttingPlane.tendsto_sum_range_atTop_iff_not_summable`,
  `Optimization.IncrementalCuttingPlane.liminf_eq_optimalValue_of_diminishing_step`,
  `Optimization.IncrementalCuttingPlane.liminf_eq_optimalValue_of_diminishing_step_not_summable`,
  `Optimization.IncrementalCuttingPlane.liminf_eq_optimalValue_of_diminishing_step_euclidean`.
- **Square-summable step size (iterate convergence)**:
  `Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane.tendsto_optimalSet_of_sq_summable`,
  `Optimization.IncrementalCuttingPlane.tendsto_optimalSet_of_sq_summable_not_summable`,
  `Optimization.IncrementalCuttingPlane.tendsto_optimalSet_of_sq_summable_euclidean`.

## Source correspondence

Read against `body.tex` (Section 2.2, lines 334–386):
- `\label{prop_grouped_incremental_method_constant_step size}` (lines 339–355):
  `liminf_eq_bot_of_const_step`, `liminf_le_of_const_step`, `const_step_convergence`,
  `const_step_convergence_euclidean`.
- `\label{prop_grouped_incremental_method_diminishing_step size_liminf}` (lines 363–374):
  `tendsto_sum_range_atTop_iff_not_summable`, `liminf_eq_optimalValue_of_diminishing_step`,
  `liminf_eq_optimalValue_of_diminishing_step_not_summable`,
  `liminf_eq_optimalValue_of_diminishing_step_euclidean`.
- `\label{prop_grouped_incremental_method_diminishing_step size_convergence}` (lines 376–385):
  `tendsto_optimalSet_of_sq_summable`, `tendsto_optimalSet_of_sq_summable_not_summable`,
  `tendsto_optimalSet_of_sq_summable_euclidean`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology Optimization
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane

/-! ### Descent, `liminf`, and series helpers -/

section Helpers

/-- For a nonnegative sequence `t : ℕ → ℝ`, the partial sums `∑ k ∈ Finset.range N, t k` diverge
to `+∞` if and only if `t` is not summable. -/
theorem tendsto_sum_range_atTop_iff_not_summable {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, t k) atTop atTop ↔ ¬ Summable t := by
  have hmono : Monotone (fun N ↦ ∑ k ∈ Finset.range N, t k) :=
    fun a b hab ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun k _ _ ↦ ht k
  constructor
  · intro htop hsum
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.1 htop (∑' k, t k + 1)
    obtain ⟨M, hM⟩ := eventually_atTop.1 ((tendsto_order.1 hsum.hasSum.tendsto_sum_nat).2
      (∑' k, t k + 1) (lt_add_one _))
    linarith [hN (max N M) (le_max_left _ _), hM (max N M) (le_max_right _ _)]
  · intro hnsum; rw [tendsto_atTop_atTop]; intro b; by_contra! hlt
    exact hnsum (summable_of_sum_range_le ht fun N ↦
      let ⟨a, hNa, hlt'⟩ := hlt N; (hmono hNa).trans_lt hlt' |>.le)

private lemma tendsto_sum_Ico_atTop {t : ℕ → ℝ}
    (ht_sum : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, t k) atTop atTop) (K : ℕ) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.Ico K (K + N), t k) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro b
  obtain ⟨M, hM⟩ := tendsto_atTop_atTop.1 ht_sum (b + ∑ k ∈ Finset.range K, t k)
  exact ⟨M, fun N hN ↦ by linarith [hM (K + N) (le_trans hN (Nat.le_add_left N K)),
    Finset.sum_range_add_sum_Ico t (Nat.le_add_right K N)]⟩

private lemma false_of_descent_sum_atTop {u step : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) {K : ℕ}
    (hstep : ∀ k, K ≤ k → u (k + 1) ≤ u k - step k)
    (hsum : Tendsto (fun N ↦ ∑ k ∈ Finset.Ico K (K + N), step k) atTop atTop) : False := by
  have htel (N : ℕ) : u (K + N) ≤ u K - ∑ k ∈ Finset.Ico K (K + N), step k := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right K N)]
      linarith [hstep (K + N) (Nat.le_add_right K N)]
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.1 hsum (u K + 1)
  linarith [hu (K + N), htel N, hN N le_rfl]

private lemma liminf_eq_bot_of_frequently_lt {E : Type*} {m : ℕ} {fᵢ : Fin m → E → ℝ}
    {X : Set E} {xSeq : ℕ → E} {c : ℝ}
    (hfreq : ∀ y ∈ X, ∀ ε > 0, ∃ᶠ k in atTop, totalObj fᵢ (xSeq k) < totalObj fᵢ y + c + ε)
    (hbot : optimalValue X fᵢ = ⊥) :
    Filter.liminf (fun k ↦ (totalObj fᵢ (xSeq k) : EReal)) Filter.atTop = ⊥ := by
  have hz (M : ℝ) : Filter.liminf (fun k ↦ (totalObj fᵢ (xSeq k) : EReal)) Filter.atTop ≤
      (M : EReal) := by
    obtain ⟨y, hy, hylt⟩ := exists_lt_of_optimalValue_eq_bot hbot (M - c - 1)
    exact Filter.liminf_le_of_frequently_le'
      ((hfreq y hy 1 one_pos).mono fun k hk ↦ EReal.coe_le_coe_iff.2 (by linarith))
  cases h : Filter.liminf (fun k ↦ (totalObj fᵢ (xSeq k) : EReal)) Filter.atTop using EReal.rec with
  | bot => rfl
  | coe r => have h1 := hz (r - 1); rw [h, EReal.coe_le_coe_iff] at h1; linarith
  | top => exact absurd (top_le_iff.1 (h ▸ hz 0)) (EReal.coe_ne_top 0)

private lemma liminf_le_add_of_frequently_lt {E : Type*} {m : ℕ} {fᵢ : Fin m → E → ℝ}
    {X : Set E} (hX : X.Nonempty) {xSeq : ℕ → E} {c : ℝ}
    (hfreq : ∀ y ∈ X, ∀ ε > 0, ∃ᶠ k in atTop, totalObj fᵢ (xSeq k) < totalObj fᵢ y + c + ε)
    (hgt : ⊥ < optimalValue X fᵢ) :
    Filter.liminf (fun k ↦ (totalObj fᵢ (xSeq k) : EReal)) Filter.atTop ≤
      optimalValue X fᵢ + (c : EReal) := by
  set fStar : ℝ := (optimalValue X fᵢ).toReal
  have hle_eps (ε : ℝ) (hε : 0 < ε) : Filter.liminf (fun k ↦ (totalObj fᵢ (xSeq k) : EReal))
      Filter.atTop ≤ ((fStar + c + ε : ℝ) : EReal) := by
    obtain ⟨y, hy, hylt⟩ := exists_lt_add_of_optimalValue_ne_bot hX hgt.ne' (half_pos hε)
    exact Filter.liminf_le_of_frequently_le' ((hfreq y hy (ε / 2) (half_pos hε)).mono fun k hk ↦
      EReal.coe_le_coe_iff.2 (by linarith))
  have hle_coe : Filter.liminf (fun k ↦ (totalObj fᵢ (xSeq k) : EReal)) Filter.atTop ≤
      ((fStar + c : ℝ) : EReal) := by
    cases h : Filter.liminf (fun k ↦ (totalObj fᵢ (xSeq k) : EReal)) Filter.atTop using
        EReal.rec with
    | bot => exact bot_le
    | top => exact absurd (top_le_iff.1 (h ▸ hle_eps 1 one_pos)) (EReal.coe_ne_top _)
    | coe s =>
      rw [EReal.coe_le_coe_iff]; exact le_of_forall_pos_lt_add fun ε hε ↦ lt_of_le_of_lt
        (EReal.coe_le_coe_iff.1 (h ▸ hle_eps (ε / 2) (half_pos hε))) (by linarith)
  rwa [EReal.coe_add, EReal.coe_toReal (optimalValue_ne_top_of_nonempty hX fᵢ) hgt.ne'] at hle_coe

end Helpers

/-! ### Constant step size -/

section ConstantStep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ}

private lemma frequently_lt_of_const_step {fᵢ : Fin m → H → ℝ} {X : Set H} (hX_cl : IsClosed X)
    (hX_conv : Convex ℝ X) {C : ℝ} (hC : 0 < C)
    (hC_bound : ∀ i : Fin m, ∀ x ∈ X,
      ∀ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) x, ‖g‖ ≤ C)
    (hsub_ne : ∀ i : Fin m, ∀ x ∈ X,
      (TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) x).Nonempty)
    {W : ℕ} (hW : 1 ≤ W) {t : ℕ → ℝ} {tConst : ℝ} (ht_eq : ∀ k, t k = tConst)
    (htConst : 0 < tConst) {I : ℕ → Finset (Fin m)} (hI : EvaluatesAllWithin W I) {xSeq : ℕ → H}
    {gSeq : ℕ → Fin m → H} (hseq : IsIncrementalCuttingPlaneSeq fᵢ X W t I xSeq gSeq)
    {y : H} (hy : y ∈ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k in atTop, totalObj fᵢ (xSeq k) < totalObj fᵢ y +
      (2 * (m : ℝ) ^ 2 * tConst * C ^ 2 * W + (1 / 2 : ℝ) * (m : ℝ) ^ 2 * tConst * C ^ 2) +
      ε := by
  by_contra hnot
  rw [not_frequently, eventually_atTop] at hnot; obtain ⟨K₀, hK₀⟩ := hnot
  have ht_pos : ∀ j, 0 < t j := fun j ↦ (ht_eq j).symm ▸ htConst
  let D : ℝ := 2 * (m : ℝ) ^ 2 * tConst * C ^ 2 * W + (1 / 2 : ℝ) * (m : ℝ) ^ 2 * tConst * C ^ 2
  let K : ℕ := max K₀ (W - 1)
  have hstep (k : ℕ) (hk : K ≤ k) :
      ‖xSeq (k + 1) - y‖ ^ 2 ≤ ‖xSeq k - y‖ ^ 2 - 2 * tConst * ε := by
    have hineq := norm_succ_sub_sq_le_of_evaluatesAllWithin hX_cl hX_conv hC hC_bound hsub_ne
      hW ht_pos hI hseq hy ((le_max_right K₀ (W - 1)).trans hk)
    rw [delayedWindowMax_const ht_eq W k hW, ht_eq k] at hineq
    have hge : totalObj fᵢ y + D + ε ≤ totalObj fᵢ (xSeq k) :=
      not_lt.1 (hK₀ k ((le_max_left K₀ (W - 1)).trans hk))
    have hmul : 2 * tConst * (D + ε) ≤ 2 * tConst * (totalObj fᵢ (xSeq k) - totalObj fᵢ y) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hD : 2 * tConst * D = 4 * tConst * tConst * (m : ℝ) ^ 2 * C ^ 2 * W +
        tConst ^ 2 * (m : ℝ) ^ 2 * C ^ 2 := by dsimp only [D]; ring
    linarith
  refine false_of_descent_sum_atTop (u := fun k ↦ ‖xSeq k - y‖ ^ 2) (fun _ ↦ sq_nonneg _) hstep ?_
  rw [tendsto_atTop_atTop]; intro b; obtain ⟨N, hN⟩ := exists_nat_gt (b / (2 * tConst * ε))
  exact ⟨N, fun M hM ↦ by
    simp only [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
    exact (div_le_iff₀ (by positivity : 0 < 2 * tConst * ε)).1 (hN.le.trans (Nat.cast_le.2 hM))⟩

/-- Constant-step `liminf` divergence to `⊥` when the optimal value is `⊥`. -/
theorem liminf_eq_bot_of_const_step {fᵢ : Fin m → H → ℝ} {X : Set H} (hX_cl : IsClosed X)
    (hX_conv : Convex ℝ X) {C : ℝ} (hC : 0 < C)
    (hC_bound : ∀ i : Fin m, ∀ x ∈ X,
      ∀ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) x, ‖g‖ ≤ C)
    (hsub_ne : ∀ i : Fin m, ∀ x ∈ X,
      (TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) x).Nonempty)
    {W : ℕ} (hW : 1 ≤ W) {t : ℕ → ℝ} {tConst : ℝ} (ht_eq : ∀ k, t k = tConst)
    (htConst : 0 < tConst) {I : ℕ → Finset (Fin m)} (hI : EvaluatesAllWithin W I) {xSeq : ℕ → H}
    {gSeq : ℕ → Fin m → H} (hseq : IsIncrementalCuttingPlaneSeq fᵢ X W t I xSeq gSeq)
    (hbot : optimalValue X fᵢ = ⊥) :
    Filter.liminf (fun k ↦ (totalObj fᵢ (xSeq k) : EReal)) Filter.atTop = ⊥ :=
  liminf_eq_bot_of_frequently_lt (fun _ hy _ hε ↦ frequently_lt_of_const_step hX_cl hX_conv
    hC hC_bound hsub_ne hW ht_eq htConst hI hseq hy hε) hbot

/-- Constant-step `liminf` suboptimality bound when the optimal value is finite
(`⊥ < optimalValue X fᵢ`). -/
theorem liminf_le_of_const_step {fᵢ : Fin m → H → ℝ} {X : Set H} (hX_cl : IsClosed X)
    (hX_conv : Convex ℝ X) {C : ℝ} (hC : 0 < C)
    (hC_bound : ∀ i : Fin m, ∀ x ∈ X,
      ∀ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) x, ‖g‖ ≤ C)
    (hsub_ne : ∀ i : Fin m, ∀ x ∈ X,
      (TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) x).Nonempty)
    {W : ℕ} (hW : 1 ≤ W) {t : ℕ → ℝ} {tConst : ℝ} (ht_eq : ∀ k, t k = tConst)
    (htConst : 0 < tConst) {I : ℕ → Finset (Fin m)} (hI : EvaluatesAllWithin W I) {xSeq : ℕ → H}
    {gSeq : ℕ → Fin m → H} (hseq : IsIncrementalCuttingPlaneSeq fᵢ X W t I xSeq gSeq)
    (hgt : ⊥ < optimalValue X fᵢ) :
    Filter.liminf (fun k ↦ (totalObj fᵢ (xSeq k) : EReal)) Filter.atTop ≤ optimalValue X fᵢ +
      ((2 * (m : ℝ) ^ 2 * tConst * C ^ 2 * W +
        (1 / 2 : ℝ) * (m : ℝ) ^ 2 * tConst * C ^ 2 : ℝ) : EReal) :=
  liminf_le_add_of_frequently_lt ⟨xSeq 0, (isIncrementalCuttingPlaneSeq_iff.1 hseq).1⟩
    (fun _ hy _ hε ↦ frequently_lt_of_const_step hX_cl hX_conv hC hC_bound hsub_ne hW ht_eq
      htConst hI hseq hy hε) hgt

/-- Combined constant-step `liminf` convergence theorem on a real Hilbert space, covering both
unbounded (`optimalValue X fᵢ = ⊥`) and bounded-below (`⊥ < optimalValue X fᵢ`) objectives. -/
theorem const_step_convergence {fᵢ : Fin m → H → ℝ} {X : Set H} (hX_cl : IsClosed X)
    (hX_conv : Convex ℝ X) {C : ℝ} (hC : 0 < C)
    (hC_bound : ∀ i : Fin m, ∀ x ∈ X,
      ∀ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) x, ‖g‖ ≤ C)
    (hsub_ne : ∀ i : Fin m, ∀ x ∈ X,
      (TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) x).Nonempty)
    {W : ℕ} (hW : 1 ≤ W) {t : ℕ → ℝ} {tConst : ℝ} (ht_eq : ∀ k, t k = tConst)
    (htConst : 0 < tConst) {I : ℕ → Finset (Fin m)} (hI : EvaluatesAllWithin W I) {xSeq : ℕ → H}
    {gSeq : ℕ → Fin m → H} (hseq : IsIncrementalCuttingPlaneSeq fᵢ X W t I xSeq gSeq) :
    (optimalValue X fᵢ = ⊥ →
      Filter.liminf (fun k ↦ (totalObj fᵢ (xSeq k) : EReal)) Filter.atTop = ⊥) ∧
    (⊥ < optimalValue X fᵢ → Filter.liminf (fun k ↦ (totalObj fᵢ (xSeq k) : EReal)) Filter.atTop ≤
      optimalValue X fᵢ + ((2 * (m : ℝ) ^ 2 * tConst * C ^ 2 * W +
        (1 / 2 : ℝ) * (m : ℝ) ^ 2 * tConst * C ^ 2 : ℝ) : EReal)) :=
  ⟨liminf_eq_bot_of_const_step hX_cl hX_conv hC hC_bound hsub_ne hW ht_eq htConst hI hseq,
   liminf_le_of_const_step hX_cl hX_conv hC hC_bound hsub_ne hW ht_eq htConst hI hseq⟩

end ConstantStep

/-- Euclidean specialization of `const_step_convergence`, deriving subdifferentiability from
global convexity `ConvexOn ℝ Set.univ (fᵢ i)`. -/
theorem const_step_convergence_euclidean {n m : ℕ}
    {fᵢ : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ i : Fin m, ConvexOn ℝ Set.univ (fᵢ i))
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    {C : ℝ} (hC : 0 < C) (hC_bound : ∀ i : Fin m, ∀ x ∈ X,
      ∀ g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (fᵢ i z : EReal)) x, ‖g‖ ≤ C)
    {W : ℕ} (hW : 1 ≤ W) {t : ℕ → ℝ} {tConst : ℝ} (ht_eq : ∀ k, t k = tConst)
    (htConst : 0 < tConst) {I : ℕ → Finset (Fin m)} (hI : EvaluatesAllWithin W I)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {gSeq : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hseq : IsIncrementalCuttingPlaneSeq fᵢ X W t I xSeq gSeq) :
    (optimalValue X fᵢ = ⊥ →
      Filter.liminf (fun k ↦ (totalObj fᵢ (xSeq k) : EReal)) Filter.atTop = ⊥) ∧
    (⊥ < optimalValue X fᵢ → Filter.liminf (fun k ↦ (totalObj fᵢ (xSeq k) : EReal)) Filter.atTop ≤
      optimalValue X fᵢ + ((2 * (m : ℝ) ^ 2 * tConst * C ^ 2 * W +
        (1 / 2 : ℝ) * (m : ℝ) ^ 2 * tConst * C ^ 2 : ℝ) : EReal)) :=
  const_step_convergence hX_cl hX_conv hC hC_bound
    (fun i x _ ↦ (nonempty_subdifferential_euclidean_of_convexOn (hf i)).2 x)
    hW ht_eq htConst hI hseq

/-! ### Diminishing step size (`liminf` optimality) -/

section DiminishingLiminf

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ}

private lemma frequently_lt_of_diminishing_step {fᵢ : Fin m → H → ℝ} {X : Set H}
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) {C : ℝ} (hC : 0 < C)
    (hC_bound : ∀ i : Fin m, ∀ x ∈ X,
      ∀ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) x, ‖g‖ ≤ C)
    (hsub_ne : ∀ i : Fin m, ∀ x ∈ X,
      (TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) x).Nonempty)
    {W : ℕ} (hW : 1 ≤ W) {t : ℕ → ℝ} (ht_pos : ∀ k, 0 < t k) (ht_anti : Antitone t)
    (ht_zero : Tendsto t atTop (𝓝 0))
    (ht_sum : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, t k) atTop atTop)
    {I : ℕ → Finset (Fin m)} (hI : EvaluatesAllWithin W I) {xSeq : ℕ → H}
    {gSeq : ℕ → Fin m → H} (hseq : IsIncrementalCuttingPlaneSeq fᵢ X W t I xSeq gSeq)
    {y : H} (hy : y ∈ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k in atTop, totalObj fᵢ (xSeq k) < totalObj fᵢ y + ε := by
  by_contra hnot
  rw [not_frequently, eventually_atTop] at hnot; obtain ⟨K₁, hK₁⟩ := hnot
  let err : ℕ → ℝ := fun k ↦
    2 * t (k - W) * (m : ℝ) ^ 2 * C ^ 2 * W + (1 / 2 : ℝ) * t k * (m : ℝ) ^ 2 * C ^ 2
  have herr_zero : Tendsto err atTop (𝓝 0) := by
    simpa [err] using (((((ht_zero.comp (tendsto_atTop_atTop.2 fun b ↦ ⟨b + W, fun k hk ↦
      by omega⟩)).const_mul 2).mul_const ((m : ℝ) ^ 2)).mul_const (C ^ 2)).mul_const
      (W : ℝ)).add (((ht_zero.const_mul (1 / 2 : ℝ)).mul_const ((m : ℝ) ^ 2)).mul_const (C ^ 2))
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.1 ((tendsto_order.1 herr_zero).2 (ε / 2) (half_pos hε))
  let K : ℕ := max (max K₁ K₂) (W - 1)
  have hstep (k : ℕ) (hk : K ≤ k) : ‖xSeq (k + 1) - y‖ ^ 2 ≤ ‖xSeq k - y‖ ^ 2 - t k * ε := by
    have hineq := norm_succ_sub_sq_le_of_evaluatesAllWithin hX_cl hX_conv hC hC_bound hsub_ne
      hW ht_pos hI hseq hy ((le_max_right _ _).trans hk)
    rw [delayedWindowMax_antitone ht_anti W k hW] at hineq
    have hge := not_lt.1 (hK₁ k ((le_max_left K₁ K₂).trans ((le_max_left _ _).trans hk)))
    have herr_le : err k ≤ ε / 2 :=
      (hK₂ k ((le_max_right K₁ K₂).trans ((le_max_left _ _).trans hk))).le
    have hmul : 2 * t k * (ε / 2) ≤ 2 * t k * (totalObj fᵢ (xSeq k) - totalObj fᵢ y - err k) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg zero_le_two (ht_pos k).le)
    have herr_eq : 2 * t k * err k = 4 * t k * t (k - W) * (m : ℝ) ^ 2 * C ^ 2 * W +
        (t k) ^ 2 * (m : ℝ) ^ 2 * C ^ 2 := by dsimp only [err]; ring
    linarith
  exact false_of_descent_sum_atTop (u := fun k ↦ ‖xSeq k - y‖ ^ 2) (fun _ ↦ sq_nonneg _) hstep
    (by simpa only [Finset.sum_mul] using (tendsto_sum_Ico_atTop ht_sum K).atTop_mul_const hε)

/-- Diminishing-step `liminf` convergence to `optimalValue X fᵢ` on a real Hilbert space. -/
theorem liminf_eq_optimalValue_of_diminishing_step {fᵢ : Fin m → H → ℝ} {X : Set H}
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) {C : ℝ} (hC : 0 < C)
    (hC_bound : ∀ i : Fin m, ∀ x ∈ X,
      ∀ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) x, ‖g‖ ≤ C)
    (hsub_ne : ∀ i : Fin m, ∀ x ∈ X,
      (TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) x).Nonempty)
    {W : ℕ} (hW : 1 ≤ W) {t : ℕ → ℝ} (ht_pos : ∀ k, 0 < t k) (ht_anti : Antitone t)
    (ht_zero : Tendsto t Filter.atTop (𝓝 0))
    (ht_sum : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, t k) Filter.atTop Filter.atTop)
    {I : ℕ → Finset (Fin m)} (hI : EvaluatesAllWithin W I) {xSeq : ℕ → H}
    {gSeq : ℕ → Fin m → H} (hseq : IsIncrementalCuttingPlaneSeq fᵢ X W t I xSeq gSeq) :
    Filter.liminf (fun k ↦ (totalObj fᵢ (xSeq k) : EReal)) Filter.atTop = optimalValue X fᵢ := by
  have hfreq : ∀ y ∈ X, ∀ ε > 0, ∃ᶠ k in atTop, totalObj fᵢ (xSeq k) < totalObj fᵢ y + 0 + ε :=
    fun y hy ε hε ↦ by
      rw [add_zero]
      exact frequently_lt_of_diminishing_step hX_cl hX_conv hC hC_bound hsub_ne hW ht_pos
        ht_anti ht_zero ht_sum hI hseq hy hε
  refine le_antisymm ?_ (le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun k ↦
    optimalValue_le fᵢ (mem_of_isIncrementalCuttingPlaneSeq hX_cl hX_conv ht_pos hseq k)))
  rcases (bot_le : ⊥ ≤ optimalValue X fᵢ).eq_or_lt with hbot | hgt
  · rw [← hbot]; exact (liminf_eq_bot_of_frequently_lt hfreq hbot.symm).le
  · simpa only [EReal.coe_zero, add_zero] using
      liminf_le_add_of_frequently_lt ⟨xSeq 0, (isIncrementalCuttingPlaneSeq_iff.1 hseq).1⟩
        hfreq hgt

/-- Diminishing-step `liminf` convergence to `optimalValue X fᵢ` stated in terms of
`¬ Summable t`. -/
theorem liminf_eq_optimalValue_of_diminishing_step_not_summable {fᵢ : Fin m → H → ℝ} {X : Set H}
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) {C : ℝ} (hC : 0 < C)
    (hC_bound : ∀ i : Fin m, ∀ x ∈ X,
      ∀ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) x, ‖g‖ ≤ C)
    (hsub_ne : ∀ i : Fin m, ∀ x ∈ X,
      (TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) x).Nonempty)
    {W : ℕ} (hW : 1 ≤ W) {t : ℕ → ℝ} (ht_pos : ∀ k, 0 < t k) (ht_anti : Antitone t)
    (ht_zero : Tendsto t Filter.atTop (𝓝 0)) (ht_nsum : ¬ Summable t)
    {I : ℕ → Finset (Fin m)} (hI : EvaluatesAllWithin W I) {xSeq : ℕ → H}
    {gSeq : ℕ → Fin m → H} (hseq : IsIncrementalCuttingPlaneSeq fᵢ X W t I xSeq gSeq) :
    Filter.liminf (fun k ↦ (totalObj fᵢ (xSeq k) : EReal)) Filter.atTop = optimalValue X fᵢ :=
  liminf_eq_optimalValue_of_diminishing_step hX_cl hX_conv hC hC_bound hsub_ne hW ht_pos ht_anti
    ht_zero ((tendsto_sum_range_atTop_iff_not_summable fun k ↦ (ht_pos k).le).2 ht_nsum) hI hseq

end DiminishingLiminf

/-- Euclidean specialization of `liminf_eq_optimalValue_of_diminishing_step`, deriving
subdifferentiability from global convexity `ConvexOn ℝ Set.univ (fᵢ i)`. -/
theorem liminf_eq_optimalValue_of_diminishing_step_euclidean {n m : ℕ}
    {fᵢ : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ i : Fin m, ConvexOn ℝ Set.univ (fᵢ i))
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    {C : ℝ} (hC : 0 < C)
    (hC_bound : ∀ i : Fin m, ∀ x ∈ X,
      ∀ g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (fᵢ i z : EReal)) x, ‖g‖ ≤ C)
    {W : ℕ} (hW : 1 ≤ W) {t : ℕ → ℝ} (ht_pos : ∀ k, 0 < t k) (ht_anti : Antitone t)
    (ht_zero : Tendsto t Filter.atTop (𝓝 0))
    (ht_sum : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, t k) Filter.atTop Filter.atTop)
    {I : ℕ → Finset (Fin m)} (hI : EvaluatesAllWithin W I)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {gSeq : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hseq : IsIncrementalCuttingPlaneSeq fᵢ X W t I xSeq gSeq) :
    Filter.liminf (fun k ↦ (totalObj fᵢ (xSeq k) : EReal)) Filter.atTop = optimalValue X fᵢ :=
  liminf_eq_optimalValue_of_diminishing_step hX_cl hX_conv hC hC_bound
    (fun i x _ ↦ (nonempty_subdifferential_euclidean_of_convexOn (hf i)).2 x)
    hW ht_pos ht_anti ht_zero ht_sum hI hseq

/-! ### Square-summable diminishing step size (iterate convergence) -/

section SquareSummableConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {m : ℕ}

private lemma tendsto_norm_sub_of_mem_optimalSet {fᵢ : Fin m → H → ℝ} {X : Set H}
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) {C : ℝ} (hC : 0 < C)
    (hC_bound : ∀ i : Fin m, ∀ x ∈ X,
      ∀ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) x, ‖g‖ ≤ C)
    (hsub_ne : ∀ i : Fin m, ∀ x ∈ X,
      (TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) x).Nonempty)
    {W : ℕ} (hW : 1 ≤ W) {t : ℕ → ℝ} (ht_pos : ∀ k, 0 < t k) (ht_anti : Antitone t)
    (ht_sq_sum : Summable (fun k ↦ (t k) ^ 2)) {I : ℕ → Finset (Fin m)}
    (hI : EvaluatesAllWithin W I) {xSeq : ℕ → H} {gSeq : ℕ → Fin m → H}
    (hseq : IsIncrementalCuttingPlaneSeq fᵢ X W t I xSeq gSeq) {y : H} (hy : y ∈ optimalSet X fᵢ) :
    ∃ l ≥ 0, Tendsto (fun k ↦ ‖xSeq k - y‖) atTop (𝓝 l) := by
  let u : ℕ → ℝ := fun j ↦ ‖xSeq (j + (W - 1)) - y‖ ^ 2
  let b : ℕ → ℝ := fun j ↦ 2 * t (j + (W - 1)) * (totalObj fᵢ (xSeq (j + (W - 1))) - totalObj fᵢ y)
  let ε : ℕ → ℝ := fun j ↦
    4 * t (j + (W - 1)) * t (j + (W - 1) - W) * (m : ℝ) ^ 2 * C ^ 2 * W +
      (t (j + (W - 1))) ^ 2 * (m : ℝ) ^ 2 * C ^ 2
  have hb : ∀ j, 0 ≤ b j := fun j ↦ mul_nonneg (mul_nonneg zero_le_two (ht_pos _).le)
    (sub_nonneg.2 ((mem_optimalSet_iff_isMinOn.1 hy).2
      (mem_of_isIncrementalCuttingPlaneSeq hX_cl hX_conv ht_pos hseq _)))
  have hε : ∀ j, 0 ≤ ε j := fun j ↦ by
    have h1 := (ht_pos (j + (W - 1))).le; have h2 := (ht_pos (j + (W - 1) - W)).le
    have h3 := hC.le; positivity
  have hrec (j : ℕ) : u (j + 1) ≤ u j - b j + ε j := by
    have hineq := norm_succ_sub_sq_le_of_evaluatesAllWithin hX_cl hX_conv hC hC_bound hsub_ne
      hW ht_pos hI hseq (mem_optimalSet_iff.1 hy).1 (Nat.le_add_left (W - 1) j)
    rw [delayedWindowMax_antitone ht_anti W (j + (W - 1)) hW] at hineq
    dsimp only [u, b, ε]; rw [Nat.add_right_comm j 1 (W - 1)]; linarith [hineq]
  have hsq_del : Summable (fun k ↦ (t (k - W)) ^ 2) :=
    (summable_nat_add_iff W).1 (by simpa only [Nat.add_sub_cancel] using ht_sq_sum)
  have hε_sum : Summable ε := by
    refine Summable.of_nonneg_of_le hε (fun j ↦ ?_)
      ((((summable_nat_add_iff (W - 1)).2 hsq_del).mul_left (4 * (m : ℝ) ^ 2 * C ^ 2 * W)).add
        (((summable_nat_add_iff (W - 1)).2 ht_sq_sum).mul_left ((m : ℝ) ^ 2 * C ^ 2)))
    have hprod : t (j + (W - 1)) * t (j + (W - 1) - W) ≤ (t (j + (W - 1) - W)) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (ht_anti (Nat.sub_le _ _)) (ht_pos _).le
    have h1 := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 4 * (m : ℝ) ^ 2 * C ^ 2 * W)
    dsimp only [ε]; linarith
  obtain ⟨-, -, l, -, hlim⟩ := quasi_fejer_additive (u := u) (fun _ ↦ sq_nonneg _) hb hε hrec hε_sum
  have hlim' : Tendsto (fun j ↦ ‖xSeq (j + (W - 1)) - y‖ ^ 2) atTop (𝓝 l) := hlim
  exact ⟨Real.sqrt l, Real.sqrt_nonneg l, by simpa only [Real.sqrt_sq (norm_nonneg _)] using
    ((tendsto_add_atTop_iff_nat (f := fun k ↦ ‖xSeq k - y‖ ^ 2) (W - 1)).1 hlim').sqrt⟩

private lemma exists_strictMono_subseq_tendsto_obj {E : Type*} {m : ℕ} {fᵢ : Fin m → E → ℝ}
    {xSeq : ℕ → E} {y₀ : E} (hy₀_min : ∀ k, totalObj fᵢ y₀ ≤ totalObj fᵢ (xSeq k))
    (hfreq : ∀ ε > 0, ∃ᶠ k in atTop, totalObj fᵢ (xSeq k) < totalObj fᵢ y₀ + ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j ↦ totalObj fᵢ (xSeq (φ j))) atTop
      (𝓝 (totalObj fᵢ y₀)) := by
  classical
  have hstep (n N : ℕ) : ∃ k ≥ N, totalObj fᵢ (xSeq k) < totalObj fᵢ y₀ + 1 / ((n : ℝ) + 1) :=
    (frequently_atTop.1 (hfreq (1 / ((n : ℝ) + 1)) (by positivity))) N
  let φ : ℕ → ℕ := Nat.rec (hstep 0 0).choose fun n prev ↦ (hstep (n + 1) (prev + 1)).choose
  have hφ_bound (n : ℕ) : totalObj fᵢ (xSeq (φ n)) < totalObj fᵢ y₀ + 1 / ((n : ℝ) + 1) := by
    cases n <;> [exact (hstep 0 0).choose_spec.2; exact (hstep _ _).choose_spec.2]
  have hupper : Tendsto (fun n : ℕ ↦ totalObj fᵢ y₀ + 1 / ((n : ℝ) + 1)) atTop
      (𝓝 (totalObj fᵢ y₀)) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact ⟨φ, strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_succ_le (hstep (n + 1) (φ n + 1)).choose_spec.1,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n ↦ hy₀_min (φ n)) (fun n ↦ (hφ_bound n).le)⟩

/-- Iterate convergence to an optimal solution under square-summable diminishing step sizes in
a finite-dimensional real inner product space. -/
theorem tendsto_optimalSet_of_sq_summable {fᵢ : Fin m → H → ℝ} {X : Set H} (hX_cl : IsClosed X)
    (hX_conv : Convex ℝ X) {C : ℝ} (hC : 0 < C)
    (hC_bound : ∀ i : Fin m, ∀ x ∈ X,
      ∀ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) x, ‖g‖ ≤ C)
    (hsub_ne : ∀ i : Fin m, ∀ x ∈ X,
      (TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) x).Nonempty)
    {W : ℕ} (hW : 1 ≤ W) {t : ℕ → ℝ} (ht_pos : ∀ k, 0 < t k) (ht_anti : Antitone t)
    (ht_sum : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, t k) Filter.atTop Filter.atTop)
    (ht_sq_sum : Summable (fun k ↦ (t k) ^ 2)) {I : ℕ → Finset (Fin m)}
    (hI : EvaluatesAllWithin W I) {xSeq : ℕ → H} {gSeq : ℕ → Fin m → H}
    (hseq : IsIncrementalCuttingPlaneSeq fᵢ X W t I xSeq gSeq)
    (hopt_ne : (optimalSet X fᵢ).Nonempty) :
    ∃ xStar ∈ optimalSet X fᵢ, Tendsto xSeq Filter.atTop (𝓝 xStar) := by
  have ht_zero : Tendsto t atTop (𝓝 0) := by
    have hsq := ht_sq_sum.tendsto_atTop_zero.sqrt; rw [Real.sqrt_zero] at hsq
    exact hsq.congr fun k ↦ Real.sqrt_sq (ht_pos k).le
  obtain ⟨y₀, hy₀⟩ := hopt_ne
  obtain ⟨l₀, -, hl₀_lim⟩ := tendsto_norm_sub_of_mem_optimalSet hX_cl hX_conv hC hC_bound
    hsub_ne hW ht_pos ht_anti ht_sq_sum hI hseq hy₀
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_order.1 hl₀_lim).2 (l₀ + 1) (lt_add_one l₀))
  let R₀ : ℝ := max (l₀ + 1) ((Finset.range (K + 1)).sup'
    ⟨0, Finset.mem_range.2 (Nat.succ_pos K)⟩ fun k ↦ ‖xSeq k - y₀‖)
  have hbdd (k : ℕ) : ‖xSeq k‖ ≤ R₀ + ‖y₀‖ := by
    have hsub_le : ‖xSeq k - y₀‖ ≤ R₀ := if hk : K ≤ k then (hK k hk).le.trans (le_max_left _ _)
      else (Finset.le_sup' (fun j ↦ ‖xSeq j - y₀‖)
        (Finset.mem_range.2 (Nat.lt_succ_of_lt (not_le.1 hk)))).trans (le_max_right _ _)
    have htri := norm_add_le (xSeq k - y₀) y₀; rw [sub_add_cancel] at htri; linarith
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_strictMono_subseq_tendsto_obj
    (fun k ↦ (mem_optimalSet_iff_isMinOn.1 hy₀).2
      (mem_of_isIncrementalCuttingPlaneSeq hX_cl hX_conv ht_pos hseq k))
    fun ε hε ↦ frequently_lt_of_diminishing_step hX_cl hX_conv hC hC_bound hsub_ne hW ht_pos
      ht_anti ht_zero ht_sum hI hseq (mem_optimalSet_iff.1 hy₀).1 hε
  obtain ⟨xStar, -, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_closedBall (0 : H) (R₀ + ‖y₀‖)).tendsto_subseq
      (fun j ↦ mem_closedBall_zero_iff.2 (hbdd (φ j)))
  change Tendsto (fun j ↦ xSeq (φ (ψ j))) atTop (𝓝 xStar) at hψ_lim
  have hxStar_mem : xStar ∈ X := hX_cl.mem_of_tendsto hψ_lim (Eventually.of_forall fun j ↦
    mem_of_isIncrementalCuttingPlaneSeq hX_cl hX_conv ht_pos hseq (φ (ψ j)))
  have hobj_lim1 : Tendsto (fun j ↦ totalObj fᵢ (xSeq (φ (ψ j)))) atTop
      (𝓝 (totalObj fᵢ xStar)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hdist : Tendsto (fun j ↦ (m : ℝ) * C * ‖xSeq (φ (ψ j)) - xStar‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_iff_norm_sub_tendsto_zero.1 hψ_lim).const_mul ((m : ℝ) * C)
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦ ?_) hdist
    rw [Real.dist_eq, totalObj_apply, totalObj_apply, ← Finset.sum_sub_distrib]
    calc |∑ i : Fin m, (fᵢ i (xSeq (φ (ψ j))) - fᵢ i xStar)|
        ≤ ∑ i : Fin m, |fᵢ i (xSeq (φ (ψ j))) - fᵢ i xStar| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, C * ‖xSeq (φ (ψ j)) - xStar‖ := Finset.sum_le_sum fun i _ ↦
          lipschitzOn_of_subdifferential_norm_le (fun z hz ↦
            let ⟨g, hg⟩ := hsub_ne i z hz; ⟨g, hg, hC_bound i z hz g hg⟩)
            _ (mem_of_isIncrementalCuttingPlaneSeq hX_cl hX_conv ht_pos hseq _) _ hxStar_mem
      _ = (m : ℝ) * C * ‖xSeq (φ (ψ j)) - xStar‖ := by simp [nsmul_eq_mul]; ring
  have hxStar_opt : xStar ∈ optimalSet X fᵢ := by
    rw [mem_optimalSet_iff]; refine ⟨hxStar_mem, ?_⟩
    rw [tendsto_nhds_unique hobj_lim1 (hφ_lim.comp hψ_mono.tendsto_atTop)]
    exact (mem_optimalSet_iff.1 hy₀).2
  obtain ⟨lStar, -, hlStar_lim⟩ := tendsto_norm_sub_of_mem_optimalSet hX_cl hX_conv hC hC_bound
    hsub_ne hW ht_pos ht_anti ht_sq_sum hI hseq hxStar_opt
  have hlStar_zero : lStar = 0 := tendsto_nhds_unique (hlStar_lim.comp
    (hφ_mono.comp hψ_mono).tendsto_atTop) (tendsto_iff_norm_sub_tendsto_zero.1 hψ_lim)
  exact ⟨xStar, hxStar_opt, tendsto_iff_norm_sub_tendsto_zero.2 (hlStar_zero ▸ hlStar_lim)⟩

/-- Iterate convergence to an optimal solution under square-summable diminishing step sizes
stated in terms of `¬ Summable t`. -/
theorem tendsto_optimalSet_of_sq_summable_not_summable {fᵢ : Fin m → H → ℝ} {X : Set H}
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) {C : ℝ} (hC : 0 < C)
    (hC_bound : ∀ i : Fin m, ∀ x ∈ X,
      ∀ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) x, ‖g‖ ≤ C)
    (hsub_ne : ∀ i : Fin m, ∀ x ∈ X,
      (TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) x).Nonempty)
    {W : ℕ} (hW : 1 ≤ W) {t : ℕ → ℝ} (ht_pos : ∀ k, 0 < t k) (ht_anti : Antitone t)
    (ht_nsum : ¬ Summable t) (ht_sq_sum : Summable (fun k ↦ (t k) ^ 2)) {I : ℕ → Finset (Fin m)}
    (hI : EvaluatesAllWithin W I) {xSeq : ℕ → H} {gSeq : ℕ → Fin m → H}
    (hseq : IsIncrementalCuttingPlaneSeq fᵢ X W t I xSeq gSeq)
    (hopt_ne : (optimalSet X fᵢ).Nonempty) :
    ∃ xStar ∈ optimalSet X fᵢ, Tendsto xSeq Filter.atTop (𝓝 xStar) :=
  tendsto_optimalSet_of_sq_summable hX_cl hX_conv hC hC_bound hsub_ne hW ht_pos ht_anti
    ((tendsto_sum_range_atTop_iff_not_summable fun k ↦ (ht_pos k).le).2 ht_nsum)
    ht_sq_sum hI hseq hopt_ne

end SquareSummableConvergence

/-- Euclidean specialization of `tendsto_optimalSet_of_sq_summable`, deriving subdifferentiability
and Lipschitz continuity automatically from global convexity `ConvexOn ℝ Set.univ (fᵢ i)`. -/
theorem tendsto_optimalSet_of_sq_summable_euclidean {n m : ℕ}
    {fᵢ : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ i : Fin m, ConvexOn ℝ Set.univ (fᵢ i))
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    {C : ℝ} (hC : 0 < C) (hC_bound : ∀ i : Fin m, ∀ x ∈ X,
      ∀ g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (fᵢ i z : EReal)) x, ‖g‖ ≤ C)
    {W : ℕ} (hW : 1 ≤ W) {t : ℕ → ℝ} (ht_pos : ∀ k, 0 < t k) (ht_anti : Antitone t)
    (ht_sum : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, t k) Filter.atTop Filter.atTop)
    (ht_sq_sum : Summable (fun k ↦ (t k) ^ 2)) {I : ℕ → Finset (Fin m)}
    (hI : EvaluatesAllWithin W I) {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {gSeq : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hseq : IsIncrementalCuttingPlaneSeq fᵢ X W t I xSeq gSeq)
    (hopt_ne : (optimalSet X fᵢ).Nonempty) :
    ∃ xStar ∈ optimalSet X fᵢ, Tendsto xSeq Filter.atTop (𝓝 xStar) :=
  tendsto_optimalSet_of_sq_summable hX_cl hX_conv hC hC_bound
    (fun i x _ ↦ (nonempty_subdifferential_euclidean_of_convexOn (hf i)).2 x)
    hW ht_pos ht_anti ht_sum ht_sq_sum hI hseq hopt_ne

end Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane
end
