module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Covi, "Uniqueness for the
   Fractional Calderón Problem with Quasilocal Perturbations", arXiv:2110.11063v1 (submitted
   2021-10-21), https://arxiv.org/abs/2110.11063 (subsequently published in SIAM J. Math. Anal.,
   DOI: https://doi.org/10.1137/22m1478641). Original preprint copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11063.Examples
public import Papers.arxiv_2110_11063.MainTheorems

/-!
# Joint Intended-Domain Non-Vacuity Witnesses

This module constructs concrete, non-degenerate intended-domain witnesses in every nontrivial
finite-dimensional real inner product space `E` and every fractional order `0 < s < 1`,
verifying simultaneous satisfiability of all hypotheses of the paper's headline theorems on
non-local finite-propagation perturbations and non-finite-propagation quasilocal perturbations:

* `Papers.arxiv_2110_11063.exists_joint_witness_finite_propagation`: constructs a smooth
  bounded ball `Ω = ball 0 1`, separated exterior open balls `W₁, W₂`, and a non-local
  finite-propagation operator `Ψ` with `p(Ψ) = 1`, `Ψ ∈ B₀(H^s, H^{-s})`, and
  `ZeroNotDirichletEigenvalue Ω Ψ`, satisfying all hypotheses of Theorem 1.1
  (`uniqueness_finite_propagation`), Theorem 4.1 (`ucp_finite_propagation`), Proposition 4.5
  (`dense_rungeSetTilde`), and Corollary 6.3 (`schwartzKernel_eq_of_finite_propagation`).
* `Papers.arxiv_2110_11063.exists_joint_witness_quasilocal`: constructs the smooth bounded
  ball `Ω = ball 0 1`, the smooth unbounded opposite paraboloids `W₁ = posParaboloid e`,
  `W₂ = negParaboloid e`, a positive decay function `μ`, and a bounded operator `Ψ ∈ B(L², L²)`
  that is `μ`-quasilocal, **not** of finite propagation, satisfies `ZeroNotDirichletEigenvalue`,
  and satisfies `SatisfiesDecayCondition` on both `W₁` and `W₂`, verifying joint satisfiability
  of all hypotheses of Theorem 1.2 (`ucp_quasilocal`), Proposition 4.6 (`dense_rungeSetL2`),
  Theorem 5.1 (`quantitative_runge`), Theorem 1.3 (`uniqueness_quasilocal`), and Corollary 6.3
  (`schwartzKernel_eq_of_quasilocal`).
* `Papers.arxiv_2110_11063.example3_counterexample_unbounded_near_zero`: sharpness witness for
  Example 3 showing that `f(r) = r⁻¹ + r` (unbounded near `0⁺`) forces every
  `example3Decay E s Ω W M f`-quasilocal operator to be local.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_11063

open Filter FractionalSobolev MeasureTheory Metric PaperLib PaperLib.FractionalSobolev
  PaperLib.RealFracSobolev Set TauCeti TauCeti.RealFracSobolev TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology

section JointWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Joint intended-domain witness for finite-propagation uniqueness (Theorem 1.1)**:
for `[Nontrivial E]`, `0 < s < 1`, and any unit vector `e : E` (`‖e‖ = 1`), the smooth bounded
unit ball `Ω = ball 0 1`, the separated exterior balls `W₁ = ball (4 • e) 1` and
`W₂ = ball ((-4) • e) 1`, and an explicitly constructed non-local Hilbert--Schmidt perturbation
`Ψ ∈ B(L², L²)` with propagation `p(Ψ) = 1` jointly satisfy all geometric, spectral, and
operator hypotheses of `uniqueness_finite_propagation` (and hence of `ucp_finite_propagation`,
`dense_rungeSetTilde`, and `schwartzKernel_eq_of_finite_propagation`). -/
theorem exists_joint_witness_finite_propagation [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {e : E} (he : ‖e‖ = 1) :
    let Ω : Set E := ball (0 : E) 1
    let W₁ : Set E := ball ((4 : ℝ) • e) 1
    let W₂ : Set E := ball ((-4 : ℝ) • e) 1
    ∃ Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E),
      let Ψhs := l2OpToHsNegCLM E s Ψ
      IsSmoothOpenSet Ω ∧ Bornology.IsBounded Ω ∧
      IsOpen W₁ ∧ W₁.Nonempty ∧ W₁ ⊆ exterior Ω ∧
      IsOpen W₂ ∧ W₂.Nonempty ∧ W₂ ⊆ exterior Ω ∧
      Ψhs ∈ B0Submodule E s ∧ ZeroNotDirichletEigenvalue Ω Ψhs ∧
      HasFinitePropagation hs₀.le Ψhs ∧ propagation hs₀.le Ψhs = 1 ∧
      ¬ IsLocalOp hs₀.le Ψhs ∧
      (∀ x ∈ Ω, ∀ y ∈ W₁, propagation hs₀.le Ψhs ≤ dist x y) ∧
      (∀ x ∈ Ω, ∀ y ∈ W₂, propagation hs₀.le Ψhs ≤ dist x y) ∧
      (∀ x ∈ W₁, ∀ y ∈ W₂, propagation hs₀.le Ψhs ≤ dist x y) := by
  intro Ω W₁ W₂
  obtain ⟨c, hc_pos, hc_spec⟩ :=
    exists_pos_zeroNotDirichletEigenvalue_of_norm_lt (E := E) hs₀ hs₁ (isBounded_ball (x := 0)
      (r := 1))
  obtain ⟨Ψ, hΨ_norm, hΨ_l2bd, _, hΨ_prop, hΨ_nonlocal⟩ :=
    example1_exists_operator (E := E) hs₀.le (half_pos hc_pos) zero_lt_one
  refine ⟨Ψ, isSmoothOpenSet_ball 0 zero_lt_one, isBounded_ball,
    isOpen_ball, ⟨(4 : ℝ) • e, mem_ball_self zero_lt_one⟩, ?_,
    isOpen_ball, ⟨(-4 : ℝ) • e, mem_ball_self zero_lt_one⟩, ?_,
    l2OpToHsNegCLM_mem_B0Submodule Ψ, ?_,
    hasFinitePropagation_l2OpToHsNegCLM hs₀.le ((hasL2FinitePropagation_iff Ψ).mpr ⟨1, hΨ_l2bd⟩),
    hΨ_prop, hΨ_nonlocal, ?_, ?_, ?_⟩
  · intro y hy
    rw [mem_exterior_iff]
    intro hcl
    have hle : ‖y‖ ≤ 1 := by
      have hsub : closure Ω ⊆ closedBall (0 : E) 1 := closure_ball_subset_closedBall
      simpa [mem_closedBall, dist_zero_right] using hsub hcl
    have hy' : ‖y - (4 : ℝ) • e‖ < 1 := by simpa [W₁, mem_ball, dist_eq_norm] using hy
    have htri : ‖(4 : ℝ) • e‖ ≤ ‖y‖ + ‖y - (4 : ℝ) • e‖ := by
      calc ‖(4 : ℝ) • e‖ = ‖y - (y - (4 : ℝ) • e)‖ := by congr 1; abel
        _ ≤ ‖y‖ + ‖y - (4 : ℝ) • e‖ := norm_sub_le _ _
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), he, mul_one] at htri
    linarith
  · intro y hy
    rw [mem_exterior_iff]
    intro hcl
    have hle : ‖y‖ ≤ 1 := by
      have hsub : closure Ω ⊆ closedBall (0 : E) 1 := closure_ball_subset_closedBall
      simpa [mem_closedBall, dist_zero_right] using hsub hcl
    have hy' : ‖y - (-4 : ℝ) • e‖ < 1 := by simpa [W₂, mem_ball, dist_eq_norm] using hy
    have htri : ‖(-4 : ℝ) • e‖ ≤ ‖y‖ + ‖y - (-4 : ℝ) • e‖ := by
      calc ‖(-4 : ℝ) • e‖ = ‖y - (y - (-4 : ℝ) • e)‖ := by congr 1; abel
        _ ≤ ‖y‖ + ‖y - (-4 : ℝ) • e‖ := norm_sub_le _ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_neg (by norm_num), he, mul_one] at htri
    linarith
  · refine hc_spec (l2OpToHsNegCLM E s Ψ) ?_
    exact (norm_l2OpToHsNegCLM_apply_le Ψ).trans_lt (hΨ_norm.trans_lt (half_lt_self hc_pos))
  · intro x hx y hy
    rw [hΨ_prop, dist_eq_norm]
    have hx' : ‖x‖ < 1 := by simpa [Ω, mem_ball, dist_zero_right] using hx
    have hy' : ‖y - (4 : ℝ) • e‖ < 1 := by simpa [W₁, mem_ball, dist_eq_norm] using hy
    have htri : ‖(4 : ℝ) • e‖ ≤ ‖x‖ + ‖x - y‖ + ‖y - (4 : ℝ) • e‖ := by
      calc ‖(4 : ℝ) • e‖ = ‖x - (x - y) - (y - (4 : ℝ) • e)‖ := by congr 1; abel
        _ ≤ ‖x - (x - y)‖ + ‖y - (4 : ℝ) • e‖ := norm_sub_le _ _
        _ ≤ ‖x‖ + ‖x - y‖ + ‖y - (4 : ℝ) • e‖ := by linarith [norm_sub_le x (x - y)]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), he, mul_one] at htri
    linarith
  · intro x hx y hy
    rw [hΨ_prop, dist_eq_norm]
    have hx' : ‖x‖ < 1 := by simpa [Ω, mem_ball, dist_zero_right] using hx
    have hy' : ‖y - (-4 : ℝ) • e‖ < 1 := by simpa [W₂, mem_ball, dist_eq_norm] using hy
    have htri : ‖(-4 : ℝ) • e‖ ≤ ‖x‖ + ‖x - y‖ + ‖y - (-4 : ℝ) • e‖ := by
      calc ‖(-4 : ℝ) • e‖ = ‖x - (x - y) - (y - (-4 : ℝ) • e)‖ := by congr 1; abel
        _ ≤ ‖x - (x - y)‖ + ‖y - (-4 : ℝ) • e‖ := norm_sub_le _ _
        _ ≤ ‖x‖ + ‖x - y‖ + ‖y - (-4 : ℝ) • e‖ := by linarith [norm_sub_le x (x - y)]
    rw [norm_smul, Real.norm_eq_abs, abs_of_neg (by norm_num), he, mul_one] at htri
    linarith
  · intro x hx y hy
    rw [hΨ_prop, dist_eq_norm]
    have hx' : ‖x - (4 : ℝ) • e‖ < 1 := by simpa [W₁, mem_ball, dist_eq_norm] using hx
    have hy' : ‖y - (-4 : ℝ) • e‖ < 1 := by simpa [W₂, mem_ball, dist_eq_norm] using hy
    have htri : ‖(8 : ℝ) • e‖ ≤ ‖x - (4 : ℝ) • e‖ + ‖x - y‖ + ‖y - (-4 : ℝ) • e‖ := by
      have heq : (8 : ℝ) • e = -(x - (4 : ℝ) • e) + (x - y) + (y - (-4 : ℝ) • e) := by
        module
      calc ‖(8 : ℝ) • e‖ = ‖(-(x - (4 : ℝ) • e) + (x - y)) + (y - (-4 : ℝ) • e)‖ := by
            rw [heq]
        _ ≤ ‖-(x - (4 : ℝ) • e) + (x - y)‖ + ‖y - (-4 : ℝ) • e‖ := norm_add_le _ _
        _ ≤ ‖-(x - (4 : ℝ) • e)‖ + ‖x - y‖ + ‖y - (-4 : ℝ) • e‖ := by
            linarith [norm_add_le (-(x - (4 : ℝ) • e)) (x - y)]
        _ = ‖x - (4 : ℝ) • e‖ + ‖x - y‖ + ‖y - (-4 : ℝ) • e‖ := by rw [norm_neg]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), he, mul_one] at htri
    linarith

/-- **Joint intended-domain witness for quasilocal UCP, quantitative Runge, and uniqueness
(Theorems 1.2, 5.1, 1.3, Proposition 4.6, and Corollary 6.3)**:
for `[Nontrivial E]`, `0 < s < 1`, and any unit vector `e : E` (`‖e‖ = 1`), on the smooth bounded
unit ball `Ω = ball 0 1` and the smooth unbounded opposite paraboloids `W₁ = posParaboloid e` and
`W₂ = negParaboloid e`, there exist a positive vanishing decay function `μ` and a bounded
operator `Ψ : Lp ℝ 2 volume →L[ℝ] Lp ℝ 2 volume` that is `μ`-quasilocal, does **not** have finite
propagation, satisfies `ZeroNotDirichletEigenvalue`, and satisfies `SatisfiesDecayCondition` on
both `W₁` and `W₂` with `M = ‖Ψ‖` (hence also for any `Ψ₂` with `‖Ψ₂‖ ≤ ‖Ψ‖`, e.g. `Ψ₂ = 0` or
`Ψ₂ = t • Ψ` with `|t| ≤ 1`). -/
theorem exists_joint_witness_quasilocal [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {e : E} (he : ‖e‖ = 1) :
    let Ω : Set E := ball (0 : E) 1
    let W₁ : Set E := posParaboloid e
    let W₂ : Set E := negParaboloid e
    ∃ (μ : ℝ → ℝ) (Ψ : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)),
      IsSmoothOpenSet Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
      IsSmoothOpenSet W₁ ∧ ¬ Bornology.IsBounded W₁ ∧ W₁ ⊆ exterior Ω ∧
      IsSmoothOpenSet W₂ ∧ ¬ Bornology.IsBounded W₂ ∧ W₂ ⊆ exterior Ω ∧
      (∀ x₁ ∈ W₁, ∀ x₂ ∈ W₂, max (Metric.infDist x₁ Ω) (Metric.infDist x₂ Ω) ≤ dist x₁ x₂) ∧
      (∀ r > 0, 0 < μ r) ∧ Tendsto μ atTop (𝓝 0) ∧
      ZeroNotDirichletEigenvalue Ω (l2OpToHsNegCLM E s Ψ) ∧
      IsL2Quasilocal Ψ μ ∧ IsQuasilocal hs₀.le (l2OpToHsNegCLM E s Ψ) μ ∧
      ¬ HasL2FinitePropagation Ψ ∧ ¬ HasFinitePropagation hs₀.le (l2OpToHsNegCLM E s Ψ) ∧
      SatisfiesDecayCondition E s Ω W₁ ‖Ψ‖ μ ∧
      SatisfiesDecayCondition E s Ω W₂ ‖Ψ‖ μ := by
  intro Ω W₁ W₂
  obtain ⟨hΩ_sm, hΩ_bdd, hΩ_ne, hW₁_sm, hW₁_unbdd, hW₁_ext, hW₂_sm, hW₂_unbdd, hW₂_ext, hgeom⟩ :=
    paraboloids_satisfy_quasilocal_geometry he
  obtain ⟨c, hc_pos, hc_spec⟩ :=
    exists_pos_zeroNotDirichletEigenvalue_of_norm_lt (E := E) hs₀ hs₁ hΩ_bdd
  obtain ⟨μ, Ψ, hμ_pos, hμ_tendsto, hdec₁, hdec₂, hΨ_norm, hΨ_l2q, hΨ_hsq, hnot_l2fp,
      hnot_hsfp⟩ :=
    example3_exists_perturbation_two_sets (E := E) hs₀.le (half_pos hc_pos) Ω W₁ W₂
  refine ⟨μ, Ψ, hΩ_sm, hΩ_bdd, hΩ_ne, hW₁_sm, hW₁_unbdd, hW₁_ext, hW₂_sm, hW₂_unbdd, hW₂_ext,
    hgeom, hμ_pos, hμ_tendsto, ?_, hΨ_l2q, hΨ_hsq, hnot_l2fp, hnot_hsfp,
    satisfiesDecayCondition_anti_norm hΨ_norm hdec₁,
    satisfiesDecayCondition_anti_norm hΨ_norm hdec₂⟩
  exact hc_spec (l2OpToHsNegCLM E s Ψ)
    ((norm_l2OpToHsNegCLM_apply_le Ψ).trans_lt (hΨ_norm.trans_lt (half_lt_self hc_pos)))

/-- **Witness for `hbdd` in Example 3**: `f(r) = r⁻¹ + r` is nonnegative on `(0, ∞)` and tends
to `∞`, yet `example3Decay E s Ω W M f` has infimum `0` on every `(0, R]`, forcing every
`example3Decay E s Ω W M f`-quasilocal operator to be local. -/
theorem example3_counterexample_unbounded_near_zero [Nontrivial E] {s M : ℝ} (hs : 0 ≤ s)
    (Ω W : Set E) :
    let f : ℝ → ℝ := fun r ↦ r⁻¹ + r
    (∀ r > 0, 0 ≤ f r) ∧ Tendsto f atTop atTop ∧
    ∀ Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s,
      IsQuasilocal hs Ψ (example3Decay E s Ω W M f) → IsLocalOp hs Ψ := by
  intro f
  have hf_top : Tendsto f atTop atTop := tendsto_atTop_mono' atTop
    ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ by dsimp only [f, id]; linarith [inv_pos.mpr hr])
    tendsto_id
  refine ⟨fun r hr ↦ by dsimp only [f]; positivity, hf_top, fun Ψ hΨ ↦ ?_⟩
  by_contra hnot
  obtain ⟨R, hR, c, hc, hlb⟩ := (exists_quasilocal_not_local_iff (E := E) hs
    (fun r _ ↦ (example3Decay_pos s Ω W M f r).le)
    (tendsto_example3Decay s Ω W M hf_top)).mp ⟨Ψ, hΨ, hnot⟩
  set B : ℝ := max 1 (-Real.log c) + 1
  have hB : 0 < B := by dsimp only [B]; linarith [le_max_left 1 (-Real.log c)]
  set r : ℝ := min R B⁻¹
  have hr_pos : 0 < r := lt_min hR (inv_pos.mpr hB)
  have hle_exp : example3Decay E s Ω W M f r ≤ Real.exp (-max 1 (f r)) :=
    example3Decay_le_exp_neg_max s Ω W M f r
  have hB_le_inv : B ≤ r⁻¹ := by
    rw [← inv_inv B]; exact inv_anti₀ hr_pos (min_le_right R B⁻¹)
  have hlt_c : Real.exp (-max 1 (f r)) < c := by
    rw [← Real.exp_log hc]; refine Real.exp_lt_exp.mpr ?_
    have hfr : B < f r := by dsimp only [f]; linarith
    have : -Real.log c < max 1 (f r) := lt_of_le_of_lt (le_max_right 1 (-Real.log c))
      (lt_of_lt_of_le (by dsimp only [B]; linarith) (hfr.le.trans (le_max_right 1 (f r))))
    linarith
  linarith [hlb r ⟨hr_pos, min_le_left R B⁻¹⟩]

end JointWitnesses

end Papers.arxiv_2110_11063
