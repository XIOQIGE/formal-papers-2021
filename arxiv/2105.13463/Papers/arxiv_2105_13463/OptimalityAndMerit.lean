module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Lampariello, Gianluca Priori,
   Simone Sagratella, "On the solution of monotone nested variational inequalities",
   arXiv:2105.13463, https://arxiv.org/abs/2105.13463. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13463.Defs

/-!
# Approximate Optimality Transfer, Merit Bounds, and Inner Averaging for PATA

This module establishes the primal and dual approximate optimality transfer bounds for Tikhonov
subproblems, the equivalence between approximate primal variational inequality solutions and the
natural residual merit function, the lower-level residual bound, the dual-to-natural-residual
error estimate, and the Fejér-type ergodic averaging inequality for the inner projection cycle of
the Projected Averaging Tikhonov Algorithm (`arXiv:2105.13463`).

All results in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2105.13463».approxVISol_tikhonov_imp_upper` and
  `Papers.«arxiv-2105.13463».approxVISol_tikhonov_imp_lower`: upper-level approximate optimality
  and lower-level approximate feasibility from an approximate primal Tikhonov subproblem solution.
- `Papers.«arxiv-2105.13463».approxDualVISol_tikhonov_imp_upper` and
  `Papers.«arxiv-2105.13463».approxDualVISol_tikhonov_imp_lower`: dual counterparts for an
  approximate dual Tikhonov subproblem solution.
- `Papers.«arxiv-2105.13463».isApproxVISol_imp_naturalResidual_le` and
  `Papers.«arxiv-2105.13463».naturalResidual_le_imp_isApproxVISol`: quantitative equivalence
  between primal approximate VI solutions and natural residual bounds.
- `Papers.«arxiv-2105.13463».naturalResidual_lower_le`: upper bound on the lower-level natural
  residual in terms of the Tikhonov residual and $\tau^{-1}\Vert G(z)\Vert$.
- `Papers.«arxiv-2105.13463».approxDualVISol_imp_naturalResidual_le`: natural residual bound from a
  dual approximate VI solution for Lipschitz operators with constant $L_\Phi < 1$.
- `Papers.«arxiv-2105.13463».innerProjSeq`, `Papers.«arxiv-2105.13463».innerAvgSeq`,
  `Papers.«arxiv-2105.13463».innerAvgSeq_dual_gap_bound`, and
  `Papers.«arxiv-2105.13463».pataSeq_inner_cycle_eq`: inner-cycle projection and weighted averaging
  recurrence, ergodic dual-gap bound, and correspondence with `pataSeq` between restarts.

## Source correspondence

- `th: upper level optimality`, `eq: problem inexact optimality`, `eq: problem inexact feasibility`:
  `approxVISol_tikhonov_imp_upper`, `approxVISol_tikhonov_imp_lower`.
- `th: upper level optimality dual`, `eq: problem inexact optimality dual`,
  `eq: problem inexact feasibility dual`: `approxDualVISol_tikhonov_imp_upper`,
  `approxDualVISol_tikhonov_imp_lower`.
- `th: inexact feasibility relations`: `isApproxVISol_imp_naturalResidual_le`,
  `naturalResidual_le_imp_isApproxVISol`.
- `th:stopmeasure`, `eq:Vuppbound`: `naturalResidual_lower_le`.
- `eq: dual to natural errors`: `approxDualVISol_imp_naturalResidual_le`.
- `eq:twocases 2`, `eq:intermaver 2`, `al:algo`: `innerProjSeq`, `innerAvgSeq`,
  `innerAvgSeq_dual_gap_bound`, `pataSeq_inner_cycle_eq`.
-/

namespace Papers.arxiv_2105_13463

public section

section TikhonovTransfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Upper-level approximate optimality transfer (`eq: problem inexact optimality`): if `x` is an
`ε_sub`-approximate primal solution of the Tikhonov subproblem `VI(Y, Φ_τ)` with `τ > 0` and
`F` is monotone on `Y`, then `inner ℝ (G x) (y - x) ≥ -ε_up` for all `y ∈ solSet Y F` whenever
`ε_up ≥ ε_sub * τ`. -/
theorem approxVISol_tikhonov_imp_upper {Y : Set E} {F G : E → E}
    (hF_mono : GameTheory.IsMonotoneOperatorOn Y F) {τ ε_sub ε_up : ℝ} (hτ : 0 < τ)
    {x : E} (hx : IsApproxVISol Y (tikhonovOp F G τ) ε_sub x) (hε : ε_sub * τ ≤ ε_up) :
    ∀ y ∈ solSet Y F, -ε_up ≤ inner ℝ (G x) (y - x) := by
  rw [isApproxVISol_iff] at hx
  obtain ⟨hxY, hx_vi⟩ := hx
  intro y hy
  have hyY : y ∈ Y := solSet_subset hy
  have hsub : -ε_sub ≤ inner ℝ (tikhonovOp F G τ x) (y - x) := hx_vi y hyY
  rw [tikhonovOp_apply, inner_add_left, real_inner_smul_left] at hsub
  have hmul : -ε_sub * τ ≤ τ * inner ℝ (F x) (y - x) + inner ℝ (G x) (y - x) := by
    have h1 : τ * (-ε_sub) ≤ τ * (inner ℝ (F x) (y - x) + τ⁻¹ * inner ℝ (G x) (y - x)) :=
      mul_le_mul_of_nonneg_left hsub hτ.le
    have h2 : τ * (inner ℝ (F x) (y - x) + τ⁻¹ * inner ℝ (G x) (y - x)) =
        τ * inner ℝ (F x) (y - x) + inner ℝ (G x) (y - x) := by
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]
    linarith
  have hmono_ineq : inner ℝ (F x) (y - x) ≤ inner ℝ (F y) (y - x) := by
    rw [GameTheory.isMonotoneOperatorOn_iff] at hF_mono
    have hm := hF_mono y hyY x hxY
    rw [inner_sub_left] at hm
    linarith
  have hsol_ineq : inner ℝ (F y) (y - x) ≤ 0 := by
    rw [mem_solSet_iff, GameTheory.isVariationalInequalitySol_iff] at hy
    have hs := hy.2 x hxY
    have hneg : y - x = -(x - y) := by abel
    rw [hneg, inner_neg_right]
    linarith
  have hτF : τ * inner ℝ (F x) (y - x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hτ.le (hmono_ineq.trans hsol_ineq)
  linarith

/-- Lower-level approximate feasibility transfer (`eq: problem inexact feasibility`): if `x` is an
`ε_sub`-approximate primal solution of `VI(Y, Φ_τ)` with `τ > 0`, `Y` is compact, and `G` is
continuous on `Y`, then `x` is an `ε_low`-approximate primal solution of `VI(Y, F)` whenever
`ε_low ≥ ε_sub + τ⁻¹ * (opSupNorm Y G * Metric.diam Y)`. -/
theorem approxVISol_tikhonov_imp_lower {Y : Set E} (hY_comp : IsCompact Y) {F G : E → E}
    (hG_cont : ContinuousOn G Y) {τ ε_sub ε_low : ℝ} (hτ : 0 < τ)
    {x : E} (hx : IsApproxVISol Y (tikhonovOp F G τ) ε_sub x)
    (hε : ε_sub + τ⁻¹ * (opSupNorm Y G * Metric.diam Y) ≤ ε_low) :
    IsApproxVISol Y F ε_low x := by
  rw [isApproxVISol_iff] at hx ⊢
  obtain ⟨hxY, hx_vi⟩ := hx
  refine ⟨hxY, fun y hyY ↦ ?_⟩
  have hsub : -ε_sub ≤ inner ℝ (tikhonovOp F G τ x) (y - x) := hx_vi y hyY
  rw [tikhonovOp_apply, inner_add_left, real_inner_smul_left] at hsub
  have hG_bound : inner ℝ (G x) (y - x) ≤ opSupNorm Y G * Metric.diam Y := by
    calc inner ℝ (G x) (y - x)
        ≤ ‖G x‖ * ‖y - x‖ := real_inner_le_norm (G x) (y - x)
      _ ≤ opSupNorm Y G * Metric.diam Y :=
          mul_le_mul (norm_le_opSupNorm hY_comp hG_cont hxY)
            (norm_sub_le_diam hY_comp hyY hxY) (norm_nonneg _)
            ((norm_nonneg (G x)).trans (norm_le_opSupNorm hY_comp hG_cont hxY))
  have hinv_G : τ⁻¹ * inner ℝ (G x) (y - x) ≤ τ⁻¹ * (opSupNorm Y G * Metric.diam Y) :=
    mul_le_mul_of_nonneg_left hG_bound (inv_nonneg.mpr hτ.le)
  linarith

/-- Upper-level dual approximate optimality transfer (`eq: problem inexact optimality dual`): if
`x` is an `ε_sub_dual`-approximate dual solution of `VI(Y, Φ_τ)` with `τ > 0`, then
`inner ℝ (G y) (y - x) ≥ -ε_up_dual` for all `y ∈ solSet Y F` whenever
`ε_up_dual ≥ ε_sub_dual * τ`. -/
theorem approxDualVISol_tikhonov_imp_upper {Y : Set E} {F G : E → E}
    {τ ε_sub_dual ε_up_dual : ℝ} (hτ : 0 < τ)
    {x : E} (hx : IsApproxDualVISol Y (tikhonovOp F G τ) ε_sub_dual x)
    (hε : ε_sub_dual * τ ≤ ε_up_dual) :
    ∀ y ∈ solSet Y F, -ε_up_dual ≤ inner ℝ (G y) (y - x) := by
  rw [isApproxDualVISol_iff] at hx
  obtain ⟨hxY, hx_vi⟩ := hx
  intro y hy
  have hyY : y ∈ Y := solSet_subset hy
  have hsub : -ε_sub_dual ≤ inner ℝ (tikhonovOp F G τ y) (y - x) := hx_vi y hyY
  rw [tikhonovOp_apply, inner_add_left, real_inner_smul_left] at hsub
  have hmul : -ε_sub_dual * τ ≤ τ * inner ℝ (F y) (y - x) + inner ℝ (G y) (y - x) := by
    have h1 : τ * (-ε_sub_dual) ≤ τ * (inner ℝ (F y) (y - x) + τ⁻¹ * inner ℝ (G y) (y - x)) :=
      mul_le_mul_of_nonneg_left hsub hτ.le
    have h2 : τ * (inner ℝ (F y) (y - x) + τ⁻¹ * inner ℝ (G y) (y - x)) =
        τ * inner ℝ (F y) (y - x) + inner ℝ (G y) (y - x) := by
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]
    linarith
  have hsol_ineq : inner ℝ (F y) (y - x) ≤ 0 := by
    rw [mem_solSet_iff, GameTheory.isVariationalInequalitySol_iff] at hy
    have hs := hy.2 x hxY
    have hneg : y - x = -(x - y) := by abel
    rw [hneg, inner_neg_right]
    linarith
  have hτF : τ * inner ℝ (F y) (y - x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hτ.le hsol_ineq
  linarith

/-- Lower-level dual approximate feasibility transfer (`eq: problem inexact feasibility dual`):
if `x` is an `ε_sub_dual`-approximate dual solution of `VI(Y, Φ_τ)` with `τ > 0`, `Y` is compact,
and `G` is continuous on `Y`, then `x` is an `ε_low_dual`-approximate dual solution of `VI(Y, F)`
whenever `ε_low_dual ≥ ε_sub_dual + τ⁻¹ * (opSupNorm Y G * Metric.diam Y)`. -/
theorem approxDualVISol_tikhonov_imp_lower {Y : Set E} (hY_comp : IsCompact Y) {F G : E → E}
    (hG_cont : ContinuousOn G Y) {τ ε_sub_dual ε_low_dual : ℝ} (hτ : 0 < τ)
    {x : E} (hx : IsApproxDualVISol Y (tikhonovOp F G τ) ε_sub_dual x)
    (hε : ε_sub_dual + τ⁻¹ * (opSupNorm Y G * Metric.diam Y) ≤ ε_low_dual) :
    IsApproxDualVISol Y F ε_low_dual x := by
  rw [isApproxDualVISol_iff] at hx ⊢
  obtain ⟨hxY, hx_vi⟩ := hx
  refine ⟨hxY, fun y hyY ↦ ?_⟩
  have hsub : -ε_sub_dual ≤ inner ℝ (tikhonovOp F G τ y) (y - x) := hx_vi y hyY
  rw [tikhonovOp_apply, inner_add_left, real_inner_smul_left] at hsub
  have hG_bound : inner ℝ (G y) (y - x) ≤ opSupNorm Y G * Metric.diam Y := by
    calc inner ℝ (G y) (y - x)
        ≤ ‖G y‖ * ‖y - x‖ := real_inner_le_norm (G y) (y - x)
      _ ≤ opSupNorm Y G * Metric.diam Y :=
          mul_le_mul (norm_le_opSupNorm hY_comp hG_cont hyY)
            (norm_sub_le_diam hY_comp hyY hxY) (norm_nonneg _)
            ((norm_nonneg (G y)).trans (norm_le_opSupNorm hY_comp hG_cont hyY))
  have hinv_G : τ⁻¹ * inner ℝ (G y) (y - x) ≤ τ⁻¹ * (opSupNorm Y G * Metric.diam Y) :=
    mul_le_mul_of_nonneg_left hG_bound (inv_nonneg.mpr hτ.le)
  linarith

end TikhonovTransfer

section MeritBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Forward direction of the natural-residual equivalence (`th: inexact feasibility relations`):
if `x` is an `ε`-approximate primal solution of `VI(K, Ψ)` with `ε ≥ 0`, then its natural residual
is at most `ε_hat` for every `ε_hat ≥ √ε`. -/
theorem isApproxVISol_imp_naturalResidual_le {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {Ψ : E → E} {ε ε_hat : ℝ} {x : E}
    (hx : IsApproxVISol K Ψ ε x) (hε_hat : Real.sqrt ε ≤ ε_hat) :
    naturalResidual K hne hcomp hconv Ψ x ≤ ε_hat := by
  rw [isApproxVISol_iff] at hx
  obtain ⟨hxK, hx_vi⟩ := hx
  set z := GameTheory.hilbertProjection K hne hcomp hconv (x - Ψ x)
  have hzK : z ∈ K := GameTheory.hilbertProjection_mem K hne hcomp hconv (x - Ψ x)
  have hproj : inner ℝ ((x - Ψ x) - z) (x - z) ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv (x - Ψ x) hxK
  have hid : Ψ x = -(z - x) - ((x - Ψ x) - z) := by abel
  have hvi : -ε ≤ inner ℝ (Ψ x) (z - x) := hx_vi z hzK
  have hinner : inner ℝ (Ψ x) (z - x) =
      -‖z - x‖ ^ 2 + inner ℝ ((x - Ψ x) - z) (x - z) := by
    calc inner ℝ (Ψ x) (z - x)
        = inner ℝ (-(z - x) - ((x - Ψ x) - z)) (z - x) := by rw [← hid]
      _ = -inner ℝ (z - x) (z - x) - inner ℝ ((x - Ψ x) - z) (z - x) := by
          rw [inner_sub_left, inner_neg_left]
      _ = -‖z - x‖ ^ 2 + inner ℝ ((x - Ψ x) - z) (x - z) := by
          have hneg : z - x = -(x - z) := by abel
          rw [real_inner_self_eq_norm_sq, hneg, inner_neg_right, sub_neg_eq_add]
  have hsq : ‖z - x‖ ^ 2 ≤ ε := by linarith
  rw [naturalResidual_def]
  exact (Real.le_sqrt_of_sq_le hsq).trans hε_hat

/-- Converse direction of the natural-residual equivalence (`th: inexact feasibility relations`):
if `x ∈ K` has natural residual at most `ε_hat` on a compact convex set `K` with `Ψ` continuous
on `K`, then `x` is an `ε`-approximate primal solution of `VI(K, Ψ)` whenever
`ε ≥ (Metric.diam K + opSupNorm K Ψ) * ε_hat`. -/
theorem naturalResidual_le_imp_isApproxVISol {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (hK_comp : IsCompact K) {Ψ : E → E}
    (hΨ_cont : ContinuousOn Ψ K) {x : E} (hx : x ∈ K) {ε ε_hat : ℝ}
    (hres : naturalResidual K hne hcomp hconv Ψ x ≤ ε_hat)
    (hε : (Metric.diam K + opSupNorm K Ψ) * ε_hat ≤ ε) :
    IsApproxVISol K Ψ ε x := by
  rw [isApproxVISol_iff]
  refine ⟨hx, fun y hyK ↦ ?_⟩
  set z := GameTheory.hilbertProjection K hne hcomp hconv (x - Ψ x)
  have hzK : z ∈ K := GameTheory.hilbertProjection_mem K hne hcomp hconv (x - Ψ x)
  have hproj : inner ℝ ((x - Ψ x) - z) (y - z) ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv (x - Ψ x) hyK
  have hsplit : y - x = (y - z) + (z - x) := by abel
  have hid : Ψ x = (x - z) - ((x - Ψ x) - z) := by abel
  have hdecomp : inner ℝ (Ψ x) (y - x) =
      -inner ℝ (z - x) (y - z) - inner ℝ ((x - Ψ x) - z) (y - z) +
        inner ℝ (Ψ x) (z - x) := by
    rw [hsplit, inner_add_right]
    conv_lhs =>
      arg 1
      rw [hid, inner_sub_left]
    have hneg : x - z = -(z - x) := by abel
    rw [hneg, inner_neg_left]
  have hb1 : -‖y - z‖ * ‖z - x‖ ≤ -inner ℝ (z - x) (y - z) := by
    have hcs := real_inner_le_norm (z - x) (y - z)
    linarith [mul_comm ‖z - x‖ ‖y - z‖]
  have hb2 : -‖Ψ x‖ * ‖z - x‖ ≤ inner ℝ (Ψ x) (z - x) := by
    have hcs := real_inner_le_norm (Ψ x) (-(z - x))
    rw [inner_neg_right, norm_neg] at hcs
    linarith
  have hres' : ‖z - x‖ ≤ ε_hat := by
    rw [naturalResidual_def] at hres
    exact hres
  have hsum_le : (‖y - z‖ + ‖Ψ x‖) * ‖z - x‖ ≤ (Metric.diam K + opSupNorm K Ψ) * ε_hat := by
    have h1 : ‖y - z‖ + ‖Ψ x‖ ≤ Metric.diam K + opSupNorm K Ψ :=
      add_le_add (norm_sub_le_diam hK_comp hyK hzK) (norm_le_opSupNorm hK_comp hΨ_cont hx)
    have hnonneg : 0 ≤ ‖y - z‖ + ‖Ψ x‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    exact mul_le_mul h1 hres' (norm_nonneg _) (hnonneg.trans h1)
  linarith

/-- Lower-level natural residual bound (`th:stopmeasure`, `eq:Vuppbound`): for every `τ > 0` and
`z : E`, the lower-level natural residual `naturalResidual Y ... F z` is bounded by
`τ⁻¹ * ‖G z‖ + naturalResidual Y ... (tikhonovOp F G τ) z`. -/
theorem naturalResidual_lower_le {Y : Set E} (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (F G : E → E) {τ : ℝ} (hτ : 0 < τ) (z : E) :
    naturalResidual Y hne hcomp hconv F z ≤
      τ⁻¹ * ‖G z‖ + naturalResidual Y hne hcomp hconv (tikhonovOp F G τ) z := by
  rw [naturalResidual_def, naturalResidual_def]
  set p₁ := GameTheory.hilbertProjection Y hne hcomp hconv (z - F z)
  set p₂ := GameTheory.hilbertProjection Y hne hcomp hconv (z - tikhonovOp F G τ z)
  have hlip : ‖p₁ - p₂‖ ≤ ‖(z - F z) - (z - tikhonovOp F G τ z)‖ := by
    have h := (GameTheory.lipschitzWith_one_hilbertProjection Y hne hcomp hconv).dist_le_mul
      (z - F z) (z - tikhonovOp F G τ z)
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using h
  have hdiff : (z - F z) - (z - tikhonovOp F G τ z) = τ⁻¹ • G z := by
    rw [tikhonovOp_apply]
    abel
  have hnorm_diff : ‖(z - F z) - (z - tikhonovOp F G τ z)‖ = τ⁻¹ * ‖G z‖ := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le)]
  calc ‖p₁ - z‖
      = ‖(p₁ - p₂) + (p₂ - z)‖ := by abel_nf
    _ ≤ ‖p₁ - p₂‖ + ‖p₂ - z‖ := norm_add_le _ _
    _ ≤ τ⁻¹ * ‖G z‖ + ‖p₂ - z‖ := by linarith [hlip, hnorm_diff]

/-- Dual-to-natural-residual error bound (`eq: dual to natural errors`): if `Ψ` is Lipschitz on
`Y` with constant `LΦ < 1` and `x` is an `ε_dual`-approximate dual solution of `VI(Y, Ψ)` with
`ε_dual ≥ 0`, then `naturalResidual Y ... Ψ x ≤ √ε_dual / √(1 - LΦ)`. -/
theorem approxDualVISol_imp_naturalResidual_le {Y : Set E} (hne : Y.Nonempty)
    (hcomp : IsComplete Y) (hconv : Convex ℝ Y) {Ψ : E → E} {LΦ : ℝ} (hLΦ : LΦ < 1)
    (hLip : ∀ x ∈ Y, ∀ y ∈ Y, ‖Ψ x - Ψ y‖ ≤ LΦ * ‖x - y‖) {ε_dual : ℝ}
    (hε_dual : 0 ≤ ε_dual) {x : E} (hx : IsApproxDualVISol Y Ψ ε_dual x) :
    naturalResidual Y hne hcomp hconv Ψ x ≤ Real.sqrt ε_dual / Real.sqrt (1 - LΦ) := by
  rw [isApproxDualVISol_iff] at hx
  obtain ⟨hxY, hx_vi⟩ := hx
  set v := GameTheory.hilbertProjection Y hne hcomp hconv (x - Ψ x)
  have hvY : v ∈ Y := GameTheory.hilbertProjection_mem Y hne hcomp hconv (x - Ψ x)
  have hdual : inner ℝ (Ψ v) (x - v) ≤ ε_dual := by
    have h1 := hx_vi v hvY
    have hneg : v - x = -(x - v) := by abel
    rw [hneg, inner_neg_right] at h1
    linarith
  have hproj : inner ℝ ((x - Ψ x) - v) (x - v) ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv (x - Ψ x) hxY
  have hid : Ψ v = (x - v) - ((x - Ψ x) - v) - (Ψ x - Ψ v) := by abel
  have hdecomp : inner ℝ (Ψ v) (x - v) =
      ‖x - v‖ ^ 2 - inner ℝ ((x - Ψ x) - v) (x - v) - inner ℝ (Ψ x - Ψ v) (x - v) := by
    calc inner ℝ (Ψ v) (x - v)
        = inner ℝ ((x - v) - ((x - Ψ x) - v) - (Ψ x - Ψ v)) (x - v) := by rw [← hid]
      _ = inner ℝ (x - v) (x - v) - inner ℝ ((x - Ψ x) - v) (x - v) -
            inner ℝ (Ψ x - Ψ v) (x - v) := by
          rw [inner_sub_left, inner_sub_left]
      _ = ‖x - v‖ ^ 2 - inner ℝ ((x - Ψ x) - v) (x - v) -
            inner ℝ (Ψ x - Ψ v) (x - v) := by
          rw [real_inner_self_eq_norm_sq]
  have hlip_inner : inner ℝ (Ψ x - Ψ v) (x - v) ≤ LΦ * ‖x - v‖ ^ 2 := by
    calc inner ℝ (Ψ x - Ψ v) (x - v)
        ≤ ‖Ψ x - Ψ v‖ * ‖x - v‖ := real_inner_le_norm _ _
      _ ≤ (LΦ * ‖x - v‖) * ‖x - v‖ :=
          mul_le_mul_of_nonneg_right (hLip x hxY v hvY) (norm_nonneg _)
      _ = LΦ * ‖x - v‖ ^ 2 := by ring
  have hquad : (1 - LΦ) * ‖x - v‖ ^ 2 ≤ ε_dual := by
    have h1 : (1 - LΦ) * ‖x - v‖ ^ 2 = ‖x - v‖ ^ 2 - LΦ * ‖x - v‖ ^ 2 := by ring
    linarith
  have hpos : 0 < 1 - LΦ := sub_pos.mpr hLΦ
  have hsq_le : ‖v - x‖ ^ 2 ≤ ε_dual / (1 - LΦ) := by
    rw [norm_sub_rev]
    exact (le_div_iff₀' hpos).mpr hquad
  rw [naturalResidual_def, ← Real.sqrt_div hε_dual]
  exact Real.le_sqrt_of_sq_le hsq_le

end MeritBounds

section InnerAveraging

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Projected gradient-type sequence `y^0 = y₀`, `y^{m+1} = P_Y(y^m - γ^m Ψ(y^m))` inside a single
inner subproblem cycle of PATA (`al:algo`, step `(S.2)`). -/
noncomputable def innerProjSeq (Y : Set E) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (Ψ : E → E) (gamma : ℕ → ℝ) (y₀ : E) : ℕ → E
  | 0 => y₀
  | m + 1 =>
      let ym := innerProjSeq Y hne hcomp hconv Ψ gamma y₀ m
      GameTheory.hilbertProjection Y hne hcomp hconv (ym - gamma m • Ψ ym)

/-- Value of `innerProjSeq` at `0`. -/
@[simp]
lemma innerProjSeq_zero (Y : Set E) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (Ψ : E → E) (gamma : ℕ → ℝ) (y₀ : E) :
    innerProjSeq Y hne hcomp hconv Ψ gamma y₀ 0 = y₀ := by
  unfold innerProjSeq
  rfl

/-- Step recurrence for `innerProjSeq`. -/
lemma innerProjSeq_succ (Y : Set E) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (Ψ : E → E) (gamma : ℕ → ℝ) (y₀ : E) (m : ℕ) :
    innerProjSeq Y hne hcomp hconv Ψ gamma y₀ (m + 1) =
      GameTheory.hilbertProjection Y hne hcomp hconv
        (innerProjSeq Y hne hcomp hconv Ψ gamma y₀ m -
          gamma m • Ψ (innerProjSeq Y hne hcomp hconv Ψ gamma y₀ m)) := by
  conv_lhs => unfold innerProjSeq

/-- Every iterate of `innerProjSeq` lies in `Y` whenever `y₀ ∈ Y`. -/
theorem innerProjSeq_mem {Y : Set E} (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (Ψ : E → E) (gamma : ℕ → ℝ) {y₀ : E} (hy₀ : y₀ ∈ Y) (m : ℕ) :
    innerProjSeq Y hne hcomp hconv Ψ gamma y₀ m ∈ Y := by
  cases m with
  | zero =>
    rw [innerProjSeq_zero]
    exact hy₀
  | succ m =>
    rw [innerProjSeq_succ]
    exact GameTheory.hilbertProjection_mem Y hne hcomp hconv _

/-- Weighted average sequence `z^m = (∑_{j=0}^m γ^j)^{-1} ∑_{j=0}^m γ^j y^j` associated with
`innerProjSeq` (`al:algo`, step `(S.3)`). -/
noncomputable def innerAvgSeq (Y : Set E) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (Ψ : E → E) (gamma : ℕ → ℝ) (y₀ : E) (m : ℕ) : E :=
  (∑ j ∈ Finset.range (m + 1), gamma j)⁻¹ •
    ∑ j ∈ Finset.range (m + 1), gamma j • innerProjSeq Y hne hcomp hconv Ψ gamma y₀ j

/-- Definitional unfolding of `innerAvgSeq`. -/
lemma innerAvgSeq_def (Y : Set E) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (Ψ : E → E) (gamma : ℕ → ℝ) (y₀ : E) :
    innerAvgSeq Y hne hcomp hconv Ψ gamma y₀ = fun m ↦
      (∑ j ∈ Finset.range (m + 1), gamma j)⁻¹ •
        ∑ j ∈ Finset.range (m + 1), gamma j • innerProjSeq Y hne hcomp hconv Ψ gamma y₀ j := by
  unfold innerAvgSeq
  rfl

/-- Pointwise evaluation of `innerAvgSeq`. -/
lemma innerAvgSeq_apply (Y : Set E) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (Ψ : E → E) (gamma : ℕ → ℝ) (y₀ : E) (m : ℕ) :
    innerAvgSeq Y hne hcomp hconv Ψ gamma y₀ m =
      (∑ j ∈ Finset.range (m + 1), gamma j)⁻¹ •
        ∑ j ∈ Finset.range (m + 1), gamma j • innerProjSeq Y hne hcomp hconv Ψ gamma y₀ j := by
  unfold innerAvgSeq
  rfl

/-- Every averaged iterate `innerAvgSeq ... m` lies in `Y` when `y₀ ∈ Y` and `gamma j > 0`. -/
theorem innerAvgSeq_mem {Y : Set E} (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (Ψ : E → E) {gamma : ℕ → ℝ} (hgamma : ∀ j, 0 < gamma j)
    {y₀ : E} (hy₀ : y₀ ∈ Y) (m : ℕ) :
    innerAvgSeq Y hne hcomp hconv Ψ gamma y₀ m ∈ Y := by
  rw [innerAvgSeq_apply]
  set I := Finset.range (m + 1)
  set S := ∑ j ∈ I, gamma j
  have hS : 0 < S := Finset.sum_pos (fun j _ ↦ hgamma j) Finset.nonempty_range_add_one
  have hsum_eq : S⁻¹ • ∑ j ∈ I, gamma j • innerProjSeq Y hne hcomp hconv Ψ gamma y₀ j =
      ∑ j ∈ I, (S⁻¹ * gamma j) • innerProjSeq Y hne hcomp hconv Ψ gamma y₀ j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_smul]
  rw [hsum_eq]
  refine hconv.sum_mem (fun j _ ↦ mul_nonneg (inv_nonneg.mpr hS.le) (hgamma j).le) ?_
    (fun j _ ↦ innerProjSeq_mem hne hcomp hconv Ψ gamma hy₀ j)
  rw [← Finset.mul_sum, inv_mul_cancel₀ hS.ne']

/-- Single-step Fejér-type inequality for `innerProjSeq`. -/
private lemma innerProjSeq_step_fejer {Y : Set E} (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (Ψ : E → E) (gamma : ℕ → ℝ) (y₀ : E) {v : E} (hv : v ∈ Y) (j : ℕ) :
    ‖innerProjSeq Y hne hcomp hconv Ψ gamma y₀ (j + 1) - v‖ ^ 2 ≤
      ‖innerProjSeq Y hne hcomp hconv Ψ gamma y₀ j - v‖ ^ 2 +
        gamma j ^ 2 * ‖Ψ (innerProjSeq Y hne hcomp hconv Ψ gamma y₀ j)‖ ^ 2 +
        2 * gamma j * inner ℝ (Ψ (innerProjSeq Y hne hcomp hconv Ψ gamma y₀ j))
          (v - innerProjSeq Y hne hcomp hconv Ψ gamma y₀ j) := by
  set yj := innerProjSeq Y hne hcomp hconv Ψ gamma y₀ j
  have hproj_v : GameTheory.hilbertProjection Y hne hcomp hconv v = v :=
    GameTheory.hilbertProjection_eq_self hne hcomp hconv hv
  have hlip : ‖innerProjSeq Y hne hcomp hconv Ψ gamma y₀ (j + 1) - v‖ ≤
      ‖(yj - gamma j • Ψ yj) - v‖ := by
    rw [innerProjSeq_succ]
    conv_lhs =>
      rw [← hproj_v]
    have h := (GameTheory.lipschitzWith_one_hilbertProjection Y hne hcomp hconv).dist_le_mul
      (yj - gamma j • Ψ yj) v
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using h
  have hsq : ‖innerProjSeq Y hne hcomp hconv Ψ gamma y₀ (j + 1) - v‖ ^ 2 ≤
      ‖(yj - v) - gamma j • Ψ yj‖ ^ 2 := by
    have hrearr : (yj - gamma j • Ψ yj) - v = (yj - v) - gamma j • Ψ yj := by abel
    rw [← hrearr]
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
      exact hlip)
  have hinner_eq : inner ℝ (yj - v) (Ψ yj) = -inner ℝ (Ψ yj) (v - yj) := by
    rw [real_inner_comm, ← inner_neg_right, neg_sub]
  have hexp : ‖(yj - v) - gamma j • Ψ yj‖ ^ 2 =
      ‖yj - v‖ ^ 2 + gamma j ^ 2 * ‖Ψ yj‖ ^ 2 +
        2 * gamma j * inner ℝ (Ψ yj) (v - yj) := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_smul_right, hinner_eq]
    ring
  linarith

/-- Ergodic dual-gap bound for `innerAvgSeq` (`eq:twocases 2` and `eq:intermaver 2`): when `y₀ ∈ Y`,
`Ψ` is monotone on `Y`, `gamma j > 0`, and `‖Ψ (innerProjSeq ... j)‖ ≤ B` for all `j ≤ m`, every
`v ∈ Y` satisfies
`-(‖y₀ - v‖ ^ 2 + (∑_{j=0}^m (γ^j)^2) B^2) / (2 ∑_{j=0}^m γ^j) ≤`
`inner ℝ (Ψ v) (v - innerAvgSeq ... m)`. -/
theorem innerAvgSeq_dual_gap_bound {Y : Set E} (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) {Ψ : E → E} (hΨ_mono : GameTheory.IsMonotoneOperatorOn Y Ψ)
    {gamma : ℕ → ℝ} (hgamma : ∀ j, 0 < gamma j) {y₀ : E} (hy₀ : y₀ ∈ Y) {B : ℝ}
    (m : ℕ) (hB : ∀ j ≤ m, ‖Ψ (innerProjSeq Y hne hcomp hconv Ψ gamma y₀ j)‖ ≤ B)
    {v : E} (hv : v ∈ Y) :
    -(‖y₀ - v‖ ^ 2 + (∑ j ∈ Finset.range (m + 1), gamma j ^ 2) * B ^ 2) /
        (2 * ∑ j ∈ Finset.range (m + 1), gamma j) ≤
      inner ℝ (Ψ v) (v - innerAvgSeq Y hne hcomp hconv Ψ gamma y₀ m) := by
  set y := innerProjSeq Y hne hcomp hconv Ψ gamma y₀
  set I := Finset.range (m + 1)
  set S := ∑ j ∈ I, gamma j
  have hS : 0 < S := Finset.sum_pos (fun j _ ↦ hgamma j) Finset.nonempty_range_add_one
  have hsum_step : ∑ j ∈ I, ‖y (j + 1) - v‖ ^ 2 ≤
      ∑ j ∈ I, (‖y j - v‖ ^ 2 + gamma j ^ 2 * ‖Ψ (y j)‖ ^ 2 +
        2 * gamma j * inner ℝ (Ψ (y j)) (v - y j)) :=
    Finset.sum_le_sum fun j _ ↦ innerProjSeq_step_fejer hne hcomp hconv Ψ gamma y₀ hv j
  have htel : ∑ j ∈ I, (‖y (j + 1) - v‖ ^ 2 - ‖y j - v‖ ^ 2) =
      ‖y (m + 1) - v‖ ^ 2 - ‖y 0 - v‖ ^ 2 :=
    Finset.sum_range_sub (fun j ↦ ‖y j - v‖ ^ 2) (m + 1)
  have hsum_split : ∑ j ∈ I, (‖y j - v‖ ^ 2 + gamma j ^ 2 * ‖Ψ (y j)‖ ^ 2 +
        2 * gamma j * inner ℝ (Ψ (y j)) (v - y j)) =
      (∑ j ∈ I, ‖y j - v‖ ^ 2) + (∑ j ∈ I, gamma j ^ 2 * ‖Ψ (y j)‖ ^ 2) +
        ∑ j ∈ I, 2 * gamma j * inner ℝ (Ψ (y j)) (v - y j) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsum_diff : ∑ j ∈ I, (‖y (j + 1) - v‖ ^ 2 - ‖y j - v‖ ^ 2) =
      (∑ j ∈ I, ‖y (j + 1) - v‖ ^ 2) - ∑ j ∈ I, ‖y j - v‖ ^ 2 :=
    Finset.sum_sub_distrib _ _
  have hy0_eq : y 0 = y₀ := innerProjSeq_zero Y hne hcomp hconv Ψ gamma y₀
  have hym1_nonneg : 0 ≤ ‖y (m + 1) - v‖ ^ 2 := sq_nonneg _
  have htel_le : -‖y₀ - v‖ ^ 2 ≤
      (∑ j ∈ I, ‖y (j + 1) - v‖ ^ 2) - ∑ j ∈ I, ‖y j - v‖ ^ 2 := by
    rw [← hsum_diff, htel, hy0_eq]
    linarith
  have hB_sum : ∑ j ∈ I, gamma j ^ 2 * ‖Ψ (y j)‖ ^ 2 ≤ (∑ j ∈ I, gamma j ^ 2) * B ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hnorm_sq : ‖Ψ (y j)‖ ^ 2 ≤ B ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg ((norm_nonneg _).trans (hB j hjm))]
        exact hB j hjm)
    exact mul_le_mul_of_nonneg_left hnorm_sq (sq_nonneg _)
  have hmono_sum : ∑ j ∈ I, gamma j * inner ℝ (Ψ (y j)) (v - y j) ≤
      ∑ j ∈ I, gamma j * inner ℝ (Ψ v) (v - y j) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [GameTheory.isMonotoneOperatorOn_iff] at hΨ_mono
    have hm := hΨ_mono v hv (y j) (innerProjSeq_mem hne hcomp hconv Ψ gamma hy₀ j)
    rw [inner_sub_left] at hm
    exact mul_le_mul_of_nonneg_left (by linarith) (hgamma j).le
  have hv_diff : v - innerAvgSeq Y hne hcomp hconv Ψ gamma y₀ m =
      S⁻¹ • ∑ j ∈ I, gamma j • (v - y j) := by
    rw [innerAvgSeq_apply]
    have hv_eq : v = S⁻¹ • ∑ j ∈ I, gamma j • v := by
      rw [← Finset.sum_smul, ← mul_smul, inv_mul_cancel₀ hS.ne', one_smul]
    conv_lhs =>
      arg 1
      rw [hv_eq]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_sub]
  have hinner_avg : inner ℝ (Ψ v) (v - innerAvgSeq Y hne hcomp hconv Ψ gamma y₀ m) =
      S⁻¹ * ∑ j ∈ I, gamma j * inner ℝ (Ψ v) (v - y j) := by
    rw [hv_diff, inner_smul_right, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right]
  have htwo_sum : 2 * ∑ j ∈ I, gamma j * inner ℝ (Ψ (y j)) (v - y j) =
      ∑ j ∈ I, 2 * gamma j * inner ℝ (Ψ (y j)) (v - y j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hkey : -(‖y₀ - v‖ ^ 2 + (∑ j ∈ I, gamma j ^ 2) * B ^ 2) ≤
      2 * S * inner ℝ (Ψ v) (v - innerAvgSeq Y hne hcomp hconv Ψ gamma y₀ m) := by
    rw [hinner_avg]
    have hcancel : 2 * S * (S⁻¹ * ∑ j ∈ I, gamma j * inner ℝ (Ψ v) (v - y j)) =
        2 * ∑ j ∈ I, gamma j * inner ℝ (Ψ v) (v - y j) := by
      calc 2 * S * (S⁻¹ * ∑ j ∈ I, gamma j * inner ℝ (Ψ v) (v - y j))
          = 2 * ((S * S⁻¹) * ∑ j ∈ I, gamma j * inner ℝ (Ψ v) (v - y j)) := by ring
        _ = 2 * ∑ j ∈ I, gamma j * inner ℝ (Ψ v) (v - y j) := by
            rw [mul_inv_cancel₀ hS.ne', one_mul]
    rw [hcancel]
    linarith [hsum_step, htel_le, hsum_split, hB_sum, hmono_sum, htwo_sum]
  rw [div_le_iff₀' (by positivity)]
  exact hkey

/-- Compact-domain corollary of `innerAvgSeq_dual_gap_bound`
(`eq: dual subproblem inexact optimality`):
for compact `Y` and continuous monotone `Ψ`, `innerAvgSeq ... m` is an approximate dual solution
of `VI(Y, Ψ)` with tolerance `(diam(Y)^2 + (∑_{j=0}^m (γ^j)^2) sup_Y ‖Ψ‖^2) / (2 ∑_{j=0}^m γ^j)`. -/
theorem innerAvgSeq_isApproxDualVISol {Y : Set E} (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (hY_comp : IsCompact Y) {Ψ : E → E}
    (hΨ_mono : GameTheory.IsMonotoneOperatorOn Y Ψ) (hΨ_cont : ContinuousOn Ψ Y)
    {gamma : ℕ → ℝ} (hgamma : ∀ j, 0 < gamma j) {y₀ : E} (hy₀ : y₀ ∈ Y) (m : ℕ) :
    IsApproxDualVISol Y Ψ
      ((Metric.diam Y ^ 2 + (∑ j ∈ Finset.range (m + 1), gamma j ^ 2) * opSupNorm Y Ψ ^ 2) /
        (2 * ∑ j ∈ Finset.range (m + 1), gamma j))
      (innerAvgSeq Y hne hcomp hconv Ψ gamma y₀ m) := by
  rw [isApproxDualVISol_iff]
  refine ⟨innerAvgSeq_mem hne hcomp hconv Ψ hgamma hy₀ m, fun v hv ↦ ?_⟩
  have hgap := innerAvgSeq_dual_gap_bound hne hcomp hconv hΨ_mono hgamma hy₀ m
    (fun j _ ↦ norm_le_opSupNorm hY_comp hΨ_cont (innerProjSeq_mem hne hcomp hconv Ψ gamma hy₀ j))
    hv
  have hdiam_sq : ‖y₀ - v‖ ^ 2 ≤ Metric.diam Y ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg ((norm_nonneg _).trans (norm_sub_le_diam hY_comp hy₀ hv))]
      exact norm_sub_le_diam hY_comp hy₀ hv)
  have hS_pos : 0 < 2 * ∑ j ∈ Finset.range (m + 1), gamma j := by
    have hS := Finset.sum_pos (fun j _ ↦ hgamma j) (Finset.nonempty_range_add_one (n := m))
    positivity
  have hfrac :
      -(Metric.diam Y ^ 2 + (∑ j ∈ Finset.range (m + 1), gamma j ^ 2) * opSupNorm Y Ψ ^ 2) /
          (2 * ∑ j ∈ Finset.range (m + 1), gamma j) ≤
        -(‖y₀ - v‖ ^ 2 + (∑ j ∈ Finset.range (m + 1), gamma j ^ 2) * opSupNorm Y Ψ ^ 2) /
          (2 * ∑ j ∈ Finset.range (m + 1), gamma j) :=
    div_le_div_of_nonneg_right (by linarith) hS_pos.le
  rw [neg_div] at hfrac
  exact hfrac.trans hgap

/-- Projection component of `pataNext` (identical in both branches of the outer trigger). -/
private lemma pataNext_y (Y : Set E) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (F G : E → E) (barEps barTau gamma : ℕ → ℝ)
    (k : ℕ) (s : PataIterate E) :
    (pataNext Y hne hcomp hconv F G barEps barTau gamma k s).y =
      GameTheory.hilbertProjection Y hne hcomp hconv
        (s.y - gamma (k - s.restartIdx) • tikhonovOp F G (barTau s.outerIdx) s.y) := by
  by_cases h : IsApproxVISol Y (tikhonovOp F G (barTau s.outerIdx)) (barEps s.outerIdx)
    ((∑ j ∈ Finset.Icc s.restartIdx (k + 1), gamma (j - s.restartIdx))⁻¹ •
      ∑ j ∈ Finset.Icc s.restartIdx (k + 1), gamma (j - s.restartIdx) •
        Function.update s.yHist (k + 1)
          (GameTheory.hilbertProjection Y hne hcomp hconv
            (s.y - gamma (k - s.restartIdx) • tikhonovOp F G (barTau s.outerIdx) s.y)) j)
  · exact congrArg PataIterate.y (dite_eq_left h)
  · exact congrArg PataIterate.y (dite_eq_right h)

/-- Averaged component of `pataNext` (identical in both branches of the outer trigger). -/
private lemma pataNext_z (Y : Set E) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (F G : E → E) (barEps barTau gamma : ℕ → ℝ)
    (k : ℕ) (s : PataIterate E) :
    (pataNext Y hne hcomp hconv F G barEps barTau gamma k s).z =
      (∑ j ∈ Finset.Icc s.restartIdx (k + 1), gamma (j - s.restartIdx))⁻¹ •
        ∑ j ∈ Finset.Icc s.restartIdx (k + 1), gamma (j - s.restartIdx) •
          Function.update s.yHist (k + 1)
            (pataNext Y hne hcomp hconv F G barEps barTau gamma k s).y j := by
  rw [pataNext_y]
  by_cases h : IsApproxVISol Y (tikhonovOp F G (barTau s.outerIdx)) (barEps s.outerIdx)
    ((∑ j ∈ Finset.Icc s.restartIdx (k + 1), gamma (j - s.restartIdx))⁻¹ •
      ∑ j ∈ Finset.Icc s.restartIdx (k + 1), gamma (j - s.restartIdx) •
        Function.update s.yHist (k + 1)
          (GameTheory.hilbertProjection Y hne hcomp hconv
            (s.y - gamma (k - s.restartIdx) • tikhonovOp F G (barTau s.outerIdx) s.y)) j)
  · exact congrArg PataIterate.z (dite_eq_left h)
  · exact congrArg PataIterate.z (dite_eq_right h)

/-- Equivalence between `pataSeq` and `(innerProjSeq, innerAvgSeq)` within a single outer cycle
starting at restart index `k0` with outer index `i₀`. -/
theorem pataSeq_inner_cycle_eq (Y : Set E) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (F G : E → E) (barEps barTau gamma : ℕ → ℝ) (y₀ : E)
    {k0 k i₀ : ℕ} (hk0k : k0 ≤ k)
    (hstay : ∀ j, k0 ≤ j → j < k →
      (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ j).outerIdx = i₀ ∧
        (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ j).restartIdx = k0) :
    (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).y =
      innerProjSeq Y hne hcomp hconv (tikhonovOp F G (barTau i₀)) gamma
        (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k0).y (k - k0) ∧
    (1 ≤ k - k0 →
      (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).z =
        innerAvgSeq Y hne hcomp hconv (tikhonovOp F G (barTau i₀)) gamma
          (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k0).y (k - k0)) := by
  have hy_all : ∀ r, k0 + r ≤ k →
      (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ (k0 + r)).y =
        innerProjSeq Y hne hcomp hconv (tikhonovOp F G (barTau i₀)) gamma
          (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k0).y r := by
    intro r
    induction r with
    | zero =>
      intro _
      simp
    | succ r ih =>
      intro hkr
      have hlt : k0 + r < k := Nat.lt_of_succ_le hkr
      obtain ⟨hout, hrest⟩ := hstay (k0 + r) (Nat.le_add_right k0 r) hlt
      have hsub : k0 + r -
          (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ (k0 + r)).restartIdx = r := by
        rw [hrest]
        exact Nat.add_sub_cancel_left k0 r
      have hy_step : (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ (k0 + r + 1)).y =
          GameTheory.hilbertProjection Y hne hcomp hconv
            ((pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ (k0 + r)).y -
              gamma r • tikhonovOp F G (barTau i₀)
                (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ (k0 + r)).y) := by
        rw [pataSeq_succ, pataNext_y, hout, hsub]
      rw [← Nat.add_assoc, hy_step, innerProjSeq_succ, ih (Nat.le_of_lt hlt)]
  refine ⟨?_, ?_⟩
  · have h := hy_all (k - k0) (by omega)
    rwa [Nat.add_sub_of_le hk0k] at h
  · intro hm1
    set m := k - k0
    have hk_eq : k = k0 + m := (Nat.add_sub_of_le hk0k).symm
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    set k' := k0 + m'
    have hk_succ : k = k' + 1 := by omega
    have hk'k : k' < k := by omega
    obtain ⟨hout, hrest⟩ := hstay k' (Nat.le_add_right k0 m') hk'k
    have hz_step : (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).z =
        (∑ j ∈ Finset.Icc k0 k, gamma (j - k0))⁻¹ •
          ∑ j ∈ Finset.Icc k0 k, gamma (j - k0) •
            Function.update (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k').yHist k
              (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).y j := by
      rw [hk_succ, pataSeq_succ, pataNext_z, hrest]
    have hhist_eq : ∀ j ∈ Finset.Icc k0 k,
        Function.update (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k').yHist k
          (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).y j =
        (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ j).y := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rcases eq_or_ne j k with rfl | hne_j
      · exact Function.update_self _ _ _
      · rw [Function.update_of_ne hne_j]
        exact (pataSeq_invariants Y hne hcomp hconv F G barEps barTau gamma y₀ k').2 j
          (by omega)
    have hIcc_eq : Finset.Icc k0 k = (Finset.range (m + 1)).image (fun r ↦ k0 + r) := by
      have hm_eq : k0 + m = k := Nat.add_sub_of_le hk0k
      ext j
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨j - k0, by omega, by omega⟩, ?_⟩
      rintro ⟨a, ha, rfl⟩
      exact ⟨by omega, by omega⟩
    have hinj : Set.InjOn (fun r ↦ k0 + r) (Finset.range (m + 1)) :=
      fun _ _ _ _ h ↦ add_right_injective k0 h
    rw [hz_step]
    have hnum_eq : ∑ j ∈ Finset.Icc k0 k, gamma (j - k0) •
        Function.update (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k').yHist k
          (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).y j =
        ∑ r ∈ Finset.range (m + 1), gamma r •
          innerProjSeq Y hne hcomp hconv (tikhonovOp F G (barTau i₀)) gamma
            (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k0).y r := by
      calc ∑ j ∈ Finset.Icc k0 k, gamma (j - k0) •
              Function.update (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k').yHist k
                (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).y j
          = ∑ j ∈ Finset.Icc k0 k, gamma (j - k0) •
              (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ j).y :=
            Finset.sum_congr rfl fun j hj ↦ by rw [hhist_eq j hj]
        _ = ∑ r ∈ Finset.range (m + 1), gamma (k0 + r - k0) •
              (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ (k0 + r)).y := by
            rw [hIcc_eq, Finset.sum_image hinj]
        _ = ∑ r ∈ Finset.range (m + 1), gamma r •
              innerProjSeq Y hne hcomp hconv (tikhonovOp F G (barTau i₀)) gamma
                (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k0).y r := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hr_le : k0 + r ≤ k := by
              have := Finset.mem_range.mp hr
              omega
            rw [Nat.add_sub_cancel_left, hy_all r hr_le]
    have hden_eq : ∑ j ∈ Finset.Icc k0 k, gamma (j - k0) =
        ∑ r ∈ Finset.range (m + 1), gamma r := by
      rw [hIcc_eq, Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Nat.add_sub_cancel_left]
    rw [hnum_eq, hden_eq, innerAvgSeq_apply]

end InnerAveraging

end

end Papers.arxiv_2105_13463
