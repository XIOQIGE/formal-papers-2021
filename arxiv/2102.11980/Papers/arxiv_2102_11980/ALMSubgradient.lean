module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaizhao Sun, Mou Sun, and Wotao Yin,
   "Decomposition Methods for Global Solutions of Mixed-Integer Linear Programs",
   arXiv:2102.11980 (2021-02-23), https://arxiv.org/abs/2102.11980. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2102_11980.Defs
public import Papers.arxiv_2102_11980.ExactPenalization
public import Papers.arxiv_2102_11980.ReverseNormCuts
public import Papers.arxiv_2102_11980.AUSAL

/-!
# Augmented Lagrangian Subgradient Methods and Convergence Guarantees

Formalization of the dual subgradient characterization of the augmented Lagrangian dual function,
the two subgradient ALM variants (Algorithms 3.2 and 3.3) using AUSAL as a subproblem solver, their
iteration complexity, post-processing, and finite-termination theorems from Kaizhao Sun, Mou Sun,
and Wotao Yin, "Decomposition Methods for Global Solutions of Mixed-Integer Linear Programs"
(`arXiv:2102.11980`, 2021-02-23).

## Main declarations

- **Inexact dual subgradient & dual constants**:
  `TwoBlockMILP.alDualFun_epsSubgradient`, `TwoBlockMILP.alDualFun_le_add_eps`,
  `TwoBlockMILP.alDualFun_subgradient`, `TwoBlockMILP.alDualResidualMax`,
  `TwoBlockMILP.alDualResidualMax_attained`, `TwoBlockMILP.l1Norm_residual_le_alDualResidualMax`,
  `TwoBlockMILP.dualOptL1Dist`, `TwoBlockMILP.exists_dualOpt_l1Dist_min`,
  `TwoBlockMILP.alDualFun_eq_optVal_of_dualOptL1Dist_zero`.
- **First subgradient method (Algorithm 3.2)**:
  `IsALMSubgrad1Seq`, `IsALMSubgrad1Prefix`, `isALMSubgrad1Seq_of_ausal`,
  `exists_isALMSubgrad1Seq`, `exists_isALMSubgrad1Seq_of_ausal`, `almSubgrad1Prefix_gap_bound`,
  `almSubgrad1_gap_bound`, `almSubgrad1_gap_bound_inf`, `almSubgrad1Prefix_complexity`,
  `almSubgrad1_complexity`, `almSubgrad1_zero_inconsistent`, `almSubgrad1_converges`,
  `almSubgrad1_zero_finite_termination`, `almSubgrad1_postprocess_dualOpt`,
  `almSubgrad1_postprocess_epsSolution`, `almSubgrad1_postprocess`.
- **Second subgradient method (Algorithm 3.3)**:
  `IsALMSubgrad2Seq`, `exists_isALMSubgrad2Seq`, `almSubgrad2_finite_terminate`.

## Source correspondence

- `S3_ALM.tex`, `\label{Subsection: dual}`:
  - `\label{eq: dual_grad}`: `TwoBlockMILP.alDualFun_epsSubgradient`,
    `TwoBlockMILP.alDualFun_subgradient`.
  - `\label{alg2}` (Algorithm 3.2) and constants: `TwoBlockMILP.alDualResidualMax`,
    `TwoBlockMILP.dualOptL1Dist`, `IsALMSubgrad1Seq`, `exists_isALMSubgrad1Seq_of_ausal`.
  - `\label{thm: dual complexity}` (Theorem 3.8): `almSubgrad1_complexity`, `almSubgrad1_converges`,
    `almSubgrad1_zero_finite_termination`.
  - Corollary 3.10 (`S3_ALM.tex:211-223`): `almSubgrad1_postprocess_dualOpt`,
    `almSubgrad1_postprocess_epsSolution`, `almSubgrad1_postprocess`.
  - `\label{alg3}` (Algorithm 3.3) and `\label{thm: finite terminate}` (Theorem 3.11):
    `IsALMSubgrad2Seq`, `exists_isALMSubgrad2Seq`, `almSubgrad2_finite_terminate`.
- `S7_Appendix.tex` (Appendix A):
  - `\label{lemma: dual complexity}` (Lemma A.2): `almSubgrad1_gap_bound`,
    `almSubgrad1_gap_bound_inf`.
  - `\label{sec: proof of dual compex}` and `\label{sec: proof of finite term}`:
    `almSubgrad1_complexity`, `almSubgrad2_finite_terminate`.

## Formalization notes

- **Theorem 3.8(2) (`S3_ALM.tex`, `\label{thm: dual complexity}`)**: Under standing assumption
  `\label{assumption: mip}`, the Algorithm 3.2 penalty update
  `\rho^{k+1} = \rho^k + \alpha_k \|Ax^k+Bz^k\|_1 = \rho^k + \tau_k / \sqrt{2}` combined with
  the non-termination assumption `\|Ax^k+Bz^k\|_1 > 0` for all `k` (`S3_ALM.tex:164`) and
  `\sum \tau_k = +\infty` (`S3_ALM.tex:154`) forces `\rho^k \to +\infty`, whereas
  `\epsilon_p = 0` and `\sum \tau_k^2 < +\infty` imply boundedness of
  `\|(\lambda^k, \rho^k) - (\lambda^*, \rho^*)\|_2^2` (`almSubgrad1_zero_inconsistent`). Hence
  those hypotheses are jointly inconsistent; `almSubgrad1_converges` holds vacuously under the
  stated infinite-sequence predicate, while dropping the all-`k` nonzero-residual hypothesis
  yields finite termination to an exact primal optimal solution
  (`almSubgrad1_zero_finite_termination`). We also include finite-horizon versions
  (`IsALMSubgrad1Prefix`, `almSubgrad1Prefix_gap_bound`, `almSubgrad1Prefix_complexity`) matching
  the `k \in [K]` scope of part (1).
- **Corollary 3.10 (`S3_ALM.tex:211-223`)**: Consistent with `\label{thm: exact}`,
  `\|(\lambda^k, \rho^k) - (\lambda^*, \rho^*)\|_\infty \le l` implies
  `(\lambda^k, \rho^k + 2l) \in D^*` (`almSubgrad1_postprocess_dualOpt`) and exact penalization
  at `(\lambda^k, \rho')` for every `\rho' > \rho^k + 2l`, while exact penalization at the
  boundary `\rho^k + 2l` need not hold; the second claim with
  `\rho = \max\{\|\lambda^k\|_\infty, \rho^k + 2l + 1\}` holds unconditionally.
- Minor routine notation normalizations in `S3_ALM.tex` and `S7_Appendix.tex` (`A\bar{x}+B\bar{x}`
  in `\eqref{eq: dual_grad}`, `\epsilon_d` for `\epsilon_p` in `S7_Appendix.tex` (A.2), and the
  omitted `\rho^{k-1}` term inside `\max` in `S7_Appendix.tex` line 59) are formalized in their
  intended sense.
-/

public section

namespace Papers.arxiv_2102_11980

open Optimization
open scoped Matrix

/-! ### 1. Inexact Dual Subgradient and Dual Constants -/

namespace TwoBlockMILP

section ContinuityHelpers

private lemma continuous_mulVec_local {m n : Type*} [Fintype n] (A : Matrix m n ℝ) :
    Continuous fun x : n → ℝ ↦ A *ᵥ x :=
  continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
    (continuous_const : Continuous fun _ : n → ℝ ↦ A i j).mul (continuous_apply j)

private lemma continuous_residual_prod {m n d : ℕ} (P : TwoBlockMILP m n d) :
    Continuous fun p : (Fin n → ℝ) × (Fin d → ℝ) ↦ P.residual p.1 p.2 := by
  simp_rw [P.residual_def]
  exact ((continuous_mulVec_local P.aReal).comp continuous_fst).add
    ((continuous_mulVec_local P.bReal).comp continuous_snd)

end ContinuityHelpers

section DualSubgradientAndConstants

variable {m n d : ℕ} (P : TwoBlockMILP m n d)

/-- Inexact dual subgradient inequality: any `eps`-optimal solution `(xBar, zBar) ∈ P.X × P.Z` of
the augmented Lagrangian relaxation at `(lamBar, rhoBar)` yields an `eps`-subgradient
`-(P.residual xBar zBar, l1Norm (P.residual xBar zBar))` of `-P.alDualFun` at
`(lamBar, rhoBar)`. -/
theorem alDualFun_epsSubgradient (hXc : IsCompact P.X) (hZc : IsCompact P.Z)
    {xBar : Fin n → ℝ} {zBar : Fin d → ℝ} (hxBar : xBar ∈ P.X) (hzBar : zBar ∈ P.Z)
    {lamBar : Fin m → ℝ} {rhoBar eps : ℝ}
    (hal : P.alFun xBar zBar lamBar rhoBar ≤ P.alDualFun lamBar rhoBar + eps)
    (lam : Fin m → ℝ) (rho : ℝ) :
    -P.alDualFun lam rho ≥ -P.alDualFun lamBar rhoBar -
      (P.residual xBar zBar ⬝ᵥ (lam - lamBar) +
        l1Norm (P.residual xBar zBar) * (rho - rhoBar)) - eps := by
  have hle : P.alDualFun lam rho ≤ P.alFun xBar zBar lam rho :=
    P.alDualFun_le_alFun hXc hZc hxBar hzBar lam rho
  have hexpand : P.alFun xBar zBar lam rho = P.alFun xBar zBar lamBar rhoBar +
      P.residual xBar zBar ⬝ᵥ (lam - lamBar) +
      l1Norm (P.residual xBar zBar) * (rho - rhoBar) := by
    rw [P.alFun_def, P.alFun_def, dotProduct_comm (P.residual xBar zBar) (lam - lamBar),
      sub_dotProduct]
    ring
  linarith

/-- Upper bound form of `TwoBlockMILP.alDualFun_epsSubgradient`. -/
theorem alDualFun_le_add_eps (hXc : IsCompact P.X) (hZc : IsCompact P.Z)
    {xBar : Fin n → ℝ} {zBar : Fin d → ℝ} (hxBar : xBar ∈ P.X) (hzBar : zBar ∈ P.Z)
    {lamBar : Fin m → ℝ} {rhoBar eps : ℝ}
    (hal : P.alFun xBar zBar lamBar rhoBar ≤ P.alDualFun lamBar rhoBar + eps)
    (lam : Fin m → ℝ) (rho : ℝ) :
    P.alDualFun lam rho ≤ P.alDualFun lamBar rhoBar +
      P.residual xBar zBar ⬝ᵥ (lam - lamBar) +
      l1Norm (P.residual xBar zBar) * (rho - rhoBar) + eps := by
  linarith [P.alDualFun_epsSubgradient hXc hZc hxBar hzBar hal lam rho]

/-- Exact dual subgradient inequality (`eps = 0`): an exact minimizer `(xBar, zBar) ∈ P.X × P.Z`
of the augmented Lagrangian relaxation at `(lamBar, rhoBar)` yields a convex subgradient of
`-P.alDualFun` at `(lamBar, rhoBar)`. -/
theorem alDualFun_subgradient (hXc : IsCompact P.X) (hZc : IsCompact P.Z)
    {xBar : Fin n → ℝ} {zBar : Fin d → ℝ} (hxBar : xBar ∈ P.X) (hzBar : zBar ∈ P.Z)
    {lamBar : Fin m → ℝ} {rhoBar : ℝ}
    (hal : P.alFun xBar zBar lamBar rhoBar = P.alDualFun lamBar rhoBar)
    (lam : Fin m → ℝ) (rho : ℝ) :
    -P.alDualFun lam rho ≥ -P.alDualFun lamBar rhoBar -
      (P.residual xBar zBar ⬝ᵥ (lam - lamBar) +
        l1Norm (P.residual xBar zBar) * (rho - rhoBar)) := by
  have h := P.alDualFun_epsSubgradient hXc hZc hxBar hzBar
    (by linarith : P.alFun xBar zBar lamBar rhoBar ≤ P.alDualFun lamBar rhoBar + 0) lam rho
  linarith

/-- Maximum $\ell_1$ residual norm `M = max_{x ∈ X, z ∈ Z} ‖Ax + Bz‖₁` over `P.X ×ˢ P.Z`. -/
noncomputable def alDualResidualMax : ℝ :=
  sSup ((fun p : (Fin n → ℝ) × (Fin d → ℝ) ↦ l1Norm (P.residual p.1 p.2)) '' (P.X ×ˢ P.Z))

/-- Definitional formula for `TwoBlockMILP.alDualResidualMax`. -/
lemma alDualResidualMax_def :
    P.alDualResidualMax = sSup
      ((fun p : (Fin n → ℝ) × (Fin d → ℝ) ↦ l1Norm (P.residual p.1 p.2)) '' (P.X ×ˢ P.Z)) := by
  rfl

/-- Nonnegativity of `TwoBlockMILP.alDualResidualMax`. -/
lemma alDualResidualMax_nonneg : 0 ≤ P.alDualResidualMax :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ l1Norm_nonneg _

/-- Under `P.IsAssumption21`, every `(x, z) ∈ P.X × P.Z` has `l1Norm (P.residual x z) ≤ M`. -/
theorem l1Norm_residual_le_alDualResidualMax (hA : P.IsAssumption21)
    {x : Fin n → ℝ} {z : Fin d → ℝ} (hx : x ∈ P.X) (hz : z ∈ P.Z) :
    l1Norm (P.residual x z) ≤ P.alDualResidualMax := by
  rw [P.alDualResidualMax_def]
  exact le_csSup ((hA.compact_X.prod hA.compact_Z).bddAbove_image
    (continuous_l1Norm.comp P.continuous_residual_prod).continuousOn) ⟨(x, z), ⟨hx, hz⟩, rfl⟩

/-- Under `P.IsAssumption21`, `P.alDualResidualMax` is attained at some `p ∈ P.X ×ˢ P.Z`. -/
theorem alDualResidualMax_attained (hA : P.IsAssumption21) :
    ∃ p ∈ P.X ×ˢ P.Z, l1Norm (P.residual p.1 p.2) = P.alDualResidualMax := by
  obtain ⟨p, hp, hmax, _⟩ := (hA.compact_X.prod hA.compact_Z).exists_sSup_image_eq_and_ge
    ((P.nonempty_X hA).prod (P.nonempty_Z hA))
    (continuous_l1Norm.comp P.continuous_residual_prod).continuousOn
  exact ⟨p, hp, hmax.symm⟩

/-- Dual $\ell_1$ distance `d₀ = inf_{(λ, ρ) ∈ D^*} (‖lam1 - λ‖₁ + |rho1 - ρ|)` from
`(lam1, rho1)` to `P.dualOptSet`. -/
noncomputable def dualOptL1Dist (lam1 : Fin m → ℝ) (rho1 : ℝ) : ℝ :=
  sInf ((fun w : (Fin m → ℝ) × ℝ ↦ l1Norm (lam1 - w.1) + |rho1 - w.2|) '' P.dualOptSet)

/-- Definitional formula for `TwoBlockMILP.dualOptL1Dist`. -/
lemma dualOptL1Dist_def (lam1 : Fin m → ℝ) (rho1 : ℝ) :
    P.dualOptL1Dist lam1 rho1 =
      sInf ((fun w : (Fin m → ℝ) × ℝ ↦ l1Norm (lam1 - w.1) + |rho1 - w.2|) '' P.dualOptSet) := by
  rfl

/-- Nonnegativity of `TwoBlockMILP.dualOptL1Dist`. -/
lemma dualOptL1Dist_nonneg (lam1 : Fin m → ℝ) (rho1 : ℝ) : 0 ≤ P.dualOptL1Dist lam1 rho1 :=
  Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ add_nonneg (l1Norm_nonneg _) (abs_nonneg _)

/-- Upper bound on `P.dualOptL1Dist lam1 rho1` from any dual optimal witness `w ∈ P.dualOptSet`. -/
theorem dualOptL1Dist_le (lam1 : Fin m → ℝ) (rho1 : ℝ) {w : (Fin m → ℝ) × ℝ}
    (hw : w ∈ P.dualOptSet) :
    P.dualOptL1Dist lam1 rho1 ≤ l1Norm (lam1 - w.1) + |rho1 - w.2| := by
  rw [P.dualOptL1Dist_def]
  exact csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ add_nonneg (l1Norm_nonneg _) (abs_nonneg _)⟩
    ⟨w, hw, rfl⟩

/-- Under `P.IsAssumption21`, the infimum defining `P.dualOptL1Dist lam1 rho1` is attained at some
dual optimal pair `wStar ∈ P.dualOptSet`. -/
theorem exists_dualOpt_l1Dist_min (hA : P.IsAssumption21) (lam1 : Fin m → ℝ) (rho1 : ℝ) :
    ∃ wStar ∈ P.dualOptSet,
      l1Norm (lam1 - wStar.1) + |rho1 - wStar.2| = P.dualOptL1Dist lam1 rho1 := by
  obtain ⟨w₀, hw₀⟩ := P.nonempty_dualOptSet hA
  let f : (Fin m → ℝ) × ℝ → ℝ := fun w ↦ l1Norm (lam1 - w.1) + |rho1 - w.2|
  let R : ℝ := f w₀
  let K : Set ((Fin m → ℝ) × ℝ) := P.dualOptSet ∩ {w | f w ≤ R}
  have hf_cont : Continuous f :=
    (continuous_l1Norm.comp (continuous_const.sub continuous_fst)).add
      ((continuous_const.sub continuous_snd).abs)
  have hclosed_K : IsClosed K :=
    (P.isClosed_dualOptSet (P.nonempty_X hA) hA.compact_X (P.nonempty_Z hA) hA.compact_Z).inter
      (isClosed_le hf_cont continuous_const)
  have hsub_K : K ⊆ closedL1Ball lam1 R ×ˢ Metric.closedBall rho1 R := by
    intro w hw
    have hle : l1Norm (lam1 - w.1) + |rho1 - w.2| ≤ R := hw.2
    refine ⟨?_, ?_⟩
    · rw [mem_closedL1Ball_iff, l1Norm_sub_comm]
      linarith [hle, abs_nonneg (rho1 - w.2)]
    · rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm]
      linarith [hle, l1Norm_nonneg (lam1 - w.1)]
  have hcomp_K : IsCompact K :=
    ((isCompact_closedL1Ball lam1 R).prod (isCompact_closedBall rho1 R)).of_isClosed_subset
      hclosed_K hsub_K
  obtain ⟨wStar, hwStar_K, hwStar_min⟩ :=
    hcomp_K.exists_isMinOn ⟨w₀, hw₀, show f w₀ ≤ R from le_rfl⟩ hf_cont.continuousOn
  have hmin_all : ∀ w ∈ P.dualOptSet, f wStar ≤ f w := fun w hw ↦ by
    by_cases hwR : f w ≤ R
    · exact hwStar_min ⟨hw, hwR⟩
    · exact (hwStar_min ⟨hw₀, show f w₀ ≤ R from le_rfl⟩).trans (le_of_lt (lt_of_not_ge hwR))
  refine ⟨wStar, hwStar_K.1, le_antisymm ?_ (P.dualOptL1Dist_le lam1 rho1 hwStar_K.1)⟩
  rw [P.dualOptL1Dist_def]
  exact le_csInf ((P.nonempty_dualOptSet hA).image _) fun _ ⟨w, hw, hweq⟩ ↦ hweq ▸ hmin_all w hw

/-- If `P.dualOptL1Dist lam1 rho1 = 0` under `P.IsAssumption21`, then `(lam1, rho1)` already
belongs to `P.dualOptSet`. -/
theorem mem_dualOptSet_of_dualOptL1Dist_eq_zero (hA : P.IsAssumption21)
    {lam1 : Fin m → ℝ} {rho1 : ℝ} (hd : P.dualOptL1Dist lam1 rho1 = 0) :
    (lam1, rho1) ∈ P.dualOptSet := by
  obtain ⟨wStar, hwStar, heq⟩ := P.exists_dualOpt_l1Dist_min hA lam1 rho1
  rw [hd] at heq
  have h1 : lam1 = wStar.1 := sub_eq_zero.mp (l1Norm_eq_zero.mp
    (le_antisymm (by linarith [abs_nonneg (rho1 - wStar.2)]) (l1Norm_nonneg _)))
  have h2 : rho1 = wStar.2 := sub_eq_zero.mp (abs_eq_zero.mp
    (le_antisymm (by linarith [l1Norm_nonneg (lam1 - wStar.1)]) (abs_nonneg _)))
  simpa [h1, h2] using hwStar

/-- If `P.dualOptL1Dist lam1 rho1 = 0` under `P.IsAssumption21`, then
`P.alDualFun lam1 rho1 = P.optVal`. -/
theorem alDualFun_eq_optVal_of_dualOptL1Dist_zero (hA : P.IsAssumption21)
    {lam1 : Fin m → ℝ} {rho1 : ℝ} (hd : P.dualOptL1Dist lam1 rho1 = 0) :
    P.alDualFun lam1 rho1 = P.optVal :=
  ((P.mem_dualOptSet_iff_eq_optVal hA).mp
    (P.mem_dualOptSet_of_dualOptL1Dist_eq_zero hA hd)).2

end DualSubgradientAndConstants

end TwoBlockMILP

/-! ### 2. First Subgradient Method (Algorithm 3.2), Gap Estimate, and Convergence -/

section ALMSubgrad1Defs

/-- Infinite trajectory of the first augmented Lagrangian dual subgradient method on `P` with
primal subproblem tolerance `epsP ≥ 0` and step-size sequence `tau`, assuming nonzero coupling
residuals at all steps `k ≥ 1`. -/
structure IsALMSubgrad1Seq {m n d : ℕ} (P : TwoBlockMILP m n d) (epsP : ℝ)
    (tau : ℕ → ℝ) (x : ℕ → Fin n → ℝ) (z : ℕ → Fin d → ℝ)
    (lam : ℕ → Fin m → ℝ) (rho : ℕ → ℝ) : Prop where
  /-- Primal subproblem tolerance is nonnegative. -/
  epsP_nonneg : 0 ≤ epsP
  /-- Initial penalty parameter `rho 1` is positive. -/
  rho1_pos : 0 < rho 1
  /-- Step-size parameters `tau k` are positive for `k ≥ 1`. -/
  tau_pos : ∀ k ≥ 1, 0 < tau k
  /-- Each iterate `(x k, z k)` (`k ≥ 1`) is `epsP`-optimal for the AL relaxation at
  `(lam k, rho k)`. -/
  ausal_step : ∀ k ≥ 1, x k ∈ P.X ∧ z k ∈ P.Z ∧
    P.alFun (x k) (z k) (lam k) (rho k) ≤ P.alDualFun (lam k) (rho k) + epsP
  /-- Coupling residual norms stay positive for all `k ≥ 1`. -/
  res_pos : ∀ k ≥ 1, 0 < l1Norm (P.residual (x k) (z k))
  /-- Dual multiplier update `lam (k + 1) = lam k + alpha k • residual (x k) (z k)`. -/
  lam_succ : ∀ k ≥ 1, lam (k + 1) =
    lam k + (tau k / (Real.sqrt 2 * l1Norm (P.residual (x k) (z k)))) • P.residual (x k) (z k)
  /-- Penalty parameter update `rho (k + 1) = rho k + alpha k * ‖residual (x k) (z k)‖₁`. -/
  rho_succ : ∀ k ≥ 1, rho (k + 1) =
    rho k + (tau k / (Real.sqrt 2 * l1Norm (P.residual (x k) (z k)))) *
      l1Norm (P.residual (x k) (z k))

/-- Equivalence characterization of `IsALMSubgrad1Seq`. -/
@[simp, grind =] lemma isALMSubgrad1Seq_iff {m n d : ℕ} {P : TwoBlockMILP m n d} {epsP : ℝ}
    {tau : ℕ → ℝ} {x : ℕ → Fin n → ℝ} {z : ℕ → Fin d → ℝ}
    {lam : ℕ → Fin m → ℝ} {rho : ℕ → ℝ} :
    IsALMSubgrad1Seq P epsP tau x z lam rho ↔
      0 ≤ epsP ∧ 0 < rho 1 ∧ (∀ k ≥ 1, 0 < tau k) ∧
      (∀ k ≥ 1, x k ∈ P.X ∧ z k ∈ P.Z ∧
        P.alFun (x k) (z k) (lam k) (rho k) ≤ P.alDualFun (lam k) (rho k) + epsP) ∧
      (∀ k ≥ 1, 0 < l1Norm (P.residual (x k) (z k))) ∧
      (∀ k ≥ 1, lam (k + 1) =
        lam k + (tau k / (Real.sqrt 2 * l1Norm (P.residual (x k) (z k)))) •
          P.residual (x k) (z k)) ∧
      (∀ k ≥ 1, rho (k + 1) =
        rho k + (tau k / (Real.sqrt 2 * l1Norm (P.residual (x k) (z k)))) *
          l1Norm (P.residual (x k) (z k))) :=
  ⟨fun h ↦ ⟨h.epsP_nonneg, h.rho1_pos, h.tau_pos, h.ausal_step, h.res_pos, h.lam_succ,
      h.rho_succ⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- Finite-horizon prefix (`1 ≤ k ≤ K`) of the first augmented Lagrangian dual subgradient
method. -/
structure IsALMSubgrad1Prefix {m n d : ℕ} (P : TwoBlockMILP m n d) (K : ℕ) (epsP : ℝ)
    (tau : ℕ → ℝ) (x : ℕ → Fin n → ℝ) (z : ℕ → Fin d → ℝ)
    (lam : ℕ → Fin m → ℝ) (rho : ℕ → ℝ) : Prop where
  /-- Horizon length satisfies `1 ≤ K`. -/
  K_pos : 1 ≤ K
  /-- Primal subproblem tolerance is nonnegative. -/
  epsP_nonneg : 0 ≤ epsP
  /-- Initial penalty parameter `rho 1` is positive. -/
  rho1_pos : 0 < rho 1
  /-- Step-size parameters `tau k` are positive on `Finset.Icc 1 K`. -/
  tau_pos : ∀ k ∈ Finset.Icc 1 K, 0 < tau k
  /-- Each iterate `(x k, z k)` (`1 ≤ k ≤ K`) is `epsP`-optimal for the AL relaxation at
  `(lam k, rho k)`. -/
  ausal_step : ∀ k ∈ Finset.Icc 1 K, x k ∈ P.X ∧ z k ∈ P.Z ∧
    P.alFun (x k) (z k) (lam k) (rho k) ≤ P.alDualFun (lam k) (rho k) + epsP
  /-- Coupling residual norms stay positive on `Finset.Icc 1 K`. -/
  res_pos : ∀ k ∈ Finset.Icc 1 K, 0 < l1Norm (P.residual (x k) (z k))
  /-- Dual multiplier update on `Finset.Icc 1 K`. -/
  lam_succ : ∀ k ∈ Finset.Icc 1 K, lam (k + 1) =
    lam k + (tau k / (Real.sqrt 2 * l1Norm (P.residual (x k) (z k)))) • P.residual (x k) (z k)
  /-- Penalty parameter update on `Finset.Icc 1 K`. -/
  rho_succ : ∀ k ∈ Finset.Icc 1 K, rho (k + 1) =
    rho k + (tau k / (Real.sqrt 2 * l1Norm (P.residual (x k) (z k)))) *
      l1Norm (P.residual (x k) (z k))

/-- Equivalence characterization of `IsALMSubgrad1Prefix`. -/
@[simp, grind =] lemma isALMSubgrad1Prefix_iff {m n d : ℕ} {P : TwoBlockMILP m n d} {K : ℕ}
    {epsP : ℝ} {tau : ℕ → ℝ} {x : ℕ → Fin n → ℝ} {z : ℕ → Fin d → ℝ}
    {lam : ℕ → Fin m → ℝ} {rho : ℕ → ℝ} :
    IsALMSubgrad1Prefix P K epsP tau x z lam rho ↔
      1 ≤ K ∧ 0 ≤ epsP ∧ 0 < rho 1 ∧ (∀ k ∈ Finset.Icc 1 K, 0 < tau k) ∧
      (∀ k ∈ Finset.Icc 1 K, x k ∈ P.X ∧ z k ∈ P.Z ∧
        P.alFun (x k) (z k) (lam k) (rho k) ≤ P.alDualFun (lam k) (rho k) + epsP) ∧
      (∀ k ∈ Finset.Icc 1 K, 0 < l1Norm (P.residual (x k) (z k))) ∧
      (∀ k ∈ Finset.Icc 1 K, lam (k + 1) =
        lam k + (tau k / (Real.sqrt 2 * l1Norm (P.residual (x k) (z k)))) •
          P.residual (x k) (z k)) ∧
      (∀ k ∈ Finset.Icc 1 K, rho (k + 1) =
        rho k + (tau k / (Real.sqrt 2 * l1Norm (P.residual (x k) (z k)))) *
          l1Norm (P.residual (x k) (z k))) :=
  ⟨fun h ↦ ⟨h.K_pos, h.epsP_nonneg, h.rho1_pos, h.tau_pos, h.ausal_step, h.res_pos, h.lam_succ,
      h.rho_succ⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- Every `IsALMSubgrad1Seq` restricts to an `IsALMSubgrad1Prefix` on `Finset.Icc 1 K` for
`1 ≤ K`. -/
lemma IsALMSubgrad1Seq.toPrefix {m n d : ℕ} {P : TwoBlockMILP m n d} {epsP : ℝ} {tau : ℕ → ℝ}
    {x : ℕ → Fin n → ℝ} {z : ℕ → Fin d → ℝ} {lam : ℕ → Fin m → ℝ} {rho : ℕ → ℝ}
    (h : IsALMSubgrad1Seq P epsP tau x z lam rho) {K : ℕ} (hK : 1 ≤ K) :
    IsALMSubgrad1Prefix P K epsP tau x z lam rho :=
  ⟨hK, h.epsP_nonneg, h.rho1_pos,
   fun k hk ↦ h.tau_pos k (Finset.mem_Icc.mp hk).1,
   fun k hk ↦ h.ausal_step k (Finset.mem_Icc.mp hk).1,
   fun k hk ↦ h.res_pos k (Finset.mem_Icc.mp hk).1,
   fun k hk ↦ h.lam_succ k (Finset.mem_Icc.mp hk).1,
   fun k hk ↦ h.rho_succ k (Finset.mem_Icc.mp hk).1⟩

/-- Simplified penalty update `rho (k + 1) = rho k + tau k / Real.sqrt 2` along
`IsALMSubgrad1Seq`. -/
lemma IsALMSubgrad1Seq.rho_succ_eq {m n d : ℕ} {P : TwoBlockMILP m n d} {epsP : ℝ}
    {tau : ℕ → ℝ} {x : ℕ → Fin n → ℝ} {z : ℕ → Fin d → ℝ}
    {lam : ℕ → Fin m → ℝ} {rho : ℕ → ℝ}
    (h : IsALMSubgrad1Seq P epsP tau x z lam rho) {k : ℕ} (hk : 1 ≤ k) :
    rho (k + 1) = rho k + tau k / Real.sqrt 2 := by
  have hres_ne : l1Norm (P.residual (x k) (z k)) ≠ 0 := (h.res_pos k hk).ne'
  rw [h.rho_succ k hk]
  field_simp [hres_ne]

/-- Every penalty parameter `rho k` (`k ≥ 1`) in `IsALMSubgrad1Seq` is positive. -/
lemma IsALMSubgrad1Seq.rho_pos {m n d : ℕ} {P : TwoBlockMILP m n d} {epsP : ℝ} {tau : ℕ → ℝ}
    {x : ℕ → Fin n → ℝ} {z : ℕ → Fin d → ℝ} {lam : ℕ → Fin m → ℝ} {rho : ℕ → ℝ}
    (h : IsALMSubgrad1Seq P epsP tau x z lam rho) {k : ℕ} (hk : 1 ≤ k) :
    0 < rho k := by
  induction k, hk using Nat.le_induction with
  | base => exact h.rho1_pos
  | succ k hk ih =>
    rw [h.rho_succ_eq hk]
    exact add_pos ih (div_pos (h.tau_pos k hk) (Real.sqrt_pos.mpr zero_lt_two))

/-- Any `(x, z) ∈ P.X × P.Z` that is `epsP`-optimal for the augmented Lagrangian relaxation and has
zero coupling residual `P.residual x z = 0` is an `epsP`-solution of `P`. -/
theorem isEpsSolution_of_alSubopt_of_residual_zero {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hA : P.IsAssumption21) {lam : Fin m → ℝ} {rho epsP : ℝ}
    {x : Fin n → ℝ} {z : Fin d → ℝ} (hx : x ∈ P.X) (hz : z ∈ P.Z)
    (hal : P.alFun x z lam rho ≤ P.alDualFun lam rho + epsP) (hres : P.residual x z = 0) :
    P.IsEpsSolution x z epsP := by
  have heps_nn : 0 ≤ epsP := by
    linarith [P.alDualFun_le_alFun hA.compact_X hA.compact_Z hx hz lam rho]
  have hfun : P.alFun x z lam rho = P.obj x z := by
    rw [P.alFun_def, hres, dotProduct_zero, l1Norm_zero, mul_zero, add_zero, add_zero]
  refine ⟨hx, hz, by linarith [P.alDualFun_le_optVal hA.feasible hA.compact_X hA.compact_Z lam rho],
    ?_⟩
  rw [hres, l1Norm_zero]
  exact heps_nn

private noncomputable def ausalPick {m n d : ℕ} (P : TwoBlockMILP m n d) (hA : P.IsAssumption21)
    {eps : ℝ} (heps : 0 < eps) {z₀ zBar : Fin d → ℝ} (hz₀ : z₀ ∈ P.Z) {R : ℝ} (hR : 0 ≤ R)
    (hsub : P.Z ⊆ closedL1Ball zBar R) (lam : Fin m → ℝ) {rho : ℝ} (hrho : 0 ≤ rho) :
    (Fin n → ℝ) × (Fin d → ℝ) :=
  let s5 := (ausal_exists_run_and_complexity P hA lam hrho heps hz₀ hR hsub).choose_spec
    |>.choose_spec.choose_spec.choose_spec.choose_spec
  (s5.choose, s5.choose_spec.choose)

private lemma ausalPick_spec {m n d : ℕ} (P : TwoBlockMILP m n d) (hA : P.IsAssumption21)
    {eps : ℝ} (heps : 0 < eps) {z₀ zBar : Fin d → ℝ} (hz₀ : z₀ ∈ P.Z) {R : ℝ} (hR : 0 ≤ R)
    (hsub : P.Z ⊆ closedL1Ball zBar R) (lam : Fin m → ℝ) {rho : ℝ} (hrho : 0 ≤ rho) :
    let p := ausalPick P hA heps hz₀ hR hsub lam hrho
    p.1 ∈ P.X ∧ p.2 ∈ P.Z ∧ P.alFun p.1 p.2 lam rho ≤ P.alDualFun lam rho + eps ∧
      ∃ zSeq t ub zBest T, zSeq 0 = z₀ ∧
        IsAUSALRun P lam rho eps zSeq t ub zBest T p.1 p.2 ∧
        (T : ℝ) ≤ (1 + 4 * rho * matrixL1OpNorm P.bReal * R / eps) ^ d := by
  let s6 := (ausal_exists_run_and_complexity P hA lam hrho heps hz₀ hR hsub).choose_spec
    |>.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  obtain ⟨hz0, hRun, hT, hAL⟩ := s6.choose_spec
  obtain ⟨hx, hz, _⟩ := hRun.alFun_le_alDualFun_add hA.compact_X hA.compact_Z hrho
  exact ⟨hx, hz, hAL, _, _, _, _, _, hz0, hRun, hT⟩

private noncomputable def alm1State {m n d : ℕ} (P : TwoBlockMILP m n d) (hA : P.IsAssumption21)
    {epsP : ℝ} (hepsP : 0 < epsP) (tau : ℕ → ℝ) (htau : ∀ k ≥ 1, 0 < tau k)
    (lam1 : Fin m → ℝ) {rho1 : ℝ} (hrho1 : 0 < rho1)
    {z₀ zBar : Fin d → ℝ} (hz₀ : z₀ ∈ P.Z) {R : ℝ} (hR : 0 ≤ R)
    (hsub : P.Z ⊆ closedL1Ball zBar R) :
    ℕ → {w : (Fin m → ℝ) × ℝ // 0 < w.2}
  | 0 => ⟨(lam1, rho1), hrho1⟩
  | 1 => ⟨(lam1, rho1), hrho1⟩
  | k + 2 =>
    let prev := alm1State P hA hepsP tau htau lam1 hrho1 hz₀ hR hsub (k + 1)
    let xz := ausalPick P hA hepsP hz₀ hR hsub prev.1.1 prev.2.le
    if h0 : l1Norm (P.residual xz.1 xz.2) = 0 then prev
    else
      let alpha := tau (k + 1) / (Real.sqrt 2 * l1Norm (P.residual xz.1 xz.2))
      ⟨(prev.1.1 + alpha • P.residual xz.1 xz.2,
        prev.1.2 + alpha * l1Norm (P.residual xz.1 xz.2)), by
        have hpos : 0 < l1Norm (P.residual xz.1 xz.2) :=
          lt_of_le_of_ne (l1Norm_nonneg _) (Ne.symm h0)
        exact add_pos prev.2 (mul_pos (div_pos (htau (k + 1) (by omega))
          (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hpos)) hpos)⟩

/-- Any trajectory `(x, z, lam, rho)` realized at each step `k ≥ 1` by an `IsAUSALRun` with
nonzero coupling residuals and normalized dual subgradient updates satisfies `IsALMSubgrad1Seq`. -/
theorem isALMSubgrad1Seq_of_ausal {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hXc : IsCompact P.X) (hZc : IsCompact P.Z) {epsP : ℝ} (hepsP : 0 ≤ epsP)
    {tau : ℕ → ℝ} (htau : ∀ k ≥ 1, 0 < tau k) {x : ℕ → Fin n → ℝ} {z : ℕ → Fin d → ℝ}
    {lam : ℕ → Fin m → ℝ} {rho : ℕ → ℝ} (hrho1 : 0 < rho 1)
    (hAus : ∀ k ≥ 1, ∃ zSeq t ub zBest T,
      IsAUSALRun P (lam k) (rho k) epsP zSeq t ub zBest T (x k) (z k))
    (hres : ∀ k ≥ 1, P.residual (x k) (z k) ≠ 0)
    (hlam : ∀ k ≥ 1, lam (k + 1) =
      lam k + (tau k / (Real.sqrt 2 * l1Norm (P.residual (x k) (z k)))) • P.residual (x k) (z k))
    (hrho : ∀ k ≥ 1, rho (k + 1) =
      rho k + (tau k / (Real.sqrt 2 * l1Norm (P.residual (x k) (z k)))) *
        l1Norm (P.residual (x k) (z k))) :
    IsALMSubgrad1Seq P epsP tau x z lam rho := by
  have hres_pos : ∀ k ≥ 1, 0 < l1Norm (P.residual (x k) (z k)) := fun k hk ↦
    lt_of_le_of_ne (l1Norm_nonneg _) fun heq ↦ hres k hk (l1Norm_eq_zero.mp heq.symm)
  have hrho_pos : ∀ k ≥ 1, 0 < rho k := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => exact hrho1
    | succ k hk ih =>
      rw [hrho k hk]
      exact add_pos ih (mul_pos (div_pos (htau k hk)
        (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (hres_pos k hk))) (hres_pos k hk))
  refine ⟨hepsP, hrho1, htau, fun k hk ↦ ?_, hres_pos, hlam, hrho⟩
  obtain ⟨_, _, _, _, _, hRun⟩ := hAus k hk
  exact hRun.alFun_le_alDualFun_add hXc hZc (hrho_pos k hk).le

/-- General AUSAL realization of the first dual subgradient method: under `P.IsAssumption21`,
`0 < epsP`, `0 < rho1`, and `P.Z ⊆ closedL1Ball zBar R`, there exist sequences `(x, z, lam, rho)`
starting at `(lam1, rho1)` where every `(x k, z k)` (`k ≥ 1`) is produced by an `IsAUSALRun` with
the AUSAL complexity bound, and either some iterate hits `P.residual (x k) (z k) = 0` (yielding an
`epsP`-solution of `P`) or `IsALMSubgrad1Seq P epsP tau x z lam rho` holds. -/
theorem exists_isALMSubgrad1Seq {m n d : ℕ} (P : TwoBlockMILP m n d) (hA : P.IsAssumption21)
    (lam1 : Fin m → ℝ) {rho1 epsP : ℝ} (hrho1 : 0 < rho1) (hepsP : 0 < epsP)
    {tau : ℕ → ℝ} (htau : ∀ k ≥ 1, 0 < tau k) {z₀ zBar : Fin d → ℝ} (hz₀ : z₀ ∈ P.Z)
    {R : ℝ} (hR : 0 ≤ R) (hsub : P.Z ⊆ closedL1Ball zBar R) :
    ∃ x z lam rho,
      lam 1 = lam1 ∧ rho 1 = rho1 ∧
      (∀ k ≥ 1, ∃ zSeq t ub zBest T, zSeq 0 = z₀ ∧
        IsAUSALRun P (lam k) (rho k) epsP zSeq t ub zBest T (x k) (z k) ∧
        (T : ℝ) ≤ (1 + 4 * rho k * matrixL1OpNorm P.bReal * R / epsP) ^ d) ∧
      ((∃ k ≥ 1, P.residual (x k) (z k) = 0 ∧ P.IsEpsSolution (x k) (z k) epsP) ∨
        IsALMSubgrad1Seq P epsP tau x z lam rho) := by
  let st := alm1State P hA hepsP tau htau lam1 hrho1 hz₀ hR hsub
  let lam : ℕ → Fin m → ℝ := fun k ↦ (st k).1.1
  let rho : ℕ → ℝ := fun k ↦ (st k).1.2
  let x : ℕ → Fin n → ℝ := fun k ↦ (ausalPick P hA hepsP hz₀ hR hsub (lam k) (st k).2.le).1
  let z : ℕ → Fin d → ℝ := fun k ↦ (ausalPick P hA hepsP hz₀ hR hsub (lam k) (st k).2.le).2
  have hstep : ∀ k ≥ 1, x k ∈ P.X ∧ z k ∈ P.Z ∧
      P.alFun (x k) (z k) (lam k) (rho k) ≤ P.alDualFun (lam k) (rho k) + epsP ∧
      ∃ zSeq t ub zBest T, zSeq 0 = z₀ ∧
        IsAUSALRun P (lam k) (rho k) epsP zSeq t ub zBest T (x k) (z k) ∧
        (T : ℝ) ≤ (1 + 4 * rho k * matrixL1OpNorm P.bReal * R / epsP) ^ d :=
    fun k _ ↦ ausalPick_spec P hA hepsP hz₀ hR hsub (lam k) (st k).2.le
  refine ⟨x, z, lam, rho, rfl, rfl, fun k hk ↦ (hstep k hk).2.2.2, ?_⟩
  by_cases hzero : ∃ k ≥ 1, l1Norm (P.residual (x k) (z k)) = 0
  · obtain ⟨k, hk, hnorm0⟩ := hzero
    have hres0 : P.residual (x k) (z k) = 0 := l1Norm_eq_zero.mp hnorm0
    have hs := hstep k hk
    exact Or.inl ⟨k, hk, hres0,
      isEpsSolution_of_alSubopt_of_residual_zero P hA hs.1 hs.2.1 hs.2.2.1 hres0⟩
  · push Not at hzero
    refine Or.inr ⟨hepsP.le, hrho1, htau, fun k hk ↦ ⟨(hstep k hk).1, (hstep k hk).2.1,
        (hstep k hk).2.2.1⟩, fun k hk ↦ lt_of_le_of_ne (l1Norm_nonneg _) (Ne.symm (hzero k hk)),
      fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have hne := hzero (j + 1) hk
      change (alm1State P hA hepsP tau htau lam1 hrho1 hz₀ hR hsub (j + 2)).1.1 = _
      simp [alm1State, st, lam, x, z, hne]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have hne := hzero (j + 1) hk
      change (alm1State P hA hepsP tau htau lam1 hrho1 hz₀ hR hsub (j + 2)).1.2 = _
      simp [alm1State, st, lam, rho, x, z, hne]

/-- Conditional AUSAL realization of `IsALMSubgrad1Seq`: if every dual point `(lam', rho')` with
`0 < rho'` admits an `IsAUSALRun` returning a nonzero coupling residual, then `AUSAL` realizes an
infinite `IsALMSubgrad1Seq` starting from `(lam1, rho1)`. -/
theorem exists_isALMSubgrad1Seq_of_ausal {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hXc : IsCompact P.X) (hZc : IsCompact P.Z) (lam1 : Fin m → ℝ) {rho1 epsP : ℝ}
    (hrho1 : 0 < rho1) (hepsP : 0 ≤ epsP) {tau : ℕ → ℝ} (htau : ∀ k ≥ 1, 0 < tau k)
    (hNonzero : ∀ (lam' : Fin m → ℝ) (rho' : ℝ), 0 < rho' →
      ∃ zSeq t ub zBest T xStar zStar,
        IsAUSALRun P lam' rho' epsP zSeq t ub zBest T xStar zStar ∧
        P.residual xStar zStar ≠ 0) :
    ∃ x z lam rho,
      lam 1 = lam1 ∧ rho 1 = rho1 ∧
      IsALMSubgrad1Seq P epsP tau x z lam rho ∧
      ∀ k ≥ 1, ∃ zSeq t ub zBest T,
        IsAUSALRun P (lam k) (rho k) epsP zSeq t ub zBest T (x k) (z k) := by
  classical
  let pick : {u : (Fin m → ℝ) × ℝ // 0 < u.2} → (Fin n → ℝ) × (Fin d → ℝ) := fun w ↦
    let s5 := (hNonzero w.1.1 w.1.2 w.2).choose_spec
      |>.choose_spec.choose_spec.choose_spec.choose_spec
    (s5.choose, s5.choose_spec.choose)
  have pick_spec : ∀ w : {u : (Fin m → ℝ) × ℝ // 0 < u.2},
      (∃ zSeq t ub zBest T,
        IsAUSALRun P w.1.1 w.1.2 epsP zSeq t ub zBest T (pick w).1 (pick w).2) ∧
      P.residual (pick w).1 (pick w).2 ≠ 0 := fun w ↦ by
    let s6 := (hNonzero w.1.1 w.1.2 w.2).choose_spec
      |>.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    exact ⟨⟨_, _, _, _, _, s6.choose_spec.1⟩, s6.choose_spec.2⟩
  let st : ℕ → {u : (Fin m → ℝ) × ℝ // 0 < u.2} :=
    Nat.rec ⟨(lam1, rho1), hrho1⟩ fun k prev ↦ match k with
      | 0 => ⟨(lam1, rho1), hrho1⟩
      | m + 1 =>
        let xz := pick prev
        let hl1 : 0 < l1Norm (P.residual xz.1 xz.2) :=
          lt_of_le_of_ne (l1Norm_nonneg _) fun heq ↦ (pick_spec prev).2 (l1Norm_eq_zero.mp heq.symm)
        let alpha := tau (m + 1) / (Real.sqrt 2 * l1Norm (P.residual xz.1 xz.2))
        ⟨(prev.1.1 + alpha • P.residual xz.1 xz.2,
          prev.1.2 + alpha * l1Norm (P.residual xz.1 xz.2)),
         add_pos prev.2 (mul_pos (div_pos (htau (m + 1) (by omega))
           (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hl1)) hl1)⟩
  let lam : ℕ → Fin m → ℝ := fun k ↦ (st k).1.1
  let rho : ℕ → ℝ := fun k ↦ (st k).1.2
  let x : ℕ → Fin n → ℝ := fun k ↦ (pick (st k)).1
  let z : ℕ → Fin d → ℝ := fun k ↦ (pick (st k)).2
  have hrho1_pos' : 0 < rho 1 := hrho1
  refine ⟨x, z, lam, rho, rfl, rfl,
    isALMSubgrad1Seq_of_ausal P hXc hZc hepsP htau hrho1_pos'
      (fun k _ ↦ (pick_spec (st k)).1) (fun k _ ↦ (pick_spec (st k)).2)
      (fun k hk ↦ by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl)
      (fun k hk ↦ by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl),
    fun k _ ↦ (pick_spec (st k)).1⟩

end ALMSubgrad1Defs

/-! ### 3. Lemma A.2 and Theorem 3.8 (Complexity, Convergence, and Finite Termination) -/

section ALMSubgrad1Analysis

private lemma almSubgrad1_fejer_step_raw {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hXc : IsCompact P.X) (hZc : IsCompact P.Z) {epsP tauK : ℝ} (htau : 0 < tauK)
    {xK : Fin n → ℝ} {zK : Fin d → ℝ} {lamK lamNext : Fin m → ℝ} {rhoK rhoNext : ℝ}
    (hxK : xK ∈ P.X) (hzK : zK ∈ P.Z)
    (hal : P.alFun xK zK lamK rhoK ≤ P.alDualFun lamK rhoK + epsP)
    (hres : 0 < l1Norm (P.residual xK zK))
    (hlam : lamNext =
      lamK + (tauK / (Real.sqrt 2 * l1Norm (P.residual xK zK))) • P.residual xK zK)
    (hrho : rhoNext =
      rhoK + (tauK / (Real.sqrt 2 * l1Norm (P.residual xK zK))) * l1Norm (P.residual xK zK))
    (w : (Fin m → ℝ) × ℝ) (hw : P.alDualFun w.1 w.2 = P.optVal) :
    ∑ i, (lamNext i - w.1 i) ^ 2 + (rhoNext - w.2) ^ 2 ≤
      ∑ i, (lamK i - w.1 i) ^ 2 + (rhoK - w.2) ^ 2 + tauK ^ 2 -
        2 * (tauK / (Real.sqrt 2 * l1Norm (P.residual xK zK))) *
          (P.optVal - P.alDualFun lamK rhoK - epsP) := by
  let r := P.residual xK zK
  let alpha := tauK / (Real.sqrt 2 * l1Norm r)
  have halpha_nn : 0 ≤ alpha :=
    (div_pos htau (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hres)).le
  have hlam' : ∀ i, lamNext i = lamK i + alpha * r i := fun i ↦ by
    simp [hlam, alpha, r]
  have hlam_exp : ∑ i, (lamNext i - w.1 i) ^ 2 =
      ∑ i, (lamK i - w.1 i) ^ 2 + 2 * alpha * (r ⬝ᵥ (lamK - w.1)) +
        alpha ^ 2 * ∑ i, (r i) ^ 2 := by
    simp_rw [hlam', show ∀ i, (lamK i + alpha * r i - w.1 i) ^ 2 =
        (lamK i - w.1 i) ^ 2 + 2 * alpha * (r i * (lamK i - w.1 i)) +
          alpha ^ 2 * (r i) ^ 2 from fun i ↦ by ring]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, dotProduct, Pi.sub_apply]
  have hrho_exp : (rhoNext - w.2) ^ 2 =
      (rhoK - w.2) ^ 2 + 2 * alpha * (l1Norm r * (rhoK - w.2)) +
        alpha ^ 2 * (l1Norm r) ^ 2 := by
    rw [hrho]
    change (rhoK + alpha * l1Norm r - w.2) ^ 2 = _
    ring
  have hquad : alpha ^ 2 * (∑ i, (r i) ^ 2 + (l1Norm r) ^ 2) ≤ tauK ^ 2 := by
    have hmul : alpha ^ 2 * (∑ i, (r i) ^ 2 + (l1Norm r) ^ 2) ≤
        alpha ^ 2 * (2 * (l1Norm r) ^ 2) := by
      have := sum_sq_le_l1Norm_sq r
      gcongr
      linarith
    have heq : alpha ^ 2 * (2 * (l1Norm r) ^ 2) = tauK ^ 2 := by
      dsimp only [alpha]
      rw [div_pow, mul_pow, Real.sq_sqrt zero_lt_two.le]
      exact div_mul_cancel₀ _ (mul_ne_zero two_ne_zero (pow_ne_zero 2 hres.ne'))
    exact hmul.trans_eq heq
  have hsubg := P.alDualFun_le_add_eps hXc hZc hxK hzK hal w.1 w.2
  rw [hw] at hsubg
  have hdot_neg : r ⬝ᵥ (w.1 - lamK) = -(r ⬝ᵥ (lamK - w.1)) := by
    rw [← dotProduct_neg, neg_sub]
  have hlin : r ⬝ᵥ (lamK - w.1) + l1Norm r * (rhoK - w.2) ≤
      -(P.optVal - P.alDualFun lamK rhoK - epsP) := by
    rw [hdot_neg] at hsubg
    linarith
  have hlin_scaled : 2 * alpha * (r ⬝ᵥ (lamK - w.1) + l1Norm r * (rhoK - w.2)) ≤
      -(2 * alpha * (P.optVal - P.alDualFun lamK rhoK - epsP)) := by
    have := mul_le_mul_of_nonneg_left hlin (mul_nonneg zero_le_two halpha_nn)
    linarith
  linarith

/-- Finite-horizon dual suboptimality gap bound: for any `K ≥ 1` prefix `IsALMSubgrad1Prefix` under
`P.IsAssumption21`, the minimum dual gap over `k ∈ Finset.Icc 1 K` is bounded by
`(M / √2) * (d₀^2 + ∑ τ_j^2) / (∑ τ_j) + epsP`. -/
theorem almSubgrad1Prefix_gap_bound {m n d K : ℕ} (P : TwoBlockMILP m n d)
    (hA : P.IsAssumption21) {epsP : ℝ} {tau : ℕ → ℝ} {x : ℕ → Fin n → ℝ} {z : ℕ → Fin d → ℝ}
    {lam : ℕ → Fin m → ℝ} {rho : ℕ → ℝ}
    (hseq : IsALMSubgrad1Prefix P K epsP tau x z lam rho) :
    ∃ k ∈ Finset.Icc 1 K,
      P.optVal - P.alDualFun (lam k) (rho k) ≤
        (P.alDualResidualMax / Real.sqrt 2) *
          (P.dualOptL1Dist (lam 1) (rho 1) ^ 2 + ∑ j ∈ Finset.Icc 1 K, tau j ^ 2) /
          (∑ j ∈ Finset.Icc 1 K, tau j) + epsP := by
  obtain ⟨wStar, hwStar_opt, hwStar_dist⟩ := P.exists_dualOpt_l1Dist_min hA (lam 1) (rho 1)
  have hwStar_val : P.alDualFun wStar.1 wStar.2 = P.optVal :=
    ((P.mem_dualOptSet_iff_eq_optVal hA).mp hwStar_opt).2
  let phi : ℕ → ℝ := fun k ↦ ∑ i, (lam k i - wStar.1 i) ^ 2 + (rho k - wStar.2) ^ 2
  let alpha : ℕ → ℝ := fun k ↦ tau k / (Real.sqrt 2 * l1Norm (P.residual (x k) (z k)))
  have hphi_1 : phi 1 ≤ P.dualOptL1Dist (lam 1) (rho 1) ^ 2 := by
    have h1 : ∑ i, (lam 1 i - wStar.1 i) ^ 2 ≤ l1Norm (lam 1 - wStar.1) ^ 2 := by
      simpa [Pi.sub_apply] using sum_sq_le_l1Norm_sq (lam 1 - wStar.1)
    have h2 : (rho 1 - wStar.2) ^ 2 = |rho 1 - wStar.2| ^ 2 := (sq_abs _).symm
    have h3 : l1Norm (lam 1 - wStar.1) ^ 2 + |rho 1 - wStar.2| ^ 2 ≤
        (l1Norm (lam 1 - wStar.1) + |rho 1 - wStar.2|) ^ 2 := by
      nlinarith [l1Norm_nonneg (lam 1 - wStar.1), abs_nonneg (rho 1 - wStar.2)]
    rw [hwStar_dist] at h3
    dsimp only [phi]
    linarith
  have hsum_ineq : ∀ N, N ≤ K →
      phi (N + 1) +
        ∑ k ∈ Finset.Icc 1 N, 2 * alpha k * (P.optVal - P.alDualFun (lam k) (rho k) - epsP) ≤
      phi 1 + ∑ k ∈ Finset.Icc 1 N, tau k ^ 2 := by
    intro N hNK
    induction N with
    | zero => simp
    | succ N ih =>
      have hNK_mem : N + 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by omega, hNK⟩
      have haux := hseq.ausal_step (N + 1) hNK_mem
      have hfe := almSubgrad1_fejer_step_raw P hA.compact_X hA.compact_Z
        (hseq.tau_pos (N + 1) hNK_mem) haux.1 haux.2.1 haux.2.2 (hseq.res_pos (N + 1) hNK_mem)
        (hseq.lam_succ (N + 1) hNK_mem) (hseq.rho_succ (N + 1) hNK_mem) wStar hwStar_val
      by_cases hN0 : N = 0
      · subst hN0
        simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton]
        dsimp only [phi, alpha] at hfe ⊢
        linarith
      · have ihN := ih (Nat.le_of_succ_le hNK)
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1),
          Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
        dsimp only [phi, alpha] at hfe ihN ⊢
        linarith
  have hphi_K1 : 0 ≤ phi (K + 1) :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
  have hsum_K :
      ∑ k ∈ Finset.Icc 1 K, 2 * alpha k * (P.optVal - P.alDualFun (lam k) (rho k) - epsP) ≤
        P.dualOptL1Dist (lam 1) (rho 1) ^ 2 + ∑ j ∈ Finset.Icc 1 K, tau j ^ 2 := by
    linarith [hsum_ineq K le_rfl]
  let hne : (Finset.Icc 1 K).Nonempty := Finset.nonempty_Icc.mpr hseq.K_pos
  obtain ⟨kMin, hkMin_mem, hkMin_min⟩ :=
    Finset.exists_mem_eq_inf' hne (fun k ↦ P.optVal - P.alDualFun (lam k) (rho k))
  let gMin := P.optVal - P.alDualFun (lam kMin) (rho kMin)
  have hgMin_le : ∀ k ∈ Finset.Icc 1 K, gMin ≤ P.optVal - P.alDualFun (lam k) (rho k) :=
    fun k hk ↦ by dsimp only [gMin]; rw [← hkMin_min]; exact Finset.inf'_le _ hk
  have hM_pos : 0 < P.alDualResidualMax := by
    have h1K : 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨le_rfl, hseq.K_pos⟩
    have haux1 := hseq.ausal_step 1 h1K
    exact lt_of_lt_of_le (hseq.res_pos 1 h1K)
      (P.l1Norm_residual_le_alDualResidualMax hA haux1.1 haux1.2.1)
  have hsum_tau_pos : 0 < ∑ j ∈ Finset.Icc 1 K, tau j :=
    Finset.sum_pos (fun j hj ↦ hseq.tau_pos j hj) hne
  refine ⟨kMin, hkMin_mem, ?_⟩
  by_cases hg_le : gMin - epsP ≤ 0
  · have hrhs_nn : 0 ≤ (P.alDualResidualMax / Real.sqrt 2) *
        (P.dualOptL1Dist (lam 1) (rho 1) ^ 2 + ∑ j ∈ Finset.Icc 1 K, tau j ^ 2) /
        (∑ j ∈ Finset.Icc 1 K, tau j) :=
      div_nonneg (mul_nonneg (div_nonneg hM_pos.le (Real.sqrt_nonneg 2))
        (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
        hsum_tau_pos.le
    linarith
  · have hg_pos : 0 < gMin - epsP := lt_of_not_ge hg_le
    have hsum_alpha_lb : (∑ j ∈ Finset.Icc 1 K, tau j) / (Real.sqrt 2 * P.alDualResidualMax) ≤
        ∑ k ∈ Finset.Icc 1 K, alpha k := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have haux := hseq.ausal_step k hk
      exact div_le_div_of_nonneg_left (hseq.tau_pos k hk).le
        (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (hseq.res_pos k hk))
        (mul_le_mul_of_nonneg_left
          (P.l1Norm_residual_le_alDualResidualMax hA haux.1 haux.2.1) (Real.sqrt_nonneg 2))
    have hlow_sum : 2 * (gMin - epsP) * ∑ k ∈ Finset.Icc 1 K, alpha k ≤
        ∑ k ∈ Finset.Icc 1 K, 2 * alpha k * (P.optVal - P.alDualFun (lam k) (rho k) - epsP) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have halpha_pos : 0 < alpha k := div_pos (hseq.tau_pos k hk)
        (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (hseq.res_pos k hk))
      have hdiff_le : gMin - epsP ≤ P.optVal - P.alDualFun (lam k) (rho k) - epsP :=
        sub_le_sub_right (hgMin_le k hk) epsP
      nlinarith
    have hmul_le : (gMin - epsP) *
        (2 * ((∑ j ∈ Finset.Icc 1 K, tau j) / (Real.sqrt 2 * P.alDualResidualMax))) ≤
        P.dualOptL1Dist (lam 1) (rho 1) ^ 2 + ∑ j ∈ Finset.Icc 1 K, tau j ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hsum_alpha_lb (by linarith : 0 ≤ 2 * (gMin - epsP))
      have h2 := h1.trans (hlow_sum.trans hsum_K)
      linarith [show (gMin - epsP) * (2 * ((∑ j ∈ Finset.Icc 1 K, tau j) /
          (Real.sqrt 2 * P.alDualResidualMax))) =
        2 * (gMin - epsP) * ((∑ j ∈ Finset.Icc 1 K, tau j) /
          (Real.sqrt 2 * P.alDualResidualMax)) by ring]
    have hden_pos : 0 < 2 * ((∑ j ∈ Finset.Icc 1 K, tau j) /
        (Real.sqrt 2 * P.alDualResidualMax)) := by positivity
    have hdiv := (le_div_iff₀ hden_pos).mpr hmul_le
    have hrhs_eq :
        (P.dualOptL1Dist (lam 1) (rho 1) ^ 2 + ∑ j ∈ Finset.Icc 1 K, tau j ^ 2) /
          (2 * ((∑ j ∈ Finset.Icc 1 K, tau j) / (Real.sqrt 2 * P.alDualResidualMax))) =
        (P.alDualResidualMax / Real.sqrt 2) *
          (P.dualOptL1Dist (lam 1) (rho 1) ^ 2 + ∑ j ∈ Finset.Icc 1 K, tau j ^ 2) /
          (∑ j ∈ Finset.Icc 1 K, tau j) := by
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', hM_pos.ne', hsum_tau_pos.ne']
      rw [Real.sq_sqrt zero_lt_two.le]
    linarith [hdiv.trans_eq hrhs_eq]

/-- Dual suboptimality gap bound over `[1, K]`: for any `K ≥ 1` and `IsALMSubgrad1Seq` under
`P.IsAssumption21`, there exists `k ∈ Finset.Icc 1 K` satisfying the Fejér dual gap estimate. -/
theorem almSubgrad1_gap_bound {m n d : ℕ} (P : TwoBlockMILP m n d) (hA : P.IsAssumption21)
    {epsP : ℝ} {tau : ℕ → ℝ} {x : ℕ → Fin n → ℝ} {z : ℕ → Fin d → ℝ}
    {lam : ℕ → Fin m → ℝ} {rho : ℕ → ℝ}
    (hseq : IsALMSubgrad1Seq P epsP tau x z lam rho) {K : ℕ} (hK : 1 ≤ K) :
    ∃ k ∈ Finset.Icc 1 K,
      P.optVal - P.alDualFun (lam k) (rho k) ≤
        (P.alDualResidualMax / Real.sqrt 2) *
          (P.dualOptL1Dist (lam 1) (rho 1) ^ 2 + ∑ j ∈ Finset.Icc 1 K, tau j ^ 2) /
          (∑ j ∈ Finset.Icc 1 K, tau j) + epsP :=
  almSubgrad1Prefix_gap_bound P hA (hseq.toPrefix hK)

/-- `Finset.inf'` form of `almSubgrad1_gap_bound` over `Finset.Icc 1 K`. -/
theorem almSubgrad1_gap_bound_inf {m n d : ℕ} (P : TwoBlockMILP m n d) (hA : P.IsAssumption21)
    {epsP : ℝ} {tau : ℕ → ℝ} {x : ℕ → Fin n → ℝ} {z : ℕ → Fin d → ℝ}
    {lam : ℕ → Fin m → ℝ} {rho : ℕ → ℝ}
    (hseq : IsALMSubgrad1Seq P epsP tau x z lam rho) {K : ℕ} (hK : 1 ≤ K) :
    (Finset.Icc 1 K).inf' (Finset.nonempty_Icc.mpr hK)
        (fun k ↦ P.optVal - P.alDualFun (lam k) (rho k)) ≤
      (P.alDualResidualMax / Real.sqrt 2) *
        (P.dualOptL1Dist (lam 1) (rho 1) ^ 2 + ∑ j ∈ Finset.Icc 1 K, tau j ^ 2) /
        (∑ j ∈ Finset.Icc 1 K, tau j) + epsP := by
  obtain ⟨k, hk, hle⟩ := almSubgrad1_gap_bound P hA hseq hK
  exact (Finset.inf'_le (fun j ↦ P.optVal - P.alDualFun (lam j) (rho j)) hk).trans hle

/-- Finite-horizon iteration complexity of the first dual subgradient method: with constant step
size `tau = d₀ / √K` for `K = ⌈2 M² d₀² / epsD²⌉`, `IsALMSubgrad1Prefix` finds a dual iterate in
`[1, K]` within `epsP + epsD` of `P.optVal`. -/
theorem almSubgrad1Prefix_complexity {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hA : P.IsAssumption21) {epsP epsD : ℝ} (hepsD : 0 < epsD)
    {x : ℕ → Fin n → ℝ} {z : ℕ → Fin d → ℝ}
    {lam : ℕ → Fin m → ℝ} {rho : ℕ → ℝ}
    (hd₀ : 0 < P.dualOptL1Dist (lam 1) (rho 1)) (hM : 0 < P.alDualResidualMax)
    (hseq : IsALMSubgrad1Prefix P
      (Nat.ceil (2 * P.alDualResidualMax ^ 2 *
        P.dualOptL1Dist (lam 1) (rho 1) ^ 2 / epsD ^ 2))
      epsP
      (fun _ ↦ P.dualOptL1Dist (lam 1) (rho 1) /
        Real.sqrt (Nat.ceil (2 * P.alDualResidualMax ^ 2 *
          P.dualOptL1Dist (lam 1) (rho 1) ^ 2 / epsD ^ 2)))
      x z lam rho) :
    let K := Nat.ceil (2 * P.alDualResidualMax ^ 2 *
      P.dualOptL1Dist (lam 1) (rho 1) ^ 2 / epsD ^ 2)
    1 ≤ K ∧ ∃ k ∈ Finset.Icc 1 K, P.optVal - P.alDualFun (lam k) (rho k) ≤ epsP + epsD := by
  intro K
  let d₀ := P.dualOptL1Dist (lam 1) (rho 1)
  let M := P.alDualResidualMax
  have hK_pos : 1 ≤ K := hseq.K_pos
  have hK_r : 0 < (K : ℝ) := by exact_mod_cast hK_pos
  have hsqrtK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK_r
  have hsqK : Real.sqrt K ^ 2 = (K : ℝ) := Real.sq_sqrt hK_r.le
  obtain ⟨k, hk, hgap⟩ := almSubgrad1Prefix_gap_bound P hA hseq
  have hcard : ((Finset.Icc 1 K).card : ℝ) = (K : ℝ) := by rw [Nat.card_Icc]; simp
  have hsum_tau : ∑ _j ∈ Finset.Icc 1 K, d₀ / Real.sqrt K = Real.sqrt K * d₀ := by
    calc ∑ _j ∈ Finset.Icc 1 K, d₀ / Real.sqrt K = (K : ℝ) * (d₀ / Real.sqrt K) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ = (Real.sqrt K * Real.sqrt K) * (d₀ / Real.sqrt K) := by
          rw [Real.mul_self_sqrt hK_r.le]
      _ = Real.sqrt K * d₀ := by field_simp [hsqrtK_pos.ne']
  have hsum_tau2 : ∑ _j ∈ Finset.Icc 1 K, (d₀ / Real.sqrt K) ^ 2 = d₀ ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard, div_pow, hsqK]
    field_simp [hK_r.ne']
  have hrhs_eq :
      (M / Real.sqrt 2) * (d₀ ^ 2 + ∑ _j ∈ Finset.Icc 1 K, (d₀ / Real.sqrt K) ^ 2) /
          (∑ _j ∈ Finset.Icc 1 K, d₀ / Real.sqrt K) =
        Real.sqrt 2 * M * d₀ / Real.sqrt K := by
    rw [hsum_tau, hsum_tau2]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_lt_two.le
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', hsqrtK_pos.ne', hd₀.ne']
    rw [hsq2]
    ring
  have hsq_le : (Real.sqrt 2 * M * d₀ / Real.sqrt K) ^ 2 ≤ epsD ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt zero_lt_two.le, hsqK, div_le_iff₀ hK_r]
    have hceil : 2 * M ^ 2 * d₀ ^ 2 / epsD ^ 2 ≤ (K : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ (sq_pos_of_pos hepsD)] at hceil
    linarith
  have hle_epsD : Real.sqrt 2 * M * d₀ / Real.sqrt K ≤ epsD := by
    have hnn : 0 ≤ Real.sqrt 2 * M * d₀ / Real.sqrt K := by positivity
    nlinarith [sq_nonneg (epsD - Real.sqrt 2 * M * d₀ / Real.sqrt K)]
  refine ⟨hK_pos, k, hk, ?_⟩
  change P.optVal - P.alDualFun (lam k) (rho k) ≤
      (M / Real.sqrt 2) * (d₀ ^ 2 + ∑ _j ∈ Finset.Icc 1 K, (d₀ / Real.sqrt K) ^ 2) /
        (∑ _j ∈ Finset.Icc 1 K, d₀ / Real.sqrt K) + epsP at hgap
  linarith [hgap.trans_eq (by rw [hrhs_eq])]

/-- Iteration complexity of `IsALMSubgrad1Seq`: for `0 < epsD` and `0 < d₀`, setting
`K = ⌈2 M² d₀² / epsD²⌉` and constant `tau = d₀ / √K` achieves dual gap at most `epsP + epsD`
within `K` iterations. -/
theorem almSubgrad1_complexity {m n d : ℕ} (P : TwoBlockMILP m n d) (hA : P.IsAssumption21)
    {epsP epsD : ℝ} (hepsD : 0 < epsD)
    {x : ℕ → Fin n → ℝ} {z : ℕ → Fin d → ℝ}
    {lam : ℕ → Fin m → ℝ} {rho : ℕ → ℝ}
    (hd₀ : 0 < P.dualOptL1Dist (lam 1) (rho 1))
    (hseq : IsALMSubgrad1Seq P epsP
      (fun _ ↦ P.dualOptL1Dist (lam 1) (rho 1) /
        Real.sqrt (Nat.ceil (2 * P.alDualResidualMax ^ 2 *
          P.dualOptL1Dist (lam 1) (rho 1) ^ 2 / epsD ^ 2)))
      x z lam rho) :
    let K := Nat.ceil (2 * P.alDualResidualMax ^ 2 *
      P.dualOptL1Dist (lam 1) (rho 1) ^ 2 / epsD ^ 2)
    1 ≤ K ∧ ∃ k ∈ Finset.Icc 1 K, P.optVal - P.alDualFun (lam k) (rho k) ≤ epsP + epsD := by
  intro K
  have hM : 0 < P.alDualResidualMax := by
    have haux1 := hseq.ausal_step 1 le_rfl
    exact lt_of_lt_of_le (hseq.res_pos 1 le_rfl)
      (P.l1Norm_residual_le_alDualResidualMax hA haux1.1 haux1.2.1)
  have hK : 1 ≤ K := Nat.ceil_pos.mpr (by positivity)
  exact almSubgrad1Prefix_complexity P hA hepsD hd₀ hM (hseq.toPrefix hK)

/-- Boundary case `d₀ = 0` for the dual suboptimality gap: if `P.dualOptL1Dist lam1 rho1 = 0` under
`P.IsAssumption21`, then the initial dual gap vanishes and is at most `epsP + epsD` for any
`epsP, epsD ≥ 0`. -/
theorem almSubgrad1_gap_le_of_dualOptL1Dist_zero {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hA : P.IsAssumption21) {lam1 : Fin m → ℝ} {rho1 epsP epsD : ℝ}
    (hd : P.dualOptL1Dist lam1 rho1 = 0) (hepsP : 0 ≤ epsP) (hepsD : 0 ≤ epsD) :
    P.optVal - P.alDualFun lam1 rho1 = 0 ∧ P.optVal - P.alDualFun lam1 rho1 ≤ epsP + epsD := by
  have heq := P.alDualFun_eq_optVal_of_dualOptL1Dist_zero hA hd
  exact ⟨sub_eq_zero.mpr heq.symm, by linarith⟩

private lemma fejer_inconsistent_aux {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hA : P.IsAssumption21) {tau : ℕ → ℝ}
    {x : ℕ → Fin n → ℝ} {z : ℕ → Fin d → ℝ}
    {lam : ℕ → Fin m → ℝ} {rho : ℕ → ℝ}
    (htau : ∀ k ≥ 1, 0 < tau k) (hs2 : Summable (fun k ↦ tau k ^ 2)) (hns : ¬ Summable tau)
    (hstep : ∀ k ≥ 1, x k ∈ P.X ∧ z k ∈ P.Z ∧
      P.alFun (x k) (z k) (lam k) (rho k) ≤ P.alDualFun (lam k) (rho k))
    (hres : ∀ k ≥ 1, 0 < l1Norm (P.residual (x k) (z k)))
    (hlam : ∀ k ≥ 1, lam (k + 1) =
      lam k + (tau k / (Real.sqrt 2 * l1Norm (P.residual (x k) (z k)))) • P.residual (x k) (z k))
    (hrho : ∀ k ≥ 1, rho (k + 1) =
      rho k + (tau k / (Real.sqrt 2 * l1Norm (P.residual (x k) (z k)))) *
        l1Norm (P.residual (x k) (z k))) :
    False := by
  obtain ⟨wStar, hwStar⟩ := P.nonempty_dualOptSet hA
  have hwStar_val : P.alDualFun wStar.1 wStar.2 = P.optVal :=
    ((P.mem_dualOptSet_iff_eq_optVal hA).mp hwStar).2
  let phi : ℕ → ℝ := fun k ↦ ∑ i, (lam k i - wStar.1 i) ^ 2 + (rho k - wStar.2) ^ 2
  have hfejer : ∀ k ≥ 1, phi (k + 1) ≤ phi k + tau k ^ 2 := fun k hk ↦ by
    have haux := hstep k hk
    have hfe := almSubgrad1_fejer_step_raw (epsP := 0) P hA.compact_X hA.compact_Z (htau k hk)
      haux.1 haux.2.1 (by simpa using haux.2.2) (hres k hk) (hlam k hk) (hrho k hk)
      wStar hwStar_val
    have hdual_le : P.alDualFun (lam k) (rho k) ≤ P.optVal :=
      P.alDualFun_le_optVal hA.feasible hA.compact_X hA.compact_Z (lam k) (rho k)
    have halpha_nn : 0 ≤ tau k / (Real.sqrt 2 * l1Norm (P.residual (x k) (z k))) :=
      (div_pos (htau k hk) (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (hres k hk))).le
    have hterm_nn : 0 ≤ 2 * (tau k / (Real.sqrt 2 * l1Norm (P.residual (x k) (z k)))) *
        (P.optVal - P.alDualFun (lam k) (rho k) - 0) :=
      mul_nonneg (mul_nonneg zero_le_two halpha_nn) (by linarith)
    dsimp only [phi]
    linarith
  have hphi_le : ∀ k ≥ 1, phi k ≤ phi 1 + ∑ j ∈ Finset.Ico 1 k, tau j ^ 2 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk]
      linarith [hfejer k hk]
  let B : ℝ := phi 1 + ∑' j, tau j ^ 2
  have hrho_upper : ∀ k ≥ 1, rho k ≤ wStar.2 + Real.sqrt B := fun k hk ↦ by
    have hs : 0 ≤ ∑ i, (lam k i - wStar.1 i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hts : ∑ j ∈ Finset.Ico 1 k, tau j ^ 2 ≤ ∑' j, tau j ^ 2 :=
      hs2.sum_le_tsum (Finset.Ico 1 k) fun j _ ↦ sq_nonneg (tau j)
    have hsq : (rho k - wStar.2) ^ 2 ≤ B := by dsimp only [B, phi] at *; linarith [hphi_le k hk]
    have habs : |rho k - wStar.2| ≤ Real.sqrt B := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
    linarith [(abs_le.mp habs).2]
  have hrho_sum : ∀ k ≥ 1, rho k = rho 1 + (∑ j ∈ Finset.Ico 1 k, tau j) / Real.sqrt 2 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hsucc : rho (k + 1) = rho k + tau k / Real.sqrt 2 := by
        rw [hrho k hk]; field_simp [(hres k hk).ne']
      rw [hsucc, ih, Finset.sum_Ico_succ_top hk, add_div, add_assoc]
  have hns_shift : ¬ Summable (fun j ↦ tau (j + 1)) := (summable_nat_add_iff 1).not.mpr hns
  obtain ⟨N, hN⟩ : ∃ N : ℕ, Real.sqrt 2 * (wStar.2 + Real.sqrt B - rho 1) <
      ∑ j ∈ Finset.range N, tau (j + 1) := by
    by_contra hle
    push Not at hle
    exact hns_shift (summable_of_sum_range_le (fun j ↦ (htau (j + 1) (by omega)).le) hle)
  have hshift_eq : ∑ j ∈ Finset.range N, tau (j + 1) = ∑ j ∈ Finset.Ico 1 (N + 1), tau j := by
    clear hN
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_Ico_succ_top (by omega : 1 ≤ N + 1), ih]
  have hdiv_gt : wStar.2 + Real.sqrt B - rho 1 <
      (∑ j ∈ Finset.Ico 1 (N + 1), tau j) / Real.sqrt 2 := by
    rw [← hshift_eq, lt_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
    linarith
  linarith [hrho_sum (N + 1) (by omega), hrho_upper (N + 1) (by omega)]

/-- Inconsistency of infinite non-terminating `IsALMSubgrad1Seq` at `epsP = 0` under
square-summable, non-summable step sizes: under `P.IsAssumption21`,
`IsALMSubgrad1Seq P 0 tau x z lam rho` with `Summable (fun k ↦ tau k ^ 2)` and `¬ Summable tau`
is impossible because `rho k → +∞` contradicts the Fejér upper bound. -/
theorem almSubgrad1_zero_inconsistent {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hA : P.IsAssumption21) {tau : ℕ → ℝ}
    {x : ℕ → Fin n → ℝ} {z : ℕ → Fin d → ℝ}
    {lam : ℕ → Fin m → ℝ} {rho : ℕ → ℝ}
    (hseq : IsALMSubgrad1Seq P 0 tau x z lam rho)
    (hs2 : Summable (fun k ↦ tau k ^ 2)) (hns : ¬ Summable tau) : False :=
  fejer_inconsistent_aux P hA hseq.tau_pos hs2 hns
    (fun k hk ↦ ⟨(hseq.ausal_step k hk).1, (hseq.ausal_step k hk).2.1,
      by simpa using (hseq.ausal_step k hk).2.2⟩)
    hseq.res_pos hseq.lam_succ hseq.rho_succ

/-- Under `P.IsAssumption21`, `IsALMSubgrad1Seq P 0 tau x z lam rho`,
`Summable (fun k ↦ tau k ^ 2)`, and `¬ Summable tau`, the dual sequence converges to a point in
`P.dualOptSet`. (Because `rho k → +∞` contradicts the Fejér bound under `res_pos`, these
hypotheses are jointly inconsistent; see `almSubgrad1_zero_inconsistent` and the non-vacuous
finite-termination theorem `almSubgrad1_zero_finite_termination`.) -/
theorem almSubgrad1_converges {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hA : P.IsAssumption21) {tau : ℕ → ℝ}
    {x : ℕ → Fin n → ℝ} {z : ℕ → Fin d → ℝ}
    {lam : ℕ → Fin m → ℝ} {rho : ℕ → ℝ}
    (hseq : IsALMSubgrad1Seq P 0 tau x z lam rho)
    (hs2 : Summable (fun k ↦ tau k ^ 2)) (hns : ¬ Summable tau) :
    ∃ wStar ∈ P.dualOptSet,
      Filter.Tendsto (fun k ↦ (lam k, rho k)) Filter.atTop (nhds wStar) :=
  False.elim (almSubgrad1_zero_inconsistent P hA hseq hs2 hns)

/-- Non-vacuous finite termination of the exact-subproblem (`epsP = 0`) dual subgradient method:
dropping the all-`k` nonzero-residual assumption, any trajectory with `∀ k ≥ 1, 0 < tau k`,
`Summable (fun k ↦ tau k ^ 2)`, and `¬ Summable tau` terminates finitely at some `k ≥ 1` with
`P.residual (x k) (z k) = 0` and an exact primal optimal solution
`P.IsPrimalOptimal (x k) (z k)`. -/
theorem almSubgrad1_zero_finite_termination {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hA : P.IsAssumption21) {tau : ℕ → ℝ}
    {x : ℕ → Fin n → ℝ} {z : ℕ → Fin d → ℝ}
    {lam : ℕ → Fin m → ℝ} {rho : ℕ → ℝ}
    (htau : ∀ k ≥ 1, 0 < tau k) (hs2 : Summable (fun k ↦ tau k ^ 2)) (hns : ¬ Summable tau)
    (hstep : ∀ k ≥ 1, x k ∈ P.X ∧ z k ∈ P.Z ∧
      P.alFun (x k) (z k) (lam k) (rho k) ≤ P.alDualFun (lam k) (rho k))
    (hupd : ∀ k ≥ 1, P.residual (x k) (z k) ≠ 0 →
      let alpha := tau k / (Real.sqrt 2 * l1Norm (P.residual (x k) (z k)))
      lam (k + 1) = lam k + alpha • P.residual (x k) (z k) ∧
      rho (k + 1) = rho k + alpha * l1Norm (P.residual (x k) (z k))) :
    ∃ k ≥ 1, P.residual (x k) (z k) = 0 ∧ P.IsPrimalOptimal (x k) (z k) := by
  by_contra hno
  push Not at hno
  have hne : ∀ k ≥ 1, P.residual (x k) (z k) ≠ 0 := fun k hk hres0 ↦ by
    have hs := hstep k hk
    have heps := isEpsSolution_of_alSubopt_of_residual_zero (epsP := 0) P hA hs.1 hs.2.1
      (by simpa using hs.2.2) hres0
    exact hno k hk hres0 ((P.isPrimalOptimal_iff_isEpsSolution_zero hA).mpr heps)
  have hres_pos : ∀ k ≥ 1, 0 < l1Norm (P.residual (x k) (z k)) := fun k hk ↦
    lt_of_le_of_ne (l1Norm_nonneg _) fun heq ↦ hne k hk (l1Norm_eq_zero.mp heq.symm)
  exact fejer_inconsistent_aux P hA htau hs2 hns hstep hres_pos
    (fun k hk ↦ (hupd k hk (hne k hk)).1) (fun k hk ↦ (hupd k hk (hne k hk)).2)

end ALMSubgrad1Analysis

/-! ### 4. Corollary 3.10: Dual Post-Processing -/

section PostProcessing

/-- Dual optimality and strict exact-penalization recovery from an `l`-approximate dual iterate:
if `(lamStar, rhoStar) ∈ P.dualOptSet`, `‖lamK - lamStar‖ ≤ l`, and `|rhoK - rhoStar| ≤ l` under
`P.IsAssumption21`, then `(lamK, rhoK + 2 * l) ∈ P.dualOptSet` and `(lamK, rho')` supports exact
penalization for every `rho' > rhoK + 2 * l`. -/
theorem almSubgrad1_postprocess_dualOpt {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hA : P.IsAssumption21) {lamStar lamK : Fin m → ℝ} {rhoStar rhoK l : ℝ}
    (hwStar : (lamStar, rhoStar) ∈ P.dualOptSet)
    (hlam : ‖lamK - lamStar‖ ≤ l) (hrho : |rhoK - rhoStar| ≤ l) :
    (lamK, rhoK + 2 * l) ∈ P.dualOptSet ∧
      ∀ rho' > rhoK + 2 * l, P.PairSupportsExactPenalization lamK rho' := by
  have hl_nn : 0 ≤ l := (norm_nonneg (lamK - lamStar)).trans hlam
  obtain ⟨hrhoStar_nn, hdualStar⟩ := (P.mem_dualOptSet_iff_eq_optVal hA).mp hwStar
  have hrho_diff : rhoStar - rhoK ≤ l := (le_abs_self _).trans (by rw [abs_sub_comm]; exact hrho)
  have hrhoK2l_nn : 0 ≤ rhoK + 2 * l := by linarith
  have hle_opt : P.optVal ≤ P.alDualFun lamK (rhoK + 2 * l) := by
    refine P.le_alDualFun_of_forall (P.nonempty_X hA) (P.nonempty_Z hA) fun x hx z hz ↦ ?_
    let r := P.residual x z
    have h1 : P.optVal ≤ P.alFun x z lamStar rhoStar :=
      hdualStar ▸ P.alDualFun_le_alFun hA.compact_X hA.compact_Z hx hz lamStar rhoStar
    have hholder : -(l * l1Norm r) ≤ (lamK - lamStar) ⬝ᵥ r := by
      have habs := (abs_le.mp (abs_dotProduct_le_norm_mul_l1Norm (lamK - lamStar) r)).1
      have hmul : ‖lamK - lamStar‖ * l1Norm r ≤ l * l1Norm r :=
        mul_le_mul_of_nonneg_right hlam (l1Norm_nonneg r)
      linarith
    have hrhs : l * l1Norm r ≤ (rhoK + 2 * l - rhoStar) * l1Norm r :=
      mul_le_mul_of_nonneg_right (by linarith) (l1Norm_nonneg r)
    have hexpand : P.alFun x z lamK (rhoK + 2 * l) = P.alFun x z lamStar rhoStar +
        (lamK - lamStar) ⬝ᵥ r + (rhoK + 2 * l - rhoStar) * l1Norm r := by
      rw [P.alFun_def, P.alFun_def, sub_dotProduct]
      ring
    linarith
  have hdual_eq : P.alDualFun lamK (rhoK + 2 * l) = P.optVal :=
    le_antisymm (P.alDualFun_le_optVal hA.feasible hA.compact_X hA.compact_Z lamK (rhoK + 2 * l))
      hle_opt
  exact ⟨(P.mem_dualOptSet_iff_eq_optVal hA).mpr ⟨hrhoK2l_nn, hdual_eq⟩,
    fun rho' hlt ↦ P.pairSupportsExactPenalization_of_alDualFun_eq_optVal_lt hA hdual_eq hlt⟩

/-- Approximate primal recovery after dual post-processing: setting
`rhoNew := max ‖lamK‖ (rhoK + 2 * l + 1)` ensures `0 < rhoNew`, `‖lamK‖ ≤ rhoNew`, and that every
`eps`-optimal solution of the augmented Lagrangian relaxation at `(lamK, rhoNew)` is an
`eps`-solution of `P`. -/
theorem almSubgrad1_postprocess_epsSolution {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hA : P.IsAssumption21) {lamStar lamK : Fin m → ℝ} {rhoStar rhoK l eps : ℝ}
    (hwStar : (lamStar, rhoStar) ∈ P.dualOptSet)
    (hlam : ‖lamK - lamStar‖ ≤ l) (hrho : |rhoK - rhoStar| ≤ l) :
    let rhoNew : ℝ := max ‖lamK‖ (rhoK + 2 * l + 1)
    0 < rhoNew ∧ ‖lamK‖ ≤ rhoNew ∧
      ∀ xBar ∈ P.X, ∀ zBar ∈ P.Z,
        P.alFun xBar zBar lamK rhoNew ≤ P.alDualFun lamK rhoNew + eps →
        P.IsEpsSolution xBar zBar eps := by
  intro rhoNew
  obtain ⟨hdmem, _⟩ := almSubgrad1_postprocess_dualOpt P hA hwStar hlam hrho
  obtain ⟨hrhoK2l_nn, hdual_eq⟩ := (P.mem_dualOptSet_iff_eq_optVal hA).mp hdmem
  have hrhoNew_pos : 0 < rhoNew :=
    lt_of_lt_of_le (by linarith) (le_max_right ‖lamK‖ (rhoK + 2 * l + 1))
  have hnorm_le : ‖lamK‖ ≤ rhoNew := le_max_left ‖lamK‖ (rhoK + 2 * l + 1)
  refine ⟨hrhoNew_pos, hnorm_le, fun xBar hxBar zBar hzBar hal ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := alDual_subopt_ineq_chain P hA hnorm_le hal
  have hle_sub : rhoK + 2 * l ≤ rhoNew - 1 := by
    have := le_max_right ‖lamK‖ (rhoK + 2 * l + 1)
    linarith
  have hdual_sub : P.alDualFun lamK (rhoNew - 1) = P.optVal :=
    le_antisymm (P.alDualFun_le_optVal hA.feasible hA.compact_X hA.compact_Z lamK (rhoNew - 1))
      (hdual_eq ▸ P.alDualFun_mono_rho (P.nonempty_X hA) hA.compact_X (P.nonempty_Z hA)
        hA.compact_Z lamK hle_sub)
  have hlow : P.optVal ≤ P.alFun xBar zBar lamK (rhoNew - 1) :=
    hdual_sub ▸ P.alDualFun_le_alFun hA.compact_X hA.compact_Z hxBar hzBar lamK (rhoNew - 1)
  have hdiff : P.alFun xBar zBar lamK rhoNew - P.alFun xBar zBar lamK (rhoNew - 1) =
      l1Norm (P.residual xBar zBar) := by
    rw [P.alFun_def, P.alFun_def]
    ring
  exact ⟨hxBar, hzBar, h1.trans (h2.trans h3), by linarith⟩

/-- Complete dual post-processing guarantee combining dual optimality recovery, strict exact
penalization, `eps`-solution soundness, and AUSAL iteration complexity at
`rhoNew := max ‖lamK‖ (rhoK + 2 * l + 1)`. -/
theorem almSubgrad1_postprocess {m n d : ℕ} (P : TwoBlockMILP m n d) (hA : P.IsAssumption21)
    {lamStar lamK : Fin m → ℝ} {rhoStar rhoK l eps : ℝ}
    (hwStar : (lamStar, rhoStar) ∈ P.dualOptSet)
    (hlam : ‖lamK - lamStar‖ ≤ l) (hrho : |rhoK - rhoStar| ≤ l)
    (heps : 0 < eps) {z₀ zBar₀ : Fin d → ℝ} (hz₀ : z₀ ∈ P.Z) {R : ℝ} (hR : 0 ≤ R)
    (hsub : P.Z ⊆ closedL1Ball zBar₀ R) :
    let rhoNew : ℝ := max ‖lamK‖ (rhoK + 2 * l + 1)
    (lamK, rhoK + 2 * l) ∈ P.dualOptSet ∧
      (∀ rho' > rhoK + 2 * l, P.PairSupportsExactPenalization lamK rho') ∧
      0 < rhoNew ∧ ‖lamK‖ ≤ rhoNew ∧
      (∀ xBar ∈ P.X, ∀ zBar ∈ P.Z,
        P.alFun xBar zBar lamK rhoNew ≤ P.alDualFun lamK rhoNew + eps →
        P.IsEpsSolution xBar zBar eps) ∧
      ∃ z t ub zBest T xStar zStar,
        z 0 = z₀ ∧
        IsAUSALRun P lamK rhoNew eps z t ub zBest T xStar zStar ∧
        (T : ℝ) ≤ (1 + 4 * rhoNew * matrixL1OpNorm P.bReal * R / eps) ^ d ∧
        P.IsEpsSolution xStar zStar eps := by
  intro rhoNew
  obtain ⟨hdmem, hExact⟩ := almSubgrad1_postprocess_dualOpt P hA hwStar hlam hrho
  obtain ⟨hrhoNew_pos, hnorm_le, hAll⟩ :=
    almSubgrad1_postprocess_epsSolution P hA hwStar hlam hrho
  obtain ⟨z, t, ub, zBest, T, xStar, zStar, hz0, hRun, hT_bd, hAL⟩ :=
    ausal_exists_run_and_complexity P hA lamK hrhoNew_pos.le heps hz₀ hR hsub
  obtain ⟨hxStar, hzStar, _⟩ :=
    hRun.alFun_le_alDualFun_add hA.compact_X hA.compact_Z hrhoNew_pos.le
  exact ⟨hdmem, hExact, hrhoNew_pos, hnorm_le, hAll, z, t, ub, zBest, T, xStar, zStar,
    hz0, hRun, hT_bd, hAll xStar hxStar zStar hzStar hAL⟩

end PostProcessing

/-! ### 5. Second Subgradient Method (Algorithm 3.3) and Finite Termination -/

section ALMSubgrad2

/-- Trajectory of the second augmented Lagrangian dual subgradient method on `P` with primal
tolerance `epsP > 0` and constant step scale `tau > 0`. -/
structure IsALMSubgrad2Seq {m n d : ℕ} (P : TwoBlockMILP m n d) (epsP tau : ℝ)
    (x : ℕ → Fin n → ℝ) (z : ℕ → Fin d → ℝ)
    (lam : ℕ → Fin m → ℝ) (rho : ℕ → ℝ) : Prop where
  /-- Primal tolerance `epsP` is positive. -/
  epsP_pos : 0 < epsP
  /-- Step scale `tau` is positive. -/
  tau_pos : 0 < tau
  /-- Initial penalty parameter `rho 1` is positive. -/
  rho1_pos : 0 < rho 1
  /-- Initial multiplier satisfies `‖lam 1‖ ≤ rho 1`. -/
  lam1_le_rho1 : ‖lam 1‖ ≤ rho 1
  /-- Each iterate `(x k, z k)` (`k ≥ 1`) is `epsP`-optimal for the AL relaxation at
  `(lam k, rho k)`. -/
  ausal_step : ∀ k ≥ 1, x k ∈ P.X ∧ z k ∈ P.Z ∧
    P.alFun (x k) (z k) (lam k) (rho k) ≤ P.alDualFun (lam k) (rho k) + epsP
  /-- Dual and penalty update whenever the stopping condition `‖residual (x k) (z k)‖₁ ≤ epsP`
  has not yet been reached. -/
  update_step : ∀ k ≥ 1, epsP < l1Norm (P.residual (x k) (z k)) →
    let alpha := tau / l1Norm (P.residual (x k) (z k))
    lam (k + 1) = lam k + alpha • P.residual (x k) (z k) ∧
    rho (k + 1) = max ‖lam (k + 1)‖ (rho k + alpha * l1Norm (P.residual (x k) (z k)))

/-- Equivalence characterization of `IsALMSubgrad2Seq`. -/
@[simp, grind =] lemma isALMSubgrad2Seq_iff {m n d : ℕ} {P : TwoBlockMILP m n d} {epsP tau : ℝ}
    {x : ℕ → Fin n → ℝ} {z : ℕ → Fin d → ℝ}
    {lam : ℕ → Fin m → ℝ} {rho : ℕ → ℝ} :
    IsALMSubgrad2Seq P epsP tau x z lam rho ↔
      0 < epsP ∧ 0 < tau ∧ 0 < rho 1 ∧ ‖lam 1‖ ≤ rho 1 ∧
      (∀ k ≥ 1, x k ∈ P.X ∧ z k ∈ P.Z ∧
        P.alFun (x k) (z k) (lam k) (rho k) ≤ P.alDualFun (lam k) (rho k) + epsP) ∧
      (∀ k ≥ 1, epsP < l1Norm (P.residual (x k) (z k)) →
        let alpha := tau / l1Norm (P.residual (x k) (z k))
        lam (k + 1) = lam k + alpha • P.residual (x k) (z k) ∧
        rho (k + 1) = max ‖lam (k + 1)‖ (rho k + alpha * l1Norm (P.residual (x k) (z k)))) :=
  ⟨fun h ↦ ⟨h.epsP_pos, h.tau_pos, h.rho1_pos, h.lam1_le_rho1, h.ausal_step, h.update_step⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

private noncomputable def alm2State {m n d : ℕ} (P : TwoBlockMILP m n d) (hA : P.IsAssumption21)
    {epsP tau : ℝ} (hepsP : 0 < epsP) (htau : 0 < tau)
    (lam1 : Fin m → ℝ) {rho1 : ℝ} (hrho1 : 0 < rho1) (hlam1 : ‖lam1‖ ≤ rho1)
    {z₀ zBar : Fin d → ℝ} (hz₀ : z₀ ∈ P.Z) {R : ℝ} (hR : 0 ≤ R)
    (hsub : P.Z ⊆ closedL1Ball zBar R) :
    ℕ → {w : (Fin m → ℝ) × ℝ // 0 < w.2 ∧ ‖w.1‖ ≤ w.2}
  | 0 => ⟨(lam1, rho1), hrho1, hlam1⟩
  | 1 => ⟨(lam1, rho1), hrho1, hlam1⟩
  | k + 2 =>
    let prev := alm2State P hA hepsP htau lam1 hrho1 hlam1 hz₀ hR hsub (k + 1)
    let xz := ausalPick P hA hepsP hz₀ hR hsub prev.1.1 prev.2.1.le
    if hgt : epsP < l1Norm (P.residual xz.1 xz.2) then
      let alpha := tau / l1Norm (P.residual xz.1 xz.2)
      let lamNext := prev.1.1 + alpha • P.residual xz.1 xz.2
      let rhoNext := max ‖lamNext‖ (prev.1.2 + alpha * l1Norm (P.residual xz.1 xz.2))
      ⟨(lamNext, rhoNext), by
        have hpos : 0 < l1Norm (P.residual xz.1 xz.2) := hepsP.trans hgt
        exact lt_of_lt_of_le (add_pos prev.2.1 (mul_pos (div_pos htau hpos) hpos))
          (le_max_right _ _),
        le_max_left _ _⟩
    else prev

/-- Realization of `IsALMSubgrad2Seq` by `AUSAL`: under `P.IsAssumption21`, `0 < epsP`, `0 < tau`,
`0 < rho1`, `‖lam1‖ ≤ rho1`, and `P.Z ⊆ closedL1Ball zBar R`, there exists an `IsALMSubgrad2Seq`
starting at `(lam1, rho1)` whose every step is produced by an `IsAUSALRun` satisfying the AUSAL
complexity bound. -/
theorem exists_isALMSubgrad2Seq {m n d : ℕ} (P : TwoBlockMILP m n d) (hA : P.IsAssumption21)
    {epsP tau : ℝ} (hepsP : 0 < epsP) (htau : 0 < tau)
    (lam1 : Fin m → ℝ) {rho1 : ℝ} (hrho1 : 0 < rho1) (hlam1 : ‖lam1‖ ≤ rho1)
    {z₀ zBar : Fin d → ℝ} (hz₀ : z₀ ∈ P.Z) {R : ℝ} (hR : 0 ≤ R)
    (hsub : P.Z ⊆ closedL1Ball zBar R) :
    ∃ x z lam rho,
      lam 1 = lam1 ∧ rho 1 = rho1 ∧
      IsALMSubgrad2Seq P epsP tau x z lam rho ∧
      ∀ k ≥ 1, ∃ zSeq t ub zBest T, zSeq 0 = z₀ ∧
        IsAUSALRun P (lam k) (rho k) epsP zSeq t ub zBest T (x k) (z k) ∧
        (T : ℝ) ≤ (1 + 4 * rho k * matrixL1OpNorm P.bReal * R / epsP) ^ d := by
  let st := alm2State P hA hepsP htau lam1 hrho1 hlam1 hz₀ hR hsub
  let lam : ℕ → Fin m → ℝ := fun k ↦ (st k).1.1
  let rho : ℕ → ℝ := fun k ↦ (st k).1.2
  let x : ℕ → Fin n → ℝ := fun k ↦ (ausalPick P hA hepsP hz₀ hR hsub (lam k) (st k).2.1.le).1
  let z : ℕ → Fin d → ℝ := fun k ↦ (ausalPick P hA hepsP hz₀ hR hsub (lam k) (st k).2.1.le).2
  have hstep : ∀ k ≥ 1, x k ∈ P.X ∧ z k ∈ P.Z ∧
      P.alFun (x k) (z k) (lam k) (rho k) ≤ P.alDualFun (lam k) (rho k) + epsP ∧
      ∃ zSeq t ub zBest T, zSeq 0 = z₀ ∧
        IsAUSALRun P (lam k) (rho k) epsP zSeq t ub zBest T (x k) (z k) ∧
        (T : ℝ) ≤ (1 + 4 * rho k * matrixL1OpNorm P.bReal * R / epsP) ^ d :=
    fun k _ ↦ ausalPick_spec P hA hepsP hz₀ hR hsub (lam k) (st k).2.1.le
  refine ⟨x, z, lam, rho, rfl, rfl, ?_, fun k hk ↦ (hstep k hk).2.2.2⟩
  refine ⟨hepsP, htau, hrho1, hlam1,
    fun k hk ↦ ⟨(hstep k hk).1, (hstep k hk).2.1, (hstep k hk).2.2.1⟩, fun k hk hgt ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  change (alm2State P hA hepsP htau lam1 hrho1 hlam1 hz₀ hR hsub (j + 2)).1.1 = _ ∧
    (alm2State P hA hepsP htau lam1 hrho1 hlam1 hz₀ hR hsub (j + 2)).1.2 = _
  simp [alm2State, st, lam, rho, x, z, hgt]

/-- Finite termination of the second augmented Lagrangian dual subgradient method: under
`P.IsAssumption21`, every trajectory `IsALMSubgrad2Seq P epsP tau x z lam rho` terminates in
finitely many iterations at some `k ≥ 1` with `l1Norm (P.residual (x k) (z k)) ≤ epsP` and
`P.IsEpsSolution (x k) (z k) epsP`. -/
theorem almSubgrad2_finite_terminate {m n d : ℕ} (P : TwoBlockMILP m n d)
    (hA : P.IsAssumption21) {epsP tau : ℝ} {x : ℕ → Fin n → ℝ} {z : ℕ → Fin d → ℝ}
    {lam : ℕ → Fin m → ℝ} {rho : ℕ → ℝ}
    (hseq : IsALMSubgrad2Seq P epsP tau x z lam rho) :
    ∃ k ≥ 1, l1Norm (P.residual (x k) (z k)) ≤ epsP ∧ P.IsEpsSolution (x k) (z k) epsP := by
  classical
  have hterm : ∃ k : ℕ, 1 ≤ k ∧ l1Norm (P.residual (x k) (z k)) ≤ epsP := by
    by_contra hno
    push Not at hno
    have hgt : ∀ k ≥ 1, epsP < l1Norm (P.residual (x k) (z k)) := hno
    have hrho_lb : ∀ k ≥ 1, rho 1 + ((k - 1 : ℕ) : ℝ) * tau ≤ rho k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hupd := (hseq.update_step k hk (hgt k hk)).2
        have hres_pos : 0 < l1Norm (P.residual (x k) (z k)) := hseq.epsP_pos.trans (hgt k hk)
        have hstep : rho k + tau ≤ rho (k + 1) := by
          rw [hupd, div_mul_cancel₀ tau hres_pos.ne']
          exact le_max_right _ _
        have hcast : (((k + 1 - 1 : ℕ) : ℝ)) = ((k - 1 : ℕ) : ℝ) + 1 := by
          have : k + 1 - 1 = k - 1 + 1 := by omega
          rw [this, Nat.cast_add, Nat.cast_one]
        rw [hcast]
        linarith
    obtain ⟨⟨lamStar, rhoStar⟩, hwStar⟩ := P.nonempty_dualOptSet hA
    have hdual_val : P.alDualFun lamStar rhoStar = P.optVal :=
      ((P.mem_dualOptSet_iff_eq_optVal hA).mp hwStar).2
    let psi : ℕ → ℝ := fun k ↦ ∑ i, (lam k i - lamStar i) ^ 2
    have hpsi_step : ∀ k ≥ 1,
        psi (k + 1) ≤ psi k + tau ^ 2 + 2 * tau + 2 * tau * rhoStar - 2 * tau * rho k := by
      intro k hk
      let r := P.residual (x k) (z k)
      have hres_pos : 0 < l1Norm r := hseq.epsP_pos.trans (hgt k hk)
      let alpha := tau / l1Norm r
      have halpha_pos : 0 < alpha := div_pos hseq.tau_pos hres_pos
      have hlam' : ∀ i, lam (k + 1) i = lam k i + alpha * r i := fun i ↦ by
        simp [(hseq.update_step k hk (hgt k hk)).1, alpha, r]
      have hpsi_exp : psi (k + 1) =
          psi k + 2 * alpha * (r ⬝ᵥ (lam k - lamStar)) + alpha ^ 2 * ∑ i, (r i) ^ 2 := by
        dsimp only [psi]
        simp_rw [hlam', show ∀ i, (lam k i + alpha * r i - lamStar i) ^ 2 =
            (lam k i - lamStar i) ^ 2 + 2 * alpha * (r i * (lam k i - lamStar i)) +
              alpha ^ 2 * (r i) ^ 2 from fun i ↦ by ring]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, dotProduct, Pi.sub_apply]
      have hquad : alpha ^ 2 * ∑ i, (r i) ^ 2 ≤ tau ^ 2 :=
        (mul_le_mul_of_nonneg_left (sum_sq_le_l1Norm_sq r) (sq_nonneg alpha)).trans_eq
          (by dsimp only [alpha]; rw [div_pow]; field_simp [hres_pos.ne'])
      have haux := hseq.ausal_step k hk
      have hsubg := P.alDualFun_le_add_eps hA.compact_X hA.compact_Z haux.1 haux.2.1 haux.2.2
        lamStar rhoStar
      rw [hdual_val] at hsubg
      have hdual_le : P.alDualFun (lam k) (rho k) ≤ P.optVal :=
        P.alDualFun_le_optVal hA.feasible hA.compact_X hA.compact_Z (lam k) (rho k)
      have hdot_neg : r ⬝ᵥ (lamStar - lam k) = -(r ⬝ᵥ (lam k - lamStar)) := by
        rw [← dotProduct_neg, neg_sub]
      have hlin : r ⬝ᵥ (lam k - lamStar) ≤ epsP + l1Norm r * (rhoStar - rho k) := by
        rw [hdot_neg] at hsubg
        linarith
      have hscaled : 2 * alpha * (r ⬝ᵥ (lam k - lamStar)) ≤
          2 * alpha * epsP + 2 * alpha * l1Norm r * (rhoStar - rho k) := by
        have := mul_le_mul_of_nonneg_left hlin (mul_nonneg zero_le_two halpha_pos.le)
        linarith
      have halpha_eps : alpha * epsP ≤ tau := by
        rw [show alpha * epsP = tau * (epsP / l1Norm r) by dsimp only [alpha]; ring]
        exact (mul_le_mul_of_nonneg_left ((div_le_one hres_pos).mpr (hgt k hk).le)
          hseq.tau_pos.le).trans_eq (mul_one tau)
      have halpha_res : 2 * alpha * l1Norm r * (rhoStar - rho k) = 2 * tau * (rhoStar - rho k) := by
        rw [mul_assoc 2 alpha (l1Norm r), div_mul_cancel₀ tau hres_pos.ne']
      linarith
    let C : ℝ := tau ^ 2 + 2 * tau + 2 * tau * rhoStar
    let K : ℕ := Nat.ceil ((C + 1 - 2 * tau * rho 1) / (2 * tau ^ 2)) + 1
    have hK_bd : C + 1 ≤ 2 * tau * (rho 1 + ((K - 1 : ℕ) : ℝ) * tau) := by
      have htau2_pos : 0 < 2 * tau ^ 2 := by nlinarith [hseq.tau_pos]
      have hceil := (div_le_iff₀ htau2_pos).mp (Nat.le_ceil ((C + 1 - 2 * tau * rho 1) /
        (2 * tau ^ 2)))
      have hK1 : ((K - 1 : ℕ) : ℝ) =
          ((Nat.ceil ((C + 1 - 2 * tau * rho 1) / (2 * tau ^ 2)) : ℕ) : ℝ) := by simp [K]
      rw [hK1]
      linarith
    have hdecr : ∀ j : ℕ, psi (K + j) ≤ psi K - (j : ℝ) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hKj : 1 ≤ K + j := by omega
        have hcast : ((K - 1 : ℕ) : ℝ) ≤ ((K + j - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : K - 1 ≤ K + j - 1)
        have hrho_Kj : rho 1 + ((K - 1 : ℕ) : ℝ) * tau ≤ rho (K + j) := by
          linarith [hrho_lb (K + j) hKj, mul_le_mul_of_nonneg_right hcast hseq.tau_pos.le]
        have h2tau : 2 * tau * (rho 1 + ((K - 1 : ℕ) : ℝ) * tau) ≤ 2 * tau * rho (K + j) :=
          mul_le_mul_of_nonneg_left hrho_Kj (by linarith [hseq.tau_pos])
        have hstep := hpsi_step (K + j) hKj
        have hj1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by simp
        rw [← add_assoc, hj1]
        linarith
    let N : ℕ := Nat.floor (psi K) + 1
    have hN_gt : psi K < (N : ℝ) := by
      simpa [N, Nat.cast_add_one] using Nat.lt_floor_add_one (psi K)
    have hpsi_neg : psi (K + N) < 0 := by linarith [hdecr N]
    have hpsi_nn : 0 ≤ psi (K + N) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  let k : ℕ := Nat.find hterm
  have hk_spec : 1 ≤ k ∧ l1Norm (P.residual (x k) (z k)) ≤ epsP := Nat.find_spec hterm
  have hk_min : ∀ j < k, ¬ (1 ≤ j ∧ l1Norm (P.residual (x j) (z j)) ≤ epsP) :=
    fun j hj ↦ Nat.find_min hterm hj
  have hnorm_k : ‖lam k‖ ≤ rho k := by
    have hstep_norm : ∀ j, 1 ≤ j → j ≤ k → ‖lam j‖ ≤ rho j := by
      intro j hj hjk
      induction j, hj using Nat.le_induction with
      | base => exact hseq.lam1_le_rho1
      | succ j hj _ =>
        have hj_gt : epsP < l1Norm (P.residual (x j) (z j)) :=
          lt_of_not_ge fun hle ↦ hk_min j hjk ⟨hj, hle⟩
        rw [(hseq.update_step j hj hj_gt).2]
        exact le_max_left _ _
    exact hstep_norm k hk_spec.1 le_rfl
  have haux := hseq.ausal_step k hk_spec.1
  obtain ⟨h1, h2, h3⟩ := alDual_subopt_ineq_chain P hA hnorm_k haux.2.2
  exact ⟨k, hk_spec.1, hk_spec.2, haux.1, haux.2.1, h1.trans (h2.trans h3), hk_spec.2⟩

end ALMSubgrad2

end Papers.arxiv_2102_11980
