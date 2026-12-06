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
# Numerical Examples, Practical Ball-PATA, and Complexity Bound Illustrations

Formalization of the numerical illustrations, incremental averaging and unit-ball closed forms,
practical 0-indexed infinite unit-ball PATA implementation (`sec: numerical`), skew-symmetric
anti-diagonal matrix operators, a proof-bound illustration for `th:ftermination`, and a compiling
counterexample to the uncorrected complexity bound in `th:ftermination easy` from Lampariello,
Priori, and Sagratella, *On the solution of monotone nested variational inequalities*
(`arXiv:2105.13463`). (Literal 1-indexed finite-loop Algorithm 2 `al:algoexample` is formalized in
`Papers/arxiv_2105_13463/Algorithm2.lean`.)

## Main declarations

- `Papers.arxiv_2105_13463.incremental_weighted_average`: incremental recurrence for the
  weighted average iterate $z^{k+1}$.
- `Papers.arxiv_2105_13463.hilbertProjection_closedBall_unit` and
  `Papers.arxiv_2105_13463.closedBall_unit_linear_min`: closed-form metric projection and linear
  minimization over the closed unit ball $\mathbb{B}(0, 1)$.
- `Papers.arxiv_2105_13463.PracticalPataBallState`,
  `Papers.arxiv_2105_13463.practicalPataBallStep`,
  `Papers.arxiv_2105_13463.practicalPataBallRun`, and
  `Papers.arxiv_2105_13463.practicalPataBallRun_equiv_pataSeq`: 0-indexed infinite practical
  unit-ball realization of Algorithm `al:algo` and exact equivalence to `pataSeq` on
  $\mathbb{B}(0, 1)$.
- `Papers.arxiv_2105_13463.Y₂`, `Papers.arxiv_2105_13463.F₂`,
  `Papers.arxiv_2105_13463.G₂`, `Papers.arxiv_2105_13463.example2D_not_isMonotonePlusOn_G`,
  and `Papers.arxiv_2105_13463.example2D_y_norm_eq_one`: planar skew-symmetric nested VI
  example where $G$ is monotone but not monotone plus and $\Vert y^k \Vert_2 = 1$ for all $k$.
- `Papers.arxiv_2105_13463.antiDiagSkewMatrix`,
  `Papers.arxiv_2105_13463.antiDiagRankOneMatrix`,
  `Papers.arxiv_2105_13463.matrixEuclideanOp`, and
  `Papers.arxiv_2105_13463.isMonotoneOperatorOn_matrixEuclideanOp_antiDiagRankOneMatrix_zero`:
  high-dimensional anti-diagonal skew-symmetric matrix family and rank-one perturbations.
- `Papers.arxiv_2105_13463.counterexample_theorem2_paper_bound`: 1D proof-bound illustration
  for `th:ftermination` showing $i_k < I_{\max}$ for $k < \sigma_{\mathrm{paper}} = 2$.
- `Papers.arxiv_2105_13463.counterexample_theorem3_paper_bound`: compiling counterexample on
  `EuclideanSpace ℝ (Fin 1)` refuting the uncorrected iteration bound in `th:ftermination easy`.

## Source correspondence

- `sec: numerical` (lines 602–624): `Y₂`, `F₂`, `G₂`, `example2D_F_monotone_lip`,
  `example2D_G_monotone_lip`, `example2D_Y_props`, `example2D_not_isMonotonePlusOn_G`,
  `example2D_solSet_eq`, `example2D_isNestedVISol_iff`, `example2D_y_norm_eq_one`.
- `sec: numerical` (lines 636–656) & `al:algo`: `incremental_weighted_average`,
  `hilbertProjection_closedBall_unit`, `closedBall_unit_linear_min`, `PracticalPataBallState`,
  `practicalPataBallInit`, `practicalPataBallStep`, `practicalPataBallRun`,
  `practicalPataBallStep_equiv`, `practicalPataBallRun_equiv_pataSeq`.
- `sec: numerical` (lines 741–746): `antiDiagSkewMatrix`, `antiDiagRankOneMatrix`,
  `matrixEuclideanOp`, `antiDiagSkewMatrix_transpose`,
  `inner_matrixEuclideanOp_antiDiagSkewMatrix_self`,
  `isMonotoneOperatorOn_matrixEuclideanOp_antiDiagRankOneMatrix_zero`.
- `th:ftermination` and `th:ftermination easy`: `counterexample_theorem2_paper_bound` and
  `counterexample_theorem3_paper_bound` (see `README.md`).

## Formalization notes

Documents the proof-bound illustration `counterexample_theorem2_paper_bound` for
`th:ftermination` and the counterexample `counterexample_theorem3_paper_bound` refuting the
uncorrected bound in `th:ftermination easy`; see `README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_2105_13463

open scoped Matrix

public section

section PataAccessors

private lemma pataInit_y {E : Type*} (y₀ : E) : (pataInit y₀).y = y₀ := rfl
private lemma pataInit_z {E : Type*} (y₀ : E) : (pataInit y₀).z = y₀ := rfl
private lemma pataInit_outerIdx {E : Type*} (y₀ : E) : (pataInit y₀).outerIdx = 0 := rfl
private lemma pataInit_restartIdx {E : Type*} (y₀ : E) : (pataInit y₀).restartIdx = 0 := rfl
private lemma pataInit_yHist {E : Type*} (y₀ : E) : (pataInit y₀).yHist = fun _ ↦ y₀ := rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma pataNext_y (Y : Set E) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (F G : E → E) (barEps barTau gamma : ℕ → ℝ)
    (k : ℕ) (s : PataIterate E) :
    (pataNext Y hne hcomp hconv F G barEps barTau gamma k s).y =
      GameTheory.hilbertProjection Y hne hcomp hconv
        (s.y - gamma (k - s.restartIdx) • tikhonovOp F G (barTau s.outerIdx) s.y) := by
  classical
  change PataIterate.y (if IsApproxVISol Y (tikhonovOp F G (barTau s.outerIdx))
      (barEps s.outerIdx) _ then _ else _) = _
  split_ifs <;> rfl

private lemma pataNext_z (Y : Set E) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (F G : E → E) (barEps barTau gamma : ℕ → ℝ)
    (k : ℕ) (s : PataIterate E) :
    (pataNext Y hne hcomp hconv F G barEps barTau gamma k s).z =
      (∑ j ∈ Finset.Icc s.restartIdx (k + 1), gamma (j - s.restartIdx))⁻¹ •
        ∑ j ∈ Finset.Icc s.restartIdx (k + 1), gamma (j - s.restartIdx) •
          Function.update s.yHist (k + 1)
            (pataNext Y hne hcomp hconv F G barEps barTau gamma k s).y j := by
  classical
  rw [pataNext_y]
  change PataIterate.z (if IsApproxVISol Y (tikhonovOp F G (barTau s.outerIdx))
      (barEps s.outerIdx) _ then _ else _) = _
  split_ifs <;> rfl

private lemma pataNext_outerIdx_of_pos (Y : Set E) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (F G : E → E) (barEps barTau gamma : ℕ → ℝ)
    (k : ℕ) (s : PataIterate E)
    (h : IsApproxVISol Y (tikhonovOp F G (barTau s.outerIdx)) (barEps s.outerIdx)
      (pataNext Y hne hcomp hconv F G barEps barTau gamma k s).z) :
    (pataNext Y hne hcomp hconv F G barEps barTau gamma k s).outerIdx = s.outerIdx + 1 := by
  classical
  rw [pataNext_z, pataNext_y] at h
  change PataIterate.outerIdx (if IsApproxVISol Y (tikhonovOp F G (barTau s.outerIdx))
      (barEps s.outerIdx) _ then _ else _) = _
  split_ifs
  rfl

private lemma pataNext_outerIdx_of_neg (Y : Set E) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (F G : E → E) (barEps barTau gamma : ℕ → ℝ)
    (k : ℕ) (s : PataIterate E)
    (h : ¬ IsApproxVISol Y (tikhonovOp F G (barTau s.outerIdx)) (barEps s.outerIdx)
      (pataNext Y hne hcomp hconv F G barEps barTau gamma k s).z) :
    (pataNext Y hne hcomp hconv F G barEps barTau gamma k s).outerIdx = s.outerIdx := by
  classical
  rw [pataNext_z, pataNext_y] at h
  change PataIterate.outerIdx (if IsApproxVISol Y (tikhonovOp F G (barTau s.outerIdx))
      (barEps s.outerIdx) _ then _ else _) = _
  split_ifs
  rfl

private lemma pataNext_restartIdx_of_pos (Y : Set E) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (F G : E → E) (barEps barTau gamma : ℕ → ℝ)
    (k : ℕ) (s : PataIterate E)
    (h : IsApproxVISol Y (tikhonovOp F G (barTau s.outerIdx)) (barEps s.outerIdx)
      (pataNext Y hne hcomp hconv F G barEps barTau gamma k s).z) :
    (pataNext Y hne hcomp hconv F G barEps barTau gamma k s).restartIdx = k + 1 := by
  classical
  rw [pataNext_z, pataNext_y] at h
  change PataIterate.restartIdx (if IsApproxVISol Y (tikhonovOp F G (barTau s.outerIdx))
      (barEps s.outerIdx) _ then _ else _) = _
  split_ifs
  rfl

private lemma pataNext_restartIdx_of_neg (Y : Set E) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (F G : E → E) (barEps barTau gamma : ℕ → ℝ)
    (k : ℕ) (s : PataIterate E)
    (h : ¬ IsApproxVISol Y (tikhonovOp F G (barTau s.outerIdx)) (barEps s.outerIdx)
      (pataNext Y hne hcomp hconv F G barEps barTau gamma k s).z) :
    (pataNext Y hne hcomp hconv F G barEps barTau gamma k s).restartIdx = s.restartIdx := by
  classical
  rw [pataNext_z, pataNext_y] at h
  change PataIterate.restartIdx (if IsApproxVISol Y (tikhonovOp F G (barTau s.outerIdx))
      (barEps s.outerIdx) _ then _ else _) = _
  split_ifs
  rfl

private lemma pataNext_yHist (Y : Set E) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (F G : E → E) (barEps barTau gamma : ℕ → ℝ)
    (k : ℕ) (s : PataIterate E) :
    (pataNext Y hne hcomp hconv F G barEps barTau gamma k s).yHist =
      Function.update s.yHist (k + 1)
        (pataNext Y hne hcomp hconv F G barEps barTau gamma k s).y := by
  classical
  rw [pataNext_y]
  change PataIterate.yHist (if IsApproxVISol Y (tikhonovOp F G (barTau s.outerIdx))
      (barEps s.outerIdx) _ then _ else _) = _
  split_ifs <;> rfl

end PataAccessors

section PracticalBallPata

/-- Incremental weighted-average update: given the previous partial sum
$S = \sum_{j=l}^k \gamma^{j-l} > 0$ and average
$z = S^{-1} \sum_{j=l}^k \gamma^{j-l} y^j$, one step produces
$(S + \gamma^{k+1-l})^{-1} (S z + \gamma^{k+1-l} y^{k+1})$. -/
theorem incremental_weighted_average {E : Type*} [AddCommGroup E] [Module ℝ E]
    {γ : ℕ → ℝ} {y : ℕ → E} {l k : ℕ} (hlk : l ≤ k) {S : ℝ} {z : E}
    (hS_eq : S = ∑ j ∈ Finset.Icc l k, γ (j - l)) (hS_pos : 0 < S)
    (hγ_pos : 0 < γ (k + 1 - l))
    (hz : z = S⁻¹ • ∑ j ∈ Finset.Icc l k, γ (j - l) • y j) :
    (S + γ (k + 1 - l))⁻¹ • (S • z + γ (k + 1 - l) • y (k + 1)) =
      (∑ j ∈ Finset.Icc l (k + 1), γ (j - l))⁻¹ •
        ∑ j ∈ Finset.Icc l (k + 1), γ (j - l) • y j := by
  have hdenom_pos : 0 < S + γ (k + 1 - l) := add_pos hS_pos hγ_pos
  have hsum_scalar : ∑ j ∈ Finset.Icc l (k + 1), γ (j - l) = S + γ (k + 1 - l) := by
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hlk), ← hS_eq]
  have hsum_vec : ∑ j ∈ Finset.Icc l (k + 1), γ (j - l) • y j =
      (∑ j ∈ Finset.Icc l k, γ (j - l) • y j) + γ (k + 1 - l) • y (k + 1) :=
    Finset.sum_Icc_succ_top (Nat.le_succ_of_le hlk) _
  have hSz : S • z = ∑ j ∈ Finset.Icc l k, γ (j - l) • y j := by
    rw [hz, smul_smul, mul_inv_cancel₀ hS_pos.ne', one_smul]
  have _ := hdenom_pos
  rw [hsum_scalar, hsum_vec, hSz]

/-- Closed-form Hilbert metric projection onto the closed unit ball $\mathbb{B}(0, 1)$ in a real
inner product space: $P_{\mathbb{B}(0, 1)}(w) = \Vert w \Vert^{-1} w$ when $\Vert w \Vert \ge 1$
and $w$ otherwise. -/
theorem hilbertProjection_closedBall_unit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (hne : (Metric.closedBall (0 : E) 1).Nonempty)
    (hcomp : IsComplete (Metric.closedBall (0 : E) 1))
    (hconv : Convex ℝ (Metric.closedBall (0 : E) 1)) (w : E) :
    GameTheory.hilbertProjection (Metric.closedBall (0 : E) 1) hne hcomp hconv w =
      if 1 ≤ ‖w‖ then ‖w‖⁻¹ • w else w := by
  split_ifs with hw
  · have hw_pos : 0 < ‖w‖ := zero_lt_one.trans_le hw
    symm
    rw [GameTheory.eq_hilbertProjection_iff hne hcomp hconv]
    refine ⟨?_, fun y hy ↦ ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    · have hy_norm : ‖y‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hy
      set u : E := ‖w‖⁻¹ • w
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
      have hw_sub : w - u = (‖w‖ - 1) • u := by
        dsimp only [u]
        rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
      have hinner_uy : inner ℝ u y ≤ 1 := by
        calc inner ℝ u y ≤ ‖u‖ * ‖y‖ := real_inner_le_norm u y
          _ = 1 * ‖y‖ := by rw [hu_norm]
          _ ≤ 1 * 1 := by gcongr
          _ = 1 := mul_one 1
      have hinner_uu : inner ℝ u u = 1 := by
        rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
      rw [hw_sub, real_inner_smul_left, inner_sub_right, hinner_uu]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw) (sub_nonpos.mpr hinner_uy)
  · push Not at hw
    have hw_mem : w ∈ Metric.closedBall (0 : E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hw.le
    exact GameTheory.hilbertProjection_eq_self hne hcomp hconv hw_mem

/-- Closed-form minimizer of $y \mapsto \langle d, y - z \rangle$ over $y \in \mathbb{B}(0, 1)$
for a nonzero vector $d \ne 0$: $u = -\Vert d \Vert^{-1} d$. -/
theorem closedBall_unit_linear_min {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : E} (hd : d ≠ 0) (z : E) :
    let u := -(‖d‖⁻¹ • d)
    u ∈ Metric.closedBall (0 : E) 1 ∧
      ∀ y ∈ Metric.closedBall (0 : E) 1, inner ℝ d (u - z) ≤ inner ℝ d (y - z) := by
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_neg, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
  · have hy_norm : ‖y‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hinner_u : inner ℝ d (-(‖d‖⁻¹ • d)) = -‖d‖ := by
      rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hd_pos.ne']
    have hinner_y : -‖d‖ ≤ inner ℝ d y := by
      have habs : |inner ℝ d y| ≤ ‖d‖ := by
        calc |inner ℝ d y| ≤ ‖d‖ * ‖y‖ := abs_real_inner_le_norm d y
          _ ≤ ‖d‖ * 1 := by gcongr
          _ = ‖d‖ := mul_one _
      exact (abs_le.mp habs).1
    rw [inner_sub_right, inner_sub_right, hinner_u]
    linarith

/-- Closed-form characterization of approximate primal VI optimality on the closed unit ball
$\mathbb{B}(0, 1)$ via the explicit boundary minimizer $-\Vert \Psi(z) \Vert^{-1} \Psi(z)$. -/
theorem closedBall_unit_isApproxVISol_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ψ : E → E} {ε : ℝ} {z : E}
    (hz : z ∈ Metric.closedBall (0 : E) 1) :
    IsApproxVISol (Metric.closedBall (0 : E) 1) Ψ ε z ↔
      -ε ≤ inner ℝ (Ψ z) (-(‖Ψ z‖⁻¹ • Ψ z) - z) := by
  rw [isApproxVISol_iff]
  by_cases hd : Ψ z = 0
  · simp only [hz, hd, inner_zero_left, true_and]
    exact ⟨fun h ↦ by simpa using h 0 (Metric.mem_closedBall_self zero_le_one),
      fun h _ _ ↦ h⟩
  · obtain ⟨hu_mem, hu_min⟩ := closedBall_unit_linear_min hd z
    exact ⟨fun ⟨_, hall⟩ ↦ hall _ hu_mem,
      fun hmin ↦ ⟨hz, fun y hy ↦ hmin.trans (hu_min y hy)⟩⟩

/-- State record of the 0-indexed infinite incremental unit-ball realization of Algorithm 1
(`al:algo`, using the formulas in `sec: numerical`), storing the current point $y^k$, current
weighted average $z^k$, active-cycle running average `cycleAvg`, outer counter $i_k$, restart index
$l_k$, and accumulated stepsize sum
$\gamma^{\mathrm{sum}, l_k, k} = \sum_{j=l_k}^k \gamma^{j-l_k}$. -/
@[ext]
structure PracticalPataBallState (E : Type*) where
  /-- Current projected iterate $y^k \in \mathbb{B}(0, 1)$. -/
  y : E
  /-- Current weighted-average iterate $z^k \in \mathbb{B}(0, 1)$. -/
  z : E
  /-- Running weighted average of the active inner cycle $[l_k, k]$. -/
  cycleAvg : E
  /-- Current outer iteration counter $i_k$. -/
  outerIdx : ℕ
  /-- Index $l_k$ of the start of the current inner subproblem cycle. -/
  restartIdx : ℕ
  /-- Running sum $\sum_{j=l_k}^k \gamma^{j-l_k}$ of stepsizes in the current cycle. -/
  gammaSum : ℝ

/-- Initial state $k = 0$ of the incremental unit-ball PATA realization starting at
$z^0 = y^0 \in \mathbb{B}(0, 1)$ with $i_0 = l_0 = 0$ and
$\gamma^{\mathrm{sum}, 0, 0} = \gamma^0$. -/
@[expose] def practicalPataBallInit {E : Type*} (gamma : ℕ → ℝ) (y₀ : E) :
    PracticalPataBallState E where
  y := y₀
  z := y₀
  cycleAvg := y₀
  outerIdx := 0
  restartIdx := 0
  gammaSum := gamma 0

/-- Definitional unfolding of `practicalPataBallInit`. -/
lemma practicalPataBallInit_def {E : Type*} (gamma : ℕ → ℝ) (y₀ : E) :
    practicalPataBallInit gamma y₀ =
      { y := y₀, z := y₀, cycleAvg := y₀, outerIdx := 0, restartIdx := 0,
        gammaSum := gamma 0 } :=
  rfl

/-- One iteration $k \mapsto k + 1$ of the incremental unit-ball PATA realization (`sec: numerical`
and `al:algo`), using explicit unit-ball normalization for projection, incremental weighted
averaging for $z^{k+1}$, and the closed-form unit-ball linear minimizer for the outer test. -/
@[expose] noncomputable def practicalPataBallStep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (F G : E → E) (barEps barTau gamma : ℕ → ℝ) (k : ℕ)
    (s : PracticalPataBallState E) : PracticalPataBallState E := by
  classical
  let εk := barEps s.outerIdx
  let τk := barTau s.outerIdx
  let v := s.y - gamma (k - s.restartIdx) • tikhonovOp F G τk s.y
  let yNext := if 1 ≤ ‖v‖ then ‖v‖⁻¹ • v else v
  let nextStep := gamma (k + 1 - s.restartIdx)
  let denom := s.gammaSum + nextStep
  let zNext := denom⁻¹ • (s.gammaSum • s.cycleAvg + nextStep • yNext)
  let d := tikhonovOp F G τk zNext
  let u := -(‖d‖⁻¹ • d)
  exact if -εk ≤ inner ℝ d (u - zNext) then
    { y := yNext
      z := zNext
      cycleAvg := yNext
      outerIdx := s.outerIdx + 1
      restartIdx := k + 1
      gammaSum := gamma 0 }
  else
    { y := yNext
      z := zNext
      cycleAvg := zNext
      outerIdx := s.outerIdx
      restartIdx := s.restartIdx
      gammaSum := denom }

/-- Full trajectory
$k \mapsto (y^k, z^k, \mathrm{cycleAvg}^k, i_k, l_k, \gamma^{\mathrm{sum}, l_k, k})$
of the incremental unit-ball PATA realization (`sec: numerical` and `al:algo`). -/
@[expose] noncomputable def practicalPataBallRun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (F G : E → E) (barEps barTau gamma : ℕ → ℝ) (y₀ : E) : ℕ → PracticalPataBallState E
  | 0 => practicalPataBallInit gamma y₀
  | k + 1 => practicalPataBallStep F G barEps barTau gamma k
      (practicalPataBallRun F G barEps barTau gamma y₀ k)

/-- At $k = 0$, `practicalPataBallRun` equals `practicalPataBallInit`. -/
@[simp]
lemma practicalPataBallRun_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F G : E → E) (barEps barTau gamma : ℕ → ℝ) (y₀ : E) :
    practicalPataBallRun F G barEps barTau gamma y₀ 0 = practicalPataBallInit gamma y₀ :=
  rfl

/-- Step recurrence for `practicalPataBallRun`. -/
lemma practicalPataBallRun_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F G : E → E) (barEps barTau gamma : ℕ → ℝ) (y₀ : E) (k : ℕ) :
    practicalPataBallRun F G barEps barTau gamma y₀ (k + 1) =
      practicalPataBallStep F G barEps barTau gamma k
        (practicalPataBallRun F G barEps barTau gamma y₀ k) :=
  rfl

private lemma practicalPataBallStep_y {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (F G : E → E) (barEps barTau gamma : ℕ → ℝ) (k : ℕ)
    (s : PracticalPataBallState E) :
    (practicalPataBallStep F G barEps barTau gamma k s).y =
      let v := s.y - gamma (k - s.restartIdx) • tikhonovOp F G (barTau s.outerIdx) s.y;
      if 1 ≤ ‖v‖ then ‖v‖⁻¹ • v else v := by
  classical
  dsimp only [practicalPataBallStep]
  split_ifs <;> rfl

private lemma practicalPataBallStep_z {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (F G : E → E) (barEps barTau gamma : ℕ → ℝ) (k : ℕ)
    (s : PracticalPataBallState E) :
    (practicalPataBallStep F G barEps barTau gamma k s).z =
      (s.gammaSum + gamma (k + 1 - s.restartIdx))⁻¹ •
        (s.gammaSum • s.cycleAvg + gamma (k + 1 - s.restartIdx) •
          (practicalPataBallStep F G barEps barTau gamma k s).y) := by
  classical
  rw [practicalPataBallStep_y]
  dsimp only [practicalPataBallStep]
  split_ifs <;> rfl

private lemma practicalPataBallStep_of_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (F G : E → E) (barEps barTau gamma : ℕ → ℝ) (k : ℕ)
    (s : PracticalPataBallState E)
    (h : let s1 := practicalPataBallStep F G barEps barTau gamma k s
         let d := tikhonovOp F G (barTau s.outerIdx) s1.z;
         -barEps s.outerIdx ≤ inner ℝ d (-(‖d‖⁻¹ • d) - s1.z)) :
    let s1 := practicalPataBallStep F G barEps barTau gamma k s
    s1 = { y := s1.y, z := s1.z, cycleAvg := s1.y,
           outerIdx := s.outerIdx + 1, restartIdx := k + 1,
           gammaSum := gamma 0 : PracticalPataBallState E } := by
  classical
  dsimp only at h ⊢
  rw [practicalPataBallStep_z, practicalPataBallStep_y] at h
  dsimp only [practicalPataBallStep] at h ⊢
  split_ifs at h ⊢ <;> rfl

private lemma practicalPataBallStep_of_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (F G : E → E) (barEps barTau gamma : ℕ → ℝ) (k : ℕ)
    (s : PracticalPataBallState E)
    (h : let s1 := practicalPataBallStep F G barEps barTau gamma k s
         let d := tikhonovOp F G (barTau s.outerIdx) s1.z;
         ¬ (-barEps s.outerIdx ≤ inner ℝ d (-(‖d‖⁻¹ • d) - s1.z))) :
    let s1 := practicalPataBallStep F G barEps barTau gamma k s
    s1 = { y := s1.y, z := s1.z, cycleAvg := s1.z,
           outerIdx := s.outerIdx, restartIdx := s.restartIdx,
           gammaSum := s.gammaSum + gamma (k + 1 - s.restartIdx) : PracticalPataBallState E } := by
  classical
  dsimp only at h ⊢
  rw [practicalPataBallStep_z, practicalPataBallStep_y] at h
  dsimp only [practicalPataBallStep] at h ⊢
  split_ifs at h ⊢ <;> rfl

/-- Single-step equivalence between `practicalPataBallStep` and `pataNext` on the closed unit ball
$Y = \mathbb{B}(0, 1)$. -/
theorem practicalPataBallStep_equiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hne : (Metric.closedBall (0 : E) 1).Nonempty)
    (hcomp : IsComplete (Metric.closedBall (0 : E) 1))
    (hconv : Convex ℝ (Metric.closedBall (0 : E) 1))
    (F G : E → E) (barEps barTau gamma : ℕ → ℝ) (hgamma : ∀ m, 0 < gamma m)
    (k : ℕ) (s : PracticalPataBallState E) (q : PataIterate E)
    (hy : s.y = q.y) (hz : s.z = q.z) (houter : s.outerIdx = q.outerIdx)
    (hrestart : s.restartIdx = q.restartIdx)
    (hlk : q.restartIdx ≤ k)
    (hsum : s.gammaSum = ∑ j ∈ Finset.Icc q.restartIdx k, gamma (j - q.restartIdx))
    (havg_mem : s.cycleAvg ∈ Metric.closedBall (0 : E) 1)
    (havg_eq : s.cycleAvg = (∑ j ∈ Finset.Icc q.restartIdx k, gamma (j - q.restartIdx))⁻¹ •
      ∑ j ∈ Finset.Icc q.restartIdx k, gamma (j - q.restartIdx) • q.yHist j) :
    let s1 := practicalPataBallStep F G barEps barTau gamma k s
    let q1 := pataNext (Metric.closedBall (0 : E) 1) hne hcomp hconv F G barEps barTau gamma k q
    s1.y = q1.y ∧ s1.z = q1.z ∧ s1.outerIdx = q1.outerIdx ∧ s1.restartIdx = q1.restartIdx ∧
      s1.gammaSum = ∑ j ∈ Finset.Icc q1.restartIdx (k + 1), gamma (j - q1.restartIdx) ∧
      s1.cycleAvg ∈ Metric.closedBall (0 : E) 1 ∧
      s1.cycleAvg = (∑ j ∈ Finset.Icc q1.restartIdx (k + 1), gamma (j - q1.restartIdx))⁻¹ •
        ∑ j ∈ Finset.Icc q1.restartIdx (k + 1), gamma (j - q1.restartIdx) • q1.yHist j := by
  classical
  dsimp only
  have hy_eq : (practicalPataBallStep F G barEps barTau gamma k s).y =
      (pataNext (Metric.closedBall (0 : E) 1) hne hcomp hconv F G barEps barTau gamma k q).y := by
    rw [pataNext_y, hilbertProjection_closedBall_unit hne hcomp hconv, ← hy, ← houter, ← hrestart]
    dsimp only [practicalPataBallStep]
    split_ifs <;> rfl
  have hy1_mem : (pataNext (Metric.closedBall (0 : E) 1) hne hcomp hconv F G
      barEps barTau gamma k q).y ∈ Metric.closedBall (0 : E) 1 := by
    rw [pataNext_y]
    exact GameTheory.hilbertProjection_mem _ hne hcomp hconv _
  have hS_pos : 0 < s.gammaSum := by
    rw [hsum]
    exact Finset.sum_pos (fun j _ ↦ hgamma _) (Finset.nonempty_Icc.mpr hlk)
  have hlhs_z : (practicalPataBallStep F G barEps barTau gamma k s).z =
      (s.gammaSum + gamma (k + 1 - q.restartIdx))⁻¹ •
        (s.gammaSum • s.cycleAvg + gamma (k + 1 - q.restartIdx) •
          (pataNext (Metric.closedBall (0 : E) 1) hne hcomp hconv F G
            barEps barTau gamma k q).y) := by
    rw [← hy_eq, ← hrestart]
    dsimp only [practicalPataBallStep]
    split_ifs <;> rfl
  have havg_upd : s.cycleAvg = s.gammaSum⁻¹ •
      ∑ j ∈ Finset.Icc q.restartIdx k, gamma (j - q.restartIdx) •
        Function.update q.yHist (k + 1)
          (pataNext (Metric.closedBall (0 : E) 1) hne hcomp hconv F G
            barEps barTau gamma k q).y j := by
    rw [havg_eq, ← hsum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_le hj.2))]
  have hz_eq : (practicalPataBallStep F G barEps barTau gamma k s).z =
      (pataNext (Metric.closedBall (0 : E) 1) hne hcomp hconv F G barEps barTau gamma k q).z := by
    rw [pataNext_z, hlhs_z]
    simpa only [Function.update_self] using
      incremental_weighted_average hlk hsum hS_pos (hgamma _) havg_upd
  have hz_mem : (pataNext (Metric.closedBall (0 : E) 1) hne hcomp hconv F G
      barEps barTau gamma k q).z ∈ Metric.closedBall (0 : E) 1 := by
    rw [← hz_eq, hlhs_z]
    set a := s.gammaSum
    set b := gamma (k + 1 - q.restartIdx)
    have hb_pos : 0 < b := hgamma _
    have hab_pos : 0 < a + b := add_pos hS_pos hb_pos
    have hcomb : (a + b)⁻¹ • (a • s.cycleAvg + b •
        (pataNext (Metric.closedBall (0 : E) 1) hne hcomp hconv F G
          barEps barTau gamma k q).y) =
        ((a + b)⁻¹ * a) • s.cycleAvg + ((a + b)⁻¹ * b) •
          (pataNext (Metric.closedBall (0 : E) 1) hne hcomp hconv F G
            barEps barTau gamma k q).y := by
      rw [smul_add, smul_smul, smul_smul]
    rw [hcomb]
    refine hconv havg_mem hy1_mem
      (mul_nonneg (inv_nonneg.mpr hab_pos.le) hS_pos.le)
      (mul_nonneg (inv_nonneg.mpr hab_pos.le) hb_pos.le) ?_
    have hsum1 : (a + b)⁻¹ * a + (a + b)⁻¹ * b = (a + b)⁻¹ * (a + b) := by ring
    rw [hsum1, inv_mul_cancel₀ hab_pos.ne']
  have htrig_iff :
      (let d := tikhonovOp F G (barTau s.outerIdx)
          (practicalPataBallStep F G barEps barTau gamma k s).z;
        -barEps s.outerIdx ≤ inner ℝ d (-(‖d‖⁻¹ • d) -
          (practicalPataBallStep F G barEps barTau gamma k s).z)) ↔
        IsApproxVISol (Metric.closedBall (0 : E) 1) (tikhonovOp F G (barTau q.outerIdx))
          (barEps q.outerIdx)
          (pataNext (Metric.closedBall (0 : E) 1) hne hcomp hconv F G
            barEps barTau gamma k q).z := by
    dsimp only
    rw [hz_eq, houter]
    exact (closedBall_unit_isApproxVISol_iff hz_mem).symm
  have _ := hz
  by_cases h_lhs :
      (let d := tikhonovOp F G (barTau s.outerIdx)
          (practicalPataBallStep F G barEps barTau gamma k s).z;
        -barEps s.outerIdx ≤ inner ℝ d (-(‖d‖⁻¹ • d) -
          (practicalPataBallStep F G barEps barTau gamma k s).z))
  · have htrig : IsApproxVISol (Metric.closedBall (0 : E) 1)
        (tikhonovOp F G (barTau q.outerIdx)) (barEps q.outerIdx)
        (pataNext (Metric.closedBall (0 : E) 1) hne hcomp hconv F G barEps barTau gamma k q).z :=
      htrig_iff.mp h_lhs
    have hs1_pos := practicalPataBallStep_of_pos F G barEps barTau gamma k s h_lhs
    have houter1 := pataNext_outerIdx_of_pos _ hne hcomp hconv F G barEps barTau gamma k q htrig
    have hrest1 := pataNext_restartIdx_of_pos _ hne hcomp hconv F G barEps barTau gamma k q htrig
    refine ⟨hy_eq, hz_eq, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs1_pos, houter1, houter]
    · rw [hs1_pos, hrest1]
    · rw [hs1_pos, hrest1]
      simp
    · rw [hs1_pos]
      dsimp only
      rw [hy_eq]
      exact hy1_mem
    · rw [hs1_pos, hrest1, pataNext_yHist]
      dsimp only
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, Function.update_self]
      rw [smul_smul, inv_mul_cancel₀ (hgamma 0).ne', one_smul]
      exact hy_eq
  · have hntrig : ¬ IsApproxVISol (Metric.closedBall (0 : E) 1)
        (tikhonovOp F G (barTau q.outerIdx)) (barEps q.outerIdx)
        (pataNext (Metric.closedBall (0 : E) 1) hne hcomp hconv F G barEps barTau gamma k q).z :=
      fun h ↦ h_lhs (htrig_iff.mpr h)
    have hs1_neg := practicalPataBallStep_of_neg F G barEps barTau gamma k s h_lhs
    have houter1 := pataNext_outerIdx_of_neg _ hne hcomp hconv F G barEps barTau gamma k q hntrig
    have hrest1 := pataNext_restartIdx_of_neg _ hne hcomp hconv F G barEps barTau gamma k q hntrig
    refine ⟨hy_eq, hz_eq, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs1_neg, houter1, houter]
    · rw [hs1_neg, hrest1, hrestart]
    · rw [hs1_neg, hrest1]
      dsimp only
      rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hlk), ← hsum, hrestart]
    · rw [hs1_neg]
      dsimp only
      rw [hz_eq]
      exact hz_mem
    · rw [hs1_neg, hrest1, pataNext_yHist]
      dsimp only
      exact hz_eq.trans (pataNext_z _ hne hcomp hconv F G barEps barTau gamma k q)

/-- Full trajectory equivalence between `practicalPataBallRun` and `pataSeq` on the closed unit
ball $\mathbb{B}(0, 1)$: for every $k \in \mathbb{N}$, $y^k$, $z^k$, $i_k$, and $l_k$ coincide. -/
theorem practicalPataBallRun_equiv_pataSeq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (hne : (Metric.closedBall (0 : E) 1).Nonempty)
    (hcomp : IsComplete (Metric.closedBall (0 : E) 1))
    (hconv : Convex ℝ (Metric.closedBall (0 : E) 1))
    (F G : E → E) (barEps barTau gamma : ℕ → ℝ) (hgamma : ∀ m, 0 < gamma m)
    {y₀ : E} (hy₀ : y₀ ∈ Metric.closedBall (0 : E) 1) (k : ℕ) :
    let s := practicalPataBallRun F G barEps barTau gamma y₀ k
    let q := pataSeq (Metric.closedBall (0 : E) 1) hne hcomp hconv F G barEps barTau gamma y₀ k
    s.y = q.y ∧ s.z = q.z ∧ s.outerIdx = q.outerIdx ∧ s.restartIdx = q.restartIdx := by
  suffices hinv : ∀ k,
      let s := practicalPataBallRun F G barEps barTau gamma y₀ k
      let q := pataSeq (Metric.closedBall (0 : E) 1) hne hcomp hconv F G barEps barTau gamma y₀ k
      s.y = q.y ∧ s.z = q.z ∧ s.outerIdx = q.outerIdx ∧ s.restartIdx = q.restartIdx ∧
        s.gammaSum = ∑ j ∈ Finset.Icc q.restartIdx k, gamma (j - q.restartIdx) ∧
        s.cycleAvg ∈ Metric.closedBall (0 : E) 1 ∧
        s.cycleAvg = (∑ j ∈ Finset.Icc q.restartIdx k, gamma (j - q.restartIdx))⁻¹ •
          ∑ j ∈ Finset.Icc q.restartIdx k, gamma (j - q.restartIdx) • q.yHist j by
    obtain ⟨h1, h2, h3, h4, _⟩ := hinv k
    exact ⟨h1, h2, h3, h4⟩
  intro m
  induction m with
  | zero =>
    rw [practicalPataBallRun_zero, pataSeq_zero]
    refine ⟨rfl, rfl, rfl, rfl, ?_, hy₀, ?_⟩
    · simp [practicalPataBallInit_def, pataInit_restartIdx]
    · simp only [practicalPataBallInit_def, pataInit_restartIdx, pataInit_yHist, Finset.Icc_self,
        Finset.sum_singleton, Nat.sub_self]
      rw [smul_smul, inv_mul_cancel₀ (hgamma 0).ne', one_smul]
  | succ m ih =>
    obtain ⟨hy, hz, houter, hrestart, hsum, havg_mem, havg_eq⟩ := ih
    have hlk : (pataSeq (Metric.closedBall (0 : E) 1) hne hcomp hconv F G
        barEps barTau gamma y₀ m).restartIdx ≤ m :=
      (pataSeq_invariants (Metric.closedBall (0 : E) 1) hne hcomp hconv F G
        barEps barTau gamma y₀ m).1
    rw [practicalPataBallRun_succ, pataSeq_succ]
    exact practicalPataBallStep_equiv hne hcomp hconv F G barEps barTau gamma hgamma m _ _
      hy hz houter hrestart hlk hsum havg_mem havg_eq

end PracticalBallPata

section TwoDimExample

/-- Closed unit ball $Y_2 = \mathbb{B}(0, 1) \subseteq \mathbb{R}^2$ for the planar nested VI
example (`sec: numerical`). -/
@[expose] noncomputable def Y₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1

private lemma Y₂_def : Y₂ = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  rfl

/-- Lower-level operator $F_2(y) = (y_1, -y_0)$ on $\mathbb{R}^2$ (`sec: numerical`). -/
@[expose] def F₂ (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![y 1, -y 0]

/-- Coordinate evaluation of `F₂` at index `0`. -/
@[simp, grind =]
lemma F₂_apply_zero (y : EuclideanSpace ℝ (Fin 2)) : F₂ y 0 = y 1 :=
  rfl

/-- Coordinate evaluation of `F₂` at index `1`. -/
@[simp, grind =]
lemma F₂_apply_one (y : EuclideanSpace ℝ (Fin 2)) : F₂ y 1 = -y 0 :=
  rfl

private lemma F₂_eq_neg_planarSkew (y : EuclideanSpace ℝ (Fin 2)) :
    F₂ y = -GameTheory.planarSkew y := by
  ext i
  fin_cases i <;> simp

/-- Upper-level operator $G_2(y) = (-y_1 / 2, y_0 / 2) = -\frac{1}{2} F_2(y)$ on $\mathbb{R}^2$
(`sec: numerical`). -/
@[expose] noncomputable def G₂ (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(1 / 2 : ℝ) * y 1, (1 / 2 : ℝ) * y 0]

/-- Coordinate evaluation of `G₂` at index `0`. -/
@[simp, grind =]
lemma G₂_apply_zero (y : EuclideanSpace ℝ (Fin 2)) : G₂ y 0 = -(1 / 2 : ℝ) * y 1 :=
  rfl

/-- Coordinate evaluation of `G₂` at index `1`. -/
@[simp, grind =]
lemma G₂_apply_one (y : EuclideanSpace ℝ (Fin 2)) : G₂ y 1 = (1 / 2 : ℝ) * y 0 :=
  rfl

private lemma G₂_eq_smul_planarSkew (y : EuclideanSpace ℝ (Fin 2)) :
    G₂ y = ((1 : ℝ) / 2) • GameTheory.planarSkew y := by
  ext i
  fin_cases i <;> simp

private lemma inner_planarSkew_self_zero (x : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (GameTheory.planarSkew x) x = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Fin.isValue, GameTheory.planarSkew_apply_zero, GameTheory.planarSkew_apply_one]
  ring

private lemma planarSkew_sub_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    GameTheory.planarSkew x - GameTheory.planarSkew y = GameTheory.planarSkew (x - y) := by
  ext i
  fin_cases i
  · change GameTheory.planarSkew x 0 - GameTheory.planarSkew y 0 = GameTheory.planarSkew (x - y) 0
    simp only [GameTheory.planarSkew_apply_zero, PiLp.sub_apply]
    ring
  · change GameTheory.planarSkew x 1 - GameTheory.planarSkew y 1 = GameTheory.planarSkew (x - y) 1
    simp only [GameTheory.planarSkew_apply_one, PiLp.sub_apply]

/-- The lower-level operator $F_2$ is monotone and $1$-Lipschitz on $Y_2$. -/
theorem example2D_F_monotone_lip :
    GameTheory.IsMonotoneOperatorOn Y₂ F₂ ∧ LipschitzOnWith 1 F₂ Y₂ := by
  refine ⟨fun x _ y _ ↦ ?_, ?_⟩
  · have hsub : F₂ x - F₂ y = -GameTheory.planarSkew (x - y) := by
      simp only [F₂_eq_neg_planarSkew, neg_sub_neg, ← planarSkew_sub_eq]
      abel
    rw [hsub, inner_neg_left, inner_planarSkew_self_zero, neg_zero]
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hF := (GameTheory.lipschitzOnWith_one_planarSkew Y₂).dist_le_mul x hx y hy
    simpa only [dist_eq_norm, F₂_eq_neg_planarSkew, neg_sub_neg, norm_neg, norm_sub_rev] using hF

/-- The upper-level operator $G_2$ is monotone and $(1/2)$-Lipschitz on $Y_2$. -/
theorem example2D_G_monotone_lip :
    GameTheory.IsMonotoneOperatorOn Y₂ G₂ ∧ LipschitzOnWith (1 / 2) G₂ Y₂ := by
  refine ⟨fun x _ y _ ↦ ?_, ?_⟩
  · have hsub : G₂ x - G₂ y = ((1 : ℝ) / 2) • GameTheory.planarSkew (x - y) := by
      simp only [G₂_eq_smul_planarSkew, ← smul_sub, planarSkew_sub_eq]
    rw [hsub, real_inner_smul_left, inner_planarSkew_self_zero, mul_zero]
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hsub : G₂ x - G₂ y = ((1 : ℝ) / 2) •
        (GameTheory.planarSkew x - GameTheory.planarSkew y) := by
      simp only [G₂_eq_smul_planarSkew, ← smul_sub]
    have hF := (GameTheory.lipschitzOnWith_one_planarSkew Y₂).dist_le_mul x hx y hy
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hF
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hcoe : (((1 / 2 : NNReal) : ℝ)) = 1 / 2 := by norm_num
    rw [hcoe]
    exact mul_le_mul_of_nonneg_left hF (by norm_num)

/-- The feasible set $Y_2 = \mathbb{B}(0, 1) \subseteq \mathbb{R}^2$ is nonempty, convex, and
compact. -/
theorem example2D_Y_props : Y₂.Nonempty ∧ Convex ℝ Y₂ ∧ IsCompact Y₂ :=
  ⟨Metric.nonempty_closedBall.mpr zero_le_one, convex_closedBall 0 1, isCompact_closedBall 0 1⟩

/-- The upper-level operator $G_2$ is not monotone plus on $Y_2$, witnessed by $x = (1, 0)$ and
$y = (0, 0)$. -/
theorem example2D_not_isMonotonePlusOn_G : ¬ IsMonotonePlusOn Y₂ G₂ := by
  rw [isMonotonePlusOn_iff]
  rintro ⟨_, hplus⟩
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hx_norm : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [x, Fin.sum_univ_two]
    nlinarith [norm_nonneg x]
  have hx_mem : x ∈ Y₂ := by
    rw [Y₂_def, Metric.mem_closedBall, dist_zero_right, hx_norm]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Y₂ :=
    Metric.mem_closedBall_self zero_le_one
  have hinner0 : inner ℝ (G₂ x - G₂ 0) (x - 0) = 0 := by
    have hsub : G₂ x - G₂ 0 = ((1 : ℝ) / 2) • GameTheory.planarSkew (x - 0) := by
      simp only [G₂_eq_smul_planarSkew, ← smul_sub, planarSkew_sub_eq]
    rw [hsub, real_inner_smul_left, inner_planarSkew_self_zero, mul_zero]
  have hGeq : G₂ x = G₂ 0 := hplus x hx_mem 0 h0_mem hinner0
  have hcoord : G₂ x 1 = G₂ 0 1 := congrArg (fun v ↦ v 1) hGeq
  simp only [G₂_apply_one, PiLp.zero_apply] at hcoord
  have hx0 : x 0 = 1 := rfl
  rw [hx0] at hcoord
  norm_num at hcoord

/-- The lower-level solution set $\mathrm{SOL}(F_2, Y_2)$ is the singleton $\{0\}$. -/
theorem example2D_solSet_eq : solSet Y₂ F₂ = {0} := by
  ext x
  rw [mem_solSet_iff, Set.mem_singleton_iff, GameTheory.isVariationalInequalitySol_iff, Y₂_def]
  constructor
  · rintro ⟨_, hx⟩
    by_contra hne
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hne
    have hFx_norm : ‖F₂ x‖ = ‖x‖ := by
      rw [F₂_eq_neg_planarSkew, norm_neg, GameTheory.norm_planarSkew]
    let y : EuclideanSpace ℝ (Fin 2) := -(‖x‖⁻¹ • F₂ x)
    have hy_mem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp only [y]
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), hFx_norm,
        inv_mul_cancel₀ hx_pos.ne']
    have hinner_Fx : inner ℝ (F₂ x) x = 0 := by
      rw [F₂_eq_neg_planarSkew, inner_neg_left, inner_planarSkew_self_zero, neg_zero]
    have hneg : inner ℝ (F₂ x) (y - x) = -‖x‖ := by
      dsimp only [y]
      rw [inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hFx_norm, hinner_Fx]
      field_simp [hx_pos.ne']
      ring
    linarith [hx y hy_mem]
  · rintro rfl
    refine ⟨Metric.mem_closedBall_self zero_le_one, fun y _ ↦ ?_⟩
    have hF0 : F₂ 0 = 0 := by
      ext i
      fin_cases i <;> simp
    rw [hF0, inner_zero_left]

/-- The origin $0$ is the unique solution of the nested variational inequality
$\mathrm{VI}(G_2, \mathrm{SOL}(F_2, Y_2))$. -/
theorem example2D_isNestedVISol_iff (x : EuclideanSpace ℝ (Fin 2)) :
    IsNestedVISol Y₂ F₂ G₂ x ↔ x = 0 := by
  rw [isNestedVISol_iff, example2D_solSet_eq, GameTheory.isVariationalInequalitySol_iff]
  simp [G₂_eq_smul_planarSkew, real_inner_smul_left, inner_planarSkew_self_zero]

/-- For constant $\tau \ge 1$, constant $\gamma > 0$, and initial point $y^0 \in Y_2$ with
$\Vert y^0 \Vert_2 = 1$, every PATA iterate $y^k$ stays on the unit sphere $\Vert y^k \Vert_2 = 1$
and therefore never approaches the unique solution $0$. -/
theorem example2D_y_norm_eq_one (hne : Y₂.Nonempty) (hcomp : IsComplete Y₂)
    (hconv : Convex ℝ Y₂) {τ γ : ℝ} (hτ : 1 ≤ τ) (hγ : 0 < γ)
    {y₀ : EuclideanSpace ℝ (Fin 2)} (hy₀_norm : ‖y₀‖ = 1) (k : ℕ) :
    ‖(pataSeq Y₂ hne hcomp hconv F₂ G₂ (fun _ ↦ 0) (fun _ ↦ τ) (fun _ ↦ γ) y₀ k).y‖ = 1 := by
  have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ
  have hτ_inv_le : τ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hτ
  induction k with
  | zero =>
    rw [pataSeq_zero, pataInit_y, hy₀_norm]
  | succ k ih =>
    rw [pataSeq_succ, pataNext_y]
    set y := (pataSeq Y₂ hne hcomp hconv F₂ G₂ (fun _ ↦ 0) (fun _ ↦ τ) (fun _ ↦ γ) y₀ k).y
    set c : ℝ := γ * (1 - τ⁻¹ / 2)
    have hc_pos : 0 < c := mul_pos hγ (by linarith)
    have htik : γ • tikhonovOp F₂ G₂ τ y = -(c • GameTheory.planarSkew y) := by
      simp only [tikhonovOp_apply, F₂_eq_neg_planarSkew, G₂_eq_smul_planarSkew, c]
      ext i
      fin_cases i <;> simp <;> ring
    set w := y - γ • tikhonovOp F₂ G₂ τ y
    have hw_eq : w = y + c • GameTheory.planarSkew y := by
      dsimp only [w]
      rw [htik, sub_neg_eq_add]
    have hw_sq : ‖w‖ ^ 2 = 1 + c ^ 2 := by
      rw [hw_eq, norm_add_sq_real, real_inner_smul_right,
        real_inner_comm (GameTheory.planarSkew y) y, inner_planarSkew_self_zero, norm_smul,
        Real.norm_of_nonneg hc_pos.le, GameTheory.norm_planarSkew, ih]
      ring
    have hw_ge_one : 1 ≤ ‖w‖ := by
      nlinarith [norm_nonneg w, sq_pos_of_pos hc_pos]
    have hw_pos : 0 < ‖w‖ := zero_lt_one.trans_le hw_ge_one
    have hproj : GameTheory.hilbertProjection Y₂ hne hcomp hconv w = ‖w‖⁻¹ • w := by
      have h1 := hilbertProjection_closedBall_unit hne hcomp hconv w
      rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hw_ge_one h')] at h1
      exact h1
    rw [hproj, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
      inv_mul_cancel₀ hw_pos.ne']

end TwoDimExample

section AntiDiagMatrices

/-- Skew-symmetric anti-diagonal matrix $A(v) \in \mathbb{R}^{n \times n}$ with entries
$A(v)_{i, n-1-i} = v_i$ for $i < n - 1 - i$, $-v_{n-1-i}$ for $n - 1 - i < i$, and $0$
elsewhere (`sec: numerical`). -/
@[expose] def antiDiagSkewMatrix {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if j = Fin.rev i then
      if i.val < j.val then v i
      else if j.val < i.val then -v j
      else 0
    else 0

/-- Definitional unfolding of `antiDiagSkewMatrix`. -/
lemma antiDiagSkewMatrix_def {n : ℕ} (v : Fin n → ℝ) :
    antiDiagSkewMatrix v = Matrix.of fun i j ↦
      if j = Fin.rev i then
        if i.val < j.val then v i
        else if j.val < i.val then -v j
        else 0
      else 0 :=
  rfl

/-- Entrywise evaluation of `antiDiagSkewMatrix`. -/
@[simp, grind =]
lemma antiDiagSkewMatrix_apply {n : ℕ} (v : Fin n → ℝ) (i j : Fin n) :
    antiDiagSkewMatrix v i j =
      if j = Fin.rev i then
        if i.val < j.val then v i
        else if j.val < i.val then -v j
        else 0
      else 0 :=
  rfl

/-- Rank-one perturbed anti-diagonal matrix
$M(v, u, w, \zeta) = A(v) + \zeta u (u + \frac{1}{100} w)^\top$ (`sec: numerical`). -/
@[expose] noncomputable def antiDiagRankOneMatrix {n : ℕ} (v u w : Fin n → ℝ) (ζ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  antiDiagSkewMatrix v + ζ • Matrix.vecMulVec u (u + ((1 : ℝ) / 100) • w)

/-- Definitional unfolding of `antiDiagRankOneMatrix`. -/
lemma antiDiagRankOneMatrix_def {n : ℕ} (v u w : Fin n → ℝ) (ζ : ℝ) :
    antiDiagRankOneMatrix v u w ζ =
      antiDiagSkewMatrix v + ζ • Matrix.vecMulVec u (u + ((1 : ℝ) / 100) • w) :=
  rfl

/-- At $\zeta = 0$, `antiDiagRankOneMatrix` reduces to the pure skew-symmetric matrix
`antiDiagSkewMatrix`. -/
@[simp]
lemma antiDiagRankOneMatrix_zero {n : ℕ} (v u w : Fin n → ℝ) :
    antiDiagRankOneMatrix v u w 0 = antiDiagSkewMatrix v := by
  simp [antiDiagRankOneMatrix_def]

/-- Linear operator on `EuclideanSpace ℝ (Fin n)` induced by a matrix `M`. -/
@[expose] def matrixEuclideanOp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (M.mulVec (WithLp.ofLp x))

/-- Definitional unfolding of `matrixEuclideanOp`. -/
lemma matrixEuclideanOp_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixEuclideanOp M = fun x ↦ WithLp.toLp 2 (M.mulVec (WithLp.ofLp x)) :=
  rfl

/-- Pointwise evaluation of `matrixEuclideanOp`. -/
@[simp, grind =]
lemma matrixEuclideanOp_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matrixEuclideanOp M x = WithLp.toLp 2 (M.mulVec (WithLp.ofLp x)) :=
  rfl

/-- `antiDiagSkewMatrix v` is skew-symmetric: $A(v)^\top = -A(v)$. -/
theorem antiDiagSkewMatrix_transpose {n : ℕ} (v : Fin n → ℝ) :
    (antiDiagSkewMatrix v)ᵀ = -antiDiagSkewMatrix v := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, antiDiagSkewMatrix_apply]
  by_cases hji : j = Fin.rev i
  · subst hji
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Fin.rev_rev i).symm h),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    rcases lt_trichotomy i.val (Fin.rev i).val with hlt | heq | hgt
    · have hnot : ¬ (Fin.rev i).val < i.val := not_lt.mpr hlt.le
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
        ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
    · have hnot1 : ¬ (Fin.rev i).val < i.val := by omega
      have hnot2 : ¬ i.val < (Fin.rev i).val := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1), neg_zero]
    · have hnot : ¬ i.val < (Fin.rev i).val := not_lt.mpr hgt.le
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hgt h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
        ite_eq_left_iff.mpr (fun h ↦ absurd hgt h), neg_neg]
  · have hij : i ≠ Fin.rev j := by
      intro h
      exact hji (by rw [h, Fin.rev_rev])
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hji), neg_zero]

/-- The linear operator induced by `antiDiagSkewMatrix v` is skew-adjoint on
`EuclideanSpace ℝ (Fin n)`: $\langle A(v) x, x \rangle = 0$ for all $x$. -/
theorem inner_matrixEuclideanOp_antiDiagSkewMatrix_self {n : ℕ} (v : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (matrixEuclideanOp (antiDiagSkewMatrix v) x) x = 0 := by
  have hadj : inner ℝ (matrixEuclideanOp (antiDiagSkewMatrix v) x) x =
      -inner ℝ x (matrixEuclideanOp (antiDiagSkewMatrix v) x) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, matrixEuclideanOp_apply]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, antiDiagSkewMatrix_transpose,
      Matrix.neg_mulVec, neg_dotProduct]
  rw [real_inner_comm (matrixEuclideanOp (antiDiagSkewMatrix v) x) x] at hadj
  linarith

/-- At $\zeta = 0$, the rank-one perturbed anti-diagonal operator satisfies
$\langle M(v, u, w, 0) x, x \rangle = 0$ for all $x$. -/
theorem inner_matrixEuclideanOp_antiDiagRankOneMatrix_zero_self {n : ℕ} (v u w : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (matrixEuclideanOp (antiDiagRankOneMatrix v u w 0) x) x = 0 := by
  rw [antiDiagRankOneMatrix_zero]
  exact inner_matrixEuclideanOp_antiDiagSkewMatrix_self v x

/-- At $\zeta = 0$, the linear operator induced by `antiDiagRankOneMatrix v u w 0` is monotone on
every subset $K \subseteq \mathbb{R}^n$. -/
theorem isMonotoneOperatorOn_matrixEuclideanOp_antiDiagRankOneMatrix_zero {n : ℕ}
    (v u w : Fin n → ℝ) (K : Set (EuclideanSpace ℝ (Fin n))) :
    GameTheory.IsMonotoneOperatorOn K (matrixEuclideanOp (antiDiagRankOneMatrix v u w 0)) := by
  intro x _ y _
  have hsub : matrixEuclideanOp (antiDiagRankOneMatrix v u w 0) x -
      matrixEuclideanOp (antiDiagRankOneMatrix v u w 0) y =
      matrixEuclideanOp (antiDiagRankOneMatrix v u w 0) (x - y) := by
    ext i
    simp [matrixEuclideanOp_apply, Matrix.mulVec_sub]
  rw [hsub, inner_matrixEuclideanOp_antiDiagRankOneMatrix_zero_self]

end AntiDiagMatrices

section ComplexityCounterexamples

private lemma norm_toLp_fin1 (a : ℝ) :
    ‖(WithLp.toLp 2 ![a] : EuclideanSpace ℝ (Fin 1))‖ = |a| := by
  have hsq : ‖(WithLp.toLp 2 ![a] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = |a| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  nlinarith [norm_nonneg (WithLp.toLp 2 ![a] : EuclideanSpace ℝ (Fin 1)), abs_nonneg a]

private lemma opSupNorm_const_fin1 {Y : Set (EuclideanSpace ℝ (Fin 1))} (hne : Y.Nonempty)
    (c : ℝ) :
    opSupNorm Y (fun _ : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 ![c]) = |c| := by
  rw [opSupNorm_def]
  have himg : ((fun _ : EuclideanSpace ℝ (Fin 1) ↦
      ‖(WithLp.toLp 2 ![c] : EuclideanSpace ℝ (Fin 1))‖) '' Y) = {|c|} := by
    ext r
    simp only [Set.mem_image, norm_toLp_fin1, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ by obtain ⟨y, hy⟩ := hne; exact ⟨y, hy, h.symm⟩⟩
  rw [himg, csSup_singleton]

private lemma convex_Icc_fin1 (a b : EuclideanSpace ℝ (Fin 1)) :
    Convex ℝ (Set.Icc a b) := by
  intro x hx y hy u v hu hv huv
  rw [Set.mem_Icc] at hx hy ⊢
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have h1 : u * a.ofLp i ≤ u * x.ofLp i := mul_le_mul_of_nonneg_left (hx.1 i) hu
    have h2 : v * a.ofLp i ≤ v * y.ofLp i := mul_le_mul_of_nonneg_left (hy.1 i) hv
    have h3 : u * a.ofLp i + v * a.ofLp i = a.ofLp i := by
      rw [← add_mul, huv, one_mul]
    change a.ofLp i ≤ u * x.ofLp i + v * y.ofLp i
    linarith
  · have h1 : u * x.ofLp i ≤ u * b.ofLp i := mul_le_mul_of_nonneg_left (hx.2 i) hu
    have h2 : v * y.ofLp i ≤ v * b.ofLp i := mul_le_mul_of_nonneg_left (hy.2 i) hv
    have h3 : u * b.ofLp i + v * b.ofLp i = b.ofLp i := by
      rw [← add_mul, huv, one_mul]
    change u * x.ofLp i + v * y.ofLp i ≤ b.ofLp i
    linarith

private lemma isCompact_Icc_fin1 (a b : EuclideanSpace ℝ (Fin 1)) :
    IsCompact (Set.Icc a b) := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨?_, ?_⟩
  · have heq : Set.Icc a b = {x : EuclideanSpace ℝ (Fin 1) | a 0 ≤ x 0} ∩
        {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ b 0} := by
      ext x; simp only [Set.mem_Icc, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 0, h2 0⟩, fun ⟨h1, h2⟩ ↦
        ⟨fun i ↦ by fin_cases i; exact h1, fun i ↦ by fin_cases i; exact h2⟩⟩
    rw [heq]
    exact (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const)
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨|a 0| + |b 0|, fun x hx ↦ ?_⟩
    rw [Set.mem_Icc] at hx
    have hx0 : a 0 ≤ x 0 ∧ x 0 ≤ b 0 := ⟨hx.1 0, hx.2 0⟩
    have habs : |x 0| ≤ |a 0| + |b 0| := abs_le.mpr
      ⟨by linarith [neg_abs_le (a 0), abs_nonneg (b 0)],
       by linarith [le_abs_self (b 0), abs_nonneg (a 0)]⟩
    have hnorm : ‖x‖ = |x 0| := by
      have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp
      nlinarith [norm_nonneg x, abs_nonneg (x 0)]
    rwa [hnorm]

/-- Proof-bound illustration for `th:ftermination`: on
$Y = [0, 10^{-6}] \subseteq \mathbb{R}^1$ with $F \equiv 0$, $G \equiv 9/10$,
$\delta_{\mathrm{up}} = 9/10$, $\widehat{\delta}_{\mathrm{low}} = 99/100$, $\eta = 1/4$, and
$y^0 = 10^{-6}$, all standing assumptions hold with $L_\Phi = 0 < 1$, and the paper's
uncorrected formulas evaluate to $I_{\max} = 2$ and $\sigma_{\mathrm{paper}} = 2$. For every
$k < \sigma_{\mathrm{paper}} = 2$, the outer counter satisfies $i_k < 2 = I_{\max}$ (since
$i_k \le k$), illustrating why the proof step $i_k \ge I_{\max}$ requires the $(I_{\max} + 1)$
outer-stage factor. Note that in this 1D instance the optimality and residual conclusions of
`th:ftermination` already hold at $k = 0, 1$, so this does not refute the theorem's claims. -/
theorem counterexample_theorem2_paper_bound :
    let Y : Set (EuclideanSpace ℝ (Fin 1)) :=
      Set.Icc (WithLp.toLp 2 ![0]) (WithLp.toLp 2 ![(1 : ℝ) / 10 ^ 6])
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ WithLp.toLp 2 ![(9 : ℝ) / 10]
    let δ_up : ℝ := (9 : ℝ) / 10
    let δ_low_hat : ℝ := (99 : ℝ) / 100
    let η : ℝ := (1 : ℝ) / 4
    let y₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ) / 10 ^ 6]
    let gamma : ℕ → ℝ := fun k ↦ if k = 0 then 1 else min 1 (1 / (2 * Real.sqrt k))
    let barTau : ℕ → ℝ := fun i ↦ max 1 (i : ℝ)
    let barEps : ℕ → ℝ := fun i ↦ 1 / (barTau i) ^ 2
    let H : ℝ := opSupNorm Y G
    let R : ℝ := opSupNorm Y F
    let D : ℝ := Metric.diam Y
    let LΦ : ℝ := 0
    let I_max : ℕ := ⌈max (1 / δ_up) ((H + 1) / δ_low_hat)⌉₊
    let C1 : ℝ := (D ^ 2 + (5 / 4 : ℝ) * (R + H) ^ 2) ^ 2
    let C2 : ℝ := (((R + H) ^ 2) / (4 * η)) ^ ((2 : ℝ) / (1 - 2 * η))
    let σ_paper : ℕ := I_max *
      ⌈max ((I_max : ℝ) ^ 8 * ((D + R) ^ 4 / (1 - LΦ) ^ 2) * C1)
        ((I_max : ℝ) ^ ((8 : ℝ) / (1 - 2 * η)) *
          ((D + R) ^ ((4 : ℝ) / (1 - 2 * η)) / (1 - LΦ) ^ ((2 : ℝ) / (1 - 2 * η))) * C2)⌉₊
    GameTheory.IsMonotoneOperatorOn Y G ∧
      LipschitzOnWith 0 G Y ∧
      GameTheory.IsMonotoneOperatorOn Y F ∧
      LipschitzOnWith 0 F Y ∧
      Y.Nonempty ∧
      Convex ℝ Y ∧
      IsCompact Y ∧
      LΦ < 1 ∧
      I_max = 2 ∧
      σ_paper = 2 ∧
      ∀ (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (k : ℕ),
        k < σ_paper →
        (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).outerIdx < I_max := by
  dsimp only
  set a₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
  set b₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ) / 10 ^ 6]
  have hab : a₀ ≤ b₀ := by
    intro i
    fin_cases i
    norm_num [a₀, b₀]
  have hY_ne : (Set.Icc a₀ b₀).Nonempty := Set.nonempty_Icc.mpr hab
  have hY_conv : Convex ℝ (Set.Icc a₀ b₀) := convex_Icc_fin1 a₀ b₀
  have hY_comp : IsCompact (Set.Icc a₀ b₀) := isCompact_Icc_fin1 a₀ b₀
  have hH : opSupNorm (Set.Icc a₀ b₀) (fun _ ↦ WithLp.toLp 2 ![(9 : ℝ) / 10]) = 9 / 10 := by
    rw [opSupNorm_const_fin1 hY_ne]
    norm_num
  have hF0 : (0 : EuclideanSpace ℝ (Fin 1)) = WithLp.toLp 2 ![0] := by
    ext i; fin_cases i; rfl
  have hR : opSupNorm (Set.Icc a₀ b₀) (fun _ : EuclideanSpace ℝ (Fin 1) ↦ 0) = 0 := by
    have hFn : (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EuclideanSpace ℝ (Fin 1))) =
        (fun _ ↦ WithLp.toLp 2 ![0]) := funext fun _ ↦ hF0
    rw [hFn, opSupNorm_const_fin1 hY_ne]
    norm_num
  have hD : Metric.diam (Set.Icc a₀ b₀) = 1 / 10 ^ 6 := by
    apply le_antisymm
    · refine Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦ ?_
      rw [Set.mem_Icc] at hx hy
      rw [dist_eq_norm]
      have hx0 : 0 ≤ x 0 ∧ x 0 ≤ 1 / 10 ^ 6 := ⟨hx.1 0, hx.2 0⟩
      have hy0 : 0 ≤ y 0 ∧ y 0 ≤ 1 / 10 ^ 6 := ⟨hy.1 0, hy.2 0⟩
      have hsq : ‖x - y‖ ^ 2 ≤ (1 / 10 ^ 6 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, PiLp.sub_apply,
          Real.norm_eq_abs, sq_abs, Finset.sum_singleton]
        nlinarith
      nlinarith [norm_nonneg (x - y)]
    · have hle := Metric.dist_le_diam_of_mem hY_comp.isBounded
        (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
      have hdist : dist a₀ b₀ = 1 / 10 ^ 6 := by
        rw [dist_eq_norm]
        have hsub : a₀ - b₀ = WithLp.toLp 2 ![-(1 / 10 ^ 6 : ℝ)] := by
          ext i; fin_cases i; simp [a₀, b₀]
        rw [hsub, norm_toLp_fin1]
        norm_num
      linarith
  have hImax : ⌈max (1 / ((9 : ℝ) / 10))
      ((opSupNorm (Set.Icc a₀ b₀) (fun _ ↦ WithLp.toLp 2 ![(9 : ℝ) / 10]) + 1) /
        ((99 : ℝ) / 100))⌉₊ = 2 := by
    rw [hH, Nat.ceil_eq_iff (by norm_num)]
    norm_num
  have hσ : ⌈max (1 / ((9 : ℝ) / 10))
      ((opSupNorm (Set.Icc a₀ b₀) (fun _ ↦ WithLp.toLp 2 ![(9 : ℝ) / 10]) + 1) /
        ((99 : ℝ) / 100))⌉₊ *
      ⌈max ((⌈max (1 / ((9 : ℝ) / 10))
          ((opSupNorm (Set.Icc a₀ b₀) (fun _ ↦ WithLp.toLp 2 ![(9 : ℝ) / 10]) + 1) /
            ((99 : ℝ) / 100))⌉₊ : ℝ) ^ 8 *
        ((Metric.diam (Set.Icc a₀ b₀) +
          opSupNorm (Set.Icc a₀ b₀) (fun _ : EuclideanSpace ℝ (Fin 1) ↦ 0)) ^ 4 / (1 - 0) ^ 2) *
        (Metric.diam (Set.Icc a₀ b₀) ^ 2 + (5 / 4 : ℝ) *
          (opSupNorm (Set.Icc a₀ b₀) (fun _ : EuclideanSpace ℝ (Fin 1) ↦ 0) +
            opSupNorm (Set.Icc a₀ b₀) (fun _ ↦ WithLp.toLp 2 ![(9 : ℝ) / 10])) ^ 2) ^ 2)
        ((⌈max (1 / ((9 : ℝ) / 10))
          ((opSupNorm (Set.Icc a₀ b₀) (fun _ ↦ WithLp.toLp 2 ![(9 : ℝ) / 10]) + 1) /
            ((99 : ℝ) / 100))⌉₊ : ℝ) ^ ((8 : ℝ) / (1 - 2 * ((1 : ℝ) / 4))) *
          ((Metric.diam (Set.Icc a₀ b₀) +
            opSupNorm (Set.Icc a₀ b₀) (fun _ : EuclideanSpace ℝ (Fin 1) ↦ 0)) ^
            ((4 : ℝ) / (1 - 2 * ((1 : ℝ) / 4))) /
            (1 - 0) ^ ((2 : ℝ) / (1 - 2 * ((1 : ℝ) / 4)))) *
          (((opSupNorm (Set.Icc a₀ b₀) (fun _ : EuclideanSpace ℝ (Fin 1) ↦ 0) +
            opSupNorm (Set.Icc a₀ b₀) (fun _ ↦ WithLp.toLp 2 ![(9 : ℝ) / 10])) ^ 2) /
            (4 * ((1 : ℝ) / 4))) ^ ((2 : ℝ) / (1 - 2 * ((1 : ℝ) / 4))))⌉₊ = 2 := by
    rw [hImax, hH, hR, hD]
    push_cast
    have hceil1 : ⌈max ((2 : ℝ) ^ 8 * (((1 / 10 ^ 6 : ℝ) + 0) ^ 4 / (1 - 0) ^ 2) *
        ((1 / 10 ^ 6 : ℝ) ^ 2 + (5 / 4 : ℝ) * (0 + 9 / 10) ^ 2) ^ 2)
        ((2 : ℝ) ^ ((8 : ℝ) / (1 - 2 * ((1 : ℝ) / 4))) *
          (((1 / 10 ^ 6 : ℝ) + 0) ^ ((4 : ℝ) / (1 - 2 * ((1 : ℝ) / 4))) /
            (1 - 0) ^ ((2 : ℝ) / (1 - 2 * ((1 : ℝ) / 4)))) *
          (((0 + 9 / 10 : ℝ) ^ 2) / (4 * ((1 : ℝ) / 4))) ^
            ((2 : ℝ) / (1 - 2 * ((1 : ℝ) / 4))))⌉₊ = 1 := by
      have he1 : (8 : ℝ) / (1 - 2 * ((1 : ℝ) / 4)) = (16 : ℕ) := by norm_num
      have he2 : (4 : ℝ) / (1 - 2 * ((1 : ℝ) / 4)) = (8 : ℕ) := by norm_num
      have he3 : (2 : ℝ) / (1 - 2 * ((1 : ℝ) / 4)) = (4 : ℕ) := by norm_num
      rw [he1, he2, he3, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast,
        Real.rpow_natCast, Nat.ceil_eq_iff (by norm_num)]
      norm_num
    rw [hceil1, mul_one]
  refine ⟨fun _ _ _ _ ↦ by simp, (LipschitzWith.const _).lipschitzOnWith,
    fun _ _ _ _ ↦ by simp, (LipschitzWith.const _).lipschitzOnWith,
    hY_ne, hY_conv, hY_comp, zero_lt_one, hImax, hσ, ?_⟩
  intro hne hcomp hconv k hk
  rw [hImax]
  rw [hσ] at hk
  set F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  set G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ ↦ WithLp.toLp 2 ![(9 : ℝ) / 10]
  set barEps : ℕ → ℝ := fun i ↦ 1 / (max 1 (i : ℝ)) ^ 2
  set barTau : ℕ → ℝ := fun i ↦ max 1 (i : ℝ)
  set gamma : ℕ → ℝ := fun k ↦ if k = 0 then 1 else min 1 (1 / (2 * Real.sqrt k))
  have hle_k : ∀ m,
      (pataSeq (Set.Icc a₀ b₀) hne hcomp hconv F G barEps barTau gamma b₀ m).outerIdx ≤ m := by
    intro m
    induction m with
    | zero =>
      rw [pataSeq_zero, pataInit_outerIdx]
    | succ m ih =>
      rw [pataSeq_succ]
      set q := pataSeq (Set.Icc a₀ b₀) hne hcomp hconv F G barEps barTau gamma b₀ m
      by_cases htrig : IsApproxVISol (Set.Icc a₀ b₀) (tikhonovOp F G (barTau q.outerIdx))
          (barEps q.outerIdx)
          (pataNext (Set.Icc a₀ b₀) hne hcomp hconv F G barEps barTau gamma m q).z
      · rw [pataNext_outerIdx_of_pos _ hne hcomp hconv F G barEps barTau gamma m q htrig]
        omega
      · rw [pataNext_outerIdx_of_neg _ hne hcomp hconv F G barEps barTau gamma m q htrig]
        omega
  exact Nat.lt_of_le_of_lt (hle_k k) hk

/-- Counterexample to the uncorrected iteration bound in `th:ftermination easy`: on
$Y = [0, 10] \subseteq \mathbb{R}^1$ with $F \equiv 1/4$, $G \equiv -1$, $\delta = 1/2$, and
$y^0 = 10$, all standing assumptions hold, $\bar{I}_{\max} = 4$, setting $\bar{\tau}^0 = 4$ and
$\bar{\varepsilon}^0 = 0$ makes $\Phi_4 \equiv 0$, so PATA stays at $z^{k+1} = y^0 = 10$ for
every $k \in \mathbb{N}$ and never satisfies the lower-level approximate dual VI condition
(25). -/
theorem counterexample_theorem3_paper_bound :
    let Y : Set (EuclideanSpace ℝ (Fin 1)) :=
      Set.Icc (WithLp.toLp 2 ![0]) (WithLp.toLp 2 ![10])
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ WithLp.toLp 2 ![(1 : ℝ) / 4]
    let G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ WithLp.toLp 2 ![-1]
    let δ : ℝ := (1 : ℝ) / 2
    let y₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![10]
    let gamma : ℕ → ℝ := fun k ↦ if k = 0 then 1 else min 1 (1 / (2 * Real.sqrt k))
    let H : ℝ := opSupNorm Y G
    let I_bar_max : ℕ := ⌈(H + 1) / δ⌉₊
    let barTau : ℕ → ℝ := fun _ ↦ (I_bar_max : ℝ)
    let barEps : ℕ → ℝ := fun _ ↦ 0
    GameTheory.IsMonotoneOperatorOn Y G ∧
      LipschitzOnWith 0 G Y ∧
      GameTheory.IsMonotoneOperatorOn Y F ∧
      LipschitzOnWith 0 F Y ∧
      Y.Nonempty ∧
      Convex ℝ Y ∧
      IsCompact Y ∧
      I_bar_max = 4 ∧
      ∀ (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (k : ℕ),
        (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ (k + 1)).z = y₀ ∧
        ¬ IsApproxDualVISol Y F δ
          ((pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ (k + 1)).z) := by
  classical
  dsimp only
  set a₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
  set b₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![10]
  have hab : a₀ ≤ b₀ := by
    intro i
    fin_cases i
    norm_num [a₀, b₀]
  have hY_ne : (Set.Icc a₀ b₀).Nonempty := Set.nonempty_Icc.mpr hab
  have hY_conv : Convex ℝ (Set.Icc a₀ b₀) := convex_Icc_fin1 a₀ b₀
  have hY_comp : IsCompact (Set.Icc a₀ b₀) := isCompact_Icc_fin1 a₀ b₀
  have hb₀_mem : b₀ ∈ Set.Icc a₀ b₀ := ⟨hab, le_rfl⟩
  have ha₀_mem : a₀ ∈ Set.Icc a₀ b₀ := ⟨le_rfl, hab⟩
  have hH : opSupNorm (Set.Icc a₀ b₀) (fun _ ↦ WithLp.toLp 2 ![-1]) = 1 := by
    rw [opSupNorm_const_fin1 hY_ne]
    norm_num
  have hIbar : ⌈(opSupNorm (Set.Icc a₀ b₀) (fun _ ↦ WithLp.toLp 2 ![-1]) + 1) /
      ((1 : ℝ) / 2)⌉₊ = 4 := by
    rw [hH, Nat.ceil_eq_iff (by norm_num)]
    norm_num
  refine ⟨fun _ _ _ _ ↦ by simp, (LipschitzWith.const _).lipschitzOnWith,
    fun _ _ _ _ ↦ by simp, (LipschitzWith.const _).lipschitzOnWith,
    hY_ne, hY_conv, hY_comp, hIbar, ?_⟩
  intro hne hcomp hconv
  set F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ ↦ WithLp.toLp 2 ![(1 : ℝ) / 4]
  set G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ ↦ WithLp.toLp 2 ![-1]
  set gamma : ℕ → ℝ := fun k ↦ if k = 0 then 1 else min 1 (1 / (2 * Real.sqrt k))
  set barTau : ℕ → ℝ := fun _ ↦
    (⌈(opSupNorm (Set.Icc a₀ b₀) (fun _ ↦ WithLp.toLp 2 ![-1]) + 1) / ((1 : ℝ) / 2)⌉₊ : ℝ)
  set barEps : ℕ → ℝ := fun _ ↦ 0
  have htik_zero : ∀ i x, tikhonovOp F G (barTau i) x = 0 := by
    intro i x
    simp only [tikhonovOp_apply, F, G, barTau, hIbar]
    ext j
    fin_cases j
    norm_num
  have hgamma_pos : ∀ m, 0 < gamma m := by
    intro m
    dsimp only [gamma]
    split_ifs with hm
    · exact zero_lt_one
    · refine lt_min zero_lt_one (div_pos zero_lt_one ?_)
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      exact mul_pos two_pos (Real.sqrt_pos.mpr hm_pos)
  have hconst : ∀ k,
      let q := pataSeq (Set.Icc a₀ b₀) hne hcomp hconv F G barEps barTau gamma b₀ k
      q.y = b₀ ∧ q.z = b₀ ∧ q.restartIdx = k ∧ q.yHist k = b₀ := by
    intro k
    induction k with
    | zero =>
      rw [pataSeq_zero]
      exact ⟨rfl, rfl, rfl, rfl⟩
    | succ k ih =>
      obtain ⟨hy, hz, hrest, hhist⟩ := ih
      rw [pataSeq_succ]
      set q := pataSeq (Set.Icc a₀ b₀) hne hcomp hconv F G barEps barTau gamma b₀ k
      have hy1 : (pataNext (Set.Icc a₀ b₀) hne hcomp hconv F G barEps barTau gamma k q).y = b₀ := by
        rw [pataNext_y, htik_zero q.outerIdx, smul_zero, sub_zero, hy]
        exact GameTheory.hilbertProjection_eq_self hne hcomp hconv hb₀_mem
      have hz1 : (pataNext (Set.Icc a₀ b₀) hne hcomp hconv F G barEps barTau gamma k q).z = b₀ := by
        rw [pataNext_z, hrest]
        have hall_b : ∀ j ∈ Finset.Icc k (k + 1),
            Function.update q.yHist (k + 1)
              (pataNext (Set.Icc a₀ b₀) hne hcomp hconv F G barEps barTau gamma k q).y j = b₀ := by
          intro j hj
          rw [Finset.mem_Icc] at hj
          rcases eq_or_ne j (k + 1) with rfl | hne_j
          · rw [Function.update_self, hy1]
          · rw [Function.update_of_ne hne_j]
            have hjk : j = k := by omega
            subst hjk
            exact hhist
        have hsum_b : ∑ j ∈ Finset.Icc k (k + 1), gamma (j - k) •
            Function.update q.yHist (k + 1)
              (pataNext (Set.Icc a₀ b₀) hne hcomp hconv F G barEps barTau gamma k q).y j =
            (∑ j ∈ Finset.Icc k (k + 1), gamma (j - k)) • b₀ := by
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hall_b j hj]
        have hdenom_pos : 0 < ∑ j ∈ Finset.Icc k (k + 1), gamma (j - k) :=
          Finset.sum_pos (fun j _ ↦ hgamma_pos _)
            (Finset.nonempty_Icc.mpr (Nat.le_succ k))
        rw [hsum_b, smul_smul, inv_mul_cancel₀ hdenom_pos.ne', one_smul]
      have htrig : IsApproxVISol (Set.Icc a₀ b₀) (tikhonovOp F G (barTau q.outerIdx))
          (barEps q.outerIdx)
          (pataNext (Set.Icc a₀ b₀) hne hcomp hconv F G barEps barTau gamma k q).z := by
        rw [isApproxVISol_iff, hz1]
        refine ⟨hb₀_mem, fun y _ ↦ ?_⟩
        rw [htik_zero q.outerIdx, inner_zero_left]
        simp [barEps]
      have hrest1 :=
        pataNext_restartIdx_of_pos _ hne hcomp hconv F G barEps barTau gamma k q htrig
      have hhist1 : (pataNext (Set.Icc a₀ b₀) hne hcomp hconv F G barEps barTau gamma k q).yHist
          (k + 1) = b₀ := by
        rw [pataNext_yHist, Function.update_self, hy1]
      exact ⟨hy1, hz1, hrest1, hhist1⟩
  intro k
  have hz_eq :
      (pataSeq (Set.Icc a₀ b₀) hne hcomp hconv F G barEps barTau gamma b₀ (k + 1)).z = b₀ :=
    (hconst (k + 1)).2.1
  refine ⟨hz_eq, fun hdual ↦ ?_⟩
  rw [hz_eq, isApproxDualVISol_iff] at hdual
  have h0 := hdual.2 a₀ ha₀_mem
  have hinner : inner ℝ (F a₀) (a₀ - b₀) = -(5 / 2 : ℝ) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, PiLp.sub_apply,
      F, a₀, b₀, Matrix.cons_val_zero]
    norm_num
  linarith

end ComplexityCounterexamples

end

end Papers.arxiv_2105_13463
