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
public import Papers.arxiv_2105_13463.StepsizeBounds
import Papers.arxiv_2105_13463.OptimalityAndMerit
import Papers.arxiv_2105_13463.ExamplesAndErrata

/-!
# Literal Finite-Loop Algorithm 2 (`al:algoexample`)

Formalization of the literal 1-indexed finite-loop practical PATA pseudocode Algorithm 2
(`al:algoexample`, `Tikhonov2_29-11-2021.tex:666-692`) from Lampariello, Priori, and Sagratella,
*On the solution of monotone nested variational inequalities* (`arXiv:2105.13463`).

## Main declarations

- `Papers.arxiv_2105_13463.Algo2State`: state record $(y, z, i, l, \gamma^{\mathrm{sum}},
  \mathrm{stopped})$.
- `Papers.arxiv_2105_13463.algo2Init`, `Papers.arxiv_2105_13463.algo2Step`,
  `Papers.arxiv_2105_13463.algo2Loop`, `Papers.arxiv_2105_13463.practicalPataAlgo2`: literal
  1-indexed finite loop $k = 1, \dots, k^{\max}$ with early termination via `break`.
- `Papers.arxiv_2105_13463.algo2Loop_mem_closedBall`,
  `Papers.arxiv_2105_13463.algo2Loop_stopped_spec`, and
  `Papers.arxiv_2105_13463.practicalPataAlgo2_stopped_approx_opt`: unit-ball feasibility and
  approximate upper/lower-level optimality on early termination.

## Source correspondence

- `al:algoexample` (lines 666–692): `Algo2State`, `algo2Init`, `algo2Step`, `algo2Loop`,
  `practicalPataAlgo2`, `algo2Loop_mem_closedBall`, `algo2Loop_stopped_spec`,
  `practicalPataAlgo2_stopped_approx_opt`.
-/

namespace Papers.arxiv_2105_13463

public section

/-- State record of the literal 1-indexed finite-loop Algorithm 2 (`al:algoexample`), storing the
current point $y$, current average $z$, outer counter $i$, restart index $l$, accumulated stepsize
sum $\gamma^{\mathrm{sum}}$, and an early-termination flag `stopped` for the `break` statement. -/
@[ext]
structure Algo2State (E : Type*) where
  /-- Current projected point $y \in \mathbb{B}(0, 1)$. -/
  y : E
  /-- Current averaged iterate $z \in \mathbb{B}(0, 1)$. -/
  z : E
  /-- Outer counter $i \ge 1$. -/
  outerIdx : ℕ
  /-- Restart index $l$. -/
  restartIdx : ℕ
  /-- Accumulated stepsize sum $\gamma^{\mathrm{sum}, l, k}$. -/
  gammaSum : ℝ
  /-- Termination flag recording whether $\varepsilon^k \le \mathrm{tol}$ triggered `break`. -/
  stopped : Bool

/-- Initial state of Algorithm 2 (`al:algoexample`): $y \leftarrow y_0$, $z \leftarrow z_0$,
$i \leftarrow 1$, $l \leftarrow 0$, $\gamma^{\mathrm{sum}, l, k} \leftarrow 0$,
`stopped := false`. -/
@[expose] def algo2Init {E : Type*} (y₀ z₀ : E) : Algo2State E where
  y := y₀
  z := z₀
  outerIdx := 1
  restartIdx := 0
  gammaSum := 0
  stopped := false

/-- Definitional unfolding of `algo2Init`. -/
lemma algo2Init_def {E : Type*} (y₀ z₀ : E) :
    algo2Init y₀ z₀ =
      { y := y₀, z := z₀, outerIdx := 1, restartIdx := 0, gammaSum := 0, stopped := false } :=
  rfl

/-- One iteration $k \in \{1, \dots, k^{\max}\}$ of Algorithm 2 (`al:algoexample`, steps
`(S.1)`–`(S.6)`), preserving the state once `stopped` is `true`. -/
@[expose] noncomputable def algo2Step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F G : E → E) (tol a α β : ℝ) (k : ℕ) (s : Algo2State E) : Algo2State E := by
  classical
  exact if s.stopped then s else
    let γk := polyStepsize a α (k - s.restartIdx)
    let τk := (s.outerIdx : ℝ)
    let εk := ((s.outerIdx : ℝ) ^ β)⁻¹
    let v := s.y - γk • tikhonovOp F G τk s.y
    let yNext := if 1 ≤ ‖v‖ then ‖v‖⁻¹ • v else v
    let zNext := (s.gammaSum + γk)⁻¹ • (s.gammaSum • s.z + γk • yNext)
    let d := tikhonovOp F G τk zNext
    let u := -(‖d‖⁻¹ • d)
    if -εk ≤ inner ℝ d (u - zNext) then
      if εk ≤ tol then
        { y := yNext, z := zNext, outerIdx := s.outerIdx, restartIdx := s.restartIdx,
          gammaSum := s.gammaSum, stopped := true }
      else
        { y := yNext, z := zNext, outerIdx := s.outerIdx + 1, restartIdx := k + 1,
          gammaSum := 0, stopped := false }
    else
      { y := yNext, z := zNext, outerIdx := s.outerIdx, restartIdx := s.restartIdx,
        gammaSum := s.gammaSum + γk, stopped := false }

/-- Finite-loop execution of Algorithm 2 (`al:algoexample`) for iterations $k = 1, \dots, m$. -/
@[expose] noncomputable def algo2Loop {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F G : E → E) (tol a α β : ℝ) (y₀ z₀ : E) : ℕ → Algo2State E
  | 0 => algo2Init y₀ z₀
  | m + 1 => algo2Step F G tol a α β (m + 1) (algo2Loop F G tol a α β y₀ z₀ m)

/-- Base case $m = 0$ of `algo2Loop`. -/
@[simp]
lemma algo2Loop_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F G : E → E) (tol a α β : ℝ) (y₀ z₀ : E) :
    algo2Loop F G tol a α β y₀ z₀ 0 = algo2Init y₀ z₀ :=
  rfl

/-- Step recurrence for `algo2Loop`. -/
lemma algo2Loop_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F G : E → E) (tol a α β : ℝ) (y₀ z₀ : E) (m : ℕ) :
    algo2Loop F G tol a α β y₀ z₀ (m + 1) =
      algo2Step F G tol a α β (m + 1) (algo2Loop F G tol a α β y₀ z₀ m) :=
  rfl

/-- Output $z^{k+1}$ returned by Algorithm 2 (`al:algoexample`) after running the loop
$k = 1, \dots, k^{\max}$. -/
@[expose] noncomputable def practicalPataAlgo2 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (F G : E → E) (kMax : ℕ) (tol a α β : ℝ) (y₀ z₀ : E) : E :=
  (algo2Loop F G tol a α β y₀ z₀ kMax).z

/-- Definitional unfolding of `practicalPataAlgo2`. -/
lemma practicalPataAlgo2_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F G : E → E) (kMax : ℕ) (tol a α β : ℝ) (y₀ z₀ : E) :
    practicalPataAlgo2 F G kMax tol a α β y₀ z₀ = (algo2Loop F G tol a α β y₀ z₀ kMax).z :=
  rfl

private lemma algo2Loop_invariants {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F G : E → E) (tol : ℝ) {a : ℝ} (ha : 0 < a) (α β : ℝ)
    {y₀ z₀ : E} (hy₀ : y₀ ∈ Metric.closedBall (0 : E) 1)
    (hz₀ : z₀ ∈ Metric.closedBall (0 : E) 1) (m : ℕ) :
    let s := algo2Loop F G tol a α β y₀ z₀ m
    s.y ∈ Metric.closedBall (0 : E) 1 ∧ s.z ∈ Metric.closedBall (0 : E) 1 ∧
      1 ≤ s.outerIdx ∧ 0 ≤ s.gammaSum ∧
      (s.stopped = true → ((s.outerIdx : ℝ) ^ β)⁻¹ ≤ tol ∧
        IsApproxVISol (Metric.closedBall (0 : E) 1) (tikhonovOp F G (s.outerIdx : ℝ))
          (((s.outerIdx : ℝ) ^ β)⁻¹) s.z) := by
  induction m with
  | zero => exact ⟨hy₀, hz₀, le_rfl, le_rfl, fun h ↦ by simp [algo2Loop, algo2Init] at h⟩
  | succ m ih =>
    set s := algo2Loop F G tol a α β y₀ z₀ m
    rcases ih with ⟨hy, hz, hi, hsum, hstop⟩
    have hstep : algo2Loop F G tol a α β y₀ z₀ (m + 1) =
        algo2Step F G tol a α β (m + 1) s := rfl
    dsimp only
    rw [hstep]
    dsimp only [algo2Step]
    by_cases hs : s.stopped = true
    · simp only [hs, ↓reduceIte]
      exact ⟨hy, hz, hi, hsum, fun _ ↦ hstop hs⟩
    · have hs_false : s.stopped = false := Bool.eq_false_iff.mpr hs
      simp only [hs_false, Bool.false_eq_true, ↓reduceIte]
      set γk := polyStepsize a α (m + 1 - s.restartIdx)
      set τk := (s.outerIdx : ℝ)
      set εk := ((s.outerIdx : ℝ) ^ β)⁻¹
      set v := s.y - γk • tikhonovOp F G τk s.y
      set yNext := if 1 ≤ ‖v‖ then ‖v‖⁻¹ • v else v
      set zNext := (s.gammaSum + γk)⁻¹ • (s.gammaSum • s.z + γk • yNext)
      set d := tikhonovOp F G τk zNext
      set u := -(‖d‖⁻¹ • d)
      have hγ_pos : 0 < γk := polyStepsize_pos ha _
      have hyNext_mem : yNext ∈ Metric.closedBall (0 : E) 1 := by
        dsimp only [yNext]
        rw [Metric.mem_closedBall, dist_zero_right]
        split_ifs with hv
        · have hv_pos : 0 < ‖v‖ := zero_lt_one.trans_le hv
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
            inv_mul_cancel₀ hv_pos.ne']
        · exact le_of_not_ge hv
      have hzNext_mem : zNext ∈ Metric.closedBall (0 : E) 1 := by
        have hden : 0 < s.gammaSum + γk := add_pos_of_nonneg_of_pos hsum hγ_pos
        have hcomb : zNext = ((s.gammaSum + γk)⁻¹ * s.gammaSum) • s.z +
            ((s.gammaSum + γk)⁻¹ * γk) • yNext := by
          dsimp only [zNext]
          rw [smul_add, smul_smul, smul_smul]
        rw [hcomb]
        refine convex_closedBall (0 : E) 1 hz hyNext_mem
          (mul_nonneg (inv_nonneg.mpr hden.le) hsum)
          (mul_nonneg (inv_nonneg.mpr hden.le) hγ_pos.le) ?_
        have h1 : (s.gammaSum + γk)⁻¹ * s.gammaSum + (s.gammaSum + γk)⁻¹ * γk =
            (s.gammaSum + γk)⁻¹ * (s.gammaSum + γk) := by ring
        rw [h1, inv_mul_cancel₀ hden.ne']
      by_cases htest : -εk ≤ inner ℝ d (u - zNext)
      · by_cases htol : εk ≤ tol
        · simp only [htest, ↓reduceIte, htol]
          refine ⟨hyNext_mem, hzNext_mem, hi, hsum, fun _ ↦ ⟨htol, ?_⟩⟩
          exact (closedBall_unit_isApproxVISol_iff hzNext_mem).mpr htest
        · simp only [htest, ↓reduceIte, htol]
          refine ⟨hyNext_mem, hzNext_mem, by omega, le_rfl, fun h ↦ by simp at h⟩
      · simp only [htest, ↓reduceIte]
        refine ⟨hyNext_mem, hzNext_mem, hi, add_nonneg hsum hγ_pos.le, fun h ↦ by simp at h⟩

/-- Every iterate $(y, z)$ along Algorithm 2 (`al:algoexample`) stays in $\mathbb{B}(0, 1)$, and
hence so does the returned iterate `practicalPataAlgo2`. -/
theorem algo2Loop_mem_closedBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F G : E → E) (tol : ℝ) {a : ℝ} (ha : 0 < a) (α β : ℝ)
    {y₀ z₀ : E} (hy₀ : y₀ ∈ Metric.closedBall (0 : E) 1)
    (hz₀ : z₀ ∈ Metric.closedBall (0 : E) 1) (m : ℕ) :
    (algo2Loop F G tol a α β y₀ z₀ m).y ∈ Metric.closedBall (0 : E) 1 ∧
      (algo2Loop F G tol a α β y₀ z₀ m).z ∈ Metric.closedBall (0 : E) 1 :=
  let h := algo2Loop_invariants F G tol ha α β hy₀ hz₀ m; ⟨h.1, h.2.1⟩

/-- If Algorithm 2 (`al:algoexample`) terminates early via `break`, the returned point satisfies the
Tikhonov subproblem approximate optimality criterion at tolerance $\varepsilon \le \mathrm{tol}$. -/
theorem algo2Loop_stopped_spec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F G : E → E) (tol : ℝ) {a : ℝ} (ha : 0 < a) (α β : ℝ)
    {y₀ z₀ : E} (hy₀ : y₀ ∈ Metric.closedBall (0 : E) 1)
    (hz₀ : z₀ ∈ Metric.closedBall (0 : E) 1) (kMax : ℕ)
    (hstop : (algo2Loop F G tol a α β y₀ z₀ kMax).stopped = true) :
    let s := algo2Loop F G tol a α β y₀ z₀ kMax
    1 ≤ s.outerIdx ∧ ((s.outerIdx : ℝ) ^ β)⁻¹ ≤ tol ∧
      IsApproxVISol (Metric.closedBall (0 : E) 1) (tikhonovOp F G (s.outerIdx : ℝ))
        (((s.outerIdx : ℝ) ^ β)⁻¹) s.z :=
  let h := algo2Loop_invariants F G tol ha α β hy₀ hz₀ kMax
  let hs := h.2.2.2.2 hstop; ⟨h.2.2.1, hs.1, hs.2⟩

/-- When Algorithm 2 (`al:algoexample`) terminates early via `break`, the returned point
$x = \mathrm{practicalPataAlgo2}$ satisfies Proposition `th: upper level optimality` upper-level
and lower-level approximate optimality bounds with $\tau = i$ and $\varepsilon = i^{-\beta}$. -/
theorem practicalPataAlgo2_stopped_approx_opt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {F G : E → E}
    (hF_mono : GameTheory.IsMonotoneOperatorOn (Metric.closedBall (0 : E) 1) F)
    (hG_cont : ContinuousOn G (Metric.closedBall (0 : E) 1))
    (kMax : ℕ) (tol : ℝ) {a : ℝ} (ha : 0 < a) (α β : ℝ)
    {y₀ z₀ : E} (hy₀ : y₀ ∈ Metric.closedBall (0 : E) 1)
    (hz₀ : z₀ ∈ Metric.closedBall (0 : E) 1)
    (hstop : (algo2Loop F G tol a α β y₀ z₀ kMax).stopped = true) :
    let s := algo2Loop F G tol a α β y₀ z₀ kMax
    let x := practicalPataAlgo2 F G kMax tol a α β y₀ z₀
    let τ : ℝ := (s.outerIdx : ℝ)
    let ε : ℝ := (τ ^ β)⁻¹
    ε ≤ tol ∧
      (∀ y ∈ solSet (Metric.closedBall (0 : E) 1) F, -(ε * τ) ≤ inner ℝ (G x) (y - x)) ∧
      IsApproxVISol (Metric.closedBall (0 : E) 1) F
        (ε + τ⁻¹ * (opSupNorm (Metric.closedBall (0 : E) 1) G *
          Metric.diam (Metric.closedBall (0 : E) 1))) x := by
  dsimp only [practicalPataAlgo2]
  obtain ⟨hi, htol, hsub⟩ := algo2Loop_stopped_spec F G tol ha α β hy₀ hz₀ kMax hstop
  have hτ_pos : (0 : ℝ) < ((algo2Loop F G tol a α β y₀ z₀ kMax).outerIdx : ℝ) :=
    Nat.cast_pos.mpr hi
  exact ⟨htol,
    approxVISol_tikhonov_imp_upper hF_mono hτ_pos hsub le_rfl,
    approxVISol_tikhonov_imp_lower (isCompact_closedBall 0 1) hG_cont hτ_pos hsub le_rfl⟩

end

end Papers.arxiv_2105_13463
