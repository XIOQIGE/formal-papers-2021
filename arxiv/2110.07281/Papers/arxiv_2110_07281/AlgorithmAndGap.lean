module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Guyard, Cédric Herzet, Clément Elvira,
   "Screen & Relax: Accelerating the resolution of Elastic-net by safe identification of the
   solution support", arXiv:2110.07281, https://arxiv.org/abs/2110.07281. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07281.ScreenAndRelax

import Mathlib.Topology.MetricSpace.Bounded

/-!
# Screen & Relax Algorithm Invariants, GAP Safe Spheres, and Finite-Time Identification

This module formalizes:
1. Algorithm 1: the iterative Screen & Relax support-update step, monotone
   growth of identified zero/positive sets `(I_t, J_t)`, preservation of safety invariants at every
   iteration, and initial identity reduction at `(∅, ∅)`.
2. The `λ ≥ λ_max` zero-solution threshold (`sections/results.tex`).
3. The duality gap `gap(x, u) = P(x) - D(u)`, strong concavity of the dual objective `D` with
   modulus `1`, and the GAP safe sphere inclusion `u⋆ ∈ S(u, √(2 gap(x, u)))` for every primal
   feasible `x ≥ 0` and dual vector `u` (Ndiaye et al., 2016, Thm. 6).
4. Finite-time exact support identification when `c^{(t)} → u⋆` and `r^{(t)} → 0` under strict
   complementary slackness (`sections/results.tex`).

## Main declarations

* `Papers.arxiv_2110_07281.srStepUpdate`,
  `Papers.arxiv_2110_07281.srStepUpdate_monotone`,
  `Papers.arxiv_2110_07281.srStepUpdate_safe`: iterative support update and safety invariants.
* `Papers.arxiv_2110_07281.primalMinimizer_eq_zero_of_transpose_mulVec_le`: zero-solution regime
  when `Aᵀ y ≤ λ`.
* `Papers.arxiv_2110_07281.dualityGap`,
  `Papers.arxiv_2110_07281.dualObj_sub_self_ge_half_norm_sq`,
  `Papers.arxiv_2110_07281.gapSafeRadius`,
  `Papers.arxiv_2110_07281.dualMaximizer_mem_gapSafeSphere`: GAP safe sphere guarantee.
* `Papers.arxiv_2110_07281.eventually_exact_support_identification`: finite-time support
  identification along convergent safe spheres.

## Source correspondence

Read against `arXiv:2110.07281` (`sections/ts.tex` and `sections/results.tex`):

* Algorithm 1 (`\label{algo:ts}`, `sections/ts.tex`):
  `Papers.arxiv_2110_07281.srStepUpdate`, `Papers.arxiv_2110_07281.srStepUpdate_monotone`,
  `Papers.arxiv_2110_07281.srStepUpdate_safe`.
* `λ ≥ λ_max` vanishing threshold (`sections/results.tex:16`):
  `Papers.arxiv_2110_07281.primalMinimizer_eq_zero_of_transpose_mulVec_le`.
* GAP safe sphere (`sections/results.tex:20`, citing Ndiaye et al. 2016, Thm. 6):
  `Papers.arxiv_2110_07281.dualityGap`, `Papers.arxiv_2110_07281.gapSafeRadius`,
  `Papers.arxiv_2110_07281.dualMaximizer_mem_gapSafeSphere`.
* Finite-iteration exact support identification (`sections/results.tex:41-43`):
  `Papers.arxiv_2110_07281.eventually_mem_relaxedSet_of_pos`,
  `Papers.arxiv_2110_07281.eventually_mem_screenedSet_of_strict_compl`,
  `Papers.arxiv_2110_07281.eventually_exact_support_identification`.

## Formalization Notes

* Algorithm 1 initialization (`sections/ts.tex:9`): the source prints
  `(A_r, λ_r, y_r, M) ← (A, y, λ, I)`, swapping the order of `y` and `λ` on the right-hand side.
* Finite-time identification (`sections/results.tex:41-43`): when an inactive coordinate lies on
  the dual boundary `⟪a_l, u⋆⟫ = λ_l` and `r^{(t)} > 0`, the screening test `⟪a_l, c^{(t)}⟫ +
  r^{(t)} ≤ λ_l` can fail at `c^{(t)} = u⋆`; finite-time identification holds unconditionally
  under strict complementary slackness `⟪a_l, u⋆⟫ ≠ λ_l` (or once `r^{(t)} = 0`). See
  `Papers.arxiv_2110_07281.Errata`.
-/

@[expose] public section

noncomputable section

open Filter Matrix Metric Set Topology

namespace Papers.arxiv_2110_07281

/-! ### 1. Iterative Screen & Relax support update (Algorithm 1) -/

section AlgorithmStep

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- One support-identification update of Algorithm 1 from safe sphere
`S(c, r)`: augments `I` with `screenedSet A lam c r` and `J` with `relaxedSet A lam c r`. -/
def srStepUpdate (A : Matrix m n ℝ) (lam : EuclideanSpace ℝ n) (c : EuclideanSpace ℝ m)
    (r : ℝ) (state : Finset n × Finset n) : Finset n × Finset n :=
  (state.1 ∪ screenedSet A lam c r, state.2 ∪ relaxedSet A lam c r)

/-- Definitional equation for `srStepUpdate`. -/
theorem srStepUpdate_def (A : Matrix m n ℝ) (lam : EuclideanSpace ℝ n) (c : EuclideanSpace ℝ m)
    (r : ℝ) (state : Finset n × Finset n) :
    srStepUpdate A lam c r state =
      (state.1 ∪ screenedSet A lam c r, state.2 ∪ relaxedSet A lam c r) :=
  rfl

/-- Monotonicity of the identified zero/positive sets and shrinkage of the active subproblem
complement `(I ∪ J)ᶜ` across one Screen & Relax iteration. -/
theorem srStepUpdate_monotone (A : Matrix m n ℝ) (lam : EuclideanSpace ℝ n)
    (c : EuclideanSpace ℝ m) (r : ℝ) (state : Finset n × Finset n) :
    let next := srStepUpdate A lam c r state
    state.1 ⊆ next.1 ∧ state.2 ⊆ next.2 ∧
      srIdentifiedSet state.1 state.2 ⊆ srIdentifiedSet next.1 next.2 ∧
      (srIdentifiedSet next.1 next.2)ᶜ ⊆ (srIdentifiedSet state.1 state.2)ᶜ := by
  intro next
  have h1 : state.1 ⊆ next.1 := Finset.subset_union_left
  have h2 : state.2 ⊆ next.2 := Finset.subset_union_left
  have hK : srIdentifiedSet state.1 state.2 ⊆ srIdentifiedSet next.1 next.2 :=
    Finset.union_subset_union h1 h2
  exact ⟨h1, h2, hK, Finset.compl_subset_compl.mpr hK⟩

/-- Preservation of safe screening and safe relaxing invariants across Algorithm 1 updates
whenever `u⋆ ∈ S(c, r)` and dictionary atoms are normalized to unit Euclidean norm. -/
theorem srStepUpdate_safe (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ} (heps : 0 < eps)
    (hunit : ∀ l : n, ‖colAtom A l‖ = 1) {c : EuclideanSpace ℝ m} {r : ℝ}
    (hu : dualMaximizer A y lam eps ∈ safeSphere c r) {state : Finset n × Finset n}
    (hI : IsSafeScreeningSet A y lam eps state.1)
    (hJ : IsSafeRelaxingSet A y lam eps state.2) :
    let next := srStepUpdate A lam c r state
    IsSafeScreeningSet A y lam eps next.1 ∧ IsSafeRelaxingSet A y lam eps next.2 ∧
      Disjoint next.1 next.2 := by
  intro next
  have hI' : IsSafeScreeningSet A y lam eps next.1 :=
    isSafeScreeningSet_union hI (isSafeScreeningSet_screenedSet A y hlam heps hunit hu)
  have hJ' : IsSafeRelaxingSet A y lam eps next.2 :=
    isSafeRelaxingSet_union hJ (isSafeRelaxingSet_relaxedSet A y hlam heps hunit hu)
  exact ⟨hI', hJ', disjoint_of_isSafeScreeningSet_of_isSafeRelaxingSet hI' hJ'⟩

omit [Fintype n] in
theorem reducedDict_empty (A : Matrix m n ℝ) (eps : ℝ) (R : Finset n) :
    reducedDict A eps ∅ R = restrictCols A R := by
  ext i r
  simp [reducedDict_apply, Matrix.mul_apply]

omit [Fintype n] in
theorem reducedLam_empty (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ n)
    (eps : ℝ) (R : Finset n) :
    reducedLam A y lam eps ∅ R = restrictVec lam R := by
  ext r
  simp [reducedLam_apply, mulVec, dotProduct]

omit [Fintype n] in
theorem reducedObs_empty (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ n)
    (eps : ℝ) :
    reducedObs A y lam eps ∅ = y := by
  ext i
  simp [reducedObs_apply, mulVec, dotProduct]

omit [Fintype n] in
theorem reducedMetric_empty (A : Matrix m n ℝ) (eps : ℝ) (R : Finset n) :
    reducedMetric A eps ∅ R = 1 := by
  ext r₁ r₂
  simp [reducedMetric_apply, Matrix.mul_apply]

end AlgorithmStep

/-! ### 2. Zero-solution threshold `Aᵀ y ≤ λ` (`λ ≥ λ_max`) -/

section ZeroThreshold

variable {m n : Type*} [Fintype m] [Fintype n]

/-- When `Aᵀ y ≤ λ` coordinatewise (`λ ≥ λ_max = max(Aᵀ y)` in the scalar penalty case), the
unique primal minimizer is `x⋆ = 0` and the unique dual maximizer is `u⋆ = y`. -/
theorem primalMinimizer_eq_zero_of_transpose_mulVec_le (A : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ}
    (heps : 0 < eps) (hle : ∀ i : n, (Aᵀ *ᵥ y.ofLp) i ≤ lam i) :
    primalMinimizer A y lam eps = 0 ∧ dualMaximizer A y lam eps = y := by
  have hkkt :
      IsPrimalMinimizer A y lam eps 0 ∧ IsDualMaximizer A y lam eps y := by
    rw [isPrimalMinimizer_and_isDualMaximizer_iff_kkt A y hlam heps]
    refine ⟨by simp, ?_⟩
    ext i
    simp only [PiLp.smul_apply, PiLp.sub_apply, posPart_apply, smul_eq_mul,
      PiLp.zero_apply]
    have hsub : (Aᵀ *ᵥ y.ofLp) i - lam i ≤ 0 := sub_nonpos.mpr (hle i)
    rw [max_eq_right hsub, mul_zero]
  have hx0 : primalMinimizer A y lam eps = 0 :=
    ((eq_primalMinimizer_iff A y hlam heps).mp hkkt.1).symm
  refine ⟨hx0, ?_⟩
  simp [dualMaximizer_eq_residual, hx0]

end ZeroThreshold

/-! ### 3. Duality gap and GAP safe sphere inclusion -/

section GapSafeSphere

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Primal-dual duality gap `gap(x, u) = P(x) - D(u)`. -/
def dualityGap (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ n)
    (eps : ℝ) (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) : ℝ :=
  primalObj A y lam eps x - dualObj A y lam eps u

/-- Definitional equation for `dualityGap`. -/
theorem dualityGap_def (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ n)
    (eps : ℝ) (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    dualityGap A y lam eps x u = primalObj A y lam eps x - dualObj A y lam eps u :=
  rfl

@[simp, grind =]
theorem dualityGap_apply (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ n)
    (eps : ℝ) (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    dualityGap A y lam eps x u = primalObj A y lam eps x - dualObj A y lam eps u :=
  rfl

/-- Nonnegativity of `dualityGap` for any primal feasible `x ≥ 0` and `0 < ε`. -/
theorem dualityGap_nonneg (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ n)
    {eps : ℝ} (heps : 0 < eps) {x : EuclideanSpace ℝ n} (hx : 0 ≤ x)
    (u : EuclideanSpace ℝ m) :
    0 ≤ dualityGap A y lam eps x u :=
  sub_nonneg.mpr (dualObj_le_primalObj A y lam heps hx u)

private lemma scalar_posPart_convex_gap (a b eps : ℝ) (heps : 0 < eps) :
    0 ≤ 1 / (2 * eps) * (max b 0 ^ 2 - max a 0 ^ 2) - (1 / eps * max a 0) * (b - a) := by
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha]
    have h1 : 0 ≤ 1 / (2 * eps) * max b 0 ^ 2 := by positivity
    linarith [show (1 / eps * (0 : ℝ)) * (b - a) = 0 by ring]
  · rw [max_eq_left ha]
    rcases le_total b 0 with hb | hb
    · rw [max_eq_right hb]
      have hnum : 0 ≤ a ^ 2 - 2 * a * b := by nlinarith
      have hden : 0 < 2 * eps := by positivity
      have hdiv : 0 ≤ (a ^ 2 - 2 * a * b) / (2 * eps) := div_nonneg hnum hden.le
      have hid :
          1 / (2 * eps) * (0 ^ 2 - a ^ 2) - (1 / eps * a) * (b - a) =
            (a ^ 2 - 2 * a * b) / (2 * eps) := by
        field_simp [heps.ne']
        ring
      linarith
    · rw [max_eq_left hb]
      have hnum : 0 ≤ (b - a) ^ 2 := sq_nonneg _
      have hden : 0 < 2 * eps := by positivity
      have hdiv : 0 ≤ (b - a) ^ 2 / (2 * eps) := div_nonneg hnum hden.le
      have hid :
          1 / (2 * eps) * (b ^ 2 - a ^ 2) - (1 / eps * a) * (b - a) =
            (b - a) ^ 2 / (2 * eps) := by
        field_simp [heps.ne']
        ring
      linarith

/-- Strong concavity of the dual Elastic-Net objective `D` around `u⋆` with modulus `1`:
`D(u⋆) - D(u) ≥ (1/2) ‖u - u⋆‖₂²` for every `u ∈ ℝ^m`. -/
theorem dualObj_sub_self_ge_half_norm_sq (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ} (heps : 0 < eps)
    (u : EuclideanSpace ℝ m) :
    1 / 2 * ‖u - dualMaximizer A y lam eps‖ ^ 2 ≤
      dualObj A y lam eps (dualMaximizer A y lam eps) - dualObj A y lam eps u := by
  let xOpt := primalMinimizer A y lam eps
  let uOpt := dualMaximizer A y lam eps
  have huOpt : uOpt = y - WithLp.toLp 2 (A *ᵥ xOpt.ofLp) :=
    dualMaximizer_eq_residual A y lam eps
  have hxOpt : xOpt = (1 / eps) • posPart (WithLp.toLp 2 (Aᵀ *ᵥ uOpt.ofLp) - lam) :=
    primalMinimizer_eq_posPart A y hlam heps
  have hnorm_res :
      ‖y - u‖ ^ 2 - ‖y - uOpt‖ ^ 2 =
        ‖u - uOpt‖ ^ 2 - 2 * inner ℝ (WithLp.toLp 2 (A *ᵥ xOpt.ofLp)) (u - uOpt) := by
    have hsplit : y - u = (y - uOpt) - (u - uOpt) := by abel
    have hAx : y - uOpt = WithLp.toLp 2 (A *ᵥ xOpt.ofLp) := by
      rw [huOpt]
      abel
    rw [hsplit, norm_sub_sq_real, hAx]
    ring
  have hadj :
      inner ℝ (WithLp.toLp 2 (A *ᵥ xOpt.ofLp)) (u - uOpt) =
        ∑ i : n, xOpt i * ((Aᵀ *ᵥ u.ofLp) i - (Aᵀ *ᵥ uOpt.ofLp) i) := by
    simp only [inner_eq_sum, mulVec, dotProduct, PiLp.sub_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [transpose_apply]
    ring
  have hD_diff :
      dualObj A y lam eps uOpt - dualObj A y lam eps u =
        1 / 2 * ‖u - uOpt‖ ^ 2 +
          ∑ i : n, (1 / (2 * eps) *
            (max ((Aᵀ *ᵥ u.ofLp) i - lam i) 0 ^ 2 - max ((Aᵀ *ᵥ uOpt.ofLp) i - lam i) 0 ^ 2) -
            xOpt i * ((Aᵀ *ᵥ u.ofLp) i - (Aᵀ *ᵥ uOpt.ofLp) i)) := by
    have hpos_diff :
        1 / (2 * eps) * ‖posPart (WithLp.toLp 2 (Aᵀ *ᵥ u.ofLp) - lam)‖ ^ 2 -
            1 / (2 * eps) * ‖posPart (WithLp.toLp 2 (Aᵀ *ᵥ uOpt.ofLp) - lam)‖ ^ 2 =
          ∑ i : n, 1 / (2 * eps) *
            (max ((Aᵀ *ᵥ u.ofLp) i - lam i) 0 ^ 2 -
              max ((Aᵀ *ᵥ uOpt.ofLp) i - lam i) 0 ^ 2) := by
      simp only [EuclideanSpace.real_norm_sq_eq, posPart_apply, PiLp.sub_apply,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hlin_eq :
        dualObj A y lam eps uOpt - dualObj A y lam eps u =
          1 / 2 * (‖y - u‖ ^ 2 - ‖y - uOpt‖ ^ 2) +
            (1 / (2 * eps) * ‖posPart (WithLp.toLp 2 (Aᵀ *ᵥ u.ofLp) - lam)‖ ^ 2 -
              1 / (2 * eps) * ‖posPart (WithLp.toLp 2 (Aᵀ *ᵥ uOpt.ofLp) - lam)‖ ^ 2) := by
      simp only [dualObj_apply]
      ring
    rw [hlin_eq, hnorm_res, hadj, hpos_diff]
    simp only [Finset.sum_sub_distrib]
    ring
  have hsum_nonneg :
      0 ≤ ∑ i : n, (1 / (2 * eps) *
        (max ((Aᵀ *ᵥ u.ofLp) i - lam i) 0 ^ 2 - max ((Aᵀ *ᵥ uOpt.ofLp) i - lam i) 0 ^ 2) -
        xOpt i * ((Aᵀ *ᵥ u.ofLp) i - (Aᵀ *ᵥ uOpt.ofLp) i)) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hxi : xOpt i = 1 / eps * max ((Aᵀ *ᵥ uOpt.ofLp) i - lam i) 0 := by
      simpa using congr_fun (congrArg WithLp.ofLp hxOpt) i
    have hdiff_ab :
        ((Aᵀ *ᵥ u.ofLp) i - lam i) - ((Aᵀ *ᵥ uOpt.ofLp) i - lam i) =
          (Aᵀ *ᵥ u.ofLp) i - (Aᵀ *ᵥ uOpt.ofLp) i := by ring
    rw [hxi, ← hdiff_ab]
    exact scalar_posPart_convex_gap ((Aᵀ *ᵥ uOpt.ofLp) i - lam i)
      ((Aᵀ *ᵥ u.ofLp) i - lam i) eps heps
  change 1 / 2 * ‖u - uOpt‖ ^ 2 ≤ dualObj A y lam eps uOpt - dualObj A y lam eps u
  linarith

/-- GAP safe sphere radius `r_GAP(x, u) = √(2 (P(x) - D(u)))` (Ndiaye et al., 2016, Thm. 6). -/
def gapSafeRadius (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ n)
    (eps : ℝ) (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) : ℝ :=
  Real.sqrt (2 * dualityGap A y lam eps x u)

/-- Definitional equation for `gapSafeRadius`. -/
theorem gapSafeRadius_def (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) (lam : EuclideanSpace ℝ n)
    (eps : ℝ) (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    gapSafeRadius A y lam eps x u = Real.sqrt (2 * dualityGap A y lam eps x u) :=
  rfl

/-- GAP safe sphere inclusion (`ndiaye2016gap`, Thm. 6): for every primal feasible `x ≥ 0` and
every `u ∈ ℝ^m`, the dual maximizer `u⋆` belongs to `S(u, √(2 gap(x, u)))`. -/
theorem dualMaximizer_mem_gapSafeSphere (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ} (heps : 0 < eps)
    {x : EuclideanSpace ℝ n} (hx : 0 ≤ x) (u : EuclideanSpace ℝ m) :
    dualMaximizer A y lam eps ∈ safeSphere u (gapSafeRadius A y lam eps x u) := by
  rw [mem_safeSphere_iff, gapSafeRadius_def]
  have hconc := dualObj_sub_self_ge_half_norm_sq A y hlam heps u
  have hstrong := strong_duality A y hlam heps
  have hP := (isPrimalMinimizer_primalMinimizer A y hlam heps).2 x hx
  have hsq : ‖dualMaximizer A y lam eps - u‖ ^ 2 ≤ 2 * dualityGap A y lam eps x u := by
    rw [norm_sub_rev]
    simp only [dualityGap_apply]
    linarith
  exact Real.le_sqrt_of_sq_le hsq

end GapSafeSphere

/-! ### 4. Finite-time exact support identification -/

section FiniteTimeIdentification

variable {m n : Type*} [Fintype m] [Fintype n]

/-- If `x⋆(l) > 0`, `‖a_l‖₂ = 1`, `c^{(t)} → u⋆`, and `r^{(t)} → 0`, then coordinate `l` is
eventually identified by the safe relaxing test `l ∈ relaxedSet A lam (c t) (r t)`. -/
theorem eventually_mem_relaxedSet_of_pos (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ} (heps : 0 < eps)
    {l : n} (ha : ‖colAtom A l‖ = 1) (hx_pos : 0 < primalMinimizer A y lam eps l)
    {c : ℕ → EuclideanSpace ℝ m} {r : ℕ → ℝ}
    (hc : Tendsto c atTop (nhds (dualMaximizer A y lam eps)))
    (hr : Tendsto r atTop (nhds 0)) :
    ∀ᶠ t in atTop, l ∈ relaxedSet A lam (c t) (r t) := by
  have hideal : lam l < inner ℝ (colAtom A l) (dualMaximizer A y lam eps) :=
    (ideal_relaxing_test_iff A y hlam heps l).mpr hx_pos
  set delta : ℝ := (inner ℝ (colAtom A l) (dualMaximizer A y lam eps) - lam l) / 2
  have hdelta_pos : 0 < delta := by simp only [delta]; linarith
  have hc_ev : ∀ᶠ t in atTop, dist (c t) (dualMaximizer A y lam eps) < delta :=
    Metric.tendsto_nhds.mp hc delta hdelta_pos
  have hr_ev : ∀ᶠ t in atTop, dist (r t) 0 < delta :=
    Metric.tendsto_nhds.mp hr delta hdelta_pos
  filter_upwards [hc_ev, hr_ev] with t hct hrt
  rw [mem_relaxedSet_iff]
  rw [dist_eq_norm] at hct
  rw [Real.dist_eq, sub_zero] at hrt
  have hcs :
      inner ℝ (colAtom A l) (dualMaximizer A y lam eps - c t) ≤
        ‖colAtom A l‖ * ‖dualMaximizer A y lam eps - c t‖ :=
    real_inner_le_norm _ _
  rw [ha, one_mul, norm_sub_rev] at hcs
  have hinner_diff :
      inner ℝ (colAtom A l) (dualMaximizer A y lam eps) - inner ℝ (colAtom A l) (c t) =
        inner ℝ (colAtom A l) (dualMaximizer A y lam eps - c t) :=
    (inner_sub_right _ _ _).symm
  have hr_le : r t < delta := (abs_lt.mp hrt).2
  simp only [delta] at hct hr_le
  linarith

/-- If `⟪a_l, u⋆⟫ < λ_l` (strict complementary slackness at an inactive coordinate), `‖a_l‖₂ = 1`,
`c^{(t)} → u⋆`, and `r^{(t)} → 0`, then coordinate `l` is eventually identified by the safe
screening test `l ∈ screenedSet A lam (c t) (r t)`. -/
theorem eventually_mem_screenedSet_of_strict_compl (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (lam : EuclideanSpace ℝ n) (eps : ℝ) {l : n} (ha : ‖colAtom A l‖ = 1)
    (hstrict : inner ℝ (colAtom A l) (dualMaximizer A y lam eps) < lam l)
    {c : ℕ → EuclideanSpace ℝ m} {r : ℕ → ℝ}
    (hc : Tendsto c atTop (nhds (dualMaximizer A y lam eps)))
    (hr : Tendsto r atTop (nhds 0)) :
    ∀ᶠ t in atTop, l ∈ screenedSet A lam (c t) (r t) := by
  set delta : ℝ := (lam l - inner ℝ (colAtom A l) (dualMaximizer A y lam eps)) / 2
  have hdelta_pos : 0 < delta := by simp only [delta]; linarith
  have hc_ev : ∀ᶠ t in atTop, dist (c t) (dualMaximizer A y lam eps) < delta :=
    Metric.tendsto_nhds.mp hc delta hdelta_pos
  have hr_ev : ∀ᶠ t in atTop, dist (r t) 0 < delta :=
    Metric.tendsto_nhds.mp hr delta hdelta_pos
  filter_upwards [hc_ev, hr_ev] with t hct hrt
  rw [mem_screenedSet_iff]
  rw [dist_eq_norm] at hct
  rw [Real.dist_eq, sub_zero] at hrt
  have hcs :
      inner ℝ (colAtom A l) (c t - dualMaximizer A y lam eps) ≤
        ‖colAtom A l‖ * ‖c t - dualMaximizer A y lam eps‖ :=
    real_inner_le_norm _ _
  rw [ha, one_mul] at hcs
  have hinner_diff :
      inner ℝ (colAtom A l) (c t) - inner ℝ (colAtom A l) (dualMaximizer A y lam eps) =
        inner ℝ (colAtom A l) (c t - dualMaximizer A y lam eps) :=
    (inner_sub_right _ _ _).symm
  have hr_le : r t < delta := (abs_lt.mp hrt).2
  simp only [delta] at hct hr_le
  linarith

/-- Finite-time exact support identification (`sections/results.tex:41-43`): under unit-norm atoms,
safe spheres `u⋆ ∈ S(c^{(t)}, r^{(t)})` with `c^{(t)} → u⋆` and `r^{(t)} → 0`, and strict
complementary slackness `⟪a_l, u⋆⟫ ≠ λ_l`, there exists `T : ℕ` such that for all `t ≥ T`,
`J_t = activeSupport`, `I_t = activeSupportᶜ`, and `I_t ∪ J_t = Finset.univ`. -/
theorem eventually_exact_support_identification [DecidableEq n] (A : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) {lam : EuclideanSpace ℝ n} (hlam : 0 ≤ lam) {eps : ℝ}
    (heps : 0 < eps) (hunit : ∀ l : n, ‖colAtom A l‖ = 1)
    (hcompl : ∀ l : n, inner ℝ (colAtom A l) (dualMaximizer A y lam eps) ≠ lam l)
    {c : ℕ → EuclideanSpace ℝ m} {r : ℕ → ℝ}
    (hsafe : ∀ t : ℕ, dualMaximizer A y lam eps ∈ safeSphere (c t) (r t))
    (hc : Tendsto c atTop (nhds (dualMaximizer A y lam eps)))
    (hr : Tendsto r atTop (nhds 0)) :
    ∃ T : ℕ, ∀ t ≥ T,
      relaxedSet A lam (c t) (r t) = activeSupport A y lam eps ∧
        screenedSet A lam (c t) (r t) = (activeSupport A y lam eps)ᶜ ∧
        srIdentifiedSet (screenedSet A lam (c t) (r t)) (relaxedSet A lam (c t) (r t)) =
          Finset.univ := by
  have hall :
      ∀ᶠ t in atTop,
        srIdentifiedSet (screenedSet A lam (c t) (r t)) (relaxedSet A lam (c t) (r t)) =
          Finset.univ := by
    have hcoord :
        ∀ l : n, ∀ᶠ t in atTop,
          l ∈ srIdentifiedSet (screenedSet A lam (c t) (r t)) (relaxedSet A lam (c t) (r t)) := by
      intro l
      rcases lt_trichotomy (inner ℝ (colAtom A l) (dualMaximizer A y lam eps)) (lam l) with
        hlt | heq | hgt
      · filter_upwards
          [eventually_mem_screenedSet_of_strict_compl A y lam eps (hunit l) hlt hc hr] with t ht
        exact mem_srIdentifiedSet_iff.mpr (Or.inl ht)
      · exact (hcompl l heq).elim
      · have hx_pos : 0 < primalMinimizer A y lam eps l :=
          (ideal_relaxing_test_iff A y hlam heps l).mp hgt
        filter_upwards [eventually_mem_relaxedSet_of_pos A y hlam heps (hunit l) hx_pos hc hr] with
          t ht
        exact mem_srIdentifiedSet_iff.mpr (Or.inr ht)
    rw [← eventually_all] at hcoord
    filter_upwards [hcoord] with t ht
    ext l
    simp [ht l]
  rw [eventually_atTop] at hall
  obtain ⟨T, hT⟩ := hall
  refine ⟨T, fun t ht ↦ ?_⟩
  have hcov := hT t ht
  have hI := isSafeScreeningSet_screenedSet A y hlam heps hunit (hsafe t)
  have hJ := isSafeRelaxingSet_relaxedSet A y hlam heps hunit (hsafe t)
  have hact := activeSupport_eq_of_union_eq_univ A y lam eps hI hJ hcov
  exact ⟨hact.1, hact.2, hcov⟩

end FiniteTimeIdentification

end Papers.arxiv_2110_07281
