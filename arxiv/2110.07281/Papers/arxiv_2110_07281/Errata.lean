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

public import Papers.arxiv_2110_07281.AlgorithmAndGap

/-!
# Verified Source Discrepancy Counterexamples for `arXiv:2110.07281`

This module formalizes concrete, machine-checked counterexamples for the mathematical/typographical
discrepancies identified in `arXiv:2110.07281`:

1. **Sign error in Eq. `\label{eq:relaxing-relation-data-B}` (`sections/relaxing.tex:54`)**:
   The paper writes `b = -(A_Jᵀ A_J + ε I)⁻¹ (A_Jᵀ y - λ_J)` with an extraneous leading minus
   sign. On the 1-dimensional instance `A = [1]`, `y = [2]`, `λ = [1]`, `ε = 1`, `J = {0}`,
   the true minimizer is `x⋆ = [1/2] > 0`, `relaxVec A y lam eps J = [1/2] = x⋆_J`, while the
   negated expression `-(relaxVec A y lam eps J) = [-1/2]` is strictly negative and increases
   `primalObj` from `7/4` to `11/4`.
2. **Strict complementarity boundary in finite-time identification (`sections/results.tex:41-43`)**:
   When an inactive index `l` satisfies `⟪a_l, u⋆⟫ = λ_l` (boundary of complementary slackness)
   and `c^{(t)} = u⋆` with `r^{(t)} > 0` for all `t`, `l` never passes the screening test
   `⟪a_l, c^{(t)}⟫ + r^{(t)} ≤ λ_l` while `r^{(t)} > 0`.

## Main declarations

* `Papers.arxiv_2110_07281.erratum_relaxVec_sign_counterexample`: machine-checked witness
  disproving the negative-sign formula in `\label{eq:relaxing-relation-data-B}`.
* `Papers.arxiv_2110_07281.erratum_boundary_screening_counterexample`: machine-checked witness
  showing strict complementary slackness (or `r^{(t)} = 0`) is required for finite-time
  identification.
-/

@[expose] public section

noncomputable section

open Matrix Set

namespace Papers.arxiv_2110_07281

/-- Counterexample to the leading minus sign in Eq. `\label{eq:relaxing-relation-data-B}`
(`sections/relaxing.tex:54`): on `A = I₁`, `y = [2]`, `λ = [1]`, `ε = 1`, `J = {0}`, the unique
minimizer is `x⋆ = [1/2] > 0` and `relaxVec A y lam eps J = [1/2]`, whereas
`-(relaxVec A y lam eps J) = [-1/2] ≠ x⋆_J` and strictly worsens the primal objective. -/
theorem erratum_relaxVec_sign_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    let lam : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let eps : ℝ := 1
    let J : Finset (Fin 1) := Finset.univ
    IsSafeRelaxingSet A y lam eps J ∧
      restrictVec (primalMinimizer A y lam eps) J = relaxVec A y lam eps J ∧
      -(relaxVec A y lam eps J) ≠ restrictVec (primalMinimizer A y lam eps) J ∧
      primalObj A y lam eps (primalMinimizer A y lam eps) <
        primalObj A y lam eps (blockLift J ∅ (-(relaxVec A y lam eps J)) 0) := by
  intro A y lam eps J
  have hlam : 0 ≤ lam := fun i ↦ by fin_cases i; norm_num [lam]
  have heps : 0 < eps := by norm_num [eps]
  let xW : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
  let uW : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![3 / 2]
  have hkkt :
      IsPrimalMinimizer A y lam eps xW ∧ IsDualMaximizer A y lam eps uW := by
    rw [isPrimalMinimizer_and_isDualMaximizer_iff_kkt A y hlam heps]
    refine ⟨?_, ?_⟩
    · ext i; fin_cases i; norm_num [A, y, xW, uW]
    · ext i; fin_cases i; norm_num [A, lam, eps, xW, uW, posPart_apply]
  have hx_eq : primalMinimizer A y lam eps = xW :=
    ((eq_primalMinimizer_iff A y hlam heps).mp hkkt.1).symm
  have hJ : IsSafeRelaxingSet A y lam eps J := by
    intro j _
    fin_cases j
    rw [hx_eq]
    norm_num [xW]
  have hb_eq : restrictVec (primalMinimizer A y lam eps) J = relaxVec A y lam eps J :=
    (primalMinimizer_eq_relaxVec_of_compl_eq_empty A y hlam heps
      (isSafeScreeningSet_empty A y lam eps) hJ (by simp [srIdentifiedSet_def, J])).1
  have hb_val : relaxVec A y lam eps J ⟨0, Finset.mem_univ 0⟩ = 1 / 2 := by
    rw [← hb_eq, restrictVec_apply, hx_eq]
    norm_num [xW]
  have hne : -(relaxVec A y lam eps J) ≠ restrictVec (primalMinimizer A y lam eps) J := by
    intro h
    have h0 := congr_fun (congrArg WithLp.ofLp h) ⟨0, Finset.mem_univ 0⟩
    simp only [WithLp.ofLp_neg, Pi.neg_apply] at h0
    rw [hb_eq, hb_val] at h0
    linarith
  have hobj_opt : primalObj A y lam eps (primalMinimizer A y lam eps) = 7 / 4 := by
    rw [hx_eq, primalObj_eq_sum]
    simp only [Fin.sum_univ_one]
    norm_num [A, y, lam, eps, xW]
  have hobj_bad :
      primalObj A y lam eps (blockLift J ∅ (-(relaxVec A y lam eps J)) 0) = 11 / 4 := by
    rw [primalObj_eq_sum]
    have hbl0 : blockLift J ∅ (-(relaxVec A y lam eps J)) 0 0 = -(1 / 2) := by
      simp [J, hb_val]
    simp only [Fin.sum_univ_one]
    norm_num [A, y, lam, eps, hbl0]
  refine ⟨hJ, hb_eq, hne, ?_⟩
  linarith

/-- Boundary counterexample to unconditional finite-time identification
(`sections/results.tex:41-43`): on `A = I₁`, `y = [1]`, `λ = [1]`, `ε = 1`, we have `x⋆ = [0]`,
`u⋆ = [1]`, and `⟪a_0, u⋆⟫ = λ_0`. With `c^{(t)} = u⋆` and `r^{(t)} = 1 / (t + 1) > 0`,
`c^{(t)} → u⋆` and `r^{(t)} → 0`, yet `screenedSet` and `relaxedSet` remain empty for every
`t : ℕ`. -/
theorem erratum_boundary_screening_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let lam : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let eps : ℝ := 1
    let c : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ dualMaximizer A y lam eps
    let r : ℕ → ℝ := fun t ↦ 1 / ((t : ℝ) + 1)
    primalMinimizer A y lam eps = 0 ∧
      dualMaximizer A y lam eps = y ∧
      (∀ t : ℕ, dualMaximizer A y lam eps ∈ safeSphere (c t) (r t)) ∧
      (∀ t : ℕ, screenedSet A lam (c t) (r t) = ∅ ∧ relaxedSet A lam (c t) (r t) = ∅) := by
  intro A y lam eps c r
  have hlam : 0 ≤ lam := fun i ↦ by fin_cases i; norm_num [lam]
  have heps : 0 < eps := by norm_num [eps]
  have hle : ∀ i : Fin 1, (Aᵀ *ᵥ y.ofLp) i ≤ lam i := fun i ↦ by
    fin_cases i; norm_num [A, y, lam]
  obtain ⟨hx0, hu0⟩ := primalMinimizer_eq_zero_of_transpose_mulVec_le A y hlam heps hle
  refine ⟨hx0, hu0, fun t ↦ ?_, fun t ↦ ⟨?_, ?_⟩⟩
  · rw [mem_safeSphere_iff]
    simp only [c, sub_self, norm_zero, r]
    positivity
  · ext i
    fin_cases i
    simp only [mem_screenedSet_iff, Finset.notMem_empty, iff_false, not_le, c, hu0, r,
      Fin.zero_eta]
    have hinner : inner ℝ (colAtom A 0) y = 1 := by
      simp [A, y, colAtom_apply]
    have hlam0 : lam 0 = 1 := by norm_num [lam]
    have hr_pos : 0 < 1 / ((t : ℝ) + 1) := by positivity
    linarith
  · ext i
    fin_cases i
    simp only [mem_relaxedSet_iff, Finset.notMem_empty, iff_false, not_lt, c, hu0, r,
      Fin.zero_eta]
    have hinner : inner ℝ (colAtom A 0) y = 1 := by
      simp [A, y, colAtom_apply]
    have hlam0 : lam 0 = 1 := by norm_num [lam]
    have hr_pos : 0 < 1 / ((t : ℝ) + 1) := by positivity
    linarith

end Papers.arxiv_2110_07281
