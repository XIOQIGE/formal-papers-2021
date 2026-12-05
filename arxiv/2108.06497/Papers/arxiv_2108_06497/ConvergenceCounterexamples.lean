module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dutta, A. K. Das, R. Jana, "Bounded
   Homotopy Path Approach to Find the Solution of Linear Complementarity Problems",
   arXiv:2108.06497 (v2), https://arxiv.org/abs/2108.06497. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06497.MatrixPrelims
public import Papers.arxiv_2108_06497.RegularityAndBoundedness

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Counterexamples to Convergence for P₀ and Nondegenerate Matrices

This module formalizes explicit counterexamples (under all standing and local regularity
hypotheses of `exists_limit_point_limitingSystem`) refuting two claimed global convergence theorems
in Section 3 of Dutta, Das, and Jana (`arXiv:2108.06497` v2):

1. **Counterexample to the `P₀`-matrix convergence theorem (`homotopy.tex:468-473`)**:
   With `p0CounterexampleA = !![0, -1; 0, 0]` (`IsP0Matrix`) and `p0CounterexampleQ = ![1, 1]`,
   the unique `LCP(q, A)` solution is `0`. Every initial point `y₀` in the open `ℓ∞`-box
   `p0CounterexampleBox` of radius `1 / 8` around `(![3, 3 / 4], ![1, 1], ![1, 1])` lies in
   `extendedFeasibleSet`, and no point `(y, λ) ∈ homotopyZeroSet` crosses the hyperplane
   `y.1 0 = 3 / 2` (`p0Counterexample_barrier`). Density of regular starting points yields a
   regular `y₀` whose maximal homotopy trajectory accumulates at a limiting solution `yBar` with
   `3 / 2 ≤ yBar.1 0`, hence `¬ IsLCPSol` (`p0_limiting_counterexample_exists`,
   `not_forall_isP0Matrix_limiting_isLCPSol`).

2. **Counterexample to the nondegenerate-matrix convergence theorem (`homotopy.tex:481-537`)**:
   With `nondegCounterexampleA = !![1, 2; 2, 1]` (`IsNondegenerate`) and
   `nondegCounterexampleQ = ![-2, 0]`, every `LCP(q, A)` solution satisfies `2 ≤ x 0`. Every
   initial point `y₀` in the open `ℓ∞`-box `nondegCounterexampleBox` of radius `1 / 64` around
   `(![1 / 4, 2], ![1 / 16, 1 / 16], ![1 / 16, 1 / 16])` lies in `extendedFeasibleSet`, and no
   point `(y, λ) ∈ homotopyZeroSet` crosses `y.1 0 = 1 / 2` (`nondegCounterexample_barrier`).
   Density of regular starting points yields a regular `y₀` whose maximal trajectory accumulates at
   a limiting solution `yBar` with `yBar.1 0 ≤ 1 / 2`, hence `¬ IsLCPSol`
   (`nondeg_limiting_counterexample_exists`, `not_forall_isNondegenerate_limiting_isLCPSol`).

## Main declarations

- `Papers.arxiv_2108_06497.p0CounterexampleA`, `Papers.arxiv_2108_06497.p0CounterexampleQ`,
  `Papers.arxiv_2108_06497.p0CounterexampleA_isP0Matrix`,
  `Papers.arxiv_2108_06497.p0Counterexample_zero_isLCPSol`,
  `Papers.arxiv_2108_06497.p0Counterexample_unique_lcp`,
  `Papers.arxiv_2108_06497.p0CounterexampleBox`,
  `Papers.arxiv_2108_06497.mem_p0CounterexampleBox`,
  `Papers.arxiv_2108_06497.p0CounterexampleBox_eq_ball`,
  `Papers.arxiv_2108_06497.isOpen_p0CounterexampleBox`,
  `Papers.arxiv_2108_06497.p0CounterexampleBox_subset_extendedFeasibleSet`,
  `Papers.arxiv_2108_06497.p0Counterexample_barrier`,
  `Papers.arxiv_2108_06497.p0_limiting_counterexample_exists`,
  `Papers.arxiv_2108_06497.not_forall_isP0Matrix_limiting_isLCPSol`.
- `Papers.arxiv_2108_06497.nondegCounterexampleA`,
  `Papers.arxiv_2108_06497.nondegCounterexampleQ`,
  `Papers.arxiv_2108_06497.nondegCounterexampleA_isNondegenerate`,
  `Papers.arxiv_2108_06497.nondegCounterexample_sol_isLCPSol`,
  `Papers.arxiv_2108_06497.nondegCounterexample_lcp_ge_two`,
  `Papers.arxiv_2108_06497.nondegCounterexampleBox`,
  `Papers.arxiv_2108_06497.mem_nondegCounterexampleBox`,
  `Papers.arxiv_2108_06497.nondegCounterexampleBox_eq_ball`,
  `Papers.arxiv_2108_06497.isOpen_nondegCounterexampleBox`,
  `Papers.arxiv_2108_06497.nondegCounterexampleBox_subset_extendedFeasibleSet`,
  `Papers.arxiv_2108_06497.nondegCounterexample_barrier`,
  `Papers.arxiv_2108_06497.nondeg_limiting_counterexample_exists`,
  `Papers.arxiv_2108_06497.not_forall_isNondegenerate_limiting_isLCPSol`.

## Source correspondence

Read against `homotopy.tex` (v2):

- `P₀`-matrix convergence claim (`homotopy.tex:468-473`): refuted by
  `p0_limiting_counterexample_exists` and `not_forall_isP0Matrix_limiting_isLCPSol`.
- Nondegenerate-matrix convergence claim (`homotopy.tex:481-537`): refuted by
  `nondeg_limiting_counterexample_exists` and `not_forall_isNondegenerate_limiting_isLCPSol`.
-/

public section

namespace Papers.arxiv_2108_06497

open Filter Matrix Set Topology
open scoped Topology

/-! ### Private trapping and finite-set helpers -/

section Helpers

private lemma finset_fin_two_cases (s : Finset (Fin 2)) :
    s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = Finset.univ := by
  fin_cases s <;> decide

private lemma trap_above_of_barrier {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y₀ : ExtPoint n} {φ : ExtPoint n → ℝ} (hφ : Continuous φ) {c : ℝ} (hc : c < φ y₀)
    (hbarrier : ∀ (y : ExtPoint n) (lam : ℝ), (y, lam) ∈ homotopyZeroSet A q y₀ → φ y ≠ c)
    {sMax : WithTop ℝ} {γ : ℝ → ExtPoint n × ℝ} {yBar : ExtPoint n}
    (hsMax : 0 < sMax) (hγ0 : γ 0 = (y₀, 1))
    (hγ_props : ∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < sMax →
      γ s ∈ extendedFeasibleSet A q ×ˢ Ioc (0 : ℝ) 1 ∧
      kktHomotopy A q y₀ (γ s).1 (γ s).2 = 0 ∧
      DifferentiableAt ℝ γ s ∧
      Real.sqrt ((∑ i : Fin n, ((deriv γ s).1.1 i) ^ 2) +
        (∑ i : Fin n, ((deriv γ s).1.2.1 i) ^ 2) +
        (∑ i : Fin n, ((deriv γ s).1.2.2 i) ^ 2) +
        (deriv γ s).2 ^ 2) = 1)
    (hcl_fin : ∀ b : ℝ, sMax = (b : WithTop ℝ) → MapClusterPt (yBar, (0 : ℝ)) (𝓝[<] b) γ)
    (hcl_top : sMax = ⊤ → MapClusterPt (yBar, (0 : ℝ)) Filter.atTop γ) :
    c ≤ φ yBar := by
  have hγ_above : ∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < sMax → c < φ (γ s).1 := by
    intro s hs0 hsMax_s
    by_contra hle
    push Not at hle
    let f : ℝ → ℝ := fun t ↦ φ (γ t).1
    have hf0 : c ≤ f 0 := by simpa [f, hγ0] using hc.le
    have hcont : ContinuousOn f (Icc 0 s) := by
      intro t ht
      have ht_max : (t : WithTop ℝ) < sMax :=
        lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht.2) hsMax_s
      have hdiff := (hγ_props t ht.1 ht_max).2.2.1
      have hcomp : ContinuousAt f t :=
        (hφ.continuousAt.comp continuous_fst.continuousAt).comp hdiff.continuousAt
      exact hcomp.continuousWithinAt
    obtain ⟨t, ht_mem, hft⟩ := intermediate_value_Icc' hs0 hcont ⟨hle, hf0⟩
    have ht_max : (t : WithTop ℝ) < sMax :=
      lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht_mem.2) hsMax_s
    have hprops := hγ_props t ht_mem.1 ht_max
    have hmem : ((γ t).1, (γ t).2) ∈ homotopyZeroSet A q y₀ :=
      mem_homotopyZeroSet.mpr ⟨hprops.1.1, hprops.1.2, hprops.2.1⟩
    exact hbarrier (γ t).1 (γ t).2 hmem hft
  let S : Set (ExtPoint n × ℝ) := {p | c ≤ φ p.1}
  have hS_closed : IsClosed S := isClosed_Ici.preimage (hφ.comp continuous_fst)
  cases hsMax_case : sMax with
  | top =>
    have hcl := hcl_top hsMax_case
    refine hS_closed.mem_of_mapClusterPt hcl ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with s hs0
    exact (hγ_above s hs0 (hsMax_case ▸ WithTop.coe_lt_top s)).le
  | coe b =>
    have hb_pos : 0 < b := by
      rw [hsMax_case] at hsMax
      exact WithTop.coe_pos.mp hsMax
    have hcl := hcl_fin b hsMax_case
    refine hS_closed.mem_of_mapClusterPt hcl ?_
    filter_upwards [Ico_mem_nhdsLT hb_pos] with s hs
    exact (hγ_above s hs.1 (hsMax_case ▸ WithTop.coe_lt_coe.mpr hs.2)).le

private lemma exists_regular_in_open_box {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {B : Set (ExtPoint n)} (hB_open : IsOpen B) (hB_sub : B ⊆ extendedFeasibleSet A q)
    {yStar : ExtPoint n} (hyStar : yStar ∈ B) :
    ∃ y₀ ∈ B, y₀ ∈ extendedFeasibleSet A q ∧
      ∀ p ∈ extendedFeasibleSet A q ×ˢ Ioi (0 : ℝ),
        kktHomotopy A q y₀ p.1 p.2 = 0 →
          Function.Surjective
            (fderiv ℝ (fun p' : ExtPoint n × ℝ ↦ kktHomotopy A q y₀ p'.1 p'.2) p) := by
  have hclo := dense_isRegularValue_kktHomotopy A q (hB_sub hyStar)
  rw [mem_closure_iff_nhds] at hclo
  obtain ⟨y₀, hy₀_B, hy₀_feas, hreg⟩ := hclo B (hB_open.mem_nhds hyStar)
  exact ⟨y₀, hy₀_B, hy₀_feas, hreg⟩

end Helpers

/-! ### Part 1: Counterexample to the `P₀`-matrix convergence theorem -/

section P0Counterexample

/-- Two-by-two `P₀`-matrix `A = !![0, -1; 0, 0]` refuting the `P₀`-matrix convergence claim. -/
def p0CounterexampleA : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 0, 0]

/-- Right-hand side `q = ![1, 1]` paired with `p0CounterexampleA`. -/
def p0CounterexampleQ : Fin 2 → ℝ := ![1, 1]

/-- `p0CounterexampleA` is a `P₀`-matrix (all principal minors are nonnegative). -/
theorem p0CounterexampleA_isP0Matrix : p0CounterexampleA.IsP0Matrix := by
  rw [Matrix.isP0Matrix_iff]
  intro s
  rcases finset_fin_two_cases s with rfl | rfl | rfl | rfl
  · simp
  · rw [principalMinor_singleton]; norm_num [p0CounterexampleA]
  · rw [principalMinor_singleton]; norm_num [p0CounterexampleA]
  · rw [principalMinor_univ, det_fin_two]; norm_num [p0CounterexampleA]

/-- The zero vector solves `LCP(p0CounterexampleQ, p0CounterexampleA)`. -/
theorem p0Counterexample_zero_isLCPSol :
    IsLCPSol p0CounterexampleA p0CounterexampleQ 0 := by
  rw [isLCPSol_iff]
  refine ⟨fun i ↦ by simp, fun i ↦ ?_, fun i ↦ by simp⟩
  fin_cases i <;> simp [p0CounterexampleQ]

/-- Every solution of `LCP(p0CounterexampleQ, p0CounterexampleA)` equals `0`. -/
theorem p0Counterexample_unique_lcp :
    ∀ x, IsLCPSol p0CounterexampleA p0CounterexampleQ x → x = 0 := by
  intro x hx
  obtain ⟨_, _, hcomp⟩ := isLCPSol_iff.mp hx
  have hcomp0 := hcomp 0
  have hcomp1 := hcomp 1
  simp only [Fin.sum_univ_two, mulVec, dotProduct, p0CounterexampleA, p0CounterexampleQ,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply] at hcomp0 hcomp1
  have hx1 : x 1 = 0 := by linarith only [hcomp1]
  have hx0 : x 0 = 0 := by nlinarith only [hcomp0, hx1]
  ext i
  fin_cases i <;> simp [hx0, hx1]

/-- Open `ℓ∞`-box of radius `1 / 8` around `(![3, 3 / 4], ![1, 1], ![1, 1])`. -/
def p0CounterexampleBox : Set (ExtPoint 2) :=
  {y | y.1 0 ∈ Ioo (23 / 8 : ℝ) (25 / 8) ∧
    y.1 1 ∈ Ioo (5 / 8 : ℝ) (7 / 8) ∧
    (∀ i : Fin 2, y.2.1 i ∈ Ioo (7 / 8 : ℝ) (9 / 8)) ∧
    (∀ i : Fin 2, y.2.2 i ∈ Ioo (7 / 8 : ℝ) (9 / 8))}

/-- Coordinate characterization of membership in `p0CounterexampleBox`. -/
theorem mem_p0CounterexampleBox {y : ExtPoint 2} :
    y ∈ p0CounterexampleBox ↔
      y.1 0 ∈ Ioo (23 / 8 : ℝ) (25 / 8) ∧
      y.1 1 ∈ Ioo (5 / 8 : ℝ) (7 / 8) ∧
      (∀ i : Fin 2, y.2.1 i ∈ Ioo (7 / 8 : ℝ) (9 / 8)) ∧
      (∀ i : Fin 2, y.2.2 i ∈ Ioo (7 / 8 : ℝ) (9 / 8)) :=
  Iff.rfl

/-- `p0CounterexampleBox` equals the open `ℓ∞`-ball of radius `1 / 8` around
`(![3, 3 / 4], ![1, 1], ![1, 1])`. -/
theorem p0CounterexampleBox_eq_ball :
    p0CounterexampleBox =
      Metric.ball ((![3, 3 / 4], ![1, 1], ![1, 1]) : ExtPoint 2) (1 / 8) := by
  ext y
  rw [mem_p0CounterexampleBox, Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff,
    dist_pi_lt_iff (by norm_num), dist_pi_lt_iff (by norm_num), dist_pi_lt_iff (by norm_num)]
  simp only [Fin.forall_fin_two, Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one, abs_lt,
    mem_Ioo]
  constructor
  · rintro ⟨⟨hx0_lo, hx0_hi⟩, ⟨hx1_lo, hx1_hi⟩, ⟨hz10, hz11⟩, ⟨hz20, hz21⟩⟩
    exact ⟨⟨⟨by linarith only [hx0_lo], by linarith only [hx0_hi]⟩,
        ⟨by linarith only [hx1_lo], by linarith only [hx1_hi]⟩⟩,
      ⟨⟨⟨by linarith only [hz10.1], by linarith only [hz10.2]⟩,
        ⟨by linarith only [hz11.1], by linarith only [hz11.2]⟩⟩,
       ⟨⟨by linarith only [hz20.1], by linarith only [hz20.2]⟩,
        ⟨by linarith only [hz21.1], by linarith only [hz21.2]⟩⟩⟩⟩
  · rintro ⟨⟨⟨hx0_lo, hx0_hi⟩, ⟨hx1_lo, hx1_hi⟩⟩, ⟨⟨hz10, hz11⟩, ⟨hz20, hz21⟩⟩⟩
    exact ⟨⟨by linarith only [hx0_lo], by linarith only [hx0_hi]⟩,
      ⟨by linarith only [hx1_lo], by linarith only [hx1_hi]⟩,
      ⟨⟨by linarith only [hz10.1], by linarith only [hz10.2]⟩,
        ⟨by linarith only [hz11.1], by linarith only [hz11.2]⟩⟩,
      ⟨⟨by linarith only [hz20.1], by linarith only [hz20.2]⟩,
        ⟨by linarith only [hz21.1], by linarith only [hz21.2]⟩⟩⟩

/-- `p0CounterexampleBox` is open in `ExtPoint 2`. -/
theorem isOpen_p0CounterexampleBox : IsOpen p0CounterexampleBox := by
  rw [p0CounterexampleBox_eq_ball]
  exact Metric.isOpen_ball

private theorem p0CounterexampleCenter_mem_box :
    ((![3, 3 / 4], ![1, 1], ![1, 1]) : ExtPoint 2) ∈ p0CounterexampleBox := by
  rw [mem_p0CounterexampleBox]
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    fin_cases i <;> norm_num

/-- Every point of `p0CounterexampleBox` belongs to `extendedFeasibleSet`. -/
theorem p0CounterexampleBox_subset_extendedFeasibleSet :
    p0CounterexampleBox ⊆ extendedFeasibleSet p0CounterexampleA p0CounterexampleQ := by
  intro y hy
  rw [mem_p0CounterexampleBox] at hy
  obtain ⟨hx0, hx1, hz1, hz2⟩ := hy
  rw [mem_extendedFeasibleSet, mem_feasibleSet]
  refine ⟨⟨?_, ?_⟩, fun i ↦ by linarith only [(hz1 i).1], fun i ↦ by linarith only [(hz2 i).1]⟩
  · rw [Fin.forall_fin_two]
    exact ⟨by linarith only [hx0.1], by linarith only [hx1.1]⟩
  · rw [Fin.forall_fin_two]
    simp only [Fin.sum_univ_two, mulVec, dotProduct, p0CounterexampleA, p0CounterexampleQ,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply]
    exact ⟨by linarith only [hx1.2], by norm_num⟩

private lemma p0_homotopy_eqns {y₀ y : ExtPoint 2} {lam : ℝ}
    (hzero : kktHomotopy p0CounterexampleA p0CounterexampleQ y₀ y lam = 0) :
    ((1 - lam) * (1 - y.1 1 - y.2.1 0) + lam * (y.1 0 - y₀.1 0) = 0) ∧
    ((1 - lam) * (1 - y.1 0 - y.2.1 1 + y.2.2 0) + lam * (y.1 1 - y₀.1 1) = 0) ∧
    (y.2.1 0 * y.1 0 = lam * (y₀.2.1 0 * y₀.1 0)) ∧
    (y.2.2 0 * (1 - y.1 1) = lam * (y₀.2.2 0 * (1 - y₀.1 1))) := by
  have hf0 := congrFun (congrArg Prod.fst hzero) 0
  have hf1 := congrFun (congrArg Prod.fst hzero) 1
  have hs0 := congrFun (congrArg (fun p : ExtPoint 2 ↦ p.2.1) hzero) 0
  have ht0 := congrFun (congrArg (fun p : ExtPoint 2 ↦ p.2.2) hzero) 0
  simp only [kktHomotopy_fst_apply, kktHomotopy_snd_fst_apply, kktHomotopy_snd_snd_apply,
    Fin.sum_univ_two, mulVec, dotProduct, p0CounterexampleA, p0CounterexampleQ,
    Matrix.transpose_apply, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.add_apply, Pi.sub_apply, Prod.fst_zero, Prod.snd_zero,
    Pi.zero_apply] at hf0 hf1 hs0 ht0
  exact ⟨by linarith only [hf0], by linarith only [hf1], by linarith only [hs0],
    by linarith only [ht0]⟩

private lemma p0_barrier_scalar
    {x₀₀ x₀₁ z₁₀₀ z₂₀₀ x₁ z₁₀ z₁₁ z₂₀ lam : ℝ}
    (hx₀₀_lo : 23 / 8 < x₀₀) (hx₀₁_lo : 5 / 8 < x₀₁) (hx₀₁_hi : x₀₁ < 7 / 8)
    (hz₁₀₀_lo : 7 / 8 < z₁₀₀) (hz₂₀₀_hi : z₂₀₀ < 9 / 8)
    (hx₁_hi : x₁ < 1) (hz₁₀_pos : 0 < z₁₀) (hz₁₁_pos : 0 < z₁₁) (hz₂₀_pos : 0 < z₂₀)
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    (hF1 : (1 - lam) * (1 - x₁ - z₁₀) + lam * (3 / 2 - x₀₀) = 0)
    (hF2 : (1 - lam) * (1 - 3 / 2 - z₁₁ + z₂₀) + lam * (x₁ - x₀₁) = 0)
    (hz₁₀_eq : z₁₀ * (3 / 2) = lam * (z₁₀₀ * x₀₀))
    (hz₂₀_eq : z₂₀ * (1 - x₁) = lam * (z₂₀₀ * (1 - x₀₁))) :
    False := by
  have h1sub_pos : 0 < 1 - lam := sub_pos.mpr hlam_lt
  have ha₁_gt : (161 / 64 : ℝ) < z₁₀₀ * x₀₀ := by
    have hx_le : (23 / 8 : ℝ) ≤ x₀₀ := hx₀₀_lo.le
    have hz_nn : (0 : ℝ) ≤ z₁₀₀ := by linarith only [hz₁₀₀_lo]
    have h := mul_lt_mul hz₁₀₀_lo hx_le (by norm_num) hz_nn
    linarith only [h]
  have hb₁_lt : z₂₀₀ * (1 - x₀₁) < 27 / 64 := by
    have h1 : 1 - x₀₁ ≤ 3 / 8 := by linarith only [hx₀₁_lo]
    have h2 : 0 < 1 - x₀₁ := by linarith only [hx₀₁_hi]
    have h := mul_lt_mul hz₂₀₀_hi h1 h2 (by norm_num)
    linarith only [h]
  have hprod1 : (1 - lam) * (lam * (161 / 64)) < (1 - lam) * ((3 / 2 : ℝ) * z₁₀) := by
    rw [show (3 / 2 : ℝ) * z₁₀ = lam * (z₁₀₀ * x₀₀) by linarith only [hz₁₀_eq]]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ha₁_gt hlam_pos) h1sub_pos
  have hprod2 : (1 - lam) * (lam * (11 / 8)) < lam * (x₀₀ - 3 / 2) := by
    have hdiff : (11 / 8 : ℝ) < x₀₀ - 3 / 2 := by linarith only [hx₀₀_lo]
    have h1 : lam * (11 / 8) < lam * (x₀₀ - 3 / 2) := mul_lt_mul_of_pos_left hdiff hlam_pos
    have h2 : (1 - lam) * (lam * (11 / 8)) < 1 * (lam * (11 / 8)) :=
      mul_lt_mul_of_pos_right (by linarith only [hlam_pos]) (by positivity)
    linarith only [h1, h2]
  have hlb_w0 : (1 - lam) * ((293 / 96 : ℝ) * lam) < (1 - lam) * (1 - x₁) := by
    linarith only [hF1, hprod1, hprod2]
  have hw0_lb : (293 / 96 : ℝ) * lam < 1 - x₁ := lt_of_mul_lt_mul_left hlb_w0 h1sub_pos.le
  have hz20_mul : (293 / 96 : ℝ) * lam * z₂₀ < lam * (z₂₀₀ * (1 - x₀₁)) := by
    have h := mul_lt_mul_of_pos_right hw0_lb hz₂₀_pos
    linarith only [h, hz₂₀_eq]
  have hz20_ub_b1 : (293 / 96 : ℝ) * z₂₀ < z₂₀₀ * (1 - x₀₁) :=
    lt_of_mul_lt_mul_left (by linarith only [hz20_mul]) hlam_pos.le
  have hz20_ub : z₂₀ < 81 / 586 := by linarith only [hz20_ub_b1, hb₁_lt]
  rcases le_or_gt x₁ x₀₁ with hle | hgt
  · have ht1 : (1 - lam) * (-1 / 2 - z₁₁ + z₂₀) < 0 :=
      mul_neg_of_pos_of_neg h1sub_pos (by linarith only [hz₁₁_pos, hz20_ub])
    have ht2 : lam * (x₁ - x₀₁) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hlam_pos.le (by linarith only [hle])
    linarith only [hF2, ht1, ht2]
  · have hleft : lam * (11 / 8) < lam * (x₀₀ - 3 / 2) :=
      mul_lt_mul_of_pos_left (by linarith only [hx₀₀_lo]) hlam_pos
    have hwx : 1 - x₁ < 3 / 8 := by linarith only [hx₀₁_lo, hgt]
    have hright : (1 - lam) * (1 - x₁) < (1 - lam) * (3 / 8) :=
      mul_lt_mul_of_pos_left hwx h1sub_pos
    have hpos_z : 0 < (1 - lam) * z₁₀ := mul_pos h1sub_pos hz₁₀_pos
    have hlam_ratio : 11 * lam < 3 * (1 - lam) := by linarith only [hF1, hleft, hright, hpos_z]
    have hdx : 0 < x₁ - x₀₁ := sub_pos.mpr hgt
    have hdx_ub : x₁ - x₀₁ < 3 / 8 := by linarith only [hx₀₁_lo, hx₁_hi]
    have h1 : 11 * (lam * (x₁ - x₀₁)) < 3 * (1 - lam) * (x₁ - x₀₁) := by
      have h := mul_lt_mul_of_pos_right hlam_ratio hdx
      linarith only [h]
    have h2 : 3 * (1 - lam) * (x₁ - x₀₁) < 3 * (1 - lam) * (3 / 8) :=
      mul_lt_mul_of_pos_left hdx_ub (mul_pos (by norm_num) h1sub_pos)
    have ht2 : lam * (x₁ - x₀₁) < (9 / 88 : ℝ) * (1 - lam) := by linarith only [h1, h2]
    have hinner : -1 / 2 - z₁₁ + z₂₀ < -106 / 293 := by linarith only [hz₁₁_pos, hz20_ub]
    have ht1 : (1 - lam) * (-1 / 2 - z₁₁ + z₂₀) < (1 - lam) * (-106 / 293) :=
      mul_lt_mul_of_pos_left hinner h1sub_pos
    have hneg : (1 - lam) * (-106 / 293 + 9 / 88) < 0 :=
      mul_neg_of_pos_of_neg h1sub_pos (by norm_num)
    linarith only [hF2, ht1, ht2, hneg]

/-- Barrier lemma for the `P₀`-matrix counterexample: for any `y₀ ∈ p0CounterexampleBox`, no point
`(y, lam) ∈ homotopyZeroSet p0CounterexampleA p0CounterexampleQ y₀` lies on `y.1 0 = 3 / 2`. -/
theorem p0Counterexample_barrier {y₀ : ExtPoint 2} (hy₀ : y₀ ∈ p0CounterexampleBox)
    {y : ExtPoint 2} {lam : ℝ}
    (hp : (y, lam) ∈ homotopyZeroSet p0CounterexampleA p0CounterexampleQ y₀) :
    y.1 0 ≠ 3 / 2 := by
  intro hx0_eq
  rw [mem_homotopyZeroSet] at hp
  obtain ⟨hy_ext, hlam_mem, hzero⟩ := hp
  have hy₀_feas := p0CounterexampleBox_subset_extendedFeasibleSet hy₀
  rcases eq_or_lt_of_le hlam_mem.2 with rfl | hlam_lt
  · have hy_eq := (kktHomotopy_one_eq_zero_iff hy₀_feas y).mp hzero
    rw [mem_p0CounterexampleBox] at hy₀
    rw [hy_eq] at hx0_eq
    linarith only [hx0_eq, hy₀.1.1]
  obtain ⟨hfeas, hz1_pos, hz2_pos⟩ := mem_extendedFeasibleSet.mp hy_ext
  obtain ⟨_, hw_pos⟩ := mem_feasibleSet.mp hfeas
  have hw0 : 0 < 1 - y.1 1 := by
    have h := hw_pos 0
    simp only [Fin.sum_univ_two, mulVec, dotProduct, p0CounterexampleA, p0CounterexampleQ,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply] at h
    linarith only [h]
  rw [mem_p0CounterexampleBox] at hy₀
  obtain ⟨hy₀_x0, hy₀_x1, hy₀_z1, hy₀_z2⟩ := hy₀
  obtain ⟨hF1, hF2, hz10_eq, hz20_eq⟩ := p0_homotopy_eqns hzero
  rw [hx0_eq] at hF1 hF2 hz10_eq
  exact p0_barrier_scalar hy₀_x0.1 hy₀_x1.1 hy₀_x1.2 (hy₀_z1 0).1 (hy₀_z2 0).2
    (by linarith only [hw0]) (hz1_pos 0) (hz1_pos 1) (hz2_pos 0) hlam_mem.1 hlam_lt
    hF1 hF2 hz10_eq hz20_eq

/-- Non-vacuous witness refuting the `P₀`-matrix convergence theorem under all standing and
regularity hypotheses of `exists_limit_point_limitingSystem`. -/
theorem p0_limiting_counterexample_exists :
    ∃ y₀ ∈ extendedFeasibleSet p0CounterexampleA p0CounterexampleQ,
      (∀ p ∈ extendedFeasibleSet p0CounterexampleA p0CounterexampleQ ×ˢ Ioi (0 : ℝ),
        kktHomotopy p0CounterexampleA p0CounterexampleQ y₀ p.1 p.2 = 0 →
          Function.Surjective
            (fderiv ℝ (fun p' : ExtPoint 2 × ℝ ↦
              kktHomotopy p0CounterexampleA p0CounterexampleQ y₀ p'.1 p'.2) p)) ∧
      ∃ (sMax : WithTop ℝ) (γ : ℝ → ExtPoint 2 × ℝ) (yBar : ExtPoint 2),
        0 < sMax ∧
        γ 0 = (y₀, 1) ∧
        (∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < sMax →
          γ s ∈ extendedFeasibleSet p0CounterexampleA p0CounterexampleQ ×ˢ Ioc (0 : ℝ) 1 ∧
          kktHomotopy p0CounterexampleA p0CounterexampleQ y₀ (γ s).1 (γ s).2 = 0 ∧
          DifferentiableAt ℝ γ s ∧
          Real.sqrt ((∑ i : Fin 2, ((deriv γ s).1.1 i) ^ 2) +
            (∑ i : Fin 2, ((deriv γ s).1.2.1 i) ^ 2) +
            (∑ i : Fin 2, ((deriv γ s).1.2.2 i) ^ 2) +
            (deriv γ s).2 ^ 2) = 1) ∧
        (deriv γ 0).2 < 0 ∧
        Set.InjOn γ {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < sMax} ∧
        yBar ∈ clExtendedFeasibleSet p0CounterexampleA p0CounterexampleQ ∧
        limitingSystem p0CounterexampleA p0CounterexampleQ yBar ∧
        (∀ b : ℝ, sMax = (b : WithTop ℝ) → MapClusterPt (yBar, (0 : ℝ)) (𝓝[<] b) γ) ∧
        (sMax = ⊤ → MapClusterPt (yBar, (0 : ℝ)) Filter.atTop γ) ∧
        ¬ IsLCPSol p0CounterexampleA p0CounterexampleQ yBar.1 := by
  obtain ⟨y₀, hy₀_box, hy₀_feas, hreg⟩ := exists_regular_in_open_box
    isOpen_p0CounterexampleBox p0CounterexampleBox_subset_extendedFeasibleSet
    p0CounterexampleCenter_mem_box
  obtain ⟨sMax, γ, yBar, hsMax, hγ0, hγ_props, hderiv0, hinj, hyBar_cl, hlim, hcl_fin, hcl_top,
    _, _⟩ :=
    exists_limit_point_limitingSystem hy₀_feas hreg
  have hyBar_ge : (3 / 2 : ℝ) ≤ yBar.1 0 := by
    have hy₀_above : (3 / 2 : ℝ) < y₀.1 0 := by
      rw [mem_p0CounterexampleBox] at hy₀_box
      linarith only [hy₀_box.1.1]
    exact trap_above_of_barrier (φ := fun y : ExtPoint 2 ↦ y.1 0)
      ((continuous_apply 0).comp continuous_fst) hy₀_above
      (fun y lam hp ↦ p0Counterexample_barrier hy₀_box hp)
      hsMax hγ0 hγ_props hcl_fin hcl_top
  have hnot_sol : ¬ IsLCPSol p0CounterexampleA p0CounterexampleQ yBar.1 := by
    intro hsol
    have hyBar0 := p0Counterexample_unique_lcp yBar.1 hsol
    have h0 : yBar.1 0 = 0 := congrFun hyBar0 0
    linarith only [hyBar_ge, h0]
  exact ⟨y₀, hy₀_feas, hreg, sMax, γ, yBar, hsMax, hγ0, hγ_props, hderiv0, hinj,
    hyBar_cl, hlim, hcl_fin, hcl_top, hnot_sol⟩

/-- Formal disproof of the claimed `P₀`-matrix convergence theorem under all standing and
regularity hypotheses. -/
theorem not_forall_isP0Matrix_limiting_isLCPSol :
    ¬ (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) (y₀ : ExtPoint n),
      A.IsP0Matrix →
      y₀ ∈ extendedFeasibleSet A q →
      (∀ p ∈ extendedFeasibleSet A q ×ˢ Ioi (0 : ℝ),
        kktHomotopy A q y₀ p.1 p.2 = 0 →
          Function.Surjective
            (fderiv ℝ (fun p' : ExtPoint n × ℝ ↦ kktHomotopy A q y₀ p'.1 p'.2) p)) →
      ∀ (sMax : WithTop ℝ) (γ : ℝ → ExtPoint n × ℝ) (yBar : ExtPoint n),
        0 < sMax →
        γ 0 = (y₀, 1) →
        (∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < sMax →
          γ s ∈ extendedFeasibleSet A q ×ˢ Ioc (0 : ℝ) 1 ∧
          kktHomotopy A q y₀ (γ s).1 (γ s).2 = 0 ∧
          DifferentiableAt ℝ γ s ∧
          Real.sqrt ((∑ i : Fin n, ((deriv γ s).1.1 i) ^ 2) +
            (∑ i : Fin n, ((deriv γ s).1.2.1 i) ^ 2) +
            (∑ i : Fin n, ((deriv γ s).1.2.2 i) ^ 2) +
            (deriv γ s).2 ^ 2) = 1) →
        (deriv γ 0).2 < 0 →
        Set.InjOn γ {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < sMax} →
        yBar ∈ clExtendedFeasibleSet A q →
        limitingSystem A q yBar →
        (∀ b : ℝ, sMax = (b : WithTop ℝ) → MapClusterPt (yBar, (0 : ℝ)) (𝓝[<] b) γ) →
        (sMax = ⊤ → MapClusterPt (yBar, (0 : ℝ)) Filter.atTop γ) →
        IsLCPSol A q yBar.1) := by
  intro hforall
  obtain ⟨y₀, hy₀, hreg, sMax, γ, yBar, hsMax, hγ0, hγ_props, hderiv0, hinj,
    hyBar_cl, hlim, hcl_fin, hcl_top, hnot⟩ := p0_limiting_counterexample_exists
  exact hnot (hforall p0CounterexampleA p0CounterexampleQ y₀ p0CounterexampleA_isP0Matrix hy₀ hreg
    sMax γ yBar hsMax hγ0 hγ_props hderiv0 hinj hyBar_cl hlim hcl_fin hcl_top)

end P0Counterexample

/-! ### Part 2: Counterexample to the nondegenerate-matrix convergence theorem -/

section NondegCounterexample

/-- Two-by-two nondegenerate matrix `A = !![1, 2; 2, 1]` refuting the nondegenerate-matrix
convergence claim. -/
def nondegCounterexampleA : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, 1]

/-- Right-hand side `q = ![-2, 0]` paired with `nondegCounterexampleA`. -/
def nondegCounterexampleQ : Fin 2 → ℝ := ![-2, 0]

/-- `nondegCounterexampleA` is nondegenerate (principal minors are `1`, `1`, and `-3`). -/
theorem nondegCounterexampleA_isNondegenerate : nondegCounterexampleA.IsNondegenerate := by
  rw [isNondegenerate_iff_forall_principalMinor_ne_zero]
  intro s hs
  rcases finset_fin_two_cases s with rfl | rfl | rfl | rfl
  · exact absurd hs Finset.not_nonempty_empty
  · rw [principalMinor_singleton]; norm_num [nondegCounterexampleA]
  · rw [principalMinor_singleton]; norm_num [nondegCounterexampleA]
  · rw [principalMinor_univ, det_fin_two]; norm_num [nondegCounterexampleA]

/-- The vector `![2, 0]` solves `LCP(nondegCounterexampleQ, nondegCounterexampleA)`. -/
theorem nondegCounterexample_sol_isLCPSol :
    IsLCPSol nondegCounterexampleA nondegCounterexampleQ ![2, 0] := by
  rw [isLCPSol_iff]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> simp [nondegCounterexampleA, nondegCounterexampleQ]
  · fin_cases i
    · simp [nondegCounterexampleA, nondegCounterexampleQ]
    · simp

/-- Every solution `x` of `LCP(nondegCounterexampleQ, nondegCounterexampleA)` satisfies
`2 ≤ x 0`. -/
theorem nondegCounterexample_lcp_ge_two :
    ∀ x, IsLCPSol nondegCounterexampleA nondegCounterexampleQ x → 2 ≤ x 0 := by
  intro x hx
  obtain ⟨hx_nonneg, hw_nonneg, hcomp⟩ := isLCPSol_iff.mp hx
  have hx0 := hx_nonneg 0
  have hx1 := hx_nonneg 1
  have hw0 := hw_nonneg 0
  have hcomp1 := hcomp 1
  simp only [Fin.sum_univ_two, mulVec, dotProduct, nondegCounterexampleA, nondegCounterexampleQ,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply] at hw0 hcomp1
  have hx1_zero : x 1 = 0 := by
    have hsq : x 1 ^ 2 ≤ 0 := by nlinarith only [hx0, hx1, hcomp1]
    nlinarith only [sq_nonneg (x 1), hsq]
  linarith only [hw0, hx1_zero]

/-- Open `ℓ∞`-box of radius `1 / 64` around
`(![1 / 4, 2], ![1 / 16, 1 / 16], ![1 / 16, 1 / 16])`. -/
def nondegCounterexampleBox : Set (ExtPoint 2) :=
  {y | y.1 0 ∈ Ioo (15 / 64 : ℝ) (17 / 64) ∧
    y.1 1 ∈ Ioo (127 / 64 : ℝ) (129 / 64) ∧
    (∀ i : Fin 2, y.2.1 i ∈ Ioo (3 / 64 : ℝ) (5 / 64)) ∧
    (∀ i : Fin 2, y.2.2 i ∈ Ioo (3 / 64 : ℝ) (5 / 64))}

/-- Coordinate characterization of membership in `nondegCounterexampleBox`. -/
theorem mem_nondegCounterexampleBox {y : ExtPoint 2} :
    y ∈ nondegCounterexampleBox ↔
      y.1 0 ∈ Ioo (15 / 64 : ℝ) (17 / 64) ∧
      y.1 1 ∈ Ioo (127 / 64 : ℝ) (129 / 64) ∧
      (∀ i : Fin 2, y.2.1 i ∈ Ioo (3 / 64 : ℝ) (5 / 64)) ∧
      (∀ i : Fin 2, y.2.2 i ∈ Ioo (3 / 64 : ℝ) (5 / 64)) :=
  Iff.rfl

/-- `nondegCounterexampleBox` equals the open `ℓ∞`-ball of radius `1 / 64` around
`(![1 / 4, 2], ![1 / 16, 1 / 16], ![1 / 16, 1 / 16])`. -/
theorem nondegCounterexampleBox_eq_ball :
    nondegCounterexampleBox =
      Metric.ball ((![1 / 4, 2], ![1 / 16, 1 / 16], ![1 / 16, 1 / 16]) : ExtPoint 2) (1 / 64) := by
  ext y
  rw [mem_nondegCounterexampleBox, Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq,
    max_lt_iff, dist_pi_lt_iff (by norm_num), dist_pi_lt_iff (by norm_num),
    dist_pi_lt_iff (by norm_num)]
  simp only [Fin.forall_fin_two, Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one, abs_lt,
    mem_Ioo]
  constructor
  · rintro ⟨⟨hx0_lo, hx0_hi⟩, ⟨hx1_lo, hx1_hi⟩, ⟨hz10, hz11⟩, ⟨hz20, hz21⟩⟩
    exact ⟨⟨⟨by linarith only [hx0_lo], by linarith only [hx0_hi]⟩,
        ⟨by linarith only [hx1_lo], by linarith only [hx1_hi]⟩⟩,
      ⟨⟨⟨by linarith only [hz10.1], by linarith only [hz10.2]⟩,
        ⟨by linarith only [hz11.1], by linarith only [hz11.2]⟩⟩,
       ⟨⟨by linarith only [hz20.1], by linarith only [hz20.2]⟩,
        ⟨by linarith only [hz21.1], by linarith only [hz21.2]⟩⟩⟩⟩
  · rintro ⟨⟨⟨hx0_lo, hx0_hi⟩, ⟨hx1_lo, hx1_hi⟩⟩, ⟨⟨hz10, hz11⟩, ⟨hz20, hz21⟩⟩⟩
    exact ⟨⟨by linarith only [hx0_lo], by linarith only [hx0_hi]⟩,
      ⟨by linarith only [hx1_lo], by linarith only [hx1_hi]⟩,
      ⟨⟨by linarith only [hz10.1], by linarith only [hz10.2]⟩,
        ⟨by linarith only [hz11.1], by linarith only [hz11.2]⟩⟩,
      ⟨⟨by linarith only [hz20.1], by linarith only [hz20.2]⟩,
        ⟨by linarith only [hz21.1], by linarith only [hz21.2]⟩⟩⟩

/-- `nondegCounterexampleBox` is open in `ExtPoint 2`. -/
theorem isOpen_nondegCounterexampleBox : IsOpen nondegCounterexampleBox := by
  rw [nondegCounterexampleBox_eq_ball]
  exact Metric.isOpen_ball

private theorem nondegCounterexampleCenter_mem_box :
    ((![1 / 4, 2], ![1 / 16, 1 / 16], ![1 / 16, 1 / 16]) : ExtPoint 2) ∈
      nondegCounterexampleBox := by
  rw [mem_nondegCounterexampleBox]
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    fin_cases i <;> norm_num

/-- Every point of `nondegCounterexampleBox` belongs to `extendedFeasibleSet`. -/
theorem nondegCounterexampleBox_subset_extendedFeasibleSet :
    nondegCounterexampleBox ⊆ extendedFeasibleSet nondegCounterexampleA nondegCounterexampleQ := by
  intro y hy
  rw [mem_nondegCounterexampleBox] at hy
  obtain ⟨hx0, hx1, hz1, hz2⟩ := hy
  rw [mem_extendedFeasibleSet, mem_feasibleSet]
  refine ⟨⟨?_, ?_⟩, fun i ↦ by linarith only [(hz1 i).1], fun i ↦ by linarith only [(hz2 i).1]⟩
  · rw [Fin.forall_fin_two]
    exact ⟨by linarith only [hx0.1], by linarith only [hx1.1]⟩
  · rw [Fin.forall_fin_two]
    simp only [Fin.sum_univ_two, mulVec, dotProduct, nondegCounterexampleA, nondegCounterexampleQ,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply]
    exact ⟨by linarith only [hx0.1, hx1.1], by linarith only [hx0.1, hx1.1]⟩

private lemma nondeg_homotopy_eqns {y₀ y : ExtPoint 2} {lam : ℝ}
    (hzero : kktHomotopy nondegCounterexampleA nondegCounterexampleQ y₀ y lam = 0) :
    ((1 - lam) * (2 * y.1 0 + 4 * y.1 1 - 2 - y.2.1 0 - y.2.2 0 - 2 * y.2.2 1) +
      lam * (y.1 0 - y₀.1 0) = 0) ∧
    ((1 - lam) * (4 * y.1 0 + 2 * y.1 1 - y.2.1 1 - 2 * y.2.2 0 - y.2.2 1) +
      lam * (y.1 1 - y₀.1 1) = 0) ∧
    (y.2.1 0 * y.1 0 = lam * (y₀.2.1 0 * y₀.1 0)) ∧
    (y.2.2 0 * (y.1 0 + 2 * y.1 1 - 2) = lam * (y₀.2.2 0 * (y₀.1 0 + 2 * y₀.1 1 - 2))) ∧
    (y.2.2 1 * (2 * y.1 0 + y.1 1) = lam * (y₀.2.2 1 * (2 * y₀.1 0 + y₀.1 1))) := by
  have hf0 := congrFun (congrArg Prod.fst hzero) 0
  have hf1 := congrFun (congrArg Prod.fst hzero) 1
  have hs0 := congrFun (congrArg (fun p : ExtPoint 2 ↦ p.2.1) hzero) 0
  have ht0 := congrFun (congrArg (fun p : ExtPoint 2 ↦ p.2.2) hzero) 0
  have ht1 := congrFun (congrArg (fun p : ExtPoint 2 ↦ p.2.2) hzero) 1
  simp only [kktHomotopy_fst_apply, kktHomotopy_snd_fst_apply, kktHomotopy_snd_snd_apply,
    Fin.sum_univ_two, mulVec, dotProduct, nondegCounterexampleA, nondegCounterexampleQ,
    Matrix.transpose_apply, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.add_apply, Pi.sub_apply, Prod.fst_zero, Prod.snd_zero,
    Pi.zero_apply] at hf0 hf1 hs0 ht0 ht1
  exact ⟨by linarith only [hf0], by linarith only [hf1], by linarith only [hs0],
    by linarith only [ht0], by linarith only [ht1]⟩

private lemma nondeg_barrier_scalar
    {x₀₀ x₀₁ z₁₀₀ z₂₀₀ z₂₀₁ x₁ z₁₀ z₁₁ z₂₀ z₂₁ lam : ℝ}
    (hx₀₀_lo : 15 / 64 < x₀₀) (hx₀₀_hi : x₀₀ < 17 / 64)
    (hx₀₁_lo : 127 / 64 < x₀₁) (hx₀₁_hi : x₀₁ < 129 / 64)
    (hz₁₀₀_lo : 3 / 64 < z₁₀₀) (hz₁₀₀_hi : z₁₀₀ < 5 / 64)
    (hz₂₀₀_lo : 3 / 64 < z₂₀₀) (hz₂₀₀_hi : z₂₀₀ < 5 / 64)
    (hz₂₀₁_lo : 3 / 64 < z₂₀₁) (hz₂₀₁_hi : z₂₀₁ < 5 / 64)
    (hx₁_lo : 3 / 4 < x₁) (hz₁₁_pos : 0 < z₁₁) (hz₂₀_pos : 0 < z₂₀) (hz₂₁_pos : 0 < z₂₁)
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    (hF1 : (1 - lam) * (4 * x₁ - 1 - z₁₀ - z₂₀ - 2 * z₂₁) + lam * (1 / 2 - x₀₀) = 0)
    (hF2 : (1 - lam) * (2 + 2 * x₁ - z₁₁ - 2 * z₂₀ - z₂₁) + lam * (x₁ - x₀₁) = 0)
    (hz₁₀_eq : z₁₀ * (1 / 2) = lam * (z₁₀₀ * x₀₀))
    (hz₂₀_eq : z₂₀ * (2 * x₁ - 3 / 2) = lam * (z₂₀₀ * (x₀₀ + 2 * x₀₁ - 2)))
    (hz₂₁_eq : z₂₁ * (x₁ + 1) = lam * (z₂₀₁ * (2 * x₀₀ + x₀₁))) :
    False := by
  have h1sub_pos : 0 < 1 - lam := sub_pos.mpr hlam_lt
  have ha₁_pos : 0 < z₁₀₀ * x₀₀ :=
    mul_pos (by linarith only [hz₁₀₀_lo]) (by linarith only [hx₀₀_lo])
  have ha₁_lt : z₁₀₀ * x₀₀ < 85 / 4096 := by
    have h := mul_lt_mul hz₁₀₀_hi hx₀₀_hi.le (by linarith only [hx₀₀_lo]) (by norm_num)
    linarith only [h]
  have hb₁_pos : 0 < z₂₀₀ * (x₀₀ + 2 * x₀₁ - 2) :=
    mul_pos (by linarith only [hz₂₀₀_lo]) (by linarith only [hx₀₀_lo, hx₀₁_lo])
  have hb₁_lt : z₂₀₀ * (x₀₀ + 2 * x₀₁ - 2) < 735 / 4096 := by
    have hw_le : x₀₀ + 2 * x₀₁ - 2 ≤ 147 / 64 := by linarith only [hx₀₀_hi, hx₀₁_hi]
    have hw_pos : 0 < x₀₀ + 2 * x₀₁ - 2 := by linarith only [hx₀₀_lo, hx₀₁_lo]
    have h := mul_lt_mul hz₂₀₀_hi hw_le hw_pos (by norm_num)
    linarith only [h]
  have hb₂_pos : 0 < z₂₀₁ * (2 * x₀₀ + x₀₁) :=
    mul_pos (by linarith only [hz₂₀₁_lo]) (by linarith only [hx₀₀_lo, hx₀₁_lo])
  have hb₂_lt : z₂₀₁ * (2 * x₀₀ + x₀₁) < 815 / 4096 := by
    have hw_le : 2 * x₀₀ + x₀₁ ≤ 163 / 64 := by linarith only [hx₀₀_hi, hx₀₁_hi]
    have hw_pos : 0 < 2 * x₀₀ + x₀₁ := by linarith only [hx₀₀_lo, hx₀₁_lo]
    have h := mul_lt_mul hz₂₀₁_hi hw_le hw_pos (by norm_num)
    linarith only [h]
  have hla1 : lam * (z₁₀₀ * x₀₀) < 85 / 4096 := by
    have h := mul_lt_mul hlam_lt ha₁_lt.le ha₁_pos (by norm_num)
    linarith only [h]
  have hz₁₀_ub : z₁₀ < 85 / 2048 := by linarith only [hz₁₀_eq, hla1]
  have hlb1 : lam * (z₂₀₀ * (x₀₀ + 2 * x₀₁ - 2)) < 735 / 4096 := by
    have h := mul_lt_mul hlam_lt hb₁_lt.le hb₁_pos (by norm_num)
    linarith only [h]
  have hlb2 : lam * (z₂₀₁ * (2 * x₀₀ + x₀₁)) < 815 / 4096 := by
    have h := mul_lt_mul hlam_lt hb₂_lt.le hb₂_pos (by norm_num)
    linarith only [h]
  rcases le_or_gt (3 / 2 : ℝ) x₁ with hge | hlt
  · have hw0_ge : (3 / 2 : ℝ) ≤ 2 * x₁ - 3 / 2 := by linarith only [hge]
    have hm1 : z₂₀ * (3 / 2) ≤ z₂₀ * (2 * x₁ - 3 / 2) :=
      mul_le_mul_of_nonneg_left hw0_ge hz₂₀_pos.le
    have hz₂₀_ub : z₂₀ < 245 / 2048 := by linarith only [hm1, hz₂₀_eq, hlb1]
    have hw1_ge : (5 / 2 : ℝ) ≤ x₁ + 1 := by linarith only [hge]
    have hm2 : z₂₁ * (5 / 2) ≤ z₂₁ * (x₁ + 1) :=
      mul_le_mul_of_nonneg_left hw1_ge hz₂₁_pos.le
    have hz₂₁_ub : z₂₁ < 163 / 2048 := by linarith only [hm2, hz₂₁_eq, hlb2]
    have ht1 : 0 < (1 - lam) * (4 * x₁ - 1 - z₁₀ - z₂₀ - 2 * z₂₁) :=
      mul_pos h1sub_pos (by linarith only [hge, hz₁₀_ub, hz₂₀_ub, hz₂₁_ub])
    have ht2 : 0 < lam * (1 / 2 - x₀₀) := mul_pos hlam_pos (by linarith only [hx₀₀_hi])
    linarith only [hF1, ht1, ht2]
  · have hw1_gt : (7 / 4 : ℝ) < x₁ + 1 := by linarith only [hx₁_lo]
    have hm2 : z₂₁ * (7 / 4) < z₂₁ * (x₁ + 1) := mul_lt_mul_of_pos_left hw1_gt hz₂₁_pos
    have hz₂₁_ub : z₂₁ < 815 / 7168 := by linarith only [hm2, hz₂₁_eq, hlb2]
    have ht1 : 0 < (1 - lam) * (6 * x₁ - 4 - 2 * z₁₀ + z₁₁ - 3 * z₂₁) :=
      mul_pos h1sub_pos (by linarith only [hx₁_lo, hz₁₀_ub, hz₁₁_pos, hz₂₁_ub])
    have ht2 : 0 < lam * (1 - 2 * x₀₀ + x₀₁ - x₁) :=
      mul_pos hlam_pos (by linarith only [hx₀₀_hi, hx₀₁_lo, hlt])
    linarith only [hF1, hF2, ht1, ht2]

/-- Barrier lemma for the nondegenerate-matrix counterexample: for any
`y₀ ∈ nondegCounterexampleBox`, no point
`(y, lam) ∈ homotopyZeroSet nondegCounterexampleA nondegCounterexampleQ y₀` lies on
`y.1 0 = 1 / 2`. -/
theorem nondegCounterexample_barrier {y₀ : ExtPoint 2} (hy₀ : y₀ ∈ nondegCounterexampleBox)
    {y : ExtPoint 2} {lam : ℝ}
    (hp : (y, lam) ∈ homotopyZeroSet nondegCounterexampleA nondegCounterexampleQ y₀) :
    y.1 0 ≠ 1 / 2 := by
  intro hx0_eq
  rw [mem_homotopyZeroSet] at hp
  obtain ⟨hy_ext, hlam_mem, hzero⟩ := hp
  have hy₀_feas := nondegCounterexampleBox_subset_extendedFeasibleSet hy₀
  rcases eq_or_lt_of_le hlam_mem.2 with rfl | hlam_lt
  · have hy_eq := (kktHomotopy_one_eq_zero_iff hy₀_feas y).mp hzero
    rw [mem_nondegCounterexampleBox] at hy₀
    rw [hy_eq] at hx0_eq
    linarith only [hx0_eq, hy₀.1.2]
  obtain ⟨hfeas, hz1_pos, hz2_pos⟩ := mem_extendedFeasibleSet.mp hy_ext
  obtain ⟨_, hw_pos⟩ := mem_feasibleSet.mp hfeas
  have hw0_pos : 3 / 4 < y.1 1 := by
    have h := hw_pos 0
    simp only [Fin.sum_univ_two, mulVec, dotProduct, nondegCounterexampleA, nondegCounterexampleQ,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply] at h
    linarith only [h, hx0_eq]
  rw [mem_nondegCounterexampleBox] at hy₀
  obtain ⟨hy₀_x0, hy₀_x1, hy₀_z1, hy₀_z2⟩ := hy₀
  obtain ⟨hF1, hF2, hz10_eq, hz20_eq, hz21_eq⟩ := nondeg_homotopy_eqns hzero
  rw [hx0_eq] at hF1 hF2 hz10_eq hz20_eq hz21_eq
  have hF1' : (1 - lam) * (4 * y.1 1 - 1 - y.2.1 0 - y.2.2 0 - 2 * y.2.2 1) +
      lam * (1 / 2 - y₀.1 0) = 0 := by linarith only [hF1]
  have hF2' : (1 - lam) * (2 + 2 * y.1 1 - y.2.1 1 - 2 * y.2.2 0 - y.2.2 1) +
      lam * (y.1 1 - y₀.1 1) = 0 := by linarith only [hF2]
  have hz20' : y.2.2 0 * (2 * y.1 1 - 3 / 2) = lam * (y₀.2.2 0 * (y₀.1 0 + 2 * y₀.1 1 - 2)) := by
    linarith only [hz20_eq]
  have hz21' : y.2.2 1 * (y.1 1 + 1) = lam * (y₀.2.2 1 * (2 * y₀.1 0 + y₀.1 1)) := by
    linarith only [hz21_eq]
  exact nondeg_barrier_scalar hy₀_x0.1 hy₀_x0.2 hy₀_x1.1 hy₀_x1.2 (hy₀_z1 0).1 (hy₀_z1 0).2
    (hy₀_z2 0).1 (hy₀_z2 0).2 (hy₀_z2 1).1 (hy₀_z2 1).2 hw0_pos (hz1_pos 1) (hz2_pos 0)
    (hz2_pos 1) hlam_mem.1 hlam_lt hF1' hF2' hz10_eq hz20' hz21'

/-- Non-vacuous witness refuting the nondegenerate-matrix convergence theorem under all standing
and regularity hypotheses of `exists_limit_point_limitingSystem`. -/
theorem nondeg_limiting_counterexample_exists :
    ∃ y₀ ∈ extendedFeasibleSet nondegCounterexampleA nondegCounterexampleQ,
      (∀ p ∈ extendedFeasibleSet nondegCounterexampleA nondegCounterexampleQ ×ˢ Ioi (0 : ℝ),
        kktHomotopy nondegCounterexampleA nondegCounterexampleQ y₀ p.1 p.2 = 0 →
          Function.Surjective
            (fderiv ℝ (fun p' : ExtPoint 2 × ℝ ↦
              kktHomotopy nondegCounterexampleA nondegCounterexampleQ y₀ p'.1 p'.2) p)) ∧
      ∃ (sMax : WithTop ℝ) (γ : ℝ → ExtPoint 2 × ℝ) (yBar : ExtPoint 2),
        0 < sMax ∧
        γ 0 = (y₀, 1) ∧
        (∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < sMax →
          γ s ∈ extendedFeasibleSet nondegCounterexampleA nondegCounterexampleQ ×ˢ Ioc (0 : ℝ) 1 ∧
          kktHomotopy nondegCounterexampleA nondegCounterexampleQ y₀ (γ s).1 (γ s).2 = 0 ∧
          DifferentiableAt ℝ γ s ∧
          Real.sqrt ((∑ i : Fin 2, ((deriv γ s).1.1 i) ^ 2) +
            (∑ i : Fin 2, ((deriv γ s).1.2.1 i) ^ 2) +
            (∑ i : Fin 2, ((deriv γ s).1.2.2 i) ^ 2) +
            (deriv γ s).2 ^ 2) = 1) ∧
        (deriv γ 0).2 < 0 ∧
        Set.InjOn γ {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < sMax} ∧
        yBar ∈ clExtendedFeasibleSet nondegCounterexampleA nondegCounterexampleQ ∧
        limitingSystem nondegCounterexampleA nondegCounterexampleQ yBar ∧
        (∀ b : ℝ, sMax = (b : WithTop ℝ) → MapClusterPt (yBar, (0 : ℝ)) (𝓝[<] b) γ) ∧
        (sMax = ⊤ → MapClusterPt (yBar, (0 : ℝ)) Filter.atTop γ) ∧
        ¬ IsLCPSol nondegCounterexampleA nondegCounterexampleQ yBar.1 := by
  obtain ⟨y₀, hy₀_box, hy₀_feas, hreg⟩ := exists_regular_in_open_box
    isOpen_nondegCounterexampleBox nondegCounterexampleBox_subset_extendedFeasibleSet
    nondegCounterexampleCenter_mem_box
  obtain ⟨sMax, γ, yBar, hsMax, hγ0, hγ_props, hderiv0, hinj, hyBar_cl, hlim, hcl_fin, hcl_top,
    _, _⟩ :=
    exists_limit_point_limitingSystem hy₀_feas hreg
  have hyBar_le : yBar.1 0 ≤ (1 / 2 : ℝ) := by
    have hy₀_below : -(1 / 2 : ℝ) < -(y₀.1 0) := by
      rw [mem_nondegCounterexampleBox] at hy₀_box
      linarith only [hy₀_box.1.2]
    have htrap := trap_above_of_barrier (φ := fun y : ExtPoint 2 ↦ -(y.1 0))
      (((continuous_apply 0).comp continuous_fst).neg) hy₀_below
      (fun y lam hp heq ↦ nondegCounterexample_barrier hy₀_box hp (by linarith only [heq]))
      hsMax hγ0 hγ_props hcl_fin hcl_top
    linarith only [htrap]
  have hnot_sol : ¬ IsLCPSol nondegCounterexampleA nondegCounterexampleQ yBar.1 := by
    intro hsol
    have hge := nondegCounterexample_lcp_ge_two yBar.1 hsol
    linarith only [hyBar_le, hge]
  exact ⟨y₀, hy₀_feas, hreg, sMax, γ, yBar, hsMax, hγ0, hγ_props, hderiv0, hinj,
    hyBar_cl, hlim, hcl_fin, hcl_top, hnot_sol⟩

/-- Formal disproof of the claimed nondegenerate-matrix convergence theorem under all standing and
regularity hypotheses. -/
theorem not_forall_isNondegenerate_limiting_isLCPSol :
    ¬ (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) (y₀ : ExtPoint n),
      A.IsNondegenerate →
      y₀ ∈ extendedFeasibleSet A q →
      (∀ p ∈ extendedFeasibleSet A q ×ˢ Ioi (0 : ℝ),
        kktHomotopy A q y₀ p.1 p.2 = 0 →
          Function.Surjective
            (fderiv ℝ (fun p' : ExtPoint n × ℝ ↦ kktHomotopy A q y₀ p'.1 p'.2) p)) →
      ∀ (sMax : WithTop ℝ) (γ : ℝ → ExtPoint n × ℝ) (yBar : ExtPoint n),
        0 < sMax →
        γ 0 = (y₀, 1) →
        (∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < sMax →
          γ s ∈ extendedFeasibleSet A q ×ˢ Ioc (0 : ℝ) 1 ∧
          kktHomotopy A q y₀ (γ s).1 (γ s).2 = 0 ∧
          DifferentiableAt ℝ γ s ∧
          Real.sqrt ((∑ i : Fin n, ((deriv γ s).1.1 i) ^ 2) +
            (∑ i : Fin n, ((deriv γ s).1.2.1 i) ^ 2) +
            (∑ i : Fin n, ((deriv γ s).1.2.2 i) ^ 2) +
            (deriv γ s).2 ^ 2) = 1) →
        (deriv γ 0).2 < 0 →
        Set.InjOn γ {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < sMax} →
        yBar ∈ clExtendedFeasibleSet A q →
        limitingSystem A q yBar →
        (∀ b : ℝ, sMax = (b : WithTop ℝ) → MapClusterPt (yBar, (0 : ℝ)) (𝓝[<] b) γ) →
        (sMax = ⊤ → MapClusterPt (yBar, (0 : ℝ)) Filter.atTop γ) →
        IsLCPSol A q yBar.1) := by
  intro hforall
  obtain ⟨y₀, hy₀, hreg, sMax, γ, yBar, hsMax, hγ0, hγ_props, hderiv0, hinj,
    hyBar_cl, hlim, hcl_fin, hcl_top, hnot⟩ := nondeg_limiting_counterexample_exists
  exact hnot (hforall nondegCounterexampleA nondegCounterexampleQ y₀
    nondegCounterexampleA_isNondegenerate hy₀ hreg sMax γ yBar hsMax hγ0 hγ_props hderiv0 hinj
    hyBar_cl hlim hcl_fin hcl_top)

end NondegCounterexample

end Papers.arxiv_2108_06497
