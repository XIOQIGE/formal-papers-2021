module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengru Fang, Jingjing Wang, Yong Ren, Zhu
   Han, H. Vincent Poor, Lajos Hanzo, "Age of Information in Energy Harvesting Aided Massive
   Multiple Access Networks", arXiv:2112.12326 (v1), https://arxiv.org/abs/2112.12326. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2112_12326.AoIFoundations
public import Papers.arxiv_2112_12326.ConvexDC
public import Papers.arxiv_2112_12326.ProblemFormulations
public import Papers.arxiv_2112_12326.SystemModel
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Tactic

/-!
# Exact Linear Search, Concave-Convex Procedure, and Section V-A Feasibility

Formalizes Algorithm 1 (Age-optimal Exact Linear Search, ) and its two-level
bilevel convergence across all six access-policy formulations, Algorithm 2 (Concave-Convex
Procedure, ), the repaired convex CCP subproblems for TDMA-MV and TDMA-ST,
full-constraint refutations for the literal `P_2^{TM}` (`OP:ET-1-2`), `P_2^{ST}`
(`OP:ET-2-2`), and Eq. (35) (`eq:CCP_taylor`) subproblems, and the joint Section V-A feasibility
witness of Fang et al. (`arXiv:2112.12326v1`, `AoI_EH_mMTC.tex:614-795`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2112_12326

open Filter Set
open scoped Topology

public section

/-! ### 1. Algorithm 1: Age-Optimal Exact Linear Search -/

/-- Step size `Δ = (min λ_max τ_b⁻¹ - λ_min) / K` in Algorithm 1 (Line 4). -/
noncomputable def elsStepSize (lam_min lam_max tau_b : ℝ) (K : ℕ) : ℝ :=
  (min lam_max tau_b⁻¹ - lam_min) / (K : ℝ)

/-- Unapplied definitional equality for `elsStepSize`. -/
theorem elsStepSize_def :
    elsStepSize = fun lam_min lam_max tau_b (K : ℕ) ↦ (min lam_max tau_b⁻¹ - lam_min) / (K : ℝ) :=
  by unfold elsStepSize; rfl

/-- Pointwise evaluation of `elsStepSize`. -/
@[simp, grind =]
theorem elsStepSize_apply (lam_min lam_max tau_b : ℝ) (K : ℕ) :
    elsStepSize lam_min lam_max tau_b K = (min lam_max tau_b⁻¹ - lam_min) / (K : ℝ) := by
  unfold elsStepSize; rfl

/-- `k`-th linear-search iterate `λ_{(k)} = λ_min + k * Δ` in Algorithm 1 (Lines 3 and 7). -/
noncomputable def elsGridPoint (lam_min lam_max tau_b : ℝ) (K k : ℕ) : ℝ :=
  lam_min + (k : ℝ) * elsStepSize lam_min lam_max tau_b K

/-- Unapplied definitional equality for `elsGridPoint`. -/
theorem elsGridPoint_def :
    elsGridPoint = fun lam_min lam_max tau_b (K k : ℕ) ↦
      lam_min + (k : ℝ) * elsStepSize lam_min lam_max tau_b K := by
  unfold elsGridPoint; rfl

/-- Pointwise evaluation of `elsGridPoint`. -/
@[simp, grind =]
theorem elsGridPoint_apply (lam_min lam_max tau_b : ℝ) (K k : ℕ) :
    elsGridPoint lam_min lam_max tau_b K k =
      lam_min + (k : ℝ) * elsStepSize lam_min lam_max tau_b K := by
  unfold elsGridPoint; rfl

/-- Initial grid point `λ_{(0)} = λ_min` (Algorithm 1, Line 3). -/
theorem elsGridPoint_zero (lam_min lam_max tau_b : ℝ) (K : ℕ) :
    elsGridPoint lam_min lam_max tau_b K 0 = lam_min := by
  simp [elsGridPoint_apply]

/-- Recurrence `λ_{(k+1)} = λ_{(k)} + Δ` (Algorithm 1, Line 7). -/
theorem elsGridPoint_succ (lam_min lam_max tau_b : ℝ) (K k : ℕ) :
    elsGridPoint lam_min lam_max tau_b K (k + 1) =
      elsGridPoint lam_min lam_max tau_b K k + elsStepSize lam_min lam_max tau_b K := by
  simp only [elsGridPoint_apply, Nat.cast_add, Nat.cast_one]; ring

/-- Nonnegativity of `elsStepSize` when `λ_min ≤ min λ_max τ_b⁻¹`. -/
theorem elsStepSize_nonneg {lam_min lam_max tau_b : ℝ} (hle : lam_min ≤ min lam_max tau_b⁻¹)
    (K : ℕ) : 0 ≤ elsStepSize lam_min lam_max tau_b K := by
  rw [elsStepSize_apply]
  exact div_nonneg (sub_nonneg.mpr hle) (Nat.cast_nonneg K)

/-- Monotonicity of `elsGridPoint` in `k` when `λ_min ≤ min λ_max τ_b⁻¹`. -/
theorem elsGridPoint_mono {lam_min lam_max tau_b : ℝ} (hle : lam_min ≤ min lam_max tau_b⁻¹)
    (K : ℕ) : Monotone (elsGridPoint lam_min lam_max tau_b K) := by
  intro i j hij
  simp only [elsGridPoint_apply]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij)
    (elsStepSize_nonneg hle K)) lam_min

/-- Every ELS iterate `k ≤ K` lies inside `[λ_min, min λ_max τ_b⁻¹]`. -/
theorem elsGridPoint_mem_Icc {lam_min lam_max tau_b : ℝ} (hle : lam_min ≤ min lam_max tau_b⁻¹)
    {K k : ℕ} (hK : 0 < K) (hk : k ≤ K) :
    elsGridPoint lam_min lam_max tau_b K k ∈ Icc lam_min (min lam_max tau_b⁻¹) := by
  have hstep := elsStepSize_nonneg hle K
  refine ⟨?_, ?_⟩
  · rw [elsGridPoint_apply]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hstep)
  · calc elsGridPoint lam_min lam_max tau_b K k
        ≤ elsGridPoint lam_min lam_max tau_b K K := elsGridPoint_mono hle K hk
      _ = min lam_max tau_b⁻¹ := by
          rw [elsGridPoint_apply, elsStepSize_apply]
          have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
          rw [mul_div_cancel₀ _ hK0]; ring

/-- Minimum value attained over the `K + 1` ELS grid points (`min_{0 ≤ i ≤ K} v i`, repairing
Algorithm 1 Line 6's typographical `\max` to minimization). -/
def elsBestVal (v : ℕ → ℝ) (K : ℕ) : ℝ :=
  (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one v

/-- Unapplied definitional equality for `elsBestVal`. -/
theorem elsBestVal_def :
    elsBestVal = fun v K ↦ (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one v := by
  unfold elsBestVal; rfl

/-- Pointwise evaluation of `elsBestVal`. -/
@[simp, grind =]
theorem elsBestVal_apply (v : ℕ → ℝ) (K : ℕ) :
    elsBestVal v K = (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one v := by
  unfold elsBestVal; rfl

/-- `elsBestVal v K` is at most every grid evaluation `v k` for `k ≤ K`. -/
theorem elsBestVal_le (v : ℕ → ℝ) {K k : ℕ} (hk : k ≤ K) : elsBestVal v K ≤ v k := by
  rw [elsBestVal_apply]
  exact Finset.inf'_le v (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- `elsBestVal v K` is attained at some grid index `k ≤ K`. -/
theorem exists_elsBestVal (v : ℕ → ℝ) (K : ℕ) : ∃ k ≤ K, elsBestVal v K = v k := by
  obtain ⟨k, hkmem, hkeq⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one v
  exact ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hkmem), hkeq⟩

/-- Grid approximation: every `λ ∈ [λ_min, min λ_max τ_b⁻¹]` lies within `elsStepSize` of an
ELS grid point `k ≤ K`. -/
theorem els_grid_approx {lam_min lam_max tau_b lam : ℝ} {K : ℕ} (hK : 0 < K)
    (hle : lam_min ≤ min lam_max tau_b⁻¹) (hlam : lam ∈ Icc lam_min (min lam_max tau_b⁻¹)) :
    ∃ k ≤ K, |lam - elsGridPoint lam_min lam_max tau_b K k| ≤
      elsStepSize lam_min lam_max tau_b K := by
  set u : ℝ := min lam_max tau_b⁻¹
  set step : ℝ := elsStepSize lam_min lam_max tau_b K
  have hstep_nn : 0 ≤ step := elsStepSize_nonneg hle K
  rcases eq_or_lt_of_le hle with heq | hlt
  · refine ⟨0, Nat.zero_le K, ?_⟩
    have hlam_eq : lam = lam_min := le_antisymm (hlam.2.trans heq.symm.le) hlam.1
    rw [elsGridPoint_zero, hlam_eq, sub_self, abs_zero]
    exact hstep_nn
  · have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hstep_pos : 0 < step := div_pos (sub_pos.mpr hlt) hKpos
    set q : ℝ := (lam - lam_min) / step
    have hq_nn : 0 ≤ q := div_nonneg (sub_nonneg.mpr hlam.1) hstep_pos.le
    set m : ℕ := Nat.floor q
    rcases le_or_gt K m with hKm | hmK
    · refine ⟨K, le_rfl, ?_⟩
      have hK_le_q : (K : ℝ) ≤ q := (Nat.cast_le.mpr hKm).trans (Nat.floor_le hq_nn)
      have hKm_le : (K : ℝ) * step ≤ lam - lam_min := (le_div_iff₀ hstep_pos).mp hK_le_q
      have hu_eq : (K : ℝ) * step = u - lam_min := by
        dsimp only [step, u]; rw [elsStepSize_apply, mul_div_cancel₀ _ hKpos.ne']
      have hgridK : elsGridPoint lam_min lam_max tau_b K K = u := by
        rw [elsGridPoint_apply, show elsStepSize lam_min lam_max tau_b K = step from rfl, hu_eq]
        ring
      have hlam_eq : lam = u := le_antisymm hlam.2 (by linarith)
      rw [hgridK, hlam_eq, sub_self, abs_zero]
      exact hstep_nn
    · refine ⟨m, hmK.le, ?_⟩
      have hm_le : (m : ℝ) ≤ q := Nat.floor_le hq_nn
      have hq_lt : q < (m : ℝ) + 1 := Nat.lt_floor_add_one q
      have hlo : (m : ℝ) * step ≤ lam - lam_min := (le_div_iff₀ hstep_pos).mp hm_le
      have hhi : lam - lam_min < ((m : ℝ) + 1) * step := (div_lt_iff₀ hstep_pos).mp hq_lt
      rw [elsGridPoint_apply, abs_le]
      exact ⟨by linarith, by linarith⟩

/-- Algebraic Lipschitz bound for `λ ↦ peakAoIMV λ τ_b τ_s` on `[λ_min, u]` when `0 < λ_min`,
`0 ≤ τ_b`, and `u * τ_b < 1`. -/
theorem peakAoIMV_abs_sub_le {lam_min u tau_b tau_s lam1 lam2 : ℝ}
    (hmin : 0 < lam_min) (hτb : 0 ≤ tau_b) (hu : u * tau_b < 1)
    (h1 : lam1 ∈ Icc lam_min u) (h2 : lam2 ∈ Icc lam_min u) :
    |peakAoIMV lam1 tau_b tau_s - peakAoIMV lam2 tau_b tau_s| ≤
      (tau_b ^ 2 / (2 * (1 - u * tau_b) ^ 2) + lam_min⁻¹ ^ 2) * |lam1 - lam2| := by
  have hl1 : 0 < lam1 := lt_of_lt_of_le hmin h1.1
  have hl2 : 0 < lam2 := lt_of_lt_of_le hmin h2.1
  have h1u : 0 < 1 - u * tau_b := sub_pos.mpr hu
  have h1l1 : 1 - u * tau_b ≤ 1 - lam1 * tau_b :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right h1.2 hτb) 1
  have h1l2 : 1 - u * tau_b ≤ 1 - lam2 * tau_b :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right h2.2 hτb) 1
  have hpos1 : 0 < 1 - lam1 * tau_b := lt_of_lt_of_le h1u h1l1
  have hpos2 : 0 < 1 - lam2 * tau_b := lt_of_lt_of_le h1u h1l2
  have hpos1' : 1 - tau_b * lam1 ≠ 0 := by rw [mul_comm]; exact hpos1.ne'
  have hpos2' : 1 - tau_b * lam2 ≠ 0 := by rw [mul_comm]; exact hpos2.ne'
  have hdiff : peakAoIMV lam1 tau_b tau_s - peakAoIMV lam2 tau_b tau_s =
      (lam1 - lam2) * (tau_b ^ 2 / (2 * (1 - lam1 * tau_b) * (1 - lam2 * tau_b)) -
        1 / (lam1 * lam2)) := by
    rw [peakAoIMV_apply, peakAoIMV_apply]
    field_simp [hl1.ne', hl2.ne', hpos1.ne', hpos2.ne', hpos1', hpos2']; ring
  rw [hdiff, abs_mul]
  have ha : |tau_b ^ 2 / (2 * (1 - lam1 * tau_b) * (1 - lam2 * tau_b)) - 1 / (lam1 * lam2)| ≤
      tau_b ^ 2 / (2 * (1 - u * tau_b) ^ 2) + lam_min⁻¹ ^ 2 := by
    have hA : |tau_b ^ 2 / (2 * (1 - lam1 * tau_b) * (1 - lam2 * tau_b))| ≤
        tau_b ^ 2 / (2 * (1 - u * tau_b) ^ 2) := by
      have hnn : 0 ≤ tau_b ^ 2 / (2 * (1 - lam1 * tau_b) * (1 - lam2 * tau_b)) := by positivity
      rw [abs_of_nonneg hnn]
      refine div_le_div_of_nonneg_left (sq_nonneg tau_b) (by positivity) ?_
      have hsq : (1 - u * tau_b) ^ 2 ≤ (1 - lam1 * tau_b) * (1 - lam2 * tau_b) := by
        rw [sq]; exact mul_le_mul h1l1 h1l2 h1u.le hpos1.le
      linarith
    have hB : |1 / (lam1 * lam2)| ≤ lam_min⁻¹ ^ 2 := by
      have hnn : 0 ≤ 1 / (lam1 * lam2) := by positivity
      rw [abs_of_nonneg hnn, one_div, inv_pow, ← one_div, ← one_div]
      refine div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hmin) ?_
      rw [sq]; exact mul_le_mul h1.1 h2.1 hmin.le hl1.le
    exact (abs_sub _ _).trans (add_le_add hA hB)
  calc |lam1 - lam2| *
        |tau_b ^ 2 / (2 * (1 - lam1 * tau_b) * (1 - lam2 * tau_b)) - 1 / (lam1 * lam2)|
      ≤ |lam1 - lam2| * (tau_b ^ 2 / (2 * (1 - u * tau_b) ^ 2) + lam_min⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_left ha (abs_nonneg _)
    _ = (tau_b ^ 2 / (2 * (1 - u * tau_b) ^ 2) + lam_min⁻¹ ^ 2) * |lam1 - lam2| := mul_comm _ _

/-- Algebraic Lipschitz bound for `λ ↦ peakAoIST λ τ_b M` on `[λ_min, u]` when `0 < λ_min`,
`0 ≤ τ_b`, and `u * τ_b < 1`. -/
theorem peakAoIST_abs_sub_le {lam_min u tau_b M lam1 lam2 : ℝ}
    (hmin : 0 < lam_min) (hτb : 0 ≤ tau_b) (hu : u * tau_b < 1)
    (h1 : lam1 ∈ Icc lam_min u) (h2 : lam2 ∈ Icc lam_min u) :
    |peakAoIST lam1 tau_b M - peakAoIST lam2 tau_b M| ≤
      (tau_b ^ 2 / (2 * (1 - u * tau_b) ^ 2) + |M + 1| / (2 * lam_min ^ 2)) *
        |lam1 - lam2| := by
  have hl1 : 0 < lam1 := lt_of_lt_of_le hmin h1.1
  have hl2 : 0 < lam2 := lt_of_lt_of_le hmin h2.1
  have h1u : 0 < 1 - u * tau_b := sub_pos.mpr hu
  have h1l1 : 1 - u * tau_b ≤ 1 - lam1 * tau_b :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right h1.2 hτb) 1
  have h1l2 : 1 - u * tau_b ≤ 1 - lam2 * tau_b :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right h2.2 hτb) 1
  have hpos1 : 0 < 1 - lam1 * tau_b := lt_of_lt_of_le h1u h1l1
  have hpos2 : 0 < 1 - lam2 * tau_b := lt_of_lt_of_le h1u h1l2
  have hpos1' : 1 - tau_b * lam1 ≠ 0 := by rw [mul_comm]; exact hpos1.ne'
  have hpos2' : 1 - tau_b * lam2 ≠ 0 := by rw [mul_comm]; exact hpos2.ne'
  have hdiff : peakAoIST lam1 tau_b M - peakAoIST lam2 tau_b M =
      (lam1 - lam2) * (tau_b ^ 2 / (2 * (1 - lam1 * tau_b) * (1 - lam2 * tau_b)) -
        (M + 1) / (2 * lam1 * lam2)) := by
    rw [peakAoIST_apply, peakAoIST_apply]
    field_simp [hl1.ne', hl2.ne', hpos1.ne', hpos2.ne', hpos1', hpos2']; ring
  rw [hdiff, abs_mul]
  have ha : |tau_b ^ 2 / (2 * (1 - lam1 * tau_b) * (1 - lam2 * tau_b)) -
        (M + 1) / (2 * lam1 * lam2)| ≤
      tau_b ^ 2 / (2 * (1 - u * tau_b) ^ 2) + |M + 1| / (2 * lam_min ^ 2) := by
    have hA : |tau_b ^ 2 / (2 * (1 - lam1 * tau_b) * (1 - lam2 * tau_b))| ≤
        tau_b ^ 2 / (2 * (1 - u * tau_b) ^ 2) := by
      have hnn : 0 ≤ tau_b ^ 2 / (2 * (1 - lam1 * tau_b) * (1 - lam2 * tau_b)) := by positivity
      rw [abs_of_nonneg hnn]
      refine div_le_div_of_nonneg_left (sq_nonneg tau_b) (by positivity) ?_
      have hsq : (1 - u * tau_b) ^ 2 ≤ (1 - lam1 * tau_b) * (1 - lam2 * tau_b) := by
        rw [sq]; exact mul_le_mul h1l1 h1l2 h1u.le hpos1.le
      linarith
    have hB : |(M + 1) / (2 * lam1 * lam2)| ≤ |M + 1| / (2 * lam_min ^ 2) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * lam1 * lam2)]
      refine div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) ?_
      have hm : lam_min ^ 2 ≤ lam1 * lam2 := by
        rw [sq]; exact mul_le_mul h1.1 h2.1 hmin.le hl1.le
      linarith
    exact (abs_sub _ _).trans (add_le_add hA hB)
  calc |lam1 - lam2| *
        |tau_b ^ 2 / (2 * (1 - lam1 * tau_b) * (1 - lam2 * tau_b)) - (M + 1) / (2 * lam1 * lam2)|
      ≤ |lam1 - lam2| * (tau_b ^ 2 / (2 * (1 - u * tau_b) ^ 2) + |M + 1| / (2 * lam_min ^ 2)) :=
        mul_le_mul_of_nonneg_left ha (abs_nonneg _)
    _ = (tau_b ^ 2 / (2 * (1 - u * tau_b) ^ 2) + |M + 1| / (2 * lam_min ^ 2)) * |lam1 - lam2| :=
        mul_comm _ _

private lemma els_lipschitz_convergence {lam_min lam_max lam_hi L_lip : ℝ} (f : ℝ → ℝ)
    (hle : lam_min ≤ min lam_max lam_hi) (hL : 0 ≤ L_lip)
    (hbdd : BddBelow (f '' Icc lam_min (min lam_max lam_hi)))
    (hlip : ∀ x ∈ Icc lam_min (min lam_max lam_hi), ∀ y ∈ Icc lam_min (min lam_max lam_hi),
      |f x - f y| ≤ L_lip * |x - y|) :
    let u := min lam_max lam_hi
    let opt := sInf (f '' Icc lam_min u)
    let els (K : ℕ) := elsBestVal (fun k ↦
      f (elsGridPoint lam_min lam_max lam_hi⁻¹ K k)) K
    (∀ K : ℕ, 0 < K → opt ≤ els K) ∧ Tendsto els atTop (𝓝 opt) := by
  dsimp only
  set u := min lam_max lam_hi
  have hu_inv : lam_hi⁻¹⁻¹ = lam_hi := inv_inv lam_hi
  have hle' : lam_min ≤ min lam_max lam_hi⁻¹⁻¹ := by rwa [hu_inv]
  set S : Set ℝ := Icc lam_min u
  set opt := sInf (f '' S)
  set els : ℕ → ℝ := fun K ↦
    elsBestVal (fun k ↦ f (elsGridPoint lam_min lam_max lam_hi⁻¹ K k)) K
  have hS_ne : (f '' S).Nonempty := ⟨f lam_min, lam_min, ⟨le_rfl, hle⟩, rfl⟩
  have hlower : ∀ K : ℕ, 0 < K → opt ≤ els K := by
    intro K hK
    obtain ⟨k, hk, heq⟩ := exists_elsBestVal
      (fun k ↦ f (elsGridPoint lam_min lam_max lam_hi⁻¹ K k)) K
    dsimp only [els]
    rw [heq]
    refine csInf_le hbdd ⟨elsGridPoint lam_min lam_max lam_hi⁻¹ K k, ?_, rfl⟩
    have hmem := elsGridPoint_mem_Icc hle' hK hk
    rwa [hu_inv] at hmem
  have hupper : ∀ K : ℕ, 0 < K →
      els K - opt ≤ L_lip * (u - lam_min) / (K : ℝ) := by
    intro K hK
    have hstep_le : els K - L_lip * (u - lam_min) / (K : ℝ) ≤ opt := by
      refine le_csInf hS_ne ?_
      rintro _ ⟨lam, hl, rfl⟩
      have hl' : lam ∈ Icc lam_min (min lam_max lam_hi⁻¹⁻¹) := by rwa [hu_inv]
      obtain ⟨k, hk, hdist⟩ := els_grid_approx hK hle' hl'
      have hgk' : elsGridPoint lam_min lam_max lam_hi⁻¹ K k ∈ S := by
        have hmem := elsGridPoint_mem_Icc hle' hK hk
        rwa [hu_inv] at hmem
      have hlipk := hlip _ hgk' _ hl
      have habs : |elsGridPoint lam_min lam_max lam_hi⁻¹ K k - lam| ≤
          elsStepSize lam_min lam_max lam_hi⁻¹ K := by
        rw [abs_sub_comm]; exact hdist
      have hstep_eq : elsStepSize lam_min lam_max lam_hi⁻¹ K = (u - lam_min) / (K : ℝ) := by
        rw [elsStepSize_apply, hu_inv]
      have hk_le : f (elsGridPoint lam_min lam_max lam_hi⁻¹ K k) ≤
          f lam + L_lip * ((u - lam_min) / (K : ℝ)) := by
        have h1 := (abs_le.mp (hlipk.trans (mul_le_mul_of_nonneg_left habs hL))).2
        rw [hstep_eq] at h1
        linarith
      have hbest : els K ≤ f (elsGridPoint lam_min lam_max lam_hi⁻¹ K k) :=
        elsBestVal_le _ hk
      have hrw : L_lip * ((u - lam_min) / (K : ℝ)) = L_lip * (u - lam_min) / (K : ℝ) := by ring
      linarith
    linarith
  refine ⟨hlower, ?_⟩
  have hzero : Tendsto (fun K : ℕ ↦ L_lip * (u - lam_min) / (K : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hdiff : Tendsto (fun K : ℕ ↦ els K - opt) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hzero
    · refine Filter.eventually_atTop.mpr ⟨1, fun K hK ↦ sub_nonneg.mpr (hlower K hK)⟩
    · refine Filter.eventually_atTop.mpr ⟨1, fun K hK ↦ hupper K hK⟩
  simpa using hdiff.add_const opt

/-- Quantitative convergence of the `λ`-grid search step of Algorithm 1 for
`peakAoIMV` (at fixed `τ_b, τ_s`) over any stable upper bound `lam_hi` (`min lam_max lam_hi * τ_b <
1`): the ELS grid optimum converges to the continuous infimum over `[λ_min, min λ_max λ_hi]` as
`K → ∞`. -/
theorem els_peakAoIMV_convergence {lam_min lam_max lam_hi tau_b tau_s : ℝ}
    (hmin : 0 < lam_min) (hle : lam_min ≤ min lam_max lam_hi)
    (hτb : 0 ≤ tau_b) (hstab : min lam_max lam_hi * tau_b < 1) :
    let u := min lam_max lam_hi
    let opt := sInf ((fun lam ↦ peakAoIMV lam tau_b tau_s) '' Icc lam_min u)
    let els (K : ℕ) := elsBestVal (fun k ↦
      peakAoIMV (elsGridPoint lam_min lam_max lam_hi⁻¹ K k) tau_b tau_s) K
    (∀ K : ℕ, 0 < K → opt ≤ els K) ∧ Tendsto els atTop (𝓝 opt) := by
  set u := min lam_max lam_hi
  set L_lip : ℝ := tau_b ^ 2 / (2 * (1 - u * tau_b) ^ 2) + lam_min⁻¹ ^ 2
  have hbdd : BddBelow ((fun lam ↦ peakAoIMV lam tau_b tau_s) '' Icc lam_min u) := by
    refine ⟨tau_s / 2, ?_⟩
    rintro _ ⟨lam, hl, rfl⟩
    have hlam : 0 < lam := lt_of_lt_of_le hmin hl.1
    have hrho : lam * tau_b < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hl.2 hτb) hstab
    have hpos := peakAoIMV_pos hlam hτb hrho (by norm_num : (0 : ℝ) ≤ 0)
    dsimp only; rw [peakAoIMV_apply] at hpos ⊢; linarith
  have hL : 0 ≤ L_lip := by positivity
  exact els_lipschitz_convergence (fun lam ↦ peakAoIMV lam tau_b tau_s) hle hL hbdd
    fun x hx y hy ↦ peakAoIMV_abs_sub_le hmin hτb hstab hx hy

/-- Direct convergence of the `λ`-grid search step of Algorithm 1 for
`peakAoIMV` (at fixed `τ_b, τ_s`) using `tau_b` directly when `lam_max * tau_b < 1`. -/
theorem els_peakAoIMV_convergence_direct {lam_min lam_max tau_b tau_s : ℝ}
    (hmin : 0 < lam_min) (hle : lam_min ≤ lam_max) (hτb : 0 < tau_b)
    (hstab : lam_max * tau_b < 1) :
    let opt := sInf ((fun lam ↦ peakAoIMV lam tau_b tau_s) '' Icc lam_min lam_max)
    let els (K : ℕ) := elsBestVal (fun k ↦
      peakAoIMV (elsGridPoint lam_min lam_max tau_b K k) tau_b tau_s) K
    (∀ K : ℕ, 0 < K → opt ≤ els K) ∧ Tendsto els atTop (𝓝 opt) := by
  have hlt : lam_max < tau_b⁻¹ := by
    rw [← one_div]; exact (lt_div_iff₀ hτb).mpr (by linarith)
  have hmin_eq : min lam_max tau_b⁻¹ = lam_max := min_eq_left hlt.le
  have hconv := els_peakAoIMV_convergence (lam_hi := tau_b⁻¹) (tau_s := tau_s) hmin
    (by rwa [hmin_eq]) hτb.le (by rwa [hmin_eq])
  simpa [hmin_eq, inv_inv] using hconv

/-- Quantitative convergence of the `λ`-grid search step of Algorithm 1 for
`peakAoIST` (at fixed `τ_b, M`) over any stable upper bound `lam_hi`
(`min lam_max lam_hi * τ_b < 1`). -/
theorem els_peakAoIST_convergence {lam_min lam_max lam_hi tau_b M : ℝ}
    (hmin : 0 < lam_min) (hle : lam_min ≤ min lam_max lam_hi)
    (hτb : 0 ≤ tau_b) (hstab : min lam_max lam_hi * tau_b < 1) :
    let u := min lam_max lam_hi
    let opt := sInf ((fun lam ↦ peakAoIST lam tau_b M) '' Icc lam_min u)
    let els (K : ℕ) := elsBestVal (fun k ↦
      peakAoIST (elsGridPoint lam_min lam_max lam_hi⁻¹ K k) tau_b M) K
    (∀ K : ℕ, 0 < K → opt ≤ els K) ∧ Tendsto els atTop (𝓝 opt) := by
  set u := min lam_max lam_hi
  set L_lip : ℝ := tau_b ^ 2 / (2 * (1 - u * tau_b) ^ 2) + |M + 1| / (2 * lam_min ^ 2)
  have hbdd : BddBelow ((fun lam ↦ peakAoIST lam tau_b M) '' Icc lam_min u) := by
    refine ⟨-|M - 1| / (2 * lam_min), ?_⟩
    rintro _ ⟨lam, hl, rfl⟩
    have hlam : 0 < lam := lt_of_lt_of_le hmin hl.1
    have hrho : lam * tau_b < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hl.2 hτb) hstab
    have h1 : 0 < 1 - lam * tau_b := sub_pos.mpr hrho
    have hq : 0 ≤ tau_b + lam * tau_b ^ 2 / (2 * (1 - lam * tau_b)) + lam⁻¹ := by positivity
    have hb : -|M - 1| / (2 * lam_min) ≤ (M - 1) / (2 * lam) := by
      have hle1 : -|M - 1| ≤ M - 1 := neg_abs_le (M - 1)
      have hle2 : -|M - 1| / (2 * lam) ≤ (M - 1) / (2 * lam) :=
        div_le_div_of_nonneg_right hle1 (by positivity)
      have hle3 : -|M - 1| / (2 * lam_min) ≤ -|M - 1| / (2 * lam) := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith [hl.1])
      exact hle3.trans hle2
    dsimp only; rw [peakAoIST_apply]; linarith
  have hL : 0 ≤ L_lip := by positivity
  exact els_lipschitz_convergence (fun lam ↦ peakAoIST lam tau_b M) hle hL hbdd
    fun x hx y hy ↦ peakAoIST_abs_sub_le hmin hτb hstab hx hy

/-- Direct convergence of the `λ`-grid search step of Algorithm 1 for
`peakAoIST` (at fixed `τ_b, M`) using `tau_b` directly when `lam_max * tau_b < 1`. -/
theorem els_peakAoIST_convergence_direct {lam_min lam_max tau_b M : ℝ}
    (hmin : 0 < lam_min) (hle : lam_min ≤ lam_max) (hτb : 0 < tau_b)
    (hstab : lam_max * tau_b < 1) :
    let opt := sInf ((fun lam ↦ peakAoIST lam tau_b M) '' Icc lam_min lam_max)
    let els (K : ℕ) := elsBestVal (fun k ↦
      peakAoIST (elsGridPoint lam_min lam_max tau_b K k) tau_b M) K
    (∀ K : ℕ, 0 < K → opt ≤ els K) ∧ Tendsto els atTop (𝓝 opt) := by
  have hlt : lam_max < tau_b⁻¹ := by
    rw [← one_div]; exact (lt_div_iff₀ hτb).mpr (by linarith)
  have hmin_eq : min lam_max tau_b⁻¹ = lam_max := min_eq_left hlt.le
  have hconv := els_peakAoIST_convergence (lam_hi := tau_b⁻¹) (M := M) hmin
    (by rwa [hmin_eq]) hτb.le (by rwa [hmin_eq])
  simpa [hmin_eq, inv_inv] using hconv

/-! ### 2. Algorithm 2: Concave-Convex Procedure and Repaired Subproblems -/

/-- General Concave-Convex Procedure (CCP) convex majorant surrogate
`g x + h x_k + gradH x_k (x - x_k)` around iterate `x_k` for DC objective `g + h`
(`OP:ET-1-2`, `eq:CCP_taylor`, Algorithm 2 ). -/
def ccpSurrogate {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (g h : E → ℝ) (gradH : E → E →L[ℝ] ℝ) (x_k x : E) : ℝ :=
  g x + h x_k + gradH x_k (x - x_k)

/-- Unapplied definitional equality for `ccpSurrogate`. -/
theorem ccpSurrogate_def {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (g h : E → ℝ) (gradH : E → E →L[ℝ] ℝ) :
    ccpSurrogate g h gradH = fun x_k x ↦ g x + h x_k + gradH x_k (x - x_k) := by
  unfold ccpSurrogate; rfl

/-- Pointwise evaluation of `ccpSurrogate`. -/
@[simp, grind =]
theorem ccpSurrogate_apply {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (g h : E → ℝ) (gradH : E → E →L[ℝ] ℝ) (x_k x : E) :
    ccpSurrogate g h gradH x_k x = g x + h x_k + gradH x_k (x - x_k) := by
  unfold ccpSurrogate; rfl

/-- Tangent exactness at `x = x_k`: `ccpSurrogate g h gradH x_k x_k = g x_k + h x_k`. -/
theorem ccpSurrogate_self {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (g h : E → ℝ) (gradH : E → E →L[ℝ] ℝ) (x_k : E) :
    ccpSurrogate g h gradH x_k x_k = g x_k + h x_k := by
  rw [ccpSurrogate_apply, sub_self, map_zero, add_zero]

/-- Majorization property: whenever `gradH x_k` is a concave supergradient of `h` at `x_k`,
`ccpSurrogate g h gradH x_k x` majorizes `g x + h x`. -/
theorem ccpSurrogate_majorizes {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {g h : E → ℝ} {gradH : E → E →L[ℝ] ℝ} {x_k x : E}
    (hconc : h x ≤ h x_k + gradH x_k (x - x_k)) :
    g x + h x ≤ ccpSurrogate g h gradH x_k x := by
  rw [ccpSurrogate_apply]; linarith

/-- Convexity of the CCP surrogate on any convex set `S` on which `g` is convex. -/
theorem ccpSurrogate_convexOn {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {S : Set E} {g h : E → ℝ} (gradH : E → E →L[ℝ] ℝ) (x_k : E) (hg : ConvexOn ℝ S g) :
    ConvexOn ℝ S (ccpSurrogate g h gradH x_k) := by
  have hlin : ConvexOn ℝ S (fun x ↦ h x_k + gradH x_k (x - x_k)) := by
    have hmap : ConvexOn ℝ univ (gradH x_k : E →ₗ[ℝ] ℝ) :=
      (convexOn_id convex_univ).comp_linearMap (gradH x_k : E →ₗ[ℝ] ℝ)
    refine ((hmap.subset (subset_univ _) hg.1).add_const (h x_k - gradH x_k x_k)).congr
      fun x _ ↦ ?_
    simp only [Pi.add_apply, ContinuousLinearMap.coe_coe, map_sub]; ring
  refine (hg.add hlin).congr fun x _ ↦ ?_
  simp only [ccpSurrogate_apply, Pi.add_apply]; ring

/-- Single-step monotone descent of Algorithm 2: any iterate improving the
convex majorant over `x_k` lowers `g + h`. -/
theorem ccp_descent {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {g h : E → ℝ} {gradH : E → E →L[ℝ] ℝ} {x_k x_next : E}
    (hconc : h x_next ≤ h x_k + gradH x_k (x_next - x_k))
    (hstep : ccpSurrogate g h gradH x_k x_next ≤ ccpSurrogate g h gradH x_k x_k) :
    g x_next + h x_next ≤ g x_k + h x_k := by
  calc g x_next + h x_next
      ≤ ccpSurrogate g h gradH x_k x_next := ccpSurrogate_majorizes hconc
    _ ≤ ccpSurrogate g h gradH x_k x_k := hstep
    _ = g x_k + h x_k := ccpSurrogate_self g h gradH x_k

/-- Iterated monotone descent across all steps `k : ℕ` of Algorithm 2. -/
theorem ccp_iterated_descent {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {g h : E → ℝ} {gradH : E → E →L[ℝ] ℝ} {x : ℕ → E}
    (hconc : ∀ k, h (x (k + 1)) ≤ h (x k) + gradH (x k) (x (k + 1) - x k))
    (hstep : ∀ k, ccpSurrogate g h gradH (x k) (x (k + 1)) ≤ ccpSurrogate g h gradH (x k) (x k)) :
    Antitone (fun k ↦ g (x k) + h (x k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ccp_descent (hconc k) (hstep k)

/-- Explicit Fréchet derivative functional of `repairedF2MV α` at `x_k : ℝ × ℝ × ℝ`. -/
noncomputable def gradRepairedF2MV (α : ℝ) (x_k : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (-α * x_k.2.1) •
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

/-- Unapplied definitional equality for `gradRepairedF2MV`. -/
theorem gradRepairedF2MV_def (α : ℝ) :
    gradRepairedF2MV α = fun x_k ↦ (-α * x_k.2.1) •
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) := by
  unfold gradRepairedF2MV; rfl

/-- Pointwise evaluation of `gradRepairedF2MV`. -/
@[simp, grind =]
theorem gradRepairedF2MV_apply (α : ℝ) (x_k p : ℝ × ℝ × ℝ) :
    gradRepairedF2MV α x_k p = -α * x_k.2.1 * p.2.1 := by
  unfold gradRepairedF2MV
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul]

/-- Exact concave tangent inequality for `repairedF2MV α` when `0 ≤ α`. -/
theorem repairedF2MV_le_tangent {α : ℝ} (hα : 0 ≤ α) (x_k x : ℝ × ℝ × ℝ) :
    repairedF2MV α x ≤ repairedF2MV α x_k + gradRepairedF2MV α x_k (x - x_k) := by
  rw [repairedF2MV_apply, repairedF2MV_apply, gradRepairedF2MV_apply]
  simp only [Prod.snd_sub, Prod.fst_sub]
  nlinarith [sq_nonneg (x.2.1 - x_k.2.1)]

/-- `ccpSurrogate` for the repaired MV DC split (`repairedF1MV`, `repairedF2MV`) majorizes
`peakAoIMV` everywhere and is convex on any box where `repairedF1MV α` is convex. -/
theorem ccpSurrogate_repairedMV_majorizes_and_convex
    {lamMin lamMax tauMin tauMax α : ℝ} (hlamMin : 0 < lamMin) (hlam : lamMin ≤ lamMax)
    (htauMin : 0 ≤ tauMin) (hrhoMax : lamMax * tauMax < 1)
    (hα : lamMax ^ 3 * tauMax ^ 2 / (2 * (1 - lamMax * tauMax) ^ 6) ≤ α) (x_k : ℝ × ℝ × ℝ) :
    (∀ x : ℝ × ℝ × ℝ, peakAoIMV x.1 x.2.1 x.2.2 ≤
        ccpSurrogate (repairedF1MV α) (repairedF2MV α) (gradRepairedF2MV α) x_k x) ∧
      ConvexOn ℝ (Icc lamMin lamMax ×ˢ Icc tauMin tauMax ×ˢ univ)
        (ccpSurrogate (repairedF1MV α) (repairedF2MV α) (gradRepairedF2MV α) x_k) := by
  have h1Max : 0 < 1 - lamMax * tauMax := sub_pos.mpr hrhoMax
  have hlamMax_pos : 0 < lamMax := lt_of_lt_of_le hlamMin hlam
  have hα_nn : 0 ≤ α := le_trans (by positivity) hα
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [peakAoIMV_eq_repaired_add α x]
    exact ccpSurrogate_majorizes (repairedF2MV_le_tangent hα_nn x_k x)
  · exact ccpSurrogate_convexOn _ x_k
      (convexOn_repairedF1MV hlamMin hlam htauMin hrhoMax hα)

/-- Explicit Fréchet derivative functional of `repairedF2ST α β` at `x_k : ℝ × ℝ × ℝ`. -/
noncomputable def gradRepairedF2ST (α β : ℝ) (x_k : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (-α * x_k.2.1) •
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
    (-β * x_k.2.2) •
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

/-- Unapplied definitional equality for `gradRepairedF2ST`. -/
theorem gradRepairedF2ST_def (α β : ℝ) :
    gradRepairedF2ST α β = fun x_k ↦
      (-α * x_k.2.1) •
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
        (-β * x_k.2.2) •
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) := by
  unfold gradRepairedF2ST; rfl

/-- Pointwise evaluation of `gradRepairedF2ST`. -/
@[simp, grind =]
theorem gradRepairedF2ST_apply (α β : ℝ) (x_k p : ℝ × ℝ × ℝ) :
    gradRepairedF2ST α β x_k p = -α * x_k.2.1 * p.2.1 - β * x_k.2.2 * p.2.2 := by
  unfold gradRepairedF2ST
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul]; ring

/-- Exact concave tangent inequality for `repairedF2ST α β` when `0 ≤ α` and `0 ≤ β`. -/
theorem repairedF2ST_le_tangent {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (x_k x : ℝ × ℝ × ℝ) :
    repairedF2ST α β x ≤ repairedF2ST α β x_k + gradRepairedF2ST α β x_k (x - x_k) := by
  rw [repairedF2ST_apply, repairedF2ST_apply, gradRepairedF2ST_apply]
  simp only [Prod.snd_sub, Prod.fst_sub]
  nlinarith [sq_nonneg (x.2.1 - x_k.2.1), sq_nonneg (x.2.2 - x_k.2.2)]

/-- `ccpSurrogate` for the repaired ST DC split (`repairedF1ST`, `repairedF2ST`) majorizes
`peakAoIST` everywhere and is convex on the ST parameter box (`1 ≤ M_min`, `β ≥ (4 λ_min)⁻¹`). -/
theorem ccpSurrogate_repairedST_majorizes_and_convex
    {lamMin lamMax tauMin tauMax MMin MMax α β : ℝ} (hlamMin : 0 < lamMin)
    (hlam : lamMin ≤ lamMax) (htauMin : 0 ≤ tauMin) (hrhoMax : lamMax * tauMax < 1)
    (hMMin : 1 ≤ MMin) (hα : lamMax ^ 3 * tauMax ^ 2 / (1 - lamMax * tauMax) ^ 6 ≤ α)
    (hβ : (4 * lamMin)⁻¹ ≤ β) (x_k : ℝ × ℝ × ℝ) :
    (∀ x : ℝ × ℝ × ℝ, peakAoIST x.1 x.2.1 x.2.2 ≤
        ccpSurrogate (repairedF1ST α β) (repairedF2ST α β) (gradRepairedF2ST α β) x_k x) ∧
      ConvexOn ℝ (Icc lamMin lamMax ×ˢ Icc tauMin tauMax ×ˢ Icc MMin MMax)
        (ccpSurrogate (repairedF1ST α β) (repairedF2ST α β) (gradRepairedF2ST α β) x_k) := by
  have h1Max : 0 < 1 - lamMax * tauMax := sub_pos.mpr hrhoMax
  have hlamMax_pos : 0 < lamMax := lt_of_lt_of_le hlamMin hlam
  have hα_nn : 0 ≤ α := le_trans (by positivity) hα
  have hβ_nn : 0 ≤ β := le_trans (by positivity) hβ
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [peakAoIST_eq_repaired_add α β x]
    exact ccpSurrogate_majorizes (repairedF2ST_le_tangent hα_nn hβ_nn x_k x)
  · exact ccpSurrogate_convexOn _ x_k
      (convexOn_repairedF1ST hlamMin hlam htauMin hrhoMax hMMin hα hβ)

/-- Single-step descent for the repaired MV CCP subproblem (`0 ≤ α`). -/
theorem ccp_descent_repairedMV {α : ℝ} (hα : 0 ≤ α) {x_k x_next : ℝ × ℝ × ℝ}
    (hstep : ccpSurrogate (repairedF1MV α) (repairedF2MV α) (gradRepairedF2MV α) x_k x_next ≤
      ccpSurrogate (repairedF1MV α) (repairedF2MV α) (gradRepairedF2MV α) x_k x_k) :
    peakAoIMV x_next.1 x_next.2.1 x_next.2.2 ≤ peakAoIMV x_k.1 x_k.2.1 x_k.2.2 := by
  rw [peakAoIMV_eq_repaired_add α x_next, peakAoIMV_eq_repaired_add α x_k]
  exact ccp_descent (repairedF2MV_le_tangent hα x_k x_next) hstep

/-- Single-step descent for the repaired ST CCP subproblem (`0 ≤ α`, `0 ≤ β`). -/
theorem ccp_descent_repairedST {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {x_k x_next : ℝ × ℝ × ℝ}
    (hstep :
      ccpSurrogate (repairedF1ST α β) (repairedF2ST α β) (gradRepairedF2ST α β) x_k x_next ≤
        ccpSurrogate (repairedF1ST α β) (repairedF2ST α β) (gradRepairedF2ST α β) x_k x_k) :
    peakAoIST x_next.1 x_next.2.1 x_next.2.2 ≤ peakAoIST x_k.1 x_k.2.1 x_k.2.2 := by
  rw [peakAoIST_eq_repaired_add α β x_next, peakAoIST_eq_repaired_add α β x_k]
  exact ccp_descent (repairedF2ST_le_tangent hα hβ x_k x_next) hstep

/-- Repaired convex CCP subproblem feasibility for `P_2^{TM}` (`OP:ET-1-2`) replacing the unsafe
linearized stability condition with `safeStabilityLinearization`. -/
def IsSafeCCPFeasibleTM (N : ℕ) (B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax
    upsilonMin gamma : ℝ) (x_k x : ℝ × ℝ × ℝ × ℝ) : Prop :=
  ((x.2.1 - tau_p) / (N : ℝ)) * tdmaTransmitPower N L gap x.2.1 tau_p B gamma ≤
      tau_p * x.2.2.2 ∧
    tau_p * x.2.2.2 ≤ E_bmax ∧
    tau_p ≤ x.2.1 ∧ x.2.1 ≤ tau_bmax ∧
    0 ≤ x.2.2.1 ∧ x.2.2.1 ≤ tau_smax ∧
    lam_min ≤ x.1 ∧ x.1 ≤ lam_max ∧
    safeStabilityLinearization x_k.1 x_k.2.1 x.1 x.2.1 < 1 ∧
    upsilonMin ≤ tdmaEE N L gap x.2.1 tau_p B gamma

/-- Propositional unfolding of `IsSafeCCPFeasibleTM`. -/
@[simp, grind =]
theorem isSafeCCPFeasibleTM_iff (N : ℕ) (B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax
    upsilonMin gamma : ℝ) (x_k x : ℝ × ℝ × ℝ × ℝ) :
    IsSafeCCPFeasibleTM N B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin gamma
        x_k x ↔
      ((x.2.1 - tau_p) / (N : ℝ)) * tdmaTransmitPower N L gap x.2.1 tau_p B gamma ≤
          tau_p * x.2.2.2 ∧
        tau_p * x.2.2.2 ≤ E_bmax ∧
        tau_p ≤ x.2.1 ∧ x.2.1 ≤ tau_bmax ∧
        0 ≤ x.2.2.1 ∧ x.2.2.1 ≤ tau_smax ∧
        lam_min ≤ x.1 ∧ x.1 ≤ lam_max ∧
        safeStabilityLinearization x_k.1 x_k.2.1 x.1 x.2.1 < 1 ∧
        upsilonMin ≤ tdmaEE N L gap x.2.1 tau_p B gamma := by
  unfold IsSafeCCPFeasibleTM; exact Iff.rfl

/-- Every feasible point of the repaired CCP subproblem `IsSafeCCPFeasibleTM` satisfies the original
feasibility predicate `IsFeasibleTM`. -/
theorem safeCCPFeasibleTM_mem_feasibleTM {N : ℕ} {B L gap tau_p tau_bmax tau_smax lam_min lam_max
    E_bmax upsilonMin gamma : ℝ} (hlam : 0 < lam_min) (hτp : 0 < tau_p)
    {x_k x : ℝ × ℝ × ℝ × ℝ}
    (hx : IsSafeCCPFeasibleTM N B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin
      gamma x_k x) :
    IsFeasibleTM N B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin gamma x := by
  rw [isSafeCCPFeasibleTM_iff] at hx
  rw [isFeasibleTM_iff]
  have hρ0 : 0 < x.1 * x.2.1 :=
    mul_pos (lt_of_lt_of_le hlam hx.2.2.2.2.2.2.1) (lt_of_lt_of_le hτp hx.2.2.1)
  have hρ1 : x.1 * x.2.1 < 1 := by
    have hs := hx.2.2.2.2.2.2.2.2.1
    rw [safeStabilityLinearization_apply] at hs
    exact safeStabilityLinearization_implies_lt_one hs
  exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1,
    hx.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.1, hρ0, hρ1, hx.2.2.2.2.2.2.2.2.2⟩

/-- Recursive feasibility of CCP: any point `x_k` satisfying `IsFeasibleTM` satisfies
`IsSafeCCPFeasibleTM` at anchor `x_k`. -/
theorem safeCCPFeasibleTM_self {N : ℕ} {B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax
    upsilonMin gamma : ℝ} {x_k : ℝ × ℝ × ℝ × ℝ}
    (hx : IsFeasibleTM N B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin gamma
      x_k) :
    IsSafeCCPFeasibleTM N B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin gamma
      x_k x_k := by
  rw [isFeasibleTM_iff] at hx
  rw [isSafeCCPFeasibleTM_iff, safeStabilityLinearization_self]
  exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1,
    hx.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.2.2⟩

private lemma convex_comb_le4 {x y a b M : ℝ} (hx : x ≤ M) (hy : y ≤ M) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) : a * x + b * y ≤ M := by
  calc a * x + b * y ≤ a * M + b * M :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = M := by rw [← add_mul, hab, one_mul]

private lemma le_convex_comb4 {x y a b m : ℝ} (hx : m ≤ x) (hy : m ≤ y) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) : m ≤ a * x + b * y := by
  calc m = a * m + b * m := by rw [← add_mul, hab, one_mul]
    _ ≤ a * x + b * y :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

private lemma convex_comb_lt4 {x y a b M : ℝ} (hx : x < M) (hy : y < M) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) : a * x + b * y < M := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy
  · have h1 := mul_lt_mul_of_pos_left hx ha_pos
    have h2 := mul_le_mul_of_nonneg_left hy.le hb
    have h3 : a * M + b * M = M := by rw [← add_mul, hab, one_mul]
    linarith

private lemma convex_safeCCPFeasible_aux {N : ℕ} (hN : 0 < N)
    {B L gap tau_p tau_bmax z_min z_max lam_min lam_max E_bmax rhs_EE upsilonMin gamma : ℝ}
    (hB : 0 < B) (hL : 0 < L) (hgap : 0 ≤ gap) (hυ : 0 < upsilonMin) (hγ : 0 < gamma)
    (ee : ℝ → ℝ) (hee_apply : ∀ tau_b, ee tau_b = rhs_EE / ((tau_b - tau_p) *
      tdmaTransmitPower N L gap tau_b tau_p B gamma))
    (hee_ge : ∀ {tau_b}, tau_p < tau_b → (ee tau_b ≥ upsilonMin ↔
      upsilonMin * slotPowerCost ((gap + 1) * (N : ℝ) * L / B) (tau_b - tau_p) ≤
        rhs_EE * gamma))
    (x_k : ℝ × ℝ × ℝ × ℝ) :
    Convex ℝ {x : ℝ × ℝ × ℝ × ℝ |
      ((x.2.1 - tau_p) / (N : ℝ)) * tdmaTransmitPower N L gap x.2.1 tau_p B gamma ≤
          tau_p * x.2.2.2 ∧
        tau_p * x.2.2.2 ≤ E_bmax ∧ tau_p ≤ x.2.1 ∧ x.2.1 ≤ tau_bmax ∧
        z_min ≤ x.2.2.1 ∧ x.2.2.1 ≤ z_max ∧ lam_min ≤ x.1 ∧ x.1 ≤ lam_max ∧
        safeStabilityLinearization x_k.1 x_k.2.1 x.1 x.2.1 < 1 ∧
        upsilonMin ≤ ee x.2.1} := by
  have hc : 0 < (gap + 1) * (N : ℝ) * L / B := by positivity
  intro x hx y hy a b ha hb hab
  rw [Set.mem_ofPred_eq] at hx hy ⊢
  rcases hx with ⟨hxE, hxEb, hxτlo, hxτhi, hxz0, hxz1, hxl0, hxl1, hxsafe, hxEE⟩
  rcases hy with ⟨hyE, hyEb, hyτlo, hyτhi, hyz0, hyz1, hyl0, hyl1, hysafe, hyEE⟩
  have hτx : tau_p < x.2.1 := by
    refine lt_of_le_of_ne hxτlo fun heq ↦ ?_
    rw [hee_apply, ← heq, sub_self, zero_mul, div_zero] at hxEE; linarith
  have hτy : tau_p < y.2.1 := by
    refine lt_of_le_of_ne hyτlo fun heq ↦ ?_
    rw [hee_apply, ← heq, sub_self, zero_mul, div_zero] at hyEE; linarith
  have hτz : tau_p < (a • x + b • y).2.1 := (convex_Ioi tau_p) hτx hτy ha hb hab
  have h1s : (a • x + b • y).1 = a * x.1 + b * y.1 := by simp [smul_eq_mul]
  have h2s : (a • x + b • y).2.1 = a * x.2.1 + b * y.2.1 := by simp [smul_eq_mul]
  have h3s : (a • x + b • y).2.2.1 = a * x.2.2.1 + b * y.2.2.1 := by simp [smul_eq_mul]
  have h4s : (a • x + b • y).2.2.2 = a * x.2.2.2 + b * y.2.2.2 := by simp [smul_eq_mul]
  have hdiff : (a • x + b • y).2.1 - tau_p = a • (x.2.1 - tau_p) + b • (y.2.1 - tau_p) := by
    rw [h2s]; simp only [smul_eq_mul]
    calc a * x.2.1 + b * y.2.1 - tau_p = a * x.2.1 + b * y.2.1 - (a + b) * tau_p := by
          rw [hab, one_mul]
      _ = a * (x.2.1 - tau_p) + b * (y.2.1 - tau_p) := by ring
  have hcost := (convexOn_slotPowerCost hc).2 (sub_pos.mpr hτx) (sub_pos.mpr hτy) ha hb hab
  rw [← hdiff] at hcost; simp only [smul_eq_mul] at hcost
  have hEx' : ((N : ℝ) * gamma)⁻¹ *
      slotPowerCost ((gap + 1) * (N : ℝ) * L / B) (x.2.1 - tau_p) ≤ tau_p * x.2.2.2 := by
    rwa [← tdmaEnergy_eq_slotPowerCost hN hτx hB hγ]
  have hEy' : ((N : ℝ) * gamma)⁻¹ *
      slotPowerCost ((gap + 1) * (N : ℝ) * L / B) (y.2.1 - tau_p) ≤ tau_p * y.2.2.2 := by
    rwa [← tdmaEnergy_eq_slotPowerCost hN hτy hB hγ]
  have hEEx := (hee_ge hτx).mp hxEE
  have hEEy := (hee_ge hτy).mp hyEE
  have hsafe := (convexOn_safeStabilityLinearization x_k.1 x_k.2.1).2 (mem_univ (x.1, x.2.1))
    (mem_univ (y.1, y.2.1)) ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hsafe
  have hsafe_lt : safeStabilityLinearization x_k.1 x_k.2.1
      (a • x + b • y).1 (a • x + b • y).2.1 < 1 := by
    rw [h1s, h2s]; exact lt_of_le_of_lt hsafe (convex_comb_lt4 hxsafe hysafe ha hb hab)
  have hE_z : ((a • x + b • y).2.1 - tau_p) / (N : ℝ) *
      tdmaTransmitPower N L gap (a • x + b • y).2.1 tau_p B gamma ≤
        tau_p * (a • x + b • y).2.2.2 := by
    have hmul := mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ ((N : ℝ) * gamma)⁻¹)
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hEx' ha) (mul_le_mul_of_nonneg_left hEy' hb)
    have hrhs : ((N : ℝ) * gamma)⁻¹ *
        slotPowerCost ((gap + 1) * (N : ℝ) * L / B) ((a • x + b • y).2.1 - tau_p) ≤
        tau_p * (a • x + b • y).2.2.2 := by
      rw [h4s]; linarith
    rwa [tdmaEnergy_eq_slotPowerCost (N := N) hN (L := L) (gap := gap) hτz hB hγ]
  have hEE_z : upsilonMin ≤ ee (a • x + b • y).2.1 := by
    rw [← ge_iff_le, hee_ge hτz]
    have hmul := mul_le_mul_of_nonneg_left hcost hυ.le
    have hcomb := convex_comb_le4 hEEx hEEy ha hb hab
    linarith
  refine ⟨hE_z, ?_, hτz.le, ?_, ?_, ?_, ?_, ?_, hsafe_lt, hEE_z⟩
  · rw [h4s, show tau_p * (a * x.2.2.2 + b * y.2.2.2) =
      a * (tau_p * x.2.2.2) + b * (tau_p * y.2.2.2) by ring]
    exact convex_comb_le4 hxEb hyEb ha hb hab
  · rw [h2s]; exact convex_comb_le4 hxτhi hyτhi ha hb hab
  · rw [h3s]; exact le_convex_comb4 hxz0 hyz0 ha hb hab
  · rw [h3s]; exact convex_comb_le4 hxz1 hyz1 ha hb hab
  · rw [h1s]; exact le_convex_comb4 hxl0 hyl0 ha hb hab
  · rw [h1s]; exact convex_comb_le4 hxl1 hyl1 ha hb hab

/-- Joint 4D convexity of the repaired CCP subproblem feasible set `IsSafeCCPFeasibleTM`. -/
theorem convex_safeCCPFeasibleTM {N : ℕ} (hN : 0 < N) {B L gap tau_p tau_bmax tau_smax lam_min
    lam_max E_bmax upsilonMin gamma : ℝ} (hB : 0 < B) (hL : 0 < L) (hgap : 0 ≤ gap)
    (hυ : 0 < upsilonMin) (hγ : 0 < gamma) (x_k : ℝ × ℝ × ℝ × ℝ) :
    Convex ℝ {x : ℝ × ℝ × ℝ × ℝ |
      IsSafeCCPFeasibleTM N B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin
        gamma x_k x} := by
  have heq : {x : ℝ × ℝ × ℝ × ℝ |
      IsSafeCCPFeasibleTM N B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin
        gamma x_k x} =
      {x : ℝ × ℝ × ℝ × ℝ |
        ((x.2.1 - tau_p) / (N : ℝ)) * tdmaTransmitPower N L gap x.2.1 tau_p B gamma ≤
            tau_p * x.2.2.2 ∧
          tau_p * x.2.2.2 ≤ E_bmax ∧ tau_p ≤ x.2.1 ∧ x.2.1 ≤ tau_bmax ∧
          0 ≤ x.2.2.1 ∧ x.2.2.1 ≤ tau_smax ∧ lam_min ≤ x.1 ∧ x.1 ≤ lam_max ∧
          safeStabilityLinearization x_k.1 x_k.2.1 x.1 x.2.1 < 1 ∧
          upsilonMin ≤ tdmaEE N L gap x.2.1 tau_p B gamma} := by
    ext x; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, isSafeCCPFeasibleTM_iff]
  rw [heq]
  exact convex_safeCCPFeasible_aux hN hB hL hgap hυ hγ
    (fun tau_b ↦ tdmaEE N L gap tau_b tau_p B gamma)
    (fun tau_b ↦ tdmaEE_apply N L gap tau_b tau_p B gamma)
    (fun hτ ↦ tdmaEE_ge_iff hN hL hgap hB hτ hγ) x_k

/-- Repaired convex CCP subproblem feasibility for `P_2^{ST}` (`OP:ET-2-2`). -/
def IsSafeCCPFeasibleST (N : ℕ) (B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax
    upsilonMin gamma : ℝ) (x_k x : ℝ × ℝ × ℝ × ℝ) : Prop :=
  ((x.2.1 - tau_p) / (N : ℝ)) * tdmaTransmitPower N L gap x.2.1 tau_p B gamma ≤
      tau_p * x.2.2.2 ∧
    tau_p * x.2.2.2 ≤ E_bmax ∧
    tau_p ≤ x.2.1 ∧ x.2.1 ≤ tau_bmax ∧
    M_min ≤ x.2.2.1 ∧ x.2.2.1 ≤ M_max ∧
    lam_min ≤ x.1 ∧ x.1 ≤ lam_max ∧
    safeStabilityLinearization x_k.1 x_k.2.1 x.1 x.2.1 < 1 ∧
    upsilonMin ≤ tdmaSTEE N L gap x.2.1 tau_p B gamma

/-- Propositional unfolding of `IsSafeCCPFeasibleST`. -/
@[simp, grind =]
theorem isSafeCCPFeasibleST_iff (N : ℕ) (B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax
    upsilonMin gamma : ℝ) (x_k x : ℝ × ℝ × ℝ × ℝ) :
    IsSafeCCPFeasibleST N B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax upsilonMin gamma
        x_k x ↔
      ((x.2.1 - tau_p) / (N : ℝ)) * tdmaTransmitPower N L gap x.2.1 tau_p B gamma ≤
          tau_p * x.2.2.2 ∧
        tau_p * x.2.2.2 ≤ E_bmax ∧
        tau_p ≤ x.2.1 ∧ x.2.1 ≤ tau_bmax ∧
        M_min ≤ x.2.2.1 ∧ x.2.2.1 ≤ M_max ∧
        lam_min ≤ x.1 ∧ x.1 ≤ lam_max ∧
        safeStabilityLinearization x_k.1 x_k.2.1 x.1 x.2.1 < 1 ∧
        upsilonMin ≤ tdmaSTEE N L gap x.2.1 tau_p B gamma := by
  unfold IsSafeCCPFeasibleST; exact Iff.rfl

/-- Every feasible point of `IsSafeCCPFeasibleST` satisfies `IsFeasibleST`. -/
theorem safeCCPFeasibleST_mem_feasibleST {N : ℕ} {B L gap tau_p tau_bmax M_min M_max lam_min lam_max
    E_bmax upsilonMin gamma : ℝ} (hlam : 0 < lam_min) (hτp : 0 < tau_p)
    {x_k x : ℝ × ℝ × ℝ × ℝ}
    (hx : IsSafeCCPFeasibleST N B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax upsilonMin
      gamma x_k x) :
    IsFeasibleST N B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax upsilonMin
      gamma x := by
  rw [isSafeCCPFeasibleST_iff] at hx
  rw [isFeasibleST_iff]
  have hρ0 : 0 < x.1 * x.2.1 :=
    mul_pos (lt_of_lt_of_le hlam hx.2.2.2.2.2.2.1) (lt_of_lt_of_le hτp hx.2.2.1)
  have hρ1 : x.1 * x.2.1 < 1 := by
    have hs := hx.2.2.2.2.2.2.2.2.1
    rw [safeStabilityLinearization_apply] at hs
    exact safeStabilityLinearization_implies_lt_one hs
  exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1,
    hx.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.1, hρ0, hρ1, hx.2.2.2.2.2.2.2.2.2⟩

/-- Anchor self-feasibility of `IsSafeCCPFeasibleST` for any feasible `x_k` of `IsFeasibleST`. -/
theorem safeCCPFeasibleST_self {N : ℕ} {B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax
    upsilonMin gamma : ℝ} {x_k : ℝ × ℝ × ℝ × ℝ}
    (hx : IsFeasibleST N B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax upsilonMin gamma
      x_k) :
    IsSafeCCPFeasibleST N B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax upsilonMin gamma
      x_k x_k := by
  rw [isFeasibleST_iff] at hx
  rw [isSafeCCPFeasibleST_iff, safeStabilityLinearization_self]
  exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1,
    hx.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.2.2.2⟩

/-- Joint 4D convexity of the repaired CCP subproblem feasible set `IsSafeCCPFeasibleST`. -/
theorem convex_safeCCPFeasibleST {N : ℕ} (hN : 0 < N) {B L gap tau_p tau_bmax M_min M_max
    lam_min lam_max E_bmax upsilonMin gamma : ℝ} (hB : 0 < B) (hL : 0 < L) (hgap : 0 ≤ gap)
    (hυ : 0 < upsilonMin) (hγ : 0 < gamma) (x_k : ℝ × ℝ × ℝ × ℝ) :
    Convex ℝ {x : ℝ × ℝ × ℝ × ℝ |
      IsSafeCCPFeasibleST N B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax upsilonMin
        gamma x_k x} := by
  have heq : {x : ℝ × ℝ × ℝ × ℝ |
      IsSafeCCPFeasibleST N B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax upsilonMin
        gamma x_k x} =
      {x : ℝ × ℝ × ℝ × ℝ |
        ((x.2.1 - tau_p) / (N : ℝ)) * tdmaTransmitPower N L gap x.2.1 tau_p B gamma ≤
            tau_p * x.2.2.2 ∧
          tau_p * x.2.2.2 ≤ E_bmax ∧ tau_p ≤ x.2.1 ∧ x.2.1 ≤ tau_bmax ∧
          M_min ≤ x.2.2.1 ∧ x.2.2.1 ≤ M_max ∧ lam_min ≤ x.1 ∧ x.1 ≤ lam_max ∧
          safeStabilityLinearization x_k.1 x_k.2.1 x.1 x.2.1 < 1 ∧
          upsilonMin ≤ tdmaSTEE N L gap x.2.1 tau_p B gamma} := by
    ext x; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, isSafeCCPFeasibleST_iff]
  rw [heq]
  exact convex_safeCCPFeasible_aux hN hB hL hgap hυ hγ
    (fun tau_b ↦ tdmaSTEE N L gap tau_b tau_p B gamma)
    (fun tau_b ↦ tdmaSTEE_apply N L gap tau_b tau_p B gamma)
    (fun hτ ↦ tdmaSTEE_ge_iff hN hL hgap hB hτ hγ) x_k

/-! ### 3. Section V-A Joint Feasibility Witness Across All Six Protocols -/

private lemma two_rpow_11_div_1500_lt : (2 : ℝ) ^ ((11 : ℝ) / 1500) < 51 / 50 := by
  have hbern : (2 : ℝ) < (51 / 50 : ℝ) ^ (100 : ℕ) := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 50 by norm_num) 100
    rw [show (1 : ℝ) + 1 / 50 = 51 / 50 by norm_num] at h1
    linarith
  calc (2 : ℝ) ^ ((11 : ℝ) / 1500)
      < (2 : ℝ) ^ ((100 : ℝ)⁻¹) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    _ < ((51 / 50 : ℝ) ^ (100 : ℕ)) ^ ((100 : ℝ)⁻¹) :=
        Real.rpow_lt_rpow (by norm_num) hbern (by positivity)
    _ = 51 / 50 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num

private lemma one_lt_two_rpow_11_div_1500 : (1 : ℝ) < (2 : ℝ) ^ ((11 : ℝ) / 1500) :=
  Real.one_lt_rpow (by norm_num) (by norm_num)

/-- Non-vacuous joint feasibility witness across all six optimization problems (`P_1^{TM}`,
`P_1^{ST}`, `P^{FM}`, `P^{FS}`, `P^{NM}`, `P^{NS}`) and the repaired convex CCP subproblems
`IsSafeCCPFeasibleTM` / `IsSafeCCPFeasibleST` on Section V-A system parameters (`N = 10`,
`B = 5e6`, `L = 100`, `gap = 0.1`, `τ_p = 0.01`, `τ_b = 0.04`, `τ_s = 0.01`, `λ = 15`, `M = 3`). -/
theorem section5_joint_feasibility_witness :
    let N : ℕ := 10
    let B : ℝ := 5e6
    let B_sub : ℝ := fdmaSubBandwidth B 0 N
    let L : ℝ := 100
    let gap : ℝ := 0.1
    let tau_p : ℝ := 0.01
    let tau_b : ℝ := 0.04
    let tau_bmax : ℝ := 0.04
    let tau_s : ℝ := 0.01
    let tau_smax : ℝ := 0.02
    let lam : ℝ := 15
    let lam_min : ℝ := 1
    let lam_max : ℝ := 15
    let M : ℝ := 3
    let M_min : ℝ := 1
    let M_max : ℝ := 5
    let E_bmax : ℝ := 0.04
    let upsilonMin : ℝ := 1
    let h_p : ℝ := pathLossChannelGain 1 4 2
    let Phi_r : ℝ := ehReceivedPower 0.9 4 h_p 4
    let h_sq : ℝ := h_p ^ 2
    let N_0 : ℝ := (10 : ℝ) ^ (-19 : ℤ)
    let gamma_T : ℝ := nomaChannelGain h_sq B N_0
    let gamma_F : ℝ := fdmaChannelGain h_sq B_sub N_0
    let x_mv : ℝ × ℝ × ℝ × ℝ := (lam, tau_b, tau_s, Phi_r)
    let x_st : ℝ × ℝ × ℝ × ℝ := (lam, tau_b, M, Phi_r)
    IsFeasibleTM N B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin
      gamma_T x_mv ∧
    IsFeasibleST N B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax upsilonMin
      gamma_T x_st ∧
    IsFeasibleFM B_sub L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin
      gamma_F x_mv ∧
    IsFeasibleFS N B_sub L gap tau_p tau_p tau_bmax M_min M_max lam_min lam_max E_bmax upsilonMin
      gamma_F x_st ∧
    IsFeasibleNM N B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin
      gamma_T x_mv ∧
    IsFeasibleNS N B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax upsilonMin
      gamma_T x_st ∧
    IsSafeCCPFeasibleTM N B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin
      gamma_T x_mv x_mv ∧
    IsSafeCCPFeasibleST N B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax upsilonMin
      gamma_T x_st x_st ∧
    0 < peakAoIMV lam tau_b tau_s ∧ 0 < peakAoIST lam tau_b M := by
  dsimp only
  have hPhi_eq : ehReceivedPower 0.9 4 (pathLossChannelGain 1 4 2) 4 = 9 / 40000 := by
    rw [ehReceivedPower_apply, pathLossChannelGain_apply]; norm_num
  have hgamT : nomaChannelGain (pathLossChannelGain 1 4 2 ^ 2) 5e6 ((10 : ℝ) ^ (-19 : ℤ)) =
      15625 / 2 := by
    rw [nomaChannelGain_apply, pathLossChannelGain_apply]; norm_num
  have hBsub : fdmaSubBandwidth 5e6 0 10 = 5e5 := by
    rw [fdmaSubBandwidth_zero_guard]; norm_num
  have hgamF : fdmaChannelGain (pathLossChannelGain 1 4 2 ^ 2) (fdmaSubBandwidth 5e6 0 10)
      ((10 : ℝ) ^ (-19 : ℤ)) = 78125 := by
    rw [fdmaChannelGain_apply, hBsub, pathLossChannelGain_apply]; norm_num
  have hexpT : (0.1 + 1) * (10 : ℝ) * 100 / ((0.04 - 0.01) * 5e6) = 11 / 1500 := by norm_num
  have hexpF : (0.1 + 1) * (100 : ℝ) / ((0.04 - 0.01) * 5e5) = 11 / 1500 := by norm_num
  have hlo := one_lt_two_rpow_11_div_1500
  have hhi := two_rpow_11_div_1500_lt
  have hTM : IsFeasibleTM 10 5e6 100 0.1 0.01 0.04 0.02 1 15 0.04 1
      (nomaChannelGain (pathLossChannelGain 1 4 2 ^ 2) 5e6 ((10 : ℝ) ^ (-19 : ℤ)))
      (15, 0.04, 0.01, ehReceivedPower 0.9 4 (pathLossChannelGain 1 4 2) 4) := by
    rw [isFeasibleTM_iff, tdmaEE_apply, tdmaTransmitPower_apply, hgamT, hPhi_eq]
    dsimp only; push_cast; rw [hexpT]
    refine ⟨by nlinarith, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hST : IsFeasibleST 10 5e6 100 0.1 0.01 0.04 1 5 1 15 0.04 1
      (nomaChannelGain (pathLossChannelGain 1 4 2 ^ 2) 5e6 ((10 : ℝ) ^ (-19 : ℤ)))
      (15, 0.04, 3, ehReceivedPower 0.9 4 (pathLossChannelGain 1 4 2) 4) := by
    rw [isFeasibleST_iff, tdmaSTEE_apply, tdmaTransmitPower_apply, hgamT, hPhi_eq]
    dsimp only; push_cast; rw [hexpT]
    refine ⟨by nlinarith, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [le_div_iff₀ (by positivity)]; nlinarith
  refine ⟨hTM, hST, ?_, ?_, ?_, ?_, safeCCPFeasibleTM_self hTM, safeCCPFeasibleST_self hST,
    peakAoIMV_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    peakAoIST_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · rw [isFeasibleFM_iff, fdmaMVEE_apply, fdmaTransmitPower_apply, hgamF, hBsub, hPhi_eq]
    dsimp only; rw [hexpF]; refine ⟨by nlinarith, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [isFeasibleFS_iff, fdmaSTEE_apply, fdmaTransmitPower_apply, hgamF, hBsub, hPhi_eq]
    dsimp only; push_cast; rw [hexpF]; refine ⟨by nlinarith, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, ?_⟩
    rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [isFeasibleNM_iff, nomaEE_apply, nomaSumTransmitPower_apply, hgamT, hPhi_eq]
    dsimp only; push_cast; rw [hexpT]; refine ⟨by nlinarith, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [isFeasibleNS_iff, nomaEE_apply, nomaSumTransmitPower_apply, hgamT, hPhi_eq]
    dsimp only; push_cast; rw [hexpT]; refine ⟨by nlinarith, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [le_div_iff₀ (by positivity)]; nlinarith

/-! ### 4. Two-Level Bilevel Convergence of Algorithm 1 Across All Six Formulations -/

/-- Bilevel convergence of Algorithm 1: `V(λ) = inf_{q ∈ S} f(λ, q)` is
`L_lip`-Lipschitz and `elsBestVal` over the `K + 1` ELS grid points converges from above to
`inf_{(λ, q) ∈ [λ_min, min λ_max λ_hi] × S} f(λ, q)` as `K → ∞`. -/
theorem els_fiber_convergence {Q : Type*} (f : ℝ → Q → ℝ) (S : Set Q) (hSne : S.Nonempty)
    {lam_min lam_max lam_hi L_lip B₀ : ℝ} (hle : lam_min ≤ min lam_max lam_hi) (hL : 0 ≤ L_lip)
    (hbdd : ∀ lam ∈ Icc lam_min (min lam_max lam_hi), ∀ q ∈ S, B₀ ≤ f lam q)
    (hlip : ∀ q ∈ S, ∀ x ∈ Icc lam_min (min lam_max lam_hi),
      ∀ y ∈ Icc lam_min (min lam_max lam_hi), |f x q - f y q| ≤ L_lip * |x - y|) :
    let u := min lam_max lam_hi
    let V (lam : ℝ) := sInf ((fun q ↦ f lam q) '' S)
    let opt := sInf ((fun p : ℝ × Q ↦ f p.1 p.2) '' (Icc lam_min u ×ˢ S))
    let els (K : ℕ) := elsBestVal (fun k ↦ V (elsGridPoint lam_min lam_max lam_hi⁻¹ K k)) K
    (∀ K : ℕ, 0 < K → opt ≤ els K) ∧ Tendsto els atTop (𝓝 opt) := by
  dsimp only
  set u : ℝ := min lam_max lam_hi
  set I : Set ℝ := Icc lam_min u
  set V : ℝ → ℝ := fun lam ↦ sInf ((fun q ↦ f lam q) '' S)
  set opt : ℝ := sInf ((fun p : ℝ × Q ↦ f p.1 p.2) '' (I ×ˢ S))
  have hI_ne : I.Nonempty := ⟨lam_min, le_rfl, hle⟩
  have hfib_bdd : ∀ lam ∈ I, BddBelow ((fun q ↦ f lam q) '' S) := fun lam hlam ↦
    ⟨B₀, by rintro _ ⟨q, hq, rfl⟩; exact hbdd lam hlam q hq⟩
  have hV_sub : ∀ x ∈ I, ∀ y ∈ I, V x - V y ≤ L_lip * |x - y| := fun x hx y hy ↦ by
    have hle_y : V x - L_lip * |x - y| ≤ V y := by
      refine le_csInf (hSne.image _) ?_; rintro _ ⟨q, hq, rfl⟩
      have hVx : V x ≤ f x q := csInf_le (hfib_bdd x hx) ⟨q, hq, rfl⟩
      have hxy : f x q - f y q ≤ L_lip * |x - y| := (abs_sub_le_iff.mp (hlip q hq x hx y hy)).1
      linarith
    linarith
  have hV_lip : ∀ x ∈ I, ∀ y ∈ I, |V x - V y| ≤ L_lip * |x - y| := fun x hx y hy ↦
    abs_sub_le_iff.mpr ⟨hV_sub x hx y hy, by rw [abs_sub_comm]; exact hV_sub y hy x hx⟩
  have hV_bdd : BddBelow (V '' I) := ⟨B₀, by
    rintro _ ⟨lam, hlam, rfl⟩
    exact le_csInf (hSne.image _) (by rintro _ ⟨q, hq, rfl⟩; exact hbdd lam hlam q hq)⟩
  have hprod_bdd : BddBelow ((fun p : ℝ × Q ↦ f p.1 p.2) '' (I ×ˢ S)) :=
    ⟨B₀, by rintro _ ⟨⟨lam, q⟩, ⟨hlam, hq⟩, rfl⟩; exact hbdd lam hlam q hq⟩
  have hopt_eq : sInf (V '' I) = opt := le_antisymm
    (le_csInf ((hI_ne.prod hSne).image _) (by
      rintro _ ⟨⟨lam, q⟩, ⟨hlam, hq⟩, rfl⟩
      exact (csInf_le hV_bdd ⟨lam, hlam, rfl⟩).trans (csInf_le (hfib_bdd lam hlam) ⟨q, hq, rfl⟩)))
    (le_csInf (hI_ne.image _) (by
      rintro _ ⟨lam, hlam, rfl⟩
      exact le_csInf (hSne.image _) (by
        rintro _ ⟨q, hq, rfl⟩; exact csInf_le hprod_bdd ⟨(lam, q), ⟨hlam, hq⟩, rfl⟩)))
  have hconv := els_lipschitz_convergence V hle hL hV_bdd hV_lip
  dsimp only at hconv; rwa [hopt_eq] at hconv

private lemma els_fiber_box_aux (P : ℝ × ℝ × ℝ × ℝ → Prop) (S : Set (ℝ × ℝ × ℝ)) {Z : Set ℝ}
    {obj : ℝ → ℝ → ℝ → ℝ} {tau_p tau_bmax lam_min lam_max L_z B₀ : ℝ}
    (hmin : 0 < lam_min) (hle : lam_min ≤ lam_max) (hτp : 0 < tau_p)
    (hstab : lam_max * tau_bmax < 1) (hL_z : 0 ≤ L_z) (hne : {x : ℝ × ℝ × ℝ × ℝ | P x}.Nonempty)
    (hS_bounds : ∀ q ∈ S, tau_p ≤ q.1 ∧ q.1 ≤ tau_bmax ∧ q.2.1 ∈ Z)
    (hbdd_obj : ∀ lam tau_b z, lam ∈ Icc lam_min lam_max → tau_p ≤ tau_b → tau_b ≤ tau_bmax →
      z ∈ Z → B₀ ≤ obj lam tau_b z)
    (hlip_obj : ∀ x y tau_b z, x ∈ Icc lam_min lam_max → y ∈ Icc lam_min lam_max →
      0 ≤ tau_b → lam_max * tau_b < 1 → z ∈ Z →
      |obj x tau_b z - obj y tau_b z| ≤ (tau_b ^ 2 / (2 * (1 - lam_max * tau_b) ^ 2) + L_z) *
        |x - y|)
    (hP_iff : ∀ x : ℝ × ℝ × ℝ × ℝ, P x ↔ lam_min ≤ x.1 ∧ x.1 ≤ lam_max ∧ x.2 ∈ S) :
    let opt := sInf ((fun x : ℝ × ℝ × ℝ × ℝ ↦ obj x.1 x.2.1 x.2.2.1) '' {x | P x})
    let els (K : ℕ) := elsBestVal (fun k ↦
      let lam := elsGridPoint lam_min lam_max tau_bmax K k
      sInf ((fun q : ℝ × ℝ × ℝ ↦ obj lam q.1 q.2.1) '' {q | P (lam, q)})) K
    (∀ K : ℕ, 0 < K → opt ≤ els K) ∧ Tendsto els atTop (𝓝 opt) := by
  dsimp only
  have hSne : S.Nonempty := by obtain ⟨x₀, hx₀⟩ := hne; exact ⟨x₀.2, ((hP_iff x₀).mp hx₀).2.2⟩
  have hτbmax : 0 < tau_bmax := by
    obtain ⟨q₀, hq₀⟩ :=
      hSne; exact lt_of_lt_of_le hτp ((hS_bounds q₀ hq₀).1.trans (hS_bounds q₀ hq₀).2.1)
  have hlamMax : 0 < lam_max := lt_of_lt_of_le hmin hle
  have hlt : lam_max < tau_bmax⁻¹ := by rw [← one_div]; exact (lt_div_iff₀ hτbmax).mpr (by linarith)
  have hmin_eq : min lam_max tau_bmax⁻¹ = lam_max := min_eq_left hlt.le
  have hu_inv : tau_bmax⁻¹⁻¹ = tau_bmax := inv_inv tau_bmax
  set L_lip : ℝ := tau_bmax ^ 2 / (2 * (1 - lam_max * tau_bmax) ^ 2) + L_z
  have hL : 0 ≤ L_lip := by positivity
  have hbdd : ∀ lam ∈ Icc lam_min (min lam_max tau_bmax⁻¹), ∀ q ∈ S, B₀ ≤ obj lam q.1 q.2.1 := by
    intro lam hlam q hq; rw [hmin_eq] at hlam
    exact hbdd_obj lam q.1 q.2.1 hlam (hS_bounds q hq).1 (hS_bounds q hq).2.1 (hS_bounds q hq).2.2
  have hlip : ∀ q ∈ S, ∀ x ∈ Icc lam_min (min lam_max tau_bmax⁻¹),
      ∀ y ∈ Icc lam_min (min lam_max tau_bmax⁻¹),
      |obj x q.1 q.2.1 - obj y q.1 q.2.1| ≤ L_lip * |x - y| := by
    intro q hq x hx y hy; rw [hmin_eq] at hx hy
    obtain ⟨hqlo, hqhi, hqz⟩ := hS_bounds q hq
    have hq1_nn : 0 ≤ q.1 := (lt_of_lt_of_le hτp hqlo).le
    have huq : lam_max * q.1 < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hqhi hlamMax.le) hstab
    have hbase := hlip_obj x y q.1 q.2.1 hx hy hq1_nn huq hqz
    have h1max : 0 < 1 - lam_max * tau_bmax := sub_pos.mpr hstab
    have h1q : 1 - lam_max * tau_bmax ≤ 1 - lam_max * q.1 :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left hqhi hlamMax.le) 1
    have hsq1 : (1 - lam_max * tau_bmax) ^ 2 ≤ (1 - lam_max * q.1) ^ 2 := by
      rw [sq, sq]; exact mul_le_mul h1q h1q h1max.le (h1max.le.trans h1q)
    have hsq2 : q.1 ^ 2 ≤ tau_bmax ^ 2 := by
      rw [sq, sq]; exact mul_le_mul hqhi hqhi hq1_nn hτbmax.le
    have hdiv : q.1 ^ 2 / (2 * (1 - lam_max * q.1) ^ 2) ≤
        tau_bmax ^ 2 / (2 * (1 - lam_max * tau_bmax) ^ 2) :=
      div_le_div₀ (sq_nonneg tau_bmax) hsq2 (by positivity) (by linarith)
    exact hbase.trans (mul_le_mul_of_nonneg_right (by dsimp [L_lip]; linarith) (abs_nonneg _))
  have hle_min : lam_min ≤ min lam_max tau_bmax⁻¹ := by rw [hmin_eq]; exact hle
  have hconv := els_fiber_convergence (fun lam (q : ℝ × ℝ × ℝ) ↦ obj lam q.1 q.2.1)
    S hSne (lam_hi := tau_bmax⁻¹) (B₀ := B₀) hle_min hL hbdd hlip
  dsimp only at hconv
  have hset_eq : {x : ℝ × ℝ × ℝ × ℝ | P x} = Icc lam_min (min lam_max tau_bmax⁻¹) ×ˢ S := by
    ext ⟨lam, q⟩; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, hP_iff, hmin_eq,
      and_assoc]
  have hels_eq : ∀ K : ℕ, 0 < K →
      elsBestVal (fun k ↦
        sInf ((fun q : ℝ × ℝ × ℝ ↦ obj (elsGridPoint lam_min lam_max tau_bmax K k) q.1 q.2.1) ''
          {q | P (elsGridPoint lam_min lam_max tau_bmax K k, q)})) K =
      elsBestVal (fun k ↦
        sInf ((fun q : ℝ × ℝ × ℝ ↦
          obj (elsGridPoint lam_min lam_max tau_bmax⁻¹⁻¹ K k) q.1 q.2.1) '' S)) K := by
    intro K hK; rw [elsBestVal_apply, elsBestVal_apply]
    refine Finset.inf'_congr (s := Finset.range (K + 1)) (t := Finset.range (K + 1))
      Finset.nonempty_range_add_one rfl fun k hk ↦ ?_
    have hgk : elsGridPoint lam_min lam_max tau_bmax K k ∈ Icc lam_min lam_max := by
      have hm := elsGridPoint_mem_Icc (lam_min := lam_min) (lam_max := lam_max) (tau_b := tau_bmax)
        hle_min hK (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      rwa [hmin_eq] at hm
    have hfib_eq : {q | P (elsGridPoint lam_min lam_max tau_bmax K k, q)} = S := by
      ext q; simp only [Set.mem_ofPred_eq, hP_iff, hgk.1, hgk.2, true_and]
    rw [hu_inv, hfib_eq]
  rw [hset_eq]
  exact ⟨fun K hK ↦ (hels_eq K hK).symm ▸ hconv.1 K hK,
    hconv.2.congr' (Filter.eventually_atTop.mpr ⟨1, fun K hK ↦ (hels_eq K hK).symm⟩)⟩

private lemma els_fiber_mv_aux (P : ℝ × ℝ × ℝ × ℝ → Prop) (S : Set (ℝ × ℝ × ℝ))
    {tau_p tau_bmax lam_min lam_max : ℝ}
    (hmin : 0 < lam_min) (hle : lam_min ≤ lam_max) (hτp : 0 < tau_p)
    (hstab : lam_max * tau_bmax < 1) (hne : {x : ℝ × ℝ × ℝ × ℝ | P x}.Nonempty)
    (hS_bounds : ∀ q ∈ S, tau_p ≤ q.1 ∧ q.1 ≤ tau_bmax ∧ 0 ≤ q.2.1)
    (hP_iff : ∀ x : ℝ × ℝ × ℝ × ℝ, P x ↔ lam_min ≤ x.1 ∧ x.1 ≤ lam_max ∧ x.2 ∈ S) :
    let opt := sInf ((fun x : ℝ × ℝ × ℝ × ℝ ↦ peakAoIMV x.1 x.2.1 x.2.2.1) '' {x | P x})
    let els (K : ℕ) := elsBestVal (fun k ↦
      let lam := elsGridPoint lam_min lam_max tau_bmax K k
      sInf ((fun q : ℝ × ℝ × ℝ ↦ peakAoIMV lam q.1 q.2.1) '' {q | P (lam, q)})) K
    (∀ K : ℕ, 0 < K → opt ≤ els K) ∧ Tendsto els atTop (𝓝 opt) := by
  refine els_fiber_box_aux P S (Z := Ici 0) (L_z := lam_min⁻¹ ^ 2) (B₀ := 0)
    hmin hle hτp hstab (by positivity) hne hS_bounds (fun lam tau_b z hlam hτ0 hτ1 hz ↦ ?_)
    (fun x y tau_b z hx hy hτ0 huq _ ↦ peakAoIMV_abs_sub_le hmin hτ0 huq hx hy) hP_iff
  have hτ : 0 < tau_b := lt_of_lt_of_le hτp hτ0
  exact (peakAoIMV_pos (lt_of_lt_of_le hmin hlam.1) hτ.le
    (lt_of_le_of_lt (mul_le_mul hlam.2 hτ1 hτ.le (lt_of_lt_of_le hmin hle).le) hstab) hz).le

private lemma els_fiber_st_aux (P : ℝ × ℝ × ℝ × ℝ → Prop) (S : Set (ℝ × ℝ × ℝ))
    {tau_p tau_bmax M_min M_max lam_min lam_max : ℝ}
    (hmin : 0 < lam_min) (hle : lam_min ≤ lam_max) (hτp : 0 < tau_p)
    (hstab : lam_max * tau_bmax < 1) (hne : {x : ℝ × ℝ × ℝ × ℝ | P x}.Nonempty)
    (hS_bounds : ∀ q ∈ S, tau_p ≤ q.1 ∧ q.1 ≤ tau_bmax ∧ M_min ≤ q.2.1 ∧ q.2.1 ≤ M_max)
    (hP_iff : ∀ x : ℝ × ℝ × ℝ × ℝ, P x ↔ lam_min ≤ x.1 ∧ x.1 ≤ lam_max ∧ x.2 ∈ S) :
    let opt := sInf ((fun x : ℝ × ℝ × ℝ × ℝ ↦ peakAoIST x.1 x.2.1 x.2.2.1) '' {x | P x})
    let els (K : ℕ) := elsBestVal (fun k ↦
      let lam := elsGridPoint lam_min lam_max tau_bmax K k
      sInf ((fun q : ℝ × ℝ × ℝ ↦ peakAoIST lam q.1 q.2.1) '' {q | P (lam, q)})) K
    (∀ K : ℕ, 0 < K → opt ≤ els K) ∧ Tendsto els atTop (𝓝 opt) := by
  set M_abs : ℝ := max |M_min + 1| |M_max + 1|
  have hMabs : 0 ≤ M_abs := le_trans (abs_nonneg _) (le_max_left _ _)
  refine els_fiber_box_aux P S (Z := Icc M_min M_max) (L_z := M_abs / (2 * lam_min ^ 2))
    (B₀ := -|M_min - 1| / (2 * lam_min)) hmin hle hτp hstab (by positivity) hne hS_bounds
    (fun lam tau_b z hlam hτ0 hτ1 hz ↦ ?_) (fun x y tau_b z hx hy hτ0 huq hz ↦ ?_) hP_iff
  · have hlam_pos : 0 < lam := lt_of_lt_of_le hmin hlam.1
    have hτ : 0 < tau_b := lt_of_lt_of_le hτp hτ0
    have hrho : lam * tau_b < 1 :=
      lt_of_le_of_lt (mul_le_mul hlam.2 hτ1 hτ.le (lt_of_lt_of_le hmin hle).le) hstab
    have h1 : 0 < 1 - lam * tau_b := sub_pos.mpr hrho
    have hq_nn : 0 ≤ tau_b + lam * tau_b ^ 2 / (2 * (1 - lam * tau_b)) + lam⁻¹ := by positivity
    have hb1 : -|M_min - 1| / (2 * lam_min) ≤ -|M_min - 1| / (2 * lam) := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith [hlam.1])
    have hb2 : -|M_min - 1| / (2 * lam) ≤ (z - 1) / (2 * lam) :=
      div_le_div_of_nonneg_right ((neg_abs_le _).trans (by linarith [hz.1])) (by positivity)
    rw [peakAoIST_apply]; linarith
  · have hbase := peakAoIST_abs_sub_le (M := z) hmin hτ0 huq hx hy
    have hMabs_le : |z + 1| ≤ M_abs := abs_le.mpr
      ⟨((neg_le_neg (le_max_left _ _)).trans (neg_abs_le _)).trans (by linarith [hz.1]),
        (by linarith [hz.2] : z + 1 ≤ M_max + 1).trans ((le_abs_self _).trans (le_max_right _ _))⟩
    have hdiv2 : |z + 1| / (2 * lam_min ^ 2) ≤ M_abs / (2 * lam_min ^ 2) :=
      div_le_div_of_nonneg_right hMabs_le (by positivity)
    exact hbase.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

private lemma stab_of_box {lam_min lam_max tau_p tau_bmax lam tau_b : ℝ}
    (hmin : 0 < lam_min) (hle : lam_min ≤ lam_max) (hτp : 0 < tau_p)
    (hstab : lam_max * tau_bmax < 1) (hlam0 : lam_min ≤ lam) (hlam1 : lam ≤ lam_max)
    (hτ0 : tau_p ≤ tau_b) (hτ1 : tau_b ≤ tau_bmax) : 0 < lam * tau_b ∧ lam * tau_b < 1 := by
  have hτ : 0 < tau_b := lt_of_lt_of_le hτp hτ0
  exact ⟨mul_pos (lt_of_lt_of_le hmin hlam0) hτ,
    lt_of_le_of_lt (mul_le_mul hlam1 hτ1 hτ.le (lt_of_lt_of_le hmin hle).le) hstab⟩

private lemma box_iff_11 {C1 C2 C3 C4 C5 : Prop} {lam_min lam_max tau_p tau_bmax lam tau_b : ℝ}
    (hmin : 0 < lam_min) (hle : lam_min ≤ lam_max) (hτp : 0 < tau_p)
    (hstab : lam_max * tau_bmax < 1) :
    (C1 ∧ C2 ∧ tau_p ≤ tau_b ∧ tau_b ≤ tau_bmax ∧ C3 ∧ C4 ∧
      lam_min ≤ lam ∧ lam ≤ lam_max ∧ 0 < lam * tau_b ∧ lam * tau_b < 1 ∧ C5) ↔
    lam_min ≤ lam ∧ lam ≤ lam_max ∧
      (C1 ∧ C2 ∧ tau_p ≤ tau_b ∧ tau_b ≤ tau_bmax ∧ C3 ∧ C4 ∧ C5) := by
  refine ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, _, h9⟩ ↦
    ⟨h7, h8, h1, h2, h3, h4, h5, h6, h9⟩, fun ⟨h7, h8, h1, h2, h3, h4, h5, h6, h9⟩ ↦ ?_⟩
  obtain ⟨hr0, hr1⟩ := stab_of_box hmin hle hτp hstab h7 h8 h3 h4
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hr0, hr1, h9⟩

/-- Two-level Algorithm 1 convergence for TDMA-MV (`P_1^{TM}`, `OP:ET-1-1`). -/
theorem els_feasibleTM_convergence {N : ℕ} {B L gap tau_p tau_bmax tau_smax lam_min lam_max
    E_bmax upsilonMin gamma : ℝ} (hmin : 0 < lam_min) (hle : lam_min ≤ lam_max)
    (hτp : 0 < tau_p) (hstab : lam_max * tau_bmax < 1)
    (hne : {x : ℝ × ℝ × ℝ × ℝ |
      IsFeasibleTM N B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin gamma
        x}.Nonempty) :
    let opt := sInf ((fun x : ℝ × ℝ × ℝ × ℝ ↦ peakAoIMV x.1 x.2.1 x.2.2.1) ''
      {x | IsFeasibleTM N B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin gamma
        x})
    let els (K : ℕ) := elsBestVal (fun k ↦
      let lam := elsGridPoint lam_min lam_max tau_bmax K k
      sInf ((fun q : ℝ × ℝ × ℝ ↦ peakAoIMV lam q.1 q.2.1) ''
        {q | IsFeasibleTM N B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin gamma
          (lam, q)})) K
    (∀ K : ℕ, 0 < K → opt ≤ els K) ∧ Tendsto els atTop (𝓝 opt) :=
  els_fiber_mv_aux _ {q | ((q.1 - tau_p) / (N : ℝ)) *
      tdmaTransmitPower N L gap q.1 tau_p B gamma ≤ tau_p * q.2.2 ∧
      tau_p * q.2.2 ≤ E_bmax ∧ tau_p ≤ q.1 ∧ q.1 ≤ tau_bmax ∧
      0 ≤ q.2.1 ∧ q.2.1 ≤ tau_smax ∧ upsilonMin ≤ tdmaEE N L gap q.1 tau_p B gamma}
    hmin hle hτp hstab hne (fun _ hq ↦ ⟨hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1⟩)
    (fun x ↦ by rw [isFeasibleTM_iff]; exact box_iff_11 hmin hle hτp hstab)

/-- Two-level Algorithm 1 convergence for TDMA-ST (`P_1^{ST}`, `OP:ST-1`). -/
theorem els_feasibleST_convergence {N : ℕ} {B L gap tau_p tau_bmax M_min M_max lam_min lam_max
    E_bmax upsilonMin gamma : ℝ} (hmin : 0 < lam_min) (hle : lam_min ≤ lam_max)
    (hτp : 0 < tau_p) (hstab : lam_max * tau_bmax < 1)
    (hne : {x : ℝ × ℝ × ℝ × ℝ |
      IsFeasibleST N B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax upsilonMin gamma
        x}.Nonempty) :
    let opt := sInf ((fun x : ℝ × ℝ × ℝ × ℝ ↦ peakAoIST x.1 x.2.1 x.2.2.1) ''
      {x | IsFeasibleST N B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax upsilonMin gamma
        x})
    let els (K : ℕ) := elsBestVal (fun k ↦
      let lam := elsGridPoint lam_min lam_max tau_bmax K k
      sInf ((fun q : ℝ × ℝ × ℝ ↦ peakAoIST lam q.1 q.2.1) ''
        {q | IsFeasibleST N B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax upsilonMin
          gamma (lam, q)})) K
    (∀ K : ℕ, 0 < K → opt ≤ els K) ∧ Tendsto els atTop (𝓝 opt) :=
  els_fiber_st_aux _ {q | ((q.1 - tau_p) / (N : ℝ)) *
      tdmaTransmitPower N L gap q.1 tau_p B gamma ≤ tau_p * q.2.2 ∧
      tau_p * q.2.2 ≤ E_bmax ∧ tau_p ≤ q.1 ∧ q.1 ≤ tau_bmax ∧
      M_min ≤ q.2.1 ∧ q.2.1 ≤ M_max ∧ upsilonMin ≤ tdmaSTEE N L gap q.1 tau_p B gamma}
    hmin hle hτp hstab hne (fun _ hq ↦ ⟨hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1⟩)
    (fun x ↦ by rw [isFeasibleST_iff]; exact box_iff_11 hmin hle hτp hstab)

/-- Two-level Algorithm 1 convergence for FDMA-MV (`P^{FM}`, `OP:EF-1`). -/
theorem els_feasibleFM_convergence {B_sub L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax
    upsilonMin gamma : ℝ} (hmin : 0 < lam_min) (hle : lam_min ≤ lam_max)
    (hτp : 0 < tau_p) (hstab : lam_max * tau_bmax < 1)
    (hne : {x : ℝ × ℝ × ℝ × ℝ |
      IsFeasibleFM B_sub L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin gamma
        x}.Nonempty) :
    let opt := sInf ((fun x : ℝ × ℝ × ℝ × ℝ ↦ peakAoIMV x.1 x.2.1 x.2.2.1) ''
      {x | IsFeasibleFM B_sub L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin gamma
        x})
    let els (K : ℕ) := elsBestVal (fun k ↦
      let lam := elsGridPoint lam_min lam_max tau_bmax K k
      sInf ((fun q : ℝ × ℝ × ℝ ↦ peakAoIMV lam q.1 q.2.1) ''
        {q | IsFeasibleFM B_sub L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin
          gamma (lam, q)})) K
    (∀ K : ℕ, 0 < K → opt ≤ els K) ∧ Tendsto els atTop (𝓝 opt) :=
  els_fiber_mv_aux _ {q | (q.1 - tau_p) * fdmaTransmitPower L gap q.1 tau_p B_sub gamma ≤
      tau_p * q.2.2 ∧ tau_p * q.2.2 ≤ E_bmax ∧ tau_p ≤ q.1 ∧ q.1 ≤ tau_bmax ∧
      0 ≤ q.2.1 ∧ q.2.1 ≤ tau_smax ∧ upsilonMin ≤ fdmaMVEE L gap q.1 tau_p B_sub gamma}
    hmin hle hτp hstab hne (fun _ hq ↦ ⟨hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1⟩)
    (fun x ↦ by rw [isFeasibleFM_iff]; exact box_iff_11 hmin hle hτp hstab)

/-- Two-level Algorithm 1 convergence for FDMA-ST (`P^{FS}`, `OP:FST-1`). -/
theorem els_feasibleFS_convergence {N : ℕ} {B_sub L gap tau_p tau_bmin tau_bmax M_min M_max
    lam_min lam_max E_bmax upsilonMin gamma : ℝ} (hmin : 0 < lam_min) (hle : lam_min ≤ lam_max)
    (hτp : 0 < tau_p) (hstab : lam_max * tau_bmax < 1)
    (hne : {x : ℝ × ℝ × ℝ × ℝ |
      IsFeasibleFS N B_sub L gap tau_p tau_bmin tau_bmax M_min M_max lam_min lam_max E_bmax
        upsilonMin gamma x}.Nonempty) :
    let opt := sInf ((fun x : ℝ × ℝ × ℝ × ℝ ↦ peakAoIST x.1 x.2.1 x.2.2.1) ''
      {x | IsFeasibleFS N B_sub L gap tau_p tau_bmin tau_bmax M_min M_max lam_min lam_max E_bmax
        upsilonMin gamma x})
    let els (K : ℕ) := elsBestVal (fun k ↦
      let lam := elsGridPoint lam_min lam_max tau_bmax K k
      sInf ((fun q : ℝ × ℝ × ℝ ↦ peakAoIST lam q.1 q.2.1) ''
        {q | IsFeasibleFS N B_sub L gap tau_p tau_bmin tau_bmax M_min M_max lam_min lam_max E_bmax
          upsilonMin gamma (lam, q)})) K
    (∀ K : ℕ, 0 < K → opt ≤ els K) ∧ Tendsto els atTop (𝓝 opt) :=
  els_fiber_st_aux _ {q | (q.1 - tau_p) * fdmaTransmitPower L gap q.1 tau_p B_sub gamma ≤
      tau_p * q.2.2 ∧ tau_p * q.2.2 ≤ E_bmax ∧ tau_p ≤ q.1 ∧ tau_bmin ≤ q.1 ∧
      q.1 ≤ tau_bmax ∧ M_min ≤ q.2.1 ∧ q.2.1 ≤ M_max ∧
      upsilonMin ≤ fdmaSTEE N L gap q.1 tau_p B_sub gamma}
    hmin hle hτp hstab hne (fun _ hq ↦ ⟨hq.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.1⟩)
    (fun x ↦ by
      rw [isFeasibleFS_iff]
      refine ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, h12⟩ ↦
        ⟨h8, h9, h1, h2, h3, h4, h5, h6, h7, h12⟩,
        fun ⟨h8, h9, h1, h2, h3, h4, h5, h6, h7, h12⟩ ↦ ?_⟩
      obtain ⟨hr0, hr1⟩ := stab_of_box hmin hle hτp hstab h8 h9 h3 h5
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hr0, hr1, h12⟩)

/-- Two-level Algorithm 1 convergence for PD-NOMA MV (`P^{NM}`, `OP:EN-1`). -/
theorem els_feasibleNM_convergence {N : ℕ} {B L gap tau_p tau_bmax tau_smax lam_min lam_max
    E_bmax upsilonMin gamma : ℝ} (hmin : 0 < lam_min) (hle : lam_min ≤ lam_max)
    (hτp : 0 < tau_p) (hstab : lam_max * tau_bmax < 1)
    (hne : {x : ℝ × ℝ × ℝ × ℝ |
      IsFeasibleNM N B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin gamma
        x}.Nonempty) :
    let opt := sInf ((fun x : ℝ × ℝ × ℝ × ℝ ↦ peakAoIMV x.1 x.2.1 x.2.2.1) ''
      {x | IsFeasibleNM N B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin gamma
        x})
    let els (K : ℕ) := elsBestVal (fun k ↦
      let lam := elsGridPoint lam_min lam_max tau_bmax K k
      sInf ((fun q : ℝ × ℝ × ℝ ↦ peakAoIMV lam q.1 q.2.1) ''
        {q | IsFeasibleNM N B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin
          gamma (lam, q)})) K
    (∀ K : ℕ, 0 < K → opt ≤ els K) ∧ Tendsto els atTop (𝓝 opt) :=
  els_fiber_mv_aux _ {q | (q.1 - tau_p) * nomaSumTransmitPower N L gap q.1 tau_p B gamma ≤
      tau_p * q.2.2 ∧ tau_p * q.2.2 ≤ E_bmax ∧ tau_p ≤ q.1 ∧ q.1 ≤ tau_bmax ∧
      0 ≤ q.2.1 ∧ q.2.1 ≤ tau_smax ∧ upsilonMin ≤ nomaEE N L gap q.1 tau_p B gamma}
    hmin hle hτp hstab hne (fun _ hq ↦ ⟨hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1⟩)
    (fun x ↦ by rw [isFeasibleNM_iff]; exact box_iff_11 hmin hle hτp hstab)

/-- Two-level Algorithm 1 convergence for PD-NOMA ST (`P^{NS}`, `OP:NST-1`). -/
theorem els_feasibleNS_convergence {N : ℕ} {B L gap tau_p tau_bmax M_min M_max lam_min lam_max
    E_bmax upsilonMin gamma : ℝ} (hmin : 0 < lam_min) (hle : lam_min ≤ lam_max)
    (hτp : 0 < tau_p) (hstab : lam_max * tau_bmax < 1)
    (hne : {x : ℝ × ℝ × ℝ × ℝ |
      IsFeasibleNS N B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax upsilonMin gamma
        x}.Nonempty) :
    let opt := sInf ((fun x : ℝ × ℝ × ℝ × ℝ ↦ peakAoIST x.1 x.2.1 x.2.2.1) ''
      {x | IsFeasibleNS N B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax upsilonMin gamma
        x})
    let els (K : ℕ) := elsBestVal (fun k ↦
      let lam := elsGridPoint lam_min lam_max tau_bmax K k
      sInf ((fun q : ℝ × ℝ × ℝ ↦ peakAoIST lam q.1 q.2.1) ''
        {q | IsFeasibleNS N B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax upsilonMin
          gamma (lam, q)})) K
    (∀ K : ℕ, 0 < K → opt ≤ els K) ∧ Tendsto els atTop (𝓝 opt) :=
  els_fiber_st_aux _ {q | (q.1 - tau_p) * nomaSumTransmitPower N L gap q.1 tau_p B gamma ≤
      tau_p * q.2.2 ∧ tau_p * q.2.2 ≤ E_bmax ∧ tau_p ≤ q.1 ∧ q.1 ≤ tau_bmax ∧
      M_min ≤ q.2.1 ∧ q.2.1 ≤ M_max ∧ upsilonMin ≤ nomaEE N L gap q.1 tau_p B gamma}
    hmin hle hτp hstab hne (fun _ hq ↦ ⟨hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1⟩)
    (fun x ↦ by rw [isFeasibleNS_iff]; exact box_iff_11 hmin hle hτp hstab)

/-! ### 5. Full-Constraint Refutations for Literal `P_2^{TM}`, `P_2^{ST}`, and Eq. (35) -/

/-- Literal CCP subproblem feasibility for `P_2^{TM}` (`OP:ET-1-2`) with un-repaired linearized
stability `λ τ_k + τ_b λ_k < 1 + λ_k τ_k`. -/
def IsLiteralCCPFeasibleTM (N : ℕ) (B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax
    upsilonMin gamma : ℝ) (x_k x : ℝ × ℝ × ℝ × ℝ) : Prop :=
  ((x.2.1 - tau_p) / (N : ℝ)) * tdmaTransmitPower N L gap x.2.1 tau_p B gamma ≤ tau_p * x.2.2.2 ∧
    tau_p * x.2.2.2 ≤ E_bmax ∧ tau_p ≤ x.2.1 ∧ x.2.1 ≤ tau_bmax ∧
    0 ≤ x.2.2.1 ∧ x.2.2.1 ≤ tau_smax ∧ lam_min ≤ x.1 ∧ x.1 ≤ lam_max ∧
    x.1 * x_k.2.1 + x.2.1 * x_k.1 < 1 + x_k.1 * x_k.2.1 ∧
    upsilonMin ≤ tdmaEE N L gap x.2.1 tau_p B gamma

/-- Propositional unfolding of `IsLiteralCCPFeasibleTM`. -/
@[simp, grind =]
theorem isLiteralCCPFeasibleTM_iff (N : ℕ) (B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax
    upsilonMin gamma : ℝ) (x_k x : ℝ × ℝ × ℝ × ℝ) :
    IsLiteralCCPFeasibleTM N B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin
        gamma x_k x ↔
      ((x.2.1 - tau_p) / (N : ℝ)) * tdmaTransmitPower N L gap x.2.1 tau_p B gamma ≤
          tau_p * x.2.2.2 ∧
        tau_p * x.2.2.2 ≤ E_bmax ∧ tau_p ≤ x.2.1 ∧ x.2.1 ≤ tau_bmax ∧
        0 ≤ x.2.2.1 ∧ x.2.2.1 ≤ tau_smax ∧ lam_min ≤ x.1 ∧ x.1 ≤ lam_max ∧
        x.1 * x_k.2.1 + x.2.1 * x_k.1 < 1 + x_k.1 * x_k.2.1 ∧
        upsilonMin ≤ tdmaEE N L gap x.2.1 tau_p B gamma := by unfold IsLiteralCCPFeasibleTM; rfl

/-- Full-constraint discrepancy refutation for `P_2^{TM}` (`OP:ET-1-2`) violating `1 < λ τ_b`. -/
theorem literal_P2TM_unstable_counterexample :
    ∃ (N : ℕ) (B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin gamma : ℝ)
        (x_k x : ℝ × ℝ × ℝ × ℝ),
      0 < N ∧ 0 < B ∧ 0 < L ∧ 0 < gap ∧ 0 < tau_p ∧ 0 < upsilonMin ∧ 0 < gamma ∧
        IsFeasibleTM N B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin gamma
          x_k ∧
        IsLiteralCCPFeasibleTM N B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin
          gamma x_k x ∧
        1 < x.1 * x.2.1 ∧
        ¬ IsFeasibleTM N B L gap tau_p tau_bmax tau_smax lam_min lam_max E_bmax upsilonMin gamma
          x := by
  refine ⟨1, 1, 1, 1, 1 / 4, 1, 1, 1 / 2, 2, 1000, 1 / 1000, 1,
    (1 / 2, 1 / 2, 1 / 2, 1000), (3 / 2, 3 / 4, 1 / 2, 1000),
    Nat.one_pos, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, by norm_num, fun h ↦ ?_⟩
  · rw [isFeasibleTM_iff, tdmaEE_apply, tdmaTransmitPower_apply]; norm_num
  · rw [isLiteralCCPFeasibleTM_iff, tdmaEE_apply, tdmaTransmitPower_apply]; norm_num
  · rw [isFeasibleTM_iff] at h; linarith [h.2.2.2.2.2.2.2.2.2.1]

/-- Literal CCP subproblem feasibility for `P_2^{ST}` (`OP:ET-2-2`) with un-repaired linearized
stability `λ τ_k + τ_b λ_k < 1 + λ_k τ_k`. -/
def IsLiteralCCPFeasibleST (N : ℕ) (B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax
    upsilonMin gamma : ℝ) (x_k x : ℝ × ℝ × ℝ × ℝ) : Prop :=
  ((x.2.1 - tau_p) / (N : ℝ)) * tdmaTransmitPower N L gap x.2.1 tau_p B gamma ≤ tau_p * x.2.2.2 ∧
    tau_p * x.2.2.2 ≤ E_bmax ∧ tau_p ≤ x.2.1 ∧ x.2.1 ≤ tau_bmax ∧
    M_min ≤ x.2.2.1 ∧ x.2.2.1 ≤ M_max ∧ lam_min ≤ x.1 ∧ x.1 ≤ lam_max ∧
    x.1 * x_k.2.1 + x.2.1 * x_k.1 < 1 + x_k.1 * x_k.2.1 ∧
    upsilonMin ≤ tdmaSTEE N L gap x.2.1 tau_p B gamma

/-- Propositional unfolding of `IsLiteralCCPFeasibleST`. -/
@[simp, grind =]
theorem isLiteralCCPFeasibleST_iff (N : ℕ) (B L gap tau_p tau_bmax M_min M_max lam_min lam_max
    E_bmax upsilonMin gamma : ℝ) (x_k x : ℝ × ℝ × ℝ × ℝ) :
    IsLiteralCCPFeasibleST N B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax upsilonMin
        gamma x_k x ↔
      ((x.2.1 - tau_p) / (N : ℝ)) * tdmaTransmitPower N L gap x.2.1 tau_p B gamma ≤
          tau_p * x.2.2.2 ∧
        tau_p * x.2.2.2 ≤ E_bmax ∧ tau_p ≤ x.2.1 ∧ x.2.1 ≤ tau_bmax ∧
        M_min ≤ x.2.2.1 ∧ x.2.2.1 ≤ M_max ∧ lam_min ≤ x.1 ∧ x.1 ≤ lam_max ∧
        x.1 * x_k.2.1 + x.2.1 * x_k.1 < 1 + x_k.1 * x_k.2.1 ∧
        upsilonMin ≤ tdmaSTEE N L gap x.2.1 tau_p B gamma := by unfold IsLiteralCCPFeasibleST; rfl

/-- Full-constraint discrepancy refutation for `P_2^{ST}` (`OP:ET-2-2`) violating `1 < λ τ_b`. -/
theorem literal_P2ST_unstable_counterexample :
    ∃ (N : ℕ) (B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax upsilonMin gamma : ℝ)
        (x_k x : ℝ × ℝ × ℝ × ℝ),
      0 < N ∧ 0 < B ∧ 0 < L ∧ 0 < gap ∧ 0 < tau_p ∧ 1 ≤ M_min ∧ 0 < upsilonMin ∧ 0 < gamma ∧
        IsFeasibleST N B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax upsilonMin gamma
          x_k ∧
        IsLiteralCCPFeasibleST N B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax
          upsilonMin gamma x_k x ∧
        1 < x.1 * x.2.1 ∧
        ¬ IsFeasibleST N B L gap tau_p tau_bmax M_min M_max lam_min lam_max E_bmax upsilonMin gamma
          x := by
  refine ⟨1, 1, 1, 1, 1 / 4, 1, 1, 3, 1 / 2, 2, 1000, 1 / 1000, 1,
    (1 / 2, 1 / 2, 2, 1000), (3 / 2, 3 / 4, 2, 1000), Nat.one_pos, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, by norm_num,
    fun h ↦ ?_⟩
  · rw [isFeasibleST_iff, tdmaSTEE_apply, tdmaTransmitPower_apply]; norm_num
  · rw [isLiteralCCPFeasibleST_iff, tdmaSTEE_apply, tdmaTransmitPower_apply]; norm_num
  · rw [isFeasibleST_iff] at h; linarith [h.2.2.2.2.2.2.2.2.2.1]

/-- Majorization failure for Eq. (35) (`eq:CCP_taylor`): at `x_k = (1/2, 1/2, 0)` and
`x = (3/2, 1/2, 0)`, the literal un-repaired first-order Taylor surrogate evaluates to `53/36 <
23/12 = peakAoIMV 3/2 (1/2) 0`. -/
theorem literal_ccpSurrogateMV_not_majorizes :
    let x_k : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, 0)
    let x : ℝ × ℝ × ℝ := (3 / 2, 1 / 2, 0)
    dcSplitF1MV x.1 x.2.1 x.2.2 + dcSplitF2MV x_k.1 x_k.2.1 +
      (x_k.2.1 ^ 2 / (2 * (1 - x_k.1 * x_k.2.1) ^ 2)) * (x.1 - x_k.1) +
      (1 / (2 * (1 - x_k.1 * x_k.2.1) ^ 2)) * (x.2.1 - x_k.2.1) <
    peakAoIMV x.1 x.2.1 x.2.2 := by
  dsimp only; rw [dcSplitF1MV_apply, dcSplitF2MV_apply, peakAoIMV_apply]; norm_num

/-- Majorization refutation for the literal first-order Taylor expansion of `peakAoIMV`
(`eq:CCP_taylor`): at `x_0 = (1/2, 1/2, 0)` and `x = (3/2, 1/2, 0)` in the stability domain,
the affine Taylor expansion evaluates to `-43/36 < 23/12 = peakAoIMV (3/2) (1/2) 0`. -/
theorem literal_eq35_fullTaylor_not_majorizes :
    let x_0 : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, 0)
    let x : ℝ × ℝ × ℝ := (3 / 2, 1 / 2, 0)
    0 < x_0.1 ∧ 0 < x_0.2.1 ∧ x_0.1 * x_0.2.1 < 1 ∧ 0 ≤ x_0.2.2 ∧
      0 < x.1 ∧ 0 < x.2.1 ∧ x.1 * x.2.1 < 1 ∧ 0 ≤ x.2.2 ∧
      peakAoIMV x_0.1 x_0.2.1 x_0.2.2 +
        (x_0.2.1 ^ 2 / (2 * (1 - x_0.1 * x_0.2.1) ^ 2) - x_0.1⁻¹ ^ 2) * (x.1 - x_0.1) +
        (1 / 2 + 1 / (2 * (1 - x_0.1 * x_0.2.1) ^ 2)) * (x.2.1 - x_0.2.1) +
        (1 / 2) * (x.2.2 - x_0.2.2) <
      peakAoIMV x.1 x.2.1 x.2.2 := by
  dsimp only; rw [peakAoIMV_apply, peakAoIMV_apply]; norm_num

end

end Papers.arxiv_2112_12326
