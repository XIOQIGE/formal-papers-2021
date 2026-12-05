module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Justin Dallant, John Iacono,
   "An Instance-optimal Algorithm for Bichromatic Rectangular Visibility", arXiv:2106.05638,
   https://arxiv.org/abs/2106.05638. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05638.BenOr
public import Papers.arxiv_2106_05638.LinQueryAlg
public import Papers.arxiv_2106_05638.UpperBound
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Impossibility of Instance-Optimality with Linear Queries (`main.tex:668-710`)

Formalizes Proposition 5 (`proposition_impossibility_linear_queries`, `main.tex:679-684`) on
standard Lean axioms by specializing any purportedly instance-optimal algebraic computation tree
`A` to the parameterized slope-`+1` family `D'`, truncating at the linear depth budget supplied by
`LinQueryAlg.linAlgForRank_linear_on_D`, and contradicting `BenOr.ben_or_open_bound` on the `n!`
open "No"-boxes. Also provides a concrete 4-point general-position witness confirming joint
non-vacuity of the main definitions and theorems.

## Main results

- `proposition_impossibility_linear_queries`: no algebraic computation tree `A` satisfies
  `T_A(S) ≤ C · T_{A'}(S)` for every general-position instance `S` and every correct algorithm
  `A' ∈ \mathcal{A}` (`main.tex:679-684`).
- `nondegenerate_bichromatic_witness`: concrete 4-point general-position witness confirming joint
  non-vacuity of `IsGeneralPosition`, `VisibleIn`, `ParticipatesIn`, `participatingPoints`,
  `visibleRedBluePairs`, `optParticipating`, and `optPairs`.
-/

namespace Papers.arxiv_2106_05638

open Topology

public section

/-! ### Part 1: The parameterized family `D'` and open-box frontier geometry (`main.tex:701-708`) -/

private theorem perm_surj' {n : ℕ} {σ : Fin n → ColoredPoint} {S : Finset ColoredPoint}
    (h : IsPermutationOf σ S) {w : ColoredPoint} (hw : w ∈ S) : ∃ i, σ i = w := by
  have : w ∈ Set.range σ := h.2.symm ▸ hw
  exact this

private def colorsD' (n : ℕ) : Fin (2 * n + 3) → Color := fun i ↦
  if i.1 < n then .blue
  else if i.1 < 2 * n then .red
  else if i.1 = 2 * n then .blue
  else .red

private noncomputable def sigmaD' (n : ℕ) (u : Fin n → ℝ) : Fin (2 * n + 3) → ColoredPoint :=
  fun i ↦
    if h1 : i.1 < n then ⟨u ⟨i.1, h1⟩, u ⟨i.1, h1⟩ - 1 / 2, .blue⟩
    else if i.1 < 2 * n then ⟨((i.1 - n : ℕ) : ℝ) + 1, ((i.1 - n : ℕ) : ℝ), .red⟩
    else if i.1 = 2 * n then ⟨-10, (n : ℝ) + 10, .blue⟩
    else if i.1 = 2 * n + 1 then ⟨-9, (n : ℝ) + 11, .red⟩
    else ⟨(n : ℝ) + 10, -10, .red⟩

private theorem sigmaD'_color (n : ℕ) (u : Fin n → ℝ) (i : Fin (2 * n + 3)) :
    (sigmaD' n u i).color = colorsD' n i := by
  simp only [sigmaD', colorsD']
  split_ifs <;> rfl

private noncomputable def setD' (n : ℕ) (u : Fin n → ℝ) : Finset ColoredPoint :=
  by classical exact Finset.univ.image (sigmaD' n u)

private def pIdxD' (n : ℕ) : Fin (2 * n + 3) := ⟨2 * n + 2, by omega⟩

private def b0IdxD' (n : ℕ) : Fin (2 * n + 3) := ⟨2 * n, by omega⟩

private def r0IdxD' (n : ℕ) : Fin (2 * n + 3) := ⟨2 * n + 1, by omega⟩

private theorem sigmaD'_b0 (n : ℕ) (u : Fin n → ℝ) :
    sigmaD' n u (b0IdxD' n) = ⟨-10, (n : ℝ) + 10, .blue⟩ := by
  have h1 : ¬(2 * n < n) := by omega
  simp [sigmaD', b0IdxD', h1]

private theorem sigmaD'_r0 (n : ℕ) (u : Fin n → ℝ) :
    sigmaD' n u (r0IdxD' n) = ⟨-9, (n : ℝ) + 11, .red⟩ := by
  have h1 : ¬(2 * n + 1 < n) := by omega
  have h2 : ¬(2 * n + 1 < 2 * n) := by omega
  simp [sigmaD', r0IdxD', h1, h2]

private theorem sigmaD'_p (n : ℕ) (u : Fin n → ℝ) :
    sigmaD' n u (pIdxD' n) = ⟨(n : ℝ) + 10, -10, .red⟩ := by
  have h1 : ¬(2 * n + 2 < n) := by omega
  have h2 : ¬(2 * n + 2 < 2 * n) := by omega
  simp [sigmaD', pIdxD', h1, h2]

private theorem sigmaD'_blue (n : ℕ) (u : Fin n → ℝ) (j : Fin n) :
    sigmaD' n u ⟨j.1, by omega⟩ = ⟨u j, u j - 1 / 2, .blue⟩ := by
  simp [sigmaD', j.2]

private theorem sigmaD'_red (n : ℕ) (u : Fin n → ℝ) (k : Fin n) :
    sigmaD' n u ⟨n + k.1, by omega⟩ = ⟨((k : ℕ) : ℝ) + 1, ((k : ℕ) : ℝ), .red⟩ := by
  have h1 : ¬(n + k.1 < n) := by omega
  have h2 : n + k.1 < 2 * n := by omega
  have h3 : n + k.1 - n = k.1 := by omega
  simp [sigmaD', h1, h2, h3]

private theorem sigmaD'_gp_of_coords {n : ℕ} {u : Fin n → ℝ}
    (hx : Function.Injective fun i : Fin (2 * n + 3) ↦ (sigmaD' n u i).x)
    (hy : Function.Injective fun i : Fin (2 * n + 3) ↦ (sigmaD' n u i).y) :
    IsGeneralPosition (setD' n u) ∧ IsPermutationOf (sigmaD' n u) (setD' n u) := by
  classical
  have hinj : Function.Injective (sigmaD' n u) := fun i j h ↦ hx (congrArg ColoredPoint.x h)
  have hperm : IsPermutationOf (sigmaD' n u) (setD' n u) := by
    refine ⟨hinj, ?_⟩
    ext w
    simp [setD']
  exact ⟨IsNonDegenerate.isGeneralPosition_of_isPermutationOf ⟨hx, hy⟩ hperm, hperm⟩

private theorem sigmaD'_gp_and_D {n : ℕ} (hn : 1 ≤ n) {u : Fin n → ℝ}
    (hbnd : ∀ j : Fin n, 0 < u j ∧ u j < (n : ℝ) + 3 / 2)
    (hinjU : Function.Injective u)
    (hnoIntX : ∀ j : Fin n, ∀ k : Fin n, u j ≠ ((k : ℕ) : ℝ) + 1)
    (hnoIntY : ∀ j : Fin n, ∀ k : Fin n, u j - 1 / 2 ≠ ((k : ℕ) : ℝ)) :
    IsGeneralPosition (setD' n u) ∧ IsPermutationOf (sigmaD' n u) (setD' n u) ∧
      ∃ hD : IsInDWitness (setD' n u) (sigmaD' n u (pIdxD' n)),
        (∃ q ∈ setD' n u, q ≠ hD.b0 ∧ q ≠ hD.r0 ∧ q ≠ sigmaD' n u (pIdxD' n) ∧ q.color = .red) ∧
        (∃ q ∈ setD' n u,
          q ≠ hD.b0 ∧ q ≠ hD.r0 ∧ q ≠ sigmaD' n u (pIdxD' n) ∧ q.color = .blue) := by
  have hxInj : Function.Injective fun i : Fin (2 * n + 3) ↦ (sigmaD' n u i).x := by
    intro i j hEq
    dsimp only at hEq
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    by_cases hi1 : i.1 < n
    · have hxi : (sigmaD' n u i).x = u ⟨i.1, hi1⟩ := by simp [sigmaD', hi1]
      have ⟨hui1, hui2⟩ := hbnd ⟨i.1, hi1⟩
      by_cases hj1 : j.1 < n
      · have hxj : (sigmaD' n u j).x = u ⟨j.1, hj1⟩ := by simp [sigmaD', hj1]
        rw [hxi, hxj] at hEq
        have heqF : (⟨i.1, hi1⟩ : Fin n) = ⟨j.1, hj1⟩ := hinjU hEq
        exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) heqF)
      · by_cases hj2 : j.1 < 2 * n
        · have hxj : (sigmaD' n u j).x = ((j.1 - n : ℕ) : ℝ) + 1 := by simp [sigmaD', hj1, hj2]
          rw [hxi, hxj] at hEq
          exact absurd hEq (hnoIntX ⟨i.1, hi1⟩ ⟨j.1 - n, by omega⟩)
        · have hxj : (sigmaD' n u j).x = -10 ∨ (sigmaD' n u j).x = -9 ∨
              (sigmaD' n u j).x = (n : ℝ) + 10 := by
            simp only [sigmaD', hj1, hj2, ↓reduceDIte, ↓reduceIte]; split_ifs <;> tauto
          rcases hxj with h | h | h <;> linarith
    · by_cases hi2 : i.1 < 2 * n
      · have hxi : (sigmaD' n u i).x = ((i.1 - n : ℕ) : ℝ) + 1 := by simp [sigmaD', hi1, hi2]
        have hki0 : (0 : ℝ) ≤ ((i.1 - n : ℕ) : ℝ) := Nat.cast_nonneg _
        have hkin : ((i.1 - n : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : i.1 - n < n)
        by_cases hj1 : j.1 < n
        · have hxj : (sigmaD' n u j).x = u ⟨j.1, hj1⟩ := by simp [sigmaD', hj1]
          rw [hxi, hxj] at hEq
          exact absurd hEq.symm (hnoIntX ⟨j.1, hj1⟩ ⟨i.1 - n, by omega⟩)
        · by_cases hj2 : j.1 < 2 * n
          · have hxj : (sigmaD' n u j).x = ((j.1 - n : ℕ) : ℝ) + 1 := by simp [sigmaD', hj1, hj2]
            rw [hxi, hxj] at hEq
            have hNat : i.1 - n = j.1 - n := by
              exact_mod_cast (by linarith : ((i.1 - n : ℕ) : ℝ) = ((j.1 - n : ℕ) : ℝ))
            exact Fin.ext (by omega)
          · have hxj : (sigmaD' n u j).x = -10 ∨ (sigmaD' n u j).x = -9 ∨
                (sigmaD' n u j).x = (n : ℝ) + 10 := by
              simp only [sigmaD', hj1, hj2, ↓reduceDIte, ↓reduceIte]; split_ifs <;> tauto
            rcases hxj with h | h | h <;> linarith
      · by_cases hj1 : j.1 < n
        · have hxj : (sigmaD' n u j).x = u ⟨j.1, hj1⟩ := by simp [sigmaD', hj1]
          have ⟨huj1, huj2⟩ := hbnd ⟨j.1, hj1⟩
          have hxi : (sigmaD' n u i).x = -10 ∨ (sigmaD' n u i).x = -9 ∨
              (sigmaD' n u i).x = (n : ℝ) + 10 := by
            simp only [sigmaD', hi1, hi2, ↓reduceDIte, ↓reduceIte]; split_ifs <;> tauto
          rcases hxi with h | h | h <;> linarith
        · by_cases hj2 : j.1 < 2 * n
          · have hxj : (sigmaD' n u j).x = ((j.1 - n : ℕ) : ℝ) + 1 := by simp [sigmaD', hj1, hj2]
            have hkj0 : (0 : ℝ) ≤ ((j.1 - n : ℕ) : ℝ) := Nat.cast_nonneg _
            have hkjn : ((j.1 - n : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : j.1 - n < n)
            have hxi : (sigmaD' n u i).x = -10 ∨ (sigmaD' n u i).x = -9 ∨
                (sigmaD' n u i).x = (n : ℝ) + 10 := by
              simp only [sigmaD', hi1, hi2, ↓reduceDIte, ↓reduceIte]; split_ifs <;> tauto
            rcases hxi with h | h | h <;> linarith
          · simp only [sigmaD', hi1, hi2, hj1, hj2, ↓reduceDIte, ↓reduceIte] at hEq
            split_ifs at hEq <;> first | exact Fin.ext (by omega) | linarith
  have hyInj : Function.Injective fun i : Fin (2 * n + 3) ↦ (sigmaD' n u i).y := by
    intro i j hEq
    dsimp only at hEq
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    by_cases hi1 : i.1 < n
    · have hyi : (sigmaD' n u i).y = u ⟨i.1, hi1⟩ - 1 / 2 := by simp [sigmaD', hi1]
      have ⟨hui1, hui2⟩ := hbnd ⟨i.1, hi1⟩
      by_cases hj1 : j.1 < n
      · have hyj : (sigmaD' n u j).y = u ⟨j.1, hj1⟩ - 1 / 2 := by simp [sigmaD', hj1]
        rw [hyi, hyj] at hEq
        have heqF : (⟨i.1, hi1⟩ : Fin n) = ⟨j.1, hj1⟩ := hinjU (by linarith)
        exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) heqF)
      · by_cases hj2 : j.1 < 2 * n
        · have hyj : (sigmaD' n u j).y = ((j.1 - n : ℕ) : ℝ) := by simp [sigmaD', hj1, hj2]
          rw [hyi, hyj] at hEq
          exact absurd hEq (hnoIntY ⟨i.1, hi1⟩ ⟨j.1 - n, by omega⟩)
        · have hyj : (sigmaD' n u j).y = (n : ℝ) + 10 ∨ (sigmaD' n u j).y = (n : ℝ) + 11 ∨
              (sigmaD' n u j).y = -10 := by
            simp only [sigmaD', hj1, hj2, ↓reduceDIte, ↓reduceIte]; split_ifs <;> tauto
          rcases hyj with h | h | h <;> linarith
    · by_cases hi2 : i.1 < 2 * n
      · have hyi : (sigmaD' n u i).y = ((i.1 - n : ℕ) : ℝ) := by simp [sigmaD', hi1, hi2]
        have hki0 : (0 : ℝ) ≤ ((i.1 - n : ℕ) : ℝ) := Nat.cast_nonneg _
        have hkin : ((i.1 - n : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : i.1 - n < n)
        by_cases hj1 : j.1 < n
        · have hyj : (sigmaD' n u j).y = u ⟨j.1, hj1⟩ - 1 / 2 := by simp [sigmaD', hj1]
          rw [hyi, hyj] at hEq
          exact absurd hEq.symm (hnoIntY ⟨j.1, hj1⟩ ⟨i.1 - n, by omega⟩)
        · by_cases hj2 : j.1 < 2 * n
          · have hyj : (sigmaD' n u j).y = ((j.1 - n : ℕ) : ℝ) := by simp [sigmaD', hj1, hj2]
            rw [hyi, hyj] at hEq
            have hNat : i.1 - n = j.1 - n := by exact_mod_cast hEq
            exact Fin.ext (by omega)
          · have hyj : (sigmaD' n u j).y = (n : ℝ) + 10 ∨ (sigmaD' n u j).y = (n : ℝ) + 11 ∨
                (sigmaD' n u j).y = -10 := by
              simp only [sigmaD', hj1, hj2, ↓reduceDIte, ↓reduceIte]; split_ifs <;> tauto
            rcases hyj with h | h | h <;> linarith
      · by_cases hj1 : j.1 < n
        · have hyj : (sigmaD' n u j).y = u ⟨j.1, hj1⟩ - 1 / 2 := by simp [sigmaD', hj1]
          have ⟨huj1, huj2⟩ := hbnd ⟨j.1, hj1⟩
          have hyi : (sigmaD' n u i).y = (n : ℝ) + 10 ∨ (sigmaD' n u i).y = (n : ℝ) + 11 ∨
              (sigmaD' n u i).y = -10 := by
            simp only [sigmaD', hi1, hi2, ↓reduceDIte, ↓reduceIte]; split_ifs <;> tauto
          rcases hyi with h | h | h <;> linarith
        · by_cases hj2 : j.1 < 2 * n
          · have hyj : (sigmaD' n u j).y = ((j.1 - n : ℕ) : ℝ) := by simp [sigmaD', hj1, hj2]
            have hkj0 : (0 : ℝ) ≤ ((j.1 - n : ℕ) : ℝ) := Nat.cast_nonneg _
            have hkjn : ((j.1 - n : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : j.1 - n < n)
            have hyi : (sigmaD' n u i).y = (n : ℝ) + 10 ∨ (sigmaD' n u i).y = (n : ℝ) + 11 ∨
                (sigmaD' n u i).y = -10 := by
              simp only [sigmaD', hi1, hi2, ↓reduceDIte, ↓reduceIte]; split_ifs <;> tauto
            rcases hyi with h | h | h <;> linarith
          · simp only [sigmaD', hi1, hi2, hj1, hj2, ↓reduceDIte, ↓reduceIte] at hEq
            split_ifs at hEq <;> first | exact Fin.ext (by omega) | linarith
  obtain ⟨hgp, hperm⟩ := sigmaD'_gp_of_coords hxInj hyInj
  have hb0_val := sigmaD'_b0 n u
  have hr0_val := sigmaD'_r0 n u
  have hp_val := sigmaD'_p n u
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  let hD : IsInDWitness (setD' n u) (sigmaD' n u (pIdxD' n)) := by
    refine ⟨sigmaD' n u (b0IdxD' n), sigmaD' n u (r0IdxD' n), -((n : ℝ) + 20), 1 / 2, 1,
      (n : ℝ) + 20, hperm.mem _, hperm.mem _, hperm.mem _,
      by simp [hp_val], by simp [hb0_val], by simp [hr0_val],
      ⟨by linarith, by norm_num, by linarith⟩,
      by simp [hb0_val, diagVal_eq_sub]; ring, by simp [hr0_val, diagVal_eq_sub]; ring,
      by simp [hp_val, diagVal_eq_sub]; ring,
      by simp only [hb0_val, hr0_val]; constructor <;> linarith,
      by simp only [hr0_val, hp_val, hb0_val]; constructor <;> linarith, ?_⟩
    intro q hqS hqb0 hqr0 hqp
    obtain ⟨i, rfl⟩ := perm_surj' hperm hqS
    have hneb0 : i.1 ≠ 2 * n := fun h ↦ hqb0 (congrArg (sigmaD' n u) (Fin.ext h))
    have hner0 : i.1 ≠ 2 * n + 1 := fun h ↦ hqr0 (congrArg (sigmaD' n u) (Fin.ext h))
    have hnep : i.1 ≠ 2 * n + 2 := fun h ↦ hqp (congrArg (sigmaD' n u) (Fin.ext h))
    rw [hb0_val, hr0_val, hp_val]
    by_cases h1 : i.1 < n
    · have hsi : sigmaD' n u i = ⟨u ⟨i.1, h1⟩, u ⟨i.1, h1⟩ - 1 / 2, .blue⟩ := by
        simp [sigmaD', h1]
      rw [hsi]
      have ⟨hu1, hu2⟩ := hbnd ⟨i.1, h1⟩
      refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
      · intro hc; cases hc
      · intro _; simp [diagVal_eq_sub]
    · have h2 : i.1 < 2 * n := by omega
      have hsi : sigmaD' n u i = ⟨((i.1 - n : ℕ) : ℝ) + 1, ((i.1 - n : ℕ) : ℝ), .red⟩ := by
        simp [sigmaD', h1, h2]
      rw [hsi]
      have hk0 : (0 : ℝ) ≤ ((i.1 - n : ℕ) : ℝ) := Nat.cast_nonneg _
      have hkn : ((i.1 - n : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : i.1 - n < n)
      refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
      · intro _; simp [diagVal_eq_sub]
      · intro hc; cases hc
  have hL1ne : ∃ q ∈ setD' n u, q ≠ hD.b0 ∧ q ≠ hD.r0 ∧
      q ≠ sigmaD' n u (pIdxD' n) ∧ q.color = .red := by
    let idx : Fin (2 * n + 3) := ⟨n, by omega⟩
    have hidx : sigmaD' n u idx = ⟨1, 0, .red⟩ := by
      simpa [idx] using sigmaD'_red n u ⟨0, by omega⟩
    refine ⟨sigmaD' n u idx, hperm.mem idx,
      fun h ↦ by have := congrArg Fin.val (hperm.1 h); simp [idx, b0IdxD'] at this; omega,
      fun h ↦ by have := congrArg Fin.val (hperm.1 h); simp [idx, r0IdxD'] at this; omega,
      fun h ↦ by have := congrArg Fin.val (hperm.1 h); simp [idx, pIdxD'] at this; omega,
      by simp [hidx]⟩
  have hL2ne : ∃ q ∈ setD' n u, q ≠ hD.b0 ∧ q ≠ hD.r0 ∧
      q ≠ sigmaD' n u (pIdxD' n) ∧ q.color = .blue := by
    let idx : Fin (2 * n + 3) := ⟨0, by omega⟩
    have hidx : sigmaD' n u idx = ⟨u ⟨0, by omega⟩, u ⟨0, by omega⟩ - 1 / 2, .blue⟩ :=
      sigmaD'_blue n u ⟨0, by omega⟩
    refine ⟨sigmaD' n u idx, hperm.mem idx,
      fun h ↦ by have := congrArg Fin.val (hperm.1 h); simp [idx, b0IdxD'] at this; omega,
      fun h ↦ by have := congrArg Fin.val (hperm.1 h); simp [idx, r0IdxD'] at this,
      fun h ↦ by have := congrArg Fin.val (hperm.1 h); simp [idx, pIdxD'] at this,
      by simp [hidx]⟩
  exact ⟨hgp, hperm, hD, hL1ne, hL2ne⟩

/-- Open "No"-box indexed by a permutation `f : Equiv.Perm (Fin n)`: each variable blue point
`b_j` is trapped behind red point `r_{f(j)}` (`f(j) + 1/2 < u j < f(j) + 1`). -/
private def noBox (n : ℕ) (f : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  {u | ∀ j : Fin n, ((f j : ℕ) : ℝ) + 1 / 2 < u j ∧ u j < ((f j : ℕ) : ℝ) + 1}

/-- "Yes" region inside `D'`: general-position instances in `(0, n + 3/2)^n` where at least one
variable blue point avoids every blocking interval `[k + 1/2, k + 1]`. -/
private def yesRegion (n : ℕ) : Set (Fin n → ℝ) :=
  {u | (∀ j : Fin n, 0 < u j ∧ u j < (n : ℝ) + 3 / 2) ∧
    Function.Injective u ∧
    (∀ j k : Fin n, u j ≠ ((k : ℕ) : ℝ) + 1) ∧
    (∀ j k : Fin n, u j - 1 / 2 ≠ ((k : ℕ) : ℝ)) ∧
    ∃ j₀ : Fin n, ∀ k : Fin n, ¬(((k : ℕ) : ℝ) + 1 / 2 ≤ u j₀ ∧ u j₀ ≤ ((k : ℕ) : ℝ) + 1)}

private theorem noBox_isOpen (n : ℕ) (f : Equiv.Perm (Fin n)) : IsOpen (noBox n f) := by
  have hEq : noBox n f =
      ⋂ j : Fin n, (fun u : Fin n → ℝ ↦ u j) ⁻¹'
        Set.Ioo (((f j : ℕ) : ℝ) + 1 / 2) (((f j : ℕ) : ℝ) + 1) := by
    ext u; simp [noBox]
  rw [hEq]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_Ioo.preimage (continuous_apply j)

private theorem noBox_nonempty (n : ℕ) (f : Equiv.Perm (Fin n)) : (noBox n f).Nonempty :=
  ⟨fun j ↦ ((f j : ℕ) : ℝ) + 3 / 4, fun j ↦ by constructor <;> linarith⟩

private theorem noBox_pairwise_disjoint (n : ℕ) :
    Pairwise fun f₁ f₂ : Equiv.Perm (Fin n) ↦ Disjoint (noBox n f₁) (noBox n f₂) := by
  intro f₁ f₂ hne
  rw [Set.disjoint_left]
  intro u hu1 hu2
  have hex : ∃ j : Fin n, f₁ j ≠ f₂ j := by
    by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
  obtain ⟨j, hj⟩ := hex
  have h1 := hu1 j
  have h2 := hu2 j
  have hval : (f₁ j : ℕ) ≠ (f₂ j : ℕ) := fun h ↦ hj (Fin.ext h)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have : ((f₁ j : ℕ) : ℝ) + 1 ≤ ((f₂ j : ℕ) : ℝ) := by exact_mod_cast hlt
    linarith
  · have : ((f₂ j : ℕ) : ℝ) + 1 ≤ ((f₁ j : ℕ) : ℝ) := by exact_mod_cast hgt
    linarith

private theorem noBox_not_participates {n : ℕ} (hn : 1 ≤ n) (f : Equiv.Perm (Fin n))
    {u : Fin n → ℝ} (hu : u ∈ noBox n f) :
    IsGeneralPosition (setD' n u) ∧ IsPermutationOf (sigmaD' n u) (setD' n u) ∧
      ¬ParticipatesIn (setD' n u) (sigmaD' n u (pIdxD' n)) := by
  have hbnd : ∀ j : Fin n, 0 < u j ∧ u j < (n : ℝ) + 3 / 2 := fun j ↦ by
    have ⟨h1, h2⟩ := hu j
    have h0 : (0 : ℝ) ≤ ((f j : ℕ) : ℝ) := Nat.cast_nonneg _
    have hlt : ((f j : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (f j).2
    exact ⟨by linarith, by linarith⟩
  have hinjU : Function.Injective u := fun j₁ j₂ hEq ↦ by
    by_contra hne
    have hval : (f j₁ : ℕ) ≠ (f j₂ : ℕ) := fun h ↦ hne (f.injective (Fin.ext h))
    have h1 := hu j₁; have h2 := hu j₂
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · have : ((f j₁ : ℕ) : ℝ) + 1 ≤ ((f j₂ : ℕ) : ℝ) := by exact_mod_cast hlt
      linarith
    · have : ((f j₂ : ℕ) : ℝ) + 1 ≤ ((f j₁ : ℕ) : ℝ) := by exact_mod_cast hgt
      linarith
  have hnoIntX : ∀ j k : Fin n, u j ≠ ((k : ℕ) : ℝ) + 1 := fun j k hEq ↦ by
    have ⟨h1, h2⟩ := hu j
    by_cases hlt : (k : ℕ) < (f j : ℕ)
    · have : ((k : ℕ) : ℝ) + 1 ≤ ((f j : ℕ) : ℝ) := by exact_mod_cast hlt
      linarith
    · have : ((f j : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hlt)
      linarith
  have hnoIntY : ∀ j k : Fin n, u j - 1 / 2 ≠ ((k : ℕ) : ℝ) := fun j k hEq ↦ by
    have ⟨h1, h2⟩ := hu j
    by_cases hle : (k : ℕ) ≤ (f j : ℕ)
    · have : ((k : ℕ) : ℝ) ≤ ((f j : ℕ) : ℝ) := by exact_mod_cast hle
      linarith
    · have : ((f j : ℕ) : ℝ) + 1 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_of_not_ge hle)
      linarith
  obtain ⟨hgp, hperm, _⟩ := sigmaD'_gp_and_D hn hbnd hinjU hnoIntX hnoIntY
  refine ⟨hgp, hperm, ?_⟩
  rintro ⟨_, q, hqS, hcol, hvis⟩
  obtain ⟨i, rfl⟩ := perm_surj' hperm hqS
  have hp_val := sigmaD'_p n u
  have hq_blue : (sigmaD' n u i).color = .blue := by
    rw [hp_val] at hcol
    cases hc : (sigmaD' n u i).color <;> simp [hc] at hcol ⊢
  rw [sigmaD'_color] at hq_blue
  simp only [colorsD'] at hq_blue
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  by_cases h1 : i.1 < n
  · let j : Fin n := ⟨i.1, h1⟩
    let rkIdx : Fin (2 * n + 3) := ⟨n + (f j).1, by omega⟩
    have hrk := sigmaD'_red n u (f j)
    have hsi : sigmaD' n u i = ⟨u j, u j - 1 / 2, .blue⟩ := by simp [sigmaD', h1, j]
    have hbox : OpenSpanBox (sigmaD' n u (pIdxD' n)) (sigmaD' n u i) (sigmaD' n u rkIdx) := by
      rw [hp_val, hsi, hrk]
      have ⟨hu1, hu2⟩ := hu j
      have hfj : ((f j : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (f j).2
      have hfj0 : (0 : ℝ) ≤ ((f j : ℕ) : ℝ) := Nat.cast_nonneg _
      have hux : u j ≤ (n : ℝ) + 10 := by linarith
      have huy : -10 ≤ u j - 1 / 2 := by linarith
      simp only [openSpanBox_iff, min_eq_right hux, max_eq_left hux, min_eq_left huy,
        max_eq_right huy]
      exact ⟨hu2, by linarith, by linarith, by linarith⟩
    exact hvis.2.2.2 (sigmaD' n u rkIdx) (hperm.mem rkIdx) hbox
  · have hib0 : i.1 = 2 * n := by
      simp only [h1, ↓reduceIte] at hq_blue
      split_ifs at hq_blue with h2 h3
      exact h3
    have hsi : sigmaD' n u i = ⟨-10, (n : ℝ) + 10, .blue⟩ := by
      have : i = b0IdxD' n := Fin.ext hib0
      rw [this]; exact sigmaD'_b0 n u
    let r0L1 : Fin (2 * n + 3) := ⟨n, by omega⟩
    have hr0L1 : sigmaD' n u r0L1 = ⟨1, 0, .red⟩ := by
      simpa [r0L1] using sigmaD'_red n u ⟨0, by omega⟩
    have hbox : OpenSpanBox (sigmaD' n u (pIdxD' n)) (sigmaD' n u i) (sigmaD' n u r0L1) := by
      rw [hp_val, hsi, hr0L1]
      have hxle : (-10 : ℝ) ≤ (n : ℝ) + 10 := by linarith
      have hyle : (-10 : ℝ) ≤ (n : ℝ) + 10 := by linarith
      simp only [openSpanBox_iff, min_eq_right hxle, max_eq_left hxle, min_eq_left hyle,
        max_eq_right hyle]
      exact ⟨by norm_num, by linarith, by norm_num, by linarith⟩
    exact hvis.2.2.2 (sigmaD' n u r0L1) (hperm.mem r0L1) hbox

private theorem yesRegion_participates_and_linear {n : ℕ} (hn : 1 ≤ n) {u : Fin n → ℝ}
    (hu : u ∈ yesRegion n) :
    IsGeneralPosition (setD' n u) ∧ IsPermutationOf (sigmaD' n u) (setD' n u) ∧
      ParticipatesIn (setD' n u) (sigmaD' n u (pIdxD' n)) ∧
      ∃ r : ℕ, (linAlgForRank r).maxRuntimeParticipating (setD' n u) ≤
        134 * (2 * n + 3) + 16 := by
  obtain ⟨hbnd, hinjU, hnoIntX, hnoIntY, j₀, hj₀⟩ := hu
  obtain ⟨hgp, hperm, hD, hL1ne, hL2ne⟩ := sigmaD'_gp_and_D hn hbnd hinjU hnoIntX hnoIntY
  have hpVal := sigmaD'_p n u
  let qIdx : Fin (2 * n + 3) := ⟨j₀.1, by omega⟩
  have hqVal : sigmaD' n u qIdx = ⟨u j₀, u j₀ - 1 / 2, .blue⟩ := sigmaD'_blue n u j₀
  have ⟨hu1, hu2⟩ := hbnd j₀
  have hqx : (sigmaD' n u qIdx).x < (sigmaD' n u (pIdxD' n)).x := by
    rw [hqVal, hpVal]; dsimp only; linarith
  have hpy : (sigmaD' n u (pIdxD' n)).y < (sigmaD' n u qIdx).y := by
    rw [hqVal, hpVal]; dsimp only; linarith
  have hqp_ne : sigmaD' n u qIdx ≠ sigmaD' n u (pIdxD' n) := fun h ↦ by
    linarith [congrArg ColoredPoint.x h]
  have hvis : VisibleIn (setD' n u) (sigmaD' n u qIdx) (sigmaD' n u (pIdxD' n)) := by
    refine ⟨hperm.mem qIdx, hperm.mem (pIdxD' n), hqp_ne, fun w hwS hwBox ↦ ?_⟩
    rw [openSpanBox_iff, min_eq_left hqx.le, max_eq_right hqx.le,
      min_eq_right hpy.le, max_eq_left hpy.le, hqVal, hpVal] at hwBox
    dsimp only at hwBox
    obtain ⟨i, rfl⟩ := perm_surj' hperm hwS
    simp only [sigmaD'] at hwBox
    split_ifs at hwBox with h1 h2 h3 h4
    · linarith
    · let k : Fin n := ⟨i.1 - n, by omega⟩
      exact hj₀ k ⟨by linarith, by linarith⟩
    · linarith
    · linarith
    · linarith
  have hpart : ParticipatesIn (setD' n u) (sigmaD' n u (pIdxD' n)) :=
    ⟨hperm.mem (pIdxD' n), sigmaD' n u qIdx, hperm.mem qIdx,
      by simp [hpVal, hqVal], VisibleIn.symm hvis⟩
  have hlin := linAlgForRank_linear_on_D hgp hD hL1ne hL2ne (hperm.mem qIdx)
    (by simp [hqVal]) ⟨hqx, hpy⟩ hvis
  have hcard : (setD' n u).card = 2 * n + 3 := hperm.card_eq.symm
  rw [hcard] at hlin
  exact ⟨hgp, hperm, hpart, _, hlin⟩

/-- Every frontier point of `noBox n f` lies in `closure (yesRegion n)`. -/
private theorem frontier_noBox_subset_closure_yesRegion (n : ℕ) (f : Equiv.Perm (Fin n)) :
    frontier (noBox n f) ⊆ closure (yesRegion n) := by
  intro u huFr
  have hcl_sub : closure (noBox n f) ⊆
      {v : Fin n → ℝ | ∀ j : Fin n, ((f j : ℕ) : ℝ) + 1 / 2 ≤ v j ∧ v j ≤ ((f j : ℕ) : ℝ) + 1} := by
    refine closure_minimal (fun v hv j ↦ ⟨(hv j).1.le, (hv j).2.le⟩) ?_
    have hEq : {v : Fin n → ℝ | ∀ j : Fin n,
        ((f j : ℕ) : ℝ) + 1 / 2 ≤ v j ∧ v j ≤ ((f j : ℕ) : ℝ) + 1} =
        ⋂ j : Fin n, (fun v : Fin n → ℝ ↦ v j) ⁻¹'
          Set.Icc (((f j : ℕ) : ℝ) + 1 / 2) (((f j : ℕ) : ℝ) + 1) := by
      ext v; simp
    rw [hEq]
    exact isClosed_iInter fun j ↦ isClosed_Icc.preimage (continuous_apply j)
  have huCl := hcl_sub huFr.1
  have huNotOpen : u ∉ noBox n f := by
    have := huFr.2
    rwa [(noBox_isOpen n f).interior_eq] at this
  simp only [noBox, Set.mem_ofPred_eq, not_forall, not_and_or, not_lt] at huNotOpen
  obtain ⟨j₀, hj₀Bdry⟩ := huNotOpen
  have hj₀Eq : u j₀ = ((f j₀ : ℕ) : ℝ) + 1 / 2 ∨ u j₀ = ((f j₀ : ℕ) : ℝ) + 1 := by
    rcases hj₀Bdry with h1 | h2
    · exact Or.inl (le_antisymm h1 (huCl j₀).1)
    · exact Or.inr (le_antisymm (huCl j₀).2 h2)
  rw [Metric.mem_closure_iff]
  intro ε hε
  set δ : ℝ := min (ε / 2) (1 / 8)
  have hδpos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδle1 : δ ≤ ε / 2 := min_le_left _ _
  have hδle2 : δ ≤ 1 / 8 := min_le_right _ _
  let w : Fin n → ℝ := fun j ↦
    if j = j₀ then
      if u j₀ = ((f j₀ : ℕ) : ℝ) + 1 / 2 then ((f j₀ : ℕ) : ℝ) + 1 / 2 - δ / 2
      else ((f j₀ : ℕ) : ℝ) + 1 + δ / 2
    else
      if u j ≤ ((f j : ℕ) : ℝ) + 3 / 4 then u j + δ / 2 else u j - δ / 2
  have hw_ne : ∀ j : Fin n, j ≠ j₀ →
      ((f j : ℕ) : ℝ) + 1 / 2 < w j ∧ w j < ((f j : ℕ) : ℝ) + 1 := fun j hj ↦ by
    have ⟨h1, h2⟩ := huCl j
    dsimp only [w]; simp only [hj, ↓reduceIte]
    split_ifs <;> constructor <;> linarith
  have hw_j0 :
      (w j₀ ∈ Set.Ioo (((f j₀ : ℕ) : ℝ)) (((f j₀ : ℕ) : ℝ) + 1 / 2)) ∨
      (w j₀ ∈ Set.Ioo (((f j₀ : ℕ) : ℝ) + 1) (((f j₀ : ℕ) : ℝ) + 3 / 2)) := by
    dsimp only [w]; simp only [↓reduceIte]
    split_ifs
    · left; exact ⟨by linarith, by linarith⟩
    · right; exact ⟨by linarith, by linarith⟩
  have hw_dist : dist u w < ε := by
    rw [dist_pi_lt_iff hε]
    intro j
    rw [Real.dist_eq]
    by_cases hj : j = j₀
    · subst hj
      dsimp only [w]; simp only [↓reduceIte]
      rcases hj₀Eq with hEq | hEq
      · simp only [hEq, ↓reduceIte]; rw [abs_lt]; constructor <;> linarith
      · split_ifs with hcond
        · linarith
        · rw [abs_lt]; constructor <;> linarith
    · dsimp only [w]; simp only [hj, ↓reduceIte]
      split_ifs <;> (rw [abs_lt]; constructor <;> linarith)
  refine ⟨w, ?_, hw_dist⟩
  have hnoBlock_j0 : ∀ k : Fin n, ¬(((k : ℕ) : ℝ) + 1 / 2 ≤ w j₀ ∧ w j₀ ≤ ((k : ℕ) : ℝ) + 1) := by
    intro k ⟨hk1, hk2⟩
    rcases hw_j0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases hlt : (k : ℕ) < (f j₀ : ℕ)
      · have : ((k : ℕ) : ℝ) + 1 ≤ ((f j₀ : ℕ) : ℝ) := by exact_mod_cast hlt
        linarith
      · have : ((f j₀ : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hlt)
        linarith
    · by_cases hle : (k : ℕ) ≤ (f j₀ : ℕ)
      · have : ((k : ℕ) : ℝ) ≤ ((f j₀ : ℕ) : ℝ) := by exact_mod_cast hle
        linarith
      · have : ((f j₀ : ℕ) : ℝ) + 1 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_of_not_ge hle)
        linarith
  refine ⟨?_, ?_, ?_, ?_, j₀, hnoBlock_j0⟩
  · intro j
    by_cases hj : j = j₀
    · subst hj
      have h0 : (0 : ℝ) ≤ ((f j : ℕ) : ℝ) := Nat.cast_nonneg _
      have hlt : ((f j : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (f j).2
      rcases hw_j0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    · have ⟨h1, h2⟩ := hw_ne j hj
      have h0 : (0 : ℝ) ≤ ((f j : ℕ) : ℝ) := Nat.cast_nonneg _
      have hlt : ((f j : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (f j).2
      exact ⟨by linarith, by linarith⟩
  · intro j₁ j₂ hEq
    by_contra hne
    by_cases h1 : j₁ = j₀
    · subst h1
      have ⟨a1, a2⟩ := hw_ne j₂ (Ne.symm hne)
      exact hnoBlock_j0 (f j₂) ⟨hEq ▸ a1.le, hEq ▸ a2.le⟩
    · by_cases h2 : j₂ = j₀
      · subst h2
        have ⟨a1, a2⟩ := hw_ne j₁ h1
        exact hnoBlock_j0 (f j₁) ⟨hEq.symm ▸ a1.le, hEq.symm ▸ a2.le⟩
      · have ⟨a1, a2⟩ := hw_ne j₁ h1
        have ⟨b1, b2⟩ := hw_ne j₂ h2
        have hval : (f j₁ : ℕ) ≠ (f j₂ : ℕ) := fun h ↦ hne (f.injective (Fin.ext h))
        rcases lt_or_gt_of_ne hval with hlt | hgt
        · have : ((f j₁ : ℕ) : ℝ) + 1 ≤ ((f j₂ : ℕ) : ℝ) := by exact_mod_cast hlt
          linarith
        · have : ((f j₂ : ℕ) : ℝ) + 1 ≤ ((f j₁ : ℕ) : ℝ) := by exact_mod_cast hgt
          linarith
  · intro j k hEq
    by_cases hj : j = j₀
    · subst hj
      exact hnoBlock_j0 k ⟨by linarith, by linarith⟩
    · have ⟨a1, a2⟩ := hw_ne j hj
      by_cases hlt : (k : ℕ) < (f j : ℕ)
      · have : ((k : ℕ) : ℝ) + 1 ≤ ((f j : ℕ) : ℝ) := by exact_mod_cast hlt
        linarith
      · have : ((f j : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hlt)
        linarith
  · intro j k hEq
    by_cases hj : j = j₀
    · subst hj
      exact hnoBlock_j0 k ⟨by linarith, by linarith⟩
    · have ⟨a1, a2⟩ := hw_ne j hj
      by_cases hle : (k : ℕ) ≤ (f j : ℕ)
      · have : ((k : ℕ) : ℝ) ≤ ((f j : ℕ) : ℝ) := by exact_mod_cast hle
        linarith
      · have : ((f j : ℕ) : ℝ) + 1 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_of_not_ge hle)
        linarith

/-! ### Part 2: Tree truncation, specialization to `D'`, and Proposition 5 (`main.tex:679-684`) -/

private def truncateTree {N : ℕ} (pIdx : Fin N) :
    ℕ → {k : ℕ} → AlgCompTree (Finset (Fin N)) k → AlgCompTree Bool k
  | 0, _, .leaf out => .leaf (by classical exact decide (pIdx ∈ out))
  | 0, _, .compute _ _ => .leaf false
  | 0, _, .branch _ _ _ _ => .leaf false
  | B + 1, _, .leaf out => .leaf (by classical exact decide (pIdx ∈ out))
  | B + 1, _, .compute op next => .compute op (truncateTree pIdx B next)
  | B + 1, _, .branch a lt eq gt =>
      .branch a (truncateTree pIdx B lt) (truncateTree pIdx B eq) (truncateTree pIdx B gt)

private theorem truncateTree_depth_le {N : ℕ} (pIdx : Fin N) :
    ∀ (B : ℕ) {k : ℕ} (T : AlgCompTree (Finset (Fin N)) k),
      (truncateTree pIdx B T).depth ≤ B
  | 0, _, .leaf _ => Nat.zero_le _
  | 0, _, .compute _ _ => le_rfl
  | 0, _, .branch _ _ _ _ => le_rfl
  | _ + 1, _, .leaf _ => Nat.zero_le _
  | B + 1, _, .compute _ next => Nat.succ_le_succ (truncateTree_depth_le pIdx B next)
  | B + 1, _, .branch _ lt eq gt => by
      simp only [truncateTree, AlgCompTree.depth]
      have h1 := truncateTree_depth_le pIdx B lt
      have h2 := truncateTree_depth_le pIdx B eq
      have h3 := truncateTree_depth_le pIdx B gt
      omega

private theorem truncateTree_spec {N : ℕ} (pIdx : Fin N) :
    ∀ (B : ℕ) {k : ℕ} (T : AlgCompTree (Finset (Fin N)) k) (v : Fin k → ℝ),
      T.WellDefined v →
        (truncateTree pIdx B T).WellDefined v ∧
        (T.steps v ≤ B → (truncateTree pIdx B T).eval v =
          (by classical exact decide (pIdx ∈ T.eval v))) ∧
        (B < T.steps v → (truncateTree pIdx B T).eval v = false)
  | 0, _, .leaf _, _, _ => ⟨trivial, fun _ ↦ rfl, fun h ↦ by simp [AlgCompTree.steps] at h⟩
  | 0, _, .compute _ _, _, _ => ⟨trivial, fun h ↦ by simp [AlgCompTree.steps] at h, fun _ ↦ rfl⟩
  | 0, _, .branch _ _ _ _, _, _ =>
      ⟨trivial, fun h ↦ by simp [AlgCompTree.steps] at h, fun _ ↦ rfl⟩
  | _ + 1, _, .leaf _, _, _ => ⟨trivial, fun _ ↦ rfl, fun h ↦ by simp [AlgCompTree.steps] at h⟩
  | B + 1, _, .compute op next, v, hW => by
      have ih := truncateTree_spec pIdx B next (Fin.snoc v (op.eval v)) hW.2
      refine ⟨⟨hW.1, ih.1⟩, fun hle ↦ ih.2.1 (by simp at hle; omega),
        fun hgt ↦ ih.2.2 (by simp at hgt; omega)⟩
  | B + 1, _, .branch a lt eq gt, v, hW => by
      classical
      simp only [truncateTree, AlgCompTree.wellDefined_branch_iff, AlgCompTree.eval_branch,
        AlgCompTree.steps_branch]
      refine ⟨⟨fun h ↦ (truncateTree_spec pIdx B lt v (hW.1 h)).1,
        fun h ↦ (truncateTree_spec pIdx B eq v (hW.2.1 h)).1,
        fun h ↦ (truncateTree_spec pIdx B gt v (hW.2.2 h)).1⟩, fun hle ↦ ?_, fun hgt ↦ ?_⟩
      · split_ifs at hle ⊢ with h1 h2
        · exact (truncateTree_spec pIdx B lt v (hW.1 h1)).2.1 (by omega)
        · exact (truncateTree_spec pIdx B eq v (hW.2.1 h2)).2.1 (by omega)
        · have h3 : 0 < a.eval v := by
            rcases lt_trichotomy (a.eval v) 0 with ha | ha | ha
            · exact absurd ha h1
            · exact absurd ha h2
            · exact ha
          exact (truncateTree_spec pIdx B gt v (hW.2.2 h3)).2.1 (by omega)
      · split_ifs at hgt ⊢ with h1 h2
        · exact (truncateTree_spec pIdx B lt v (hW.1 h1)).2.2 (by omega)
        · exact (truncateTree_spec pIdx B eq v (hW.2.1 h2)).2.2 (by omega)
        · have h3 : 0 < a.eval v := by
            rcases lt_trichotomy (a.eval v) 0 with ha | ha | ha
            · exact absurd ha h1
            · exact absurd ha h2
            · exact ha
          exact (truncateTree_spec pIdx B gt v (hW.2.2 h3)).2.2 (by omega)

private def AlgOperand.weaken {m : ℕ} : AlgOperand m → AlgOperand (m + 1)
  | .var i => .var i.castSucc
  | .const c => .const c

private theorem AlgOperand.eval_weaken {m : ℕ} (a : AlgOperand m) (v : Fin m → ℝ) (y : ℝ) :
    a.weaken.eval (Fin.snoc (α := fun _ ↦ ℝ) v y) = a.eval v := by
  cases a with
  | var i => simp [AlgOperand.weaken]
  | const c => rfl

private def AlgOperand.subst {m k : ℕ} (env : Fin k → AlgOperand m) :
    AlgOperand k → AlgOperand m
  | .var i => env i
  | .const c => .const c

private theorem AlgOperand.eval_subst {m k : ℕ} (env : Fin k → AlgOperand m)
    (a : AlgOperand k) (w : Fin m → ℝ) :
    (a.subst env).eval w = a.eval (fun i ↦ (env i).eval w) := by
  cases a <;> rfl

private def AlgArithOp.subst {m k : ℕ} (env : Fin k → AlgOperand m) :
    AlgArithOp k → AlgArithOp m
  | .add a b => .add (a.subst env) (b.subst env)
  | .sub a b => .sub (a.subst env) (b.subst env)
  | .mul a b => .mul (a.subst env) (b.subst env)
  | .div a b => .div (a.subst env) (b.subst env)
  | .sqrt a => .sqrt (a.subst env)

private theorem AlgArithOp.eval_subst {m k : ℕ} (env : Fin k → AlgOperand m)
    (op : AlgArithOp k) (w : Fin m → ℝ) :
    (op.subst env).eval w = op.eval (fun i ↦ (env i).eval w) := by
  cases op <;> simp [AlgArithOp.subst, AlgOperand.eval_subst]

private theorem AlgArithOp.wellDefined_subst {m k : ℕ} (env : Fin k → AlgOperand m)
    (op : AlgArithOp k) (w : Fin m → ℝ) :
    (op.subst env).WellDefined w ↔ op.WellDefined (fun i ↦ (env i).eval w) := by
  cases op <;> simp [AlgArithOp.subst, AlgOperand.eval_subst]

private def substTree {m k : ℕ} (env : Fin k → AlgOperand m) :
    AlgCompTree Bool k → AlgCompTree Bool m
  | .leaf b => .leaf b
  | .compute op next =>
      let env' : Fin (k + 1) → AlgOperand (m + 1) :=
        Fin.snoc (α := fun _ ↦ AlgOperand (m + 1)) (fun i ↦ (env i).weaken) (.var (Fin.last m))
      .compute (op.subst env) (substTree env' next)
  | .branch a lt eq gt =>
      .branch (a.subst env) (substTree env lt) (substTree env eq) (substTree env gt)

private theorem substTree_depth {m k : ℕ} (env : Fin k → AlgOperand m) :
    ∀ T : AlgCompTree Bool k, (substTree env T).depth = T.depth
  | .leaf _ => rfl
  | .compute _ next => by simp [substTree, AlgCompTree.depth, substTree_depth]
  | .branch _ lt eq gt => by simp [substTree, AlgCompTree.depth, substTree_depth]

private theorem substTree_spec :
    ∀ {k : ℕ} (T : AlgCompTree Bool k) {m : ℕ} (env : Fin k → AlgOperand m) (w : Fin m → ℝ),
      ((substTree env T).WellDefined w ↔ T.WellDefined (fun i ↦ (env i).eval w)) ∧
      (substTree env T).eval w = T.eval (fun i ↦ (env i).eval w)
  | _, .leaf _, _, _, _ => ⟨Iff.rfl, rfl⟩
  | k, .compute op next, m, env, w => by
      let env' : Fin (k + 1) → AlgOperand (m + 1) :=
        Fin.snoc (α := fun _ ↦ AlgOperand (m + 1)) (fun i ↦ (env i).weaken) (.var (Fin.last m))
      let w' : Fin (m + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) w ((op.subst env).eval w)
      have hEnv : (fun i : Fin (k + 1) ↦ (env' i).eval w') =
          Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ (env i).eval w)
            (op.eval (fun i ↦ (env i).eval w)) := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [env', w', AlgArithOp.eval_subst]
        · intro j
          simp [env', w', AlgOperand.eval_weaken]
      have ih := substTree_spec next env' w'
      rw [hEnv] at ih
      exact ⟨by simp only [substTree, AlgCompTree.wellDefined_compute_iff,
        AlgArithOp.wellDefined_subst]
                exact and_congr Iff.rfl ih.1,
             by simpa [substTree, w'] using ih.2⟩
  | _, .branch a lt eq gt, _, env, w => by
      have ihL := substTree_spec lt env w
      have ihE := substTree_spec eq env w
      have ihG := substTree_spec gt env w
      refine ⟨?_, ?_⟩
      · simp only [substTree, AlgCompTree.wellDefined_branch_iff, AlgOperand.eval_subst]
        exact and_congr (imp_congr_right fun _ ↦ ihL.1)
          (and_congr (imp_congr_right fun _ ↦ ihE.1) (imp_congr_right fun _ ↦ ihG.1))
      · classical
        simp only [substTree, AlgCompTree.eval_branch, AlgOperand.eval_subst, ihL.2, ihE.2, ihG.2]

private noncomputable def prependSubHalfGo (n : ℕ) :
    ∀ t : ℕ, t ≤ n → AlgCompTree Bool (n + t) → AlgCompTree Bool n
  | 0, _, T => T
  | t + 1, ht, T =>
      prependSubHalfGo n t (by omega)
        (.compute (.sub (.var ⟨t, by omega⟩) (.const (1 / 2))) T)

private theorem prependSubHalfGo_depth (n : ℕ) :
    ∀ (t : ℕ) (ht : t ≤ n) (T : AlgCompTree Bool (n + t)),
      (prependSubHalfGo n t ht T).depth = t + T.depth
  | 0, _, T => by simp [prependSubHalfGo]
  | t + 1, ht, T => by
      rw [prependSubHalfGo, prependSubHalfGo_depth n t (by omega)]
      simp only [AlgCompTree.depth]; omega

private theorem prependSubHalfGo_spec (n : ℕ) :
    ∀ (t : ℕ) (ht : t ≤ n) (T : AlgCompTree Bool (n + t)) (u : Fin n → ℝ),
      let w : Fin (n + t) → ℝ := fun i ↦
        if h : i.1 < n then u ⟨i.1, h⟩ else u ⟨i.1 - n, by omega⟩ - 1 / 2
      ((prependSubHalfGo n t ht T).WellDefined u ↔ T.WellDefined w) ∧
      (prependSubHalfGo n t ht T).eval u = T.eval w
  | 0, _, T, u => by
      have hw : (fun i : Fin (n + 0) ↦
          if h : i.1 < n then u ⟨i.1, h⟩ else u ⟨i.1 - n, by omega⟩ - 1 / 2) = u := by
        funext i; simp
      rw [prependSubHalfGo, hw]; exact ⟨Iff.rfl, rfl⟩
  | t + 1, ht, T, u => by
      have ih := prependSubHalfGo_spec n t (by omega)
        (.compute (.sub (.var ⟨t, by omega⟩) (.const (1 / 2))) T) u
      dsimp only at ih
      set w0 : Fin (n + t) → ℝ := fun i ↦
        if h : i.1 < n then u ⟨i.1, h⟩ else u ⟨i.1 - n, by omega⟩ - 1 / 2
      have hsnoc : Fin.snoc (α := fun _ ↦ ℝ) w0
          ((AlgArithOp.sub (.var ⟨t, by omega⟩) (.const (1 / 2))).eval w0) =
          fun i : Fin (n + (t + 1)) ↦
            if h : i.1 < n then u ⟨i.1, h⟩ else u ⟨i.1 - n, by omega⟩ - 1 / 2 := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · have hnot : ¬(n + t < n) := by omega
          have htlt : t < n := by omega
          simp [w0, hnot, htlt]
        · intro j
          simp [w0]
      simp only [prependSubHalfGo]
      rw [ih.1, ih.2]
      simp only [AlgCompTree.wellDefined_compute_iff, AlgArithOp.wellDefined_sub, true_and,
        AlgCompTree.eval_compute, hsnoc]

private noncomputable def envD' (n : ℕ) : Fin (2 * (2 * n + 3)) → AlgOperand (n + n) := fun k ↦
  let N := 2 * n + 3
  if h1 : k.1 < N then
    if h2 : k.1 < n then .var ⟨k.1, by omega⟩
    else if k.1 < 2 * n then .const (((k.1 - n : ℕ) : ℝ) + 1)
    else if k.1 = 2 * n then .const (-10)
    else if k.1 = 2 * n + 1 then .const (-9)
    else .const ((n : ℝ) + 10)
  else
    let j := k.1 - N
    if h2 : j < n then .var ⟨n + j, by omega⟩
    else if j < 2 * n then .const ((j - n : ℕ) : ℝ)
    else if j = 2 * n then .const ((n : ℝ) + 10)
    else if j = 2 * n + 1 then .const ((n : ℝ) + 11)
    else .const (-10)

private theorem envD'_eval (n : ℕ) (u : Fin n → ℝ) :
    let w : Fin (n + n) → ℝ := fun i ↦
      if h : i.1 < n then u ⟨i.1, h⟩ else u ⟨i.1 - n, by omega⟩ - 1 / 2
    (fun k : Fin (2 * (2 * n + 3)) ↦ (envD' n k).eval w) = encodeCoords (sigmaD' n u) := by
  intro w
  funext k
  simp only [envD', encodeCoords_apply, sigmaD']
  by_cases h1 : k.1 < 2 * n + 3
  · simp only [h1, ↓reduceDIte]
    split_ifs with h2 h3 h4 h5
    · simp [w, h2]
    · rfl
    · rfl
    · rfl
    · rfl
  · simp only [h1, ↓reduceDIte]
    split_ifs with h2 h3 h4 h5
    · have hnot : ¬(n + (k.1 - (2 * n + 3)) < n) := by omega
      have hsub : n + (k.1 - (2 * n + 3)) - n = k.1 - (2 * n + 3) := by omega
      simp [w, hnot, hsub]
    · rfl
    · rfl
    · rfl
    · rfl

private theorem pow_le_factorial_two_mul (m : ℕ) : m ^ m ≤ (2 * m).factorial := by
  have hprod : ∏ _i ∈ Finset.range m, m ≤ ∏ i ∈ Finset.range m, (m + 1 + i) :=
    Finset.prod_le_prod fun i _ ↦ by omega
  have hfact : ∀ k : ℕ, (m + k).factorial = m.factorial * ∏ i ∈ Finset.range k, (m + 1 + i) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, Nat.factorial_succ, Finset.prod_range_succ, ih]
      ring
  have h1 : m ^ m = ∏ _i ∈ Finset.range m, m := by simp
  have h2 : (2 * m).factorial = m.factorial * ∏ i ∈ Finset.range m, (m + 1 + i) := by
    rw [two_mul]; exact hfact m
  rw [h1, h2]
  exact le_trans hprod (Nat.le_mul_of_pos_left _ (Nat.factorial_pos m))

private theorem algCompTreeAlg_runtime_le_maxRuntime_of_perm (A : AlgCompTreeAlg)
    {n : ℕ} {σ : Fin n → ColoredPoint} {S : Finset ColoredPoint}
    (hperm : IsPermutationOf σ S) : A.runtime σ ≤ A.maxRuntime S := by
  have hcard : n = S.card := hperm.card_eq
  subst hcard
  exact A.runtime_le_maxRuntime hperm

/-- **Section 5 Impossibility Theorem (`main.tex:679-684`)**: In the order-oblivious setting for
reporting participating points, no algebraic computation tree `A` achieves
`T_A(S) ≤ C · T_{A'}(S)` for a universal constant `C > 0` against every correct linear-query
algorithm `A' ∈ \mathcal{A}` on every general-position instance `S`. -/
theorem proposition_impossibility_linear_queries :
    ¬∃ (A : AlgCompTreeAlg) (C : ℝ), 0 < C ∧ A.IsCorrect ∧
      ∀ (S : Finset ColoredPoint), IsGeneralPosition S →
        ∀ (A' : LinCompAlg (fun n ↦ Finset (Fin n))), A'.IsCorrectParticipating →
          (A.maxRuntime S : ℝ) ≤ C * (A'.maxRuntimeParticipating S : ℝ) := by
  rintro ⟨A, C, hCpos, hAcorr, hAopt⟩
  let K : ℕ := Nat.ceil (C * 700) + 1
  let B0 : ℕ := 3 ^ (K + 1) * 5 ^ (3 * K + 4)
  let m : ℕ := B0 ^ 2 + 1
  let n : ℕ := 2 * m
  have hm1 : 1 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  let B : ℕ := Nat.floor (C * (134 * (2 * n + 3) + 16 : ℕ))
  let Traw := A (2 * n + 3) (colorsD' n)
  let Ttrunc := truncateTree (pIdxD' n) B Traw
  let Tspec : AlgCompTree Bool n := prependSubHalfGo n n le_rfl (substTree (envD' n) Ttrunc)
  let H : ℕ := n + B
  have hTdepth : Tspec.depth ≤ H := by
    dsimp only [Tspec, H]
    rw [prependSubHalfGo_depth, substTree_depth]
    exact Nat.add_le_add_left (truncateTree_depth_le (pIdxD' n) B Traw) n
  have hEval_common : ∀ u : Fin n → ℝ,
      Traw.WellDefined (encodeCoords (sigmaD' n u)) →
        Tspec.WellDefined u ∧
        (Traw.steps (encodeCoords (sigmaD' n u)) ≤ B →
          Tspec.eval u =
            (by classical exact decide (pIdxD' n ∈ Traw.eval (encodeCoords (sigmaD' n u))))) ∧
        (B < Traw.steps (encodeCoords (sigmaD' n u)) → Tspec.eval u = false) := by
    intro u hW
    have hp := prependSubHalfGo_spec n n le_rfl (substTree (envD' n) Ttrunc) u
    have hs := substTree_spec Ttrunc (envD' n)
      (fun i ↦ if h : i.1 < n then u ⟨i.1, h⟩ else u ⟨i.1 - n, by omega⟩ - 1 / 2)
    have henv := envD'_eval n u
    dsimp only at hp henv
    rw [henv] at hs
    have htr := truncateTree_spec (pIdxD' n) B Traw (encodeCoords (sigmaD' n u)) hW
    refine ⟨hp.1.mpr (hs.1.mpr htr.1), fun hle ↦ ?_, fun hgt ↦ ?_⟩
    · rw [hp.2, hs.2]; exact htr.2.1 hle
    · rw [hp.2, hs.2]; exact htr.2.2 hgt
  have hYes : ∀ u ∈ yesRegion n, Tspec.WellDefined u ∧ Tspec.eval u = true := by
    intro u hu
    obtain ⟨hgp, hperm, hpart, r, hrBound⟩ := yesRegion_participates_and_linear hn1 hu
    have ⟨hW, hCorr⟩ := hAcorr (sigmaD' n u) (setD' n u) hgp hperm
    have hcol : (fun i ↦ (sigmaD' n u i).color) = colorsD' n := funext (sigmaD'_color n u)
    rw [hcol] at hW
    have hspec := hEval_common u hW
    have hsteps_le : Traw.steps (encodeCoords (sigmaD' n u)) ≤ B := by
      have hrt : A.runtime (sigmaD' n u) ≤ A.maxRuntime (setD' n u) :=
        algCompTreeAlg_runtime_le_maxRuntime_of_perm A hperm
      have hopt := hAopt (setD' n u) hgp (linAlgForRank r) (linAlgForRank_isCorrect r)
      have hrtR : (A.runtime (sigmaD' n u) : ℝ) ≤ (A.maxRuntime (setD' n u) : ℝ) := by
        exact_mod_cast hrt
      have hrR : ((linAlgForRank r).maxRuntimeParticipating (setD' n u) : ℝ) ≤
          ((134 * (2 * n + 3) + 16 : ℕ) : ℝ) := by exact_mod_cast hrBound
      have hleR : (A.runtime (sigmaD' n u) : ℝ) ≤ C * ((134 * (2 * n + 3) + 16 : ℕ) : ℝ) :=
        le_trans hrtR (le_trans hopt (mul_le_mul_of_nonneg_left hrR hCpos.le))
      have hTraw : Traw.steps (encodeCoords (sigmaD' n u)) = A.runtime (sigmaD' n u) := by
        simp [AlgCompTreeAlg.runtime_eq, Traw, hcol]
      rw [hTraw]
      exact Nat.le_floor hleR
    refine ⟨hspec.1, ?_⟩
    rw [hspec.2.1 hsteps_le]
    have hmem : pIdxD' n ∈ Traw.eval (encodeCoords (sigmaD' n u)) := by
      have h1 := (hCorr (pIdxD' n)).mpr hpart
      simpa [AlgCompTreeAlg.eval_eq, Traw, hcol] using h1
    simp [hmem]
  have hNo : ∀ f : Equiv.Perm (Fin n),
      ∀ u ∈ noBox n f, Tspec.WellDefined u ∧ Tspec.eval u = false := by
    intro f u hu
    obtain ⟨hgp, hperm, hnotpart⟩ := noBox_not_participates hn1 f hu
    have ⟨hW, hCorr⟩ := hAcorr (sigmaD' n u) (setD' n u) hgp hperm
    have hcol : (fun i ↦ (sigmaD' n u i).color) = colorsD' n := funext (sigmaD'_color n u)
    rw [hcol] at hW
    have hspec := hEval_common u hW
    refine ⟨hspec.1, ?_⟩
    by_cases hle : Traw.steps (encodeCoords (sigmaD' n u)) ≤ B
    · rw [hspec.2.1 hle]
      have hnotmem : pIdxD' n ∉ Traw.eval (encodeCoords (sigmaD' n u)) := fun hm ↦ by
        have h1 : pIdxD' n ∈ A.eval (sigmaD' n u) := by
          simpa [AlgCompTreeAlg.eval_eq, Traw, hcol] using hm
        exact hnotpart ((hCorr (pIdxD' n)).mp h1)
      simp [hnotmem]
    · exact hspec.2.2 (Nat.lt_of_not_ge hle)
  let ePerm : Fin n.factorial ≃ Equiv.Perm (Fin n) :=
    (Fintype.equivFinOfCardEq (Fintype.card_perm.trans (by simp))).symm
  have hBenOr : n.factorial ≤ 3 ^ H * 5 ^ (n + 3 * H) :=
    ben_or_open_bound Tspec hTdepth (yesRegion n) hYes
      (fun j ↦ noBox n (ePerm j))
      (fun j ↦ noBox_isOpen n (ePerm j))
      (fun j ↦ noBox_nonempty n (ePerm j))
      (fun j₁ j₂ hne ↦ noBox_pairwise_disjoint n (fun h ↦ hne (ePerm.injective h)))
      (fun j ↦ hNo (ePerm j))
      (fun j ↦ frontier_noBox_subset_closure_yesRegion n (ePerm j))
  have hB_le : B ≤ K * n := by
    have hlin : (134 * (2 * n + 3) + 16 : ℕ) ≤ 700 * n := by omega
    have hlinR : ((134 * (2 * n + 3) + 16 : ℕ) : ℝ) ≤ (700 : ℝ) * (n : ℝ) := by exact_mod_cast hlin
    have h1 : C * ((134 * (2 * n + 3) + 16 : ℕ) : ℝ) ≤ (K : ℝ) * (n : ℝ) := by
      have hCK : C * 700 ≤ (K : ℝ) := by
        have := Nat.le_ceil (C * 700)
        dsimp only [K]; push_cast; linarith
      calc C * ((134 * (2 * n + 3) + 16 : ℕ) : ℝ)
          ≤ C * ((700 : ℝ) * (n : ℝ)) := mul_le_mul_of_nonneg_left hlinR hCpos.le
        _ = (C * 700) * (n : ℝ) := by ring
        _ ≤ (K : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hCK (Nat.cast_nonneg n)
    have h2 : (B : ℝ) ≤ (K * n : ℕ) := by
      have hfl := Nat.floor_le (mul_nonneg hCpos.le (Nat.cast_nonneg (134 * (2 * n + 3) + 16)))
      rw [Nat.cast_mul]
      exact le_trans hfl h1
    exact_mod_cast h2
  have hH_le : H ≤ (K + 1) * n := by dsimp only [H]; nlinarith
  have h3H_le : n + 3 * H ≤ (3 * K + 4) * n := by nlinarith
  have hRHS_le : 3 ^ H * 5 ^ (n + 3 * H) ≤ B0 ^ n := by
    calc 3 ^ H * 5 ^ (n + 3 * H)
        ≤ 3 ^ ((K + 1) * n) * 5 ^ ((3 * K + 4) * n) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hH_le)
            (Nat.pow_le_pow_right (by decide) h3H_le)
      _ = (3 ^ (K + 1)) ^ n * (5 ^ (3 * K + 4)) ^ n := by
          rw [pow_mul 3 (K + 1) n, pow_mul 5 (3 * K + 4) n]
      _ = B0 ^ n := by rw [← mul_pow]
  have hlt : B0 ^ n < n.factorial := by
    have hpow_lt : (B0 ^ 2) ^ m < m ^ m :=
      Nat.pow_lt_pow_left (by dsimp only [m]; omega) (by omega)
    have hEq : B0 ^ n = (B0 ^ 2) ^ m := by dsimp only [n]; rw [← pow_mul]
    rw [hEq]
    exact lt_of_lt_of_le hpow_lt (pow_le_factorial_two_mul m)
  exact absurd (le_trans hBenOr hRHS_le) (not_le.mpr hlt)

/-! ### Part 3: Concrete non-degenerate joint-hypothesis witness -/

/-- Concrete 4-point general-position bichromatic configuration confirming joint non-vacuity of
`IsGeneralPosition`, `VisibleIn`, `ParticipatesIn`, `participatingPoints`, `visibleRedBluePairs`,
`optParticipating`, and `optPairs`. -/
theorem nondegenerate_bichromatic_witness :
    ∃ S : Finset ColoredPoint,
      S.card = 4 ∧
      IsGeneralPosition S ∧
      0 < (participatingPoints S).card ∧
      0 < (visibleRedBluePairs S).card ∧
      0 < optParticipating S ∧
      0 < optPairs S := by
  classical
  let r1 : ColoredPoint := ⟨0, 0, .red⟩
  let b1 : ColoredPoint := ⟨1, 1, .blue⟩
  let r2 : ColoredPoint := ⟨2, 3, .red⟩
  let b2 : ColoredPoint := ⟨3, 2, .blue⟩
  let S : Finset ColoredPoint := {r1, b1, r2, b2}
  have hr1_ne_b1 : r1 ≠ b1 := fun h ↦ by
    have := congrArg ColoredPoint.x h; norm_num [r1, b1] at this
  have hr1_ne_r2 : r1 ≠ r2 := fun h ↦ by
    have := congrArg ColoredPoint.x h; norm_num [r1, r2] at this
  have hr1_ne_b2 : r1 ≠ b2 := fun h ↦ by
    have := congrArg ColoredPoint.x h; norm_num [r1, b2] at this
  have hb1_ne_r2 : b1 ≠ r2 := fun h ↦ by
    have := congrArg ColoredPoint.x h; norm_num [b1, r2] at this
  have hb1_ne_b2 : b1 ≠ b2 := fun h ↦ by
    have := congrArg ColoredPoint.x h; norm_num [b1, b2] at this
  have hr2_ne_b2 : r2 ≠ b2 := fun h ↦ by
    have := congrArg ColoredPoint.x h; norm_num [r2, b2] at this
  have hcard : S.card = 4 := by
    simp [S, hr1_ne_b1, hr1_ne_r2, hr1_ne_b2, hb1_ne_r2, hb1_ne_b2, hr2_ne_b2]
  have hgp : IsGeneralPosition S := by
    intro p hp q hq hpq
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl hpq
    all_goals constructor <;> norm_num [r1, b1, r2, b2]
  have hvis : VisibleIn S r1 b1 := by
    refine ⟨by simp [S], by simp [S], hr1_ne_b1, fun w hw hbox ↦ ?_⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
    simp only [openSpanBox_iff, r1, b1] at hbox
    rcases hw with rfl | rfl | rfl | rfl <;> norm_num [r1, b1, r2, b2] at hbox
  have hpart_r1 : r1 ∈ participatingPoints S :=
    (mem_participatingPoints_iff S r1).mpr
      ⟨by simp [S], b1, by simp [S], by decide, hvis⟩
  have hpair_r1b1 : (r1, b1) ∈ visibleRedBluePairs S :=
    (mem_visibleRedBluePairs_iff S (r1, b1)).mpr ⟨rfl, rfl, hvis⟩
  have hopt1 : 0 < optParticipating S := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    obtain ⟨σ₀, hσ₀⟩ := exists_isPermutationOf S
    have hle : S.card ≤ optParticipating S :=
      le_optParticipating ⟨instanceOptimalParticipatingAlg,
        (theorem_instance_optimal_participating).1⟩ fun A _ ↦
        le_trans (Nat.le_add_right _ _) (A.runtimeParticipating_le_maxRuntime hσ₀)
    omega
  have hopt2 : 0 < optPairs S := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    obtain ⟨σ₀, hσ₀⟩ := exists_isPermutationOf S
    have hle : S.card ≤ optPairs S :=
      le_optPairs ⟨instanceOptimalPairsAlg, (theorem_instance_optimal_pairs).1⟩ fun A _ ↦ by
        have h1 : S.card ≤ A.runtimePairs σ₀ := by rw [CompAlg.runtimePairs_eq]; omega
        exact le_trans h1 (A.runtimePairs_le_maxRuntime hσ₀)
    omega
  exact ⟨S, hcard, hgp, Finset.card_pos.mpr ⟨r1, hpart_r1⟩,
    Finset.card_pos.mpr ⟨(r1, b1), hpair_r1b1⟩, hopt1, hopt2⟩

end

end Papers.arxiv_2106_05638
