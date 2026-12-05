module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Badin de Montjoye, "A Recursive
   Algorithm for Solving Simple Stochastic Games", arXiv:2110.01030,
   https://arxiv.org/abs/2110.01030. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01030.SwitchTheory
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Counterexample to Un-Repaired Theorem `thm:tripathi_super_switch`

Concrete 6-vertex stopping binary SSG showing that the literal statement of Theorem
`thm:tripathi_super_switch` (`arXiv:2110.01030`, `main.tex:563-565`) requires the hypothesis
`S_σ ⊆ T` (which is implicitly used in `main.tex:568` and holds at every call site in Section 4
and in the `T = V_MAX` specialization).

## Main definitions

* `Papers.arxiv_2110_01030.tripathiCounterexampleGame`: 6-vertex stopping binary SSG on `Fin 6`.

## Main results

* `Papers.arxiv_2110_01030.tripathi_super_switch_counterexample`: exhibits a non-optimal
  strategy `σ`, a set `T = {0, 1}` intersecting `S_σ`, and a `(σ, T)`-super-switch `σ'` with
  `|D_{σ,σ'}| = 2` for which **no** `(σ, T)`-super-switch `σ'' ≠ σ'` satisfies
  `v_{σ''} ≤ v_{σ'}`.
-/

public section

namespace Papers.arxiv_2110_01030

open Finset

private def ceKind (x : Fin 6) : VertexKind :=
  if x.1 < 3 then .max else .sink

private def ceOutNbrs (x : Fin 6) : Finset (Fin 6) :=
  if x.1 < 2 then {2, 4} else if x.1 = 2 then {3, 5} else ∅

private def ceSinkVal (x : Fin 6) : ℚ :=
  if x = 4 then 1 / 2 else if x = 5 then 1 else 0

/-- A 6-vertex stopping binary SSG where MAX vertices `0, 1` choose between MAX vertex `2` and
sink `4` (value `1/2`), while MAX vertex `2` chooses between sink `3` (value `0`) and sink `5`
(value `1`). -/
def tripathiCounterexampleGame : SSG (Fin 6) where
  kind := ceKind
  outNbrs := ceOutNbrs
  two_le_card_max := by decide
  two_le_card_min := by decide
  prob _ _ := 0
  prob_nonneg _ _ := le_rfl
  prob_eq_zero_of_not_mem _ _ _ _ := rfl
  sum_prob_random x hx := by
    fin_cases x <;> simp [ceKind] at hx
  sinkVal := ceSinkVal
  sinkVal_nonneg x hx := by
    fin_cases x <;> simp [ceKind, ceSinkVal] at hx ⊢
  sinkVal_le_one x hx := by
    fin_cases x <;> simp [ceKind, ceSinkVal] at hx ⊢
    norm_num

private theorem tripathiCounterexampleGame_isBinary : tripathiCounterexampleGame.IsBinary := by
  intro x hx
  fin_cases x <;> simp [tripathiCounterexampleGame, ceKind, ceOutNbrs] at hx ⊢

/-- Initial strategy `σ` mapping `0 ↦ 2`, `1 ↦ 2`, `2 ↦ 3` (`v_σ = (0, 0, 0, 0, 1/2, 1)`). -/
def ceSigma : MaxStrategy tripathiCounterexampleGame where
  choose x _ := if x.1 < 2 then 2 else 3
  mem_outNbrs x hx := by
    fin_cases x <;> simp [tripathiCounterexampleGame, ceKind, ceOutNbrs] at hx ⊢

/-- Super-switch `σ'` mapping `0 ↦ 4`, `1 ↦ 4`, `2 ↦ 5` (`v_{σ'} = (1/2, 1/2, 1, 0, 1/2, 1)`). -/
def ceSigma' : MaxStrategy tripathiCounterexampleGame where
  choose x _ := if x.1 < 2 then 4 else 5
  mem_outNbrs x hx := by
    fin_cases x <;> simp [tripathiCounterexampleGame, ceKind, ceOutNbrs] at hx ⊢

private theorem ce_maxValue_sinks (σ : MaxStrategy tripathiCounterexampleGame) :
    tripathiCounterexampleGame.maxValue σ 3 = 0 ∧
    tripathiCounterexampleGame.maxValue σ 4 = (1 / 2 : ℝ) ∧
    tripathiCounterexampleGame.maxValue σ 5 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [tripathiCounterexampleGame, ceSinkVal] using
      tripathiCounterexampleGame.maxValue_sink σ (x := (3 : Fin 6)) (by decide)
  · simpa [tripathiCounterexampleGame, ceSinkVal] using
      tripathiCounterexampleGame.maxValue_sink σ (x := (4 : Fin 6)) (by decide)
  · simpa [tripathiCounterexampleGame, ceSinkVal] using
      tripathiCounterexampleGame.maxValue_sink σ (x := (5 : Fin 6)) (by decide)

private theorem ceSigma_values :
    tripathiCounterexampleGame.maxValue ceSigma 0 = 0 ∧
    tripathiCounterexampleGame.maxValue ceSigma 1 = 0 ∧
    tripathiCounterexampleGame.maxValue ceSigma 2 = 0 := by
  have ⟨h3, _, _⟩ := ce_maxValue_sinks ceSigma
  have h2 : tripathiCounterexampleGame.maxValue ceSigma 2 = 0 := by
    rw [tripathiCounterexampleGame.maxValue_max ceSigma (x := (2 : Fin 6)) (by decide)]
    exact h3
  have h0 : tripathiCounterexampleGame.maxValue ceSigma 0 = 0 := by
    rw [tripathiCounterexampleGame.maxValue_max ceSigma (x := (0 : Fin 6)) (by decide)]
    exact h2
  have h1 : tripathiCounterexampleGame.maxValue ceSigma 1 = 0 := by
    rw [tripathiCounterexampleGame.maxValue_max ceSigma (x := (1 : Fin 6)) (by decide)]
    exact h2
  exact ⟨h0, h1, h2⟩

private theorem ceSigma'_values :
    tripathiCounterexampleGame.maxValue ceSigma' 0 = (1 / 2 : ℝ) ∧
    tripathiCounterexampleGame.maxValue ceSigma' 1 = (1 / 2 : ℝ) ∧
    tripathiCounterexampleGame.maxValue ceSigma' 2 = 1 := by
  have ⟨_, h4, h5⟩ := ce_maxValue_sinks ceSigma'
  have h2 : tripathiCounterexampleGame.maxValue ceSigma' 2 = 1 := by
    rw [tripathiCounterexampleGame.maxValue_max ceSigma' (x := (2 : Fin 6)) (by decide)]
    exact h5
  have h0 : tripathiCounterexampleGame.maxValue ceSigma' 0 = (1 / 2 : ℝ) := by
    rw [tripathiCounterexampleGame.maxValue_max ceSigma' (x := (0 : Fin 6)) (by decide)]
    exact h4
  have h1 : tripathiCounterexampleGame.maxValue ceSigma' 1 = (1 / 2 : ℝ) := by
    rw [tripathiCounterexampleGame.maxValue_max ceSigma' (x := (1 : Fin 6)) (by decide)]
    exact h4
  exact ⟨h0, h1, h2⟩

/-- **Counterexample to the literal statement of Theorem `thm:tripathi_super_switch`
(`main.tex:563-565`)**: Without the hypothesis `S_σ ⊆ T`, even on a stopping binary SSG with
`|D_{σ,σ'}| = 2`, there are **zero** `(σ, T)`-super-switches `σ'' ≠ σ'` satisfying
`v_{σ''} ≤ v_{σ'}`. -/
theorem tripathi_super_switch_counterexample :
    let G := tripathiCounterexampleGame
    let T : Finset (Fin 6) := {0, 1}
    G.IsBinary ∧
    ¬ G.IsOptimalMax ceSigma ∧
    (T ∩ G.switchSet ceSigma).Nonempty ∧
    G.IsSuperSwitch ceSigma T ceSigma' ∧
    (G.switchedSet ceSigma ceSigma' T).card = 2 ∧
    ∀ σ'' : MaxStrategy G, G.IsSuperSwitch ceSigma T σ'' → σ'' ≠ ceSigma' →
      ¬ (G.maxValue σ'' ≤ G.maxValue ceSigma') := by
  intro G T
  have ⟨h3, h4, h5⟩ := ce_maxValue_sinks ceSigma
  have ⟨h0, h1, h2⟩ := ceSigma_values
  have ⟨h0', h1', h2'⟩ := ceSigma'_values
  have h0S : (0 : Fin 6) ∈ G.switchSet ceSigma := by
    rw [G.mem_switchSet]
    exact ⟨by decide, 4, by decide, by linarith⟩
  have hD : G.switchedSet ceSigma ceSigma' T = {0, 1} := by
    ext x
    rw [G.mem_switchedSet]
    fin_cases x <;> simp [T, G, tripathiCounterexampleGame, ceKind, ceSigma, ceSigma']
  have hS' : G.switchSet ceSigma' ⊆ T := by
    intro x hxS
    obtain ⟨hx, y, hy, hlt⟩ := G.mem_switchSet.mp hxS
    fin_cases x
    · exact Finset.mem_insert_self 0 {1}
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)
    · have ⟨h3', _, h5'⟩ := ce_maxValue_sinks ceSigma'
      have hy' : y = 3 ∨ y = 5 := by
        simpa [G, tripathiCounterexampleGame, ceOutNbrs] using hy
      change G.maxValue ceSigma' 2 < G.maxValue ceSigma' y at hlt
      rcases hy' with rfl | rfl <;> linarith
    · exact absurd hx (by decide)
    · exact absurd hx (by decide)
    · exact absurd hx (by decide)
  have hss' : G.IsSuperSwitch ceSigma T ceSigma' := by
    rw [G.isSuperSwitch_iff, hD]
    refine ⟨Finset.insert_nonempty 0 {1}, ?_, hS'⟩
    intro x hx hxkind
    rw [G.mem_improvementSet]
    have hx01 : x = 0 ∨ x = 1 := by simpa using hx
    rcases hx01 with rfl | rfl
    · exact ⟨ceSigma'.mem_outNbrs 0 hxkind, by
        change G.maxValue ceSigma 0 < G.maxValue ceSigma 4; linarith⟩
    · exact ⟨ceSigma'.mem_outNbrs 1 hxkind, by
        change G.maxValue ceSigma 1 < G.maxValue ceSigma 4; linarith⟩
  refine ⟨tripathiCounterexampleGame_isBinary, ?_, ⟨0, Finset.mem_inter.mpr ⟨by decide, h0S⟩⟩,
    hss', by rw [hD]; decide, ?_⟩
  · rw [G.isOptimalMax_iff_switchSet_eq_empty]
    exact Finset.nonempty_iff_ne_empty.mp ⟨0, h0S⟩
  · intro σ'' hss'' hne'' hle''
    obtain ⟨_, _, hsub''⟩ := G.isSuperSwitch_iff.mp hss''
    have ⟨h3'', h4'', h5''⟩ := ce_maxValue_sinks σ''
    have hch2 : σ''.choose 2 (by decide) = 5 := by
      have hm := σ''.mem_outNbrs 2 (by decide)
      have hcases : σ''.choose 2 (by decide) = 3 ∨ σ''.choose 2 (by decide) = 5 := by
        simpa [G, tripathiCounterexampleGame, ceOutNbrs] using hm
      rcases hcases with h3eq | h5eq
      · exfalso
        have hv2 : G.maxValue σ'' 2 = 0 := by
          rw [G.maxValue_max σ'' (x := (2 : Fin 6)) (by decide), h3eq, h3'']
        have h2S : (2 : Fin 6) ∈ G.switchSet σ'' :=
          G.mem_switchSet.mpr ⟨by decide, 5, by decide, by linarith⟩
        have h2T : (2 : Fin 6) ∈ T := hsub'' h2S
        simp [T] at h2T
      · exact h5eq
    have hv2'' : G.maxValue σ'' 2 = 1 := by
      rw [G.maxValue_max σ'' (x := (2 : Fin 6)) (by decide), hch2, h5'']
    have h0_cases : σ''.choose 0 (by decide) = 2 ∨ σ''.choose 0 (by decide) = 4 := by
      simpa [G, tripathiCounterexampleGame, ceOutNbrs] using σ''.mem_outNbrs 0 (by decide)
    have h1_cases : σ''.choose 1 (by decide) = 2 ∨ σ''.choose 1 (by decide) = 4 := by
      simpa [G, tripathiCounterexampleGame, ceOutNbrs] using σ''.mem_outNbrs 1 (by decide)
    rcases h0_cases with h0eq | h0eq
    · have hv0'' : G.maxValue σ'' 0 = 1 := by
        rw [G.maxValue_max σ'' (x := (0 : Fin 6)) (by decide), h0eq, hv2'']
      have hle0 := hle'' 0
      linarith
    · rcases h1_cases with h1eq | h1eq
      · have hv1'' : G.maxValue σ'' 1 = 1 := by
          rw [G.maxValue_max σ'' (x := (1 : Fin 6)) (by decide), h1eq, hv2'']
        have hle1 := hle'' 1
        linarith
      · apply hne''
        ext x hx
        fin_cases x
        · exact congrArg Fin.val h0eq
        · exact congrArg Fin.val h1eq
        · exact congrArg Fin.val hch2
        · exact absurd hx (by decide)
        · exact absurd hx (by decide)
        · exact absurd hx (by decide)

end Papers.arxiv_2110_01030
