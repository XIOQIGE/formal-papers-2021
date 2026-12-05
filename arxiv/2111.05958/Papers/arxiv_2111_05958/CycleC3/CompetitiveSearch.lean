module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Steve Alpern and Li Zeng, "Social Distancing, Gathering, Search Games: Mobile Agents on Simple
Networks", arXiv:2111.05958 (v1), https://arxiv.org/abs/2111.05958. Original paper copyright
(c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2111_05958.CycleC3.TeamSearch

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.MarkovChain.FiniteEntrance

/-!
# Competitive Search Game on the Triangle Graph

Formalizes Section 4.4 ("Competitive Search", Figure 6, Equation (6), and Proposition 4)
of Steve Alpern and Li Zeng, *Social Distancing, Gathering, Search Games: Mobile Agents on Simple
Networks* (`arXiv:2111.05958v1`).

## Main declarations

- `Papers.arxiv_2111_05958.oneStepCaptureProb`,
  `Papers.arxiv_2111_05958.searchKernel_toReal_oneStepCapture`,
  `Papers.arxiv_2111_05958.searchKernel_apply_oneStepCapture`,
  `Papers.arxiv_2111_05958.oneStepCaptureProb_le_one_of_lt`,
  `Papers.arxiv_2111_05958.oneStepCaptureProb_le_zero_of_gt`,
  `Papers.arxiv_2111_05958.oneStepCaptureProb_hider_one_third`: one-step capture probability
  `W(s, h)` and dominance thresholds `h < 1 / 3` (`s = 1`), `h > 1 / 3` (`s = 0`), and `h = 1 / 3`.
- `Papers.arxiv_2111_05958.searcher2Reward`,
  `Papers.arxiv_2111_05958.searcher2Payoff`,
  `Papers.arxiv_2111_05958.IsSymmetricCompSearchNash`: terminal competitive reward (`1` for
  unique capture, `1 / 2` for simultaneous tie), expected payoff `a_3 + (1 / 2) a_5`, and
  searcher-symmetric Nash equilibrium predicate.
- `Papers.arxiv_2111_05958.paperSearchQuintic`,
  `Papers.arxiv_2111_05958.exists_paperSearchQuintic_eq_zero`,
  `Papers.arxiv_2111_05958.not_isSymmetricCompSearchNash_of_paperSearchQuintic_eq_zero`,
  `Papers.arxiv_2111_05958.c3_compSearch_symmetric_nash_iff`: proof that every root `s ∈ [0, 1]`
  of `paperSearchQuintic` fails to form an equilibrium against `h = 1 / 3`, and characterization
  of `(r, h) = (1 / 3, 1 / 3)` as the unique searcher-symmetric Nash equilibrium.

## Source correspondence

- Section 4.4, Figure 6, Equation (6), and Proposition 4 (`name.tex` lines 871–967):
  `oneStepCaptureProb`, `searchKernel_toReal_oneStepCapture`, `searcher2Reward`, `searcher2Payoff`,
  `IsSymmetricCompSearchNash`, `paperSearchQuintic`, `exists_paperSearchQuintic_eq_zero`,
  `not_isSymmetricCompSearchNash_of_paperSearchQuintic_eq_zero`, `c3_compSearch_symmetric_nash_iff`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2111_05958

private lemma c3_degree' (u : Fin 3) : (cycleGraph 3).degree u = 2 := by fin_cases u <;> decide

private lemma c3_adj_iff' (u v : Fin 3) : (cycleGraph 3).Adj u v ↔ u ≠ v := by
  fin_cases u <;> fin_cases v <;> decide

private lemma lrwStepProb_c3' (p : ℝ) (u v : Fin 3) :
    lrwStepProb (cycleGraph 3) p u v = if v = u then p else (1 - p) / 2 := by
  have hdeg : (cycleGraph 3).degree u = 2 := c3_degree' u
  rw [lrwStepProb_of_degree_pos (by omega), hdeg]
  by_cases hvu : v = u
  · simp [hvu]
  · simp [hvu, (c3_adj_iff' u v).mpr (Ne.symm hvu)]

private lemma searchKernel_toReal_vec3' {r s h : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hh : h ∈ Set.Icc (0 : ℝ) 1) (x0 x1 x2 a b c : Fin 3) :
    (searchKernel r s h ![x0, x1, x2] {![a, b, c]}).toReal =
      (if a = x0 then r else (1 - r) / 2) * (if b = x1 then s else (1 - s) / 2) *
        (if c = x2 then h else (1 - h) / 2) :=
  searchKernel_toReal_singleton hr hs hh ![x0, x1, x2] ![a, b, c]

private lemma compSearchState_vec3' (a b c : Fin 3) :
    compSearchState ![a, b, c] = if c = a then (if c = b then 4 else 3)
      else if c = b then 2 else if a = b then 1 else 0 := rfl

/-- One-step probability `W(s, h)` that Searcher 2 (laziness `s`) captures the Hider (laziness `h`)
on `cycleGraph 3` when starting on distinct vertices. -/
noncomputable def oneStepCaptureProb (s h : ℝ) : ℝ :=
  (1 / 4 - 3 / 4 * h) * s + (1 / 4 * h + 1 / 4)

/-- Definitional expansion of `oneStepCaptureProb`. -/
theorem oneStepCaptureProb_def (s h : ℝ) :
    oneStepCaptureProb s h = (1 / 4 - 3 / 4 * h) * s + (1 / 4 * h + 1 / 4) := rfl

/-- Conditioning decomposition of `oneStepCaptureProb` according to whether the hider holds (`h`)
or moves (`1 - h`). -/
theorem oneStepCaptureProb_eq (s h : ℝ) :
    oneStepCaptureProb s h = h * ((1 - s) / 2) + (1 - h) * (s / 2 + (1 - s) / 4) := by
  rw [oneStepCaptureProb_def]; ring

/-- From any configuration `x : Fin 3 → Fin 3` on `cycleGraph 3` with `x 1 ≠ x 2`, the one-step
real probability under `searchKernel r s h` that Searcher 2 coincides with the Hider (`y 1 = y 2`)
equals `oneStepCaptureProb s h`. -/
theorem searchKernel_toReal_oneStepCapture {r s h : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hh : h ∈ Set.Icc (0 : ℝ) 1)
    {x : Fin 3 → Fin 3} (hx : x 1 ≠ x 2) :
    (searchKernel r s h x {y : Fin 3 → Fin 3 | y 1 = y 2}).toReal = oneStepCaptureProb s h := by
  let _ := isMarkovKernel_searchKernel hr hs hh
  let S : Finset (Fin 3 → Fin 3) := Finset.univ.filter fun y ↦ y 1 = y 2
  have hset : ({y : Fin 3 → Fin 3 | y 1 = y 2} : Set (Fin 3 → Fin 3)) =
      ⋃ y ∈ S, ({y} : Set (Fin 3 → Fin 3)) := by ext y; simp [S]
  rw [hset, measure_biUnion_finset (fun _ _ _ _ huv ↦ Set.disjoint_singleton.mpr huv)
    (fun u _ ↦ measurableSet_singleton u),
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), Finset.sum_filter, sum_fin3_vec]
  have hstep : ∀ a b c : Fin 3,
      (if (![a, b, c] : Fin 3 → Fin 3) 1 = (![a, b, c] : Fin 3 → Fin 3) 2 then
        (searchKernel r s h x {![a, b, c]}).toReal else 0) =
      (if a = x 0 then r else (1 - r) / 2) *
        (if b = c then (if b = x 1 then s else (1 - s) / 2) *
          (if c = x 2 then h else (1 - h) / 2) else 0) := fun a b c ↦ by
    rw [searchKernel_toReal_singleton hr hs hh]
    change (if b = c then (if a = x 0 then r else (1 - r) / 2) *
      (if b = x 1 then s else (1 - s) / 2) * (if c = x 2 then h else (1 - h) / 2) else 0) = _
    by_cases hbc : b = c
    · simp only [hbc, ↓reduceIte]; ring
    · simp only [hbc, ↓reduceIte, mul_zero]
  simp_rw [hstep, ← Finset.mul_sum]
  rw [← Finset.sum_mul]
  have hr_sum : ∑ a : Fin 3, (if a = x 0 then r else (1 - r) / 2) = 1 := by
    have hsum := sum_lrwStepProb (cycleGraph 3) r (x 0)
    simp_rw [lrwStepProb_c3'] at hsum; exact hsum
  rw [hr_sum, one_mul]
  generalize x 1 = u, x 2 = v at hx ⊢
  rcases (by fin_cases u <;> simp : u = 0 ∨ u = 1 ∨ u = 2) with rfl | rfl | rfl <;>
    rcases (by fin_cases v <;> simp : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hx
    | (simp only [Fin.sum_univ_three, Fin.reduceEq, ↓reduceIte, oneStepCaptureProb_def]; ring)

/-- `ℝ≥0∞`-valued counterpart of `searchKernel_toReal_oneStepCapture`. -/
theorem searchKernel_apply_oneStepCapture {r s h : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hh : h ∈ Set.Icc (0 : ℝ) 1)
    {x : Fin 3 → Fin 3} (hx : x 1 ≠ x 2) :
    searchKernel r s h x {y : Fin 3 → Fin 3 | y 1 = y 2} =
      ENNReal.ofReal (oneStepCaptureProb s h) := by
  let _ := isMarkovKernel_searchKernel hr hs hh
  rw [← searchKernel_toReal_oneStepCapture hr hs hh hx,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- When `h < 1 / 3`, `oneStepCaptureProb s h` is uniquely maximized on `[0, 1]` at `s = 1`. -/
theorem oneStepCaptureProb_le_one_of_lt {s h : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hh : h < 1 / 3) :
    oneStepCaptureProb s h ≤ oneStepCaptureProb 1 h ∧
      (oneStepCaptureProb s h = oneStepCaptureProb 1 h ↔ s = 1) := by
  have hdiff : oneStepCaptureProb 1 h - oneStepCaptureProb s h =
      (1 / 4 - 3 / 4 * h) * (1 - s) := by rw [oneStepCaptureProb_def, oneStepCaptureProb_def]; ring
  have hslope : 0 < 1 / 4 - 3 / 4 * h := by linarith
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  refine ⟨by nlinarith, ⟨fun heq ↦ ?_, fun hs1 ↦ by rw [hs1]⟩⟩
  rcases mul_eq_zero.mp (by linarith : (1 / 4 - 3 / 4 * h) * (1 - s) = 0) with hc | hs0 <;>
    linarith

/-- When `1 / 3 < h`, `oneStepCaptureProb s h` is uniquely maximized on `[0, 1]` at `s = 0`. -/
theorem oneStepCaptureProb_le_zero_of_gt {s h : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hh : 1 / 3 < h) :
    oneStepCaptureProb s h ≤ oneStepCaptureProb 0 h ∧
      (oneStepCaptureProb s h = oneStepCaptureProb 0 h ↔ s = 0) := by
  have hdiff : oneStepCaptureProb 0 h - oneStepCaptureProb s h =
      (3 / 4 * h - 1 / 4) * s := by rw [oneStepCaptureProb_def, oneStepCaptureProb_def]; ring
  have hslope : 0 < 3 / 4 * h - 1 / 4 := by linarith
  refine ⟨by nlinarith [hs.1], ⟨fun heq ↦ ?_, fun hs0 ↦ by rw [hs0]⟩⟩
  rcases mul_eq_zero.mp (by linarith : (3 / 4 * h - 1 / 4) * s = 0) with hc | hs0
  · linarith
  · exact hs0

/-- When the hider adopts the loop-random walk (`h = 1 / 3`), `oneStepCaptureProb s (1 / 3) = 1 / 3`
for every `s : ℝ`. -/
@[simp, grind =]
theorem oneStepCaptureProb_hider_one_third (s : ℝ) :
    oneStepCaptureProb s 3⁻¹ = 1 / 3 := by rw [oneStepCaptureProb_def]; ring

private noncomputable def searcher2StateReward (q : Fin 5) : ℝ :=
  if q = 2 then 1 else if q = 4 then 1 / 2 else 0

/-- Terminal reward of Searcher 2 upon capture: `1` if Searcher 2 captures alone
(`compSearchState x = 2`), `1 / 2` on a simultaneous tie (`compSearchState x = 4`), else `0`. -/
noncomputable def searcher2Reward (x : Fin 3 → Fin 3) : ℝ :=
  if compSearchState x = 2 then 1 else if compSearchState x = 4 then 1 / 2 else 0

/-- Definitional expansion of `searcher2Reward`. -/
theorem searcher2Reward_def (x : Fin 3 → Fin 3) :
    searcher2Reward x =
      if compSearchState x = 2 then 1 else if compSearchState x = 4 then 1 / 2 else 0 := rfl

/-- Expected terminal competitive payoff `a_3 + (1 / 2) a_5` of Searcher 2 starting from a uniform
random initial configuration on `cycleGraph 3` when `r, s, h ∈ [0, 1]` (defaulting to `0` outside
`[0, 1]^3`). -/
noncomputable def searcher2Payoff (r s h : ℝ) : ℝ := by
  classical
  exact if hp : r ∈ Set.Icc (0 : ℝ) 1 ∧ s ∈ Set.Icc (0 : ℝ) 1 ∧ h ∈ Set.Icc (0 : ℝ) 1 then
    let _ := isMarkovKernel_searchKernel hp.1 hp.2.1 hp.2.2
    (∑ x : Fin 3 → Fin 3,
      expectedAbsorptionPayoff (searchKernel r s h) hiderCapturedSet searcher2Reward x) / 27
  else 0

/-- Definitional expansion of `searcher2Payoff` on `[0, 1]^3`. -/
theorem searcher2Payoff_def {r s h : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hh : h ∈ Set.Icc (0 : ℝ) 1)
    [IsMarkovKernel (searchKernel r s h)] :
    searcher2Payoff r s h =
      (∑ x : Fin 3 → Fin 3,
        expectedAbsorptionPayoff (searchKernel r s h) hiderCapturedSet searcher2Reward x) / 27 := by
  classical
  unfold searcher2Payoff
  have hp : r ∈ Set.Icc (0 : ℝ) 1 ∧ s ∈ Set.Icc (0 : ℝ) 1 ∧ h ∈ Set.Icc (0 : ℝ) 1 := ⟨hr, hs, hh⟩
  simp [hp]

/-- Searcher-symmetric Nash equilibrium predicate `(r, r, h)` on `[0, 1]` for the three-player
competitive search game on `cycleGraph 3`. -/
def IsSymmetricCompSearchNash (r h : ℝ) : Prop :=
  r ∈ Set.Icc (0 : ℝ) 1 ∧ h ∈ Set.Icc (0 : ℝ) 1 ∧
    (∀ h' ∈ Set.Icc (0 : ℝ) 1, teamCaptureTime r r h' ≤ teamCaptureTime r r h) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, searcher2Payoff r s h ≤ searcher2Payoff r r h)

/-- Definitional expansion of `IsSymmetricCompSearchNash`. -/
theorem isSymmetricCompSearchNash_def (r h : ℝ) :
    IsSymmetricCompSearchNash r h ↔
      r ∈ Set.Icc (0 : ℝ) 1 ∧ h ∈ Set.Icc (0 : ℝ) 1 ∧
        (∀ h' ∈ Set.Icc (0 : ℝ) 1, teamCaptureTime r r h' ≤ teamCaptureTime r r h) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, searcher2Payoff r s h ≤ searcher2Payoff r r h) := Iff.rfl

private noncomputable def searcher2ImmediateReward (r s h : ℝ) (i : Fin 2) : ℝ :=
  match i with
  | 0 => (4 + 2 * h - 2 * r + 2 * s + 4 * r * s + 4 * r * h - 8 * s * h - 6 * r * s * h) / 16
  | 1 => (3 + 3 * h + r + 5 * s - 5 * r * s + r * h - 11 * s * h + 3 * r * s * h) / 16

private lemma searchKernel_lumpable_immediateReward {r s h : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hh : h ∈ Set.Icc (0 : ℝ) 1)
    {x : Fin 3 → Fin 3} {i : Fin 2} (hx : compSearchState x = i.castAdd 3) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin 3 → Fin 3 ↦ compSearchState y ∈ capturedStateSet),
      (searchKernel r s h x {y}).toReal * searcher2StateReward (compSearchState y) =
        searcher2ImmediateReward r s h i := by
  let f : Fin 5 → ℝ := fun q ↦ if q = 2 then 1 else if q = 4 then 1 / 2 else 0
  have hfilter :
      ∑ y ∈ Finset.univ.filter (fun y : Fin 3 → Fin 3 ↦ compSearchState y ∈ capturedStateSet),
        (searchKernel r s h x {y}).toReal * searcher2StateReward (compSearchState y) =
      ∑ y : Fin 3 → Fin 3, (searchKernel r s h x {y}).toReal * f (compSearchState y) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    generalize compSearchState y = q
    fin_cases q <;> simp [f, searcher2StateReward]
  rw [hfilter, sum_searchKernel_of_compSearchState hr hs hh hx f]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    · simp only [Fin.sum_univ_three, ↓reduceIte, searchKernel_toReal_vec3' hr hs hh,
        compSearchState_vec3', f, searcher2ImmediateReward, Fin.reduceEq]
      ring

private lemma searcher2Payoff_eq_of_lumped_sol {r s h : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (hnot : ¬ (r = 1 ∧ s = 1 ∧ h = 1)) {u : Fin 2 → ℝ}
    (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1)
    (heq : (1 - generalSearchMatrix r s h).mulVec u = searcher2ImmediateReward r s h) :
    searcher2Payoff r s h = 5 / 18 + (2 / 9) * (u 0 + u 1) := by
  classical
  let _ := isMarkovKernel_searchKernel hr hs hh
  rw [searcher2Payoff_def hr hs hh, hiderCapturedSet_eq_preimage]
  change (∑ x : Fin 3 → Fin 3,
      expectedAbsorptionPayoff (searchKernel r s h) (compSearchState ⁻¹' capturedStateSet)
        searcher2Reward x) / 27 = _
  have hr_Q : ∀ q ∈ capturedStateSet, 0 ≤ searcher2StateReward q := fun q _ ↦ by
    fin_cases q <;> simp [searcher2StateReward]
  have hrew : ∀ (x : Fin 3 → Fin 3) (hx : compSearchState x ∉ capturedStateSet),
      ∑ y ∈ Finset.univ.filter (fun y ↦ compSearchState y ∈ capturedStateSet),
        (searchKernel r s h x {y}).toReal * searcher2StateReward (compSearchState y) =
          (searcher2ImmediateReward r s h ∘ nonAbsorbingEquiv) ⟨compSearchState x, hx⟩ := by
    intro x hx
    have hxi : compSearchState x = (nonAbsorbingEquiv ⟨compSearchState x, hx⟩).castAdd 3 := by
      ext; rfl
    exact searchKernel_lumpable_immediateReward hr hs hh hxi
  have hu_Q : ∀ q : {q : Fin 5 // q ∉ capturedStateSet},
      0 ≤ (u ∘ nonAbsorbingEquiv) q := fun q ↦ by
    rcases Fin.exists_fin_two.mp ⟨nonAbsorbingEquiv q, rfl⟩ with hq | hq <;>
      simp [Function.comp_apply, hq, hu0, hu1]
  have hcomp : searcher2Reward = searcher2StateReward ∘ compSearchState := rfl
  rw [hcomp]
  have hpay := expectedAbsorptionPayoff_eq_of_lumped (searchKernel r s h) compSearchState
    capturedStateSet (subtypeSearchMatrix r s h)
    (searcher2ImmediateReward r s h ∘ nonAbsorbingEquiv) searcher2StateReward hr_Q
    (lumpable_subtypeSearchMatrix hr hs hh) hrew (canExit_subtypeSearchMatrix hr hs hh hnot)
    hu_Q (mulVec_subtypeSearchMatrix heq)
  conv_lhs => arg 1; arg 2; ext x; rw [hpay x]
  let g : Fin 5 → ℝ := fun q ↦
    if hq : q ∈ capturedStateSet then searcher2StateReward q
    else (u ∘ nonAbsorbingEquiv) ⟨q, hq⟩
  change (∑ x : Fin 3 → Fin 3, g (compSearchState x)) / 27 = _
  rw [sum_by_compSearchState g]
  have hg0 : g 0 = u 0 := by dsimp only [g]; rw [dite_eq_right (by simp)]; rfl
  have hg1 : g 1 = u 1 := by dsimp only [g]; rw [dite_eq_right (by simp)]; rfl
  have hg2 : g 2 = 1 := by dsimp only [g]; rw [dite_eq_left (by simp)]; rfl
  have hg3 : g 3 = 0 := by dsimp only [g]; rw [dite_eq_left (by simp)]; rfl
  have hg4 : g 4 = 1 / 2 := by dsimp only [g]; rw [dite_eq_left (by simp)]; rfl
  rw [hg0, hg1, hg2, hg3, hg4]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring

private lemma searcher2Payoff_hider_one_third {r s : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : searcher2Payoff r s (1 / 3) = 1 / 2 := by
  have hh : (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have heq : (1 - generalSearchMatrix r s (1 / 3)).mulVec ![1 / 2, 1 / 2] =
      searcher2ImmediateReward r s (1 / 3) := by
    ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply,
          generalSearchMatrix_def, searcher2ImmediateReward, Fin.reduceEq, ↓reduceIte,
          Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [searcher2Payoff_eq_of_lumped_sol hr hs hh (by norm_num) (by norm_num) (by norm_num) heq]
  norm_num

private lemma searcher2Payoff_symm {r h : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hh : h ∈ Set.Icc (0 : ℝ) 1) (hnot : ¬ (r = 1 ∧ h = 1)) :
    searcher2Payoff r r h = 1 / 2 := by
  have hnot3 : ¬ (r = 1 ∧ r = 1 ∧ h = 1) := fun ⟨hr1, _, hh1⟩ ↦ hnot ⟨hr1, hh1⟩
  have heq : (1 - generalSearchMatrix r r h).mulVec ![1 / 2, 1 / 2] =
      searcher2ImmediateReward r r h := by
    ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply,
          generalSearchMatrix_def, searcher2ImmediateReward, Fin.reduceEq, ↓reduceIte,
          Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [searcher2Payoff_eq_of_lumped_sol hr hr hh hnot3 (by norm_num) (by norm_num) heq]
  norm_num

private lemma markovChainLaw_eq_dirac_const {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ] {x : S}
    (hx : κ x {x} = 1) :
    markovChainLaw (Measure.dirac x) κ = Measure.dirac (fun _ : ℕ ↦ x) := by
  let ω₀ : ℕ → S := fun _ ↦ x
  have hstep : ∀ n : ℕ, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, ω n = x := fun n ↦ by
    induction n with
    | zero => exact κ.ae_eval_zero_eq_self x
    | succ n ih =>
      have hpair : Measurable (fun ω : ℕ → S ↦ (ω n, ω (n + 1))) := by fun_prop
      have htrans : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, ω n = x → ω (n + 1) = x := by
        rw [← ae_map_iff hpair.aemeasurable
          (p := fun b : S × S ↦ b.1 = x → b.2 = x) MeasurableSet.of_discrete,
          markovChainLaw_map_pair_succ]
        apply (Measure.ae_compProd_iff MeasurableSet.of_discrete).mpr
        refine ae_of_all _ fun y ↦ ?_
        by_cases hy : y = x
        · subst hy
          rw [ae_iff, show {b : S | ¬ (y = y → b = y)} = {y}ᶜ by ext b; simp]
          exact (prob_compl_eq_zero_iff MeasurableSet.of_discrete).mpr hx
        · simp [hy]
      filter_upwards [ih, htrans] with ω h1 h2 using h2 h1
  have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, ω ∈ ({ω₀} : Set (ℕ → S)) := by
    filter_upwards [ae_all_iff.mpr hstep] with ω hω using Set.mem_singleton_iff.mpr (funext hω)
  have hcompl_zero : markovChainLaw (Measure.dirac x) κ ({ω₀}ᶜ) = 0 := ae_iff.mp hae
  ext E hE
  by_cases hmem : ω₀ ∈ E
  · have hEc : markovChainLaw (Measure.dirac x) κ (Eᶜ) = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hmem)) hcompl_zero
    rw [Measure.dirac_apply' _ hE, Set.indicator_of_mem hmem, Pi.one_apply,
      (prob_compl_eq_zero_iff hE).mp hEc]
  · have hsub : E ⊆ {ω₀}ᶜ := fun ω hω hω0 ↦ by
      rw [Set.mem_singleton_iff.mp hω0] at hω; exact hmem hω
    rw [Measure.dirac_apply' _ hE, Set.indicator_of_notMem hmem,
      measure_mono_null hsub hcompl_zero]

private lemma searcher2Payoff_one_one_one : searcher2Payoff 1 1 1 = 5 / 18 := by
  classical
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  let _ := isMarkovKernel_searchKernel h1 h1 h1
  rw [searcher2Payoff_def h1 h1 h1]
  have hval : ∀ x : Fin 3 → Fin 3,
      expectedAbsorptionPayoff (searchKernel 1 1 1) hiderCapturedSet searcher2Reward x =
        if x ∈ hiderCapturedSet then searcher2Reward x else 0 := fun x ↦ by
    by_cases hx : x ∈ hiderCapturedSet
    · simp only [hx, ↓reduceIte]
      let P : (Fin 3 → Fin 3) → (Fin 3 → Fin 3) → ℝ := fun _ y ↦ if y = x then 1 else 0
      let κ₂ : Kernel (Fin 3 → Fin 3) (Fin 3 → Fin 3) := finiteMarkovKernel P
      let _ : IsMarkovKernel κ₂ :=
        isMarkovKernel_finiteMarkovKernel (fun _ y ↦ by dsimp [P]; split_ifs <;> norm_num)
          (fun _ ↦ by simp [P])
      have hlaw1 := markovChainLaw_eq_dirac_const (searchKernel 1 1 1)
        (searchKernel_one_one_one_singleton x)
      have hlaw2 := markovChainLaw_eq_dirac_const κ₂ (by simp [κ₂, P] : κ₂ x {x} = 1)
      rw [expectedAbsorptionPayoff_def, hlaw1, ← hlaw2, ← expectedAbsorptionPayoff_def]
      have hreach : ∀ z : Fin 3 → Fin 3, ∃ n : ℕ, 0 < (κ₂ ^ n) z hiderCapturedSet := fun z ↦ by
        refine ⟨1, ?_⟩
        rw [pow_one]
        exact (show (0 : ℝ≥0∞) < κ₂ z {x} by simp [κ₂, P]).trans_le
          (measure_mono (Set.singleton_subset_iff.mpr hx))
      have hr_nn : ∀ z : Fin 3 → Fin 3, 0 ≤ searcher2Reward z := fun z ↦ by
        rw [searcher2Reward_def]; split_ifs <;> norm_num
      let u : (Fin 3 → Fin 3) → ℝ := fun z ↦
        if z ∈ hiderCapturedSet then searcher2Reward z else searcher2Reward x
      have hux : u x = searcher2Reward x := ite_eq_left_iff.mpr fun hnx ↦ absurd hx hnx
      have hharm : ∀ z ∉ hiderCapturedSet, u z = ∑ y, (κ₂ z {y}).toReal * u y := fun z hz ↦ by
        have htr : ∀ y, (κ₂ z {y}).toReal = if y = x then 1 else 0 := fun _ ↦
          finiteMarkovKernel_toReal_singleton (by dsimp [P]; split_ifs <;> norm_num)
        simp_rw [htr, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_ite_eq' Finset.univ x, hux]
        change (if z ∈ hiderCapturedSet then searcher2Reward z else searcher2Reward x) =
          if x ∈ Finset.univ then searcher2Reward x else 0
        rw [ite_eq_right_iff.mpr fun hz' ↦ absurd hz' hz,
          ite_eq_left_iff.mpr fun hnx ↦ absurd (Finset.mem_univ x) hnx]
      have hu_nn : ∀ z, 0 ≤ u z := fun z ↦ by
        change 0 ≤ if z ∈ hiderCapturedSet then searcher2Reward z else searcher2Reward x
        split_ifs <;> exact hr_nn _
      have hbdry : ∀ z ∈ hiderCapturedSet, u z = searcher2Reward z := fun z hz ↦
        ite_eq_left_iff.mpr fun hnz ↦ absurd hz hnz
      exact (expectedAbsorptionPayoff_eq_of_harmonic κ₂ hreach (fun z _ ↦ hr_nn z)
        hu_nn hbdry hharm x).trans hux
    · simp only [hx, ↓reduceIte]
      exact expectedAbsorptionPayoff_eq_zero_of_closed (searchKernel 1 1 1)
        (Set.disjoint_singleton_left.mpr hx)
        (fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy]; exact searchKernel_one_one_one_singleton x)
        searcher2Reward (Set.mem_singleton x)
  simp_rw [hval, hiderCapturedSet_eq_preimage, Set.mem_preimage, searcher2Reward_def]
  let g : Fin 5 → ℝ := fun q ↦
    if q ∈ capturedStateSet then (if q = 2 then 1 else if q = 4 then 1 / 2 else 0) else 0
  change (∑ x : Fin 3 → Fin 3, g (compSearchState x)) / 27 = 5 / 18
  rw [sum_by_compSearchState g]
  simp only [g, mem_capturedStateSet, Fin.reduceEq, ↓reduceIte, nsmul_eq_mul, Nat.cast_ofNat]
  norm_num

private lemma searcher2Payoff_hider_zero_dev_one {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    searcher2Payoff r 1 0 = 1 / 2 + (1 - r) * (3 - r) / (3 * (11 - 3 * r ^ 2)) := by
  have hs : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hh : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
  set d := 11 - 3 * r ^ 2
  have hd : 0 < d := by dsimp [d]; linarith
  have hd_ne : d ≠ 0 := hd.ne'
  let u : Fin 2 → ℝ := ![(8 - 4 * r) / d, (15 - 4 * r - 3 * r ^ 2) / (2 * d)]
  have hu0 : 0 ≤ u 0 := div_nonneg (by linarith [hr.2]) hd.le
  have hu1 : 0 ≤ u 1 := div_nonneg (by linarith [hr.2]) (by positivity)
  have heq : (1 - generalSearchMatrix r 1 0).mulVec u = searcher2ImmediateReward r 1 0 := by
    ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply,
          generalSearchMatrix_def, searcher2ImmediateReward, Fin.reduceEq, ↓reduceIte, u,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hd_ne]; dsimp [d]; ring
  rw [searcher2Payoff_eq_of_lumped_sol hr hs hh (by norm_num) hu0 hu1 heq]
  dsimp [u]; field_simp [hd_ne]; dsimp [d]; ring

private lemma searcher2Payoff_hider_one_dev_zero {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    searcher2Payoff r 0 1 = 1 / 2 + 4 * r / (9 * (3 - r)) := by
  have hs : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hh : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hden : 0 < 6 - 2 * r := by linarith [hr.2]
  have hden3 : 0 < 3 - r := by linarith [hr.2]
  let u : Fin 2 → ℝ := ![(3 + r) / (6 - 2 * r), (3 + r) / (6 - 2 * r)]
  have hu0 : 0 ≤ u 0 := div_nonneg (by linarith [hr.1]) hden.le
  have heq : (1 - generalSearchMatrix r 0 1).mulVec u = searcher2ImmediateReward r 0 1 := by
    ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply,
          generalSearchMatrix_def, searcher2ImmediateReward, Fin.reduceEq, ↓reduceIte, u,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hden.ne']; ring
  rw [searcher2Payoff_eq_of_lumped_sol hr hs hh (by norm_num) hu0 hu0 heq]
  dsimp [u]; field_simp [hden.ne', hden3.ne']; ring

private lemma searcher2Payoff_searcher1_one_third {s h : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hh : h ∈ Set.Icc (0 : ℝ) 1) :
    searcher2Payoff (1 / 3) s h =
      1 / 2 + 2 * (3 * oneStepCaptureProb s h - 1) / (9 * (1 + 2 * oneStepCaptureProb s h)) := by
  have hr : (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  set W := oneStepCaptureProb s h
  have hW_nn : 0 ≤ W := by
    dsimp [W]; rw [oneStepCaptureProb_eq]
    have hs0 := hs.1; have hs1 := hs.2; have hh0 := hh.1; have hh1 := hh.2
    nlinarith
  have hden : 0 < 2 + 4 * W := by linarith
  have hden1 : 0 < 1 + 2 * W := by linarith
  let u : Fin 2 → ℝ := ![5 * W / (2 + 4 * W), 5 * W / (2 + 4 * W)]
  have hu0 : 0 ≤ u 0 := div_nonneg (by positivity) hden.le
  have heq : (1 - generalSearchMatrix (1 / 3) s h).mulVec u =
      searcher2ImmediateReward (1 / 3) s h := by
    ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply,
          generalSearchMatrix_def, searcher2ImmediateReward, Fin.reduceEq, ↓reduceIte, u,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hden.ne']; dsimp [W]; rw [oneStepCaptureProb_def]; ring
  rw [searcher2Payoff_eq_of_lumped_sol hr hs hh (by norm_num) hu0 hu0 heq]
  dsimp [u]; field_simp [hden.ne', hden1.ne']; ring

/-- Quintic polynomial `14 - 15 s - 117 s^2 - 33 s^3 - 5 s^4 + 60 s^5` printed in the source text
for the searcher laziness `s*`. -/
noncomputable def paperSearchQuintic (s : ℝ) : ℝ :=
  14 - 15 * s - 117 * s ^ 2 - 33 * s ^ 3 - 5 * s ^ 4 + 60 * s ^ 5

/-- Definitional expansion of `paperSearchQuintic`. -/
theorem paperSearchQuintic_def (s : ℝ) :
    paperSearchQuintic s = 14 - 15 * s - 117 * s ^ 2 - 33 * s ^ 3 - 5 * s ^ 4 + 60 * s ^ 5 := rfl

/-- `paperSearchQuintic` admits a root strictly between `0` and `1` (in fact in `(0, 1 / 3)`). -/
theorem exists_paperSearchQuintic_eq_zero :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, paperSearchQuintic s = 0 := by
  have hcont : Continuous paperSearchQuintic := by rw [funext paperSearchQuintic_def]; fun_prop
  have h0 : paperSearchQuintic 0 = 14 := by rw [paperSearchQuintic_def]; norm_num
  have h13 : paperSearchQuintic (1 / 3) = -136 / 27 := by rw [paperSearchQuintic_def]; norm_num
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 3)
    hcont.continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)
  exact ⟨s, ⟨lt_of_le_of_ne hs_mem.1 (fun h ↦ by linarith [h.symm ▸ hs_eq]),
    (lt_of_le_of_ne hs_mem.2 (fun h ↦ by linarith [h ▸ hs_eq])).trans (by norm_num)⟩, hs_eq⟩

/-- Every root `s ∈ [0, 1]` of `paperSearchQuintic s = 0` satisfies `s < 1 / 3` and
`teamCaptureTime s s (1 / 3) < teamCaptureTime s s 0`, so `(s, 1 / 3)` is not a searcher-symmetric
Nash equilibrium under `searchKernel`. -/
theorem not_isSymmetricCompSearchNash_of_paperSearchQuintic_eq_zero {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hroot : paperSearchQuintic s = 0) :
    s < 1 / 3 ∧ teamCaptureTime s s (1 / 3) < teamCaptureTime s s 0 ∧
      ¬ IsSymmetricCompSearchNash s (1 / 3) := by
  have hs_lt : s < 1 / 3 := by
    by_contra hge
    push Not at hge
    have hid : paperSearchQuintic s =
        (14 - 15 * s - 90 * s ^ 2) - 5 * s ^ 4 - 33 * s ^ 3 * (1 - s ^ 2) -
          27 * s ^ 2 * (1 - s ^ 3) := by rw [paperSearchQuintic_def]; ring
    have hs2_ge : (1 / 9 : ℝ) ≤ s ^ 2 := by nlinarith
    have hs2_le : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    have hs3_le : s ^ 3 ≤ 1 := by nlinarith [hs.1, hs.2]
    have ht1 : 0 ≤ 5 * s ^ 4 := by positivity
    have ht2 : 0 ≤ 33 * s ^ 3 * (1 - s ^ 2) := mul_nonneg (by positivity) (sub_nonneg.mpr hs2_le)
    have ht3 : 0 ≤ 27 * s ^ 2 * (1 - s ^ 3) := mul_nonneg (by positivity) (sub_nonneg.mpr hs3_le)
    linarith
  have hh13 : (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hh0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hlt_time := teamCaptureTime_lt_of_real_lt hh13 hh0 hs (by norm_num) (by norm_num)
    (trueTeamCaptureReal_lt_zero_of_lt_one_third hs hs_lt hh13 (by norm_num))
  exact ⟨hs_lt, hlt_time, fun hnash ↦ (hlt_time.trans_le (hnash.2.2.1 0 hh0)).false⟩

/-- Characterization of searcher-symmetric Nash equilibria in the competitive search game on
`cycleGraph 3`: `(r, h)` is a searcher-symmetric Nash equilibrium if and only if
`(r, h) = (1 / 3, 1 / 3)`. -/
theorem c3_compSearch_symmetric_nash_iff {r h : ℝ} :
    IsSymmetricCompSearchNash r h ↔ r = 1 / 3 ∧ h = 1 / 3 := by
  refine ⟨fun ⟨hr, hh, hmax, hs2⟩ ↦ ?_, fun ⟨hr_eq, hh_eq⟩ ↦ ?_⟩
  · rcases lt_trichotomy r (1 / 3) with hr_lt | rfl | hr_gt
    · exfalso
      have hh0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
      have hh_eq0 : h = 0 := by
        by_contra hh_ne0
        have hh_pos : 0 < h := lt_of_le_of_ne hh.1 (Ne.symm hh_ne0)
        have hlt_enn := teamCaptureTime_lt_of_real_lt hh hh0_mem hr
          (fun ⟨_, h1⟩ ↦ by linarith) (by norm_num)
          (trueTeamCaptureReal_lt_zero_of_lt_one_third hr hr_lt hh hh_pos)
        exact (hlt_enn.trans_le (hmax 0 hh0_mem)).false
      subst hh_eq0
      have hle := hs2 1 (by constructor <;> norm_num)
      rw [searcher2Payoff_symm hr hh0_mem (by norm_num),
        searcher2Payoff_hider_zero_dev_one hr] at hle
      have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
      have hpos : 0 < (1 - r) * (3 - r) / (3 * (11 - 3 * r ^ 2)) :=
        div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      linarith
    · refine ⟨rfl, ?_⟩
      have hbase := searcher2Payoff_symm hr hh (by norm_num)
      rcases lt_trichotomy h (1 / 3) with hh_lt | hh_eq | hh_gt
      · exfalso
        have hs1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
        have hle := hs2 1 hs1_mem
        rw [hbase, searcher2Payoff_searcher1_one_third hs1_mem hh] at hle
        have hW : oneStepCaptureProb 1 h = (1 - h) / 2 := by rw [oneStepCaptureProb_def]; ring
        have hW_gt : 1 / 3 < oneStepCaptureProb 1 h := by rw [hW]; linarith
        have hpos : 0 < 2 * (3 * oneStepCaptureProb 1 h - 1) /
            (9 * (1 + 2 * oneStepCaptureProb 1 h)) := div_pos (by linarith) (by linarith)
        linarith
      · exact hh_eq
      · exfalso
        have hs0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
        have hle := hs2 0 hs0_mem
        rw [hbase, searcher2Payoff_searcher1_one_third hs0_mem hh] at hle
        have hW : oneStepCaptureProb 0 h = (1 + h) / 4 := by rw [oneStepCaptureProb_def]; ring
        have hW_gt : 1 / 3 < oneStepCaptureProb 0 h := by rw [hW]; linarith
        have hpos : 0 < 2 * (3 * oneStepCaptureProb 0 h - 1) /
            (9 * (1 + 2 * oneStepCaptureProb 0 h)) := div_pos (by linarith) (by linarith)
        linarith
    · exfalso
      have hh1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
      have hh_eq1 : h = 1 := by
        by_contra hh_ne1
        have hh_lt1 : h < 1 := lt_of_le_of_ne hh.2 hh_ne1
        by_cases hr_eq1 : r = 1
        · subst hr_eq1
          have hle := hmax 1 hh1_mem
          rw [teamCaptureTime_one_one_one,
            teamCaptureTime_eq_ofReal hh hr (fun ⟨h_eq, _⟩ ↦ hh_ne1 h_eq)] at hle
          exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)
        · have hr_lt1 : r < 1 := lt_of_le_of_ne hr.2 hr_eq1
          have hlt_enn := teamCaptureTime_lt_of_real_lt hh hh1_mem hr
            (fun ⟨h_eq, _⟩ ↦ hh_ne1 h_eq) (fun ⟨_, r_eq⟩ ↦ hr_eq1 r_eq)
            (trueTeamCaptureReal_lt_one_of_gt_one_third hr_gt hr_lt1 hh hh_lt1)
          exact (hlt_enn.trans_le (hmax 1 hh1_mem)).false
      subst hh_eq1
      have hpay_le : searcher2Payoff r r 1 ≤ 1 / 2 := by
        by_cases hr_eq1 : r = 1
        · subst hr_eq1; rw [searcher2Payoff_one_one_one]; norm_num
        · rw [searcher2Payoff_symm hr hh1_mem (fun ⟨hr1, _⟩ ↦ hr_eq1 hr1)]
      have hdev := (hs2 0 (by constructor <;> norm_num)).trans hpay_le
      rw [searcher2Payoff_hider_one_dev_zero hr] at hdev
      have hpos : 0 < 4 * r / (9 * (3 - r)) := div_pos (by linarith) (by linarith [hr.2])
      linarith
  · subst hr_eq; subst hh_eq
    have h13 : (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
    refine ⟨h13, h13, fun h' hh' ↦ ?_, fun s hs ↦ ?_⟩
    · rw [teamCaptureTime_searcher_one_third hh', teamCaptureTime_searcher_one_third h13]
    · rw [searcher2Payoff_hider_one_third h13 hs, searcher2Payoff_hider_one_third h13 h13]

end Papers.arxiv_2111_05958
