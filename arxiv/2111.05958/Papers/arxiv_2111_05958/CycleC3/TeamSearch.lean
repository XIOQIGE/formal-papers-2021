module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Steve Alpern and Li Zeng, "Social Distancing, Gathering, Search Games: Mobile Agents on Simple
Networks", arXiv:2111.05958 (v1), https://arxiv.org/abs/2111.05958. Original paper copyright
(c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2111_05958.Model.Absorbing
public import Papers.arxiv_2111_05958.Model.Basic

import TauCeti.Probability.MarkovChain.FiniteEntrance

/-!
# Cooperative Team Search Game on the Triangle Graph

Formalizes Section 4.3 ("Two searcher team and one hider on `C_3`") of Steve Alpern and Li Zeng,
*Social Distancing, Gathering, Search Games: Mobile Agents on Simple Networks*
(`arXiv:2111.05958v1`).

Three mobile agents `x : Fin 3 → Fin 3` walk independently on `cycleGraph 3`: Searcher 1 (`x 0`,
laziness `r`), Searcher 2 (`x 1`, laziness `s`), and the Hider (`x 2`, laziness `h`), governed by
`searchKernel r s h = multiAgentKernel (cycleGraph 3) ![r, s, h]` until first entering
`hiderCapturedSet = {x | x 2 = x 0 ∨ x 2 = x 1}`.

## Main declarations

- `Papers.arxiv_2111_05958.searchKernel`,
  `Papers.arxiv_2111_05958.hiderCapturedSet`,
  `Papers.arxiv_2111_05958.compSearchState`,
  `Papers.arxiv_2111_05958.card_compSearchState_zero`,
  `Papers.arxiv_2111_05958.card_compSearchState_one`,
  `Papers.arxiv_2111_05958.card_compSearchState_two`,
  `Papers.arxiv_2111_05958.card_compSearchState_three`,
  `Papers.arxiv_2111_05958.card_compSearchState_four`,
  `Papers.arxiv_2111_05958.card_compSearchState_singleCapture`,
  `Papers.arxiv_2111_05958.teamCaptureTime`: three-agent Markov kernel on `cycleGraph 3`,
  five-state partition, counts (`6, 6, 6, 6, 3` and `12` of `27`), and expected capture time.
- `Papers.arxiv_2111_05958.generalSearchMatrix`,
  `Papers.arxiv_2111_05958.generalSearchMatrix_symm_eq`,
  `Papers.arxiv_2111_05958.searchKernel_lumpable_generalSearchMatrix`,
  `Papers.arxiv_2111_05958.paperSearchMatrix`,
  `Papers.arxiv_2111_05958.searchKernel_lumped_zero_one_ne_paperSearchMatrix`,
  `Papers.arxiv_2111_05958.searchKernel_lumped_one_zero_ne_paperSearchMatrix`,
  `Papers.arxiv_2111_05958.searchKernel_lumped_one_one_ne_paperSearchMatrix`: exact `2 × 2`
  lumped matrix, strong lumpability, and `(h, s) = (1 / 3, 1 / 5)` comparison with `B`.
- `Papers.arxiv_2111_05958.teamCaptureNum`,
  `Papers.arxiv_2111_05958.teamCaptureDen`,
  `Papers.arxiv_2111_05958.trueTeamCaptureReal`,
  `Papers.arxiv_2111_05958.teamCaptureDen_pos`,
  `Papers.arxiv_2111_05958.teamCaptureTime_eq_ofReal`,
  `Papers.arxiv_2111_05958.teamCaptureTime_one_one_one`,
  `Papers.arxiv_2111_05958.IsTeamSearchSaddlePoint`,
  `Papers.arxiv_2111_05958.teamCaptureNum_sub_four_fifths_teamCaptureDen`,
  `Papers.arxiv_2111_05958.teamCaptureTime_searcher_one_third`,
  `Papers.arxiv_2111_05958.four_fifths_le_teamCaptureTime_hider_one_third`,
  `Papers.arxiv_2111_05958.teamCaptureTime_hider_one_third_eq_iff`,
  `Papers.arxiv_2111_05958.isTeamSearchSaddlePoint_iff`: rational capture time, value
  `4 / 5`, and unique zero-sum saddle point `(h, s) = (1 / 3, 1 / 3)`.

## Source correspondence

- Section 4.3, Figure 2 (`name.tex` lines 720–748): `searchKernel`, `hiderCapturedSet`,
  `compSearchState`, `card_compSearchState_*`, `teamCaptureTime`.
- Section 4.3, matrix `B`, `T(h, s)`, and saddle point (`name.tex` lines 749–869):
  `generalSearchMatrix`, `generalSearchMatrix_symm_eq`, `searchKernel_lumpable_generalSearchMatrix`,
  `paperSearchMatrix`, `trueTeamCaptureReal`, `teamCaptureTime_eq_ofReal`,
  `teamCaptureTime_one_one_one`, `IsTeamSearchSaddlePoint`, `isTeamSearchSaddlePoint_iff`.

## Formalization Notes

- **Section 4.3 (`name.tex` lines 754–863)**: In the printed `2 × 2` matrix `B` on States 1 and 2,
  three entries differ from the lumped transition probabilities of `searchKernel s s h`: `B_{1,2}`
  writes `(1 / 4) h' s s'` in place of `(1 / 2) h' s s'`, `B_{2,1}` includes an extra
  `+(1 / 4) h s'^2`, and `B_{2,2}` writes `(1 / 2) h' s'^2` in place of `(3 / 8) h' s'^2`
  (witnessed at `(h, s) = (1 / 3, 1 / 5)` by `searchKernel_lumped_zero_one_ne_paperSearchMatrix`,
  `searchKernel_lumped_one_zero_ne_paperSearchMatrix`, and
  `searchKernel_lumped_one_one_ne_paperSearchMatrix`). Under `generalSearchMatrix s s h`,
  `teamCaptureTime s s h` has game value `4 / 5` and unique saddle point `(h*, s*) = (1 / 3, 1 / 3)`
  (`isTeamSearchSaddlePoint_iff`), rather than `(h*, s*) ≈ (0.5097, 0.2797)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2111_05958

/-! ### 1. Three-agent search chain, five symmetry states, and uniform counts on `C_3` -/

/-- Three-agent Markov kernel on `cycleGraph 3` where agent `0` (Searcher 1) has laziness `r`,
agent `1` (Searcher 2) has laziness `s`, and agent `2` (Hider) has laziness `h`. -/
noncomputable def searchKernel (r s h : ℝ) : Kernel (Fin 3 → Fin 3) (Fin 3 → Fin 3) :=
  multiAgentKernel (cycleGraph 3) ![r, s, h]

/-- Definitional expansion of `searchKernel`. -/
theorem searchKernel_def (r s h : ℝ) :
    searchKernel r s h = multiAgentKernel (cycleGraph 3) ![r, s, h] := rfl

/-- `searchKernel r s h` is a Markov kernel whenever `r, s, h ∈ [0, 1]`. -/
theorem isMarkovKernel_searchKernel {r s h : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hh : h ∈ Set.Icc (0 : ℝ) 1) :
    IsMarkovKernel (searchKernel r s h) := by
  rw [searchKernel_def]
  refine isMarkovKernel_multiAgentKernel (cycleGraph 3) fun i ↦ ?_
  fin_cases i <;> assumption

/-- Absorbing capture set on `cycleGraph 3` where at least one searcher (`x 0` or `x 1`) occupies
the same vertex as the hider (`x 2`). -/
def hiderCapturedSet : Set (Fin 3 → Fin 3) :=
  {x | x 2 = x 0 ∨ x 2 = x 1}

@[simp, grind =]
theorem mem_hiderCapturedSet (x : Fin 3 → Fin 3) :
    x ∈ hiderCapturedSet ↔ x 2 = x 0 ∨ x 2 = x 1 := Iff.rfl

/-- Five-state symmetry classification of configurations `x : Fin 3 → Fin 3` (`x 0` = Searcher 1,
`x 1` = Searcher 2, `x 2` = Hider):
- `0`: hider uncaught and searchers apart (`x 2 ≠ x 0 ∧ x 2 ≠ x 1 ∧ x 0 ≠ x 1`);
- `1`: hider uncaught and searchers together (`x 2 ≠ x 0 ∧ x 2 ≠ x 1 ∧ x 0 = x 1`);
- `2`: Searcher 2 captures the hider alone (`x 2 = x 1 ∧ x 2 ≠ x 0`);
- `3`: Searcher 1 captures the hider alone (`x 2 = x 0 ∧ x 2 ≠ x 1`);
- `4`: both searchers capture the hider simultaneously (`x 2 = x 0 ∧ x 2 = x 1`). -/
def compSearchState (x : Fin 3 → Fin 3) : Fin 5 :=
  if x 2 = x 0 then (if x 2 = x 1 then 4 else 3)
  else if x 2 = x 1 then 2
  else if x 0 = x 1 then 1 else 0

/-- Definitional expansion of `compSearchState`. -/
theorem compSearchState_def (x : Fin 3 → Fin 3) :
    compSearchState x =
      if x 2 = x 0 then (if x 2 = x 1 then 4 else 3)
      else if x 2 = x 1 then 2
      else if x 0 = x 1 then 1 else 0 := rfl

theorem compSearchState_eq_zero_iff (x : Fin 3 → Fin 3) :
    compSearchState x = 0 ↔ x 2 ≠ x 0 ∧ x 2 ≠ x 1 ∧ x 0 ≠ x 1 := by
  rw [compSearchState_def]; split_ifs <;> simp_all

theorem compSearchState_eq_one_iff (x : Fin 3 → Fin 3) :
    compSearchState x = 1 ↔ x 2 ≠ x 0 ∧ x 2 ≠ x 1 ∧ x 0 = x 1 := by
  rw [compSearchState_def]; split_ifs <;> simp_all

theorem compSearchState_eq_two_iff (x : Fin 3 → Fin 3) :
    compSearchState x = 2 ↔ x 2 = x 1 ∧ x 2 ≠ x 0 := by
  rw [compSearchState_def]; split_ifs <;> simp_all

theorem compSearchState_eq_three_iff (x : Fin 3 → Fin 3) :
    compSearchState x = 3 ↔ x 2 = x 0 ∧ x 2 ≠ x 1 := by
  rw [compSearchState_def]; split_ifs <;> simp_all

theorem compSearchState_eq_four_iff (x : Fin 3 → Fin 3) :
    compSearchState x = 4 ↔ x 2 = x 0 ∧ x 2 = x 1 := by
  rw [compSearchState_def]; split_ifs <;> simp_all

/-- `hiderCapturedSet` is the preimage under `compSearchState` of `{2, 3, 4}`. -/
theorem hiderCapturedSet_eq_preimage :
    hiderCapturedSet = compSearchState ⁻¹' ({2, 3, 4} : Set (Fin 5)) := by
  ext x; rw [mem_hiderCapturedSet, Set.mem_preimage, compSearchState_def]; split_ifs <;> simp_all

/-- Exactly `6` of the `27` configurations on `C_3` have `compSearchState x = 0` (`2 / 9`). -/
theorem card_compSearchState_zero :
    (Finset.univ.filter fun x : Fin 3 → Fin 3 ↦ compSearchState x = 0).card = 6 := by decide

/-- Exactly `6` of the `27` configurations on `C_3` have `compSearchState x = 1` (`2 / 9`). -/
theorem card_compSearchState_one :
    (Finset.univ.filter fun x : Fin 3 → Fin 3 ↦ compSearchState x = 1).card = 6 := by decide

/-- Exactly `6` of the `27` configurations on `C_3` have `compSearchState x = 2` (`2 / 9`). -/
theorem card_compSearchState_two :
    (Finset.univ.filter fun x : Fin 3 → Fin 3 ↦ compSearchState x = 2).card = 6 := by decide

/-- Exactly `6` of the `27` configurations on `C_3` have `compSearchState x = 3` (`2 / 9`). -/
theorem card_compSearchState_three :
    (Finset.univ.filter fun x : Fin 3 → Fin 3 ↦ compSearchState x = 3).card = 6 := by decide

/-- Exactly `3` of the `27` configurations on `C_3` have `compSearchState x = 4` (`1 / 9`). -/
theorem card_compSearchState_four :
    (Finset.univ.filter fun x : Fin 3 → Fin 3 ↦ compSearchState x = 4).card = 3 := by decide

/-- Exactly `12` of the `27` configurations on `C_3` have single-searcher capture (`4 / 9`). -/
theorem card_compSearchState_singleCapture :
    (Finset.univ.filter fun x : Fin 3 → Fin 3 ↦
      compSearchState x = 2 ∨ compSearchState x = 3).card = 12 := by decide

/-- Expected capture time from a uniform random initial placement of the three agents on
`cycleGraph 3` when `r, s, h ∈ [0, 1]` (defaulting to `0` outside `[0, 1]^3`). -/
noncomputable def teamCaptureTime (r s h : ℝ) : ℝ≥0∞ := by
  classical
  exact if hp : r ∈ Set.Icc (0 : ℝ) 1 ∧ s ∈ Set.Icc (0 : ℝ) 1 ∧ h ∈ Set.Icc (0 : ℝ) 1 then
    let _ := isMarkovKernel_searchKernel hp.1 hp.2.1 hp.2.2
    (∑ x : Fin 3 → Fin 3, (searchKernel r s h).meanSetHittingTime hiderCapturedSet x) / 27
  else 0

/-- Definitional expansion of `teamCaptureTime` on `[0, 1]^3`. -/
theorem teamCaptureTime_def {r s h : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hh : h ∈ Set.Icc (0 : ℝ) 1)
    [IsMarkovKernel (searchKernel r s h)] :
    teamCaptureTime r s h =
      (∑ x : Fin 3 → Fin 3, (searchKernel r s h).meanSetHittingTime hiderCapturedSet x) / 27 := by
  classical
  unfold teamCaptureTime
  have hp : r ∈ Set.Icc (0 : ℝ) 1 ∧ s ∈ Set.Icc (0 : ℝ) 1 ∧ h ∈ Set.Icc (0 : ℝ) 1 := ⟨hr, hs, hh⟩
  simp [hp]

/-! ### 2. Exact `2 × 2` lumped matrix, erratum witness, and master absorption reductions -/

private lemma c3_degree (u : Fin 3) : (cycleGraph 3).degree u = 2 := by fin_cases u <;> decide

private lemma c3_adj_iff (u v : Fin 3) : (cycleGraph 3).Adj u v ↔ u ≠ v := by
  fin_cases u <;> fin_cases v <;> decide

private lemma lrwStepProb_c3 (p : ℝ) (u v : Fin 3) :
    lrwStepProb (cycleGraph 3) p u v = if v = u then p else (1 - p) / 2 := by
  have hdeg : (cycleGraph 3).degree u = 2 := c3_degree u
  rw [lrwStepProb_of_degree_pos (by omega), hdeg]
  by_cases hvu : v = u
  · simp [hvu]
  · simp [hvu, (c3_adj_iff u v).mpr (Ne.symm hvu)]

/-- Real singleton transition probability of `searchKernel r s h` on `cycleGraph 3`. -/
theorem searchKernel_toReal_singleton {r s h : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hh : h ∈ Set.Icc (0 : ℝ) 1) (x y : Fin 3 → Fin 3) :
    (searchKernel r s h x {y}).toReal = (if y 0 = x 0 then r else (1 - r) / 2) *
      (if y 1 = x 1 then s else (1 - s) / 2) * (if y 2 = x 2 then h else (1 - h) / 2) := by
  have hp : ∀ i : Fin 3, (![r, s, h] : Fin 3 → ℝ) i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> assumption
  rw [searchKernel_def, multiAgentKernel_toReal_singleton (cycleGraph 3) hp, multiAgentProb_def,
    Fin.prod_univ_three]
  change lrwStepProb (cycleGraph 3) r (x 0) (y 0) * lrwStepProb (cycleGraph 3) s (x 1) (y 1) *
    lrwStepProb (cycleGraph 3) h (x 2) (y 2) = _
  rw [lrwStepProb_c3, lrwStepProb_c3, lrwStepProb_c3]

private lemma searchKernel_toReal_vec3 {r s h : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hh : h ∈ Set.Icc (0 : ℝ) 1) (x0 x1 x2 a b c : Fin 3) :
    (searchKernel r s h ![x0, x1, x2] {![a, b, c]}).toReal =
      (if a = x0 then r else (1 - r) / 2) * (if b = x1 then s else (1 - s) / 2) *
        (if c = x2 then h else (1 - h) / 2) :=
  searchKernel_toReal_singleton hr hs hh ![x0, x1, x2] ![a, b, c]

private def fin3VecEquiv : (Fin 3 × Fin 3 × Fin 3) ≃ (Fin 3 → Fin 3) where
  toFun t := ![t.1, t.2.1, t.2.2]
  invFun y := (y 0, y 1, y 2)
  left_inv _ := rfl
  right_inv y := by ext i; fin_cases i <;> rfl

/-- Triple-sum expansion over `Fin 3 → Fin 3`. -/
theorem sum_fin3_vec {M : Type*} [AddCommMonoid M] (g : (Fin 3 → Fin 3) → M) :
    ∑ y : Fin 3 → Fin 3, g y = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, g ![a, b, c] := by
  rw [← Fintype.sum_equiv fin3VecEquiv _ g (fun _ ↦ rfl)]
  simp_rw [Fintype.sum_prod_type]
  rfl

private lemma compSearchState_vec3 (a b c : Fin 3) :
    compSearchState ![a, b, c] = if c = a then (if c = b then 4 else 3)
      else if c = b then 2 else if a = b then 1 else 0 := rfl

private lemma sum_searchKernel_perm {r s h : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → Fin 3) (f : Fin 5 → ℝ) :
    ∑ y : Fin 3 → Fin 3, (searchKernel r s h (σ ∘ x) {y}).toReal * f (compSearchState y) =
      ∑ y : Fin 3 → Fin 3, (searchKernel r s h x {y}).toReal * f (compSearchState y) := by
  let e : (Fin 3 → Fin 3) ≃ (Fin 3 → Fin 3) := Equiv.piCongrRight fun _ ↦ σ
  rw [← Fintype.sum_equiv e _ (fun y ↦ (searchKernel r s h (σ ∘ x) {y}).toReal *
    f (compSearchState y)) (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have he : e y = σ ∘ y := rfl
  have hc : compSearchState (e y) = compSearchState y := by
    rw [he]; simp only [compSearchState_def, Function.comp_apply, σ.injective.eq_iff]
  rw [hc, he, searchKernel_toReal_singleton hr hs hh, searchKernel_toReal_singleton hr hs hh]
  simp only [Function.comp_apply, σ.injective.eq_iff]

private lemma exists_perm_of_state {x : Fin 3 → Fin 3} {i : Fin 2}
    (hx : compSearchState x = i.castAdd 3) :
    ∃ σ : Equiv.Perm (Fin 3), x = σ ∘ (if i = 0 then ![0, 2, 1] else ![0, 0, 1]) := by
  have hvec : x = ![x 0, x 1, x 2] := by ext k; fin_cases k <;> rfl
  rw [hvec] at hx ⊢
  generalize x 0 = a, x 1 = b, x 2 = c at hx ⊢
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    fin_cases a <;> fin_cases b <;> fin_cases c
  all_goals first
    | (exfalso; revert hx; decide)
    | (refine ⟨1, ?_⟩; ext k; fin_cases k <;> decide)
    | (refine ⟨Equiv.swap 1 2, ?_⟩; ext k; fin_cases k <;> decide)
    | (refine ⟨Equiv.swap 0 1, ?_⟩; ext k; fin_cases k <;> decide)
    | (refine ⟨Equiv.swap 0 2, ?_⟩; ext k; fin_cases k <;> decide)
    | (refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2, ?_⟩; ext k; fin_cases k <;> decide)
    | (refine ⟨Equiv.swap 1 2 * Equiv.swap 0 1, ?_⟩; ext k; fin_cases k <;> decide)

/-- Exact `2 × 2` lumped transition matrix on the two non-absorbing states `0` (apart uncaught) and
`1` (together uncaught) of `searchKernel r s h` on `cycleGraph 3`. -/
noncomputable def generalSearchMatrix (r s h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => (2 - 2 * r * s - 2 * r * h - 2 * s * h + 12 * r * s * h) / 8
    | 0, 1 => (2 - 2 * h - 2 * r * s + 4 * r * h + 4 * s * h - 6 * r * s * h) / 8
    | 1, 0 => (2 - 2 * h - 2 * r * s + 4 * r * h + 4 * s * h - 6 * r * s * h) / 8
    | 1, 1 => (3 - h - 3 * r - 3 * s + 7 * r * s + r * h + s * h + 3 * r * s * h) / 8

/-- Definitional expansion of `generalSearchMatrix`. -/
theorem generalSearchMatrix_def (r s h : ℝ) (i j : Fin 2) :
    generalSearchMatrix r s h i j =
      match i, j with
      | 0, 0 => (2 - 2 * r * s - 2 * r * h - 2 * s * h + 12 * r * s * h) / 8
      | 0, 1 => (2 - 2 * h - 2 * r * s + 4 * r * h + 4 * s * h - 6 * r * s * h) / 8
      | 1, 0 => (2 - 2 * h - 2 * r * s + 4 * r * h + 4 * s * h - 6 * r * s * h) / 8
      | 1, 1 => (3 - h - 3 * r - 3 * s + 7 * r * s + r * h + s * h + 3 * r * s * h) / 8 := rfl

/-- Decomposition of `generalSearchMatrix s s h` in terms of `h' = 1 - h` and `s' = 1 - s`. -/
theorem generalSearchMatrix_symm_eq (s h : ℝ) :
    generalSearchMatrix s s h =
      Matrix.of fun i j : Fin 2 ↦
        let h' := 1 - h
        let s' := 1 - s
        match i, j with
        | 0, 0 =>
          (1 / 4) * h' * s' ^ 2 + (1 / 4) * h * s' ^ 2 + (1 / 2) * h' * s * s' + h * s ^ 2
        | 0, 1 => (1 / 4) * h' * s' ^ 2 + (1 / 2) * h' * s * s' + h * s * s'
        | 1, 0 => (1 / 4) * h' * s' ^ 2 + (1 / 2) * h' * s * s' + h * s * s'
        | 1, 1 =>
          (3 / 8) * h' * s' ^ 2 + (1 / 4) * h * s' ^ 2 + (1 / 2) * h' * s ^ 2 + h * s ^ 2 := by
  ext i j
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
    simp [generalSearchMatrix_def] <;> ring

/-- Symmetry evaluation of any `compSearchState`-invariant sum from a non-absorbing state. -/
theorem sum_searchKernel_of_compSearchState {r s h : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hh : h ∈ Set.Icc (0 : ℝ) 1)
    {x : Fin 3 → Fin 3} {i : Fin 2} (hx : compSearchState x = i.castAdd 3) (f : Fin 5 → ℝ) :
    ∑ y : Fin 3 → Fin 3, (searchKernel r s h x {y}).toReal * f (compSearchState y) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        (searchKernel r s h (if i = 0 then ![0, 2, 1] else ![0, 0, 1]) {![a, b, c]}).toReal *
          f (compSearchState ![a, b, c]) := by
  obtain ⟨σ, rfl⟩ := exists_perm_of_state hx
  rw [sum_searchKernel_perm hr hs hh σ _ f, sum_fin3_vec]

/-- Strong lumpability of `searchKernel r s h` onto `generalSearchMatrix r s h` for all
`r, s, h ∈ [0, 1]`. -/
theorem searchKernel_lumpable_generalSearchMatrix {r s h : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hh : h ∈ Set.Icc (0 : ℝ) 1)
    {x : Fin 3 → Fin 3} {i : Fin 2} (hx : compSearchState x = i.castAdd 3) (j : Fin 2) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin 3 → Fin 3 ↦ compSearchState y = j.castAdd 3),
      (searchKernel r s h x {y}).toReal = generalSearchMatrix r s h i j := by
  let f : Fin 5 → ℝ := fun q ↦ if q = j.castAdd 3 then 1 else 0
  have hfilter :
      ∑ y ∈ Finset.univ.filter (fun y : Fin 3 → Fin 3 ↦ compSearchState y = j.castAdd 3),
        (searchKernel r s h x {y}).toReal =
      ∑ y : Fin 3 → Fin 3, (searchKernel r s h x {y}).toReal * f (compSearchState y) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun y _ ↦ ?_; dsimp [f]; split_ifs <;> ring
  rw [hfilter, sum_searchKernel_of_compSearchState hr hs hh hx f]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
    · simp only [Fin.sum_univ_three, ↓reduceIte, searchKernel_toReal_vec3 hr hs hh,
        compSearchState_vec3, f, generalSearchMatrix_def,
        show (0 : Fin 2).castAdd 3 = (0 : Fin 5) from rfl,
        show (1 : Fin 2).castAdd 3 = (1 : Fin 5) from rfl, Fin.reduceEq]
      ring

/-- The `2 × 2` matrix `B(h, s)` as printed in the source text. -/
noncomputable def paperSearchMatrix (h s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => (1 - s ^ 2 - 2 * h * s + 6 * h * s ^ 2) / 4
    | 0, 1 => (1 - h - s + 5 * h * s - 4 * h * s ^ 2) / 4
    | 1, 0 => (1 + 2 * h * s - s ^ 2 - 2 * h * s ^ 2) / 4
    | 1, 1 => (2 - h - 4 * s + 2 * h * s + 4 * s ^ 2 + h * s ^ 2) / 4

/-- Definitional expansion of `paperSearchMatrix`. -/
theorem paperSearchMatrix_def (h s : ℝ) (i j : Fin 2) :
    paperSearchMatrix h s i j =
      match i, j with
      | 0, 0 => (1 - s ^ 2 - 2 * h * s + 6 * h * s ^ 2) / 4
      | 0, 1 => (1 - h - s + 5 * h * s - 4 * h * s ^ 2) / 4
      | 1, 0 => (1 + 2 * h * s - s ^ 2 - 2 * h * s ^ 2) / 4
      | 1, 1 => (2 - h - 4 * s + 2 * h * s + 4 * s ^ 2 + h * s ^ 2) / 4 := rfl

private lemma searchKernel_witness_lumped {x : Fin 3 → Fin 3} {i j : Fin 2}
    (hx : compSearchState x = i.castAdd 3) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin 3 → Fin 3 ↦ compSearchState y = j.castAdd 3),
      (searchKernel (1 / 5) (1 / 5) (1 / 3) x {y}).toReal =
        generalSearchMatrix (1 / 5) (1 / 5) (1 / 3) i j :=
  searchKernel_lumpable_generalSearchMatrix (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by constructor <;> norm_num) hx j

/-- At `(h, s) = (1 / 3, 1 / 5)`, the transition probability from `![0, 2, 1]` to state `1` under
`searchKernel (1 / 5) (1 / 5) (1 / 3)` is `16 / 75 ≠ paperSearchMatrix (1 / 3) (1 / 5) 0 1`
(`= 14 / 75`). -/
theorem searchKernel_lumped_zero_one_ne_paperSearchMatrix :
    (∑ y ∈ Finset.univ.filter (fun y : Fin 3 → Fin 3 ↦ compSearchState y = 1),
        (searchKernel (1 / 5) (1 / 5) (1 / 3) ![0, 2, 1] {y}).toReal = 16 / 75) ∧
      paperSearchMatrix (1 / 3) (1 / 5) 0 1 = 14 / 75 ∧
      (∑ y ∈ Finset.univ.filter (fun y : Fin 3 → Fin 3 ↦ compSearchState y = 1),
        (searchKernel (1 / 5) (1 / 5) (1 / 3) ![0, 2, 1] {y}).toReal ≠
          paperSearchMatrix (1 / 3) (1 / 5) 0 1) := by
  have hl : (∑ y ∈ Finset.univ.filter (fun y ↦ compSearchState y = 1), _) = _ :=
    searchKernel_witness_lumped (x := ![0, 2, 1]) (i := 0) (j := 1) (by decide)
  rw [hl, generalSearchMatrix_def, paperSearchMatrix_def]; norm_num

/-- At `(h, s) = (1 / 3, 1 / 5)`, the transition probability from `![0, 0, 1]` to state `0` under
`searchKernel (1 / 5) (1 / 5) (1 / 3)` is `16 / 75 ≠ paperSearchMatrix (1 / 3) (1 / 5) 1 0`
(`= 20 / 75`). -/
theorem searchKernel_lumped_one_zero_ne_paperSearchMatrix :
    (∑ y ∈ Finset.univ.filter (fun y : Fin 3 → Fin 3 ↦ compSearchState y = 0),
        (searchKernel (1 / 5) (1 / 5) (1 / 3) ![0, 0, 1] {y}).toReal = 16 / 75) ∧
      paperSearchMatrix (1 / 3) (1 / 5) 1 0 = 20 / 75 ∧
      (∑ y ∈ Finset.univ.filter (fun y : Fin 3 → Fin 3 ↦ compSearchState y = 0),
        (searchKernel (1 / 5) (1 / 5) (1 / 3) ![0, 0, 1] {y}).toReal ≠
          paperSearchMatrix (1 / 3) (1 / 5) 1 0) := by
  have hl : (∑ y ∈ Finset.univ.filter (fun y ↦ compSearchState y = 0), _) = _ :=
    searchKernel_witness_lumped (x := ![0, 0, 1]) (i := 1) (j := 0) (by decide)
  rw [hl, generalSearchMatrix_def, paperSearchMatrix_def]; norm_num

/-- At `(h, s) = (1 / 3, 1 / 5)`, the transition probability from `![0, 0, 1]` to state `1` under
`searchKernel (1 / 5) (1 / 5) (1 / 3)` is `18 / 75 ≠ paperSearchMatrix (1 / 3) (1 / 5) 1 1`
(`= 22 / 75`). -/
theorem searchKernel_lumped_one_one_ne_paperSearchMatrix :
    (∑ y ∈ Finset.univ.filter (fun y : Fin 3 → Fin 3 ↦ compSearchState y = 1),
        (searchKernel (1 / 5) (1 / 5) (1 / 3) ![0, 0, 1] {y}).toReal = 18 / 75) ∧
      paperSearchMatrix (1 / 3) (1 / 5) 1 1 = 22 / 75 ∧
      (∑ y ∈ Finset.univ.filter (fun y : Fin 3 → Fin 3 ↦ compSearchState y = 1),
        (searchKernel (1 / 5) (1 / 5) (1 / 3) ![0, 0, 1] {y}).toReal ≠
          paperSearchMatrix (1 / 3) (1 / 5) 1 1) := by
  have hl : (∑ y ∈ Finset.univ.filter (fun y ↦ compSearchState y = 1), _) = _ :=
    searchKernel_witness_lumped (x := ![0, 0, 1]) (i := 1) (j := 1) (by decide)
  rw [hl, generalSearchMatrix_def, paperSearchMatrix_def]; norm_num

private lemma generalSearchMatrix_nonneg {r s h : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hh : h ∈ Set.Icc (0 : ℝ) 1) (i j : Fin 2) :
    0 ≤ generalSearchMatrix r s h i j := by
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · rw [← searchKernel_lumpable_generalSearchMatrix hr hs hh
      (show compSearchState ![0, 2, 1] = (0 : Fin 2).castAdd 3 by decide) j]
    exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  · rw [← searchKernel_lumpable_generalSearchMatrix hr hs hh
      (show compSearchState ![0, 0, 1] = (1 : Fin 2).castAdd 3 by decide) j]
    exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

private lemma mul_prod_lt_one_of_not_all_one {r s h : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (hnot : ¬ (r = 1 ∧ s = 1 ∧ h = 1)) : r * s * h < 1 := by
  by_cases hr_eq : r = 1
  · subst hr_eq
    by_cases hs_eq : s = 1
    · subst hs_eq
      exact lt_of_le_of_ne (by linarith [hh.2]) fun hh_eq ↦ hnot ⟨rfl, rfl, by linarith⟩
    · have hs_lt : s < 1 := lt_of_le_of_ne hs.2 hs_eq
      have hsh : s * h ≤ s := mul_le_of_le_one_right hs.1 hh.2
      linarith
  · have hr_lt : r < 1 := lt_of_le_of_ne hr.2 hr_eq
    have hrs : r * s ≤ r := mul_le_of_le_one_right hr.1 hs.2
    have hrsh : r * s * h ≤ r * s := mul_le_of_le_one_right (mul_nonneg hr.1 hs.1) hh.2
    linarith

private lemma row_sum_generalSearchMatrix_lt_one {r s h : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (hnot : ¬ (r = 1 ∧ s = 1 ∧ h = 1)) (i : Fin 2) :
    generalSearchMatrix r s h i 0 + generalSearchMatrix r s h i 1 < 1 := by
  have hprod : 0 < 1 - r * s * h := sub_pos.mpr (mul_prod_lt_one_of_not_all_one hr hs hh hnot)
  have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr.2
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have h1h : 0 ≤ 1 - h := sub_nonneg.mpr hh.2
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · have hid : 1 - (generalSearchMatrix r s h 0 0 + generalSearchMatrix r s h 0 1) =
        (1 / 2) * (1 - r * s * h) + (1 / 4) * ((1 - r) * (1 - s) * h) +
          (1 / 2) * (r * s * (1 - h)) := by simp only [generalSearchMatrix_def]; ring
    have ht1 : 0 ≤ (1 - r) * (1 - s) * h := mul_nonneg (mul_nonneg h1r h1s) hh.1
    have ht2 : 0 ≤ r * s * (1 - h) := mul_nonneg (mul_nonneg hr.1 hs.1) h1h
    linarith
  · have hid : 1 - (generalSearchMatrix r s h 1 0 + generalSearchMatrix r s h 1 1) =
        (3 / 8) * (1 - r * s * h) + (3 / 8) * ((1 - r) * (1 - s) * h) +
          (3 / 8) * ((1 - r) * s * (1 - h)) + (1 / 8) * ((1 - r) * s * h) +
          (3 / 8) * (r * (1 - s) * (1 - h)) + (1 / 8) * (r * (1 - s) * h) +
          (1 / 8) * (r * s * (1 - h)) := by simp only [generalSearchMatrix_def]; ring
    have ht1 : 0 ≤ (1 - r) * (1 - s) * h := mul_nonneg (mul_nonneg h1r h1s) hh.1
    have ht2 : 0 ≤ (1 - r) * s * (1 - h) := mul_nonneg (mul_nonneg h1r hs.1) h1h
    have ht3 : 0 ≤ (1 - r) * s * h := mul_nonneg (mul_nonneg h1r hs.1) hh.1
    have ht4 : 0 ≤ r * (1 - s) * (1 - h) := mul_nonneg (mul_nonneg hr.1 h1s) h1h
    have ht5 : 0 ≤ r * (1 - s) * h := mul_nonneg (mul_nonneg hr.1 h1s) hh.1
    have ht6 : 0 ≤ r * s * (1 - h) := mul_nonneg (mul_nonneg hr.1 hs.1) h1h
    linarith

private lemma det_one_sub_generalSearchMatrix_pos {r s h : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (hnot : ¬ (r = 1 ∧ s = 1 ∧ h = 1)) :
    0 < (1 - generalSearchMatrix r s h 0 0) * (1 - generalSearchMatrix r s h 1 1) -
      generalSearchMatrix r s h 0 1 * generalSearchMatrix r s h 1 0 := by
  have hr0 := row_sum_generalSearchMatrix_lt_one hr hs hh hnot 0
  have hr1 := row_sum_generalSearchMatrix_lt_one hr hs hh hnot 1
  have hb01 := generalSearchMatrix_nonneg hr hs hh 0 1
  have hb10 := generalSearchMatrix_nonneg hr hs hh 1 0
  have hlt0 : generalSearchMatrix r s h 0 1 < 1 - generalSearchMatrix r s h 0 0 := by linarith
  have hlt1 : generalSearchMatrix r s h 1 0 < 1 - generalSearchMatrix r s h 1 1 := by linarith
  nlinarith

/-- Absorbing state subset `{2, 3, 4} ⊆ Fin 5` for the `C_3` search game. -/
def capturedStateSet : Set (Fin 5) := {2, 3, 4}

/-- Membership characterization for `capturedStateSet`. -/
@[simp, grind =]
theorem mem_capturedStateSet (q : Fin 5) :
    q ∈ capturedStateSet ↔ q = 2 ∨ q = 3 ∨ q = 4 := Iff.rfl

instance : DecidablePred (· ∈ capturedStateSet) :=
  fun q ↦ decidable_of_iff (q = 2 ∨ q = 3 ∨ q = 4) (mem_capturedStateSet q).symm

/-- Equivalence between non-absorbing reduced search states `{q : Fin 5 // q ∉ capturedStateSet}`
and `Fin 2`. -/
def nonAbsorbingEquiv : {q : Fin 5 // q ∉ capturedStateSet} ≃ Fin 2 where
  toFun q := ⟨q.1.val, by
    rcases q with ⟨⟨v, hv⟩, hq⟩
    dsimp only at hq ⊢
    simp only [mem_capturedStateSet, Fin.ext_iff] at hq
    omega⟩
  invFun i := ⟨i.castAdd 3, by rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> decide⟩
  left_inv q := by rcases q with ⟨_, _⟩; ext; rfl
  right_inv _ := by ext; rfl

/-- Evaluation of `nonAbsorbingEquiv` on subtype elements. -/
@[simp]
theorem nonAbsorbingEquiv_apply (q : {q : Fin 5 // q ∉ capturedStateSet}) :
    (nonAbsorbingEquiv q : ℕ) = q.1.val := rfl

/-- `nonAbsorbingEquiv` maps state `0` to `0 : Fin 2`. -/
@[simp]
theorem nonAbsorbingEquiv_zero (h0 : (0 : Fin 5) ∉ capturedStateSet) :
    nonAbsorbingEquiv ⟨0, h0⟩ = 0 := rfl

/-- `nonAbsorbingEquiv` maps state `1` to `1 : Fin 2`. -/
@[simp]
theorem nonAbsorbingEquiv_one (h1 : (1 : Fin 5) ∉ capturedStateSet) :
    nonAbsorbingEquiv ⟨1, h1⟩ = 1 := rfl

/-- Lumped transition matrix indexed by `{q : Fin 5 // q ∉ capturedStateSet}`. -/
noncomputable def subtypeSearchMatrix (r s h : ℝ) :
    Matrix {q : Fin 5 // q ∉ capturedStateSet} {q : Fin 5 // q ∉ capturedStateSet} ℝ :=
  Matrix.of fun q q' ↦ generalSearchMatrix r s h (nonAbsorbingEquiv q) (nonAbsorbingEquiv q')

/-- Strong lumpability of `searchKernel r s h` onto `subtypeSearchMatrix r s h`. -/
theorem lumpable_subtypeSearchMatrix {r s h : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin 3 → Fin 3) (hx : compSearchState x ∉ capturedStateSet)
    (q' : {q : Fin 5 // q ∉ capturedStateSet}) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin 3 → Fin 3 ↦ compSearchState y = q'.1),
      (searchKernel r s h x {y}).toReal =
        subtypeSearchMatrix r s h ⟨compSearchState x, hx⟩ q' := by
  have hxi : compSearchState x = (nonAbsorbingEquiv ⟨compSearchState x, hx⟩).castAdd 3 := by
    ext; rfl
  have hqj : q'.1 = (nonAbsorbingEquiv q').castAdd 3 := by ext; rfl
  rw [hqj]
  exact searchKernel_lumpable_generalSearchMatrix hr hs hh hxi (nonAbsorbingEquiv q')

/-- Exit reachability certificate for `subtypeSearchMatrix r s h` whenever
`¬ (r = 1 ∧ s = 1 ∧ h = 1)`. -/
theorem canExit_subtypeSearchMatrix {r s h : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (hnot : ¬ (r = 1 ∧ s = 1 ∧ h = 1)) (q : {q : Fin 5 // q ∉ capturedStateSet}) :
    CanExit (subtypeSearchMatrix r s h) q := by
  refine CanExit.direct ?_
  have hsum : ∑ q' : {q : Fin 5 // q ∉ capturedStateSet}, subtypeSearchMatrix r s h q q' =
      ∑ j : Fin 2, generalSearchMatrix r s h (nonAbsorbingEquiv q) j :=
    Fintype.sum_equiv nonAbsorbingEquiv _ _ (fun _ ↦ rfl)
  rw [hsum, Fin.sum_univ_two]
  exact row_sum_generalSearchMatrix_lt_one hr hs hh hnot (nonAbsorbingEquiv q)

/-- Transfer of linear systems `(1 - generalSearchMatrix r s h) *ᵥ v = c` to
`subtypeSearchMatrix r s h`. -/
theorem mulVec_subtypeSearchMatrix {r s h : ℝ} {v c : Fin 2 → ℝ}
    (heq : (1 - generalSearchMatrix r s h).mulVec v = c) :
    (1 - subtypeSearchMatrix r s h).mulVec (v ∘ nonAbsorbingEquiv) = c ∘ nonAbsorbingEquiv := by
  ext q
  have hrow := congr_fun heq (nonAbsorbingEquiv q)
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, Function.comp_apply]
    at hrow ⊢
  rw [← hrow]
  refine Fintype.sum_equiv nonAbsorbingEquiv _ _ fun q' ↦ ?_
  by_cases hqq : q = q'
  · subst hqq; simp [subtypeSearchMatrix]
  · simp [hqq, nonAbsorbingEquiv.injective.ne hqq, subtypeSearchMatrix]

/-- Summation over `Fin 3 → Fin 3` grouped by `compSearchState` multiplicities `(6, 6, 6, 6, 3)`. -/
theorem sum_by_compSearchState {M : Type*} [AddCommMonoid M] (g : Fin 5 → M) :
    ∑ x : Fin 3 → Fin 3, g (compSearchState x) =
      6 • g 0 + 6 • g 1 + 6 • g 2 + 6 • g 3 + 3 • g 4 := by
  have hpart : (Finset.univ : Finset (Fin 3 → Fin 3)) =
      Finset.univ.biUnion (fun q : Fin 5 ↦ Finset.univ.filter fun x ↦ compSearchState x = q) := by
    ext x; simp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 5)) : Set (Fin 5))
      (fun q : Fin 5 ↦ Finset.univ.filter fun x : Fin 3 → Fin 3 ↦ compSearchState x = q) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
  have h1 : ∑ x : Fin 3 → Fin 3, g (compSearchState x) =
      ∑ q : Fin 5, (Finset.univ.filter fun x : Fin 3 → Fin 3 ↦ compSearchState x = q).card •
        g q := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    exact (Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]).trans
      (Finset.sum_const (g q))
  rw [h1, Fin.sum_univ_five, card_compSearchState_zero, card_compSearchState_one,
    card_compSearchState_two, card_compSearchState_three, card_compSearchState_four]

private lemma teamCaptureTime_eq_of_lumped_sol {r s h : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (hnot : ¬ (r = 1 ∧ s = 1 ∧ h = 1)) {t : Fin 2 → ℝ}
    (ht0 : 0 ≤ t 0) (ht1 : 0 ≤ t 1)
    (heq : (1 - generalSearchMatrix r s h).mulVec t = fun _ ↦ 1) :
    teamCaptureTime r s h = ENNReal.ofReal ((2 / 9) * (t 0 + t 1)) := by
  classical
  let _ := isMarkovKernel_searchKernel hr hs hh
  rw [teamCaptureTime_def hr hs hh, hiderCapturedSet_eq_preimage]
  change (∑ x : Fin 3 → Fin 3,
      (searchKernel r s h).meanSetHittingTime (compSearchState ⁻¹' capturedStateSet) x) / 27 = _
  have ht_nn : ∀ q : {q : Fin 5 // q ∉ capturedStateSet},
      0 ≤ (t ∘ nonAbsorbingEquiv) q := fun q ↦ by
    rcases Fin.exists_fin_two.mp ⟨nonAbsorbingEquiv q, rfl⟩ with hq | hq <;>
      simp [Function.comp_apply, hq, ht0, ht1]
  have hit := meanSetHittingTime_eq_of_lumped (searchKernel r s h) compSearchState capturedStateSet
    (subtypeSearchMatrix r s h) (lumpable_subtypeSearchMatrix hr hs hh)
    (canExit_subtypeSearchMatrix hr hs hh hnot) ht_nn (mulVec_subtypeSearchMatrix heq)
  conv_lhs => arg 1; arg 2; ext x; rw [hit x]
  let g : Fin 5 → ℝ≥0∞ := fun q ↦
    if hq : q ∈ capturedStateSet then 0 else ENNReal.ofReal ((t ∘ nonAbsorbingEquiv) ⟨q, hq⟩)
  change (∑ x : Fin 3 → Fin 3, g (compSearchState x)) / 27 = _
  rw [sum_by_compSearchState g]
  have hg0 : g 0 = ENNReal.ofReal (t 0) := by simp [g]
  have hg1 : g 1 = ENNReal.ofReal (t 1) := by simp [g]
  have hg2 : g 2 = 0 := by simp [g]
  have hg3 : g 3 = 0 := by simp [g]
  have hg4 : g 4 = 0 := by simp [g]
  rw [hg0, hg1, hg2, hg3, hg4]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, mul_zero, add_zero]
  rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    show (27 : ℝ≥0∞) = ENNReal.ofReal 27 by norm_num,
    ← ENNReal.ofReal_div_of_pos (by norm_num)]
  congr 1; ring

/-! ### 3. Team search capture time formula and unique zero-sum saddle point -/

/-- Numerator polynomial `N(u, v)` of the expected team capture time in centered coordinates
`u = 3 * h - 1` and `v = 3 * s - 1`. -/
noncomputable def teamCaptureNum (u v : ℝ) : ℝ :=
  4 / 9 - (1 / 18) * v ^ 2 - (1 / 36) * u * v ^ 2

/-- Definitional expansion of `teamCaptureNum`. -/
theorem teamCaptureNum_def (u v : ℝ) :
    teamCaptureNum u v = 4 / 9 - (1 / 18) * v ^ 2 - (1 / 36) * u * v ^ 2 := rfl

/-- Denominator polynomial `D(u, v) = det (1 - generalSearchMatrix s s h)` in centered coordinates
`u = 3 * h - 1` and `v = 3 * s - 1`. -/
noncomputable def teamCaptureDen (u v : ℝ) : ℝ :=
  5 / 9 - (1 / 12) * v ^ 2 - (1 / 9) * u * v - (1 / 24) * u * v ^ 2 + (1 / 72) * u * v ^ 3 +
    (1 / 288) * u * v ^ 4 + (1 / 144) * u ^ 2 * v ^ 3

/-- Definitional expansion of `teamCaptureDen`. -/
theorem teamCaptureDen_def (u v : ℝ) :
    teamCaptureDen u v =
      5 / 9 - (1 / 12) * v ^ 2 - (1 / 9) * u * v - (1 / 24) * u * v ^ 2 +
        (1 / 72) * u * v ^ 3 + (1 / 288) * u * v ^ 4 + (1 / 144) * u ^ 2 * v ^ 3 := rfl

/-- Real rational function giving the expected capture time `T(h, s)` of `searchKernel s s h` from a
uniform random initial placement on `cycleGraph 3` whenever `¬ (h = 1 ∧ s = 1)`. -/
noncomputable def trueTeamCaptureReal (h s : ℝ) : ℝ :=
  teamCaptureNum (3 * h - 1) (3 * s - 1) / teamCaptureDen (3 * h - 1) (3 * s - 1)

/-- Definitional expansion of `trueTeamCaptureReal`. -/
theorem trueTeamCaptureReal_def (h s : ℝ) :
    trueTeamCaptureReal h s =
      teamCaptureNum (3 * h - 1) (3 * s - 1) / teamCaptureDen (3 * h - 1) (3 * s - 1) := rfl

private lemma teamCaptureDen_eq_det (h s : ℝ) :
    teamCaptureDen (3 * h - 1) (3 * s - 1) =
      (1 - generalSearchMatrix s s h 0 0) * (1 - generalSearchMatrix s s h 1 1) -
        generalSearchMatrix s s h 0 1 * generalSearchMatrix s s h 1 0 := by
  rw [teamCaptureDen_def]; simp only [generalSearchMatrix_def]; ring

/-- Strict positivity of `teamCaptureDen (3 * h - 1) (3 * s - 1)` for all `(h, s) ∈ [0, 1] × [0, 1]`
except `(1, 1)`. -/
theorem teamCaptureDen_pos {h s : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hnot : ¬ (h = 1 ∧ s = 1)) : 0 < teamCaptureDen (3 * h - 1) (3 * s - 1) := by
  rw [teamCaptureDen_eq_det]
  exact det_one_sub_generalSearchMatrix_pos hs hs hh fun ⟨_, hs1, hh1⟩ ↦ hnot ⟨hh1, hs1⟩

private lemma trueTeamCaptureReal_nonneg {h s : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hnot : ¬ (h = 1 ∧ s = 1)) :
    0 ≤ trueTeamCaptureReal h s := by
  have hD := teamCaptureDen_pos hh hs hnot
  have hnot3 : ¬ (s = 1 ∧ s = 1 ∧ h = 1) := fun ⟨_, hs1, hh1⟩ ↦ hnot ⟨hh1, hs1⟩
  have hr0 := row_sum_generalSearchMatrix_lt_one hs hs hh hnot3 0
  have hr1 := row_sum_generalSearchMatrix_lt_one hs hs hh hnot3 1
  have hb01 := generalSearchMatrix_nonneg hs hs hh 0 1
  have hb10 := generalSearchMatrix_nonneg hs hs hh 1 0
  have hnum : teamCaptureNum (3 * h - 1) (3 * s - 1) =
      (2 / 9) * (((1 - generalSearchMatrix s s h 1 1) + generalSearchMatrix s s h 0 1) +
        (generalSearchMatrix s s h 1 0 + (1 - generalSearchMatrix s s h 0 0))) := by
    rw [teamCaptureNum_def]; simp only [generalSearchMatrix_def]; ring
  rw [trueTeamCaptureReal_def]
  exact div_nonneg (by linarith) hD.le

/-- For all `(h, s) ∈ [0, 1] × [0, 1]` with `¬ (h = 1 ∧ s = 1)`, the expected capture time from a
uniform random start equals `ENNReal.ofReal (trueTeamCaptureReal h s)`. -/
theorem teamCaptureTime_eq_ofReal {h s : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hnot : ¬ (h = 1 ∧ s = 1)) :
    teamCaptureTime s s h = ENNReal.ofReal (trueTeamCaptureReal h s) := by
  have hD := teamCaptureDen_pos hh hs hnot
  have hD_ne : teamCaptureDen (3 * h - 1) (3 * s - 1) ≠ 0 := hD.ne'
  have hnot3 : ¬ (s = 1 ∧ s = 1 ∧ h = 1) := fun ⟨_, hs1, hh1⟩ ↦ hnot ⟨hh1, hs1⟩
  let B := generalSearchMatrix s s h
  let D := teamCaptureDen (3 * h - 1) (3 * s - 1)
  let t : Fin 2 → ℝ := ![((1 - B 1 1) + B 0 1) / D, (B 1 0 + (1 - B 0 0)) / D]
  have hr0 := row_sum_generalSearchMatrix_lt_one hs hs hh hnot3 0
  have hr1 := row_sum_generalSearchMatrix_lt_one hs hs hh hnot3 1
  have hb01 := generalSearchMatrix_nonneg hs hs hh 0 1
  have hb10 := generalSearchMatrix_nonneg hs hs hh 1 0
  have ht0 : 0 ≤ t 0 := div_nonneg (by dsimp [B]; linarith) hD.le
  have ht1 : 0 ≤ t 1 := div_nonneg (by dsimp [B]; linarith) hD.le
  have heq : (1 - B).mulVec t = fun _ ↦ 1 := by
    ext i
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply,
          Fin.reduceEq, ↓reduceIte, t, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq hD_ne]
        dsimp [B]; rw [teamCaptureDen_eq_det]; ring
  rw [teamCaptureTime_eq_of_lumped_sol hs hs hh hnot3 ht0 ht1 heq]
  congr 1
  dsimp [t, D, B]
  rw [trueTeamCaptureReal_def]
  field_simp [hD_ne]
  rw [teamCaptureNum_def]; simp only [generalSearchMatrix_def]; ring

/-- When all three agents stay stationary (`r = s = h = 1`), `searchKernel 1 1 1` fixes every
state. -/
theorem searchKernel_one_one_one_singleton (x : Fin 3 → Fin 3) :
    searchKernel 1 1 1 x {x} = 1 := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  let _ := isMarkovKernel_searchKernel h1 h1 h1
  have htr : (searchKernel 1 1 1 x {x}).toReal = 1 := by
    rw [searchKernel_toReal_singleton h1 h1 h1]; simp
  rw [← ENNReal.ofReal_toReal (measure_ne_top (searchKernel 1 1 1 x) {x}), htr, ENNReal.ofReal_one]

/-- When all three agents stay stationary (`h = 1, s = 1`), the expected capture time from a
uniform random start is `⊤`. -/
theorem teamCaptureTime_one_one_one : teamCaptureTime 1 1 1 = ⊤ := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  let _ := isMarkovKernel_searchKernel h1 h1 h1
  rw [teamCaptureTime_def h1 h1 h1]
  let x₀ : Fin 3 → Fin 3 := ![0, 2, 1]
  have hdisj : Disjoint ({x₀} : Set (Fin 3 → Fin 3)) hiderCapturedSet := by
    rw [Set.disjoint_singleton_left, mem_hiderCapturedSet]; decide
  have hclosed : ∀ y ∈ ({x₀} : Set (Fin 3 → Fin 3)), searchKernel 1 1 1 y {x₀} = 1 := fun y hy ↦ by
    rw [Set.mem_singleton_iff.mp hy]; exact searchKernel_one_one_one_singleton x₀
  have htop := meanSetHittingTime_eq_top_of_closed (searchKernel 1 1 1) hdisj hclosed
    (Set.mem_singleton x₀)
  have hsum_top :
      (∑ x : Fin 3 → Fin 3, (searchKernel 1 1 1).meanSetHittingTime hiderCapturedSet x) = ⊤ := by
    rw [← top_le_iff, ← htop]
    exact Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ x₀)
  rw [hsum_top]
  exact ENNReal.top_div_of_ne_top (by simp)

/-- Zero-sum saddle-point predicate for `(h, s) ∈ [0, 1] × [0, 1]` in the cooperative team search
game on `cycleGraph 3`: the hider maximizes and the searcher team minimizes `teamCaptureTime`. -/
def IsTeamSearchSaddlePoint (h s : ℝ) : Prop :=
  h ∈ Set.Icc (0 : ℝ) 1 ∧ s ∈ Set.Icc (0 : ℝ) 1 ∧
    (∀ h' ∈ Set.Icc (0 : ℝ) 1, teamCaptureTime s s h' ≤ teamCaptureTime s s h) ∧
    (∀ s' ∈ Set.Icc (0 : ℝ) 1, teamCaptureTime s s h ≤ teamCaptureTime s' s' h)

/-- Definitional expansion of `IsTeamSearchSaddlePoint`. -/
theorem isTeamSearchSaddlePoint_def (h s : ℝ) :
    IsTeamSearchSaddlePoint h s ↔
      h ∈ Set.Icc (0 : ℝ) 1 ∧ s ∈ Set.Icc (0 : ℝ) 1 ∧
        (∀ h' ∈ Set.Icc (0 : ℝ) 1, teamCaptureTime s s h' ≤ teamCaptureTime s s h) ∧
        (∀ s' ∈ Set.Icc (0 : ℝ) 1, teamCaptureTime s s h ≤ teamCaptureTime s' s' h) := Iff.rfl

/-- Centered-coordinate polynomial identity comparing `teamCaptureNum u v` against `(4 / 5)` times
`teamCaptureDen u v`. -/
theorem teamCaptureNum_sub_four_fifths_teamCaptureDen (u v : ℝ) :
    teamCaptureNum u v - (4 / 5) * teamCaptureDen u v =
      (1 / 90) * v ^ 2 + (4 / 45) * u * v + (1 / 180) * u * v ^ 2 -
        (1 / 90) * u * v ^ 3 - (1 / 360) * u * v ^ 4 - (1 / 180) * u ^ 2 * v ^ 3 := by
  rw [teamCaptureNum_def, teamCaptureDen_def]; ring

/-- When both searchers adopt the loop-random walk (`s = 1 / 3`), the expected capture time equals
`4 / 5` for every hider laziness `h ∈ [0, 1]`. -/
theorem teamCaptureTime_searcher_one_third {h : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) 1) :
    teamCaptureTime (1 / 3) (1 / 3) h = ENNReal.ofReal (4 / 5) := by
  have hs : (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  rw [teamCaptureTime_eq_ofReal hh hs (by norm_num), trueTeamCaptureReal_def, teamCaptureNum_def,
    teamCaptureDen_def]
  congr 1; norm_num

/-- When the hider adopts the loop-random walk (`h = 1 / 3`), every common searcher laziness
`s ∈ [0, 1]` yields expected capture time at least `4 / 5`. -/
theorem four_fifths_le_teamCaptureTime_hider_one_third {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (4 / 5) ≤ teamCaptureTime s s (1 / 3) := by
  have hh : (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hD := teamCaptureDen_pos hh hs (by norm_num)
  rw [teamCaptureTime_eq_ofReal hh hs (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [trueTeamCaptureReal_def, le_div_iff₀ hD]
  have hid := teamCaptureNum_sub_four_fifths_teamCaptureDen (3 * (1 / 3 : ℝ) - 1) (3 * s - 1)
  have hnn : 0 ≤ (1 / 90 : ℝ) * (3 * s - 1) ^ 2 := by positivity
  linarith

/-- Against `h = 1 / 3`, expected capture time equals `4 / 5` on `[0, 1]` iff `s = 1 / 3`. -/
theorem teamCaptureTime_hider_one_third_eq_iff {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    teamCaptureTime s s (1 / 3) = ENNReal.ofReal (4 / 5) ↔ s = 1 / 3 := by
  refine ⟨fun heq ↦ ?_, fun hs_eq ↦ ?_⟩
  · have hh : (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
    have hD := teamCaptureDen_pos hh hs (by norm_num)
    have hnn := trueTeamCaptureReal_nonneg hh hs (by norm_num)
    rw [teamCaptureTime_eq_ofReal hh hs (by norm_num)] at heq
    have hreal : trueTeamCaptureReal (1 / 3) s = 4 / 5 := by
      have htr := congr_arg ENNReal.toReal heq
      rwa [ENNReal.toReal_ofReal hnn, ENNReal.toReal_ofReal (by norm_num)] at htr
    rw [trueTeamCaptureReal_def, div_eq_iff hD.ne'] at hreal
    have hid := teamCaptureNum_sub_four_fifths_teamCaptureDen (3 * (1 / 3 : ℝ) - 1) (3 * s - 1)
    have hv0 : (3 * s - 1) ^ 2 = 0 := by linarith
    linarith [sq_eq_zero_iff.mp hv0]
  · rw [hs_eq]
    exact teamCaptureTime_searcher_one_third (by constructor <;> norm_num)

/-- When `r < 1 / 3` and `0 < h`, the hider strictly prefers `h' = 0` over `h`. -/
theorem trueTeamCaptureReal_lt_zero_of_lt_one_third {r h : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hr_lt : r < 1 / 3) (hh : h ∈ Set.Icc (0 : ℝ) 1) (hh_pos : 0 < h) :
    trueTeamCaptureReal h r < trueTeamCaptureReal 0 r := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hnot_h : ¬ (h = 1 ∧ r = 1) := fun ⟨_, h1⟩ ↦ by linarith
  have hDh := teamCaptureDen_pos hh hr hnot_h
  have hD0 := teamCaptureDen_pos h0 hr (by norm_num)
  set u := 3 * h - 1; set v := 3 * r - 1
  have hu_gt : -1 < u := by dsimp [u]; linarith
  have hu_le : u ≤ 2 := by dsimp [u]; linarith [hh.2]
  have hv_lt : v < 0 := by dsimp [v]; linarith
  have hv_ge : -1 ≤ v := by dsimp [v]; linarith [hr.1]
  let q0 : ℝ := 159 + 16 * (1 + v) + 80 * (1 - v ^ 2) - 8 * v ^ 3 + (1 + v ^ 5) +
    (2 - u) * v ^ 2 * (16 - v ^ 2) + 4 * v ^ 4
  have hid : 5184 * (teamCaptureNum (3 * (0 : ℝ) - 1) v * teamCaptureDen u v -
      teamCaptureNum u v * teamCaptureDen (3 * (0 : ℝ) - 1) v) = (u + 1) * (-v) * q0 := by
    rw [teamCaptureNum_def, teamCaptureNum_def, teamCaptureDen_def, teamCaptureDen_def]
    dsimp [q0]; ring
  have hv2 : v ^ 2 ≤ 1 := by nlinarith
  have hv3 : v ^ 3 ≤ 0 := by nlinarith [sq_nonneg v]
  have hv5 : -1 ≤ v ^ 5 := by
    have hv4_le : v ^ 4 ≤ 1 := by nlinarith [sq_nonneg v]
    have hv4_nn : 0 ≤ v ^ 4 := by positivity
    nlinarith
  have hterm_u : 0 ≤ (2 - u) * v ^ 2 * (16 - v ^ 2) :=
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg v)) (by linarith)
  have hq0_pos : 0 < q0 := by
    dsimp [q0]
    have hv4_nn : 0 ≤ 4 * v ^ 4 := by positivity
    linarith
  have hfac_pos : 0 < (u + 1) * (-v) * q0 := mul_pos (mul_pos (by linarith) (by linarith)) hq0_pos
  rw [trueTeamCaptureReal_def, trueTeamCaptureReal_def, div_lt_div_iff₀ hDh hD0]; linarith

/-- When `1 / 3 < r < 1` and `h < 1`, the hider strictly prefers `h' = 1` over `h`. -/
theorem trueTeamCaptureReal_lt_one_of_gt_one_third {r h : ℝ} (hr_gt : 1 / 3 < r)
    (hr_lt1 : r < 1) (hh : h ∈ Set.Icc (0 : ℝ) 1) (hh_lt1 : h < 1) :
    trueTeamCaptureReal h r < trueTeamCaptureReal 1 r := by
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hr_lt1.le⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hDh := teamCaptureDen_pos hh hr (fun ⟨h_eq, _⟩ ↦ hh_lt1.ne h_eq)
  have hD1 := teamCaptureDen_pos h1 hr (fun ⟨_, r_eq⟩ ↦ hr_lt1.ne r_eq)
  set u := 3 * h - 1; set v := 3 * r - 1
  have hu_lt2 : u < 2 := by dsimp [u]; linarith
  have hv_pos : 0 < v := by dsimp [v]; linarith
  have hv_lt2 : v < 2 := by dsimp [v]; linarith
  have hid : 5184 * (teamCaptureNum (3 * (1 : ℝ) - 1) v * teamCaptureDen u v -
      teamCaptureNum u v * teamCaptureDen (3 * (1 : ℝ) - 1) v) =
        (2 - u) * v * (4 - v ^ 2) * ((2 - v) * (32 + 18 * v + v ^ 2) + 4 * (2 - u) * v ^ 2) := by
    rw [teamCaptureNum_def, teamCaptureNum_def, teamCaptureDen_def, teamCaptureDen_def]; ring
  have hfac_pos : 0 < (2 - u) * v * (4 - v ^ 2) *
      ((2 - v) * (32 + 18 * v + v ^ 2) + 4 * (2 - u) * v ^ 2) :=
    mul_pos (mul_pos (mul_pos (by linarith) hv_pos) (by nlinarith))
      (add_pos (mul_pos (by linarith) (by positivity))
        (mul_pos (by linarith) (sq_pos_of_pos hv_pos)))
  rw [trueTeamCaptureReal_def, trueTeamCaptureReal_def, div_lt_div_iff₀ hDh hD1]; linarith

/-- Monotonicity transfer from `trueTeamCaptureReal` to `ENNReal`-valued `teamCaptureTime`. -/
theorem teamCaptureTime_lt_of_real_lt {s h₁ h₂ : ℝ}
    (hh₁ : h₁ ∈ Set.Icc (0 : ℝ) 1) (hh₂ : h₂ ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hn₁ : ¬ (h₁ = 1 ∧ s = 1)) (hn₂ : ¬ (h₂ = 1 ∧ s = 1))
    (hlt : trueTeamCaptureReal h₁ s < trueTeamCaptureReal h₂ s) :
    teamCaptureTime s s h₁ < teamCaptureTime s s h₂ := by
  rw [teamCaptureTime_eq_ofReal hh₁ hs hn₁, teamCaptureTime_eq_ofReal hh₂ hs hn₂]
  exact (ENNReal.ofReal_lt_ofReal_iff
    (lt_of_le_of_lt (trueTeamCaptureReal_nonneg hh₁ hs hn₁) hlt)).mpr hlt

/-- The cooperative team search game on `cycleGraph 3` has a unique saddle point on
`[0, 1] × [0, 1]`, given by `(h, s) = (1 / 3, 1 / 3)`. -/
theorem isTeamSearchSaddlePoint_iff {h s : ℝ} :
    IsTeamSearchSaddlePoint h s ↔ h = 1 / 3 ∧ s = 1 / 3 := by
  refine ⟨fun ⟨hh, hs, hmax, hmin⟩ ↦ ?_, fun ⟨hh, hs⟩ ↦ ?_⟩
  · have hs13 : (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
    have hub : ∀ h' ∈ Set.Icc (0 : ℝ) 1, teamCaptureTime s s h' ≤ ENNReal.ofReal (4 / 5) :=
      fun h' hh' ↦ (hmax h' hh').trans
        ((hmin (1 / 3) hs13).trans_eq (teamCaptureTime_searcher_one_third hh))
    have hs_eq : s = 1 / 3 := by
      rcases lt_trichotomy s (1 / 3) with hslt | rfl | hsgt
      · exfalso
        have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
        have hD0 := teamCaptureDen_pos h0 hs (by norm_num)
        set v := 3 * s - 1
        have hv_lt : v < 0 := by dsimp [v]; linarith
        have hv_ge : -1 ≤ v := by dsimp [v]; linarith [hs.1]
        have hid0 : 360 * (teamCaptureNum (3 * (0 : ℝ) - 1) v -
            (4 / 5) * teamCaptureDen (3 * (0 : ℝ) - 1) v) =
              2 * v ^ 2 * (1 + v) - 32 * v + v ^ 4 := by
          rw [teamCaptureNum_sub_four_fifths_teamCaptureDen]; ring
        have hpos : 0 < teamCaptureNum (3 * (0 : ℝ) - 1) v -
            (4 / 5) * teamCaptureDen (3 * (0 : ℝ) - 1) v := by
          have h1v : 0 ≤ 2 * v ^ 2 * (1 + v) := mul_nonneg (by positivity) (by linarith)
          have hv4 : 0 ≤ v ^ 4 := by positivity
          linarith
        have hgt : 4 / 5 < trueTeamCaptureReal 0 s := by
          rw [trueTeamCaptureReal_def, lt_div_iff₀ hD0]; linarith
        have hlt_enn : ENNReal.ofReal (4 / 5) < teamCaptureTime s s 0 := by
          rw [teamCaptureTime_eq_ofReal h0 hs (by norm_num)]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hgt
        exact (hlt_enn.trans_le (hub 0 h0)).false
      · rfl
      · exfalso
        have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
        by_cases hs1 : s = 1
        · subst hs1
          have hle := hub 1 h1
          rw [teamCaptureTime_one_one_one] at hle
          exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)
        · have hs_lt1 : s < 1 := lt_of_le_of_ne hs.2 hs1
          have hnot1 : ¬ ((1 : ℝ) = 1 ∧ s = 1) := fun ⟨_, h⟩ ↦ hs1 h
          have hD1 := teamCaptureDen_pos h1 hs hnot1
          set v := 3 * s - 1
          have hv_pos : 0 < v := by dsimp [v]; linarith
          have hv_lt2 : v < 2 := by dsimp [v]; linarith
          have hid1 : 360 * (teamCaptureNum (3 * (1 : ℝ) - 1) v -
              (4 / 5) * teamCaptureDen (3 * (1 : ℝ) - 1) v) =
                2 * v * (2 - v) * (16 + 10 * v + v ^ 2) := by
            rw [teamCaptureNum_sub_four_fifths_teamCaptureDen]; ring
          have hpos : 0 < teamCaptureNum (3 * (1 : ℝ) - 1) v -
              (4 / 5) * teamCaptureDen (3 * (1 : ℝ) - 1) v := by
            have hfac : 0 < 2 * v * (2 - v) * (16 + 10 * v + v ^ 2) :=
              mul_pos (mul_pos (by linarith) (by linarith)) (by positivity)
            linarith
          have hgt : 4 / 5 < trueTeamCaptureReal 1 s := by
            rw [trueTeamCaptureReal_def, lt_div_iff₀ hD1]; linarith
          have hlt_enn : ENNReal.ofReal (4 / 5) < teamCaptureTime s s 1 := by
            rw [teamCaptureTime_eq_ofReal h1 hs hnot1]
            exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hgt
          exact (hlt_enn.trans_le (hub 1 h1)).false
    refine ⟨?_, hs_eq⟩
    by_contra hh_ne
    set u := 3 * h - 1
    have hu_ne : u ≠ 0 := by dsimp [u]; intro h0; apply hh_ne; linarith
    have hu_ge : -1 ≤ u := by dsimp [u]; linarith [hh.1]
    have hu_le : u ≤ 2 := by dsimp [u]; linarith [hh.2]
    let s' : ℝ := (1 - u / 20) / 3
    have hs' : s' ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> dsimp [s'] <;> linarith
    have hnot' : ¬ (h = 1 ∧ s' = 1) := fun ⟨_, h1⟩ ↦ by dsimp [s'] at h1; linarith
    have hD' := teamCaptureDen_pos hh hs' hnot'
    have hv' : 3 * s' - 1 = -u / 20 := by dsimp [s']; ring
    have hid' : teamCaptureNum u (-u / 20) - (4 / 5) * teamCaptureDen u (-u / 20) =
        u ^ 2 * (-254400 + 800 * u + 80 * u ^ 2 + 39 * u ^ 3) / 57600000 := by
      rw [teamCaptureNum_sub_four_fifths_teamCaptureDen]; ring
    have hu2_pos : 0 < u ^ 2 := sq_pos_of_ne_zero hu_ne
    have hu2_le : u ^ 2 ≤ 4 := by nlinarith
    have hu3_le : u ^ 3 ≤ 8 := by nlinarith
    have hdiff_neg : teamCaptureNum u (3 * s' - 1) - (4 / 5) * teamCaptureDen u (3 * s' - 1) <
        0 := by
      rw [hv', hid']
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hu2_pos (by linarith)) (by norm_num)
    have hlt_real : trueTeamCaptureReal h s' < 4 / 5 := by
      rw [trueTeamCaptureReal_def, div_lt_iff₀ hD']; linarith
    have hge := hmin s' hs'
    rw [hs_eq, teamCaptureTime_searcher_one_third hh, teamCaptureTime_eq_ofReal hh hs' hnot'] at hge
    exact (((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hlt_real).trans_le hge).false
  · subst hh; subst hs
    have h13 : (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
    refine ⟨h13, h13, fun h' hh' ↦ ?_, fun s' hs' ↦ ?_⟩
    · rw [teamCaptureTime_searcher_one_third hh', teamCaptureTime_searcher_one_third h13]
    · rw [teamCaptureTime_searcher_one_third h13]
      exact four_fifths_le_teamCaptureTime_hider_one_third hs'

end Papers.arxiv_2111_05958
