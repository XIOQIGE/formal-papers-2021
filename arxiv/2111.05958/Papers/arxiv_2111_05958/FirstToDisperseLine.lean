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
# First-to-Disperse Game on the Line Graph

Formalizes Section 6 ("No Equilibrium in First-to-Disperse Game on `L_3`", Sections 6.1 and 6.2,
Lemmas 4 and 5, and Theorem 6) of Steve Alpern and Li Zeng, *Social Distancing, Gathering, Search
Games: Mobile Agents on Simple Networks* (`arXiv:2111.05958v1`).

## Main declarations

- `Papers.arxiv_2111_05958.firstToDisperseSet`, `firstToDisperseReward`,
  `firstToDispersePayoff`, `IsSymmetricFirstToDisperseNash`: game `G_1(n)` definitions.
- `Papers.arxiv_2111_05958.firstToDispersePayoff_two_dev`, `firstToDispersePayoff_two_zero_zero`,
  `firstToDispersePayoff_two_one_one`, `isSymmetricFirstToDisperseNash_two_iff`: Section 6.1
  (`n = 2`), symmetric Nash equilibrium iff `p ∈ (0, 1)` with payoff `1 / 2`.
- `Papers.arxiv_2111_05958.firstToDispersePayoff_three_symm`, `modifiedFirstToDisperseReward`,
  `modifiedFirstToDispersePayoff`, `modifiedFirstToDispersePayoff_one`,
  `firstToDisperse_lt_half_dev`, `modifiedFirstToDispersePayoff_zero`,
  `modifiedFirstToDispersePayoff_zero_sub_one_third`, `firstToDisperse_gt_half_dev`,
  `firstToDispersePayoff_three_zero_half`, `not_exists_isSymmetricFirstToDisperseNash_three`:
  Section 6.2 (`n = 3`), Lemmas 4–5, payoff `67 / 189` at `(0, 1 / 2, 1 / 2)`, and Theorem 6.

## Source correspondence

- Section 6 (`name.tex` lines 1196–1214): `firstToDisperseSet`, `firstToDisperseReward`,
  `firstToDispersePayoff`, `IsSymmetricFirstToDisperseNash`.
- Section 6.1 (`name.tex` lines 1215–1221): `firstToDispersePayoff_two_dev`,
  `firstToDispersePayoff_two_zero_zero`, `firstToDispersePayoff_two_one_one`,
  `isSymmetricFirstToDisperseNash_two_iff`.
- Section 6.2, Lemmas 4–5, Theorem 6 (`name.tex` lines 1223–1334):
  `firstToDispersePayoff_three_symm`, `modifiedFirstToDisperseReward`,
  `modifiedFirstToDispersePayoff`, `modifiedFirstToDispersePayoff_one`,
  `firstToDisperse_lt_half_dev`, `modifiedFirstToDispersePayoff_zero`,
  `modifiedFirstToDispersePayoff_zero_sub_one_third`, `firstToDisperse_gt_half_dev`,
  `firstToDispersePayoff_three_zero_half`, `not_exists_isSymmetricFirstToDisperseNash_three`.

## Formalization Notes

None in Section 6.
-/

public section

open MeasureTheory ProbabilityTheory SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2111_05958

/-! ### 1. First-to-disperse game definitions -/

section GameDefinitions

/-- Absorbing states of `G_1(n)`: configurations in which at least one player is alone. -/
def firstToDisperseSet (n : ℕ) : Set (Fin n → Fin n) :=
  {x | ∃ i : Fin n, nodePopulation x (x i) = 1}

/-- Definitional expansion of `firstToDisperseSet`. -/
theorem firstToDisperseSet_def (n : ℕ) :
    firstToDisperseSet n = {x | ∃ i : Fin n, nodePopulation x (x i) = 1} := by
  unfold firstToDisperseSet; rfl

private instance decMemFirstToDisperseSet (n : ℕ) (x : Fin n → Fin n) :
    Decidable (x ∈ firstToDisperseSet n) :=
  inferInstanceAs (Decidable (∃ i : Fin n, nodePopulation x (x i) = 1))

/-- Terminal prize to player `i : Fin n`: isolated players equally split `1`, others get `0`. -/
noncomputable def firstToDisperseReward (n : ℕ) (x : Fin n → Fin n) (i : Fin n) : ℝ :=
  if nodePopulation x (x i) = 1 then
    1 / ((Finset.univ.filter fun j : Fin n ↦ nodePopulation x (x j) = 1).card : ℝ) else 0

/-- Definitional expansion of `firstToDisperseReward`. -/
theorem firstToDisperseReward_def (n : ℕ) (x : Fin n → Fin n) (i : Fin n) :
    firstToDisperseReward n x i = if nodePopulation x (x i) = 1 then
      1 / ((Finset.univ.filter fun j : Fin n ↦ nodePopulation x (x j) = 1).card : ℝ) else 0 := by
  unfold firstToDisperseReward; rfl

/-- `firstToDisperseReward n x i` is always nonnegative. -/
theorem firstToDisperseReward_nonneg (n : ℕ) (x : Fin n → Fin n) (i : Fin n) :
    0 ≤ firstToDisperseReward n x i := by
  rw [firstToDisperseReward_def]; split_ifs
  · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · exact le_rfl

/-- On any state `x ∈ firstToDisperseSet n`, the terminal rewards sum to `1`. -/
theorem sum_firstToDisperseReward_eq_one {n : ℕ} {x : Fin n → Fin n}
    (hx : x ∈ firstToDisperseSet n) : ∑ i : Fin n, firstToDisperseReward n x i = 1 := by
  let W : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ nodePopulation x (x j) = 1
  obtain ⟨i₀, hi₀⟩ := hx
  have hWpos : 0 < W.card :=
    Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  have hsum : ∑ i : Fin n, firstToDisperseReward n x i = ∑ i ∈ W, (1 / (W.card : ℝ)) := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ ↦ by rw [firstToDisperseReward_def]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr hWpos.ne')]

/-- Expected terminal payoff to player `i` in `G_1(n)` starting from `(0, ..., 0)`. -/
noncomputable def firstToDispersePayoff (n : ℕ) [NeZero n] (p : Fin n → ℝ) (i : Fin n) : ℝ :=
  @dite _ (∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (Classical.propDecidable _)
    (fun hp ↦ let _ := isMarkovKernel_multiAgentKernel (pathGraph n) hp
      expectedAbsorptionPayoff (multiAgentKernel (pathGraph n) p) (firstToDisperseSet n)
        (fun x ↦ firstToDisperseReward n x i) (fun _ ↦ 0))
    (fun _ ↦ 0)

/-- Definitional expansion of `firstToDispersePayoff`. -/
theorem firstToDispersePayoff_def (n : ℕ) [NeZero n] (p : Fin n → ℝ) (i : Fin n) :
    firstToDispersePayoff n p i =
      @dite _ (∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (Classical.propDecidable _)
        (fun hp ↦ let _ := isMarkovKernel_multiAgentKernel (pathGraph n) hp
          expectedAbsorptionPayoff (multiAgentKernel (pathGraph n) p) (firstToDisperseSet n)
            (fun x ↦ firstToDisperseReward n x i) (fun _ ↦ 0))
        (fun _ ↦ 0) := by unfold firstToDispersePayoff; rfl

/-- Unfolding `firstToDispersePayoff` when every laziness parameter lies in `[0, 1]`. -/
theorem firstToDispersePayoff_of_mem_Icc {n : ℕ} [NeZero n] {p : Fin n → ℝ}
    (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    firstToDispersePayoff n p i =
      let _ := isMarkovKernel_multiAgentKernel (pathGraph n) hp
      expectedAbsorptionPayoff (multiAgentKernel (pathGraph n) p) (firstToDisperseSet n)
        (fun x ↦ firstToDisperseReward n x i) (fun _ ↦ 0) := by
  rw [firstToDispersePayoff_def]; split_ifs; rfl

/-- Symmetric pure-strategy Nash equilibrium predicate for `G_1(n)`. -/
def IsSymmetricFirstToDisperseNash (n : ℕ) [NeZero n] (p : ℝ) : Prop :=
  p ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ (i : Fin n) (q : ℝ), q ∈ Set.Icc (0 : ℝ) 1 →
    firstToDispersePayoff n (Function.update (fun _ ↦ p) i q) i ≤
      firstToDispersePayoff n (fun _ ↦ p) i

/-- Definitional expansion of `IsSymmetricFirstToDisperseNash`. -/
theorem isSymmetricFirstToDisperseNash_def (n : ℕ) [NeZero n] (p : ℝ) :
    IsSymmetricFirstToDisperseNash n p ↔
      p ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ (i : Fin n) (q : ℝ), q ∈ Set.Icc (0 : ℝ) 1 →
        firstToDispersePayoff n (Function.update (fun _ ↦ p) i q) i ≤
          firstToDispersePayoff n (fun _ ↦ p) i := by unfold IsSymmetricFirstToDisperseNash; rfl

end GameDefinitions

/-! ### 2. Finite-state sum helpers -/

section FiniteHelpers

private lemma lintegral_fintype_singleton' {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) (x : S) (g : S → ℝ≥0∞) :
    ∫⁻ y, g y ∂(κ x) = ∑ y : S, κ x {y} * g y := by
  rw [lintegral_fintype]; exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _

private lemma sum_fin2_vec {α : Type*} [AddCommMonoid α] (f : (Fin 2 → Fin 2) → α) :
    ∑ y : Fin 2 → Fin 2, f y = ∑ a : Fin 2, ∑ b : Fin 2, f ![a, b] := by
  let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
    { toFun := fun y ↦ (y 0, y 1), invFun := fun t ↦ ![t.1, t.2],
      left_inv := fun y ↦ by ext i; fin_cases i <;> rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.sum_equiv e f (fun t ↦ f ![t.1, t.2])
    (fun y ↦ by congr 1; ext i; fin_cases i <;> rfl), Fintype.sum_prod_type]

private lemma sum_fin3_vec {α : Type*} [AddCommMonoid α] (f : (Fin 3 → Fin 3) → α) :
    ∑ y : Fin 3 → Fin 3, f y = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, f ![a, b, c] := by
  let e : (Fin 3 → Fin 3) ≃ Fin 3 × Fin 3 × Fin 3 :=
    { toFun := fun y ↦ (y 0, y 1, y 2), invFun := fun t ↦ ![t.1, t.2.1, t.2.2],
      left_inv := fun y ↦ by ext i; fin_cases i <;> rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Fintype.sum_equiv e f (fun t ↦ f ![t.1, t.2.1, t.2.2])
    (fun y ↦ by congr 1; ext i; fin_cases i <;> rfl), Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ ↦ Fintype.sum_prod_type _

end FiniteHelpers

/-! ### 3. Section 6.1: The case `n = 2` -/

section CaseTwo

private lemma lrwStepProb_pathGraph2 (p : ℝ) (u v : Fin 2) :
    lrwStepProb (pathGraph 2) p u v = if v = u then p else 1 - p := by
  have hdeg : (pathGraph 2).degree u = 1 := by fin_cases u <;> decide
  have hadj : ∀ a b : Fin 2, (pathGraph 2).Adj a b ↔ b ≠ a := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  rw [lrwStepProb_of_degree_pos (by omega), hdeg]
  by_cases hvu : v = u
  · simp [hvu]
  · simp [hvu, (hadj u v).mpr hvu]

private lemma mem_firstToDisperseSet_two_iff (x : Fin 2 → Fin 2) :
    x ∈ firstToDisperseSet 2 ↔ x 0 ≠ x 1 := by
  have h01 : ∀ a b : Fin 2, ![a, b] ∈ firstToDisperseSet 2 ↔ a ≠ b := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  rw [show x = ![x 0, x 1] by ext i; fin_cases i <;> rfl]; exact h01 (x 0) (x 1)

private lemma reward_two_of_mem {x : Fin 2 → Fin 2} (hx : x ∈ firstToDisperseSet 2) (i : Fin 2) :
    firstToDisperseReward 2 x i = 1 / 2 := by
  have h01 : ∀ a b : Fin 2, a ≠ b → ∀ j : Fin 2, firstToDisperseReward 2 ![a, b] j = 1 / 2 := by
    intro a b hab j; fin_cases a <;> fin_cases b <;> fin_cases j <;> simp at hab <;>
      · simp only [firstToDisperseReward_def, nodePopulation_def, Finset.card_filter,
          Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  rw [show x = ![x 0, x 1] by ext k; fin_cases k <;> rfl]
  exact h01 (x 0) (x 1) ((mem_firstToDisperseSet_two_iff x).mp hx) i

private lemma firstToDispersePayoff_two_of_exists_Ioo {prof : Fin 2 → ℝ}
    (hprof : ∀ j, prof j ∈ Set.Icc (0 : ℝ) 1)
    (hex : ∃ j : Fin 2, prof j ∈ Set.Ioo (0 : ℝ) 1) (i : Fin 2) :
    firstToDispersePayoff 2 prof i = 1 / 2 := by
  let _ := isMarkovKernel_multiAgentKernel (pathGraph 2) hprof
  rw [firstToDispersePayoff_of_mem_Icc hprof]
  refine expectedAbsorptionPayoff_eq_of_harmonic (multiAgentKernel (pathGraph 2) prof)
    (fun x ↦ ?_) (fun x _ ↦ firstToDisperseReward_nonneg 2 x i)
    (fun _ ↦ by norm_num) (fun x hx ↦ (reward_two_of_mem hx i).symm)
    (fun x _ ↦ ?_) (fun _ ↦ 0)
  · by_cases hx : x ∈ firstToDisperseSet 2
    · exact ⟨0, (by rw [pow_zero, Kernel.one_def, Kernel.id_apply, Measure.dirac_apply_of_mem hx]
                    exact zero_lt_one)⟩
    · refine ⟨1, ?_⟩; rw [pow_one]
      have hxeq : x 0 = x 1 :=
        not_ne_iff.mp fun hne ↦ hx ((mem_firstToDisperseSet_two_iff x).mpr hne)
      obtain ⟨j, hj⟩ := hex; let k : Fin 2 := 1 - j
      have hkj : k ≠ j := by fin_cases j <;> decide
      have hxjk : x j = x k := by fin_cases j <;> simp [k, hxeq]
      have hstep : ∃ u v : Fin 2, u ≠ v ∧ 0 < lrwStepProb (pathGraph 2) (prof k) (x k) u ∧
          0 < lrwStepProb (pathGraph 2) (prof j) (x j) v := by
        by_cases hk0 : prof k = 0
        · refine ⟨1 - x k, x j,
            (by rw [hxjk]; generalize x k = v; fin_cases v <;> decide), ?_, ?_⟩
          · have h1k : 1 - x k ≠ x k := by generalize x k = v; fin_cases v <;> decide
            rw [hk0, lrwStepProb_pathGraph2, ite_eq_right_iff.mpr fun h ↦ absurd h h1k]; norm_num
          · rw [lrwStepProb_pathGraph2, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; exact hj.1
        · refine ⟨x k, 1 - x j,
            (by rw [hxjk]; generalize x k = v; fin_cases v <;> decide), ?_, ?_⟩
          · rw [lrwStepProb_pathGraph2, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
            exact lt_of_le_of_ne (hprof k).1 (Ne.symm hk0)
          · have h1j : 1 - x j ≠ x j := by generalize x j = v; fin_cases v <;> decide
            rw [lrwStepProb_pathGraph2, ite_eq_right_iff.mpr fun h ↦ absurd h h1j]
            exact sub_pos.mpr hj.2
      obtain ⟨u, v, huv, hu_pos, hv_pos⟩ := hstep
      let y : Fin 2 → Fin 2 := Function.update (fun _ ↦ v) k u
      have hyk : y k = u := Function.update_self k u (fun _ ↦ v)
      have hyj : y j = v := Function.update_of_ne hkj.symm u (fun _ ↦ v)
      have hy_mem : y ∈ firstToDisperseSet 2 := by
        rw [mem_firstToDisperseSet_two_iff]; fin_cases j
        · rw [show y 0 = v from hyj, show y 1 = u from hyk]; exact huv.symm
        · rw [show y 0 = u from hyk, show y 1 = v from hyj]; exact huv
      have hpos : 0 < multiAgentProb (pathGraph 2) prof x y := by
        rw [multiAgentProb_def, Fin.prod_univ_two]; fin_cases j
        · rw [show y 0 = v from hyj, show y 1 = u from hyk]; exact mul_pos hv_pos hu_pos
        · rw [show y 0 = u from hyk, show y 1 = v from hyj]; exact mul_pos hu_pos hv_pos
      have hkpos : 0 < multiAgentKernel (pathGraph 2) prof x {y} := by
        rw [multiAgentKernel_def, finiteMarkovKernel_apply_singleton, ENNReal.ofReal_pos]
        exact hpos
      exact hkpos.trans_le (measure_mono (Set.singleton_subset_iff.mpr hy_mem))
  · simp_rw [mul_one_div, ← Finset.sum_div,
      multiAgentKernel_toReal_singleton (pathGraph 2) hprof,
      sum_multiAgentProb (pathGraph 2) prof x]

/-- Section 6.1 (`n = 2`): for any `p ∈ (0, 1)` and `q ∈ [0, 1]`, deviating gives `1 / 2`. -/
theorem firstToDispersePayoff_two_dev {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (i : Fin 2) :
    firstToDispersePayoff 2 (Function.update (fun _ ↦ p) i q) i = 1 / 2 := by
  refine firstToDispersePayoff_two_of_exists_Ioo (fun j ↦ ?_) ⟨1 - i, ?_⟩ i
  · by_cases h : j = i
    · rw [h, Function.update_self]; exact hq
    · rw [Function.update_of_ne h]; exact ⟨hp.1.le, hp.2.le⟩
  · rw [Function.update_of_ne (by fin_cases i <;> decide)]; exact hp

private lemma closed_two_eq_zero {p : ℝ} (hp : ∀ _j : Fin 2, p ∈ Set.Icc (0 : ℝ) 1)
    (h0 : p * p + (1 - p) * (1 - p) = 1) (h1 : (1 - p) * (1 - p) + p * p = 1) (i : Fin 2) :
    firstToDispersePayoff 2 (fun _ ↦ p) i = 0 := by
  let _ := isMarkovKernel_multiAgentKernel (pathGraph 2) hp
  rw [firstToDispersePayoff_of_mem_Icc hp]
  let C : Set (Fin 2 → Fin 2) := {x | x 0 = x 1}
  refine expectedAbsorptionPayoff_eq_zero_of_closed (multiAgentKernel (pathGraph 2) (fun _ ↦ p))
    (Set.disjoint_left.mpr fun x hxC hxA ↦ (mem_firstToDisperseSet_two_iff x).mp hxA hxC)
    (fun y hyC ↦ ?_) (fun x ↦ firstToDisperseReward 2 x i)
    (show (fun _ : Fin 2 ↦ (0 : Fin 2)) ∈ C from rfl)
  have hC_eq : C = ⋃ z ∈ Finset.univ.filter (fun z : Fin 2 → Fin 2 ↦ z ∈ C),
      ({z} : Set (Fin 2 → Fin 2)) := by ext z; simp
  rw [hC_eq, measure_biUnion_finset (fun _ _ _ _ huv ↦ Set.disjoint_singleton.mpr huv)
    (fun _ _ ↦ measurableSet_singleton _), Finset.sum_filter, sum_fin2_vec]
  have hy0 : y = ![0, 0] ∨ y = ![1, 1] := by
    have h01 : ∀ a b : Fin 2, a = b → (![a, b] : Fin 2 → Fin 2) = ![0, 0] ∨ ![a, b] = ![1, 1] := by
      intro a b hab; subst hab; fin_cases a <;> decide
    rw [show y = ![y 0, y 1] by ext k; fin_cases k <;> rfl]; exact h01 (y 0) (y 1) hyC
  rcases hy0 with rfl | rfl
  · suffices ENNReal.ofReal (p * p) + ENNReal.ofReal ((1 - p) * (1 - p)) = 1 by
      simpa [C, Fin.sum_univ_two, multiAgentKernel_def, finiteMarkovKernel_apply_singleton,
        multiAgentProb_def, Fin.prod_univ_two, lrwStepProb_pathGraph2]
    rw [← ENNReal.ofReal_add (mul_nonneg (hp 0).1 (hp 0).1)
      (mul_nonneg (sub_nonneg.mpr (hp 0).2) (sub_nonneg.mpr (hp 0).2)), h0, ENNReal.ofReal_one]
  · suffices ENNReal.ofReal ((1 - p) * (1 - p)) + ENNReal.ofReal (p * p) = 1 by
      simpa [C, Fin.sum_univ_two, multiAgentKernel_def, finiteMarkovKernel_apply_singleton,
        multiAgentProb_def, Fin.prod_univ_two, lrwStepProb_pathGraph2]
    rw [← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr (hp 0).2) (sub_nonneg.mpr (hp 0).2))
      (mul_nonneg (hp 0).1 (hp 0).1), h1, ENNReal.ofReal_one]

/-- Section 6.1 (`n = 2`): at `(0, 0)`, both players oscillate together and get payoff `0`. -/
theorem firstToDispersePayoff_two_zero_zero (i : Fin 2) :
    firstToDispersePayoff 2 (fun _ ↦ 0) i = 0 :=
  closed_two_eq_zero (fun _ ↦ ⟨le_rfl, zero_le_one⟩) (by norm_num) (by norm_num) i

/-- Section 6.1 (`n = 2`): at `(1, 1)`, both players remain at `0` and get payoff `0`. -/
theorem firstToDispersePayoff_two_one_one (i : Fin 2) :
    firstToDispersePayoff 2 (fun _ ↦ 1) i = 0 :=
  closed_two_eq_zero (fun _ ↦ ⟨zero_le_one, le_rfl⟩) (by norm_num) (by norm_num) i

/-- Section 6.1 (`n = 2`): `p` forms a symmetric Nash equilibrium iff `p ∈ (0, 1)`. -/
theorem isSymmetricFirstToDisperseNash_two_iff {p : ℝ} :
    IsSymmetricFirstToDisperseNash 2 p ↔ p ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨fun ⟨hpIcc, hnash⟩ ↦ ⟨?_, ?_⟩, fun hp ↦ ⟨⟨hp.1.le, hp.2.le⟩, fun i q hq ↦ ?_⟩⟩
  · by_contra hle
    have hp0 : p = 0 := le_antisymm (not_lt.mp hle) hpIcc.1; subst hp0
    have hdev := hnash 0 (1 / 2) (by norm_num)
    have hhalf : firstToDispersePayoff 2 (Function.update (fun _ : Fin 2 ↦ (0 : ℝ)) 0 (1 / 2)) 0 =
        1 / 2 := firstToDispersePayoff_two_of_exists_Ioo
      (fun j ↦ by fin_cases j <;> simp; norm_num) ⟨0, by simp; norm_num⟩ 0
    rw [hhalf, firstToDispersePayoff_two_zero_zero 0] at hdev; norm_num at hdev
  · by_contra hge
    have hp1 : p = 1 := le_antisymm hpIcc.2 (not_lt.mp hge); subst hp1
    have hdev := hnash 0 (1 / 2) (by norm_num)
    have hhalf : firstToDispersePayoff 2 (Function.update (fun _ : Fin 2 ↦ (1 : ℝ)) 0 (1 / 2)) 0 =
        1 / 2 := firstToDispersePayoff_two_of_exists_Ioo
      (fun j ↦ by fin_cases j <;> simp; norm_num) ⟨0, by simp; norm_num⟩ 0
    rw [hhalf, firstToDispersePayoff_two_one_one 0] at hdev; norm_num at hdev
  · have hself : (fun _ : Fin 2 ↦ p) = Function.update (fun _ : Fin 2 ↦ p) i p := by ext j; simp
    rw [firstToDispersePayoff_two_dev hp hq i]; conv_rhs => rw [hself]
    rw [firstToDispersePayoff_two_dev hp ⟨hp.1.le, hp.2.le⟩ i]

end CaseTwo

/-! ### 4. Section 6.2: The case `n = 3`, Lemmas 4 and 5, and Theorem 6 -/

section CaseThree

private lemma lrwStepProb_pathGraph3 (p : ℝ) (u v : Fin 3) :
    lrwStepProb (pathGraph 3) p u v =
      if u = 0 then (if v = 0 then p else if v = 1 then 1 - p else 0)
      else if u = 2 then (if v = 2 then p else if v = 1 then 1 - p else 0)
      else (if v = 1 then p else (1 - p) / 2) := by
  have hdeg : (pathGraph 3).degree u = if u = 1 then 2 else 1 := by fin_cases u <;> decide
  have hadj : ∀ a b : Fin 3, (pathGraph 3).Adj a b ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  rw [lrwStepProb_of_degree_pos (by fin_cases u <;> decide), hdeg]
  fin_cases u <;> fin_cases v <;> simp [hadj]

private lemma nodePopulation_three_vec (a b c v : Fin 3) :
    nodePopulation ![a, b, c] v =
      (if a = v then 1 else 0) + (if b = v then 1 else 0) + (if c = v then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases v <;> decide

private lemma mem_firstToDisperseSet_three_vec (a b c : Fin 3) :
    (![a, b, c] ∈ firstToDisperseSet 3) ↔
      (a ≠ b ∧ a ≠ c) ∨ (b ≠ a ∧ b ≠ c) ∨ (c ≠ a ∧ c ≠ b) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma injective_three_vec (a b c : Fin 3) :
    Function.Injective ![a, b, c] ↔ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma firstToDisperseReward_three_vec (i a b c : Fin 3) :
    firstToDisperseReward 3 ![a, b, c] i =
      if nodePopulation ![a, b, c] (![a, b, c] i) = 1 then
        1 / (((if nodePopulation ![a, b, c] a = 1 then 1 else 0) +
          (if nodePopulation ![a, b, c] b = 1 then 1 else 0) +
          (if nodePopulation ![a, b, c] c = 1 then 1 else 0) : ℕ) : ℝ)
      else 0 := by rw [firstToDisperseReward_def, Finset.card_filter, Fin.sum_univ_three]; rfl

private lemma not_mem_firstToDisperseSet_three_iff (x : Fin 3 → Fin 3) :
    x ∉ firstToDisperseSet 3 ↔ x = ![0, 0, 0] ∨ x = ![1, 1, 1] ∨ x = ![2, 2, 2] := by
  have hall : ∀ a b c : Fin 3, ![a, b, c] ∉ firstToDisperseSet 3 ↔
      ![a, b, c] = ![0, 0, 0] ∨ ![a, b, c] = ![1, 1, 1] ∨ ![a, b, c] = ![2, 2, 2] := by
    intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  rw [show x = ![x 0, x 1, x 2] by ext i; fin_cases i <;> rfl]; exact hall (x 0) (x 1) (x 2)

private lemma pathGraph3_two_step_reach_dispersed {p : Fin 3 → ℝ}
    (hp : ∀ j, p j ∈ Set.Ioo (0 : ℝ) 1) (x : Fin 3 → Fin 3) :
    let _ := isMarkovKernel_multiAgentKernel (pathGraph 3) (fun j ↦ ⟨(hp j).1.le, (hp j).2.le⟩)
    ∃ n : ℕ, 0 < ((multiAgentKernel (pathGraph 3) p) ^ n) x (firstToDisperseSet 3) := by
  have hpIcc : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ ⟨(hp j).1.le, (hp j).2.le⟩
  let _ := isMarkovKernel_multiAgentKernel (pathGraph 3) hpIcc
  let κ := multiAgentKernel (pathGraph 3) p
  have hmid : ∀ j : Fin 3, ∃ w : Fin 3,
      0 < lrwStepProb (pathGraph 3) (p j) (x j) w * lrwStepProb (pathGraph 3) (p j) w j := by
    intro j; generalize x j = u; fin_cases u <;> fin_cases j
    · exact ⟨0, by have := (hp 0).1; simpa [lrwStepProb_pathGraph3] using
        (show 0 < p 0 * p 0 by positivity)⟩
    · exact ⟨1, by have := (hp 1).1; have := sub_pos.mpr (hp 1).2
                   simpa [lrwStepProb_pathGraph3] using (show 0 < (1 - p 1) * p 1 by positivity)⟩
    · exact ⟨1, by have := sub_pos.mpr (hp 2).2; simpa [lrwStepProb_pathGraph3] using
        (show 0 < (1 - p 2) * ((1 - p 2) / 2) by positivity)⟩
    · exact ⟨0, by have := (hp 0).1; have := sub_pos.mpr (hp 0).2
                   simpa [lrwStepProb_pathGraph3] using
                     (show 0 < ((1 - p 0) / 2) * p 0 by positivity)⟩
    · exact ⟨1, by have := (hp 1).1; simpa [lrwStepProb_pathGraph3] using
        (show 0 < p 1 * p 1 by positivity)⟩
    · exact ⟨2, by have := (hp 2).1; have := sub_pos.mpr (hp 2).2
                   simpa [lrwStepProb_pathGraph3] using
                     (show 0 < ((1 - p 2) / 2) * p 2 by positivity)⟩
    · exact ⟨1, by have := sub_pos.mpr (hp 0).2; simpa [lrwStepProb_pathGraph3] using
        (show 0 < (1 - p 0) * ((1 - p 0) / 2) by positivity)⟩
    · exact ⟨1, by have := (hp 1).1; have := sub_pos.mpr (hp 1).2
                   simpa [lrwStepProb_pathGraph3] using (show 0 < (1 - p 1) * p 1 by positivity)⟩
    · exact ⟨2, by have := (hp 2).1; simpa [lrwStepProb_pathGraph3] using
        (show 0 < p 2 * p 2 by positivity)⟩
  choose w hw using hmid; let z : Fin 3 → Fin 3 := fun j ↦ j
  have hz_mem : z ∈ firstToDisperseSet 3 := by decide
  have hstep1 : 0 < κ x {w} := by
    dsimp only [κ]; rw [multiAgentKernel_def, finiteMarkovKernel_apply_singleton,
      ENNReal.ofReal_pos, multiAgentProb_def]
    exact Finset.prod_pos fun j _ ↦ pos_of_mul_pos_left (hw j)
      (lrwStepProb_nonneg (pathGraph 3) (hpIcc j).1 (hpIcc j).2 (w j) j)
  have hstep2 : 0 < κ w {z} := by
    dsimp only [κ]; rw [multiAgentKernel_def, finiteMarkovKernel_apply_singleton,
      ENNReal.ofReal_pos, multiAgentProb_def]
    exact Finset.prod_pos fun j _ ↦ pos_of_mul_pos_right (hw j)
      (lrwStepProb_nonneg (pathGraph 3) (hpIcc j).1 (hpIcc j).2 (x j) (w j))
  refine ⟨2, ?_⟩
  rw [Kernel.pow_add_apply_eq_lintegral κ 1 1 x MeasurableSet.of_discrete, pow_one,
    lintegral_fintype_singleton']
  calc (0 : ℝ≥0∞) < κ x {w} * κ w {z} := ENNReal.mul_pos hstep1.ne' hstep2.ne'
    _ ≤ κ x {w} * κ w (firstToDisperseSet 3) :=
        mul_le_mul_of_nonneg_left (measure_mono (Set.singleton_subset_iff.mpr hz_mem))
          (zero_le (a := κ x {w}))
    _ ≤ ∑ y : Fin 3 → Fin 3, κ x {y} * κ y (firstToDisperseSet 3) :=
        Finset.single_le_sum (f := fun y : Fin 3 → Fin 3 ↦ κ x {y} * κ y (firstToDisperseSet 3))
          (fun _ _ ↦ bot_le) (Finset.mem_univ w)

private lemma closed_three_one_one (r : (Fin 3 → Fin 3) → ℝ) :
    have hprof : ∀ j : Fin 3, (![(1 : ℝ), 1, 1] j) ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
      fin_cases j <;> simp
    let _ := isMarkovKernel_multiAgentKernel (pathGraph 3) hprof
    expectedAbsorptionPayoff (multiAgentKernel (pathGraph 3) ![1, 1, 1])
      (firstToDisperseSet 3) r (fun _ ↦ 0) = 0 := by
  have hprof : ∀ j : Fin 3, (![(1 : ℝ), 1, 1] j) ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
    fin_cases j <;> simp
  let _ := isMarkovKernel_multiAgentKernel (pathGraph 3) hprof
  let C : Set (Fin 3 → Fin 3) := {x | x = ![0, 0, 0] ∨ x = ![1, 1, 1] ∨ x = ![2, 2, 2]}
  refine expectedAbsorptionPayoff_eq_zero_of_closed (multiAgentKernel (pathGraph 3) ![1, 1, 1])
    (Set.disjoint_left.mpr fun x hxC hxA ↦ (not_mem_firstToDisperseSet_three_iff x).mpr hxC hxA)
    (fun y hyC ↦ ?_) r
    (show (fun _ : Fin 3 ↦ (0 : Fin 3)) ∈ C from Or.inl (funext fun k ↦ by fin_cases k <;> rfl))
  have hC_eq : C = ⋃ z ∈ Finset.univ.filter (fun z : Fin 3 → Fin 3 ↦ z ∈ C),
      ({z} : Set (Fin 3 → Fin 3)) := by ext z; simp
  rw [hC_eq, measure_biUnion_finset (fun _ _ _ _ huv ↦ Set.disjoint_singleton.mpr huv)
    (fun _ _ ↦ measurableSet_singleton _), Finset.sum_filter, sum_fin3_vec]
  simp_rw [Fin.sum_univ_three, multiAgentKernel_def, finiteMarkovKernel_apply_singleton,
    multiAgentProb_def, Fin.prod_univ_three]
  rcases hyC with rfl | rfl | rfl <;> simp [C, lrwStepProb_pathGraph3]

private lemma firstToDispersePayoff_three_one_one (i : Fin 3) :
    firstToDispersePayoff 3 (fun _ ↦ 1) i = 0 := by
  have hp : ∀ _j : Fin 3, (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨zero_le_one, le_rfl⟩
  rw [firstToDispersePayoff_of_mem_Icc hp]
  simpa only [show (fun _ : Fin 3 ↦ (1 : ℝ)) = ![1, 1, 1] by ext j; fin_cases j <;> rfl] using
    closed_three_one_one (fun x ↦ firstToDisperseReward 3 x i)

private lemma reach_qpp_of_not_one_one {q p : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (h11 : ¬ (q = 1 ∧ p = 1)) (x : Fin 3 → Fin 3) :
    have hprof : ∀ j : Fin 3, (![q, p, p] j) ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
      fin_cases j <;> simp [hq, hp]
    let _ := isMarkovKernel_multiAgentKernel (pathGraph 3) hprof
    ∃ n : ℕ, 0 < ((multiAgentKernel (pathGraph 3) ![q, p, p]) ^ n) x (firstToDisperseSet 3) := by
  have hprof : ∀ j : Fin 3, (![q, p, p] j) ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
    fin_cases j <;> simp [hq, hp]
  let _ := isMarkovKernel_multiAgentKernel (pathGraph 3) hprof
  by_cases hx : x ∈ firstToDisperseSet 3
  · exact ⟨0, (by rw [pow_zero, Kernel.one_def, Kernel.id_apply, Measure.dirac_apply_of_mem hx]
                  exact zero_lt_one)⟩
  · by_cases h00 : q = 0 ∧ p = 0
    · obtain ⟨rfl, rfl⟩ := h00
      let κ := multiAgentKernel (pathGraph 3) ![0, 0, 0]
      have hpos0 : ∀ a b : Fin 3,
          0 < multiAgentProb (pathGraph 3) ![0, 0, 0] ![a, a, a] ![b, b, b] →
          0 < κ ![a, a, a] {![b, b, b]} := fun a b h ↦ by
        dsimp only [κ]; rw [multiAgentKernel_def, finiteMarkovKernel_apply_singleton,
          ENNReal.ofReal_pos]; exact h
      have hmid0 : 0 < κ ![0, 0, 0] {![1, 1, 1]} := hpos0 0 1 (by
        rw [multiAgentProb_def, Fin.prod_univ_three]; simp [lrwStepProb_pathGraph3])
      have hmid2 : 0 < κ ![2, 2, 2] {![1, 1, 1]} := hpos0 2 1 (by
        rw [multiAgentProb_def, Fin.prod_univ_three]; simp [lrwStepProb_pathGraph3])
      have hexit : 0 < κ ![1, 1, 1] {![0, 2, 2]} := by
        dsimp only [κ]; rw [multiAgentKernel_def, finiteMarkovKernel_apply_singleton,
          ENNReal.ofReal_pos, multiAgentProb_def, Fin.prod_univ_three]
        simp [lrwStepProb_pathGraph3]
      have hreach111 : 0 < κ ![1, 1, 1] (firstToDisperseSet 3) :=
        hexit.trans_le (measure_mono (Set.singleton_subset_iff.mpr (by decide)))
      have hstep2 : ∀ v : Fin 3, 0 < κ ![v, v, v] {![1, 1, 1]} →
          0 < (κ ^ 2) ![v, v, v] (firstToDisperseSet 3) := fun v hv ↦ by
        rw [Kernel.pow_add_apply_eq_lintegral κ 1 1 _ MeasurableSet.of_discrete, pow_one,
          lintegral_fintype_singleton']
        exact (ENNReal.mul_pos hv.ne' hreach111.ne').trans_le
          (Finset.single_le_sum (f := fun y ↦ κ ![v, v, v] {y} * κ y (firstToDisperseSet 3))
            (fun _ _ ↦ bot_le) (Finset.mem_univ ![1, 1, 1]))
      rcases (not_mem_firstToDisperseSet_three_iff x).mp hx with rfl | rfl | rfl
      · exact ⟨2, hstep2 0 hmid0⟩
      · exact ⟨1, by rw [pow_one]; exact hreach111⟩
      · exact ⟨2, hstep2 2 hmid2⟩
    · refine ⟨1, ?_⟩; rw [pow_one]
      have hk : ∀ v : Fin 3, ∃ y ∈ firstToDisperseSet 3,
          0 < multiAgentKernel (pathGraph 3) ![q, p, p] ![v, v, v] {y} := by
        intro v
        let mk {y : Fin 3 → Fin 3} (hyA : y ∈ firstToDisperseSet 3)
            (h : 0 < multiAgentProb (pathGraph 3) ![q, p, p] ![v, v, v] y) :
            ∃ y' ∈ firstToDisperseSet 3,
              0 < multiAgentKernel (pathGraph 3) ![q, p, p] ![v, v, v] {y'} :=
          ⟨y, hyA, by
            rw [multiAgentKernel_def, finiteMarkovKernel_apply_singleton, ENNReal.ofReal_pos]
            exact h⟩
        by_cases hqp : 0 < q * (1 - p)
        · have hqpos := pos_of_mul_pos_left hqp (sub_nonneg.mpr hp.2)
          have h1ppos := pos_of_mul_pos_right hqp hq.1
          fin_cases v <;>
            · first | exact mk (y := ![0, 1, 1]) (by decide) (by
                        rw [multiAgentProb_def, Fin.prod_univ_three]
                        simpa [lrwStepProb_pathGraph3] using (show 0 < q * (1 - p) * (1 - p) by
                          positivity))
                    | exact mk (y := ![1, 0, 0]) (by decide) (by
                        rw [multiAgentProb_def, Fin.prod_univ_three]
                        simpa [lrwStepProb_pathGraph3] using
                          (show 0 < q * ((1 - p) / 2) * ((1 - p) / 2) by positivity))
                    | exact mk (y := ![2, 1, 1]) (by decide) (by
                        rw [multiAgentProb_def, Fin.prod_univ_three]
                        simpa [lrwStepProb_pathGraph3] using (show 0 < q * (1 - p) * (1 - p) by
                          positivity))
        · have h1q : 0 < 1 - q := by
            by_contra hle; exact h11 ⟨le_antisymm hq.2 (by linarith), le_antisymm hp.2 (by
              by_contra hlt; exact hqp (mul_pos (by linarith) (by linarith)))⟩
          have hppos : 0 < p := by
            by_contra hle; have hp0 : p = 0 := le_antisymm (not_lt.mp hle) hp.1
            exact h00 ⟨le_antisymm (by
              by_contra hgt; exact hqp (mul_pos (not_le.mp hgt) (by linarith))) hq.1, hp0⟩
          fin_cases v <;>
            · first | exact mk (y := ![1, 0, 0]) (by decide) (by
                        rw [multiAgentProb_def, Fin.prod_univ_three]
                        simpa [lrwStepProb_pathGraph3] using (show 0 < (1 - q) * p * p by
                          positivity))
                    | exact mk (y := ![0, 1, 1]) (by decide) (by
                        rw [multiAgentProb_def, Fin.prod_univ_three]
                        simpa [lrwStepProb_pathGraph3] using
                          (show 0 < ((1 - q) / 2) * p * p by positivity))
                    | exact mk (y := ![1, 2, 2]) (by decide) (by
                        rw [multiAgentProb_def, Fin.prod_univ_three]
                        simpa [lrwStepProb_pathGraph3] using (show 0 < (1 - q) * p * p by
                          positivity))
      rcases (not_mem_firstToDisperseSet_three_iff x).mp hx with rfl | rfl | rfl <;>
        · obtain ⟨y, hyA, hypos⟩ := hk _
          exact hypos.trans_le (measure_mono (Set.singleton_subset_iff.mpr hyA))

private lemma expectedAbsorptionPayoff_pathGraph3_qpp {q p u0 u1 : ℝ}
    [IsMarkovKernel (multiAgentKernel (pathGraph 3) ![q, p, p])]
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (h11 : ¬ (q = 1 ∧ p = 1))
    (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1) {r : (Fin 3 → Fin 3) → ℝ} (hr : ∀ x, 0 ≤ r x)
    (hstep : ∀ v : Fin 3,
      let u : (Fin 3 → Fin 3) → ℝ := fun x ↦
        if x ∈ firstToDisperseSet 3 then r x else if x = ![1, 1, 1] then u1 else u0
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        lrwStepProb (pathGraph 3) q v a * lrwStepProb (pathGraph 3) p v b *
          lrwStepProb (pathGraph 3) p v c * u ![a, b, c]) =
        if v = 1 then u1 else u0) :
    expectedAbsorptionPayoff (multiAgentKernel (pathGraph 3) ![q, p, p])
      (firstToDisperseSet 3) r (fun _ ↦ 0) = u0 := by
  have hprof : ∀ j : Fin 3, (![q, p, p] j) ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
    fin_cases j <;> simp [hq, hp]
  let u : (Fin 3 → Fin 3) → ℝ := fun x ↦
    if x ∈ firstToDisperseSet 3 then r x else if x = ![1, 1, 1] then u1 else u0
  have hu_nonneg : ∀ x, 0 ≤ u x := fun x ↦ by
    dsimp only [u]; split_ifs <;> first | exact hr x | exact hu1 | exact hu0
  have h000 : u ![0, 0, 0] = u0 := by
    simp [u, show (![0, 0, 0] : Fin 3 → Fin 3) ∉ firstToDisperseSet 3 by decide,
      show (![0, 0, 0] : Fin 3 → Fin 3) ≠ ![1, 1, 1] by decide]
  rw [show (fun _ : Fin 3 ↦ (0 : Fin 3)) = ![0, 0, 0] by ext i; fin_cases i <;> rfl, ← h000]
  refine expectedAbsorptionPayoff_eq_of_harmonic (multiAgentKernel (pathGraph 3) ![q, p, p])
    (reach_qpp_of_not_one_one hq hp h11) (fun x _ ↦ hr x) hu_nonneg
    (fun x hx ↦ by simp [u, hx]) (fun x hx ↦ ?_) ![0, 0, 0]
  rw [sum_fin3_vec]
  simp_rw [Fin.sum_univ_three, multiAgentKernel_toReal_singleton (pathGraph 3) hprof,
    multiAgentProb_def, Fin.prod_univ_three]
  rcases (not_mem_firstToDisperseSet_three_iff x).mp hx with rfl | rfl | rfl
  · have h0 := hstep 0; simp only [Fin.sum_univ_three, zero_ne_one, ↓reduceIte] at h0
    rw [h000]; exact h0.symm
  · have h1 := hstep 1; simp only [Fin.sum_univ_three, ↓reduceIte] at h1
    rw [show u ![1, 1, 1] = u1 by
      simp [u, show (![1, 1, 1] : Fin 3 → Fin 3) ∉ firstToDisperseSet 3 by decide]]; exact h1.symm
  · have h2 := hstep 2
    simp only [Fin.sum_univ_three, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte] at h2
    rw [show u ![2, 2, 2] = u0 by
      simp [u, show (![2, 2, 2] : Fin 3 → Fin 3) ∉ firstToDisperseSet 3 by decide,
        show (![2, 2, 2] : Fin 3 → Fin 3) ≠ ![1, 1, 1] by decide]]; exact h2.symm

private lemma firstToDispersePayoff_three_symm_Ico {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (i : Fin 3) : firstToDispersePayoff 3 ![p, p, p] i = 1 / 3 := by
  have hpIcc : ∀ j : Fin 3, (![p, p, p] j) ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
    fin_cases j <;> simp [hp.1, hp.2.le]
  let _ := isMarkovKernel_multiAgentKernel (pathGraph 3) hpIcc
  rw [firstToDispersePayoff_of_mem_Icc hpIcc]; dsimp only
  refine expectedAbsorptionPayoff_pathGraph3_qpp (u0 := 1 / 3) (u1 := 1 / 3)
    ⟨hp.1, hp.2.le⟩ ⟨hp.1, hp.2.le⟩ (fun ⟨hp1, _⟩ ↦ hp.2.ne hp1)
    (by norm_num) (by norm_num) (fun x ↦ firstToDisperseReward_nonneg 3 x i) (fun v ↦ ?_)
  fin_cases v <;> fin_cases i <;>
    · simp [Fin.sum_univ_three, lrwStepProb_pathGraph3, firstToDisperseReward_three_vec,
        nodePopulation_three_vec, mem_firstToDisperseSet_three_vec]; ring

/-- Section 6.2 (`n = 3`): for `p ∈ (0, 1)`, every player receives payoff `1 / 3`. -/
theorem firstToDispersePayoff_three_symm {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (i : Fin 3) :
    firstToDispersePayoff 3 (fun _ ↦ p) i = 1 / 3 := by
  rw [show (fun _ : Fin 3 ↦ p) = ![p, p, p] by ext j; fin_cases j <;> rfl]
  exact firstToDispersePayoff_three_symm_Ico ⟨hp.1.le, hp.2⟩ i

/-- Modified terminal reward `M` to Player `0` in `G_1(3)`: awards `1` when uniquely alone, and
`0` in a three-way tie (`Function.Injective x`) or when sharing a node. -/
noncomputable def modifiedFirstToDisperseReward (x : Fin 3 → Fin 3) : ℝ :=
  if nodePopulation x (x 0) = 1 ∧ ¬ Function.Injective x then 1 else 0

/-- Definitional expansion of `modifiedFirstToDisperseReward`. -/
theorem modifiedFirstToDisperseReward_def (x : Fin 3 → Fin 3) :
    modifiedFirstToDisperseReward x =
      if nodePopulation x (x 0) = 1 ∧ ¬ Function.Injective x then 1 else 0 := by
  unfold modifiedFirstToDisperseReward; rfl

private lemma modifiedFirstToDisperseReward_nonneg (x : Fin 3 → Fin 3) :
    0 ≤ modifiedFirstToDisperseReward x := by
  rw [modifiedFirstToDisperseReward_def]; split_ifs <;> norm_num

/-- Expected modified payoff `M(q, p)` to Player `0` under profile `![q, p, p]`. -/
noncomputable def modifiedFirstToDispersePayoff (q p : ℝ) : ℝ :=
  @dite _ (q ∈ Set.Icc (0 : ℝ) 1 ∧ p ∈ Set.Icc (0 : ℝ) 1) (Classical.propDecidable _)
    (fun hqp ↦
      have hprof : ∀ j : Fin 3, (![q, p, p] j) ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
        fin_cases j <;> simp [hqp.1, hqp.2]
      let _ := isMarkovKernel_multiAgentKernel (pathGraph 3) hprof
      expectedAbsorptionPayoff (multiAgentKernel (pathGraph 3) ![q, p, p])
        (firstToDisperseSet 3) modifiedFirstToDisperseReward (fun _ ↦ 0))
    (fun _ ↦ 0)

/-- Definitional expansion of `modifiedFirstToDispersePayoff`. -/
theorem modifiedFirstToDispersePayoff_def (q p : ℝ) :
    modifiedFirstToDispersePayoff q p =
      @dite _ (q ∈ Set.Icc (0 : ℝ) 1 ∧ p ∈ Set.Icc (0 : ℝ) 1) (Classical.propDecidable _)
        (fun hqp ↦
          have hprof : ∀ j : Fin 3, (![q, p, p] j) ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
            fin_cases j <;> simp [hqp.1, hqp.2]
          let _ := isMarkovKernel_multiAgentKernel (pathGraph 3) hprof
          expectedAbsorptionPayoff (multiAgentKernel (pathGraph 3) ![q, p, p])
            (firstToDisperseSet 3) modifiedFirstToDisperseReward (fun _ ↦ 0))
        (fun _ ↦ 0) := by unfold modifiedFirstToDispersePayoff; rfl

/-- Unfolding `modifiedFirstToDispersePayoff` when `q, p ∈ [0, 1]`. -/
theorem modifiedFirstToDispersePayoff_of_mem_Icc {q p : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    modifiedFirstToDispersePayoff q p =
      have hprof : ∀ j : Fin 3, (![q, p, p] j) ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
        fin_cases j <;> simp [hq, hp]
      let _ := isMarkovKernel_multiAgentKernel (pathGraph 3) hprof
      expectedAbsorptionPayoff (multiAgentKernel (pathGraph 3) ![q, p, p]) (firstToDisperseSet 3)
        modifiedFirstToDisperseReward (fun _ ↦ 0) := by
  rw [modifiedFirstToDispersePayoff_def]; split_ifs with h
  · rfl
  · exact absurd ⟨hq, hp⟩ h

/-- Foregoing the `1 / 3` three-way tie prize never increases Player `0`'s expected payoff:
`M(q, p) ≤ firstToDispersePayoff 3 ![q, p, p] 0`. -/
theorem modifiedFirstToDispersePayoff_le {q p : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    modifiedFirstToDispersePayoff q p ≤ firstToDispersePayoff 3 ![q, p, p] 0 := by
  by_cases h11 : q = 1 ∧ p = 1
  · obtain ⟨rfl, rfl⟩ := h11
    have hconst : (![1, 1, 1] : Fin 3 → ℝ) = fun _ ↦ 1 := by ext j; fin_cases j <;> rfl
    rw [modifiedFirstToDispersePayoff_of_mem_Icc ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩,
      closed_three_one_one, hconst, firstToDispersePayoff_three_one_one]
  · have hprof : ∀ j : Fin 3, (![q, p, p] j) ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
      fin_cases j <;> simp [hq, hp]
    let _ := isMarkovKernel_multiAgentKernel (pathGraph 3) hprof
    rw [modifiedFirstToDispersePayoff_of_mem_Icc hq hp, firstToDispersePayoff_of_mem_Icc hprof]
    have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq.2; have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
    let a : ℝ := q * p ^ 2; let b : ℝ := (1 - q) * (1 - p) ^ 2
    let c : ℝ := (1 - q) * ((1 - p) / 2) ^ 2; let d : ℝ := q * p ^ 2
    let cm0 : ℝ := q * (1 - p) ^ 2 + (1 - q) * p ^ 2; let ct0 : ℝ := cm0
    let cm1 : ℝ := q * (2 * ((1 - p) / 2) ^ 2) + (1 - q) * (p ^ 2 + ((1 - p) / 2) ^ 2)
    let ct1 : ℝ :=
      cm1 + (q * (2 * ((1 - p) / 2) ^ 2) + (1 - q) * (2 * p * ((1 - p) / 2))) * (1 / 3)
    have hb0 : 0 ≤ b := by dsimp [b]; positivity
    have hc0 : 0 ≤ c := by dsimp [c]; positivity
    have h1a : 0 < 1 - a := by
      dsimp [a]; have hp2 : p ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2]
      have hqp2 : q * p ^ 2 < 1 := by
        by_contra hge
        have hqp1 : q * p ^ 2 = 1 := le_antisymm (by nlinarith [hq.1, hq.2]) (not_lt.mp hge)
        exact h11 ⟨le_antisymm hq.2 (by nlinarith [hq.1]),
          le_antisymm hp.2 (by nlinarith [hp.1, hp.2])⟩
      linarith
    have hba : b ≤ 1 - a := by
      dsimp [a, b]; have hp2 : p ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2]
      have h1p2 : (1 - p) ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2]
      nlinarith [hq.1, hq.2]
    have hcb : c ≤ (1 / 4) * b := by dsimp [b, c]; ring_nf; rfl
    let det : ℝ := (1 - a) * (1 - d) - b * c
    have hdet : 0 < det := by
      have had : d = a := rfl
      have hbc : b * c ≤ (1 - a) * ((1 / 4) * (1 - a)) :=
        mul_le_mul hba (hcb.trans (by linarith)) hc0 h1a.le
      dsimp [det]; rw [had]; nlinarith
    let u0 : ℝ := ((1 - d) * cm0 + b * cm1) / det; let u1 : ℝ := (c * cm0 + (1 - a) * cm1) / det
    let v0 : ℝ := ((1 - d) * ct0 + b * ct1) / det; let v1 : ℝ := (c * ct0 + (1 - a) * ct1) / det
    have hcm0 : 0 ≤ cm0 := add_nonneg (mul_nonneg hq.1 (sq_nonneg _)) (mul_nonneg h1q (sq_nonneg _))
    have hcm1 : 0 ≤ cm1 := add_nonneg (mul_nonneg hq.1 (mul_nonneg (by norm_num) (sq_nonneg _)))
      (mul_nonneg h1q (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    have hct1 : cm1 ≤ ct1 := le_add_of_nonneg_right (mul_nonneg (add_nonneg
      (mul_nonneg hq.1 (mul_nonneg (by norm_num) (sq_nonneg _)))
      (mul_nonneg h1q (mul_nonneg (mul_nonneg (by norm_num) hp.1)
        (div_nonneg h1p (by norm_num))))) (by norm_num))
    have had1 : 0 < 1 - d := h1a
    have hu0 : 0 ≤ u0 :=
      div_nonneg (add_nonneg (mul_nonneg had1.le hcm0) (mul_nonneg hb0 hcm1)) hdet.le
    have hu1 : 0 ≤ u1 :=
      div_nonneg (add_nonneg (mul_nonneg hc0 hcm0) (mul_nonneg h1a.le hcm1)) hdet.le
    have hv0 : 0 ≤ v0 :=
      div_nonneg (add_nonneg (mul_nonneg had1.le hcm0) (mul_nonneg hb0 (hcm1.trans hct1))) hdet.le
    have hv1 : 0 ≤ v1 :=
      div_nonneg (add_nonneg (mul_nonneg hc0 hcm0) (mul_nonneg h1a.le (hcm1.trans hct1))) hdet.le
    have heq_m : expectedAbsorptionPayoff (multiAgentKernel (pathGraph 3) ![q, p, p])
        (firstToDisperseSet 3) modifiedFirstToDisperseReward (fun _ ↦ 0) = u0 := by
      refine expectedAbsorptionPayoff_pathGraph3_qpp hq hp h11 hu0 hu1
        modifiedFirstToDisperseReward_nonneg (fun v ↦ ?_)
      fin_cases v <;>
        · simp [Fin.sum_univ_three, u0, u1, a, b, c, d, cm0, cm1, lrwStepProb_pathGraph3,
            modifiedFirstToDisperseReward_def, nodePopulation_three_vec,
            mem_firstToDisperseSet_three_vec, injective_three_vec]
          field_simp [hdet.ne']; dsimp only [det, a, b, c, d]; ring
    have heq_t : expectedAbsorptionPayoff (multiAgentKernel (pathGraph 3) ![q, p, p])
        (firstToDisperseSet 3) (fun x ↦ firstToDisperseReward 3 x 0) (fun _ ↦ 0) = v0 := by
      refine expectedAbsorptionPayoff_pathGraph3_qpp hq hp h11 hv0 hv1
        (fun x ↦ firstToDisperseReward_nonneg 3 x 0) (fun v ↦ ?_)
      fin_cases v <;>
        · simp [Fin.sum_univ_three, v0, v1, a, b, c, d, ct0, ct1, cm0, cm1,
            lrwStepProb_pathGraph3, firstToDisperseReward_three_vec, nodePopulation_three_vec,
            mem_firstToDisperseSet_three_vec]
          field_simp [hdet.ne']; dsimp only [det, a, b, c, d]; ring
    rw [heq_m, heq_t]; exact div_le_div_of_nonneg_right (by nlinarith) hdet.le

/-- Lemma 4: for `p ∈ [0, 1)`, `M(1, p) = (1 - p) ^ 2 / (1 - p ^ 2)`. -/
theorem modifiedFirstToDispersePayoff_one {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    modifiedFirstToDispersePayoff 1 p = (1 - p) ^ 2 / (1 - p ^ 2) := by
  have hprof : ∀ j : Fin 3, (![(1 : ℝ), p, p] j) ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
    fin_cases j <;> simp [hp.1, hp.2.le]
  let _ := isMarkovKernel_multiAgentKernel (pathGraph 3) hprof
  rw [modifiedFirstToDispersePayoff_of_mem_Icc ⟨zero_le_one, le_rfl⟩ ⟨hp.1, hp.2.le⟩]
  have hden : 1 - p ^ 2 ≠ 0 := by nlinarith [hp.1, hp.2]
  have hden_pos : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
  have hden2 : 2 - p ^ 2 * 2 ≠ 0 := by linarith
  have hden4 : 4 - p ^ 2 * 4 ≠ 0 := by linarith
  refine expectedAbsorptionPayoff_pathGraph3_qpp (u1 := ((1 - p) ^ 2 / 2) / (1 - p ^ 2))
    ⟨zero_le_one, le_rfl⟩ ⟨hp.1, hp.2.le⟩ (fun ⟨_, hp1⟩ ↦ hp.2.ne hp1)
    (by positivity) (by positivity) modifiedFirstToDisperseReward_nonneg (fun v ↦ ?_)
  fin_cases v <;>
    · simp [Fin.sum_univ_three, lrwStepProb_pathGraph3, modifiedFirstToDisperseReward_def,
        nodePopulation_three_vec, mem_firstToDisperseSet_three_vec, injective_three_vec]
      field_simp [hden, hden2, hden4]; ring

/-- Lemma 4: for `p ∈ [0, 1 / 2)`, deviating to `q = 1` strictly beats `1 / 3`.
-/
theorem firstToDisperse_lt_half_dev {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    1 / 3 < firstToDispersePayoff 3 ![1, p, p] 0 := by
  have hp1 : p ∈ Set.Ico (0 : ℝ) 1 := ⟨hp.1, lt_trans hp.2 (by norm_num)⟩
  have hlt : 1 / 3 < (1 - p) ^ 2 / (1 - p ^ 2) := by
    have hden : 0 < 1 - p ^ 2 := by nlinarith [hp.1, hp.2]
    rw [lt_div_iff₀ hden]; nlinarith [hp.1, hp.2]
  exact (lt_of_lt_of_eq hlt (modifiedFirstToDispersePayoff_one hp1).symm).trans_le
    (modifiedFirstToDispersePayoff_le ⟨zero_le_one, le_rfl⟩ ⟨hp1.1, hp1.2.le⟩)

private noncomputable def lemma5A (p : ℝ) : ℝ :=
  (-4 * p + 14 * p ^ 2 - 12 * p ^ 3 + 5 * p ^ 4 + 1) /
    (4 * p - 6 * p ^ 2 + 4 * p ^ 3 - p ^ 4 + 3)

private lemma lemma5_den_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < 4 * p - 6 * p ^ 2 + 4 * p ^ 3 - p ^ 4 + 3 := by
  have h1 : 0 < p * (2 - p) + 1 := by nlinarith
  have h2 : 0 < (1 - p) ^ 2 + 2 := by nlinarith
  rw [show 4 * p - 6 * p ^ 2 + 4 * p ^ 3 - p ^ 4 + 3 = (p * (2 - p) + 1) * ((1 - p) ^ 2 + 2) by
    ring]
  exact mul_pos h1 h2

private lemma lemma5A_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ lemma5A p := by
  unfold lemma5A; refine div_nonneg ?_ (lemma5_den_pos hp0 hp1).le
  rw [show -4 * p + 14 * p ^ 2 - 12 * p ^ 3 + 5 * p ^ 4 + 1 =
      (1 - 2 * p) ^ 2 + p ^ 2 * (5 * (1 - p) ^ 2 + 2 * (1 - p) + 3) by ring]
  have h2 : 0 ≤ 5 * (1 - p) ^ 2 + 2 * (1 - p) + 3 := by nlinarith
  exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg p) h2)

/-- Lemma 5: for `p ∈ (0, 1]`, `M(0, p)` equals `A(p)`. -/
theorem modifiedFirstToDispersePayoff_zero {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    modifiedFirstToDispersePayoff 0 p =
      (-4 * p + 14 * p ^ 2 - 12 * p ^ 3 + 5 * p ^ 4 + 1) /
        (4 * p - 6 * p ^ 2 + 4 * p ^ 3 - p ^ 4 + 3) := by
  have hprof : ∀ j : Fin 3, (![(0 : ℝ), p, p] j) ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
    fin_cases j <;> simp [hp.1.le, hp.2]
  let _ := isMarkovKernel_multiAgentKernel (pathGraph 3) hprof
  rw [modifiedFirstToDispersePayoff_of_mem_Icc ⟨le_rfl, zero_le_one⟩ ⟨hp.1.le, hp.2⟩]
  let A : ℝ := lemma5A p
  let B : ℝ := p ^ 2 + (1 / 4) * (1 - p) ^ 2 * A + (1 / 4) * (1 - p) ^ 2
  have hA_nonneg : 0 ≤ A := lemma5A_nonneg hp.1.le hp.2
  have hB_nonneg : 0 ≤ B := by dsimp only [B]; positivity
  have hden : 4 * p - 6 * p ^ 2 + 4 * p ^ 3 - p ^ 4 + 3 ≠ 0 :=
    (lemma5_den_pos hp.1.le hp.2).ne'
  have hAB : A = (1 - p) ^ 2 * B + p ^ 2 := by
    dsimp only [B, A, lemma5A]; rw [div_eq_iff hden]
    have hc : (1 / 4) * (1 - p) ^ 2 *
        ((-4 * p + 14 * p ^ 2 - 12 * p ^ 3 + 5 * p ^ 4 + 1) /
          (4 * p - 6 * p ^ 2 + 4 * p ^ 3 - p ^ 4 + 3)) *
        (4 * p - 6 * p ^ 2 + 4 * p ^ 3 - p ^ 4 + 3) =
      (1 / 4) * (1 - p) ^ 2 * (-4 * p + 14 * p ^ 2 - 12 * p ^ 3 + 5 * p ^ 4 + 1) := by
      rw [mul_assoc, div_mul_cancel₀ _ hden]
    linear_combination -(1 - p) ^ 2 * hc
  refine expectedAbsorptionPayoff_pathGraph3_qpp ⟨le_rfl, zero_le_one⟩ ⟨hp.1.le, hp.2⟩
    (by norm_num) hA_nonneg hB_nonneg modifiedFirstToDisperseReward_nonneg (fun v ↦ ?_)
  fin_cases v
  · simp [Fin.sum_univ_three, lrwStepProb_pathGraph3, modifiedFirstToDisperseReward_def,
      nodePopulation_three_vec, mem_firstToDisperseSet_three_vec, injective_three_vec]
    linarith [hAB]
  · simp [Fin.sum_univ_three, B, lrwStepProb_pathGraph3, modifiedFirstToDisperseReward_def,
      nodePopulation_three_vec, mem_firstToDisperseSet_three_vec, injective_three_vec]; ring
  · simp [Fin.sum_univ_three, lrwStepProb_pathGraph3, modifiedFirstToDisperseReward_def,
      nodePopulation_three_vec, mem_firstToDisperseSet_three_vec, injective_three_vec]
    linarith [hAB]

/-- Lemma 5: algebraic factorization of `A(p) - 1 / 3` on `[0, 1]`. -/
theorem modifiedFirstToDispersePayoff_zero_sub_one_third {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (-4 * p + 14 * p ^ 2 - 12 * p ^ 3 + 5 * p ^ 4 + 1) /
        (4 * p - 6 * p ^ 2 + 4 * p ^ 3 - p ^ 4 + 3) - 1 / 3 =
      (8 * p * (2 * p - 1) * (-2 * p + p ^ 2 + 2)) /
        (3 * (1 + 2 * p - p ^ 2) * (-2 * p + p ^ 2 + 3)) := by
  have hden0 : 4 * p - 6 * p ^ 2 + 4 * p ^ 3 - p ^ 4 + 3 ≠ 0 :=
    (lemma5_den_pos hp.1 hp.2).ne'
  have hden1 : 3 * (1 + 2 * p - p ^ 2) * (-2 * p + p ^ 2 + 3) ≠ 0 := by
    rw [show 3 * (1 + 2 * p - p ^ 2) * (-2 * p + p ^ 2 + 3) =
        3 * (4 * p - 6 * p ^ 2 + 4 * p ^ 3 - p ^ 4 + 3) by ring]
    exact mul_ne_zero (by norm_num) hden0
  rw [div_sub_div _ _ hden0 (by norm_num), div_eq_div_iff (mul_ne_zero hden0 (by norm_num)) hden1]
  ring

/-- Lemma 5: at `p = 1 / 2`, `M(0, 1 / 2) = 1 / 3`. -/
theorem modifiedFirstToDispersePayoff_zero_half :
    modifiedFirstToDispersePayoff 0 (1 / 2) = 1 / 3 := by
  rw [modifiedFirstToDispersePayoff_zero ⟨by norm_num, by norm_num⟩]; norm_num

/-- Lemma 5: for `p ∈ (1 / 2, 1]`, deviating to `q = 0` strictly beats `1 / 3`.
-/
theorem firstToDisperse_gt_half_dev {p : ℝ} (hp : p ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    1 / 3 < firstToDispersePayoff 3 ![0, p, p] 0 := by
  have hp0 : p ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_trans (by norm_num) hp.1, hp.2⟩
  have hmod := modifiedFirstToDispersePayoff_zero hp0
  have hdiff := modifiedFirstToDispersePayoff_zero_sub_one_third ⟨hp0.1.le, hp.2⟩
  have hnum : 0 < 8 * p * (2 * p - 1) * (-2 * p + p ^ 2 + 2) := by
    have hq : 0 < -2 * p + p ^ 2 + 2 := by nlinarith
    exact mul_pos (mul_pos (by linarith [hp0.1]) (by linarith [hp.1])) hq
  have hden : 0 < 3 * (1 + 2 * p - p ^ 2) * (-2 * p + p ^ 2 + 3) := by
    have h1 : 0 < 1 + 2 * p - p ^ 2 := by nlinarith [hp0.1, hp.2]
    have h2 : 0 < -2 * p + p ^ 2 + 3 := by nlinarith
    exact mul_pos (mul_pos (by norm_num) h1) h2
  have hgt : 1 / 3 < modifiedFirstToDispersePayoff 0 p := by
    rw [hmod]; linarith [div_pos hnum hden]
  exact hgt.trans_le (modifiedFirstToDispersePayoff_le ⟨le_rfl, zero_le_one⟩ ⟨hp0.1.le, hp.2⟩)

/-- Theorem 6 (`p = 1 / 2` tie bonus): at `![0, 1 / 2, 1 / 2]`, Player `0` gets `67 / 189`. -/
theorem firstToDispersePayoff_three_zero_half :
    firstToDispersePayoff 3 ![0, 1 / 2, 1 / 2] 0 = 67 / 189 := by
  have hprof : ∀ j : Fin 3, (![(0 : ℝ), 1 / 2, 1 / 2] j) ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
    fin_cases j <;> simp <;> norm_num
  let _ := isMarkovKernel_multiAgentKernel (pathGraph 3) hprof
  rw [firstToDispersePayoff_of_mem_Icc hprof]; dsimp only
  refine expectedAbsorptionPayoff_pathGraph3_qpp (u0 := 67 / 189) (u1 := 79 / 189)
    ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)
    (fun x ↦ firstToDisperseReward_nonneg 3 x 0) (fun v ↦ ?_)
  fin_cases v <;>
    · simp [Fin.sum_univ_three, lrwStepProb_pathGraph3, firstToDisperseReward_three_vec,
        nodePopulation_three_vec, mem_firstToDisperseSet_three_vec]; norm_num

/-- Theorem 6: there is no symmetric pure-strategy Nash equilibrium for `G_1(3)` on `L_3`. -/
theorem not_exists_isSymmetricFirstToDisperseNash_three :
    ¬ ∃ p : ℝ, IsSymmetricFirstToDisperseNash 3 p := by
  rintro ⟨p, hpIcc, hnash⟩
  have hupd0 : ∀ q : ℝ, Function.update (fun _ : Fin 3 ↦ p) 0 q = ![q, p, p] := fun q ↦ by
    ext j; fin_cases j <;> rfl
  have hsym_eq : (fun _ : Fin 3 ↦ p) = ![p, p, p] := by ext j; fin_cases j <;> rfl
  rcases eq_or_lt_of_le hpIcc.2 with rfl | hp1
  · have hdev := hnash 0 0 ⟨le_rfl, zero_le_one⟩
    rw [hupd0, firstToDispersePayoff_three_one_one 0] at hdev
    linarith [firstToDisperse_gt_half_dev (p := 1) ⟨by norm_num, le_rfl⟩]
  · rcases eq_or_lt_of_le hpIcc.1 with rfl | hp0
    · have hdev := hnash 0 1 ⟨zero_le_one, le_rfl⟩
      rw [hupd0, hsym_eq, firstToDispersePayoff_three_symm_Ico ⟨le_rfl, zero_lt_one⟩ 0] at hdev
      linarith [firstToDisperse_lt_half_dev (p := 0) ⟨le_rfl, by norm_num⟩]
    · have hsym := firstToDispersePayoff_three_symm ⟨hp0, hp1⟩ 0
      rcases lt_trichotomy p (1 / 2) with hlt | rfl | hgt
      · have hdev := hnash 0 1 ⟨zero_le_one, le_rfl⟩
        rw [hupd0, hsym] at hdev; linarith [firstToDisperse_lt_half_dev ⟨hp0.le, hlt⟩]
      · have hdev := hnash 0 0 ⟨le_rfl, zero_le_one⟩
        rw [hupd0, hsym, firstToDispersePayoff_three_zero_half] at hdev; norm_num at hdev
      · have hdev := hnash 0 0 ⟨le_rfl, zero_le_one⟩
        rw [hupd0, hsym] at hdev; linarith [firstToDisperse_gt_half_dev ⟨hgt, hp1.le⟩]

end CaseThree

end Papers.arxiv_2111_05958
