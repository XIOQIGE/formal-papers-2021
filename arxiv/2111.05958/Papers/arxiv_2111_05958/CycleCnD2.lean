module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Steve Alpern and Li Zeng, "Social Distancing, Gathering, Search Games: Mobile Agents on Simple
Networks", arXiv:2111.05958 (v1), https://arxiv.org/abs/2111.05958. Original paper copyright
(c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2111_05958.Model.Absorbing
public import Papers.arxiv_2111_05958.Model.Basic
import TauCeti.Probability.MarkovChain.FiniteEntrance
/-!
# Social Distancing for Two Agents on Cycle Graphs `C_n` (`n ≥ 4`, `D = 2`)
Formalizes Section 3 of Steve Alpern and Li Zeng, *Social Distancing, Gathering, Search Games:
Mobile Agents on Simple Networks* (`arXiv:2111.05958v1`) under standard Lean axioms:
- **Section 3 (`name.tex` lines 366–401)**: `cnD2State`, `isSociallyDistanced_cycleGraph_two_iff`,
  `cnD2PopStrategy`, `cnGe5Time2_zero_zero`, `cn4_randomWalk_state2_closed_top`.
- **Section 3.1 (`name.tex` lines 402–477)**: `cnGe5Matrix`, `cnGe5Fundamental`, `cnGe5Time1`,
  `cnGe5Time2`, `cnGe5_meanSetHittingTime_eq`, unique population-dependent optimum
  `(r*, p*) = (0, (√33 - 5) / 2)` (`cnGe5_popOptimal_le`), and unique common-LRW optimum
  `p* = 1 / 5` (`cnGe5_commonLRW_le`).
- **Section 3.2 (`name.tex` lines 478–512)**: `cn4Matrix`, `cn4Time1`, `cn4Time2`,
  `cn4_meanSetHittingTime_eq`, population-dependent optimum `(r*, p*) = (0, 1 / 2)`
  (`cn4_popOptimal_time1_le`, `cn4_popOptimal_time2_le`), and common-LRW optima
  (`cn4_commonLRW_state1_le`, cubic root `cn4CommonOptP` in `cn4_commonLRW_state2_le`).
## Formalization Notes
- **Section 3.2 (`name.tex` lines 500–502)**: The text writes "If we start at state 2 (two at a
  node), then it turns out that the random walk (`p = 0`) is optimal, with (as shown above) an
  absorption time of `4`." Here "(two at a node)" identifies State 1 (`cnD2State 4 x = 0`), while
  "state 2" is a clerical label swap for State 1 (confirmed by the next sentence, which notes that
  a pure random walk starting at State 2 never achieves social distancing).
-/
@[expose] public section
open MeasureTheory ProbabilityTheory SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal BigOperators
namespace Papers.arxiv_2111_05958
/-! ### 1. Reduced three-state classification and population-dependent laziness on `C_n` -/
section CycleCnStates

/-- Reduced state of two agents `x : Fin 2 → Fin n` on `cycleGraph n` (`0`: co-located, `1`:
adjacent, `2`: distance `≥ 2`). -/
def cnD2State (n : ℕ) (x : Fin 2 → Fin n) : Fin 3 :=
  if x 0 = x 1 then 0 else if (cycleGraph n).Adj (x 0) (x 1) then 1 else 2
/-- Definitional expansion of `cnD2State`. -/
theorem cnD2State_def (n : ℕ) (x : Fin 2 → Fin n) :
    cnD2State n x = if x 0 = x 1 then 0 else if (cycleGraph n).Adj (x 0) (x 1) then 1 else 2 := rfl
/-- For `n ≥ 4`, two agents on `cycleGraph n` are socially distanced at `D = 2` iff their reduced
state is `2` (State 3). -/
theorem isSociallyDistanced_cycleGraph_two_iff {n : ℕ} (hn : 4 ≤ n) (x : Fin 2 → Fin n) :
    IsSociallyDistanced (cycleGraph n) 2 x ↔ cnD2State n x = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hconn : (cycleGraph (k + 1)).Connected := connected_cycleGraph_add_one
  rw [isSociallyDistanced_def, cnD2State_def]
  refine ⟨fun h ↦ ?_, fun hs i j hij ↦ ?_⟩
  · have h01 := (two_le_dist_iff_ne_and_not_adj hconn (x 0) (x 1)).mp (h 0 1 (by decide))
    rw [ite_eq_right_iff.mpr fun e ↦ absurd e h01.1, ite_eq_right_iff.mpr fun e ↦ absurd e h01.2]
  · have hne : x 0 ≠ x 1 := fun e ↦ by
      rw [ite_eq_left_iff.mpr fun h0 ↦ absurd e h0] at hs; exact absurd hs (by decide)
    have hnadj : ¬ (cycleGraph (k + 1)).Adj (x 0) (x 1) := fun e ↦ by
      rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne,
        ite_eq_left_iff.mpr fun h1 ↦ absurd e h1] at hs; exact absurd hs (by decide)
    have h2 := (two_le_dist_iff_ne_and_not_adj hconn (x 0) (x 1)).mpr ⟨hne, hnadj⟩
    fin_cases i <;> fin_cases j <;> simp_all [dist_comm]
/-- Population-dependent laziness profile `p_1 = p` (when alone) and `p_2 = r` (co-located). -/
def cnD2PopStrategy (p r : ℝ) : ℕ → ℝ := fun k ↦ if k = 1 then p else r
/-- Definitional expansion of `cnD2PopStrategy`. -/
theorem cnD2PopStrategy_def (p r : ℝ) (k : ℕ) :
    cnD2PopStrategy p r k = if k = 1 then p else r := rfl
/-- Embed a non-absorbing `Fin 3` state (`q ≠ 2`) into `Fin 2`. -/
def fin3NeTwo (q : Fin 3) (h : q ≠ 2) : Fin 2 :=
  ⟨q.val, by have := q.isLt; have : q.val ≠ 2 := fun hv ↦ h (Fin.ext hv); omega⟩
/-- Definitional expansion of `fin3NeTwo`. -/
theorem fin3NeTwo_def (q : Fin 3) (h : q ≠ 2) : fin3NeTwo q h =
    ⟨q.val, by have := q.isLt; have : q.val ≠ 2 := fun hv ↦ h (Fin.ext hv); omega⟩ := rfl
private def cnD2Idx : {q : Fin 3 // q ∉ ({2} : Set (Fin 3))} ≃ Fin 2 where
  toFun a := fin3NeTwo a.1 a.2
  invFun i := ⟨⟨i.val, by omega⟩, by fin_cases i <;> decide⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
private lemma fin3NeTwo_cases (q : {q : Fin 3 // q ∉ ({2} : Set (Fin 3))}) :
    (q.1 = 0 ∧ fin3NeTwo q.1 q.2 = 0) ∨ (q.1 = 1 ∧ fin3NeTwo q.1 q.2 = 1) := by
  rcases q with ⟨qval, hq⟩; fin_cases qval
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd (Set.mem_singleton 2) hq
private lemma popDependentProb_cnD2 {n : ℕ} (p r : ℝ) (x y : Fin 2 → Fin n) :
    popDependentProb (cycleGraph n) 2 (cnD2PopStrategy p r) x y =
      lrwStepProb (cycleGraph n) (if x 0 = x 1 then r else p) (x 0) (y 0) *
        lrwStepProb (cycleGraph n) (if x 0 = x 1 then r else p) (x 1) (y 1) := by
  by_cases h : x 0 = x 1
  · have hp : ∀ i : Fin 2, nodePopulation x (x i) = 2 := fun i ↦ by
      have hu : (Finset.univ.filter fun j : Fin 2 ↦ x j = x i) = Finset.univ := by
        ext j; fin_cases i <;> fin_cases j <;> simp [h]
      rw [nodePopulation_def, hu, Finset.card_fin]
    simp [popDependentProb_def, Fin.prod_univ_two, hp, cnD2PopStrategy_def, h]
  · have hp : ∀ i : Fin 2, nodePopulation x (x i) = 1 := fun i ↦ by
      have hu : (Finset.univ.filter fun j : Fin 2 ↦ x j = x i) = {i} := by
        ext j; fin_cases i <;> fin_cases j <;> simp [h, Ne.symm h]
      rw [nodePopulation_def, hu, Finset.card_singleton]
    simp [popDependentProb_def, Fin.prod_univ_two, hp, cnD2PopStrategy_def, h]
/-- `popDependentKernel (cycleGraph n) 2 (cnD2PopStrategy p r)` is a Markov kernel for
`p, r ∈ [0, 1]`. -/
theorem isMarkovKernel_popDependentKernel_cnD2 (n : ℕ) {p r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    IsMarkovKernel (popDependentKernel (cycleGraph n) 2 (cnD2PopStrategy p r)) := by
  refine isMarkovKernel_popDependentKernel (cycleGraph n) 2 fun k _ _ ↦ ?_
  by_cases hk : k = 1 <;> simp [cnD2PopStrategy_def, hk, hp, hr]
private lemma cycleGraph_adj_iff_add_sub {m : ℕ} (u v : Fin (m + 4)) :
    (cycleGraph (m + 4)).Adj u v ↔ v = u + 1 ∨ v = u - 1 := by
  have h : (cycleGraph ((m + 2) + 2)).Adj u v ↔ u - v = 1 ∨ v - u = 1 := cycleGraph_adj
  change (cycleGraph ((m + 2) + 2)).Adj u v ↔ _
  rw [h, sub_eq_iff_eq_add, sub_eq_iff_eq_add, add_comm 1 v, add_comm 1 u, ← sub_eq_iff_eq_add,
    eq_comm (a := u - 1), or_comm]
private lemma cycleGraph_lrwStepProb_add4 {m : ℕ} (α : ℝ) (u v : Fin (m + 4)) :
    lrwStepProb (cycleGraph (m + 4)) α u v =
      if v = u then α else if v = u + 1 ∨ v = u - 1 then (1 - α) / 2 else 0 := by
  have hdeg : (cycleGraph ((m + 1) + 3)).degree u = 2 := cycleGraph_degree_three_le
  change lrwStepProb (cycleGraph ((m + 1) + 3)) α u v = _
  rw [lrwStepProb_of_degree_pos (by omega), hdeg]; norm_num only
  by_cases hvu : v = u
  · simp [hvu]
  · simp only [hvu, ↓reduceIte]; have hadj := cycleGraph_adj_iff_add_sub u v
    by_cases hv : v = u + 1 ∨ v = u - 1 <;> simp [hadj, hv]
private lemma fin1_add4 (m : ℕ) : (1 : Fin (m + 4)) = ⟨1, by omega⟩ := Fin.ext (by simp)
private lemma fin2_add4 (m : ℕ) : (⟨2, by omega⟩ : Fin (m + 4)) = 1 + 1 :=
  Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < m + 4)])
private lemma fin3_add4 (m : ℕ) : (⟨3, by omega⟩ : Fin (m + 4)) = (1 + 1) + 1 :=
  Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 3 < m + 4)])
private lemma fin_add4_ne_self {m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ m + 3) (u : Fin (m + 4)) :
    u + (⟨k, by omega⟩ : Fin (m + 4)) ≠ u := fun h ↦ by
  have hv := congr_arg Fin.val (add_eq_left.mp h); rw [Fin.val_zero] at hv; simp at hv; omega
private lemma fin_add4_sub1_ne_add2 {m : ℕ} (u : Fin (m + 4)) : u - 1 ≠ u + 1 + 1 := fun h ↦ by
  have h' := congr_arg (· + 1) h; rw [sub_add_cancel] at h'
  exact fin_add4_ne_self (k := 3) (by omega) (by omega) u
    (by rw [fin3_add4, ← add_assoc, ← add_assoc, h'.symm])
private lemma fin_add4_add1_ne_sub2 {m : ℕ} (u : Fin (m + 4)) : u + 1 ≠ u - 1 - 1 := fun h ↦
  fin_add4_sub1_ne_add2 (u - 1) (by rw [sub_add_cancel, h.symm])
private lemma sum_cycleGraph_lrwStepProb_mul {m : ℕ} (α : ℝ) (u : Fin (m + 4))
    (g : Fin (m + 4) → ℝ) :
    ∑ v : Fin (m + 4), lrwStepProb (cycleGraph (m + 4)) α u v * g v =
      α * g u + ((1 - α) / 2) * g (u + 1) + ((1 - α) / 2) * g (u - 1) := by
  have h0 : u + 1 ≠ u := by rw [fin1_add4]; exact fin_add4_ne_self (k := 1) (by omega) (by omega) u
  have h1 : u - 1 ≠ u := fun e ↦ h0 ((sub_add_cancel u 1).symm.trans (congrArg (· + 1) e)).symm
  have h2 : u - 1 ≠ u + 1 := fun e ↦ fin_add4_ne_self (k := 2) (by omega) (by omega) (u - 1)
    (by rw [fin2_add4, ← add_assoc, sub_add_cancel, e])
  have hsupp : ∀ v ∈ (Finset.univ : Finset (Fin (m + 4))),
      v ∉ ({u, u + 1, u - 1} : Finset (Fin (m + 4))) →
      lrwStepProb (cycleGraph (m + 4)) α u v * g v = 0 := by
    intro v _ hv; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    rw [cycleGraph_lrwStepProb_add4]; simp [hv.1, hv.2.1, hv.2.2]
  rw [← Finset.sum_subset (Finset.subset_univ _) hsupp, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_singleton]
  · rw [cycleGraph_lrwStepProb_add4 α u u, cycleGraph_lrwStepProb_add4 α u (u + 1),
      cycleGraph_lrwStepProb_add4 α u (u - 1)]; simp [h0, h1, h2]; ring
  · simp [h2.symm]
  · simp [h0.symm, h1.symm]
private lemma sum_cycleGraph_pair_lrw {m : ℕ} (α : ℝ) (u v : Fin (m + 4))
    (g : (Fin 2 → Fin (m + 4)) → ℝ) :
    ∑ y : Fin 2 → Fin (m + 4),
      lrwStepProb (cycleGraph (m + 4)) α u (y 0) *
        lrwStepProb (cycleGraph (m + 4)) α v (y 1) * g y =
      α * (α * g ![u, v] + ((1 - α) / 2) * g ![u, v + 1] + ((1 - α) / 2) * g ![u, v - 1]) +
      ((1 - α) / 2) * (α * g ![u + 1, v] + ((1 - α) / 2) * g ![u + 1, v + 1] +
        ((1 - α) / 2) * g ![u + 1, v - 1]) +
      ((1 - α) / 2) * (α * g ![u - 1, v] + ((1 - α) / 2) * g ![u - 1, v + 1] +
        ((1 - α) / 2) * g ![u - 1, v - 1]) := by
  let e : (Fin 2 → Fin (m + 4)) ≃ Fin (m + 4) × Fin (m + 4) :=
    { toFun := fun y ↦ (y 0, y 1), invFun := fun t ↦ ![t.1, t.2],
      left_inv := fun y ↦ by ext i; fin_cases i <;> rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.sum_equiv e _ (fun t ↦ lrwStepProb (cycleGraph (m + 4)) α u t.1 *
    lrwStepProb (cycleGraph (m + 4)) α v t.2 * g ![t.1, t.2])
    (fun y ↦ by dsimp [e]; congr 1; congr 1; ext i; fin_cases i <;> rfl), Fintype.sum_prod_type]
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_cycleGraph_lrwStepProb_mul]
private lemma popDependentKernel_cnD2_toReal {m : ℕ} {p r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (x y : Fin 2 → Fin (m + 4)) (q0 : Fin 3) :
    (if cnD2State (m + 4) y = q0 then
      (popDependentKernel (cycleGraph (m + 4)) 2 (cnD2PopStrategy p r) x {y}).toReal else 0) =
      lrwStepProb (cycleGraph (m + 4)) (if x 0 = x 1 then r else p) (x 0) (y 0) *
        lrwStepProb (cycleGraph (m + 4)) (if x 0 = x 1 then r else p) (x 1) (y 1) *
        (if cnD2State (m + 4) y = q0 then (1 : ℝ) else 0) := by
  rw [popDependentKernel_toReal_singleton (cycleGraph (m + 4)) 2 (fun j _ _ ↦ by
    by_cases hj : j = 1 <;> simp [cnD2PopStrategy_def, hj, hp, hr]), popDependentProb_cnD2]
  split_ifs <;> ring
private lemma cycleGraph_lump_row0 {m : ℕ} {p r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) {x : Fin 2 → Fin (m + 4)} (hx0 : x 0 = x 1)
    (q' : {q : Fin 3 // q ∉ ({2} : Set (Fin 3))}) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin 2 → Fin (m + 4) ↦ cnD2State (m + 4) y = q'.1),
      (popDependentKernel (cycleGraph (m + 4)) 2 (cnD2PopStrategy p r) x {y}).toReal =
      if q'.1 = 0 then r ^ 2 + (1 - r) ^ 2 / 2 else 2 * r * (1 - r) := by
  rw [Finset.sum_filter]; simp only [popDependentKernel_cnD2_toReal hp hr, hx0, ↓reduceIte]
  rw [sum_cycleGraph_pair_lrw]; set u := x 1; have hadj := cycleGraph_adj_iff_add_sub (m := m)
  have e01 : u ≠ u + 1 := by
    rw [fin1_add4]; exact (fin_add4_ne_self (k := 1) (by omega) (by omega) u).symm
  have e02 : u ≠ u - 1 := fun h ↦ e01 ((sub_add_cancel u 1).symm.trans (congrArg (· + 1) h.symm))
  have e12 : u + 1 ≠ u - 1 := fun h ↦ fin_add4_ne_self (k := 2) (by omega) (by omega) (u - 1)
    (by rw [fin2_add4, ← add_assoc, sub_add_cancel, h])
  have e14 := fin_add4_sub1_ne_add2 u; have e15 := fin_add4_add1_ne_sub2 u
  rcases fin3NeTwo_cases q' with ⟨hq1, _⟩ | ⟨hq1, _⟩
  · simp [hq1, cnD2State_def, hadj, e01, e02, e12, e01.symm, e02.symm, e12.symm, e14, e15]; ring
  · simp [hq1, cnD2State_def, hadj, e01, e02, e12, e01.symm, e02.symm, e12.symm, e14, e15,
      sub_add_cancel, add_sub_cancel_right]; ring
private lemma cycleGraph_lump_row1_step {m : ℕ} {p r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) {x : Fin 2 → Fin (m + 4)} (hx0 : x 0 ≠ x 1)
    (hx1 : (cycleGraph (m + 4)).Adj (x 0) (x 1))
    (q' : {q : Fin 3 // q ∉ ({2} : Set (Fin 3))}) :
    ∃ u : Fin (m + 4),
      ∑ y ∈ Finset.univ.filter (fun y : Fin 2 → Fin (m + 4) ↦ cnD2State (m + 4) y = q'.1),
        (popDependentKernel (cycleGraph (m + 4)) 2 (cnD2PopStrategy p r) x {y}).toReal =
      let v := u + 1
      let f := fun a b : Fin (m + 4) ↦ if cnD2State (m + 4) ![a, b] = q'.1 then (1 : ℝ) else 0
      p * (p * f u v + (1 - p) / 2 * f u (v + 1) + (1 - p) / 2 * f u (v - 1)) +
      (1 - p) / 2 * (p * f (u + 1) v + (1 - p) / 2 * f (u + 1) (v + 1) +
        (1 - p) / 2 * f (u + 1) (v - 1)) +
      (1 - p) / 2 * (p * f (u - 1) v + (1 - p) / 2 * f (u - 1) (v + 1) +
        (1 - p) / 2 * f (u - 1) (v - 1)) := by
  rw [Finset.sum_filter]; simp only [popDependentKernel_cnD2_toReal hp hr, hx0, ↓reduceIte]
  rw [sum_cycleGraph_pair_lrw]
  rcases (cycleGraph_adj_iff_add_sub (x 0) (x 1)).mp hx1 with h10 | h01
  · exact ⟨x 0, by rw [h10]⟩
  · have hx0eq : x 0 = x 1 + 1 := by rw [h01, sub_add_cancel]
    have hcomm : ∀ a b : Fin (m + 4), cnD2State (m + 4) ![a, b] = cnD2State (m + 4) ![b, a] :=
      fun a b ↦ by simp [cnD2State_def, adj_comm, eq_comm]
    refine ⟨x 1, ?_⟩; rw [hx0eq]; simp_rw [hcomm]; ring
private lemma cnD2_lumpable_of_row1 {m : ℕ} {p r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hrow0 : M 0 0 = r ^ 2 + (1 - r) ^ 2 / 2 ∧ M 0 1 = 2 * r * (1 - r))
    (hrow1 : ∀ x : Fin 2 → Fin (m + 4), x 0 ≠ x 1 → (cycleGraph (m + 4)).Adj (x 0) (x 1) →
      ∀ q' : {q : Fin 3 // q ∉ ({2} : Set (Fin 3))},
        ∑ y ∈ Finset.univ.filter (fun y : Fin 2 → Fin (m + 4) ↦ cnD2State (m + 4) y = q'.1),
          (popDependentKernel (cycleGraph (m + 4)) 2 (cnD2PopStrategy p r) x {y}).toReal =
          if q'.1 = 0 then M 1 0 else M 1 1)
    (x : Fin 2 → Fin (m + 4)) (hx : cnD2State (m + 4) x ∉ ({2} : Set (Fin 3)))
    (q' : {q : Fin 3 // q ∉ ({2} : Set (Fin 3))}) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin 2 → Fin (m + 4) ↦ cnD2State (m + 4) y = q'.1),
      (popDependentKernel (cycleGraph (m + 4)) 2 (cnD2PopStrategy p r) x {y}).toReal =
      M (fin3NeTwo (cnD2State (m + 4) x) hx) (fin3NeTwo q'.1 q'.2) := by
  by_cases hx0 : x 0 = x 1
  · have hs0 : cnD2State (m + 4) x = 0 := by simp [cnD2State_def, hx0]
    rw [cycleGraph_lump_row0 hp hr hx0 q',
      show fin3NeTwo (cnD2State (m + 4) x) hx = 0 by ext; simp [fin3NeTwo, hs0]]
    rcases fin3NeTwo_cases q' with ⟨hq1, _⟩ | ⟨hq1, _⟩ <;> simp [hq1, fin3NeTwo, hrow0.1, hrow0.2]
  · by_cases hx1 : (cycleGraph (m + 4)).Adj (x 0) (x 1)
    · have hs1 : cnD2State (m + 4) x = 1 := by simp [cnD2State_def, hx0, hx1]
      rw [hrow1 x hx0 hx1 q',
        show fin3NeTwo (cnD2State (m + 4) x) hx = 1 by ext; simp [fin3NeTwo, hs1]]
      rcases fin3NeTwo_cases q' with ⟨hq1, _⟩ | ⟨hq1, _⟩ <;> simp [hq1, fin3NeTwo]
    · exact absurd (by simp [cnD2State_def, hx0, hx1] : cnD2State (m + 4) x = 2) hx
private theorem cnD2_lumped2x2_meanSetHittingTime_eq {n : ℕ} (hn : 4 ≤ n) {p r : ℝ}
    (hp : p ∈ Set.Ico (0 : ℝ) 1) (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (t1 t2 : ℝ)
    (hlump : ∀ (x : Fin 2 → Fin n) (hx : cnD2State n x ∉ ({2} : Set (Fin 3)))
      (q' : {q : Fin 3 // q ∉ ({2} : Set (Fin 3))}),
      ∑ y ∈ Finset.univ.filter (fun y : Fin 2 → Fin n ↦ cnD2State n y = q'.1),
        (popDependentKernel (cycleGraph n) 2 (cnD2PopStrategy p r) x {y}).toReal =
        M (fin3NeTwo (cnD2State n x) hx) (fin3NeTwo q'.1 q'.2))
    (hexit1 : M 1 0 + M 1 1 < 1) (hexit0 : r = 0 → M 0 0 + M 0 1 < 1)
    (hpos01 : r ≠ 0 → 0 < M 0 1) (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2)
    (hrow : (1 - M).mulVec ![t1, t2] = fun _ ↦ 1) (x : Fin 2 → Fin n) :
    @Kernel.meanSetHittingTime _ _ (popDependentKernel (cycleGraph n) 2 (cnD2PopStrategy p r))
        (isMarkovKernel_popDependentKernel_cnD2 n ⟨hp.1, hp.2.le⟩ ⟨hr.1, hr.2.le⟩)
        {y | IsSociallyDistanced (cycleGraph n) 2 y} x =
      if cnD2State n x = 2 then 0
      else if cnD2State n x = 0 then ENNReal.ofReal t1 else ENNReal.ofReal t2 := by
  have hset : {y : Fin 2 → Fin n | IsSociallyDistanced (cycleGraph n) 2 y} =
      cnD2State n ⁻¹' ({2} : Set (Fin 3)) := by
    ext y; simp [isSociallyDistanced_cycleGraph_two_iff hn]
  rw [hset]; have hmk := isMarkovKernel_popDependentKernel_cnD2 n ⟨hp.1, hp.2.le⟩ ⟨hr.1, hr.2.le⟩
  let B_Q : Matrix {q : Fin 3 // q ∉ ({2} : Set (Fin 3))}
      {q : Fin 3 // q ∉ ({2} : Set (Fin 3))} ℝ := fun a b ↦ M (cnD2Idx a) (cnD2Idx b)
  let t_Q : {q : Fin 3 // q ∉ ({2} : Set (Fin 3))} → ℝ := fun a ↦ if cnD2Idx a = 0 then t1 else t2
  have hexit : ∀ q : {q : Fin 3 // q ∉ ({2} : Set (Fin 3))}, CanExit B_Q q := by
    have hq1 : CanExit B_Q (cnD2Idx.symm 1) := CanExit.direct (by
      simpa [B_Q, Equiv.sum_comp cnD2Idx (fun j ↦ M 1 j), Fin.sum_univ_two] using hexit1)
    intro q; rcases fin3NeTwo_cases q with ⟨_, h0⟩ | ⟨_, h1⟩
    · by_cases hr0 : r = 0
      · exact CanExit.direct (by
          have hs : ∑ q', B_Q q q' = M 0 0 + M 0 1 := by
            calc ∑ q', B_Q q q' = ∑ q', M 0 (cnD2Idx q') :=
                  Finset.sum_congr rfl fun q' _ ↦ by dsimp [B_Q]; rw [show cnD2Idx q = 0 from h0]
              _ = ∑ j : Fin 2, M 0 j := Equiv.sum_comp cnD2Idx (fun j ↦ M 0 j)
              _ = M 0 0 + M 0 1 := Fin.sum_univ_two (f := M 0)
          rw [hs]; exact hexit0 hr0)
      · exact CanExit.step (q' := cnD2Idx.symm 1) (by
          dsimp [B_Q]; rw [show cnD2Idx q = 0 from h0, Equiv.apply_symm_apply]
          exact hpos01 hr0) hq1
    · rw [show q = cnD2Idx.symm 1 by
        apply cnD2Idx.injective; rw [Equiv.apply_symm_apply]; exact h1]
      exact hq1
  have heq : (1 - B_Q).mulVec t_Q = fun _ ↦ 1 := by
    ext q; have hr := congr_fun hrow (cnD2Idx q)
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply] at hr ⊢
    have hcomp : ∑ q', B_Q q q' * t_Q q' = ∑ j : Fin 2, M (cnD2Idx q) j * ![t1, t2] j := by
      refine Eq.trans (Finset.sum_congr rfl fun q' _ ↦ ?_)
        (Equiv.sum_comp cnD2Idx (fun j ↦ M (cnD2Idx q) j * ![t1, t2] j))
      dsimp [B_Q, t_Q]; rcases cnD2Idx q' with ⟨_ | _ | v, hv⟩ <;> simp
    have h1 : (∑ q', ((if q = q' then (1 : ℝ) else 0) - B_Q q q') * t_Q q') =
        t_Q q - ∑ q', B_Q q q' * t_Q q' := by simp [sub_mul, Finset.sum_sub_distrib]
    have h2 : (∑ j : Fin 2, ((if cnD2Idx q = j then (1 : ℝ) else 0) - M (cnD2Idx q) j) *
        ![t1, t2] j) = ![t1, t2] (cnD2Idx q) - ∑ j : Fin 2, M (cnD2Idx q) j * ![t1, t2] j := by
      simp [sub_mul, Finset.sum_sub_distrib]
    have hq : t_Q q = ![t1, t2] (cnD2Idx q) := by
      dsimp [t_Q]; rcases cnD2Idx q with ⟨_ | _ | v, hv⟩ <;> simp
    rw [h1, hcomp, hq, ← h2]; exact hr
  rw [@meanSetHittingTime_eq_of_lumped _ _ _ _ _ _ _ _ hmk (cnD2State n) {2} _ B_Q hlump hexit
    _ (fun q ↦ by dsimp [t_Q]; split_ifs <;> assumption) heq x]
  by_cases hx2 : cnD2State n x = 2
  · simp [hx2]
  · simp only [Set.mem_singleton_iff, hx2, ↓reduceDIte, ↓reduceIte, t_Q, cnD2Idx, fin3NeTwo]
    by_cases hx0 : cnD2State n x = 0 <;> simp [hx0]
end CycleCnStates

/-! ### 2. Section 3.1: The case `n ≥ 5` on `C_n` -/
section CycleCnGe5
/-- Reduced `2 × 2` non-absorbing transition matrix `B` on `C_n` (`n ≥ 5`, `D = 2`). -/
noncomputable def cnGe5Matrix (p r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![r ^ 2 + (1 - r) ^ 2 / 2, 2 * r * (1 - r); p * (1 - p), p ^ 2 + (3 / 4) * (1 - p) ^ 2]
/-- Definitional expansion of `cnGe5Matrix`. -/
theorem cnGe5Matrix_def (p r : ℝ) : cnGe5Matrix p r =
    !![r ^ 2 + (1 - r) ^ 2 / 2, 2 * r * (1 - r); p * (1 - p), p ^ 2 + (3 / 4) * (1 - p) ^ 2] := rfl
private lemma cnGe5_lump_row1 {k : ℕ} {p r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) {x : Fin 2 → Fin (k + 5)} (hx0 : x 0 ≠ x 1)
    (hx1 : (cycleGraph (k + 5)).Adj (x 0) (x 1))
    (q' : {q : Fin 3 // q ∉ ({2} : Set (Fin 3))}) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin 2 → Fin (k + 5) ↦ cnD2State (k + 5) y = q'.1),
      (popDependentKernel (cycleGraph (k + 5)) 2 (cnD2PopStrategy p r) x {y}).toReal =
      if q'.1 = 0 then p * (1 - p) else p ^ 2 + (3 / 4) * (1 - p) ^ 2 := by
  obtain ⟨u, hsum⟩ := cycleGraph_lump_row1_step (m := k + 1) hp hr hx0 hx1 q'
  rw [hsum]; dsimp only; have hadj := cycleGraph_adj_iff_add_sub (m := k + 1)
  have e01 : u ≠ u + 1 := by
    rw [fin1_add4]; exact (fin_add4_ne_self (k := 1) (by omega) (by omega) u).symm
  have e02 : u ≠ u + 1 + 1 := by
    rw [add_assoc (a := u), ← fin2_add4]
    exact (fin_add4_ne_self (k := 2) (by omega) (by omega) u).symm
  have e12 : u + 1 ≠ u + 1 + 1 := by
    rw [fin1_add4]; exact (fin_add4_ne_self (k := 1) (by omega) (by omega) _).symm
  have e20 : u - 1 ≠ u := fun h ↦ e01 ((sub_add_cancel u 1).symm.trans (congrArg (· + 1) h))
  have e21 : u - 1 ≠ u + 1 := fun h ↦ fin_add4_ne_self (k := 2) (by omega) (by omega) (u - 1)
    (by rw [fin2_add4, ← add_assoc, sub_add_cancel, h])
  have e22 := fin_add4_sub1_ne_add2 u; have e15 := fin_add4_add1_ne_sub2 u
  have e25 : u + 1 + 1 ≠ u - 1 - 1 := fun h ↦ by
    have h' := congr_arg (· + 1 + 1) h; rw [sub_add_cancel, sub_add_cancel] at h'
    exact fin_add4_ne_self (m := k + 1) (k := 4) (by omega) (by omega) u
      (by rw [show (⟨4, by omega⟩ : Fin ((k + 1) + 4)) = ((1 + 1) + 1) + 1 from
        Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 4 < (k + 1) + 4)]),
        ← add_assoc, ← add_assoc, ← add_assoc, h'])
  rcases fin3NeTwo_cases q' with ⟨hq1, _⟩ | ⟨hq1, _⟩
  · simp [hq1, cnD2State_def, hadj, add_sub_cancel_right, sub_add_cancel, e01, e02, e12, e20, e21,
      e22, e15, e25, e01.symm, e02.symm, e12.symm, e21.symm, e22.symm]; ring
  · simp [hq1, cnD2State_def, hadj, add_sub_cancel_right, sub_add_cancel, e01, e02, e12, e20, e21,
      e22, e15, e25, e01.symm, e02.symm, e12.symm, e21.symm, e22.symm]; ring
/-- Strong lumpability of `popDependentKernel` onto `cnGe5Matrix p r` for
`n ≥ 5`, `p, r ∈ [0, 1]`. -/
theorem popDependentKernel_cycleGraph_ge5_lumpable {n : ℕ} (hn : 5 ≤ n) {p r : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin 2 → Fin n) (hx : cnD2State n x ∉ ({2} : Set (Fin 3)))
    (q' : {q : Fin 3 // q ∉ ({2} : Set (Fin 3))}) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin 2 → Fin n ↦ cnD2State n y = q'.1),
      (popDependentKernel (cycleGraph n) 2 (cnD2PopStrategy p r) x {y}).toReal =
      cnGe5Matrix p r (fin3NeTwo (cnD2State n x) hx) (fin3NeTwo q'.1 q'.2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  exact cnD2_lumpable_of_row1 (m := k + 1) hp hr (cnGe5Matrix p r) ⟨rfl, rfl⟩
    (fun z hz0 hz1 q ↦ by simp only [cnGe5Matrix_def]; exact cnGe5_lump_row1 hp hr hz0 hz1 q)
    x hx q'
/-- Fundamental matrix `F = (I_2 - B)⁻¹` for two agents on `C_n` (`n ≥ 5`, `D = 2`). -/
noncomputable def cnGe5Fundamental (p r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (1 + 3 * r + p * (7 + 5 * r))) •
    !![2 * (1 + 7 * p) / (1 - r), 16 * r / (1 - p); 8 * p / (1 - r), 4 * (1 + 3 * r) / (1 - p)]
/-- Definitional expansion of `cnGe5Fundamental`. -/
theorem cnGe5Fundamental_def (p r : ℝ) : cnGe5Fundamental p r =
    (1 / (1 + 3 * r + p * (7 + 5 * r))) •
      !![2 * (1 + 7 * p) / (1 - r), 16 * r / (1 - p);
        8 * p / (1 - r), 4 * (1 + 3 * r) / (1 - p)] := rfl
private lemma cnGe5_denom_pos {p r : ℝ} (hp₀ : 0 ≤ p) (hr₀ : 0 ≤ r) :
    0 < 1 + 3 * r + p * (7 + 5 * r) := by nlinarith
/-- Matrix inverse `(1 - cnGe5Matrix p r) * cnGe5Fundamental p r = 1` for `p, r ∈ [0, 1)`. -/
theorem one_sub_cnGe5Matrix_mul_fundamental {p r : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    (1 - cnGe5Matrix p r) * cnGe5Fundamental p r = 1 := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.2.ne'; have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr.2.ne'
  have hα : 1 + 3 * r + p * (7 + 5 * r) ≠ 0 := (cnGe5_denom_pos hp.1 hr.1).ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [cnGe5Matrix_def, cnGe5Fundamental_def, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, smul_eq_mul, ↓reduceIte,
      zero_ne_one, one_ne_zero]; generalize hD : 1 + 3 * r + p * (7 + 5 * r) = D at hα ⊢;
     field_simp [h1p, h1r, hα]; subst D; ring)
/-- Expected absorption time from State 1 (both agents co-located) on `C_n` (`n ≥ 5`, `D = 2`). -/
noncomputable def cnGe5Time1 (p r : ℝ) : ℝ :=
  ((14 * p + 2) / (1 - r) + 16 * r / (1 - p)) / (1 + 3 * r + p * (7 + 5 * r))
/-- Definitional expansion of `cnGe5Time1`. -/
theorem cnGe5Time1_def (p r : ℝ) : cnGe5Time1 p r =
    ((14 * p + 2) / (1 - r) + 16 * r / (1 - p)) / (1 + 3 * r + p * (7 + 5 * r)) := rfl
/-- Expected absorption time from State 2 on `C_n` (`n ≥ 5`, `D = 2`). -/
noncomputable def cnGe5Time2 (p r : ℝ) : ℝ :=
  ((12 * r + 4) / (1 - p) + 8 * p / (1 - r)) / (1 + 3 * r + p * (7 + 5 * r))
/-- Definitional expansion of `cnGe5Time2`. -/
theorem cnGe5Time2_def (p r : ℝ) : cnGe5Time2 p r =
    ((12 * r + 4) / (1 - p) + 8 * p / (1 - r)) / (1 + 3 * r + p * (7 + 5 * r)) := rfl
private lemma one_sub_cnGe5Matrix_mulVec {p r : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    (1 - cnGe5Matrix p r).mulVec ![cnGe5Time1 p r, cnGe5Time2 p r] = fun _ ↦ 1 := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.2.ne'; have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr.2.ne'
  have hα : 1 + 3 * r + p * (7 + 5 * r) ≠ 0 := (cnGe5_denom_pos hp.1 hr.1).ne'
  ext i; fin_cases i <;>
    (simp only [cnGe5Matrix_def, cnGe5Time1_def, cnGe5Time2_def, Matrix.mulVec, dotProduct,
      Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one,
      one_ne_zero]; generalize hD : 1 + 3 * r + p * (7 + 5 * r) = D at hα ⊢;
     field_simp [h1p, h1r, hα]; subst D; ring)
/-- Exact mean absorption time to reach social distancing (`D = 2`) on `cycleGraph n` (`n ≥ 5`)
under `popDependentKernel (cycleGraph n) 2 (cnD2PopStrategy p r)` for all `p, r ∈ [0, 1)`. -/
theorem cnGe5_meanSetHittingTime_eq {n : ℕ} (hn : 5 ≤ n) {p r : ℝ}
    (hp : p ∈ Set.Ico (0 : ℝ) 1) (hr : r ∈ Set.Ico (0 : ℝ) 1) (x : Fin 2 → Fin n) :
    @Kernel.meanSetHittingTime _ _ (popDependentKernel (cycleGraph n) 2 (cnD2PopStrategy p r))
        (isMarkovKernel_popDependentKernel_cnD2 n ⟨hp.1, hp.2.le⟩ ⟨hr.1, hr.2.le⟩)
        {y | IsSociallyDistanced (cycleGraph n) 2 y} x =
      if cnD2State n x = 2 then 0
      else if cnD2State n x = 0 then ENNReal.ofReal (cnGe5Time1 p r)
      else ENNReal.ofReal (cnGe5Time2 p r) := by
  have hp0 := hp.1; have hr0 := hr.1
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2; have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have hd := cnGe5_denom_pos hp0 hr0
  refine cnD2_lumped2x2_meanSetHittingTime_eq (by omega) hp hr (cnGe5Matrix p r)
    (cnGe5Time1 p r) (cnGe5Time2 p r)
    (fun z hz q' ↦
      popDependentKernel_cycleGraph_ge5_lumpable hn ⟨hp0, hp.2.le⟩ ⟨hr0, hr.2.le⟩ z hz q')
    (by simp [cnGe5Matrix_def]; nlinarith) (fun h ↦ by simp [cnGe5Matrix_def, h]; norm_num)
    (fun h ↦ by
      simp only [cnGe5Matrix_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact mul_pos (mul_pos (by norm_num) (lt_of_le_of_ne hr0 h.symm)) h1r)
    (div_nonneg (by positivity) hd.le) (div_nonneg (by positivity) hd.le)
    (one_sub_cnGe5Matrix_mulVec hp hr) x
/-- Pure random walk (`p = r = 0`) absorption time from State 2 on `C_n` (`n ≥ 5`) equals `4`. -/
@[simp] theorem cnGe5Time2_zero_zero : cnGe5Time2 0 0 = 4 := by norm_num [cnGe5Time2_def]
/-- Optimal alone-laziness parameter `p* = (√33 - 5) / 2` on `C_n` (`n ≥ 5`, `D = 2`). -/
noncomputable def cnGe5OptP : ℝ := (Real.sqrt 33 - 5) / 2
/-- Definitional expansion of `cnGe5OptP`. -/
theorem cnGe5OptP_def : cnGe5OptP = (Real.sqrt 33 - 5) / 2 := rfl
/-- `cnGe5OptP` lies in `[0, 1)`. -/
theorem cnGe5OptP_mem_Ico : cnGe5OptP ∈ Set.Ico (0 : ℝ) 1 := by
  have hs : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num); have hnn := Real.sqrt_nonneg 33
  rw [cnGe5OptP_def, Set.mem_Ico]; constructor <;> nlinarith
private lemma cnGe5Time2_num_ge {p r : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    ((Real.sqrt 33 + 15) / 8) * ((1 - p) * (1 - r) * (1 + 3 * r + p * (7 + 5 * r))) ≤
      (12 * r + 4) * (1 - r) + 8 * p * (1 - p) ∧
    (((12 * r + 4) * (1 - r) + 8 * p * (1 - p) =
      ((Real.sqrt 33 + 15) / 8) * ((1 - p) * (1 - r) * (1 + 3 * r + p * (7 + 5 * r)))) ↔
      p = cnGe5OptP ∧ r = 0) := by
  set t := (Real.sqrt 33 + 15) / 8; have hs : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hnn := Real.sqrt_nonneg 33; have hs57 : (57 / 10 : ℝ) < Real.sqrt 33 := by nlinarith
  have hs6 : Real.sqrt 33 < 6 := by nlinarith
  set N := (12 * r + 4) * (1 - r) + 8 * p * (1 - p) -
    t * ((1 - p) * (1 - r) * (1 + 3 * r + p * (7 + 5 * r)))
  have hzero : ∀ q : ℝ, (12 * (0 : ℝ) + 4) * (1 - 0) + 8 * q * (1 - q) -
      t * ((1 - q) * (1 - 0) * (1 + 3 * 0 + q * (7 + 5 * 0))) =
      (7 * t - 8) * (q - cnGe5OptP) ^ 2 := fun q ↦ by
    have hrem : (12 * (0 : ℝ) + 4) * (1 - 0) + 8 * q * (1 - q) -
        t * ((1 - q) * (1 - 0) * (1 + 3 * 0 + q * (7 + 5 * 0))) -
        (7 * t - 8) * (q - cnGe5OptP) ^ 2 =
        ((28 * q - 7 * Real.sqrt 33 + 29) / 32) * (Real.sqrt 33 ^ 2 - 33) := by
      dsimp [t, cnGe5OptP]; ring
    rw [hs, sub_self, mul_zero] at hrem; linear_combination hrem
  have hpos_of_r : r ≠ 0 → 0 < N := fun hr0 ↦ by
    have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
    set A := t * (1 - r) * (7 + 5 * r) - 8; set B := 8 - t * (1 - r) * (6 + 2 * r)
    set C := (1 - r) * (1 + 3 * r) * (4 - t)
    have hquad : N = A * p ^ 2 + B * p + C := by dsimp [N, A, B, C]; ring
    have hC : 0 < C := mul_pos (mul_pos (sub_pos.mpr hr.2) (by linarith)) (by dsimp [t]; linarith)
    by_cases hA : A ≤ 0
    · have hconc : N = (-A) * (p * (1 - p)) + (1 - p) * C + p * (4 * (1 - r) * (1 + 3 * r)) := by
        dsimp [N, A, B, C]; ring
      have h1 : 0 ≤ (-A) * (p * (1 - p)) :=
        mul_nonneg (by linarith) (mul_nonneg hp.1 (sub_nonneg.mpr hp.2.le))
      have h2 : 0 < (1 - p) * C := mul_pos (sub_pos.mpr hp.2) hC
      have h3 : 0 ≤ p * (4 * (1 - r) * (1 + 3 * r)) := mul_nonneg hp.1
        (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hr.2.le)) (by linarith))
      linarith
    · push Not at hA
      by_cases hB : 0 ≤ B
      · linarith [hquad, hC, mul_nonneg hA.le (sq_nonneg p), mul_nonneg hB hp.1]
      · push Not at hB
        have hgt4 : 4 < t * (1 - r) * (3 + r) := by dsimp [B] at hB; linarith
        have hdisc_rem : (4 * A * C - B ^ 2) -
            64 * r * (t * (1 - r) * (3 + r) - (4 - 3 * r ^ 3)) =
            -(1 - r ^ 2) ^ 2 * (Real.sqrt 33 ^ 2 - 33) := by dsimp [A, B, C, t]; ring
        rw [hs, sub_self, mul_zero, sub_eq_zero] at hdisc_rem
        have hr3 : 0 < r ^ 3 := pow_pos hrpos 3
        have hsq : 4 * A * N = (2 * A * p + B) ^ 2 + (4 * A * C - B ^ 2) := by rw [hquad]; ring
        nlinarith [sq_nonneg (2 * A * p + B)]
  refine ⟨?_, ⟨fun heq ↦ ?_, fun ⟨hp0, hr0⟩ ↦ ?_⟩⟩
  · by_cases hr0 : r = 0
    · have hN : N = (7 * t - 8) * (p - cnGe5OptP) ^ 2 := by dsimp [N]; rw [hr0]; exact hzero p
      have : 0 ≤ N := by rw [hN]; exact mul_nonneg (by dsimp [t]; linarith) (sq_nonneg _)
      dsimp [N] at this; linarith
    · linarith [hpos_of_r hr0]
  · have hN0 : N = 0 := by dsimp [N]; linarith
    have hr0 : r = 0 := Classical.byContradiction fun h ↦ absurd hN0 (hpos_of_r h).ne'
    have hN : N = (7 * t - 8) * (p - cnGe5OptP) ^ 2 := by dsimp [N]; rw [hr0]; exact hzero p
    rw [hN0] at hN; exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hN.symm).resolve_left (by dsimp [t]; linarith))), hr0⟩
  · have hN : N = 0 := by dsimp [N]; rw [hp0, hr0, hzero cnGe5OptP]; ring
    dsimp [N] at hN; linarith
/-- Optimal value `cnGe5Time2 cnGe5OptP 0 = (√33 + 15) / 8`. -/
theorem cnGe5Time2_opt : cnGe5Time2 cnGe5OptP 0 = (Real.sqrt 33 + 15) / 8 := by
  have hp := cnGe5OptP_mem_Ico; have h1p : 1 - cnGe5OptP ≠ 0 := sub_ne_zero.mpr hp.2.ne'
  have hden : 1 + 3 * (0 : ℝ) + cnGe5OptP * (7 + 5 * 0) ≠ 0 := (cnGe5_denom_pos hp.1 le_rfl).ne'
  have hnum := (cnGe5Time2_num_ge hp ⟨le_rfl, zero_lt_one⟩).2.mpr ⟨rfl, rfl⟩
  have hrew : cnGe5Time2 cnGe5OptP 0 =
      ((12 * (0 : ℝ) + 4) * (1 - 0) + 8 * cnGe5OptP * (1 - cnGe5OptP)) /
        ((1 - cnGe5OptP) * (1 - 0) * (1 + 3 * (0 : ℝ) + cnGe5OptP * (7 + 5 * 0))) := by
    rw [cnGe5Time2_def]; field_simp
  rw [hrew, hnum]; exact mul_div_cancel_right₀ _ (mul_ne_zero (mul_ne_zero h1p (by norm_num)) hden)
/-- Population-dependent optimality (`Section 3.1`, `name.tex` line 456): on `C_n`
(`n ≥ 5`, `D = 2`) from State 2, `(r*, p*) = (0, (√33 - 5) / 2)` uniquely minimizes
`cnGe5Time2` on `[0, 1)²`. -/
theorem cnGe5_popOptimal_le {p r : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    (Real.sqrt 33 + 15) / 8 ≤ cnGe5Time2 p r ∧
      (cnGe5Time2 p r = (Real.sqrt 33 + 15) / 8 ↔ p = cnGe5OptP ∧ r = 0) := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.2.ne'; have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr.2.ne'
  have hden : 0 < (1 - p) * (1 - r) * (1 + 3 * r + p * (7 + 5 * r)) :=
    mul_pos (mul_pos (sub_pos.mpr hp.2) (sub_pos.mpr hr.2)) (cnGe5_denom_pos hp.1 hr.1)
  have hrew : cnGe5Time2 p r = ((12 * r + 4) * (1 - r) + 8 * p * (1 - p)) /
      ((1 - p) * (1 - r) * (1 + 3 * r + p * (7 + 5 * r))) := by
    rw [cnGe5Time2_def, div_eq_div_iff (cnGe5_denom_pos hp.1 hr.1).ne' hden.ne']
    field_simp [h1p, h1r]
  rw [hrew, le_div_iff₀ hden, div_eq_iff hden.ne']; exact cnGe5Time2_num_ge hp hr
/-- Diagonal specialization `r = p` of `cnGe5Time2` (`name.tex` line 467). -/
theorem cnGe5Time2_diag {p : ℝ} (hp : p ≠ 1) :
    cnGe5Time2 p p = 4 * (1 + 5 * p) / ((1 - p) * (1 + 10 * p + 5 * p ^ 2)) := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm; rw [cnGe5Time2_def]; field_simp; ring
/-- Common lazy random walk optimality (`Section 3.1`, `name.tex` lines 473–477): under `r = p` on
`C_n` (`n ≥ 5`, `D = 2`) from State 2, `p = 1 / 5` uniquely minimizes `cnGe5Time2 p p` on `[0, 1)`
with value `25 / 8`. -/
theorem cnGe5_commonLRW_le {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    25 / 8 ≤ cnGe5Time2 p p ∧ (cnGe5Time2 p p = 25 / 8 ↔ p = 1 / 5) := by
  have hden : 0 < (1 - p) * (1 + 10 * p + 5 * p ^ 2) :=
    mul_pos (sub_pos.mpr hp.2) (by nlinarith [hp.1, sq_nonneg p])
  rw [cnGe5Time2_diag hp.2.ne, le_div_iff₀ hden, div_eq_iff hden.ne']
  have hdiff : 8 * (4 * (1 + 5 * p)) - 25 * ((1 - p) * (1 + 10 * p + 5 * p ^ 2)) =
      (5 * p - 1) ^ 2 * (5 * p + 7) := by ring
  have hpos : 0 < 5 * p + 7 := by linarith [hp.1]
  refine ⟨by nlinarith [sq_nonneg (5 * p - 1)], ⟨fun heq ↦ ?_, fun hp5 ↦ by rw [hp5]; norm_num⟩⟩
  rcases mul_eq_zero.mp (by linarith : (5 * p - 1) ^ 2 * (5 * p + 7) = 0) with h | h
  · linarith [sq_eq_zero_iff.mp h]
  · linarith
end CycleCnGe5
/-! ### 3. Section 3.2: The case `n = 4` (`C_4`) -/
section CycleCn4
/-- Reduced `2 × 2` non-absorbing transition matrix `B` on `C_4` (`D = 2`). -/
noncomputable def cn4Matrix (p r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![r ^ 2 + (1 - r) ^ 2 / 2, 2 * r * (1 - r); p * (1 - p), p ^ 2 + (1 - p) ^ 2]
/-- Definitional expansion of `cn4Matrix`. -/
theorem cn4Matrix_def (p r : ℝ) : cn4Matrix p r =
    !![r ^ 2 + (1 - r) ^ 2 / 2, 2 * r * (1 - r); p * (1 - p), p ^ 2 + (1 - p) ^ 2] := rfl
private lemma cn4_state_eq_iff (a b : Fin 4) :
    (cnD2State 4 ![a, b] = 0 ↔ decide (a = b) = true) ∧
    (cnD2State 4 ![a, b] = 1 ↔ decide (a ≠ b ∧ (b = a + 1 ∨ b = a - 1)) = true) := by
  simp only [cnD2State_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    cycleGraph_adj_iff_add_sub (m := 0)]; fin_cases a <;> fin_cases b <;> decide
private lemma cn4_lump_row1 {p r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {x : Fin 2 → Fin 4} (hx0 : x 0 ≠ x 1) (hx1 : (cycleGraph 4).Adj (x 0) (x 1))
    (q' : {q : Fin 3 // q ∉ ({2} : Set (Fin 3))}) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin 2 → Fin 4 ↦ cnD2State 4 y = q'.1),
      (popDependentKernel (cycleGraph 4) 2 (cnD2PopStrategy p r) x {y}).toReal =
      if q'.1 = 0 then p * (1 - p) else p ^ 2 + (1 - p) ^ 2 := by
  obtain ⟨u, hsum⟩ := cycleGraph_lump_row1_step (m := 0) hp hr hx0 hx1 q'
  rw [hsum]; clear hsum; dsimp only; revert u
  change ∀ u : Fin 4, _; intro u
  rcases fin3NeTwo_cases q' with ⟨hq1, _⟩ | ⟨hq1, _⟩
  · simp only [hq1, ↓reduceIte, (cn4_state_eq_iff _ _).1]
    fin_cases u <;>
      (simp only [decide_eq_true_eq, Fin.ext_iff, Fin.val_add, Fin.val_sub, Fin.val_one']
       norm_num; ring)
  · simp only [hq1, one_ne_zero, ↓reduceIte, (cn4_state_eq_iff _ _).2]
    fin_cases u <;>
      (simp only [decide_eq_true_eq, Fin.ext_iff, Fin.val_add, Fin.val_sub, Fin.val_one']
       norm_num; try rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
       ring)
/-- Strong lumpability of `popDependentKernel` onto `cn4Matrix p r` for `p, r ∈ [0, 1]`. -/
theorem popDependentKernel_cycleGraph_four_lumpable {p r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (x : Fin 2 → Fin 4)
    (hx : cnD2State 4 x ∉ ({2} : Set (Fin 3)))
    (q' : {q : Fin 3 // q ∉ ({2} : Set (Fin 3))}) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin 2 → Fin 4 ↦ cnD2State 4 y = q'.1),
      (popDependentKernel (cycleGraph 4) 2 (cnD2PopStrategy p r) x {y}).toReal =
      cn4Matrix p r (fin3NeTwo (cnD2State 4 x) hx) (fin3NeTwo q'.1 q'.2) :=
  cnD2_lumpable_of_row1 (m := 0) hp hr (cn4Matrix p r) ⟨rfl, rfl⟩
    (fun z hz0 hz1 q ↦ by simp only [cn4Matrix_def]; exact cn4_lump_row1 hp hr hz0 hz1 q)
    x hx q'
/-- Pure random walk (`p = r = 0`) on `C_4` from State 2 never reaches `D = 2`
(`name.tex` line 502). -/
theorem cn4_randomWalk_state2_closed_top {x : Fin 2 → Fin 4} (hx : cnD2State 4 x = 1) :
    @Kernel.meanSetHittingTime _ _ (popDependentKernel (cycleGraph 4) 2 (cnD2PopStrategy 0 0))
        (isMarkovKernel_popDependentKernel_cnD2 4
          (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1) ⟨le_rfl, zero_le_one⟩)
        {y | IsSociallyDistanced (cycleGraph 4) 2 y} x = ⊤ := by
  have hmk := isMarkovKernel_popDependentKernel_cnD2 4
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1) ⟨le_rfl, zero_le_one⟩
  let C : Set (Fin 2 → Fin 4) := {y | cnD2State 4 y = 1}
  refine @meanSetHittingTime_eq_top_of_closed _ _ _ _ _ hmk _ C ?_ ?_ x hx
  · rw [Set.disjoint_left]; intro y hy1 hy2
    have h2 := (isSociallyDistanced_cycleGraph_two_iff (by omega) y).mp hy2
    rw [hy1] at h2; exact absurd h2 (by decide)
  · intro y hy; have hy1 : cnD2State 4 y = 1 := hy
    have hlump := popDependentKernel_cycleGraph_four_lumpable ⟨le_rfl, zero_le_one⟩
      ⟨le_rfl, zero_le_one⟩ y (by rw [hy1]; decide) ⟨1, by decide⟩
    simp only [hy1, cn4Matrix_def, fin3NeTwo, Matrix.of_apply, Matrix.cons_val'] at hlump
    norm_num at hlump
    have hmeas : (popDependentKernel (cycleGraph 4) 2 (cnD2PopStrategy 0 0) y C).toReal = 1 := by
      let s := Finset.univ.filter fun z : Fin 2 → Fin 4 ↦ cnD2State 4 z = 1
      have hC : C = ⋃ z ∈ s, ({z} : Set (Fin 2 → Fin 4)) := by ext z; simp [C, s]
      rw [hC, measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun a _ ↦ MeasurableSet.singleton a), ENNReal.toReal_sum (fun a _ ↦ measure_ne_top _ _)]
      exact hlump
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ C), hmeas, ENNReal.ofReal_one]
/-- Expected absorption time from State 1 on `C_4` (`D = 2`). -/
noncomputable def cn4Time1 (p r : ℝ) : ℝ :=
  2 * (p * (1 - p) + r * (1 - r)) / (p * (1 - p) * (1 - r) * (1 + r))
/-- Definitional expansion of `cn4Time1`. -/
theorem cn4Time1_def (p r : ℝ) :
    cn4Time1 p r = 2 * (p * (1 - p) + r * (1 - r)) / (p * (1 - p) * (1 - r) * (1 + r)) := rfl
/-- Expected absorption time from State 2 on `C_4` (`D = 2`). -/
noncomputable def cn4Time2 (p r : ℝ) : ℝ :=
  (2 * p * (1 - p) + 1 + 2 * r - 3 * r ^ 2) / (2 * p * (1 - p) * (1 - r) * (1 + r))
/-- Definitional expansion of `cn4Time2`. -/
theorem cn4Time2_def (p r : ℝ) : cn4Time2 p r =
    (2 * p * (1 - p) + 1 + 2 * r - 3 * r ^ 2) / (2 * p * (1 - p) * (1 - r) * (1 + r)) := rfl
private lemma one_sub_cn4Matrix_mulVec {p r : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    (1 - cn4Matrix p r).mulVec ![cn4Time1 p r, cn4Time2 p r] = fun _ ↦ 1 := by
  have hp0 : p ≠ 0 := hp.1.ne'; have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.2.ne'
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr.2.ne'; have h1pr : 1 + r ≠ 0 := by linarith [hr.1]
  ext i; fin_cases i <;>
    (simp only [cn4Matrix_def, cn4Time1_def, cn4Time2_def, Matrix.mulVec, dotProduct,
      Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one,
      one_ne_zero]; field_simp [hp0, h1p, h1r, h1pr]; ring)
/-- Exact mean absorption time to social distancing (`D = 2`) on `cycleGraph 4`. -/
theorem cn4_meanSetHittingTime_eq {p r : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) (x : Fin 2 → Fin 4) :
    @Kernel.meanSetHittingTime _ _ (popDependentKernel (cycleGraph 4) 2 (cnD2PopStrategy p r))
        (isMarkovKernel_popDependentKernel_cnD2 4 ⟨hp.1.le, hp.2.le⟩ ⟨hr.1, hr.2.le⟩)
        {y | IsSociallyDistanced (cycleGraph 4) 2 y} x =
      if cnD2State 4 x = 2 then 0
      else if cnD2State 4 x = 0 then ENNReal.ofReal (cn4Time1 p r)
      else ENNReal.ofReal (cn4Time2 p r) := by
  have hp0 := hp.1; have hr0 := hr.1
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2; have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have hden : 0 < p * (1 - p) * (1 - r) * (1 + r) := by positivity
  refine cnD2_lumped2x2_meanSetHittingTime_eq (le_refl 4) ⟨hp0.le, hp.2⟩ hr (cn4Matrix p r)
    (cn4Time1 p r) (cn4Time2 p r)
    (fun z hz q' ↦
      popDependentKernel_cycleGraph_four_lumpable ⟨hp0.le, hp.2.le⟩ ⟨hr0, hr.2.le⟩ z hz q')
    (by simp [cn4Matrix_def]; nlinarith) (fun h ↦ by simp [cn4Matrix_def, h]; norm_num)
    (fun h ↦ by
      simp only [cn4Matrix_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact mul_pos (mul_pos (by norm_num) (lt_of_le_of_ne hr0 h.symm)) h1r)
    (div_nonneg (by positivity) hden.le) (div_nonneg (by nlinarith [hr.2]) (by positivity))
    (one_sub_cn4Matrix_mulVec hp hr) x
/-- Optimal values on `C_4`: `cn4Time1 (1 / 2) 0 = 2` and `cn4Time2 (1 / 2) 0 = 3`. -/
theorem cn4Time1_half_zero : cn4Time1 (1 / 2) 0 = 2 := by norm_num [cn4Time1_def]
theorem cn4Time2_half_zero : cn4Time2 (1 / 2) 0 = 3 := by norm_num [cn4Time2_def]
/-- Population-dependent optimality on `C_4` from State 1 (`name.tex` line 496). -/
theorem cn4_popOptimal_time1_le {p r : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    2 ≤ cn4Time1 p r ∧ (cn4Time1 p r = 2 ↔ r = 0) := by
  have hp0 := hp.1; have hr0 := hr.1
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2; have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have hden : 0 < p * (1 - p) * (1 - r) * (1 + r) := by positivity
  rw [cn4Time1_def, le_div_iff₀ hden, div_eq_iff hden.ne']
  have hdiff : 2 * (p * (1 - p) + r * (1 - r)) - 2 * (p * (1 - p) * (1 - r) * (1 + r)) =
      2 * r * (1 - r + p * (1 - p) * r) := by ring
  have hpos : 0 < 1 - r + p * (1 - p) * r := by
    nlinarith [mul_nonneg (mul_nonneg hp0.le h1p.le) hr0]
  refine ⟨by nlinarith, ⟨fun heq ↦ ?_, fun h0 ↦ by rw [h0]; ring⟩⟩
  rcases mul_eq_zero.mp (by linarith : 2 * r * (1 - r + p * (1 - p) * r) = 0) with h | h <;>
    linarith
/-- Population-dependent optimality on `C_4` from State 2 (`name.tex` line 497). -/
theorem cn4_popOptimal_time2_le {p r : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    3 ≤ cn4Time2 p r ∧ (cn4Time2 p r = 3 ↔ r = 0 ∧ p = 1 / 2) := by
  have hp0 := hp.1; have hr0 := hr.1
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2; have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have hden : 0 < 2 * p * (1 - p) * (1 - r) * (1 + r) := by positivity
  rw [cn4Time2_def, le_div_iff₀ hden, div_eq_iff hden.ne']
  have hdiff : (2 * p * (1 - p) + 1 + 2 * r - 3 * r ^ 2) -
      3 * (2 * p * (1 - p) * (1 - r) * (1 + r)) =
      (1 - 2 * p) ^ 2 * (1 - (3 / 2) * r ^ 2) + (1 / 2) * r ^ 2 + 2 * r * (1 - r) := by ring
  have hu2 : (1 - 2 * p) ^ 2 < 1 := by nlinarith
  have hbr : 0 ≤ (1 - 2 * p) ^ 2 * (1 - (3 / 2) * r ^ 2) + (1 / 2) * r ^ 2 := by
    by_cases hr23 : 3 * r ^ 2 ≤ 2
    · have hle : 0 ≤ 1 - (3 / 2) * r ^ 2 := by linarith
      nlinarith [sq_nonneg (1 - 2 * p), sq_nonneg r]
    · have hneg : 1 - (3 / 2) * r ^ 2 < 0 := by linarith
      have hr1 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
      nlinarith [mul_neg_of_pos_of_neg (by linarith : 0 < 1 - (1 - 2 * p) ^ 2) hneg]
  have hrr : 0 ≤ 2 * r * (1 - r) := by positivity
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun ⟨h0, hp2⟩ ↦ by rw [h0, hp2]; norm_num⟩⟩
  have h0 : (1 - 2 * p) ^ 2 * (1 - (3 / 2) * r ^ 2) + (1 / 2) * r ^ 2 + 2 * r * (1 - r) = 0 := by
    linarith
  have hr_eq : r = 0 := by
    rcases mul_eq_zero.mp (by linarith : 2 * r * (1 - r) = 0) with h | h <;> linarith
  have hsq0 : (1 - 2 * p) ^ 2 = 0 := by rw [hr_eq] at h0; linarith
  exact ⟨hr_eq, by linarith [sq_eq_zero_iff.mp hsq0]⟩
/-- Diagonal specialization `r = p` of `cn4Time1` (`name.tex` line 500). -/
theorem cn4Time1_diag {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) : cn4Time1 p p = 4 / (1 - p ^ 2) := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
  rw [cn4Time1_def, show 1 - p ^ 2 = (1 - p) * (1 + p) by ring]; field_simp [hp0, h1p]; ring
/-- On `C_4` under common LRW (`r = p`, `p ∈ (0, 1)`), State 1 absorption time exceeds `4`. -/
theorem cn4_commonLRW_state1_le {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) : 4 < cn4Time1 p p := by
  rw [cn4Time1_diag hp.1.ne' hp.2.ne, lt_div_iff₀ (by nlinarith [hp.1, hp.2])]; nlinarith [hp.1]
/-- Unique common-LRW minimizer `p*` on `C_4` from State 2 (`name.tex` line 507). -/
noncomputable def cn4CommonOptP : ℝ :=
  (1 / 10) * (-1 + Real.rpow (49 - 20 * Real.sqrt 6) (1 / 3 : ℝ) +
    Real.rpow (49 + 20 * Real.sqrt 6) (1 / 3 : ℝ))
/-- Definitional expansion of `cn4CommonOptP`. -/
theorem cn4CommonOptP_def : cn4CommonOptP =
    (1 / 10) * (-1 + Real.rpow (49 - 20 * Real.sqrt 6) (1 / 3 : ℝ) +
      Real.rpow (49 + 20 * Real.sqrt 6) (1 / 3 : ℝ)) := rfl
/-- `cn4CommonOptP` satisfies the depressed cubic `10 * p ^ 3 + 3 * p ^ 2 - 1 = 0`. -/
theorem cn4CommonOptP_cubic : 10 * cn4CommonOptP ^ 3 + 3 * cn4CommonOptP ^ 2 - 1 = 0 := by
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hb1 : 0 ≤ 49 - 20 * Real.sqrt 6 := by nlinarith [Real.sqrt_nonneg 6]
  have hb2 : 0 ≤ 49 + 20 * Real.sqrt 6 := by nlinarith [Real.sqrt_nonneg 6]
  set u := Real.rpow (49 - 20 * Real.sqrt 6) (1 / 3 : ℝ)
  set v := Real.rpow (49 + 20 * Real.sqrt 6) (1 / 3 : ℝ)
  have hu3 : u ^ 3 = 49 - 20 * Real.sqrt 6 := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hb1]; norm_num
  have hv3 : v ^ 3 = 49 + 20 * Real.sqrt 6 := by
    dsimp [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul hb2]; norm_num
  have huv : u * v = 1 := (Odd.strictMono_pow (by decide : Odd 3)).injective
    (by rw [mul_pow, hu3, hv3]; linear_combination (-400 : ℝ) * hs6)
  have hsum : (u + v) ^ 3 = 98 + 3 * (u + v) := by
    linear_combination hu3 + hv3 + (3 * (u + v)) * huv
  rw [cn4CommonOptP_def]
  change 10 * ((1 / 10) * (-1 + u + v)) ^ 3 + 3 * ((1 / 10) * (-1 + u + v)) ^ 2 - 1 = 0
  linear_combination (1 / 100 : ℝ) * hsum
/-- `cn4CommonOptP` lies in `(0, 1)`. -/
theorem cn4CommonOptP_mem_Ioo : cn4CommonOptP ∈ Set.Ioo (0 : ℝ) 1 := by
  have hcub := cn4CommonOptP_cubic; rw [Set.mem_Ioo]; refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle; by_cases hm : -3 / 10 ≤ cn4CommonOptP
    · nlinarith [sq_nonneg cn4CommonOptP]
    · have : cn4CommonOptP ^ 2 * (10 * cn4CommonOptP + 3) < 0 :=
        mul_neg_of_pos_of_neg (by nlinarith) (by linarith); linarith
  · by_contra hge; push Not at hge; nlinarith [sq_nonneg cn4CommonOptP]
/-- Common LRW optimality on `C_4` from State 2 (`name.tex` lines 505–509). -/
theorem cn4_commonLRW_state2_le {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    cn4Time2 cn4CommonOptP cn4CommonOptP ≤ cn4Time2 p p ∧
      (cn4Time2 p p = cn4Time2 cn4CommonOptP cn4CommonOptP ↔ p = cn4CommonOptP) := by
  have hp₀ := cn4CommonOptP_mem_Ioo
  have hdiag : ∀ q : ℝ, q ≠ 0 → q ≠ 1 → cn4Time2 q q = (1 + 5 * q) / (2 * q * (1 - q ^ 2)) :=
    fun q hq0 hq1 ↦ by
      have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
      rw [cn4Time2_def, show 1 - q ^ 2 = (1 - q) * (1 + q) by ring]; field_simp [hq0, h1q]; ring
  have hd1 : 0 < 2 * p * (1 - p ^ 2) := by nlinarith [hp.1, hp.2]
  have hd0 : 0 < 2 * cn4CommonOptP * (1 - cn4CommonOptP ^ 2) := by nlinarith [hp₀.1, hp₀.2]
  rw [hdiag cn4CommonOptP hp₀.1.ne' hp₀.2.ne, hdiag p hp.1.ne' hp.2.ne,
    div_le_div_iff₀ hd0 hd1, div_eq_div_iff hd1.ne' hd0.ne']
  have hid : (1 + 5 * p) * (2 * cn4CommonOptP * (1 - cn4CommonOptP ^ 2)) -
      (1 + 5 * cn4CommonOptP) * (2 * p * (1 - p ^ 2)) =
      2 * (p - cn4CommonOptP) ^ 2 *
        (5 * p * cn4CommonOptP + p + 10 * cn4CommonOptP ^ 2 + 2 * cn4CommonOptP) := by
    linear_combination (2 * (p - cn4CommonOptP)) * cn4CommonOptP_cubic
  have hpos : 0 < 5 * p * cn4CommonOptP + p + 10 * cn4CommonOptP ^ 2 + 2 * cn4CommonOptP := by
    nlinarith [hp.1, hp₀.1, sq_nonneg cn4CommonOptP]
  refine ⟨by nlinarith [sq_nonneg (p - cn4CommonOptP)], ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
  have h0 : 2 * (p - cn4CommonOptP) ^ 2 *
      (5 * p * cn4CommonOptP + p + 10 * cn4CommonOptP ^ 2 + 2 * cn4CommonOptP) = 0 := by linarith
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))
end CycleCn4
end Papers.arxiv_2111_05958
