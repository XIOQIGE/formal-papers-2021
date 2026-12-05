module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cem M. Unsal, A. Yavuz Oruc, "Faster
   Quantum Concentration via Grover's Search", arXiv:2103.09818,
   https://arxiv.org/abs/2103.09818. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_09818.RegularCaseA
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith

/-!
# Regular Fat-and-Slim Concentrator Routing: Case (b) and Algorithm 3

This module completes Algorithm 3 (`\label{alg:classicalRegular}`, `main.tex:426-463, 526-575`) of
Cem M. Unsal and A. Yavuz Oruc, *Faster Quantum Concentration via Grover's Search*
(`arXiv:2103.09818`), formalizing:

- the prefix-sum section-reindexing permutation `d` (`main.tex:445-452`),
- Case (b) routing (`main.tex:444-460, 555-575`), which uses strictly non-diagonal crosspoints,
- the `O(m)` routing backend shared by Algorithm 3 and Algorithm 6 (`main.tex:382-386, 426-463,
  719-769`),
- the full classical Algorithm 3 running in `O(n)` (`≤ 4 * (p * m)`) steps, and
- the theorem that `regularFSCrossbar p m` is a full `(p * m, m)`-concentrator for `p ≥ 3, p ∣ m`.

## Main definitions

- `Papers.arxiv_2103_09818.reindexPerm`: prefix-sum permutation `d : Equiv.Perm (Fin p)`
  placing heavy sections (`a j = true`) before light sections (`a j = false`).
- `Papers.arxiv_2103_09818.routeRegularCaseB`: Case (b) routing of Algorithm 3.
- `Papers.arxiv_2103_09818.routeRegularFromLists`: Case (a)/(b) dispatcher on section lists.
- `Papers.arxiv_2103_09818.routeRegularFromActiveSet`: `O(m)` completion + bucketing + routing
  from any active-input set of size `≤ m` (shared by Algorithms 3 and 6).
- `Papers.arxiv_2103_09818.classicalRegularFSRoute`: Algorithm 3 end-to-end.

## Main results

- `Papers.arxiv_2103_09818.routeRegularCaseB_spec`: correctness, strictly non-diagonal edge
  property, and `≤ p + m` step bound for Case (b).
- `Papers.arxiv_2103_09818.routeRegularFromActiveSet_spec`: correctness and `≤ p + 7 * m` step
  bound (`O(m)`).
- `Papers.arxiv_2103_09818.classicalRegularFSRoute_spec`: Algorithm 3 validity and `O(n)` step
  bound (`≤ p * m + p + 7 * m`, hence `≤ 4 * (p * m)` for `1 ≤ m`).
- `Papers.arxiv_2103_09818.regularFSCrossbar_isFullConcentrator`: `regularFSCrossbar p m` is a
  full `(p * m, m)`-concentrator for `p ≥ 3` and `p ∣ m`.
-/

public section

namespace Papers.arxiv_2103_09818

open Finset

/-! ### Prefix-sum reindexing permutation (`main.tex:445-452`) -/

private def rTotalCount {p : ℕ} (a : Fin p → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin p ↦ a j = true).card

private def rPrefixCount {p : ℕ} (a : Fin p → Bool) (j : Fin p) : ℕ :=
  (Finset.univ.filter fun i : Fin p ↦ i.val < j.val ∧ a i = true).card

private def sPrefixCount {p : ℕ} (a : Fin p → Bool) (j : Fin p) : ℕ :=
  (Finset.univ.filter fun i : Fin p ↦ i.val < j.val ∧ a i = false).card

private def reindexVal {p : ℕ} (a : Fin p → Bool) (j : Fin p) : ℕ :=
  if a j = true then rPrefixCount a j else rTotalCount a + sPrefixCount a j

private theorem rPrefixCount_lt {p : ℕ} (a : Fin p → Bool) {j : Fin p} (hj : a j = true) :
    rPrefixCount a j < rTotalCount a := by
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, by simp⟩
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.2

private theorem sPrefixCount_lt {p : ℕ} (a : Fin p → Bool) {j : Fin p} (hj : a j = false) :
    sPrefixCount a j < (Finset.univ.filter fun i : Fin p ↦ a i = false).card := by
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, by simp⟩
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.2

private theorem reindexVal_lt {p : ℕ} (a : Fin p → Bool) (j : Fin p) :
    reindexVal a j < p := by
  unfold reindexVal
  by_cases hj : a j = true
  · simp only [hj, ↓reduceIte]
    have h1 := rPrefixCount_lt a hj
    have h2 : rTotalCount a ≤ p := by
      calc rTotalCount a ≤ (Finset.univ : Finset (Fin p)).card :=
            Finset.card_filter_le _ _
        _ = p := Fintype.card_fin p
    omega
  · have hfalse : a j = false := Bool.eq_false_iff.mpr hj
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    have h1 := sPrefixCount_lt a hfalse
    have hsum : rTotalCount a + (Finset.univ.filter fun i : Fin p ↦ a i = false).card = p := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin p)))
        (fun i ↦ a i = true)
      have hEq : (Finset.univ.filter fun i : Fin p ↦ ¬a i = true) =
          Finset.univ.filter fun i : Fin p ↦ a i = false := by
        ext i; simp
      rw [hEq, Finset.card_univ, Fintype.card_fin] at h
      exact h
    omega

private def reindexFun {p : ℕ} (a : Fin p → Bool) (j : Fin p) : Fin p :=
  ⟨reindexVal a j, reindexVal_lt a j⟩

private theorem reindexFun_injective {p : ℕ} (a : Fin p → Bool) :
    Function.Injective (reindexFun a) := by
  intro j₁ j₂ heq
  have hval : reindexVal a j₁ = reindexVal a j₂ := congrArg Fin.val heq
  unfold reindexVal at hval
  by_cases h1 : a j₁ = true <;> by_cases h2 : a j₂ = true
  · simp only [h1, h2, ↓reduceIte] at hval
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hcard : rPrefixCount a j₁ < rPrefixCount a j₂ := by
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hlt, h1⟩, by simp⟩
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact ⟨lt_trans hi.1 hlt, hi.2⟩
      omega
    · have hcard : rPrefixCount a j₂ < rPrefixCount a j₁ := by
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hgt, h2⟩, by simp⟩
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact ⟨lt_trans hi.1 hgt, hi.2⟩
      omega
  · have hf2 : a j₂ = false := Bool.eq_false_iff.mpr h2
    simp only [h1, hf2, Bool.false_eq_true, ↓reduceIte] at hval
    have := rPrefixCount_lt a h1
    omega
  · have hf1 : a j₁ = false := Bool.eq_false_iff.mpr h1
    simp only [hf1, h2, Bool.false_eq_true, ↓reduceIte] at hval
    have := rPrefixCount_lt a h2
    omega
  · have hf1 : a j₁ = false := Bool.eq_false_iff.mpr h1
    have hf2 : a j₂ = false := Bool.eq_false_iff.mpr h2
    simp only [hf1, hf2, Bool.false_eq_true, ↓reduceIte] at hval
    have hs : sPrefixCount a j₁ = sPrefixCount a j₂ := by omega
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hcard : sPrefixCount a j₁ < sPrefixCount a j₂ := by
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hlt, hf1⟩, by simp⟩
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact ⟨lt_trans hi.1 hlt, hi.2⟩
      omega
    · have hcard : sPrefixCount a j₂ < sPrefixCount a j₁ := by
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hgt, hf2⟩, by simp⟩
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact ⟨lt_trans hi.1 hgt, hi.2⟩
      omega

/-- **Prefix-sum reindexing permutation `d`** of Algorithm 3 Case (b) (`main.tex:445-452`):
maps sections with `a j = true` (`|R_j| ≥ m / p`) to `{0, ..., r_p - 1}` and sections with
`a j = false` (`|R_j| < m / p`) to `{r_p, ..., p - 1}`. -/
noncomputable def reindexPerm {p : ℕ} (a : Fin p → Bool) : Equiv.Perm (Fin p) :=
  Equiv.ofBijective (reindexFun a)
    ((Fintype.bijective_iff_injective_and_card (reindexFun a)).mpr
      ⟨reindexFun_injective a, rfl⟩)

theorem reindexPerm_lt_iff {p : ℕ} (a : Fin p → Bool) (j : Fin p) :
    (reindexPerm a j).val < (Finset.univ.filter fun i : Fin p ↦ a i = true).card ↔
      a j = true := by
  change reindexVal a j < rTotalCount a ↔ a j = true
  unfold reindexVal
  by_cases hj : a j = true
  · simp [hj, rPrefixCount_lt a hj]
  · have hfalse : a j = false := Bool.eq_false_iff.mpr hj
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, iff_false]
    omega

theorem reindexPerm_symm_eq_true_iff {p : ℕ} (a : Fin p → Bool) (t : Fin p) :
    a ((reindexPerm a).symm t) = true ↔
      t.val < (Finset.univ.filter fun i : Fin p ↦ a i = true).card := by
  have h := reindexPerm_lt_iff a ((reindexPerm a).symm t)
  simpa using h.symm

/-! ### Block-indexing lemmas for `List.flatMap` -/

private theorem getElem_flatMap_const_length {α β : Type*} (l : List α) (f : α → List β)
    (b : ℕ) (hb : 0 < b) (hlen : ∀ a ∈ l, (f a).length = b) (t : ℕ)
    (ht : t < (l.flatMap f).length) :
    ∃ (hdiv : t / b < l.length), (l.flatMap f)[t] ∈ f (l[t / b]'hdiv) := by
  induction l generalizing t with
  | nil => simp at ht
  | cons a l ih =>
    have ha : (f a).length = b := hlen a (by simp)
    have hlen' : ∀ x ∈ l, (f x).length = b := fun x hx ↦ hlen x (by simp [hx])
    simp only [List.flatMap_cons] at ht ⊢
    by_cases htb : t < b
    · have hdiv0 : t / b = 0 := Nat.div_eq_of_lt htb
      have hdiv_lt : t / b < (a :: l).length := by rw [hdiv0]; simp
      refine ⟨hdiv_lt, ?_⟩
      rw [List.getElem_append_left (by omega)]
      simp only [hdiv0, List.getElem_cons_zero]
      exact List.getElem_mem _
    · have hsub : t - b < (l.flatMap f).length := by
        rw [List.length_append, ha] at ht; omega
      rcases ih hlen' (t - b) hsub with ⟨hdiv', hmem'⟩
      have hdiv_eq : t / b = (t - b) / b + 1 := by
        have h1 : t = (t - b) + b := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_div_right _ hb]
      have hdiv_lt : t / b < (a :: l).length := by
        rw [hdiv_eq, List.length_cons]; omega
      refine ⟨hdiv_lt, ?_⟩
      rw [List.getElem_append_right (by omega)]
      have hidx : t - (f a).length = t - b := by rw [ha]
      have hget : (l.flatMap f)[t - (f a).length]'(by rw [ha]; exact hsub) =
          (l.flatMap f)[t - b]'hsub := by
        congr 1
      rw [hget]
      have hlget : (a :: l)[t / b]'hdiv_lt = l[(t - b) / b]'hdiv' := by
        simp [hdiv_eq]
      rw [hlget]
      exact hmem'

private theorem getElem_flatMap_lt_bound {α β : Type*} (l : List α) (f : α → List β)
    (b : ℕ) (hlt : ∀ a ∈ l, (f a).length < b) (t : ℕ)
    (ht : t < (l.flatMap f).length) :
    ∃ q : ℕ, ∃ hq : q < l.length, (l.flatMap f)[t] ∈ f (l[q]'hq) ∧ t < (q + 1) * b := by
  induction l generalizing t with
  | nil => simp at ht
  | cons a l ih =>
    have ha : (f a).length < b := hlt a (by simp)
    have hlt' : ∀ x ∈ l, (f x).length < b := fun x hx ↦ hlt x (by simp [hx])
    simp only [List.flatMap_cons] at ht ⊢
    by_cases hta : t < (f a).length
    · refine ⟨0, by simp, ?_, by omega⟩
      rw [List.getElem_append_left hta]
      simp [List.getElem_mem]
    · have hsub : t - (f a).length < (l.flatMap f).length := by
        rw [List.length_append] at ht; omega
      rcases ih hlt' (t - (f a).length) hsub with ⟨q', hq', hmem', hbd'⟩
      refine ⟨q' + 1, by simp [hq'], ?_, ?_⟩
      · rw [List.getElem_append_right (by omega)]
        simpa using hmem'
      · have hmul : (q' + 1 + 1) * b = b + (q' + 1) * b := by ring
        omega

private theorem length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (b : ℕ)
    (hlen : ∀ a ∈ l, (f a).length = b) :
    (l.flatMap f).length = l.length * b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, hlen a (by simp),
      ih (fun x hx ↦ hlen x (by simp [hx])), List.length_cons]
    ring

/-! ### Case (b) of Algorithm 3 (`main.tex:444-460`) -/

/-- **Case (b) of Algorithm 3** (`main.tex:444-460`, lines 17–32): routes `m` active inputs when
every section satisfies `(R j).length ≤ m - m / p`. Every edge produced is strictly non-diagonal
(`main.tex:558`). -/
noncomputable def routeRegularCaseB {p m : ℕ} (hp : 3 ≤ p) (R : Fin p → List (Fin m)) :
    Finset (Fin (p * m) × Fin m) × ℕ :=
  let b := m / p
  let a : Fin p → Bool := fun j ↦ decide (b ≤ (R j).length)
  let rTotal := (Finset.univ.filter fun j : Fin p ↦ a j = true).card
  if hr : 1 ≤ rTotal then
    have hr_le : rTotal ≤ p := by
      calc rTotal ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_filter_le _ _
        _ = p := Fintype.card_fin p
    let d := reindexPerm a
    let R' : Fin p → List (Fin m) := fun j ↦ R (d.symm j)
    let U' : Fin p → List (Fin m) := fun j ↦ outputBlockList p m (d.symm j)
    -- Loop `1 ≤ j < rTotal`: pair `P'_j = (R' j).take b` with `U'_{j - 1}`.
    let loopInputs : List (Fin (p * m)) :=
      (List.finRange (rTotal - 1)).flatMap fun k ↦
        let j : Fin p := ⟨k.val + 1, by omega⟩
        ((R' j).take b).map fun x ↦ regularInput p m (d.symm j) x
    let loopOutputs : List (Fin m) :=
      (List.finRange (rTotal - 1)).flatMap fun k ↦ U' ⟨k.val, by omega⟩
    let M_loop : List (Fin (p * m) × Fin m) := loopInputs.zip loopOutputs
    -- Tail: zip `R'_{rTotal..p-1} ++ R'_0 ++ Q'_{1..rTotal-1}` with `U'_{rTotal-1..p-1}`.
    let hiIdx : List (Fin p) :=
      (List.finRange (p - rTotal)).map fun k ↦ ⟨rTotal + k.val, by omega⟩
    let midIdx : List (Fin p) :=
      (List.finRange (rTotal - 1)).map fun k ↦ ⟨k.val + 1, by omega⟩
    let outRemIdx : List (Fin p) :=
      (List.finRange (p - (rTotal - 1))).map fun k ↦ ⟨(rTotal - 1) + k.val, by omega⟩
    let hiPairs : List (Fin p × Fin m) :=
      hiIdx.flatMap fun j ↦ (R' j).map fun x ↦ (j, x)
    let zeroPairs : List (Fin p × Fin m) :=
      (R' ⟨0, by omega⟩).map fun x ↦ (⟨0, by omega⟩, x)
    let midRemPairs : List (Fin p × Fin m) :=
      midIdx.flatMap fun j ↦ ((R' j).drop b).map fun x ↦ (j, x)
    let tailPairs : List (Fin p × Fin m) := hiPairs ++ zeroPairs ++ midRemPairs
    let outRem : List (Fin m) := outRemIdx.flatMap U'
    let M_tail : List (Fin (p * m) × Fin m) :=
      (tailPairs.map fun jx ↦ regularInput p m (d.symm jx.1) jx.2).zip outRem
    let steps : ℕ := p + loopInputs.length + tailPairs.length
    (M_loop.toFinset ∪ M_tail.toFinset, steps)
  else
    (∅, p)

/-- Correctness, strictly non-diagonal property, and `O(m)` step bound (`≤ p + m`) of Case (b)
(`main.tex:444-460, 555-575`). -/
theorem routeRegularCaseB_spec {p m : ℕ} (hp : 3 ≤ p) (hpm : p ∣ m) (R : Fin p → List (Fin m))
    (hnodup : ∀ j, (R j).Nodup) (hsum : ∑ j : Fin p, (R j).length = m)
    (hlight : ∀ j : Fin p, (R j).length ≤ m - m / p) :
    (regularFSCrossbar p m).IsValidMatching (regularListInputs R) (routeRegularCaseB hp R).1 ∧
    (∀ e ∈ (routeRegularCaseB hp R).1,
      e.2.val / (m / p) ≠ e.1.val / m) ∧
    (routeRegularCaseB hp R).2 ≤ p + m := by
  classical
  have hp0 : 0 < p := by omega
  rcases hpm with ⟨b, rfl⟩
  have hb_eq : p * b / p = b := Nat.mul_div_cancel_left b hp0
  have hpm' : p ∣ p * b := ⟨b, rfl⟩
  let a : Fin p → Bool := fun j ↦ decide (p * b / p ≤ (R j).length)
  let rTotal := (Finset.univ.filter fun j : Fin p ↦ a j = true).card
  have hr : 1 ≤ rTotal := by
    by_contra h0
    have hzero : rTotal = 0 := by omega
    have hall : ∀ j : Fin p, (R j).length < b := by
      intro j
      have hnot : j ∉ Finset.univ.filter (fun j : Fin p ↦ a j = true) := by
        rw [Finset.card_eq_zero.mp hzero]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, a, hb_eq, decide_eq_true_eq,
        not_le] at hnot
      exact hnot
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · have := hall ⟨0, hp0⟩; omega
    · have hle : ∑ j : Fin p, (R j).length ≤ ∑ _j : Fin p, (b - 1) :=
        Finset.sum_le_sum fun j _ ↦ by have := hall j; omega
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      have : p * (b - 1) + p = p * b := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hb0]
      omega
  have hr_le : rTotal ≤ p := by
    calc rTotal ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_filter_le _ _
      _ = p := Fintype.card_fin p
  have hdef : routeRegularCaseB hp R = (
      let d := reindexPerm a
      let R' : Fin p → List (Fin (p * b)) := fun j ↦ R (d.symm j)
      let U' : Fin p → List (Fin (p * b)) := fun j ↦ outputBlockList p (p * b) (d.symm j)
      let loopInputs : List (Fin (p * (p * b))) :=
        (List.finRange (rTotal - 1)).flatMap fun k ↦
          let j : Fin p := ⟨k.val + 1, by omega⟩
          ((R' j).take (p * b / p)).map fun x ↦ regularInput p (p * b) (d.symm j) x
      let loopOutputs : List (Fin (p * b)) :=
        (List.finRange (rTotal - 1)).flatMap fun k ↦ U' ⟨k.val, by omega⟩
      let M_loop : List (Fin (p * (p * b)) × Fin (p * b)) := loopInputs.zip loopOutputs
      let hiIdx : List (Fin p) :=
        (List.finRange (p - rTotal)).map fun k ↦ ⟨rTotal + k.val, by omega⟩
      let midIdx : List (Fin p) :=
        (List.finRange (rTotal - 1)).map fun k ↦ ⟨k.val + 1, by omega⟩
      let outRemIdx : List (Fin p) :=
        (List.finRange (p - (rTotal - 1))).map fun k ↦ ⟨(rTotal - 1) + k.val, by omega⟩
      let hiPairs : List (Fin p × Fin (p * b)) :=
        hiIdx.flatMap fun j ↦ (R' j).map fun x ↦ (j, x)
      let zeroPairs : List (Fin p × Fin (p * b)) :=
        (R' ⟨0, by omega⟩).map fun x ↦ (⟨0, by omega⟩, x)
      let midRemPairs : List (Fin p × Fin (p * b)) :=
        midIdx.flatMap fun j ↦ ((R' j).drop (p * b / p)).map fun x ↦ (j, x)
      let tailPairs : List (Fin p × Fin (p * b)) := hiPairs ++ zeroPairs ++ midRemPairs
      let outRem : List (Fin (p * b)) := outRemIdx.flatMap U'
      let M_tail : List (Fin (p * (p * b)) × Fin (p * b)) :=
        (tailPairs.map fun jx ↦ regularInput p (p * b) (d.symm jx.1) jx.2).zip outRem
      let steps : ℕ := p + loopInputs.length + tailPairs.length
      (M_loop.toFinset ∪ M_tail.toFinset, steps)) := by
    dsimp only [routeRegularCaseB]
    split_ifs with h
    · rfl
    · exact absurd hr h
  rw [hdef]
  dsimp only
  let d := reindexPerm a
  let R' : Fin p → List (Fin (p * b)) := fun j ↦ R (d.symm j)
  let U' : Fin p → List (Fin (p * b)) := fun j ↦ outputBlockList p (p * b) (d.symm j)
  let loopInputs : List (Fin (p * (p * b))) :=
    (List.finRange (rTotal - 1)).flatMap fun k ↦
      let j : Fin p := ⟨k.val + 1, by omega⟩
      ((R' j).take (p * b / p)).map fun x ↦ regularInput p (p * b) (d.symm j) x
  let loopOutputs : List (Fin (p * b)) :=
    (List.finRange (rTotal - 1)).flatMap fun k ↦ U' ⟨k.val, by omega⟩
  let M_loop : List (Fin (p * (p * b)) × Fin (p * b)) := loopInputs.zip loopOutputs
  let hiIdx : List (Fin p) :=
    (List.finRange (p - rTotal)).map fun k ↦ ⟨rTotal + k.val, by omega⟩
  let midIdx : List (Fin p) :=
    (List.finRange (rTotal - 1)).map fun k ↦ ⟨k.val + 1, by omega⟩
  let outRemIdx : List (Fin p) :=
    (List.finRange (p - (rTotal - 1))).map fun k ↦ ⟨(rTotal - 1) + k.val, by omega⟩
  let hiPairs : List (Fin p × Fin (p * b)) :=
    hiIdx.flatMap fun j ↦ (R' j).map fun x ↦ (j, x)
  let zeroPairs : List (Fin p × Fin (p * b)) :=
    (R' ⟨0, by omega⟩).map fun x ↦ (⟨0, by omega⟩, x)
  let midRemPairs : List (Fin p × Fin (p * b)) :=
    midIdx.flatMap fun j ↦ ((R' j).drop (p * b / p)).map fun x ↦ (j, x)
  let tailPairs : List (Fin p × Fin (p * b)) := hiPairs ++ zeroPairs ++ midRemPairs
  let outRem : List (Fin (p * b)) := outRemIdx.flatMap U'
  let M_tail : List (Fin (p * (p * b)) × Fin (p * b)) :=
    (tailPairs.map fun jx ↦ regularInput p (p * b) (d.symm jx.1) jx.2).zip outRem
  -- Basic properties of `R'` and `U'`.
  have hR'_ge : ∀ j : Fin p, j.val < rTotal → b ≤ (R' j).length := by
    intro j hj
    have htrue : a (d.symm j) = true := (reindexPerm_symm_eq_true_iff a j).mpr hj
    simpa [a, hb_eq] using htrue
  have hR'_lt : ∀ j : Fin p, rTotal ≤ j.val → (R' j).length < b := by
    intro j hj
    have hnot : a (d.symm j) ≠ true := by
      intro ht
      have := (reindexPerm_symm_eq_true_iff a j).mp ht
      omega
    simpa [a, hb_eq] using hnot
  have hR'_nodup : ∀ j : Fin p, (R' j).Nodup := fun j ↦ hnodup (d.symm j)
  have hU'_len : ∀ j : Fin p, (U' j).length = b := fun j ↦ by
    simpa [U', hb_eq] using length_outputBlockList hp0 hpm' (d.symm j)
  have hR'_sum : ∑ j : Fin p, (R' j).length = p * b := by
    calc ∑ j : Fin p, (R' j).length
        = ∑ j : Fin p, (R j).length := Equiv.sum_comp d.symm (fun j ↦ (R j).length)
      _ = p * b := hsum
  have hreg_inj : Function.Injective (fun jx : Fin p × Fin (p * b) ↦
      regularInput p (p * b) (d.symm jx.1) jx.2) := by
    intro u v h
    rcases regularInput_inj h with ⟨h1, h2⟩
    exact Prod.ext (d.symm.injective h1) h2
  -- Length calculations.
  have hloopIn_len : loopInputs.length = (rTotal - 1) * b := by
    have h := length_flatMap_const (List.finRange (rTotal - 1))
      (fun k ↦ ((R' ⟨k.val + 1, by omega⟩).take (p * b / p)).map
        fun x ↦ regularInput p (p * b) (d.symm ⟨k.val + 1, by omega⟩) x) b
      (fun k _ ↦ by
        rw [List.length_map, List.length_take, hb_eq]
        have := hR'_ge ⟨k.val + 1, by omega⟩ (by dsimp; omega)
        omega)
    simpa [loopInputs] using h
  have hloopOut_len : loopOutputs.length = (rTotal - 1) * b := by
    have h := length_flatMap_const (List.finRange (rTotal - 1))
      (fun k ↦ U' ⟨k.val, by omega⟩) b (fun k _ ↦ hU'_len _)
    simpa [loopOutputs] using h
  have houtRem_len : outRem.length = (p - (rTotal - 1)) * b := by
    have h := length_flatMap_const outRemIdx U' b (fun j _ ↦ hU'_len j)
    simpa [outRem, outRemIdx] using h
  have hhiIdx_nodup : hiIdx.Nodup :=
    (List.nodup_finRange _).map fun _ _ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  have hmidIdx_nodup : midIdx.Nodup :=
    (List.nodup_finRange _).map fun _ _ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  have houtRemIdx_nodup : outRemIdx.Nodup :=
    (List.nodup_finRange _).map fun _ _ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  have hhi_len : hiPairs.length =
      ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ rTotal ≤ j.val), (R' j).length := by
    rw [List.length_flatMap]
    have h1 : (hiIdx.map fun j ↦ ((R' j).map fun x ↦ (j, x)).length).sum =
        ∑ j ∈ hiIdx.toFinset, (R' j).length := by
      have : (hiIdx.map fun j ↦ ((R' j).map fun x ↦ (j, x)).length) =
          hiIdx.map fun j ↦ (R' j).length := List.map_congr_left fun j _ ↦ by simp
      rw [this, List.sum_toFinset _ hhiIdx_nodup]
    rw [h1]
    congr 1
    ext j
    simp only [List.mem_toFinset, hiIdx, List.mem_map, List.mem_finRange, true_and,
      Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro ⟨k, rfl⟩; dsimp; omega
    · intro hj; exact ⟨⟨j.val - rTotal, by omega⟩, Fin.ext (by dsimp; omega)⟩
  have hmid_len : midRemPairs.length =
      ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ 1 ≤ j.val ∧ j.val < rTotal),
        ((R' j).length - b) := by
    rw [List.length_flatMap]
    have h1 : (midIdx.map fun j ↦ (((R' j).drop (p * b / p)).map fun x ↦ (j, x)).length).sum =
        ∑ j ∈ midIdx.toFinset, ((R' j).length - b) := by
      have : (midIdx.map fun j ↦ (((R' j).drop (p * b / p)).map fun x ↦ (j, x)).length) =
          midIdx.map fun j ↦ (R' j).length - b :=
        List.map_congr_left fun j _ ↦ by rw [List.length_map, List.length_drop, hb_eq]
      rw [this, List.sum_toFinset _ hmidIdx_nodup]
    rw [h1]
    congr 1
    ext j
    simp only [List.mem_toFinset, midIdx, List.mem_map, List.mem_finRange, true_and,
      Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro ⟨k, rfl⟩; dsimp; omega
    · intro ⟨h1, h2⟩; exact ⟨⟨j.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
  have htail_len : tailPairs.length = (p - (rTotal - 1)) * b := by
    let Fhi := Finset.univ.filter (fun j : Fin p ↦ rTotal ≤ j.val)
    let Fmid := Finset.univ.filter (fun j : Fin p ↦ 1 ≤ j.val ∧ j.val < rTotal)
    let j0 : Fin p := ⟨0, hp0⟩
    have hFmid_card : Fmid.card = rTotal - 1 := by
      have hEq : Fmid = midIdx.toFinset := by
        ext j
        simp only [Fmid, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, midIdx,
          List.mem_map, List.mem_finRange]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨⟨j.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨k, rfl⟩; dsimp; omega
      rw [hEq, List.toFinset_card_of_nodup hmidIdx_nodup]
      simp [midIdx]
    have hmid_add : midRemPairs.length + (rTotal - 1) * b = ∑ j ∈ Fmid, (R' j).length := by
      calc midRemPairs.length + (rTotal - 1) * b
          = ∑ j ∈ Fmid, ((R' j).length - b) + ∑ _j ∈ Fmid, b := by
              rw [hmid_len, Finset.sum_const, smul_eq_mul, hFmid_card]
        _ = ∑ j ∈ Fmid, ((R' j).length - b + b) := Finset.sum_add_distrib.symm
        _ = ∑ j ∈ Fmid, (R' j).length := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hj' := (Finset.mem_filter.mp hj).2
              have hge := hR'_ge j hj'.2
              omega
    have hpart_univ : ∑ j ∈ Fhi, (R' j).length + (R' j0).length + ∑ j ∈ Fmid, (R' j).length =
        p * b := by
      have hdisj1 : Disjoint Fhi ({j0} : Finset (Fin p)) := by
        rw [Finset.disjoint_singleton_right, Finset.mem_filter]
        intro h; dsimp [j0] at h; omega
      have hdisj2 : Disjoint (Fhi ∪ {j0}) Fmid := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        have h2' := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with hh | hz
        · have hh' := (Finset.mem_filter.mp hh).2; omega
        · rw [Finset.mem_singleton.mp hz] at h2'; dsimp [j0] at h2'; omega
      have hunion : (Fhi ∪ {j0}) ∪ Fmid = Finset.univ := by
        ext j
        simp only [Finset.mem_union, Fhi, Fmid, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, iff_true]
        by_cases h1 : rTotal ≤ j.val
        · exact Or.inl (Or.inl h1)
        · by_cases h0 : j.val = 0
          · exact Or.inl (Or.inr (Fin.ext h0))
          · exact Or.inr ⟨by omega, by omega⟩
      calc ∑ j ∈ Fhi, (R' j).length + (R' j0).length + ∑ j ∈ Fmid, (R' j).length
          = ∑ j ∈ (Fhi ∪ {j0}) ∪ Fmid, (R' j).length := by
              rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
        _ = ∑ j : Fin p, (R' j).length := by rw [hunion]
        _ = p * b := hR'_sum
    have htp : tailPairs.length = hiPairs.length + (R' j0).length + midRemPairs.length := by
      simp [tailPairs, zeroPairs, j0, List.length_append]
      omega
    have hmul : (p - (rTotal - 1)) * b + (rTotal - 1) * b = p * b := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hhi' : hiPairs.length = ∑ j ∈ Fhi, (R' j).length := hhi_len
    omega
  -- Nodup proofs.
  have hloopIn_nodup : loopInputs.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun k _ ↦ List.Nodup.map (fun _ _ h ↦ (regularInput_inj h).2) ((hR'_nodup _).take), ?_⟩
    refine (List.nodup_finRange (rTotal - 1)).imp_of_mem fun {k₁ k₂} _ _ hne ↦ ?_
    intro u h1 h2
    rcases List.mem_map.mp h1 with ⟨x₁, _, rfl⟩
    rcases List.mem_map.mp h2 with ⟨x₂, _, heq⟩
    have hj : (⟨k₁.val + 1, by omega⟩ : Fin p) = ⟨k₂.val + 1, by omega⟩ :=
      d.symm.injective (regularInput_inj heq).1.symm
    exact hne (Fin.ext (by have := congrArg Fin.val hj; dsimp at this; omega))
  have hloopOut_nodup : loopOutputs.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun k _ ↦ nodup_outputBlockList p (p * b) _, ?_⟩
    refine (List.nodup_finRange (rTotal - 1)).imp_of_mem fun {k₁ k₂} _ _ hne ↦ ?_
    intro z hz1 hz2
    have h1 := (mem_outputBlockList p (p * b) _ z).mp hz1
    have h2 := (mem_outputBlockList p (p * b) _ z).mp hz2
    have hd : d.symm ⟨k₁.val, by omega⟩ = d.symm ⟨k₂.val, by omega⟩ :=
      Fin.ext (h1.symm.trans h2)
    have hk := d.symm.injective hd
    exact hne (Fin.ext (congrArg (Fin.val : Fin p → ℕ) hk))
  have htailPairs_nodup : tailPairs.Nodup := by
    have h1 : hiPairs.Nodup := nodup_flatMap_sections R' hR'_nodup hiIdx hhiIdx_nodup
    have h2 : zeroPairs.Nodup := (hR'_nodup _).map fun _ _ h ↦ (Prod.mk.inj h).2
    have h3 : midRemPairs.Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun j _ ↦ List.Nodup.map (fun _ _ h ↦ (Prod.mk.inj h).2) ((hR'_nodup j).drop), ?_⟩
      refine hmidIdx_nodup.imp_of_mem fun {j₁ j₂} _ _ hne ↦ ?_
      intro x hx1 hx2
      rcases List.mem_map.mp hx1 with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hx2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
    refine List.Nodup.append (List.Nodup.append h1 h2 ?_) h3 ?_
    · intro jx hhi hz
      rcases List.mem_flatMap.mp hhi with ⟨j, hj, hmem⟩
      rcases List.mem_map.mp hmem with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hz with ⟨_, _, heq⟩
      rcases List.mem_map.mp hj with ⟨k, _, rfl⟩
      have := congrArg Fin.val (Prod.mk.inj heq).1
      dsimp at this; omega
    · intro jx h12 hm
      rcases List.mem_flatMap.mp hm with ⟨j, hj, hmem⟩
      rcases List.mem_map.mp hmem with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hj with ⟨k, _, rfl⟩
      rcases List.mem_append.mp h12 with hhi | hz
      · rcases List.mem_flatMap.mp hhi with ⟨j', hj', hmem'⟩
        rcases List.mem_map.mp hmem' with ⟨_, _, heq⟩
        rcases List.mem_map.mp hj' with ⟨k', _, rfl⟩
        have := congrArg Fin.val (Prod.mk.inj heq).1
        dsimp at this; omega
      · rcases List.mem_map.mp hz with ⟨_, _, heq⟩
        have := congrArg Fin.val (Prod.mk.inj heq).1
        dsimp at this; omega
  have houtRem_nodup : outRem.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun j _ ↦ nodup_outputBlockList p (p * b) _, ?_⟩
    refine houtRemIdx_nodup.imp_of_mem fun {j₁ j₂} _ _ hne ↦ ?_
    intro z hz1 hz2
    have h1 := (mem_outputBlockList p (p * b) _ z).mp hz1
    have h2 := (mem_outputBlockList p (p * b) _ z).mp hz2
    exact hne (d.symm.injective (Fin.ext (h1.symm.trans h2)))
  -- Non-diagonal edge proofs for `M_loop` and `M_tail`.
  have hM_loop_nondiag : ∀ e ∈ M_loop, e.2.val / (p * b / p) ≠ e.1.val / (p * b) := by
    intro ⟨u, z⟩ he
    rcases mem_zip_iff_exists_getElem.mp he with ⟨t, ht1, ht2, rfl, rfl⟩
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · rw [hloopIn_len] at ht1; simp at ht1
    · have hin := getElem_flatMap_const_length (List.finRange (rTotal - 1))
        (fun k ↦ ((R' ⟨k.val + 1, by omega⟩).take (p * b / p)).map
          fun x ↦ regularInput p (p * b) (d.symm ⟨k.val + 1, by omega⟩) x) b hb0
        (fun k _ ↦ by
          rw [List.length_map, List.length_take, hb_eq]
          have := hR'_ge ⟨k.val + 1, by omega⟩ (by dsimp; omega)
          omega) t ht1
      have hout := getElem_flatMap_const_length (List.finRange (rTotal - 1))
        (fun k ↦ U' ⟨k.val, by omega⟩) b hb0 (fun k _ ↦ hU'_len _) t ht2
      rcases hin with ⟨hdiv1, hin_mem⟩
      rcases hout with ⟨hdiv2, hout_mem⟩
      rcases List.mem_map.mp hin_mem with ⟨x, _, hx_eq⟩
      dsimp only
      rw [← hx_eq, regularInput_div]
      have hz_div : (loopOutputs[t]'ht2).val / (p * b / p) =
          (d.symm ⟨((List.finRange (rTotal - 1))[t / b]'hdiv2).val, by omega⟩).val :=
        (mem_outputBlockList p (p * b) _ _).mp hout_mem
      rw [hz_div]
      intro hEq
      have hd_eq := d.symm.injective (Fin.ext hEq)
      have hv := congrArg Fin.val hd_eq
      simp only [List.getElem_finRange] at hv
      omega
  have hM_tail_nondiag : ∀ e ∈ M_tail, e.2.val / (p * b / p) ≠ e.1.val / (p * b) := by
    intro ⟨u, z⟩ he
    rcases mem_zip_iff_exists_getElem.mp he with ⟨t, ht1, ht2, rfl, rfl⟩
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · rw [houtRem_len] at ht2; simp at ht2
    · have ht_tp : t < tailPairs.length := by simpa [List.length_map] using ht1
      dsimp only
      rw [List.getElem_map, regularInput_div]
      have hout := getElem_flatMap_const_length outRemIdx U' b hb0
        (fun j _ ↦ hU'_len j) t ht2
      rcases hout with ⟨hdiv, hout_mem⟩
      have hz_div : (outRem[t]'ht2).val / (p * b / p) = (d.symm (outRemIdx[t / b]'hdiv)).val :=
        (mem_outputBlockList p (p * b) _ _).mp hout_mem
      rw [hz_div]
      intro hEq
      have hj_eq : outRemIdx[t / b]'hdiv = (tailPairs[t]'ht_tp).1 :=
        d.symm.injective (Fin.ext hEq)
      have hout_val : (outRemIdx[t / b]'hdiv).val = (rTotal - 1) + t / b := by
        simp [outRemIdx]
      have hin_rank : (tailPairs[t]'ht_tp).1.val = (rTotal - 1) + t / b := by
        rw [← hj_eq, hout_val]
      -- Case split on which segment of `tailPairs = hiPairs ++ zeroPairs ++ midRemPairs` holds `t`.
      by_cases h1 : t < hiPairs.length
      · have hget : (tailPairs[t]'ht_tp) = hiPairs[t]'h1 := by
          dsimp only [tailPairs]
          rw [List.getElem_append_left (by rw [List.length_append]; omega),
            List.getElem_append_left h1]
        have hhi_lt : ∀ j ∈ hiIdx, ((R' j).map fun x ↦ (j, x)).length < b := by
          intro j hj
          rw [List.length_map]
          rcases List.mem_map.mp hj with ⟨k, _, rfl⟩
          exact hR'_lt ⟨rTotal + k.val, by omega⟩ (by dsimp; omega)
        rcases getElem_flatMap_lt_bound hiIdx (fun j ↦ (R' j).map fun x ↦ (j, x)) b hhi_lt t h1
          with ⟨q, hq, hmem, hlt_mul⟩
        rcases List.mem_map.mp hmem with ⟨x, _, hx⟩
        have hj1 : (hiPairs[t]'h1).1 = hiIdx[q]'hq := by
          have := congrArg Prod.fst hx; exact this.symm
        have hval_hi : (hiIdx[q]'hq).val = rTotal + q := by simp [hiIdx]
        have hdiv_le : t / b ≤ q := by
          have : t / b < q + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt_mul)
          omega
        rw [hget, hj1, hval_hi] at hin_rank
        omega
      · by_cases h2 : t < hiPairs.length + zeroPairs.length
        · have hget : (tailPairs[t]'ht_tp) = zeroPairs[t - hiPairs.length]'(by omega) := by
            dsimp only [tailPairs]
            rw [List.getElem_append_left (by rw [List.length_append]; omega),
              List.getElem_append_right (by omega)]
          have hmem : tailPairs[t]'ht_tp ∈ zeroPairs := by rw [hget]; exact List.getElem_mem _
          rcases List.mem_map.mp hmem with ⟨x, _, hx⟩
          have hj0 : (tailPairs[t]'ht_tp).1.val = 0 := by
            have := congrArg (fun p ↦ p.1.val) hx; exact this.symm
          rw [hj0] at hin_rank
          by_cases hr2 : 2 ≤ rTotal
          · have hle : rTotal - 1 ≤ 0 := by
              have h := Nat.le_add_right (rTotal - 1) (t / b)
              omega
            omega
          · have hr1 : rTotal = 1 := by omega
            have hmid0 : midRemPairs.length = 0 := by
              rw [hmid_len]
              exact Finset.sum_eq_zero fun j hj ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                omega
            have hzero_le : zeroPairs.length ≤ p * b - b := by
              have h := hlight (d.symm ⟨0, by omega⟩)
              simpa [zeroPairs, R', hb_eq] using h
            have hhi_ge_b : b ≤ hiPairs.length := by
              have hlen :
                  tailPairs.length = hiPairs.length + zeroPairs.length + midRemPairs.length := by
                simp [tailPairs, List.length_append]
                omega
              rw [htail_len, hr1] at hlen
              simp only [Nat.sub_self, Nat.sub_zero] at hlen
              have hbp : b ≤ p * b := Nat.le_mul_of_pos_left b hp0
              omega
            have hdiv_ge : 1 ≤ t / b := Nat.div_pos (by omega) hb0
            omega
        · have hget : (tailPairs[t]'ht_tp) =
              midRemPairs[t - (hiPairs.length + zeroPairs.length)]'(by
                simp only [tailPairs, List.length_append] at ht_tp; omega) := by
            dsimp only [tailPairs]
            rw [List.getElem_append_right (by rw [List.length_append]; omega)]
            congr 1; rw [List.length_append]
          have hmem : tailPairs[t]'ht_tp ∈ midRemPairs := by rw [hget]; exact List.getElem_mem _
          rcases List.mem_flatMap.mp hmem with ⟨j, hj, hmem'⟩
          rcases List.mem_map.mp hmem' with ⟨x, _, hx⟩
          rcases List.mem_map.mp hj with ⟨k, _, rfl⟩
          have hjm : (tailPairs[t]'ht_tp).1.val = k.val + 1 := by
            have := congrArg (fun p ↦ p.1.val) hx; exact this.symm
          have hzero_ge_b : b ≤ zeroPairs.length := by
            simpa [zeroPairs] using hR'_ge ⟨0, by omega⟩ (by dsimp; omega)
          have hdiv_ge : 1 ≤ t / b := Nat.div_pos (by omega) hb0
          rw [hjm] at hin_rank
          omega
  -- Validity of `M_loop` and `M_tail`.
  let S_loop := loopInputs.toFinset
  let S_tail := (tailPairs.map fun jx ↦ regularInput p (p * b) (d.symm jx.1) jx.2).toFinset
  have hM_loop_valid : (regularFSCrossbar p (p * b)).IsValidMatching S_loop M_loop.toFinset := by
    refine isValidMatching_zip hloopIn_nodup hloopOut_nodup (by omega) ?_
    intro ⟨u, z⟩ he
    have hnd := hM_loop_nondiag (u, z) he
    exact (regularFSCrossbar_adj_iff p (p * b) u z).mpr (Or.inl hnd)
  have hM_tail_valid : (regularFSCrossbar p (p * b)).IsValidMatching S_tail M_tail.toFinset := by
    refine isValidMatching_zip (htailPairs_nodup.map hreg_inj) houtRem_nodup
      (by rw [List.length_map, htail_len, houtRem_len]) ?_
    intro ⟨u, z⟩ he
    have hnd := hM_tail_nondiag (u, z) he
    exact (regularFSCrossbar_adj_iff p (p * b) u z).mpr (Or.inl hnd)
  -- Disjointness of inputs and outputs.
  have hS_disj : Disjoint S_loop S_tail := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    rw [List.mem_toFinset] at h1 h2
    rcases List.mem_flatMap.mp h1 with ⟨k, _, hm1⟩
    rcases List.mem_map.mp hm1 with ⟨x₁, hx₁, rfl⟩
    rcases List.mem_map.mp h2 with ⟨⟨j₂, x₂⟩, htp2, heq⟩
    have hjd : (⟨k.val + 1, by omega⟩ : Fin p) = j₂ :=
      d.symm.injective (regularInput_inj heq).1.symm
    have hxd : x₁ = x₂ := (regularInput_inj heq).2.symm
    rw [← hjd, ← hxd] at htp2
    rcases List.mem_append.mp htp2 with h12 | hm
    · rcases List.mem_append.mp h12 with hhi | hz
      · rcases List.mem_flatMap.mp hhi with ⟨j', hj', hmem'⟩
        rcases List.mem_map.mp hmem' with ⟨_, _, heq'⟩
        rcases List.mem_map.mp hj' with ⟨k', _, rfl⟩
        have := congrArg Fin.val (Prod.mk.inj heq').1
        dsimp at this; omega
      · rcases List.mem_map.mp hz with ⟨_, _, heq'⟩
        have := congrArg Fin.val (Prod.mk.inj heq').1
        dsimp at this; omega
    · rcases List.mem_flatMap.mp hm with ⟨j', hj', hmem'⟩
      rcases List.mem_map.mp hmem' with ⟨x', hx', heq'⟩
      have hjeq : j' = ⟨k.val + 1, by omega⟩ := (Prod.mk.inj heq').1
      have hxeq : x' = x₁ := (Prod.mk.inj heq').2
      subst hjeq; subst hxeq
      have hnd := hR'_nodup ⟨k.val + 1, by omega⟩
      have hnd' : ((R' ⟨k.val + 1, by omega⟩).take (p * b / p) ++
          (R' ⟨k.val + 1, by omega⟩).drop (p * b / p)).Nodup := by
        rwa [List.take_append_drop]
      rw [List.nodup_append] at hnd'
      exact hnd'.2.2 x' hx₁ x' hx' rfl
  have hO_disj : Disjoint (M_loop.toFinset.image Prod.snd) (M_tail.toFinset.image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have h1 : z ∈ loopOutputs := List.mem_toFinset.mp (image_snd_zip_subset _ _ hz1)
    have h2 : z ∈ outRem := List.mem_toFinset.mp (image_snd_zip_subset _ _ hz2)
    rcases List.mem_flatMap.mp h1 with ⟨k₁, _, hzm1⟩
    rcases List.mem_flatMap.mp h2 with ⟨j₂, hj₂, hzm2⟩
    rcases List.mem_map.mp hj₂ with ⟨k₂, _, rfl⟩
    have hd1 := (mem_outputBlockList p (p * b) _ z).mp hzm1
    have hd2 := (mem_outputBlockList p (p * b) _ z).mp hzm2
    have heq := d.symm.injective (Fin.ext (hd1.symm.trans hd2))
    have hv := congrArg Fin.val heq
    dsimp at hv; omega
  have hS_union : S_loop ∪ S_tail = regularListInputs R := by
    ext u
    rw [Finset.mem_union, mem_regularListInputs]
    simp only [S_loop, S_tail, List.mem_toFinset]
    constructor
    · rintro (h1 | h2)
      · rcases List.mem_flatMap.mp h1 with ⟨k, _, hm1⟩
        rcases List.mem_map.mp hm1 with ⟨x, hx, rfl⟩
        exact ⟨d.symm ⟨k.val + 1, by omega⟩, x, List.mem_of_mem_take hx, rfl⟩
      · rcases List.mem_map.mp h2 with ⟨⟨j, x⟩, htp, rfl⟩
        rcases List.mem_append.mp htp with h12 | hm
        · rcases List.mem_append.mp h12 with hhi | hz
          · rcases List.mem_flatMap.mp hhi with ⟨j', _, hmem'⟩
            rcases List.mem_map.mp hmem' with ⟨x', hx', heq'⟩
            rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩
            exact ⟨d.symm j', x', hx', rfl⟩
          · rcases List.mem_map.mp hz with ⟨x', hx', heq'⟩
            rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩
            exact ⟨d.symm ⟨0, by omega⟩, x', hx', rfl⟩
        · rcases List.mem_flatMap.mp hm with ⟨j', _, hmem'⟩
          rcases List.mem_map.mp hmem' with ⟨x', hx', heq'⟩
          rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩
          exact ⟨d.symm j', x', List.mem_of_mem_drop hx', rfl⟩
    · rintro ⟨i, x, hx, rfl⟩
      let j : Fin p := d i
      have hi : d.symm j = i := d.symm_apply_apply i
      have hx' : x ∈ R' j := by simpa [R', hi] using hx
      by_cases hhi : rTotal ≤ j.val
      · right
        refine List.mem_map.mpr ⟨(j, x), ?_, by rw [hi]⟩
        refine List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl ?_)))
        refine List.mem_flatMap.mpr ⟨j, ?_, List.mem_map.mpr ⟨x, hx', rfl⟩⟩
        exact List.mem_map.mpr ⟨⟨j.val - rTotal, by omega⟩, List.mem_finRange _,
          Fin.ext (by dsimp; omega)⟩
      · by_cases h0 : j.val = 0
        · right
          have hj0 : j = ⟨0, by omega⟩ := Fin.ext h0
          rw [hj0] at hi hx'
          refine List.mem_map.mpr ⟨(⟨0, by omega⟩, x), ?_, by rw [hi]⟩
          refine List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ?_)))
          exact List.mem_map.mpr ⟨x, hx', rfl⟩
        · rw [← List.take_append_drop (p * b / p) (R' j), List.mem_append] at hx'
          let k : Fin (rTotal - 1) := ⟨j.val - 1, by omega⟩
          have hkj : (⟨k.val + 1, by omega⟩ : Fin p) = j := Fin.ext (by dsimp [k]; omega)
          rcases hx' with htk | hdr
          · left
            refine List.mem_flatMap.mpr ⟨k, List.mem_finRange k, ?_⟩
            refine List.mem_map.mpr ⟨x, by simpa [hkj] using htk, by rw [hkj, hi]⟩
          · right
            refine List.mem_map.mpr ⟨(j, x), ?_, by rw [hi]⟩
            refine List.mem_append.mpr (Or.inr ?_)
            refine List.mem_flatMap.mpr ⟨j, ?_, List.mem_map.mpr ⟨x, hdr, rfl⟩⟩
            exact List.mem_map.mpr ⟨k, List.mem_finRange k, hkj⟩
  have hvalid := isValidMatching_union hM_loop_valid hM_tail_valid hS_disj hO_disj
  rw [hS_union] at hvalid
  refine ⟨hvalid, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · exact hM_loop_nondiag e (List.mem_toFinset.mp h1)
    · exact hM_tail_nondiag e (List.mem_toFinset.mp h2)
  · have hmul : (rTotal - 1) * b + (p - (rTotal - 1)) * b = p * b := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
    rw [hloopIn_len, htail_len]
    omega

/-! ### Full Algorithm 3 dispatcher and `O(m)` backend (`main.tex:382-386, 426-463`) -/

/-- **Case (a) / Case (b) dispatcher of Algorithm 3** (`main.tex:435-462`): checks whether any
section has strictly more than `m - m / p` active inputs (`p` steps) and invokes Case (a) or
Case (b) accordingly. -/
noncomputable def routeRegularFromLists {p m : ℕ} (hp : 3 ≤ p) (R : Fin p → List (Fin m)) :
    Finset (Fin (p * m) × Fin m) × ℕ :=
  match (List.finRange p).find? fun j ↦ decide (m - m / p < (R j).length) with
  | some j₀ =>
    let res := routeRegularCaseA hp R j₀
    (res.1, p + res.2)
  | none =>
    let res := routeRegularCaseB hp R
    (res.1, p + res.2)

/-- Correctness and `O(m)` step bound (`≤ 2 * p + 4 * m`) of `routeRegularFromLists`. -/
theorem routeRegularFromLists_spec {p m : ℕ} (hp : 3 ≤ p) (hpm : p ∣ m)
    (R : Fin p → List (Fin m)) (hnodup : ∀ j, (R j).Nodup)
    (hsum : ∑ j : Fin p, (R j).length = m) :
    (regularFSCrossbar p m).IsValidMatching (regularListInputs R)
      (routeRegularFromLists hp R).1 ∧
    (routeRegularFromLists hp R).2 ≤ 2 * p + 4 * m := by
  unfold routeRegularFromLists
  cases hfind : (List.finRange p).find? (fun j ↦ decide (m - m / p < (R j).length)) with
  | some j₀ =>
    have hheavy : m - m / p < (R j₀).length := by
      simpa using List.find?_some hfind
    have hspec := routeRegularCaseA_spec hp hpm R hnodup hsum j₀ hheavy
    exact ⟨hspec.1, by dsimp only; omega⟩
  | none =>
    have hlight : ∀ j : Fin p, (R j).length ≤ m - m / p := by
      intro j
      have h := List.find?_eq_none.mp hfind j (List.mem_finRange j)
      simpa using h
    have hspec := routeRegularCaseB_spec hp hpm R hnodup hsum hlight
    exact ⟨hspec.1, by dsimp only; omega⟩

/-- **`O(m)` active-set routing backend** shared by Algorithm 3 (`main.tex:382-386, 426-463`) and
Algorithm 6 (`main.tex:719-769`): given any set `S` of at most `m` active inputs, completes `S` to
size `m` in `m` steps (scanning section `0`), buckets into section lists `R` in `m` steps, runs
`routeRegularFromLists`, and restricts the matching back to `S` in `m` steps. -/
noncomputable def routeRegularFromActiveSet {p m : ℕ} (hp : 3 ≤ p) (S : Finset (Fin (p * m))) :
    Finset (Fin (p * m) × Fin m) × ℕ :=
  if hm : 0 < m then
    let sec0 : List (Fin (p * m)) :=
      (List.finRange m).map fun k ↦ regularInput p m ⟨0, by omega⟩ k
    let extra : List (Fin (p * m)) :=
      (sec0.filter fun u ↦ decide (u ∉ S)).take (m - S.card)
    let S' : Finset (Fin (p * m)) := S ∪ extra.toFinset
    let R : Fin p → List (Fin m) := fun j ↦
      (S'.toList.filter fun u ↦ decide (u.val / m = j.val)).map
        fun u ↦ ⟨u.val % m, Nat.mod_lt _ hm⟩
    let res := routeRegularFromLists hp R
    (res.1.filter fun e ↦ e.1 ∈ S, 3 * m + res.2)
  else
    (∅, 0)

/-- Correctness and `O(m)` step bound (`≤ 2 * p + 7 * m`, hence `≤ 9 * m` for `1 ≤ m`) of
`routeRegularFromActiveSet`. -/
theorem routeRegularFromActiveSet_spec {p m : ℕ} (hp : 3 ≤ p) (hpm : p ∣ m)
    (S : Finset (Fin (p * m))) (hcard : S.card ≤ m) :
    (regularFSCrossbar p m).IsValidMatching S (routeRegularFromActiveSet hp S).1 ∧
    (routeRegularFromActiveSet hp S).2 ≤ 2 * p + 7 * m := by
  classical
  unfold routeRegularFromActiveSet
  by_cases hm : 0 < m
  · simp only [hm, ↓reduceDIte]
    let sec0 : List (Fin (p * m)) :=
      (List.finRange m).map fun k ↦ regularInput p m ⟨0, by omega⟩ k
    let avail : List (Fin (p * m)) := sec0.filter fun u ↦ decide (u ∉ S)
    let extra : List (Fin (p * m)) := avail.take (m - S.card)
    let S' : Finset (Fin (p * m)) := S ∪ extra.toFinset
    let R : Fin p → List (Fin m) := fun j ↦
      (S'.toList.filter fun u ↦ decide (u.val / m = j.val)).map
        fun u ↦ ⟨u.val % m, Nat.mod_lt _ hm⟩
    have hsec0_nodup : sec0.Nodup :=
      (List.nodup_finRange m).map fun _ _ h ↦ (regularInput_inj h).2
    have havail_nodup : avail.Nodup := hsec0_nodup.filter _
    have hextra_nodup : extra.Nodup := havail_nodup.take
    have hdisj_extra : Disjoint S extra.toFinset := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have hnot : u ∉ S := by
        simpa using (List.mem_filter.mp (List.mem_of_mem_take (List.mem_toFinset.mp hu2))).2
      exact hnot hu1
    have havail_ge : m - S.card ≤ avail.length := by
      have hpart := length_filter_add_length_filter_not sec0 (fun u ↦ decide (u ∈ S))
      have hnot : sec0.filter (fun u ↦ !decide (u ∈ S)) = avail :=
        List.filter_congr fun u _ ↦ by simp
      have hin_le : (sec0.filter fun u ↦ decide (u ∈ S)).length ≤ S.card := by
        rw [← List.toFinset_card_of_nodup (hsec0_nodup.filter _)]
        refine Finset.card_le_card fun u hu ↦ ?_
        simpa using (List.mem_filter.mp (List.mem_toFinset.mp hu)).2
      have hsec0_len : sec0.length = m := by simp [sec0]
      rw [hnot, hsec0_len] at hpart
      omega
    have hS'_card : S'.card = m := by
      rw [Finset.card_union_of_disjoint hdisj_extra, List.toFinset_card_of_nodup hextra_nodup,
        List.length_take, min_eq_left havail_ge]
      omega
    have hR_nodup : ∀ j : Fin p, (R j).Nodup := by
      intro j
      refine ((S'.nodup_toList).filter _).map_on fun u₁ hu₁ u₂ hu₂ heq ↦ ?_
      have hd1 : u₁.val / m = j.val := by simpa using (List.mem_filter.mp hu₁).2
      have hd2 : u₂.val / m = j.val := by simpa using (List.mem_filter.mp hu₂).2
      have hm12 : u₁.val % m = u₂.val % m := congrArg Fin.val heq
      have h1 := Nat.div_add_mod u₁.val m
      have h2 := Nat.div_add_mod u₂.val m
      rw [hd1] at h1
      rw [hd2] at h2
      exact Fin.ext (by omega)
    have hR_sum : ∑ j : Fin p, (R j).length = m := by
      have hcard_eq : ∀ j : Fin p,
          (R j).length = (S'.filter fun u ↦ u.val / m = j.val).card := by
        intro j
        rw [List.length_map, ← List.toFinset_card_of_nodup ((S'.nodup_toList).filter _)]
        congr 1
        ext u
        simp
      simp_rw [hcard_eq]
      have hmaps : ∀ u ∈ S', (⟨u.val / m, Nat.div_lt_of_lt_mul
          (Nat.lt_of_lt_of_eq u.isLt (Nat.mul_comm p m))⟩ : Fin p) ∈
            (Finset.univ : Finset (Fin p)) :=
        fun _ _ ↦ Finset.mem_univ _
      have hpart := Finset.card_eq_sum_card_fiberwise hmaps
      calc ∑ j : Fin p, (S'.filter fun u ↦ u.val / m = j.val).card
          = ∑ j : Fin p, (S'.filter fun u ↦
              (⟨u.val / m, Nat.div_lt_of_lt_mul
                (Nat.lt_of_lt_of_eq u.isLt (Nat.mul_comm p m))⟩ : Fin p) = j).card := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              exact congrArg Finset.card (Finset.filter_congr fun u _ ↦ by simp [Fin.ext_iff])
        _ = S'.card := hpart.symm
        _ = m := hS'_card
    have hR_inputs : regularListInputs R = S' := by
      ext u
      rw [mem_regularListInputs]
      constructor
      · rintro ⟨j, k, hk, rfl⟩
        rcases List.mem_map.mp hk with ⟨v, hv, hvk⟩
        have hvS' : v ∈ S' := Finset.mem_toList.mp (List.mem_filter.mp hv).1
        have hvd : v.val / m = j.val := by simpa using (List.mem_filter.mp hv).2
        have hvm : v.val % m = k.val := congrArg Fin.val hvk
        have heq : regularInput p m j k = v := by
          apply Fin.ext
          rw [regularInput_val, ← hvd, ← hvm, mul_comm (v.val / m) m, Nat.div_add_mod]
        rwa [heq]
      · intro hu
        let j : Fin p := ⟨u.val / m,
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq u.isLt (Nat.mul_comm p m))⟩
        let k : Fin m := ⟨u.val % m, Nat.mod_lt _ hm⟩
        refine ⟨j, k, ?_, ?_⟩
        · exact List.mem_map.mpr ⟨u,
            List.mem_filter.mpr ⟨Finset.mem_toList.mpr hu, by simp [j]⟩, rfl⟩
        · apply Fin.ext
          rw [regularInput_val]
          dsimp only [j, k]
          rw [mul_comm (u.val / m) m, Nat.div_add_mod]
    have hspec := routeRegularFromLists_spec hp hpm R hR_nodup hR_sum
    rw [hR_inputs] at hspec
    refine ⟨hspec.1.restrict Finset.subset_union_left, ?_⟩
    have h2 := hspec.2
    change 3 * m + (routeRegularFromLists hp R).2 ≤ 2 * p + 7 * m
    omega
  · simp only [hm, ↓reduceDIte]
    have hm0 : m = 0 := by omega
    subst hm0
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS0
    refine ⟨⟨?_, ?_, ?_, ?_⟩, by omega⟩
    · intro p hp; simp at hp
    · simp
    · intro p hp; simp at hp
    · intro p hp; simp at hp

/-- **Algorithm 3 (`\label{alg:classicalRegular}`, `main.tex:426-463`)**: classical `O(n)`
routing algorithm for the regular fat-and-slim `(p * m, m)`-concentrator (`p ≥ 3, p ∣ m`).
Scans all `n = p * m` inputs to identify active inputs and runs `routeRegularFromActiveSet`. -/
noncomputable def classicalRegularFSRoute {p m : ℕ} (hp : 3 ≤ p) (x : Cslib.BitString (p * m)) :
    Finset (Fin (p * m) × Fin m) × ℕ :=
  let res := routeRegularFromActiveSet hp (activeInputs x)
  (res.1, p * m + res.2)

/-- Correctness and `O(n)` step complexity of Algorithm 3 (`main.tex:426-463, 526-575`):
for any request `x` of weight `≤ m`, Algorithm 3 produces a valid matching in
`regularFSCrossbar p m` using at most `p * m + 2 * p + 7 * m` steps (and at most `4 * (p * m)`
steps whenever `1 ≤ m`). -/
theorem classicalRegularFSRoute_spec {p m : ℕ} (hp : 3 ≤ p) (hpm : p ∣ m)
    (x : Cslib.BitString (p * m)) (hw : Cslib.BitString.weight x ≤ m) :
    (regularFSCrossbar p m).IsValidMatching (activeInputs x) (classicalRegularFSRoute hp x).1 ∧
    (classicalRegularFSRoute hp x).2 ≤ p * m + 2 * p + 7 * m := by
  have hcard : (activeInputs x).card ≤ m := by rwa [card_activeInputs]
  have hspec := routeRegularFromActiveSet_spec hp hpm (activeInputs x) hcard
  exact ⟨hspec.1, by dsimp [classicalRegularFSRoute]; omega⟩

/-- Linear `O(n)` step bound `≤ 4 * n` (`n = p * m`) for Algorithm 3 whenever `1 ≤ m`. -/
theorem classicalRegularFSRoute_steps_le_four_mul {p m : ℕ} (hp : 3 ≤ p) (hpm : p ∣ m)
    (hm : 1 ≤ m) (x : Cslib.BitString (p * m)) (hw : Cslib.BitString.weight x ≤ m) :
    (classicalRegularFSRoute hp x).2 ≤ 4 * (p * m) := by
  have h := (classicalRegularFSRoute_spec hp hpm x hw).2
  have hpm_le : p ≤ m := Nat.le_of_dvd hm hpm
  have h3m : 3 * m ≤ p * m := Nat.mul_le_mul_right m hp
  omega

/-- **Regular fat-and-slim concentrator theorem (`main.tex:157-170, 526-575`)**: for every
`p ≥ 3` dividing `m`, `regularFSCrossbar p m` is a full `(p * m, m)`-concentrator. -/
theorem regularFSCrossbar_isFullConcentrator {p m : ℕ} (hp : 3 ≤ p) (hpm : p ∣ m) :
    (regularFSCrossbar p m).IsFullConcentrator := by
  rw [Crossbar.isFullConcentrator_iff, Crossbar.isConcentrator_iff]
  refine ⟨le_rfl, fun S hS ↦ ?_⟩
  exact ⟨(routeRegularFromActiveSet hp S).1, (routeRegularFromActiveSet_spec hp hpm S hS).1⟩

end Papers.arxiv_2103_09818
