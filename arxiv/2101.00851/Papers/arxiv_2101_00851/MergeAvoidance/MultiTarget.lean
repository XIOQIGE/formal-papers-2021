module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jefferson E. Simoes, Eduardo Ferreira,
   Daniel S. Menasche, Carlos A. V. Campos, "Blockchain Privacy Through Merge Avoidance and
   Mixing Services: a Hardness and an Impossibility Result", arXiv:2101.00851,
   https://arxiv.org/abs/2101.00851. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Partition
public import CslibFrontier.Computability.Complexity.Reduction
public import Mathlib.Data.Matrix.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Order.Lattice.Nat

/-!
# Multi-Target Merge Avoidance and NP-Hardness

Formalization of Section 2 (Definition 2.1, transaction-count bounds, and Theorem 2.1) of
Simoes, Ferreira, Menasche, and Campos, *"Blockchain Privacy Through Merge Avoidance and
Mixing Services: a Hardness and an Impossibility Result"* (`arXiv:2101.00851`,
`main.tex:450-613`).

## Main definitions

* `Papers.arxiv_2101_00851.MultiTargetInstance`: an original transaction with input values
  `inputs` (`s₁, ..., s_ℓ`) and output values `outputs` (`t₁, ..., t_r`).
* `Papers.arxiv_2101_00851.MultiTargetInstance.IsValidRouting`: nonnegative integer routing
  matrix `m` satisfying the balance equations `∑ j, m i j = sᵢ` and `∑ i, m i j = tⱼ`
  (`main.tex:519`, ).
* `Papers.arxiv_2101_00851.transactionCount`: number of strictly positive entries `m i j > 0`.
* `Papers.arxiv_2101_00851.MultiTargetInstance.minTransactions`: minimum transaction count
  over all valid routings.
* `Papers.arxiv_2101_00851.MultiTargetDecisionInstance`,
  `Papers.arxiv_2101_00851.encMultiTargetDecision`,
  `Papers.arxiv_2101_00851.MultiTargetMergeAvoidance`: decision version and binary encoding.
* `Papers.arxiv_2101_00851.partitionToMultiTarget`: polynomial-time reduction from
  `Cslib.Complexity.Partition`.

## Main results

* `Papers.arxiv_2101_00851.exists_validRouting_of_isBalanced`: every balanced instance admits
  a valid routing.
* `Papers.arxiv_2101_00851.inputs_length_le_transactionCount`,
  `Papers.arxiv_2101_00851.transactionCount_le_mul`,
  `Papers.arxiv_2101_00851.minTransactions_bounds`: the lower bound `ℓ` and upper bound
  `ℓ * r` on the number of modified transactions (`main.tex:535-536`).
* `Papers.arxiv_2101_00851.multiTarget_twoEqualOutputs_iff_partition`: exact reduction
  equivalence for `N` positive inputs and two equal outputs (`main.tex:578-580`).
* `Papers.arxiv_2101_00851.multiTargetMergeAvoidance_npHard`: **Theorem 2.1**
  (`main.tex:530-532`), multi-target merge avoidance is NP-hard under polynomial-time many-one
  reductions (`Cslib.Complexity.NPHard`).
* `Papers.arxiv_2101_00851.no_polyTime_minTransactions_unless_P_eq_NP`: optimization-problem
  consequence — any polynomial-time exact optimizer for `minTransactions` implies `P = NP`.
-/

public section

namespace Papers.arxiv_2101_00851

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open scoped List

/-- An instance of multi-target merge avoidance (`main.tex:514-522`, Definition 2.1): a list of
`ℓ` input value nodes `inputs` (`sᵢ`) and `r` output value nodes `outputs` (`tⱼ`). -/
@[ext]
structure MultiTargetInstance where
  /-- Input value node amounts `s₁, ..., s_ℓ`. -/
  inputs : List ℕ
  /-- Output value node amounts `t₁, ..., t_r`. -/
  outputs : List ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of a `MultiTargetInstance` as `(inputs, outputs)`. -/
@[expose]
def encMultiTarget : MultiTargetInstance ↪ List Bool :=
  (⟨fun x ↦ (x.inputs, x.outputs), fun x y h ↦ by cases x; cases y; simp_all⟩ :
      MultiTargetInstance ↪ List ℕ × List ℕ).trans
    (encPair (encList encNat) (encList encNat))

namespace MultiTargetInstance

/-- Balance condition (`main.tex:485`): total input value equals total output value (no fees). -/
def IsBalanced (x : MultiTargetInstance) : Prop :=
  x.inputs.sum = x.outputs.sum

/-- Positivity condition: every input and output value node carries a strictly positive amount. -/
def IsPositive (x : MultiTargetInstance) : Prop :=
  (∀ s ∈ x.inputs, 0 < s) ∧ (∀ t ∈ x.outputs, 0 < t)

/-- A modified routing matrix `m` (`main.tex:517-520`, ) satisfies the
row-sum constraints `∑ j, m i j = sᵢ` and column-sum constraints `∑ i, m i j = tⱼ`. -/
def IsValidRouting (x : MultiTargetInstance)
    (m : Matrix (Fin x.inputs.length) (Fin x.outputs.length) ℕ) : Prop :=
  (∀ i : Fin x.inputs.length, ∑ j : Fin x.outputs.length, m i j = x.inputs[i]) ∧
    (∀ j : Fin x.outputs.length, ∑ i : Fin x.inputs.length, m i j = x.outputs[j])

/-- Every valid routing witnesses that the instance is balanced. -/
theorem IsValidRouting.isBalanced {x : MultiTargetInstance}
    {m : Matrix (Fin x.inputs.length) (Fin x.outputs.length) ℕ}
    (hm : x.IsValidRouting m) : x.IsBalanced := by
  unfold IsBalanced
  have hrow : ∑ i : Fin x.inputs.length, x.inputs[i] = x.inputs.sum :=
    Fin.sum_univ_getElem x.inputs
  have hcol : ∑ j : Fin x.outputs.length, x.outputs[j] = x.outputs.sum :=
    Fin.sum_univ_getElem x.outputs
  rw [← hrow, ← hcol]
  calc
    ∑ i : Fin x.inputs.length, x.inputs[i]
      = ∑ i : Fin x.inputs.length, ∑ j : Fin x.outputs.length, m i j := by
        refine Finset.sum_congr rfl fun i _ ↦ (hm.1 i).symm
    _ = ∑ j : Fin x.outputs.length, ∑ i : Fin x.inputs.length, m i j := Finset.sum_comm
    _ = ∑ j : Fin x.outputs.length, x.outputs[j] := by
        refine Finset.sum_congr rfl fun j _ ↦ hm.2 j

end MultiTargetInstance

/-- The number of transactions in the modified graph (`main.tex:521`): the number of strictly
positive entries `m i j > 0` in the routing matrix `m`. -/
def transactionCount {ℓ r : ℕ} (m : Matrix (Fin ℓ) (Fin r) ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin ℓ × Fin r)).filter fun p ↦ 0 < m p.1 p.2).card

/-- Row-wise decomposition of `transactionCount`. -/
theorem transactionCount_eq_sum_rows {ℓ r : ℕ} (m : Matrix (Fin ℓ) (Fin r) ℕ) :
    transactionCount m =
      ∑ i : Fin ℓ, ((Finset.univ : Finset (Fin r)).filter fun j ↦ 0 < m i j).card := by
  unfold transactionCount
  rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.card_filter]

/-- Column-wise decomposition of `transactionCount`. -/
theorem transactionCount_eq_sum_cols {ℓ r : ℕ} (m : Matrix (Fin ℓ) (Fin r) ℕ) :
    transactionCount m =
      ∑ j : Fin r, ((Finset.univ : Finset (Fin ℓ)).filter fun i ↦ 0 < m i j).card := by
  rw [transactionCount_eq_sum_rows]
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm

/-- Minimum number of transactions in a valid merge-avoidance routing (`main.tex:521`). -/
noncomputable def MultiTargetInstance.minTransactions (x : MultiTargetInstance) : ℕ :=
  sInf { k : ℕ | ∃ m : Matrix (Fin x.inputs.length) (Fin x.outputs.length) ℕ,
    x.IsValidRouting m ∧ transactionCount m = k }

private theorem exists_validRouting_aux :
    ∀ n : ℕ, ∀ s t : List ℕ, s.length + t.length ≤ n → s.sum = t.sum →
      ∃ m : Matrix (Fin s.length) (Fin t.length) ℕ,
        (MultiTargetInstance.mk s t).IsValidRouting m := by
  intro n
  induction n with
  | zero =>
    intro s t hlen _
    have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hs; subst ht
    exact ⟨fun i _ ↦ i.elim0, fun i ↦ i.elim0, fun j ↦ j.elim0⟩
  | succ n ih =>
    intro s t hlen hsum
    cases s with
    | nil =>
      refine ⟨Matrix.of fun i _ ↦ i.elim0, fun i ↦ i.elim0, fun j ↦ ?_⟩
      change ∑ i : Fin 0, (0 : ℕ) = t[j]
      simp only [Finset.sum_const_zero]
      have htz : t.sum = 0 := hsum.symm
      have hmem : t[j] ∈ t := List.getElem_mem j.isLt
      exact (List.sum_eq_zero_iff.mp htz t[j] hmem).symm
    | cons a s' =>
      cases t with
      | nil =>
        refine ⟨Matrix.of fun _ j ↦ j.elim0, fun i ↦ ?_, fun j ↦ j.elim0⟩
        change ∑ j : Fin 0, (0 : ℕ) = (a :: s')[i]
        simp only [Finset.sum_const_zero]
        have hsz : (a :: s').sum = 0 := hsum
        have hmem : (a :: s')[i] ∈ a :: s' := List.getElem_mem i.isLt
        exact (List.sum_eq_zero_iff.mp hsz (a :: s')[i] hmem).symm
      | cons b t' =>
        simp only [List.length_cons, List.sum_cons] at hlen hsum
        by_cases hab : a ≤ b
        · have hlen' : s'.length + ((b - a) :: t').length ≤ n := by
            simp only [List.length_cons]; omega
          have hsum' : s'.sum = ((b - a) :: t').sum := by
            simp only [List.sum_cons]; omega
          obtain ⟨m', hm'1, hm'2⟩ := ih s' ((b - a) :: t') hlen' hsum'
          let f : Fin (s'.length + 1) → Fin (t'.length + 1) → ℕ :=
            Fin.cases (Fin.cases a (fun _ ↦ 0)) (fun i j ↦ m' i j)
          refine ⟨Matrix.of f, ?_, ?_⟩
          · intro i
            refine Fin.cases ?_ (fun i' ↦ ?_) i
            · change ∑ j : Fin (t'.length + 1), f 0 j = a
              rw [Fin.sum_univ_succ]
              simp [f]
            · change ∑ j : Fin (t'.length + 1), m' i' j = s'[i']
              exact hm'1 i'
          · intro j
            refine Fin.cases ?_ (fun j' ↦ ?_) j
            · change ∑ i : Fin (s'.length + 1), f i 0 = b
              rw [Fin.sum_univ_succ]
              have h0 : ∑ i' : Fin s'.length, m' i' 0 = b - a := hm'2 0
              simp only [f, Fin.cases_zero, Fin.cases_succ]
              omega
            · change ∑ i : Fin (s'.length + 1), f i j'.succ = t'[j']
              rw [Fin.sum_univ_succ]
              have hj : ∑ i' : Fin s'.length, m' i' j'.succ = t'[j'] := hm'2 j'.succ
              simp only [f, Fin.cases_zero, Fin.cases_succ, zero_add]
              exact hj
        · have hba : b ≤ a := Nat.le_of_not_ge hab
          have hlen' : ((a - b) :: s').length + t'.length ≤ n := by
            simp only [List.length_cons]; omega
          have hsum' : ((a - b) :: s').sum = t'.sum := by
            simp only [List.sum_cons]; omega
          obtain ⟨m', hm'1, hm'2⟩ := ih ((a - b) :: s') t' hlen' hsum'
          let f : Fin (s'.length + 1) → Fin (t'.length + 1) → ℕ :=
            fun i ↦ Fin.cases (Fin.cases b (fun _ ↦ 0) i) (fun j ↦ m' i j)
          refine ⟨Matrix.of f, ?_, ?_⟩
          · intro i
            refine Fin.cases ?_ (fun i' ↦ ?_) i
            · change ∑ j : Fin (t'.length + 1), f 0 j = a
              rw [Fin.sum_univ_succ]
              have h0 : ∑ j' : Fin t'.length, m' 0 j' = a - b := hm'1 0
              simp only [f, Fin.cases_zero, Fin.cases_succ]
              omega
            · change ∑ j : Fin (t'.length + 1), f i'.succ j = s'[i']
              rw [Fin.sum_univ_succ]
              have hi : ∑ j' : Fin t'.length, m' i'.succ j' = s'[i'] := hm'1 i'.succ
              simp only [f, Fin.cases_zero, Fin.cases_succ, zero_add]
              exact hi
          · intro j
            refine Fin.cases ?_ (fun j' ↦ ?_) j
            · change ∑ i : Fin (s'.length + 1), f i 0 = b
              rw [Fin.sum_univ_succ]
              simp [f]
            · change ∑ i : Fin (s'.length + 1), m' i j' = t'[j']
              exact hm'2 j'

/-- Every balanced multi-target merge avoidance instance admits a valid routing matrix (via
the North-West corner construction). -/
theorem exists_validRouting_of_isBalanced (x : MultiTargetInstance) (hbal : x.IsBalanced) :
    ∃ m : Matrix (Fin x.inputs.length) (Fin x.outputs.length) ℕ, x.IsValidRouting m :=
  exists_validRouting_aux (x.inputs.length + x.outputs.length) x.inputs x.outputs le_rfl hbal

/-- Lower bound (`main.tex:536`): when all input values are strictly positive, every valid routing
uses at least `ℓ = x.inputs.length` transactions. -/
theorem inputs_length_le_transactionCount {x : MultiTargetInstance}
    (hpos : ∀ s ∈ x.inputs, 0 < s)
    {m : Matrix (Fin x.inputs.length) (Fin x.outputs.length) ℕ}
    (hm : x.IsValidRouting m) :
    x.inputs.length ≤ transactionCount m := by
  rw [transactionCount_eq_sum_rows]
  have h1 : ∀ i : Fin x.inputs.length,
      1 ≤ ((Finset.univ : Finset (Fin x.outputs.length)).filter fun j ↦ 0 < m i j).card := by
    intro i
    have hs : 0 < x.inputs[i] := hpos _ (List.getElem_mem i.isLt)
    have hsum : 0 < ∑ j : Fin x.outputs.length, m i j := by rw [hm.1 i]; exact hs
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hsum)
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.pos_of_ne_zero hj⟩⟩
  calc
    x.inputs.length = ∑ _i : Fin x.inputs.length, 1 := by simp
    _ ≤ ∑ i : Fin x.inputs.length,
        ((Finset.univ : Finset (Fin x.outputs.length)).filter fun j ↦ 0 < m i j).card :=
      Finset.sum_le_sum fun i _ ↦ h1 i

/-- Symmetric lower bound: when all output values are strictly positive, every valid routing uses
at least `r = x.outputs.length` transactions. -/
theorem outputs_length_le_transactionCount {x : MultiTargetInstance}
    (hpos : ∀ t ∈ x.outputs, 0 < t)
    {m : Matrix (Fin x.inputs.length) (Fin x.outputs.length) ℕ}
    (hm : x.IsValidRouting m) :
    x.outputs.length ≤ transactionCount m := by
  rw [transactionCount_eq_sum_cols]
  have h1 : ∀ j : Fin x.outputs.length,
      1 ≤ ((Finset.univ : Finset (Fin x.inputs.length)).filter fun i ↦ 0 < m i j).card := by
    intro j
    have ht : 0 < x.outputs[j] := hpos _ (List.getElem_mem j.isLt)
    have hsum : 0 < ∑ i : Fin x.inputs.length, m i j := by rw [hm.2 j]; exact ht
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hsum)
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.pos_of_ne_zero hi⟩⟩
  calc
    x.outputs.length = ∑ _j : Fin x.outputs.length, 1 := by simp
    _ ≤ ∑ j : Fin x.outputs.length,
        ((Finset.univ : Finset (Fin x.inputs.length)).filter fun i ↦ 0 < m i j).card :=
      Finset.sum_le_sum fun j _ ↦ h1 j

/-- Upper bound (`main.tex:536`): any routing matrix between `ℓ` inputs and `r` outputs has at most
`ℓ * r` strictly positive entries. -/
theorem transactionCount_le_mul {ℓ r : ℕ} (m : Matrix (Fin ℓ) (Fin r) ℕ) :
    transactionCount m ≤ ℓ * r := by
  unfold transactionCount
  calc
    ((Finset.univ : Finset (Fin ℓ × Fin r)).filter fun p ↦ 0 < m p.1 p.2).card
      ≤ (Finset.univ : Finset (Fin ℓ × Fin r)).card := Finset.card_filter_le _ _
    _ = ℓ * r := by simp

/-- For every balanced instance, `minTransactions` is attained by a valid routing matrix. -/
theorem exists_optimalRouting_of_isBalanced (x : MultiTargetInstance) (hbal : x.IsBalanced) :
    ∃ m : Matrix (Fin x.inputs.length) (Fin x.outputs.length) ℕ,
      x.IsValidRouting m ∧ transactionCount m = x.minTransactions := by
  obtain ⟨m₀, hm₀⟩ := exists_validRouting_of_isBalanced x hbal
  have hne : { k : ℕ | ∃ m, x.IsValidRouting m ∧ transactionCount m = k }.Nonempty :=
    ⟨transactionCount m₀, m₀, hm₀, rfl⟩
  exact Nat.sInf_mem hne

/-- `minTransactions` is a lower bound on the transaction count of every valid routing. -/
theorem minTransactions_le {x : MultiTargetInstance}
    {m : Matrix (Fin x.inputs.length) (Fin x.outputs.length) ℕ}
    (hm : x.IsValidRouting m) : x.minTransactions ≤ transactionCount m :=
  Nat.sInf_le ⟨m, hm, rfl⟩

/-- Combined bounds (`main.tex:535-536`): for any balanced positive instance,
`ℓ ≤ minTransactions ≤ ℓ * r`. -/
theorem minTransactions_bounds (x : MultiTargetInstance)
    (hbal : x.IsBalanced) (hpos : x.IsPositive) :
    x.inputs.length ≤ x.minTransactions ∧
      x.minTransactions ≤ x.inputs.length * x.outputs.length := by
  obtain ⟨m, hm, hmin⟩ := exists_optimalRouting_of_isBalanced x hbal
  rw [← hmin]
  exact ⟨inputs_length_le_transactionCount hpos.1 hm, transactionCount_le_mul m⟩

/-! ### Reduction from `Partition` (Theorem 2.1, `main.tex:530-532`, `578-580`) -/

private theorem exists_finset_sum_of_sublist :
    ∀ {l t : List ℕ}, t <+ l →
      ∃ S : Finset (Fin l.length), ∑ i ∈ S, l[i] = t.sum := by
  intro l t hsub
  induction hsub with
  | slnil => exact ⟨∅, by simp⟩
  | cons a _ ih =>
    obtain ⟨S, hS⟩ := ih
    refine ⟨S.map (Fin.succEmb _), ?_⟩
    rw [Finset.sum_map]
    simpa [Fin.succEmb] using hS
  | cons_cons a _ ih =>
    obtain ⟨S, hS⟩ := ih
    refine ⟨insert (0 : Fin (_ + 1)) (S.map (Fin.succEmb _)), ?_⟩
    have h0 : (0 : Fin (_ + 1)) ∉ S.map (Fin.succEmb _) := by
      simp [Fin.succEmb]
    have hsum := Finset.sum_insert (s := S.map (Fin.succEmb _)) (a := (0 : Fin (_ + 1)))
      (f := fun i : Fin (_ + 1) ↦ (a :: _)[i]) h0
    rw [Finset.sum_map] at hsum
    exact hsum.trans (by simpa [Fin.succEmb] using congrArg (a + ·) hS)

private theorem sublist_of_finset_sum {l : List ℕ} (S : Finset (Fin l.length)) :
    ∃ t : List ℕ, t <+ l ∧ t.sum = ∑ i ∈ S, l[i] := by
  classical
  let idx := (List.finRange l.length).filter (fun i ↦ decide (i ∈ S))
  refine ⟨idx.map (fun i ↦ l[i]), ?_, ?_⟩
  · have hsub : idx <+ List.finRange l.length := List.filter_sublist
    have hmap : (List.finRange l.length).map (fun i ↦ l[i]) = l := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp
    simpa only [hmap] using hsub.map (fun i ↦ l[i])
  · have hnodup : idx.Nodup := (List.nodup_finRange l.length).filter _
    rw [← List.sum_toFinset _ hnodup]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp [idx]

/-- Core mathematical reduction equivalence (`main.tex:578-580`): for a list `s` of strictly
positive integers with even sum `2 * v`, the two-output merge avoidance instance `(s, [v, v])`
admits a routing with at most `s.length` positive entries if and only if `s ∈ Partition`. -/
theorem multiTarget_twoEqualOutputs_iff_partition (s : List ℕ)
    (hpos : ∀ a ∈ s, 0 < a) (heven : 2 ∣ s.sum) :
    (∃ m : Matrix (Fin s.length) (Fin 2) ℕ,
        (MultiTargetInstance.mk s [s.sum / 2, s.sum / 2]).IsValidRouting m ∧
          transactionCount m ≤ s.length) ↔
      s ∈ Cslib.Complexity.Partition := by
  have hv : 2 * (s.sum / 2) = s.sum := Nat.mul_div_cancel' heven
  constructor
  · rintro ⟨m, hm, hcnt⟩
    rw [transactionCount_eq_sum_rows] at hcnt
    have hrow_ge : ∀ i : Fin s.length,
        1 ≤ ((Finset.univ : Finset (Fin 2)).filter fun j ↦ 0 < m i j).card := by
      intro i
      have hs : 0 < s[i] := hpos _ (List.getElem_mem i.isLt)
      have hrow_i : ∑ j : Fin 2, m i j = s[i] := hm.1 i
      have hsum : 0 < ∑ j : Fin 2, m i j := hrow_i ▸ hs
      obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hsum)
      exact Finset.card_pos.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.pos_of_ne_zero hj⟩⟩
    have hrow_eq : ∀ i : Fin s.length,
        ((Finset.univ : Finset (Fin 2)).filter fun j ↦ 0 < m i j).card = 1 := by
      intro i
      by_contra hne
      have hgt : 1 < ((Finset.univ : Finset (Fin 2)).filter fun j ↦ 0 < m i j).card :=
        lt_of_le_of_ne (hrow_ge i) (Ne.symm hne)
      have hsum_gt : s.length <
          ∑ k : Fin s.length, ((Finset.univ : Finset (Fin 2)).filter fun j ↦ 0 < m k j).card := by
        calc
          s.length = ∑ _k : Fin s.length, 1 := by simp
          _ < ∑ k : Fin s.length,
              ((Finset.univ : Finset (Fin 2)).filter fun j ↦ 0 < m k j).card :=
            Finset.sum_lt_sum (fun k _ ↦ hrow_ge k) ⟨i, Finset.mem_univ i, hgt⟩
      omega
    let S : Finset (Fin s.length) := Finset.univ.filter fun i ↦ 0 < m i 0
    have hS_sum : ∑ i ∈ S, s[i] = s.sum / 2 := by
      have hcol0 : ∑ i : Fin s.length, m i 0 = s.sum / 2 := hm.2 0
      rw [← hcol0]
      calc
        ∑ i ∈ S, s[i] = ∑ i ∈ S, m i 0 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hpos0 : 0 < m i 0 := (Finset.mem_filter.mp hi).2
          have hcard1 := hrow_eq i
          have hm1_zero : m i 1 = 0 := by
            by_contra h1
            have hpos1 : 0 < m i 1 := Nat.pos_of_ne_zero h1
            have hboth : ((Finset.univ : Finset (Fin 2)).filter fun j ↦ 0 < m i j) =
                Finset.univ := by
              ext j
              fin_cases j <;> simp [hpos0, hpos1]
            rw [hboth] at hcard1
            simp at hcard1
          have hrowi : ∑ j : Fin 2, m i j = s[i] := hm.1 i
          rw [Fin.sum_univ_two, hm1_zero, add_zero] at hrowi
          exact hrowi.symm
        _ = ∑ i : Fin s.length, m i 0 := by
          refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
            Nat.le_zero] at hi
          exact hi
    obtain ⟨t, ht_sub, ht_sum⟩ := sublist_of_finset_sum S
    rw [mem_Partition_iff_sublist]
    exact ⟨t, ht_sub, by rw [ht_sum, hS_sum, hv]⟩
  · intro hpart
    rw [mem_Partition_iff_sublist] at hpart
    obtain ⟨t, ht_sub, ht_sum⟩ := hpart
    obtain ⟨S, hS_sum⟩ := exists_finset_sum_of_sublist ht_sub
    classical
    let m : Matrix (Fin s.length) (Fin 2) ℕ := Matrix.of fun i j ↦
      if j = 0 then (if i ∈ S then s[i] else 0) else (if i ∈ S then 0 else s[i])
    refine ⟨m, ⟨?_, ?_⟩, ?_⟩
    · intro i
      change ∑ j : Fin 2, m i j = s[i]
      rw [Fin.sum_univ_two]
      by_cases hi : i ∈ S <;> simp [m, hi]
    · intro j
      fin_cases j
      · change ∑ i : Fin s.length, m i 0 = s.sum / 2
        have hcol0 : ∑ i : Fin s.length, m i 0 = ∑ i ∈ S, s[i] := by
          simp [m, Finset.sum_ite_mem]
        rw [hcol0, hS_sum]
        omega
      · change ∑ i : Fin s.length, m i 1 = s.sum / 2
        have hcol1 : ∑ i : Fin s.length, m i 1 = ∑ i ∈ Sᶜ, s[i] := by
          have hite : ∀ i : Fin s.length, m i 1 = if i ∈ Sᶜ then s[i] else 0 := by
            intro i
            by_cases hi : i ∈ S <;> simp [m, hi]
          calc
            ∑ i : Fin s.length, m i 1
              = ∑ i : Fin s.length, (if i ∈ Sᶜ then s[i] else 0) :=
                Finset.sum_congr rfl fun i _ ↦ hite i
            _ = ∑ i ∈ Finset.univ.filter (· ∈ Sᶜ), s[i] := (Finset.sum_filter _ _).symm
            _ = ∑ i ∈ Sᶜ, s[i] := by congr 1; ext i; simp
        have htot : ∑ i ∈ S, s[i] + ∑ i ∈ Sᶜ, s[i] = s.sum := by
          rw [Finset.sum_add_sum_compl]
          exact Fin.sum_univ_getElem s
        rw [hcol1]
        omega
    · rw [transactionCount_eq_sum_rows]
      have hle : ∀ i : Fin s.length,
          ((Finset.univ : Finset (Fin 2)).filter fun j ↦ 0 < m i j).card ≤ 1 := by
        intro i
        by_cases hi : i ∈ S
        · have hsub : ((Finset.univ : Finset (Fin 2)).filter fun j ↦ 0 < m i j) ⊆ {0} := by
            intro j hj
            fin_cases j
            · simp
            · simp [m, hi] at hj
          exact (Finset.card_le_card hsub).trans (by simp)
        · have hsub : ((Finset.univ : Finset (Fin 2)).filter fun j ↦ 0 < m i j) ⊆ {1} := by
            intro j hj
            fin_cases j
            · simp [m, hi] at hj
            · simp
          exact (Finset.card_le_card hsub).trans (by simp)
      calc
        ∑ i : Fin s.length, ((Finset.univ : Finset (Fin 2)).filter fun j ↦ 0 < m i j).card
          ≤ ∑ _i : Fin s.length, 1 := Finset.sum_le_sum fun i _ ↦ hle i
        _ = s.length := by simp

/-! ### Decision Problem and Polynomial-Time Reduction (`NPHard`) -/

/-- A decision instance of multi-target merge avoidance: input values `inputs`, output values
`outputs`, and an upper bound `bound` on the number of modified transactions. -/
@[ext]
structure MultiTargetDecisionInstance where
  /-- Input value node amounts `s₁, ..., s_ℓ`. -/
  inputs : List ℕ
  /-- Output value node amounts `t₁, ..., t_r`. -/
  outputs : List ℕ
  /-- Upper bound on the number of strictly positive routing entries `m i j > 0`. -/
  bound : ℕ
  deriving DecidableEq, Repr

/-- Underlying optimization instance of a decision instance. -/
@[expose]
def MultiTargetDecisionInstance.toInstance
    (x : MultiTargetDecisionInstance) : MultiTargetInstance :=
  ⟨x.inputs, x.outputs⟩

/-- Binary encoding of `MultiTargetDecisionInstance` as `(inputs, (outputs, bound))`. -/
@[expose]
def encMultiTargetDecision : MultiTargetDecisionInstance ↪ List Bool :=
  (⟨fun x ↦ (x.inputs, (x.outputs, x.bound)),
      fun x y h ↦ by cases x; cases y; simp_all⟩ :
      MultiTargetDecisionInstance ↪ List ℕ × (List ℕ × ℕ)).trans
    (encPair (encList encNat) (encPair (encList encNat) encNat))

/-- The decision version of multi-target merge avoidance on positive value nodes: instances
`(s, t, k)` with strictly positive `sᵢ, tⱼ` admitting a valid routing `m` with at most `k`
strictly positive entries (`main.tex:514-522`, `530-532`). -/
@[expose]
def MultiTargetMergeAvoidance : Set MultiTargetDecisionInstance :=
  { x | x.toInstance.IsPositive ∧
      ∃ m : Matrix (Fin x.inputs.length) (Fin x.outputs.length) ℕ,
        x.toInstance.IsValidRouting m ∧ transactionCount m ≤ x.bound }

/-- Unrestricted nonnegative decision version of multi-target merge avoidance (dropping the
strict positivity guard on `sᵢ, tⱼ`). -/
@[expose]
def MultiTargetMergeAvoidanceUnrestricted : Set MultiTargetDecisionInstance :=
  { x | ∃ m : Matrix (Fin x.inputs.length) (Fin x.outputs.length) ℕ,
      x.toInstance.IsValidRouting m ∧ transactionCount m ≤ x.bound }

/-- Polynomial-time reduction from `Cslib.Complexity.Partition` to multi-target merge avoidance
(`main.tex:578-580`). Zero entries are stripped without changing partitionability; an empty
positive list maps to the trivial YES instance `([1], [1], 1)`, an odd-sum list maps to the
balanced positive NO instance `([2], [1, 1], 1)`, and any nonempty positive even-sum list `pos`
maps to `(pos, [pos.sum / 2, pos.sum / 2], pos.length)`. -/
def partitionToMultiTarget (l : List ℕ) : MultiTargetDecisionInstance :=
  let pos := l.filter fun a ↦ decide (0 < a)
  if pos.isEmpty then
    ⟨[1], [1], 1⟩
  else if pos.sum % 2 == 1 then
    ⟨[2], [1, 1], 1⟩
  else
    ⟨pos, [pos.sum / 2, pos.sum / 2], pos.length⟩

private theorem filter_pos_sum (l : List ℕ) :
    (l.filter fun a ↦ decide (0 < a)).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : 0 < a
    · simp [ha, ih]
    · have ha0 : a = 0 := by omega
      subst ha0
      simp [ih]

private theorem filter_pos_mem_partition_iff (l : List ℕ) :
    (l.filter fun a ↦ decide (0 < a)) ∈ Cslib.Complexity.Partition ↔
      l ∈ Cslib.Complexity.Partition := by
  rw [mem_Partition_iff_sublist, mem_Partition_iff_sublist, filter_pos_sum]
  constructor
  · rintro ⟨s, hs, hsum⟩
    exact ⟨s, hs.trans List.filter_sublist, hsum⟩
  · rintro ⟨s, hs, hsum⟩
    refine ⟨s.filter fun a ↦ decide (0 < a), hs.filter _, ?_⟩
    rw [filter_pos_sum, hsum]

/-- Every output of `partitionToMultiTarget` has strictly positive input and output values. -/
theorem partitionToMultiTarget_isPositive (l : List ℕ) :
    (partitionToMultiTarget l).toInstance.IsPositive := by
  unfold partitionToMultiTarget MultiTargetDecisionInstance.toInstance
    MultiTargetInstance.IsPositive
  dsimp only
  split_ifs with h1 h2
  · simp
  · simp
  · have hpos_in : ∀ a ∈ l.filter (fun a ↦ decide (0 < a)), 0 < a := by
      intro a ha
      exact of_decide_eq_true (List.mem_filter.mp ha).2
    refine ⟨hpos_in, ?_⟩
    have hne : (l.filter fun a ↦ decide (0 < a)) ≠ [] := by
      simpa [List.isEmpty_iff] using h1
    have hsum_pos : 0 < (l.filter fun a ↦ decide (0 < a)).sum := by
      cases h : l.filter (fun a ↦ decide (0 < a)) with
      | nil => exact absurd h hne
      | cons a rest =>
        have ha : 0 < a := hpos_in a (by rw [h]; exact List.mem_cons_self)
        simp only [List.sum_cons]
        omega
    have hmod : (l.filter fun a ↦ decide (0 < a)).sum % 2 ≠ 1 := by
      simpa using h2
    have hdiv_pos : 0 < (l.filter fun a ↦ decide (0 < a)).sum / 2 := by omega
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact hdiv_pos

/-- Every output of `partitionToMultiTarget` is balanced (`inputs.sum = outputs.sum`). -/
theorem partitionToMultiTarget_isBalanced (l : List ℕ) :
    (partitionToMultiTarget l).toInstance.IsBalanced := by
  unfold partitionToMultiTarget MultiTargetDecisionInstance.toInstance
    MultiTargetInstance.IsBalanced
  dsimp only
  split_ifs with h1 h2
  · rfl
  · rfl
  · have hmod : (l.filter fun a ↦ decide (0 < a)).sum % 2 ≠ 1 := by
      simpa using h2
    simp only [List.sum_cons, List.sum_nil, add_zero]
    omega

/-- Correctness of the reduction to `MultiTargetMergeAvoidance`. -/
theorem partitionToMultiTarget_mem_iff (l : List ℕ) :
    partitionToMultiTarget l ∈ MultiTargetMergeAvoidance ↔ l ∈ Cslib.Complexity.Partition := by
  have hpos_out := partitionToMultiTarget_isPositive l
  rw [← filter_pos_mem_partition_iff l]
  set pos := l.filter fun a ↦ decide (0 < a) with hpos_def
  have hpos_all : ∀ a ∈ pos, 0 < a := fun a ha ↦ of_decide_eq_true (List.mem_filter.mp ha).2
  change (partitionToMultiTarget l).toInstance.IsPositive ∧ _ ↔ _
  rw [and_iff_right hpos_out]
  by_cases h1 : pos.isEmpty = true
  · have hred : partitionToMultiTarget l = ⟨[1], [1], 1⟩ := by
      unfold partitionToMultiTarget; rw [← hpos_def]; simp [h1]
    rw [hred]
    have hnil : pos = [] := List.isEmpty_iff.mp h1
    rw [hnil]
    constructor
    · intro _
      rw [mem_Partition_iff_sublist]
      exact ⟨[], List.Sublist.slnil, rfl⟩
    · intro _
      refine ⟨Matrix.of fun _ _ ↦ 1, ⟨fun i ↦ ?_, fun j ↦ ?_⟩, ?_⟩
      · fin_cases i; decide
      · fin_cases j; decide
      · exact (transactionCount_le_mul _).trans (by decide)
  · by_cases h2 : (pos.sum % 2 == 1) = true
    · have hred : partitionToMultiTarget l = ⟨[2], [1, 1], 1⟩ := by
        unfold partitionToMultiTarget; rw [← hpos_def]; simp [h1, h2]
      rw [hred]
      have hodd : pos.sum % 2 = 1 := by simpa using h2
      constructor
      · rintro ⟨m, hm, hcnt⟩
        have hge := outputs_length_le_transactionCount
          (x := (MultiTargetDecisionInstance.mk [2] [1, 1] 1).toInstance)
          (by intro t ht; simp [MultiTargetDecisionInstance.toInstance] at ht; omega) hm
        simp only [MultiTargetDecisionInstance.toInstance, List.length_cons, List.length_nil] at hge
        dsimp only at hcnt
        omega
      · intro hpart
        rw [mem_Partition_iff_sublist] at hpart
        obtain ⟨s, _, hs⟩ := hpart
        omega
    · have hred : partitionToMultiTarget l = ⟨pos, [pos.sum / 2, pos.sum / 2], pos.length⟩ := by
        unfold partitionToMultiTarget; rw [← hpos_def]; simp [h1, h2]
      rw [hred]
      have hmod : pos.sum % 2 ≠ 1 := by simpa using h2
      have heven : 2 ∣ pos.sum := Nat.dvd_of_mod_eq_zero (by omega)
      exact multiTarget_twoEqualOutputs_iff_partition pos hpos_all heven

/-- Correctness of the same reduction for the unrestricted nonnegative decision version. -/
theorem partitionToMultiTarget_mem_unrestricted_iff (l : List ℕ) :
    partitionToMultiTarget l ∈ MultiTargetMergeAvoidanceUnrestricted ↔
      l ∈ Cslib.Complexity.Partition := by
  have hpos_out := partitionToMultiTarget_isPositive l
  have hiff := partitionToMultiTarget_mem_iff l
  simpa [MultiTargetMergeAvoidance, MultiTargetMergeAvoidanceUnrestricted, hpos_out] using hiff

/-- The reduction `partitionToMultiTarget` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_partitionToMultiTarget :
    ComputableInPolyTime partitionToMultiTarget (encList encNat) encMultiTargetDecision := by
  let posFn : List ℕ → List ℕ := List.filter fun a ↦ decide (0 < a)
  have hpos : ComputableInPolyTime posFn (encList encNat) (encList encNat) :=
    ComputableInPolyTime.filter ComputableInPolyTime.binary_pos
  have hempty : ComputableInPolyTime (fun l ↦ (posFn l).isEmpty) (encList encNat) encBool :=
    (ComputableInPolyTime.listIsEmpty' encNat).comp hpos
  have hsum : ComputableInPolyTime (fun l ↦ (posFn l).sum) (encList encNat) encNat :=
    ComputableInPolyTime.binary_sum.comp hpos
  have hmod : ComputableInPolyTime (fun l ↦ (posFn l).sum % 2) (encList encNat) encNat :=
    ComputableInPolyTime.binary_mod' hsum (ComputableInPolyTime.const 2)
  have hodd : ComputableInPolyTime (fun l ↦ (posFn l).sum % 2 == 1) (encList encNat) encBool :=
    hmod.beq (ComputableInPolyTime.const 1)
  have hhalf : ComputableInPolyTime (fun l ↦ (posFn l).sum / 2) (encList encNat) encNat :=
    ComputableInPolyTime.binary_div' hsum (ComputableInPolyTime.const 2)
  have htwo : ComputableInPolyTime (fun l ↦ [(posFn l).sum / 2, (posFn l).sum / 2])
      (encList encNat) (encList encNat) :=
    ComputableInPolyTime.cons' hhalf
      (ComputableInPolyTime.cons' hhalf (ComputableInPolyTime.const []))
  have hlen : ComputableInPolyTime (fun l ↦ (posFn l).length) (encList encNat) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encNat).comp hpos)
  let encTuple := encPair (encList encNat) (encPair (encList encNat) encNat)
  have hbranch3 : ComputableInPolyTime
      (fun l ↦ (posFn l, ([(posFn l).sum / 2, (posFn l).sum / 2], (posFn l).length)))
      (encList encNat) encTuple :=
    hpos.prod (htwo.prod hlen)
  have hbranch2 : ComputableInPolyTime
      (fun _ : List ℕ ↦ (([2] : List ℕ), (([1, 1] : List ℕ), (1 : ℕ))))
      (encList encNat) encTuple :=
    ComputableInPolyTime.const _
  have hbranch1 : ComputableInPolyTime
      (fun _ : List ℕ ↦ (([1] : List ℕ), (([1] : List ℕ), (1 : ℕ))))
      (encList encNat) encTuple :=
    ComputableInPolyTime.const _
  have hinner := hodd.ite hbranch2 hbranch3
  have houter := hempty.ite hbranch1 hinner
  refine ComputableInPolyTime.of_enc_eq houter fun l ↦ ?_
  unfold partitionToMultiTarget encMultiTargetDecision
  dsimp only [posFn]
  split_ifs <;> rfl

/-- `Cslib.Complexity.Partition` reduces in polynomial time to `MultiTargetMergeAvoidance`. -/
theorem polyTimeReducible_partition_multiTarget :
    PolyTimeReducible (encList encNat) encMultiTargetDecision
      Cslib.Complexity.Partition MultiTargetMergeAvoidance :=
  ⟨partitionToMultiTarget, computableInPolyTime_partitionToMultiTarget,
    fun l ↦ (partitionToMultiTarget_mem_iff l).symm⟩

/-- `Cslib.Complexity.Partition` reduces in polynomial time to
`MultiTargetMergeAvoidanceUnrestricted`. -/
theorem polyTimeReducible_partition_multiTargetUnrestricted :
    PolyTimeReducible (encList encNat) encMultiTargetDecision
      Cslib.Complexity.Partition MultiTargetMergeAvoidanceUnrestricted :=
  ⟨partitionToMultiTarget, computableInPolyTime_partitionToMultiTarget,
    fun l ↦ (partitionToMultiTarget_mem_unrestricted_iff l).symm⟩

/-- **Theorem 2.1 (`main.tex:530-532`)**: Multi-target merge avoidance is NP-hard under
polynomial-time many-one reductions. -/
theorem multiTargetMergeAvoidance_npHard :
    NPHard encMultiTargetDecision MultiTargetMergeAvoidance :=
  Partition_npHard.trans polyTimeReducible_partition_multiTarget

/-- Unrestricted nonnegative variant of Theorem 2.1: dropping the strict positivity guard preserves
NP-hardness. -/
theorem multiTargetMergeAvoidanceUnrestricted_npHard :
    NPHard encMultiTargetDecision MultiTargetMergeAvoidanceUnrestricted :=
  Partition_npHard.trans polyTimeReducible_partition_multiTargetUnrestricted

/-- Optimization-problem formulation of Theorem 2.1 (`main.tex:521`, `530-532`): if any
polynomial-time algorithm computes `minTransactions` exactly on all balanced positive instances,
then `P = NP` for every encoding. -/
theorem no_polyTime_minTransactions_unless_P_eq_NP
    (alg : MultiTargetInstance → ℕ)
    (hpoly : ComputableInPolyTime alg encMultiTarget encNat)
    (hcorrect : ∀ x : MultiTargetInstance,
      x.IsBalanced → x.IsPositive → alg x = x.minTransactions)
    {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc := by
  have hpartP : Cslib.Complexity.Partition ∈ P (encList encNat) := by
    let dec : List ℕ → Bool := fun l ↦
      decide (alg (partitionToMultiTarget l).toInstance ≤ (partitionToMultiTarget l).bound)
    have htoInst : ComputableInPolyTime
        (fun l ↦ (partitionToMultiTarget l).toInstance) (encList encNat) encMultiTarget := by
      have hp := computableInPolyTime_partitionToMultiTarget
      have htuple : ComputableInPolyTime
          (fun l ↦ ((partitionToMultiTarget l).inputs,
            ((partitionToMultiTarget l).outputs, (partitionToMultiTarget l).bound)))
          (encList encNat) (encPair (encList encNat) (encPair (encList encNat) encNat)) :=
        ComputableInPolyTime.of_enc_eq hp fun _ ↦ rfl
      have hin := (ComputableInPolyTime.fst _ _).comp htuple
      have hout := (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp htuple)
      exact ComputableInPolyTime.of_enc_eq (hin.prod hout) fun _ ↦ rfl
    have hbound : ComputableInPolyTime
        (fun l ↦ (partitionToMultiTarget l).bound) (encList encNat) encNat := by
      have htuple : ComputableInPolyTime
          (fun l ↦ ((partitionToMultiTarget l).inputs,
            ((partitionToMultiTarget l).outputs, (partitionToMultiTarget l).bound)))
          (encList encNat) (encPair (encList encNat) (encPair (encList encNat) encNat)) :=
        ComputableInPolyTime.of_enc_eq computableInPolyTime_partitionToMultiTarget fun _ ↦ rfl
      exact (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp htuple)
    have hdec : ComputableInPolyTime dec (encList encNat) encBool :=
      ComputableInPolyTime.binary_le' (hpoly.comp htoInst) hbound
    refine ⟨dec, hdec, fun l ↦ ?_⟩
    have hbal := partitionToMultiTarget_isBalanced l
    have hpos := partitionToMultiTarget_isPositive l
    rw [← partitionToMultiTarget_mem_iff l]
    simp only [dec, decide_eq_true_eq, hcorrect _ hbal hpos, MultiTargetMergeAvoidance,
      Set.mem_ofPred_eq, hpos, true_and]
    constructor
    · rintro ⟨m, hm, hle⟩
      exact (minTransactions_le hm).trans hle
    · intro hle
      obtain ⟨m, hm, hmin⟩ := exists_optimalRouting_of_isBalanced _ hbal
      exact ⟨m, hm, hmin ▸ hle⟩
  exact Partition_npComplete.P_eq_NP_of_mem_P hpartP enc

/-! ### Non-Degenerate Witnesses -/

/-- Non-degenerate YES witness: `inputs = [3, 2, 4]`, `outputs = [5, 4]`, `bound = 3` admits a
valid routing of transaction count `3` (`m = [[3, 0], [2, 0], [0, 4]]`). -/
theorem multiTarget_yes_witness :
    (⟨[3, 2, 4], [5, 4], 3⟩ : MultiTargetDecisionInstance) ∈ MultiTargetMergeAvoidance := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro s hs
    simp only [MultiTargetDecisionInstance.toInstance, List.mem_cons, List.not_mem_nil,
      or_false] at hs
    omega
  · intro t ht
    simp only [MultiTargetDecisionInstance.toInstance, List.mem_cons, List.not_mem_nil,
      or_false] at ht
    omega
  let m : Matrix (Fin 3) (Fin 2) ℕ := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 3
    | 1, 0 => 2
    | 2, 1 => 4
    | _, _ => 0
  refine ⟨m, ⟨?_, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro j; fin_cases j <;> decide
  · decide

/-- Non-degenerate NO witness: `inputs = [3, 1]`, `outputs = [2, 2]`, `bound = 2` is balanced and
positive, yet admits no valid routing with at most `2` transactions (matching `[3, 1] ∉ Partition`).
-/
theorem multiTarget_no_witness :
    (⟨[3, 1], [2, 2], 2⟩ : MultiTargetDecisionInstance) ∉ MultiTargetMergeAvoidance := by
  intro hmem
  have hpart := (multiTarget_twoEqualOutputs_iff_partition [3, 1] (by simp) (by decide)).mp hmem.2
  rw [mem_Partition_iff_sublist] at hpart
  obtain ⟨s, hs, hsum⟩ := hpart
  have hmem_s := List.mem_sublists.mpr hs
  simp only [List.sublists, List.foldr_cons, List.foldr_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hmem_s
  rcases hmem_s with rfl | rfl | rfl | rfl <;> simp at hsum

end Papers.arxiv_2101_00851
