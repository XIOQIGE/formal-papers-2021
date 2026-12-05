module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sravanthi Chede, Anil Shukla, "Extending
   Merge Resolution to a Family of Proof Systems", arXiv:2112.11044,
   https://arxiv.org/abs/2112.11044. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11044.MResT
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Completion Formulas (`CR_n`) and Regular `MRes-T` Witness for `CR_2`

This module defines the Completion Formula QBF family `CR_n` (`completionQBF n`, Section 6 of
`arXiv:2112.11044`, `samplepaper.tex:920-926`), proves its well-formedness and unconditional
falsity, and provides a concrete verified 26-line regular `MRes-T` refutation of `CR_2`
(`cr2_regular_refutation`) witnessing joint non-vacuity of the regular `MRes-R` lower bound.

## Main definitions

- `Papers.arxiv_2112_11044.CRVar`: variable type for `CR_n`.
- `Papers.arxiv_2112_11044.completionQBF`: the Completion Formula `CR_n`.
- `Papers.arxiv_2112_11044.cr2Refutation`: concrete 26-line regular `MRes-T` refutation of `CR_2`.

## Main results

- `Papers.arxiv_2112_11044.completionQBF_wellFormed`: `CR_n` is well-formed.
- `Papers.arxiv_2112_11044.completionQBF_isFalse`: `CR_n` is false for all `n`.
- `Papers.arxiv_2112_11044.cr2_regular_refutation`: verified regular `MRes-T` refutation of
  `CR_2`.
-/

public section

namespace Papers.arxiv_2112_11044

open Cslib.Logic.PL

/-! ### Completion Formulas `CR_n` (`samplepaper.tex:920-926`) -/

/-- Variables of the completion formula `CR_n`: existential matrix variables `x_{ij}`, universal
variable `z`, and existential right-of-`z` variables `a_i` and `b_j`. -/
inductive CRVar (n : ℕ) where
  /-- Existential variable `x_{ij}` to the left of `z`. -/
  | x (i j : Fin n)
  /-- The unique universal variable `z`. -/
  | z
  /-- Existential row variable `a_i` to the right of `z`. -/
  | a (i : Fin n)
  /-- Existential column variable `b_j` to the right of `z`. -/
  | b (j : Fin n)
  deriving DecidableEq

/-- Predicate identifying the right-of-`z` existential variables `A ∪ B`. -/
@[expose] def CRVar.isAB {n : ℕ} : CRVar n → Prop
  | .a _ => True
  | .b _ => True
  | _ => False

/-- `CRVar.x` is not in `A ∪ B`. -/
@[simp] theorem CRVar.isAB_x {n : ℕ} (i j : Fin n) : (CRVar.x i j).isAB ↔ False := Iff.rfl

/-- `CRVar.z` is not in `A ∪ B`. -/
@[simp] theorem CRVar.isAB_z {n : ℕ} : (CRVar.z (n := n)).isAB ↔ False := Iff.rfl

/-- `CRVar.a` is in `A ∪ B`. -/
@[simp] theorem CRVar.isAB_a {n : ℕ} (i : Fin n) : (CRVar.a i).isAB ↔ True := Iff.rfl

/-- `CRVar.b` is in `A ∪ B`. -/
@[simp] theorem CRVar.isAB_b {n : ℕ} (j : Fin n) : (CRVar.b j).isAB ↔ True := Iff.rfl

instance {n : ℕ} : DecidablePred (@CRVar.isAB n) := fun v ↦ by
  cases v <;> simp only [CRVar.isAB] <;> infer_instance

/-- The set `A ∪ B` of variables to the right of `z` in `CR_n`. -/
@[expose] def crABSet (n : ℕ) : Set (CRVar n) := {v | v.isAB}

/-- Membership in `crABSet n`. -/
@[simp] theorem mem_crABSet_iff {n : ℕ} {v : CRVar n} : v ∈ crABSet n ↔ v.isAB := Iff.rfl

/-- Clause `A_{ij} = x_{ij} ∨ z ∨ a_i` (`samplepaper.tex:924`). -/
@[expose] def crClauseA {n : ℕ} (i j : Fin n) : Clause (CRVar n) :=
  [(.x i j, true), (.z, true), (.a i, true)]

/-- `(x_{ij}, true)` occurs in `A_{ij}`. -/
@[simp] theorem mem_crClauseA_x {n : ℕ} (i j : Fin n) : (.x i j, true) ∈ crClauseA i j := by
  simp [crClauseA]

/-- `(z, true)` occurs in `A_{ij}`. -/
@[simp] theorem mem_crClauseA_z {n : ℕ} (i j : Fin n) : (.z, true) ∈ crClauseA i j := by
  simp [crClauseA]

/-- `(a_i, true)` occurs in `A_{ij}`. -/
@[simp] theorem mem_crClauseA_a {n : ℕ} (i j : Fin n) : (.a i, true) ∈ crClauseA i j := by
  simp [crClauseA]

/-- Clause `B_{ij} = ¬x_{ij} ∨ ¬z ∨ b_j` (`samplepaper.tex:924`). -/
@[expose] def crClauseB {n : ℕ} (i j : Fin n) : Clause (CRVar n) :=
  [(.x i j, false), (.z, false), (.b j, true)]

/-- `(x_{ij}, false)` occurs in `B_{ij}`. -/
@[simp] theorem mem_crClauseB_x {n : ℕ} (i j : Fin n) : (.x i j, false) ∈ crClauseB i j := by
  simp [crClauseB]

/-- `(z, false)` occurs in `B_{ij}`. -/
@[simp] theorem mem_crClauseB_z {n : ℕ} (i j : Fin n) : (.z, false) ∈ crClauseB i j := by
  simp [crClauseB]

/-- `(b_j, true)` occurs in `B_{ij}`. -/
@[simp] theorem mem_crClauseB_b {n : ℕ} (i j : Fin n) : (.b j, true) ∈ crClauseB i j := by
  simp [crClauseB]

/-- Clause `L_A = ¬a_0 ∨ … ∨ ¬a_{n-1}` (`samplepaper.tex:926`). -/
@[expose] def crClauseLA (n : ℕ) : Clause (CRVar n) :=
  (List.finRange n).map fun i ↦ (.a i, false)

/-- No positive literal occurs in `L_A`. -/
@[simp] theorem not_mem_crClauseLA_true {n : ℕ} (v : CRVar n) : (v, true) ∉ crClauseLA n := by
  simp [crClauseLA]

/-- Negative literals in `L_A` are exactly `(a_i, false)`. -/
theorem mem_crClauseLA_false_iff {n : ℕ} {v : CRVar n} :
    (v, false) ∈ crClauseLA n ↔ ∃ i : Fin n, v = .a i := by
  simp [crClauseLA, eq_comm]

/-- Clause `L_B = ¬b_0 ∨ … ∨ ¬b_{n-1}` (`samplepaper.tex:926`). -/
@[expose] def crClauseLB (n : ℕ) : Clause (CRVar n) :=
  (List.finRange n).map fun j ↦ (.b j, false)

/-- No positive literal occurs in `L_B`. -/
@[simp] theorem not_mem_crClauseLB_true {n : ℕ} (v : CRVar n) : (v, true) ∉ crClauseLB n := by
  simp [crClauseLB]

/-- Negative literals in `L_B` are exactly `(b_j, false)`. -/
theorem mem_crClauseLB_false_iff {n : ℕ} {v : CRVar n} :
    (v, false) ∈ crClauseLB n ↔ ∃ j : Fin n, v = .b j := by
  simp [crClauseLB, eq_comm]

/-- The Completion Formula `CR_n` (`samplepaper.tex:920-926`). -/
@[expose] def completionQBF (n : ℕ) : PCNF (CRVar n) where
  prefixList :=
    ((List.finRange n).flatMap fun i ↦ (List.finRange n).map fun j ↦ (CRVar.x i j, true)) ++
    [(.z, false)] ++
    ((List.finRange n).map fun i ↦ (CRVar.a i, true)) ++
    ((List.finRange n).map fun j ↦ (CRVar.b j, true))
  matrix :=
    ((List.finRange n).flatMap fun i ↦
      (List.finRange n).flatMap fun j ↦ [crClauseA i j, crClauseB i j]) ++
    [crClauseLA n, crClauseLB n]

section CRProperties

variable {n : ℕ}

/-- Characterization of matrix clauses of `completionQBF n`. -/
theorem mem_completionQBF_matrix_iff {c : Clause (CRVar n)} :
    c ∈ (completionQBF n).matrix ↔
      (∃ i j, c = crClauseA i j) ∨ (∃ i j, c = crClauseB i j) ∨
      c = crClauseLA n ∨ c = crClauseLB n := by
  simp only [completionQBF, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (⟨i, j, rfl | rfl⟩ | rfl | rfl)
    · exact Or.inl ⟨i, j, rfl⟩
    · exact Or.inr (Or.inl ⟨i, j, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | rfl | rfl)
    · exact Or.inl ⟨i, j, Or.inl rfl⟩
    · exact Or.inl ⟨i, j, Or.inr rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- Every variable of `CRVar n` appears in `(completionQBF n).prefixVars`. -/
theorem mem_completionQBF_prefixVars (v : CRVar n) : v ∈ (completionQBF n).prefixVars := by
  simp only [PCNF.prefixVars_eq_map, completionQBF, List.map_append, List.map_flatMap, List.map_map,
    List.map_cons, List.map_nil, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_finRange, true_and, Function.comp_apply, List.mem_cons, List.not_mem_nil, or_false]
  cases v with
  | x i j => exact Or.inl (Or.inl (Or.inl ⟨i, j, rfl⟩))
  | z => exact Or.inl (Or.inl (Or.inr rfl))
  | a i => exact Or.inl (Or.inr ⟨i, rfl⟩)
  | b j => exact Or.inr ⟨j, rfl⟩

/-- `v` is universal in `completionQBF n` iff `v = .z`. -/
@[simp] theorem completionQBF_isUniversal_iff {v : CRVar n} :
    (completionQBF n).isUniversal v ↔ v = .z := by
  simp only [PCNF.isUniversal_iff_mem, completionQBF, List.mem_append, List.mem_flatMap,
    List.mem_map, List.mem_finRange, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    Bool.true_eq_false, and_false, exists_false, false_or, and_true]

/-- `v` is existential in `completionQBF n` iff `v ≠ .z`. -/
@[simp] theorem completionQBF_isExistential_iff {v : CRVar n} :
    (completionQBF n).isExistential v ↔ v ≠ .z := by
  simp only [PCNF.isExistential_iff_mem, completionQBF, List.mem_append, List.mem_flatMap,
    List.mem_map, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, and_true]
  cases v <;> simp

/-- Helper: `prefixVars` of `completionQBF n` has no duplicates. -/
private theorem completionQBF_nodup_prefixVars (n : ℕ) :
    ((completionQBF n).prefixList.map Prod.fst).Nodup := by
  simp only [completionQBF, List.map_append, List.map_flatMap, List.map_map, List.map_cons,
    List.map_nil, Function.comp_def]
  have hX : ((List.finRange n).flatMap fun i ↦
      (List.finRange n).map fun j ↦ CRVar.x i j).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i _ ↦ (List.nodup_finRange n).map (fun _ _ h ↦ by cases h; rfl), ?_⟩
    exact (List.nodup_finRange n).pairwise_of_forall_ne fun i _ i' _ hne v hv1 hv2 ↦ by
      simp only [List.mem_map, List.mem_finRange, true_and] at hv1 hv2
      obtain ⟨_, rfl⟩ := hv1
      obtain ⟨_, h⟩ := hv2
      cases h
      exact hne rfl
  have hA : ((List.finRange n).map CRVar.a).Nodup :=
    (List.nodup_finRange n).map (fun _ _ h ↦ by cases h; rfl)
  have hB : ((List.finRange n).map CRVar.b).Nodup :=
    (List.nodup_finRange n).map (fun _ _ h ↦ by cases h; rfl)
  refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨List.nodup_append.2 ⟨hX, List.nodup_singleton _,
    fun v hv1 w hv2 heq ↦ ?_⟩, hA, fun v hv1 w hv2 heq ↦ ?_⟩, hB, fun v hv1 w hv2 heq ↦ ?_⟩
  · subst heq
    simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at hv1 hv2
    obtain ⟨_, _, h⟩ := hv1; rw [hv2] at h; cases h
  · subst heq
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at hv1 hv2
    obtain ⟨_, rfl⟩ := hv2
    rcases hv1 with ⟨_, _, h⟩ | h <;> cases h
  · subst heq
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at hv1 hv2
    obtain ⟨_, rfl⟩ := hv2
    rcases hv1 with (⟨_, _, h⟩ | h) | ⟨_, h⟩ <;> cases h

/-- `completionQBF n` is well-formed for every `n : ℕ`. -/
theorem completionQBF_wellFormed (n : ℕ) : (completionQBF n).WellFormed where
  nodup_prefix := completionQBF_nodup_prefixVars n
  closed_matrix := fun _ _ l _ ↦ mem_completionQBF_prefixVars l.1
  nonTaut_matrix := fun c hc ↦ by
    rcases mem_completionQBF_matrix_iff.1 hc with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | rfl | rfl
    · intro w ⟨_, hf⟩
      simp [crClauseA] at hf
    · intro w ⟨ht, hf⟩
      simp only [crClauseB, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ht hf
      rcases ht with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩
      · cases h
      · cases h
      · rcases hf with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
    · intro w ⟨ht, _⟩
      simp [crClauseLA] at ht
    · intro w ⟨ht, _⟩
      simp [crClauseLB] at ht

/-- Helper: decomposition of `(completionQBF n).prefixVars` around `z`. -/
private theorem completionQBF_prefixVars_split (n : ℕ) :
    ∃ (X tail : List (CRVar n)),
      (completionQBF n).prefixVars = X ++ (.z :: tail) ∧
      (∀ i j, CRVar.x i j ∈ X) ∧
      CRVar.z ∉ X ∧
      (∀ i, CRVar.a i ∉ X) ∧
      (∀ j, CRVar.b j ∉ X) := by
  refine ⟨(List.finRange n).flatMap fun i ↦ (List.finRange n).map fun j ↦ CRVar.x i j,
    (List.finRange n).map CRVar.a ++ (List.finRange n).map CRVar.b, ?_, ?_, ?_, ?_, ?_⟩
  · simp [PCNF.prefixVars_eq_map, completionQBF, List.map_flatMap, List.map_map,
      Function.comp_def, List.append_assoc]
  · intro i j; simp
  · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and, not_exists]
    intro _ _ h; cases h
  · intro i
    simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and, not_exists]
    intro _ _ h; cases h
  · intro j
    simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and, not_exists]
    intro _ _ h; cases h

/-- Every `x_{ij}` precedes `z` in the quantifier prefix of `completionQBF n`. -/
theorem completionQBF_ltQ_x_z (i j : Fin n) : (completionQBF n).ltQ (.x i j) .z := by
  obtain ⟨X, tail, hpv, hxX, hzNotX, -, -⟩ := completionQBF_prefixVars_split n
  simp only [PCNF.ltQ_iff_varIndex, PCNF.varIndex_eq_idxOf, hpv]
  rw [List.idxOf_append_of_mem (hxX i j), List.idxOf_append_of_notMem hzNotX, List.idxOf_cons_self]
  have := List.idxOf_lt_length_of_mem (hxX i j)
  omega

/-- `z` precedes every `a_i` in the quantifier prefix of `completionQBF n`. -/
theorem completionQBF_ltQ_z_a (i : Fin n) : (completionQBF n).ltQ .z (.a i) := by
  obtain ⟨X, tail, hpv, -, hzNotX, haNotX, -⟩ := completionQBF_prefixVars_split n
  simp only [PCNF.ltQ_iff_varIndex, PCNF.varIndex_eq_idxOf, hpv]
  rw [List.idxOf_append_of_notMem hzNotX, List.idxOf_append_of_notMem (haNotX i),
    List.idxOf_cons_self, List.idxOf_cons_ne _ (by intro h; cases h)]
  omega

/-- `z` precedes every `b_j` in the quantifier prefix of `completionQBF n`. -/
theorem completionQBF_ltQ_z_b (j : Fin n) : (completionQBF n).ltQ .z (.b j) := by
  obtain ⟨X, tail, hpv, -, hzNotX, -, hbNotX⟩ := completionQBF_prefixVars_split n
  simp only [PCNF.ltQ_iff_varIndex, PCNF.varIndex_eq_idxOf, hpv]
  rw [List.idxOf_append_of_notMem hzNotX, List.idxOf_append_of_notMem (hbNotX j),
    List.idxOf_cons_self, List.idxOf_cons_ne _ (by intro h; cases h)]
  omega

/-- The universal variable `z` precedes every variable in `A ∪ B`. -/
theorem completionQBF_ltQ_z_of_isAB {v : CRVar n} (hv : v.isAB) :
    (completionQBF n).ltQ .z v := by
  cases v with
  | x _ _ => cases hv
  | z => cases hv
  | a i => exact completionQBF_ltQ_z_a i
  | b j => exact completionQBF_ltQ_z_b j

/-- Existential subclauses of the four clause types of `CR_n`. -/
@[simp] theorem completionQBF_exSub_A (i j : Fin n) :
    (completionQBF n).existentialSubclause (crClauseA i j) = [(.x i j, true), (.a i, true)] := by
  simp [PCNF.existentialSubclause_eq_filter, crClauseA]

@[simp] theorem completionQBF_exSub_B (i j : Fin n) :
    (completionQBF n).existentialSubclause (crClauseB i j) = [(.x i j, false), (.b j, true)] := by
  simp [PCNF.existentialSubclause_eq_filter, crClauseB]

@[simp] theorem completionQBF_exSub_LA (n : ℕ) :
    (completionQBF n).existentialSubclause (crClauseLA n) = crClauseLA n := by
  simp only [PCNF.existentialSubclause_eq_filter, crClauseLA, List.filter_eq_self, List.mem_map,
    List.mem_finRange, true_and, forall_exists_index]
  intro _ _ h; subst h; simp

@[simp] theorem completionQBF_exSub_LB (n : ℕ) :
    (completionQBF n).existentialSubclause (crClauseLB n) = crClauseLB n := by
  simp only [PCNF.existentialSubclause_eq_filter, crClauseLB, List.filter_eq_self, List.mem_map,
    List.mem_finRange, true_and, forall_exists_index]
  intro _ _ h; subst h; simp

/-- Falsifying `z`-literals of the four clause types of `CR_n`. -/
@[simp] theorem falsifyingLit_crClauseA (i j : Fin n) :
    PCNF.falsifyingLit (crClauseA i j) .z = some false := by
  simp [PCNF.falsifyingLit_eq_ite, crClauseA]

@[simp] theorem falsifyingLit_crClauseB (i j : Fin n) :
    PCNF.falsifyingLit (crClauseB i j) .z = some true := by
  simp [PCNF.falsifyingLit_eq_ite, crClauseB]

@[simp] theorem falsifyingLit_crClauseLA (n : ℕ) :
    PCNF.falsifyingLit (crClauseLA n) .z = none := by
  simp [PCNF.falsifyingLit_eq_ite, crClauseLA]

@[simp] theorem falsifyingLit_crClauseLB (n : ℕ) :
    PCNF.falsifyingLit (crClauseLB n) .z = none := by
  simp [PCNF.falsifyingLit_eq_ite, crClauseLB]

/-- `completionQBF n` is false for every `n : ℕ` (the universal player wins by setting `z = 0`
if every row has a `0`, and `z = 1` otherwise). -/
theorem completionQBF_isFalse (n : ℕ) : (completionQBF n).IsFalse := by
  classical
  have hΦ := completionQBF_wellFormed n
  refine (hΦ.isFalse_iff_exists_countermodel).2 ?_
  let H : CRVar n → (CRVar n → Bool) → Option Bool := fun w α ↦
    if w = .z then
      if ∀ i : Fin n, ∃ j : Fin n, α (.x i j) = false then some false else some true
    else none
  refine ⟨H, ?_, ?_⟩
  · intro u hu α β hαβ
    have huz : u = .z := completionQBF_isUniversal_iff.1 hu
    subst huz
    have hxEq : ∀ i j : Fin n, α (.x i j) = β (.x i j) := fun i j ↦
      hαβ (.x i j) ((hΦ.mem_leftExistentials_iff hu).2
        ⟨by simp, completionQBF_ltQ_x_z i j⟩)
    simp only [H, ↓reduceIte, hxEq]
  · intro α β hβEx hβUn
    rw [Bool.eq_false_iff]
    intro hmat
    have hsat := (CNF.eval_eq_true_iff β (completionQBF n).matrix).1 hmat
    by_cases hrow : ∀ i : Fin n, ∃ j : Fin n, α (.x i j) = false
    · have hβz : β .z = false := hβUn .z (by simp) false (by simp [H, hrow])
      have hLA : (crClauseLA n).eval β = true :=
        hsat _ (mem_completionQBF_matrix_iff.2 (Or.inr (Or.inr (Or.inl rfl))))
      obtain ⟨l, hlMem, hlVal⟩ := (Clause.eval_eq_true_iff _ _).1 hLA
      simp only [crClauseLA, List.mem_map, List.mem_finRange, true_and] at hlMem
      obtain ⟨i, rfl⟩ := hlMem
      have hβa : β (.a i) = false := by simpa [Literal.eval] using hlVal
      obtain ⟨j, hxj⟩ := hrow i
      have hA : (crClauseA i j).eval β = true :=
        hsat _ (mem_completionQBF_matrix_iff.2 (Or.inl ⟨i, j, rfl⟩))
      have hβx : β (.x i j) = false := (hβEx (.x i j) (by simp)).trans hxj
      simp [crClauseA, Clause.eval, Literal.eval, hβx, hβz, hβa] at hA
    · push Not at hrow
      obtain ⟨i₀, hi₀⟩ := hrow
      have hnotRow : ¬ (∀ i : Fin n, ∃ j : Fin n, α (.x i j) = false) := by
        intro h; obtain ⟨j, hj⟩ := h i₀; exact hi₀ j hj
      have hβz : β .z = true := hβUn .z (by simp) true (by simp [H, hnotRow])
      have hLB : (crClauseLB n).eval β = true :=
        hsat _ (mem_completionQBF_matrix_iff.2 (Or.inr (Or.inr (Or.inr rfl))))
      obtain ⟨l, hlMem, hlVal⟩ := (Clause.eval_eq_true_iff _ _).1 hLB
      simp only [crClauseLB, List.mem_map, List.mem_finRange, true_and] at hlMem
      obtain ⟨j, rfl⟩ := hlMem
      have hβb : β (.b j) = false := by simpa [Literal.eval] using hlVal
      have hB : (crClauseB i₀ j).eval β = true :=
        hsat _ (mem_completionQBF_matrix_iff.2 (Or.inr (Or.inl ⟨i₀, j, rfl⟩)))
      have hβx : β (.x i₀ j) = true := by
        rw [hβEx (.x i₀ j) (by simp)]
        cases h : α (.x i₀ j) with
        | false => exact absurd h (hi₀ j)
        | true => rfl
      simp [crClauseB, Clause.eval, Literal.eval, hβx, hβz, hβb] at hB

end CRProperties

/-! ### Non-Vacuity Witness: Concrete Verified Regular `MRes-T` Refutation of `CR_2` -/

section CR2Witness

/-- Explicit 26-line ordered `(clause, step)` list refuting `completionQBF 2` regularly. -/
@[expose] def cr2Steps : List (Clause (CRVar 2) × MResStep (CRVar 2)) :=
  let i0 : Fin 2 := ⟨0, by decide⟩
  let i1 : Fin 2 := ⟨1, by decide⟩
  let c0 : Clause (CRVar 2) := [(.x i0 i0, true), (.a i0, true)]
  let c1 : Clause (CRVar 2) := [(.x i0 i1, true), (.a i0, true)]
  let c2 : Clause (CRVar 2) := [(.x i1 i0, true), (.a i1, true)]
  let c3 : Clause (CRVar 2) := [(.x i1 i1, true), (.a i1, true)]
  let c4 : Clause (CRVar 2) := crClauseLA 2
  let c5 : Clause (CRVar 2) := [(.x i0 i0, false), (.b i0, true)]
  let c6 : Clause (CRVar 2) := [(.x i0 i1, false), (.b i1, true)]
  let c7 : Clause (CRVar 2) := [(.x i1 i0, false), (.b i0, true)]
  let c8 : Clause (CRVar 2) := [(.x i1 i1, false), (.b i1, true)]
  let c9 : Clause (CRVar 2) := crClauseLB 2
  let c10 := c0.resolvent c4 (.a i0)
  let c11 := c1.resolvent c4 (.a i0)
  let c12 := c2.resolvent c10 (.a i1)
  let c13 := c3.resolvent c10 (.a i1)
  let c14 := c2.resolvent c11 (.a i1)
  let c15 := c3.resolvent c11 (.a i1)
  let c16 := c5.resolvent c9 (.b i0)
  let c17 := c7.resolvent c9 (.b i0)
  let c18 := c6.resolvent c16 (.b i1)
  let c19 := c8.resolvent c17 (.b i1)
  let c20 := c14.resolvent c18 (.x i0 i1)
  let c21 := c12.resolvent c20 (.x i0 i0)
  let c22 := c15.resolvent c18 (.x i0 i1)
  let c23 := c13.resolvent c22 (.x i0 i0)
  let c24 := c23.resolvent c19 (.x i1 i1)
  let c25 := c21.resolvent c24 (.x i1 i0)
  [ (c0, .axiomStep (crClauseA i0 i0)),
    (c1, .axiomStep (crClauseA i0 i1)),
    (c2, .axiomStep (crClauseA i1 i0)),
    (c3, .axiomStep (crClauseA i1 i1)),
    (c4, .axiomStep (crClauseLA 2)),
    (c5, .axiomStep (crClauseB i0 i0)),
    (c6, .axiomStep (crClauseB i0 i1)),
    (c7, .axiomStep (crClauseB i1 i0)),
    (c8, .axiomStep (crClauseB i1 i1)),
    (c9, .axiomStep (crClauseLB 2)),
    (c10, .resStep 0 4 (.a i0)),
    (c11, .resStep 1 4 (.a i0)),
    (c12, .resStep 2 10 (.a i1)),
    (c13, .resStep 3 10 (.a i1)),
    (c14, .resStep 2 11 (.a i1)),
    (c15, .resStep 3 11 (.a i1)),
    (c16, .resStep 5 9 (.b i0)),
    (c17, .resStep 7 9 (.b i0)),
    (c18, .resStep 6 16 (.b i1)),
    (c19, .resStep 8 17 (.b i1)),
    (c20, .resStep 14 18 (.x i0 i1)),
    (c21, .resStep 12 20 (.x i0 i0)),
    (c22, .resStep 15 18 (.x i0 i1)),
    (c23, .resStep 13 22 (.x i0 i0)),
    (c24, .resStep 23 19 (.x i1 i1)),
    (c25, .resStep 21 24 (.x i1 i0)) ]

/-- The 26-line `MRes-T` refutation of `completionQBF 2`. -/
@[expose] def cr2Refutation : List (MResRLine (CRVar 2) (tGraphRepr (CRVar 2))) :=
  stepsToMResTLines (completionQBF 2) cr2Steps

/-- Strict variable ordering witnessing regularity of `cr2Refutation`. -/
private def cr2PivotRank : CRVar 2 → ℕ
  | .a ⟨0, _⟩ => 0
  | .a ⟨1, _⟩ => 1
  | .b ⟨0, _⟩ => 0
  | .b ⟨1, _⟩ => 1
  | .x ⟨0, _⟩ ⟨1, _⟩ => 2
  | .x ⟨0, _⟩ ⟨0, _⟩ => 3
  | .x ⟨1, _⟩ ⟨1, _⟩ => 4
  | .x ⟨1, _⟩ ⟨0, _⟩ => 5
  | .z => 6

/-- Check syntactic non-tautologicality of a `CRVar 2` clause. -/
private def checkNonTautCR2 (c : Clause (CRVar 2)) : Bool :=
  let i0 : Fin 2 := ⟨0, by decide⟩
  let i1 : Fin 2 := ⟨1, by decide⟩
  !([CRVar.x i0 i0, .x i0 i1, .x i1 i0, .x i1 i1, .z, .a i0, .a i1, .b i0, .b i1].any fun w ↦
    decide ((w, true) ∈ c) && decide ((w, false) ∈ c))

private theorem nonTaut_of_checkNonTautCR2 {c : Clause (CRVar 2)} (h : checkNonTautCR2 c = true) :
    ClauseNonTautological c := by
  let i0 : Fin 2 := ⟨0, by decide⟩
  let i1 : Fin 2 := ⟨1, by decide⟩
  intro w ⟨ht, hf⟩
  simp only [checkNonTautCR2, Bool.not_eq_true', List.any_eq_false, List.mem_cons,
    List.not_mem_nil, or_false, Bool.and_eq_true, decide_eq_true_eq] at h
  have hw : w = .x i0 i0 ∨ w = .x i0 i1 ∨ w = .x i1 i0 ∨ w = .x i1 i1 ∨ w = .z ∨
      w = .a i0 ∨ w = .a i1 ∨ w = .b i0 ∨ w = .b i1 := by
    cases w with
    | x r c => fin_cases r <;> fin_cases c <;> simp [i0, i1]
    | z => simp
    | a r => fin_cases r <;> simp [i0, i1]
    | b c => fin_cases c <;> simp [i0, i1]
  exact h w hw ⟨ht, hf⟩

/-- Computable checker for every literal of `c` being existential in `completionQBF 2`. -/
private def checkAllExCR2 (c : Clause (CRVar 2)) : Bool :=
  c.all fun l ↦ decide (l.1 ≠ .z)

private theorem allEx_of_checkAllExCR2 {c : Clause (CRVar 2)} (h : checkAllExCR2 c = true) :
    ∀ l ∈ c, (completionQBF 2).isExistential l.1 := fun l hl ↦
  completionQBF_isExistential_iff.2 (of_decide_eq_true (List.all_eq_true.1 h l hl))

/-- Boolean checker verifying that every step in `cr2Steps` satisfies syntactic resolution
premises, clause equality, non-tautologicality, existentiality, and `ltQ` / pivot-rank ordering. -/
private def checkCR2Line (k : Fin cr2Steps.length) : Bool :=
  let entry := cr2Steps[k.1]'k.2
  checkNonTautCR2 entry.1 && checkAllExCR2 entry.1 &&
  match entry.2 with
  | .axiomStep c =>
      decide (c ∈ (completionQBF 2).matrix) &&
      decide (entry.1 = (completionQBF 2).existentialSubclause c)
  | .resStep a b v =>
      decide (a < k.1) && decide (b < k.1) && decide (v ≠ .z) &&
      if ha : a < cr2Steps.length then
        if hb : b < cr2Steps.length then
          decide ((v, true) ∈ (cr2Steps[a]'ha).1) &&
          decide ((v, false) ∈ (cr2Steps[b]'hb).1) &&
          decide (entry.1 = (cr2Steps[a]'ha).1.resolvent (cr2Steps[b]'hb).1 v) &&
          (match (cr2Steps[a]'ha).2 with
            | .axiomStep _ => true
            | .resStep _ _ va => decide (cr2PivotRank va < cr2PivotRank v)) &&
          (match (cr2Steps[b]'hb).2 with
            | .axiomStep _ => true
            | .resStep _ _ vb => decide (cr2PivotRank vb < cr2PivotRank v))
        else false
      else false

private theorem checkCR2Line_all : (List.finRange cr2Steps.length).all checkCR2Line = true := rfl

/-- Constant-strategy classification for lines `0..19` of `cr2Refutation`. -/
private def cr2ConstVal : ℕ → Option (Option Bool)
  | 0 | 1 | 2 | 3 | 10 | 11 | 12 | 13 | 14 | 15 => some (some false)
  | 4 | 9 => some none
  | 5 | 6 | 7 | 8 | 16 | 17 | 18 | 19 => some (some true)
  | _ => none

/-- Computable checker verifying that every `#`-union step (pivot in `A ∪ B`) of `cr2Steps`
combines two compatible constant strategies in `{some false, none}` or `{some true, none}`. -/
private def checkCR2Cons (k : Fin cr2Steps.length) : Bool :=
  match (cr2Steps[k.1]'k.2).2 with
  | .axiomStep _ => true
  | .resStep a b v =>
    if v.isAB then
      ((cr2ConstVal a == some (some false) || cr2ConstVal a == some none) &&
       (cr2ConstVal b == some (some false) || cr2ConstVal b == some none)) ||
      ((cr2ConstVal a == some (some true) || cr2ConstVal a == some none) &&
       (cr2ConstVal b == some (some true) || cr2ConstVal b == some none))
    else true

private theorem checkCR2Cons_all : (List.finRange cr2Steps.length).all checkCR2Cons = true := rfl

/-- Non-vacuity witness: `cr2Refutation` is a valid, regular `MRes-T` (hence `MRes-R`) refutation
of `completionQBF 2`, proving that the hypotheses of `theorem_lb` and `thm_reg_meresr_lower` are
jointly inhabited on a non-degenerate instance. -/
theorem cr2_regular_refutation :
    MResTRefutation (completionQBF 2) cr2Refutation ∧
    IsRegular (completionQBF 2) cr2Refutation := by
  let i0 : Fin 2 := ⟨0, by decide⟩
  let i1 : Fin 2 := ⟨1, by decide⟩
  let steps := cr2Steps.map Prod.snd
  have hlen : cr2Refutation.length = cr2Steps.length := by simp [cr2Refutation]
  have hget : ∀ k (hk : k < cr2Steps.length),
      cr2Refutation[k]'(by rw [hlen]; exact hk) =
        ⟨(cr2Steps[k]'hk).1,
          fun w ↦ lineTGraph (completionQBF 2) steps w k (by simpa [steps] using hk),
          (cr2Steps[k]'hk).2⟩ := fun k hk ↦ by
    simp [cr2Refutation, steps]
  have hcheck : ∀ k (hk : k < cr2Steps.length), checkCR2Line ⟨k, hk⟩ = true := fun k hk ↦
    List.all_eq_true.1 checkCR2Line_all ⟨k, hk⟩ (List.mem_finRange _)
  have hstepEval : ∀ k (hk : k < cr2Steps.length),
      let T := lineTGraph (completionQBF 2) steps .z k (by simpa [steps] using hk)
      match (cr2Steps[k]'hk).2 with
      | .axiomStep c => T.eval = fun _ ↦ PCNF.falsifyingLit c .z
      | .resStep a b v =>
        ∃ (ha : a < k) (hb : b < k),
          ((completionQBF 2).ltQ v .z →
            T.eval = Strategy.ite v
              (lineTGraph (completionQBF 2) steps .z b (by simp [steps]; omega)).eval
              (lineTGraph (completionQBF 2) steps .z a (by simp [steps]; omega)).eval) ∧
          ((completionQBF 2).ltQ .z v →
            T.eval = Strategy.union
              (lineTGraph (completionQBF 2) steps .z a (by simp [steps]; omega)).eval
              (lineTGraph (completionQBF 2) steps .z b (by simp [steps]; omega)).eval) := by
    intro k hk T
    have hc := hcheck k hk
    rcases hst : (cr2Steps[k]'hk).2 with c | ⟨a, b, v⟩
    · exact lineTGraph_eval_axiom (by simpa [steps] using hk) (by simp [steps, hst])
    · simp only [checkCR2Line, hst, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨_, _⟩, ⟨⟨⟨ha, hb⟩, _⟩, _⟩⟩ := hc
      refine ⟨ha, hb, ?_, ?_⟩
      · intro hlt
        exact lineTGraph_eval_res_ltQ (by simpa [steps] using hk) (by simp [steps, hst]) ha hb hlt
      · intro hgt
        exact lineTGraph_eval_res_not_ltQ (by simpa [steps] using hk) (by simp [steps, hst]) ha hb
          (Nat.not_lt_of_gt hgt)
  -- Verify constant strategies on lines 0..19 by strong induction
  have hconst : ∀ k (hk : k < cr2Steps.length) val, cr2ConstVal k = some val →
      (lineTGraph (completionQBF 2) steps .z k (by simpa [steps] using hk)).eval =
        fun _ ↦ val := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk val hcv
      have hev := hstepEval k hk
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
        _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
      · cases hcv; simpa [cr2Steps] using hev
      · cases hcv; simpa [cr2Steps] using hev
      · cases hcv; simpa [cr2Steps] using hev
      · cases hcv; simpa [cr2Steps] using hev
      · cases hcv; simpa [cr2Steps] using hev
      · cases hcv; simpa [cr2Steps] using hev
      · cases hcv; simpa [cr2Steps] using hev
      · cases hcv; simpa [cr2Steps] using hev
      · cases hcv; simpa [cr2Steps] using hev
      · cases hcv; simpa [cr2Steps] using hev
      · cases hcv
        have hs : (cr2Steps[10]'hk).2 = .resStep 0 4 (.a i0) := rfl
        rw [hs] at hev; obtain ⟨_, _, _, hun⟩ := hev
        rw [hun (completionQBF_ltQ_z_a i0), ih 0 (by omega) (by decide) _ rfl,
          ih 4 (by omega) (by decide) _ rfl]
        funext _; rfl
      · cases hcv
        have hs : (cr2Steps[11]'hk).2 = .resStep 1 4 (.a i0) := rfl
        rw [hs] at hev; obtain ⟨_, _, _, hun⟩ := hev
        rw [hun (completionQBF_ltQ_z_a i0), ih 1 (by omega) (by decide) _ rfl,
          ih 4 (by omega) (by decide) _ rfl]
        funext _; rfl
      · cases hcv
        have hs : (cr2Steps[12]'hk).2 = .resStep 2 10 (.a i1) := rfl
        rw [hs] at hev; obtain ⟨_, _, _, hun⟩ := hev
        rw [hun (completionQBF_ltQ_z_a i1), ih 2 (by omega) (by decide) _ rfl,
          ih 10 (by omega) (by decide) _ rfl]
        funext _; rfl
      · cases hcv
        have hs : (cr2Steps[13]'hk).2 = .resStep 3 10 (.a i1) := rfl
        rw [hs] at hev; obtain ⟨_, _, _, hun⟩ := hev
        rw [hun (completionQBF_ltQ_z_a i1), ih 3 (by omega) (by decide) _ rfl,
          ih 10 (by omega) (by decide) _ rfl]
        funext _; rfl
      · cases hcv
        have hs : (cr2Steps[14]'hk).2 = .resStep 2 11 (.a i1) := rfl
        rw [hs] at hev; obtain ⟨_, _, _, hun⟩ := hev
        rw [hun (completionQBF_ltQ_z_a i1), ih 2 (by omega) (by decide) _ rfl,
          ih 11 (by omega) (by decide) _ rfl]
        funext _; rfl
      · cases hcv
        have hs : (cr2Steps[15]'hk).2 = .resStep 3 11 (.a i1) := rfl
        rw [hs] at hev; obtain ⟨_, _, _, hun⟩ := hev
        rw [hun (completionQBF_ltQ_z_a i1), ih 3 (by omega) (by decide) _ rfl,
          ih 11 (by omega) (by decide) _ rfl]
        funext _; rfl
      · cases hcv
        have hs : (cr2Steps[16]'hk).2 = .resStep 5 9 (.b i0) := rfl
        rw [hs] at hev; obtain ⟨_, _, _, hun⟩ := hev
        rw [hun (completionQBF_ltQ_z_b i0), ih 5 (by omega) (by decide) _ rfl,
          ih 9 (by omega) (by decide) _ rfl]
        funext _; rfl
      · cases hcv
        have hs : (cr2Steps[17]'hk).2 = .resStep 7 9 (.b i0) := rfl
        rw [hs] at hev; obtain ⟨_, _, _, hun⟩ := hev
        rw [hun (completionQBF_ltQ_z_b i0), ih 7 (by omega) (by decide) _ rfl,
          ih 9 (by omega) (by decide) _ rfl]
        funext _; rfl
      · cases hcv
        have hs : (cr2Steps[18]'hk).2 = .resStep 6 16 (.b i1) := rfl
        rw [hs] at hev; obtain ⟨_, _, _, hun⟩ := hev
        rw [hun (completionQBF_ltQ_z_b i1), ih 6 (by omega) (by decide) _ rfl,
          ih 16 (by omega) (by decide) _ rfl]
        funext _; rfl
      · cases hcv
        have hs : (cr2Steps[19]'hk).2 = .resStep 8 17 (.b i1) := rfl
        rw [hs] at hev; obtain ⟨_, _, _, hun⟩ := hev
        rw [hun (completionQBF_ltQ_z_b i1), ih 8 (by omega) (by decide) _ rfl,
          ih 17 (by omega) (by decide) _ rfl]
        funext _; rfl
      · cases hcv
  constructor
  · -- Part 1: valid `MRes-T` refutation
    have hneCR2 : cr2Refutation ≠ [] := by simp [cr2Refutation, cr2Steps]
    refine ⟨?_, hneCR2, ?_⟩
    · intro k hk
      have hk' : k < cr2Steps.length := by rwa [← hlen]
      have hc := hcheck k hk'
      have hev := hstepEval k hk'
      rcases hst : (cr2Steps[k]'hk').2 with c | ⟨a, b, v⟩
      · have hst' : (cr2Refutation[k]'hk).step = .axiomStep c := by rw [hget k hk']; exact hst
        rw [mresRLineValid_axiomStep_iff hst', hget k hk']
        simp only [checkCR2Line, hst, Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨hnt, hex⟩, hmem, hexSub⟩ := hc
        refine ⟨nonTaut_of_checkNonTautCR2 hnt, allEx_of_checkAllExCR2 hex,
          hmem, hexSub, fun w hw ↦ ?_⟩
        have hwz : w = .z := completionQBF_isUniversal_iff.1 hw
        subst hwz
        simpa [hst] using hev
      · have hst' : (cr2Refutation[k]'hk).step = .resStep a b v := by rw [hget k hk']; exact hst
        rw [mresRLineValid_resStep_iff hst', hget k hk']
        simp only [checkCR2Line, hst, Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨hnt, hex⟩, ⟨⟨⟨ha, hb⟩, hvz⟩, hrest⟩⟩ := hc
        have ha' : a < cr2Steps.length := Nat.lt_trans ha hk'
        have hb' : b < cr2Steps.length := Nat.lt_trans hb hk'
        simp only [ha', hb', ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hrest
        obtain ⟨⟨⟨⟨hmemA, hmemB⟩, hres⟩, _⟩, _⟩ := hrest
        refine ⟨nonTaut_of_checkNonTautCR2 hnt, allEx_of_checkAllExCR2 hex,
          ha, hb, completionQBF_isExistential_iff.2 hvz,
          by rw [hget a ha']; exact hmemA,
          by rw [hget b hb']; exact hmemB,
          by rw [hget a ha', hget b hb']; exact hres,
          fun w hw ↦ ?_⟩
        have hwz : w = .z := completionQBF_isUniversal_iff.1 hw
        subst hwz
        rw [hst] at hev
        obtain ⟨_, _, hite, hun⟩ := hev
        rw [hget a ha', hget b hb']
        refine ⟨fun hlt ↦ hite hlt, fun hgt ↦ ⟨?_, hun hgt⟩⟩
        have hvAB : v.isAB := by
          cases v with
          | x r c => exact absurd hgt (Nat.not_lt_of_gt (completionQBF_ltQ_x_z r c))
          | z => exact absurd rfl hvz
          | a _ => trivial
          | b _ => trivial
        have hcc := List.all_eq_true.1 checkCR2Cons_all ⟨k, hk'⟩ (List.mem_finRange _)
        simp only [checkCR2Cons, hst, hvAB, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
          beq_iff_eq] at hcc
        simp only [tGraphRepr_eval]
        rcases hcc with ⟨haF | haN, hbF | hbN⟩ | ⟨haT | haN, hbT | hbN⟩
        · rw [hconst a ha' _ haF, hconst b hb' _ hbF]; intro _; simp
        · rw [hconst a ha' _ haF, hconst b hb' _ hbN]; intro _; simp
        · rw [hconst a ha' _ haN, hconst b hb' _ hbF]; intro _; simp
        · rw [hconst a ha' _ haN, hconst b hb' _ hbN]; intro _; simp
        · rw [hconst a ha' _ haT, hconst b hb' _ hbT]; intro _; simp
        · rw [hconst a ha' _ haT, hconst b hb' _ hbN]; intro _; simp
        · rw [hconst a ha' _ haN, hconst b hb' _ hbT]; intro _; simp
        · rw [hconst a ha' _ haN, hconst b hb' _ hbN]; intro _; simp
    · rw [List.getLast_eq_getElem hneCR2]
      have h25 : cr2Refutation.length - 1 = 25 := by rw [hlen]; rfl
      simp only [h25, hget 25 (by decide)]
      rfl
  · -- Part 2: regularity via strict monotonicity of `cr2PivotRank` along parent edges
    have hRankEdge : ∀ p m (hp : p < cr2Steps.length) (hm : m < cr2Steps.length)
        a b vp vm a' b',
        ParentOf cr2Refutation p m →
        (cr2Steps[p]'hp).2 = .resStep a b vp →
        (cr2Steps[m]'hm).2 = .resStep a' b' vm →
        cr2PivotRank vp < cr2PivotRank vm := by
      intro p m hp hm a b vp vm a' b' hpar hsp hsm
      obtain ⟨_, u, w, v, hst, rfl | rfl⟩ := hpar
      · rw [hget m hm] at hst
        simp only [hsm, MResStep.resStep.injEq] at hst
        rcases hst with ⟨rfl, rfl, rfl⟩
        have hc := hcheck m hm
        simp only [checkCR2Line, hsm, Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨_, ⟨⟨⟨_, hb⟩, _⟩, hrest⟩⟩ := hc
        have hw' : b' < cr2Steps.length := Nat.lt_trans hb hm
        simp only [hp, hw', ↓reduceDIte, hsp, Bool.and_eq_true, decide_eq_true_eq] at hrest
        exact hrest.1.2
      · rw [hget m hm] at hst
        simp only [hsm, MResStep.resStep.injEq] at hst
        rcases hst with ⟨rfl, rfl, rfl⟩
        have hc := hcheck m hm
        simp only [checkCR2Line, hsm, Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨_, ⟨⟨⟨ha, _⟩, _⟩, hrest⟩⟩ := hc
        have hu' : a' < cr2Steps.length := Nat.lt_trans ha hm
        simp only [hu', hp, ↓reduceDIte, hsp, Bool.and_eq_true, decide_eq_true_eq] at hrest
        exact hrest.2
    have hRankReach : ∀ j m (hr : Reaches cr2Refutation j m) (hj : j < cr2Steps.length)
        (hm : m < cr2Steps.length) a b vj vm a' b',
        (cr2Steps[j]'hj).2 = .resStep a b vj →
        (cr2Steps[m]'hm).2 = .resStep a' b' vm →
        cr2PivotRank vj ≤ cr2PivotRank vm := by
      intro j m hr
      induction hr with
      | refl _ =>
        intro hj hm a b vj vm a' b' hsj hsm
        rw [hsj] at hsm; cases hsm; exact le_rfl
      | @step p m hjp hpm ih =>
        intro hj hm a b vj vm a' b' hsj hsm
        have hp' : p < cr2Steps.length := by rw [← hlen]; exact hjp.right_lt
        rcases hsp : (cr2Steps[p]'hp').2 with c | ⟨u, w, vp⟩
        · exfalso
          cases hjp with
          | refl _ => rw [hsj] at hsp; cases hsp
          | step _ hpar =>
            obtain ⟨_, _, _, _, hst, -⟩ := hpar
            rw [hget p hp'] at hst
            simp [hsp] at hst
        · exact le_trans (ih hj hp' a b vj vp u w hsj hsp)
            (le_of_lt (hRankEdge p m hp' hm u w vp vm a' b' hpm hsp hsm))
    intro i hi a b v hstep _ j hj a' b' ⟨p, hjp, hpi⟩ hstepJ
    have hi' : i < cr2Steps.length := by rwa [← hlen]
    have hj' : j < cr2Steps.length := by rwa [← hlen]
    have hp' : p < cr2Steps.length := by rw [← hlen]; exact hjp.right_lt
    rw [hget i hi'] at hstep
    rw [hget j hj'] at hstepJ
    dsimp only at hstep hstepJ
    rcases hsp : (cr2Steps[p]'hp').2 with c | ⟨u, w, vp⟩
    · cases hjp with
      | refl _ => rw [hstepJ] at hsp; cases hsp
      | step _ hpar =>
        obtain ⟨_, _, _, _, hst, -⟩ := hpar
        rw [hget p hp'] at hst; simp [hsp] at hst
    · have hle := hRankReach j p hjp hj' hp' a' b' v vp u w hstepJ hsp
      have hlt := hRankEdge p i hp' hi' u w vp v a b hpi hsp hstep
      omega

end CR2Witness

end Papers.arxiv_2112_11044
