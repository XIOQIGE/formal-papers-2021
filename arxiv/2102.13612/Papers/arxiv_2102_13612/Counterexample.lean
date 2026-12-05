module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aria Beaupré, Anthony Dickson, David Milan,
   Christin Sum, "On the inverse hull of a Markov shift", arXiv:2102.13612,
   https://arxiv.org/abs/2102.13612. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13612.Isomorphism

import Mathlib.Tactic.FinCases

/-!
# Counterexample for Missing Generation Hypothesis in Theorem 4.6 (`Markov.tex:390`)

This module constructs a concrete 9-element counterexample (under standard Lean axioms) establishing
the sharpness of the generation hypothesis repaired in `Characterization.lean` for Theorem 4.6
(`Markov.tex:390`) of Beaupré, Dickson, Milan, and Sum, *On the Inverse Hull of a Markov Shift*
(`arXiv:2102.13612v1`):

- `CounterexampleHull` is a 9-element combinatorial inverse subsemigroup of
  `(PartialPerm (Fin 4))ᵐᵒᵖ` (`isCombinatorial_counterexampleHull`) with a 2-element idempotent
  set `counterexampleIdempotents` satisfying axioms (O1)–(O5)
  (`isMarkovIdempotentSet_counterexampleIdempotents`), for which `HullLanguageSemigroup` has two
  distinct elements while `MarkovSemigroup (recoveredMatrix ...)` is a singleton `{0}`
  (`not_mulEquiv_hullLanguage_markovSemigroup_counterexample`, `nonGeneratingCounterexample`).

See `InfiniteCounterexample.lean` for the finite-alphabet version of Theorem 4.10 and the
infinite-alphabet counterexample.
-/

public section

namespace Papers.arxiv_2102_13612

open Set Semigroup InverseSemigroup
open scoped Papers.arxiv_2102_13612

/-! ### 1. Counterexample to Theorem 4.6 Without Generation (`Markov.tex:390`) -/

section NonGeneratingCounterexample

/-- The partial bijection $a : \{2, 3\} \to \{0, 1\}$ ($2 \mapsto 0$, $3 \mapsto 1$) in
`(PartialPerm (Fin 4))ᵐᵒᵖ`. -/
def ceGenA : (PartialPerm (Fin 4))ᵐᵒᵖ :=
  MulOpposite.op ⟨{
    toFun
      | 2 => some 0
      | 3 => some 1
      | _ => none
    invFun
      | 0 => some 2
      | 1 => some 3
      | _ => none
    inv := fun x y ↦ by fin_cases x <;> fin_cases y <;> decide }⟩

/-- The partial bijection $c = a|_{\{2\}} : \{2\} \to \{0\}$ in `(PartialPerm (Fin 4))ᵐᵒᵖ`. -/
def ceGenC : (PartialPerm (Fin 4))ᵐᵒᵖ :=
  MulOpposite.op ⟨{
    toFun
      | 2 => some 0
      | _ => none
    invFun
      | 0 => some 2
      | _ => none
    inv := fun x y ↦ by fin_cases x <;> fin_cases y <;> decide }⟩

private noncomputable def ceIdemE1 : (PartialPerm (Fin 4))ᵐᵒᵖ := leftPartialId {0, 1}
private noncomputable def ceIdemF : (PartialPerm (Fin 4))ᵐᵒᵖ := leftPartialId {2, 3}
private noncomputable def ceIdemE2 : (PartialPerm (Fin 4))ᵐᵒᵖ := leftPartialId {2}
private noncomputable def ceIdemD0 : (PartialPerm (Fin 4))ᵐᵒᵖ := leftPartialId {0}

private lemma ce_ext {f g : (PartialPerm (Fin 4))ᵐᵒᵖ}
    (h : ∀ x y : Fin 4, y ∈ f.unop.toPEquiv x ↔ y ∈ g.unop.toPEquiv x) : f = g :=
  MulOpposite.unop_injective (PartialPerm.ext_mem_iff h)

private lemma mem_toPEquiv_leftPartialId_iff {X : Type*} {A : Set X} {x y : X} :
    y ∈ (leftPartialId A).unop.toPEquiv x ↔ y = x ∧ x ∈ A := by
  rw [unop_leftPartialId, PartialPerm.mem_toPEquiv_partialId_iff]
  exact ⟨fun ⟨hx, hxy⟩ ↦ ⟨hxy.symm, hx⟩, fun ⟨hyx, hx⟩ ↦ ⟨hx, hyx.symm⟩⟩

private lemma mem_toPEquiv_op_mul_iff {X : Type*} (f g : (PartialPerm X)ᵐᵒᵖ) {x z : X} :
    z ∈ (f * g).unop.toPEquiv x ↔ ∃ y : X, y ∈ g.unop.toPEquiv x ∧ z ∈ f.unop.toPEquiv y := by
  change z ∈ (g.unop.toPEquiv.trans f.unop.toPEquiv) x ↔ _
  rw [PEquiv.mem_trans]

private lemma mem_toPEquiv_op_star_iff {X : Type*} (f : (PartialPerm X)ᵐᵒᵖ) {x y : X} :
    y ∈ (star f).unop.toPEquiv x ↔ x ∈ f.unop.toPEquiv y := by
  change y ∈ f.unop.toPEquiv.symm x ↔ x ∈ f.unop.toPEquiv y
  rw [Option.mem_def, PEquiv.eq_some_iff, Option.mem_def]

private lemma mem_ceGenA_iff {x y : Fin 4} :
    y ∈ ceGenA.unop.toPEquiv x ↔ (x = 2 ∧ y = 0) ∨ (x = 3 ∧ y = 1) := by
  fin_cases x <;> fin_cases y <;> decide

private lemma mem_ceGenC_iff {x y : Fin 4} :
    y ∈ ceGenC.unop.toPEquiv x ↔ x = 2 ∧ y = 0 := by
  fin_cases x <;> fin_cases y <;> decide

private lemma ce_a_mul_star_a : ceGenA * star ceGenA = ceIdemE1 := by
  apply ce_ext; intro x y
  simp only [ceIdemE1, mem_toPEquiv_op_mul_iff, mem_toPEquiv_op_star_iff, mem_ceGenA_iff,
    mem_toPEquiv_leftPartialId_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases x <;> fin_cases y <;> decide

private lemma ce_star_a_mul_a : star ceGenA * ceGenA = ceIdemF := by
  apply ce_ext; intro x y
  simp only [ceIdemF, mem_toPEquiv_op_mul_iff, mem_toPEquiv_op_star_iff, mem_ceGenA_iff,
    mem_toPEquiv_leftPartialId_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases x <;> fin_cases y <;> decide

private lemma ce_c_mul_star_c : ceGenC * star ceGenC = ceIdemD0 := by
  apply ce_ext; intro x y
  simp only [ceIdemD0, mem_toPEquiv_op_mul_iff, mem_toPEquiv_op_star_iff, mem_ceGenC_iff,
    mem_toPEquiv_leftPartialId_iff, Set.mem_singleton_iff]
  fin_cases x <;> fin_cases y <;> decide

private lemma ce_star_c_mul_c : star ceGenC * ceGenC = ceIdemE2 := by
  apply ce_ext; intro x y
  simp only [ceIdemE2, mem_toPEquiv_op_mul_iff, mem_toPEquiv_op_star_iff, mem_ceGenC_iff,
    mem_toPEquiv_leftPartialId_iff, Set.mem_singleton_iff]
  fin_cases x <;> fin_cases y <;> decide

private lemma ce_a_mul_e2 : ceGenA * ceIdemE2 = ceGenC := by
  apply ce_ext; intro x y
  simp only [ceIdemE2, mem_toPEquiv_op_mul_iff, mem_ceGenA_iff, mem_ceGenC_iff,
    mem_toPEquiv_leftPartialId_iff, Set.mem_singleton_iff]
  fin_cases x <;> fin_cases y <;> decide

private noncomputable def ceCarrier : Set (PartialPerm (Fin 4))ᵐᵒᵖ :=
  {0, ceIdemE1, ceIdemF, ceIdemE2, ceIdemD0, ceGenA, star ceGenA, ceGenC, star ceGenC}

private def ceRel : Fin 9 → Fin 4 → Fin 4 → Bool
  | 0, _, _ => false
  | 1, x, y => x == y && (x == 0 || x == 1)
  | 2, x, y => x == y && (x == 2 || x == 3)
  | 3, x, y => x == y && x == 2
  | 4, x, y => x == y && x == 0
  | 5, x, y => (x == 2 && y == 0) || (x == 3 && y == 1)
  | 6, x, y => (x == 0 && y == 2) || (x == 1 && y == 3)
  | 7, x, y => x == 2 && y == 0
  | 8, x, y => x == 0 && y == 2

private noncomputable def ceElem : Fin 9 → (PartialPerm (Fin 4))ᵐᵒᵖ
  | 0 => 0
  | 1 => ceIdemE1
  | 2 => ceIdemF
  | 3 => ceIdemE2
  | 4 => ceIdemD0
  | 5 => ceGenA
  | 6 => star ceGenA
  | 7 => ceGenC
  | 8 => star ceGenC

private lemma ceElem_mem_ceCarrier (k : Fin 9) : ceElem k ∈ ceCarrier := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))

private lemma exists_ceElem_of_mem_ceCarrier {x : (PartialPerm (Fin 4))ᵐᵒᵖ} (hx : x ∈ ceCarrier) :
    ∃ k : Fin 9, x = ceElem k := by
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨7, rfl⟩
  · exact ⟨8, rfl⟩

private lemma mem_ceElem_iff (k : Fin 9) (x y : Fin 4) :
    y ∈ (ceElem k).unop.toPEquiv x ↔ ceRel k x y = true := by
  fin_cases k
  · simp only [ceElem, ceRel, MulOpposite.unop_zero, Option.mem_def, toPEquiv_zero_apply,
      reduceCtorEq, Bool.false_eq_true]
  · simp only [ceElem, ceRel, ceIdemE1, mem_toPEquiv_leftPartialId_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> fin_cases y <;> decide
  · simp only [ceElem, ceRel, ceIdemF, mem_toPEquiv_leftPartialId_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> fin_cases y <;> decide
  · simp only [ceElem, ceRel, ceIdemE2, mem_toPEquiv_leftPartialId_iff, Set.mem_singleton_iff]
    fin_cases x <;> fin_cases y <;> decide
  · simp only [ceElem, ceRel, ceIdemD0, mem_toPEquiv_leftPartialId_iff, Set.mem_singleton_iff]
    fin_cases x <;> fin_cases y <;> decide
  · simp only [ceElem, ceRel, mem_ceGenA_iff]
    fin_cases x <;> fin_cases y <;> decide
  · simp only [ceElem, ceRel, mem_toPEquiv_op_star_iff, mem_ceGenA_iff]
    fin_cases x <;> fin_cases y <;> decide
  · simp only [ceElem, ceRel, mem_ceGenC_iff]
    fin_cases x <;> fin_cases y <;> decide
  · simp only [ceElem, ceRel, mem_toPEquiv_op_star_iff, mem_ceGenC_iff]
    fin_cases x <;> fin_cases y <;> decide

private lemma ceRel_mul_closed :
    ∀ i j : Fin 9, ∃ k : Fin 9, ∀ x y : Fin 4,
      (∃ z : Fin 4, ceRel j x z = true ∧ ceRel i z y = true) ↔ ceRel k x y = true := by
  decide

private lemma ce_mul_table {x y : (PartialPerm (Fin 4))ᵐᵒᵖ}
    (hx : x ∈ ceCarrier) (hy : y ∈ ceCarrier) : x * y ∈ ceCarrier := by
  rcases exists_ceElem_of_mem_ceCarrier hx with ⟨i, rfl⟩
  rcases exists_ceElem_of_mem_ceCarrier hy with ⟨j, rfl⟩
  rcases ceRel_mul_closed i j with ⟨k, hk⟩
  have hEq : ceElem i * ceElem j = ceElem k := by
    apply ce_ext; intro a b
    rw [mem_toPEquiv_op_mul_iff, mem_ceElem_iff]
    simp only [mem_ceElem_iff]
    exact hk a b
  exact hEq ▸ ceElem_mem_ceCarrier k

private lemma ce_star_table {x : (PartialPerm (Fin 4))ᵐᵒᵖ} (hx : x ∈ ceCarrier) :
    star x ∈ ceCarrier := by
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [star_zero_eq]; exact Or.inl rfl
  · rw [ceIdemE1, star_leftPartialId]; exact Or.inr (Or.inl rfl)
  · rw [ceIdemF, star_leftPartialId]; exact Or.inr (Or.inr (Or.inl rfl))
  · rw [ceIdemE2, star_leftPartialId]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · rw [ceIdemD0, star_leftPartialId]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · rw [star_star]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
  · rw [star_star]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))

/-- The 9-element inverse subsemigroup of `(PartialPerm (Fin 4))ᵐᵒᵖ` generated by `ceGenA` and
`leftPartialId {2}`. -/
noncomputable def counterexampleSubsemigroup : InverseSubsemigroup (PartialPerm (Fin 4))ᵐᵒᵖ where
  carrier := ceCarrier
  mul_mem' {_ _} ha hb := ce_mul_table ha hb
  star_mem' {_} ha := ce_star_table ha

private lemma mem_counterexampleSubsemigroup_iff {x : (PartialPerm (Fin 4))ᵐᵒᵖ} :
    x ∈ counterexampleSubsemigroup ↔ x ∈ ceCarrier := Iff.rfl

theorem zero_mem_counterexampleSubsemigroup :
    (0 : (PartialPerm (Fin 4))ᵐᵒᵖ) ∈ counterexampleSubsemigroup := Or.inl rfl

/-- Carrier type of the 9-element counterexample inverse semigroup with zero. -/
abbrev CounterexampleHull : Type := counterexampleSubsemigroup

/-- Zero element `0` in `CounterexampleHull`. -/
noncomputable scoped instance instZeroCounterexampleHull : Zero CounterexampleHull :=
  ⟨⟨0, zero_mem_counterexampleSubsemigroup⟩⟩

/-- Semigroup with zero structure on `CounterexampleHull`. -/
noncomputable scoped instance instSemigroupWithZeroCounterexampleHull :
    SemigroupWithZero CounterexampleHull where
  zero_mul _ := Subtype.ext (zero_mul _)
  mul_zero _ := Subtype.ext (mul_zero _)

/-- Inverse semigroup with zero structure on `CounterexampleHull`. -/
noncomputable scoped instance instInverseSemigroupWithZeroCounterexampleHull :
    InverseSemigroupWithZero CounterexampleHull where

private lemma coe_zero_ce : ((0 : CounterexampleHull) : (PartialPerm (Fin 4))ᵐᵒᵖ) = 0 := rfl

private noncomputable def ceE1 : CounterexampleHull :=
  ⟨ceIdemE1, mem_counterexampleSubsemigroup_iff.mpr (Or.inr (Or.inl rfl))⟩
private noncomputable def ceF : CounterexampleHull :=
  ⟨ceIdemF, mem_counterexampleSubsemigroup_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
private noncomputable def ceE2 : CounterexampleHull :=
  ⟨ceIdemE2, mem_counterexampleSubsemigroup_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
private noncomputable def ceD0 : CounterexampleHull :=
  ⟨ceIdemD0, mem_counterexampleSubsemigroup_iff.mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
private noncomputable def ceA : CounterexampleHull :=
  ⟨ceGenA, mem_counterexampleSubsemigroup_iff.mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩
private noncomputable def ceC : CounterexampleHull :=
  ⟨ceGenC, mem_counterexampleSubsemigroup_iff.mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))⟩

private lemma ce_cases (x : CounterexampleHull) :
    x = 0 ∨ x = ceE1 ∨ x = ceF ∨ x = ceE2 ∨ x = ceD0 ∨ x = ceA ∨ x = star ceA ∨
      x = ceC ∨ x = star ceC := by
  rcases x with ⟨v, hv⟩
  rw [mem_counterexampleSubsemigroup_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))

private lemma ce_idem_le_iff {A B : Set (Fin 4)}
    (hA : leftPartialId A ∈ counterexampleSubsemigroup)
    (hB : leftPartialId B ∈ counterexampleSubsemigroup) :
    NaturalLE (⟨leftPartialId A, hA⟩ : CounterexampleHull) ⟨leftPartialId B, hB⟩ ↔ A ⊆ B := by
  rw [naturalLE_idempotent_iff_eq_mul]
  · rw [Subtype.ext_iff]
    change leftPartialId A = leftPartialId B * leftPartialId A ↔ A ⊆ B
    rw [leftPartialId_mul_leftPartialId, leftPartialId_inj]
    exact ⟨fun h x hx ↦ (h ▸ hx).1, fun h ↦ Set.Subset.antisymm (fun x hx ↦ ⟨h hx, hx⟩)
      Set.inter_subset_right⟩
  · rw [mem_idempotents_iff]; apply Subtype.ext
    change leftPartialId A * leftPartialId A = leftPartialId A
    rw [leftPartialId_mul_leftPartialId, Set.inter_self]

private lemma ce_e1_ne_zero : ceE1 ≠ 0 := by
  intro h; have := congrArg (fun x : CounterexampleHull ↦ x.1) h
  rw [coe_zero_ce, ← leftPartialId_empty] at this
  change leftPartialId ({0, 1} : Set (Fin 4)) = leftPartialId ∅ at this
  rw [leftPartialId_inj] at this
  exact Set.notMem_empty 0 (this ▸ Set.mem_insert 0 _)

private lemma ce_e2_ne_zero : ceE2 ≠ 0 := by
  intro h; have := congrArg (fun x : CounterexampleHull ↦ x.1) h
  rw [coe_zero_ce, ← leftPartialId_empty] at this
  change leftPartialId ({2} : Set (Fin 4)) = leftPartialId ∅ at this
  rw [leftPartialId_inj] at this
  exact Set.notMem_empty 2 (this ▸ Set.mem_singleton 2)

private lemma ce_e1_ne_f : ceE1 ≠ ceF := by
  intro h; have := congrArg (fun x : CounterexampleHull ↦ x.1) h
  change leftPartialId ({0, 1} : Set (Fin 4)) = leftPartialId ({2, 3} : Set (Fin 4)) at this
  rw [leftPartialId_inj] at this
  have h0 : (0 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) := this ▸ Set.mem_insert 0 _
  simp at h0

private lemma ce_d0_ne_e2 : ceD0 ≠ ceE2 := by
  intro h; have := congrArg (fun x : CounterexampleHull ↦ x.1) h
  change leftPartialId ({0} : Set (Fin 4)) = leftPartialId ({2} : Set (Fin 4)) at this
  rw [leftPartialId_inj] at this
  have h0 : (0 : Fin 4) ∈ ({2} : Set (Fin 4)) := this ▸ Set.mem_singleton 0
  simp at h0

private lemma ce_a_mul_star : ceA * star ceA = ceE1 := Subtype.ext ce_a_mul_star_a
private lemma ce_star_a_mul : star ceA * ceA = ceF := Subtype.ext ce_star_a_mul_a
private lemma ce_c_mul_star : ceC * star ceC = ceD0 := Subtype.ext ce_c_mul_star_c
private lemma ce_star_c_mul : star ceC * ceC = ceE2 := Subtype.ext ce_star_c_mul_c

private lemma ce_a_ne_zero : ceA ≠ 0 := fun h ↦
  ce_e1_ne_zero (by rw [← ce_a_mul_star, h, zero_mul])

private lemma ce_a_mul_a : ceA * ceA = 0 := by
  apply Subtype.ext
  change ceGenA * ceGenA = (0 : (PartialPerm (Fin 4))ᵐᵒᵖ)
  apply ce_ext; intro x y
  rw [mem_toPEquiv_op_mul_iff]
  simp only [MulOpposite.unop_zero, Option.mem_def, toPEquiv_zero_apply, reduceCtorEq]
  fin_cases x <;> fin_cases y <;> decide

/-- `CounterexampleHull` is combinatorial. -/
theorem isCombinatorial_counterexampleHull : IsCombinatorial CounterexampleHull := by
  rw [isCombinatorial_iff_forall_star_mul_self_eq]; intro x hx
  rcases ce_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact zero_mem_idempotents
  · exact Subtype.ext (by
      change leftPartialId ({0, 1} : Set (Fin 4)) * leftPartialId {0, 1} = leftPartialId {0, 1}
      rw [leftPartialId_mul_leftPartialId, Set.inter_self])
  · exact Subtype.ext (by
      change leftPartialId ({2, 3} : Set (Fin 4)) * leftPartialId {2, 3} = leftPartialId {2, 3}
      rw [leftPartialId_mul_leftPartialId, Set.inter_self])
  · exact Subtype.ext (by
      change leftPartialId ({2} : Set (Fin 4)) * leftPartialId {2} = leftPartialId {2}
      rw [leftPartialId_mul_leftPartialId, Set.inter_self])
  · exact Subtype.ext (by
      change leftPartialId ({0} : Set (Fin 4)) * leftPartialId {0} = leftPartialId {0}
      rw [leftPartialId_mul_leftPartialId, Set.inter_self])
  · rw [ce_star_a_mul, ce_a_mul_star] at hx; exact (ce_e1_ne_f hx.symm).elim
  · rw [star_star, ce_a_mul_star, ce_star_a_mul] at hx; exact (ce_e1_ne_f hx).elim
  · rw [ce_star_c_mul, ce_c_mul_star] at hx; exact (ce_d0_ne_e2 hx.symm).elim
  · rw [star_star, ce_c_mul_star, ce_star_c_mul] at hx; exact (ce_d0_ne_e2 hx).elim

private lemma mem_idempotents_ce_iff {x : CounterexampleHull} :
    x ∈ idempotents CounterexampleHull ↔
      x = 0 ∨ x = ceE1 ∨ x = ceF ∨ x = ceE2 ∨ x = ceD0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases ce_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · have h0 : ceA = 0 := (mem_idempotents_iff.mp hx).symm.trans ce_a_mul_a
      exact (ce_a_ne_zero h0).elim
    · have h0 : star ceA = 0 := by
        have h := mem_idempotents_iff.mp hx
        have hsq : star ceA * star ceA = 0 := by rw [← star_mul, ce_a_mul_a, star_zero_eq]
        exact h.symm.trans hsq
      exact (ce_a_ne_zero (star_eq_zero_iff.mp h0)).elim
    · have hsq : ceC * ceC = 0 := by
        apply Subtype.ext
        change ceGenC * ceGenC = (0 : (PartialPerm (Fin 4))ᵐᵒᵖ)
        apply ce_ext; intro i j
        rw [mem_toPEquiv_op_mul_iff]
        simp only [MulOpposite.unop_zero, Option.mem_def, toPEquiv_zero_apply, reduceCtorEq]
        fin_cases i <;> fin_cases j <;> decide
      have h0 : ceC = 0 := (mem_idempotents_iff.mp hx).symm.trans hsq
      exact (ce_e2_ne_zero (by rw [← ce_star_c_mul, h0, mul_zero])).elim
    · have hsq : star ceC * star ceC = 0 := by
        apply Subtype.ext
        change star ceGenC * star ceGenC = (0 : (PartialPerm (Fin 4))ᵐᵒᵖ)
        apply ce_ext; intro i j
        rw [mem_toPEquiv_op_mul_iff]
        simp only [MulOpposite.unop_zero, Option.mem_def, toPEquiv_zero_apply, reduceCtorEq]
        fin_cases i <;> fin_cases j <;> decide
      have h0 : star ceC = 0 := (mem_idempotents_iff.mp hx).symm.trans hsq
      exact (ce_e2_ne_zero (by rw [← ce_star_c_mul, h0, zero_mul])).elim
  · rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact zero_mem_idempotents
    · exact Subtype.ext (by
        change leftPartialId ({0, 1} : Set (Fin 4)) * leftPartialId {0, 1} = leftPartialId {0, 1}
        rw [leftPartialId_mul_leftPartialId, Set.inter_self])
    · exact Subtype.ext (by
        change leftPartialId ({2, 3} : Set (Fin 4)) * leftPartialId {2, 3} = leftPartialId {2, 3}
        rw [leftPartialId_mul_leftPartialId, Set.inter_self])
    · exact Subtype.ext (by
        change leftPartialId ({2} : Set (Fin 4)) * leftPartialId {2} = leftPartialId {2}
        rw [leftPartialId_mul_leftPartialId, Set.inter_self])
    · exact Subtype.ext (by
        change leftPartialId ({0} : Set (Fin 4)) * leftPartialId {0} = leftPartialId {0}
        rw [leftPartialId_mul_leftPartialId, Set.inter_self])

/-- The 2-element idempotent set $\mathcal{O} = \{\mathrm{id}_{\{0,1\}}, \mathrm{id}_{\{2\}}\}$
inside `CounterexampleHull`. -/
noncomputable def counterexampleIdempotents : Set CounterexampleHull := {ceE1, ceE2}

private lemma ce_upset_eq :
    idempotentUpset counterexampleIdempotents = {ceE1, ceE2, ceF} := by
  ext x; simp only [mem_idempotentUpset_iff, mem_idempotents_ce_iff, counterexampleIdempotents,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx, e, he, hle⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rcases hx with rfl | rfl | rfl | rfl | rfl
    · rcases he with rfl | rfl
      · exact (ce_e1_ne_zero (naturalLE_zero_right_iff.mp hle)).elim
      · exact (ce_e2_ne_zero (naturalLE_zero_right_iff.mp hle)).elim
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · rcases he with rfl | rfl
      · have hsub := (ce_idem_le_iff _ _).mp hle
        have h1 : (1 : Fin 4) ∈ ({0} : Set (Fin 4)) := hsub (by simp)
        simp at h1
      · have hsub := (ce_idem_le_iff _ _).mp hle
        have h2 : (2 : Fin 4) ∈ ({0} : Set (Fin 4)) := hsub (by simp)
        simp at h2
  · rcases hx with rfl | rfl | rfl
    · exact ⟨Or.inr (Or.inl rfl), ceE1, Or.inl rfl, NaturalLE.refl _⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), ceE2, Or.inr rfl, NaturalLE.refl _⟩
    · refine ⟨Or.inr (Or.inr (Or.inl rfl)), ceE2, Or.inr rfl, (ce_idem_le_iff _ _).mpr ?_⟩
      intro i hi; simp only [Set.mem_singleton_iff] at hi; subst hi; simp

private lemma ce_upset_sdiff_eq :
    idempotentUpset counterexampleIdempotents \ counterexampleIdempotents = {ceF} := by
  rw [ce_upset_eq]; ext x
  simp only [Set.mem_sdiff, counterexampleIdempotents, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx, hnot⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rcases hx with rfl | rfl | rfl
    · exact (hnot (Or.inl rfl)).elim
    · exact (hnot (Or.inr rfl)).elim
    · rfl
  · subst hx; refine ⟨Or.inr (Or.inr rfl), ?_⟩
    rintro (h1 | h2)
    · exact ce_e1_ne_f h1.symm
    · have := congrArg (fun x : CounterexampleHull ↦ x.1) h2
      change leftPartialId ({2, 3} : Set (Fin 4)) = leftPartialId ({2} : Set (Fin 4)) at this
      rw [leftPartialId_inj] at this
      have h3 : (3 : Fin 4) ∈ ({2} : Set (Fin 4)) := this ▸ Set.mem_insert_of_mem 2 rfl
      simp at h3

/-- `counterexampleIdempotents` satisfies all Markov idempotent axioms (O1)–(O5). -/
theorem isMarkovIdempotentSet_counterexampleIdempotents :
    IsMarkovIdempotentSet counterexampleIdempotents where
  subset_idempotents := fun x hx ↦ by
    rw [mem_idempotents_ce_iff]
    rcases hx with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  ne_zero := fun x hx ↦ by
    rcases hx with rfl | rfl; exacts [ce_e1_ne_zero, ce_e2_ne_zero]
  orthogonal := isMutuallyOrthogonal_iff.mpr fun e he f hf hne ↦ by
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl
    · exact (hne rfl).elim
    · apply Subtype.ext; change leftPartialId ({0, 1} : Set (Fin 4)) * leftPartialId {2} = 0
      rw [leftPartialId_mul_leftPartialId]; convert leftPartialId_empty
      ext i; simp
    · apply Subtype.ext; change leftPartialId ({2} : Set (Fin 4)) * leftPartialId {0, 1} = 0
      rw [leftPartialId_mul_leftPartialId]; convert leftPartialId_empty
      ext i; simp
    · exact (hne rfl).elim
  comparable := fun e he ↦ by
    rw [mem_idempotents_ce_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact ⟨ceE1, Or.inl rfl, Or.inl (naturalLE_zero_left _)⟩
    · exact ⟨ceE1, Or.inl rfl, Or.inl (NaturalLE.refl _)⟩
    · refine ⟨ceE2, Or.inr rfl, Or.inr ((ce_idem_le_iff _ _).mpr ?_)⟩
      intro i hi; simp only [Set.mem_singleton_iff] at hi; subst hi; simp
    · exact ⟨ceE2, Or.inr rfl, Or.inl (NaturalLE.refl _)⟩
    · refine ⟨ceE1, Or.inl rfl, Or.inl ((ce_idem_le_iff _ _).mpr ?_)⟩
      intro i hi; simp only [Set.mem_singleton_iff] at hi; subst hi; simp
  upset_mul_mem := fun α hα β hβ ↦ by
    rw [ce_upset_eq] at hα hβ ⊢
    rcases hα with rfl | rfl | rfl | rfl <;> rcases hβ with rfl | rfl | rfl | rfl
    all_goals first
      | (rw [zero_mul]; exact Or.inl rfl)
      | (rw [mul_zero]; exact Or.inl rfl)
      | (left; apply Subtype.ext; change leftPartialId _ * leftPartialId _ = 0
         rw [← leftPartialId_empty, leftPartialId_mul_leftPartialId, leftPartialId_inj]
         ext i
         simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
           Set.mem_empty_iff_false]
         fin_cases i <;> decide)
      | (right; left; apply Subtype.ext
         change leftPartialId _ * leftPartialId _ = leftPartialId _
         rw [leftPartialId_mul_leftPartialId, leftPartialId_inj]
         ext i
         simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
         fin_cases i <;> decide)
      | (right; right; left; apply Subtype.ext
         change leftPartialId _ * leftPartialId _ = leftPartialId _
         rw [leftPartialId_mul_leftPartialId, leftPartialId_inj]
         ext i
         simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
         fin_cases i <;> decide)
      | (right; right; right; apply Subtype.ext
         change leftPartialId _ * leftPartialId _ = leftPartialId _
         rw [leftPartialId_mul_leftPartialId, leftPartialId_inj]
         ext i
         simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
         fin_cases i <;> decide)
  upset_sdiff_mul_mem := fun α hα β hβ ↦ by
    rw [ce_upset_sdiff_eq] at hα hβ ⊢
    rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl
    · rw [zero_mul]; exact Or.inl rfl
    · rw [zero_mul]; exact Or.inl rfl
    · rw [mul_zero]; exact Or.inl rfl
    · right; apply Subtype.ext; change leftPartialId _ * leftPartialId _ = leftPartialId _
      rw [leftPartialId_mul_leftPartialId, Set.inter_self]
  eq_of_inter_principalDownset_eq := fun α hα β hβ _ ↦ by
    rw [ce_upset_sdiff_eq] at hα hβ; exact hα.trans hβ.symm
  eq_of_greenD := fun _ _ α hα β hβ _ _ ↦ by
    rw [ce_upset_sdiff_eq] at hα hβ; exact hα.trans hβ.symm

private lemma ce_hullAlphabet_eq : hullAlphabet counterexampleIdempotents = {ceA} := by
  ext x; rw [mem_hullAlphabet_iff, ce_upset_sdiff_eq, Set.mem_singleton_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hdom, hran⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rcases ce_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [star_zero_eq, zero_mul] at hdom
      exact (ce_e2_ne_zero (by
        have hle := (ce_idem_le_iff ceE2.2 ceF.2).mpr
          (by intro i hi; simp only [Set.mem_singleton_iff] at hi; subst hi; simp)
        exact naturalLE_zero_right_iff.mp (hdom ▸ hle))).elim
    · have hmul : star ceE1 * ceE1 = ceE1 :=
        Subtype.ext (by
          change star (leftPartialId _) * leftPartialId _ = leftPartialId ({0, 1} : Set (Fin 4))
          simp)
      rw [hmul] at hdom; exact (ce_e1_ne_f hdom).elim
    · have hmul : ceF * star ceF = ceF :=
        Subtype.ext (by
          change leftPartialId _ * star (leftPartialId _) = leftPartialId ({2, 3} : Set (Fin 4))
          simp)
      rw [hmul] at hran
      rcases hran with h1 | h2
      · exact (ce_e1_ne_f h1.symm).elim
      · have := congrArg (fun z : CounterexampleHull ↦ z.1) h2
        change leftPartialId ({2, 3} : Set (Fin 4)) = leftPartialId ({2} : Set (Fin 4)) at this
        rw [leftPartialId_inj] at this
        have h3 : (3 : Fin 4) ∈ ({2} : Set (Fin 4)) := this ▸ Set.mem_insert_of_mem 2 rfl
        simp at h3
    · have hmul : star ceE2 * ceE2 = ceE2 :=
        Subtype.ext (by
          change star (leftPartialId _) * leftPartialId _ = leftPartialId ({2} : Set (Fin 4))
          simp)
      rw [hmul] at hdom
      have := congrArg (fun z : CounterexampleHull ↦ z.1) hdom
      change leftPartialId ({2} : Set (Fin 4)) = leftPartialId ({2, 3} : Set (Fin 4)) at this
      rw [leftPartialId_inj] at this
      have h3 : (3 : Fin 4) ∈ ({2} : Set (Fin 4)) := this.symm ▸ Set.mem_insert_of_mem 2 rfl
      simp at h3
    · have hmul : star ceD0 * ceD0 = ceD0 :=
        Subtype.ext (by
          change star (leftPartialId _) * leftPartialId _ = leftPartialId ({0} : Set (Fin 4))
          simp)
      rw [hmul] at hdom
      have := congrArg (fun z : CounterexampleHull ↦ z.1) hdom
      change leftPartialId ({0} : Set (Fin 4)) = leftPartialId ({2, 3} : Set (Fin 4)) at this
      rw [leftPartialId_inj] at this
      have h0 : (0 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) := this ▸ Set.mem_singleton 0
      simp at h0
    · rfl
    · rw [star_star, ce_a_mul_star] at hdom; exact (ce_e1_ne_f hdom).elim
    · rw [ce_star_c_mul] at hdom
      have := congrArg (fun z : CounterexampleHull ↦ z.1) hdom
      change leftPartialId ({2} : Set (Fin 4)) = leftPartialId ({2, 3} : Set (Fin 4)) at this
      rw [leftPartialId_inj] at this
      have h3 : (3 : Fin 4) ∈ ({2} : Set (Fin 4)) := this.symm ▸ Set.mem_insert_of_mem 2 rfl
      simp at h3
    · rw [star_star, ce_c_mul_star] at hdom
      have := congrArg (fun z : CounterexampleHull ↦ z.1) hdom
      change leftPartialId ({0} : Set (Fin 4)) = leftPartialId ({2, 3} : Set (Fin 4)) at this
      rw [leftPartialId_inj] at this
      have h0 : (0 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) := this ▸ Set.mem_singleton 0
      simp at h0
  · subst hx; exact ⟨ce_star_a_mul, by rw [ce_a_mul_star]; exact Or.inl rfl⟩

/-- In `CounterexampleHull`, the semigroup $L \cup \{0\}$ has two distinct elements while
$S_T = L_T \cup \{0\}$ for the recovered transition matrix $T$ is a singleton $\{0\}$, so
$L \cup \{0\} \not\simeq* S_T$ (disproof of Theorem 4.6 at `Markov.tex:390` without
`GeneratesWithZero (hullLanguage O)`). -/
theorem not_mulEquiv_hullLanguage_markovSemigroup_counterexample :
    ¬ Nonempty (HullLanguageSemigroup counterexampleIdempotents ≃*
      MarkovSemigroup (recoveredMatrix counterexampleIdempotents)) := by
  rintro ⟨e⟩
  have hT0 : ∀ x y : hullAlphabet counterexampleIdempotents,
      recoveredMatrix counterexampleIdempotents x y ≠ 1 := by
    intro x y h1
    have hmul : x.1 * y.1 ≠ 0 := recoveredMatrix_eq_one_iff_mul_ne_zero.mp h1
    have hx : x.1 = ceA := by simpa [ce_hullAlphabet_eq] using x.2
    have hy : y.1 = ceA := by simpa [ce_hullAlphabet_eq] using y.2
    exact hmul (by rw [hx, hy, ce_a_mul_a])
  have hsub : Subsingleton (MarkovSemigroup (recoveredMatrix counterexampleIdempotents)) := by
    refine ⟨fun u v ↦ ?_⟩
    rcases u with _ | ⟨wu, hwu⟩
    · rcases v with _ | ⟨wv, hwv⟩
      · rfl
      · rw [markovLanguage_def] at hwv
        rcases hwv.2 with ⟨seq, hseq, _⟩
        exact (hT0 (seq 0) (seq 1) (mem_markovSubshift_iff.mp hseq 0)).elim
    · rw [markovLanguage_def] at hwu
      rcases hwu.2 with ⟨seq, hseq, _⟩
      exact (hT0 (seq 0) (seq 1) (mem_markovSubshift_iff.mp hseq 0)).elim
  have haL : ceA ∈ hullLanguage counterexampleIdempotents :=
    hullAlphabet_subset_hullLanguage isMarkovIdempotentSet_counterexampleIdempotents
      (by rw [ce_hullAlphabet_eq]; rfl)
  have hEq : (⟨ceA, Or.inr haL⟩ : HullLanguageSemigroup counterexampleIdempotents) = 0 :=
    e.injective (Subsingleton.elim _ _)
  exact ce_a_ne_zero (congrArg Subtype.val hEq)

/-- **Counterexample to Theorem 4.6 (`Markov.tex:390`) without generation**: There exists a
combinatorial inverse semigroup with zero $H$ and a subset $\mathcal{O} \subseteq H$ satisfying
(O1)–(O5) for which $L \cup \{0\}$ is not isomorphic to $S_T = L_T \cup \{0\}$. -/
theorem nonGeneratingCounterexample :
    ∃ (H : Type) (_ : InverseSemigroupWithZero H) (O : Set H),
      IsCombinatorial H ∧ IsMarkovIdempotentSet O ∧
        ¬ Nonempty (HullLanguageSemigroup O ≃* MarkovSemigroup (recoveredMatrix O)) :=
  ⟨CounterexampleHull, inferInstance, counterexampleIdempotents,
    isCombinatorial_counterexampleHull, isMarkovIdempotentSet_counterexampleIdempotents,
    not_mulEquiv_hullLanguage_markovSemigroup_counterexample⟩

end NonGeneratingCounterexample

end Papers.arxiv_2102_13612
